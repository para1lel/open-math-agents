import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Credit: @para1lel

/-
The only gaps in the divisor sums of 7695 through 2565 are 2, 7, 11,
26. Lift this interval across prime powers. First use AM–GM with the
prefix 7695 to get enough room for the last lift. Then the gaps force
5² and 19⁴. A second AM–GM bound with this larger prefix fixes all
exponents. Modulo three rules out the remaining even excess.
-/

namespace FivePrimes

open Finset ArithmeticFunction

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

private def Limited (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 27 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 140) : List ℕ :=
  [[], [1], [], [3], [1,3], [5], [1,5], [], [3,5], [1,3,5], [1,9], [], [3,9], [1,3,9], [5,9], [1,5,9],
    [1,15], [3,5,9], [1,3,5,9], [1,3,15], [5,15], [1,5,15], [3,19], [3,5,15], [1,3,5,15], [1,9,15], [],
    [3,9,15], [1,3,9,15], [5,9,15], [1,5,9,15], [3,9,19], [3,5,9,15], [1,3,5,9,15], [1,5,9,19],
    [1,15,19], [3,5,9,19], [1,3,5,9,19], [1,3,15,19], [5,15,19], [1,5,15,19], [5,9,27], [3,5,15,19],
    [1,3,5,15,19], [1,9,15,19], [1,3,5,9,27], [3,9,15,19], [1,3,9,15,19], [5,9,15,19], [1,5,9,15,19],
    [3,5,15,27], [3,5,9,15,19], [1,3,5,9,15,19], [3,5,45], [3,9,15,27], [1,3,9,15,27], [5,9,15,27],
    [1,5,9,15,27], [3,9,19,27], [3,5,9,15,27], [1,3,5,9,15,27], [1,5,9,19,27], [1,15,19,27],
    [3,5,9,19,27], [1,3,5,9,19,27], [1,3,15,19,27], [5,15,19,27], [1,5,15,19,27], [3,5,15,45],
    [3,5,15,19,27], [1,3,5,15,19,27], [1,9,15,19,27], [3,9,15,45], [3,9,15,19,27], [1,3,9,15,19,27],
    [5,9,15,19,27], [1,5,9,15,19,27], [3,5,9,15,45], [3,5,9,15,19,27], [1,3,5,9,15,19,27],
    [1,15,19,45], [3,5,9,19,45], [1,3,5,9,19,45], [1,3,15,19,45], [5,15,19,45], [1,5,15,19,45],
    [5,9,27,45], [3,5,15,19,45], [1,3,5,15,19,45], [1,9,15,19,45], [1,3,5,9,27,45], [3,9,15,19,45],
    [1,3,9,15,19,45], [5,9,15,19,45], [1,5,9,15,19,45], [3,5,15,27,45], [3,5,9,15,19,45],
    [1,3,5,9,15,19,45], [5,9,27,57], [3,9,15,27,45], [1,3,9,15,27,45], [5,9,15,27,45],
    [1,5,9,15,27,45], [3,9,19,27,45], [3,5,9,15,27,45], [1,3,5,9,15,27,45], [1,5,9,19,27,45],
    [1,15,19,27,45], [3,5,9,19,27,45], [1,3,5,9,19,27,45], [1,3,15,19,27,45], [5,15,19,27,45],
    [1,5,15,19,27,45], [5,9,15,27,57], [3,5,15,19,27,45], [1,3,5,15,19,27,45], [1,9,15,19,27,45],
    [1,3,5,9,15,27,57], [3,9,15,19,27,45], [1,3,9,15,19,27,45], [5,9,15,19,27,45], [1,5,9,15,19,27,45],
    [1,3,15,19,27,57], [3,5,9,15,19,27,45], [1,3,5,9,15,19,27,45], [3,5,15,45,57], [3,5,15,19,27,57],
    [1,3,5,15,19,27,57], [1,9,15,19,27,57], [3,9,15,45,57], [3,9,15,19,27,57], [1,3,9,15,19,27,57],
    [5,9,15,19,27,57], [1,5,9,15,19,27,57], [3,5,9,15,45,57], [3,5,9,15,19,27,57],
    [1,3,5,9,15,19,27,57], [1,15,19,45,57], [3,5,9,19,45,57], [1,3,5,9,19,45,57]][i.val]!

private lemma seed_cover (t : ℕ) (ht : t ≤ 139) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 26) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 7695 ∧ d ≤ 57) ∧ ∑ d ∈ s, d = t := by
  have check : ∀ i : Fin 140, (i.val ≠ 2 ∧ i.val ≠ 7 ∧ i.val ≠ 11 ∧ i.val ≠ 26) →
      (seed i).Nodup ∧ (∀ d ∈ seed i, d ∣ 7695 ∧ d ≤ 57) ∧ (seed i).sum = i.val := by
    decide +kernel
  let i : Fin 140 := ⟨t, by omega⟩
  obtain ⟨hn, hd, hs⟩ := check i hg
  refine ⟨(seed i).toFinset, fun d h => hd d (List.mem_toFinset.mp h), ?_⟩
  change (seed i).toFinset.sum id = t
  rw [List.sum_toFinset id hn, List.map_id, hs]

private lemma extend {m cap hi : ℕ} (h : Limited m cap hi) (a : ℕ)
    (ha : a ∣ m ∧ cap < a ∧ a + 36 ≤ hi) : Limited m a (hi + a) := by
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
  ∀ t : ℕ, 27 ≤ t → t ≤ hi → Represents m t

private lemma base_cover : Covers 7695 2565 := by
  have h : Limited 7695 57 139 := fun t hl hu => seed_cover t hu (by omega)
  have h := extend h 81 (by decide)
  have h := extend h 95 (by decide)
  have h := extend h 135 (by decide)
  have h := extend h 171 (by decide)
  have h := extend h 285 (by decide)
  have h := extend h 405 (by decide)
  have h := extend h 513 (by decide)
  have h := extend h 855 (by decide)
  intro t hl hu
  obtain ⟨s, hd, hs⟩ := h t hl (le_trans hu (by decide))
  exact ⟨s, fun d hds => (hd d hds).1, hs⟩

private lemma Represents.lift {m n t : ℕ} (ht : Represents m t) (hd : m ∣ n) :
    Represents n t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, fun d hds => (hs d hds).trans hd, he⟩

private lemma small {m t : ℕ} (hm : 7695 ∣ m) (ht : t ≤ 139) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 26) :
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

private lemma digits19 : Digits 19 405 := by
  let f : Fin 19 → List ℕ := fun i =>
    [[], [1], [1,5,15], [3], [1,3], [5], [1,5], [1,3,5,9,27], [3,5], [1,3,5], [1,9], [1,5,9,15], [3,9],
    [1,3,9], [5,9], [1,5,9], [1,15], [3,5,9], [1,3,5,9]][i.val]!
  have h : ∀ i : Fin 19, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 405) ∧
      (f i).sum ≤ 45 ∧ (f i).sum % 19 = i.val := by decide +kernel
  intro t
  let i : Fin 19 := ⟨t % 19, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma scale_initial {m hi p v : ℕ} (h : Covers m hi) (hp : 0 < p)
    (hd : Digits p v) (hv : v ∣ m) (hvp : ¬ p ∣ v) (hl : 27*p + 45 ≤ hi) (e : ℕ) :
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
    have low : 27 ≤ u := Nat.le_of_mul_le_mul_left (by rw [mul_comm p 27]; omega) hp
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    rw [← ht]
    exact combine hp (dvd_mul_of_dvd_left hv _) hvp ds (ih u low high)

private lemma scale {m hi p : ℕ} (h : Covers m hi) (hm : 7695 ∣ m)
    (hp : 0 < p) (hm' : ¬ p ∣ m) (hl : 2*p + 27 ≤ hi) (e : ℕ) :
    Covers (m * p^e) (hi * p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro t lo hu
    by_cases sm : t ≤ hi
    · exact (h t lo sm).lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    let u := (t-27)/p
    let d := (t-27)%p + 27
    have hd : d < p+27 := Nat.add_lt_add_right (Nat.mod_lt _ hp) _
    have ld : 27 ≤ d := by unfold d; omega
    have ht : d + p*u = t := by
      unfold d u
      have := Nat.mod_add_div (t-27) p
      omega
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    have step {w : ℕ} (hw : w ≤ u) (hg : w ≠ 2 ∧ w ≠ 7 ∧ w ≠ 11 ∧ w ≠ 26) :
        Represents (m*p^e) w := by
      by_cases low : 27 ≤ w
      · exact ih w low (hw.trans high)
      exact small (dvd_mul_of_dvd_left hm _) (by omega) hg
    by_cases hg : u ≠ 2 ∧ u ≠ 7 ∧ u ≠ 11 ∧ u ≠ 26
    · rw [← ht]
      exact combine hp (dvd_mul_right _ _) hm' (h d ld (by omega)) (step le_rfl hg)
    · have he : d+p+p*(u-1) = t := by
        rw [Nat.mul_sub, mul_one]
        have : p ≤ p*u := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [← he]
      exact combine hp (dvd_mul_right _ _) hm' (h (d+p) (by omega) (by omega))
        (step (Nat.sub_le _ _) (by omega))

private def Good (m : ℕ) := 7695 ∣ m ∧ ∃ hi, Covers m hi ∧ 3 * hi = m

private lemma Good.mul {m p : ℕ} (h : Good m) (hp : p.Prime) (cp : p.Coprime m)
    (hl : 3*(2*p + 27) ≤ m) (e : ℕ) : Good (m*p^e) := by
  obtain ⟨hm,hi,h,he⟩ := h
  refine ⟨dvd_mul_of_dvd_left hm _, hi*p^e,
    scale h hm hp.pos (hp.coprime_iff_not_dvd.mp cp) (by omega) e, ?_⟩
  rw [← mul_assoc, he]

private def core (b c : ℕ) := 81*5^b*19^c

private lemma prefix_good {b c : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Good (core b c) := by
  have h₁ := scale_initial base_cover (by decide : 0 < 5) digits5
    (by decide) (by decide) (by decide) (b-1)
  have h₂ := scale_initial h₁ (by decide : 0 < 19) digits19
    (dvd_mul_of_dvd_left (by decide) _) (by decide)
    (le_trans (by decide : 27*19+45 ≤ 2565) (Nat.le_mul_of_pos_right _ (by positivity))) (c-1)
  have hm : 7695 * 5^(b-1) * 19^(c-1) = 81 * 5^b * 19^c := by
    have h₅ : 5^b = 5^1*5^(b-1) := by rw [← pow_add, Nat.add_sub_of_le hb]
    have h₁₉ : 19^c = 19^1*19^(c-1) := by rw [← pow_add, Nat.add_sub_of_le hc]
    rw [h₅,h₁₉]; ring
  rw [hm] at h₂
  have hd : 7695 ∣ 81*5^b*19^c := by
    rw [← hm]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  exact ⟨hd,_,h₂,by unfold core; rw [← hm]; ring⟩

private lemma prefix_coprime {p : ℕ} (hp : p.Prime) (hl : 19 < p) (b c : ℕ) :
    p.Coprime (core b c) := by
  apply hp.coprime_iff_not_dvd.mpr
  unfold core
  simp only [hp.dvd_mul]
  rintro ((h|h)|h)
  · change p ∣ 3^4 at h
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)

private lemma sigma_core (b c : ℕ) : sigma 1 (core b c) =
    121*sigma 1 (5^b)*sigma 1 (19^c) := by
  have cp : (81*5^b).Coprime (19^c) := ((by decide : Nat.Coprime 81 19).mul_left
    ((by decide : Nat.Coprime 5 19).pow_left b)).pow_right c
  have sq : sigma 1 81 = 121 :=
    (sigma_one_apply_prime_pow (i := 4) (by decide : Nat.Prime 3)).trans (by decide)
  unfold core
  rw [isMultiplicative_sigma.map_mul_of_coprime cp,
    isMultiplicative_sigma.map_mul_of_coprime ((by decide : Nat.Coprime 81 5).pow_right b),sq]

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
      (Nat.mul_le_mul_left 81 (Nat.pow_le_pow_right (by decide : 0 < 5) hb))
      (Nat.pow_le_pow_right (by decide) hc)

private lemma residue_one {p : ℕ} (hp : p.Prime) (pl : 21 ≤ p) (op : Odd p)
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

private lemma single_res {x : ℕ} (hx : x.Prime) (xl : 21 ≤ x) (ox : Odd x)
    (h : ¬3 ∣ sigma 1 x) : sigma 1 x % 3 = 2 := by
  rw [sigma_prime hx] at h ⊢
  have := residue_one hx xl ox h
  omega

private lemma endgame {x p q r s t : ℕ}
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (xl : 21 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (gaps : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 26)
    (eq : 515991311*sigma 1 x*sigma 1 p*sigma 1 q*sigma 1 r*sigma 1 s =
      2*(core 2 4*x*p*q*r*s)+t) : False := by
  have d : 3 ∣ 2*(core 2 4*x*p*q*r*s) := dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ core 2 4) _) _) _) _) _) _
  have e : 2 ∣ sigma 1 s := by rw [sigma_prime hs]; obtain ⟨k,h⟩ := os; omega
  have even := dvd_mul_of_dvd_right e (515991311*sigma 1 x*sigma 1 p*sigma 1 q*sigma 1 r)
  rw [eq] at even
  have bad : ¬3 ∣ 515991311*sigma 1 x*sigma 1 p*sigma 1 q*sigma 1 r*sigma 1 s := by
    rw [eq]; omega
  have mx := single_res hx xl ox (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _))
  have mp := single_res hp (by omega) op (fun h => bad (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _))
  have mq := single_res hq (by omega) oq (fun h => bad (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _))
  have mr := single_res hr (by omega) or' (fun h => bad (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right h _) _))
  have ms := single_res hs (by omega) os (fun h => bad (dvd_mul_of_dvd_right h _))
  have h : 515991311*sigma 1 x*sigma 1 p*sigma 1 q*sigma 1 r*sigma 1 s % 3 = 1 := by
    rw [Nat.mul_mod _ (sigma 1 s),Nat.mul_mod _ (sigma 1 r),Nat.mul_mod _ (sigma 1 q),
      Nat.mul_mod _ (sigma 1 p),Nat.mul_mod _ (sigma 1 x),mx,mp,mq,mr,ms]
  rw [eq] at h
  omega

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
  have lx := xl.trans (Nat.le_self_pow hf.ne' x)
  have lp := (xl.trans xp.le).trans (Nat.le_self_pow hi.ne' p)
  have lq := ((xl.trans xp.le).trans pq.le).trans (Nat.le_self_pow hj.ne' q)
  have lr := (((xl.trans xp.le).trans pq.le).trans qr.le).trans (Nat.le_self_pow hk.ne' r)
  have ls := (show 21 ≤ s by omega).trans (Nat.le_self_pow hl.ne' s)
  have lm : 7695 ≤ core b c := lower hb hc
  have mx := Nat.mul_le_mul lm lx
  have mp := Nat.mul_le_mul mx lp
  have mq := Nat.mul_le_mul mp lq
  have mr := Nat.mul_le_mul mq lr
  have qu : q < 70000 := by
    by_contra! ge
    have qq := ge.trans (Nat.le_self_pow hj.ne' q)
    have rr := (ge.trans qr.le).trans (Nat.le_self_pow hk.ne' r)
    have ss := (ge.trans (qr.trans rs).le).trans (Nat.le_self_pow hl.ne' s)
    exact (by decide : ¬7695*21*21*70000*70000*70000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul mp qq) rr) ss) hn)
  have ru : r < 4000000 := by
    by_contra! ge
    have rr := ge.trans (Nat.le_self_pow hk.ne' r)
    have ss := (ge.trans rs.le).trans (Nat.le_self_pow hl.ne' s)
    exact (by decide : ¬7695*21*21*21*4000000*4000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul mq rr) ss) hn)
  have initial : core 1 1 ∣ core b c := Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (dvd_refl 81) (pow_dvd_pow 5 hb)) (pow_dvd_pow 19 hc)
  have mp' : 0 < m := by unfold m; positivity
  have cutoff (b' c' : ℕ) (hdiv : core b' c' ∣ core b c) :
      sigma 1 (core b' c'*x*p*q*r) < 2*(core b' c'*x*p*q*r) := by
    have dv : core b' c'*x*p*q*r ∣ m := Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (Nat.mul_dvd_mul hdiv (dvd_pow_self _ hf.ne')) (dvd_pow_self _ hi.ne'))
        (dvd_pow_self _ hj.ne')) (dvd_pow_self _ hk.ne')
    exact deficient_bound hdef (dvd_mul_of_dvd_left dv (s^l))
      (lt_of_le_of_lt (Nat.le_of_dvd mp' dv)
        (lt_mul_of_one_lt_right mp' (hs.one_lt.trans_le (Nat.le_self_pow hl.ne' s))))
  have sig₁ : sigma 1 (core 1 1) = 14520 := by
    rw [sigma_core,pow_one,pow_one,sigma_prime (by decide : Nat.Prime 5),
      sigma_prime (by decide : Nat.Prime 19)]
  have prod : 64^4 ≤ x*p*q*r := four_primes (L := 32) hx hp hq hr xl xp pq qr
    sig₁ (by decide) (by decide) (cutoff 1 1 initial)
  have mr' : 7695*64^4 ≤ m := by
    have h := Nat.mul_le_mul lm (prod.trans (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.le_self_pow hf.ne' x) (Nat.le_self_pow hi.ne' p))
      (Nat.le_self_pow hj.ne' q)) (Nat.le_self_pow hk.ne' r)))
    simpa only [← mul_assoc] using h
  have su : s < 8000000000 := by
    by_contra! ge
    exact (by decide : ¬7695*64^4*8000000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul mr' (ge.trans (Nat.le_self_pow hl.ne' _))) hn)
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
  have xu : x < 400 := by
    by_contra! ge
    have up := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 121)
        (upper_one (by decide : Nat.Prime 5) 4 (by decide) b))
        (upper_one (by decide : Nat.Prime 19) 18 (by decide) c))
        (upper_one hx 399 ge f)) (upper_one hp 399 (by omega) i))
        (upper_one hq 399 (by omega) j)) (upper_one hr 399 (by omega) k))
        (upper_one hs 399 (by omega) l)
    have eq' := eq
    rw [sigma_core] at eq'
    unfold core at eq'
    linarith only [eq',ht,up,Nat.zero_le (5^b*19^c*x^f*p^i*q^j*r^k*s^l)]
  have pu : p < 10000 := by
    by_contra! ge
    have pp := ge.trans (Nat.le_self_pow hi.ne' p)
    have qq := (ge.trans pq.le).trans (Nat.le_self_pow hj.ne' q)
    have rr := (show 10000 ≤ r by omega).trans (Nat.le_self_pow hk.ne' r)
    have ss := (show 10000 ≤ s by omega).trans (Nat.le_self_pow hl.ne' s)
    exact (by decide : ¬7695*21*10000*10000*10000*10000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul mx pp) qq) rr) ss) hn)
  have gx := (prefix_good hb hc).mul hx cx (by omega) f
  have gp := gx.mul hp cp (by omega) i
  have gq := gp.mul hq cq (by omega) j
  have gr := gq.mul hr cr (by omega) k
  have gs : Good (m*s^l) := gr.mul hs cs (by omega) l
  have gaps : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 26 := by
    by_contra! exc
    have hrep : Represents (m*s^l) t := by
      by_cases ge : 27 ≤ t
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
    (Nat.mul_dvd_mul (dvd_refl 81) (pow_dvd_pow 5 b2)) (pow_dvd_pow 19 c4)
  have sig₂ : sigma 1 (core 2 4) = 515991311 := by
    rw [sigma_core,sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 19)]; decide
  have hd₂ := cutoff 2 4 major
  have big : 174^4 ≤ x*p*q*r := four_primes (L := 87) hx hp hq hr xl xp pq qr
    sig₂ (by decide) (by decide) hd₂
  have sl : 174 ≤ s := by
    by_contra! ge
    exact (by decide : ¬174^4 ≤ 173*173*173*173) (big.trans (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)))
  have x25 : 25 ≤ x := by
    have dx : core 2 4*x ∣ m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (Nat.mul_dvd_mul major (dvd_pow_self _ hf.ne')) _) _) _
    have hlx := deficient_bound hdef (dvd_mul_of_dvd_left dx (s^l))
      (lt_of_le_of_lt (Nat.le_of_dvd mp' dx)
        (lt_mul_of_one_lt_right mp' (hs.one_lt.trans_le (Nat.le_self_pow hl.ne' s))))
    rw [isMultiplicative_sigma.map_mul_of_coprime (prefix_coprime hx (by omega) 2 4).symm,
      sig₂,sigma_prime hx] at hlx
    change 515991311*(x+1)< 2*(263900025*x) at hlx
    omega
  have fact : core b c*x^f*p^i*q^j*r^k*s^l =
      core b c*(x*p*q*r*s)*(x^(f-1)*p^(i-1)*q^(j-1)*r^(k-1)*s^(l-1)) := by
    rw [show x^f = x*x^(f-1) by rw [← pow_succ', Nat.sub_add_cancel hf],
      show p^i = p*p^(i-1) by rw [← pow_succ', Nat.sub_add_cancel hi],
      show q^j = q*q^(j-1) by rw [← pow_succ', Nat.sub_add_cancel hj],
      show r^k = r*r^(k-1) by rw [← pow_succ', Nat.sub_add_cancel hk],
      show s^l = s*s^(l-1) by rw [← pow_succ', Nat.sub_add_cancel hl]]
    ring
  rw [fact] at hn
  have bd : core b c*174^5*25^(f-1+(i-1)+(j-1)+(k-1)+(l-1)) < 10^21 := by
    rw [pow_succ 174 4,pow_add,pow_add,pow_add,pow_add]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left (core b c) (Nat.mul_le_mul big sl))
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.pow_le_pow_left x25 _) (Nat.pow_le_pow_left (by omega) _))
      (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _))
      (Nat.pow_le_pow_left (by omega) _))) hn
  have sm : core b c * 174^5 < 10^21 := lt_of_le_of_lt
    (Nat.le_mul_of_pos_right _ (by positivity)) bd
  have be : b=2 := by
    by_contra! ne
    have bu : b < 4 := by
      by_contra! ge
      exact (by decide : ¬core 4 4 * 174^5 < 10^21)
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower ge c4)) sm)
    apply nd3
    rw [sigma_core,show b=3 by omega,sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _
  have ce : c=4 := by
    by_contra! ne
    have cu : c < 6 := by
      by_contra! ge
      exact (by decide : ¬core 2 6 * 174^5 < 10^21)
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower b2 ge)) sm)
    apply nd3
    rw [sigma_core,show c=5 by omega,sigma_one_apply_prime_pow (by decide : Nat.Prime 19)]
    exact dvd_mul_of_dvd_right (by decide) _
  have degree : f+i+j+k+l ≤ 5 := by
    by_contra! ge
    exact (by decide : ¬core 2 4*174^5*25^1 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_right _ (lower b2 c4))
        (Nat.pow_le_pow_right (by decide) (by omega))) bd)
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ : f=1 ∧ i=1 ∧ j=1 ∧ k=1 ∧ l=1 := by omega
  subst b c
  simp only [pow_one,sig₂] at eq
  exact endgame hx hp hq hr hs ox op oq or' os xl xp pq qr rs gaps eq

end FivePrimes

open FivePrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  obtain rfl : 4 = u := ha.2.2.2 rfl
  intro n hn hw hdef
  have hn' : n = core b c * x^f * p^i * q^j * r^k * s^l := by
    simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude hb.2.2.1 hc.2.2.1 hf hi hj hk hl' hx hp hq hr hs ox op oq or' os xl
    (by omega) (by omega) (by omega) (by omega) hn hw hdef
