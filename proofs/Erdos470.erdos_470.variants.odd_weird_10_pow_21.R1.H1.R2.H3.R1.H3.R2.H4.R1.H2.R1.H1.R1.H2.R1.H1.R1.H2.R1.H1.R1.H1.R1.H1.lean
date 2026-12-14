import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

-- Credit: @para1lel

/-
The factor 17 occurs just once, so 9 divides both σ(n) and n. We show
that subset sums of divisors fill the interval [7,10n/11]. The seed is
35343 = 3³·7·11·17. For the last prime r, let m be the preceding prefix.
Its positive deficiency is divisible by 9 as well. Hence 9r < 2m, so
there is still enough room for the final interval extension.
-/

namespace FourPrimes

open Finset ArithmeticFunction

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

private def Limited (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 7 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 25) : List ℕ :=
  [[], [1], [], [3], [1,3], [], [], [7], [1,7], [9], [3,7], [1,3,7], [3,9], [1,3,9], [3,11], [1,3,11],
    [7,9], [1,7,9], [7,11], [3,7,9], [1,3,7,9], [3,7,11], [1,3,7,11], [3,9,11], [1,3,9,11]][i.val]!

private lemma seed_cover (t : ℕ) (ht : t ≤ 24) (hg : t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 35343 ∧ d ≤ 11) ∧ ∑ d ∈ s, d = t := by
  have check : ∀ i : Fin 25, (i.val ≠ 2 ∧ i.val ≠ 5 ∧ i.val ≠ 6) →
      (seed i).Nodup ∧ (∀ d ∈ seed i, d ∣ 35343 ∧ d ≤ 11) ∧ (seed i).sum = i.val := by
    decide +kernel
  let i : Fin 25 := ⟨t, by omega⟩
  obtain ⟨hn, hd, hs⟩ := check i hg
  refine ⟨(seed i).toFinset, fun d h => hd d (List.mem_toFinset.mp h), ?_⟩
  change (seed i).toFinset.sum id = t
  rw [List.sum_toFinset id hn, List.map_id, hs]

private lemma extend {m cap hi : ℕ} (h : Limited m cap hi) (a : ℕ)
    (ha : a ∣ m ∧ cap < a ∧ a + 6 ≤ hi) : Limited m a (hi + a) := by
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
  ∀ t : ℕ, 7 ≤ t → t ≤ hi → Represents m t

private lemma base_cover : Covers 35343 32130 := by
  have h : Limited 35343 11 24 := fun t hl hu => seed_cover t hu (by omega)
  have h := extend h 17 (by decide)
  have h := extend h 21 (by decide)
  have h := extend h 27 (by decide)
  have h := extend h 33 (by decide)
  have h := extend h 51 (by decide)
  have h := extend h 63 (by decide)
  have h := extend h 77 (by decide)
  have h := extend h 99 (by decide)
  have h := extend h 119 (by decide)
  have h := extend h 153 (by decide)
  have h := extend h 187 (by decide)
  have h := extend h 189 (by decide)
  have h := extend h 231 (by decide)
  have h := extend h 297 (by decide)
  have h := extend h 357 (by decide)
  have h := extend h 459 (by decide)
  have h := extend h 561 (by decide)
  have h := extend h 693 (by decide)
  have h := extend h 1071 (by decide)
  have h := extend h 1309 (by decide)
  have h := extend h 1683 (by decide)
  have h := extend h 2079 (by decide)
  have h := extend h 3213 (by decide)
  have h := extend h 3927 (by decide)
  have h := extend h 5049 (by decide)
  have h := extend h 11781 (by decide)
  intro t hl hu
  obtain ⟨s, hd, hs⟩ := h t hl (le_trans hu (by decide))
  exact ⟨s, fun d hds => (hd d hds).1, hs⟩

private lemma Represents.lift {m n t : ℕ} (ht : Represents m t) (hd : m ∣ n) :
    Represents n t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, fun d hds => (hs d hds).trans hd, he⟩

private lemma small {m t : ℕ} (hm : 35343 ∣ m) (ht : t ≤ 24) (hg : t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6) :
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

private lemma digits3 : Digits 3 1309 := by
  let f : Fin 3 → List ℕ := fun i =>
    [[], [1], [1,7]][i.val]!
  have h : ∀ i : Fin 3, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 1309) ∧
      (f i).sum ≤ 73 ∧ (f i).sum % 3 = i.val := by decide +kernel
  intro t
  let i : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits7 : Digits 7 5049 := by
  let f : Fin 7 → List ℕ := fun i =>
    [[], [1], [9], [3], [1,3], [3,9], [1,3,9]][i.val]!
  have h : ∀ i : Fin 7, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 5049) ∧
      (f i).sum ≤ 73 ∧ (f i).sum % 7 = i.val := by decide +kernel
  intro t
  let i : Fin 7 := ⟨t % 7, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits11 : Digits 11 3213 := by
  let f : Fin 11 → List ℕ := fun i =>
    [[], [1], [1,3,9], [3], [1,3], [7,9], [1,7,9], [7], [1,7], [9], [3,7]][i.val]!
  have h : ∀ i : Fin 11, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 3213) ∧
      (f i).sum ≤ 73 ∧ (f i).sum % 11 = i.val := by decide +kernel
  intro t
  let i : Fin 11 := ⟨t % 11, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma scale_initial {m hi p v : ℕ} (h : Covers m hi) (hp : 0 < p)
    (hd : Digits p v) (hv : v ∣ m) (hvp : ¬ p ∣ v) (hl : 7*p + 73 ≤ hi) (e : ℕ) :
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
    have low : 7 ≤ u := Nat.le_of_mul_le_mul_left (by rw [mul_comm p 7]; omega) hp
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    rw [← ht]
    exact combine hp (dvd_mul_of_dvd_left hv _) hvp ds (ih u low high)

private lemma scale {m hi p : ℕ} (h : Covers m hi) (hm : 35343 ∣ m)
    (hp : 0 < p) (hm' : ¬ p ∣ m) (hl : 3*p + 7 ≤ hi) (e : ℕ) :
    Covers (m * p^e) (hi * p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro t lo hu
    by_cases sm : t ≤ hi
    · exact (h t lo sm).lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    let u := (t-7)/p
    let d := (t-7)%p + 7
    have hd : d < p+7 := Nat.add_lt_add_right (Nat.mod_lt _ hp) _
    have ld : 7 ≤ d := by unfold d; omega
    have ht : d + p*u = t := by
      unfold d u
      have := Nat.mod_add_div (t-7) p
      omega
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    have step {w : ℕ} (hw : w ≤ u) (hg : w ≠ 2 ∧ w ≠ 5 ∧ w ≠ 6) :
        Represents (m*p^e) w := by
      by_cases low : 7 ≤ w
      · exact ih w low (hw.trans high)
      exact small (dvd_mul_of_dvd_left hm _) (by omega) hg
    by_cases hg : u ≠ 2 ∧ u ≠ 5 ∧ u ≠ 6
    · rw [← ht]
      exact combine hp (dvd_mul_right _ _) hm' (h d ld (by omega)) (step le_rfl hg)
    · let a := if u = 6 then 2 else 1
      have ha : a ≤ 2 ∧ a ≤ u := by unfold a; split <;> omega
      have he : d + p*a + p*(u-a) = t := by
        rw [add_assoc, ← mul_add, Nat.add_sub_of_le ha.2]
        exact ht
      have hpa : p*a ≤ p*2 := Nat.mul_le_mul_left _ ha.1
      rw [← he]
      exact combine hp (dvd_mul_right _ _) hm' (h (d+p*a) (by omega) (by omega))
        (step (Nat.sub_le _ _) (by unfold a; split <;> omega))

private def Good (m : ℕ) := 35343 ∣ m ∧ ∃ hi, Covers m hi ∧ 11 * hi = 10 * m

private lemma Good.mul {m p : ℕ} (h : Good m) (hp : p.Prime) (cp : p.Coprime m)
    (hl : 11*(3*p + 7) ≤ 10*m) (e : ℕ) : Good (m*p^e) := by
  obtain ⟨hm,hi,h,he⟩ := h
  refine ⟨dvd_mul_of_dvd_left hm _, hi*p^e,
    scale h hm hp.pos (hp.coprime_iff_not_dvd.mp cp) (by omega) e, ?_⟩
  rw [← mul_assoc, he, mul_assoc]

private def core (a b c : ℕ) := 3^a*7^b*11^c*17

private lemma prefix_good {a b c : ℕ} (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Good (core a b c) := by
  have h₃ := scale_initial base_cover (by decide : 0 < 3) digits3 (by decide) (by decide)
    (by decide) (a-3)
  have h₇ := scale_initial h₃ (by decide : 0 < 7) digits7
    (dvd_mul_of_dvd_left (by decide) _) (by decide)
    (le_trans (by decide : 7*7+73 ≤ 32130) (Nat.le_mul_of_pos_right _ (by positivity))) (b-1)
  have h₁₁ := scale_initial h₇ (by decide : 0 < 11) digits11
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) (by decide)
    (le_trans (by decide : 7*11+73 ≤ 32130) (le_trans (Nat.le_mul_of_pos_right _ (by positivity))
      (Nat.le_mul_of_pos_right _ (by positivity)))) (c-1)
  have hm : 35343*3^(a-3)*7^(b-1)*11^(c-1) = core a b c := by
    have e₃ : 3^a = 3^3*3^(a-3) := by rw [← pow_add,Nat.add_sub_of_le ha]
    have e₇ : 7^b = 7^1*7^(b-1) := by rw [← pow_add,Nat.add_sub_of_le hb]
    have e₁₁ : 11^c = 11^1*11^(c-1) := by rw [← pow_add,Nat.add_sub_of_le hc]
    unfold core
    rw [e₃,e₇,e₁₁]; ring
  rw [hm] at h₁₁
  refine ⟨?_,_,h₁₁,by rw [← hm]; ring⟩
  rw [← hm]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _

private lemma prefix_coprime {p : ℕ} (hp : p.Prime) (hl : 17 < p) (a b c : ℕ) :
    p.Coprime (core a b c) := by
  apply hp.coprime_iff_not_dvd.mpr
  unfold core
  simp only [hp.dvd_mul]
  rintro (((h|h)|h)|h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h

private lemma sigma_core (a b c : ℕ) : sigma 1 (core a b c) =
    sigma 1 (3^a)*sigma 1 (7^b)*sigma 1 (11^c)*18 := by
  have c₇ := ((by decide : Nat.Coprime 3 7).pow_left a).pow_right b
  have c₁₁ := (((by decide : Nat.Coprime 3 11).pow_left a).mul_left
    ((by decide : Nat.Coprime 7 11).pow_left b)).pow_right c
  have c₁₇ := (((by decide : Nat.Coprime 3 17).pow_left a).mul_left
    ((by decide : Nat.Coprime 7 17).pow_left b)).mul_left
    ((by decide : Nat.Coprime 11 17).pow_left c)
  unfold core
  rw [isMultiplicative_sigma.map_mul_of_coprime c₁₇,
    isMultiplicative_sigma.map_mul_of_coprime c₁₁,
    isMultiplicative_sigma.map_mul_of_coprime c₇, sigma_prime (by decide : Nat.Prime 17)]

private lemma sigma_base : sigma 1 35343 = 69120 := by
  have h : sigma 1 (3^3) = 40 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    norm_num [sum_range_succ]
  change sigma 1 (core 3 1 1) = _
  rw [sigma_core, h, pow_one,pow_one, sigma_prime (by decide : Nat.Prime 7),
    sigma_prime (by decide : Nat.Prime 11)]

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

private lemma first_bound {u x p q r f i j k : ℕ}
    (hu : Odd u) (du : 35343 ∣ u)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (xp : x < p) (pq : p < q) (qr : q < r)
    (hn : u*x^f*p^i*q^j*r^k < 10^21)
    (ab : 2*(u*x^f*p^i*q^j*r^k) <
      sigma 1 u*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)) : x < 10500 := by
  by_contra! bad
  have base : u = 35343 := by
    have lu : u < 3*35343 := by
      by_contra! huge
      have step := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul huge
        (bad.trans (Nat.le_self_pow hf.ne' x)))
        ((bad.trans xp.le).trans (Nat.le_self_pow hi.ne' p)))
        ((bad.trans (xp.trans pq).le).trans (Nat.le_self_pow hj.ne' q)))
        ((bad.trans (xp.trans (pq.trans qr)).le).trans (Nat.le_self_pow hk.ne' r))
      exact (by decide : ¬ 3*35343*10500*10500*10500*10500 < 10^21) (step.trans_lt hn)
    obtain ⟨v,hv⟩ := hu
    omega
  subst u
  rw [sigma_base] at ab
  have le := Nat.mul_le_mul (Nat.mul_le_mul (upper_one hx 1000 (by omega) f)
    (upper_one hp 1000 (by omega) i)) (Nat.mul_le_mul (upper_one hq 1000 (by omega) j)
      (upper_one hr 1000 (by omega) k))
  linarith only [le,ab,Nat.zero_le (x^f*p^i*q^j*r^k)]

private lemma last_bound {m r k : ℕ} (hr : r.Prime)
    (ml : 35343 ≤ m) (ms : sigma 1 m < 2*m)
    (hab : 2*(m*r^k) < sigma 1 m * sigma 1 (r^k))
    (hm : 9 ∣ m) (hs : 9 ∣ sigma 1 m) : 11*(3*r+7) ≤ 10*m := by
  have de : sigma 1 m + 9 ≤ 2*m := by omega
  have h := upper_one hr (r-1) (by have := hr.one_lt; omega) k
  rw [Nat.sub_add_cancel hr.one_le] at h
  have lt := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hab (Nat.sub_pos_of_lt hr.one_lt))
    (show (r-1)*(sigma 1 m * sigma 1 (r^k)) ≤ (sigma 1 m*r)*r^k by
      rw [mul_left_comm, mul_assoc (sigma 1 m) r]
      exact Nat.mul_le_mul_left _ h)
  rw [← mul_assoc 2, ← mul_assoc] at lt
  have ll := Nat.lt_of_mul_lt_mul_right lt
  rw [Nat.sub_mul,one_mul] at ll
  have up := Nat.mul_le_mul_right r de
  rw [Nat.add_mul,mul_comm (2*m) r] at up
  omega

private lemma exclude {a b c x p q r f i j k : ℕ}
    (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 29 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hn : core a b c * x^f * p^i * q^j * r^k < 10^21)
    (hwrd : (core a b c * x^f * p^i * q^j * r^k).Weird)
    (hdef : ∀ u ∈ (core a b c * x^f * p^i * q^j * r^k).properDivisors, u.Deficient) : False := by
  have cx := prefix_coprime hx (by omega) a b c
  have cp := (prefix_coprime hp (by omega) a b c).mul_right
    (((Nat.coprime_primes hp hx).mpr xp.ne').pow_right f)
  have cq := ((prefix_coprime hq (by omega) a b c).mul_right
    (((Nat.coprime_primes hq hx).mpr (xp.trans pq).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := (((prefix_coprime hr (by omega) a b c).mul_right
    (((Nat.coprime_primes hr hx).mpr (xp.trans (pq.trans qr)).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  let m := core a b c * x^f * p^i * q^j
  have ab : m*r^k < ∑ u ∈ (m*r^k).properDivisors, u := hwrd.1
  obtain ⟨t, ht, hs⟩ : ∃ t, 0 < t ∧ sigma 1 (m*r^k) = 2*(m*r^k)+t := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact ⟨(∑ u ∈ (m*r^k).properDivisors, u) - m*r^k, by omega, by omega⟩
  have eq := hs
  rw [isMultiplicative_sigma.map_mul_of_coprime (cr.symm.pow_right k)] at eq
  have all := eq
  unfold m at all
  rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
    isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i),
    isMultiplicative_sigma.map_mul_of_coprime (cx.symm.pow_right f)] at all
  have g := prefix_good ha hb hc
  have odd : Odd (core a b c) := by
    unfold core
    exact ((((by decide : Odd 3).pow).mul (by decide : Odd 7).pow).mul
      (by decide : Odd 11).pow).mul (by decide : Odd 17)
  have xu := first_bound odd g.1 hx hp hq hr hf hi hj hk xp pq qr hn
    (by rw [all]; exact Nat.lt_add_of_pos_right ht)
  have u := Nat.le_of_dvd (by unfold core; positivity) g.1
  have ux := Nat.mul_le_mul u (xl.trans (Nat.le_self_pow hf.ne' x))
  have up := Nat.mul_le_mul ux ((xl.trans xp.le).trans (Nat.le_self_pow hi.ne' p))
  have pu : p < 100000 := by
    by_contra! h
    have step := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ux (h.trans (Nat.le_self_pow hi.ne' p)))
      ((h.trans pq.le).trans (Nat.le_self_pow hj.ne' q)))
      ((h.trans (pq.trans qr).le).trans (Nat.le_self_pow hk.ne' r))
    exact (by decide : ¬ 35343*29*100000*100000*100000 < 10^21) (step.trans_lt hn)
  have qu : q < 6000000 := by
    by_contra! h
    have step := Nat.mul_le_mul (Nat.mul_le_mul up (h.trans (Nat.le_self_pow hj.ne' q)))
      ((h.trans qr.le).trans (Nat.le_self_pow hk.ne' r))
    exact (by decide : ¬ 35343*29*29*6000000*6000000 < 10^21) (step.trans_lt hn)
  have gx := g.mul hx cx (by omega) f
  have gp := gx.mul hp cp (by omega) i
  have gq := gp.mul hq cq (by omega) j
  have ml : 35343 ≤ m := Nat.le_of_dvd
    (by unfold m core; have := hx.pos; have := hp.pos; have := hq.pos; positivity) gq.1
  have ms := deficient_bound hdef (dvd_mul_right m (r^k))
    (lt_mul_of_one_lt_right (by omega) (hr.one_lt.trans_le (Nat.le_self_pow hk.ne' r)))
  have dm : 9 ∣ m := dvd_trans (by decide : 9 ∣ 35343) gq.1
  have ds : 9 ∣ sigma 1 m := by
    unfold m
    rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
      isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i),
      isMultiplicative_sigma.map_mul_of_coprime (cx.symm.pow_right f),sigma_core]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (by decide : 9 ∣ 18) _) _) _) _
  have gr : Good (m*r^k) := gq.mul hr cr (last_bound hr ml ms
    (k:=k) (by rw [eq]; exact Nat.lt_add_of_pos_right ht) dm ds) k
  have hu : 3*t ≤ m*r^k := by
    have upper := Nat.mul_le_mul ms.le (upper_one hr 28 (by omega) k)
    change sigma 1 m * (28*sigma 1 (r^k)) ≤ 2*m*(29*r^k) at upper
    linarith only [eq,upper,Nat.zero_le (m*r^k)]
  have dt : 9 ∣ t := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left dm (r^k)) 2)).mpr
    rw [← eq]
    exact dvd_mul_of_dvd_left ds _
  obtain ⟨_,hi',cover,hhi⟩ := gr
  have hrep : Represents (m*r^k) t := cover t (by omega)
    (by linarith only [hu,hhi,Nat.zero_le (m*r^k)])
  obtain ⟨z,dz,st⟩ := hrep
  apply represented_excess hwrd hs _ st
  intro y hy
  have yl : y ≤ t := by
    rw [← st]
    exact single_le_sum (f := fun v => v) (fun _ _ => Nat.zero_le _) hy
  exact Nat.mem_properDivisors.mpr ⟨dz y hy,lt_of_le_of_lt yl (by omega : t < m*r^k)⟩

end FourPrimes

open FourPrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro _ xs ys h _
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
  obtain rfl : 7 = v := hb.2.1
  obtain rfl : 11 = w := hc.2.1
  obtain rfl : 17 = y := hd.2.1
  obtain rfl : 3 = u := ha.2.2.2 rfl
  obtain rfl : 1 = d := hd.2.2.2 rfl
  intro n hn hw hdef
  have hn' : n = core 3 b c * x^f * p^i * q^j * r^k := by
    simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude (by decide : 3 ≤ 3) hb.2.2.1 hc.2.2.1 hf hi hj hk hx hp hq hr xl
    (by omega) (by omega) (by omega) hn hw hdef
