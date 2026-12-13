import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Credit: @para1lel

/-!
Write M = 3⁴·7·19·23·31·43·103. The size bound forces n = M p q.
A short list of divisors of M has subset sums covering [19, 11000000].
Appending a copy multiplied by a new prime r extends the upper endpoint
by a factor r, using the old interval for a residue between 19 and r+18.
Apply this twice, then remove the excess σ(n) − 2n from the proper divisors.
The only possible positive excess below 19 is 18. A factorization modulo
14561 and the size bound on p and q rule it out.
-/

namespace DenseExcess

open Finset ArithmeticFunction

private def Covers (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 19 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 23) : List ℕ :=
  [[19], [1,19], [21], [1,21], [1,3,19], [3,21], [1,3,21], [7,19],
    [1,7,19], [7,21], [1,7,21], [9,21], [1,9,21], [1,3,7,21], [3,9,21],
    [1,3,9,21], [7,9,19], [1,7,9,19], [7,9,21], [1,7,9,21], [1,3,7,9,19],
    [19,21], [1,19,21]][i.val]!

private lemma seed_cover : Covers 34019808921 21 41 := by
  have check : ∀ i : Fin 23, (seed i).Nodup ∧
      (∀ d ∈ seed i, d ∣ 34019808921 ∧ d ≤ 21) ∧ (seed i).sum = i.val + 19 := by
    decide +kernel
  intro t hlo hhi
  let i : Fin 23 := ⟨t - 19, by omega⟩
  obtain ⟨hn, hd, hs⟩ := check i
  refine ⟨(seed i).toFinset, fun d h => hd d (List.mem_toFinset.mp h), ?_⟩
  change (seed i).toFinset.sum id = t
  rw [List.sum_toFinset id hn, List.map_id, hs]
  exact Nat.sub_add_cancel hlo

private lemma extend {m cap hi : ℕ} (h : Covers m cap hi) (a : ℕ)
    (ha : a ∣ m ∧ cap < a ∧ a + 18 ≤ hi) : Covers m a (hi + a) := by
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

private lemma base_cover : Covers 34019808921 8507079 11000000 := by
  have h := extend seed_cover 23 (by decide)
  have h := extend h 43 (by decide)
  have h := extend h 81 (by decide)
  have h := extend h 161 (by decide)
  have h := extend h 309 (by decide)
  have h := extend h 621 (by decide)
  have h := extend h 1197 (by decide)
  have h := extend h 2451 (by decide)
  have h := extend h 4429 (by decide)
  have h := extend h 9331 (by decide)
  have h := extend h 17613 (by decide)
  have h := extend h 35991 (by decide)
  have h := extend h 67053 (by decide)
  have h := extend h 137299 (by decide)
  have h := extend h 275931 (by decide)
  have h := extend h 546003 (by decide)
  have h := extend h 1097307 (by decide)
  have h := extend h 2139207 (by decide)
  have h := extend h 4186023 (by decide)
  have h := extend h 8507079 (by decide)
  exact fun t hl hu => h t hl (le_trans hu (by decide))

private lemma scale {m cap hi p : ℕ} (h : Covers m cap hi) (hp : 0 < p)
    (hpm : ¬ p ∣ m) (hb : 19 * p + 19 ≤ hi) : Covers (m * p) (cap * p) (hi * p) := by
  intro t hlo hhi
  have lift {d : ℕ} (hd : d ∣ m ∧ d ≤ cap) : d ∣ m * p ∧ d ≤ cap * p :=
    ⟨dvd_mul_of_dvd_left hd.1 _, hd.2.trans (Nat.le_mul_of_pos_right _ hp)⟩
  by_cases hsmall : t ≤ hi
  · obtain ⟨s, hd, hs⟩ := h t hlo hsmall
    exact ⟨s, fun d hds => lift (hd d hds), hs⟩
  have hlo' : 19 ≤ (t - 19) / p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hhi' : (t - 19) / p ≤ hi :=
    Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self _ _).trans (by omega)) hp
  have hr := Nat.mod_lt (t - 19) hp
  obtain ⟨s, hd, hs⟩ := h ((t - 19) % p + 19) (by omega) (by omega)
  obtain ⟨u, hu, hv⟩ := h ((t - 19) / p) hlo' hhi'
  have hdisj : Disjoint s (u.image (· * p)) := by
    refine disjoint_left.mpr fun d hds hdu => ?_
    obtain ⟨a, _, rfl⟩ := mem_image.mp hdu
    exact hpm (dvd_trans (dvd_mul_left _ _) (hd _ hds).1)
  refine ⟨s ∪ u.image (· * p), ?_, ?_⟩
  · intro d hds
    rcases mem_union.mp hds with hm | hm
    · exact lift (hd d hm)
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hm
    exact ⟨Nat.mul_dvd_mul_right (hu a ha).1 p, Nat.mul_le_mul_right p (hu a ha).2⟩
  · rw [sum_union hdisj, sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right hp hab),
      ← sum_mul, hv, hs, mul_comm]
    have := Nat.mod_add_div (t - 19) p
    omega

private lemma small_residue {p : ℕ} (hp : p.Prime) (hl : 60259 ≤ p) :
    p ≡ 1 [MOD 6] ∨ p ≡ 5 [MOD 6] := by
  have h2 : ¬ 2 ∣ p := fun h => by have := (Nat.dvd_prime hp).mp h; omega
  have h3 : ¬ 3 ∣ p := fun h => by have := (Nat.dvd_prime hp).mp h; omega
  unfold Nat.ModEq
  omega

private lemma bad_shift {p q : ℕ} (lo : 60259 ≤ p) (hi : p ≤ 500000)
    (h : 11339694080 * (p + q + 1) = 242227 * p * q + 3)
    (hd : 14561 ∣ p + 8615) : False := by
  obtain ⟨k, hk⟩ := hd
  have hlo : 5 ≤ k := by omega
  have hhi : k ≤ 34 := by omega
  have he : p = 14561 * k - 8615 := by omega
  rw [he] at h
  clear he hk lo hi
  interval_cases k <;> omega

private lemma no_eighteen {p q : ℕ} (pl : 60259 ≤ p) (ph : p ≤ 500000)
    (ql : 60259 ≤ q) (qh : q ≤ 500000)
    (h : 11339694080 * (p + q + 1) = 242227 * p * q + 3) : False := by
  have hdiv : 14561 ∣ 242227 * ((p + 8615) * (q + 8615)) := by
    refine ⟨922085 * (p + q) + 1235423232, ?_⟩
    linarith only [h]
  have hr : Nat.Prime 14561 := by norm_num
  rcases hr.dvd_mul.mp hdiv with hd | hd
  · exact (by decide : ¬ 14561 ∣ 242227) hd
  rcases hr.dvd_mul.mp hd with hp | hq
  · exact bad_shift pl ph h hp
  · apply bad_shift ql qh (q := p) _ hq
    linarith only [h]

private lemma cancel_six {x y t : ℕ} (h : 6 * x = 6 * y + t) : x = y + t / 6 := by
  omega

private lemma excess_lower {p q t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pl : 60259 ≤ p) (ph : p ≤ 500000) (ql : 60259 ≤ q) (qh : q ≤ 500000)
    (ht : 0 < t) (he : 68038164480 * (p + 1) * (q + 1) = 2 * (34019808921 * p * q) + t) :
    19 ≤ t := by
  by_contra! ht'
  have e : 6 * (11339694080 * (p + q + 1)) = 6 * (242227 * p * q) + t := by
    linarith only [he]
  have m : 11339694080 * (p + q + 1) ≡ 242227 * p * q + t / 6 [MOD 6] :=
    congrArg (· % 6) (cancel_six e)
  have aux {a b : ℕ} (ha : p ≡ a [MOD 6]) (hb : q ≡ b [MOD 6]) :
      2 * (a + b + 1) ≡ 1 * a * b + t / 6 [MOD 6] := by
    have h₁ : 11339694080 ≡ 2 [MOD 6] := by decide
    have h₂ : 242227 ≡ 1 [MOD 6] := by decide
    exact ((h₁.mul ((ha.add hb).add_right 1)).symm.trans m).trans
      (((h₂.mul ha).mul hb).add_right _)
  have ht18 : t = 18 := by
    rcases small_residue hp pl with a | a <;> rcases small_residue hq ql with b | b <;>
      have hu := aux a b <;> unfold Nat.ModEq at hu <;> omega
  rw [ht18] at e
  exact no_eighteen pl ph ql qh (cancel_six e)

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

private lemma sigma_mul {a b x y : ℕ} (h : a.Coprime b) (ha : sigma 1 a = x)
    (hb : sigma 1 b = y) : sigma 1 (a * b) = x * y := by
  rw [isMultiplicative_sigma.map_mul_of_coprime h, ha, hb]

private lemma sigma_base : sigma 1 34019808921 = 68038164480 := by
  have h₁ : sigma 1 (3 ^ 4) = 121 :=
    (sigma_one_apply_prime_pow (i := 4) (by decide : Nat.Prime 3)).trans (by decide)
  have h₂ := sigma_mul (by decide : Nat.Coprime 81 7) h₁ (sigma_prime (by decide))
  have h₃ := sigma_mul (by decide : Nat.Coprime 567 19) h₂ (sigma_prime (by decide))
  have h₄ := sigma_mul (by decide : Nat.Coprime 10773 23) h₃ (sigma_prime (by decide))
  have h₅ := sigma_mul (by decide : Nat.Coprime 247779 31) h₄ (sigma_prime (by decide))
  have h₆ := sigma_mul (by decide : Nat.Coprime 7681149 43) h₅ (sigma_prime (by decide))
  have h₇ := sigma_mul (by decide : Nat.Coprime 330289407 103) h₆ (sigma_prime (by decide))
  exact h₇

private lemma coprime_base {p : ℕ} (hp : p.Prime) (pl : 60259 ≤ p) :
    p.Coprime 34019808921 := by
  apply hp.coprime_iff_not_dvd.mpr
  change ¬p ∣ 81 * 7 * 19 * 23 * 31 * 43 * 103
  simp only [hp.dvd_mul]
  intro h
  rcases h with (((((h | h) | h) | h) | h) | h) | h <;>
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h

private lemma represented_excess {n t : ℕ} (hn : n.Weird) (h : sigma 1 n = 2 * n + t)
    {s : Finset ℕ} (hd : s ⊆ n.properDivisors) (hs : ∑ d ∈ s, d = t) : False := by
  apply hn.2
  refine ⟨hn.1.pos, n.properDivisors \ s, sdiff_subset, ?_⟩
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  have := sum_sdiff (f := fun d => d) hd
  omega

private lemma exclude {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (pl : 60259 ≤ p) (ph : p ≤ 500000) (qh : q ≤ 500000)
    (hw : (34019808921 * p * q).Weird) : False := by
  have ql := pl.trans pq.le
  have cp := coprime_base hp pl
  have cq := (coprime_base hq ql).mul_right ((Nat.coprime_primes hq hp).mpr pq.ne')
  have sig := sigma_mul cq.symm (sigma_mul cp.symm sigma_base (sigma_prime hp)) (sigma_prime hq)
  obtain ⟨t, ht, he⟩ : ∃ t : ℕ, 0 < t ∧
      68038164480 * (p + 1) * (q + 1) = 2 * (34019808921 * p * q) + t := by
    have ha : 34019808921 * p * q < ∑ d ∈ (34019808921 * p * q).properDivisors, d := hw.1
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at sig
    exact ⟨68038164480 * (p + 1) * (q + 1) - 2 * (34019808921 * p * q), by omega, by omega⟩
  have tl := excess_lower hp hq pl ph ql qh ht he
  have tu : t ≤ 11000000 * p * q := by
    linarith only [he, Nat.mul_le_mul_right q pl, Nat.mul_le_mul_left p ql, pl]
  have cp' := scale base_cover hp.pos (hp.coprime_iff_not_dvd.mp cp) (by omega)
  have cq' := scale cp' hq.pos (hq.coprime_iff_not_dvd.mp cq) (by omega)
  obtain ⟨s, hd, hs⟩ := cq' t tl tu
  apply represented_excess hw (sig.trans he) _ hs
  intro d hm
  exact Nat.mem_properDivisors.mpr ⟨(hd d hm).1, (hd d hm).2.trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by decide) hp.pos) hq.pos)⟩

private lemma first_power {a b i : ℕ} (ha : 60259 ≤ a) (hi : 0 < i) (hb : 60259 ≤ b)
    (h : 34019808921 * a ^ i * b < 10 ^ 21) : i = 1 ∧ a ≤ 500000 := by
  have h' : a ^ i ≤ 500000 := by
    have := Nat.mul_le_mul_left (34019808921 * a ^ i) hb
    omega
  refine ⟨?_, (Nat.le_self_pow hi.ne' a).trans h'⟩
  by_contra hn
  have := (Nat.pow_le_pow_left ha 2).trans
    (Nat.pow_le_pow_right (by omega : 0 < a) (show 2 ≤ i by omega))
  omega

private lemma fixed (L : List (ℕ × ℕ)) (xs : List (ℕ × ℕ))
    (h : List.Forall₂ (fun (s : ℕ × ℕ × Bool) x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
      (L.map fun a => (a.1, a.2, true)) xs) : xs = L := by
  induction L generalizing xs with
  | nil => exact List.forall₂_nil_left_iff.mp h
  | cons a l ih =>
    obtain ⟨x, ys, hx, hy, rfl⟩ := List.forall₂_cons_left_iff.mp h
    rw [ih ys hy, show x = a from Prod.ext hx.2.1.symm (hx.2.2.2 rfl).symm]

end DenseExcess

open DenseExcess

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro xs ys h _
  obtain ⟨hx, hy, hl⟩ := h
  obtain rfl := fixed [(3,4),(7,1),(19,1),(23,1),(31,1),(43,1),(103,1)] xs hx
  obtain ⟨⟨p, i⟩, ⟨q, j⟩, rfl⟩ := List.length_eq_two.mp hl
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨pl, _, hp, _, hi, pq, _, hq, _, hj, _⟩ := hy
  intro n hn hw _
  have hn' : n = 34019808921 * p ^ i * q ^ j := by
    simp only [n, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
    rfl
  rw [hn'] at hn hw
  have ql : 60259 ≤ q := by omega
  obtain ⟨rfl, ph⟩ := first_power pl hi (ql.trans (Nat.le_self_pow hj.ne' q)) hn
  obtain ⟨rfl, qh⟩ := first_power ql hj pl (by simpa only [pow_one, mul_right_comm] using hn)
  rw [pow_one, pow_one] at hw
  exact exclude hp hq (by omega) pl ph qh hw
