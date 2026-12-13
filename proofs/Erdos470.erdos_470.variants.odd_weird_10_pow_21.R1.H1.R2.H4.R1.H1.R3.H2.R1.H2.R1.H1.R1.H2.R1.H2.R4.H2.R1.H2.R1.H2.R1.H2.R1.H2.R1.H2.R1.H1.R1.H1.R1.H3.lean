import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
A subset-sum interval and a finite exclusion for 3 · 5⁴ · 11

Credit: @para1lel. The primitive abundant reduction comes from the Fang 2022
bound. See also @willdannemann-code, PR 276461, for a neighboring exponent.

The seed 20625 covers [23,16000] and all smaller multiples of 11 except 22.
Since the excess is divisible by 11, the sole obstruction is excess 22.
Then reduction modulo 3 forces both 11² and a repeated cofactor prime q.
For the seven cofactor primes, deficiency after dropping repeated factors
bounds the product of floor((1 + 1/p)^82 p). The size bound gives the
remaining budget, leaving q² and six simple primes. The six are searched
in order of increasing weight. The sigma equation determines q by division.
-/

namespace OddWeirdQuartic
open Finset

private def bits : List ℕ → ℕ
  | [] => 1
  | d :: ds => let b := bits ds; b ||| (b <<< d)

private lemma sum_of_bit {ds : List ℕ} (hd : ds.Nodup) {x : ℕ}
    (h : (bits ds).testBit x = true) :
    ∃ T ⊆ ds.toFinset, ∑ i ∈ T, i = x := by
  induction ds generalizing x with
  | nil =>
    rw [bits, show (1 : ℕ) = 2 ^ 1 - 1 by decide, Nat.testBit_two_pow_sub_one] at h
    have hx : x < 1 := of_decide_eq_true h
    exact ⟨∅, empty_subset _, by simp [show x = 0 by omega]⟩
  | cons d ds ih =>
    rw [List.nodup_cons] at hd
    rw [bits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h with h | ⟨hle, h⟩
    · obtain ⟨T, ht, hs⟩ := ih hd.2 h
      exact ⟨T, ht.trans (subset_insert _ _), hs⟩
    · obtain ⟨T, ht, hs⟩ := ih hd.2 h
      have hnot : d ∉ T := fun h' => hd.1 (List.mem_toFinset.mp (ht h'))
      exact ⟨insert d T, insert_subset_insert d ht, by rw [sum_insert hnot, hs]; omega⟩

private def seed : List ℕ :=
  [1, 3, 5, 11, 15, 25, 33, 55, 75, 125, 165, 275, 375, 625, 825, 1375, 1875,
   4125, 6875]

private lemma bit_interval {a b k x : ℕ} (h : (b >>> a) % 2 ^ k = 2 ^ k - 1)
    (hl : a ≤ x) (hu : x - a < k) : b.testBit x = true := by
  have he : ((b >>> a) % 2 ^ k).testBit (x - a) = (2 ^ k - 1).testBit (x - a) :=
    congrArg (fun n : ℕ => n.testBit (x - a)) h
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    Nat.add_sub_of_le hl, decide_eq_true hu, Bool.true_and] at he
  exact he

private lemma seed_sum (x : ℕ) (hx : x ≤ 16000) (hx' : 23 ≤ x ∨ 3 ∣ x ∨ x = 11) :
    ∃ T ⊆ seed.toFinset, ∑ i ∈ T, i = x := by
  apply sum_of_bit (by decide : seed.Nodup)
  by_cases h : 23 ≤ x
  · have mask : (bits seed >>> 23) % 2 ^ 16000 = 2 ^ 16000 - 1 := by decide +kernel
    exact bit_interval mask h (by omega)
  · have small : bits seed % 2 ^ 23 = 4184955 := by decide +kernel
    have ok : ∀ i : Fin 23, 3 ∣ i.val ∨ i.val = 11 → Nat.testBit 4184955 i.val = true := by decide
    have hb : Nat.testBit (bits seed % 2 ^ 23) x = true := by
      rw [small]
      exact ok ⟨x, by omega⟩ (hx'.resolve_left h)
    rw [Nat.testBit_mod_two_pow, Bool.and_eq_true] at hb
    exact hb.2

private lemma seed_dvd {d : ℕ} (hd : d ∈ seed.toFinset) : d ∣ 20625 ∧ d < 20625 := by
  have h : ∀ d ∈ seed, d ∣ (20625 : ℕ) ∧ d < 20625 := by decide
  exact h d (List.mem_toFinset.mp hd)

private lemma first_crossing {p : ℕ} (hp : 1 < p) (S : Finset ℕ)
    (hs : ∀ q ∈ S, 0 < q ∧ q ≤ 2200) (h : p ≤ 2200 * ∏ q ∈ S, q) :
    ∃ z, z ∣ (∏ q ∈ S, q) ∧ z < p ∧ p ≤ 2200 * z := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_dvd _, hp, by simpa using h⟩
  | @insert q S hq ih =>
    rw [prod_insert hq] at h ⊢
    by_cases hsmall : (∏ r ∈ S, r) < p
    · by_cases hnew : q * (∏ r ∈ S, r) < p
      · exact ⟨_, dvd_refl _, hnew, h⟩
      · exact ⟨_, dvd_mul_left _ _, hsmall, (le_of_not_gt hnew).trans
          (Nat.mul_le_mul_right _ (hs q (mem_insert_self _ _)).2)⟩
    · have hle := le_of_not_gt hsmall
      obtain ⟨z, hz, hzp, hpz⟩ := ih (fun r hr => hs r (mem_insert_of_mem hr)) (by omega)
      exact ⟨z, hz.trans (dvd_mul_left _ _), hzp, hpz⟩

/-- Relate the largest possible prime to the product of the small primes.
Each other prime contributes at least 169 to the combined product. -/
private lemma prime_bound {m p : ℕ} (hm : m < 5 * 10 ^ 16)
    (hc : 7 ≤ m.primeFactors.card) (hr : ∀ r ∈ m.primeFactors, 13 ≤ r)
    (hp : p ∈ m.primeFactors) :
    p ≤ 2200 * ∏ r ∈ m.primeFactors.filter (· ≤ 2200), r := by
  let P := ∏ r ∈ m.primeFactors.filter (· ≤ 2200), r
  let f (q : ℕ) := q * if q ≤ 2200 then q else 1
  have hprod : (∏ r ∈ m.primeFactors, f r) ≤ m * P := by
    unfold f P
    rw [prod_mul_distrib, ← prod_filter]
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.pos_of_ne_zero
      (Nat.mem_primeFactors.mp hp).2.2) (Nat.prod_primeFactors_dvd m))
  have htail : 169 ^ 6 ≤ ∏ r ∈ m.primeFactors.erase p, f r := by
    have hcard : 6 ≤ (m.primeFactors.erase p).card := by
      rw [card_erase_of_mem hp]; omega
    refine (Nat.pow_le_pow_right (by decide : 0 < 169) hcard).trans ?_
    rw [← prod_const]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro q hq
    have hrq := hr q (mem_of_mem_erase hq)
    unfold f
    split
    · exact Nat.mul_le_mul hrq hrq
    · omega
  have hfp : p ≤ f p := by
    have h := hr p hp
    unfold f
    split
    · exact Nat.le_mul_of_pos_right p (by omega)
    · simp
  have h := calc
    p * 169 ^ 6 ≤ f p * ∏ r ∈ m.primeFactors.erase p, f r := Nat.mul_le_mul hfp htail
    _ = ∏ r ∈ m.primeFactors, f r := mul_prod_erase _ _ hp
    _ ≤ m * P := hprod
    _ ≤ 5 * 10 ^ 16 * P := Nat.mul_le_mul_right P hm.le
  change p ≤ 2200 * P
  norm_num at h
  omega

/-- With seven distinct prime factors, the scales can be decreased without
losing a factor greater than 2200. -/
private lemma previous_scale {m t : ℕ} (hm : m < 5 * 10 ^ 16)
    (hc : 7 ≤ m.primeFactors.card) (hr : ∀ r ∈ m.primeFactors, 13 ≤ r)
    (ht : t ∣ m) (ht' : 1 < t) (hm0 : 0 < m) :
    ∃ s, s ∣ m ∧ s < t ∧ t ≤ 2200 * s := by
  let p := t.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpt : p ∣ t := Nat.minFac_dvd _
  obtain ⟨u, hu⟩ := hpt
  have hu' : 0 < u := Nat.pos_of_ne_zero fun he => by rw [he, mul_zero] at hu; omega
  by_cases h : p ≤ 2200
  · refine ⟨u, (dvd_mul_left u p).trans (hu ▸ ht), ?_, ?_⟩
    · simpa only [one_mul, ← hu] using Nat.mul_lt_mul_of_pos_right hp.one_lt hu'
    · exact hu.le.trans (Nat.mul_le_mul_right u h)
  let S := m.primeFactors.filter (· ≤ 2200)
  have hsub : S ⊆ m.primeFactors := filter_subset _ _
  have hprod : (∏ q ∈ S, q) ∣ m :=
    (prod_dvd_prod_of_subset S m.primeFactors (fun x => x) hsub).trans
      (Nat.prod_primeFactors_dvd m)
  have hcop : (∏ q ∈ S, q).Coprime t := by
    rw [Nat.coprime_prod_left_iff]
    intro q hq
    have hq' := (Nat.mem_primeFactors.mp (hsub hq)).1
    apply hq'.coprime_iff_not_dvd.mpr
    intro hd
    have hle : p ≤ q := Nat.minFac_le_of_dvd hq'.one_lt hd
    exact h (hle.trans (mem_filter.mp hq).2)
  have hpm : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp, (dvd_mul_right p u).trans (hu ▸ ht), hm0.ne'⟩
  obtain ⟨z, hz, hzp, hpz⟩ := first_crossing hp.one_lt S
    (fun q hq => ⟨(Nat.mem_primeFactors.mp (hsub hq)).1.pos, (mem_filter.mp hq).2⟩)
    (prime_bound hm hc hr hpm)
  have hut : u ∣ t := hu.symm ▸ dvd_mul_left u p
  refine ⟨z * u, ((hcop.of_dvd_left hz).of_dvd_right hut).mul_dvd_of_dvd_of_dvd
    (hz.trans hprod) (hut.trans ht), ?_, ?_⟩
  · exact (Nat.mul_lt_mul_of_pos_right hzp hu').trans_eq hu.symm
  · rw [← mul_assoc]
    exact hu.le.trans (Nat.mul_le_mul_right u hpz)

/-- A block indexed by `t` cannot meet one from a smaller scale since
its projection onto the prime factors of `m` is exactly `t`. -/
private def supported (m t : ℕ) (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, ∃ a d : ℕ, a ∣ m ∧ a ≤ t ∧ d ∈ seed.toFinset ∧ x = a * d

private lemma scale_cover {m : ℕ} (hm0 : 0 < m) (hm : m < 5 * 10 ^ 16)
    (hc : 7 ≤ m.primeFactors.card) (hr : ∀ r ∈ m.primeFactors, 13 ≤ r)
    (hcop : m.Coprime 20625) (t : ℕ) (ht : t ∣ m)
    (x : ℕ) (hxl : 23 ≤ x) (hx : x ≤ 16000 * t) :
    ∃ S, supported m t S ∧ ∑ d ∈ S, d = x := by
  induction t using Nat.strong_induction_on generalizing x with
  | h t ih =>
    have ht0 : 0 < t := Nat.pos_of_dvd_of_pos ht hm0
    by_cases ht1 : t = 1
    · obtain ⟨S, hs, hsum⟩ := seed_sum x (by omega) (.inl hxl)
      exact ⟨S, fun d hd => ⟨1, d, one_dvd _, ht0, hs hd, (one_mul _).symm⟩, hsum⟩
    obtain ⟨s, hsm, hst, hts⟩ := previous_scale hm hc hr ht (by omega) hm0
    have hs0 : 0 < s := Nat.pos_of_dvd_of_pos hsm hm0
    let q := (x - 23) / t
    let y := 3 * (q / 3)
    have hy : y ≤ q := Nat.mul_div_le _ _
    have hy' : q < y + 3 := by
      have := Nat.div_add_mod q 3
      unfold y
      omega
    have hq : q ≤ 16000 := Nat.div_le_of_le_mul (by rw [mul_comm]; omega)
    obtain ⟨S, hs, hsum⟩ := seed_sum y (hy.trans hq) (.inr (.inl (dvd_mul_right _ _)))
    have hsub : 23 ≤ x - t * y := by
      have := (Nat.mul_le_mul_left t hy).trans (Nat.mul_div_le (x - 23) t)
      omega
    have hupper : x - t * y ≤ 16000 * s := by
      have hlt : x - 23 < t * (q + 1) := Nat.lt_mul_div_succ _ ht0
      have := hlt.trans_le (Nat.mul_le_mul_left t hy')
      rw [mul_add] at this
      omega
    obtain ⟨T, hT, hTsum⟩ := ih s hst hsm _ hsub hupper
    let U := S.image (fun d => t * d)
    have hU : ∀ w ∈ U, ∃ d ∈ seed.toFinset, t * d = w := by
      intro w hw
      obtain ⟨d, hd, he⟩ := mem_image.mp hw
      exact ⟨d, hs hd, he⟩
    have hd : Disjoint T U := by
      refine disjoint_left.mpr ?_
      intro w hw hw'
      obtain ⟨a, d, ham, has, hd, he⟩ := hT w hw
      obtain ⟨e, _, he'⟩ := hU w hw'
      have htd : t ∣ a * d := ⟨e, he.symm.trans he'.symm⟩
      have hta := ((hcop.of_dvd_left ht).of_dvd_right (seed_dvd hd).1).dvd_of_dvd_mul_right htd
      have hle := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos ham hm0) hta
      omega
    refine ⟨T ∪ U, ?_, ?_⟩
    · intro w hw
      rcases mem_union.mp hw with hw | hw
      · obtain ⟨a, d, ham, has, hd, he⟩ := hT w hw
        exact ⟨a, d, ham, has.trans hst.le, hd, he⟩
      · obtain ⟨d, hd, he⟩ := hU w hw
        exact ⟨t, d, ht, le_rfl, hd, he.symm⟩
    · have hu : ∑ i ∈ U, i = t * y := by
        unfold U
        rw [sum_image (fun a _ b _ e => Nat.eq_of_mul_eq_mul_left ht0 e), ← mul_sum, hsum]
      rw [sum_union hd, hTsum, hu]
      omega

open ArithmeticFunction

private lemma sigma_lt {n r : ℕ} (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hr : r ∣ n) (hlt : r < n) : sigma 1 r < 2 * r := by
  have h := hd r (Nat.mem_properDivisors.mpr ⟨hr, hlt⟩)
  unfold Nat.Deficient at h
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

/-- The old divisors of `r` contribute once and every other divisor
contributes eleven times a divisor of `n/11`. -/
private lemma excess_le {n r a : ℕ} (hn : 0 < n)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (he : n = 11 ^ (a + 1) * r) (hcop : Nat.Coprime 11 r) :
    sigma 1 n - 2 * n ≤ 2 * r := by
  have hu : n = 11 * (11 ^ a * r) := by rw [he, pow_succ']; ring
  have hlo : 11 ^ a * r < n := by omega
  have h₁ := sigma_lt hd (show 11 ^ a * r ∣ n from ⟨11, hu.trans (mul_comm _ _)⟩) hlo
  have h₂ := sigma_lt hd (show r ∣ n from ⟨_, he.trans (mul_comm _ _)⟩)
    (lt_of_le_of_lt (Nat.le_of_dvd (by omega : 0 < 11 ^ a * r) (dvd_mul_left _ _)) hlo)
  have hs : sigma 1 n = 11 * sigma 1 (11 ^ a * r) + sigma 1 r := by
    rw [he, isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left (a+1)).gcd_eq_one,
      isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left a).gcd_eq_one,
      sigma_one_apply_prime_pow (by decide : Nat.Prime 11),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 11), sum_range_succ']
    simp only [pow_succ', ← mul_sum, pow_zero]
    ring
  omega

/-- A lower integer approximation to p (1 + 1/p)^82. -/
private def score (p : ℕ) := (p + 1) ^ 82 / p ^ 81

private def candidates : List ℕ :=
  [73, 97, 67, 103, 61, 127, 151, 157, 163, 181, 193, 211, 223, 37, 271, 277, 283,
   313, 31, 331, 337, 367, 397, 421, 433, 457, 463, 487, 523, 541, 547, 577, 601, 607,
   613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883,
   907, 937, 991, 997, 1021, 1051, 13]

private def noRoot (a b : ℕ) : Bool :=
  let q := b / (a - b) + 1
  decide (a * (q * q) + 22 ≠ b * (q * q + q + 1))

/-- Branch on including a prime or skipping it. A lower bound for the remaining
weight prunes a whole suffix of the list at once. -/
private def excludes : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], k, _, a, b => if k = 0 then noRoot a b else true
  | p :: ps, k, w, a, b =>
    if k = 0 then noRoot a b
    else if 541666666666666 < w * score p ^ k then true
    else excludes ps k w a b &&
      excludes ps (k - 1) (w * score p) (a * p) (b * (p + 1))

private lemma classify : ∀ i : Fin 1052, 13 ≤ i.val → ¬ 3 ∣ i.val + 1 → ¬ 5 ∣ i.val + 1 →
    ¬ 11 ∣ i.val + 1 → ¬ 2 ∣ i.val → ¬ 3 ∣ i.val → ¬ 5 ∣ i.val → ¬ 7 ∣ i.val → ¬ 11 ∣ i.val →
    i.val.Prime → i.val ∈ candidates := by decide +kernel

private lemma candidates_ok (p : Fin 1052) (hl : 13 ≤ p.val) (hp : p.val.Prime)
    (h3 : ¬ 3 ∣ p.val + 1) (h5 : ¬ 5 ∣ p.val + 1) (h11 : ¬ 11 ∣ p.val + 1) :
    p.val ∈ candidates := by
  have hn : ∀ r : ℕ, 2 ≤ r → r ≤ 11 → ¬ r ∣ p.val := by
    intro r h₂ h₁₁ hd
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  exact classify p hl h3 h5 h11 (hn 2 (by decide) (by decide)) (hn 3 (by decide) (by decide))
    (hn 5 (by decide) (by decide)) (hn 7 (by decide) (by decide)) (hn 11 (by decide) (by decide)) hp

private lemma candidates_order : candidates.Pairwise (fun p q => score p ≤ score q) := by
  decide +kernel

private lemma excludes_all : excludes candidates 6 1 453750 415492 = true := by
  decide +kernel

/-- A positive root satisfies (q - 1)(a - b) ≤ b < q(a - b). -/
private lemma noRoot_sound {a b q : ℕ} (hb : 22 < b) (hq : 0 < q)
    (h : a * (q * q) + 22 = b * (q * q + q + 1)) (hr : noRoot a b = true) : False := by
  have hab : b ≤ a := by
    by_contra! ha
    have hle := Nat.mul_le_mul_right (q * q) ha.le
    rw [mul_add, mul_add] at h
    omega
  have hd : (a - b) * (q * q) + 22 = b * (q + 1) := by
    rw [Nat.sub_mul, mul_add]
    have hle := Nat.mul_le_mul_right (q * q) hab
    rw [mul_add, mul_add] at h
    omega
  have hu : b < q * (a - b) := by
    by_contra! hlo
    have hmt := Nat.mul_le_mul_right q hlo
    rw [mul_comm q (a - b), mul_assoc] at hmt
    rw [mul_add, mul_one] at hd
    omega
  have hl : (q - 1) * (a - b) ≤ b := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos q)
    rw [mul_right_comm, mul_comm _ (a - b)]
    have hlt : (q - 1) * (q + 1) ≤ q * q := by
      rw [Nat.sub_mul, one_mul, mul_add, mul_one]; omega
    exact (Nat.mul_le_mul_left _ hlt).trans ((Nat.le_add_right _ 22).trans hd.le)
  have he : b / (a - b) + 1 = q := by
    rw [Nat.div_eq_of_lt_le hl (by rwa [Nat.sub_add_cancel hq])]
    omega
  unfold noRoot at hr
  rw [he] at hr
  exact (of_decide_eq_true hr) h

private lemma excludes_sound (L : List ℕ) (k w a b : ℕ)
    (hs : L.Pairwise (fun p q => score p ≤ score q))
    (he : excludes L k w a b = true) (hb : 22 < b)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p ∈ L) (hk : T.card = k)
    (hw : w * (∏ p ∈ T, score p) ≤ 541666666666666)
    (q : ℕ) (hq : 0 < q)
    (heq : (a * (∏ p ∈ T, p)) * (q * q) + 22 =
      (b * (∏ p ∈ T, (p + 1))) * (q * q + q + 1)) : False := by
  induction L generalizing k w a b T with
  | nil =>
    have : T = ∅ := eq_empty_iff_forall_notMem.mpr (fun p hp => List.not_mem_nil (hT p hp))
    subst T
    simp only [card_empty] at hk
    subst k
    simp only [prod_empty, mul_one] at heq
    exact noRoot_sound hb hq heq (by simpa [excludes] using he)
  | cons p ps ih =>
    rcases List.pairwise_cons.mp hs with ⟨hl, hs⟩
    by_cases hz : k = 0
    · have hz' := card_eq_zero.mp (hk.trans hz)
      subst T
      simp only [prod_empty, mul_one] at heq
      exact noRoot_sound hb hq heq (by simpa [excludes, hz] using he)
    have hlo : w * score p ^ k ≤ 541666666666666 := by
      apply le_trans _ hw
      apply Nat.mul_le_mul_left
      rw [← hk, ← prod_const]
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro r hr
      rcases List.mem_cons.mp (hT r hr) with rfl | h
      · exact le_rfl
      · exact hl _ h
    rw [excludes, if_neg hz, if_neg (not_lt_of_ge hlo), Bool.and_eq_true] at he
    by_cases h : p ∈ T
    · refine ih _ _ _ _ hs he.2 ?_ (T.erase p) ?_ ?_ ?_ ?_
      · exact hb.trans_le (Nat.le_mul_of_pos_right b (Nat.succ_pos p))
      · intro r hr
        obtain ⟨hne, hr'⟩ := mem_erase.mp hr
        exact (List.mem_cons.mp (hT _ hr')).resolve_left hne
      · rw [card_erase_of_mem h, hk]
      · rw [mul_assoc, mul_prod_erase T score h]; exact hw
      · rw [mul_assoc a p, mul_prod_erase T (fun x => x) h, mul_assoc b (p + 1),
          mul_prod_erase T (fun x => x + 1) h]
        exact heq
    · refine ih _ _ _ _ hs he.1 hb T ?_ hk hw heq
      intro r hr
      exact (List.mem_cons.mp (hT _ hr)).resolve_left (fun h' => h (h' ▸ hr))

private lemma exceptional_search (T : Finset ℕ) (hcard : T.card = 6)
    (hp : ∀ p ∈ T, Nat.Prime p ∧ 13 ≤ p) (hu : ∀ p ∈ T, p < 1052)
    (hw : (∏ p ∈ T, score p) ≤ 541666666666666) {q : ℕ} (hq : 0 < q)
    (he : (453750 * (∏ p ∈ T, p)) * (q * q) + 22 =
      (415492 * (∏ p ∈ T, (p + 1))) * (q * q + q + 1)) : False := by
  let A := ∏ p ∈ T, p
  let B := ∏ p ∈ T, (p + 1)
  let D := q * q + q + 1
  have h' : 453750 * (A * (q * q)) + 22 = 415492 * (B * D) := by
    rw [← mul_assoc 453750, ← mul_assoc 415492]; exact he
  have h3 : ¬ 3 ∣ B := by
    intro h
    have hdiv := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h D) 415492
    rw [← h'] at hdiv
    exact (by decide : ¬ 3 ∣ 22) ((Nat.dvd_add_right (dvd_mul_of_dvd_left (by decide : 3 ∣ 453750) _)).mp hdiv)
  have h5 : ¬ 5 ∣ B := by
    intro h
    have hdiv := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h D) 415492
    rw [← h'] at hdiv
    exact (by decide : ¬ 5 ∣ 22) ((Nat.dvd_add_right (dvd_mul_of_dvd_left (by decide : 5 ∣ 453750) _)).mp hdiv)
  have h11 : ¬ 11 ∣ B := by
    intro h
    have hdiv : 121 ∣ 415492 * (B * D) :=
      Nat.mul_dvd_mul (by decide : 11 ∣ 415492) (dvd_mul_of_dvd_left h D)
    rw [← h'] at hdiv
    exact (by decide : ¬ 121 ∣ 22) ((Nat.dvd_add_right (dvd_mul_of_dvd_left (by decide : 121 ∣ 453750) _)).mp hdiv)
  have hsubset : ∀ r ∈ T, r ∈ candidates := by
    intro r hr
    have hrd := dvd_prod_of_mem (fun p : ℕ => p + 1) hr
    exact candidates_ok ⟨r, hu r hr⟩ (hp r hr).2 (hp r hr).1
      (fun h => h3 (h.trans hrd)) (fun h => h5 (h.trans hrd)) (fun h => h11 (h.trans hrd))
  exact excludes_sound candidates 6 1 453750 415492 candidates_order excludes_all
    (by decide) T hsubset hcard (by rwa [one_mul]) q hq he

private lemma score_self {p : ℕ} (hp : 0 < p) : p ≤ score p := by
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < p ^ 81)).mpr
  rw [← pow_succ']
  exact Nat.pow_le_pow_left (Nat.le_succ p) _

private lemma score_min {p : ℕ} (hp : 0 < p) : 220 ≤ score p ∧ 12000 ≤ p * score p := by
  by_cases h : p < 220
  · have hfin : ∀ q : Fin 220, 0 < q.val → 220 ≤ score q.val ∧ 12000 ≤ q.val * score q.val :=
      by decide +kernel
    exact hfin ⟨p, h⟩ hp
  have hle := le_of_not_gt h
  exact ⟨hle.trans (score_self hp), (by decide : 12000 ≤ 220 * 220).trans
    (Nat.mul_le_mul hle (hle.trans (score_self hp)))⟩

private lemma score_le (p : ℕ) : score p * p ^ 82 ≤ p * (p + 1) ^ 82 := by
  rw [pow_succ p, ← mul_assoc, mul_comm _ p]
  exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

private lemma score_product (R : Finset ℕ) :
    (∏ p ∈ R, score p) * (∏ p ∈ R, p) ^ 82 ≤
      (∏ p ∈ R, p) * (∏ p ∈ R, (p + 1)) ^ 82 := by
  rw [← prod_pow, ← prod_pow, ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p _ => score_le p)

/-- Use the size constraint on uA and deficiency on the base times A. -/
private lemma bound_numeric {u A B W : ℕ} (ha : 0 < A) (hu : u * A ≤ 4410000000000000)
    (hb : 415492 * B ≤ 453750 * A) (hw : W * A ^ 82 ≤ A * B ^ 82) :
    u * W ≤ 6500000000000000000 := by
  have hb' : 1000 * B ≤ 1093 * A := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < A ^ 82 * 1000 ^ 82 by positivity)
  calc
    _ = u * (W * A ^ 82) * 1000 ^ 82 := by ac_rfl
    _ ≤ u * (A * B ^ 82) * 1000 ^ 82 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw)
    _ = (u * A) * (1000 * B) ^ 82 := by rw [mul_pow]; ac_rfl
    _ ≤ 4410000000000000 * (1093 * A) ^ 82 := Nat.mul_le_mul hu (Nat.pow_le_pow_left hb' _)
    _ = (4410000000000000 * 1093 ^ 82) * A ^ 82 := by rw [mul_pow, mul_assoc]
    _ ≤ (6500000000000000000 * 1000 ^ 82) * A ^ 82 := Nat.mul_le_mul_right _ (by decide +kernel)
    _ = _ := by ac_rfl

private lemma bound_scores {v q : ℕ} (T : Finset ℕ) (hc : T.card = 6)
    (hpos : ∀ p ∈ T, 0 < p) (hq : 0 < q) (hv : 0 < v)
    (h : v * (q * score q) * (∏ p ∈ T, score p) ≤ 6500000000000000000) :
    v ≤ 4 ∧ (∏ p ∈ T, score p) ≤ 541666666666666 ∧ ∀ p ∈ T, p < 1052 := by
  have hmin : 12000 ≤ v * (q * score q) := (score_min hq).2.trans (Nat.le_mul_of_pos_left _ hv)
  have hsum := (Nat.mul_le_mul_right _ hmin).trans h
  have htotal : (∏ p ∈ T, score p) ≤ 541666666666666 := by omega
  have hlo (S : Finset ℕ) (hs : S ⊆ T) : 220 ^ S.card ≤ ∏ p ∈ S, score p := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (score_min (hpos p (hs hp))).1)
  have hcard := hlo T Subset.rfl
  rw [hc] at hcard
  have hvb := (Nat.mul_le_mul (Nat.mul_le_mul_left v (score_min hq).2) hcard).trans h
  refine ⟨by norm_num at hvb; omega, htotal, ?_⟩
  intro p hp
  have hr := hlo (T.erase p) (erase_subset _ _)
  rw [card_erase_of_mem hp, hc] at hr
  have hle := Nat.mul_le_mul (score_self (hpos p hp)) hr
  rw [mul_prod_erase _ score hp] at hle
  norm_num at hle
  omega

private lemma sigma_product (R : Finset ℕ) (hp : ∀ q ∈ R, Nat.Prime q) :
    sigma 1 (∏ q ∈ R, q) = ∏ q ∈ R, (q + 1) := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert p R hpR ih =>
    have hpp := hp p (mem_insert_self _ _)
    have hpr := fun q hq => hp q (mem_insert_of_mem hq)
    have hc : Nat.Coprime (∏ q ∈ R, q) p := by
      rw [Nat.coprime_prod_left_iff]
      intro q hq
      apply (hpr q hq).coprime_iff_not_dvd.mpr
      intro hd
      exact hpR (((Nat.prime_dvd_prime_iff_eq (hpr q hq) hpp).mp hd) ▸ hq)
    have hs : sigma 1 p = p + 1 := by
      conv_lhs => rw [← pow_one p]
      rw [sigma_one_apply_prime_pow hpp]
      simp [sum_range_succ, Nat.add_comm]
    rw [prod_insert hpR, prod_insert hpR,
      isMultiplicative_sigma.map_mul_of_coprime hc.symm.gcd_eq_one, hs, ih hpr]

private lemma sigma_small : sigma 1 1875 = 3124 := by
  rw [show (1875 : ℕ) = 3 ^ 1 * 5 ^ 4 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.gcd (3 ^ 1) (5 ^ 4) = 1),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
  decide

private lemma sigma_big : sigma 1 226875 = 415492 := by
  rw [show (226875 : ℕ) = 1875 * 11 ^ 2 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.gcd 1875 (11 ^ 2) = 1),
      sigma_small, sigma_one_apply_prime_pow (by decide : Nat.Prime 11)]
  decide

private lemma sigma_eleven_residue (k : ℕ) : sigma 1 (11 ^ k) % 3 ≤ 1 := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 11)]
  induction k with
  | zero => decide
  | succ k ih =>
    rw [sum_range_succ']
    simp only [pow_succ', ← mul_sum, pow_zero]
    omega

private lemma seven_squarefree {m : ℕ} (hs : Squarefree m)
    (hc : m.primeFactors.card = 7) (h3 : ¬ 3 ∣ m) (hσ : ¬ 3 ∣ sigma 1 m) :
    sigma 1 m % 3 = 2 := by
  have hp : ∀ q ∈ m.primeFactors, Nat.Prime q := fun _ h => (Nat.mem_primeFactors.mp h).1
  have he : sigma 1 m = ∏ q ∈ m.primeFactors, (q + 1) := by
    convert sigma_product m.primeFactors hp using 2
    exact (Nat.prod_primeFactors_of_squarefree hs).symm
  rw [he] at hσ ⊢
  have hmod : ∀ q ∈ m.primeFactors, (q + 1) % 3 = 2 := by
    intro q hq
    have hn : ¬ 3 ∣ q := fun h => h3 (h.trans (Nat.mem_primeFactors.mp hq).2.1)
    have hn' : ¬ 3 ∣ q + 1 := fun h => hσ (h.trans (dvd_prod_of_mem (fun q : ℕ => q + 1) hq))
    omega
  rw [prod_nat_mod, prod_congr rfl hmod, prod_const, hc]
  decide

/-- In the squarefree case the seven cofactor primes all equal 1 modulo 3.
Their sigma product equals 2 modulo 3, incompatible with excess 22. -/
private lemma repeated {n m a : ℕ} (he : n = 11 ^ (a + 1) * (1875 * m))
    (hcop : Nat.Coprime 11 (1875 * m)) (hc : m.primeFactors.card = 7)
    (hcop' : m.Coprime 20625) (h3 : 3 ∣ n) (hex : sigma 1 n = 2 * n + 22) :
    1 ≤ a ∧ ∃ q : ℕ, q.Prime ∧ q * q ∣ m := by
  have hmod : sigma 1 n % 3 = 1 := by omega
  have hm : Nat.Coprime 1875 m := hcop'.symm.of_dvd_left (by decide)
  rw [he, isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left _).gcd_eq_one,
    isMultiplicative_sigma.map_mul_of_coprime hm.gcd_eq_one, sigma_small] at hmod
  have ha : 1 ≤ a := by
    by_contra! hl
    have h11 : sigma 1 (11 ^ (0 + 1)) = 12 := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 11)]; decide
    rw [show a = 0 by omega, h11] at hmod
    omega
  refine ⟨ha, ?_⟩
  by_contra! hq
  have hs := Nat.squarefree_iff_prime_squarefree.mpr hq
  have h3m := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mp
    (hcop'.symm.of_dvd_left (by decide : 3 ∣ 20625))
  have hσ : ¬ 3 ∣ sigma 1 m := by
    intro h
    have hdiv := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h 3124) (sigma 1 (11 ^ (a + 1)))
    omega
  have h2 := seven_squarefree hs hc h3m hσ
  rw [Nat.mul_mod, Nat.mul_mod 3124, h2] at hmod
  have hb := sigma_eleven_residue (a + 1)
  norm_num at hmod
  omega

private lemma sigma_product_square {q : ℕ} (hq : q.Prime) (T : Finset ℕ)
    (hp : ∀ p ∈ T, Nat.Prime p) (hqT : q ∉ T)
    (hcop : Nat.Coprime 226875 (q * q * (∏ p ∈ T, p))) :
    sigma 1 (226875 * (q * q * (∏ p ∈ T, p))) =
      (415492 * (∏ p ∈ T, (p + 1))) * (q * q + q + 1) := by
  have hc : (∏ p ∈ T, p).Coprime q := by
    rw [Nat.coprime_prod_left_iff]
    intro p hpT
    exact (Nat.coprime_primes (hp p hpT) hq).mpr (fun h => hqT (h ▸ hpT))
  have he : sigma 1 (q * q) = q * q + q + 1 := by
    rw [← sq, sigma_one_apply_prime_pow hq]
    simp [sum_range_succ]
    ring
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop.gcd_eq_one, sigma_big,
    isMultiplicative_sigma.map_mul_of_coprime (hc.symm.mul_left hc.symm).gcd_eq_one,
    sigma_product T hp, he]
  ac_rfl

/-- The residual factor v is at most four, hence trivial by oddness and 9 ∤ n. -/
private lemma exceptional_bound {n v q : ℕ} (hn : n < 10 ^ 21) (ho : Odd n) (h9 : ¬ 9 ∣ n)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) (hp : q.Prime)
    (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Prime p ∧ 13 ≤ p) (hqT : q ∉ T) (hc : T.card = 6)
    (hcop : Nat.Coprime 226875 (q * q * (∏ p ∈ T, p)))
    (he : n = 226875 * (q * q * (∏ p ∈ T, p)) * v)
    (hex : sigma 1 n = 2 * n + 22) : False := by
  let R := insert q T
  let A := ∏ p ∈ R, p
  have hpr : ∀ p ∈ R, Nat.Prime p := by
    intro p hpR
    rcases mem_insert.mp hpR with rfl | h
    · exact hp
    · exact (hT p h).1
  have hA : A = q * ∏ p ∈ T, p := prod_insert hqT
  have ha : 0 < A := prod_pos (fun p hpR => (hpr p hpR).pos)
  have he' : n = 226875 * A * (v * q) := by rw [he, hA]; ac_rfl
  have hv := Nat.pos_of_dvd_of_pos (show v ∣ n from ⟨_, he.trans (mul_comm _ _)⟩) ho.pos
  have hdiv : 226875 * A ∣ n := ⟨_, he'⟩
  have hlt : 226875 * A < n := by
    have hqv := hp.one_lt.trans_le (Nat.le_mul_of_pos_left q hv)
    have h := Nat.mul_lt_mul_of_pos_left hqv (show 0 < 226875 * A by positivity)
    exact (by simpa only [mul_one] using h : 226875 * A < 226875 * A * (v * q)).trans_eq he'.symm
  have hσ := sigma_lt hd hdiv hlt
  have hcA : Nat.Coprime 226875 A := hcop.of_dvd_right (by
    rw [hA, mul_assoc]; exact dvd_mul_left _ _)
  rw [isMultiplicative_sigma.map_mul_of_coprime hcA.gcd_eq_one, sigma_big,
    show sigma 1 A = _ from sigma_product R hpr, ← mul_assoc] at hσ
  have hub : v * q * A ≤ 4410000000000000 := by
    have hu : 226875 * (v * q * A) < 10 ^ 21 := by
      rw [mul_comm (v * q), ← mul_assoc, ← he']
      exact hn
    clear * - hu
    norm_num at hu
    omega
  have hsc := bound_numeric ha hub hσ.le (score_product R)
  unfold R at hsc
  rw [prod_insert hqT, ← mul_assoc, mul_assoc v q] at hsc
  obtain ⟨hv4, hw, hu⟩ := bound_scores T hc (fun p h => (hT p h).1.pos) hp.pos hv hsc
  have hv1 : v = 1 := by
    have h₂ : ¬ 2 ∣ v := fun h => ho.not_two_dvd_nat (h.trans ⟨_, he.trans (mul_comm _ _)⟩)
    have h₃ : ¬ 3 ∣ v := fun h => h9 ((show 9 ∣ 226875 * (q * q * (∏ p ∈ T, p)) * v from
      Nat.mul_dvd_mul (dvd_mul_of_dvd_left (by decide : 3 ∣ 226875) _) h).trans (dvd_of_eq he.symm))
    clear * - hv4 hv h₂ h₃
    omega
  rw [hv1, mul_one] at he
  apply exceptional_search T hc hT hu hw hp.pos
  rw [he, sigma_product_square hp T (fun p h => (hT p h).1) hqT hcop] at hex
  rw [hex]
  congr 1
  ring

private lemma rule_out_22 {n m a : ℕ} (hn : n < 10 ^ 21) (ho : Odd n) (h9 : ¬ 9 ∣ n)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) (h3 : 3 ∣ n)
    (he : n = 11 ^ (a + 1) * (1875 * m)) (hm0 : 0 < m)
    (hcop : Nat.Coprime 11 (1875 * m)) (hcop' : m.Coprime 20625)
    (hc : m.primeFactors.card = 7) (hr : ∀ p ∈ m.primeFactors, 13 ≤ p)
    (hex : sigma 1 n = 2 * n + 22) : False := by
  obtain ⟨ha, q, hp, hq⟩ := repeated he hcop hc hcop' h3 hex
  have hqm := (dvd_mul_right q q).trans hq
  have hqR := Nat.mem_primeFactors.mpr ⟨hp, hqm, hm0.ne'⟩
  let T := m.primeFactors.erase q
  have hT : ∀ p ∈ T, p.Prime ∧ 13 ≤ p := by
    intro p h
    have hf := mem_of_mem_erase h
    exact ⟨(Nat.mem_primeFactors.mp hf).1, hr p hf⟩
  have ht : (∏ p ∈ T, p) ∣ m := (prod_dvd_prod_of_subset T m.primeFactors (fun r => r)
    (erase_subset _ _)).trans (Nat.prod_primeFactors_dvd m)
  have hqc : (∏ p ∈ T, p).Coprime q := by
    rw [Nat.coprime_prod_left_iff]
    exact fun p h => (Nat.coprime_primes (hT p h).1 hp).mpr (mem_erase.mp h).1
  have hab := (hqc.symm.mul_left hqc.symm).mul_dvd_of_dvd_of_dvd hq ht
  have hbig : Nat.Coprime 226875 (q * q * (∏ p ∈ T, p)) := by
    have hf := hcop'.symm.of_dvd_right hab
    exact hf.mul_left (hf.of_dvd_left (by decide : 11 ∣ 20625))
  obtain ⟨u, hu⟩ := hab
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
  refine exceptional_bound hn ho h9 hd hp T hT (notMem_erase _ _) ?_ hbig
    (v := 11 ^ b * u) ?_ hex
  · unfold T; rw [card_erase_of_mem hqR, hc]
  · rw [he, hu, hb, pow_succ, pow_succ]
    ring

private lemma eleven_dvd_sigma {n m a : ℕ} (he : n = 11 ^ (a + 1) * (1875 * m))
    (hcop : Nat.Coprime 11 (1875 * m)) (hcop' : m.Coprime 20625) :
    11 ∣ sigma 1 n := by
  have hm : Nat.Coprime 1875 m := hcop'.symm.of_dvd_left (by decide)
  rw [he, isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left _).gcd_eq_one,
    isMultiplicative_sigma.map_mul_of_coprime hm.gcd_eq_one, sigma_small]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide) _) _

private lemma many_primes {n m a : ℕ} (hm : 0 < m)
    (he : n = 11 ^ (a + 1) * (1875 * m)) (hc : n.primeFactors.card = 10)
    (hr : ∀ p ∈ m.primeFactors, 13 ≤ p) : m.primeFactors.card = 7 := by
  have hsub : n.primeFactors = ({3, 5, 11} : Finset ℕ) ∪ m.primeFactors := by
    rw [he, Nat.primeFactors_mul (by positivity) (by positivity),
        Nat.primeFactors_pow _ (by omega), (by decide : Nat.Prime 11).primeFactors,
        Nat.primeFactors_mul (by decide) hm.ne',
        show (1875 : ℕ).primeFactors = {3, 5} by
          rw [show (1875 : ℕ) = 3 * 5 ^ 4 by decide, Nat.primeFactors_mul (by decide) (by decide),
            Nat.primeFactors_pow _ (by decide), (by decide : Nat.Prime 5).primeFactors,
            (by decide : Nat.Prime 3).primeFactors]
          decide]
    ext p
    simp only [mem_union, mem_insert, mem_singleton]
    tauto
  have hdis : Disjoint ({3, 5, 11} : Finset ℕ) m.primeFactors := by
    refine disjoint_left.mpr ?_
    intro p hp hpm
    have := hr p hpm
    simp only [mem_insert, mem_singleton] at hp
    omega
  rw [hsub, card_union_of_disjoint hdis, show ({3, 5, 11} : Finset ℕ).card = 3 by decide] at hc
  omega

private lemma finish {n m : ℕ} (hn : 0 < n) (ha : n.Abundant) (hm0 : 0 < m)
    (hm : m < 5 * 10 ^ 16) (hc : 7 ≤ m.primeFactors.card)
    (hr : ∀ r ∈ m.primeFactors, 13 ≤ r) (hcop : m.Coprime 20625)
    (hdvd : m * 20625 ∣ n) (he : sigma 1 n - 2 * n ≤ 16000 * m)
    (he11 : 11 ∣ sigma 1 n - 2 * n) (hne : sigma 1 n - 2 * n ≠ 22) : n.Pseudoperfect := by
  let E := sigma 1 n - 2 * n
  obtain ⟨T, ht, hsum⟩ : ∃ T, supported m m T ∧ ∑ d ∈ T, d = E := by
    by_cases hl : 23 ≤ E
    · exact scale_cover hm0 hm hc hr hcop m (dvd_refl _) E hl he
    have hs : E = 0 ∨ E = 11 := by change 11 ∣ E at he11; change E ≠ 22 at hne; omega
    obtain ⟨T, ht, hsum⟩ := seed_sum E (by omega) (.inr (by omega))
    exact ⟨T, fun d hd => ⟨1, d, one_dvd _, hm0, ht hd, (one_mul _).symm⟩, hsum⟩
  have hsub : T ⊆ n.properDivisors := by
    intro x hx
    obtain ⟨a, d, ham, hle, hd, rfl⟩ := ht x hx
    obtain ⟨hdvd', hlt⟩ := seed_dvd hd
    exact Nat.mem_properDivisors.mpr ⟨(Nat.mul_dvd_mul ham hdvd').trans hdvd,
      (Nat.mul_lt_mul_of_pos_left hlt (Nat.pos_of_dvd_of_pos ham hm0)).trans_le
        ((Nat.mul_le_mul_right _ hle).trans (Nat.le_of_dvd hn hdvd))⟩
  refine ⟨hn, n.properDivisors \ T, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun d : ℕ => d) hsub
  unfold E at hsum
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
  unfold Nat.Abundant at ha
  omega

end OddWeirdQuartic

open OddWeirdQuartic

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro n hn ho ha hd h3 hc h9 _ h7 _ _ h11 h5
  have hn0 := ho.pos
  have hp : Nat.Prime 11 := by decide
  have hc11 := Nat.coprime_ordCompl hp hn0.ne'
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self n 11
  obtain ⟨a, ha11⟩ := Nat.exists_eq_succ_of_ne_zero
    (hp.factorization_pos_of_dvd hn0.ne' h11).ne'
  rw [ha11] at hc11 hsplit
  have h625 : 625 ∣ n := by
    have h := Nat.ordProj_dvd n 5
    rw [h5] at h
    exact h
  have h1875 : 1875 ∣ n :=
    (by decide : Nat.Coprime 3 625).mul_dvd_of_dvd_of_dvd h3 h625
  have hbase : 1875 ∣ n / 11 ^ (a + 1) := by
    apply ((by decide : Nat.Coprime 11 1875).pow_left (a + 1)).symm.dvd_of_dvd_mul_left
    rw [hsplit]
    exact h1875
  obtain ⟨m, hm⟩ := hbase
  rw [hm] at hc11 hsplit
  have he : n = 11 ^ (a + 1) * (1875 * m) := hsplit.symm
  have hdiv : 1875 * m ∣ n := ⟨_, he.trans (mul_comm _ _)⟩
  have hm0 := Nat.pos_of_dvd_of_pos ((dvd_mul_left m 1875).trans hdiv) hn0
  have hdvd : m * 20625 ∣ n := by
    refine ⟨11 ^ a, ?_⟩
    rw [he, pow_succ]
    ring
  have hmb : m < 5 * 10 ^ 16 := by
    have hlt := (Nat.le_of_dvd hn0 hdvd).trans_lt hn
    clear * - hlt
    norm_num at hlt ⊢
    omega
  have h3m : ¬ 3 ∣ m := fun h => h9
    ((show 9 ∣ 1875 * m from Nat.mul_dvd_mul (by decide : 3 ∣ 1875) h).trans hdiv)
  have h5m : ¬ 5 ∣ m := by
    intro h
    have hpow : 5 ^ 5 ∣ n := (Nat.mul_dvd_mul (by decide : 625 ∣ 1875) h).trans hdiv
    have hle := ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hn0.ne').mp hpow
    rw [h5] at hle
    exact (by decide : ¬ 5 ≤ 4) hle
  have h11m := hc11.of_dvd_right (dvd_mul_left m 1875)
  have hcop : m.Coprime 20625 :=
    ((((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3m).mul_left
      (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5m).pow_left 4)).mul_left h11m).symm
  have hr : ∀ r ∈ m.primeFactors, 13 ≤ r := by
    intro r h
    obtain ⟨hp', hrm, _⟩ := Nat.mem_primeFactors.mp h
    have hrn := hrm.trans ((dvd_mul_left m 1875).trans hdiv)
    have h11' := hp.coprime_iff_not_dvd.mp h11m
    by_contra! hl
    have small : ∀ i : Fin 13, i.val.Prime →
        i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 7 ∨ i.val = 11 := by decide
    have hcases : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 11 := small ⟨r, hl⟩ hp'
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact ho.not_two_dvd_nat hrn
    · exact h3m hrm
    · exact h5m hrm
    · exact h7 hrn
    · exact h11' hrm
  have hcard := many_primes hm0 he hc hr
  refine finish hn0 ha hm0 hmb hcard.ge hr hcop hdvd ?_ ?_ ?_
  · exact (excess_le hn0 hd he hc11).trans (by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right m (by decide))
  · exact Nat.dvd_sub (eleven_dvd_sigma he hc11 hcop) (dvd_mul_of_dvd_right h11 _)
  · intro h22
    apply rule_out_22 hn ho h9 hd h3 he hm0 hc11 hcop hcard hr
    clear * - h22
    omega
