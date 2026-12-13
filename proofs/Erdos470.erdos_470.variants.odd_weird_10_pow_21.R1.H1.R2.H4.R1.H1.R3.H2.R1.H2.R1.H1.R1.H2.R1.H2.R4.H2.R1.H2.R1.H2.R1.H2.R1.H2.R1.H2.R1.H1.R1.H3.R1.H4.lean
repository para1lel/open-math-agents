import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-
A bound for primitive abundant multiples of 3 · 5⁵ · 17

Credit: @para1lel. The primitive abundant reduction comes from the Fang 2022
bound. See also @willdannemann-code, PR 276461, for neighboring cases.

For n with at least 8 + k distinct prime factors, the proof applies below
10²¹ · 2800ᵏ. There are no exclusions on 7, 11 or 17. After taking out the
seed 159375 and all remaining powers of 17, use divisors of the cofactor as
scales for disjoint blocks of seed divisors. Their ratios are bounded by
19000 using deficiency and the inequality

    2800 q⁴⁰ ≤ q (if q ≤ 19000 then q else 1) (q+1)⁴⁰.

Every target up to 120000 can be approximated from below by seed divisors
within five units. The small residue class of the excess is covered exactly.
-/

namespace OddWeirdSeventeen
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
  [1, 3, 5, 15, 17, 25, 51, 75, 85, 125, 255, 375, 425, 625, 1275, 1875, 2125,
   3125, 6375, 9375, 10625, 31875, 53125]

private lemma bit_interval {a b k x : ℕ} (h : (b >>> a) % 2 ^ k = 2 ^ k - 1)
    (hl : a ≤ x) (hu : x - a < k) : b.testBit x = true := by
  have he : ((b >>> a) % 2 ^ k).testBit (x - a) = (2 ^ k - 1).testBit (x - a) :=
    congrArg (fun n : ℕ => n.testBit (x - a)) h
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    Nat.add_sub_of_le hl, decide_eq_true hu, Bool.true_and] at he
  exact he

private lemma seed_sum (x : ℕ) (hx : x ≤ 120000) (hx' : 65 ≤ x ∨ x % 12 = 6) :
    ∃ T ⊆ seed.toFinset, ∑ i ∈ T, i = x := by
  apply sum_of_bit (by decide : seed.Nodup)
  by_cases h : 65 ≤ x
  · have mask : (bits seed >>> 65) % 2 ^ 120000 = 2 ^ 120000 - 1 := by decide +kernel
    exact bit_interval mask h (by omega)
  · have small : bits seed % 2 ^ 65 = 18437736324564747131 := by decide +kernel
    have ok : ∀ i : Fin 65, i.val % 12 = 6 →
        Nat.testBit 18437736324564747131 i.val = true := by decide
    have hb : Nat.testBit (bits seed % 2 ^ 65) x = true := by
      rw [small]
      exact ok ⟨x, by omega⟩ (hx'.resolve_left h)
    rw [Nat.testBit_mod_two_pow, Bool.and_eq_true] at hb
    exact hb.2

/-- Below the interval one can still approximate from below within five units. -/
private lemma near_seed (q : ℕ) (hq : q ≤ 120000) :
    ∃ y, y ≤ q ∧ q < y + 6 ∧ ∃ T ⊆ seed.toFinset, ∑ i ∈ T, i = y := by
  by_cases h : 65 ≤ q
  · exact ⟨q, le_rfl, by omega, seed_sum q hq (.inl h)⟩
  have small : bits seed % 2 ^ 65 = 18437736324564747131 := by decide +kernel
  have ok : ∀ i : Fin 65, ∃ j : Fin 6,
      Nat.testBit 18437736324564747131 (i.val - j.val) = true := by decide +kernel
  obtain ⟨j, hb⟩ := ok ⟨q, by omega⟩
  refine ⟨q - j.val, Nat.sub_le _ _, by omega, sum_of_bit (by decide : seed.Nodup) ?_⟩
  rw [← small, Nat.testBit_mod_two_pow, Bool.and_eq_true] at hb
  exact hb.2

private lemma seed_dvd {d : ℕ} (hd : d ∈ seed.toFinset) : d ∣ 159375 ∧ d < 159375 := by
  have h : ∀ d ∈ seed, d ∣ (159375 : ℕ) ∧ d < 159375 := by decide
  exact h d (List.mem_toFinset.mp hd)

private lemma first_crossing {p : ℕ} (hp : 1 < p) (S : Finset ℕ)
    (hs : ∀ q ∈ S, 0 < q ∧ q ≤ 19000) (h : p ≤ 19000 * ∏ q ∈ S, q) :
    ∃ z, z ∣ (∏ q ∈ S, q) ∧ z < p ∧ p ≤ 19000 * z := by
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

open ArithmeticFunction

private def weight (q : ℕ) := q * if q ≤ 19000 then q else 1

/-- This polynomial estimate is only needed up to 52. Above that the
weight on its own is at least 2800. -/
private lemma weight_bound (q : ℕ) : 2800 * q ^ 40 ≤ weight q * (q + 1) ^ 40 := by
  by_cases h : q < 53
  · have small : ∀ i : Fin 53,
        2800 * i.val ^ 40 ≤ weight i.val * (i.val + 1) ^ 40 := by decide +kernel
    exact small ⟨q, h⟩
  have hw : 2800 ≤ weight q := by
    unfold weight
    split
    · exact (show 2800 ≤ 53 * 53 by decide).trans
        (Nat.mul_le_mul (le_of_not_gt h) (le_of_not_gt h))
    · omega
  exact Nat.mul_le_mul hw (Nat.pow_le_pow_left (Nat.le_succ _) _)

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

/-- The deficiency constraint strengthens the size bound. It rules out
having the remaining primes all near the minimum of the weight. -/
private lemma product_estimate {k : ℕ} (R : Finset ℕ) (hp : ∀ q ∈ R, Nat.Prime q)
    (hc : 4 + k ≤ R.card)
    (hd : 281232 * (∏ q ∈ R, (q + 1)) ≤ 318750 * (∏ q ∈ R, q)) :
    400000000000 * 2800 ^ k ≤ ∏ q ∈ R, weight q := by
  let A := ∏ q ∈ R, q
  let B := ∏ q ∈ R, (q + 1)
  let F := ∏ q ∈ R, weight q
  have hw : 2800 ^ (4 + k) * A ^ 40 ≤ F * B ^ 40 := by
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2800) hc)).trans ?_
    unfold A B F
    rw [← prod_const, ← prod_pow, ← prod_pow, ← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun q _ => weight_bound q)
  have ha : 0 < A := prod_pos (fun q hq => (hp q hq).pos)
  have h : 0 < 318750 ^ 40 * A ^ 40 := by positivity
  apply Nat.le_of_mul_le_mul_right _ h
  calc
    _ = (400000000000 * 318750 ^ 40) * (2800 ^ k * A ^ 40) := by ac_rfl
    _ ≤ (2800 ^ 4 * 281232 ^ 40) * (2800 ^ k * A ^ 40) :=
        Nat.mul_le_mul_right _ (by decide +kernel)
    _ = 281232 ^ 40 * (2800 ^ (4 + k) * A ^ 40) := by rw [pow_add]; ac_rfl
    _ ≤ 281232 ^ 40 * (F * B ^ 40) := Nat.mul_le_mul_left _ hw
    _ = F * (281232 * B) ^ 40 := by rw [mul_pow]; ac_rfl
    _ ≤ F * (318750 * A) ^ 40 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _)
    _ = _ := by rw [mul_pow]

private lemma sigma_lt {n r : ℕ} (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hr : r ∣ n) (hlt : r < n) : sigma 1 r < 2 * r := by
  have h := hd r (Nat.mem_properDivisors.mpr ⟨hr, hlt⟩)
  unfold Nat.Deficient at h
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma sigma_seed : sigma 1 159375 = 281232 := by
  rw [show (159375 : ℕ) = 9375 * 17 ^ 1 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.gcd 9375 (17 ^ 1) = 1),
      show (9375 : ℕ) = 3 ^ 1 * 5 ^ 5 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.gcd (3 ^ 1) (5 ^ 5) = 1),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 17)]
  decide

/-- If the smallest factors were too small to bridge a gap, deleting one
prime would leave a non-deficient proper divisor. -/
private lemma prime_bound {n m k p : ℕ} (hn : 0 < n)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) (hsize : n < 10 ^ 21 * 2800 ^ k)
    (hc : 5 + k ≤ m.primeFactors.card) (hcop : m.Coprime 159375) (hdvd : m * 159375 ∣ n)
    (hp : p ∈ m.primeFactors) : p ≤ 19000 * ∏ r ∈ m.primeFactors.filter (· ≤ 19000), r := by
  let R := m.primeFactors.erase p
  let A := ∏ q ∈ R, q
  let P := ∏ r ∈ m.primeFactors.filter (· ≤ 19000), r
  have hpr : ∀ q ∈ R, Nat.Prime q := fun q hq => (Nat.mem_primeFactors.mp (mem_of_mem_erase hq)).1
  have ha : 0 < A := prod_pos (fun q hq => (hpr q hq).pos)
  have hpa : p * A ∣ m := by
    unfold A R
    rw [mul_prod_erase _ (fun x : ℕ => x) hp]
    exact Nat.prod_primeFactors_dvd m
  have ham := (dvd_mul_left A p).trans hpa
  have hlt : 159375 * A < n := by
    have hone := (Nat.mem_primeFactors.mp hp).1.one_lt
    have hlt' : A < p * A := by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hone ha
    have hm0 := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2
    rw [mul_comm]
    exact (Nat.mul_lt_mul_of_pos_right (hlt'.trans_le (Nat.le_of_dvd hm0 hpa))
      (by decide : 0 < 159375)).trans_le (Nat.le_of_dvd hn hdvd)
  have hσ : 281232 * (∏ q ∈ R, (q + 1)) ≤ 318750 * A := by
    have hs := sigma_lt hd (show 159375 * A ∣ n from
      (mul_comm A 159375) ▸ (Nat.mul_dvd_mul ham (dvd_refl 159375)).trans hdvd) hlt
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.of_dvd_left ham).symm.gcd_eq_one,
      sigma_seed, show sigma 1 A = _ from sigma_product R hpr, ← mul_assoc] at hs
    exact hs.le
  have hcard : 4 + k ≤ R.card := by
    unfold R
    rw [card_erase_of_mem hp]
    omega
  have htail := product_estimate R hpr hcard hσ
  have hprod : (∏ r ∈ m.primeFactors, weight r) ≤ m * P := by
    unfold weight P
    rw [prod_mul_distrib, ← prod_filter]
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.pos_of_ne_zero
      (Nat.mem_primeFactors.mp hp).2.2) (Nat.prod_primeFactors_dvd m))
  have hfp : p ≤ weight p := by
    have := (Nat.mem_primeFactors.mp hp).1.pos
    unfold weight
    split
    · exact Nat.le_mul_of_pos_right _ this
    · simp
  have h := calc
    p * (400000000000 * 2800 ^ k) ≤ weight p * ∏ r ∈ R, weight r := Nat.mul_le_mul hfp htail
    _ = ∏ r ∈ m.primeFactors, weight r := mul_prod_erase _ _ hp
    _ ≤ m * P := hprod
  have hn' := (Nat.le_of_dvd hn hdvd).trans_lt hsize
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 400000000000 * 2800 ^ k by positivity)
  refine h.trans ?_
  change m * P ≤ 19000 * P * (400000000000 * 2800 ^ k)
  rw [mul_right_comm 19000 P]
  apply Nat.mul_le_mul_right
  clear * - hn'
  norm_num at hn' ⊢
  omega

/-- Construct the previous scale by exchanging a minimum prime factor
for a product of strictly smaller prime factors. -/
private lemma previous_scale {m t : ℕ}
    (hs : ∀ p ∈ m.primeFactors, p ≤ 19000 * ∏ q ∈ m.primeFactors.filter (· ≤ 19000), q)
    (ht : t ∣ m) (ht' : 1 < t) (hm0 : 0 < m) :
    ∃ s, s ∣ m ∧ s < t ∧ t ≤ 19000 * s := by
  let p := t.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpt : p ∣ t := Nat.minFac_dvd _
  obtain ⟨u, hu⟩ := hpt
  have hu' : 0 < u := Nat.pos_of_ne_zero fun he => by rw [he, mul_zero] at hu; omega
  by_cases h : p ≤ 19000
  · refine ⟨u, (dvd_mul_left u p).trans (hu ▸ ht), ?_, ?_⟩
    · simpa only [one_mul, ← hu] using Nat.mul_lt_mul_of_pos_right hp.one_lt hu'
    · exact hu.le.trans (Nat.mul_le_mul_right u h)
  let S := m.primeFactors.filter (· ≤ 19000)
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
    (hs p hpm)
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

private lemma scale_cover {m : ℕ} (hm0 : 0 < m)
    (hs : ∀ p ∈ m.primeFactors, p ≤ 19000 * ∏ q ∈ m.primeFactors.filter (· ≤ 19000), q)
    (hcop : m.Coprime 159375) (t : ℕ) (ht : t ∣ m)
    (x : ℕ) (hxl : 65 ≤ x) (hx : x ≤ 120000 * t) :
    ∃ S, supported m t S ∧ ∑ d ∈ S, d = x := by
  induction t using Nat.strong_induction_on generalizing x with
  | h t ih =>
    have ht0 : 0 < t := Nat.pos_of_dvd_of_pos ht hm0
    by_cases ht1 : t = 1
    · obtain ⟨S, hs, hsum⟩ := seed_sum x (by omega) (.inl hxl)
      exact ⟨S, fun d hd => ⟨1, d, one_dvd _, ht0, hs hd, (one_mul _).symm⟩, hsum⟩
    obtain ⟨s, hsm, hst, hts⟩ := previous_scale hs ht (by omega) hm0
    have hs0 : 0 < s := Nat.pos_of_dvd_of_pos hsm hm0
    let q := (x - 65) / t
    have hq : q ≤ 120000 := Nat.div_le_of_le_mul (by rw [mul_comm]; omega)
    obtain ⟨y, hy, hy', S, hs, hsum⟩ := near_seed q hq
    have hsub : 65 ≤ x - t * y := by
      have := (Nat.mul_le_mul_left t hy).trans (Nat.mul_div_le (x - 65) t)
      omega
    have hupper : x - t * y ≤ 120000 * s := by
      have hlt : x - 65 < t * (q + 1) := Nat.lt_mul_div_succ _ ht0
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

/-- The exact powers of three and five force a congruence on the excess. -/
private lemma excess_mod {n m a : ℕ} (he : n = 17 ^ (a + 1) * (9375 * m))
    (hcop : m.Coprime 159375) (ha : n.Abundant) (ho : Odd n) (h3 : 3 ∣ n) :
    (sigma 1 n - 2 * n) % 12 = 6 := by
  have hs : 12 ∣ sigma 1 n := by
    have hc : Nat.Coprime 9375 (17 ^ (a + 1) * m) :=
      ((by decide : Nat.Coprime 9375 17).pow_right _).mul_right
        (hcop.symm.of_dvd_left (by decide : 9375 ∣ 159375))
    rw [he, mul_left_comm, isMultiplicative_sigma.map_mul_of_coprime hc.gcd_eq_one]
    refine dvd_mul_of_dvd_left ?_ _
    rw [show (9375 : ℕ) = 3 ^ 1 * 5 ^ 5 by decide,
        isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.gcd (3 ^ 1) (5 ^ 5) = 1),
        sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
        sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
    decide
  have hl : 2 * n ≤ sigma 1 n := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Abundant at ha
    omega
  clear * - hs hl ho h3
  obtain ⟨k, hk⟩ := ho
  omega

/-- The old divisors of `r` contribute once and every other divisor
contributes seventeen times a divisor of `n/17`. -/
private lemma excess_le {n r a : ℕ} (hn : 0 < n)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (he : n = 17 ^ (a + 1) * r) (hcop : Nat.Coprime 17 r) :
    sigma 1 n - 2 * n ≤ 2 * r := by
  have hu : n = 17 * (17 ^ a * r) := by rw [he, pow_succ']; ring
  have hlo : 17 ^ a * r < n := by omega
  have h₁ := sigma_lt hd (show 17 ^ a * r ∣ n from ⟨17, hu.trans (mul_comm _ _)⟩) hlo
  have h₂ := sigma_lt hd (show r ∣ n from ⟨_, he.trans (mul_comm _ _)⟩)
    (lt_of_le_of_lt (Nat.le_of_dvd (by omega : 0 < 17 ^ a * r) (dvd_mul_left _ _)) hlo)
  have hs : sigma 1 n = 17 * sigma 1 (17 ^ a * r) + sigma 1 r := by
    rw [he, isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left (a+1)).gcd_eq_one,
      isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left a).gcd_eq_one,
      sigma_one_apply_prime_pow (by decide : Nat.Prime 17),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 17), sum_range_succ']
    simp only [pow_succ', ← mul_sum, pow_zero]
    ring
  omega

private lemma many_primes {n m a k : ℕ} (hm : 0 < m)
    (he : n = 17 ^ (a + 1) * (9375 * m)) (hc : 8 + k ≤ n.primeFactors.card) :
    5 + k ≤ m.primeFactors.card := by
  have hsub : n.primeFactors ⊆ ({3, 5, 17} : Finset ℕ) ∪ m.primeFactors := by
    rw [he, Nat.primeFactors_mul (by positivity) (by positivity),
        Nat.primeFactors_pow _ (by omega), (by decide : Nat.Prime 17).primeFactors,
        Nat.primeFactors_mul (by decide) hm.ne',
        show (9375 : ℕ).primeFactors = {3, 5} by
          rw [show (9375 : ℕ) = 3 * 5 ^ 5 by decide, Nat.primeFactors_mul (by decide) (by decide),
            Nat.primeFactors_pow _ (by decide), (by decide : Nat.Prime 5).primeFactors,
            (by decide : Nat.Prime 3).primeFactors]
          decide]
    intro p hp
    simp only [mem_union, mem_insert, mem_singleton] at hp ⊢
    tauto
  have h := (card_le_card hsub).trans (card_union_le _ _)
  rw [show ({3, 5, 17} : Finset ℕ).card = 3 by decide] at h
  omega

private lemma finish {n m : ℕ} (hn : 0 < n) (ha : n.Abundant) (hm0 : 0 < m)
    (hs : ∀ p ∈ m.primeFactors, p ≤ 19000 * ∏ q ∈ m.primeFactors.filter (· ≤ 19000), q) (hcop : m.Coprime 159375)
    (hdvd : m * 159375 ∣ n) (he : sigma 1 n - 2 * n ≤ 120000 * m)
    (he12 : (sigma 1 n - 2 * n) % 12 = 6) : n.Pseudoperfect := by
  let E := sigma 1 n - 2 * n
  obtain ⟨T, ht, hsum⟩ : ∃ T, supported m m T ∧ ∑ d ∈ T, d = E := by
    by_cases hl : 65 ≤ E
    · exact scale_cover hm0 hs hcop m (dvd_refl _) E hl he
    obtain ⟨T, ht, hsum⟩ := seed_sum E (by omega) (.inr he12)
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

/-- Adding a distinct prime factor enlarges the proven range by a factor
of 2800. This uses no restrictions on divisibility by 7, 11 or 17. -/
theorem pseudoperfect_of_fifth_five {n k : ℕ} (hn : n < 10 ^ 21 * 2800 ^ k)
    (ho : Odd n) (ha : n.Abundant) (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (h3 : 3 ∣ n) (hc : 8 + k ≤ n.primeFactors.card) (h9 : ¬ 9 ∣ n)
    (h17 : 17 ∣ n) (h5 : n.factorization 5 = 5) : n.Pseudoperfect := by
  have hn0 := ho.pos
  have hp : Nat.Prime 17 := by decide
  have hc17 := Nat.coprime_ordCompl hp hn0.ne'
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self n 17
  obtain ⟨a, ha17⟩ := Nat.exists_eq_succ_of_ne_zero
    (hp.factorization_pos_of_dvd hn0.ne' h17).ne'
  rw [ha17] at hc17 hsplit
  have h3125 : 3125 ∣ n := by
    have h := Nat.ordProj_dvd n 5
    rw [h5] at h
    exact h
  have h9375 : 9375 ∣ n :=
    (by decide : Nat.Coprime 3 3125).mul_dvd_of_dvd_of_dvd h3 h3125
  have hbase : 9375 ∣ n / 17 ^ (a + 1) := by
    apply ((by decide : Nat.Coprime 17 9375).pow_left (a + 1)).symm.dvd_of_dvd_mul_left
    rw [hsplit]
    exact h9375
  obtain ⟨m, hm⟩ := hbase
  rw [hm] at hc17 hsplit
  have he : n = 17 ^ (a + 1) * (9375 * m) := hsplit.symm
  have hdiv : 9375 * m ∣ n := ⟨_, he.trans (mul_comm _ _)⟩
  have hm0 := Nat.pos_of_dvd_of_pos ((dvd_mul_left m 9375).trans hdiv) hn0
  have hdvd : m * 159375 ∣ n := by
    refine ⟨17 ^ a, ?_⟩
    rw [he, pow_succ]
    ring
  have h3m : ¬ 3 ∣ m := fun h => h9
    ((show 9 ∣ 9375 * m from Nat.mul_dvd_mul (by decide : 3 ∣ 9375) h).trans hdiv)
  have h5m : ¬ 5 ∣ m := by
    intro h
    have h6 : 5 ^ 6 ∣ n :=
      (Nat.mul_dvd_mul (by decide : 3125 ∣ 9375) h).trans hdiv
    have hle := ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hn0.ne').mp h6
    rw [h5] at hle
    exact (by decide : ¬ 6 ≤ 5) hle
  have h17m := hc17.of_dvd_right (dvd_mul_left m 9375)
  have hcop : m.Coprime 159375 :=
    ((((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3m).mul_left
      (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5m).pow_left 5)).mul_left h17m).symm
  have hs := fun p hp => prime_bound hn0 hd hn (many_primes hm0 he hc) hcop hdvd (p := p) hp
  refine finish hn0 ha hm0 hs hcop hdvd ?_ ?_
  · exact (excess_le hn0 hd he hc17).trans (by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right m (by decide))
  · exact excess_mod he hcop ha ho h3

end OddWeirdSeventeen

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro n hn ho ha hd h3 hc h9 _ _ _ _ _ _ h17 h5
  exact OddWeirdSeventeen.pseudoperfect_of_fifth_five (k := 0) (by simpa using hn)
    ho ha hd h3 (hc.symm ▸ (by decide : 8 + 0 ≤ 10)) h9 h17 h5

