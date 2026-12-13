import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-
Subset sums for 3 · 5³ · 13 and at least ten prime factors

Credit: @para1lel. The primitive abundant reduction comes from the Fang 2022
bound. See also @willdannemann-code, PR 276461, for neighboring cases.

The divisors of 4875 cover [52, 3600] and the smaller residues 6 modulo 12.
At each scale approximate the desired quotient from below within three units.
At least seven prime factors remain after removing 3, 5 and 13. The smallest
can be 11, while the rest are at least 17. A product estimate then bounds
the ratio of consecutive divisors of the remaining cofactor by 850.
-/

namespace OddWeirdCubicFive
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
  [1, 3, 5, 13, 15, 25, 39, 65, 75, 125, 195, 325, 375, 975, 1625]

private lemma bit_interval {a b k x : ℕ} (h : (b >>> a) % 2 ^ k = 2 ^ k - 1)
    (hl : a ≤ x) (hu : x - a < k) : b.testBit x = true := by
  have he : ((b >>> a) % 2 ^ k).testBit (x - a) = (2 ^ k - 1).testBit (x - a) :=
    congrArg (fun n : ℕ => n.testBit (x - a)) h
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    Nat.add_sub_of_le hl, decide_eq_true hu, Bool.true_and] at he
  exact he

private lemma seed_sum (x : ℕ) (hx : x ≤ 3600) (hx' : 52 ≤ x ∨ x % 12 = 6) :
    ∃ T ⊆ seed.toFinset, ∑ i ∈ T, i = x := by
  apply sum_of_bit (by decide : seed.Nodup)
  by_cases h : 52 ≤ x
  · have mask : (bits seed >>> 52) % 2 ^ 3600 = 2 ^ 3600 - 1 := by decide +kernel
    exact bit_interval mask h (by omega)
  · have small : bits seed % 2 ^ 52 = 1125865412879227 := by decide +kernel
    have ok : ∀ i : Fin 52, i.val % 12 = 6 →
        Nat.testBit 1125865412879227 i.val = true := by decide
    have hb : Nat.testBit (bits seed % 2 ^ 52) x = true := by
      rw [small]
      exact ok ⟨x, by omega⟩ (hx'.resolve_left h)
    rw [Nat.testBit_mod_two_pow, Bool.and_eq_true] at hb
    exact hb.2

/-- Below the interval one can still approximate from below within three units. -/
private lemma near_seed (q : ℕ) (hq : q ≤ 3600) :
    ∃ y, y ≤ q ∧ q < y + 4 ∧ ∃ T ⊆ seed.toFinset, ∑ i ∈ T, i = y := by
  by_cases h : 52 ≤ q
  · exact ⟨q, le_rfl, by omega, seed_sum q hq (.inl h)⟩
  have small : bits seed % 2 ^ 52 = 1125865412879227 := by decide +kernel
  have ok : ∀ i : Fin 52, ∃ j : Fin 52, j.val ≤ i.val ∧ i.val < j.val + 4 ∧
      Nat.testBit 1125865412879227 j.val = true := by decide +kernel
  obtain ⟨j, hj, hj', hb⟩ := ok ⟨q, by omega⟩
  refine ⟨j.val, hj, hj', sum_of_bit (by decide : seed.Nodup) ?_⟩
  rw [← small, Nat.testBit_mod_two_pow, Bool.and_eq_true] at hb
  exact hb.2

private lemma seed_dvd {d : ℕ} (hd : d ∈ seed.toFinset) : d ∣ 4875 ∧ d < 4875 := by
  have h : ∀ d ∈ seed, d ∣ (4875 : ℕ) ∧ d < 4875 := by decide
  exact h d (List.mem_toFinset.mp hd)

private lemma first_crossing {p : ℕ} (hp : 1 < p) (S : Finset ℕ)
    (hs : ∀ q ∈ S, 0 < q ∧ q ≤ 850) (h : p ≤ 850 * ∏ q ∈ S, q) :
    ∃ z, z ∣ (∏ q ∈ S, q) ∧ z < p ∧ p ≤ 850 * z := by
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
Allow one prime 11. Every other prime contributes at least 289. -/
private lemma prime_bound {m p : ℕ} (hm : m < 206 * 10 ^ 15)
    (hc : 7 ≤ m.primeFactors.card) (hr : ∀ r ∈ m.primeFactors, r = 11 ∨ 17 ≤ r)
    (hp : p ∈ m.primeFactors) :
    p ≤ 850 * ∏ r ∈ m.primeFactors.filter (· ≤ 850), r := by
  let P := ∏ r ∈ m.primeFactors.filter (· ≤ 850), r
  let f (q : ℕ) := q * if q ≤ 850 then q else 1
  have hprod : (∏ r ∈ m.primeFactors, f r) ≤ m * P := by
    unfold f P
    rw [prod_mul_distrib, ← prod_filter]
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.pos_of_ne_zero
      (Nat.mem_primeFactors.mp hp).2.2) (Nat.prod_primeFactors_dvd m))
  let R := m.primeFactors.erase p
  have hcard : 6 ≤ R.card := by
    unfold R
    rw [card_erase_of_mem hp]
    omega
  have hne : R.Nonempty := card_pos.mp (by omega)
  let u := R.min' hne
  have hu : u ∈ R := min'_mem _ _
  have hfu : 121 ≤ f u := by
    have hl : 11 ≤ u := by
      have := hr u (mem_of_mem_erase hu)
      omega
    unfold f
    split
    · exact Nat.mul_le_mul hl hl
    · omega
  have htail : 289 ^ 5 ≤ ∏ r ∈ R.erase u, f r := by
    have hc' : 5 ≤ (R.erase u).card := by
      rw [card_erase_of_mem hu]; omega
    refine (Nat.pow_le_pow_right (by decide : 0 < 289) hc').trans ?_
    rw [← prod_const]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro q hq
    obtain ⟨hne', hq'⟩ := mem_erase.mp hq
    have hmin : u ≤ q := min'_le R q hq'
    have hrq : 17 ≤ q := by
      have := hr q (mem_of_mem_erase hq')
      have := hr u (mem_of_mem_erase hu)
      omega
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
    p * (121 * 289 ^ 5) ≤ f p * (f u * ∏ r ∈ R.erase u, f r) :=
      Nat.mul_le_mul hfp (Nat.mul_le_mul hfu htail)
    _ = f p * ∏ r ∈ R, f r := by rw [mul_prod_erase _ _ hu]
    _ = ∏ r ∈ m.primeFactors, f r := mul_prod_erase _ _ hp
    _ ≤ m * P := hprod
    _ ≤ 206 * 10 ^ 15 * P := Nat.mul_le_mul_right P hm.le
  change p ≤ 850 * P
  norm_num at h
  omega

/-- With seven distinct prime factors, the scales can be decreased without
losing a factor greater than 850. -/
private lemma previous_scale {m t : ℕ} (hm : m < 206 * 10 ^ 15)
    (hc : 7 ≤ m.primeFactors.card) (hr : ∀ r ∈ m.primeFactors, r = 11 ∨ 17 ≤ r)
    (ht : t ∣ m) (ht' : 1 < t) (hm0 : 0 < m) :
    ∃ s, s ∣ m ∧ s < t ∧ t ≤ 850 * s := by
  let p := t.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpt : p ∣ t := Nat.minFac_dvd _
  obtain ⟨u, hu⟩ := hpt
  have hu' : 0 < u := Nat.pos_of_ne_zero fun he => by rw [he, mul_zero] at hu; omega
  by_cases h : p ≤ 850
  · refine ⟨u, (dvd_mul_left u p).trans (hu ▸ ht), ?_, ?_⟩
    · simpa only [one_mul, ← hu] using Nat.mul_lt_mul_of_pos_right hp.one_lt hu'
    · exact hu.le.trans (Nat.mul_le_mul_right u h)
  let S := m.primeFactors.filter (· ≤ 850)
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

private lemma scale_cover {m : ℕ} (hm0 : 0 < m) (hm : m < 206 * 10 ^ 15)
    (hc : 7 ≤ m.primeFactors.card) (hr : ∀ r ∈ m.primeFactors, r = 11 ∨ 17 ≤ r)
    (hcop : m.Coprime 4875) (t : ℕ) (ht : t ∣ m)
    (x : ℕ) (hxl : 52 ≤ x) (hx : x ≤ 3600 * t) :
    ∃ S, supported m t S ∧ ∑ d ∈ S, d = x := by
  induction t using Nat.strong_induction_on generalizing x with
  | h t ih =>
    have ht0 : 0 < t := Nat.pos_of_dvd_of_pos ht hm0
    by_cases ht1 : t = 1
    · obtain ⟨S, hs, hsum⟩ := seed_sum x (by omega) (.inl hxl)
      exact ⟨S, fun d hd => ⟨1, d, one_dvd _, ht0, hs hd, (one_mul _).symm⟩, hsum⟩
    obtain ⟨s, hsm, hst, hts⟩ := previous_scale hm hc hr ht (by omega) hm0
    have hs0 : 0 < s := Nat.pos_of_dvd_of_pos hsm hm0
    let q := (x - 52) / t
    have hq : q ≤ 3600 := Nat.div_le_of_le_mul (by rw [mul_comm]; omega)
    obtain ⟨y, hy, hy', S, hs, hsum⟩ := near_seed q hq
    have hsub : 52 ≤ x - t * y := by
      have := (Nat.mul_le_mul_left t hy).trans (Nat.mul_div_le (x - 52) t)
      omega
    have hupper : x - t * y ≤ 3600 * s := by
      have hlt : x - 52 < t * (q + 1) := Nat.lt_mul_div_succ _ ht0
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

/-- The exact powers of three and five force a congruence on the excess. -/
private lemma excess_mod {n m a : ℕ} (he : n = 13 ^ (a + 1) * (375 * m))
    (hcop : m.Coprime 4875) (ha : n.Abundant) (ho : Odd n) (h3 : 3 ∣ n) :
    (sigma 1 n - 2 * n) % 12 = 6 := by
  have hs : 12 ∣ sigma 1 n := by
    have hc : Nat.Coprime 375 (13 ^ (a + 1) * m) :=
      ((by decide : Nat.Coprime 375 13).pow_right _).mul_right
        (hcop.symm.of_dvd_left (by decide : 375 ∣ 4875))
    rw [he, mul_left_comm, isMultiplicative_sigma.map_mul_of_coprime hc.gcd_eq_one]
    refine dvd_mul_of_dvd_left ?_ _
    rw [show (375 : ℕ) = 3 ^ 1 * 5 ^ 3 by decide,
        isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.gcd (3 ^ 1) (5 ^ 3) = 1),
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

private lemma sigma_lt {n r : ℕ} (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hr : r ∣ n) (hlt : r < n) : sigma 1 r < 2 * r := by
  have h := hd r (Nat.mem_properDivisors.mpr ⟨hr, hlt⟩)
  unfold Nat.Deficient at h
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

/-- The old divisors of `r` contribute once and every other divisor
contributes eleven times a divisor of `n/13`. -/
private lemma excess_le {n r a : ℕ} (hn : 0 < n)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (he : n = 13 ^ (a + 1) * r) (hcop : Nat.Coprime 13 r) :
    sigma 1 n - 2 * n ≤ 2 * r := by
  have hu : n = 13 * (13 ^ a * r) := by rw [he, pow_succ']; ring
  have hlo : 13 ^ a * r < n := by omega
  have h₁ := sigma_lt hd (show 13 ^ a * r ∣ n from ⟨13, hu.trans (mul_comm _ _)⟩) hlo
  have h₂ := sigma_lt hd (show r ∣ n from ⟨_, he.trans (mul_comm _ _)⟩)
    (lt_of_le_of_lt (Nat.le_of_dvd (by omega : 0 < 13 ^ a * r) (dvd_mul_left _ _)) hlo)
  have hs : sigma 1 n = 13 * sigma 1 (13 ^ a * r) + sigma 1 r := by
    rw [he, isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left (a+1)).gcd_eq_one,
      isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left a).gcd_eq_one,
      sigma_one_apply_prime_pow (by decide : Nat.Prime 13),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 13), sum_range_succ']
    simp only [pow_succ', ← mul_sum, pow_zero]
    ring
  omega

private lemma many_primes {n m a : ℕ} (hm : 0 < m)
    (he : n = 13 ^ (a + 1) * (375 * m)) (hc : 10 ≤ n.primeFactors.card) :
    7 ≤ m.primeFactors.card := by
  have hsub : n.primeFactors ⊆ ({3, 5, 13} : Finset ℕ) ∪ m.primeFactors := by
    rw [he, Nat.primeFactors_mul (by positivity) (by positivity),
        Nat.primeFactors_pow _ (by omega), (by decide : Nat.Prime 13).primeFactors,
        Nat.primeFactors_mul (by decide) hm.ne',
        show (375 : ℕ).primeFactors = {3, 5} by
          rw [show (375 : ℕ) = 3 * 5 ^ 3 by decide, Nat.primeFactors_mul (by decide) (by decide),
            Nat.primeFactors_pow _ (by decide), (by decide : Nat.Prime 5).primeFactors,
            (by decide : Nat.Prime 3).primeFactors]
          decide]
    intro p hp
    simp only [mem_union, mem_insert, mem_singleton] at hp ⊢
    tauto
  have h := (card_le_card hsub).trans (card_union_le _ _)
  rw [show ({3, 5, 13} : Finset ℕ).card = 3 by decide] at h
  omega

private lemma finish {n m : ℕ} (hn : 0 < n) (ha : n.Abundant) (hm0 : 0 < m)
    (hm : m < 206 * 10 ^ 15) (hc : 7 ≤ m.primeFactors.card)
    (hr : ∀ r ∈ m.primeFactors, r = 11 ∨ 17 ≤ r) (hcop : m.Coprime 4875)
    (hdvd : m * 4875 ∣ n) (he : sigma 1 n - 2 * n ≤ 3600 * m)
    (he12 : (sigma 1 n - 2 * n) % 12 = 6) : n.Pseudoperfect := by
  let E := sigma 1 n - 2 * n
  obtain ⟨T, ht, hsum⟩ : ∃ T, supported m m T ∧ ∑ d ∈ T, d = E := by
    by_cases hl : 52 ≤ E
    · exact scale_cover hm0 hm hc hr hcop m (dvd_refl _) E hl he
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

/-- The factor 7 is impossible even without an explicit exclusion. -/
private lemma no_seven {n : ℕ} (hn : 0 < n) (hseed : 4875 ∣ n)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) : ¬ 7 ∣ n := by
  intro h7
  have hs : 34125 ∣ n :=
    (by decide : Nat.Coprime 4875 7).mul_dvd_of_dvd_of_dvd hseed h7
  have hdef := hd 6825 (Nat.mem_properDivisors.mpr
    ⟨(by decide : 6825 ∣ 34125).trans hs, lt_of_lt_of_le (by decide) (Nat.le_of_dvd hn hs)⟩)
  let S : Finset ℕ := {2275, 1365, 975, 525, 455, 325, 273, 195, 175, 105, 91, 75}
  have hsub : S ⊆ (6825 : ℕ).properDivisors := by
    intro d hd'
    exact Nat.mem_properDivisors.mpr
      ((by decide : ∀ d ∈ S, d ∣ 6825 ∧ d < 6825) d hd')
  have hle := sum_le_sum_of_subset (f := fun d : ℕ => d) hsub
  rw [show ∑ d ∈ S, d = 6834 by decide] at hle
  exact (not_lt_of_ge (le_trans (by decide : 6825 ≤ 6834) hle)) hdef

/-- This also works above ten primes and needs no restrictions on 7 or 11. -/
theorem pseudoperfect_of_cubic_five {n : ℕ} (hn : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) (h3 : 3 ∣ n)
    (hc : 10 ≤ n.primeFactors.card) (h9 : ¬ 9 ∣ n) (h13 : 13 ∣ n)
    (h5 : n.factorization 5 = 3) : n.Pseudoperfect := by
  have hn0 := ho.pos
  have hp : Nat.Prime 13 := by decide
  have hc13 := Nat.coprime_ordCompl hp hn0.ne'
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self n 13
  obtain ⟨a, ha13⟩ := Nat.exists_eq_succ_of_ne_zero
    (hp.factorization_pos_of_dvd hn0.ne' h13).ne'
  rw [ha13] at hc13 hsplit
  have h125 : 125 ∣ n := by
    have h := Nat.ordProj_dvd n 5
    rw [h5] at h
    exact h
  have h375 : 375 ∣ n :=
    (by decide : Nat.Coprime 3 125).mul_dvd_of_dvd_of_dvd h3 h125
  have hbase : 375 ∣ n / 13 ^ (a + 1) := by
    apply ((by decide : Nat.Coprime 13 375).pow_left (a + 1)).symm.dvd_of_dvd_mul_left
    rw [hsplit]
    exact h375
  obtain ⟨m, hm⟩ := hbase
  rw [hm] at hc13 hsplit
  have he : n = 13 ^ (a + 1) * (375 * m) := hsplit.symm
  have hdiv : 375 * m ∣ n := ⟨_, he.trans (mul_comm _ _)⟩
  have hm0 := Nat.pos_of_dvd_of_pos ((dvd_mul_left m 375).trans hdiv) hn0
  have hdvd : m * 4875 ∣ n := by
    refine ⟨13 ^ a, ?_⟩
    rw [he, pow_succ]
    ring
  have hmb : m < 206 * 10 ^ 15 := by
    have hlt := (Nat.le_of_dvd hn0 hdvd).trans_lt hn
    clear * - hlt
    norm_num at hlt ⊢
    omega
  have h3m : ¬ 3 ∣ m := fun h => h9
    ((show 9 ∣ 375 * m from Nat.mul_dvd_mul (by decide : 3 ∣ 375) h).trans hdiv)
  have h5m : ¬ 5 ∣ m := by
    intro h
    have h4 : 5 ^ 4 ∣ n :=
      (Nat.mul_dvd_mul (by decide : 125 ∣ 375) h).trans hdiv
    have hle := ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hn0.ne').mp h4
    rw [h5] at hle
    exact (by decide : ¬ 4 ≤ 3) hle
  have h13m := hc13.of_dvd_right (dvd_mul_left m 375)
  have hcop : m.Coprime 4875 :=
    ((((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3m).mul_left
      (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5m).pow_left 3)).mul_left h13m).symm
  have h7 := no_seven hn0 ((dvd_mul_left 4875 m).trans hdvd) hd
  have hr : ∀ r ∈ m.primeFactors, r = 11 ∨ 17 ≤ r := by
    intro r h
    obtain ⟨hp', hrm, _⟩ := Nat.mem_primeFactors.mp h
    have hrn := hrm.trans ((dvd_mul_left m 375).trans hdiv)
    by_cases hl : 17 ≤ r
    · exact .inr hl
    have small : ∀ i : Fin 17, i.val.Prime →
        i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 7 ∨ i.val = 11 ∨ i.val = 13 := by decide
    have hcases : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 13 :=
      small ⟨r, lt_of_not_ge hl⟩ hp'
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (ho.not_two_dvd_nat hrn).elim
    · exact (h3m hrm).elim
    · exact (h5m hrm).elim
    · exact (h7 hrn).elim
    · exact .inl rfl
    · exact ((hp.coprime_iff_not_dvd.mp h13m) hrm).elim
  refine finish hn0 ha hm0 hmb (many_primes hm0 he hc) hr hcop hdvd ?_ ?_
  · exact (excess_le hn0 hd he hc13).trans (by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right m (by decide))
  · exact excess_mod he hcop ha ho h3

end OddWeirdCubicFive

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro n hn ho ha hd h3 hc h9 _ _ _ _ _ h13 h5
  exact OddWeirdCubicFive.pseudoperfect_of_cubic_five hn ho ha hd h3 hc.ge h9 h13 h5

