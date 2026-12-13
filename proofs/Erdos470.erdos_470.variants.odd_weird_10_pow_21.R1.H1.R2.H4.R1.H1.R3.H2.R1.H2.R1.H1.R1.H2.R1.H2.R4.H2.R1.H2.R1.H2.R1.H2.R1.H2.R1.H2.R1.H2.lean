import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# The ten-prime branch with no prime between 7 and 23

Credit: @para1lel. This is the primitive abundant reduction from the Fang
2022 bound. The estimates below do not require primitive abundance.

A short Euler-product sieve on the eight primes at least 29 forces the
presence of 37 or 41 and controls the residues of the excess. The proper
divisors of 75rs, for r = 29 or 31 and s = 37 or 41, then supply an interval
of subset sums. A scaled copy proves each new divisor is small enough to
extend that interval. The scaled copies need not be disjoint.
-/

namespace OddWeirdLate
open ArithmeticFunction Finset

/-- Modes 1–3 assume that the divisor sum is not a multiple of three.
Then each prime congruent to 2 modulo 3 has multiplicity at least two.
In mode 3 all other primes occur just once. With w = 0 the size
test is disabled and only the Euler product is used. -/
private def cost (mode q : ℕ) := if mode ≠ 0 ∧ q % 3 = 2 then q * q else q
private def tight (mode q : ℕ) : Prop := mode = 3 ∧ q % 3 ≠ 2
private instance (mode q : ℕ) : Decidable (tight mode q) := by unfold tight; infer_instance
private def top (mode q : ℕ) := if tight mode q then q + 1 else q
private def bot (mode q : ℕ) := if tight mode q then q else q - 1
private def allowed (mode q : ℕ) : Prop :=
  q.Prime ∧ (mode = 0 → q ≠ 37 ∧ q ≠ 41) ∧ (mode = 1 → q ≠ 31) ∧ (mode = 3 → q ≠ 61)
private instance (mode q : ℕ) : Decidable (allowed mode q) := by unfold allowed; infer_instance

private def prune (p k w a b : ℕ) : Bool :=
  decide (10 ^ 21 ≤ w * p ^ k ∨ a * p ^ k ≤ b * (p - 1) ^ k)

private def check (mode : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, p, k, w, a, b => prune p k w a b
  | fuel + 1, p, k, w, a, b =>
    if prune p k w a b then true else if k = 0 then false else
    check mode fuel (p + 1) k w a b &&
    (if allowed mode p then
      check mode fuel (p + 1) (k - 1) (w * cost mode p) (a * top mode p) (b * bot mode p)
     else true)

private lemma checks :
    check 0 54 29 8 75 5 6 = true ∧ check 1 54 29 8 75 5 6 = true ∧
    check 2 54 29 8 (1875 * 29) 5 6 = true ∧ check 3 54 29 8 1875 5 6 = true ∧
    check 2 46 37 8 0 5 6 = true := by
  decide +kernel

private lemma cannot_prune {mode p w a b : ℕ} (T : Finset ℕ) (hlo : 2 ≤ p)
    (hl : ∀ q ∈ T, p ≤ q)
    (hs : w * (∏ q ∈ T, cost mode q) < 10 ^ 21)
    (hb : b * (∏ q ∈ T, bot mode q) < a * (∏ q ∈ T, top mode q)) :
    prune p T.card w a b = false := by
  have hw : p ^ T.card ≤ ∏ q ∈ T, cost mode q := by
    rw [← prod_const]
    refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
    intro q hq
    have h := hl q hq
    unfold cost
    split
    · exact h.trans (Nat.le_mul_of_pos_right _ (by omega))
    · exact h
  have he : (∏ q ∈ T, top mode q) * (p - 1) ^ T.card ≤ (∏ q ∈ T, bot mode q) * p ^ T.card := by
    rw [← prod_const, ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
    intro q hq
    have h := hl q hq
    unfold top bot
    split
    · have hle := Nat.le_mul_of_pos_right q (show 0 < p by omega)
      rw [add_mul, one_mul, Nat.mul_sub, mul_one]; omega
    · rw [Nat.mul_sub, Nat.sub_mul, mul_one, one_mul]; omega
  have hpos : 0 < (p - 1) ^ T.card := pow_pos (by omega) _
  unfold prune
  apply decide_eq_false
  rintro (h | h)
  · exact hs.not_ge (h.trans (Nat.mul_le_mul_left _ hw))
  have hlt := Nat.mul_lt_mul_of_pos_right hb hpos
  apply hlt.not_ge
  calc
    _ = a * ((∏ q ∈ T, top mode q) * (p - 1) ^ T.card) := mul_assoc _ _ _
    _ ≤ a * ((∏ q ∈ T, bot mode q) * p ^ T.card) := Nat.mul_le_mul_left _ he
    _ = (a * p ^ T.card) * (∏ q ∈ T, bot mode q) := by ac_rfl
    _ ≤ (b * (p - 1) ^ T.card) * (∏ q ∈ T, bot mode q) := Nat.mul_le_mul_right _ h
    _ = _ := by ac_rfl

private lemma check_sound {mode fuel p k w a b : ℕ} (hc : check mode fuel p k w a b = true)
    (hlo : 2 ≤ p) (T : Finset ℕ) (hk : T.card = k) (hl : ∀ q ∈ T, p ≤ q)
    (hp : ∀ q ∈ T, allowed mode q)
    (hs : w * (∏ q ∈ T, cost mode q) < 10 ^ 21)
    (hb : b * (∏ q ∈ T, bot mode q) < a * (∏ q ∈ T, top mode q)) : False := by
  induction fuel generalizing p k w a b T with
  | zero =>
    subst k
    rw [check, cannot_prune T hlo hl hs hb] at hc
    contradiction
  | succ fuel ih =>
    subst k
    rw [check, cannot_prune T hlo hl hs hb, if_neg (by decide : ¬ false = true)] at hc
    by_cases hzero : T.card = 0
    · simp [hzero] at hc
    rw [if_neg hzero, Bool.and_eq_true] at hc
    by_cases h : p ∈ T
    · rw [if_pos (hp p h)] at hc
      refine ih hc.2 (by omega) (T.erase p) (card_erase_of_mem h) ?_ ?_ ?_ ?_
      · intro q hq
        have hle := hl q (mem_of_mem_erase hq)
        have := (mem_erase.mp hq).1
        omega
      · exact fun q hq => hp q (mem_of_mem_erase hq)
      · rw [mul_assoc, mul_prod_erase _ (cost mode) h]; exact hs
      · rw [mul_assoc b, mul_assoc a, mul_prod_erase _ (bot mode) h, mul_prod_erase _ (top mode) h]
        exact hb
    refine ih hc.1 (by omega) T rfl ?_ hp hs hb
    intro q hq
    exact Nat.succ_le_of_lt (lt_of_le_of_ne (hl q hq) (fun he => h (he.symm ▸ hq)))

private lemma sigma_bound {q : ℕ} (hp : q.Prime) (e : ℕ) :
    sigma 1 (q ^ e) * (q - 1) + 1 = q ^ e * q := by
  rw [sigma_one_apply_prime_pow hp]
  induction e with
  | zero => simp [Nat.sub_add_cancel hp.pos]
  | succ e ih =>
    rw [sum_range_succ, add_mul, add_assoc, add_comm (_ * (q - 1)) 1, ← add_assoc,
      ih, ← pow_succ, ← mul_one (q ^ (e + 1)), mul_assoc, one_mul, ← mul_add,
      show 1 + (q - 1) = q by have := hp.pos; omega, mul_one]

private lemma sigma_prime {q : ℕ} (hq : q.Prime) : sigma 1 (q ^ 1) = q + 1 := by
  rw [sigma_one_apply_prime_pow hq]
  simp [sum_range_succ, add_comm]

private structure Support (n : ℕ) (T : Finset ℕ) (e : ℕ) : Prop where
  size : n < 10 ^ 21
  abundant : 2 * n < sigma 1 n
  card : T.card = 8
  elow : 2 ≤ e
  prime : ∀ q ∈ T, Nat.Prime q
  lo : ∀ q ∈ T, 29 ≤ q
  pos : ∀ q ∈ T, 0 < n.factorization q
  parts : n = 3 * 5 ^ e * ∏ q ∈ T, q ^ n.factorization q
  sigma_parts : sigma 1 n = 4 * sigma 1 (5 ^ e) * ∏ q ∈ T, sigma 1 (q ^ n.factorization q)

variable {n e : ℕ} {T : Finset ℕ}

private lemma Support.factor_sigma (H : Support n T e) {q : ℕ} (hq : q ∈ T) :
    sigma 1 (q ^ n.factorization q) ∣ sigma 1 n := by
  conv_rhs => rw [H.sigma_parts]
  exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun q : ℕ => sigma 1 (q ^ n.factorization q)) hq) _

private lemma Support.factor (H : Support n T e) {q : ℕ} (hq : q ∈ T) : q ∣ n := by
  conv_rhs => rw [H.parts]
  exact dvd_mul_of_dvd_right ((dvd_pow_self q (H.pos q hq).ne').trans
    (dvd_prod_of_mem (fun q : ℕ => q ^ n.factorization q) hq)) _

private lemma Support.euler (H : Support n T e) (m : ℕ)
    (hsharp : ∀ q ∈ T, tight m q → n.factorization q = 1) :
    6 * (∏ q ∈ T, bot m q) < 5 * (∏ q ∈ T, top m q) := by
  let P := ∏ q ∈ T, q ^ n.factorization q
  have hσ : (∏ q ∈ T, sigma 1 (q ^ n.factorization q)) * (∏ q ∈ T, bot m q) ≤
      P * (∏ q ∈ T, top m q) := by
    unfold P
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro q hq
    unfold bot top
    split
    · rename_i ht
      rw [hsharp q hq ht, sigma_prime (H.prime q hq), pow_one, mul_comm]
    · exact (Nat.le_add_right _ 1).trans (sigma_bound (H.prime q hq) _).le
  have hbot : 0 < ∏ q ∈ T, bot m q := by
    refine prod_pos ?_
    intro q hq
    have := H.lo q hq
    unfold bot; split <;> omega
  have h5 := sigma_bound (by decide : Nat.Prime 5) e
  have h5' : 4 * sigma 1 (5 ^ e) ≤ 5 * 5 ^ e := by omega
  have hl := Nat.mul_lt_mul_of_pos_right H.abundant hbot
  conv_lhs at hl => rw [H.parts]
  conv_rhs at hl => rw [H.sigma_parts]
  apply Nat.lt_of_mul_lt_mul_right (a := 5 ^ e * P)
  calc
    _ = 2 * (3 * 5 ^ e * P) * (∏ q ∈ T, bot m q) := by rw [show 6 = 2 * 3 by decide]; ac_rfl
    _ < _ := hl
    _ = (4 * sigma 1 (5 ^ e)) * ((∏ q ∈ T, sigma 1 (q ^ n.factorization q)) *
          (∏ q ∈ T, bot m q)) := mul_assoc _ _ _
    _ ≤ (5 * 5 ^ e) * (P * (∏ q ∈ T, top m q)) := Nat.mul_le_mul h5' hσ
    _ = _ := by ac_rfl

private lemma Support.price (H : Support n T e) (m : ℕ)
    (h3 : m ≠ 0 → ¬ 3 ∣ sigma 1 n) (q : ℕ) (hq : q ∈ T) :
    cost m q ≤ q ^ n.factorization q := by
  have hpos := H.pos q hq
  have hp := (H.prime q hq).pos
  unfold cost
  split
  · rename_i h
    have h2 : 2 ≤ n.factorization q := by
      by_contra! hl
      apply h3 h.1
      apply dvd_trans _ (H.factor_sigma hq)
      rw [show n.factorization q = 1 by omega, sigma_prime (H.prime q hq)]
      have := h.2
      omega
    rw [← sq]
    exact Nat.pow_le_pow_right hp h2
  · exact (pow_one q).ge.trans (Nat.pow_le_pow_right hp hpos)

private lemma Support.budget (H : Support n T e) (m : ℕ)
    (h3 : m ≠ 0 → ¬ 3 ∣ sigma 1 n) (w : ℕ) (hw : w ≤ 3 * 5 ^ e) :
    w * (∏ q ∈ T, cost m q) < 10 ^ 21 := by
  apply lt_of_le_of_lt _ H.size
  conv_rhs => rw [H.parts]
  exact Nat.mul_le_mul hw (prod_le_prod (fun _ _ => Nat.zero_le _) (H.price m h3))

private lemma Support.presence (H : Support n T e) : 37 ∈ T ∨ 41 ∈ T := by
  by_contra! h
  refine check_sound checks.1 (by decide) T H.card H.lo ?_
    (H.budget 0 (by simp) 75 (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide : 0 < 5) H.elow)))
    (H.euler 0 (by simp [tight]))
  intro q hq
  exact ⟨H.prime q hq, fun _ => ⟨fun he => h.1 (he ▸ hq), fun he => h.2 (he ▸ hq)⟩,
    by simp, by simp⟩

private lemma Support.sharp (H : Support n T e) (h3 : ¬ 3 ∣ sigma 1 n) (he : 4 ≤ e) :
    ∀ q ∈ T, tight 3 q → n.factorization q = 1 := by
  intro q hq ht
  by_contra hne
  have h2 : 2 ≤ n.factorization q := by have := H.pos q hq; omega
  have hle : 29 * cost 2 q ≤ q ^ n.factorization q := by
    rw [cost, if_neg (fun h => ht.2 h.2)]
    exact (Nat.mul_le_mul_right q (H.lo q hq)).trans ((sq q).ge.trans
      (Nat.pow_le_pow_right (H.prime q hq).pos h2))
  have hbound : 29 * (∏ r ∈ T, cost 2 r) ≤ ∏ r ∈ T, r ^ n.factorization r := by
    rw [← mul_prod_erase T (cost 2) hq, ← mul_prod_erase T (fun r => r ^ n.factorization r) hq,
        ← mul_assoc]
    exact Nat.mul_le_mul hle (prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun r hr => H.price 2 (fun _ => h3) r (mem_of_mem_erase hr)))
  refine check_sound checks.2.2.1 (by decide) T H.card H.lo (fun r hr => ?_) ?_
    (H.euler 2 (by simp [tight]))
  · exact ⟨H.prime r hr, by simp, by simp, by simp⟩
  · apply lt_of_le_of_lt _ H.size
    conv_rhs => rw [H.parts]
    rw [mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide : 0 < 5) he)) hbound

private lemma Support.residue (H : Support n T e) :
    3 ∣ sigma 1 n ∨ (31 ∣ n ∧ 31 ∣ sigma 1 n) := by
  by_cases h3 : 3 ∣ sigma 1 n
  · exact .inl h3
  have h31 : 31 ∈ T := by
    by_contra h
    refine check_sound checks.2.1 (by decide) T H.card H.lo (fun q hq => ?_)
      (H.budget 1 (fun _ => h3) 75 (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide : 0 < 5) H.elow)))
      (H.euler 1 (by simp [tight]))
    exact ⟨H.prime q hq, by simp, fun _ he => h (he ▸ hq), by simp⟩
  refine .inr ⟨H.factor h31, ?_⟩
  have hd : sigma 1 (5 ^ e) ∣ sigma 1 n := by
    conv_rhs => rw [H.sigma_parts]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hcases : 4 ≤ e ∨ 3 ∣ sigma 1 (5 ^ e) ∨ 31 ∣ sigma 1 (5 ^ e) := by
    have hl := H.elow
    by_cases hh : 4 ≤ e
    · exact .inl hh
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
    interval_cases e <;> decide
  rcases hcases with he | h | h
  · have hsharp := H.sharp h3 he
    have h61 : 61 ∈ T := by
      by_contra h
      refine check_sound checks.2.2.2.1 (by decide) T H.card H.lo (fun q hq => ?_)
        (H.budget 3 (fun _ => h3) 1875 (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide : 0 < 5) he))) (H.euler 3 hsharp)
      exact ⟨H.prime q hq, by simp, by simp, fun _ he => h (he ▸ hq)⟩
    refine dvd_trans ?_ (H.factor_sigma h61)
    rw [hsharp 61 h61 (by decide), sigma_prime (H.prime 61 h61)]
    decide
  · exact (h3 (h.trans hd)).elim
  · exact h.trans hd

private lemma Support.first (H : Support n T e) : 29 ∈ T ∨ 31 ∈ T := by
  by_contra! h
  have hl : ∀ q ∈ T, 37 ≤ q := by
    intro q hq
    have := H.lo q hq
    have hp := H.prime q hq
    have hne : q ≠ 29 := fun he => h.1 (he ▸ hq)
    have hne' : q ≠ 31 := fun he => h.2 (he ▸ hq)
    by_contra! hlt
    have ht : ∀ i : Fin 37, 29 ≤ i.val → i.val.Prime → i.val = 29 ∨ i.val = 31 := by decide
    exact (ht ⟨q,hlt⟩ this hp).elim hne hne'
  refine check_sound checks.2.2.2.2 (by decide) T H.card hl (fun q hq => ?_) (by simp)
    (H.euler 2 (by simp [tight]))
  exact ⟨H.prime q hq, by simp, by simp, by simp⟩

private lemma get_support (hn : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (h3 : 3 ∣ n) (hc : n.primeFactors.card = 10) (h9 : ¬ 9 ∣ n)
    (h7 : ¬ 7 ∣ n) (h25 : 25 ∣ n)
    (hmid : ¬ 11 ∣ n ∧ ¬ 13 ∣ n ∧ ¬ 17 ∣ n ∧ ¬ 19 ∣ n) (h23 : ¬ 23 ∣ n) :
    Support n ((n.primeFactors.erase 3).erase 5) (n.factorization 5) := by
  have hn0 := ho.pos.ne'
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have h3' := Nat.mem_primeFactors.mpr ⟨hp3, h3, hn0⟩
  have h5 : 5 ∣ n := dvd_trans (by decide : 5 ∣ (25 : ℕ)) h25
  have h5' : 5 ∈ n.primeFactors.erase 3 :=
    mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨hp5, h5, hn0⟩⟩
  have h3v : n.factorization 3 = 1 := by
    have hl := hp3.factorization_pos_of_dvd hn0 h3
    have hu : ¬ 2 ≤ n.factorization 3 := fun h => h9 ((hp3.pow_dvd_iff_le_factorization hn0).mpr h)
    omega
  refine ⟨hn, ?_, ?_, (hp5.pow_dvd_iff_le_factorization hn0).mp h25, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Abundant at ha
    omega
  · rw [card_erase_of_mem h5', card_erase_of_mem h3', hc]
  · exact fun q hq => (Nat.mem_primeFactors.mp (mem_of_mem_erase (mem_of_mem_erase hq))).1
  · intro q hq
    obtain ⟨hne5, hq⟩ := mem_erase.mp hq
    obtain ⟨hne3, hq⟩ := mem_erase.mp hq
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
    by_contra! hl
    have small : ∀ i : Fin 29, i.val.Prime → i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨
        i.val = 7 ∨ i.val = 11 ∨ i.val = 13 ∨ i.val = 17 ∨ i.val = 19 ∨ i.val = 23 := by decide
    have hq' : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 :=
      small ⟨q, hl⟩ hp
    rcases hmid with ⟨h11,h13,h17,h19⟩
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ho.not_two_dvd_nat hd
    · exact hne3 rfl
    · exact hne5 rfl
    · exact h7 hd
    · exact h11 hd
    · exact h13 hd
    · exact h17 hd
    · exact h19 hd
    · exact h23 hd
  · intro q hq
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp (mem_of_mem_erase (mem_of_mem_erase hq))
    exact hp.factorization_pos_of_dvd hn0 hd
  · have he := Nat.prod_primeFactors_pow_factorization hn0
    rw [← mul_prod_erase _ _ h3', ← mul_prod_erase _ _ h5', h3v, pow_one, ← mul_assoc] at he
    exact he
  · have he : sigma 1 n = ∏ q ∈ n.primeFactors, sigma 1 (q ^ n.factorization q) :=
      isMultiplicative_sigma.multiplicative_factorization _ hn0
    rw [← mul_prod_erase _ _ h3', ← mul_prod_erase _ _ h5', h3v, sigma_prime hp3,
      ← mul_assoc] at he
    exact he

private lemma Support.spare (H : Support n T e) {r s : ℕ}
    (hr : r ∈ T) (hs : s ∈ T.erase r) :
    ∃ a ∈ (T.erase r).erase s, a ≤ 290 := by
  let S := (T.erase r).erase s
  have hc : S.card = 6 := by
    unfold S
    rw [card_erase_of_mem hs, card_erase_of_mem hr, H.card]
  by_contra! h
  have hbound : (∏ q ∈ S, q) * 290 ^ 6 ≤ (∏ q ∈ S, (q - 1)) * 291 ^ 6 := by
    rw [← hc, ← prod_const, ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro q hq
    have := h q hq
    omega
  have hratio (q : ℕ) (hq : q ∈ T) : q * 28 ≤ (q - 1) * 29 := by
    have := H.lo q hq
    omega
  have H' := Nat.mul_le_mul (hratio r hr) (Nat.mul_le_mul (hratio s (mem_of_mem_erase hs)) hbound)
  have h1 : (∏ q ∈ T, q) * (28 * (28 * 290 ^ 6)) ≤
      (∏ q ∈ T, (q - 1)) * (29 * (29 * 291 ^ 6)) := by
    rw [← mul_prod_erase T (fun q => q) hr, ← mul_prod_erase (T.erase r) (fun q => q) hs,
        ← mul_prod_erase T (fun q => q - 1) hr, ← mul_prod_erase (T.erase r) (fun q => q - 1) hs]
    unfold S at H'
    simpa only [mul_assoc, mul_left_comm, mul_comm] using H'
  have h2 : 6 * (∏ q ∈ T, (q - 1)) < 5 * (∏ q ∈ T, q) := by
    simpa [bot, top, tight] using H.euler 0 (by simp [tight])
  norm_num at h1
  omega

private lemma first_crossing {a p : ℕ} (ha : 29 ≤ a) (ha' : a ≤ 290)
    (hp : a < p) (S : Finset ℕ)
    (hs : ∀ q ∈ S, q ≤ 841) (h : p ≤ 290 * (a * ∏ q ∈ S, q)) :
    ∃ z, z ∣ (a * ∏ q ∈ S, q) ∧ z < p ∧ p ≤ 290 * z := by
  induction S using Finset.induction_on with
  | empty => exact ⟨a, dvd_mul_right _ _, hp, by simpa using h⟩
  | @insert q S hq ih =>
    rw [prod_insert hq] at h ⊢
    have hd : a * (∏ r ∈ S, r) ∣ a * (q * ∏ r ∈ S, r) :=
      mul_dvd_mul_left _ (dvd_mul_left _ _)
    by_cases hsmall : a * (∏ r ∈ S, r) < p
    · by_cases hnew : a * (q * ∏ r ∈ S, r) < p
      · exact ⟨_, dvd_refl _, hnew, h⟩
      by_cases hmid : q * (∏ r ∈ S, r) < p
      · exact ⟨_, dvd_mul_left _ _, hmid, (le_of_not_gt hnew).trans (Nat.mul_le_mul_right _ ha')⟩
      refine ⟨_, hd, hsmall, (le_of_not_gt hmid).trans ?_⟩
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ ((hs q (mem_insert_self _ _)).trans (by omega))
    obtain ⟨z, hz, hzp, hpz⟩ := ih (fun r hr => hs r (mem_insert_of_mem hr)) (by omega)
    exact ⟨z, hz.trans hd, hzp, hpz⟩

private structure Scales (m : ℕ) (S : Finset ℕ) : Prop where
  pos : 0 < m
  size : m < 13 * 10 ^ 15
  sub : S ⊆ m.primeFactors
  card : S.card = 6
  lo : ∀ q ∈ S, 29 ≤ q
  spare : ∃ a ∈ S, a ≤ 290

/-- Each of at least five other primes either contributes its square
or exceeds 841. This controls even the largest jump between divisors. -/
private lemma Scales.bound {m p : ℕ} {S : Finset ℕ} (H : Scales m S)
    (hp : p ∈ m.primeFactors) (hl : 290 < p) :
    p ≤ 290 * ∏ q ∈ S.filter (fun q => q < p ∧ q ≤ 841), q := by
  let U := S.filter (fun q => q < p ∧ q ≤ 841)
  obtain ⟨a, ha, ha'⟩ := H.spare
  have hmem : a ∈ U := mem_filter.mpr ⟨ha, by omega, by omega⟩
  by_cases hsmall : p ≤ 841
  · have hprod : 0 < ∏ q ∈ U, q := prod_pos fun q h =>
      (Nat.mem_primeFactors.mp (H.sub (mem_filter.mp h).1)).1.pos
    have hle := Nat.le_of_dvd hprod (dvd_prod_of_mem (fun q : ℕ => q) hmem)
    have := H.lo a ha
    change p ≤ 290 * (∏ q ∈ U, q)
    omega
  let P := ∏ q ∈ U, q
  let f (q : ℕ) := q * if q < p ∧ q ≤ 841 then q else 1
  have ht : 841 ^ 5 ≤ ∏ q ∈ S.erase p, f q := by
    have hc : 5 ≤ (S.erase p).card := by
      by_cases h : p ∈ S
      · rw [card_erase_of_mem h, H.card]
      rw [erase_eq_of_notMem h, H.card]
      decide
    refine (Nat.pow_le_pow_right (by decide : 0 < 841) hc).trans ?_
    rw [← prod_const]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro q hq
    have hq' := H.lo q (mem_of_mem_erase hq)
    unfold f
    split
    · exact Nat.mul_le_mul hq' hq'
    · omega
  have hd : (p * ∏ q ∈ S.erase p, q) ∣ m := by
    rw [← prod_insert (s := S.erase p) (f := fun q : ℕ => q) (notMem_erase p S)]
    exact (prod_dvd_prod_of_subset _ m.primeFactors (fun q => q)
      (insert_subset hp ((erase_subset _ _).trans H.sub))).trans (Nat.prod_primeFactors_dvd m)
  have hU : (S.erase p).filter (fun q => q < p ∧ q ≤ 841) = U := by
    ext q
    simp only [U, mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨h.2.1.ne,h.1⟩,h.2⟩⟩
  have hprod : p * 841 ^ 5 ≤ 13 * 10 ^ 15 * P := by
    refine (Nat.mul_le_mul_left p ht).trans ?_
    unfold f
    rw [prod_mul_distrib, ← prod_filter, hU, ← mul_assoc]
    exact Nat.mul_le_mul_right P ((Nat.le_of_dvd H.pos hd).trans H.size.le)
  change p ≤ 290 * P
  norm_num at hprod
  omega

private lemma Scales.previous {m t : ℕ} {S : Finset ℕ} (H : Scales m S)
    (ht : t ∣ m) (ht' : 1 < t) : ∃ s, s ∣ m ∧ s < t ∧ t ≤ 290 * s := by
  let p := t.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpt : p ∣ t := Nat.minFac_dvd _
  obtain ⟨u, hu⟩ := hpt
  have hu' : 0 < u := Nat.pos_of_ne_zero fun he => by rw [he, mul_zero] at hu; omega
  by_cases h : p ≤ 290
  · refine ⟨u, (dvd_mul_left u p).trans (hu ▸ ht), ?_, ?_⟩
    · simpa only [one_mul, ← hu] using Nat.mul_lt_mul_of_pos_right hp.one_lt hu'
    · exact hu.le.trans (Nat.mul_le_mul_right u h)
  let U := S.filter (fun q => q < p ∧ q ≤ 841)
  have hsub : U ⊆ m.primeFactors := (filter_subset _ _).trans H.sub
  have hprod : (∏ q ∈ U, q) ∣ m :=
    (prod_dvd_prod_of_subset U m.primeFactors (fun x => x) hsub).trans
      (Nat.prod_primeFactors_dvd m)
  have hcop : (∏ q ∈ U, q).Coprime t := by
    rw [Nat.coprime_prod_left_iff]
    intro q hq
    have hq' := (Nat.mem_primeFactors.mp (hsub hq)).1
    apply hq'.coprime_iff_not_dvd.mpr
    intro hd
    have hle : p ≤ q := Nat.minFac_le_of_dvd hq'.one_lt hd
    exact (mem_filter.mp hq).2.1.not_ge hle
  have hpm : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp, (dvd_mul_right p u).trans (hu ▸ ht), H.pos.ne'⟩
  obtain ⟨a,ha,ha'⟩ := H.spare
  have hU : a ∈ U := mem_filter.mpr ⟨ha, by omega, by omega⟩
  have hb : p ≤ 290 * ∏ q ∈ U, q := H.bound hpm (by omega)
  rw [← mul_prod_erase U (fun x => x) hU] at hb
  obtain ⟨z, hz, hzp, hpz⟩ := first_crossing (p := p) (H.lo a ha) ha' (by omega) (U.erase a)
    (fun q hq => (mem_filter.mp (mem_of_mem_erase hq)).2.2) hb
  rw [mul_prod_erase U (fun x => x) hU] at hz
  have hut : u ∣ t := hu.symm ▸ dvd_mul_left u p
  refine ⟨z * u, ((hcop.of_dvd_left hz).of_dvd_right hut).mul_dvd_of_dvd_of_dvd
    (hz.trans hprod) (hut.trans ht), ?_, ?_⟩
  · exact (Nat.mul_lt_mul_of_pos_right hzp hu').trans_eq hu.symm
  · rw [← mul_assoc]
    exact hu.le.trans (Nat.mul_le_mul_right u hpz)

private lemma Scales.choose {m d : ℕ} {S : Finset ℕ} (H : Scales m S)
    (hlo : 205 < d) (hhi : d ≤ 59450 * m) : ∃ t, t ∣ m ∧ 205 * t < d ∧ d ≤ 59450 * t := by
  have hex : ∃ t : ℕ, t ∣ m ∧ d ≤ 59450 * t := ⟨m, dvd_refl _, hhi⟩
  let t := Nat.find hex
  obtain ⟨ht, ht'⟩ := Nat.find_spec hex
  refine ⟨t, ht, ?_, ht'⟩
  have hpos : 0 < t := Nat.pos_of_dvd_of_pos ht H.pos
  by_cases h1 : t = 1
  · omega
  obtain ⟨s, hs, hst, hts⟩ := H.previous (t := t) ht (by omega)
  have h : ¬ d ≤ 59450 * s := fun h => hst.not_ge (Nat.find_min' hex ⟨hs, h⟩)
  omega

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

private lemma bit_interval {a b k x : ℕ} (h : (b >>> a) % 2 ^ k = 2 ^ k - 1)
    (hl : a ≤ x) (hu : x - a < k) : b.testBit x = true := by
  have he : ((b >>> a) % 2 ^ k).testBit (x - a) = (2 ^ k - 1).testBit (x - a) :=
    congrArg (fun n : ℕ => n.testBit (x - a)) h
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    Nat.add_sub_of_le hl, decide_eq_true hu, Bool.true_and] at he
  exact he

private def initial (L : List ℕ) := L.filter (· ≤ 205)

private def seed_ok (N : ℕ) (L : List ℕ) : Prop :=
  (initial L).Nodup ∧ (∀ q ∈ L, q ∣ N) ∧
  718 ≤ (∑ q ∈ (initial L).toFinset, q) ∧
  (bits (initial L) >>> 98) % 2 ^ ((∑ q ∈ (initial L).toFinset, q) - 195) =
    2 ^ ((∑ q ∈ (initial L).toFinset, q) - 195) - 1 ∧
  (∀ x : Fin 98, x.val % 4 = 2 → (3 ∣ x.val ∨ 31 ∣ x.val) →
    (bits (initial L)).testBit x.val = true) ∧
  59450 + 196 ≤ (∑ q ∈ L.toFinset, q) ∧
  ∀ q ∈ L, 205 < q → q + 196 ≤ (∑ a ∈ L.toFinset.filter (· < q), a)

private instance (N : ℕ) (L : List ℕ) : Decidable (seed_ok N L) := by
  unfold seed_ok; infer_instance

private lemma seeds {r s : ℕ} (hr : r = 29 ∨ r = 31) (hs : s = 37 ∨ s = 41) :
    ∃ L, seed_ok (75 * r * s) L := by
  rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
  · exact ⟨[1, 3, 5, 15, 25, 29, 37, 75, 87, 111, 145, 185, 435,
            555, 725, 925, 1073, 2175, 2775, 3219, 5365, 16095, 26825], by decide +kernel⟩
  · exact ⟨[1, 3, 5, 15, 25, 29, 41, 75, 87, 123, 145, 205, 435,
            615, 725, 1025, 1189, 2175, 3075, 3567, 5945, 17835, 29725], by decide +kernel⟩
  · exact ⟨[1, 3, 5, 15, 25, 31, 37, 75, 93, 111, 155, 185, 465,
            555, 775, 925, 1147, 2325, 2775, 3441, 5735, 17205, 28675], by decide +kernel⟩
  · exact ⟨[1, 3, 5, 15, 25, 31, 41, 75, 93, 123, 155, 205, 465,
            615, 775, 1025, 1271, 2325, 3075, 3813, 6355, 19065, 31775], by decide +kernel⟩

private lemma seed_sums {N : ℕ} {L : List ℕ} (h : seed_ok N L) {x : ℕ}
    (hx : x + 98 ≤ ∑ a ∈ (initial L).toFinset, a)
    (hl : 98 ≤ x ∨ (x % 4 = 2 ∧ (3 ∣ x ∨ 31 ∣ x))) :
    ∃ W ⊆ (initial L).toFinset, ∑ a ∈ W, a = x := by
  apply sum_of_bit h.1
  by_cases he : 98 ≤ x
  · exact bit_interval h.2.2.2.1 he (by omega)
  obtain ⟨hm, hd⟩ := hl.resolve_left he
  exact h.2.2.2.2.1 ⟨x, by omega⟩ hm hd

private lemma seed_prefix {N t d : ℕ} {L : List ℕ} (h : seed_ok N L)
    (ht : 0 < t) (hl : 205 * t < d) (hh : d ≤ 59450 * t) :
    d + 196 ≤ ∑ q ∈ (L.toFinset.filter (fun q => q * t < d)).image (· * t), q := by
  rw [sum_image (fun a _ b _ he => Nat.eq_of_mul_eq_mul_right ht he), ← sum_mul]
  let R := L.toFinset.filter (fun q => d ≤ q * t)
  by_cases hR : R.Nonempty
  · let k := R.min' hR
    obtain ⟨hk, hk'⟩ := mem_filter.mp (R.min'_mem hR)
    have hkl : 205 < k := Nat.lt_of_mul_lt_mul_right (hl.trans_le hk')
    have hpre := h.2.2.2.2.2.2 k (List.mem_toFinset.mp hk) hkl
    have hsub : L.toFinset.filter (· < k) ⊆ L.toFinset.filter (fun q => q * t < d) := by
      intro q hq
      obtain ⟨ha,hb⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨ha, lt_of_not_ge (fun h' => hb.not_ge
        (R.min'_le q (mem_filter.mpr ⟨ha, h'⟩)))⟩
    refine le_trans ?_ (Nat.mul_le_mul_right t (hpre.trans (sum_le_sum_of_subset hsub)))
    change d ≤ k * t at hk'
    rw [add_mul]
    omega
  have hall : L.toFinset.filter (fun q => q * t < d) = L.toFinset := by
    apply filter_true_of_mem
    exact fun q hq => lt_of_not_ge fun h' => hR ⟨q, mem_filter.mpr ⟨hq,h'⟩⟩
  rw [hall]
  exact le_trans (by omega) (Nat.mul_le_mul_right t h.2.2.2.2.2.1)

/-- Remove the largest noninitial entry. If it exceeds 205 the prefix
bound guarantees that the interval and its translate overlap. Otherwise
the initial entries alone suffice. -/
private lemma extend_sums {N : ℕ} {L : List ℕ} (h : seed_ok N L) (S : Finset ℕ)
    (hs : (initial L).toFinset ⊆ S)
    (hp : ∀ q ∈ S, 205 < q → q + 196 ≤ ∑ a ∈ S.filter (· < q), a)
    (x : ℕ) (hl : 98 ≤ x) (hh : x + 98 ≤ ∑ a ∈ S, a) :
    ∃ W ⊆ S, ∑ a ∈ W, a = x := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    by_cases he : (S \ (initial L).toFinset).Nonempty
    · let q := (S \ (initial L).toFinset).max' he
      have hq : q ∈ S \ (initial L).toFinset := max'_mem _ he
      obtain ⟨hqS,hqA⟩ := mem_sdiff.mp hq
      have hsub : (initial L).toFinset ⊆ S.erase q := by
        intro a ha
        exact mem_erase.mpr ⟨fun e => hqA (e ▸ ha), hs ha⟩
      have hprefix : ∀ a ∈ S, 205 < a → a ≤ q → S.filter (· < a) ⊆ S.erase q := by
        intro a _ _ ha b hb
        exact mem_erase.mpr ⟨((mem_filter.mp hb).2.trans_le ha).ne, (mem_filter.mp hb).1⟩
      have htotal : q + 196 ≤ ∑ a ∈ S.erase q, a := by
        by_cases hbig : 205 < q
        · exact (hp q hqS hbig).trans (sum_le_sum_of_subset (hprefix q hqS hbig le_rfl))
        exact le_trans (by omega) (h.2.2.1.trans (sum_le_sum_of_subset hsub))
      have hstep : ∀ a ∈ S.erase q, 205 < a → a + 196 ≤ ∑ b ∈ (S.erase q).filter (· < a), b := by
        intro a ha hbig
        have ha' := mem_of_mem_erase ha
        have haq : a ≤ q := by
          apply le_max' (S \ (initial L).toFinset) a
          refine mem_sdiff.mpr ⟨ha', ?_⟩
          intro hm
          have hl' := (List.mem_filter.mp (List.mem_toFinset.mp hm)).2
          exact hbig.not_ge (of_decide_eq_true hl')
        refine (hp a ha' hbig).trans (sum_le_sum_of_subset ?_)
        intro b hb
        exact mem_filter.mpr ⟨hprefix a ha' hbig haq hb, (mem_filter.mp hb).2⟩
      have ih' := ih (S.erase q) (erase_ssubset hqS) hsub hstep
      by_cases hfit : x + 98 ≤ ∑ a ∈ S.erase q, a
      · obtain ⟨U,hu,hu'⟩ := ih' x hl hfit
        exact ⟨U, hu.trans (erase_subset _ _), hu'⟩
      have hsum := sum_erase_add S (fun a : ℕ => a) hqS
      obtain ⟨U,hu,hu'⟩ := ih' (x - q) (by omega) (by omega)
      have hnot : q ∉ U := fun h' => notMem_erase _ _ (hu h')
      exact ⟨insert q U, insert_subset hqS (hu.trans (erase_subset _ _)), by
        rw [sum_insert hnot, hu']; omega⟩
    have heq : S = (initial L).toFinset := by
      exact Subset.antisymm (fun a ha => Classical.byContradiction fun h' => he ⟨a, mem_sdiff.mpr ⟨ha,h'⟩⟩) hs
    subst S
    exact seed_sums h hh (.inl hl)

private lemma divisor_sums {N m x : ℕ} {L : List ℕ} {S : Finset ℕ}
    (h : seed_ok N L) (hl : 80475 ≤ N) (hh : N ≤ 95325) (hm : Scales m S)
    (he : n = N * m) (hx : x + 98 ≤ ∑ a ∈ n.properDivisors, a)
    (hmod : x % 4 = 2) (hd : 3 ∣ x ∨ 31 ∣ x) :
    ∃ W ⊆ n.properDivisors, ∑ a ∈ W, a = x := by
  have hn : 80475 ≤ n := hl.trans (he.symm ▸ Nat.le_mul_of_pos_right N hm.pos)
  have hsub : (initial L).toFinset ⊆ n.properDivisors := by
    intro q hq
    obtain ⟨hq',hle⟩ := List.mem_filter.mp (List.mem_toFinset.mp hq)
    have hle' : q ≤ 205 := of_decide_eq_true hle
    exact Nat.mem_properDivisors.mpr ⟨(h.2.1 q hq').trans ⟨m, he⟩, by omega⟩
  by_cases hg : 98 ≤ x
  · refine extend_sums h _ hsub ?_ x hg hx
    intro d hd hd'
    obtain ⟨hdvd,hlt⟩ := Nat.mem_properDivisors.mp hd
    have hhi : d ≤ 59450 * m := by
      obtain ⟨k,hk⟩ := hdvd
      have hk' : 1 < k := by
        by_contra! hle
        exact hlt.not_ge (hk.le.trans ((Nat.mul_le_mul_left d hle).trans_eq (mul_one _)))
      have : d * 2 ≤ n := (Nat.mul_le_mul_left d hk').trans hk.ge
      have hn' := he.le.trans (Nat.mul_le_mul_right m hh)
      omega
    obtain ⟨t,ht,htl,hth⟩ := hm.choose hd' hhi
    refine (seed_prefix h (Nat.pos_of_dvd_of_pos ht hm.pos) htl hth).trans
      (sum_le_sum_of_subset ?_)
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨hb',hlt'⟩ := mem_filter.mp hb
    have hdvd' : b * t ∣ n := he.symm ▸ Nat.mul_dvd_mul (h.2.1 b (List.mem_toFinset.mp hb')) ht
    exact mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ⟨hdvd', hlt'.trans hlt⟩,hlt'⟩
  obtain ⟨W,hw,hw'⟩ := seed_sums h (le_trans (by omega) h.2.2.1) (.inr ⟨hmod,hd⟩)
  exact ⟨W,hw.trans hsub,hw'⟩

private lemma apply_seed (H : Support n T e) (ho : Odd n) (ha : n.Abundant) (h3 : 3 ∣ n)
    {N m : ℕ} {S : Finset ℕ} {L : List ℕ} (hL : seed_ok N L)
    (hlo : 80475 ≤ N) (hhi : N ≤ 95325) (scales : Scales m S) (he : n = N * m) :
    n.Pseudoperfect := by
  have hm := scales.pos
  let x := sigma 1 n - 2 * n
  have hx : x % 4 = 2 := by
    have h4 : 4 ∣ sigma 1 n := by
      conv_rhs => rw [H.sigma_parts]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have hab := H.abundant
    have hodd := Nat.odd_iff.mp ho
    unfold x
    clear * - hab h4 hodd
    omega
  have hd : 3 ∣ x ∨ 31 ∣ x := by
    rcases H.residue with h | ⟨h,h'⟩
    · exact .inl (Nat.dvd_sub h (dvd_mul_of_dvd_right h3 _))
    · exact .inr (Nat.dvd_sub h' (dvd_mul_of_dvd_right h _))
  have hn' := hlo.trans (he.symm ▸ Nat.le_mul_of_pos_right N hm)
  have hxle : x + 98 ≤ ∑ a ∈ n.properDivisors, a := by
    unfold x
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Abundant at ha
    clear * - ha hn'
    omega
  obtain ⟨W,hw,hw'⟩ := divisor_sums hL hlo hhi scales he hxle hx hd
  refine ⟨ho.pos, n.properDivisors \ W, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun d : ℕ => d) hw
  unfold x at hw'
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hw'
  unfold Nat.Abundant at ha
  clear * - ha hdiff hw'
  omega

/-- The abundant number need not be primitive. The upper bound on the
valuation of five and the presence of 29 or 31 are also unnecessary. -/
private lemma late_case (hn : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (h3 : 3 ∣ n) (hc : n.primeFactors.card = 10) (h9 : ¬ 9 ∣ n)
    (h7 : ¬ 7 ∣ n) (h25 : 25 ∣ n)
    (hmid : ¬ 11 ∣ n ∧ ¬ 13 ∣ n ∧ ¬ 17 ∣ n ∧ ¬ 19 ∣ n) (h23 : ¬ 23 ∣ n) :
    n.Pseudoperfect := by
  let T := (n.primeFactors.erase 3).erase 5
  have H : Support n T (n.factorization 5) := get_support hn ho ha h3 hc h9 h7 h25 hmid h23
  obtain ⟨r,hr,hrT⟩ : ∃ r, (r = 29 ∨ r = 31) ∧ r ∈ T := by
    rcases H.first with h | h
    · exact ⟨29,.inl rfl,h⟩
    · exact ⟨31,.inr rfl,h⟩
  obtain ⟨s,hs,hsT⟩ : ∃ s, (s = 37 ∨ s = 41) ∧ s ∈ T := by
    rcases H.presence with h | h
    · exact ⟨37,.inl rfl,h⟩
    · exact ⟨41,.inr rfl,h⟩
  let N := 75 * r * s
  have hlo : 80475 ≤ N := by unfold N; rcases hr with rfl | rfl <;> omega
  have hhi : N ≤ 95325 := by unfold N; rcases hr with rfl | rfl <;> omega
  have h75 := (by decide : Nat.Coprime 3 25).mul_dvd_of_dvd_of_dvd h3 h25
  have hN : N ∣ n := by
    have hcop : Nat.Coprime 75 r := by rcases hr with rfl | rfl <;> decide
    have hcop' : Nat.Coprime (75 * r) s := by
      rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> decide
    exact hcop'.mul_dvd_of_dvd_of_dvd (hcop.mul_dvd_of_dvd_of_dvd h75 (H.factor hrT)) (H.factor hsT)
  obtain ⟨m,he⟩ := hN
  have hm : 0 < m := Nat.pos_of_dvd_of_pos (show m ∣ n from ⟨N, he.trans (mul_comm _ _)⟩) ho.pos
  have hsT' : s ∈ T.erase r := mem_erase.mpr ⟨by omega, hsT⟩
  have scales : Scales m ((T.erase r).erase s) := by
    refine ⟨hm, ?_, ?_, ?_, fun q hq => H.lo q (mem_of_mem_erase (mem_of_mem_erase hq)),
      H.spare hrT hsT'⟩
    · have h := (Nat.mul_le_mul_right m hlo).trans (he.ge.trans hn.le)
      norm_num at h ⊢
      omega
    · intro q hq
      obtain ⟨hqs,hq'⟩ := mem_erase.mp hq
      obtain ⟨hqr,hqT⟩ := mem_erase.mp hq'
      have hp := H.prime q hqT
      have hq75 : ¬ q ∣ 75 := by
        intro hd
        have hq' := H.lo q hqT
        rcases hp.dvd_mul.mp (show q ∣ 3 * 5 ^ 2 from hd) with h | h
        · have := Nat.le_of_dvd (by decide : 0 < 3) h
          omega
        have := Nat.le_of_dvd (by decide : 0 < 5) (hp.dvd_of_dvd_pow h)
        omega
      have hqn : ¬ q ∣ N := by
        unfold N
        rw [hp.dvd_mul, hp.dvd_mul]
        exact fun h => h.elim (fun u => u.elim hq75
          (fun v => hqr ((Nat.prime_dvd_prime_iff_eq hp (H.prime r hrT)).mp v)))
          (fun v => hqs ((Nat.prime_dvd_prime_iff_eq hp (H.prime s hsT)).mp v))
      exact Nat.mem_primeFactors.mpr ⟨hp, (hp.dvd_mul.mp (he ▸ H.factor hqT : q ∣ N * m)).resolve_left hqn,
        hm.ne'⟩
    · rw [card_erase_of_mem hsT', card_erase_of_mem hrT, H.card]
  obtain ⟨L,hL⟩ := seeds hr hs
  exact apply_seed H ho ha h3 hL hlo hhi scales he

end OddWeirdLate

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro n hn ho ha _ h3 hc h9 _ h7 h25 _ hmid h23 _
  exact OddWeirdLate.late_case hn ho ha h3 hc h9 h7 h25 hmid h23

