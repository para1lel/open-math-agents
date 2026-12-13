import OMAReductions.R_oeis_a348506_R1_H2_R1

/-!
# An even integral ratio of ordinary to unitary divisor sums

Antti Karttunen's question, following @loopstudioapp (#67001) and
@Air-crypto (#173032, merged in #175414). Related work includes @pRizz
on removing the largest prime and @connoranderson (#269109) on bounded
exponents at fixed support for the odd quotient. We use the parent's
valuation balance as in the latter proof. The telescope is adapted from
@para1lel #277683.

Keep 2 if repeated and all odd blocks with exponent at least three.
For this fixed core the dyadic budget W bounds both the quotient c and
the number of additional squares j, with j + v₂(c) = W. The missing
primes solve a product equation between Φ₃ and Φ₄. For every nonempty
remainder, the reduced target X/Y gives two congruence sieves and bounds
the least prime from both sides. Its final prime is exactly ⌊Y/(X−Y)⌋.
The scaled numerator at most cubes on deletion, giving an explicit finite
search per core. Both uniform exclusions over the cores remain open.
-/

namespace OMA.R_oeis_a348506_R1_H2_R1_H2_R1
open Finset ArithmeticFunction

set_option maxHeartbeats 850000 in
private lemma telescope96 (s : Finset ℕ) (hl : ∀ p ∈ s, 2 ≤ p) :
    (∏ p ∈ s, p) ≤ (s.card+1)*(∏ p ∈ s, (p-1)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · let p := s.max' hn
      have hp : p ∈ s := max'_mem _ hn
      have hsub : s ⊆ Icc 2 p := fun q hq => mem_Icc.mpr ⟨hl q hq, le_max' _ _ hq⟩
      have hc := card_le_card hsub
      rw [Nat.card_Icc] at hc
      have hmax : s.card+1 ≤ p := by have := hl p hp; omega
      have hi := ih (s.erase p) (erase_ssubset hp) (fun q hq => hl q (mem_of_mem_erase hq))
      have hs : p*((s.erase p).card+1) ≤ (s.card+1)*(p-1) := by
        rw [card_erase_of_mem hp, Nat.sub_add_cancel (card_pos.mpr hn)]
        nlinarith only [hmax, show p-1+1 = p by omega]
      rw [← mul_prod_erase _ _ hp, ← mul_prod_erase _ (fun p => p-1) hp]
      refine (Nat.mul_le_mul_left p hi).trans ?_
      rw [← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul_right _ hs
    · simp [not_nonempty_iff_eq_empty.mp hn]


set_option maxHeartbeats 850000 in
private lemma cap97 {s : Finset ℕ} {c : ℕ} (hp : ∀ p ∈ s, Nat.Prime p)
    (he : c * (∏ p ∈ s, (p-1)) < ∏ p ∈ s,p) : c ≤ s.card := by
  have ht := telescope96 s (fun p h => (hp p h).two_le)
  exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_right (he.trans_le ht) (Nat.zero_le _))

set_option maxHeartbeats 850000 in
private lemma budget97 {s : Finset ℕ} {e : ℕ → ℕ} {c : ℕ} (hc : 4 ≤ c) (hc' : Even c)
    (hv : (padicValNat 2 c : ℤ) = ∑ p ∈ s, (if p = 2 then 0 else
      if Even (e p) then -1 else (padicValNat 2 (e p+1) : ℤ) - 1)) :
    let t := s.filter fun p => p ≠ 2 ∧ e p = 2
    let h := s \ t
    let W := ∑ p ∈ h, (if p = 2 then 0 else
      if Even (e p) then -1 else (padicValNat 2 (e p+1) : ℤ) - 1)
    (t.card:ℤ) + padicValNat 2 c = W ∧ t.card < W.toNat := by
  intro t h W
  have ht : t ⊆ s := filter_subset _ _
  rw [←sum_sdiff ht] at hv
  have htwo : 0 < padicValNat 2 c := by
    have hfac := Nat.Prime.factorization_pos_of_dvd Nat.prime_two (show c ≠ 0 by omega) (even_iff_two_dvd.mp hc')
    rwa [Nat.factorization_def _ Nat.prime_two] at hfac
  have hneg : (∑ p ∈ t, (if p = 2 then 0 else
      if Even (e p) then -1 else (padicValNat 2 (e p+1) : ℤ) - 1)) = -(t.card:ℤ) := by
    trans ∑ _p ∈ t, (-1:ℤ)
    · refine sum_congr rfl fun p hp => ?_
      obtain ⟨_,h2,h3⟩ := mem_filter.mp hp
      rw [if_neg h2, h3, if_pos (by decide : Even 2)]
    · simp
  rw [hneg] at hv
  change (padicValNat 2 c:ℤ) = W + - (t.card:ℤ) at hv
  omega

set_option maxHeartbeats 850000 in
private lemma ratio97 {s : Finset ℕ} {e : ℕ → ℕ} {c : ℕ}
    (he : (∏ p ∈ s, ∑ i ∈ range (e p + 1), p^i) = (∏ p ∈ s, (1+p^(e p))) * c) :
    let t := s.filter fun p => p ≠ 2 ∧ e p = 2
    let h := s \ t
    let A := (∏ p ∈ h, (1+p^(e p))) * c
    let B := ∏ p ∈ h, ∑ i ∈ range (e p + 1), p^i
    A*(∏ p ∈ t,(p^2+1))= B*(∏ p ∈ t,(p^2+p+1)) := by
  intro t h A B
  have ht : t ⊆ s := filter_subset _ _
  rw [←prod_sdiff ht,←prod_sdiff ht] at he
  have h1 : (∏ p ∈ t, (1+p^(e p))) = ∏ p ∈ t, (p^2+1) := by
    refine prod_congr rfl fun p hp => ?_
    rw [(mem_filter.mp hp).2.2,add_comm]
  have h2 : (∏ p ∈ t, ∑ i ∈ range (e p + 1), p^i) = ∏ p ∈ t,(p^2+p+1) := by
    refine prod_congr rfl fun p hp => ?_
    rw [(mem_filter.mp hp).2.2]
    simp [sum_range_succ];ring
  rw [h1,h2,mul_right_comm _ _ c] at he
  exact he.symm

-- Adapted from @para1lel #277507 (a95/Sieve.lean), following @para1lel's
-- a94/Four.lean, a84 sieve and #276900, and the earlier a69 and a83b work.
-- Credit also to @Value-DD (#129237), @JeremyDevs, @William7743 (receipt
-- 77330 and #2264036) and @baenregod (#125650) for the preceding problems.
-- The product increases if we replace larger primes by smaller allowed ones.
set_option maxHeartbeats 850000 in
private lemma sieve_count97 {s : Finset ℕ} (hp : ∀ p ∈ s, Nat.Prime p)
    (he : 4*(∏ p ∈ s, (p-1)) < ∏ p ∈ s, p)
    (d D k : ℕ) (hd : ∀ p ∈ s, d ≤ p) (hD : 1 < D)
    (hc : let l := (List.range D).filter fun r => decide (d ≤ r ∧ Nat.Prime r)
          k ≤ l.length ∧ l.prod ≤ 4*(l.map (fun r => r-1)).prod) : k+1 ≤ s.card := by
  by_contra! hk
  let l := (List.range D).filter fun r => decide (d ≤ r ∧ Nat.Prime r)
  let t := l.toFinset
  have hl : l.Nodup := List.nodup_range.filter _
  have ht (r : ℕ) (hr : r ∈ t) : 1 < r ∧ r ≤ D := by
    obtain ⟨hrD,hr'⟩ := List.mem_filter.mp (List.mem_toFinset.mp hr)
    exact ⟨(of_decide_eq_true hr' : d ≤ r ∧ r.Prime).2.one_lt, (List.mem_range.mp hrD).le⟩
  have hout (r : ℕ) (hr : r ∈ s) (hrt : r ∉ t) : D ≤ r := by
    by_contra! hlt
    exact hrt (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr hlt,
      decide_eq_true ⟨hd r hr, hp r hr⟩⟩))
  have hdiff : (s \ t).card ≤ (t \ s).card := by
    have hcard : s.card ≤ t.card := by
      unfold t
      rw [List.toFinset_card_of_nodup hl]
      exact (Nat.le_of_lt_succ hk).trans hc.1
    have h₁ := card_sdiff_add_card_inter t s
    have h₂ := card_sdiff_add_card_inter s t
    rw [inter_comm] at h₂
    omega
  let w := fun r : ℕ => (r : ℚ) / (r-1 : ℕ)
  have mono {x y : ℕ} (hx : 1 < x) (hxy : x ≤ y) : w y ≤ w x := by
    unfold w
    rw [div_le_div_iff₀ (by exact_mod_cast Nat.sub_pos_of_lt (hx.trans_le hxy))
      (by exact_mod_cast Nat.sub_pos_of_lt hx), Nat.cast_sub hx.le,
      Nat.cast_sub (hx.le.trans hxy), Nat.cast_one]
    linarith only [show (x:ℚ) ≤ y by exact_mod_cast hxy]
  have hw : 1 ≤ w D := by
    unfold w
    rw [one_le_div (by exact_mod_cast Nat.sub_pos_of_lt hD)]
    exact_mod_cast Nat.sub_le D 1
  have hnn (r : ℕ) : 0 ≤ w r := by unfold w; positivity
  have hprod : (∏ r ∈ s, w r) ≤ ∏ r ∈ t, w r := by
    rw [← prod_inter_mul_prod_sdiff s t, ← prod_inter_mul_prod_sdiff t s, inter_comm t s]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun r _ => hnn r)
    calc
      _ ≤ ∏ _r ∈ s \ t, w D := prod_le_prod (fun r _ => hnn r) fun r hr =>
        mono hD (hout r (mem_sdiff.mp hr).1 (mem_sdiff.mp hr).2)
      _ ≤ ∏ _r ∈ t \ s, w D := by
        simpa only [prod_const] using pow_le_pow_right₀ hw hdiff
      _ ≤ _ := prod_le_prod (fun _ _ => hnn _) fun r hr =>
        (ht r (mem_sdiff.mp hr).1).elim fun h k' => mono h k'
  have hs0 : 0 < ∏ r ∈ s, (r-1) := prod_pos fun r hr => Nat.sub_pos_of_lt (hp r hr).one_lt
  have ht0 : 0 < ∏ r ∈ t, (r-1) := prod_pos fun r hr => Nat.sub_pos_of_lt (ht r hr).1
  have hlarge : 4 < ∏ r ∈ s, w r := by
    unfold w
    rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, lt_div_iff₀ (by exact_mod_cast hs0)]
    exact_mod_cast he
  have hsmall : (∏ r ∈ t, w r) ≤ 4 := by
    unfold w
    rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
      div_le_iff₀ (by exact_mod_cast ht0), show t = l.toFinset from rfl,
      List.prod_toFinset _ hl, List.prod_toFinset _ hl, List.map_id']
    exact_mod_cast hc.2
  exact hlarge.not_ge (hprod.trans hsmall)

-- The first 3, 20 and 139 allowed primes end at 5, 73 and 811 respectively.
set_option maxHeartbeats 850000 in
private lemma sieve97 {s : Finset ℕ} (hp : ∀ p ∈ s, Nat.Prime p)
    (he : 4*(∏ p ∈ s, (p-1)) < ∏ p ∈ s, p) :
    4 ≤ s.card ∧ (2 ∉ s → 21 ≤ s.card) ∧ (2 ∉ s → 3 ∉ s → 140 ≤ s.card) := by
  refine ⟨sieve_count97 hp he 2 6 3 (fun p h => (hp p h).two_le) (by decide) (by decide +kernel),
    fun h₂ => sieve_count97 hp he 3 74 20 ?_ (by decide) (by decide +kernel),
    fun h₂ h₃ => sieve_count97 hp he 4 812 139 ?_ (by decide) (by decide +kernel)⟩
  · intro p h
    have hne : p ≠ 2 := fun e => h₂ (e ▸ h)
    have := (hp p h).two_le
    omega
  · intro p h
    have hne : p ≠ 2 := fun e => h₂ (e ▸ h)
    have hne' : p ≠ 3 := fun e => h₃ (e ▸ h)
    have := (hp p h).two_le
    omega

set_option maxHeartbeats 850000 in
private lemma min97_prod {s : Finset ℕ} {p : ℕ} (hp : ∀ q ∈ s, p ≤ q)
    (hn : s.Nonempty) :
    p * (∏ q ∈ s, (q ^ 2 + q + 1)) < p * (∏ q ∈ s, (q ^ 2 + 1)) +
      s.card * (∏ q ∈ s, (q ^ 2 + q + 1)) := by
  induction s using Finset.induction_on with
  | empty => simp at hn
  | @insert q t hq ih =>
    have hpm := hp q (mem_insert_self q t)
    have hi : p * (∏ x ∈ t, (x ^ 2 + x + 1)) ≤ p * (∏ x ∈ t, (x ^ 2 + 1)) +
        t.card * (∏ x ∈ t, (x ^ 2 + x + 1)) := by
      by_cases ht : t.Nonempty
      · exact (ih (fun x hx => hp x (mem_insert_of_mem hx)) ht).le
      · simp [not_nonempty_iff_eq_empty.mp ht]
    have hpos : 0 < ∏ x ∈ t, (x ^ 2 + x + 1) := prod_pos fun _ _ => by positivity
    have hqg : q ^ 2 + 1 ≤ q ^ 2 + q + 1 := by omega
    have hpq : p * q < q ^ 2 + q + 1 := by nlinarith
    rw [prod_insert hq, prod_insert hq, card_insert_of_notMem hq]
    linarith only [Nat.mul_le_mul_left (q ^ 2 + 1) hi,
      Nat.mul_lt_mul_of_pos_right hpq hpos,
      Nat.mul_le_mul_right (t.card * (∏ x ∈ t, (x ^ 2 + x + 1))) hqg]

set_option maxHeartbeats 850000 in
private lemma min97 {s : Finset ℕ} {A B : ℕ} (ha : 0 < A) (hb : 0 < B)
    (hp : ∀ p ∈ s, 2 ≤ p)
    (he : A * (∏ p ∈ s, (p ^ 2 + 1)) = B * (∏ p ∈ s, (p ^ 2 + p + 1)))
    (hn : s.Nonempty) :
    let p := s.min' hn
    B < A ∧ B / (A - B) ≤ p ∧ p * (A - B) < s.card * A ∧
      (s.card = 1 → p = B / (A - B)) := by
  intro p
  have hpm : p ∈ s := min'_mem s hn
  have hp2 := hp p hpm
  have hlow : B * (p ^ 2 + p + 1) ≤ A * (p ^ 2 + 1) := by
    have he' := he
    rw [← mul_prod_erase s (fun q => q ^ 2 + 1) hpm,
      ← mul_prod_erase s (fun q => q ^ 2 + q + 1) hpm, ← mul_assoc, ← mul_assoc] at he'
    have ht : (∏ q ∈ s.erase p, (q ^ 2 + 1)) ≤ ∏ q ∈ s.erase p, (q ^ 2 + q + 1) :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => by omega)
    exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ ht).trans he'.ge)
      (prod_pos fun _ _ => by positivity)
  have hba : B < A := Nat.lt_of_mul_lt_mul_right
    ((Nat.mul_lt_mul_of_pos_left (show p ^ 2 + 1 < p ^ 2 + p + 1 by omega) hb).trans_le hlow)
  have hd := Nat.sub_pos_of_lt hba
  have hsum := Nat.sub_add_cancel hba.le
  have hdE := congrArg (fun x => x * (p ^ 2 + 1)) hsum
  have hdiv : B / (A - B) ≤ p := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hd).2
    apply Nat.lt_of_mul_lt_mul_right (a := p)
    have hlt : p ^ 2 + 1 < (p + 1) * p := by nlinarith
    linarith only [hlow, hdE, Nat.mul_lt_mul_of_pos_left hlt hd]
  refine ⟨hba, hdiv, ?_, ?_⟩
  · have hu := min97_prod (p := p) (fun q hq => min'_le s q hq) hn
    apply Nat.lt_of_mul_lt_mul_right (a := ∏ q ∈ s, (q ^ 2 + q + 1))
    linarith only [Nat.mul_lt_mul_of_pos_left hu ha, congrArg (fun x => p * x) he,
      congrArg (fun x => p * x * (∏ q ∈ s, (q ^ 2 + q + 1))) hsum]
  · intro hc
    have hs : s = {p} := by
      obtain ⟨x, hx⟩ := card_eq_one.mp hc
      rw [hx] at hpm
      rw [mem_singleton.mp hpm]
      exact hx
    have he' : A * (p ^ 2 + 1) = B * (p ^ 2 + p + 1) := by
      simpa only [hs, prod_singleton] using he
    apply le_antisymm _ hdiv
    apply (Nat.le_div_iff_mul_le hd).2
    apply Nat.le_of_mul_le_mul_right (c := p) _ (by omega)
    linarith only [he', hdE, hd]

-- The Φ₃ and Φ₄ restrictions follow from Mathlib's order and quadratic character
-- lemmas for ZMod. No external proof is used.
set_option maxHeartbeats 850000 in
private lemma mod97 {s : Finset ℕ} {A B : ℕ} (ha : 0 < A) (hb : 0 < B)
    (he : A * (∏ p ∈ s, (p ^ 2 + 1)) = B * (∏ p ∈ s, (p ^ 2 + p + 1))) :
    (∀ q : ℕ, q.Prime → q ∣ A / Nat.gcd A B → q = 3 ∨ q % 3 = 1) ∧
    (∀ q : ℕ, q.Prime → q ∣ B / Nat.gcd A B → q = 2 ∨ q % 4 = 1) := by
  have hc := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left B ha)
  have he' : A / Nat.gcd A B * (∏ p ∈ s, (p ^ 2 + 1)) =
      B / Nat.gcd A B * (∏ p ∈ s, (p ^ 2 + p + 1)) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_right A hb)
    rwa [← mul_assoc, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left A B),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right A B)]
  constructor
  · intro q hq hd
    have h : q ∣ ∏ p ∈ s, (p ^ 2 + p + 1) :=
      hd.trans (hc.dvd_of_dvd_mul_left ⟨_, he'.symm⟩)
    obtain ⟨p, _, hp⟩ := hq.prime.exists_mem_finset_dvd h
    let : Fact q.Prime := ⟨hq⟩
    have h0 := (ZMod.natCast_eq_zero_iff _ q).mpr hp
    push_cast at h0
    by_cases h1 : (p : ZMod q) = 1
    · left
      apply (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
      apply (ZMod.natCast_eq_zero_iff 3 q).mp
      rw [h1] at h0
      push_cast
      linear_combination h0
    · right
      have hp0 : (p : ZMod q) ≠ 0 := fun hz => by simp [hz] at h0
      have h3 : (p : ZMod q) ^ 3 = 1 := by
        linear_combination ((p : ZMod q) - 1) * h0
      have hd3 := ZMod.orderOf_dvd_card_sub_one hp0
      rw [orderOf_eq_prime h3 h1] at hd3
      have := hq.two_le
      omega
  · intro q hq hd
    have h : q ∣ ∏ p ∈ s, (p ^ 2 + 1) :=
      hd.trans (hc.symm.dvd_of_dvd_mul_left ⟨_, he'⟩)
    obtain ⟨p, _, hp⟩ := hq.prime.exists_mem_finset_dvd h
    let : Fact q.Prime := ⟨hq⟩
    have h0 := (ZMod.natCast_eq_zero_iff _ q).mpr hp
    push_cast at h0
    have h4 := ZMod.mod_four_ne_three_of_sq_eq_neg_one (eq_neg_of_add_eq_zero_left h0)
    have := hq.eq_two_or_odd
    omega

-- Delete the smallest missing square. The scaled numerator at most cubes.
set_option maxHeartbeats 850000 in
private lemma height97 {s : Finset ℕ} {A B : ℕ} (ha : 0<A) (hb : 0<B)
    (hp : ∀ p ∈ s, 2 ≤ p)
    (he : A*(∏ p ∈ s,(p^2+1))= B*(∏ p ∈ s,(p^2+p+1))) :
    ∀ p ∈ s, p < (s.card*A)^(3^s.card) := by
  induction s using Finset.strongInductionOn generalizing A B with
  | _ s ih =>
    intro q hq
    have hn : s.Nonempty := ⟨q,hq⟩
    let p := s.min' hn
    have hmem : p ∈ s := min'_mem s hn
    have hp' := hp p hmem
    obtain ⟨hlt,_,hmax,_⟩ := min97 ha hb hp he hn
    have hbound : p < s.card*A := (Nat.le_mul_of_pos_right p (Nat.sub_pos_of_lt hlt)).trans_lt hmax
    by_cases h : q=p
    · rw [h];exact hbound.trans_le (Nat.le_self_pow (by positivity) _)
    rw [← mul_prod_erase _ _ hmem,← mul_prod_erase _ (fun r => r^2+r+1) hmem,
      ← mul_assoc, ← mul_assoc B] at he
    have hh := ih (s.erase p) (erase_ssubset hmem) (by positivity) (by positivity)
      (fun r hr => hp r (mem_of_mem_erase hr)) he q (mem_erase.mpr ⟨h,hq⟩)
    have hcard : s.card = (s.erase p).card+1 := by
      rw [card_erase_of_mem hmem];have := card_pos.mpr hn;omega
    have hsq : p^2+1 ≤ (s.card*A)^2 := by nlinarith only [hbound]
    apply hh.trans_le
    rw [show 3^s.card=3*3^(s.erase p).card by conv_lhs => rw [hcard,pow_succ'],pow_mul]
    apply Nat.pow_le_pow_left
    rw [← mul_assoc,pow_succ' (s.card*A) 2]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right A (by omega)) hsq

set_option maxHeartbeats 850000 in
private lemma target97 {s : Finset ℕ} {A B : ℕ} (ha : 0<A) (hb : 0<B)
    (hp : ∀ p ∈ s, 2 ≤ p)
    (he : A*(∏ p ∈ s,(p^2+1))= B*(∏ p ∈ s,(p^2+p+1))) :
    ∀ t : Finset ℕ, t ⊆ s → ∀ hn : t.Nonempty,
      let X := A*(∏ p ∈ s \ t,(p^2+1))
      let Y := B*(∏ p ∈ s \ t,(p^2+p+1))
      let p := t.min' hn
      Y<X ∧ Y/(X-Y) ≤ p ∧ p*(X-Y)<t.card*X ∧ (t.card=1 → p=Y/(X-Y)) ∧
      (∀ q : ℕ, q.Prime → q ∣ X / Nat.gcd X Y → q = 3 ∨ q%3=1) ∧
      (∀ q : ℕ, q.Prime → q ∣ Y / Nat.gcd X Y → q = 2 ∨ q%4=1) := by
  intro t ht hn X Y p
  have he' : X*(∏ p ∈ t,(p^2+1))= Y*(∏ p ∈ t,(p^2+p+1)) := by
    unfold X Y
    rw [mul_assoc, mul_assoc B,prod_sdiff ht,prod_sdiff ht];exact he
  have hx : 0<X := Nat.mul_pos ha (prod_pos (fun _ _ => by positivity))
  have hy : 0<Y := Nat.mul_pos hb (prod_pos (fun _ _ => by positivity))
  obtain ⟨h1,h2,h3,h4⟩ := min97 hx hy (fun q hq => hp q (ht hq)) he' hn
  exact ⟨h1,h2,h3,h4,mod97 hx hy he'⟩

def H1 : Prop :=
  ∀ (h : Finset ℕ) (e : ℕ → ℕ), 2 ∈ h →
    (∀ p ∈ h, p.Prime ∧ 2 ≤ e p ∧ (p ≠ 2 → 3 ≤ e p)) →
    let W := ∑ p ∈ h, (if p = 2 then 0 else
      if Even (e p) then -1 else (padicValNat 2 (e p+1) : ℤ) - 1)
    ∀ c ∈ Icc 4 (h.card+W.toNat), Even c →
      let A := (∏ p ∈ h, (1+p^(e p))) * c
      let B := ∏ p ∈ h, ∑ i ∈ range (e p + 1), p^i
      ∀ t : Finset ℕ, Disjoint h t → (t.card:ℤ) + padicValNat 2 c = W →
        (∀ p ∈ t, p.Prime ∧ p ≠ 2 ∧ p < (t.card*A)^(3^t.card)) →
        let s := h ∪ t
        c ≤ s.card → 4 ≤ s.card →
        c * (∏ p ∈ s, (p-1)) < (∏ p ∈ s, p) →
        (∀ v : Finset ℕ, v ⊆ t → ∀ hn : v.Nonempty,
          let X := A*(∏ p ∈ t \ v,(p^2+1))
          let Y := B*(∏ p ∈ t \ v,(p^2+p+1))
          let p := v.min' hn
          Y<X ∧ Y/(X-Y) ≤ p ∧ p*(X-Y)<v.card*X ∧ (v.card=1 → p=Y/(X-Y)) ∧
          (∀ q : ℕ, q.Prime → q ∣ X / Nat.gcd X Y → q = 3 ∨ q%3=1) ∧
          (∀ q : ℕ, q.Prime → q ∣ Y / Nat.gcd X Y → q = 2 ∨ q%4=1)) →
        A*(∏ p ∈ t,(p^2+1)) ≠ B*(∏ p ∈ t,(p^2+p+1))

def H2 : Prop :=
  ∀ (h : Finset ℕ) (e : ℕ → ℕ), 2 ∉ h →
    (∀ p ∈ h, p.Prime ∧ 2 ≤ e p ∧ (p ≠ 2 → 3 ≤ e p)) →
    let W := ∑ p ∈ h, (if p = 2 then 0 else
      if Even (e p) then -1 else (padicValNat 2 (e p+1) : ℤ) - 1)
    ∀ c ∈ Icc 4 (h.card+W.toNat), Even c →
      let A := (∏ p ∈ h, (1+p^(e p))) * c
      let B := ∏ p ∈ h, ∑ i ∈ range (e p + 1), p^i
      ∀ t : Finset ℕ, Disjoint h t → (t.card:ℤ) + padicValNat 2 c = W →
        (∀ p ∈ t, p.Prime ∧ p ≠ 2 ∧ p < (t.card*A)^(3^t.card)) →
        let s := h ∪ t
        c ≤ s.card → 21 ≤ s.card → (3 ∉ s → 140 ≤ s.card) →
        c * (∏ p ∈ s, (p-1)) < (∏ p ∈ s, p) →
        (∀ v : Finset ℕ, v ⊆ t → ∀ hn : v.Nonempty,
          let X := A*(∏ p ∈ t \ v,(p^2+1))
          let Y := B*(∏ p ∈ t \ v,(p^2+p+1))
          let p := v.min' hn
          Y<X ∧ Y/(X-Y) ≤ p ∧ p*(X-Y)<v.card*X ∧ (v.card=1 → p=Y/(X-Y)) ∧
          (∀ q : ℕ, q.Prime → q ∣ X / Nat.gcd X Y → q = 3 ∨ q%3=1) ∧
          (∀ q : ℕ, q.Prime → q ∣ Y / Nat.gcd X Y → q = 2 ∨ q%4=1)) →
        A*(∏ p ∈ t,(p^2+1)) ≠ B*(∏ p ∈ t,(p^2+p+1))


set_option maxHeartbeats 2100000 in
theorem main : H1 → H2 → OMA.R_oeis_a348506_R1_H2_R1.H2 := by
  intro h1 h2 k c _ hc hc' cand
  let s := k.primeFactors.filter (fun p => 2 ≤ k.factorization p)
  let e := fun p => k.factorization p
  obtain ⟨hs,hv,he⟩ := cand
  change c * (∏ p ∈ s, (p-1)) < (∏ p ∈ s, p) at hs
  change (padicValNat 2 c : ℤ) = ∑ p ∈ s, (if p = 2 then 0 else
      if Even (e p) then -1 else (padicValNat 2 (e p+1) : ℤ) - 1) at hv
  change (∏ p ∈ s, ∑ i ∈ range (e p + 1), p^i) = (∏ p ∈ s, (1+p^(e p))) * c at he
  let t := s.filter fun p => p ≠ 2 ∧ e p = 2
  let h := s \ t
  let A := (∏ p ∈ h, (1+p^(e p))) * c
  let B := ∏ p ∈ h, ∑ i ∈ range (e p + 1), p^i
  have ht : t ⊆ s := filter_subset _ _
  have hdis : Disjoint h t := sdiff_disjoint
  have hun : h ∪ t = s := sdiff_union_of_subset ht
  have hp (p) (h : p ∈ s) := Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  have hh : ∀ p ∈ h, p.Prime ∧ 2 ≤ e p ∧ (p ≠ 2 → 3 ≤ e p) := by
    intro p hph
    obtain ⟨hps,hpt⟩ := mem_sdiff.mp hph
    have he2 : 2 ≤ e p := (mem_filter.mp hps).2
    refine ⟨hp p hps,he2,fun hp2 => ?_⟩
    by_contra! hlt
    exact hpt (mem_filter.mpr ⟨hps,hp2,by omega⟩)
  have ha : 0<A := Nat.mul_pos (prod_pos (fun _ _ => by positivity)) (by omega)
  have hb : 0<B := by
    apply prod_pos
    intro p hph
    exact sum_pos (fun _ _ => pow_pos (hh p hph).1.pos _) ⟨0,mem_range.mpr (by omega)⟩
  have htp : ∀ p ∈ t, 2 ≤ p := fun p hpt => (hp p (ht hpt)).two_le
  have eq : A*(∏ p ∈ t,(p^2+1))= B*(∏ p ∈ t,(p^2+p+1)) := ratio97 he
  have htest := target97 ha hb htp eq
  have ht' : ∀ p ∈ t, p.Prime ∧ p ≠ 2 ∧ p < (t.card*A)^(3^t.card) :=
    fun p hpt => ⟨hp p (ht hpt),(mem_filter.mp hpt).2.1,height97 ha hb htp eq p hpt⟩
  obtain ⟨hval,hsize⟩ := budget97 hc hc' hv
  have hcard : s.card = h.card + t.card := by rw [←card_union_of_disjoint hdis,hun]
  have hcap := cap97 hp hs
  have hmem := mem_Icc.mpr (And.intro hc ((hcap.trans_eq hcard).trans (Nat.add_le_add_left hsize.le h.card)))
  obtain ⟨hs4,hs21,hs140⟩ := sieve97 hp ((Nat.mul_le_mul_right _ hc).trans_lt hs)
  by_cases htwo : 2 ∈ h
  · specialize h1 h e htwo hh c hmem hc' t hdis hval ht'
    dsimp only at h1
    rw [hun] at h1
    exact h1 hcap hs4 hs htest eq
  · have h2s : 2 ∉ s := fun h2s => htwo (mem_sdiff.mpr ⟨h2s,fun ht2 => (mem_filter.mp ht2).2.1 rfl⟩)
    specialize h2 h e htwo hh c hmem hc' t hdis hval ht'
    dsimp only at h2
    rw [hun] at h2
    exact h2 hcap (hs21 h2s) (hs140 h2s) hs htest eq

end OMA.R_oeis_a348506_R1_H2_R1_H2_R1

