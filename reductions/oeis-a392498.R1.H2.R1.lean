import OMAReductions.R_oeis_a392498_R1
import Mathlib

-- Reduction oeis-a392498.R1.H2.R1
-- Credit: @para1lel
-- The parent by @jh005479-sudo (#148409) builds on @jarrettbranch,
-- @perturbedmuffin, Marcus Buffett, @swaymun and @romechenko.
-- The extraction of the simple squares adapts our #280761 and @dk8827
-- (LTS Wiki #19566). Here even the Euler power is bounded in terms of
-- the retained nonspecial powers alone. For every remaining prime r,
-- write r²+r+1=q^j c with q coprime to c. The product of the c divides
-- 2h². Except at primes dividing (e+1)σ(h²), the two short congruences
-- q^(e+1) = q^j c = 1 mod r admit a small nontrivial combination by
-- pigeonhole. This pays for all the remaining primes simultaneously.
namespace OMA.R_oeis_a392498_R1_H2_R1
open Finset ArithmeticFunction

-- Keep the full 3-part, even if 3 occurs only once in the root.
set_option maxHeartbeats 650000 in
private lemma split_core {w : ℕ} (hw : 0<w) :
    ∃ h t : ℕ, 0<h ∧ Squarefree t ∧ ¬3 ∣ t ∧ h.Coprime t ∧ w=h*t ∧
      ∀ q ∈ h.primeFactors, q=3 ∨ q^2 ∣ h := by
  let S := w.primeFactors.filter fun q => q ≠ 3 ∧ ¬ q^2 ∣ w
  obtain ⟨h,he⟩ : (∏ q ∈ S, q) ∣ w :=
    (prod_dvd_prod_of_subset S w.primeFactors (fun q => q)
      (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd w)
  have hd : h ∣ w := ⟨_, he.trans (mul_comm _ _)⟩
  have hp (p) (h : p ∈ S) := Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  have hco : h.Coprime (∏ q ∈ S, q) := by
    refine Nat.Coprime.prod_right fun q hq => ?_
    obtain ⟨_, _, hn⟩ := Finset.mem_filter.mp hq
    apply Nat.Coprime.symm
    apply (hp q hq).coprime_iff_not_dvd.mpr
    intro hqh
    apply hn
    rw [sq, he]
    exact mul_dvd_mul (dvd_prod_of_mem (fun p => p) hq) hqh
  refine ⟨h,_,Nat.pos_of_dvd_of_pos hd hw,?_,?_,hco,he.trans (mul_comm _ _),?_⟩
  · exact squarefree_prod_of_pairwise_isCoprime (fun p h q k hne =>
      Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp p h) (hp q k)).mpr hne))
      (fun p h => (hp p h).squarefree)
  · rw [← Nat.prime_three.coprime_iff_not_dvd,Nat.coprime_prod_right_iff]
    exact fun q hq => (Nat.coprime_primes Nat.prime_three (hp q hq)).mpr (mem_filter.mp hq).2.1.symm
  intro q hq
  obtain ⟨hpr,hqh,_⟩ := Nat.mem_primeFactors.mp hq
  have hqt := hco.of_dvd_left hqh
  refine or_iff_not_imp_left.mpr fun hne => ?_
  apply (hqt.pow_left 2).dvd_of_dvd_mul_left
  rw [← he]
  by_contra hn
  have hqs : q ∈ S := mem_filter.mpr ⟨hpr.mem_primeFactors (hqh.trans hd) hw.ne',hne,hn⟩
  exact hpr.coprime_iff_not_dvd.mp hqt (dvd_prod_of_mem (fun p => p) hqs)

-- Based on @para1lel (#270161, #269578) and @dk8827 (via LTS Wiki #19566).
set_option maxHeartbeats 650000 in
private lemma strip_divides {x N y : ℕ} (hn : 0 < N) :
    x / Nat.gcd x N ∣ y ↔ x ∣ N*y := by
  let g := Nat.gcd x N
  have hg : 0 < g := Nat.gcd_pos_of_pos_right x hn
  have dx : g ∣ x := Nat.gcd_dvd_left _ _
  have dn : g ∣ N := Nat.gcd_dvd_right _ _
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have h : x ∣ N*y ↔ x/g ∣ N/g*y := by
    conv_rhs => rw [← Nat.mul_dvd_mul_iff_left hg, ← mul_assoc, Nat.mul_div_cancel' dx, Nat.mul_div_cancel' dn]
  exact h.trans (Iff.intro hc.dvd_of_dvd_mul_left (fun d => dvd_mul_of_dvd_right d _)) |>.symm


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/DescartesNumber.descartes_cubeFree_not_dvd_three_primeFactors_gt_million.lean#L30-L53 (via LTS Wiki)
private theorem cyclotomic_prime_mod_three {p q : ℕ} (hq : q.Prime)
    (h : q ∣ p ^ 2 + p + 1) : q = 3 ∨ q % 3 = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hz : (p : ZMod q) ^ 2 + p + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ q).mpr h
  by_cases h1 : (p : ZMod q) = 1
  · left
    have hz3 : (3 : ZMod q) = 0 := by norm_num [h1] at hz ⊢; exact hz
    have hd := (ZMod.natCast_eq_zero_iff 3 q).mp (by exact_mod_cast hz3)
    exact (Nat.prime_three.eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one
  · right
    have hpow : (p : ZMod q) ^ 3 = 1 := by
      linear_combination ((p : ZMod q) - 1) * hz
    have hp0 : (p : ZMod q) ≠ 0 := by
      intro hz0
      simp [hz0] at hz
    have ho := orderOf_dvd_of_pow_eq_one hpow
    have ho3 := (Nat.prime_three.eq_one_or_self_of_dvd _ ho).resolve_left
      (orderOf_eq_one_iff.not.mpr h1)
    have hd := ZMod.orderOf_dvd_card_sub_one hp0
    rw [ho3] at hd
    rw [Nat.dvd_iff_mod_eq_zero] at hd
    have hq2 := hq.two_le
    omega


set_option maxHeartbeats 650000 in
private lemma phi_product (S : Finset ℕ) (hs : ∀ q ∈ S, q.Prime) :
    sigma 1 ((∏ q ∈ S, q)^2) = ∏ q ∈ S, (q^2+q+1) := by
  rw [← Finset.prod_pow, isMultiplicative_sigma.map_prod]
  · refine Finset.prod_congr rfl fun q hq => ?_
    rw [sigma_one_apply_prime_pow (hs q hq)]
    simp [Finset.sum_range_succ]; ring
  · intro p hp q hq hpq
    exact (((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq).pow_left 2).pow_right 2

set_option maxHeartbeats 650000 in
private lemma inert_coprime (B S : Finset ℕ) (hb : ∀ q ∈ B, q.Prime ∧ q%3 = 2) :
    ((∏ q ∈ B, q)^2).Coprime (∏ q ∈ S, (q^2+q+1)) := by
  apply Nat.Coprime.pow_left
  refine Nat.coprime_prod_left_iff.mpr fun q hq => Nat.coprime_prod_right_iff.mpr fun r _ => ?_
  obtain ⟨hprime, hres⟩ := hb q hq
  apply hprime.coprime_iff_not_dvd.mpr
  intro hd
  have := cyclotomic_prime_mod_three hprime hd
  omega


-- With no 3 in N, no prime on the simple square side can divide any
-- cyclotomic factor from that side. Thus one gcd already extracts it.
set_option maxHeartbeats 650000 in
private lemma free105 {t C N : ℕ} (ht : Squarefree t) (h3 : ¬3 ∣ t) (hn : 0<N)
    (hN : ¬3 ∣ N) (he : C*sigma 1 (t^2)=N*t^2) :
    t^2=C/Nat.gcd C N ∧ ∀ q ∈ t.primeFactors, q%3=2 := by
  have hp := phi_product t.primeFactors (fun _ hq => Nat.prime_of_mem_primeFactors hq)
  rw [Nat.prod_primeFactors_of_squarefree ht] at hp
  have hb (q) (hq : q ∈ t.primeFactors) : q.Prime ∧ q%3=2 := by
    obtain ⟨hq',hd,_⟩ := Nat.mem_primeFactors.mp hq
    refine ⟨hq',?_⟩
    have h0 : ¬ q%3=0 := fun hz => h3 ((Nat.dvd_iff_mod_eq_zero.mpr hz).trans hd)
    by_contra hne
    have h1 : q%3=1 := by omega
    have hdiv : 3 ∣ q^2+q+1 := by rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.add_mod (q^2),Nat.pow_mod,h1]
    have hsum : 3 ∣ sigma 1 (t^2) := hp.symm ▸ hdiv.trans (dvd_prod_of_mem (fun r => r^2+r+1) hq)
    have hx := dvd_mul_of_dvd_right hsum C
    rw [he] at hx
    exact h3 (Nat.prime_three.dvd_of_dvd_pow ((Nat.prime_three.dvd_mul.mp hx).resolve_left hN))
  have hc := inert_coprime t.primeFactors t.primeFactors hb
  rw [Nat.prod_primeFactors_of_squarefree ht,← hp] at hc
  refine ⟨?_,fun q hq => (hb q hq).2⟩
  apply Nat.dvd_antisymm
  · apply hc.dvd_of_dvd_mul_right
    rw [← Nat.mul_dvd_mul_iff_left (Nat.gcd_pos_of_pos_right C hn),← mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left C N),he]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_right C N) (dvd_refl _)
  · apply (strip_divides hn).mpr
    rw [← he]
    exact dvd_mul_right _ _

set_option maxHeartbeats 650000 in
private lemma sigpos105 {w : ℕ} (hw : 0<w) : 0<sigma 1 w := by
  rw [sigma_one_apply]
  exact lt_of_lt_of_le Nat.one_pos (single_le_sum (f:=fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
    (Nat.one_mem_divisors.mpr hw.ne'))

set_option maxHeartbeats 650000 in
private lemma pure106 {q r j E : ℕ} (hr : r.Prime) (hs : q^j = r^2+r+1)
    (hp : q^E ≡ 1 [MOD r^2]) : r ∣ E := by
  have hbase : q^j ≡ r+1 [MOD r^2] := by
    rw [hs, add_assoc]
    simpa only [zero_add] using
      (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (r^2))).add_right (r+1)
  have hlin (n : ℕ) : (q^j)^n ≡ n*r+1 [MOD r^2] := by
    induction n with
    | zero => simp [Nat.ModEq.refl]
    | succ n ih =>
      rw [pow_succ]
      refine (ih.mul hbase).trans ?_
      rw [show (n*r+1)*(r+1) = r^2*n + ((n+1)*r+1) by ring]
      simpa only [zero_add] using
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (r^2) n)).add_right ((n+1)*r+1)
  have hpow : (q^j)^E ≡ 1 [MOD r^2] := by
    rw [pow_right_comm]
    simpa only [one_pow] using hp.pow j
  have hdiv := (Nat.modEq_iff_dvd' (Nat.le_add_left 1 (E*r))).mp (hpow.symm.trans (hlin E))
  rw [Nat.add_sub_cancel, pow_two] at hdiv
  exact Nat.dvd_of_mul_dvd_mul_right hr.pos hdiv

set_option maxHeartbeats 650000 in
private lemma geom106 {q r e : ℕ} (hq : q.Prime) (hd : r^2 ∣ sigma 1 (q^e)) :
    q^(e+1) ≡ 1 [MOD r^2] := by
  rw [sigma_one_apply_prime_pow hq] at hd
  have hsum := geom_sum_mul_add (q-1) (e+1)
  rw [Nat.sub_add_cancel hq.one_le] at hsum
  rw [← hsum]
  simpa only [zero_add] using
    (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right_of_dvd hd (q-1))).add_right 1

set_option maxHeartbeats 650000 in
private lemma approx106 (j E B : ℕ) (he : 0 < E) (hb : 0 < B) :
    ∃ i d : ℕ, 0 < i ∧ i ≤ B ∧ d ≤ E / B ∧ (i * j ≡ d [MOD E] ∨ i * j + d ≡ 0 [MOD E]) := by
  let w := E / B + 1
  let r (n : ℕ) := n * j % E
  let f (n : ℕ) := r n / w
  have hw : 0 < w := Nat.succ_pos _
  have hE : E < B * w := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
  have hf : Set.MapsTo f (range (B + 1)) (range B) := by
    intro n _
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hw).mpr ((Nat.mod_lt (n * j) he).trans hE))
  obtain ⟨a, b, hab, hB, heq⟩ : ∃ a b : ℕ, a < b ∧ b ≤ B ∧ f a = f b := by
    obtain ⟨x, hx, y, hy, hxy, h⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (by simp only [card_range, Nat.lt_succ_self]) hf
    rcases Nat.lt_or_gt_of_ne hxy with hlt | hgt
    · exact ⟨x, y, hlt, Nat.le_of_lt_succ (mem_range.mp hy), h⟩
    · exact ⟨y, x, hgt, Nat.le_of_lt_succ (mem_range.mp hx), h.symm⟩
  have ha : r a % w + w * f a = r a := Nat.mod_add_div _ _
  have hb' : r b % w + w * f b = r b := Nat.mod_add_div _ _
  rw [heq] at ha
  have hma := Nat.mod_lt (r a) hw
  have hmb := Nat.mod_lt (r b) hw
  have hdiff : r a + (b - a) * j ≡ r b [MOD E] := calc
    _ ≡ a * j + (b - a) * j [MOD E] := (Nat.mod_modEq _ _).add_right _
    _ = b * j := by rw [← Nat.add_mul, Nat.add_sub_of_le hab.le]
    _ ≡ r b [MOD E] := (Nat.mod_modEq _ _).symm
  rcases le_total (r a) (r b) with h | h
  · refine ⟨b - a, r b - r a, Nat.sub_pos_of_lt hab, (Nat.sub_le _ _).trans hB, by omega, .inl ?_⟩
    apply Nat.ModEq.add_left_cancel' (r a)
    rw [Nat.add_sub_of_le h]
    exact hdiff
  · refine ⟨b - a, r a - r b, Nat.sub_pos_of_lt hab, (Nat.sub_le _ _).trans hB, by omega, .inr ?_⟩
    apply Nat.ModEq.add_left_cancel' (r a)
    rw [← Nat.add_assoc, Nat.add_zero]
    simpa only [Nat.add_sub_of_le h] using hdiff.add_right (r a - r b)

set_option maxHeartbeats 650000 in
private lemma mixed106 {q r c j E B : ℕ} (hq : q.Prime) (hc : 1 < c) (hqc : ¬q ∣ c)
    (hs : q^j*c = r^2+r+1) (hp : q^E ≡ 1 [MOD r])
    (ha : ∃ i d : ℕ, 0 < i ∧ i ≤ B ∧ d ≤ E/B ∧
      (i*j ≡ d [MOD E] ∨ i*j+d ≡ 0 [MOD E])) : r ≤ c^B*q^(E/B) := by
  obtain ⟨i, d, hi, hiB, hd, hcase⟩ := ha
  have hred (t : ℕ) : q^t ≡ q^(t % E) [MOD r] := by
    calc
      q^t = q^(t % E) * (q^E)^(t / E) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ q^(t % E) [MOD r] := by
        simpa only [one_pow, mul_one] using (hp.pow (t / E)).mul_left (q^(t % E))
  have hmove {a b : ℕ} (hab : a ≡ b [MOD E]) : q^a ≡ q^b [MOD r] := by
    have heq : a % E = b % E := hab
    exact (hred a).trans (by rw [heq]; exact (hred b).symm)
  have hbase : q^j*c ≡ 1 [MOD r] := by
    have hz : r^2+r ≡ 0 [MOD r] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_add (dvd_pow_self r (by decide)) (dvd_refl r))
    rw [hs]
    simpa only [zero_add] using hz.add_right 1
  have hpow : q^(i*j) * c^i ≡ 1 [MOD r] := by
    simpa only [mul_pow, ← pow_mul, mul_comm j i, one_pow] using hbase.pow i
  by_contra! hr
  have hprod : q^d * c^i < r := by
    rw [mul_comm]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hiB)
      (Nat.pow_le_pow_right hq.pos hd)) hr
  have hci : 1 < c^i := Nat.one_lt_pow hi.ne' hc
  have hleft := Nat.le_mul_of_pos_left (c^i) (pow_pos hq.pos d)
  rcases hcase with hplus | hminus
  · have hm := ((hmove hplus).symm.mul_right (c^i)).trans hpow
    have hbig := lt_of_lt_of_le hci hleft
    exact hbig.ne' (hm.eq_of_lt_of_lt hprod (hbig.trans hprod))
  · have hz : q^(i*j+d) ≡ 1 [MOD r] := by simpa only [pow_zero] using hmove hminus
    have hm : c^i ≡ q^d [MOD r] := by
      calc
        c^i ≡ q^(i*j+d) * c^i [MOD r] := by simpa only [one_mul] using hz.symm.mul_right (c^i)
        _ = q^(i*j) * c^i * q^d := by rw [pow_add, mul_right_comm]
        _ ≡ q^d [MOD r] := by simpa only [one_mul] using hpow.mul_right (q^d)
    have hright := Nat.le_mul_of_pos_right (q^d) (lt_trans Nat.zero_lt_one hci)
    have heq := hm.eq_of_lt_of_lt (lt_of_le_of_lt hleft hprod) (lt_of_le_of_lt hright hprod)
    by_cases hd0 : d = 0
    · exact hci.ne' (by simpa only [hd0, pow_zero] using heq)
    · exact hqc (hq.dvd_of_dvd_pow (heq.symm ▸ dvd_pow_self q hd0 : q ∣ c^i))

-- Pay for exceptional primes once, by their product rather than their count.
set_option maxHeartbeats 650000 in
private lemma parts106 {q e s S H B : ℕ} (hq : q.Prime) (hs : Squarefree s)
    (hS : 0 < S) (hH : 0 < H) (hb : 0 < B)
    (hin : s^2 ∣ sigma 1 (q^e)*S) (hout : sigma 1 (s^2) ∣ q^e*H) :
    s ≤ S*(e+1)*(H^B*q^((e+1)/B*Nat.log 2 H)) := by
  let R := s.primeFactors.filter (fun r => r ∣ S*(e+1))
  let T := s.primeFactors.filter (fun r => ¬r ∣ S*(e+1))
  let f := fun r : ℕ => r^2+r+1
  let c := fun r => ordCompl[q] (f r)
  have hp (r) (hr : r ∈ s.primeFactors) := Nat.prime_of_mem_primeFactors hr
  have hleft : ∏ r ∈ R, r ≤ S*(e+1) := by
    apply Nat.le_of_dvd (by positivity)
    refine (prod_dvd_prod_of_subset R (S*(e+1)).primeFactors (fun r => r) ?_).trans
      (Nat.prod_primeFactors_dvd _)
    intro r hr
    obtain ⟨hr,hd⟩ := mem_filter.mp hr
    exact (hp r hr).mem_primeFactors hd (by positivity)
  have hprod : ∏ r ∈ T, c r ∣ H := by
    have hc : q.Coprime (∏ r ∈ T, c r) :=
      Nat.coprime_prod_right_iff.mpr fun r _ => Nat.coprime_ordCompl hq (by unfold f;omega)
    apply (hc.symm.pow_right e).dvd_of_dvd_mul_left
    refine dvd_trans ?_ hout
    rw [← Nat.prod_primeFactors_of_squarefree hs,phi_product _ hp]
    refine dvd_trans ?_ (prod_dvd_prod_of_subset T s.primeFactors f (filter_subset _ _))
    refine prod_dvd_prod_of_dvd _ _ fun r _ => ?_
    exact ⟨_,(Nat.ordProj_mul_ordCompl_eq_self (f r) q).symm.trans (mul_comm _ _)⟩
  have hsmall := Nat.le_of_dvd hH hprod
  have hstep (r) (hr : r ∈ T) : 1 < c r ∧ r ≤ c r ^ B * q^((e+1)/B) := by
    obtain ⟨hr,hno⟩ := mem_filter.mp hr
    have hrp := hp r hr
    have hrd : r^2 ∣ sigma 1 (q^e) := by
      have hco : r.Coprime S := hrp.coprime_iff_not_dvd.mpr fun h => hno (dvd_mul_of_dvd_left h _)
      exact (hco.pow_left 2).dvd_of_dvd_mul_right ((pow_dvd_pow_of_dvd
        (Nat.dvd_of_mem_primeFactors hr) 2).trans hin)
    have hcon := geom106 hq hrd
    have hf : q^((f r).factorization q)*c r = r^2+r+1 := Nat.ordProj_mul_ordCompl_eq_self (f r) q
    have hcr : 1 < c r := by
      have hpos : 0 < c r := Nat.ordCompl_pos _ (by unfold f;omega)
      by_contra! hle
      rw [show c r = 1 by omega,mul_one] at hf
      exact hno (dvd_mul_of_dvd_right (pure106 hrp hf hcon) _)
    exact ⟨hcr,mixed106 hq hcr (hq.coprime_iff_not_dvd.mp
      (Nat.coprime_ordCompl hq (by unfold f;omega))) hf
      (hcon.of_dvd (dvd_pow_self r two_ne_zero)) (approx106 _ _ _ (by omega) hb)⟩
  have hcount : T.card ≤ Nat.log 2 H := by
    apply Nat.le_log_of_pow_le (by decide)
    apply le_trans _ hsmall
    simpa using prod_le_prod' (s := T) (f := fun _ => (2:ℕ)) (g := c)
      fun r hr => (hstep r hr).1
  have hright : ∏ r ∈ T, r ≤ H^B*q^((e+1)/B*Nat.log 2 H) := by
    have hw : (∏ r ∈ T,r) ≤ ∏ r ∈ T, (c r ^ B * q ^ ((e+1)/B)) :=
      prod_le_prod' fun r hr => (hstep r hr).2
    rw [prod_mul_distrib,prod_pow,prod_const,← pow_mul] at hw
    exact hw.trans (Nat.mul_le_mul (Nat.pow_le_pow_left hsmall _) (Nat.pow_le_pow_right
      hq.pos (Nat.mul_le_mul_left _ hcount)))
  have hfin := Nat.mul_le_mul hleft hright
  unfold R T at hfin
  rw [prod_filter_mul_prod_filter_not,Nat.prod_primeFactors_of_squarefree hs] at hfin
  exact hfin

set_option maxHeartbeats 650000 in
private lemma growth106 {q : ℕ} (hq : 13 ≤ q) (e : ℕ) : (e+1)^8 ≤ 5^8*q^e := by
  have hq0 : 0<q := by omega
  by_cases he : e ≤ 4
  · exact (Nat.pow_le_pow_left (show e+1 ≤ 5 by omega) 8).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hq0 _))
  replace he : 4 ≤ e := by omega
  induction e, he using Nat.le_induction with
  | base => exact Nat.le_mul_of_pos_right _ (pow_pos hq0 _)
  | succ e he ih =>
    have h := Nat.pow_le_pow_left (show 5*(e+1+1) ≤ 6*(e+1) by omega) 8
    rw [mul_pow,mul_pow] at h
    have hstep : (e+1+1)^8 ≤ (e+1)^8*13 := by omega
    rw [pow_succ q,← mul_assoc]
    exact hstep.trans (Nat.mul_le_mul ih hq)

set_option maxHeartbeats 650000 in
private lemma height106 {q e s S H : ℕ} (hq : q.Prime) (hq13 : 13 ≤ q)
    (he : 1 ≤ e) (hs : Squarefree s) (hS : 0<S) (hH : 0<H)
    (hin : s^2 ∣ sigma 1 (q^e)*S) (hout : sigma 1 (s^2) ∣ q^e*H)
    (hsize : q^e ≤ H*s^2) :
    let B := 16*(Nat.log 2 H+1)
    q^e ≤ 5^4*(H*(S*H^B)^2)^2 := by
  intro B
  let m := (e+1)/B*Nat.log 2 H
  let D := H*(S*H^B)^2
  have hb : 0<B := by unfold B;positivity
  have hp := parts106 hq hs hS hH hb hin hout
  have hm : m*8 ≤ e := by
    have hx := (Nat.le_div_iff_mul_le hb).mp (le_refl ((e+1)/B))
    change (e+1)/B*(16*(Nat.log 2 H+1)) ≤ e+1 at hx
    unfold m
    nlinarith [Nat.zero_le ((e+1)/B)]
  have hu : q^e ≤ D*(e+1)^2*(q^m)^2 := by
    apply (hsize.trans (Nat.mul_le_mul_left H (Nat.pow_le_pow_left hp 2))).trans
    unfold D m
    exact le_of_eq (by ring)
  have hq0 := hq.pos
  have h4 : (q^e)^4 ≤ (5^4*D^2)^2*(q^e)^2 := by
    calc
      _ ≤ (D*(e+1)^2*(q^m)^2)^4 := Nat.pow_le_pow_left hu 4
      _ = D^4*(e+1)^8*q^(m*8) := by rw [pow_mul];ring
      _ ≤ D^4*(5^8*q^e)*q^e := Nat.mul_le_mul (Nat.mul_le_mul_left _
        (growth106 hq13 e)) (Nat.pow_le_pow_right hq0 hm)
      _ = _ := by ring
  have h2 : (q^e)^2 ≤ (5^4*D^2)^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<(q^e)^2 by positivity)
    rw [← pow_add]
    exact h4
  exact le_of_not_gt fun h => (Nat.not_lt_of_ge h2) (Nat.pow_lt_pow_left h two_ne_zero)

set_option maxHeartbeats 650000 in
private lemma one106 {q s S : ℕ} (hq : q.Prime) (h13 : 13 ≤ q) (hS : 0<S)
    (hs : Squarefree s) (hin : s^2 ∣ sigma 1 (q^1)*S) (hout : q ∣ S*sigma 1 (s^2)) :
    q ≤ S^2+S+1 := by
  rcases hq.dvd_mul.mp hout with h|h
  · have := Nat.le_of_dvd hS h;omega
  have hphi := phi_product s.primeFactors (fun _ hr => Nat.prime_of_mem_primeFactors hr)
  rw [Nat.prod_primeFactors_of_squarefree hs] at hphi
  rw [hphi] at h
  obtain ⟨r,hr,hd⟩ : ∃ r ∈ s.primeFactors, q ∣ r^2+r+1 := by
    by_contra! hn
    exact hq.coprime_iff_not_dvd.mp (Nat.coprime_prod_right_iff.mpr
      fun r hr => hq.coprime_iff_not_dvd.mpr (hn r hr)) h
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hle := Nat.le_of_dvd (by positivity : 0<r^2+r+1) hd
  have hr3 : 3 ≤ r := by nlinarith
  have hrS : r ∣ S := by
    by_contra hno
    have hdiv := ((hrp.coprime_iff_not_dvd.mpr hno).pow_left 2).dvd_of_dvd_mul_right
      ((pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hr) 2).trans hin)
    rw [sigma_one_apply_prime_pow hq] at hdiv
    simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one] at hdiv
    have hq1 := Nat.le_of_dvd (by omega : 0 < 1+q) hdiv
    have hlt : r^2+r+1 < 2*q := by nlinarith
    obtain ⟨m,hm⟩ := hd
    have h1 : m=1 := by nlinarith
    rw [h1,mul_one] at hm
    have hx := (dvd_pow_self r two_ne_zero).trans hdiv
    rw [← hm,show 1+(r^2+r+1)=r*(r+1)+2 by ring] at hx
    have h2 := (Nat.dvd_add_right (dvd_mul_right r (r+1))).mp hx
    have := Nat.le_of_dvd (by decide : 0<2) h2
    omega
  have := Nat.le_of_dvd hS hrS
  nlinarith

-- At each retained h the only free variable here is the bounded prime q.
def H1 : Prop := ∀ h : ℕ, 0<h → Odd h → ¬3 ∣ h → (∀ r ∈ h.primeFactors, r^2 ∣ h) →
  let S := sigma 1 (h^2)
  ∀ q : ℕ, q.Prime → q%12=1 → q ≤ S^2+S+1 →
  let C := sigma 1 (q^1)*S
  let N := 2*(q^1*h^2)
  let s := Nat.sqrt (C / Nat.gcd C N)
  Squarefree s → h.Coprime s → ¬ q ∣ h*s → (∀ r ∈ s.primeFactors, r%3=2) →
  C*sigma 1 (s^2) ≠ N*s^2

-- Higher Euler exponents are bounded too. No limit on the number of
-- simple squares or a list of their primes is needed as an input.
def H2 : Prop := ∀ h : ℕ, 0<h → Odd h → ¬3 ∣ h → (∀ r ∈ h.primeFactors, r^2 ∣ h) →
  let S := sigma 1 (h^2)
  let H := 2*h^2
  let B := 16*(Nat.log 2 H+1)
  ∀ q e : ℕ, q.Prime → q%12=1 → 5≤e → e%4=1 → q^e ≤ 5^4*(H*(S*H^B)^2)^2 →
  let C := sigma 1 (q^e)*S
  let N := 2*(q^e*h^2)
  let s := Nat.sqrt (C / Nat.gcd C N)
  Squarefree s → h.Coprime s → ¬ q ∣ h*s → (∀ r ∈ s.primeFactors, r%3=2) →
  C*sigma 1 (s^2) ≠ N*s^2

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → OMA.R_oeis_a392498_R1.H2 := by
  intro h1 h2 q e b t hq h12 he hb hqb h3 _ _ _ ht hsigma
  have hq13 : 13 ≤ q := by have := hq.two_le;omega
  have hq0 := hq.pos
  have he1 : 1 ≤ e := by omega
  obtain ⟨h,s,hh,hs,h3s,hco,rfl,hcore⟩ := split_core hb.pos
  have hdh := dvd_mul_right h s
  have hh3 : ¬3 ∣ h := fun hd => h3 (hd.trans hdh)
  have heavy (r) (hr : r ∈ h.primeFactors) : r^2 ∣ h := by
    apply (hcore r hr).resolve_left
    rintro rfl
    exact hh3 (Nat.dvd_of_mem_primeFactors hr)
  let S := sigma 1 (h^2)
  let H := 2*h^2
  let C := sigma 1 (q^e)*S
  let N := 2*(q^e*h^2)
  have hS : 0<S := sigpos105 (by positivity)
  have hH : 0<H := by unfold H;positivity
  have hN : 0<N := by unfold N;positivity
  have hN3 : ¬3 ∣ N := by
    intro hd
    have hq3 : ¬3 ∣ q := by rw [Nat.dvd_iff_mod_eq_zero];omega
    have hn := (Nat.prime_three.dvd_mul.mp hd).resolve_left (by decide)
    exact hh3 (Nat.prime_three.dvd_of_dvd_pow ((Nat.prime_three.dvd_mul.mp hn).resolve_left
      (fun d => hq3 (Nat.prime_three.dvd_of_dvd_pow d))))
  rw [← sigma_one_apply_prime_pow hq,mul_pow,← mul_assoc] at ht
  rw [← sigma_one_apply,mul_pow,isMultiplicative_sigma.map_mul_of_coprime
    ((hco.pow_left 2).pow_right 2)] at hsigma
  have hp : C*sigma 1 (s^2) = N*s^2 := by
    unfold C N S
    rw [mul_assoc,hsigma,← mul_assoc,mul_comm (sigma 1 (q^e)),mul_assoc,ht];ring
  obtain ⟨hrec,hres⟩ := free105 hs h3s hN hN3 hp
  have hroot : Nat.sqrt (C / Nat.gcd C N) = s := by rw [← hrec,sq,Nat.sqrt_eq]
  have hin : s^2 ∣ C := by rw [hrec];exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hout : sigma 1 (s^2) ∣ q^e*H := by
    have hx := dvd_mul_left (sigma 1 (s^2)) C
    rw [hp] at hx
    have hc : sigma 1 (s^2) ∣ N := by
      have hφ := phi_product s.primeFactors (fun _ hr => Nat.prime_of_mem_primeFactors hr)
      have hd := inert_coprime s.primeFactors s.primeFactors
        (fun r hr => ⟨Nat.prime_of_mem_primeFactors hr,hres r hr⟩)
      rw [Nat.prod_primeFactors_of_squarefree hs] at hφ hd
      rw [← hφ] at hd
      exact hd.symm.dvd_of_dvd_mul_right hx
    rwa [show q^e*H=N by unfold H N;ring]
  by_cases heq : e=1
  · subst e
    have hsup : q ∣ S*sigma 1 (s^2) := by unfold S;rw [hsigma,pow_one];exact dvd_mul_right _ _
    have hbound := one106 hq hq13 hS hs hin hsup
    have htest := h1 h hh (hb.of_dvd_nat hdh) hh3 heavy q hq h12 hbound
    change let z := Nat.sqrt (C / Nat.gcd C N); Squarefree z → h.Coprime z → ¬ q ∣ h*z →
      (∀ r ∈ z.primeFactors, r%3=2) → C*sigma 1 (z^2) ≠ N*z^2 at htest
    rw [hroot] at htest
    exact htest hs hco hqb hres hp
  have hsize : q^e ≤ H*s^2 := by
    have ht0 : 0<t := by
      by_contra! hz
      rw [show t=0 by omega,mul_zero] at ht
      exact (Nat.ne_of_gt (by have := hs.ne_zero; positivity : 0 < 2*h^2*s^2)) ht.symm
    rw [← show sigma 1 (q^e)*t=H*s^2 from ht]
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ ht0)
    rw [sigma_one_apply]
    exact single_le_sum (f:=fun d : ℕ => d) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ (by positivity))
  have hbound := height106 hq hq13 he1 hs hS hH hin hout hsize
  have htest := h2 h hh (hb.of_dvd_nat hdh) hh3 heavy q e hq h12 (by omega) he hbound
  change let z := Nat.sqrt (C / Nat.gcd C N); Squarefree z → h.Coprime z → ¬ q ∣ h*z →
    (∀ r ∈ z.primeFactors, r%3=2) → C*sigma 1 (z^2) ≠ N*z^2 at htest
  rw [hroot] at htest
  exact htest hs hco hqb hres hp

end OMA.R_oeis_a392498_R1_H2_R1

