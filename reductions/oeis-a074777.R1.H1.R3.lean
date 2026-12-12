import OMAReductions.R_oeis_a074777_R1

/-!
# A074777 via halving the Mersenne exponent

Credit @Ciphore (#24210) for the original split and @AlfredMelson (#31828)
for `mersenne_exp_dvd` and `pure_classification`, reproduced below. See
also @pRizz on the odd parts of prime predecessors in R2 and the prime
square observation of @hafidh561 in A037225 R2 (#135457, Wiki 1009186).

Write φ(n) = 2^(b-1)x for odd x. Then n = 2(2^b-1)σ(x). We bound the
least possible b at fixed x > 1. The odd part d of b divides x. For even
b = 2^(c+1)d consider F = 2^(b/2)+1. Each prime factor of F exceeds
2^(c+1), and at most one has power-of-two predecessor. The product of
the remaining odd predecessor parts divides x, limiting the count.

For 2^(c+1) > 4x(1+log₂ x), the relative totient deficit is so small
that φ(F) dividing (F-1)x forces φ(F) = F-1. This large prime can be
removed, halving b while preserving x. The two remaining tests are
finite for each x and still require uniform exclusions.
-/
namespace OMA.R_oeis_a074777_R1_H1_R3
open Finset ArithmeticFunction

set_option maxHeartbeats 550000 in
private theorem mersenne_exp_dvd (m : ℕ) (hm : 0 < m) : m ∣ Nat.totient (2^m-1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hj : 0 < 2^j := by positivity
  have hodd : Odd (2^(j+1)-1 : ℕ) := by
    use 2^j-1
    rw [pow_succ]
    omega
  let t := Nat.totient (2^(j+1)-1)
  have hd : 2^(j+1)-1 ∣ 2^t-1 :=
    (Nat.modEq_iff_dvd' (show 1 ≤ (2:ℕ)^t from Nat.succ_le_of_lt (by positivity))).mp (Nat.ModEq.pow_totient hodd.coprime_two_left).symm
  have hg := Nat.pow_sub_one_gcd_pow_sub_one 2 (j+1) t
  rw [Nat.gcd_eq_left hd] at hg
  have he : (2:ℕ)^(j+1) = 2^((j+1).gcd t) := by
    have ha : 0 < (2:ℕ)^(j+1) := by positivity
    have hb : 0 < (2:ℕ)^((j+1).gcd t) := by positivity
    omega
  have eq := pow_right_injective₀ (by decide : 0 < (2:ℕ)) (by decide : (2:ℕ) ≠ 1) he
  exact Nat.gcd_eq_left_iff_dvd.mp eq.symm

set_option maxHeartbeats 550000 in
private theorem pure_classification (n k : ℕ) (h : Nat.totient n = 2^k)
    (eq : 2 * sigma 1 (Nat.totient n) = n) :
    n = 2 ∨ n = 6 ∨ n = 30 ∨ n = 510 ∨ n = 131070 ∨ n = 8589934590 := by
  have hs : sigma 1 (2^k) = 2^(k+1)-1 := by
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    clear h eq
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ (2:ℕ) (k+1)]
      have : 0 < (2:ℕ)^(k+1) := by positivity
      omega
  rw [h,hs] at eq
  have divisor : 2^(k+1)-1 ∣ n := eq ▸ dvd_mul_left _ _
  have transfer := Nat.totient_dvd_of_dvd divisor
  rw [h] at transfer
  obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    ((mersenne_exp_dvd (k+1) (by omega)).trans transfer)
  have small : a < 6 := by
    by_contra! large
    have h64 : 64 ∣ k+1 := by
      rw [ha]; exact pow_dvd_pow 2 large
    have hp : 641 ∣ n := (show 641 ∣ (2:ℕ)^64-1 by decide).trans
      ((Nat.pow_sub_one_dvd_pow_sub_one 2 h64).trans divisor)
    have ht := Nat.totient_dvd_of_dvd hp
    rw [Nat.totient_prime (by norm_num : Nat.Prime 641),h] at ht
    have bad : 5 ∣ 2^k := (show 5 ∣ 641-1 by decide).trans ht
    exact (show ¬ 5 ∣ (2:ℕ) by decide) ((show Nat.Prime 5 by decide).dvd_of_dvd_pow bad)
  rw [ha] at eq
  interval_cases a <;> norm_num at eq <;> omega


set_option maxHeartbeats 550000 in
private lemma setup78 {n : ℕ} (hn : 0 < n) (h : 2*sigma 1 n.totient = n) :
    ∃ k x : ℕ, Odd x ∧ n.totient = 2^k*x ∧ n = 2*(2^(k+1)-1)*sigma 1 x := by
  let k := n.totient.factorization 2
  let x := ordCompl[2] n.totient
  have hc : Nat.Coprime 2 x := Nat.coprime_ordCompl Nat.prime_two (Nat.totient_pos.mpr hn).ne'
  have hv : n.totient = 2^k*x := (Nat.ordProj_mul_ordCompl_eq_self n.totient 2).symm
  refine ⟨k,x,Nat.coprime_two_left.mp hc,hv,?_⟩
  have hs : sigma 1 (2^k) = 2^(k+1)-1 := by
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    clear h hv
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ (2:ℕ) (k+1)]
      have : 0 < (2:ℕ)^(k+1) := by positivity
      omega
  rw [hv,isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left k),hs,← mul_assoc] at h
  exact h.symm

set_option maxHeartbeats 550000 in
private lemma odd_div78 {x b : ℕ} (hb : 0 < b)
    (h : (2*(2^b-1)*sigma 1 x).totient = 2^(b-1)*x) :
    ordCompl[2] b ∣ x := by
  have hd : 2^b-1 ∣ 2*(2^b-1)*sigma 1 x := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hv := (mersenne_exp_dvd b hb).trans (Nat.totient_dvd_of_dvd hd)
  rw [h] at hv
  exact ((Nat.coprime_ordCompl Nat.prime_two hb.ne').symm.pow_right _).dvd_of_dvd_mul_left
    ((Nat.ordCompl_dvd b 2).trans hv)

set_option maxHeartbeats 550000 in
private lemma lower78 {x b : ℕ} (ho : Odd x) (hx : 1 < x) (hb : 0 < b)
    (h : (2*(2^b-1)*sigma 1 x).totient = 2^(b-1)*x) : 1 < b := by
  by_contra! hs
  have h1 : b = 1 := by omega
  rw [h1] at h
  norm_num at h
  have hσ : x ≤ sigma 1 x := by
    rw [sigma_one_apply]
    exact single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl x, by omega⟩)
  have ht := Nat.totient_even (show 2 < 2*sigma 1 x by omega)
  rw [h] at ht
  obtain ⟨i,hi⟩ := ho
  obtain ⟨j,hj⟩ := ht
  omega

set_option maxHeartbeats 550000 in
private lemma order78 {p c t : ℕ} (hp : p.Prime) (ht : Odd t) (hd : p ∣ 2^(2^c*t)+1) :
    2^(c+1) ∣ p-1 ∧ (ordCompl[2] (p-1) = 1 → p = 2^(2^c)+1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hplus : ((2 : ZMod p) ^ t) ^ (2^c) + 1 = 0 := by
    rw [← pow_mul, mul_comm t]
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    simp [hz, ht.pos.ne'] at hplus
  have hnot : ((2 : ZMod p) ^ t) ^ (2^c) ≠ 1 := by
    intro hone
    rw [hone, one_add_one_eq_two] at hplus
    exact htwo hplus
  have horder : orderOf ((2 : ZMod p) ^ t) = 2^(c+1) := by
    apply orderOf_eq_prime_pow hnot
    rw [pow_succ, pow_mul, eq_neg_of_add_eq_zero_left hplus]
    simp
  have hordp := ZMod.orderOf_dvd_card_sub_one htwo
  have hdvd : 2^(c+1) ∣ p-1 := horder ▸ (orderOf_pow_dvd t).trans hordp
  refine ⟨hdvd, fun hcompl => ?_⟩
  let e := (p-1).factorization 2
  have he : 2^e = p-1 := by
    simpa only [hcompl, mul_one] using Nat.ordProj_mul_ordCompl_eq_self (p-1) 2
  have hep : 2^e + 1 = p := he ▸ Nat.sub_add_cancel hp.pos
  have hepos : 0 < e := by
    rw [← he] at hdvd
    exact (Nat.succ_pos c).trans_le ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd)
  -- An odd power preserves the order when p - 1 is a power of two.
  have hcop : (orderOf (2 : ZMod p)).Coprime t := by
    apply Nat.Coprime.of_dvd_left hordp
    rw [← he]
    exact (Nat.coprime_two_left.mpr ht).pow_left e
  rw [hcop.orderOf_pow] at horder
  have heneg : (2 : ZMod p) ^ e = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_of_eq hep.symm)
  have hce : 2^c ∣ e := by
    apply Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 2)
    rw [← pow_succ, ← horder, orderOf_dvd_iff_pow_eq_one, pow_mul, heneg]
    simp
  have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_dvd hepos hce)
  refine le_antisymm ?_ ((Nat.add_le_add_right hle 1).trans hep.le)
  have hsq : ((2 : ZMod p) ^ (2^c)) ^ 2 = 1 := by
    rw [← pow_mul, ← pow_succ, ← horder, pow_orderOf_eq_one]
  have hneg : (2 : ZMod p) ^ (2^c) = -1 := by
    refine (sq_eq_one_iff.mp hsq).resolve_left fun hone => hnot ?_
    rw [← pow_mul, mul_comm t, pow_mul, hone, one_pow]
  apply Nat.le_of_dvd (by positivity)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hneg]
  exact neg_add_cancel 1

set_option maxHeartbeats 550000 in
private lemma count78 {N k x u : ℕ} (hN : 0 < N) (hx : Odd x)
    (hd : N.totient ∣ 2^k*x)
    (huniq : ∀ p ∈ N.primeFactors, ordCompl[2] (p-1) = 1 → p = u) :
    N.primeFactors.card ≤ Nat.log 2 x + 1 := by
  let s := N.primeFactors.erase u
  let f := fun p : ℕ => ordCompl[2] (p - 1)
  have hpred : ∀ p ∈ s, p - 1 ≠ 0 := fun p hp =>
    (Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)).one_lt).ne'
  have hprod : (∏ p ∈ s, f p) ∣ N.totient := by
    rw [Nat.totient_eq_prod_factorization hN.ne', Finsupp.prod, Nat.support_factorization]
    refine dvd_trans (prod_dvd_prod_of_subset s N.primeFactors f (erase_subset _ _)) ?_
    exact prod_dvd_prod_of_dvd _ _ fun p _ => dvd_mul_of_dvd_right (Nat.ordCompl_dvd (p - 1) 2) _
  have hcop : Nat.Coprime 2 (∏ p ∈ s, f p) :=
    Nat.coprime_prod_right_iff.mpr fun p hp => Nat.coprime_ordCompl Nat.prime_two (hpred p hp)
  have hdiv : (∏ p ∈ s, f p) ∣ x :=
    (hcop.symm.pow_right k).dvd_of_dvd_mul_left (hprod.trans hd)
  have hsize : 2 ^ s.card ≤ x := by
    refine (pow_card_le_prod s f 2 ?_).trans (Nat.le_of_dvd hx.pos hdiv)
    intro p hp
    have hpos : 0 < f p := Nat.ordCompl_pos 2 (hpred p hp)
    have hne : f p ≠ 1 := fun h => (mem_erase.mp hp).1 (huniq p (mem_erase.mp hp).2 h)
    omega
  have hcard : N.primeFactors.card - 1 ≤ s.card := pred_card_le_card_erase
  exact Nat.sub_le_iff_le_add.mp (hcard.trans (Nat.le_log_of_pow_le (by decide) hsize))

set_option maxHeartbeats 550000 in
private lemma deficit78 {m k x L : ℕ} (hm : 0 < m) (hx : 0 < x)
    (hd : (2^m+1 : ℕ).totient ∣ 2^k*x)
    (hp : ∀ p ∈ (2^m+1 : ℕ).primeFactors, L < p)
    (hl : 4*x*(2^m+1 : ℕ).primeFactors.card < L) : (2^m+1 : ℕ).Prime := by
  let N := 2^m + 1
  have hN : 1 < N := (Nat.one_lt_two_pow hm.ne').trans (Nat.lt_succ_self _)
  have ht : N.totient ≤ 2^m := Nat.le_of_lt_succ (Nat.totient_lt N hN)
  -- The odd part of the totient divides x, and its dyadic part is at most 2^m.
  have hd' : N.totient ∣ 2^m*x := by
    have ho := Nat.ordCompl_dvd_ordCompl_of_dvd hd 2
    rw [Nat.ordCompl_mul, Nat.factorization_pow_self Nat.prime_two,
      Nat.div_self (show 0 < 2^k by positivity), one_mul] at ho
    rw [← Nat.ordProj_mul_ordCompl_eq_self N.totient 2]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 (Nat.factorization_le_of_le_pow ht))
      (ho.trans (Nat.ordCompl_dvd x 2))
  -- Union bound for Euler's product, with the denominators cleared.
  have hprod : L * (∏ p ∈ N.primeFactors, p) ≤ L * (∏ p ∈ N.primeFactors, (p - 1)) +
      N.primeFactors.card * (∏ p ∈ N.primeFactors, p) := by
    refine Finset.induction_on' N.primeFactors (by simp) ?_
    intro p s hpm _ hps ih
    rw [card_insert_of_notMem hps, prod_insert hps, prod_insert hps]
    let A := ∏ q ∈ s, q
    let B := ∏ q ∈ s, (q - 1)
    calc
      L * (p * A) = (p - 1) * (L * A) + L * A := by
        have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hpm).pos
        rw [← add_one_mul, Nat.sub_add_cancel hp1, mul_left_comm]
      _ ≤ (p - 1) * (L * B + s.card * A) + p * A :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.mul_le_mul_right A (hp p hpm).le)
      _ ≤ L * ((p - 1) * B) + (s.card + 1) * (p * A) := by
        linarith only [Nat.mul_le_mul_right (s.card * A) (Nat.sub_le p 1)]
  have hbound : L * (N - N.totient) ≤ N.primeFactors.card * N := by
    have hpos : 0 < ∏ p ∈ N.primeFactors, p :=
      prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos
    rw [Nat.mul_sub, Nat.sub_le_iff_le_add]
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    linarith only [Nat.mul_le_mul_left N hprod,
      congrArg (fun a : ℕ => L * a) (Nat.totient_mul_prod_primeFactors N)]
  have hsmall : 4 * ((N - N.totient) * x) < N := by
    apply Nat.lt_of_mul_lt_mul_left (a := L)
    calc
      L * (4 * ((N - N.totient) * x)) = 4*x * (L * (N - N.totient)) := by ring
      _ ≤ 4*x * (N.primeFactors.card * N) := Nat.mul_le_mul_left _ hbound
      _ < L * N := by rw [← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hl (by omega)
  have hlt : (2^m - N.totient) * x < N.totient := by
    have h1 := Nat.le_mul_of_pos_right (N - N.totient) hx
    have h2 : (2^m - N.totient) * x ≤ (N - N.totient) * x :=
      Nat.mul_le_mul_right x (Nat.sub_le_sub_right (Nat.le_succ _) _)
    omega
  have hz : (2^m - N.totient) * x = 0 := by
    refine Nat.eq_zero_of_dvd_of_lt ?_ hlt
    rw [Nat.sub_mul]
    exact Nat.dvd_sub hd' (dvd_mul_right _ _)
  have he := (Nat.mul_eq_zero.mp hz).resolve_right hx.ne'
  apply (Nat.totient_eq_iff_prime (show 0 < N by omega)).mp
  exact le_antisymm ht (Nat.sub_eq_zero_iff_le.mp he)

set_option maxHeartbeats 550000 in
private lemma cancel78 {m x : ℕ} (hm : 0 < m)
    (hf : (2^m+1 : ℕ).Prime) (hnd : ¬ 2^m+1 ∣ x)
    (h : (2*(2^(2*m)-1)*sigma 1 x).totient = 2^(2*m-1)*x) :
    (2*(2^m-1)*sigma 1 x).totient = 2^(m-1)*x := by
  let N := 2*(2^m-1)*sigma 1 x
  have hpow : (2 : ℕ)^m ≥ 2 := by simpa using (Nat.pow_le_pow_right (show 0 < 2 by decide) hm)
  have hprod : (2^m+1)*N = 2*(2^(2*m)-1)*sigma 1 x := by
    dsimp only [N]
    rw [two_mul m, pow_add, show (2:ℕ)^m*2^m-1 = (2^m+1)*(2^m-1) by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.add_mul, one_mul];omega]
    ring
  rw [← hprod] at h
  have hc : (2^m+1).Coprime N := by
    rw [hf.coprime_iff_not_dvd]
    intro hd
    have hs : (2^m+1)^2 ∣ (2^m+1)*N := by rw [sq];exact Nat.mul_dvd_mul_left _ hd
    have hh := Nat.totient_dvd_of_dvd hs
    rw [h,show 2 = 1+1 by rfl, Nat.totient_prime_pow_succ hf 1, pow_one] at hh
    rcases hf.dvd_mul.mp ((dvd_mul_right _ _).trans hh) with h2 | hx'
    · have hle := Nat.le_of_dvd (show 0 < 2 by decide) (hf.dvd_of_dvd_pow h2)
      omega
    · exact hnd hx'
  rw [Nat.totient_mul hc, Nat.totient_prime hf, Nat.add_sub_cancel,
    show 2*m-1=m+(m-1) by omega, pow_add, mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h

set_option maxHeartbeats 550000 in
private lemma descend78 {c t x : ℕ} (ho : Odd x) (ht : Odd t)
    (hl : 4*x*(Nat.log 2 x+1) < 2^(c+1))
    (h : (2*(2^(2*(2^c*t))-1)*sigma 1 x).totient = 2^(2*(2^c*t)-1)*x) :
    (2*(2^(2^c*t)-1)*sigma 1 x).totient = 2^(2^c*t-1)*x := by
  let m := 2^c*t
  let F := 2^m+1
  have hm : 0 < m := Nat.mul_pos (by positivity) ht.pos
  have hd : F ∣ 2*(2^(2*m)-1)*sigma 1 x := by
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    have hv : (2:ℕ)^m ≥ 1 := Nat.one_le_pow _ _ (by decide)
    refine ⟨2^m-1, ?_⟩
    dsimp only [F]
    rw [two_mul m, pow_add, Nat.mul_sub_left_distrib, Nat.mul_one, Nat.add_mul, one_mul]
    omega
  have hv : F.totient ∣ 2^(2*m-1)*x := by
    rw [← h]
    exact Nat.totient_dvd_of_dvd hd
  have hp (p : ℕ) (hmem : p ∈ F.primeFactors) :=
    order78 (c:=c) (Nat.prime_of_mem_primeFactors hmem) ht (Nat.dvd_of_mem_primeFactors hmem)
  have hc := count78 (u:=2^(2^c)+1) (by dsimp [F]; positivity) ho hv (fun p hp' => (hp p hp').2)
  have hb (p : ℕ) (hmem : p ∈ F.primeFactors) : 2^(c+1) < p := by
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hmem).one_lt)
      (hp p hmem).1
    omega
  have hf : F.Prime := deficit78 hm ho.pos hv hb (lt_of_le_of_lt (Nat.mul_le_mul_left _ hc) hl)
  have hle := hb F (Nat.mem_primeFactors.mpr ⟨hf,dvd_rfl,hf.ne_zero⟩)
  have hx : x ≤ 4*x*(Nat.log 2 x+1) := by nlinarith [Nat.zero_le (4*x*Nat.log 2 x)]
  exact cancel78 hm hf (fun hfx => (not_le.mpr (lt_trans (lt_of_le_of_lt hx hl) hle)) (Nat.le_of_dvd ho.pos hfx)) h

/-- Odd Mersenne exponent. The exponent must divide the odd parameter itself. -/
def H1 : Prop := ∀ x : ℕ, Odd x → 1 < x → ordCompl[2] (2*sigma 1 x).totient ∣ x →
  ∀ d : ℕ, 1 < d → d ∣ x →
    (2*(2^d-1)*sigma 1 x).totient ≠ 2^(d-1)*x

/-- Even exponent. The odd part divides x, and only logarithmically many
choices of the valuation remain. A prime top factor must already divide x. -/
def H2 : Prop := ∀ x : ℕ, Odd x → 1 < x → ordCompl[2] (2*sigma 1 x).totient ∣ x →
  ∀ d : ℕ, d ∣ x → ∀ c : ℕ, 2^(c+1) ≤ 4*x*(Nat.log 2 x+1) →
    ((2^(2^c*d)+1 : ℕ).Prime → 2^(2^c*d)+1 ∣ x) →
    (2*(2^(2*(2^c*d))-1)*sigma 1 x).totient ≠ 2^(2*(2^c*d)-1)*x

theorem main : H1 → H2 → OMA.R_oeis_a074777_R1.H1 := by
  intro h₁ h₂ n hn h
  have finite78 {x : ℕ} (ho : Odd x) (hx : 1 < x)
      (b : ℕ) (hb : 0 < b) (h : (2*(2^b-1)*sigma 1 x).totient = 2^(b-1)*x) : False := by
    induction b using Nat.strong_induction_on with
    | h b ih =>
      have hs : ordCompl[2] (2*sigma 1 x).totient ∣ x := by
        have hd : 2*sigma 1 x ∣ 2*(2^b-1)*sigma 1 x := Nat.mul_dvd_mul_right
          (dvd_mul_right _ _) _
        have ht := Nat.totient_dvd_of_dvd hd
        rw [h] at ht
        have hp : 0 < sigma 1 x := by
          rw [sigma_one_apply]
          exact lt_of_lt_of_le ho.pos (single_le_sum (f:=id) (fun _ _ => Nat.zero_le _)
            (Nat.mem_divisors.mpr ⟨dvd_refl x, ho.pos.ne'⟩))
        have hc := Nat.coprime_ordCompl Nat.prime_two
          (Nat.totient_pos.mpr (show 0 < 2*sigma 1 x by positivity)).ne'
        exact (hc.symm.pow_right _).dvd_of_dvd_mul_left ((Nat.ordCompl_dvd _ 2).trans ht)
      let d := ordCompl[2] b
      have hd : d ∣ x := odd_div78 hb h
      have hodd : Odd d := ho.of_dvd_nat hd
      have hbd : b = 2^(b.factorization 2)*d := (Nat.ordProj_mul_ordCompl_eq_self b 2).symm
      cases hc : b.factorization 2 with
      | zero =>
        rw [hc, pow_zero, one_mul] at hbd
        exact h₁ x ho hx hs b (lower78 ho hx hb h) (hbd.symm ▸ hd) h
      | succ c =>
        rw [hc, pow_succ', mul_assoc] at hbd
        rw [hbd] at h
        have hm : 0 < 2^c*d := Nat.mul_pos (by positivity) hodd.pos
        apply ih (2^c*d) (by omega) hm
        by_cases hl : 4*x*(Nat.log 2 x+1) < 2^(c+1)
        · exact descend78 ho hodd hl h
        by_contra hbad
        apply h₂ x ho hx hs d hd c (le_of_not_gt hl) _ h
        intro hf
        by_contra hnd
        exact hbad (cancel78 hm hf hnd h)
  
  obtain ⟨k,x,ho,hφ,hnx⟩ := setup78 hn h
  by_cases hx : x = 1
  · rw [hx,mul_one] at hφ
    exact pure_classification n k hφ h
  have hp := ho.pos
  have he : (2*(2^(k+1)-1)*sigma 1 x).totient = 2^(k+1-1)*x := by
    rw [← hnx, Nat.add_sub_cancel, hφ]
  exact (finite78 ho (by omega) (k+1) (by omega) he).elim

end OMA.R_oeis_a074777_R1_H1_R3

