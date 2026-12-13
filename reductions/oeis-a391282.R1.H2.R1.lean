import OMAReductions.R_oeis_a391282_R1

-- Reduction oeis-a391282.R1.H2.R1 of step oeis-a391282.R1.H2
-- Credit: @para1lel, following @perturbedmuffin #111959.
-- The unitary divisor product below is adapted from @adammcarter,
-- reductions/Erdos1052.erdos_1052.R1.lean (Subbarao and Warren, 1966).
-- For related work on dependency graphs and squarefree odd parts see
-- Maciejewski (arXiv:2605.20475) and Yi Yu (Zenodo 24701207).

namespace OMA.R_oeis_a391282_R1_H2_R1

open Finset OMA.S_oeis_a391282

-- Membership in the set of all unitary divisors of n (n itself included).
set_option maxHeartbeats 850000 in
private lemma mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]
set_option maxHeartbeats 850000 in
private lemma factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

set_option maxHeartbeats 850000 in
private lemma ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

set_option maxHeartbeats 850000 in
private lemma factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

set_option maxHeartbeats 850000 in
private lemma primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

set_option maxHeartbeats 850000 in
private lemma ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

set_option maxHeartbeats 850000 in
private lemma eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
set_option maxHeartbeats 850000 in
private lemma sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

-- Adapted from @adammcarter's factorization_ppart in Erdos1052.erdos_1052.R1.lean.
set_option maxHeartbeats 850000 in
private lemma rad100 {n : ℕ} (hn : 0 < n) :
    let R := ∏ p ∈ n.primeFactors, p
    let J := n / R
    0 < J ∧ J * R = n ∧ J.primeFactors ⊆ n.primeFactors ∧
      ∀ p ∈ n.primeFactors, n.factorization p = J.factorization p + 1 := by
  intro R J
  have hJR : J * R = n := Nat.div_mul_cancel (Nat.prod_primeFactors_dvd n)
  have hJR0 : J * R ≠ 0 := hJR.trans_ne hn.ne'
  have hJ := left_ne_zero_of_mul hJR0
  refine ⟨Nat.pos_of_ne_zero hJ, hJR, Nat.primeFactors_mono ⟨R, hJR.symm⟩ hn.ne', ?_⟩
  intro p hp
  have hRp : R.factorization p = 1 := by
    unfold R
    rw [Nat.factorization_prod_apply (S := n.primeFactors) (g := fun q => q)
      (fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero), Finset.sum_eq_single_of_mem p hp]
    · exact (Nat.prime_of_mem_primeFactors hp).factorization_self
    · intro q hq hqp
      rw [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_apply, if_neg hqp]
  rw [← hJR, Nat.factorization_mul hJ (right_ne_zero_of_mul hJR0), Finsupp.add_apply, hRp]

-- Subbarao–Warren, “Unitary perfect numbers” (1966), Theorem 1 and Lemma 1 (3.2).
-- The count of odd primes adapts @adammcarter's Erdos1052.erdos_1052.R1,
-- card_odd_primeFactors_le and card_primeFactors_le.
set_option maxHeartbeats 850000 in
private lemma even100 {n : ℕ} (hn : 0 < n)
    (he : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n) :
    2 ∈ n.primeFactors ∧ n.primeFactors.card ≤ n.factorization 2 + 2 := by
  have hd : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← he, ← Finset.prod_const]
    refine (Finset.prod_dvd_prod_of_dvd _ (fun p => 1 + p ^ n.factorization p) ?_).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 _))
    intro p hp
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    rw [add_comm, ← even_iff_two_dvd]
    exact ((Nat.prime_of_mem_primeFactors hmem).odd_of_ne_two hne).pow.add_one
  have hc := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 2 * n ≠ 0)).mp hd
  rw [Nat.factorization_mul (by decide : 2 ≠ 0) hn.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hc
  have htwo : 2 ∈ n.primeFactors := by
    by_contra ho
    have hnd : ¬ 2 ∣ n := fun h => ho (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, hn.ne'⟩)
    rw [Finset.erase_eq_of_notMem ho, Nat.factorization_eq_zero_of_not_dvd hnd] at hc
    by_cases hz : n.primeFactors.card = 0
    · rw [Finset.card_eq_zero.mp hz, Finset.prod_empty] at he
      omega
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (show n.primeFactors.card = 1 by omega)
    have hm : p ∈ n.primeFactors := hp.symm ▸ Finset.mem_singleton_self p
    have hp2 := (Nat.prime_of_mem_primeFactors hm).two_le
    have hpn := Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hm)
    have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      rw [← Nat.support_factorization]
      exact Nat.prod_factorization_pow_eq_self hn.ne'
    rw [hp, Finset.prod_singleton] at he hprod
    omega
  rw [Finset.card_erase_of_mem htwo] at hc
  exact ⟨htwo, by omega⟩

-- The largest missing prime cannot have a missing supplier: every omitted
-- prime power is an odd prime and its successor has smaller odd factors.
set_option maxHeartbeats 850000 in
private lemma grow100 {n J : ℕ} (hn : 0 < n)
    (he : (∏ p ∈ n.primeFactors, (1+p^n.factorization p))=2*n)
    (ha : ∀ p ∈ n.primeFactors, n.factorization p = J.factorization p + 1)
    {s : Finset ℕ} (hs : s ⊆ n.primeFactors) (hb : insert 2 J.primeFactors ⊆ s) :
    let t := s ∪ s.biUnion (fun p => (1+p^(J.factorization p + 1)).primeFactors)
    t ⊆ n.primeFactors ∧ (s = n.primeFactors ∨ s.card < t.card) := by
  intro t
  have h2 : 2 ∈ s := hb (mem_insert_self ..)
  have step : t ⊆ n.primeFactors := by
    intro p hp
    rcases mem_union.mp hp with h | h
    · exact hs h
    obtain ⟨q,hq,hpq⟩ := mem_biUnion.mp h
    rw [← ha q (hs hq)] at hpq
    have pp := Nat.prime_of_mem_primeFactors hpq
    have hd : p ∣ 2*n := by
      rw [← he]
      exact (Nat.dvd_of_mem_primeFactors hpq).trans
        (dvd_prod_of_mem (fun q => 1+q^n.factorization q) (hs hq))
    rcases pp.dvd_mul.mp hd with h|h
    · rw [(Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h]; exact hs h2
    exact Nat.mem_primeFactors.mpr ⟨pp,h,hn.ne'⟩
  refine ⟨step, ?_⟩
  by_cases hx : n.primeFactors ⊆ s
  · exact Or.inl (Subset.antisymm hs hx)
  have hne := sdiff_nonempty.mpr hx
  let p := (n.primeFactors \ s).max' hne
  have hm : p ∈ n.primeFactors \ s := max'_mem _ _
  obtain ⟨hp,ho⟩ := mem_sdiff.mp hm
  have pp := Nat.prime_of_mem_primeFactors hp
  have hodd := pp.odd_of_ne_two (show p ≠ 2 from fun h => ho (h.symm ▸ h2))
  have hd : p ∣ ∏ q ∈ n.primeFactors, (1+q^n.factorization q) := by
    rw [he]; exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) _
  obtain ⟨q,hq,hpq⟩ := (pp.prime.dvd_finsetProd_iff _).mp hd
  have hqs : q ∈ s := by
    by_contra h
    have hle : q ≤ p := le_max' _ _ (mem_sdiff.mpr ⟨hq,h⟩)
    have hq2 : q ≠ 2 := by rintro rfl; contradiction
    have hqj : q ∉ J.primeFactors := fun hqj => h (hb (mem_insert_of_mem hqj))
    have hz : J.factorization q = 0 := by
      by_contra hne'
      exact hqj (Nat.support_factorization J ▸ Finsupp.mem_support_iff.mpr hne')
    rw [ha q hq, hz, zero_add, pow_one] at hpq
    have hv : 2 ∣ 1 + q := by
      rw [add_comm, ← even_iff_two_dvd]; exact ((Nat.prime_of_mem_primeFactors hq).odd_of_ne_two hq2).add_one
    have hlarge := Nat.le_of_dvd (by omega : 0 < 1+q) (hodd.coprime_two_left.mul_dvd_of_dvd_of_dvd hv hpq)
    have := pp.two_le
    omega
  have hpt : p ∈ t := by
    refine mem_union.mpr (.inr (mem_biUnion.mpr ⟨q,hqs,?_⟩))
    rw [← ha q hq]
    exact Nat.mem_primeFactors.mpr ⟨pp,hpq,by omega⟩
  exact Or.inr (card_lt_card ⟨subset_union_left,fun h => ho (h hpt)⟩)

-- After J.factorization 2 + 3 rounds all suppliers have been recovered.
set_option maxHeartbeats 850000 in
private lemma iter100 {n J : ℕ} (hn : 0 < n)
    (he : (∏ p ∈ n.primeFactors, (1+p^n.factorization p))=2*n)
    (hj : J.primeFactors ⊆ n.primeFactors)
    (ha : ∀ p ∈ n.primeFactors, n.factorization p = J.factorization p + 1) :
    let f := fun s : Finset ℕ => s ∪ s.biUnion (fun p => (1+p^(J.factorization p + 1)).primeFactors)
    f^[J.factorization 2 + 3] (insert 2 J.primeFactors) = n.primeFactors := by
  intro f
  obtain ⟨h2,hk⟩ := even100 hn he
  rw [ha 2 h2] at hk
  let s := insert 2 J.primeFactors
  have hh : ∀ i : ℕ, let t := f^[i] s; s ⊆ t ∧ t ⊆ n.primeFactors ∧
      (t = n.primeFactors ∨ i ≤ t.card) := by
    intro i
    induction i with
    | zero => exact ⟨Subset.rfl,insert_subset h2 hj, Or.inr (Nat.zero_le _)⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h0,h1,h3⟩ := ih
      obtain ⟨h4,h5⟩ := grow100 hn he ha h1 h0
      have h6 : f^[i] s ⊆ f (f^[i] s) := subset_union_left
      refine ⟨h0.trans h6,h4,?_⟩
      have closed : f^[i] s = n.primeFactors → f (f^[i] s) = n.primeFactors :=
        fun e => Subset.antisymm h4 (e.ge.trans h6)
      rcases h3 with e|e
      · exact .inl (closed e)
      rcases h5 with h|h
      · exact .inl (closed h)
      exact .inr (lt_of_le_of_lt e h)
  obtain ⟨_,hh',h⟩ := hh (J.factorization 2 + 3)
  rcases h with e|e
  · exact e
  exact eq_of_subset_of_card_le hh' (le_trans (by omega) e)

-- With two odd prime powers the equation becomes (P - 3)(Q - 3) = 12.
set_option maxHeartbeats 850000 in
private lemma odd100_pair {P Q : ℕ} (hp : Odd P) (hq : Odd Q)
    (he : 3 * ((1 + P) * (1 + Q)) = 2 * (2 * (P * Q))) : P * Q = 45 := by
  have h : P * Q = 3 * P + 3 * Q + 3 := by nlinarith
  have hp3 : 3 < P := by
    by_contra! hle
    nlinarith [Nat.mul_le_mul_right Q hle]
  have hq3 : 3 < Q := by
    by_contra! hle
    nlinarith [Nat.mul_le_mul_left P hle]
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  have h5 : P = 5 ∨ Q = 5 := by
    by_contra! hne
    have hp7 : 7 ≤ P := by omega
    have hq7 : 7 ≤ Q := by omega
    nlinarith
  rcases h5 with rfl | rfl <;> omega

-- The count in even100 follows @adammcarter's proof of the Subbarao–Warren bound.
set_option maxHeartbeats 850000 in
private lemma odd100 {n : ℕ} (hn : 0 < n)
    (he : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n)
    (hv : n.factorization 2 = 1) : n = 6 ∨ n = 90 := by
  obtain ⟨htwo, hc⟩ := even100 hn he
  have hc' : (n.primeFactors.erase 2).card ≤ 2 := by
    rw [Finset.card_erase_of_mem htwo]
    omega
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hn.ne'
  rw [← Finset.mul_prod_erase _ _ htwo, hv, pow_one] at he hprod
  have ho : ∀ p ∈ n.primeFactors.erase 2, Odd (p ^ n.factorization p) := by
    intro p hp
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    exact ((Nat.prime_of_mem_primeFactors hmem).odd_of_ne_two hne).pow
  interval_cases k : (n.primeFactors.erase 2).card
  · rw [Finset.card_eq_zero.mp k, Finset.prod_empty] at he
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp k
    rw [hp, Finset.prod_singleton] at he hprod
    left
    omega
  · obtain ⟨p, q, hne, hpq⟩ := Finset.card_eq_two.mp k
    rw [hpq] at ho
    rw [hpq, Finset.prod_pair hne] at he hprod
    have h45 := odd100_pair (ho p (by simp)) (ho q (by simp))
      (he.trans (congrArg (2 * ·) hprod.symm))
    right
    omega

-- The first three terms of OEIS A002827 are checked directly. The radical bound uses
-- the evenness theorem of Subbarao–Warren, “Unitary perfect numbers” (1966), via even100.
set_option maxHeartbeats 850000 in
private lemma tiny100 {n : ℕ} (hn : 0 < n)
    (he : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n) :
    (n = 6 ∨ n = 60 ∨ n = 90 ∨ 90 < n) ∧ (n = 6 ∨ 30 ≤ ∏ p ∈ n.primeFactors, p) := by
  constructor
  · by_cases hgt : 90 < n
    · exact Or.inr (Or.inr (Or.inr hgt))
    have hcheck : ∀ x : Fin 91, 0 < x.val →
        (∏ p ∈ x.val.primeFactors, (1 + p ^ x.val.factorization p)) = 2 * x.val →
        x.val = 6 ∨ x.val = 60 ∨ x.val = 90 := by decide +kernel
    simpa [hgt] using hcheck ⟨n, by omega⟩ hn he
  have htwo := (even100 hn he).1
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hn.ne'
  rw [← Finset.prod_erase_mul _ _ htwo] at he hprod
  by_cases h0 : (n.primeFactors.erase 2) = ∅
  · rw [h0, Finset.prod_empty] at he hprod
    have hn2 := Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors htwo)
    omega
  obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr h0
  obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hp
  have hpp := Nat.prime_of_mem_primeFactors hpm
  have hp3 := Nat.lt_of_le_of_ne hpp.two_le hp2.symm
  by_cases h1 : ((n.primeFactors.erase 2).erase p) = ∅
  · left
    -- With P = 2 + a and Q = 3 + b the equation forces a = b = 0.
    have hpow : ∀ q ∈ n.primeFactors, q ≤ q ^ n.factorization q := by
      intro q hq
      apply Nat.le_self_pow
      rwa [← Finsupp.mem_support_iff, Nat.support_factorization]
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (hpow 2 htwo)
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (le_trans (show 3 ≤ p from hp3) (hpow p hpm))
    rw [← Finset.prod_erase_mul _ _ hp, h1, Finset.prod_empty, ha, hb] at he hprod
    ring_nf at he hprod
    omega
  right
  obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr h1
  obtain ⟨hqp, hq'⟩ := Finset.mem_erase.mp hq
  obtain ⟨hq2, hqm⟩ := Finset.mem_erase.mp hq'
  have hqq := Nat.prime_of_mem_primeFactors hqm
  have hq3 := Nat.lt_of_le_of_ne hqq.two_le hq2.symm
  have hsub : ({2, p, q} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  refine le_trans ?_ (Finset.prod_le_prod_of_subset_of_one_le hsub (fun _ _ => Nat.zero_le _)
    (fun _ hx _ => (Nat.prime_of_mem_primeFactors hx).pos))
  rw [Finset.prod_insert (by simp [hp2.symm, hq2.symm]), Finset.prod_pair hqp.symm]
  obtain ⟨i, hi⟩ := hpp.odd_of_ne_two hp2
  obtain ⟨j, hj⟩ := hqq.odd_of_ne_two hq2
  rcases show (3 ≤ p ∧ 5 ≤ q) ∨ (5 ≤ p ∧ 3 ≤ q) by omega with h | h <;>
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul h.1 h.2)

set_option maxHeartbeats 850000 in
private lemma extract100 {n : ℕ} (hn : 90 < n)
    (he : (∏ p ∈ n.primeFactors, (1+p^n.factorization p))=2*n) :
    let J := n / (∏ p ∈ n.primeFactors, p)
    let s := (fun t : Finset ℕ => t ∪ t.biUnion (fun p => (1+p^(J.factorization p+1)).primeFactors))^[J.factorization 2+3] (insert 2 J.primeFactors)
    0 < J ∧ 2 ∣ J ∧ J*(∏ p ∈ n.primeFactors, p) = n ∧ s = n.primeFactors ∧
      (∏ p ∈ s, (1+p^(J.factorization p+1))) = 2*J*(∏ p ∈ s,p) := by
  intro J s
  have hn' : 0 < n := by omega
  obtain ⟨hj,hm,hS,ha⟩ := rad100 hn'
  have hval : n.factorization 2 ≠ 1 := fun e => by
    rcases odd100 hn' he e with h|h <;> omega
  have h2 := ha 2 (even100 hn' he).1
  have hj2 : 1 ≤ J.factorization 2 := by
    change n.factorization 2 = J.factorization 2 + 1 at h2
    omega
  have hs : s = n.primeFactors := iter100 hn' he hS ha
  refine ⟨hj,(Nat.prime_two.dvd_iff_one_le_factorization hj.ne').mpr hj2,hm,hs,?_⟩
  rw [hs,mul_assoc,show J*(∏ p ∈ n.primeFactors,p)=n from hm,← he]
  exact prod_congr rfl fun p hp => by rw [ha p hp]

set_option maxHeartbeats 850000 in
private lemma invert100 {j k R S : ℕ} (hs : 0 < S) (hl : j*R < k*S)
    (he : k*S*S ≤ j*R*R) : S < R ∧ j < k := by
  have ht : S < R := by
    by_contra! h
    exact (Nat.mul_lt_mul_of_pos_right hl hs).not_ge
      (he.trans (Nat.mul_le_mul_left _ h))
  refine ⟨ht,?_⟩
  by_contra! h
  exact hl.not_ge (Nat.mul_le_mul h ht.le)

-- A prime dividing the radical also divides the number, so equality
-- of the two images forces inclusion of the prime supports.
set_option maxHeartbeats 850000 in
private lemma diff100 {m n : ℕ} (hn : 0 < n) (hlt : m < n)
    (he : n * (∏ p ∈ n.primeFactors, p) ≤ m * (∏ p ∈ m.primeFactors, p)) :
    n * (∏ p ∈ n.primeFactors, p) < m * (∏ p ∈ m.primeFactors, p) := by
  refine he.lt_of_ne ?_
  intro eq
  have hsub : m.primeFactors ⊆ n.primeFactors := by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have hd := dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) (∏ p ∈ m.primeFactors, p)
    rw [← eq] at hd
    rcases pp.dvd_mul.mp hd with h | h
    · exact Nat.mem_primeFactors.mpr ⟨pp,h,hn.ne'⟩
    exact Nat.mem_primeFactors.mpr ⟨pp,h.trans (Nat.prod_primeFactors_dvd n),hn.ne'⟩
  have hp : 0 < ∏ p ∈ n.primeFactors, p := prod_pos (fun p h => (Nat.prime_of_mem_primeFactors h).pos)
  have hh := Nat.le_of_dvd hp (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsub)
  exact (Nat.mul_lt_mul_of_pos_right hlt hp).not_ge (he.trans (Nat.mul_le_mul_left _ hh))

set_option maxHeartbeats 850000 in
private lemma strip100 {P Q : Finset ℕ}
    {j k : ℕ} (hl : j*(∏ p ∈ P,p) < k*(∏ p ∈ Q,p))
    (hu : k*(∏ p ∈ Q,p)*(∏ p ∈ Q,p) < j*(∏ p ∈ P,p)*(∏ p ∈ P,p)) :
    let X := ∏ p ∈ P \ Q,p
    let Y := ∏ p ∈ Q \ P,p
    j*X < k*Y ∧ k*Y*Y < j*X*X := by
  intro X Y
  let D := ∏ p ∈ P ∩ Q, p
  have hP : X*D = ∏ p ∈ P,p := by
    unfold X D
    rw [← prod_union (by exact disjoint_left.mpr (fun p h g => (mem_sdiff.mp h).2 (mem_inter.mp g).2))]
    congr 1; ext p; simp; tauto
  have hQ : Y*D = ∏ p ∈ Q,p := by
    unfold Y D
    rw [← prod_union (by exact disjoint_left.mpr (fun p h g => (mem_sdiff.mp h).2 (mem_inter.mp g).1))]
    congr 1; ext p; simp; tauto
  rw [← hP, ← hQ, ← mul_assoc, ← mul_assoc] at hl
  rw [← hP, ← hQ] at hu
  have hl' := lt_of_mul_lt_mul_right' hl
  have hu' : k*Y*Y*(D*D) < j*X*X*(D*D) := by
    convert hu using 1 <;> ring
  exact ⟨hl',lt_of_mul_lt_mul_right' hu'⟩

set_option maxHeartbeats 850000 in
private lemma window100 {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hlt : m < n)
    (hem : (∏ p ∈ m.primeFactors, (1+p^m.factorization p))=2*m)
    (hen : (∏ p ∈ n.primeFactors, (1+p^n.factorization p))=2*n)
    (hbad : n * (∏ p ∈ n.primeFactors, p) < m * (∏ p ∈ m.primeFactors, p)) : 90 < m := by
  obtain ⟨h1,_⟩ := tiny100 hm hem
  obtain ⟨h2,h3⟩ := tiny100 hn hen
  have a : (∏ p ∈ (6 : ℕ).primeFactors,p)=6 := by decide +kernel
  have b : (∏ p ∈ (60 : ℕ).primeFactors,p)=30 := by decide +kernel
  have c : (∏ p ∈ (90 : ℕ).primeFactors,p)=30 := by decide +kernel
  have hl : 30 ≤ ∏ p ∈ n.primeFactors,p := by
    rcases h3 with e|e
    · omega
    exact e
  have hmn := lt_of_le_of_lt (Nat.mul_le_mul_left n hl) hbad
  rcases h1 with rfl|rfl|rfl|h
  · rw [a] at hmn; omega
  · rw [b] at hmn; omega
  · rw [c] at hmn; omega
  exact h

-- Index the search by the larger excess k. Both supports are computed
-- without the original numbers. Only the primes outside their intersection
-- enter the open interval. The inner search always has j < k.
-- Nested supports: only the smaller number has exclusive primes.
def H1 : Prop :=
  let S := fun z : ℕ => (fun t : Finset ℕ => t ∪ t.biUnion (fun p =>
    (1+p^(z.factorization p+1)).primeFactors))^[z.factorization 2+3] (insert 2 z.primeFactors)
  let ok := fun z : ℕ => (∏ p ∈ S z, (1+p^(z.factorization p+1))) = 2*z*(∏ p ∈ S z,p)
  ∀ k : ℕ, 2 ∣ k → ok k → ∀ j : ℕ, 0 < j → j < k → 2 ∣ j → ok j → S k ⊆ S j →
    let X := ∏ p ∈ S j \ S k, p
    j*X < k → k < j*X*X → False

-- Incomparable supports: the quotient k/j must lie strictly between
-- the exclusive-prime ratio X/Y and its square.
def H2 : Prop :=
  let S := fun z : ℕ => (fun t : Finset ℕ => t ∪ t.biUnion (fun p =>
    (1+p^(z.factorization p+1)).primeFactors))^[z.factorization 2+3] (insert 2 z.primeFactors)
  let ok := fun z : ℕ => (∏ p ∈ S z, (1+p^(z.factorization p+1))) = 2*z*(∏ p ∈ S z,p)
  ∀ k : ℕ, 2 ∣ k → ok k → ∀ j : ℕ, 0 < j → j < k → 2 ∣ j → ok j → ¬ S k ⊆ S j →
    let X := ∏ p ∈ S j \ S k, p
    let Y := ∏ p ∈ S k \ S j, p
    Y < X → j*X < k*Y → k*Y*Y < j*X*X → False

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_oeis_a391282_R1.H2 := by
  intro h₁ h₂ m hm n hn hlt
  change UnitaryPerfect m at hm
  change UnitaryPerfect n at hn
  have prod_eq {w : ℕ} (hw : UnitaryPerfect w) :
      (∏ p ∈ w.primeFactors, (1+p^w.factorization p)) = 2*w := by
    rw [← sum_udiv_eq_prod hw.1.ne']
    exact hw.2
  have em := prod_eq hm
  have en := prod_eq hn
  by_contra! hbad
  have hd := diff100 hn.1 hlt hbad
  have hbig := window100 hm.1 hn.1 hlt em en hd
  obtain ⟨hj,hj2,hjm,hsj,hcj⟩ := extract100 hbig em
  obtain ⟨_,hk2,hkn,hsk,hck⟩ := extract100 (hbig.trans hlt) en
  let j := m / rad m
  let k := n / rad n
  have hl : j*(∏ p ∈ m.primeFactors,p) < k*(∏ p ∈ n.primeFactors,p) :=
    hjm.trans_lt (hlt.trans_eq hkn.symm)
  have hu : k*(∏ p ∈ n.primeFactors,p)*(∏ p ∈ n.primeFactors,p) <
      j*(∏ p ∈ m.primeFactors,p)*(∏ p ∈ m.primeFactors,p) := by
    rw [show k*(∏ p ∈ n.primeFactors,p) = n from hkn,
        show j*(∏ p ∈ m.primeFactors,p) = m from hjm]
    exact hd
  obtain ⟨hl',hu'⟩ := strip100 hl hu
  have hy : 0 < ∏ p ∈ n.primeFactors \ m.primeFactors,p :=
    prod_pos (fun _ h => (Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1).pos)
  obtain ⟨hyx,hjk⟩ := invert100 hy hl' hu'.le
  by_cases h : n.primeFactors ⊆ m.primeFactors
  · have test := h₁ k hk2 hck j hj hjk hj2 hcj
    simp only [sdiff_eq_empty_iff_subset.mpr h, prod_empty, mul_one] at hl' hu'
    rw [← hsj, ← hsk] at h hl' hu'
    exact test h hl' hu'
  · have test := h₂ k hk2 hck j hj hjk hj2 hcj
    rw [← hsj, ← hsk] at h hyx hl' hu'
    exact test h hyx hl' hu'

end OMA.R_oeis_a391282_R1_H2_R1

