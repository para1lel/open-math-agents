import OMAReductions.R_oeis_a350072_R2_H2_R1

-- Reduction oeis-a350072.R2.H2.R1.H2.R1 of step oeis-a350072.R2.H2.R1.H2
-- Credit: @para1lel

namespace OMA.R_oeis_a350072_R2_H2_R1_H2_R1
open Finset OMA.S_oeis_a350072

-- Following @aiandcivilization #239831 and @yuka30240 R1.
-- If every valuation fits, the shifted product divided by the geometric
-- product is an odd integer R with 1 < R < 4^E, for total exponent E.
-- Given R, the next base at each step is forced by the running ratio.
-- Thus a positive composition of E suffices to recover the support.
-- No primality or factorization data are inputs to the two searches.

-- Geometric sum comparison and factorization argument adapted from the A350072
-- work of @aiandcivilization (#239831) and @yuka30240 (R1).
set_option maxHeartbeats 1400000 in
private lemma slack104 {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    (∑ j ∈ range (2 * a + 1), p ^ j) < nextPrime p ^ (2 * a) := by
  have hnext : p + 1 ≤ nextPrime p := (Nat.find_spec (Nat.exists_infinite_primes (p + 1))).1
  suffices hgeom : ∀ n : ℕ, 2 ≤ n → ∑ j ∈ range (n + 1), p ^ j < (p + 1) ^ n from
    (hgeom (2 * a) (by omega)).trans_le (Nat.pow_le_pow_left hnext _)
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have := hp.pos
    simp [sum_range_succ]
    nlinarith
  | succ n _ ih =>
    rw [geom_sum_succ, pow_succ' (p + 1), add_mul, one_mul]
    exact add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ih hp.pos)
      (Nat.one_le_pow _ _ (Nat.succ_pos p))

set_option maxHeartbeats 1400000 in
private lemma surplus104 (S : Finset ℕ) (e : ℕ → ℕ) (hne : S.Nonempty)
    (h : ∀ p ∈ S, p.Prime ∧ 0 < e p)
    (hf : ∀ q : ℕ, q.Prime →
      (∑ p ∈ S, (∑ j ∈ range (2 * e p + 1), p ^ j : ℕ).factorization q) ≤
        ∑ p ∈ S, (nextPrime p ^ (2 * e p)).factorization q) :
    ∃ R : ℕ, 1 < R ∧ Odd R ∧ R < 4 ^ (∑ p ∈ S, e p) ∧
      R * (∏ p ∈ S, ∑ j ∈ range (2 * e p + 1), p ^ j) = ∏ p ∈ S, nextPrime p ^ (2 * e p) := by
  let f (p : ℕ) := ∑ j ∈ range (2 * e p + 1), p ^ j
  let g (p : ℕ) := nextPrime p ^ (2 * e p)
  have hlast (p : ℕ) (hp : p ∈ S) : p ^ (2 * e p) < f p := by
    dsimp [f]
    rw [geom_sum_succ']
    exact Nat.lt_add_of_pos_right (sum_pos (fun _ _ => pow_pos (h p hp).1.pos _)
      ⟨0, mem_range.mpr (Nat.mul_pos (by decide) (h p hp).2)⟩)
  have hfg (p : ℕ) (hp : p ∈ S) : f p < g p := slack104 (h p hp).1 (h p hp).2
  have hfpos (p : ℕ) (hp : p ∈ S) : 0 < f p := (Nat.zero_le _).trans_lt (hlast p hp)
  have hgpos (p : ℕ) (hp : p ∈ S) : 0 < g p := (hfpos p hp).trans (hfg p hp)
  have hdvd : S.prod f ∣ S.prod g := by
    refine (Nat.factorization_le_iff_dvd (prod_pos hfpos).ne' (prod_pos hgpos).ne').mp
      (Finsupp.le_def.mpr fun q => ?_)
    by_cases hq : q.Prime
    · rw [Nat.factorization_prod_apply (fun p hp => (hfpos p hp).ne'),
          Nat.factorization_prod_apply (fun p hp => (hgpos p hp).ne')]
      exact hf q hq
    · rw [Nat.factorization_eq_zero_of_not_prime _ hq]
      exact Nat.zero_le _
  obtain ⟨R, hR⟩ := hdvd
  have heq : R * S.prod f = S.prod g := (mul_comm _ _).trans hR.symm
  refine ⟨R, ?_, ?_, ?_, heq⟩
  · apply Nat.lt_of_mul_lt_mul_right (a := S.prod f)
    rw [one_mul, heq]
    exact prod_lt_prod_of_nonempty hfpos hfg hne
  · have hodd : Odd (S.prod g) := by
      refine prod_induction g Odd (fun _ _ ha hb => ha.mul hb) odd_one ?_
      intro p hp
      have hnext : p + 1 ≤ nextPrime p ∧ (nextPrime p).Prime :=
        Nat.find_spec (Nat.exists_infinite_primes (p + 1))
      have := (h p hp).1.two_le
      exact (hnext.2.odd_of_ne_two (by omega)).pow
    rw [← heq] at hodd
    exact (Nat.odd_mul.mp hodd).1
  · apply Nat.lt_of_mul_lt_mul_right (a := S.prod f)
    rw [heq, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_lt_prod_of_nonempty hgpos ?_ hne
    intro p hp
    obtain ⟨r, hr, hpr, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul p (h p hp).1.ne_zero
    have hnext : nextPrime p ≤ 2 * p :=
      (Nat.find_min' (Nat.exists_infinite_primes (p + 1)) ⟨hpr, hr⟩).trans hr2
    calc
      g p ≤ (2 * p) ^ (2 * e p) := Nat.pow_le_pow_left hnext _
      _ = 4 ^ e p * p ^ (2 * e p) := by rw [mul_pow, pow_mul 2]; rfl
      _ < 4 ^ e p * f p := Nat.mul_lt_mul_of_pos_left (hlast p hp) (by positivity)

-- The exponent-one case of the surplus argument follows the reductions of
-- @aiandcivilization (#239831) and @yuka30240 (R1).
set_option maxHeartbeats 1400000 in
private lemma three104_value (p : ℕ) :
    (∑ j ∈ range 3, p ^ j).factorization 3 = if p % 3 = 1 then 1 else 0 := by
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one]
  split_ifs with hp
  · obtain ⟨k, rfl⟩ : ∃ k, p = 1 + 3 * k := ⟨p / 3, by omega⟩
    rw [show 1 + (1 + 3 * k) + (1 + 3 * k) ^ 2 = 3 * (1 + 3 * (k + k ^ 2)) by ring,
      Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
      Nat.prime_three.factorization_self, Nat.factorization_eq_zero_of_not_dvd, add_zero]
    omega
  · apply Nat.factorization_eq_zero_of_not_dvd
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.add_mod 1 p, Nat.pow_mod]
    rcases show p % 3 = 0 ∨ p % 3 = 2 by omega with h | h <;> norm_num [h]

set_option maxHeartbeats 1400000 in
private lemma three104_coprime (p q : ℕ) (hq : q.Prime) (hm : q % 3 = 2) :
    q.Coprime (∑ j ∈ range 3, p ^ j) := by
  let _ : Fact q.Prime := ⟨hq⟩
  rw [hq.coprime_iff_not_dvd, ← ZMod.natCast_eq_zero_iff]
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, Nat.cast_add,
    Nat.cast_one, Nat.cast_pow]
  intro hz
  have hc : (p : ZMod q) ^ 3 = 1 := by
    linear_combination ((p : ZMod q) - 1) * hz
  have hne : (p : ZMod q) ≠ 0 := by
    intro h
    simp [h] at hc
  have h1 := ZMod.pow_card_sub_one_eq_one hne
  rw [show q - 1 = 3 * (q / 3) + 1 by omega, pow_add, pow_mul, hc, one_pow, one_mul,
    pow_one] at h1
  rw [h1, one_pow] at hz
  have hd : q ∣ 3 := (ZMod.natCast_eq_zero_iff _ _).mp (by norm_num at hz ⊢; exact hz)
  rcases (Nat.dvd_prime Nat.prime_three).mp hd with h | h <;> omega

set_option maxHeartbeats 1400000 in
private lemma three104 (S : Finset ℕ) (R : ℕ) (h : ∀ p ∈ S, Nat.Prime p)
    (heq : R * (∏ p ∈ S, ∑ j ∈ range 3, p ^ j) = ∏ p ∈ S, nextPrime p ^ 2) :
    R.factorization 3 + (S.filter (fun p => p % 3 = 1)).card = (if 2 ∈ S then 2 else 0) ∧
      (∏ p ∈ S.filter (fun p => nextPrime p % 3 = 2), nextPrime p ^ 2) ∣ R := by
  have hq (p : ℕ) : p + 1 ≤ nextPrime p ∧ (nextPrime p).Prime :=
    Nat.find_spec (Nat.exists_infinite_primes (p + 1))
  constructor
  · have h₁ : ∀ p ∈ S, (∑ j ∈ range 3, p ^ j) ≠ 0 := by
      intro p _
      simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one]
      positivity
    have h₂ : ∀ p ∈ S, nextPrime p ^ 2 ≠ 0 := fun p _ => pow_ne_zero _ (hq p).2.ne_zero
    have hR : R ≠ 0 := left_ne_zero_of_mul (heq.symm ▸ prod_ne_zero_iff.mpr h₂)
    have hv := congrArg (fun n : ℕ => n.factorization 3) heq
    rw [Nat.factorization_mul hR (prod_ne_zero_iff.mpr h₁), Finsupp.add_apply,
      Nat.factorization_prod_apply h₁, Nat.factorization_prod_apply h₂] at hv
    simp_rw [three104_value, sum_boole, Nat.cast_id] at hv
    rw [hv, ← sum_ite_eq' S 2 (fun _ => (2 : ℕ))]
    refine sum_congr rfl fun p hp => ?_
    have hh : nextPrime p = 3 ↔ p = 2 := by
      have := (h p hp).two_le
      have := (hq p).1
      constructor
      · omega
      · rintro rfl
        exact le_antisymm (Nat.find_min' (Nat.exists_infinite_primes (2 + 1))
          (show 2 + 1 ≤ 3 ∧ Nat.Prime 3 from ⟨le_rfl, Nat.prime_three⟩)) (hq 2).1
    simp only [(hq p).2.factorization_pow, Finsupp.single_apply, hh]
  · have hc : Nat.Coprime (∏ p ∈ S.filter (fun p => nextPrime p % 3 = 2), nextPrime p ^ 2)
        (∏ p ∈ S, ∑ j ∈ range 3, p ^ j) := by
      refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.pow_left 2 ?_
      exact Nat.Coprime.prod_right fun a _ =>
        three104_coprime a _ (hq p).2 (mem_filter.mp hp).2
    apply hc.dvd_of_dvd_mul_right
    rw [heq]
    exact prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)

-- Following the shifted-prime arguments of @aiandcivilization #239831 and @yuka30240 R1.
set_option maxHeartbeats 1400000 in
private lemma least104 (S : Finset ℕ) (e : ℕ → ℕ) {A B C : ℕ}
    (hb : 0 < B) (hc : 0 < C) (h : ∀ p ∈ S, Nat.Prime p)
    (hlt : C < ∏ p ∈ S, nextPrime p ^ (2 * e p))
    (he : A * C = B * ∏ p ∈ S, nextPrime p ^ (2 * e p)) :
    let q := (A / Nat.gcd A B).minFac
    let p := Nat.findGreatest Nat.Prime (q - 1)
    p ∈ S ∧ nextPrime p = q := by
  intro q p
  have hba : B < A := by
    apply (mul_lt_mul_iff_left₀ hc).mp
    rw [he]
    exact Nat.mul_lt_mul_of_pos_left hlt hb
  have hq : Nat.Prime q := by
    apply Nat.minFac_prime
    intro hone
    have heq := Nat.mul_div_cancel' (Nat.gcd_dvd_left A B)
    rw [hone, mul_one] at heq
    exact hba.not_ge (heq.ge.trans (Nat.le_of_dvd hb (Nat.gcd_dvd_right A B)))
  have hg := Nat.gcd_pos_of_pos_right A hb
  have hd : A / Nat.gcd A B ∣ ∏ p ∈ S, nextPrime p ^ (2 * e p) := by
    apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
    refine ⟨C, Nat.eq_of_mul_eq_mul_left hg ?_⟩
    rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right A B),
      ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left A B), he]
  have hqd : q ∣ ∏ p ∈ S, nextPrime p ^ (2 * e p) := (Nat.minFac_dvd _).trans hd
  obtain ⟨r, hr, hrq⟩ := (Nat.prime_iff.mp hq).exists_mem_finset_dvd hqd
  have hn : r + 1 ≤ nextPrime r ∧ Nat.Prime (nextPrime r) :=
    Nat.find_spec (Nat.exists_infinite_primes (r + 1))
  have hqr : q = nextPrime r :=
    ((Nat.dvd_prime hn.2).mp (hq.dvd_of_dvd_pow hrq)).resolve_left hq.ne_one
  have hpr : p = r := by
    apply Nat.findGreatest_eq_iff.mpr
    refine ⟨by omega, fun _ => h r hr, ?_⟩
    intro n hrn hnq hnp
    have : nextPrime r ≤ n := Nat.find_min' (Nat.exists_infinite_primes (r + 1)) ⟨hrn, hnp⟩
    omega
  rw [hpr]
  exact ⟨hr, hqr.symm⟩

-- The running ratio A/B equals the product of the unprocessed
-- capacities divided by the product of the unprocessed geometric sums.
-- Its reduced numerator selects a successor still to be processed.
set_option maxHeartbeats 1400000 in
private lemma decode104 (S : Finset ℕ) (e : ℕ → ℕ)
    (h : ∀ p ∈ S, Nat.Prime p ∧ 0 < e p) (A B : ℕ) (U : Finset ℕ) (hb : 0 < B)
    (he : A * (∏ p ∈ S, ∑ j ∈ range (2*e p+1), p^j) = B * ∏ p ∈ S, nextPrime p ^ (2*e p)) :
    ∃ L : List ℕ, L.length = S.card ∧ L.sum = ∑ p ∈ S, e p ∧ (∀ a ∈ L, 0 < a) ∧
      (L = List.replicate S.card 1 ↔ ∀ p ∈ S, e p = 1) ∧
      let step := fun (v : ℕ × ℕ × Finset ℕ) (a : ℕ) =>
        let q := (v.1 / Nat.gcd v.1 v.2.1).minFac
        let p := Nat.findGreatest Nat.Prime (q-1)
        (v.1 * (∑ j ∈ range (2*a+1), p^j), v.2.1 * q^(2*a), insert p v.2.2)
      let z := L.foldl step (A,B,U)
      z.1 = z.2.1 ∧ z.2.2 = S ∪ U := by
  induction S using Finset.strongInductionOn generalizing A B U with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp at he
      exact ⟨[], by simp [he]⟩
    let G (p : ℕ) := ∑ j ∈ range (2*e p+1), p^j
    let P (p : ℕ) := nextPrime p ^ (2*e p)
    have hG (p : ℕ) (hp : p ∈ S) : 0 < G p :=
      sum_pos (fun _ _ => pow_pos (h p hp).1.pos _) ⟨0,mem_range.mpr (by omega)⟩
    have hlt : (∏ p ∈ S, G p) < ∏ p ∈ S, P p := by
      obtain ⟨p,hp⟩ := hne
      exact prod_lt_prod hG (fun x hx => (slack104 (h x hx).1 (h x hx).2).le)
        ⟨p,hp,slack104 (h p hp).1 (h p hp).2⟩
    let q := (A / Nat.gcd A B).minFac
    let p := Nat.findGreatest Nat.Prime (q-1)
    have hm : p ∈ S ∧ nextPrime p = q := least104 S e hb (prod_pos hG)
      (fun x hx => (h x hx).1) hlt he
    have hp := hm.1
    have hpq := hm.2
    have hp0 : 0 < q := by
      rw [← hpq]
      exact (Nat.find_spec (Nat.exists_infinite_primes (p+1))).2.pos
    let T := S.erase p
    have hT : T ⊂ S := erase_ssubset hp
    have hnext : A*G p * (∏ x ∈ T, G x) = B*q^(2*e p) * ∏ x ∈ T, P x := by
      rw [mul_assoc,mul_assoc,← hpq]
      change A*(G p * ∏ x ∈ S.erase p, G x) = B*(P p * ∏ x ∈ S.erase p, P x)
      rw [mul_prod_erase _ _ hp,mul_prod_erase _ _ hp]
      exact he
    obtain ⟨L,hL,hs,hpos,hall,hout⟩ := ih T hT (fun x hx => h x (hT.1 hx)) _ _
      (insert p U) (Nat.mul_pos hb (pow_pos hp0 _)) hnext
    have hc : S.card = T.card + 1 := (card_erase_add_one hp).symm
    refine ⟨e p :: L,by simp [hc,hL],?_,?_,?_,?_⟩
    · rw [List.sum_cons,hs];exact add_sum_erase _ _ hp
    · simpa using And.intro (h p hp).2 hpos
    · rw [hc,List.replicate_succ,List.cons.injEq,hall]
      rw [show S = insert p T from (insert_erase hp).symm]
      simp
    · change _ ∧ _ at hout
      refine ⟨hout.1,hout.2.trans ?_⟩
      ext x
      simp [T]
      grind

-- In the squarefree case the same transition can reject a partial word
-- as soon as its running ratio reaches four to the remaining length.
set_option maxHeartbeats 1400000 in
private lemma guard104 (S : Finset ℕ) (A B : ℕ) (hb : 0 < B)
    (hp : ∀ p ∈ S, Nat.Prime p)
    (he : A * (∏ p ∈ S, ∑ j ∈ range 3, p^j) = B * ∏ p ∈ S, nextPrime p ^ 2) :
    let test := Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun x y => decide (x=y))
          (fun k f x y => decide (y<x ∧ x<y*4^(k+1)) &&
            let q := (x / Nat.gcd x y).minFac
            let p := Nat.findGreatest Nat.Prime (q-1)
            f (x*(1+p+p^2)) (y*q^2))
    test S.card A B = true := by
  induction S using Finset.strongInductionOn generalizing A B with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp at he
      subst A
      exact decide_eq_true (Eq.refl B)
    let G (p : ℕ) := ∑ j ∈ range 3, p^j
    let P (p : ℕ) := nextPrime p ^ 2
    have hG (p : ℕ) (hm : p ∈ S) : 0 < G p :=
      sum_pos (fun _ _ => pow_pos (hp p hm).pos _) ⟨0,by simp⟩
    have hlt (p : ℕ) (hm : p ∈ S) : G p < P p := slack104 (hp p hm) (by decide : 0<1)
    have hlow := prod_lt_prod_of_nonempty hG hlt hne
    have hhi : (∏ p ∈ S, P p) < 4^S.card * ∏ p ∈ S, G p := by
      rw [← prod_const,← prod_mul_distrib]
      refine prod_lt_prod_of_nonempty (fun p hm => (hG p hm).trans (hlt p hm)) ?_ hne
      intro p hm
      obtain ⟨r,hr,hpr,h2⟩ := Nat.exists_prime_lt_and_le_two_mul p (hp p hm).ne_zero
      have hu : nextPrime p ≤ 2*p := (Nat.find_min' (Nat.exists_infinite_primes (p+1))
        ⟨hpr,hr⟩).trans h2
      apply (Nat.pow_le_pow_left hu 2).trans_lt
      simp [G,sum_range_succ]
      nlinarith
    have hguard : B<A ∧ A<B*4^S.card := by
      constructor
      · apply Nat.lt_of_mul_lt_mul_right (a := ∏ p ∈ S, G p)
        rw [show A * (∏ p ∈ S, G p) = _ from he]
        exact Nat.mul_lt_mul_of_pos_left hlow hb
      · apply Nat.lt_of_mul_lt_mul_right (a := ∏ p ∈ S, G p)
        rw [show A * (∏ p ∈ S, G p) = _ from he,mul_assoc B (4^S.card)]
        exact Nat.mul_lt_mul_of_pos_left hhi hb
    let q := (A / Nat.gcd A B).minFac
    let p := Nat.findGreatest Nat.Prime (q-1)
    have hm : p ∈ S ∧ nextPrime p = q := least104 S (fun _ => 1) hb (prod_pos hG) hp hlow he
    have hq : 0 < q := hm.2 ▸ (Nat.find_spec (Nat.exists_infinite_primes (p+1))).2.pos
    have ht : S.erase p ⊂ S := erase_ssubset hm.1
    have hnext : A*(1+p+p^2) * (∏ x ∈ S.erase p, G x) = B*q^2 * ∏ x ∈ S.erase p, P x := by
      rw [show 1+p+p^2=G p by simp [G,sum_range_succ],mul_assoc,mul_assoc,← hm.2]
      change A*(G p * ∏ x ∈ S.erase p, G x) = B*(P p * ∏ x ∈ S.erase p, P x)
      rw [mul_prod_erase _ _ hm.1,mul_prod_erase _ _ hm.1]
      exact he
    rw [← card_erase_add_one hm.1] at hguard ⊢
    simp only [decide_eq_true hguard,Bool.true_and]
    exact ih _ ht _ _ (Nat.mul_pos hb (pow_pos hq _)) (fun x hx => hp x (ht.1 hx)) hnext

set_option maxHeartbeats 1400000 in
private lemma tiny104 (S : Finset ℕ) (R : ℕ) (h3 : 3≤S.card) (hR : 1<R) (hodd : Odd R)
    (hu : R<4^S.card) (hp : ∀ p ∈ S, Nat.Prime p)
    (he : R * (∏ p ∈ S, ∑ j ∈ range 3, p^j) = ∏ p ∈ S, nextPrime p ^ 2) :
    4≤S.card := by
  let test := Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun x y => decide (x=y))
      (fun k f x y => decide (y<x ∧ x<y*4^(k+1)) &&
        let q := (x / Nat.gcd x y).minFac
        let p := Nat.findGreatest Nat.Prime (q-1)
        f (x*(1+p+p^2)) (y*q^2))
  have htest : test S.card R 1 = true := guard104 S R 1 (by decide) hp (by simpa using he)
  by_contra! h
  rw [show S.card = 3 by omega] at htest hu
  have hall : ∀ i : Fin 31, test 3 (2*i.val+3) 1 = false := by
    unfold test
    decide +kernel
  obtain ⟨x,hx⟩ := hodd
  have heq := hall ⟨x-1,by norm_num at hu;omega⟩
  change test 3 (2*(x-1)+3) 1 = false at heq
  rw [show 2*(x-1)+3=R by omega,htest] at heq
  contradiction

-- Near the end of the word, a known prime below the next successor
-- suffices to show the residual ratio cannot drop quickly enough.
set_option maxHeartbeats 1400000 in
private lemma cut104 (k A B q t : ℕ) (hq : Nat.Prime q) (ht : Nat.Prime t)
    (htq : t < q) (hw : A / Nat.gcd A B = q) (hbound : B*q^2*4^(k+1) ≤ A*t^2) :
    let test := Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun x y => decide (x=y))
      (fun k f x y => decide (y<x ∧ x<y*4^(k+1)) &&
        let q := (x / Nat.gcd x y).minFac
        let p := Nat.findGreatest Nat.Prime (q-1)
        f (x*(1+p+p^2)) (y*q^2))
    test (k+2) A B = false := by
  let p := Nat.findGreatest Nat.Prime (q-1)
  have hp : t ≤ p := Nat.le_findGreatest (by omega : t≤q-1) ht
  have hbad : ¬ A*(1+p+p^2) < B*q^2*4^(k+1) :=
    not_lt.mpr (hbound.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hp 2).trans
      (Nat.le_add_left _ _))))
  have hmin : q.minFac = q := ((Nat.dvd_prime hq).mp (Nat.minFac_dvd q)).resolve_left
    (Nat.minFac_prime hq.ne_one).ne_one
  simp only [hw,hmin,show Nat.findGreatest Nat.Prime (q-1) = p from rfl,hbad,
    and_false,decide_false,Bool.false_and,Bool.and_false]

set_option maxHeartbeats 1400000 in
private lemma four104 (S : Finset ℕ) (R : ℕ) (h3 : 4≤S.card) (hR : 1<R) (hodd : Odd R)
    (hu : R<4^S.card) (hp : ∀ p ∈ S, Nat.Prime p)
    (he : R * (∏ p ∈ S, ∑ j ∈ range 3, p^j) = ∏ p ∈ S, nextPrime p ^ 2) :
    5≤S.card := by
  let test := Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun x y => decide (x=y))
      (fun k f x y => decide (y<x ∧ x<y*4^(k+1)) &&
        let q := (x / Nat.gcd x y).minFac
        let p := Nat.findGreatest Nat.Prime (q-1)
        f (x*(1+p+p^2)) (y*q^2))
  have htest : test S.card R 1 = true := guard104 S R 1 (by decide) hp (by simpa using he)
  by_contra! h
  rw [show S.card = 4 by omega] at htest hu
  have hall : ∀ i : Fin 127, i.val ≠ 8 → i.val ≠ 29 → test 4 (2*i.val+3) 1 = false := by
    unfold test
    decide +kernel
  obtain ⟨x,hx⟩ := hodd
  have hm : x-1 < 127 := by norm_num at hu;omega
  have step : ∀ k x y X Y : ℕ,
      (let q := (x / Nat.gcd x y).minFac
       let p := Nat.findGreatest Nat.Prime (q-1)
       x*(1+p+p^2) = X ∧ y*q^2 = Y) → test k X Y = false → test (k+1) x y = false := by
    intro k x y X Y hxy ht
    obtain ⟨rfl,rfl⟩ := hxy
    exact (congrArg (fun b => decide (y<x ∧ x<y*4^(k+1)) && b) ht).trans (Bool.and_false _)
  have hfalse : test 4 R 1 = false := by
    by_cases h19 : R = 19
    · rw [h19]
      refine step 3 19 1 5833 361 (by decide +kernel) ?_
      refine step 2 5833 361 502472119 34023889 (by decide +kernel) ?_
      exact cut104 0 502472119 34023889 86143 65537 (by norm_num) (by norm_num) (by decide)
        (by decide) (by decide)
    by_cases h61 : R = 61
    · rw [h61]
      refine step 3 61 1 216001 3721 (by decide +kernel) ?_
      exact cut104 1 216001 3721 3541 2003 (by norm_num) (by norm_num) (by decide)
        (by decide) (by decide)
    rw [show R=2*(x-1)+3 by omega]
    exact hall ⟨x-1,hm⟩ (by dsimp;omega) (by dsimp;omega)
  rw [htest] at hfalse
  contradiction

-- With every exponent one, only the number of steps and surplus vary.
def H1 : Prop :=
  ∀ k R : ℕ, 5 ≤ k → 1 < R → Odd R → R < 4^k →
    let step := fun (v : ℕ × ℕ × Finset ℕ) (a : ℕ) =>
      let q := (v.1 / Nat.gcd v.1 v.2.1).minFac
      let p := Nat.findGreatest Nat.Prime (q-1)
      (v.1 * (∑ j ∈ range (2*a+1), p^j), v.2.1 * q^(2*a), insert p v.2.2)
    let z := (List.replicate k 1).foldl step (R,1,∅)
    let S := z.2.2
    S.card = k →
    R.factorization 3 + (S.filter (fun p => p%3=1)).card = (if 2 ∈ S then 2 else 0) →
    (∏ p ∈ S.filter (fun p => nextPrime p % 3 = 2), nextPrime p ^ 2) ∣ R → z.1 ≠ z.2.1

-- Otherwise each positive composition representing a mixed or repeated
-- exponent pattern determines one terminal equality to check.
def H2 : Prop :=
  ∀ (L : List ℕ) (R : ℕ), 2 ≤ L.length → (∀ a ∈ L, 0 < a) →
    L ≠ List.replicate L.length 1 → 1 < R → Odd R → R < 4^L.sum →
    let step := fun (v : ℕ × ℕ × Finset ℕ) (a : ℕ) =>
      let q := (v.1 / Nat.gcd v.1 v.2.1).minFac
      let p := Nat.findGreatest Nat.Prime (q-1)
      (v.1 * (∑ j ∈ range (2*a+1), p^j), v.2.1 * q^(2*a), insert p v.2.2)
    let z := L.foldl step (R,1,∅)
    z.2.2.card = L.length → z.1 ≠ z.2.1

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → OMA.R_oeis_a350072_R2_H2_R1.H2 := by
  intro squarefree repeated S e hc hpair h G _
  by_contra! hf
  obtain ⟨R,hR,hodd,hu,he⟩ := surplus104 S e (card_pos.mp (by omega)) h hf
  obtain ⟨L,hlen,hs,hpos,hall,hout⟩ := decode104 S e h R 1 ∅ (by decide) (by simpa using he)
  obtain ⟨heq,hset⟩ := hout
  rw [union_empty] at hset
  by_cases hone : ∀ p ∈ S, e p = 1
  · have h3 : 3 ≤ S.card := by
      by_contra! h2
      exact hpair ⟨by omega,hone⟩
    have hsum : ∑ p ∈ S, e p = S.card := by
      rw [sum_congr (s₂:=S) (g:=fun _ => 1) rfl hone];simp
    rw [hsum] at hu
    have hprod : R * (∏ p ∈ S, ∑ j ∈ range 3, p^j) = ∏ p ∈ S, nextPrime p ^ 2 := by
      have hleft : (∏ p ∈ S, ∑ j ∈ range (2*e p+1), p^j) = ∏ p ∈ S, ∑ j ∈ range 3, p^j :=
        prod_congr rfl (fun p hp => by rw [hone p hp])
      have hright : (∏ p ∈ S, nextPrime p ^ (2*e p)) = ∏ p ∈ S, nextPrime p ^ 2 :=
        prod_congr rfl (fun p hp => by rw [hone p hp])
      rw [← hleft,← hright]
      exact he
    have hp : ∀ p ∈ S, Nat.Prime p := fun p hm => (h p hm).1
    have hk := four104 S R (tiny104 S R h3 hR hodd hu hp hprod) hR hodd hu hp hprod
    obtain ⟨hval,hdvd⟩ := three104 S R hp hprod
    rw [hall.mpr hone] at heq hset
    have ht := squarefree S.card R hk hR hodd hu
    dsimp only at ht
    rw [hset] at ht
    exact ht rfl hval hdvd heq
  · have hn : L ≠ List.replicate L.length 1 := by rw [hlen];exact mt hall.mp hone
    rw [← hs] at hu
    have ht := repeated L R (by omega) hpos hn hR hodd hu
    exact ht (by rw [hset,hlen]) heq

end OMA.R_oeis_a350072_R2_H2_R1_H2_R1

