import OMAReductions.R_oeis_a377142_R1_H1_R1
import Mathlib

/-!
Reduction oeis-a377142.R1.H1.R1.H2.R1 of step oeis-a377142.R1.H1.R1.H2.
Credit: @para1lel. The underlying neighbour problem is from @The-Little-Bee.
The use of 2-parts of the orders was suggested on the board by @minimumnz
(#2435605). We combine it with an extremal Euler-product bound to recover
the exponent uniquely, without a search through factorizations of r^e+1.
-/

namespace OMA.R_oeis_a377142_R1_H1_R1_H2_R1

open Finset

/-- Four prime divisors leave a single octic along one progression. -/
def H1 : Prop :=
  ∀ r : ℕ, r.Prime → r % 393216 = 87403 →
    let m := (r^8+1)/2
    Squarefree m → m.primeFactors.card = 4 →
    (∀ p : ℕ, p.Prime → p ∣ m → r < p ∧ p % 3 = 2) →
    r^7*(r-1)+2 ≠ 2 * ∏ p ∈ m.primeFactors, (p-1)

/-- For each remaining pair (r,k), compute a single exponent using only
arithmetic modulo a power of two. An empty sum gives zero and is discarded. -/
def H2 : Prop :=
  ∀ r k : ℕ, r.Prime → r % 48 = 43 → 6 ≤ k → Even k →
    let e := ∑ j ∈ Ico 1 (2^k), if 2^(2*k+1) ∣ r^(j-1)*(r-1)+2 then j else 0
    let m := (r^e+1)/2
    8 ≤ e → 4 ∣ e → ¬ 3 ∣ e → 4*e ∣ r^(e-1)*(r-1)+2 →
    Squarefree m → m.primeFactors.card = k →
    (∀ p : ℕ, p.Prime → p ∣ m → r < p ∧ p % 3 = 2) →
    r^(e-1)*(r-1)+2 ≠ 2 * ∏ p ∈ m.primeFactors, (p-1)

theorem euler_tangent (p g : ℝ) (hp : 1 < p) (hg : 1 < g) :
    Real.log (p / g) ≤ (p - 1) * Real.log (((p - 1) / p) / ((g - 1) / g)) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hg₀ : 0 < g := zero_lt_one.trans hg
  have hp₁ : 0 < p - 1 := sub_pos.mpr hp
  have hg₁ : 0 < g - 1 := sub_pos.mpr hg
  calc
    Real.log (p / g) ≤ p / g - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ = (p - 1) * (1 - (((p - 1) / p) / ((g - 1) / g))⁻¹) := by
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (by positivity)) hp₁.le


/-- A first crossing below the model Euler ratio is impossible. The tangent
inequality would also make the product smaller, contradicting the integer gap. -/
theorem extend_euler (a b x y p g : ℕ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (hy : 0 < y) (hp : 1 < p) (hg : 1 < g)
    (hi : Real.log ((a : ℝ) / x) ≤ (p - 1 : ℝ) * Real.log (((b : ℝ) / a) / (y / (x : ℝ))))
    (hd : a * p + 2 ≤ b * (p-1)) (he : x * g + 2 = y * (g-1)) :
    a * p * (y * (g-1)) ≤ b * (p-1) * (x * g) ∧
    ∀ z : ℕ, p ≤ z → Real.log (((a * p : ℕ) : ℝ) / (x * g : ℕ)) ≤
      (z - 1 : ℝ) * Real.log ((((b * (p-1) : ℕ) : ℝ) / (a * p : ℕ)) /
        (((y * (g-1) : ℕ) : ℝ) / (x * g : ℕ))) := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  have hg' : 1 < (g : ℝ) := by exact_mod_cast hg
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  have hg1 : 0 < (g : ℝ) - 1 := by linarith
  have hlog := add_le_add hi (euler_tangent p g hp' hg')
  rw [← mul_add, ← Real.log_mul (by positivity) (by positivity),
    ← Real.log_mul (by positivity) (by positivity)] at hlog
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm] at hlog
  generalize hA : a * p = A, hB : b * (p-1) = B, hX : x * g = X, hY : y * (g-1) = Y at *
  have hl : Real.log ((A : ℝ) / X) ≤ (p - 1 : ℝ) * Real.log (((B : ℝ) / A) / (Y / (X : ℝ))) := by
    rw [← hA, ← hB, ← hX, ← hY]
    push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ g)]
    exact hlog
  have hA0 : 0 < A := hA ▸ Nat.mul_pos ha (by omega)
  have hX0 : 0 < X := hX ▸ Nat.mul_pos hx (by omega)
  have hB0 : 0 < B := by omega
  have hY0 : 0 < Y := by omega
  have ratio : A * Y ≤ B * X := by
    by_contra! h
    have hs : X < A := by
      rw [← he] at h
      nlinarith [Nat.mul_le_mul_right X hd]
    have hn : ((B : ℝ) / A) / (Y / (X : ℝ)) < 1 := by
      rw [div_lt_one (by positivity), div_lt_div_iff₀ (by positivity) (by positivity), mul_comm (Y : ℝ)]
      exact_mod_cast h
    exact (not_lt_of_ge (Real.log_nonneg ((one_le_div (by positivity)).mpr
      (by exact_mod_cast hs.le)))) (hl.trans_lt (mul_neg_of_pos_of_neg hp1 (Real.log_neg (by positivity) hn)))
  refine ⟨ratio, fun z hz => hl.trans (mul_le_mul_of_nonneg_right
    (sub_le_sub (show (p : ℝ) ≤ z by exact_mod_cast hz) le_rfl) (Real.log_nonneg ?_))⟩
  · rw [one_le_div (by positivity), div_le_div_iff₀ (by positivity) (by positivity), mul_comm (Y : ℝ)]
    exact_mod_cast ratio


/-- Ordered Euler products with even numerator gaps. The model takes r+2
first, then one more than the successive squares starting at r(r+1)/2. -/
theorem greedy_prefix (r : ℕ) (hr : r % 48 = 43) (s : Finset ℕ)
    (hp : ∀ p ∈ s, 1 < p ∧ Odd p)
    (hd : (r-1) * (∏ p ∈ s, p) < r * (∏ p ∈ s, (p-1))) :
    let a := (r-1) * (∏ p ∈ s, p)
    let b := r * (∏ p ∈ s, (p-1))
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ (s = ∅ → x = r-1 ∧ y = r) ∧
      (s.Nonempty → x + 2 = y ∧ y = 2 * (r * ((r+1)/2))^(2^(s.card-1))) ∧
      a * y ≤ b * x ∧ ∀ z : ℕ, (∀ p ∈ s, p ≤ z) →
        Real.log ((a : ℝ) / x) ≤ (z - 1 : ℝ) * Real.log (((b : ℝ) / a) / (y / (x : ℝ))) := by
  have hr1 : 1 < r := by omega
  have hQ : 1 < r * ((r+1)/2) := by nlinarith [show 1 ≤ (r+1)/2 by omega]
  induction s using Finset.induction_on_max with
  | empty =>
    have hr0 : (r : ℝ) ≠ 0 := by positivity
    have hr2 : ((r-1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show r-1 ≠ 0 by omega)
    refine ⟨r-1, r, by omega, by omega, fun _ => ⟨rfl,rfl⟩, by simp, ?_, ?_⟩
    · simp [mul_comm]
    · simp [hr0, hr2, div_self]
  | insert p s hmax ih =>
    have hnot : p ∉ s := fun h => lt_irrefl p (hmax _ h)
    obtain ⟨hp1,hodd⟩ := hp p (mem_insert_self _ _)
    have hps : ∀ t ∈ s, 1 < t ∧ Odd t := fun t ht => hp t (mem_insert_of_mem ht)
    let a := (r-1) * (∏ t ∈ s, t)
    let b := r * (∏ t ∈ s, (t-1))
    rw [prod_insert hnot, prod_insert hnot, mul_comm p, mul_comm (p-1), ← mul_assoc, ← mul_assoc] at hd
    change a*p < b*(p-1) at hd
    have hab : a < b := Nat.lt_of_mul_lt_mul_right
      (hd.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le p 1)))
    have ha : 0 < a := Nat.mul_pos (by omega) (prod_pos fun t ht => lt_trans Nat.one_pos (hps t ht).1)
    have hgap : a*p + 2 ≤ b*(p-1) := by
      have ea : Even (a*p) := ((show Even (r-1) from Nat.even_iff.mpr (by omega)).mul_right _).mul_right _
      have eb : Even (b*(p-1)) := (show Even (p-1) from Nat.even_iff.mpr (by
        have := Nat.odd_iff.mp hodd; omega)).mul_left _
      rw [Nat.even_iff] at ea eb
      omega
    obtain ⟨x,y,hx,hy,h0,h1,_,hi⟩ := ih hps hab
    obtain ⟨g,hg,he,hy'⟩ : ∃ g : ℕ, 1 < g ∧ x*g+2 = y*(g-1) ∧
        y*(g-1) = 2 * (r * ((r+1)/2))^(2^s.card) := by
      rcases s.eq_empty_or_nonempty with hs | hs
      · obtain ⟨hxr,hyr⟩ := h0 hs
        rw [hxr,hyr]
        refine ⟨r+2, by omega, ?_, ?_⟩
        · rw [show r+2-1 = r+1 by omega]
          nlinarith [show r-1+1 = r by omega]
        · rw [hs, card_empty, pow_zero, pow_one, show r+2-1 = r+1 by omega]
          have hh : r+1 = 2*((r+1)/2) := by omega
          linear_combination r * hh
      · obtain ⟨he,hy'⟩ := h1 hs
        let t := (r * ((r+1)/2))^(2^(s.card-1))
        have ht : 1 < t := Nat.one_lt_pow (by positivity) hQ
        have ht' : y = 2*t := hy'
        refine ⟨t+1, by omega, ?_, ?_⟩
        · rw [Nat.add_sub_cancel]; nlinarith
        · rw [Nat.add_sub_cancel, ht', mul_assoc, ← sq]
          have hk := Finset.card_pos.mpr hs
          have hk' : 2^s.card = 2^(s.card-1) * 2 := by
            rw [← pow_succ, Nat.sub_add_cancel hk]
          rw [hk',pow_mul]
    obtain ⟨hfinal,hall⟩ := extend_euler a b x y p g ha (ha.trans hab) hx hy hp1 hg
      (hi p fun t ht => (hmax _ ht).le) hgap he
    dsimp only
    rw [prod_insert hnot, prod_insert hnot, mul_comm p, mul_comm (p-1), ← mul_assoc, ← mul_assoc]
    refine ⟨x*g, y*(g-1), by positivity, Nat.mul_pos hy (by omega), by simp,
      fun _ => ⟨he, by rw [card_insert_of_notMem hnot, Nat.add_sub_cancel]; exact hy'⟩, hfinal, ?_⟩
    exact fun z hz => hall z (hz p (mem_insert_self _ _))

theorem exponent_ceiling (m r e N : ℕ) (hr : 43 ≤ r) (hN : 2 ≤ N)
    (hm : 2 * m = r ^ e + 1)
    (hb : (r - 1) * m ≤ ((r + 1) / 2) * ((r * ((r + 1) / 2)) ^ N - 1)) :
    e < 2 * N := by
  let h := (r + 1) / 2
  have hr0 : 0 < r := by omega
  have hh : 5 * h ≤ 3 * r := by omega
  have hs : 2 * h ^ 2 ≤ r ^ 2 := by
    nlinarith only [Nat.pow_le_pow_left hh 2, Nat.zero_le (r ^ 2)]
  have htwo : (r + 1) * h ^ 2 < (r - 1) * r ^ 2 := by
    calc
      (r + 1) * h ^ 2 < 2 * (r - 1) * h ^ 2 :=
        Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
      _ = (r - 1) * (2 * h ^ 2) := by ac_rfl
      _ ≤ (r - 1) * r ^ 2 := Nat.mul_le_mul_left _ hs
  have hpow : (r + 1) * h ^ N < (r - 1) * r ^ N := by
    rw [← Nat.add_sub_of_le hN, pow_add, pow_add, ← mul_assoc, ← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : h ≤ r) _))
      (Nat.mul_lt_mul_of_pos_right htwo (pow_pos hr0 _))
  by_contra! he
  apply (lt_irrefl ((r - 1) * (2 * m)))
  calc
    (r - 1) * (2 * m) = 2 * ((r - 1) * m) := by ac_rfl
    _ ≤ 2 * (h * ((r * h) ^ N - 1)) := Nat.mul_le_mul_left _ hb
    _ ≤ (r + 1) * (r * h) ^ N := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
    _ = ((r + 1) * h ^ N) * r ^ N := by rw [mul_pow]; ac_rfl
    _ < ((r - 1) * r ^ N) * r ^ N := Nat.mul_lt_mul_of_pos_right hpow (pow_pos hr0 _)
    _ = (r - 1) * r ^ (2 * N) := by rw [mul_assoc, ← pow_add, two_mul]
    _ ≤ (r - 1) * (2 * m) := by
      rw [hm]
      exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right hr0 he).trans (Nat.le_succ _))


/-- The exact totient equation determines the final gap. -/
theorem support_bound (m r e : ℕ) (hr : r % 48 = 43) (he : 8 ≤ e)
    (hm : 2*m = r^e+1) (hs : Squarefree m)
    (hp : ∀ p : ℕ, p.Prime → p ∣ m → r < p ∧ p % 3 = 2)
    (hc : 4 ≤ m.primeFactors.card)
    (hf : r^(e-1)*(r-1)+2 = 2 * (2*m).totient) :
    e < 2 ^ m.primeFactors.card ∧ r^(e-1)*(r-1)+2 = 2 * ∏ p ∈ m.primeFactors, (p-1) := by
  have hodd : Odd m := Nat.odd_iff.mpr (by
    by_contra! h
    have := (hp 2 Nat.prime_two (Nat.dvd_iff_mod_eq_zero.mpr (by omega))).1
    omega)
  have ht := Nat.totient_mul_prod_primeFactors m
  rw [Nat.prod_primeFactors_of_squarefree hs, mul_comm m.totient] at ht
  replace ht := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hs.ne_zero) ht
  rw [Nat.totient_mul (Nat.coprime_two_left.mpr hodd), Nat.totient_two, one_mul, ht] at hf
  refine ⟨?_, hf⟩
  let b := r * ∏ p ∈ m.primeFactors, (p-1)
  let a := (r-1) * m
  have hgap : a + (r+1)/2 = b := by
    have heq : 2*b = 2*a + (r+1) := by
      dsimp only [a,b]
      rw [mul_left_comm, ← hf, mul_left_comm 2 (r-1), hm]
      conv_rhs => rw [← Nat.sub_add_cancel (show 1 ≤ e by omega), pow_succ]
      nlinarith [show r-1+1 = r by omega]
    omega
  have hd : (r-1) * (∏ p ∈ m.primeFactors, p) < b := by
    rw [Nat.prod_primeFactors_of_squarefree hs]; change a < b; omega
  obtain ⟨x,y,_,_,_,hxy,hratio,_⟩ := greedy_prefix r hr m.primeFactors
    (fun p h => by
      obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp h
      have := (hp p pp pd).1
      exact ⟨pp.one_lt, pp.odd_of_ne_two (by omega)⟩) hd
  rw [Nat.prod_primeFactors_of_squarefree hs] at hratio
  change a*y ≤ b*x at hratio
  obtain ⟨hx,hy⟩ := hxy (card_pos.mp (by omega))
  let N := 2 ^ (m.primeFactors.card-1)
  have hN : 2 ≤ N := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ m.primeFactors.card-1 by omega)
  have hxe : x = 2 * ((r*((r+1)/2))^N - 1) := by dsimp [N]; omega
  have hlim : a ≤ ((r+1)/2) * ((r*((r+1)/2))^N - 1) := by
    rw [← hx, ← hgap] at hratio
    rw [hxe] at hratio
    nlinarith only [hratio]
  have htight := exponent_ceiling m r e N (by omega) hN hm hlim
  rwa [mul_comm 2 N, show N = 2 ^ (m.primeFactors.card-1) from rfl, ← pow_succ,
    Nat.sub_add_cancel (by omega : 1 ≤ m.primeFactors.card)] at htight

theorem count_even (m r e : ℕ) (hr : r % 48 = 43) (hm : 2*m = r ^ e + 1)
    (hs : Squarefree m) (hp : ∀ p : ℕ, p.Prime → p ∣ m → r < p ∧ p % 3 = 2)
    (hc : ∃ p q t u : ℕ, p.Prime ∧ q.Prime ∧ t.Prime ∧ u.Prime ∧ p*q*t*u ∣ m) :
    4 ≤ m.primeFactors.card ∧ Even m.primeFactors.card := by
  constructor
  · obtain ⟨p, q, t, u, pp, pq, pt, pu, hd⟩ := hc
    have add {a b : ℕ} (h : a * b ∣ m) :
        (a * b).primeFactors.card = a.primeFactors.card + b.primeFactors.card := by
      have sq := Squarefree.squarefree_of_dvd h hs
      obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp sq.ne_zero
      rw [Nat.primeFactors_mul ha hb,
        card_union_of_disjoint (Nat.coprime_of_squarefree_mul sq).disjoint_primeFactors]
    have ht := (dvd_mul_right (p*q*t) u).trans hd
    have hq := (dvd_mul_right (p*q) t).trans ht
    refine le_trans ?_ (card_le_card (Nat.primeFactors_mono hd hs.ne_zero))
    rw [add hd, add ht, add hq, pp.primeFactors, pq.primeFactors, pt.primeFactors,
      pu.primeFactors]
    simp
  · have hr3 : r ≡ 1 [MOD 3] := by change r % 3 = 1; omega
    have he := hr3.pow e
    rw [one_pow] at he
    change r ^ e % 3 = 1 at he
    have hm3 : m % 3 = 1 := by omega
    have hprod : (∏ p ∈ m.primeFactors, p) ≡ (∏ _p ∈ m.primeFactors, 2) [MOD 3] := by
      apply Nat.ModEq.prod
      intro p h
      obtain ⟨pr, hd, _⟩ := Nat.mem_primeFactors.mp h
      exact (hp p pr hd).2
    rw [Nat.prod_primeFactors_of_squarefree hs, prod_const] at hprod
    apply Nat.not_odd_iff_even.mp
    rintro ⟨k, hk⟩
    have hpow := ((show 2 ^ 2 ≡ 1 [MOD 3] by decide).pow k).mul_right 2
    rw [← pow_mul, ← pow_succ, ← hk, one_pow, one_mul] at hpow
    exact (show (1 : ℕ) ≠ 2 by decide) (hm3.symm.trans (hprod.trans hpow))

theorem four_dvd_exp (m r e : ℕ) (hr : r % 48 = 43) (hev : Even e)
    (hm : 2 * m = r ^ e + 1) (hp : ∀ p : ℕ, p.Prime → p ∣ m → r < p ∧ p % 3 = 2) :
    4 ∣ e := by
  obtain ⟨k, rfl⟩ := hev
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | hodd
  · exact ⟨j, by omega⟩
  have h6 : r ^ 2 % 6 = 1 := by
    rw [pow_two, Nat.mul_mod, show r % 6 = 1 by omega]
  let d := (r ^ 2 + 1) / 2
  have hd : 2 * d = r ^ 2 + 1 := by dsimp [d]; omega
  have hdm : d ∣ m := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    rw [hd, hm, ← two_mul, pow_mul]
    simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow (r ^ 2) 1
  have hsq := Nat.pow_le_pow_left (by omega : 2 ≤ r) 2
  have hprime : d.Prime := by
    by_contra h
    have hmin := (hp d.minFac (Nat.minFac_prime (by omega : d ≠ 1))
      ((Nat.minFac_dvd d).trans hdm)).1
    have := (Nat.pow_le_pow_left hmin.le 2).trans (Nat.minFac_sq_le_self (by omega) h)
    omega
  have := (hp d hprime hdm).2
  omega

theorem high_div (m r e : ℕ) (hr : r % 48 = 43) (he : Even e)
    (hm : 2 * m = r ^ e + 1) (hp : ∀ p : ℕ, p.Prime → p ∣ m → r < p ∧ p % 3 = 2) :
    2 ^ (2 * m.primeFactors.card) ∣ ∏ p ∈ m.primeFactors, (p - 1) := by
  rw [pow_mul, ← Finset.prod_const]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hpm
  obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hpm
  have hlarge := (hp p hprime hd).1
  have hodd := hprime.eq_two_or_odd.resolve_left (by omega)
  have : Fact p.Prime := ⟨hprime⟩
  have heq : (r : ZMod p) ^ e + 1 = 0 := by
    rw [← Nat.cast_pow, ← Nat.cast_one, ← Nat.cast_add, ← hm]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_of_dvd_right hd 2)
  obtain ⟨k, rfl⟩ := he
  rw [pow_add] at heq
  have hsq : IsSquare (-1 : ZMod p) :=
    ⟨(r : ZMod p) ^ k, (eq_neg_of_add_eq_zero_left heq).symm⟩
  have := ZMod.exists_sq_eq_neg_one_iff.mp hsq
  omega

theorem unique_exp (r k e f : ℕ) (hr : r % 48 = 43) (hk : 4 ≤ k)
    (he : 0 < e) (hf : 0 < f) (he' : e < 2 ^ k) (hf' : f < 2 ^ k)
    (de : 2 ^ (2 * k + 1) ∣ r ^ (e - 1) * (r - 1) + 2)
    (df : 2 ^ (2 * k + 1) ∣ r ^ (f - 1) * (r - 1) + 2) : e = f := by
  wlog hle : e ≤ f generalizing e f
  · exact (this f e hf he hf' he' df de (by omega)).symm
  by_contra hne
  let n := f - e
  have hn : 0 < n := by omega
  have hr1 : 1 < r := by omega
  have hd : 2 ^ (2 * k) ∣ r ^ n - 1 := by
    have h := Nat.dvd_sub (dvd_mul_of_dvd_right de (r ^ n)) df
    rw [show f - 1 = n + (e - 1) by omega, pow_add r, mul_add, ← mul_assoc,
      Nat.add_sub_add_left, mul_comm (r ^ n) 2, ← Nat.mul_sub_one, pow_succ'] at h
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h
  -- Doubling the difference lets us use the even-exponent formula in both parity cases.
  have hn2 : 2 * n ≠ 0 := by omega
  have hlow : 2 * k ≤ padicValNat 2 (r ^ (2 * n) - 1) := by
    have hpos := Nat.one_lt_pow hn2 hr1
    apply (padicValNat_dvd_iff_le (by omega : r ^ (2 * n) - 1 ≠ 0)).mp
    exact hd.trans (Nat.pow_sub_one_dvd_pow_sub_one r (Nat.dvd_mul_left n 2))
  have hplus : padicValNat 2 (r + 1) < 3 := by
    by_contra! h
    have : 8 ∣ r + 1 := (padicValNat_dvd_iff_le (by omega : r + 1 ≠ 0)).mpr h
    omega
  have hminus : padicValNat 2 (r - 1) < 2 := by
    by_contra! h
    have : 4 ∣ r - 1 := (padicValNat_dvd_iff_le (by omega : r - 1 ≠ 0)).mpr h
    omega
  have hsmall : padicValNat 2 (2 * n) < k + 1 := by
    by_contra! h
    have hbig := Nat.le_of_dvd (by omega : 0 < 2 * n) ((padicValNat_dvd_iff_le hn2).mpr h)
    rw [pow_succ'] at hbig
    omega
  have hv := padicValNat.pow_two_sub_one hr1 (by omega) hn2 (even_two_mul n)
  omega

theorem eight_div (m r : ℕ) (hr : r % 48 = 43) (hm : 2 * m = r ^ 8 + 1)
    (hp : ∀ p : ℕ, p.Prime → p ∣ m → r < p ∧ p % 3 = 2) (hc : m.primeFactors.card = 4)
    (hf : r ^ 7 * (r - 1) + 2 = 2 * ∏ p ∈ m.primeFactors, (p - 1)) :
    2 ^ 17 ∣ r ^ 7 * (r - 1) + 2 := by
  rw [hf, show (2 : ℕ) ^ 17 = 2 * 16 ^ m.primeFactors.card by rw [hc]; decide,
    ← Finset.prod_const]
  apply Nat.mul_dvd_mul_left
  apply Finset.prod_dvd_prod_of_dvd
  intro p hpm
  obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hpm
  have hlarge := (hp p hprime hd).1
  have : Fact p.Prime := ⟨hprime⟩
  have heq : (r : ZMod p) ^ 8 + 1 = 0 := by
    rw [← Nat.cast_pow, ← Nat.cast_one, ← Nat.cast_add, ← hm]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_of_dvd_right hd 2)
  have hnot : (r : ZMod p) ^ 8 ≠ 1 := by
    intro h
    rw [h, ← Nat.cast_one, ← Nat.cast_add] at heq
    have := Nat.le_of_dvd (by decide : 0 < 1 + 1) ((ZMod.natCast_eq_zero_iff _ _).mp heq)
    omega
  have hfin : (r : ZMod p) ^ 16 = 1 := by
    rw [show 16 = 8 * 2 by decide, pow_mul, eq_neg_of_add_eq_zero_left heq]
    simp
  have hord : orderOf (r : ZMod p) = 16 :=
    orderOf_eq_prime_pow (p := 2) (n := 3) hnot hfin
  have hne : (r : ZMod p) ≠ 0 := by
    intro h
    exact hlarge.not_ge (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h))
  rw [← hord]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne)


/-- Factor the difference at the odd root. The divided difference is odd,
so no enumeration of the 131072 residue classes is needed. -/
theorem eight_residue (r : ℕ) (hr : r % 48 = 43) (hd : 2^17 ∣ r^7*(r-1)+2) :
    r % 393216 = 87403 := by
  let c : ℕ := 87403
  let s := r^6 + r^5*c + r^4*c^2 + r^3*c^3 + r^2*c^4 + r*c^5 + c^6
  let t := r^7 + 87402*s
  have ht : Odd t := ((Nat.odd_iff.mpr (by omega : r % 2 = 1)).pow).add_even
    ((show Even 87402 from Nat.even_iff.mpr rfl).mul_right s)
  have h : r * t + (c^7*87402+2) = c * t + (r^7*(r-1)+2) := by
    dsimp only [t, s, c]
    have hsub : r = r-1+1 := by omega
    linear_combination r^7 * hsub
  have he : r ≡ c [MOD 2^17] := by
    apply Nat.ModEq.cancel_right_of_coprime ((Nat.coprime_two_left.mpr ht).pow_left 17)
    have hc : c^7*87402+2 ≡ 0 [MOD 2^17] := by decide +kernel
    apply Nat.ModEq.add_right_cancel (hc.trans (Nat.modEq_zero_iff_dvd.mpr hd).symm)
    rw [h]
  change r % 131072 = 87403 at he
  omega


theorem main : H1 → H2 → OMA.R_oeis_a377142_R1_H1_R1.H2 := by
  rintro h1 h2 ⟨m,r,e,pr,hr,he,hev,h3,hm,hf,hd,hs,hp,hc⟩
  obtain ⟨hk,hkev⟩ := count_even m r e hr hm hs hp hc
  have h4 := four_dvd_exp m r e hr hev hm hp
  obtain ⟨hlim,hprod⟩ := support_bound m r e hr he hm hs hp hk hf
  have hme : (r^e+1)/2 = m := by rw [← hm]; omega
  by_cases hcase : m.primeFactors.card = 4
  · rw [hcase] at hlim
    have he8 : e = 8 := by norm_num at hlim; omega
    subst e
    have hres := eight_residue r hr (eight_div m r hr hm hp hcase hprod)
    have h := h1 r pr hres
    dsimp only at h
    rw [hme] at h
    exact h hs hcase hp hprod
  · let k := m.primeFactors.card
    have hk6 : 6 ≤ k := by dsimp only [k]; obtain ⟨j,hj⟩ := hkev; omega
    have hbig : 2^(2*k+1) ∣ r^(e-1)*(r-1)+2 := by
      rw [hprod, pow_succ']
      exact Nat.mul_dvd_mul_left 2 (high_div m r e hr hev hm hp)
    have hu : (∑ j ∈ Ico 1 (2^k), if 2^(2*k+1) ∣ r^(j-1)*(r-1)+2 then j else 0) = e := by
      rw [sum_eq_single_of_mem e (mem_Ico.mpr ⟨by omega, hlim⟩), if_pos hbig]
      intro j hj hne
      obtain ⟨hj1,hj2⟩ := mem_Ico.mp hj
      exact if_neg (fun h => hne (unique_exp r k j e hr hk hj1 (by omega) hj2 hlim h hbig))
    have h := h2 r k pr hr hk6 hkev
    dsimp only at h
    rw [hu, hme] at h
    exact h he h4 h3 hd hs rfl hp hprod

end OMA.R_oeis_a377142_R1_H1_R1_H2_R1

