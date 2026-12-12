import OMAReductions.R_oeis_a376337_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
Primitive-order layers in the odd-index companion. Every divisor d of u
requires two primes of order 8d. Their contributions to the totient give
u^τ(u) as a divisor. At six primes, the Euler comparison and a dyadic lift
then leave four arithmetic progressions.

Credit: @TheBeems for the parent and the coprimality argument adapted from
R1.H2.R1.H2.R1.H2.R1. The comparison below is from our #267400 and #267493.
The separate five-layer computation in #234374 motivated studying all orders.
-/

namespace OMA.R_oeis_a376337_R1_H2_R1_H2_R1_H1_R1_H2_R1
open OMA.S_oeis_a376337
open Finset
private theorem totient_relations {p a : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (ha : 4 ≤ a) (haEven : Even a) (hTerm : IsTerm (p^a)) :
    let m := (p^a+1)/2
    Odd m ∧ 2*m = p^a+1 ∧ 2*m.totient = (p-1)*p^(a-1)+2 ∧
      2*m+1 = 2*m.totient+p^(a-1) := by
  let m := (p^a+1)/2
  obtain ⟨j, hj⟩ := haEven
  have hpMod : p ≡ 3 [MOD 4] := hp4
  have hpSq : p^2 ≡ 1 [MOD 4] := (hpMod.pow 2).trans (by decide : 3^2 ≡ 1 [MOD 4])
  have hMod : p^a ≡ 1 [MOD 4] := by
    rw [show a = 2*j by omega, pow_mul]
    simpa only [one_pow] using hpSq.pow j
  have hRem : p^a % 4 = 1 := hMod
  have hm : 2*m = p^a+1 := by dsimp [m]; omega
  have hmOdd : Odd m := ⟨m/2, by dsimp [m]; omega⟩
  have hNat : (p^a).totient+2 = 2*(p^a+1).totient := by
    have hQ : (Nat.totient (p^a) : ℚ)+2 = 2*(Nat.totient (p^a+1) : ℚ) := by
      linear_combination 2 * hTerm.2
    exact_mod_cast hQ
  rw [← hm, Nat.totient_two_mul_of_odd hmOdd, Nat.totient_prime_pow hp (by omega : 0 < a)] at hNat
  have hPhi : 2*m.totient = (p-1)*p^(a-1)+2 := by
    simpa only [mul_comm (p^(a-1)) (p-1)] using hNat.symm
  have hPow : p^a = p*p^(a-1) := by
    calc
      _ = p^(a-1+1) := by rw [show a-1+1 = a by omega]
      _ = _ := by rw [pow_succ, mul_comm]
  have hSplit : (p-1)*p^(a-1)+p^(a-1) = p*p^(a-1) := by
    calc
      _ = (p-1+1)*p^(a-1) := by rw [Nat.add_mul, Nat.one_mul]
      _ = _ := by rw [Nat.sub_add_cancel hp.one_le]
  have hGap : 2*m+1 = 2*m.totient+p^(a-1) := by omega
  exact ⟨hmOdd, hm, hPhi, hGap⟩

private theorem coprime_odd_companion {p P m : ℕ} (hP : 0 < P) (hOdd : Odd m)
    (hPlus : p+1 ∣ P+1) (hm : 2*m = p*P+1) (hGap : 2*m+1 = 2*m.totient+P) :
    m.Coprime m.totient := by
  let g := m.gcd m.totient
  have hgM : g ∣ m := Nat.gcd_dvd_left _ _
  have hgPhi : g ∣ m.totient := Nat.gcd_dvd_right _ _
  have hgMinus : g ∣ P-1 := by
    have h := Nat.dvd_sub (dvd_mul_of_dvd_right hgM 2) (dvd_mul_of_dvd_right hgPhi 2)
    rwa [show 2*m-2*m.totient = P-1 by omega] at h
  have hgPp : g ∣ p+1 := by
    have hgBig : g ∣ p*P+1 := hm ▸ dvd_mul_of_dvd_right hgM 2
    have h := Nat.dvd_sub hgBig (dvd_mul_of_dvd_right hgMinus p)
    have he : p*(P-1)+p = p*P := calc
      _ = p*(P-1)+p*1 := by rw [Nat.mul_one]
      _ = _ := by rw [← Nat.mul_add, Nat.sub_add_cancel hP]
    rwa [show p*P+1-p*(P-1) = p+1 by omega] at h
  have hgTwo : g ∣ 2 := by
    have h := Nat.dvd_sub (hgPp.trans hPlus) hgMinus
    rwa [show P+1-(P-1) = 2 by omega] at h
  change g = 1
  rcases (Nat.dvd_prime Nat.prime_two).mp hgTwo with he | h2
  · exact he
  · exact (hOdd.not_two_dvd_nat (h2 ▸ hgM)).elim

private theorem odd_prime_exponent_dvd_totient {p a m l : ℕ} (hp : 2 ≤ p) (ha : 0 < a)
    (hm : 2*m = p^a+1) (hs : Squarefree m) (hl : l.Prime) (hl2 : l ≠ 2) (haD : l ∣ a) :
    l ∣ m.totient := by
  by_contra hNot
  obtain ⟨b,hb⟩ := haD
  have hbPos : 0 < b := Nat.pos_of_ne_zero (fun e => by simp [hb,e] at ha)
  have hExp : a=b*l := by rw [hb, mul_comm]
  have hEach (q : ℕ) (hq : q ∈ m.primeFactors) : q ∣ p^b+1 := by
    have hqP := Nat.prime_of_mem_primeFactors hq
    have : Fact q.Prime := ⟨hqP⟩
    let z : ZMod q := -(p : ZMod q)^b
    have hDiv : q ∣ p^a+1 := hm ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) 2
    have hz : (p : ZMod q)^a+1=0 := by
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using
        (ZMod.natCast_eq_zero_iff (p^a+1) q).mpr hDiv
    have hpPow : (p : ZMod q)^a = -1 := eq_neg_of_add_eq_zero_left hz
    have hzL : z^l=1 := calc
      _ = ((-1 : ZMod q)*(p : ZMod q)^b)^l := by simp [z]
      _ = (-1 : ZMod q)^l * (p : ZMod q)^(b*l) := by rw [mul_pow, ← pow_mul]
      _ = 1 := by rw [(hl.odd_of_ne_two hl2).neg_one_pow, ← hExp, hpPow]; ring
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, zero_pow hl.ne_zero] at hzL
      exact zero_ne_one hzL
    have hF := ZMod.pow_card_sub_one_eq_one hz0
    have hOrder : orderOf z = 1 := by
      rcases (Nat.dvd_prime hl).mp (orderOf_dvd_of_pow_eq_one hzL) with h | h
      · exact h
      · have hqPhi : q-1 ∣ m.totient := by
          simpa only [Nat.totient_prime hqP] using Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)
        have hDegree := orderOf_dvd_of_pow_eq_one hF
        rw [h] at hDegree
        exact (hNot (hDegree.trans hqPhi)).elim
    have hOne := orderOf_eq_one_iff.mp hOrder
    have hZero : (p : ZMod q)^b+1=0 := by dsimp [z] at hOne; linear_combination -hOne
    apply (ZMod.natCast_eq_zero_iff (p^b+1) q).mp
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using hZero
  have hSmaller : m ∣ p^b+1 := by
    have hSub : m.primeFactors ⊆ (p^b+1).primeFactors := by
      intro q hq
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, hEach q hq, by positivity⟩
    have h := (Nat.prod_primeFactors_dvd_iff (show p^b+1 ≠ 0 by positivity)).mpr hSub
    rwa [Nat.prod_primeFactors_of_squarefree hs] at h
  let T := p^b
  have hT : 2 ≤ T := calc
    _ ≤ p^1 := by simpa only [pow_one] using hp
    _ ≤ _ := Nat.pow_le_pow_right (by omega : 0 < p) hbPos
  have hTp : 0 < T := by omega
  have hT3 : T^3 ≤ T^l := Nat.pow_le_pow_right hTp (by have := hl.two_le; omega)
  have hSquare := Nat.mul_le_mul_right T hT
  have hCube := Nat.mul_le_mul_right (T^2) hT
  have hGrow : 4*T ≤ T^3 := by nlinarith only [hSquare, hCube]
  have hEq : p^a = T^l := by rw [hExp, pow_mul]
  have hM : m ≤ T+1 := Nat.le_of_dvd (by positivity) hSmaller
  rw [hEq] at hm
  omega

private theorem coprime_index {u m : ℕ} (ho : Odd m) (hc : m.Coprime m.totient)
    (hDiv : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ u → q ∣ m.totient) : u.Coprime m := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra h
  obtain ⟨q,hq,hqG⟩ := Nat.exists_prime_and_dvd h
  have hqM := hqG.trans (Nat.gcd_dvd_right u m)
  have hqU := hqG.trans (Nat.gcd_dvd_left u m)
  have hq2 : q ≠ 2 := fun e => ho.not_two_dvd_nat (e ▸ hqM)
  have hOne := Nat.dvd_gcd hqM (hDiv q hq hq2 hqU)
  rw [Nat.coprime_iff_gcd_eq_one.mp hc] at hOne
  exact hq.not_dvd_one hOne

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
theorem greedy_prefix (r : ℕ) (hr : r % 8 = 3 ∧ 11 ≤ r) (s : Finset ℕ)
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

theorem exponent_ceiling (m r e N : ℕ) (hr : 11 ≤ r) (hN : 2 ≤ N)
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
theorem support_bound (m r e : ℕ) (hr : r % 8 = 3 ∧ 11 ≤ r) (he : 8 ≤ e)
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

open Finset Polynomial

/-- Remove the unique factor of two at index one. Every remaining
cyclotomic value is nontrivial and congruent to one modulo three. -/
private theorem odd_piece47 (p d : ℕ) (hp : 11 ≤ p) (hp6 : p % 6 = 1)
    (hd : 0 < d) (ho : Odd d) :
    ∃ x : ℕ, 1 < x ∧ x % 3 = 1 ∧ Odd x ∧ x ∣ ((cyclotomic (8*d) ℤ).eval (p : ℤ)).toNat := by
  by_cases hd1 : d = 1
  · subst d
    have h8 : cyclotomic (8*1) ℤ = X^4+1 := by
      rw [show 8*1 = 2^(2+1) by rfl, cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
      simp [sum_range_succ, add_comm]
    rw [h8, eval_add, eval_pow, eval_X, eval_one, ← Nat.cast_pow, ← Nat.cast_one (R := ℤ),
      ← Nat.cast_add, Int.toNat_natCast]
    have hmod : p^4 % 12 = 1 := by
      rw [Nat.pow_mod]
      rcases (show p%12=1 ∨ p%12=7 by omega) with h | h <;> rw [h]
    have hbig := Nat.le_self_pow (by decide : 4 ≠ 0) p
    exact ⟨(p^4+1)/2, by omega, by omega, Nat.odd_iff.mpr (by omega), 2, by omega⟩
  have hnpp : ∀ {q : ℕ}, q.Prime → ∀ k : ℕ, q ^ k ≠ 8*d := by
    intro q hq k hk
    have ht : 2 ∣ q^k := hk.symm ▸ (show 2 ∣ 8*d by omega)
    have hq2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (Nat.prime_two.dvd_of_dvd_pow ht)
    subst q
    exact hd1 (((Nat.coprime_two_right.mpr ho).pow_right k).eq_one_of_dvd
      (by rw [hk]; exact dvd_mul_left _ _))
  let A := (cyclotomic (8*d) ℤ).eval (p : ℤ)
  have hA : 0 < A := cyclotomic_pos (by omega : 2 < 8*d) _
  have hlarge : 1 < A := by
    have hpr : 2 < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
    have hv := eval_intCast_map (Int.castRingHom ℝ) (cyclotomic (8*d) ℤ) (p : ℤ)
    rw [map_cyclotomic, Int.cast_natCast, Int.cast_id, eq_intCast] at hv
    have h : (1:ℝ) < (A : ℝ) := by
      rw [show (A : ℝ) = _ from hv.symm]
      exact lt_of_lt_of_le (one_lt_pow₀ (by linarith : (1:ℝ) < p - 1)
        (Nat.totient_pos.mpr (by omega : 0 < 8*d)).ne')
        (sub_one_pow_totient_le_cyclotomic_eval (by linarith : (1:ℝ) < p) _)
    exact_mod_cast h
  have hval : A.toNat % 6 = 1 := by
    have hv := eval_intCast_map (Int.castRingHom (ZMod 6)) (cyclotomic (8*d) ℤ) (p : ℤ)
    have he : (p : ZMod 6) = 1 := by
      simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff p 1 6).mpr hp6
    rw [map_cyclotomic, Int.cast_natCast, Int.cast_id, eq_intCast, he,
      eval_one_cyclotomic_not_prime_pow hnpp] at hv
    apply (ZMod.natCast_eq_natCast_iff A.toNat 1 6).mp
    rw [Nat.cast_one, ← Int.cast_natCast, Int.toNat_of_nonneg hA.le]
    exact hv.symm
  exact ⟨A.toNat, by omega, by omega, Nat.odd_iff.mpr (by omega), dvd_refl _⟩

private theorem two_primes47 (x m : ℕ) (hx : 1 < x) (h3 : x % 3 = 1) (hd : x ∣ m)
    (hs : Squarefree m) (hr : ∀ q ∈ m.primeFactors, q % 24 = 17) :
    ∃ q r : ℕ, q ∈ m.primeFactors ∧ r ∈ m.primeFactors ∧ q ≠ r ∧ q ∣ x ∧ r ∣ x := by
  have hsub : x.primeFactors ⊆ m.primeFactors := Nat.primeFactors_mono hd hs.ne_zero
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hx.ne'
  have hqm := Nat.mem_primeFactors.mpr ⟨hq,hqd,show x ≠ 0 by omega⟩
  by_cases he : ∃ r ∈ x.primeFactors, q ≠ r
  · obtain ⟨r, hr', hne⟩ := he
    exact ⟨q,r,hsub hqm,hsub hr',hne,hqd,Nat.dvd_of_mem_primeFactors hr'⟩
  have hi : x.primeFactors = {q} := by
    ext r
    exact ⟨fun h => mem_singleton.mpr (not_ne_iff.mp (fun e => he ⟨r,h,e⟩)).symm,
      fun h => (mem_singleton.mp h).symm ▸ hqm⟩
  have h := Nat.prod_primeFactors_of_squarefree (hs.squarefree_of_dvd hd)
  rw [hi, prod_singleton] at h
  have := hr q (hsub hqm)
  omega


open Finset

-- Reduction modulo q preserves the cyclotomic index since q divides neither 8 nor d.
private theorem layer_order47 (p d q : ℕ) (_hd : 0 < d) (hq : q.Prime) (hodd : q ≠ 2)
    (hc : ¬ q ∣ d) (h : q ∣ ((Polynomial.cyclotomic (8*d) ℤ).eval (p : ℤ)).toNat)
    (hp : 11 ≤ p) : orderOf (p : ZMod q) = 8*d := by
  let : Fact q.Prime := ⟨hq⟩
  have hnd : ¬ q ∣ 8*d := by
    intro hq8d
    have hq8 : q ∣ 2 ^ 3 := (hq.dvd_mul.mp hq8d).resolve_right hc
    exact hodd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hq8))
  let : NeZero ((8*d : ℕ) : ZMod q) := NeZero.of_not_dvd (ZMod q) hnd
  have hpos := Polynomial.cyclotomic_pos' (8*d) (show 1 < (p : ℤ) by omega)
  have hdiv := Int.natCast_dvd_natCast.mpr h
  rw [Int.toNat_of_nonneg hpos.le] at hdiv
  have hroot : (Polynomial.cyclotomic (8*d) (ZMod q)).IsRoot (p : ZMod q) := by
    rw [Polynomial.IsRoot.def, ← Polynomial.map_cyclotomic (8*d) (Int.castRingHom (ZMod q)),
      Polynomial.eval_natCast_map]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdiv
  exact (Polynomial.isRoot_cyclotomic_iff.mp hroot).eq_orderOf.symm

-- The proper divisor 4*d supplies a common factor that is nonzero at p.
private theorem layer_dvd47 (p d : ℕ) (hd : 0 < d) (hp : 11 ≤ p) :
    ((Polynomial.cyclotomic (8*d) ℤ).eval (p : ℤ)).toNat ∣ p^(4*d)+1 := by
  have hmem : 4*d ∈ (8*d).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨⟨2, by omega⟩, by omega⟩
  have hdiv := Polynomial.eval_dvd (x := (p : ℤ))
    (Polynomial.X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one] at hdiv
  have hfac : (p : ℤ)^(8*d) - 1 = ((p : ℤ)^(4*d) - 1) * ((p : ℤ)^(4*d) + 1) := by
    rw [show 8*d = 4*d*2 by omega, pow_mul]
    ring
  rw [hfac] at hdiv
  have hpow : 1 < (p : ℤ)^(4*d) := one_lt_pow₀ (by omega) (by omega)
  apply Int.natCast_dvd_natCast.mp
  rw [Int.toNat_of_nonneg (Polynomial.cyclotomic_pos (show 2 < 8*d by omega) (p : ℤ)).le,
    Nat.cast_add, Nat.cast_pow, Nat.cast_one]
  exact (mul_dvd_mul_iff_left (sub_ne_zero.mpr hpow.ne')).mp hdiv


open Finset

private theorem aggregate47 (p u m : ℕ) (hu : 0 < u) (hs : Squarefree m)
    (layers : ∀ d ∈ u.divisors, ∃ q r : ℕ, q ∈ m.primeFactors ∧ r ∈ m.primeFactors ∧
      q ≠ r ∧ orderOf (p : ZMod q) = 8 * d ∧ orderOf (p : ZMod r) = 8 * d) :
    2 * u.divisors.card ≤ m.primeFactors.card ∧ u ^ u.divisors.card ∣ m.totient := by
  choose! q r hq hr hne hoq hor using layers
  -- The order recovers the divisor, and the two choices within a layer are distinct.
  let s := (univ : Finset Bool) ×ˢ u.divisors
  let f : Bool × ℕ → ℕ := fun x => if x.1 then q x.2 else r x.2
  have hf : ∀ x ∈ s, f x ∈ m.primeFactors ∧ orderOf (p : ZMod (f x)) = 8 * x.2 := by
    rintro ⟨b, d⟩ hx
    have hd : d ∈ u.divisors := (mem_product.mp hx).2
    cases b
    · exact ⟨hr d hd, hor d hd⟩
    · exact ⟨hq d hd, hoq d hd⟩
  have hinj : Set.InjOn f ↑s := by
    rintro ⟨b, d⟩ hx ⟨c, e⟩ hy h
    have heq : 8 * d = 8 * e :=
      (hf _ hx).2.symm.trans ((congrArg (fun a : ℕ => orderOf (p : ZMod a)) h).trans (hf _ hy).2)
    have hde : d = e := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) heq
    subst e
    have hqr := hne d (mem_product.mp hx).2
    cases b <;> cases c <;> first | rfl | exact (hqr h).elim | exact (hqr h.symm).elim
  have hsub : s.image f ⊆ m.primeFactors := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    exact (hf x hx).1
  constructor
  · have hc := card_le_card hsub
    rw [card_image_of_injOn hinj] at hc
    simpa [s] using hc
  -- Pair the second copy of each divisor with its complementary divisor.
  have hprod : (∏ x ∈ s, x.2) = u ^ u.divisors.card := by
    calc
      _ = (∏ d ∈ u.divisors, d) * (∏ d ∈ u.divisors, d) := by
        unfold s
        rw [prod_product, Fintype.prod_bool]
      _ = (∏ d ∈ u.divisors, d) * (∏ d ∈ u.divisors, u / d) :=
        congrArg ((∏ d ∈ u.divisors, d) * ·) (Nat.prod_div_divisors u id).symm
      _ = ∏ _ ∈ u.divisors, u := by
        rw [← prod_mul_distrib]
        exact prod_congr rfl fun _ hd => Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
      _ = _ := prod_const _
  -- Each chosen prime contributes a multiple of its divisor to Euler's product.
  rw [← hprod, Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
    Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero), one_mul]
  refine dvd_trans ?_ (prod_dvd_prod_of_subset _ _ (fun a => a - 1) hsub)
  rw [prod_image hinj]
  refine prod_dvd_prod_of_dvd _ _ fun x hx => ?_
  obtain ⟨hprime, horder⟩ := hf x hx
  let : Fact (f x).Prime := ⟨Nat.prime_of_mem_primeFactors hprime⟩
  have hpos := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (mem_product.mp hx).2) hu
  have hn : (p : ZMod (f x)) ≠ 0 := by
    intro hz
    rw [hz, orderOf_zero] at horder
    exact (Nat.mul_pos (by decide : 0 < 8) hpos).ne horder
  have hdvd := ZMod.orderOf_dvd_card_sub_one hn
  rw [horder] at hdvd
  exact dvd_trans (dvd_mul_left _ _) hdvd


/-- The odd root of (p−1)p^n+2 lifts uniquely. The even coefficient of
p^n gains one bit, so we may replace that power before cancelling. -/
private theorem lift47 (p c n k : ℕ) (ho : Odd p) (hc : Odd c)
    (hp : 2^k ∣ (p-1)*p^n+2) (hr : 2^k ∣ (c-1)*c^n+2) : p ≡ c [MOD 2^k] := by
  induction k with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ k ih =>
    have hh := pow_dvd_pow 2 (Nat.le_succ k)
    have h0 := ih (hh.trans hp) (hh.trans hr)
    have h1 : (p-1)*p^n ≡ (c-1)*c^n [MOD 2^(k+1)] :=
      Nat.ModEq.add_right_cancel (Nat.ModEq.refl 2)
        ((Nat.modEq_zero_iff_dvd.mpr hp).trans (Nat.modEq_zero_iff_dvd.mpr hr).symm)
    have h2 : (c-1)*p^n ≡ (c-1)*c^n [MOD 2^(k+1)] := by
      obtain ⟨l,hl⟩ := hc
      rw [show c-1 = l*2 by omega, pow_succ', mul_assoc, mul_assoc]
      exact ((h0.pow n).mul_left' 2).mul_left l
    have h3 := Nat.ModEq.cancel_right_of_coprime
      ((Nat.coprime_two_left.mpr (show Odd (p^n) from ho.pow)).pow_left (k+1))
      (h1.trans h2.symm)
    have := Nat.odd_iff.mp ho
    have := Nat.odd_iff.mp hc
    simpa only [Nat.sub_add_cancel (show 1 ≤ p by omega), Nat.sub_add_cancel (show 1 ≤ c by omega)]
      using h3.add (Nat.ModEq.refl 1)

private theorem crt47 (p u c : ℕ) (ho : Odd p) (h3 : p%3=1)
    (h2 : 2^19 ∣ (p-1)*p^(4*u-1)+2) (hu : u^2 ∣ (p-1)*p^(4*u-1)+2)
    (hc : c%2=1 ∧ c%3=1 ∧ c < 3*2^19*u^2 ∧ (3*2^19).Coprime (u^2) ∧
      2^19 ∣ (c-1)*c^(4*u-1)+2)
    (ht : ∀ v : Fin (u^2), (v.val*v.val^(4*u-1)+2) % (u^2) = v.val^(4*u-1) % (u^2) →
      v.val = c % (u^2)) : p % (3*2^19*u^2) = c := by
  obtain ⟨hc2,hc3,hcl,hcp,hcr⟩ := hc
  have hp : p ≡ c [MOD 3] := h3.trans hc3.symm
  have hh := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 3 (2^19))).mp
    ⟨hp,lift47 p c _ _ ho (Nat.odd_iff.mpr hc2) h2 hcr⟩
  have hpc : p ≡ c [MOD u^2] := by
    have hpos : 0 < u^2 := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hcl; omega)
    have h := (Nat.modEq_zero_iff_dvd.mpr hu).add (Nat.ModEq.refl (p^(4*u-1)))
    rw [zero_add, add_right_comm, ← Nat.succ_mul, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (by omega : 1 ≤ p)] at h
    have he := Nat.mod_modEq p (u^2)
    exact ht ⟨p % (u^2), Nat.mod_lt _ hpos⟩
      ((((he.mul (he.pow _)).add (Nat.ModEq.refl 2)).trans h).trans (he.pow _).symm)
  exact (show p % (3*2^19*u^2) = c % (3*2^19*u^2) from
    (Nat.modEq_and_modEq_iff_modEq_mul hcp).mp ⟨hh,hpc⟩).trans (Nat.mod_eq_of_lt hcl)

set_option maxHeartbeats 800000 in
private theorem six47 (p u : ℕ) (ho : Odd p) (h3 : p%3=1) (hu : Odd u)
    (hs : 3 ≤ u) (hw : 4*u < 2^6) (hn : ¬3 ∣ u)
    (h2 : 2^19 ∣ (p-1)*p^(4*u-1)+2) (hd : u^2 ∣ (p-1)*p^(4*u-1)+2) :
    (u=5 ∧ p%39321600=6889867) ∨ (u=7 ∧ p%77070336=71105611) ∨
    (u=11 ∧ p%190316544=17797579) ∨ (u=13 ∧ p%265814016=131091595) := by
  have := Nat.odd_iff.mp hu
  rcases (show u=5 ∨ u=7 ∨ u=11 ∨ u=13 by omega) with rfl|rfl|rfl|rfl
  · exact .inl ⟨rfl, crt47 p 5 6889867 ho h3 h2 hd (by decide +kernel) (by decide +kernel)⟩
  · exact .inr (.inl ⟨rfl, crt47 p 7 71105611 ho h3 h2 hd (by decide +kernel) (by decide +kernel)⟩)
  · exact .inr (.inr (.inl ⟨rfl, crt47 p 11 17797579 ho h3 h2 hd (by decide +kernel) (by decide +kernel)⟩))
  · exact .inr (.inr (.inr ⟨rfl, crt47 p 13 131091595 ho h3 h2 hd (by decide +kernel) (by decide +kernel)⟩))

private theorem all_layers47 (p u m : ℕ) (hp : 11 ≤ p) (hp6 : p % 6 = 1)
    (hu : Odd u) (hm : 2*m = p^(4*u)+1) (hs : Squarefree m) (hc : u.Coprime m)
    (hr : ∀ q ∈ m.primeFactors, p < q ∧ q % 24 = 17) :
    ∀ d ∈ u.divisors, ∃ q r : ℕ, q ∈ m.primeFactors ∧ r ∈ m.primeFactors ∧
      q ≠ r ∧ orderOf (p : ZMod q) = 8*d ∧ orderOf (p : ZMod r) = 8*d := by
  intro d hd
  have hd0 := Nat.pos_of_mem_divisors hd
  have hdu := Nat.dvd_of_mem_divisors hd
  obtain ⟨x,hx,hx3,hxo,hxd⟩ := odd_piece47 p d hp hp6 hd0 (hu.of_dvd_nat hdu)
  have hpow : p^(4*d)+1 ∣ p^(4*u)+1 := by
    obtain ⟨v,hv⟩ := hdu
    have hvo : Odd v := hu.of_dvd_nat (by rw [hv]; exact dvd_mul_left _ _)
    rw [hv, ← mul_assoc, pow_mul p (4*d)]
    simpa only [one_pow] using hvo.nat_add_dvd_pow_add_pow (p^(4*d)) 1
  have hxm := (Nat.coprime_two_right.mpr hxo).dvd_of_dvd_mul_left
    (show x ∣ 2*m from hm.symm ▸ hxd.trans ((layer_dvd47 p d hd0 hp).trans hpow))
  obtain ⟨q,r,hq,hr',hne,hqx,hrx⟩ := two_primes47 x m hx hx3 hxm hs (fun t ht => (hr t ht).2)
  have hh (l : ℕ) (hl : l ∈ m.primeFactors) (hlx : l ∣ x) : orderOf (p : ZMod l) = 8*d := by
    have hlp := Nat.prime_of_mem_primeFactors hl
    have hn : ¬ l ∣ d := by
      have hco := (hc.symm.of_dvd_left (Nat.dvd_of_mem_primeFactors hl)).of_dvd_right hdu
      exact hlp.coprime_iff_not_dvd.mp hco
    exact layer_order47 p d l hd0 hlp (by have := (hr l hl).1; omega) hn (hlx.trans hxd) hp
  exact ⟨q,r,hq,hr',hne,hh q hq hqx,hh r hr' hrx⟩

/-- Six prime factors leave just four progressions. -/
def H1 : Prop := ∀ p u : ℕ, p.Prime → 11 ≤ p →
    ((u=5 ∧ p%39321600=6889867) ∨ (u=7 ∧ p%77070336=71105611) ∨
     (u=11 ∧ p%190316544=17797579) ∨ (u=13 ∧ p%265814016=131091595)) →
    let m := (p^(4*u)+1)/2
    Squarefree m → m.primeFactors.card = 6 →
    (∀ q ∈ m.primeFactors, p < q ∧ q%24=17) → ¬ IsTerm (p^(4*u))

/-- For larger supports use both the size and the divisibility of every layer. -/
def H2 : Prop := ∀ p u : ℕ, p.Prime → p%8=3 → 11 ≤ p → Odd u → 3 ≤ u → p%3=1 → ¬ 3 ∣ u →
    let m := (p^(4*u)+1)/2
    let k := m.primeFactors.card
    Squarefree m → 8 ≤ k → k < 4*u → Even k → 4*u < 2^k → 2*u.divisors.card ≤ k →
    (∀ q ∈ m.primeFactors, p < q ∧ q%24=17) →
    2*8^k ∣ (p-1)*p^(4*u-1)+2 → u^u.divisors.card ∣ (p-1)*p^(4*u-1)+2 →
    (∀ d ∈ u.divisors, ∃ q r : ℕ, q ∈ m.primeFactors ∧ r ∈ m.primeFactors ∧
      q ≠ r ∧ orderOf (p : ZMod q) = 8*d ∧ orderOf (p : ZMod r) = 8*d) →
    ¬ IsTerm (p^(4*u))

theorem main : H1 → H2 → OMA.R_oeis_a376337_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 p u pp h8 hp hu hu3 hp3
  dsimp only
  intro hs hk hk' hke hr hbin ht
  let m := (p^(4*u)+1)/2
  have hp4 : p%4=3 := by omega
  have ha : 0 < 4*u := by omega
  obtain ⟨ho,hm,hPhi,hGap⟩ := totient_relations pp hp4 (by omega : 4 ≤ 4*u)
    (show Even (4*u) from ⟨2*u, by omega⟩) ht
  change 2*m = p^(4*u)+1 at hm
  change 2*m.totient = _ at hPhi
  have hPrev : Odd (4*u-1) := ⟨2*u-1, by omega⟩
  have hPlus : p+1 ∣ p^(4*u-1)+1 := by
    simpa only [one_pow] using hPrev.nat_add_dvd_pow_add_pow p 1
  have hPow : p^(4*u) = p*p^(4*u-1) := by
    conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ, mul_comm]
  have hProd : 2*m = p*p^(4*u-1)+1 := hm.trans (congrArg (·+1) hPow)
  have hC := coprime_odd_companion (show 0 < p^(4*u-1) by positivity) ho hPlus hProd hGap
  have hc : u.Coprime m := coprime_index ho hC fun l hl hl2 hlu =>
    odd_prime_exponent_dvd_totient pp.two_le ha hm hs hl hl2 (dvd_mul_of_dvd_right hlu 4)
  have hlayers := all_layers47 p u m hp (by omega) hu hm hs hc hr
  obtain ⟨hcount,hdiv⟩ := aggregate47 p u m (by omega) hs hlayers
  have hodd : u^u.divisors.card ∣ (p-1)*p^(4*u-1)+2 := hPhi ▸ dvd_mul_of_dvd_right hdiv 2
  have htwo : 2 ≤ u.divisors.card := by
    have hsub : ({1,u} : Finset ℕ) ⊆ u.divisors := by
      intro d hd
      refine Nat.mem_divisors.mpr ⟨?_, by omega⟩
      rcases mem_insert.mp hd with rfl | h
      · exact one_dvd _
      · rw [mem_singleton.mp h]
    simpa [show 1 ≠ u by omega] using card_le_card hsub
  have hu2 := (pow_dvd_pow u htwo).trans hodd
  have hn : ¬3 ∣ u := by
    intro h
    have ht3 := h.trans ((dvd_pow_self u (by decide : 2 ≠ 0)).trans hu2)
    have ha3 : 3 ∣ p-1 := by omega
    have := (Nat.dvd_add_right (dvd_mul_of_dvd_left ha3 (p^(4*u-1)))).mp ht3
    omega
  have hf : p^(4*u-1)*(p-1)+2 = 2*(2*m).totient := by
    rw [Nat.totient_two_mul_of_odd ho, mul_comm (p^(4*u-1)), hPhi]
  have hp' : ∀ q : ℕ, q.Prime → q ∣ m → p < q ∧ q%3=2 := by
    intro q hprime hd
    obtain ⟨hgt,hrem⟩ := hr q (Nat.mem_primeFactors.mpr ⟨hprime,hd,hs.ne_zero⟩)
    exact ⟨hgt, by omega⟩
  change 6 ≤ m.primeFactors.card at hk
  change Even m.primeFactors.card at hke
  have hlim := (support_bound m p (4*u) ⟨h8,hp⟩ (by omega) hm hs hp' (by omega) hf).1
  by_cases he : m.primeFactors.card = 6
  · change 2*8^m.primeFactors.card ∣ _ at hbin
    rw [he] at hlim hbin
    have hres := six47 p u (pp.odd_of_ne_two (by omega)) hp3 hu hu3 hlim hn hbin hu2
    exact h1 p u pp hp hres hs he hr ht
  obtain ⟨v,hv⟩ := hke
  have hk8 : 8 ≤ m.primeFactors.card := by omega
  exact h2 p u pp h8 hp hu hu3 hp3 hn hs hk8 hk' ⟨v,hv⟩ hlim hcount hr hbin hodd hlayers ht

end OMA.R_oeis_a376337_R1_H2_R1_H2_R1_H1_R1_H2_R1

