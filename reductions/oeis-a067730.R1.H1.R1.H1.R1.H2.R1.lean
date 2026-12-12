import OMAReductions.R_oeis_a067730_R1_H1_R1_H1_R1

/-!
# A067730, the negative Pell orbit

Credit to @loopstudioapp for the parent (#65499). See @hafidh561 #164166
for a bounded range and @bdolan02 #231124 for another square class.
@yy5652-hash discussed the mod-eight obstruction on the desk (#1039560).
The Euler comparison and size estimates adapt our positive Pell branch
(#272624) and our trial sieve in #268401.

Put n = 2y² = s²+1. The Pell orbit gives 42 local exclusions, some
conditional on 5 ∤ y or on the exact contribution of 3 to n+1. When
9 ∤ n+1, the Euler product for that neighbor can be multiplied by 8/9.
Compare the resulting two products with the divisors of 4, 100 or 676
scaled up to the central argument. Finally, the two allowed residue
classes for each support give a factorial bound for the index.
The three unbounded index tests below remain open.
-/

namespace OMA.R_oeis_a067730_R1_H1_R1_H1_R1_H2_R1

open Finset ArithmeticFunction

private lemma pell_form {s y : ℕ} (h : s^2+1=2*y^2) :
    ∃ m : ℕ, (s,y) = Nat.rec (motive := fun _ => ℕ × ℕ) (1,1)
      (fun _ a => (3*a.1+4*a.2,2*a.1+3*a.2)) m ∧ y ≤ 6^m := by
  have upper (a b : ℕ) (hab : a^2+1 = 2*b^2) : 2*a ≤ 3*b := by
    by_contra! hlt
    nlinarith [Nat.pow_le_pow_left hlt.le 2]
  induction y using Nat.strong_induction_on generalizing s with
  | h y ih =>
    by_cases hy0 : y = 0
    · subst y
      nlinarith
    by_cases hy1 : y = 1
    · subst y
      have : s = 1 := by nlinarith
      subst s
      exact ⟨0, rfl, by decide⟩
    by_cases hy2 : y = 2
    · subst y
      by_cases hs : s ≤ 2 <;> nlinarith
    have hy : 3 ≤ y := by omega
    have hs := upper s y h
    have low : 4*y ≤ 3*s := by
      by_contra! hlt
      nlinarith [Nat.pow_le_pow_left hlt.le 2, Nat.pow_le_pow_left hy 2]
    have ys : y < s := by
      by_contra! hle
      nlinarith [Nat.pow_le_pow_left hle 2, Nat.pow_le_pow_left hy 2]
    let u := 3*s - 4*y
    let v := 3*y - 2*s
    have eqs : s = 3*u + 4*v := by omega
    have eqy : y = 2*u + 3*v := by omega
    have hlt : v < y := by omega
    have hp : u^2+1 = 2*v^2 := by
      rw [eqs, eqy] at h
      nlinarith only [h]
    obtain ⟨m, he, hm⟩ := ih v hlt (s := u) hp
    refine ⟨m+1, ?_, ?_⟩
    · refine Eq.trans ?_ (congrArg (fun a : ℕ × ℕ => (3*a.1+4*a.2,2*a.1+3*a.2)) he)
      exact Prod.ext eqs eqy
    · have huv := upper u v hp
      rw [pow_succ]
      omega

private lemma pell_y_odd {s y : ℕ} (h : s^2+1=2*y^2) : Odd y := by
  obtain ⟨m, he, -⟩ := pell_form h
  rw [show y = _ from congrArg Prod.snd he]
  clear he
  induction m with
  | zero => exact ⟨0, rfl⟩
  | succ m ih => exact (even_two.mul_right _).add_odd ((show Odd (3 : ℕ) from ⟨1, rfl⟩).mul ih)

private lemma residue71 {s y : ℕ} (h : s^2+1=2*y^2) :
    (∀ p ∈ (s^2).primeFactors, p%8=1 ∨ p%8=7) ∧
    (∀ p ∈ (2*y^2+1).primeFactors, p%8=1 ∨ p%8=3) := by
  constructor
  · intro p hp
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    let : Fact p.Prime := ⟨hp⟩
    have hn : p ≠ 2 := by rintro rfl; omega
    apply (ZMod.exists_sq_eq_two_iff hn).mp
    have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    have ht := congrArg (Nat.cast : ℕ → ZMod p) h
    push_cast at hz ht
    refine ⟨2 * (y : ZMod p), ?_⟩
    linear_combination 2 * ht - 2 * hz
  · intro p hp
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    let : Fact p.Prime := ⟨hp⟩
    have hn : p ≠ 2 := by rintro rfl; omega
    apply (ZMod.exists_sq_eq_neg_two_iff hn).mp
    have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    push_cast at hz
    refine ⟨2 * (y : ZMod p), ?_⟩
    linear_combination -2 * hz

-- Adapted from the prime-power comparison in our A65 Abundant.lean, necessary_product.
private lemma euler70 {m : ℕ} (hm : 0 < m) :
    sigma 1 m * (∏ p ∈ m.primeFactors, (p-1)) ≤ m * (∏ p ∈ m.primeFactors, p) := by
  have hprod : (∏ p ∈ m.primeFactors, p^m.factorization p) = m :=
    Nat.prod_factorization_pow_eq_self hm.ne'
  have hsprod : (∏ p ∈ m.primeFactors, sigma 1 (p^m.factorization p)) = sigma 1 m :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hm.ne').symm
  have h : (∏ p ∈ m.primeFactors, sigma 1 (p^m.factorization p) * (p-1)) ≤
      ∏ p ∈ m.primeFactors, p^m.factorization p * p := by
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    rw [sigma_one_apply_prime_pow hpr, ← pow_succ]
    have hg := geom_sum_mul_add (p-1) (m.factorization p+1)
    rw [Nat.sub_add_cancel hpr.one_le] at hg
    omega
  rwa [prod_mul_distrib, prod_mul_distrib, hsprod, hprod] at h


private lemma exact_three71 {n : ℕ} (hn : 0 < n) (h3 : 3 ∣ n) (h9 : ¬9 ∣ n) :
    9 * sigma 1 n * (∏ p ∈ n.primeFactors, (p-1)) ≤
      8 * n * (∏ p ∈ n.primeFactors, p) := by
  obtain ⟨m, rfl⟩ := h3
  have hm := Nat.pos_of_mul_pos_left hn
  have h3m : ¬3 ∣ m := fun h => h9 (Nat.mul_dvd_mul_left 3 h)
  have hcop := Nat.prime_three.coprime_iff_not_dvd.mpr h3m
  have hnot : 3 ∉ m.primeFactors := fun h => h3m (Nat.mem_primeFactors.mp h).2.1
  have hs : sigma 1 (3^1) = 4 := by
    rw [sigma_one_apply_prime_pow Nat.prime_three]
    decide
  rw [pow_one] at hs
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hs,
      Nat.primeFactors_mul (by decide) hm.ne', Nat.prime_three.primeFactors, singleton_union,
      prod_insert hnot, prod_insert hnot, show (3:ℕ)-1 = 2 by decide]
  convert Nat.mul_le_mul_left 72 (euler70 hm) using 1 <;> ring

-- Use the divisor scaling argument from our A70 Abund.lean, center70.
private lemma center71 {y : ℕ} (hy : 0 < y) :
    7*(2*y^2) ≤ 2*sigma 1 (4*y^2) ∧
    (5 ∣ y → 217*(2*y^2) ≤ 50*sigma 1 (4*y^2)) ∧
    (13 ∣ y → 1281*(2*y^2) ≤ 338*sigma 1 (4*y^2)) := by
  have scale (a b : ℕ) (ha : a ∣ y) (hb : sigma 1 (4*a^2) = b) :
      b*(2*y^2) ≤ (2*a^2)*sigma 1 (4*y^2) := by
    obtain ⟨k, hk⟩ := ha
    have hkpos : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hy : 0 < a*k)
    have h : k^2 * sigma 1 (4*a^2) ≤ sigma 1 (4*y^2) := by
      rw [sigma_one_apply, sigma_one_apply, mul_sum]
      calc
        _ = ∑ d ∈ (4*a^2).divisors.image (k^2 * ·), d := by
          symm
          exact sum_image (fun _ _ _ _ h => Nat.mul_left_cancel (pow_pos hkpos 2) h)
        _ ≤ _ := by
          apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
          intro d hd
          obtain ⟨c, hc, rfl⟩ := mem_image.mp hd
          refine Nat.mem_divisors.mpr ⟨?_, by positivity⟩
          rw [show 4*y^2 = k^2*(4*a^2) by rw [hk]; ring]
          exact Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp hc).1
    rw [hb] at h
    calc
      b*(2*y^2) = (2*a^2)*(k^2*b) := by rw [hk]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ h
  refine ⟨scale 1 7 (one_dvd _) ?_, fun h₅ => scale 5 217 h₅ ?_,
    fun h₁₃ => scale 13 1281 h₁₃ ?_⟩
  · rw [show 4*1^2 = 2^2 by decide, sigma_one_apply_prime_pow Nat.prime_two]
    decide
  · rw [show 4*5^2 = 2^2*5^2 by decide, isMultiplicative_sigma.map_mul_of_coprime (by decide),
        sigma_one_apply_prime_pow Nat.prime_two, sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
    decide
  · rw [show 4*13^2 = 2^2*13^2 by decide, isMultiplicative_sigma.map_mul_of_coprime (by decide),
        sigma_one_apply_prime_pow Nat.prime_two, sigma_one_apply_prime_pow (by decide : Nat.Prime 13)]
    decide

/-- Test the Pell orbit using a period modulo a multiple of the trial modulus.
The predicate may look at both coordinates. -/
private lemma period71 (d n : ℕ) (hn : 0 < n) (test : ℕ → ℕ → Bool)
    (cert : let f := Nat.rec (motive := fun _ => ℕ × ℕ) (1,1)
              (fun _ a => (3*a.1+4*a.2,2*a.1+3*a.2))
            (f n).1 % d = 1 % d ∧ (f n).2 % d = 1 % d ∧
              ∀ i : Fin n, test ((f i).1 % d) ((f i).2 % d) = true)
    {s y : ℕ} (h : s^2+1 = 2*y^2) : test (s%d) (y%d) = true := by
  let f := Nat.rec (motive := fun _ => ℕ × ℕ) (1,1)
    (fun _ a => (3*a.1+4*a.2,2*a.1+3*a.2))
  obtain ⟨m, hm, -⟩ := pell_form h
  have hstep (k : ℕ) : (f (n+k)).1 ≡ (f k).1 [MOD d] ∧ (f (n+k)).2 ≡ (f k).2 [MOD d] := by
    induction k with
    | zero => exact ⟨cert.1, cert.2.1⟩
    | succ k ih =>
      exact ⟨(ih.1.mul_left 3).add (ih.2.mul_left 4), (ih.1.mul_left 2).add (ih.2.mul_left 3)⟩
  rw [show s = (f m).1 from congrArg Prod.fst hm, show y = (f m).2 from congrArg Prod.snd hm]
  clear hm
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hlt : m < n
    · exact cert.2.2 ⟨m,hlt⟩
    have ht := hstep (m-n)
    rw [Nat.add_sub_of_le (le_of_not_gt hlt)] at ht
    rw [ht.1, ht.2]
    exact ih _ (show m-n < m by omega)

private lemma trit71 {s y : ℕ} (h : s^2+1 = 2*y^2) :
    3 ∣ 2*y^2+1 ∧ (5 ∣ y → ¬9 ∣ 2*y^2+1) := by
  have ht := period71 45 12 (by decide)
    (fun _ v => decide ((2*v^2+1)%3=0 ∧ (v%5=0 → (2*v^2+1)%9≠0))) (by decide +kernel) h
  have hc := of_decide_eq_true ht
  have hm := ((((Nat.mod_modEq y 45).pow 2).mul_left 2).add_right 1)
  rw [(hm.of_dvd (by decide : 3 ∣ 45)), (hm.of_dvd (by decide : 9 ∣ 45)),
    Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 45)] at hc
  simpa only [Nat.dvd_iff_mod_eq_zero] using hc

/-- A local exclusion can depend on the second coordinate modulo c.
For t = 0 we sieve the square, and for t = 2 its opposite neighbor. -/
private lemma block71 (p n c t : ℕ) (F : ℕ → Bool) (hn : 0 < n)
    (cert : let f := Nat.rec (motive := fun _ => ℕ × ℕ) (1,1)
              (fun _ a => (3*a.1+4*a.2,2*a.1+3*a.2))
            (f n).1 % (c*p) = 1 % (c*p) ∧ (f n).2 % (c*p) = 1 % (c*p) ∧
              ∀ i : Fin n, decide (F (((f i).2%(c*p))%c) = true →
                (((f i).1%(c*p))^2+t)%p ≠ 0) = true)
    {s y : ℕ} (h : s^2+1 = 2*y^2) (hf : F (y%c) = true) : ¬p ∣ s^2+t := by
  have hh := period71 (c*p) n hn (fun u v => decide (F (v%c) = true → (u^2+t)%p ≠ 0)) cert h
  have ht := of_decide_eq_true hh
  have hm := (((Nat.mod_modEq s (c*p)).pow 2).add_right t).of_dvd (dvd_mul_left p c)
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right c p), hm] at ht
  exact fun hd => ht hf (Nat.mod_eq_zero_of_dvd hd)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 4000000 in
private lemma base71 {s y : ℕ} (h : s^2+1 = 2*y^2)  :
    ∀ p ∈ (s^2).primeFactors, p ∉ ([17,73,89,97,113,137,193,233,241,257,281,337] : List ℕ) := by
  have hf : (fun _ => true) (y%1) = true := by
    rfl
  intro p hp bad
  have hd : p ∣ s^2+0 := by
    rw [Nat.add_zero]
    exact Nat.dvd_of_mem_primeFactors hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
  rcases bad with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact block71 17 8 1 0 (fun _ => true) (by decide) (by decide +kernel) h hf hd
  · exact block71 73 36 1 0 (fun _ => true) (by decide) (by decide +kernel) h hf hd
  · exact block71 89 44 1 0 (fun _ => true) (by decide) (by decide +kernel) h hf hd
  · exact block71 97 48 1 0 (fun _ => true) (by decide) (by decide +kernel) h hf hd
  · exact block71 113 28 1 0 (fun _ => true) (by decide) (by decide +kernel) h hf hd
  · exact block71 137 34 1 0 (fun _ => true) (by decide) (by decide +kernel) h hf hd
  · exact block71 193 96 1 0 (fun _ => true) (by decide) (by decide +kernel) h hf hd
  · exact block71 233 116 1 0 (fun _ => true) (by decide) (by decide +kernel) h hf hd
  · exact block71 241 40 1 0 (fun _ => true) (by decide) (by decide +kernel) h hf hd
  · exact block71 257 64 1 0 (fun _ => true) (by decide) (by decide +kernel) h hf hd
  · exact block71 281 140 1 0 (fun _ => true) (by decide) (by decide +kernel) h hf hd
  · exact block71 337 28 1 0 (fun _ => true) (by decide) (by decide +kernel) h hf hd

set_option maxRecDepth 6500 in
set_option maxHeartbeats 4000000 in
private lemma extra71 {s y : ℕ} (h : s^2+1 = 2*y^2) (h5 : ¬5 ∣ y) :
    ∀ p ∈ (s^2).primeFactors, p ∉ ([7,31,127,151,199,271,313,367] : List ℕ) := by
  have hf : (fun v => v != 0) (y%5) = true := by
    exact bne_iff_ne.mpr (fun hh => h5 (Nat.dvd_of_mod_eq_zero hh))
  intro p hp bad
  have hd : p ∣ s^2+0 := by
    rw [Nat.add_zero]
    exact Nat.dvd_of_mem_primeFactors hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
  rcases bad with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact block71 7 6 5 0 (fun v => v != 0) (by decide) (by decide +kernel) h hf hd
  · exact block71 31 30 5 0 (fun v => v != 0) (by decide) (by decide +kernel) h hf hd
  · exact block71 127 126 5 0 (fun v => v != 0) (by decide) (by decide +kernel) h hf hd
  · exact block71 151 150 5 0 (fun v => v != 0) (by decide) (by decide +kernel) h hf hd
  · exact block71 199 18 5 0 (fun v => v != 0) (by decide) (by decide +kernel) h hf hd
  · exact block71 271 270 5 0 (fun v => v != 0) (by decide) (by decide +kernel) h hf hd
  · exact block71 313 78 5 0 (fun v => v != 0) (by decide) (by decide +kernel) h hf hd
  · exact block71 367 366 5 0 (fun v => v != 0) (by decide) (by decide +kernel) h hf hd

set_option maxRecDepth 6500 in
set_option maxHeartbeats 4000000 in
private lemma light71 {s y : ℕ} (h : s^2+1 = 2*y^2) (h9 : ¬9 ∣ 2*y^2+1) :
    ∀ p ∈ (2*y^2+1).primeFactors, p ∉ ([11,41,73,83,107,131,137,179,251,313,353,409,457] : List ℕ) := by
  have hf : (fun v => (2*v^2+1)%9 != 0) (y%9) = true := by
    have hm := ((((Nat.mod_modEq y 9).pow 2).mul_left 2).add_right 1)
    dsimp only
    rw [hm]
    exact bne_iff_ne.mpr (fun hh => h9 (Nat.dvd_of_mod_eq_zero hh))
  intro p hp bad
  have hd : p ∣ s^2+2 := by
    rw [show s^2+2 = 2*y^2+1 by omega]
    exact Nat.dvd_of_mem_primeFactors hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
  rcases bad with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact block71 11 12 9 2 (fun v => (2*v^2+1)%9 != 0) (by decide) (by decide +kernel) h hf hd
  · exact block71 41 60 9 2 (fun v => (2*v^2+1)%9 != 0) (by decide) (by decide +kernel) h hf hd
  · exact block71 73 36 9 2 (fun v => (2*v^2+1)%9 != 0) (by decide) (by decide +kernel) h hf hd
  · exact block71 83 84 9 2 (fun v => (2*v^2+1)%9 != 0) (by decide) (by decide +kernel) h hf hd
  · exact block71 107 108 9 2 (fun v => (2*v^2+1)%9 != 0) (by decide) (by decide +kernel) h hf hd
  · exact block71 131 132 9 2 (fun v => (2*v^2+1)%9 != 0) (by decide) (by decide +kernel) h hf hd
  · exact block71 137 204 9 2 (fun v => (2*v^2+1)%9 != 0) (by decide) (by decide +kernel) h hf hd
  · exact block71 179 36 9 2 (fun v => (2*v^2+1)%9 != 0) (by decide) (by decide +kernel) h hf hd
  · exact block71 251 84 9 2 (fun v => (2*v^2+1)%9 != 0) (by decide) (by decide +kernel) h hf hd
  · exact block71 313 156 9 2 (fun v => (2*v^2+1)%9 != 0) (by decide) (by decide +kernel) h hf hd
  · exact block71 353 132 9 2 (fun v => (2*v^2+1)%9 != 0) (by decide) (by decide +kernel) h hf hd
  · exact block71 409 204 9 2 (fun v => (2*v^2+1)%9 != 0) (by decide) (by decide +kernel) h hf hd
  · exact block71 457 228 9 2 (fun v => (2*v^2+1)%9 != 0) (by decide) (by decide +kernel) h hf hd

set_option maxRecDepth 6500 in
set_option maxHeartbeats 4000000 in
private lemma heavy71 {s y : ℕ} (h : s^2+1 = 2*y^2) (h9 : 9 ∣ 2*y^2+1) :
    ∀ p ∈ (2*y^2+1).primeFactors, p ∉ ([41,97,137,193,313,353,409,433,457] : List ℕ) := by
  have hf : (fun v => (2*v^2+1)%9 == 0) (y%9) = true := by
    have hm := ((((Nat.mod_modEq y 9).pow 2).mul_left 2).add_right 1)
    dsimp only
    rw [hm]
    exact beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h9)
  intro p hp bad
  have hd : p ∣ s^2+2 := by
    rw [show s^2+2 = 2*y^2+1 by omega]
    exact Nat.dvd_of_mem_primeFactors hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
  rcases bad with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact block71 41 60 9 2 (fun v => (2*v^2+1)%9 == 0) (by decide) (by decide +kernel) h hf hd
  · exact block71 97 48 9 2 (fun v => (2*v^2+1)%9 == 0) (by decide) (by decide +kernel) h hf hd
  · exact block71 137 204 9 2 (fun v => (2*v^2+1)%9 == 0) (by decide) (by decide +kernel) h hf hd
  · exact block71 193 96 9 2 (fun v => (2*v^2+1)%9 == 0) (by decide) (by decide +kernel) h hf hd
  · exact block71 313 156 9 2 (fun v => (2*v^2+1)%9 == 0) (by decide) (by decide +kernel) h hf hd
  · exact block71 353 132 9 2 (fun v => (2*v^2+1)%9 == 0) (by decide) (by decide +kernel) h hf hd
  · exact block71 409 204 9 2 (fun v => (2*v^2+1)%9 == 0) (by decide) (by decide +kernel) h hf hd
  · exact block71 433 216 9 2 (fun v => (2*v^2+1)%9 == 0) (by decide) (by decide +kernel) h hf hd
  · exact block71 457 228 9 2 (fun v => (2*v^2+1)%9 == 0) (by decide) (by decide +kernel) h hf hd


/-- Exchange every prime outside the trial list for a missing smaller candidate.
This is the reciprocal version of our comparison for A067843 (#268401). -/
private lemma compare71 {m D b : ℕ} (s : Finset ℕ) (hD : 1 < D)
    (hs : ∀ p ∈ s, 1 < p ∧ p ≤ D)
    (ho : ∀ p ∈ m.primeFactors, p ∉ s → D ≤ p)
    (hk : m.primeFactors.card ≤ s.card)
    (hc : 1000 * (∏ p ∈ s, p) < b * (∏ p ∈ s, (p-1))) :
    1000 * (∏ p ∈ m.primeFactors, p) < b * (∏ p ∈ m.primeFactors, (p-1)) := by
  let w := fun p : ℕ => (p : ℚ) / (p-1 : ℕ)
  have mono {x y : ℕ} (hx : 1 < x) (hxy : x ≤ y) : w y ≤ w x := by
    unfold w
    rw [div_le_div_iff₀ (by exact_mod_cast Nat.sub_pos_of_lt (hx.trans_le hxy))
      (by exact_mod_cast Nat.sub_pos_of_lt hx), Nat.cast_sub hx.le,
      Nat.cast_sub (hx.le.trans hxy), Nat.cast_one]
    linarith only [show (x:ℚ) ≤ y by exact_mod_cast hxy]
  have hcD : 1 ≤ w D := by
    rw [show w D = (D:ℚ)/(D-1:ℕ) from rfl, one_le_div (by exact_mod_cast Nat.sub_pos_of_lt hD)]
    exact_mod_cast Nat.sub_le D 1
  let t := m.primeFactors
  have hdiff : (t \ s).card ≤ (s \ t).card := by
    have h₁ := card_sdiff_add_card_inter t s
    have h₂ := card_sdiff_add_card_inter s t
    rw [inter_comm] at h₂
    change t.card ≤ s.card at hk
    omega
  have hnn (p : ℕ) : 0 ≤ w p := by unfold w; positivity
  have hprod : (∏ p ∈ t, w p) ≤ ∏ p ∈ s, w p := by
    rw [← prod_inter_mul_prod_sdiff t s, ← prod_inter_mul_prod_sdiff s t, inter_comm s t]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun p _ => hnn p)
    calc
      _ ≤ ∏ _p ∈ t \ s, w D := prod_le_prod (fun p _ => hnn p) fun p hp =>
        mono hD (ho p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2)
      _ ≤ ∏ _p ∈ s \ t, w D := by simpa only [prod_const] using pow_le_pow_right₀ hcD hdiff
      _ ≤ _ := prod_le_prod (fun _ _ => hnn _) fun p hp =>
        (hs p (mem_sdiff.mp hp).1).elim fun h k => mono h k
  unfold w at hprod
  rw [prod_div_distrib, prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
    ← Nat.cast_prod, ← Nat.cast_prod] at hprod
  have ht0 : 0 < ∏ p ∈ t, (p-1) := prod_pos fun _ hp =>
    Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  have hs0 : 0 < ∏ p ∈ s, (p-1) := prod_pos fun p hp => Nat.sub_pos_of_lt (hs p hp).1
  have hh := (div_le_div_iff₀ (by exact_mod_cast ht0) (by exact_mod_cast hs0)).mp hprod
  have hnat : (∏ p ∈ t, p)*(∏ p ∈ s, (p-1)) ≤ (∏ p ∈ s, p)*(∏ p ∈ t, (p-1)) := by
    exact_mod_cast hh
  have hlt : 1000*(∏ p ∈ t, p) < b*(∏ p ∈ t, (p-1)) := by
    apply Nat.lt_of_mul_lt_mul_right (a := ∏ p ∈ s, (p-1))
    nlinarith only [hnat, Nat.mul_lt_mul_of_pos_right hc ht0]
  exact hlt

/-- One gcd does all the trial divisions. The list may include composites. -/
private lemma trial71 {m : ℕ} (D b k r : ℕ) (excepts ds : List ℕ)
    (hr : ∀ p ∈ m.primeFactors, p%8 = 1 ∨ p%8 = r)
    (he : ∀ p ∈ m.primeFactors, p ∉ excepts)
    (hk : m.primeFactors.card ≤ k) (hD : 1 < D) (hd : ∀ d ∈ ds, Nat.Prime d)
    (hc : let l := (List.range D).filter fun q => 1 < q && (q%8 == 1 || q%8 == r) &&
            (q.gcd ds.prod == 1 || ds.contains q) && !(excepts.contains q)
          k ≤ l.length ∧ 1000*l.prod < b*(l.map (fun q => q-1)).prod) :
    1000 * (∏ p ∈ m.primeFactors, p) < b * (∏ p ∈ m.primeFactors, (p-1)) := by
  let l := (List.range D).filter fun q => 1 < q && (q%8 == 1 || q%8 == r) &&
    (q.gcd ds.prod == 1 || ds.contains q) && !(excepts.contains q)
  have hn : l.Nodup := List.nodup_range.filter _
  apply compare71 l.toFinset hD
  · intro p hp
    have hh := List.mem_filter.mp (List.mem_toFinset.mp hp)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    exact ⟨hh.2.1.1.1, (List.mem_range.mp hh.1).le⟩
  · intro p hp hn'
    by_contra! hlt
    apply hn'
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr hlt, ?_⟩
    have hpr := Nat.prime_of_mem_primeFactors hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem,
      beq_iff_eq, Bool.not_eq_true', Bool.eq_false_iff]
    refine ⟨⟨⟨hpr.one_lt, hr p hp⟩, ?_⟩, fun hh => he p hp (List.contains_iff_mem.mp hh)⟩
    by_cases hs : p ∈ ds
    · exact Or.inr hs
    left
    apply Nat.coprime_list_prod_right_iff.mpr
    intro d hmem
    apply hpr.coprime_iff_not_dvd.mpr
    intro hdiv
    exact hs (((Nat.prime_dvd_prime_iff_eq hpr (hd d hmem)).mp hdiv).symm ▸ hmem)
  · rw [List.toFinset_card_of_nodup hn]
    exact hk.trans hc.1
  · rw [List.prod_toFinset _ hn, List.prod_toFinset _ hn, List.map_id']
    exact hc.2

private lemma apply71 {m b c d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (hs : c * sigma 1 m * (∏ p ∈ m.primeFactors, (p-1)) ≤
      d * m * (∏ p ∈ m.primeFactors, p))
    (ht : 1000 * (∏ p ∈ m.primeFactors, p) < b * (∏ p ∈ m.primeFactors, (p-1))) :
    1000 * c * sigma 1 m < b * d * m := by
  apply Nat.lt_of_mul_lt_mul_right (a := ∏ p ∈ m.primeFactors, (p-1))
  have hu := Nat.mul_lt_mul_of_pos_left ht (Nat.mul_pos hd hm)
  nlinarith only [Nat.mul_le_mul_left 1000 hs, hu]

private lemma basic71 {m b : ℕ} (hm : 0 < m)
    (ht : 1000 * (∏ p ∈ m.primeFactors, p) < b * (∏ p ∈ m.primeFactors, (p-1))) :
    1000 * sigma 1 m < b * m := by
  simpa using apply71 (c := 1) (d := 1) hm (by decide) (by simpa using euler70 hm) ht

private lemma combined71 {s y : ℕ} (h : s^2+1 = 2*y^2) (h5 : ¬5 ∣ y) :
    ∀ p ∈ (s^2).primeFactors, p ∉ ([17,73,89,97,113,137,193,233,241,257,281,337] ++
        [7,31,127,151,199,271,313,367] : List ℕ) := by
  intro p hp
  exact fun hh => (List.mem_append.mp hh).elim (base71 h p hp) (extra71 h h5 p hp)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private lemma highMany71 {s y : ℕ} (h : s^2+1 = 2*y^2) (hy : 470 < 2*y^2)
    (he : sigma 1 (s^2) + sigma 1 (2*y^2+1) = sigma 1 (4*y^2))
    (h5 : 5 ∣ y) :
    1059 < max (s^2).primeFactors.card (2*y^2+1).primeFactors.card := by
  by_contra! ht
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ht
  have hh := center71 (pell_y_odd h).pos
  have hr := residue71 h
  have h9 := (trit71 h).2 h5
  have hx := basic71 (m := s^2) (by omega) (trial71 19000 1866 1059 7 _
    [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137]
    hr.1 (base71 h) h₁ (by decide) (by decide +kernel) (by decide +kernel))
  have hz := trial71 19000 2488 1059 3 _
    [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137]
    hr.2 (light71 h h9) h₂ (by decide) (by decide +kernel) (by decide +kernel)
  have hu := apply71 (by omega) (by decide : 0 < 8) (exact_three71 (by omega) (trit71 h).1 h9) hz
  have := hh.2.1 h5
  omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private lemma onceMany71 {s y : ℕ} (h : s^2+1 = 2*y^2) (hy : 470 < 2*y^2)
    (he : sigma 1 (s^2) + sigma 1 (2*y^2+1) = sigma 1 (4*y^2))
    (h5 : ¬5 ∣ y) (h9 : ¬9 ∣ 2*y^2+1) :
    290 < max (s^2).primeFactors.card (2*y^2+1).primeFactors.card := by
  by_contra! ht
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ht
  have hh := center71 (pell_y_odd h).pos
  have hr := residue71 h
  have hx := basic71 (m := s^2) (by omega) (trial71 4700 1394 290 7 _
    [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67]
    hr.1 (combined71 h h5) h₁ (by decide) (by decide +kernel) (by decide +kernel))
  have hz := trial71 4700 2309 290 3 _
    [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67]
    hr.2 (light71 h h9) h₂ (by decide) (by decide +kernel) (by decide +kernel)
  have hu := apply71 (by omega) (by decide : 0 < 8) (exact_three71 (by omega) (trit71 h).1 h9) hz
  have := hh.1
  omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private lemma extra13Many71 {s y : ℕ} (h : s^2+1 = 2*y^2) (hy : 470 < 2*y^2)
    (he : sigma 1 (s^2) + sigma 1 (2*y^2+1) = sigma 1 (4*y^2))
    (h5 : ¬5 ∣ y) (h9 : 9 ∣ 2*y^2+1) (h13 : 13 ∣ y) :
    110 < max (s^2).primeFactors.card (2*y^2+1).primeFactors.card := by
  by_contra! ht
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ht
  have hh := center71 (pell_y_odd h).pos
  have hr := residue71 h
  have hx := basic71 (m := s^2) (by omega) (trial71 1750 1311 110 7 _
    [3,5,7,11,13,17,19,23,29,31,37,41]
    hr.1 (combined71 h h5) h₁ (by decide) (by decide +kernel) (by decide +kernel))
  have hz := trial71 1750 2471 110 3 _
    [3,5,7,11,13,17,19,23,29,31,37,41]
    hr.2 (heavy71 h h9) h₂ (by decide) (by decide +kernel) (by decide +kernel)
  have hu := basic71 (by omega) hz
  have := hh.2.2 h13
  omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private lemma restMany71 {s y : ℕ} (h : s^2+1 = 2*y^2) (hy : 470 < 2*y^2)
    (he : sigma 1 (s^2) + sigma 1 (2*y^2+1) = sigma 1 (4*y^2))
    (h5 : ¬5 ∣ y) (h9 : 9 ∣ 2*y^2+1) :
    28 < max (s^2).primeFactors.card (2*y^2+1).primeFactors.card := by
  by_contra! ht
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ht
  have hh := center71 (pell_y_odd h).pos
  have hr := residue71 h
  have hx := basic71 (m := s^2) (by omega) (trial71 570 1211 28 7 _
    [3,5,7,11,13,17,19,23]
    hr.1 (combined71 h h5) h₁ (by decide) (by decide +kernel) (by decide +kernel))
  have hz := trial71 570 2283 28 3 _
    [3,5,7,11,13,17,19,23]
    hr.2 (heavy71 h h9) h₂ (by decide) (by decide +kernel) (by decide +kernel)
  have hu := basic71 (by omega) hz
  have := hh.1
  omega


/-- In either pair of residue classes the i-th eligible prime is at least 3i. -/
private lemma large70 (r : ℕ) (hr : r=3 ∨ r=7) (t : Finset ℕ)
    (hf : ∀ p ∈ t, 1 < p ∧ (p%8=1 ∨ p%8=r)) :
    3^t.card * t.card.factorial ≤ ∏ p ∈ t, p := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with he|hn
    · simp [he]
    let p := t.max' hn
    have hp : p ∈ t := max'_mem _ _
    have hk : t.card ≤ (range (p/3)).card := by
      apply card_le_card_of_injOn (fun x => if x%8=1 then 2*(x/8)-1 else 2*(x/8))
      · intro x hx
        have := hf x hx
        have hxp : x ≤ p := le_max' _ _ hx
        apply mem_range.mpr
        dsimp only
        split <;> omega
      · intro x hx y hy he
        have hx' := hf x hx
        have hy' := hf y hy
        dsimp only at he
        split at he <;> split at he <;> omega
    rw [card_range] at hk
    have hrec := ih (t.erase p) (erase_ssubset hp) (fun x hx => hf x (erase_subset _ _ hx))
    have hc : t.card = (t.erase p).card+1 := by rw [card_erase_of_mem hp]; have := card_pos.mpr hn; omega
    rw [← mul_prod_erase _ _ hp, hc, Nat.factorial_succ, pow_succ]
    calc
      _ = (3*((t.erase p).card+1))*(3^(t.erase p).card*(t.erase p).card.factorial) := by ring
      _ ≤ _ := Nat.mul_le_mul (by omega) hrec

private lemma size70 {a : ℕ} (ha : 0 < a) (r : ℕ) (hr : r=3 ∨ r=7)
    (hf : ∀ p ∈ a.primeFactors, p%8=1 ∨ p%8=r) :
    3^a.primeFactors.card * a.primeFactors.card.factorial ≤ a := by
  apply (large70 r hr _ (fun p hp => ⟨(Nat.prime_of_mem_primeFactors hp).one_lt,hf p hp⟩)).trans
  apply le_trans _ (Nat.prod_factorization_pow_eq_self ha.ne').le
  refine prod_le_prod' (fun p hp => Nat.le_self_pow ?_ _)
  exact Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])

set_option maxRecDepth 4096 in
private lemma index71 {s y m K L : ℕ} (h : s^2+1 = 2*y^2) (hy : 470 < 2*y^2)
    (hm : y ≤ 6^m) (hk : K ≤ max (s^2).primeFactors.card (2*y^2+1).primeFactors.card)
    (hc : 3*(6^L)^2 < 3^K*K.factorial) : L < m := by
  obtain ⟨hl,hr⟩ := residue71 h
  have hb : 3^K*K.factorial ≤ 2*y^2+1 := by
    rcases le_max_iff.mp hk with h₁|h₂
    · have hx := size70 (a := s^2) (by omega) 7 (Or.inr rfl) hl
      exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<3) h₁)
        (Nat.factorial_le h₁)).trans (hx.trans (by omega))
    · exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<3) h₂)
        (Nat.factorial_le h₂)).trans (size70 (a := 2*y^2+1) (by omega) 3 (Or.inl rfl) hr)
  by_contra! hm'
  have hy' := Nat.pow_le_pow_left (hm.trans (Nat.pow_le_pow_right (by decide) hm')) 2
  omega

/-- Indices with a factor of five in the second coordinate. -/
def H1 : Prop := ∀ m : ℕ, 2090 < m →
  let a := Nat.rec (motive := fun _ => ℕ × ℕ) (1,1)
    (fun _ z => (3*z.1+4*z.2,2*z.1+3*z.2)) m
  let n := 2*a.2^2
  5 ∣ a.2 → ¬9 ∣ n+1 → 4 ≤ (a.1^2).primeFactors.card →
  1059 < max (a.1^2).primeFactors.card (n+1).primeFactors.card →
  sigma 1 (a.1^2) + sigma 1 (n+1) ≠ sigma 1 (4*a.2^2)

/-- The other indices with exactly one factor of three on the right. -/
def H2 : Prop := ∀ m : ℕ, 469 < m →
  let a := Nat.rec (motive := fun _ => ℕ × ℕ) (1,1)
    (fun _ z => (3*z.1+4*z.2,2*z.1+3*z.2)) m
  let n := 2*a.2^2
  ¬5 ∣ a.2 → ¬9 ∣ n+1 → 4 ≤ (a.1^2).primeFactors.card →
  290 < max (a.1^2).primeFactors.card (n+1).primeFactors.card →
  sigma 1 (a.1^2) + sigma 1 (n+1) ≠ sigma 1 (4*a.2^2)

/-- Repeated factor of three on the right, with a stronger test at thirteen. -/
def H3 : Prop := ∀ m : ℕ, 28 < m →
  let a := Nat.rec (motive := fun _ => ℕ × ℕ) (1,1)
    (fun _ z => (3*z.1+4*z.2,2*z.1+3*z.2)) m
  let n := 2*a.2^2
  let k := max (a.1^2).primeFactors.card (n+1).primeFactors.card
  ¬5 ∣ a.2 → 9 ∣ n+1 → 4 ≤ (a.1^2).primeFactors.card →
  28 < k → (13 ∣ a.2 → 149 < m ∧ 110 < k) →
  sigma 1 (a.1^2) + sigma 1 (n+1) ≠ sigma 1 (4*a.2^2)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a067730_R1_H1_R1_H1_R1.H2 := by
  intro h₁ h₂ h₃ y s hy ha h he
  obtain ⟨m, hm, hsize⟩ := pell_form h
  by_cases h5 : 5 ∣ y
  · have hk := highMany71 h hy he h5
    have ht := h₁ m (index71 (L := 2090) h hy hsize hk (by decide +kernel))
    rw [← hm] at ht
    exact ht h5 ((trit71 h).2 h5) ha hk he
  by_cases h9 : 9 ∣ 2*y^2+1
  · have hk := restMany71 h hy he h5 h9
    have ht := h₃ m (index71 (L := 28) h hy hsize hk (by decide +kernel))
    rw [← hm] at ht
    refine ht h5 h9 ha hk (fun h13 => ?_) he
    have hx := extra13Many71 h hy he h5 h9 h13
    exact ⟨index71 (L := 149) h hy hsize hx (by decide +kernel), hx⟩
  · have hk := onceMany71 h hy he h5 h9
    have ht := h₂ m (index71 (L := 469) h hy hsize hk (by decide +kernel))
    rw [← hm] at ht
    exact ht h5 h9 ha hk he

end OMA.R_oeis_a067730_R1_H1_R1_H1_R1_H2_R1

