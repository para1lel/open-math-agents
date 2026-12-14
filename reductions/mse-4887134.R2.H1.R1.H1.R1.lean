import OMAReductions.R_mse_4887134_R2_H1_R1
import Mathlib

-- Reduction mse-4887134.R2.H1.R1.H1.R1 of step mse-4887134.R2.H1.R1.H1
-- Credit: @para1lel
/-!
Suppose N = 3·2^k+1 = pq survives the two local tests. The common period
of 2 is d = gcd(p-1,q-1). Since 3·2^k = -1 modulo N, every even period
of 2 is a period of 3 as well. All levels up to 3·2^26 are handled at once
by a kernel computation of a single gcd and a short list of its divisors.

Above these levels, 2 is a square modulo both primes and the orders divide
d/2 = 3·2^j. Theorem `constraints` gives j ≥ 27 and
  3(j+1)+6 ≤ k,    5k² < 24·2^j.
The lower bound uses the sum of the residual cofactors modulo eight.
The upper bound uses the Euclidean remainder when dividing a period by k.

The two open conditions concern a single prime in a specific size and
residue range dividing a gcd of two exponential sequences. They separate
the pure two-power order from the cubic cyclotomic factor. Neither requires
a factorization of N. These are sufficient conditions and remain conjectural.
-/

namespace OMA.R_mse_4887134_R2_H1_R1_H1_R1

private def common (j : ℕ) := Nat.gcd (2^(3*2^j)-1) (3^(3*2^j)-1)

private def squarings (x : ℕ) : ℕ → ℕ
  | 0 => x^3
  | j+1 => let y := squarings x j; y*y

private theorem eval_squarings (x j : ℕ) : squarings x j = x^(3*2^j) := by
  induction j with
  | zero => simp [squarings]
  | succ j ih => rw [squarings, ih, pow_succ 2, ← mul_assoc, pow_mul x (3*2^j) 2, sq]

private def value : ℕ := 247091014437774498886307174581420055

private theorem common_eval (j : ℕ) :
    common j = Nat.gcd (squarings 2 j - 1) (squarings 3 j - 1) := by
  rw [eval_squarings, eval_squarings, common]

private theorem computed : common 26 = value :=
  (common_eval 26).trans (by decide +kernel)

set_option maxHeartbeats 10000000 in
private theorem small_divisors (k : ℕ) (hk : 1 ≤ k) (hd : 3*2^k+1 ∣ value) :
    (3*2^k+1).Prime := by
  have bound : k < 119 := by
    by_contra! h
    have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) h
    have h2 := Nat.le_of_dvd (by decide : 0 < value) hd
    have h3 : value < 2^119 := by decide
    omega
  have check : ∀ n : Fin 119, 1 ≤ n.val → 3*2^n.val+1 ∣ value →
      n.val = 1 ∨ n.val = 2 ∨ n.val = 5 ∨ n.val = 6 ∨ n.val = 8 ∨ n.val = 12 ∨ n.val = 18 := by
    decide +kernel
  have candidates : k = 1 ∨ k = 2 ∨ k = 5 ∨ k = 6 ∨ k = 8 ∨ k = 12 ∨ k = 18 :=
    check ⟨k,bound⟩ hk hd
  rcases candidates with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

private theorem grow_common {i j : ℕ} (h : i ≤ j) : common i ∣ common j := by
  have hdiv (x : ℕ) (hx : 0 < x) : x^(3*2^i)-1 ∣ x^(3*2^j)-1 := by
    have one := (Nat.modEq_iff_dvd' (Nat.one_le_pow (3*2^i) x hx)).mpr (dvd_refl _)
    obtain ⟨m,hm⟩ := Nat.mul_dvd_mul_left 3 (pow_dvd_pow 2 h)
    rw [hm, pow_mul x (3*2^i) m]
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by positivity))).mp
    simpa only [one_pow] using one.pow m
  exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (hdiv 2 (by decide)))
    ((Nat.gcd_dvd_right _ _).trans (hdiv 3 (by decide)))

private theorem exponent {k p q : ℕ} (hp : 1 < p) (hq : 1 < q)
    (h : 3*2^k+1 = p*q) : (3*2^k).gcd (p-1) = (p-1).gcd (q-1) := by
  have eq : 3*2^k = q-1 + (p-1)*q := by
    have mul := congrArg (· * q) (Nat.sub_add_cancel (show 1 ≤ p by omega))
    rw [add_mul, one_mul] at mul
    omega
  rw [eq, Nat.gcd_add_mul_left_left, Nat.gcd_comm]

private theorem decompose {d k : ℕ} (hd : d ∣ 3*2^k) :
    ∃ j ≤ k, 2^j ∣ d ∧ d ∣ 3*2^j := by
  rcases Nat.coprime_or_dvd_of_prime Nat.prime_three d with hc | h3
  · obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hc.symm.dvd_of_dvd_mul_left hd)
    exact ⟨j,hj,dvd_refl _, dvd_mul_left _ _⟩
  · obtain ⟨e,rfl⟩ := h3
    obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) hd)
    exact ⟨j,hj,dvd_mul_left _ _,dvd_refl _⟩

private theorem cast_two {m d : ℕ} : 2^d ≡ 1 [MOD m] ↔ (2 : ZMod m)^d = 1 := by
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rfl

private theorem period {k p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : 3*2^k+1 = p*q)
    (hs : Squarefree (3*2^k+1))
    (hl : ∀ r : ℕ, r.Prime → r ∣ 3*2^k+1 → 2^Nat.gcd (3*2^k) (r-1) ≡ 1 [MOD r]) :
    (2 : ZMod (3*2^k+1))^((p-1).gcd (q-1)) = 1 := by
  have a := hl p hp (h.symm ▸ dvd_mul_right p q : p ∣ 3*2^k+1)
  have b := hl q hq (by rw [h]; exact dvd_mul_left q p)
  rw [exponent hp.one_lt hq.one_lt h] at a
  rw [exponent hq.one_lt hp.one_lt (h.trans (mul_comm p q)), Nat.gcd_comm] at b
  rw [h] at hs ⊢
  have h1 := Nat.one_le_pow ((p-1).gcd (q-1)) 2 (by decide)
  exact cast_two.mp ((Nat.modEq_iff_dvd' h1).mpr
    ((Nat.squarefree_mul_iff.mp hs).1.mul_dvd_of_dvd_of_dvd
      ((Nat.modEq_iff_dvd' h1).mp a.symm) ((Nat.modEq_iff_dvd' h1).mp b.symm))).symm

private theorem equation (k : ℕ) : (3 : ZMod (3*2^k+1))*2^k = -1 := by
  have e := (ZMod.natCast_eq_zero_iff (3*2^k+1) (3*2^k+1)).mpr (dvd_refl _)
  push_cast at e
  exact eq_neg_of_add_eq_zero_left e

private theorem simultaneous {k j : ℕ} (hj : 1 ≤ j)
    (h : (2 : ZMod (3*2^k+1))^(3*2^j) = 1) : 3*2^k+1 ∣ common j := by
  have he : Even (3*2^j) := (even_two.pow_of_ne_zero (by omega : j ≠ 0)).mul_left 3
  have a := congrArg (· ^ (3*2^j)) (equation k)
  rw [mul_pow, ← pow_mul, mul_comm k, pow_mul (2 : ZMod (3*2^k+1)) (3*2^j) k,
      h, one_pow, mul_one, he.neg_one_pow] at a
  have b : 3^(3*2^j) ≡ 1 [MOD 3*2^k+1] := by
    rw [← ZMod.natCast_eq_natCast_iff]; push_cast; exact a
  exact Nat.dvd_gcd ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 2))).mp
    (cast_two.mpr h).symm) ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 3))).mp b.symm)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/efd9f219734fd1719e0741ccba32058836d4cb1f/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R2.H2.R1.H2.R2.lean#L603-L628 (via LTS Wiki)
theorem neg_three_nonsquare (p : ℕ) [Fact p.Prime] (hp : 3 < p) (hmod : p % 3 = 2) :
    ¬ IsSquare (-(3 : ZMod p)) := by
  have htwo : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    exact fun h => (by omega : ¬ p ≤ 2)
      (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have hthree : (3 : ZMod p) ≠ 0 := by
    change ((3 : ℕ) : ZMod p) ≠ 0
    exact fun h => (by omega : ¬ p ≤ 3)
      (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 p).mp h))
  rintro ⟨x,hx⟩
  let w := (x - 1) / 2
  have hw : w^2+w+1 = 0 := by
    dsimp [w]
    field_simp
    linear_combination -hx
  have hw0 : w ≠ 0 := by
    rintro h
    simp [h] at hw
  have hw3 : w^3 = 1 := by linear_combination (w-1)*hw
  have hflt := ZMod.pow_card_sub_one_eq_one hw0
  have hpform : p-1 = 3*(p/3)+1 := by omega
  rw [hpform,pow_succ,pow_mul,hw3,one_pow,one_mul] at hflt
  rw [hflt] at hw
  apply hthree
  linear_combination hw

/-- At high two-adic level the same restriction modulo three holds even for odd k. -/
private theorem aligned {k n p : ℕ} (hp : p.Prime) (hd : p ∣ 3*2^k+1)
    (hn : 3 ≤ n) (hv : 2^n ∣ p-1) : 3*2^n ∣ p-1 := by
  have := Fact.mk hp
  have h8 : 8 ∣ p-1 := (pow_dvd_pow 2 hn).trans hv
  have := hp.two_le
  have hs := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).mpr (.inl (by omega))
  have eq : (3 : ZMod p)*2^k = -1 := by
    have e := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at e
    exact eq_neg_of_add_eq_zero_left e
  have hs3 : IsSquare (-(3 : ZMod p)) := by
    have e : -(3 : ZMod p) = (3 : ZMod p)*3*2^k := by
      rw [mul_assoc, eq]; ring
    rw [e]
    exact (IsSquare.mul_self _).mul (hs.pow k)
  have hne : p % 3 ≠ 2 := fun h => neg_three_nonsquare p (by omega) h hs3
  have hz : p % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  exact ((show Nat.Coprime 3 2 by decide).pow_right n).mul_dvd_of_dvd_of_dvd (by omega) hv

/-- In the coordinates p=1+3Aa, q=1+3Ab, the sum of the residual cofactors is
A times a number congruent to three modulo eight and prime to three. -/
private theorem spacing {k n a b : ℕ} (hn : 3 ≤ n) (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b)
    (h : (3*2^n*a+1)*(3*2^n*b+1) = 3*2^k+1) :
    Odd a ∧ Odd b ∧ 11*2^n ≤ a+b ∧ 3*n+6 ≤ k := by
  set A := 2^n with hA
  have A8 : 8 ∣ A := pow_dvd_pow 2 hn
  have Apos : 0 < A := by positivity
  have Alo : 8 ≤ A := Nat.le_of_dvd Apos A8
  have eq : A*(a+b)+3*(A*A)*(a*b) = 2^k := by nlinarith only [h]
  have hab : 1 ≤ a*b := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hkn : 2*n ≤ k := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [two_mul, pow_add, ← hA, ← eq]
    nlinarith [Nat.mul_le_mul_left (A*A) hab]
  obtain ⟨e,rfl⟩ : ∃ e, k = 2*n+e := ⟨k-2*n,by omega⟩
  rw [pow_add, two_mul, pow_add, ← hA] at eq
  have eq1 : a+b+3*A*(a*b) = A*2^e := by
    apply Nat.eq_of_mul_eq_mul_left Apos
    nlinarith only [eq]
  have sum : A ∣ a+b := (Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_left A 3) (a*b))).mp
    (eq1.symm ▸ dvd_mul_right A (2^e) : A ∣ a+b+3*A*(a*b))
  obtain ⟨t,ht⟩ := sum
  have eq2 : t + 3*(a*b) = 2^e := by
    apply Nat.eq_of_mul_eq_mul_left Apos
    rw [← eq1, ht]; ring
  have hsum8 : 8 ∣ a+b := A8.trans ⟨t,ht⟩
  have odda : Odd a := by
    rw [← Nat.coprime_two_left, Nat.prime_two.coprime_iff_not_dvd]
    intro d
    have div := Nat.dvd_gcd d (show 2 ∣ b by omega)
    rw [hc.gcd_eq_one] at div
    exact Nat.prime_two.not_dvd_one div
  have oddb : Odd b := by rw [Nat.odd_iff] at odda ⊢; omega
  have tpos : 0 < t := by by_contra! h0; rw [show t=0 by omega,mul_zero] at ht; omega
  have product : A*t ≤ a*b+1 := by rw [← ht]; nlinarith
  have he : n+2 ≤ e := by
    by_contra! hlt
    have w := Nat.pow_le_pow_right (by decide : 0 < 2) (show e ≤ n+1 by omega)
    rw [pow_succ, ← hA] at w
    have := Nat.le_mul_of_pos_right A tpos
    omega
  have h8 : 8 ∣ 2^e := pow_dvd_pow 2 (by omega : 3 ≤ e)
  have hm : (a*b)%8 = 7 := by
    rw [Nat.mul_mod]
    rw [Nat.odd_iff] at odda
    have table : ∀ x y : Fin 8, x.val % 2 = 1 → (x.val + y.val) % 8 = 0 →
        x.val * y.val % 8 = 7 := by decide +kernel
    exact table ⟨a%8,by omega⟩ ⟨b%8,by omega⟩ (by dsimp; omega) (by dsimp; omega)
  have hn3 : ¬3 ∣ 2^e := fun d => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow d)
  have tl : 11 ≤ t := by omega
  have low : 11*A ≤ a+b := by rw [ht, mul_comm 11]; exact Nat.mul_le_mul_left A tl
  have he6 : n+6 ≤ e := by
    by_contra! hg
    have hw := Nat.pow_le_pow_right (by decide : 0 < 2) (show e ≤ n+5 by omega)
    rw [pow_add, ← hA] at hw
    norm_num at hw
    omega
  exact ⟨odda,oddb,low,by omega⟩

private theorem half {p j a : ℕ} (hp : p.Prime) (hj : 2 ≤ j)
    (ha : Odd a) (he : p-1 = 3*2^(j+1)*a)
    (hf : 2^(3*2^(j+1)) ≡ 1 [MOD p]) : 2^(3*2^j) ≡ 1 [MOD p] := by
  have := Fact.mk hp
  have h8 : 8 ∣ p-1 := by
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 2
      (show 3 ≤ j+1 by omega)) 3) a
  have := hp.two_le
  obtain ⟨x,hx⟩ := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).mpr (.inl (by omega))
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0,zero_mul] at hx
    have d := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hx)
    have := Nat.le_of_dvd (by decide : 0 < 2) d
    omega
  rw [cast_two] at hf ⊢
  apply (pow_eq_one_iff_of_coprime (Nat.coprime_two_left.mpr ha)).mp
  constructor
  · rw [pow_succ, ← mul_assoc, pow_mul (2 : ZMod p) (3*2^j) 2] at hf
    exact hf
  · rw [hx, ← sq, ← pow_mul, ← pow_mul,
      show 2 * (3 * 2^j * a) = p-1 by rw [he,pow_succ]; ring]
    exact ZMod.pow_card_sub_one_eq_one hx0

private theorem halve {p q k a b j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : 3*2^k+1 = p*q) (hs : Squarefree (3*2^k+1)) (hj : 2 ≤ j)
    (ha : Odd a) (hb : Odd b) (hpa : p-1 = 3*2^(j+1)*a) (hqb : q-1 = 3*2^(j+1)*b)
    (hf : (2 : ZMod (3*2^k+1))^(3*2^(j+1)) = 1) :
    (2 : ZMod (3*2^k+1))^(3*2^j) = 1 := by
  rw [← cast_two, h] at hf ⊢
  rw [h] at hs
  have u := half hp hj ha hpa (hf.of_dvd (dvd_mul_right _ _))
  have v := half hq hj hb hqb (hf.of_dvd (dvd_mul_left _ _))
  have h1 := Nat.one_le_pow (3*2^j) 2 (by decide)
  exact ((Nat.modEq_iff_dvd' h1).mpr
    ((Nat.squarefree_mul_iff.mp hs).1.mul_dvd_of_dvd_of_dvd
      ((Nat.modEq_iff_dvd' h1).mp u.symm) ((Nat.modEq_iff_dvd' h1).mp v.symm))).symm

/-- Dividing the period d by k gives the short relation
3^(d/k) = ±2^(d%k) modulo N. The positive powers cannot agree over the integers. -/
theorem short_relation {k d : ℕ} (hk : 1 ≤ k) (hd : 0 < d)
    (h : (2 : ZMod (3*2^k+1))^d = 1) : 5*k*k < 8*d := by
  let N := 3*2^k+1
  let u := d/k
  let v := d%k
  have hv : v < k := Nat.mod_lt _ hk
  have he : k*u+v = d := Nat.div_add_mod _ _
  have eq : (3 : ZMod N)^u = (-1)^u*2^v := by
    calc
      _ = (3 : ZMod N)^u * 2^d := by rw [h,mul_one]
      _ = (-1)^u*2^v := by rw [← he,pow_add,pow_mul,← mul_assoc,← mul_pow,equation]
  by_contra! hb
  have hu : 8*u ≤ 5*k := by
    apply Nat.le_of_mul_le_mul_left _ hk
    nlinarith
  have hu' : 3^u ≤ 2^k := by
    apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
    rw [← pow_mul, mul_comm u, pow_mul, ← pow_mul 2 k 5, mul_comm k]
    exact (Nat.pow_le_pow_left (by decide : 3^5 ≤ 2^8) u).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) hu)
  have hv' := Nat.pow_lt_pow_right (by decide : 1 < 2) hv
  rcases neg_one_pow_eq_or (ZMod N) u with sign|sign
  · rw [sign,one_mul] at eq
    have modEq : 3^u ≡ 2^v [MOD N] := by
      rw [← ZMod.natCast_eq_natCast_iff]; push_cast; exact eq
    have E := modEq.eq_of_lt_of_lt (by unfold N; omega) (by unfold N; omega)
    have h0 : v = 0 := by
      by_contra hn
      exact (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow
        (E.symm ▸ dvd_pow_self 2 hn : 2 ∣ 3^u))
    have h1 : 0 < u := by by_contra! hz; rw [show u=0 by omega,mul_zero] at he; omega
    have hh := Nat.pow_lt_pow_right (by decide : 1 < 3) h1
    rw [h0,pow_zero] at E
    omega
  · rw [sign,neg_one_mul] at eq
    have h0 : N ∣ 3^u+2^v := by
      rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [eq,neg_add_cancel]
    have ht := Nat.le_of_dvd (by positivity) h0
    unfold N at ht
    omega

/-- Pure two-power orders for the two bases. -/
def H1 : Prop := ∀ j p b : ℕ, 27 ≤ j → p.Prime → p = 3*2^(j+1)*b+1 →
    Odd b → 11*2^j ≤ b → 5*(p.log2+j+2)^2 < 24*2^j →
    ¬p ∣ Nat.gcd (2^(2^j)-1) (3^(2^j)-1)

/-- The order of two has a factor three. Here the first polynomial is Φ₃. -/
def H2 : Prop := ∀ j p b : ℕ, 27 ≤ j → p.Prime → p = 3*2^(j+1)*b+1 →
    Odd b → 11*2^j ≤ b → 5*(p.log2+j+2)^2 < 24*2^j →
    ¬p ∣ Nat.gcd ((2^(2^j))^2+2^(2^j)+1) (3^(3*2^j)-1)

theorem split_orders {j k p : ℕ} (hj : 27 ≤ j) (hp : p.Prime)
    (hd : p ∣ 3*2^k+1) (hg : p ∣ Nat.gcd (2^(3*2^j)-1) (3^(3*2^j)-1)) :
    p ∣ Nat.gcd (2^(2^j)-1) (3^(2^j)-1) ∨
    p ∣ Nat.gcd ((2^(2^j))^2+2^(2^j)+1) (3^(3*2^j)-1) := by
  have := Fact.mk hp
  have d2 := hg.trans (Nat.gcd_dvd_left _ _)
  have pow : ((2 : ZMod p)^(2^j))^3 = 1 := by
    rw [← pow_mul, mul_comm, ← cast_two]
    exact ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ 2 (by decide))).mpr d2).symm
  by_cases a : (2 : ZMod p)^(2^j) = 1
  · left
    apply Nat.dvd_gcd ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ 2 (by decide))).mp
      (cast_two.mpr a).symm)
    have e := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at e
    have rel := congrArg (· ^ (2^j)) (eq_neg_of_add_eq_zero_left e)
    have he : Even (2^j : ℕ) := even_two.pow_of_ne_zero (by omega : j ≠ 0)
    rw [mul_pow, ← pow_mul, mul_comm k, pow_mul (2 : ZMod p) (2^j) k,
        a, one_pow, mul_one, he.neg_one_pow] at rel
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ 3 (by decide))).mp
    rw [← ZMod.natCast_eq_natCast_iff]; push_cast; exact rel.symm
  · right
    refine Nat.dvd_gcd ?_ (hg.trans (Nat.gcd_dvd_right _ _))
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    apply (mul_eq_zero.mp (show ((2 : ZMod p)^(2^j)-1)*
        (((2 : ZMod p)^(2^j))^2+2^(2^j)+1) = 0 by linear_combination pow)).resolve_left
    exact sub_ne_zero.mpr a

private theorem large_factor (h1 : H1) (h2 : H2) {j k p q a b : ℕ} (hj : 27 ≤ j)
    (h : 3*2^k+1 = p*q) (hp : p.Prime) (hq : q.Prime)
    (hpa : p-1 = 3*2^(j+1)*a) (hqb : q-1 = 3*2^(j+1)*b)
    (hb : Odd b) (bl : 11*2^j ≤ b) (hbnd : 5*k*k < 8*(3*2^j))
    (hd : 3*2^k+1 ∣ common j) : False := by
  have he : q = 3*2^(j+1)*b+1 := by have := hq.two_le; omega
  have va : 1 ≤ a := by
    by_contra! h0
    rw [show a=0 by omega, mul_zero] at hpa
    have := hp.two_le
    omega
  have pl : 3*2^(j+1)+1 ≤ p := by
    have := Nat.mul_le_mul_left (3*2^(j+1)) va
    rw [mul_one] at this
    omega
  have sm : q.log2+(j+1) < k := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_add]
    have w := Nat.mul_le_mul (Nat.log2_self_le hq.ne_zero) (le_refl (2^(j+1)))
    have z := Nat.mul_le_mul_right q pl
    have := hq.two_le
    nlinarith only [this,h,w,z]
  have bh : 5*(q.log2+j+2)^2 < 24*2^j := by
    have l := Nat.pow_le_pow_left (show q.log2+j+2 ≤ k by omega) 2
    nlinarith
  have div : q ∣ 3*2^k+1 := by rw [h]; exact dvd_mul_left _ _
  exact (split_orders hj hq div (div.trans hd)).elim
    (h1 j q b hj hq he hb bl bh) (h2 j q b hj hq he hb bl bh)

/-- Every possible semiprime counterexample lies at a high two-adic level.
In particular, the original exponent must be at least 90. -/
theorem constraints {k p q : ℕ} (hk : 1 ≤ k) (hp : p.Prime) (hq : q.Prime)
    (h : 3*2^k+1 = p*q) (hs : Squarefree (3*2^k+1))
    (hf : (2 : ZMod (3*2^k+1))^((p-1).gcd (q-1)) = 1) :
    ∃ j a b : ℕ, 27 ≤ j ∧ p-1 = 3*2^(j+1)*a ∧ q-1 = 3*2^(j+1)*b ∧
      Odd a ∧ Odd b ∧ 11*2^(j+1) ≤ a+b ∧ 3*(j+1)+6 ≤ k ∧
      5*k*k < 8*(3*2^j) ∧ 3*2^k+1 ∣ Nat.gcd (2^(3*2^j)-1) (3^(3*2^j)-1) := by
  have exclude : ¬3*2^k+1 ∣ common 26 := by
    intro dv
    rw [computed] at dv
    have bad := small_divisors k hk dv
    rw [h] at bad
    exact Nat.not_prime_mul hp.ne_one hq.ne_one bad
  have dg : (p-1).gcd (q-1) ∣ 3*2^k := by
    rw [← exponent hp.one_lt hq.one_lt h]
    exact Nat.gcd_dvd_left _ _
  obtain ⟨n,_,lo,hi⟩ := decompose dg
  have ng : 26 < n := by
    by_contra! small
    apply exclude
    apply simultaneous (by decide)
    exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one hf).trans
      (hi.trans (Nat.mul_dvd_mul_left 3 (pow_dvd_pow 2 small))))
  obtain ⟨j,rfl⟩ : ∃ j, n = j+1 := ⟨n-1,by omega⟩
  have pd : p ∣ 3*2^k+1 := by rw [h]; exact dvd_mul_right _ _
  have qd : q ∣ 3*2^k+1 := by rw [h]; exact dvd_mul_left _ _
  obtain ⟨a,pa⟩ := aligned hp pd (by omega : 3 ≤ j+1) (lo.trans (Nat.gcd_dvd_left _ _))
  obtain ⟨b,qb⟩ := aligned hq qd (by omega : 3 ≤ j+1) (lo.trans (Nat.gcd_dvd_right _ _))
  have cop : a.Coprime b := by
    have g := hi
    rw [pa,qb,Nat.gcd_mul_left] at g
    exact Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 3*2^(j+1))
      (by rw [mul_one]; exact g) : a.gcd b ∣ 1)
  have p1 := hp.two_le
  have q1 := hq.two_le
  have ap : 0 < a := by by_contra! ha; rw [show a=0 by omega,mul_zero] at pa; omega
  have bp : 0 < b := by by_contra! hb; rw [show b=0 by omega,mul_zero] at qb; omega
  have eq : (3*2^(j+1)*a+1)*(3*2^(j+1)*b+1) = 3*2^k+1 := by
    rw [← pa,← qb,Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega),h]
  obtain ⟨oa,ob,lower,kl⟩ := spacing (by omega : 3 ≤ j+1) ap bp cop eq
  have short := halve hp hq h hs (by omega : 2 ≤ j) oa ob pa qb
    (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one hf).trans hi))
  have dj := simultaneous (by omega : 1 ≤ j) short
  have jl : 27 ≤ j := by
    by_contra! bad
    exact exclude (dj.trans (grow_common (by omega)))
  exact ⟨j,a,b,jl,pa,qb,oa,ob,lower,kl,short_relation hk (by positivity) short,dj⟩

theorem main : H1 → H2 → OMA.R_mse_4887134_R2_H1_R1.H1 := by
  intro h1 h2 k hk hs hl p q hp hq h
  obtain ⟨j,a,b,hj,pa,qb,oa,ob,lower,_,hbnd,hd⟩ :=
    constraints hk hp hq h hs (period hp hq h hs hl)
  rw [pow_succ] at lower
  by_cases big : 11*2^j ≤ b
  · exact large_factor h1 h2 hj h hp hq pa qb ob big hbnd hd
  · exact large_factor h1 h2 hj (h.trans (mul_comm _ _)) hq hp qb pa oa (by omega) hbnd hd

end OMA.R_mse_4887134_R2_H1_R1_H1_R1
