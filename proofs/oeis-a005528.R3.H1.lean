import OMAReductions.R_oeis_a005528_R3

/-
Proof of oeis-a005528.R3.H1 (17 pts):
Dyadic harmonic mean of Bateman-Horn local factors for k^2 + 1 = p * d:
  Tendsto (fun j => sum_{d in [2^j, 2^(j+1))} weight d) atTop (nhds 1).

Proof outline:
1. Exact arithmetic factorization:
   Compute roots(d) = #{r < d : d | r^2 + 1} multiplicatively via CRT and Hensel lifting:
   roots(2) = 1, roots(2^k) = 0 (k >= 2), roots(p^k) = 2 (p = 1 mod 4), 0 (p = 3 mod 4).
   Factor weight(d) = B(d) * F(d) / (d * log 2), where B(N) is the Bateman-Horn product
   through N (independent of d's prime factors) and F is multiplicative.
2. Hyperbola mean value for r = 1 * chi4:
   With chi4(n) = 1 (n = 1 mod 4), -1 (n = 3 mod 4), 0 (even), define L = sum_k (1/(4k+1) - 1/(4k+3)) >= 2/3.
   Dirichlet hyperbola gives |sum_{n=1}^X r(n) - L * X| <= 10 * sqrt X.
   Abel summation gives |sum_{n in Ioc A B} r(n)/n - L * sum_{n in Ioc A B} 1/n| <= 40 / sqrt A
   and uniform bound sum_{2^j <= m*n < 2^(j+1)} r(n)/n <= 2*(L + 10) for all j, m >= 1.
3. Dirichlet convolution F = h * r:
   Define multiplicative h supported on cubefree numbers with h(2)=1, h(4)=-2,
   h(p)=2/(p-2), h(p^2)=-p/(p-2) (p = 1 mod 4), h(p)=0, h(p^2)=-1 (p = 3 mod 4).
   Prove F = h * r via prime powers, absolute summability sum |h(m)|/m < infty via finite
   product over smooth2(P_N), exact Euler product H_sum = sum' h(m)/m = (C_err_inf)^(-1),
   and dyadic harmonic limit sum_{d in [2^j, 2^(j+1))} F(d)/d -> H_sum * L * log 2.
4. Elementary Mertens theorem for chi4:
   Using Chebyshev.psi_le_const_mul_self and vonMangoldt_sum, prove |sum_{p<=X} chi4(p) log p / p| <= C.
   Abel summation yields uniform convergence of sum_p chi4(p)/p^s on [1, infty) and hence
   Q(N) = prod_{3<=p<=N} (1 - chi4(p)/p) -> Q_inf > 0.
   One-prime sieve induction gives Euler product prod_{3<=p} (1 - chi4(p)/p^s) * L(s, chi4) = 1
   for s > 1; dominated convergence as s -> 1+ gives Q_inf * L = 1, hence B(d) -> (L * H_sum)^(-1).
5. Combine B(d) -> (L * H_sum)^(-1) with dyadic harmonic limit of F(d)/d to get limit 1.
-/

namespace OMA.A005528R3H1

open Filter Finset BigOperators
open scoped Topology Classical

noncomputable section

/- Section 1: Exact arithmetic of roots(d), F(d), and B(N) -/

private def roots (d : ℕ) : ℕ :=
  ((Finset.range d).filter fun r => d ∣ r ^ 2 + 1).card

private def chi4 (n : ℕ) : ℝ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

private lemma chi4_zero : chi4 0 = 0 := by simp [chi4]
private lemma chi4_one : chi4 1 = 1 := by simp [chi4]

private lemma chi4_mul (m n : ℕ) : chi4 (m * n) = chi4 m * chi4 n := by
  unfold chi4
  have h : (m * n) % 4 = (m % 4 * (n % 4)) % 4 := Nat.mul_mod m n 4
  rw [h]
  have hm : m % 4 < 4 := Nat.mod_lt m (by decide)
  have hn : n % 4 < 4 := Nat.mod_lt n (by decide)
  interval_cases (m % 4) <;> interval_cases (n % 4) <;> norm_num

private lemma abs_chi4_le_one (n : ℕ) : |chi4 n| ≤ 1 := by
  unfold chi4
  split_ifs <;> norm_num

private lemma chi4_even {n : ℕ} (h : 2 ∣ n) : chi4 n = 0 := by
  unfold chi4
  have h1 : n % 4 ≠ 1 := by omega
  have h3 : n % 4 ≠ 3 := by omega
  simp [h1, h3]

private lemma chi4_four_mul (m : ℕ) : chi4 (4 * m) = 0 :=
  chi4_even ⟨2 * m, by ring⟩

private lemma chi4_four_mul_add_one (m : ℕ) : chi4 (4 * m + 1) = 1 := by
  unfold chi4
  have h : (4 * m + 1) % 4 = 1 := by omega
  simp [h]

private lemma chi4_four_mul_add_two (m : ℕ) : chi4 (4 * m + 2) = 0 :=
  chi4_even ⟨2 * m + 1, by ring⟩

private lemma chi4_four_mul_add_three (m : ℕ) : chi4 (4 * m + 3) = -1 := by
  unfold chi4
  have h : (4 * m + 3) % 4 = 3 := by omega
  simp [h]

private lemma roots_eq_card_zmod {d : ℕ} [NeZero d] :
    roots d = Fintype.card {x : ZMod d // x ^ 2 = -1} := by
  unfold roots
  rw [Fintype.card_subtype]
  refine Finset.card_bij (fun r _ => (r : ZMod d)) ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_filter] at hr
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h0 : ((r ^ 2 + 1 : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff (r ^ 2 + 1) d).mpr hr.2
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  · intro r1 hr1 r2 hr2 heq
    rw [Finset.mem_filter, Finset.mem_range] at hr1 hr2
    have h1 : ((r1 : ZMod d)).val = r1 := ZMod.val_natCast_of_lt hr1.1
    have h2 : ((r2 : ZMod d)).val = r2 := ZMod.val_natCast_of_lt hr2.1
    rw [← h1, ← h2, heq]
  · intro x hx
    rw [Finset.mem_filter] at hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt x, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, hx.2, neg_add_cancel]

private lemma roots_one : roots 1 = 1 := by decide
private lemma roots_two : roots 2 = 1 := by decide

private lemma roots_mul_of_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n) :
    roots (m * n) = roots m * roots n := by
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (m * n) := ⟨hmn.ne'⟩
  rw [roots_eq_card_zmod (d := m * n), roots_eq_card_zmod (d := m), roots_eq_card_zmod (d := n)]
  rw [← Fintype.card_prod]
  let e := ZMod.chineseRemainder hcop
  refine Fintype.card_congr ?_
  refine
    { toFun := fun x => (⟨(e x.1).1, ?_⟩, ⟨(e x.1).2, ?_⟩)
      invFun := fun p => ⟨e.symm (p.1.1, p.2.1), ?_⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun p => by
        ext <;> simp }
  · have h : (e x.1) ^ 2 = -1 := by rw [← map_pow, x.2, map_neg, map_one]
    exact congrArg Prod.fst h
  · have h : (e x.1) ^ 2 = -1 := by rw [← map_pow, x.2, map_neg, map_one]
    exact congrArg Prod.snd h
  · have h : ((p.1.1, p.2.1) : ZMod m × ZMod n) ^ 2 = -1 := Prod.ext p.1.2 p.2.2
    rw [← map_pow, h, map_neg, map_one]

private lemma roots_two_pow_ge_two {k : ℕ} (hk : 2 ≤ k) : roots (2 ^ k) = 0 := by
  unfold roots
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r _ hdvd
  have h4 : 4 ∣ 2 ^ k := by
    have : 2 ^ 2 ∣ 2 ^ k := Nat.pow_dvd_pow 2 hk
    simpa using this
  have h4r : 4 ∣ r ^ 2 + 1 := h4.trans hdvd
  have hmod : (r ^ 2 + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4r
  have hrm : (r ^ 2 + 1) % 4 = ((r % 4) ^ 2 + 1) % 4 := by
    rw [Nat.add_mod, Nat.pow_mod, Nat.add_mod ((r % 4) ^ 2)]
  rw [hrm] at hmod
  have hlt : r % 4 < 4 := Nat.mod_lt r (by decide)
  interval_cases (r % 4) <;> simp at hmod

private lemma roots_prime_mod4_eq_three {p k : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) (hk : 1 ≤ k) :
    roots (p ^ k) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  unfold roots
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r _ hdvd
  have hpd : p ∣ r ^ 2 + 1 := (dvd_pow_self p (by omega : k ≠ 0)).trans hdvd
  have h0 : ((r ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hpd
  push_cast at h0
  have hsq : IsSquare (-1 : ZMod p) := ⟨(r : ZMod p), by linear_combination -h0⟩
  have hne := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq
  exact hne hp3

private lemma exists_root_prime_pow_mod4_eq_one {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) :
    ∀ k : ℕ, 1 ≤ k → ∃ r : ℕ, p ^ k ∣ r ^ 2 + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have hsq : IsSquare (-1 : ZMod p) :=
      (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
    obtain ⟨a, ha⟩ := hsq
    refine ⟨a.val, ?_⟩
    rw [pow_one, ← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, sq, ← ha, neg_add_cancel]
  | succ k hk ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨q, hq⟩ := hr
    have hp_not_dvd_r : ¬ p ∣ r := by
      intro hpr
      have h1 : p ∣ r ^ 2 + 1 := (dvd_pow_self p (by omega : k ≠ 0)).trans ⟨q, hq⟩
      have h2 : p ∣ r ^ 2 := dvd_pow hpr (by decide)
      have h3 : p ∣ 1 := by
        have := Nat.dvd_sub h1 h2
        simpa using this
      exact hp.not_dvd_one h3
    have hp5 : 5 ≤ p := by have := hp.two_le; omega
    have hcop2 : Nat.Coprime 2 p :=
      (hp.coprime_iff_not_dvd.mpr fun h => by have := Nat.le_of_dvd (by decide) h; omega).symm
    have hcopr : Nat.Coprime r p := hp.coprime_iff_not_dvd.mpr hp_not_dvd_r |>.symm
    have hcop : Nat.Coprime (2 * r) p := hcop2.mul_left hcopr
    have h2r_ne : ((2 * r : ℕ) : ZMod p) ≠ 0 := by
      intro hz
      have hdvd : p ∣ 2 * r := (ZMod.natCast_eq_zero_iff _ p).mp hz
      exact hp.not_dvd_one (hcop.symm.dvd_of_dvd_mul_right (by simpa using dvd_mul_of_dvd_right hdvd 1))
    let t : ℕ := (-((q : ZMod p)) * (((2 * r : ℕ) : ZMod p))⁻¹).val
    refine ⟨r + t * p ^ k, ?_⟩
    have hcong : p ∣ q + 2 * r * t := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      have ht : (t : ZMod p) = -(q : ZMod p) * ((2 * r : ZMod p))⁻¹ := by
        dsimp [t]
        rw [ZMod.natCast_zmod_val]
        push_cast
        rfl
      rw [ht]
      have h2r_ne' : (2 * (r : ZMod p)) ≠ 0 := by simpa using h2r_ne
      calc (q : ZMod p) + 2 * (r : ZMod p) * (-(q : ZMod p) * (2 * (r : ZMod p))⁻¹)
          = (q : ZMod p) - (q : ZMod p) * ((2 * (r : ZMod p)) * (2 * (r : ZMod p))⁻¹) := by ring
        _ = (q : ZMod p) - (q : ZMod p) * 1 := by rw [mul_inv_cancel₀ h2r_ne']
        _ = 0 := by ring
    obtain ⟨m, hm⟩ := hcong
    have hexp : (r + t * p ^ k) ^ 2 + 1 = p ^ (k + 1) * (m + t ^ 2 * p ^ (k - 1)) := by
      have hk1 : k - 1 + 1 = k := by omega
      have hpow : p ^ (k + 1) * p ^ (k - 1) = (p ^ k) ^ 2 := by
        rw [← pow_add, show k + 1 + (k - 1) = 2 * k by omega, pow_mul']
      calc (r + t * p ^ k) ^ 2 + 1
          = (r ^ 2 + 1) + 2 * r * t * p ^ k + t ^ 2 * (p ^ k) ^ 2 := by ring
        _ = p ^ k * (q + 2 * r * t) + t ^ 2 * (p ^ k) ^ 2 := by rw [hq]; ring
        _ = p ^ k * (p * m) + t ^ 2 * (p ^ (k + 1) * p ^ (k - 1)) := by rw [hm, hpow]
        _ = p ^ (k + 1) * (m + t ^ 2 * p ^ (k - 1)) := by rw [pow_succ]; ring
    exact ⟨m + t ^ 2 * p ^ (k - 1), hexp⟩

private lemma roots_prime_mod4_eq_one {p k : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) (hk : 1 ≤ k) :
    roots (p ^ k) = 2 := by
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have : NeZero (p ^ k) := ⟨hpk_pos.ne'⟩
  rw [roots_eq_card_zmod (d := p ^ k)]
  obtain ⟨r, hr⟩ := exists_root_prime_pow_mod4_eq_one hp hp1 k hk
  let x0 : ZMod (p ^ k) := (r : ZMod (p ^ k))
  have hx0 : x0 ^ 2 = -1 := by
    have h0 : ((r ^ 2 + 1 : ℕ) : ZMod (p ^ k)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ (p ^ k)).mpr hr
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hx0_neg : (-x0) ^ 2 = -1 := by rw [neg_sq]; exact hx0
  have hne : x0 ≠ -x0 := by
    intro heq
    have h2 : (2 * r : ℤ) ≡ 0 [ZMOD (p ^ k : ℤ)] := by
      have hz : ((2 * r : ℕ) : ZMod (p ^ k)) = 0 := by
        push_cast
        change 2 * x0 = 0
        linear_combination heq
      have hd : p ^ k ∣ 2 * r := (ZMod.natCast_eq_zero_iff _ _).mp hz
      exact Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast hd)
    have hd : p ^ k ∣ 2 * r := by exact_mod_cast Int.modEq_zero_iff_dvd.mp h2
    have hp2r : p ∣ 2 * r := (dvd_pow_self p (by omega : k ≠ 0)).trans hd
    have hp5 : 5 ≤ p := by have := hp.two_le; omega
    have hpr : p ∣ r := (hp.dvd_mul.mp hp2r).resolve_left (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
    have h1 : p ∣ r ^ 2 + 1 := (dvd_pow_self p (by omega : k ≠ 0)).trans hr
    have h2' : p ∣ r ^ 2 := dvd_pow hpr (by decide)
    exact hp.not_dvd_one (by simpa using Nat.dvd_sub h1 h2')
  have huniq : ∀ y : ZMod (p ^ k), y ^ 2 = -1 → y = x0 ∨ y = -x0 := by
    intro y hy
    have hdiff : ((y.val : ℤ) - (r : ℤ)) * ((y.val : ℤ) + (r : ℤ)) =
        ((y.val ^ 2 + 1 : ℕ) : ℤ) - ((r ^ 2 + 1 : ℕ) : ℤ) := by push_cast; ring
    have hyd : p ^ k ∣ y.val ^ 2 + 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ZMod.natCast_zmod_val, hy, neg_add_cancel]
    have hdvd_prod : ((p ^ k : ℕ) : ℤ) ∣ ((y.val : ℤ) - (r : ℤ)) * ((y.val : ℤ) + (r : ℤ)) := by
      rw [hdiff]
      exact dvd_sub (by exact_mod_cast hyd) (by exact_mod_cast hr)
    have hnot_both : ¬ ((p : ℤ) ∣ ((y.val : ℤ) - (r : ℤ)) ∧ (p : ℤ) ∣ ((y.val : ℤ) + (r : ℤ))) := by
      rintro ⟨h1, h2⟩
      have hsum : (p : ℤ) ∣ 2 * (r : ℤ) := by
        have := dvd_sub h2 h1
        have heq : ((y.val : ℤ) + (r : ℤ)) - ((y.val : ℤ) - (r : ℤ)) = 2 * (r : ℤ) := by ring
        rwa [heq] at this
      have hnat : p ∣ 2 * r := by exact_mod_cast hsum
      have hp5 : 5 ≤ p := by have := hp.two_le; omega
      have hpr : p ∣ r := (hp.dvd_mul.mp hnat).resolve_left (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
      have h1' : p ∣ r ^ 2 + 1 := (dvd_pow_self p (show k ≠ 0 by omega)).trans hr
      have hr2 : p ∣ r ^ 2 := dvd_pow hpr (by decide)
      exact hp.not_dvd_one (by simpa using Nat.dvd_sub h1' hr2)
    by_cases h1 : (p : ℤ) ∣ ((y.val : ℤ) - (r : ℤ))
    · left
      have h2 : ¬ (p : ℤ) ∣ ((y.val : ℤ) + (r : ℤ)) := fun h => hnot_both ⟨h1, h⟩
      have hcop : IsCoprime ((p ^ k : ℕ) : ℤ) ((y.val : ℤ) + (r : ℤ)) := by
        push_cast
        refine IsCoprime.pow_left ?_
        exact (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr h2
      have hdvd1 : ((p ^ k : ℕ) : ℤ) ∣ ((y.val : ℤ) - (r : ℤ)) :=
        hcop.dvd_of_dvd_mul_right hdvd_prod
      have hz : (((y.val : ℤ) - (r : ℤ) : ℤ) : ZMod (p ^ k)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd1
      push_cast at hz
      rw [ZMod.natCast_zmod_val] at hz
      exact sub_eq_zero.mp hz
    · right
      have hcop : IsCoprime ((p ^ k : ℕ) : ℤ) ((y.val : ℤ) - (r : ℤ)) := by
        push_cast
        refine IsCoprime.pow_left ?_
        exact (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr h1
      have hdvd2 : ((p ^ k : ℕ) : ℤ) ∣ ((y.val : ℤ) + (r : ℤ)) :=
        hcop.dvd_of_dvd_mul_left hdvd_prod
      have hz : (((y.val : ℤ) + (r : ℤ) : ℤ) : ZMod (p ^ k)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd2
      push_cast at hz
      rw [ZMod.natCast_zmod_val] at hz
      exact eq_neg_of_add_eq_zero_left hz
  rw [Fintype.card_subtype]
  have hset : (Finset.univ.filter fun x : ZMod (p ^ k) => x ^ 2 = -1) = {x0, -x0} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · exact huniq y
    · rintro (rfl | rfl)
      · exact hx0
      · exact hx0_neg
  rw [hset, Finset.card_pair hne]

private def B (N : ℕ) : ℝ :=
  ∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
    if p = 2 then 1
    else if p % 4 = 1 then ((p : ℝ) - 2) / (p - 1)
    else (p : ℝ) / (p - 1)

private def F (d : ℕ) : ℝ :=
  if d = 0 then 0
  else (roots d : ℝ) * (if 2 ∣ d then 2 else 1) *
    ∏ p ∈ d.primeFactors.filter (fun p => p % 4 = 1), ((p : ℝ) - 1) / (p - 2)

private lemma F_zero : F 0 = 0 := by simp [F]
private lemma F_one : F 1 = 1 := by simp [F, roots_one]

private lemma F_nonneg (d : ℕ) : 0 ≤ F d := by
  unfold F
  by_cases h0 : d = 0
  · rw [if_pos h0]
  · rw [if_neg h0]
    refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> norm_num)) ?_
    refine Finset.prod_nonneg fun p hp => ?_
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hp1 : p % 4 = 1 := (Finset.mem_filter.mp hp).2
    have hp5 : 5 ≤ p := by have := hprime.two_le; omega
    have hnum : (0 : ℝ) ≤ (p : ℝ) - 1 := by
      have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
      linarith
    have hden : (0 : ℝ) ≤ (p : ℝ) - 2 := by
      have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
      linarith
    exact div_nonneg hnum hden

private lemma F_mul_of_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n) :
    F (m * n) = F m * F n := by
  have hmn : m * n ≠ 0 := (Nat.mul_pos hm hn).ne'
  unfold F
  simp only [hmn, hm.ne', hn.ne', ↓reduceIte]
  rw [roots_mul_of_coprime hm hn hcop, Nat.cast_mul]
  have h2 : (if 2 ∣ m * n then (2 : ℝ) else 1) =
      (if 2 ∣ m then 2 else 1) * (if 2 ∣ n then 2 else 1) := by
    by_cases h2m : 2 ∣ m
    · have h2n : ¬ 2 ∣ n := fun h => by
        have := Nat.dvd_gcd h2m h
        rw [hcop.gcd_eq_one] at this
        omega
      have h2mn : 2 ∣ m * n := dvd_mul_of_dvd_left h2m n
      simp [h2m, h2n, h2mn]
    · by_cases h2n : 2 ∣ n
      · have h2mn : 2 ∣ m * n := dvd_mul_of_dvd_right h2n m
        simp [h2m, h2n, h2mn]
      · have h2mn : ¬ 2 ∣ m * n := fun h => by
          rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp h with h | h
          · exact h2m h
          · exact h2n h
        simp [h2m, h2n, h2mn]
  have hdisj : Disjoint (m.primeFactors.filter fun p => p % 4 = 1)
      (n.primeFactors.filter fun p => p % 4 = 1) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp1).1
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp2).1
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp1).1
    have := Nat.dvd_gcd hpm hpn
    rw [hcop.gcd_eq_one] at this
    exact hpr.not_dvd_one this
  have hpf : (m * n).primeFactors.filter (fun p => p % 4 = 1) =
      (m.primeFactors.filter fun p => p % 4 = 1) ∪ (n.primeFactors.filter fun p => p % 4 = 1) := by
    rw [Nat.primeFactors_mul hm.ne' hn.ne', Finset.filter_union]
  rw [h2, hpf, Finset.prod_union hdisj]
  ring

private lemma F_two : F 2 = 2 := by
  have hpf : (2 : ℕ).primeFactors = {2} := Nat.Prime.primeFactors Nat.prime_two
  have hf : ({2} : Finset ℕ).filter (fun p => p % 4 = 1) = ∅ := by decide
  simp [F, roots_two, hpf, hf]

private lemma F_two_pow_ge_two {k : ℕ} (hk : 2 ≤ k) : F (2 ^ k) = 0 := by
  simp [F, roots_two_pow_ge_two hk]

private lemma F_prime_pow_mod4_eq_three {p k : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) (hk : 1 ≤ k) :
    F (p ^ k) = 0 := by
  simp [F, roots_prime_mod4_eq_three hp hp3 hk]

private lemma F_prime_pow_mod4_eq_one {p k : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) (hk : 1 ≤ k) :
    F (p ^ k) = 2 * (((p : ℝ) - 1) / (p - 2)) := by
  have hne : p ^ k ≠ 0 := (pow_pos hp.pos k).ne'
  have hnot2 : ¬ 2 ∣ p ^ k := by
    intro h2
    have := Nat.prime_two.dvd_of_dvd_pow h2
    omega
  have hpf : (p ^ k).primeFactors = {p} := by
    rw [Nat.primeFactors_pow p (by omega : k ≠ 0), hp.primeFactors]
  unfold F
  simp only [hne, ↓reduceIte, roots_prime_mod4_eq_one hp hp1 hk, hnot2, hpf]
  have hf : ({p} : Finset ℕ).filter (fun q => q % 4 = 1) = {p} := by
    ext q; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hp1⟩⟩
  rw [hf, Finset.prod_singleton]
  norm_num

private lemma weight_eq_B_mul_F (d : ℕ) (hd : 1 ≤ d) :
    ((roots d : ℝ) *
      ∏ p ∈ (Finset.Icc 2 d).filter Nat.Prime,
        (if p = 2 then (if 2 ∣ d then (2 : ℝ) else 1)
         else if p ∣ d then 1
         else if p % 4 = 1 then ((p : ℝ) - 2) / (p - 1) else (p : ℝ) / (p - 1))) /
      ((d : ℝ) * Real.log 2) =
    B d * F d / ((d : ℝ) * Real.log 2) := by
  by_cases hr0 : roots d = 0
  · simp [F, hr0]
  · congr 1
    have hno3 : ∀ p, p.Prime → p ∣ d → p % 4 ≠ 3 := by
      intro p hp hpd hp3
      have hex : ∃ r < d, d ∣ r ^ 2 + 1 := by
        have hpos : 0 < roots d := Nat.pos_of_ne_zero hr0
        obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
        exact ⟨r, (Finset.mem_range.mp (Finset.mem_filter.mp hr).1), (Finset.mem_filter.mp hr).2⟩
      obtain ⟨r, _, hrd⟩ := hex
      have hpr : p ∣ r ^ 2 + 1 := hpd.trans hrd
      have : Fact p.Prime := ⟨hp⟩
      have h0 : ((r ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hpr
      push_cast at h0
      have hsq : IsSquare (-1 : ZMod p) := ⟨(r : ZMod p), by linear_combination -h0⟩
      exact (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq hp3
    have hsub : d.primeFactors.filter (fun p => p % 4 = 1) ⊆ (Finset.Icc 2 d).filter Nat.Prime := by
      intro p hp
      have hpf := (Finset.mem_filter.mp hp).1
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpf
      have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hpf
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, Nat.le_of_dvd (by omega) hpd⟩, hpr⟩
    have hdne : d ≠ 0 := by omega
    unfold B F
    simp only [hdne, ↓reduceIte]
    have h2prod : (if 2 ∣ d then (2 : ℝ) else 1) =
        ∏ p ∈ (Finset.Icc 2 d).filter Nat.Prime,
          if p = 2 then (if 2 ∣ d then (2 : ℝ) else 1) else 1 := by
      by_cases hd2 : 2 ≤ d
      · have h2mem : (2 : ℕ) ∈ (Finset.Icc 2 d).filter Nat.Prime :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hd2⟩, Nat.prime_two⟩
        rw [Finset.prod_eq_single 2]
        · simp
        · intro p _ hp2; simp [hp2]
        · intro h; exact (h h2mem).elim
      · have hd1 : d = 1 := by omega
        subst hd1
        simp
    have h1prod : (∏ p ∈ d.primeFactors.filter (fun p => p % 4 = 1), ((p : ℝ) - 1) / (p - 2)) =
        ∏ p ∈ (Finset.Icc 2 d).filter Nat.Prime,
          if p ≠ 2 ∧ p ∣ d then ((p : ℝ) - 1) / (p - 2) else 1 := by
      rw [← Finset.prod_filter]
      congr 1
      ext p
      simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hp, hpd, _⟩, hp1⟩
        exact ⟨⟨⟨hp.two_le, Nat.le_of_dvd (by omega) hpd⟩, hp⟩, by omega, hpd⟩
      · rintro ⟨⟨_, hp⟩, hp2, hpd⟩
        have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
        have hp3 : p % 4 ≠ 3 := hno3 p hp hpd
        exact ⟨⟨hp, hpd, hdne⟩, by omega⟩
    calc (roots d : ℝ) *
          ∏ p ∈ (Finset.Icc 2 d).filter Nat.Prime,
            (if p = 2 then (if 2 ∣ d then (2 : ℝ) else 1)
             else if p ∣ d then 1
             else if p % 4 = 1 then ((p : ℝ) - 2) / (p - 1) else (p : ℝ) / (p - 1))
        = (roots d : ℝ) *
          ∏ p ∈ (Finset.Icc 2 d).filter Nat.Prime,
            ((if p = 2 then (1 : ℝ)
              else if p % 4 = 1 then ((p : ℝ) - 2) / (p - 1) else (p : ℝ) / (p - 1)) *
             (if p = 2 then (if 2 ∣ d then (2 : ℝ) else 1) else 1) *
             (if p ≠ 2 ∧ p ∣ d then ((p : ℝ) - 1) / (p - 2) else 1)) := by
          congr 1
          refine Finset.prod_congr rfl fun p hp => ?_
          have hpr : p.Prime := (Finset.mem_filter.mp hp).2
          by_cases hp2 : p = 2
          · simp [hp2]
          · by_cases hpd : p ∣ d
            · have hodd : p % 2 = 1 := hpr.eq_two_or_odd.resolve_left hp2
              have hp3 : p % 4 ≠ 3 := hno3 p hpr hpd
              have hp1 : p % 4 = 1 := by omega
              have hp5 : 5 ≤ p := by have := hpr.two_le; omega
              have h1ne : (p : ℝ) - 1 ≠ 0 := by
                have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
                linarith
              have h2ne : (p : ℝ) - 2 ≠ 0 := by
                have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
                linarith
              simp only [hp2, hpd, hp1, ne_eq, not_false_eq_true, and_self, ↓reduceIte, mul_one]
              field_simp [h1ne, h2ne]
            · simp [hp2, hpd]
      _ = (∏ p ∈ (Finset.Icc 2 d).filter Nat.Prime,
            if p = 2 then (1 : ℝ)
            else if p % 4 = 1 then ((p : ℝ) - 2) / (p - 1) else (p : ℝ) / (p - 1)) *
          ((roots d : ℝ) *
            (∏ p ∈ (Finset.Icc 2 d).filter Nat.Prime,
              if p = 2 then (if 2 ∣ d then (2 : ℝ) else 1) else 1) *
            (∏ p ∈ (Finset.Icc 2 d).filter Nat.Prime,
              if p ≠ 2 ∧ p ∣ d then ((p : ℝ) - 1) / (p - 2) else 1)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
          ring
      _ = _ := by rw [← h2prod, ← h1prod]

/- Section 2: Character sum L, r = 1 * chi4, and Dirichlet hyperbola method -/

private lemma sum_chi4_Icc (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, chi4 n = if N % 4 = 1 ∨ N % 4 = 2 then 1 else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), ih]
    unfold chi4
    have hlt : N % 4 < 4 := Nat.mod_lt N (by decide)
    have hmod : (N + 1) % 4 = (N % 4 + 1) % 4 := by omega
    rw [hmod]
    interval_cases (N % 4) <;> norm_num

private lemma abs_sum_chi4_Ioc (A B : ℕ) :
    |∑ n ∈ Finset.Ioc A B, chi4 n| ≤ 1 := by
  by_cases hAB : A ≤ B
  · have hsplit : Finset.Icc 1 B = Finset.Icc 1 A ∪ Finset.Ioc A B := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 A) (Finset.Ioc A B) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1; simp only [Finset.mem_Ioc] at hx2; omega
    have hsum : ∑ n ∈ Finset.Ioc A B, chi4 n =
        (∑ n ∈ Finset.Icc 1 B, chi4 n) - (∑ n ∈ Finset.Icc 1 A, chi4 n) := by
      rw [hsplit, Finset.sum_union hdisj]; ring
    rw [hsum, sum_chi4_Icc, sum_chi4_Icc]
    split_ifs <;> norm_num
  · have hempty : Finset.Ioc A B = ∅ := by
      ext x; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty, abs_zero]
    norm_num

private noncomputable def leibnizTerm (k : ℕ) : ℝ :=
  1 / (4 * (k : ℝ) + 1) - 1 / (4 * (k : ℝ) + 3)

private lemma leibnizTerm_nonneg (k : ℕ) : 0 ≤ leibnizTerm k := by
  unfold leibnizTerm
  have h1 : (0 : ℝ) < 4 * k + 1 := by positivity
  have h2 : (4 * (k : ℝ) + 1) ≤ 4 * k + 3 := by linarith
  have hle : 1 / (4 * (k : ℝ) + 3) ≤ 1 / (4 * k + 1) :=
    one_div_le_one_div_of_le h1 h2
  linarith

private lemma leibnizTerm_le_inv_sq (k : ℕ) :
    leibnizTerm k ≤ 2 / ((k : ℝ) + 1) ^ 2 := by
  unfold leibnizTerm
  have h1 : (0 : ℝ) < 4 * k + 1 := by positivity
  have h2 : (0 : ℝ) < 4 * k + 3 := by positivity
  have heq : 1 / (4 * (k : ℝ) + 1) - 1 / (4 * (k : ℝ) + 3) =
      2 / ((4 * (k : ℝ) + 1) * (4 * k + 3)) := by
    field_simp [h1.ne', h2.ne']
    ring
  rw [heq]
  have hden : ((k : ℝ) + 1) ^ 2 ≤ (4 * (k : ℝ) + 1) * (4 * k + 3) := by nlinarith
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden

private lemma summable_leibnizTerm : Summable leibnizTerm := by
  have h2 : Summable (fun k : ℕ => (2 : ℝ) * (((k + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) := by
    have h := (Real.summable_nat_rpow_inv (p := 2)).mpr (by norm_num)
    exact (h.comp_injective Nat.succ_injective).mul_left 2
  refine Summable.of_nonneg_of_le leibnizTerm_nonneg (fun k => ?_) h2
  have h := leibnizTerm_le_inv_sq k
  calc leibnizTerm k ≤ 2 / ((k : ℝ) + 1) ^ 2 := h
    _ = 2 * (((k + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ := by
        push_cast
        rw [Real.rpow_two, div_eq_mul_inv]

private noncomputable def L : ℝ := ∑' k : ℕ, leibnizTerm k

private lemma L_ge_two_thirds : (2 : ℝ) / 3 ≤ L := by
  have h0 : leibnizTerm 0 ≤ L :=
    summable_leibnizTerm.le_tsum 0 (fun k _ => leibnizTerm_nonneg k)
  have hv : leibnizTerm 0 = 2 / 3 := by unfold leibnizTerm; norm_num
  linarith

private lemma L_pos : 0 < L := by linarith [L_ge_two_thirds]

private def S_chi (N : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N, chi4 n / (n : ℝ)

private lemma S_chi_four_mul (m : ℕ) :
    S_chi (4 * m) = ∑ k ∈ Finset.range m, leibnizTerm k := by
  induction m with
  | zero => simp [S_chi]
  | succ m ih =>
    have hsplit : Finset.Icc 1 (4 * (m + 1)) =
        Finset.Icc 1 (4 * m) ∪ {4 * m + 1, 4 * m + 2, 4 * m + 3, 4 * m + 4} := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (4 * m)) {4 * m + 1, 4 * m + 2, 4 * m + 3, 4 * m + 4} := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
      omega
    unfold S_chi
    rw [hsplit, Finset.sum_union hdisj]
    change S_chi (4 * m) + _ = _
    rw [ih, Finset.sum_range_succ]
    have hne12 : 4 * m + 1 ∉ ({4 * m + 2, 4 * m + 3, 4 * m + 4} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hne23 : 4 * m + 2 ∉ ({4 * m + 3, 4 * m + 4} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hne34 : 4 * m + 3 ∉ ({4 * m + 4} : Finset ℕ) := by
      simp only [Finset.mem_singleton]; omega
    rw [Finset.sum_insert hne12, Finset.sum_insert hne23, Finset.sum_insert hne34,
      Finset.sum_singleton, chi4_four_mul_add_one, chi4_four_mul_add_two,
      chi4_four_mul_add_three, chi4_even ⟨2 * m + 2, by ring⟩]
    unfold leibnizTerm
    push_cast
    ring

private lemma leibniz_tail_bound (m : ℕ) :
    0 ≤ L - S_chi (4 * m) ∧ L - S_chi (4 * m) ≤ 1 / (4 * (m : ℝ) + 1) := by
  rw [S_chi_four_mul]
  have hsum : HasSum leibnizTerm L := summable_leibnizTerm.hasSum
  have htend : Tendsto (fun M => ∑ k ∈ Finset.range M, leibnizTerm k) atTop (𝓝 L) :=
    hsum.tendsto_sum_nat
  have htail_ge : ∀ M ≥ m, 0 ≤ (∑ k ∈ Finset.range M, leibnizTerm k) -
      ∑ k ∈ Finset.range m, leibnizTerm k := by
    intro M hM
    rw [← Finset.sum_Ico_eq_sub _ hM]
    exact Finset.sum_nonneg fun k _ => leibnizTerm_nonneg k
  have htail_le : ∀ M ≥ m, (∑ k ∈ Finset.range M, leibnizTerm k) -
      ∑ k ∈ Finset.range m, leibnizTerm k ≤ 1 / (4 * (m : ℝ) + 1) := by
    intro M hM
    rw [← Finset.sum_Ico_eq_sub _ hM]
    have hstep : ∀ k, leibnizTerm k ≤ 1 / (4 * (k : ℝ) + 1) - 1 / (4 * ((k + 1 : ℕ) : ℝ) + 1) := by
      intro k
      unfold leibnizTerm
      have hpos : (0 : ℝ) < 4 * k + 3 := by positivity
      have hle : (4 * (k : ℝ) + 3) ≤ 4 * ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
      have := one_div_le_one_div_of_le hpos hle
      linarith
    calc ∑ k ∈ Finset.Ico m M, leibnizTerm k
        ≤ ∑ k ∈ Finset.Ico m M,
            (1 / (4 * (k : ℝ) + 1) - 1 / (4 * ((k + 1 : ℕ) : ℝ) + 1)) :=
          Finset.sum_le_sum fun k _ => hstep k
      _ = 1 / (4 * (m : ℝ) + 1) - 1 / (4 * (M : ℝ) + 1) := by
          rw [Finset.sum_Ico_eq_sum_range]
          have htele : ∀ t : ℕ, ∑ j ∈ Finset.range t,
              (1 / (4 * ((m + j : ℕ) : ℝ) + 1) - 1 / (4 * ((m + j + 1 : ℕ) : ℝ) + 1)) =
              1 / (4 * (m : ℝ) + 1) - 1 / (4 * ((m + t : ℕ) : ℝ) + 1) := by
            intro t
            induction t with
            | zero => simp
            | succ t ih =>
              rw [Finset.sum_range_succ, ih]
              have : m + (t + 1) = m + t + 1 := by omega
              rw [this]; ring
          have := htele (M - m)
          rw [show m + (M - m) = M by omega] at this
          simpa only [add_assoc] using this
      _ ≤ 1 / (4 * (m : ℝ) + 1) := by
          have : (0 : ℝ) ≤ 1 / (4 * (M : ℝ) + 1) := by positivity
          linarith
  have htend_sub : Tendsto (fun M => (∑ k ∈ Finset.range M, leibnizTerm k) -
      ∑ k ∈ Finset.range m, leibnizTerm k) atTop (𝓝 (L - ∑ k ∈ Finset.range m, leibnizTerm k)) :=
    htend.sub tendsto_const_nhds
  exact ⟨ge_of_tendsto htend_sub (eventually_atTop.mpr ⟨m, htail_ge⟩),
         le_of_tendsto htend_sub (eventually_atTop.mpr ⟨m, htail_le⟩)⟩

private lemma abs_S_chi_sub_L (N : ℕ) (hN : 1 ≤ N) :
    |S_chi N - L| ≤ 4 / (N : ℝ) := by
  let m := N / 4
  have hm4 : 4 * m ≤ N ∧ N ≤ 4 * m + 3 := ⟨Nat.mul_div_le N 4, by omega⟩
  have htail := leibniz_tail_bound m
  have hdiff : S_chi N - S_chi (4 * m) = ∑ n ∈ Finset.Ioc (4 * m) N, chi4 n / (n : ℝ) := by
    unfold S_chi
    have hsplit : Finset.Icc 1 N = Finset.Icc 1 (4 * m) ∪ Finset.Ioc (4 * m) N := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (4 * m)) (Finset.Ioc (4 * m) N) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1; simp only [Finset.mem_Ioc] at hx2; omega
    rw [hsplit, Finset.sum_union hdisj]; ring
  have hsmall : 0 ≤ S_chi N - S_chi (4 * m) ∧ S_chi N - S_chi (4 * m) ≤ 1 / (4 * (m : ℝ) + 1) := by
    rw [hdiff]
    have hr : N = 4 * m ∨ N = 4 * m + 1 ∨ N = 4 * m + 2 ∨ N = 4 * m + 3 := by omega
    rcases hr with hN | hN | hN | hN
    · rw [hN]; simp; positivity
    · rw [hN]
      have hset : Finset.Ioc (4 * m) (4 * m + 1) = {4 * m + 1} := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      rw [hset, Finset.sum_singleton, chi4_four_mul_add_one]
      push_cast; exact ⟨by positivity, le_rfl⟩
    · rw [hN]
      have hset : Finset.Ioc (4 * m) (4 * m + 2) = {4 * m + 1, 4 * m + 2} := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [hset, Finset.sum_pair (by omega), chi4_four_mul_add_one, chi4_four_mul_add_two,
        zero_div, add_zero]
      push_cast; exact ⟨by positivity, le_rfl⟩
    · rw [hN]
      have hset : Finset.Ioc (4 * m) (4 * m + 3) = {4 * m + 1, 4 * m + 2, 4 * m + 3} := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [hset, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_pair (by omega), chi4_four_mul_add_one, chi4_four_mul_add_two,
        chi4_four_mul_add_three, zero_div, zero_add]
      push_cast
      have hpos1 : (0 : ℝ) < 4 * m + 1 := by positivity
      have hpos3 : (0 : ℝ) < 4 * m + 3 := by positivity
      have hle : 1 / (4 * (m : ℝ) + 3) ≤ 1 / (4 * m + 1) := one_div_le_one_div_of_le hpos1 (by linarith)
      have hpos3' : (0 : ℝ) < 1 / (4 * (m : ℝ) + 3) := by positivity
      rw [neg_div]
      constructor <;> linarith
  have habs : |S_chi N - L| ≤ 1 / (4 * (m : ℝ) + 1) := by
    rw [abs_le]
    constructor <;> linarith [htail.1, htail.2, hsmall.1, hsmall.2]
  have hNle : (N : ℝ) ≤ 4 * (4 * (m : ℝ) + 1) := by
    have : N ≤ 4 * (4 * m + 1) := by omega
    exact_mod_cast this
  have hcmp : 1 / (4 * (m : ℝ) + 1) ≤ 4 / (N : ℝ) := by
    have hposN : (0 : ℝ) < N := by exact_mod_cast hN
    have hposM : (0 : ℝ) < 4 * m + 1 := by positivity
    rw [div_le_div_iff₀ hposM hposN]
    linarith
  exact habs.trans hcmp

private def r (n : ℕ) : ℝ := ∑ d ∈ n.divisors, chi4 d

private lemma r_zero : r 0 = 0 := by simp [r]
private lemma r_one : r 1 = 1 := by simp [r, chi4_one]

private lemma r_mul_of_coprime {m n : ℕ} (hcop : m.Coprime n) :
    r (m * n) = r m * r n := by
  unfold r
  have hbij : ∑ d ∈ (m * n).divisors, chi4 d =
      ∑ p ∈ m.divisors ×ˢ n.divisors, chi4 (p.1 * p.2) := by
    refine (Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · intro p hp
      rw [Finset.mem_product] at hp
      rw [Nat.divisors_mul]
      exact Finset.mul_mem_mul hp.1 hp.2
    · intro p1 hp1 p2 hp2 heq
      rw [Finset.mem_product] at hp1 hp2
      have hd1m : p1.1 ∣ m := Nat.dvd_of_mem_divisors hp1.1
      have hd1n : p1.2 ∣ n := Nat.dvd_of_mem_divisors hp1.2
      have hd2m : p2.1 ∣ m := Nat.dvd_of_mem_divisors hp2.1
      have hd2n : p2.2 ∣ n := Nat.dvd_of_mem_divisors hp2.2
      have hc1 : p1.1.Coprime p2.2 := hcop.coprime_dvd_left hd1m |>.coprime_dvd_right hd2n
      have hc2 : p2.1.Coprime p1.2 := hcop.coprime_dvd_left hd2m |>.coprime_dvd_right hd1n
      have h12 : p1.1 ∣ p2.1 := hc1.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right p1.1 p1.2)
      have h21 : p2.1 ∣ p1.1 := hc2.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right p2.1 p2.2)
      have heq1 : p1.1 = p2.1 := Nat.dvd_antisymm h12 h21
      have hp1pos : 0 < p1.1 := Nat.pos_of_mem_divisors hp1.1
      have heq2 : p1.2 = p2.2 := Nat.eq_of_mul_eq_mul_left hp1pos (heq1 ▸ heq)
      exact Prod.ext heq1 heq2
    · intro d hd
      rw [Nat.divisors_mul, Finset.mem_mul] at hd
      obtain ⟨a, ha, b, hb, rfl⟩ := hd
      exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  rw [hbij]
  simp_rw [chi4_mul]
  rw [Finset.sum_product, ← Finset.sum_mul_sum]

private lemma r_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    r (p ^ k) =
      if p = 2 then 1
      else if p % 4 = 1 then (k : ℝ) + 1
      else if k % 2 = 0 then 1 else 0 := by
  unfold r
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  by_cases hp2 : p = 2
  · subst hp2
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single 0]
    · simp [chi4_one]
    · intro i _ hi0
      exact chi4_even (dvd_pow_self 2 hi0)
    · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos k))).elim
  · simp only [hp2, ↓reduceIte]
    by_cases hp1 : p % 4 = 1
    · simp only [hp1, ↓reduceIte]
      have h1 : ∀ i, chi4 (p ^ i) = 1 := by
        intro i
        induction i with
        | zero => simp [chi4_one]
        | succ i ih =>
          rw [pow_succ, chi4_mul, ih, one_mul]
          unfold chi4; simp [hp1]
      simp [h1]
    · simp only [hp1, ↓reduceIte]
      have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
      have hp3 : p % 4 = 3 := by omega
      have h3 : ∀ i, chi4 (p ^ i) = (-1 : ℝ) ^ i := by
        intro i
        induction i with
        | zero => simp [chi4_one]
        | succ i ih =>
          rw [pow_succ, chi4_mul, ih, pow_succ]
          have hc : chi4 p = -1 := by unfold chi4; simp [hp3]
          rw [hc]
      simp_rw [h3]
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        by_cases hk : k % 2 = 0
        · have hk1 : (k + 1) % 2 ≠ 0 := by omega
          have hpow : (-1 : ℝ) ^ (k + 1) = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
          simp [hk, hk1, hpow]
        · have hk1 : (k + 1) % 2 = 0 := by omega
          have hpow : (-1 : ℝ) ^ (k + 1) = 1 := Even.neg_one_pow (Nat.even_iff.mpr hk1)
          simp [hk, hk1, hpow]

private lemma r_nonneg (n : ℕ) : 0 ≤ r n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [r_zero]
    rcases eq_or_ne n 1 with rfl | hn1
    · simp [r_one]
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn1
    let k := n.factorization p
    have hk : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp hn0 hpd
    let m := n / p ^ k
    have hmul : p ^ k * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
    have hcop : (p ^ k).Coprime m := (Nat.coprime_ordCompl hp hn0).pow_left k
    have hm_lt : m < n := by
      have hpk1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
      have hm_pos : 0 < m := by
        refine Nat.pos_of_ne_zero fun hm0 => ?_
        rw [hm0, mul_zero] at hmul
        exact hn0 hmul.symm
      calc m = 1 * m := (one_mul m).symm
        _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right hpk1 hm_pos
        _ = n := hmul
    rw [← hmul, r_mul_of_coprime hcop]
    refine mul_nonneg ?_ (ih m hm_lt)
    rw [r_prime_pow hp]
    split_ifs <;> positivity

private def R (X : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 X, r n

private lemma R_zero : R 0 = 0 := by simp [R]

private lemma R_hyperbola (X : ℕ) :
    R X = (∑ a ∈ Finset.Icc 1 (Nat.sqrt X), chi4 a * ((X / a : ℕ) : ℝ)) +
          ∑ b ∈ Finset.Icc 1 (Nat.sqrt X), ∑ a ∈ Finset.Ioc (Nat.sqrt X) (X / b), chi4 a := by
  let K := Nat.sqrt X
  let P := (Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter fun p => p.1 * p.2 ≤ X
  have hR_eq : R X = ∑ p ∈ P, chi4 p.1 := by
    unfold R r
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun s _ => (s.2, s.1 / s.2)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro s hs
      rw [Finset.mem_sigma] at hs
      have hs1 : 1 ≤ s.1 ∧ s.1 ≤ X := Finset.mem_Icc.mp hs.1
      have hdvd : s.2 ∣ s.1 := Nat.dvd_of_mem_divisors hs.2
      have hpos : 0 < s.2 := Nat.pos_of_mem_divisors hs.2
      have hqpos : 0 < s.1 / s.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hpos
      have hmul : s.2 * (s.1 / s.2) = s.1 := Nat.mul_div_cancel' hdvd
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨⟨⟨by omega, (Nat.le_of_dvd (by omega) hdvd).trans hs1.2⟩,
              ⟨by omega, (Nat.div_le_self s.1 s.2).trans hs1.2⟩⟩, by dsimp; rw [hmul]; exact hs1.2⟩
    · intro s1 hs1 s2 hs2 heq
      rw [Finset.mem_sigma] at hs1 hs2
      have h2 : s1.2 = s2.2 := congrArg Prod.fst heq
      have hq : s1.1 / s1.2 = s2.1 / s2.2 := congrArg Prod.snd heq
      have h1 : s1.1 = s2.1 := by
        rw [← Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hs1.2),
            ← Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hs2.2), hq, h2]
      exact Sigma.ext h1 (heq_of_eq h2)
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
      have hprod_pos : 1 ≤ p.1 * p.2 := Nat.mul_pos hp.1.1.1 hp.1.2.1
      refine ⟨⟨p.1 * p.2, p.1⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨⟨hprod_pos, hp.2⟩, dvd_mul_right p.1 p.2, Nat.ne_of_gt hprod_pos⟩
      · exact Prod.ext rfl (Nat.mul_div_cancel_left p.2 hp.1.1.1)
  let P1 := P.filter fun p => p.1 ≤ K
  let P2 := P.filter fun p => K < p.1
  have hPsplit : P = P1 ∪ P2 := by
    ext p; simp only [P1, P2, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      by_cases h1 : p.1 ≤ K
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, by omega⟩
    · exact fun h => h.elim And.left And.left
  have hPdisj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  rw [hR_eq, hPsplit, Finset.sum_union hPdisj]
  congr 1
  · have hP1 : P1 = ((Finset.Icc 1 K).sigma (fun a => Finset.Icc 1 (X / a))).map
        ⟨fun s => (s.1, s.2), fun s1 s2 h => Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))⟩ := by
      ext ⟨a, b⟩
      simp only [P1, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_map, Finset.mem_sigma]
      constructor
      · rintro ⟨⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hab⟩, haK⟩
        refine ⟨⟨a, b⟩, ⟨⟨ha1, haK⟩, ⟨hb1, (Nat.le_div_iff_mul_le ha1).mpr (by rw [mul_comm]; exact hab)⟩⟩, rfl⟩
      · rintro ⟨⟨a', b'⟩, ⟨⟨ha1, haK⟩, ⟨hb1, hbdiv⟩⟩, h⟩
        rcases Prod.mk.inj h with ⟨ha', hb'⟩
        subst ha'; subst hb'
        have hab : a' * b' ≤ X := by
          have := (Nat.le_div_iff_mul_le ha1).mp hbdiv
          rwa [mul_comm] at this
        have haX : a' ≤ X := haK.trans (Nat.sqrt_le_self X)
        have hbX : b' ≤ X := hbdiv.trans (Nat.div_le_self X a')
        exact ⟨⟨⟨⟨ha1, haX⟩, ⟨hb1, hbX⟩⟩, hab⟩, haK⟩
    rw [hP1, Finset.sum_map, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun a _ => ?_
    change ∑ _s ∈ Finset.Icc 1 (X / a), chi4 a = chi4 a * (X / a : ℕ)
    simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_comm]
  · have hP2 : P2 = ((Finset.Icc 1 K).sigma (fun b => Finset.Ioc K (X / b))).map
        ⟨fun s => (s.2, s.1), fun s1 s2 h => Sigma.ext (congrArg Prod.snd h) (heq_of_eq (congrArg Prod.fst h))⟩ := by
      ext ⟨a, b⟩
      simp only [P2, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Ioc,
        Finset.mem_map, Finset.mem_sigma]
      constructor
      · rintro ⟨⟨⟨⟨_, _⟩, ⟨hb1, _⟩⟩, hab⟩, hKa⟩
        have hbK : b ≤ K := by
          by_contra hgt
          have h1 : (K + 1) * (K + 1) ≤ a * b := Nat.mul_le_mul (by omega) (by omega)
          have h2 : X < (K + 1) * (K + 1) := Nat.lt_succ_sqrt X
          omega
        refine ⟨⟨b, a⟩, ⟨⟨hb1, hbK⟩, ⟨hKa, (Nat.le_div_iff_mul_le hb1).mpr hab⟩⟩, rfl⟩
      · rintro ⟨⟨b', a'⟩, ⟨⟨hb1, hbK⟩, ⟨hKa, hadiv⟩⟩, h⟩
        rcases Prod.mk.inj h with ⟨ha', hb'⟩
        subst ha'; subst hb'
        have hab : a' * b' ≤ X := (Nat.le_div_iff_mul_le hb1).mp hadiv
        have haX : a' ≤ X := hadiv.trans (Nat.div_le_self X b')
        have hbX : b' ≤ X := hbK.trans (Nat.sqrt_le_self X)
        exact ⟨⟨⟨⟨by omega, haX⟩, ⟨hb1, hbX⟩⟩, hab⟩, hKa⟩
    rw [hP2, Finset.sum_map, Finset.sum_sigma]
    rfl

private lemma abs_R_sub_L_mul (X : ℕ) (hX : 1 ≤ X) :
    |R X - L * (X : ℝ)| ≤ 10 * Real.sqrt (X : ℝ) := by
  let K := Nat.sqrt X
  have hKpos : 1 ≤ K := Nat.sqrt_pos.mpr hX
  have hK_le : (K : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg K) (Nat.cast_nonneg X)]
    have : K * K ≤ X := Nat.sqrt_le X
    exact_mod_cast (by rw [sq]; exact this)
  have hsqrt_le : Real.sqrt (X : ℝ) ≤ 2 * (K : ℝ) := by
    have hlt : X < (K + 1) * (K + 1) := Nat.lt_succ_sqrt X
    have hle : (X : ℝ) ≤ (2 * (K : ℝ)) ^ 2 := by
      have : X ≤ (2 * K) * (2 * K) := by nlinarith
      exact_mod_cast (by rw [sq]; exact this)
    exact (Real.sqrt_le_iff.mpr ⟨by positivity, hle⟩)
  rw [R_hyperbola X]
  have h1 : |(∑ a ∈ Finset.Icc 1 K, chi4 a * ((X / a : ℕ) : ℝ)) - (X : ℝ) * S_chi K| ≤ (K : ℝ) := by
    unfold S_chi
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ a ∈ Finset.Icc 1 K, (chi4 a * ((X / a : ℕ) : ℝ) - (X : ℝ) * (chi4 a / (a : ℝ)))|
        ≤ ∑ a ∈ Finset.Icc 1 K, |chi4 a * ((X / a : ℕ) : ℝ) - (X : ℝ) * (chi4 a / (a : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ Finset.Icc 1 K, (1 : ℝ) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
          have hapos : (0 : ℝ) < a := by exact_mod_cast ha1
          have hfac : chi4 a * ((X / a : ℕ) : ℝ) - (X : ℝ) * (chi4 a / (a : ℝ)) =
              chi4 a * (((X / a : ℕ) : ℝ) - (X : ℝ) / a) := by ring
          rw [hfac, abs_mul]
          have hdiv1 : ((X / a : ℕ) : ℝ) ≤ (X : ℝ) / a := by
            rw [le_div_iff₀ hapos]
            exact_mod_cast Nat.div_mul_le_self X a
          have hdiv2 : (X : ℝ) / a - 1 ≤ ((X / a : ℕ) : ℝ) := by
            have hlt : X < (X / a + 1) * a := by
              have := Nat.lt_div_mul_add (a := X) (b := a) ha1
              linarith
            have hlt' : (X : ℝ) ≤ ((X / a : ℕ) + 1) * (a : ℝ) := by exact_mod_cast hlt.le
            rw [sub_le_iff_le_add, div_le_iff₀ hapos]
            linarith
          have habs_div : |((X / a : ℕ) : ℝ) - (X : ℝ) / a| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith
          calc |chi4 a| * |((X / a : ℕ) : ℝ) - (X : ℝ) / a| ≤ 1 * 1 :=
                mul_le_mul (abs_chi4_le_one a) habs_div (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ = (K : ℝ) := by simp [Nat.card_Icc]
  have h2 : |∑ b ∈ Finset.Icc 1 K, ∑ a ∈ Finset.Ioc K (X / b), chi4 a| ≤ (K : ℝ) := by
    calc |∑ b ∈ Finset.Icc 1 K, ∑ a ∈ Finset.Ioc K (X / b), chi4 a|
        ≤ ∑ b ∈ Finset.Icc 1 K, |∑ a ∈ Finset.Ioc K (X / b), chi4 a| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b ∈ Finset.Icc 1 K, (1 : ℝ) :=
          Finset.sum_le_sum fun b _ => abs_sum_chi4_Ioc K (X / b)
      _ = (K : ℝ) := by simp [Nat.card_Icc]
  have h3 : |(X : ℝ) * S_chi K - L * (X : ℝ)| ≤ 8 * Real.sqrt (X : ℝ) := by
    have hfac : (X : ℝ) * S_chi K - L * (X : ℝ) = (X : ℝ) * (S_chi K - L) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (Nat.cast_nonneg X)]
    have hKpos' : (0 : ℝ) < K := by exact_mod_cast hKpos
    calc (X : ℝ) * |S_chi K - L| ≤ (X : ℝ) * (4 / (K : ℝ)) :=
          mul_le_mul_of_nonneg_left (abs_S_chi_sub_L K hKpos) (Nat.cast_nonneg X)
      _ = 4 * ((X : ℝ) / (K : ℝ)) := by ring
      _ ≤ 4 * (2 * Real.sqrt (X : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [div_le_iff₀ hKpos']
          have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
            Real.mul_self_sqrt (Nat.cast_nonneg X)
          nlinarith [Real.sqrt_nonneg (X : ℝ)]
      _ = 8 * Real.sqrt (X : ℝ) := by ring
  have htri : |((∑ a ∈ Finset.Icc 1 K, chi4 a * ((X / a : ℕ) : ℝ)) +
      ∑ b ∈ Finset.Icc 1 K, ∑ a ∈ Finset.Ioc K (X / b), chi4 a) - L * (X : ℝ)| ≤
      |(∑ a ∈ Finset.Icc 1 K, chi4 a * ((X / a : ℕ) : ℝ)) - (X : ℝ) * S_chi K| +
      |(X : ℝ) * S_chi K - L * (X : ℝ)| +
      |∑ b ∈ Finset.Icc 1 K, ∑ a ∈ Finset.Ioc K (X / b), chi4 a| := by
    have heq : ((∑ a ∈ Finset.Icc 1 K, chi4 a * ((X / a : ℕ) : ℝ)) +
        ∑ b ∈ Finset.Icc 1 K, ∑ a ∈ Finset.Ioc K (X / b), chi4 a) - L * (X : ℝ) =
        ((∑ a ∈ Finset.Icc 1 K, chi4 a * ((X / a : ℕ) : ℝ)) - (X : ℝ) * S_chi K) +
        ((X : ℝ) * S_chi K - L * (X : ℝ)) +
        (∑ b ∈ Finset.Icc 1 K, ∑ a ∈ Finset.Ioc K (X / b), chi4 a) := by ring
    rw [heq]
    linarith [abs_add_le
      (((∑ a ∈ Finset.Icc 1 K, chi4 a * ((X / a : ℕ) : ℝ)) - (X : ℝ) * S_chi K) +
        ((X : ℝ) * S_chi K - L * (X : ℝ)))
      (∑ b ∈ Finset.Icc 1 K, ∑ a ∈ Finset.Ioc K (X / b), chi4 a),
      abs_add_le
        ((∑ a ∈ Finset.Icc 1 K, chi4 a * ((X / a : ℕ) : ℝ)) - (X : ℝ) * S_chi K)
        ((X : ℝ) * S_chi K - L * (X : ℝ))]
  linarith

private lemma R_le_const_mul (X : ℕ) : R X ≤ (L + 10) * (X : ℝ) := by
  rcases eq_or_ne X 0 with rfl | hX0
  · simp [R_zero]
  · have hX : 1 ≤ X := by omega
    have h := (abs_le.mp (abs_R_sub_L_mul X hX)).2
    have hsq : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
      rw [Real.sqrt_le_left (Nat.cast_nonneg X)]
      have h1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
      nlinarith
    linarith

private lemma abel_sum_Ioc (E w : ℕ → ℝ) (A B : ℕ) (hAB : A < B) :
    ∑ n ∈ Finset.Ioc A B, (E n - E (n - 1)) * w n =
      E B * w B - E A * w (A + 1) +
        ∑ n ∈ Finset.Ioc A (B - 1), E n * (w n - w (n + 1)) := by
  induction B, hAB using Nat.le_induction with
  | base =>
    have h1 : Finset.Ioc A (A + 1) = {A + 1} := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    simp [h1]
    ring
  | succ B hAB ih =>
    have hAltB : A < B := hAB
    have hsplit1 : Finset.Ioc A (B + 1) = insert (B + 1) (Finset.Ioc A B) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot1 : B + 1 ∉ Finset.Ioc A B := by simp
    have hsplit2 : Finset.Ioc A B = insert B (Finset.Ioc A (B - 1)) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot2 : B ∉ Finset.Ioc A (B - 1) := by simp only [Finset.mem_Ioc]; omega
    rw [hsplit1, Finset.sum_insert hnot1, ih, show B + 1 - 1 = B by omega,
      hsplit2, Finset.sum_insert hnot2]
    ring

private lemma inv_sqrt_telescope_step (n : ℕ) (hn : 2 ≤ n) :
    Real.sqrt (n : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) ≤
      2 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast (show 1 ≤ n - 1 by omega)
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hsm_pos : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hsq_diff : Real.sqrt (n : ℝ) ^ 2 - Real.sqrt ((n - 1 : ℕ) : ℝ) ^ 2 = 1 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (Nat.cast_nonneg (n - 1))]
    have : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (show n - 1 + 1 = n by omega)
    linarith
  have hsub : 1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ) =
      1 / (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) *
        (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ))) := by
    have hsum_pos : 0 < Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) := by positivity
    field_simp [hsn_pos.ne', hsm_pos.ne', hsum_pos.ne']
    nlinarith [hsq_diff]
  rw [hsub]
  have hsm_le : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n 1)
  have hden_le : Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) *
      (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) ≤
      2 * (n : ℝ) * Real.sqrt (n : ℝ) := by
    have h1 : Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      calc Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ)
          ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_right hsm_le hsn_pos.le
        _ = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
    have h2 : Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by linarith
    calc Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) *
          (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ))
        ≤ (n : ℝ) * (2 * Real.sqrt (n : ℝ)) :=
          mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg n)
      _ = 2 * (n : ℝ) * Real.sqrt (n : ℝ) := by ring
  have h1 : Real.sqrt (n : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    have hpos1 : (0 : ℝ) < (n : ℝ) * ((n : ℝ) + 1) := by positivity
    have hpos2 : (0 : ℝ) < (n : ℝ) * Real.sqrt (n : ℝ) := by positivity
    rw [div_le_div_iff₀ hpos1 hpos2]
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
    nlinarith
  have h2 : 1 / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤
      2 * (1 / (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) *
        (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)))) := by
    have hposA : (0 : ℝ) < Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) *
        (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) := by positivity
    have hposB : (0 : ℝ) < 2 * (n : ℝ) * Real.sqrt (n : ℝ) := by positivity
    have hrec := one_div_le_one_div_of_le hposA hden_le
    calc 1 / ((n : ℝ) * Real.sqrt (n : ℝ))
        = 2 * (1 / (2 * (n : ℝ) * Real.sqrt (n : ℝ))) := by field_simp [hsn_pos.ne']
      _ ≤ 2 * (1 / (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) *
          (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left hrec (by norm_num)
  exact h1.trans h2

private lemma abs_sum_r_div_sub_harmonic (A B : ℕ) (hA : 1 ≤ A) (hAB : A ≤ B) :
    |(∑ n ∈ Finset.Ioc A B, r n / (n : ℝ)) - L * ∑ n ∈ Finset.Ioc A B, (1 / (n : ℝ))| ≤
      40 / Real.sqrt (A : ℝ) := by
  rcases eq_or_lt_of_le hAB with rfl | hlt
  · simp; positivity
  let E (n : ℕ) : ℝ := R n - L * (n : ℝ)
  have hE_diff : ∀ n : ℕ, 1 ≤ n → E n - E (n - 1) = r n - L := by
    intro n hn
    dsimp [E, R]
    have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n ∉ Finset.Icc 1 (n - 1) := by simp; omega
    rw [hsplit, Finset.sum_insert hnot]
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (show n - 1 + 1 = n by omega)
    rw [← hcast]
    ring
  have hrew : (∑ n ∈ Finset.Ioc A B, r n / (n : ℝ)) - L * ∑ n ∈ Finset.Ioc A B, (1 / (n : ℝ)) =
      ∑ n ∈ Finset.Ioc A B, (E n - E (n - 1)) * (1 / (n : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    rw [hE_diff n hn1]
    ring
  rw [hrew, abel_sum_Ioc E (fun n => 1 / (n : ℝ)) A B hlt]
  have hEA : |E A * (1 / ((A + 1 : ℕ) : ℝ))| ≤ 10 / Real.sqrt (A : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((A + 1 : ℕ) : ℝ))]
    have h1 := abs_R_sub_L_mul A hA
    have hApos : (0 : ℝ) < A := by exact_mod_cast hA
    have hsqA : 0 < Real.sqrt (A : ℝ) := Real.sqrt_pos.mpr hApos
    have hle : (1 : ℝ) / ((A + 1 : ℕ) : ℝ) ≤ 1 / (A : ℝ) :=
      one_div_le_one_div_of_le hApos (by exact_mod_cast Nat.le_succ A)
    calc |E A| * (1 / ((A + 1 : ℕ) : ℝ))
        ≤ (10 * Real.sqrt (A : ℝ)) * (1 / (A : ℝ)) :=
          mul_le_mul h1 hle (by positivity) (by positivity)
      _ = 10 / Real.sqrt (A : ℝ) := by
          have hsq : Real.sqrt (A : ℝ) * Real.sqrt (A : ℝ) = (A : ℝ) :=
            Real.mul_self_sqrt (Nat.cast_nonneg A)
          calc (10 * Real.sqrt (A : ℝ)) * (1 / (A : ℝ))
              = (10 * Real.sqrt (A : ℝ)) * (1 / (Real.sqrt (A : ℝ) * Real.sqrt (A : ℝ))) := by rw [hsq]
            _ = 10 / Real.sqrt (A : ℝ) := by field_simp [hsqA.ne']
  have hEB : |E B * (1 / (B : ℝ))| ≤ 10 / Real.sqrt (A : ℝ) := by
    have hB : 1 ≤ B := by omega
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (B : ℝ))]
    have h1 := abs_R_sub_L_mul B hB
    have hsqB : 0 < Real.sqrt (B : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hB)
    have hsqA : 0 < Real.sqrt (A : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hA)
    calc |E B| * (1 / (B : ℝ))
        ≤ (10 * Real.sqrt (B : ℝ)) * (1 / (B : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 10 / Real.sqrt (B : ℝ) := by
          have hsq : Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) :=
            Real.mul_self_sqrt (Nat.cast_nonneg B)
          calc (10 * Real.sqrt (B : ℝ)) * (1 / (B : ℝ))
              = (10 * Real.sqrt (B : ℝ)) * (1 / (Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ))) := by rw [hsq]
            _ = 10 / Real.sqrt (B : ℝ) := by field_simp [hsqB.ne']
      _ ≤ 10 / Real.sqrt (A : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) hsqA (Real.sqrt_le_sqrt (by exact_mod_cast hlt.le))
  have hmid : |∑ n ∈ Finset.Ioc A (B - 1), E n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))| ≤
      20 / Real.sqrt (A : ℝ) := by
    calc |∑ n ∈ Finset.Ioc A (B - 1), E n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))|
        ≤ ∑ n ∈ Finset.Ioc A (B - 1), |E n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Ioc A (B - 1),
            20 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
          have hn1 : 1 ≤ n := by omega
          have hposn : (0 : ℝ) < n := by exact_mod_cast hn1
          have hposn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
          have hdiff : 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
            push_cast; field_simp [hposn.ne', (show (n : ℝ) + 1 ≠ 0 by positivity)]; ring
          rw [hdiff, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 / ((n : ℝ) * ((n : ℝ) + 1)) by positivity)]
          calc |E n| * (1 / ((n : ℝ) * ((n : ℝ) + 1)))
              ≤ (10 * Real.sqrt (n : ℝ)) * (1 / ((n : ℝ) * ((n : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_right (abs_R_sub_L_mul n hn1) (by positivity)
            _ = 10 * (Real.sqrt (n : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))) := by ring
            _ ≤ 10 * (2 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ))) :=
                mul_le_mul_of_nonneg_left (inv_sqrt_telescope_step n hn2) (by norm_num)
            _ = 20 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by ring
      _ = 20 * ∑ n ∈ Finset.Ioc A (B - 1),
            (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
          rw [Finset.mul_sum]
      _ ≤ 20 * (1 / Real.sqrt (A : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have htele : ∀ C, A ≤ C →
              ∑ n ∈ Finset.Ioc A C, (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) =
                1 / Real.sqrt (A : ℝ) - 1 / Real.sqrt (C : ℝ) := by
            intro C hAC
            induction C, hAC using Nat.le_induction with
            | base => simp
            | succ C hAC ih =>
              have hsp : Finset.Ioc A (C + 1) = insert (C + 1) (Finset.Ioc A C) := by
                ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
              rw [hsp, Finset.sum_insert (by simp), ih, show C + 1 - 1 = C by omega]
              ring
          rw [htele (B - 1) (by omega)]
          have : (0 : ℝ) ≤ 1 / Real.sqrt ((B - 1 : ℕ) : ℝ) := by positivity
          linarith
      _ = 20 / Real.sqrt (A : ℝ) := by ring
  calc |E B * (1 / (B : ℝ)) - E A * (1 / ((A + 1 : ℕ) : ℝ)) +
        ∑ n ∈ Finset.Ioc A (B - 1), E n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))|
      ≤ |E B * (1 / (B : ℝ)) - E A * (1 / ((A + 1 : ℕ) : ℝ))| +
        |∑ n ∈ Finset.Ioc A (B - 1), E n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))| := abs_add_le _ _
    _ ≤ |E B * (1 / (B : ℝ))| + |E A * (1 / ((A + 1 : ℕ) : ℝ))| +
        |∑ n ∈ Finset.Ioc A (B - 1), E n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))| := by
        linarith [abs_sub (E B * (1 / (B : ℝ))) (E A * (1 / ((A + 1 : ℕ) : ℝ)))]
    _ ≤ 40 / Real.sqrt (A : ℝ) := by
        have hsum : 10 / Real.sqrt (A : ℝ) + 10 / Real.sqrt (A : ℝ) + 20 / Real.sqrt (A : ℝ) =
            40 / Real.sqrt (A : ℝ) := by ring
        linarith

private def innerSum (j m : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc ((2 ^ j - 1) / m) ((2 ^ (j + 1) - 1) / m), r n / (n : ℝ)

private lemma innerSum_nonneg (j m : ℕ) : 0 ≤ innerSum j m :=
  Finset.sum_nonneg fun n _ => div_nonneg (r_nonneg n) (Nat.cast_nonneg n)

private lemma innerSum_le_const (j m : ℕ) (hm : 1 ≤ m) :
    innerSum j m ≤ 2 * (L + 10) := by
  unfold innerSum
  let A := (2 ^ j - 1) / m
  let B := (2 ^ (j + 1) - 1) / m
  by_cases hA0 : A = 0
  · by_cases hB0 : B = 0
    · simp [A, B, hA0, hB0]; linarith [L_pos]
    · have hB1 : B ≤ 1 := by
        have h1 : 2 ^ j - 1 < m := Nat.div_eq_zero_iff.mp hA0 |>.resolve_left (by omega)
        have h2 : 2 ^ (j + 1) - 1 < 2 * m := by
          have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
          omega
        exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
      have hBeq : B = 1 := le_antisymm hB1 (Nat.pos_of_ne_zero hB0)
      have hset : Finset.Ioc A B = {1} := by
        rw [hA0, hBeq]; ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      rw [hset, Finset.sum_singleton, r_one]
      norm_num
      linarith [L_pos]
  · have hA1 : 1 ≤ A := Nat.pos_of_ne_zero hA0
    have hlow : ∀ n ∈ Finset.Ioc A B, (2 ^ j : ℝ) / (m : ℝ) ≤ (n : ℝ) := by
      intro n hn
      have hnA : A + 1 ≤ n := (Finset.mem_Ioc.mp hn).1
      have hmul : 2 ^ j ≤ (A + 1) * m := by
        have hlt := Nat.lt_div_mul_add (a := 2 ^ j - 1) (b := m) hm
        have hpow : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
        dsimp [A]
        rw [add_mul, one_mul]
        omega
      have hposm : (0 : ℝ) < m := by exact_mod_cast hm
      rw [div_le_iff₀ hposm]
      have hnat : 2 ^ j ≤ n * m := hmul.trans (Nat.mul_le_mul_right m hnA)
      exact_mod_cast hnat
    have hB_le : (B : ℝ) ≤ (2 ^ (j + 1) : ℝ) / (m : ℝ) := by
      have hposm : (0 : ℝ) < m := by exact_mod_cast hm
      rw [le_div_iff₀ hposm]
      have h1 : B * m ≤ 2 ^ (j + 1) - 1 := Nat.div_mul_le_self _ m
      have h2 : B * m ≤ 2 ^ (j + 1) := h1.trans (Nat.sub_le _ 1)
      exact_mod_cast h2
    calc ∑ n ∈ Finset.Ioc A B, r n / (n : ℝ)
        ≤ ∑ n ∈ Finset.Ioc A B, r n / ((2 ^ j : ℝ) / (m : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          exact div_le_div_of_nonneg_left (r_nonneg n) (by positivity) (hlow n hn)
      _ = (∑ n ∈ Finset.Ioc A B, r n) / ((2 ^ j : ℝ) / (m : ℝ)) := by rw [Finset.sum_div]
      _ ≤ R B / ((2 ^ j : ℝ) / (m : ℝ)) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          unfold R
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => r_nonneg n)
          intro n hn; rw [Finset.mem_Ioc] at hn; exact Finset.mem_Icc.mpr ⟨by omega, hn.2⟩
      _ ≤ ((L + 10) * (B : ℝ)) / ((2 ^ j : ℝ) / (m : ℝ)) :=
          div_le_div_of_nonneg_right (R_le_const_mul B) (by positivity)
      _ ≤ ((L + 10) * ((2 ^ (j + 1) : ℝ) / (m : ℝ))) / ((2 ^ j : ℝ) / (m : ℝ)) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hB_le (by linarith [L_pos])
      _ = 2 * (L + 10) := by
          have hm0 : (m : ℝ) ≠ 0 := by positivity
          have hp0 : (2 : ℝ) ^ j ≠ 0 := by positivity
          rw [pow_succ]
          field_simp [hm0, hp0]

private lemma tendsto_harmonic_Ioc (m : ℕ) (hm : 1 ≤ m) :
    Tendsto (fun j : ℕ => ∑ n ∈ Finset.Ioc ((2 ^ j - 1) / m) ((2 ^ (j + 1) - 1) / m), (1 / (n : ℝ)))
      atTop (𝓝 (Real.log 2)) := by
  let A (j : ℕ) : ℕ := (2 ^ j - 1) / m
  let B (j : ℕ) : ℕ := (2 ^ (j + 1) - 1) / m
  have hA_top : Tendsto A atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro C
    refine ⟨C * m + m + 1, fun j hj => ?_⟩
    dsimp [A]
    rw [Nat.le_div_iff_mul_le hm]
    have hpow : j < 2 ^ j := Nat.lt_two_pow_self
    omega
  have hB_top : Tendsto B atTop atTop := by
    have hge : ∀ j, A j ≤ B j := fun j =>
      Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (Nat.le_succ j)) 1)
    exact tendsto_atTop_mono hge hA_top
  have hratio : Tendsto (fun j => (B j : ℝ) / (A j : ℝ)) atTop (𝓝 2) := by
    have hA_asy : Tendsto (fun j => (A j : ℝ) / ((2 ^ j : ℝ) / (m : ℝ))) atTop (𝓝 1) := by
      have hsub0 : Tendsto (fun j => (A j : ℝ) / ((2 ^ j : ℝ) / (m : ℝ)) - 1) atTop (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun j => 2 * (m : ℝ) / (2 ^ j : ℝ)) ?_ ?_
        · filter_upwards [eventually_ge_atTop 1] with j hj
          rw [Real.norm_eq_abs]
          have hpos : (0 : ℝ) < (2 ^ j : ℝ) / (m : ℝ) := by positivity
          have h1 : (A j : ℝ) ≤ (2 ^ j : ℝ) / (m : ℝ) := by
            rw [le_div_iff₀ (by positivity : (0 : ℝ) < m)]
            exact_mod_cast (Nat.div_mul_le_self (2 ^ j - 1) m).trans (Nat.sub_le _ 1)
          have h2 : (2 ^ j : ℝ) / (m : ℝ) - 2 ≤ (A j : ℝ) := by
            have hlt : 2 ^ j - 1 < (A j + 1) * m := by
              have := Nat.lt_div_mul_add (a := 2 ^ j - 1) (b := m) hm
              dsimp [A]; rw [add_mul, one_mul]; omega
            have hpow1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
            have hlt2 : 2 ^ j ≤ (A j + 1) * m := by omega
            have hr : (2 ^ j : ℝ) ≤ ((A j : ℝ) + 1) * (m : ℝ) := by exact_mod_cast hlt2
            rw [sub_le_iff_le_add, div_le_iff₀ (by positivity : (0 : ℝ) < m)]
            have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
            nlinarith
          have hdiff : |(A j : ℝ) / ((2 ^ j : ℝ) / (m : ℝ)) - 1| ≤ 2 * (m : ℝ) / (2 ^ j : ℝ) := by
            rw [abs_le]
            constructor
            · have heq : 2 * (m : ℝ) / (2 ^ j : ℝ) = 2 / ((2 ^ j : ℝ) / (m : ℝ)) := by
                have hm0 : (m : ℝ) ≠ 0 := by positivity
                field_simp [hm0]
              rw [heq, le_sub_iff_add_le]
              have hdiv : ((2 ^ j : ℝ) / (m : ℝ) - 2) / ((2 ^ j : ℝ) / (m : ℝ)) ≤
                  (A j : ℝ) / ((2 ^ j : ℝ) / (m : ℝ)) :=
                div_le_div_of_nonneg_right h2 hpos.le
              have hsimp : ((2 ^ j : ℝ) / (m : ℝ) - 2) / ((2 ^ j : ℝ) / (m : ℝ)) =
                  1 - 2 / ((2 ^ j : ℝ) / (m : ℝ)) := by
                field_simp [hpos.ne']
              linarith
            · have hle1 : (A j : ℝ) / ((2 ^ j : ℝ) / (m : ℝ)) ≤ 1 := (div_le_one hpos).mpr h1
              have : (0 : ℝ) ≤ 2 * (m : ℝ) / (2 ^ j : ℝ) := by positivity
              linarith
          exact hdiff
        · have h0 : Tendsto (fun j : ℕ => (2 : ℝ) ^ j) atTop atTop :=
            tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
          simpa using tendsto_const_nhds.div_atTop h0
      simpa using hsub0.add (tendsto_const_nhds (x := (1 : ℝ)))
    have hB_asy : Tendsto (fun j => (B j : ℝ) / ((2 ^ (j + 1) : ℝ) / (m : ℝ))) atTop (𝓝 1) := by
      have := hA_asy.comp (tendsto_add_atTop_nat 1)
      exact this
    have hquot : Tendsto (fun j =>
        2 * ((B j : ℝ) / ((2 ^ (j + 1) : ℝ) / (m : ℝ))) /
          ((A j : ℝ) / ((2 ^ j : ℝ) / (m : ℝ)))) atTop (𝓝 (2 * 1 / 1)) :=
      (tendsto_const_nhds.mul hB_asy).div hA_asy one_ne_zero
    rw [mul_one, div_one] at hquot
    refine hquot.congr' ?_
    filter_upwards [hA_top.eventually_ge_atTop 1] with j hj
    have hAj : (A j : ℝ) ≠ 0 := by exact_mod_cast (by omega : A j ≠ 0)
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have hp0 : (2 : ℝ) ^ j ≠ 0 := by positivity
    rw [pow_succ]
    field_simp [hAj, hm0, hp0]
  have hlog : Tendsto (fun j => Real.log (B j : ℝ) - Real.log (A j : ℝ)) atTop (𝓝 (Real.log 2)) := by
    have h1 := (Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp hratio
    refine h1.congr' ?_
    filter_upwards [hA_top.eventually_ge_atTop 1, hB_top.eventually_ge_atTop 1] with j hAj hBj
    dsimp [Function.comp_def]
    rw [Real.log_div (by positivity) (by positivity)]
  have hharmA := Real.tendsto_harmonic_sub_log.comp hA_top
  have hharmB := Real.tendsto_harmonic_sub_log.comp hB_top
  have hcomb := (hharmB.sub hharmA).add hlog
  rw [sub_self, zero_add] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hA_top.eventually_ge_atTop 1] with j hAj
  have hAB : A j ≤ B j :=
    Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (Nat.le_succ j)) 1)
  have hcast : ∀ N : ℕ, ((harmonic N : ℚ) : ℝ) = ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) := by
    intro N
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    refine Finset.sum_congr rfl fun n _ => by simp [one_div]
  dsimp only [Function.comp_def]
  rw [hcast (B j), hcast (A j)]
  have hsplit : Finset.Icc 1 (B j) = Finset.Icc 1 (A j) ∪ Finset.Ioc (A j) (B j) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 (A j)) (Finset.Ioc (A j) (B j)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1; simp only [Finset.mem_Ioc] at hx2; omega
  rw [hsplit, Finset.sum_union hdisj]
  ring

private lemma tendsto_innerSum (m : ℕ) (hm : 1 ≤ m) :
    Tendsto (fun j : ℕ => innerSum j m) atTop (𝓝 (L * Real.log 2)) := by
  let A (j : ℕ) : ℕ := (2 ^ j - 1) / m
  let B (j : ℕ) : ℕ := (2 ^ (j + 1) - 1) / m
  have hA_top : Tendsto A atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro C
    refine ⟨C * m + m + 1, fun j hj => ?_⟩
    dsimp [A]
    rw [Nat.le_div_iff_mul_le hm]
    have hpow : j < 2 ^ j := Nat.lt_two_pow_self
    omega
  have herr : Tendsto (fun j => innerSum j m - L * ∑ n ∈ Finset.Ioc (A j) (B j), (1 / (n : ℝ)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun j => 40 / Real.sqrt (A j : ℝ)) ?_ ?_
    · filter_upwards [hA_top.eventually_ge_atTop 1] with j hAj
      rw [Real.norm_eq_abs]
      have hAB : A j ≤ B j :=
        Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (Nat.le_succ j)) 1)
      exact abs_sum_r_div_sub_harmonic (A j) (B j) hAj hAB
    · have hsqrt : Tendsto (fun j => Real.sqrt (A j : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hA_top)
      exact tendsto_const_nhds.div_atTop hsqrt
  have hmain := (tendsto_const_nhds (x := L)).mul (tendsto_harmonic_Ioc m hm)
  dsimp only [A, B] at herr
  simpa only [sub_add_cancel, zero_add] using herr.add hmain

/- Section 3: Convolution F = h * r, Euler product H_sum, and dyadic limit of F(d)/d -/

private def hPP (p k : ℕ) : ℝ :=
  if k = 0 then 1
  else if p = 2 then
    if k = 1 then 1 else if k = 2 then -2 else 0
  else if p % 4 = 1 then
    if k = 1 then 2 / ((p : ℝ) - 2) else if k = 2 then -(p : ℝ) / ((p : ℝ) - 2) else 0
  else
    if k = 2 then -1 else 0

private def h (m : ℕ) : ℝ :=
  if m = 0 then 0
  else ∏ p ∈ m.primeFactors, hPP p (m.factorization p)

private lemma h_zero : h 0 = 0 := by simp [h]
private lemma h_one : h 1 = 1 := by simp [h]

private lemma h_mul_of_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n) :
    h (m * n) = h m * h n := by
  have hmn : m * n ≠ 0 := (Nat.mul_pos hm hn).ne'
  unfold h
  simp only [hmn, hm.ne', hn.ne', ↓reduceIte]
  rw [Nat.primeFactors_mul hm.ne' hn.ne']
  have hdisj : Disjoint m.primeFactors n.primeFactors := hcop.disjoint_primeFactors
  rw [Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hnot : p ∉ n.primeFactors := Finset.disjoint_left.mp hdisj hp
    have hfn : n.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hd =>
        hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hn.ne'⟩)
    rw [Nat.factorization_mul hm.ne' hn.ne', Finsupp.add_apply, hfn, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hnot : p ∉ m.primeFactors := Finset.disjoint_right.mp hdisj hp
    have hfm : m.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hd =>
        hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hm.ne'⟩)
    rw [Nat.factorization_mul hm.ne' hn.ne', Finsupp.add_apply, hfm, zero_add]

private lemma h_prime_pow {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) :
    h (p ^ k) = hPP p k := by
  have hne : p ^ k ≠ 0 := (pow_pos hp.pos k).ne'
  unfold h
  simp only [hne, ↓reduceIte, Nat.primeFactors_pow p (by omega : k ≠ 0), hp.primeFactors,
    Finset.prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]

private lemma F_eq_conv_h_r (d : ℕ) (hd : 1 ≤ d) :
    F d = ∑ m ∈ d.divisors, h m * r (d / m) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases eq_or_ne d 1 with rfl | hd1
    · simp [F_one, h_one, r_one]
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
    let k := d.factorization p
    have hk : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpd
    let b := d / p ^ k
    have hmul : p ^ k * b = d := Nat.mul_div_cancel' (Nat.ordProj_dvd d p)
    have hcop : (p ^ k).Coprime b := (Nat.coprime_ordCompl hp (by omega)).pow_left k
    have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
    have hb_pos : 0 < b := Nat.pos_of_ne_zero fun hb0 => by rw [hb0, mul_zero] at hmul; omega
    have hconv_pk : F (p ^ k) = ∑ m ∈ (p ^ k).divisors, h m * r (p ^ k / m) := by
      rw [Nat.divisors_prime_pow hp, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      have hterm : ∀ i ∈ Finset.range (k + 1),
          h (p ^ i) * r (p ^ k / p ^ i) = hPP p i * r (p ^ (k - i)) := by
        intro i hi
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [Nat.pow_div hik hp.pos]
        rcases eq_or_ne i 0 with rfl | hi0
        · simp [h_one, hPP]
        · rw [h_prime_pow hp (Nat.pos_of_ne_zero hi0)]
      rw [Finset.sum_congr rfl hterm]
      have hsum_cut : ∀ f : ℕ → ℝ, (∀ i, 3 ≤ i → f i = 0) →
          ∑ i ∈ Finset.range (k + 1), f i =
            if k = 1 then f 0 + f 1 else f 0 + f 1 + f 2 := by
        intro f hf
        rcases eq_or_ne k 1 with hk1 | hk1
        · rw [hk1, if_pos rfl]; simp [Finset.sum_range_succ]
        · have hk2 : 2 ≤ k := by omega
          have hsub : Finset.range 3 ⊆ Finset.range (k + 1) := Finset.range_mono (by omega)
          rw [if_neg hk1, ← Finset.sum_subset hsub]
          · simp [Finset.sum_range_succ]
          · intro i _ hi
            rw [Finset.mem_range] at hi
            exact hf i (by omega)
      rw [hsum_cut (fun i => hPP p i * r (p ^ (k - i))) (fun i hi => by
        have : hPP p i = 0 := by unfold hPP; split_ifs <;> first | rfl | omega
        rw [this, zero_mul])]
      by_cases hp2 : p = 2
      · subst hp2
        rcases eq_or_ne k 1 with hk1 | hk1
        · rw [hk1, if_pos rfl, pow_one, F_two]
          have hr2 : r 2 = 1 := by
            have h := r_prime_pow Nat.prime_two 1
            simpa using h
          have hr0 : r (2 ^ 0) = 1 := by simp [r_one]
          rw [show 1 - 1 = 0 by omega, hr2, hr0]
          simp [hPP]
          norm_num
        · have hk2 : 2 ≤ k := by omega
          rw [if_neg hk1]
          simp [F_two_pow_ge_two hk2, hPP, r_prime_pow Nat.prime_two]
          ring
      · by_cases hp1 : p % 4 = 1
        · have hp5 : 5 ≤ p := by have := hp.two_le; omega
          have h2ne : (p : ℝ) - 2 ≠ 0 := by
            have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
            linarith
          have hpp0 : hPP p 0 = 1 := rfl
          have hpp1 : hPP p 1 = 2 / ((p : ℝ) - 2) := by simp [hPP, hp2, hp1]
          have hpp2 : hPP p 2 = -(p : ℝ) / ((p : ℝ) - 2) := by simp [hPP, hp2, hp1]
          rcases eq_or_ne k 1 with hk1 | hk1
          · rw [hk1, if_pos rfl, F_prime_pow_mod4_eq_one hp hp1 (by decide), hpp0, hpp1]
            have hr1 : r (p ^ 1) = 2 := by rw [r_prime_pow hp]; simp [hp2, hp1]; norm_num
            have hr0 : r (p ^ 0) = 1 := by simp [r_one]
            rw [show 1 - 0 = 1 by omega, show 1 - 1 = 0 by omega, hr1, hr0]
            field_simp [h2ne]; ring
          · have hk2 : 2 ≤ k := by omega
            rw [if_neg hk1, F_prime_pow_mod4_eq_one hp hp1 hk, hpp0, hpp1, hpp2]
            rw [show k - 0 = k by omega, r_prime_pow hp, r_prime_pow hp, r_prime_pow hp]
            simp only [hp2, hp1, ↓reduceIte]
            have hk1c : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
            have hk2c : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
              rw [Nat.cast_sub hk2]; norm_num
            rw [hk1c, hk2c]
            field_simp [h2ne]; ring
        · have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
          have hp3 : p % 4 = 3 := by omega
          have hpp0 : hPP p 0 = 1 := rfl
          have hpp1 : hPP p 1 = 0 := by simp [hPP, hp2, hp1]
          have hpp2 : hPP p 2 = -1 := by simp [hPP, hp2, hp1]
          rcases eq_or_ne k 1 with hk1 | hk1
          · rw [hk1, if_pos rfl, F_prime_pow_mod4_eq_three hp hp3 (by decide), hpp0, hpp1]
            have hr1 : r (p ^ 1) = 0 := by rw [r_prime_pow hp]; simp [hp2, hp1]
            rw [show 1 - 0 = 1 by omega, hr1]; ring
          · have hk2 : 2 ≤ k := by omega
            rw [if_neg hk1, F_prime_pow_mod4_eq_three hp hp3 hk, hpp0, hpp1, hpp2]
            rw [show k - 0 = k by omega, r_prime_pow hp, r_prime_pow hp, r_prime_pow hp]
            simp only [hp2, hp1, ↓reduceIte]
            have hpar : (k - 2) % 2 = k % 2 := by omega
            rw [hpar]
            split_ifs <;> ring
    have hconv_b : F b = ∑ m ∈ b.divisors, h m * r (b / m) := by
      rcases eq_or_ne b 1 with hb1 | hb1
      · rw [hb1]; simp [F_one, h_one, r_one]
      · have hb_lt : b < d := by
          have hpk1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
          calc b = 1 * b := (one_mul b).symm
            _ < p ^ k * b := Nat.mul_lt_mul_of_pos_right hpk1 hb_pos
            _ = d := hmul
        exact ih b hb_lt hb_pos
    rw [← hmul, F_mul_of_coprime hpk_pos hb_pos hcop, hconv_pk, hconv_b, Finset.sum_mul_sum,
      ← Finset.sum_product']
    refine Finset.sum_bij (fun q _ => q.1 * q.2) ?_ ?_ ?_ ?_
    · intro q hq
      rw [Finset.mem_product] at hq
      rw [Nat.divisors_mul]
      exact Finset.mul_mem_mul hq.1 hq.2
    · intro q1 hq1 q2 hq2 heq
      rw [Finset.mem_product] at hq1 hq2
      have h1 := Nat.dvd_of_mem_divisors hq1.1
      have h2 := Nat.dvd_of_mem_divisors hq1.2
      have h3 := Nat.dvd_of_mem_divisors hq2.1
      have h4 := Nat.dvd_of_mem_divisors hq2.2
      have hc1 : q1.1.Coprime q2.2 := hcop.coprime_dvd_left h1 |>.coprime_dvd_right h4
      have hc2 : q2.1.Coprime q1.2 := hcop.coprime_dvd_left h3 |>.coprime_dvd_right h2
      have heq1 : q1.1 = q2.1 := Nat.dvd_antisymm
        (hc1.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right q1.1 q1.2))
        (hc2.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right q2.1 q2.2))
      have heq2 : q1.2 = q2.2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hq1.1) (heq1 ▸ heq)
      exact Prod.ext heq1 heq2
    · intro m hm
      rw [Nat.divisors_mul, Finset.mem_mul] at hm
      obtain ⟨a, ha, c, hc, rfl⟩ := hm
      exact ⟨(a, c), Finset.mem_product.mpr ⟨ha, hc⟩, rfl⟩
    · intro q hq
      rw [Finset.mem_product] at hq
      have h1 := Nat.dvd_of_mem_divisors hq.1
      have h2 := Nat.dvd_of_mem_divisors hq.2
      have hq1p : 0 < q.1 := Nat.pos_of_mem_divisors hq.1
      have hq2p : 0 < q.2 := Nat.pos_of_mem_divisors hq.2
      have hcopq : q.1.Coprime q.2 := hcop.coprime_dvd_left h1 |>.coprime_dvd_right h2
      have hdiv : p ^ k * b / (q.1 * q.2) = (p ^ k / q.1) * (b / q.2) := by
        obtain ⟨u, hu⟩ := h1
        obtain ⟨v, hv⟩ := h2
        rw [hu, hv]
        have hrew : q.1 * u * (q.2 * v) = (q.1 * q.2) * (u * v) := by ring
        rw [hrew, Nat.mul_div_cancel_left _ (Nat.mul_pos hq1p hq2p),
          Nat.mul_div_cancel_left _ hq1p, Nat.mul_div_cancel_left _ hq2p]
      have hcopd : (p ^ k / q.1).Coprime (b / q.2) :=
        hcop.coprime_dvd_left (Nat.div_dvd_of_dvd h1) |>.coprime_dvd_right (Nat.div_dvd_of_dvd h2)
      rw [h_mul_of_coprime hq1p hq2p hcopq, hdiv, r_mul_of_coprime hcopd]
      ring

private def smooth2 (P : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 (∏ p ∈ P, p ^ 2)).filter fun m =>
    (∀ p ∈ m.primeFactors, p ∈ P) ∧ (∀ p ∈ m.primeFactors, m.factorization p ≤ 2)

private lemma smooth2_empty : smooth2 ∅ = {1} := by
  ext m
  simp only [smooth2, Finset.prod_empty, Finset.mem_filter, Finset.mem_Icc,
    Finset.notMem_empty, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, _⟩; omega
  · rintro rfl; simp

private lemma smooth2_insert {p : ℕ} {P : Finset ℕ} (hp : p.Prime) (hpP : p ∉ P)
    (hP : ∀ q ∈ P, q.Prime) :
    smooth2 (insert p P) =
      smooth2 P ∪ (smooth2 P).image (p * ·) ∪ (smooth2 P).image (p ^ 2 * ·) := by
  ext m
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · intro hm
    simp only [smooth2, Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨hm1, _⟩, hsupp, hexp⟩ := hm
    let e := m.factorization p
    have he2 : e ≤ 2 := by
      by_cases hpd : p ∣ m
      · exact hexp p (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩)
      · rw [show e = 0 from Nat.factorization_eq_zero_of_not_dvd hpd]; omega
    let m' := m / p ^ e
    have hmul : p ^ e * m' = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
    have hcop : (p ^ e).Coprime m' := (Nat.coprime_ordCompl hp (by omega)).pow_left e
    have hm'1 : 1 ≤ m' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega
    have hm'_notp : ¬ p ∣ m' := Nat.not_dvd_ordCompl hp (by omega)
    have hm'_supp : ∀ q ∈ m'.primeFactors, q ∈ P := by
      intro q hq
      have hqm : q ∈ m.primeFactors := by
        rw [Nat.mem_primeFactors] at hq ⊢
        exact ⟨hq.1, hq.2.1.trans (hmul ▸ dvd_mul_left m' (p ^ e)), by omega⟩
      have hqp : q ≠ p := fun h => hm'_notp (h ▸ Nat.dvd_of_mem_primeFactors hq)
      exact (Finset.mem_insert.mp (hsupp q hqm)).resolve_left hqp
    have hm'_exp : ∀ q ∈ m'.primeFactors, m'.factorization q ≤ 2 := by
      intro q hq
      have hqm : q ∈ m.primeFactors := by
        rw [Nat.mem_primeFactors] at hq ⊢
        exact ⟨hq.1, hq.2.1.trans (hmul ▸ dvd_mul_left m' (p ^ e)), by omega⟩
      have hle : m'.factorization q ≤ m.factorization q :=
        Nat.factorization_le_iff_dvd (Nat.ne_of_gt hm'1) (by omega) |>.mpr (hmul ▸ dvd_mul_left m' (p ^ e)) q
      exact hle.trans (hexp q hqm)
    have hm'_le : m' ≤ ∏ q ∈ P, q ^ 2 := by
      have hprod := Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hm'1)
      rw [← hprod, Finsupp.prod]
      have hsub : m'.factorization.support ⊆ P := by
        intro q hq
        rw [Nat.support_factorization] at hq
        exact hm'_supp q hq
      calc ∏ q ∈ m'.factorization.support, q ^ m'.factorization q
          ≤ ∏ q ∈ m'.factorization.support, q ^ 2 := by
            refine Finset.prod_le_prod' fun q hq => ?_
            rw [Nat.support_factorization] at hq
            exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hq).pos (hm'_exp q hq)
        _ ≤ ∏ q ∈ P, q ^ 2 := by
            refine Finset.prod_le_prod_of_subset_of_one_le' hsub fun q hq _ => ?_
            exact Nat.one_le_pow 2 q (hP q hq).pos
    have hm'_mem : m' ∈ smooth2 P :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm'1, hm'_le⟩, hm'_supp, hm'_exp⟩
    have he_cases : e = 0 ∨ e = 1 ∨ e = 2 := by omega
    rcases he_cases with he | he | he
    · left; left; rw [he, pow_zero, one_mul] at hmul; exact hmul ▸ hm'_mem
    · left; right; rw [he, pow_one] at hmul; exact ⟨m', hm'_mem, hmul⟩
    · right; rw [he] at hmul; exact ⟨m', hm'_mem, hmul⟩
  · have hmem_of_e : ∀ e ≤ 2, ∀ m' ∈ smooth2 P, p ^ e * m' ∈ smooth2 (insert p P) := by
      intro e he m' hm'
      simp only [smooth2, Finset.mem_filter, Finset.mem_Icc] at hm' ⊢
      obtain ⟨⟨hm'1, hm'le⟩, hsupp, hexp⟩ := hm'
      have hnotp : ¬ p ∣ m' := fun hd =>
        hpP (hsupp p (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩))
      have hpos : 1 ≤ p ^ e * m' := Nat.mul_pos (pow_pos hp.pos e) hm'1
      have hle : p ^ e * m' ≤ ∏ q ∈ insert p P, q ^ 2 := by
        rw [Finset.prod_insert hpP]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right hp.pos he) hm'le
      refine ⟨⟨hpos, hle⟩, ?_, ?_⟩
      · intro q hq
        rw [Nat.primeFactors_mul (pow_pos hp.pos e).ne' (by omega), Finset.mem_union] at hq
        rcases hq with hq | hq
        · have hqp : q = p :=
            (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) hp).mp
              ((Nat.prime_of_mem_primeFactors hq).dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hq))
          exact hqp ▸ Finset.mem_insert_self p P
        · exact Finset.mem_insert_of_mem (hsupp q hq)
      · intro q hq
        rw [Nat.factorization_mul (pow_pos hp.pos e).ne' (by omega), Finsupp.add_apply,
          hp.factorization_pow, Finsupp.single_apply]
        by_cases hqp : p = q
        · subst hqp
          rw [if_pos rfl, Nat.factorization_eq_zero_of_not_dvd hnotp, add_zero]
          exact he
        · rw [if_neg hqp, zero_add]
          have hqm' : q ∈ m'.primeFactors := by
            rw [Nat.primeFactors_mul (pow_pos hp.pos e).ne' (by omega), Finset.mem_union] at hq
            refine hq.resolve_left fun h => hqp ?_
            exact ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors h) hp).mp
              ((Nat.prime_of_mem_primeFactors h).dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors h))).symm
          exact hexp q hqm'
    rintro ((h | ⟨m', hm', rfl⟩) | ⟨m', hm', rfl⟩)
    · simpa using hmem_of_e 0 (by decide) m h
    · simpa using hmem_of_e 1 (by decide) m' hm'
    · exact hmem_of_e 2 (by decide) m' hm'

private lemma smooth2_mul_prod (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime)
    (g : ℕ → ℝ) (hg1 : g 1 = 1)
    (hgmul : ∀ a b, 0 < a → 0 < b → a.Coprime b → g (a * b) = g a * g b) :
    ∑ m ∈ smooth2 P, g m = ∏ p ∈ P, (1 + g p + g (p ^ 2)) := by
  induction P using Finset.induction_on with
  | empty => simp [smooth2_empty, hg1]
  | @insert p P hpP ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p P)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hnotp : ∀ m ∈ smooth2 P, ¬ p ∣ m := fun m hm hd => by
      simp only [smooth2, Finset.mem_filter, Finset.mem_Icc] at hm
      exact hpP (hm.2.1 p (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩))
    have hd01 : Disjoint (smooth2 P) ((smooth2 P).image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      obtain ⟨m', _, rfl⟩ := Finset.mem_image.mp hm2
      exact hnotp _ hm1 (dvd_mul_right p m')
    have hd02 : Disjoint (smooth2 P) ((smooth2 P).image (p ^ 2 * ·)) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      obtain ⟨m', _, rfl⟩ := Finset.mem_image.mp hm2
      exact hnotp _ hm1 ((dvd_pow_self p (by decide)).trans (dvd_mul_right (p ^ 2) m'))
    have hd12 : Disjoint ((smooth2 P).image (p * ·)) ((smooth2 P).image (p ^ 2 * ·)) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      obtain ⟨m1, hm1', rfl⟩ := Finset.mem_image.mp hm1
      obtain ⟨m2, _, heq⟩ := Finset.mem_image.mp hm2
      have hdiv : p * m2 = m1 := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [sq, mul_assoc] at heq; exact heq)
      exact hnotp m1 hm1' (hdiv ▸ dvd_mul_right p m2)
    rw [smooth2_insert hp hpP hP', Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
      Finset.sum_union hd01]
    have hsum1 : ∑ m ∈ (smooth2 P).image (p * ·), g m = g p * ∑ m ∈ smooth2 P, g m := by
      rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      exact hgmul p m hp.pos hm1 (hp.coprime_iff_not_dvd.mpr (hnotp m hm))
    have hsum2 : ∑ m ∈ (smooth2 P).image (p ^ 2 * ·), g m = g (p ^ 2) * ∑ m ∈ smooth2 P, g m := by
      rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) h),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      exact hgmul (p ^ 2) m (pow_pos hp.pos 2) hm1 ((hp.coprime_iff_not_dvd.mpr (hnotp m hm)).pow_left 2)
    rw [hsum1, hsum2, ih hP', Finset.prod_insert hpP]
    ring

private lemma h_abs_div_summable : Summable (fun m : ℕ => |h m| / (m : ℝ)) := by
  have hsq : Summable (fun n : ℕ => (5 : ℝ) / (n : ℝ) ^ 2) := by
    have := (Real.summable_nat_rpow_inv (p := 2)).mpr (by norm_num)
    refine (this.mul_left 5).congr fun n => ?_
    rw [Real.rpow_two, div_eq_mul_inv]
  let C : ℝ := 2 * Real.exp (∑' n : ℕ, (5 : ℝ) / (n : ℝ) ^ 2)
  refine summable_of_sum_range_le (c := C) (fun m => by positivity) (fun N => ?_)
  let P := (Finset.Icc 2 N).filter Nat.Prime
  have hP : ∀ q ∈ P, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2
  have hsub : ∀ m ∈ Finset.range N, |h m| / (m : ℝ) ≠ 0 → m ∈ smooth2 P := by
    intro m hm hne
    have hm0 : m ≠ 0 := by intro h0; subst h0; simp [h_zero] at hne
    have hmN : m ≤ N := (Finset.mem_range.mp hm).le
    have hsupp : ∀ q ∈ m.primeFactors, q ∈ P := fun q hq =>
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨(Nat.prime_of_mem_primeFactors hq).two_le,
         (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)).trans hmN⟩,
        Nat.prime_of_mem_primeFactors hq⟩
    have hexp : ∀ q ∈ m.primeFactors, m.factorization q ≤ 2 := by
      intro q hq
      by_contra hgt
      have hq0 : hPP q (m.factorization q) = 0 := by unfold hPP; split_ifs <;> first | rfl | omega
      have hhm0 : h m = 0 := by
        unfold h; rw [if_neg hm0]
        exact Finset.prod_eq_zero hq hq0
      exact hne (by simp [hhm0])
    have hmle : m ≤ ∏ q ∈ P, q ^ 2 := by
      have hprod := Nat.prod_factorization_pow_eq_self hm0
      rw [← hprod, Finsupp.prod]
      have hs : m.factorization.support ⊆ P := fun q hq => by
        rw [Nat.support_factorization] at hq; exact hsupp q hq
      calc ∏ q ∈ m.factorization.support, q ^ m.factorization q
          ≤ ∏ q ∈ m.factorization.support, q ^ 2 := by
            refine Finset.prod_le_prod' fun q hq => ?_
            rw [Nat.support_factorization] at hq
            exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hq).pos (hexp q hq)
        _ ≤ ∏ q ∈ P, q ^ 2 :=
            Finset.prod_le_prod_of_subset_of_one_le' hs fun q hq _ =>
              Nat.one_le_pow 2 q (hP q hq).pos
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hmle⟩, hsupp, hexp⟩
  have hle_smooth : ∑ m ∈ Finset.range N, |h m| / (m : ℝ) ≤ ∑ m ∈ smooth2 P, |h m| / (m : ℝ) := by
    rw [← Finset.sum_filter_ne_zero]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro m hm
    rw [Finset.mem_filter] at hm
    exact hsub m hm.1 hm.2
  have hprod_eq := smooth2_mul_prod P hP (fun m => |h m| / (m : ℝ))
    (by simp [h_one])
    (fun a b ha hb hcop => by
      rw [h_mul_of_coprime ha hb hcop, abs_mul, Nat.cast_mul]; ring)
  rw [hprod_eq] at hle_smooth
  have hfactor : ∀ p ∈ P, 1 + |h p| / (p : ℝ) + |h (p ^ 2)| / ((p ^ 2 : ℕ) : ℝ) ≤
      (if p = 2 then 2 else Real.exp (5 / (p : ℝ) ^ 2)) := by
    intro p hp
    have hpr : p.Prime := hP p hp
    rw [show h p = h (p ^ 1) by simp, h_prime_pow hpr (by decide), h_prime_pow hpr (by decide)]
    by_cases hp2 : p = 2
    · subst hp2
      simp only [↓reduceIte, hPP]
      norm_num
    · simp only [hp2, ↓reduceIte]
      have hterm : 1 + |hPP p 1| / (p : ℝ) + |hPP p 2| / ((p ^ 2 : ℕ) : ℝ) ≤
          1 + 5 / (p : ℝ) ^ 2 := by
        by_cases hp1 : p % 4 = 1
        · have hp5 : 5 ≤ p := by have := hpr.two_le; omega
          have hp5r : (5 : ℝ) ≤ p := by exact_mod_cast hp5
          have hp2pos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
          have hpp1 : hPP p 1 = 2 / ((p : ℝ) - 2) := by simp [hPP, hp2, hp1]
          have hpp2 : hPP p 2 = -(p : ℝ) / ((p : ℝ) - 2) := by simp [hPP, hp2, hp1]
          rw [hpp1, hpp2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hp2pos,
            abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < p), abs_of_pos hp2pos]
          push_cast
          have h1 : 2 / ((p : ℝ) - 2) / (p : ℝ) + (p : ℝ) / ((p : ℝ) - 2) / (p : ℝ) ^ 2 =
              3 / ((p : ℝ) * ((p : ℝ) - 2)) := by
            field_simp [hp2pos.ne', (show (p : ℝ) ≠ 0 by positivity)]; ring
          rw [add_assoc, h1]
          have h2 : 3 / ((p : ℝ) * ((p : ℝ) - 2)) ≤ 5 / (p : ℝ) ^ 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          linarith
        · have hpp1 : hPP p 1 = 0 := by simp [hPP, hp2, hp1]
          have hpp2 : hPP p 2 = -1 := by simp [hPP, hp2, hp1]
          rw [hpp1, hpp2]
          simp only [abs_zero, zero_div, add_zero, abs_neg, abs_one]
          push_cast
          have : (1 : ℝ) / (p : ℝ) ^ 2 ≤ 5 / (p : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (by norm_num) (by positivity)
          linarith
      exact hterm.trans (Real.add_one_le_exp (5 / (p : ℝ) ^ 2) |>.trans_eq' (by ring))
  have hprod_le : ∏ p ∈ P, (1 + |h p| / (p : ℝ) + |h (p ^ 2)| / ((p ^ 2 : ℕ) : ℝ)) ≤
      ∏ p ∈ P, (if p = 2 then (2 : ℝ) else Real.exp (5 / (p : ℝ) ^ 2)) :=
    Finset.prod_le_prod (fun p _ => by positivity) hfactor
  have hbound : ∏ p ∈ P, (if p = 2 then (2 : ℝ) else Real.exp (5 / (p : ℝ) ^ 2)) ≤ C := by
    have hsplit : ∏ p ∈ P, (if p = 2 then (2 : ℝ) else Real.exp (5 / (p : ℝ) ^ 2)) ≤
        2 * ∏ p ∈ P, Real.exp (5 / (p : ℝ) ^ 2) := by
      by_cases h2 : 2 ∈ P
      · rw [← Finset.mul_prod_erase P _ h2, if_pos rfl]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have heq : ∏ p ∈ P.erase 2, (if p = 2 then (2 : ℝ) else Real.exp (5 / (p : ℝ) ^ 2)) =
            ∏ p ∈ P.erase 2, Real.exp (5 / (p : ℝ) ^ 2) :=
          Finset.prod_congr rfl fun p hp => if_neg (Finset.mem_erase.mp hp).1
        rw [heq, ← Finset.mul_prod_erase P (fun p => Real.exp (5 / (p : ℝ) ^ 2)) h2]
        have hpos : 0 ≤ ∏ p ∈ P.erase 2, Real.exp (5 / (p : ℝ) ^ 2) :=
          Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
        have hge1 : 1 ≤ Real.exp (5 / (2 : ℝ) ^ 2) := Real.one_le_exp (by positivity)
        nlinarith
      · have heq : ∏ p ∈ P, (if p = 2 then (2 : ℝ) else Real.exp (5 / (p : ℝ) ^ 2)) =
            ∏ p ∈ P, Real.exp (5 / (p : ℝ) ^ 2) :=
          Finset.prod_congr rfl fun p hp => if_neg (fun (hp2 : p = 2) => h2 (hp2 ▸ hp))
        rw [heq]
        have hpos : 0 ≤ ∏ p ∈ P, Real.exp (5 / (p : ℝ) ^ 2) :=
          Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
        linarith
    refine hsplit.trans ?_
    rw [← Real.exp_sum]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    exact hsq.sum_le_tsum P (fun n _ => by positivity)
  exact hle_smooth.trans (hprod_le.trans hbound)

private lemma h_div_summable : Summable (fun m : ℕ => h m / (m : ℝ)) := by
  refine Summable.of_norm ?_
  exact h_abs_div_summable.congr fun m => by
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]

private noncomputable def H_sum : ℝ := ∑' m : ℕ, h m / (m : ℝ)

private def cErr (p : ℕ) : ℝ :=
  if p = 2 then 1
  else if p % 4 = 1 then (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2
  else (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1)

private def C_err (N : ℕ) : ℝ :=
  ∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime, cErr p

private lemma cErr_inv_eq (p : ℕ) (hp : p.Prime) :
    (cErr p)⁻¹ = 1 + h p / (p : ℝ) + h (p ^ 2) / ((p ^ 2 : ℕ) : ℝ) := by
  rw [show h p = h (p ^ 1) by simp, h_prime_pow hp (by decide), h_prime_pow hp (by decide)]
  by_cases hp2 : p = 2
  · subst hp2; simp [cErr, hPP]; norm_num
  · by_cases hp1 : p % 4 = 1
    · have hp5 : 5 ≤ p := by have := hp.two_le; omega
      have hp5r : (5 : ℝ) ≤ p := by exact_mod_cast hp5
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1n : (p : ℝ) - 1 ≠ 0 := by linarith
      have hp2n : (p : ℝ) - 2 ≠ 0 := by linarith
      simp only [cErr, hPP, hp2, hp1, ↓reduceIte]
      push_cast
      field_simp [hp0, hp1n, hp2n]
      ring
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp21 : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      simp only [cErr, hPP, hp2, hp1, ↓reduceIte]
      push_cast
      field_simp [hp0, hp21]
      ring

private lemma tendsto_C_err_inv : Tendsto (fun N => (C_err N)⁻¹) atTop (𝓝 H_sum) := by
  have htsum : Tendsto (fun N => ∑ m ∈ Finset.range (N + 1), h m / (m : ℝ)) atTop (𝓝 H_sum) :=
    h_div_summable.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have htail : Tendsto (fun N => ∑' m, if N < m then |h m| / (m : ℝ) else 0) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N => (∑' m, |h m| / (m : ℝ)) - ∑ m ∈ Finset.range (N + 1), |h m| / (m : ℝ))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ∑' m, |h m| / (m : ℝ))).sub
        (h_abs_div_summable.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    refine h1.congr fun N => ?_
    have hsplit := h_abs_div_summable.sum_add_tsum_nat_add (N + 1)
    have hite : (∑' m, if N < m then |h m| / (m : ℝ) else 0) =
        ∑' k, |h (k + (N + 1))| / ((k + (N + 1) : ℕ) : ℝ) := by
      have hsum_ite : Summable (fun m => if N < m then |h m| / (m : ℝ) else 0) :=
        h_abs_div_summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
          (fun m => by
            split_ifs
            · exact le_rfl
            · positivity)
      rw [← hsum_ite.sum_add_tsum_nat_add (N + 1)]
      have hz : ∑ i ∈ Finset.range (N + 1), (if N < i then |h i| / (i : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => if_neg (by have := Finset.mem_range.mp hi; omega)
      rw [hz, zero_add]
      refine tsum_congr fun k => if_pos (by omega)
    rw [hite]
    linarith
  have hdiff : Tendsto (fun N => (C_err N)⁻¹ - ∑ m ∈ Finset.range (N + 1), h m / (m : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ htail
    filter_upwards with N
    rw [Real.norm_eq_abs]
    let P := (Finset.Icc 2 N).filter Nat.Prime
    have hP : ∀ q ∈ P, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2
    have hCinv : (C_err N)⁻¹ = ∑ m ∈ smooth2 P, h m / (m : ℝ) := by
      unfold C_err
      rw [← Finset.prod_inv_distrib]
      have heq : ∏ p ∈ P, (cErr p)⁻¹ = ∏ p ∈ P, (1 + h p / (p : ℝ) + h (p ^ 2) / ((p ^ 2 : ℕ) : ℝ)) :=
        Finset.prod_congr rfl fun p hp => cErr_inv_eq p (hP p hp)
      rw [heq]
      exact (smooth2_mul_prod P hP (fun m => h m / (m : ℝ)) (by simp [h_one])
        (fun a b ha hb hcop => by rw [h_mul_of_coprime ha hb hcop, Nat.cast_mul]; ring)).symm
    rw [hCinv]
    let R_nz := (Finset.range (N + 1)).filter fun m => h m / (m : ℝ) ≠ 0
    have hsub : R_nz ⊆ smooth2 P := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_range] at hm
      have hm0 : m ≠ 0 := by intro h0; subst h0; simp [h_zero] at hm
      have hsupp : ∀ q ∈ m.primeFactors, q ∈ P := fun q hq =>
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨(Nat.prime_of_mem_primeFactors hq).two_le,
           (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)).trans (by omega)⟩,
          Nat.prime_of_mem_primeFactors hq⟩
      have hexp : ∀ q ∈ m.primeFactors, m.factorization q ≤ 2 := by
        intro q hq
        by_contra hgt
        have hq0 : hPP q (m.factorization q) = 0 := by unfold hPP; split_ifs <;> first | rfl | omega
        have hhm0 : h m = 0 := by
          unfold h; rw [if_neg hm0]; exact Finset.prod_eq_zero hq hq0
        exact hm.2 (by simp [hhm0])
      have hmle : m ≤ ∏ q ∈ P, q ^ 2 := by
        have hprod := Nat.prod_factorization_pow_eq_self hm0
        rw [← hprod, Finsupp.prod]
        have hs : m.factorization.support ⊆ P := fun q hq => by
          rw [Nat.support_factorization] at hq; exact hsupp q hq
        calc ∏ q ∈ m.factorization.support, q ^ m.factorization q
            ≤ ∏ q ∈ m.factorization.support, q ^ 2 := by
              refine Finset.prod_le_prod' fun q hq => ?_
              rw [Nat.support_factorization] at hq
              exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hq).pos (hexp q hq)
          _ ≤ ∏ q ∈ P, q ^ 2 :=
              Finset.prod_le_prod_of_subset_of_one_le' hs fun q hq _ =>
                Nat.one_le_pow 2 q (hP q hq).pos
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hmle⟩, hsupp, hexp⟩
    have hsumR : ∑ m ∈ Finset.range (N + 1), h m / (m : ℝ) = ∑ m ∈ R_nz, h m / (m : ℝ) :=
      (Finset.sum_filter_ne_zero _).symm
    rw [hsumR, ← Finset.sum_sdiff hsub, add_sub_cancel_right]
    calc |∑ m ∈ smooth2 P \ R_nz, h m / (m : ℝ)|
        ≤ ∑ m ∈ smooth2 P \ R_nz, |h m / (m : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ smooth2 P \ R_nz, (if N < m then |h m| / (m : ℝ) else 0) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [Finset.mem_sdiff] at hm
          rw [abs_div, Nat.abs_cast]
          by_cases hgt : N < m
          · rw [if_pos hgt]
          · rw [if_neg hgt]
            have h0 : h m / (m : ℝ) = 0 := by
              by_contra hne
              exact hm.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩)
            have hhm0 : h m = 0 := by
              have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm.1).1).1
              have hmne : (m : ℝ) ≠ 0 := by positivity
              exact (div_eq_zero_iff.mp h0).resolve_right hmne
            simp [hhm0]
      _ ≤ ∑' m, if N < m then |h m| / (m : ℝ) else 0 := by
          have hsum_ite : Summable (fun m => if N < m then |h m| / (m : ℝ) else 0) :=
            h_abs_div_summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
              (fun m => by
                split_ifs
                · exact le_rfl
                · positivity)
          exact hsum_ite.sum_le_tsum _ (fun m _ => by split_ifs <;> positivity)
  simpa only [sub_add_cancel, zero_add] using hdiff.add htsum

private lemma H_sum_pos : 0 < H_sum := by
  have hbound : ∀ N, (0 : ℝ) < (C_err N)⁻¹ ∧
      Real.exp (-∑' n : ℕ, (4 : ℝ) / ((n : ℝ) + 1) ^ 2) ≤ (C_err N)⁻¹ := by
    intro N
    have hsq : Summable (fun n : ℕ => (4 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
      have h := (Real.summable_nat_rpow_inv (p := 2)).mpr (by norm_num)
      refine ((h.comp_injective Nat.succ_injective).mul_left 4).congr fun n => ?_
      dsimp only [Function.comp_def]; push_cast; rw [Real.rpow_two, div_eq_mul_inv]
    let P := (Finset.Icc 2 N).filter Nat.Prime
    have hP : ∀ q ∈ P, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2
    have hpos : ∀ p ∈ P, 0 < (cErr p)⁻¹ := fun p hp => by
      have hpr := hP p hp
      unfold cErr
      split_ifs with hp2 hp1
      · norm_num
      · have hp5 : 5 ≤ p := by have := hpr.two_le; omega
        have hp5r : (5 : ℝ) ≤ p := by exact_mod_cast hp5
        have : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2 :=
          div_pos (mul_pos (by linarith) (by linarith)) (sq_pos_of_pos (by linarith))
        exact inv_pos.mpr this
      · have hp3 : 3 ≤ p := by have := hpr.two_le; omega
        have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
        have : (0 : ℝ) < (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1) :=
          div_pos (by positivity) (by nlinarith)
        exact inv_pos.mpr this
    have hlow : ∀ p ∈ P, Real.exp (-((4 : ℝ) / ((p : ℝ) + 1) ^ 2)) ≤ (cErr p)⁻¹ := by
      intro p hp
      have hpr := hP p hp
      unfold cErr
      split_ifs with hp2 hp1
      · rw [inv_one]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      · have hp5 : 5 ≤ p := by have := hpr.two_le; omega
        have hp5r : (5 : ℝ) ≤ p := by exact_mod_cast hp5
        have hge1 : 1 ≤ ((p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2)⁻¹ := by
          rw [inv_div, one_le_div (by nlinarith)]
          nlinarith
        exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))).trans hge1
      · have hp3 : 3 ≤ p := by have := hpr.two_le; omega
        have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
        have hval : ((p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1))⁻¹ = 1 - 1 / (p : ℝ) ^ 2 := by
          have hp0 : (p : ℝ) ≠ 0 := by linarith
          field_simp [hp0]
        rw [hval]
        have hpos1 : (0 : ℝ) < 1 - 1 / (p : ℝ) ^ 2 := by
          have : (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 9 :=
            one_div_le_one_div_of_le (by norm_num) (by nlinarith)
          linarith
        have hlog : -((4 : ℝ) / ((p : ℝ) + 1) ^ 2) ≤ Real.log (1 - 1 / (p : ℝ) ^ 2) := by
          have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos1)
          rw [Real.log_inv] at h1
          have hinv : (1 - 1 / (p : ℝ) ^ 2)⁻¹ - 1 = 1 / ((p : ℝ) ^ 2 - 1) := by
            have hne : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
            have hp0 : (p : ℝ) ≠ 0 := by linarith
            field_simp [hp0, hne]; ring
          rw [hinv] at h1
          have hcmp : 1 / ((p : ℝ) ^ 2 - 1) ≤ 4 / ((p : ℝ) + 1) ^ 2 := by
            rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
            nlinarith
          linarith
        calc Real.exp (-((4 : ℝ) / ((p : ℝ) + 1) ^ 2))
            ≤ Real.exp (Real.log (1 - 1 / (p : ℝ) ^ 2)) := Real.exp_le_exp.mpr hlog
          _ = 1 - 1 / (p : ℝ) ^ 2 := Real.exp_log hpos1
    unfold C_err
    rw [← Finset.prod_inv_distrib]
    refine ⟨Finset.prod_pos hpos, ?_⟩
    calc Real.exp (-∑' n : ℕ, (4 : ℝ) / ((n : ℝ) + 1) ^ 2)
        ≤ Real.exp (-∑ p ∈ P, (4 : ℝ) / ((p : ℝ) + 1) ^ 2) := by
          refine Real.exp_le_exp.mpr (neg_le_neg ?_)
          exact hsq.sum_le_tsum P (fun n _ => by positivity)
      _ = ∏ p ∈ P, Real.exp (-((4 : ℝ) / ((p : ℝ) + 1) ^ 2)) := by
          rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
      _ ≤ ∏ p ∈ P, (cErr p)⁻¹ := Finset.prod_le_prod (fun p _ => (Real.exp_pos _).le) hlow
  have hge := ge_of_tendsto tendsto_C_err_inv (Filter.Eventually.of_forall fun N => (hbound N).2)
  exact lt_of_lt_of_le (Real.exp_pos _) hge

private lemma tendsto_C_err : Tendsto C_err atTop (𝓝 H_sum⁻¹) := by
  have h := tendsto_C_err_inv.inv₀ H_sum_pos.ne'
  simpa using h

private lemma dyadic_F_eq_sum_inner (j : ℕ) :
    ∑ d ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), F d / (d : ℝ) =
      ∑ m ∈ Finset.Icc 1 (2 ^ (j + 1) - 1), (h m / (m : ℝ)) * innerSum j m := by
  have hlhs : ∑ d ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), F d / (d : ℝ) =
      ∑ d ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), ∑ m ∈ d.divisors, (h m / (m : ℝ)) * (r (d / m) / ((d / m : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Nat.one_le_pow j 2 (by decide)).trans (Finset.mem_Ico.mp hd).1
    rw [F_eq_conv_h_r d hd1, Finset.sum_div]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmd : m ∣ d := Nat.dvd_of_mem_divisors hm
    have hmul : ((m : ℝ) * ((d / m : ℕ) : ℝ)) = (d : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hmd
    rw [← hmul]
    ring
  rw [hlhs, Finset.sum_sigma']
  unfold innerSum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun s _ => ⟨s.2, s.1 / s.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro s hs
    rw [Finset.mem_sigma] at hs ⊢
    have hsI : 2 ^ j ≤ s.1 ∧ s.1 < 2 ^ (j + 1) := Finset.mem_Ico.mp hs.1
    have hpow1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
    have hmd : s.2 ∣ s.1 := Nat.dvd_of_mem_divisors hs.2
    have hmpos : 1 ≤ s.2 := Nat.pos_of_mem_divisors hs.2
    have hmle : s.2 ≤ 2 ^ (j + 1) - 1 := (Nat.le_of_dvd (by omega) hmd).trans (by omega)
    have hmul : s.2 * (s.1 / s.2) = s.1 := Nat.mul_div_cancel' hmd
    refine ⟨Finset.mem_Icc.mpr ⟨hmpos, hmle⟩, Finset.mem_Ioc.mpr ⟨?_, ?_⟩⟩
    · rw [Nat.div_lt_iff_lt_mul hmpos]
      rw [mul_comm, hmul]; omega
    · rw [Nat.le_div_iff_mul_le hmpos]
      rw [mul_comm, hmul]; omega
  · intro s1 hs1 s2 hs2 heq
    rw [Finset.mem_sigma] at hs1 hs2
    have h2 : s1.2 = s2.2 := congrArg Sigma.fst heq
    have hq : s1.1 / s1.2 = s2.1 / s2.2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    have h1 : s1.1 = s2.1 := by
      rw [← Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hs1.2),
          ← Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hs2.2), hq, h2]
    exact Sigma.ext h1 (heq_of_eq h2)
  · intro t ht
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc] at ht
    have hmpos : 1 ≤ t.1 := ht.1.1
    have hlo : 2 ^ j ≤ t.1 * t.2 := by
      have := (Nat.div_lt_iff_lt_mul hmpos).mp ht.2.1
      have hpow1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
      rw [mul_comm]; omega
    have hhi : t.1 * t.2 < 2 ^ (j + 1) := by
      have := (Nat.le_div_iff_mul_le hmpos).mp ht.2.2
      have hpow2 : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow (j + 1) 2 (by decide)
      rw [mul_comm]; omega
    refine ⟨⟨t.1 * t.2, t.1⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, Finset.mem_Ico, Nat.mem_divisors]
      exact ⟨⟨hlo, hhi⟩, dvd_mul_right t.1 t.2, Nat.ne_of_gt ((Nat.one_le_pow j 2 (by decide)).trans hlo)⟩
    · exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left t.2 hmpos))

private lemma tendsto_dyadic_F :
    Tendsto (fun j : ℕ => ∑ d ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), F d / (d : ℝ))
      atTop (𝓝 (H_sum * (L * Real.log 2))) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C_T : ℝ := 2 * (L + 10)
  have hCT_pos : 0 < C_T := by dsimp [C_T]; linarith [L_pos]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M_target := ε / (3 * (C_T + L * Real.log 2 + 1))
  have hden_pos : 0 < C_T + L * Real.log 2 + 1 := by linarith [hCT_pos, mul_pos L_pos hlog2_pos]
  have hMt_pos : 0 < M_target := div_pos hε (by linarith)
  have htail_abs : Tendsto (fun M => ∑' m, if M < m then |h m| / (m : ℝ) else 0) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M => (∑' m, |h m| / (m : ℝ)) - ∑ m ∈ Finset.range (M + 1), |h m| / (m : ℝ))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ∑' m, |h m| / (m : ℝ))).sub
        (h_abs_div_summable.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    refine h1.congr fun M => ?_
    have hsplit := h_abs_div_summable.sum_add_tsum_nat_add (M + 1)
    have hsum_ite : Summable (fun m => if M < m then |h m| / (m : ℝ) else 0) :=
      h_abs_div_summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
        (fun m => by
          split_ifs
          · exact le_rfl
          · positivity)
    have hite : (∑' m, if M < m then |h m| / (m : ℝ) else 0) =
        ∑' k, |h (k + (M + 1))| / ((k + (M + 1) : ℕ) : ℝ) := by
      rw [← hsum_ite.sum_add_tsum_nat_add (M + 1)]
      have hz : ∑ i ∈ Finset.range (M + 1), (if M < i then |h i| / (i : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => if_neg (by have := Finset.mem_range.mp hi; omega)
      rw [hz, zero_add]
      exact tsum_congr fun k => if_pos (by omega)
    rw [hite]; linarith
  obtain ⟨M0, hM0⟩ := (Metric.tendsto_atTop.mp htail_abs) M_target hMt_pos
  let M := max M0 1
  have htailM : (∑' m, if M < m then |h m| / (m : ℝ) else 0) < M_target := by
    have := hM0 M (le_max_left M0 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun m => by split_ifs <;> positivity)] at this
    exact this
  have hhead_tendsto : Tendsto (fun j => ∑ m ∈ Finset.Icc 1 M, (h m / (m : ℝ)) * innerSum j m)
      atTop (𝓝 ((∑ m ∈ Finset.Icc 1 M, h m / (m : ℝ)) * (L * Real.log 2))) := by
    rw [Finset.sum_mul]
    exact tendsto_finsetSum _ fun m hm =>
      tendsto_const_nhds.mul (tendsto_innerSum m (Finset.mem_Icc.mp hm).1)
  obtain ⟨J1, hJ1⟩ := (Metric.tendsto_atTop.mp hhead_tendsto) (ε / 3) (by linarith)
  refine ⟨max J1 (M + 1), fun j hj => ?_⟩
  rw [dyadic_F_eq_sum_inner j, Real.dist_eq]
  have hM_le_pow : M ≤ 2 ^ (j + 1) - 1 := by
    have hjM : M + 1 ≤ j := (le_max_right J1 (M + 1)).trans hj
    have hpow : j + 1 < 2 ^ (j + 1) := Nat.lt_two_pow_self
    omega
  have hsplit : Finset.Icc 1 (2 ^ (j + 1) - 1) = Finset.Icc 1 M ∪ Finset.Ioc M (2 ^ (j + 1) - 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Ioc M (2 ^ (j + 1) - 1)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1; simp only [Finset.mem_Ioc] at hx2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hpart1 : |(∑ m ∈ Finset.Icc 1 M, (h m / (m : ℝ)) * innerSum j m) -
      (∑ m ∈ Finset.Icc 1 M, h m / (m : ℝ)) * (L * Real.log 2)| < ε / 3 := by
    have := hJ1 j ((le_max_left J1 (M + 1)).trans hj)
    rwa [Real.dist_eq] at this
  have hsum_ite : Summable (fun m => if M < m then |h m| / (m : ℝ) else 0) :=
    h_abs_div_summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
      (fun m => by
        split_ifs
        · exact le_rfl
        · positivity)
  have hpart2 : |∑ m ∈ Finset.Ioc M (2 ^ (j + 1) - 1), (h m / (m : ℝ)) * innerSum j m| ≤
      C_T * (∑' m, if M < m then |h m| / (m : ℝ) else 0) := by
    calc |∑ m ∈ Finset.Ioc M (2 ^ (j + 1) - 1), (h m / (m : ℝ)) * innerSum j m|
        ≤ ∑ m ∈ Finset.Ioc M (2 ^ (j + 1) - 1), |(h m / (m : ℝ)) * innerSum j m| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Ioc M (2 ^ (j + 1) - 1), C_T * (if M < m then |h m| / (m : ℝ) else 0) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hmM : M < m := (Finset.mem_Ioc.mp hm).1
          have hm1 : 1 ≤ m := by omega
          rw [if_pos hmM, abs_mul, abs_div, Nat.abs_cast,
            abs_of_nonneg (innerSum_nonneg j m), mul_comm]
          exact mul_le_mul_of_nonneg_right (innerSum_le_const j m hm1) (by positivity)
      _ = C_T * ∑ m ∈ Finset.Ioc M (2 ^ (j + 1) - 1), (if M < m then |h m| / (m : ℝ) else 0) := by
          rw [Finset.mul_sum]
      _ ≤ C_T * (∑' m, if M < m then |h m| / (m : ℝ) else 0) :=
          mul_le_mul_of_nonneg_left (hsum_ite.sum_le_tsum _ fun m _ => by split_ifs <;> positivity) hCT_pos.le
  have hpart3 : |((∑ m ∈ Finset.Icc 1 M, h m / (m : ℝ)) - H_sum) * (L * Real.log 2)| ≤
      (L * Real.log 2) * (∑' m, if M < m then |h m| / (m : ℝ) else 0) := by
    rw [abs_mul, abs_of_pos (mul_pos L_pos hlog2_pos), mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos L_pos hlog2_pos).le
    have hsplitH := h_div_summable.sum_add_tsum_nat_add (M + 1)
    have hIcc_eq : ∑ m ∈ Finset.Icc 1 M, h m / (m : ℝ) = ∑ m ∈ Finset.range (M + 1), h m / (m : ℝ) := by
      rw [show Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) by
            ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
          Finset.sum_insert (by simp), h_zero, zero_div, zero_add]
    have hsub_eq : (∑ m ∈ Finset.Icc 1 M, h m / (m : ℝ)) - H_sum =
        -(∑' k, h (k + (M + 1)) / ((k + (M + 1) : ℕ) : ℝ)) := by
      unfold H_sum; rw [hIcc_eq]; linarith
    rw [hsub_eq, abs_neg]
    have hsum_shift : Summable (fun k => |h (k + (M + 1))| / ((k + (M + 1) : ℕ) : ℝ)) :=
      h_abs_div_summable.comp_injective (add_left_injective (M + 1))
    have habs_le : |∑' k, h (k + (M + 1)) / ((k + (M + 1) : ℕ) : ℝ)| ≤
        ∑' k, |h (k + (M + 1))| / ((k + (M + 1) : ℕ) : ℝ) := by
      have h1 := norm_tsum_le_tsum_norm (f := fun k => h (k + (M + 1)) / ((k + (M + 1) : ℕ) : ℝ))
        (hsum_shift.congr fun k => by rw [Real.norm_eq_abs, abs_div, Nat.abs_cast])
      simpa only [Real.norm_eq_abs, abs_div, Nat.abs_cast] using h1
    have hite : (∑' m, if M < m then |h m| / (m : ℝ) else 0) =
        ∑' k, |h (k + (M + 1))| / ((k + (M + 1) : ℕ) : ℝ) := by
      rw [← hsum_ite.sum_add_tsum_nat_add (M + 1)]
      have hz : ∑ i ∈ Finset.range (M + 1), (if M < i then |h i| / (i : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => if_neg (by have := Finset.mem_range.mp hi; omega)
      rw [hz, zero_add]
      exact tsum_congr fun k => if_pos (by omega)
    rw [hite]
    exact habs_le
  have htri : |(∑ m ∈ Finset.Icc 1 M, (h m / (m : ℝ)) * innerSum j m) +
      (∑ m ∈ Finset.Ioc M (2 ^ (j + 1) - 1), (h m / (m : ℝ)) * innerSum j m) -
      H_sum * (L * Real.log 2)| ≤
      |(∑ m ∈ Finset.Icc 1 M, (h m / (m : ℝ)) * innerSum j m) -
        (∑ m ∈ Finset.Icc 1 M, h m / (m : ℝ)) * (L * Real.log 2)| +
      |∑ m ∈ Finset.Ioc M (2 ^ (j + 1) - 1), (h m / (m : ℝ)) * innerSum j m| +
      |((∑ m ∈ Finset.Icc 1 M, h m / (m : ℝ)) - H_sum) * (L * Real.log 2)| := by
    have heq : (∑ m ∈ Finset.Icc 1 M, (h m / (m : ℝ)) * innerSum j m) +
        (∑ m ∈ Finset.Ioc M (2 ^ (j + 1) - 1), (h m / (m : ℝ)) * innerSum j m) -
        H_sum * (L * Real.log 2) =
        ((∑ m ∈ Finset.Icc 1 M, (h m / (m : ℝ)) * innerSum j m) -
          (∑ m ∈ Finset.Icc 1 M, h m / (m : ℝ)) * (L * Real.log 2)) +
        (∑ m ∈ Finset.Ioc M (2 ^ (j + 1) - 1), (h m / (m : ℝ)) * innerSum j m) +
        (((∑ m ∈ Finset.Icc 1 M, h m / (m : ℝ)) - H_sum) * (L * Real.log 2)) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hsum23 : (C_T + L * Real.log 2) * (∑' m, if M < m then |h m| / (m : ℝ) else 0) < 2 * (ε / 3) := by
    have hlt1 : (C_T + L * Real.log 2) * (∑' m, if M < m then |h m| / (m : ℝ) else 0) ≤
        (C_T + L * Real.log 2 + 1) * (∑' m, if M < m then |h m| / (m : ℝ) else 0) :=
      mul_le_mul_of_nonneg_right (by linarith) (tsum_nonneg fun m => by split_ifs <;> positivity)
    have hlt2 : (C_T + L * Real.log 2 + 1) * M_target = ε / 3 := by
      dsimp [M_target]
      have hne : C_T + L * Real.log 2 + 1 ≠ 0 := hden_pos.ne'
      field_simp [hne]
    have hlt3 : (C_T + L * Real.log 2 + 1) * (∑' m, if M < m then |h m| / (m : ℝ) else 0) <
        (C_T + L * Real.log 2 + 1) * M_target :=
      mul_lt_mul_of_pos_left htailM hden_pos
    linarith
  linarith

/- Section 4: Elementary Mertens theorem for chi4: Q(N) -> L^(-1) -/

private lemma log_div_antitone {n : ℕ} (hn : 3 ≤ n) :
    Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hlog3 : 1 ≤ Real.log 3 := by
    have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  have hlogn : 1 ≤ Real.log (n : ℝ) :=
    hlog3.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hstep : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
    rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
    have heq : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
      push_cast; field_simp [hn_pos.ne']; ring
    rwa [heq] at h
  rw [div_le_div_iff₀ hn1_pos hn_pos]
  push_cast
  have hmul : (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hstep hn_pos.le
    simpa [hn_pos.ne'] using this
  nlinarith

private lemma abs_sum_chi4_log_div_le (X : ℕ) :
    |∑ n ∈ Finset.Icc 1 X, chi4 n * Real.log (n : ℝ) / (n : ℝ)| ≤ 2 := by
  let f (n : ℕ) : ℝ := Real.log (n : ℝ) / (n : ℝ)
  have hf_nn : ∀ n, 1 ≤ n → 0 ≤ f n := fun n hn =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Nat.cast_nonneg n)
  have hf_le : ∀ n, 1 ≤ n → f n ≤ 1 := fun n hn => by
    unfold f
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    have h := Real.log_le_sub_one_of_pos hpos
    rw [div_le_one hpos]
    linarith
  have hpair : ∀ k, 1 ≤ k → 0 ≤ f (4 * k + 1) - f (4 * k + 3) := by
    intro k hk
    have h1 := log_div_antitone (n := 4 * k + 1) (by omega)
    have h2 := log_div_antitone (n := 4 * k + 2) (by omega)
    dsimp [f]; linarith
  have hsum_m_all : ∀ m : ℕ, ∑ n ∈ Finset.Icc 1 (4 * m), chi4 n * f n =
      ∑ k ∈ Finset.range m, (f (4 * k + 1) - f (4 * k + 3)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : Finset.Icc 1 (4 * (m + 1)) =
          Finset.Icc 1 (4 * m) ∪ {4 * m + 1, 4 * m + 2, 4 * m + 3, 4 * m + 4} := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega
      have hdisj : Disjoint (Finset.Icc 1 (4 * m)) {4 * m + 1, 4 * m + 2, 4 * m + 3, 4 * m + 4} := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_Icc] at hx1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx2; omega
      rw [hsplit, Finset.sum_union hdisj, ih, Finset.sum_range_succ]
      rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_insert (by simp only [Finset.mem_singleton]; omega),
        Finset.sum_singleton, chi4_four_mul_add_one, chi4_four_mul_add_two,
        chi4_four_mul_add_three, chi4_even ⟨2 * m + 2, by ring⟩]
      ring
  have h4 : ∀ m, 1 ≤ m →
      -(Real.log 3 / 3) ≤ ∑ n ∈ Finset.Icc 1 (4 * m), chi4 n * f n ∧
      ∑ n ∈ Finset.Icc 1 (4 * m), chi4 n * f n ≤ f 5 := by
    intro m hm
    rw [hsum_m_all m]
    have hsplit0 : Finset.range m = insert 0 (Finset.Ico 1 m) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit0, Finset.sum_insert (by simp)]
    have hf1 : f 1 = 0 := by simp [f]
    have hf3 : f 3 = Real.log 3 / 3 := by simp [f]
    have h0term : f (4 * 0 + 1) - f (4 * 0 + 3) = -(Real.log 3 / 3) := by simp [hf1, hf3]
    rw [h0term]
    constructor
    · have hnn : 0 ≤ ∑ k ∈ Finset.Ico 1 m, (f (4 * k + 1) - f (4 * k + 3)) :=
        Finset.sum_nonneg fun k hk => hpair k (Finset.mem_Ico.mp hk).1
      linarith
    · have hupper : ∑ k ∈ Finset.Ico 1 m, (f (4 * k + 1) - f (4 * k + 3)) ≤ f 5 := by
        rcases eq_or_lt_of_le hm with rfl | hm2
        · simp; exact hf_nn 5 (by decide)
        · have hstep : ∀ k, 1 ≤ k → f (4 * k + 1) - f (4 * k + 3) ≤ f (4 * k + 1) - f (4 * (k + 1) + 1) := by
            intro k hk
            have ha := log_div_antitone (n := 4 * k + 3) (by omega)
            have hb := log_div_antitone (n := 4 * k + 4) (by omega)
            have hc : 4 * (k + 1) + 1 = 4 * k + 5 := by omega
            rw [hc]; dsimp [f]; linarith
          calc ∑ k ∈ Finset.Ico 1 m, (f (4 * k + 1) - f (4 * k + 3))
              ≤ ∑ k ∈ Finset.Ico 1 m, (f (4 * k + 1) - f (4 * (k + 1) + 1)) :=
                Finset.sum_le_sum fun k hk => hstep k (Finset.mem_Ico.mp hk).1
            _ = f 5 - f (4 * m + 1) := by
                have htele : ∀ t, 1 ≤ t → ∑ k ∈ Finset.Ico 1 t, (f (4 * k + 1) - f (4 * (k + 1) + 1)) =
                    f 5 - f (4 * t + 1) := by
                  intro t ht
                  induction t, ht using Nat.le_induction with
                  | base => simp
                  | succ t ht ih =>
                    rw [Finset.sum_Ico_succ_top ht, ih]; ring
                exact htele m hm
            _ ≤ f 5 := by linarith [hf_nn (4 * m + 1) (by omega)]
      have h3nn : 0 ≤ Real.log 3 / 3 := by
        have := hf_nn 3 (by decide); simpa [f] using this
      linarith
  have hsum_eq : ∑ n ∈ Finset.Icc 1 X, chi4 n * Real.log (n : ℝ) / (n : ℝ) =
      ∑ n ∈ Finset.Icc 1 X, chi4 n * f n :=
    Finset.sum_congr rfl fun n _ => by dsimp [f]; ring
  rw [hsum_eq]
  rcases lt_or_ge X 4 with hX4 | hX4
  · interval_cases X
    · simp
    · simp [f, chi4_one]
    · have : Finset.Icc 1 2 = {1, 2} := by decide
      rw [this, Finset.sum_pair (by decide)]
      simp [f, chi4_one, chi4_even (dvd_refl 2)]
    · have : Finset.Icc 1 3 = {1, 2, 3} := by decide
      rw [this, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      have hc3 : chi4 3 = -1 := by unfold chi4; norm_num
      rw [chi4_one, chi4_even (dvd_refl 2), hc3]
      simp only [f, Nat.cast_one, Real.log_one, zero_div, mul_zero, zero_mul, zero_add, neg_one_mul,
        abs_neg]
      have hle := hf_le 3 (by decide)
      have hnn := hf_nn 3 (by decide)
      dsimp [f] at hle hnn
      push_cast
      rw [abs_of_nonneg hnn]
      linarith
  · let m := X / 4
    have hm1 : 1 ≤ m := by omega
    have h4m := h4 m hm1
    have hsplit : Finset.Icc 1 X = Finset.Icc 1 (4 * m) ∪ Finset.Ioc (4 * m) X := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (4 * m)) (Finset.Ioc (4 * m) X) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1; simp only [Finset.mem_Ioc] at hx2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hrem : |∑ n ∈ Finset.Ioc (4 * m) X, chi4 n * f n| ≤ 1 := by
      have hr : X = 4 * m ∨ X = 4 * m + 1 ∨ X = 4 * m + 2 ∨ X = 4 * m + 3 := by omega
      rcases hr with hX | hX | hX | hX
      · rw [hX]; simp
      · have hset : Finset.Ioc (4 * m) X = {4 * m + 1} := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
        rw [hset, Finset.sum_singleton]
        calc |chi4 (4 * m + 1) * f (4 * m + 1)| = |chi4 (4 * m + 1)| * |f (4 * m + 1)| := abs_mul _ _
          _ ≤ 1 * 1 := mul_le_mul (abs_chi4_le_one _)
              (by rw [abs_of_nonneg (hf_nn _ (by omega))]; exact hf_le _ (by omega))
              (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      · have hset : Finset.Ioc (4 * m) X = {4 * m + 1, 4 * m + 2} := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton]; omega
        rw [hset, Finset.sum_pair (by omega)]
        have hc2 : chi4 (4 * m + 2) = 0 := chi4_even ⟨2 * m + 1, by ring⟩
        rw [hc2, zero_mul, add_zero]
        calc |chi4 (4 * m + 1) * f (4 * m + 1)| = |chi4 (4 * m + 1)| * |f (4 * m + 1)| := abs_mul _ _
          _ ≤ 1 * 1 := mul_le_mul (abs_chi4_le_one _)
              (by rw [abs_of_nonneg (hf_nn _ (by omega))]; exact hf_le _ (by omega))
              (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      · have hset : Finset.Ioc (4 * m) X = {4 * m + 1, 4 * m + 2, 4 * m + 3} := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton]; omega
        rw [hset, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
          Finset.sum_pair (by omega), chi4_four_mul_add_one, chi4_four_mul_add_two,
          chi4_four_mul_add_three, one_mul, zero_mul, zero_add, neg_one_mul]
        have hp := hpair m hm1
        have hle := hf_le (4 * m + 1) (by omega)
        have hnn := hf_nn (4 * m + 3) (by omega)
        rw [abs_le]; constructor <;> linarith
    have hf3le : Real.log 3 / 3 ≤ 1 := by simpa [f] using hf_le 3 (by decide)
    have hf5le : f 5 ≤ 1 := hf_le 5 (by decide)
    have hmain : |∑ n ∈ Finset.Icc 1 (4 * m), chi4 n * f n| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [h4m.1, h4m.2]
    exact (abs_add_le _ _).trans (by linarith)

private lemma abs_sum_chi4_vonMangoldt_div_le (X : ℕ) :
    |∑ d ∈ Finset.Icc 1 X, chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)| ≤ 100 := by
  rcases eq_or_ne X 0 with rfl | hX0
  · simp
  have hX1 : 1 ≤ X := by omega
  have hdouble : ∑ n ∈ Finset.Icc 1 X, chi4 n * Real.log (n : ℝ) / (n : ℝ) =
      ∑ d ∈ Finset.Icc 1 X, (chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)) * S_chi (X / d) := by
    have hlhs : ∑ n ∈ Finset.Icc 1 X, chi4 n * Real.log (n : ℝ) / (n : ℝ) =
        ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ n.divisors,
          (chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)) * (chi4 (n / d) / ((n / d : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [← ArithmeticFunction.vonMangoldt_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
      have hmulr : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hmul
      rw [← hmul, chi4_mul, hmul, ← hmulr]
      ring
    rw [hlhs, Finset.sum_sigma']
    unfold S_chi
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun s _ => ⟨s.2, s.1 / s.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro s hs
      rw [Finset.mem_sigma] at hs ⊢
      have hs1 := Finset.mem_Icc.mp hs.1
      have hdn := Nat.dvd_of_mem_divisors hs.2
      have hdpos := Nat.pos_of_mem_divisors hs.2
      have hmul := Nat.mul_div_cancel' hdn
      refine ⟨Finset.mem_Icc.mpr ⟨hdpos, (Nat.le_of_dvd (by omega) hdn).trans hs1.2⟩,
              Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hdpos,
                (Nat.le_div_iff_mul_le hdpos).mpr (by rw [mul_comm, hmul]; exact hs1.2)⟩⟩
    · intro s1 hs1 s2 hs2 heq
      rw [Finset.mem_sigma] at hs1 hs2
      have h2 : s1.2 = s2.2 := congrArg Sigma.fst heq
      have hq : s1.1 / s1.2 = s2.1 / s2.2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      have h1 : s1.1 = s2.1 := by
        rw [← Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hs1.2),
            ← Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hs2.2), hq, h2]
      exact Sigma.ext h1 (heq_of_eq h2)
    · intro t ht
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at ht
      have hprod_le : t.1 * t.2 ≤ X := by
        have := (Nat.le_div_iff_mul_le ht.1.1).mp ht.2.2
        rwa [mul_comm] at this
      have hprod_pos : 1 ≤ t.1 * t.2 := Nat.mul_pos ht.1.1 ht.2.1
      refine ⟨⟨t.1 * t.2, t.1⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨⟨hprod_pos, hprod_le⟩, dvd_mul_right t.1 t.2, Nat.ne_of_gt hprod_pos⟩
      · exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left t.2 ht.1.1))
  have herr : |L * (∑ d ∈ Finset.Icc 1 X, chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)) -
      ∑ n ∈ Finset.Icc 1 X, chi4 n * Real.log (n : ℝ) / (n : ℝ)| ≤ 8 * (Real.log 4 + 4) := by
    rw [hdouble, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ d ∈ Finset.Icc 1 X,
          (L * (chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)) -
            (chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)) * S_chi (X / d))|
        ≤ ∑ d ∈ Finset.Icc 1 X,
          |L * (chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)) -
            (chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)) * S_chi (X / d)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 X, (8 / (X : ℝ)) * ArithmeticFunction.vonMangoldt d := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hdX : d ≤ X := (Finset.mem_Icc.mp hd).2
          have hq1 : 1 ≤ X / d := Nat.div_pos hdX hd1
          have hfac : L * (chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)) -
              (chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)) * S_chi (X / d) =
              -(chi4 d * (ArithmeticFunction.vonMangoldt d / (d : ℝ)) * (S_chi (X / d) - L)) := by ring
          rw [hfac, abs_neg, abs_mul, abs_mul, abs_div,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Nat.abs_cast]
          have hq_ge : (X : ℝ) / (2 * (d : ℝ)) ≤ ((X / d : ℕ) : ℝ) := by
            have hlt : X < (X / d) * d + d := Nat.lt_div_mul_add (a := X) (b := d) hd1
            have hle : X ≤ 2 * (X / d) * d := by nlinarith
            have hler : (X : ℝ) ≤ 2 * ((X / d : ℕ) : ℝ) * (d : ℝ) := by exact_mod_cast hle
            rw [div_le_iff₀ (by positivity)]
            linarith
          have hS : |S_chi (X / d) - L| ≤ 8 * (d : ℝ) / (X : ℝ) := by
            calc |S_chi (X / d) - L| ≤ 4 / ((X / d : ℕ) : ℝ) := abs_S_chi_sub_L (X / d) hq1
              _ ≤ 4 / ((X : ℝ) / (2 * (d : ℝ))) :=
                  div_le_div_of_nonneg_left (by norm_num) (by positivity) hq_ge
              _ = 8 * (d : ℝ) / (X : ℝ) := by field_simp [show (X : ℝ) ≠ 0 by positivity, show (d : ℝ) ≠ 0 by positivity]; ring
          calc |chi4 d| * (ArithmeticFunction.vonMangoldt d / (d : ℝ)) * |S_chi (X / d) - L|
              ≤ 1 * (ArithmeticFunction.vonMangoldt d / (d : ℝ)) * (8 * (d : ℝ) / (X : ℝ)) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_right (abs_chi4_le_one d) (by positivity))
                  hS (abs_nonneg _) (by positivity)
            _ = (8 / (X : ℝ)) * ArithmeticFunction.vonMangoldt d := by
                have hdne : (d : ℝ) ≠ 0 := by positivity
                field_simp [hdne]
      _ = (8 / (X : ℝ)) * ∑ d ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt d := by
          rw [Finset.mul_sum]
      _ ≤ (8 / (X : ℝ)) * Chebyshev.psi (X : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun d hd => Finset.mem_Icc.mpr ⟨Nat.zero_le d, (Finset.mem_Icc.mp hd).2⟩)
            (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ ≤ (8 / (X : ℝ)) * ((Real.log 4 + 4) * (X : ℝ)) :=
          mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg X)) (by positivity)
      _ = 8 * (Real.log 4 + 4) := by
          have hXne : (X : ℝ) ≠ 0 := by positivity
          field_simp [hXne]
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4e2 : (4 : ℝ) ≤ Real.exp 2 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := by nlinarith
      have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [h4]
      simpa [← Real.exp_nat_mul] using h2
    simpa [Real.log_exp] using Real.log_le_log (by norm_num) h4e2
  have hLmul : L * |∑ d ∈ Finset.Icc 1 X, chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)| ≤ 50 := by
    rw [← abs_of_pos L_pos, ← abs_mul]
    have htri := abs_sub_abs_le_abs_sub
      (L * ∑ d ∈ Finset.Icc 1 X, chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ))
      (∑ n ∈ Finset.Icc 1 X, chi4 n * Real.log (n : ℝ) / (n : ℝ))
    linarith [abs_sum_chi4_log_div_le X]
  nlinarith [L_ge_two_thirds]

private def A_prime (X : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, chi4 p * Real.log (p : ℝ) / (p : ℝ)

private lemma abs_A_prime_le (X : ℕ) : |A_prime X| ≤ 120 := by
  have hdiff : (∑ d ∈ Finset.Icc 1 X, chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)) -
      A_prime X =
      ∑ d ∈ (Finset.Icc 1 X).filter (fun d => ¬ d.Prime),
        chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
    unfold A_prime
    have h1 := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X) Nat.Prime
      (fun d => chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ))
    have heq : ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
        chi4 p * ArithmeticFunction.vonMangoldt p / (p : ℝ) =
        ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, chi4 p * Real.log (p : ℝ) / (p : ℝ) :=
      Finset.sum_congr rfl fun p hp => by
        rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
    linarith
  have hpp_bound : |∑ d ∈ (Finset.Icc 1 X).filter (fun d => ¬ d.Prime),
      chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)| ≤ 20 := by
    let S_pp := ((Finset.Icc 1 X).filter fun d => ¬ d.Prime).filter fun d =>
      ArithmeticFunction.vonMangoldt d ≠ 0
    have hS_eq : ∑ d ∈ (Finset.Icc 1 X).filter (fun d => ¬ d.Prime),
        ArithmeticFunction.vonMangoldt d / (d : ℝ) =
        ∑ d ∈ S_pp, ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
      symm
      dsimp only [S_pp]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with h0
      · rfl
      · push Not at h0; simp [h0]
    let T := ((Finset.Icc 2 X).filter Nat.Prime).sigma fun _ => Finset.Icc 2 (X + 2)
    have hS_le_T : ∑ d ∈ S_pp, ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤
        ∑ s ∈ T, Real.log (s.1 : ℝ) / (s.1 : ℝ) ^ s.2 := by
      let φ : ℕ → (Σ _ : ℕ, ℕ) := fun d => ⟨d.minFac, d.factorization d.minFac⟩
      have hprop : ∀ d ∈ S_pp, d.minFac.Prime ∧ 2 ≤ d.factorization d.minFac ∧
          d = d.minFac ^ d.factorization d.minFac := by
        intro d hd
        have hd1 := Finset.mem_filter.mp hd
        have hdI := Finset.mem_Icc.mp (Finset.mem_filter.mp hd1.1).1
        have hdnotp : ¬ d.Prime := (Finset.mem_filter.mp hd1.1).2
        have hpp : IsPrimePow d := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hd1.2
        obtain ⟨p, k, hp_pr, hkpos, hpk⟩ := hpp
        have hp : p.Prime := hp_pr.nat_prime
        have hd_ne1 : d ≠ 1 := by
          intro h1
          have := one_lt_pow₀ hp.one_lt (by omega : k ≠ 0)
          omega
        have hmin_pr : d.minFac.Prime := Nat.minFac_prime hd_ne1
        have hmin_dvd : d.minFac ∣ p ^ k := hpk ▸ Nat.minFac_dvd d
        have hmin : d.minFac = p :=
          (Nat.prime_dvd_prime_iff_eq hmin_pr hp).mp (hmin_pr.dvd_of_dvd_pow hmin_dvd)
        have hfac : d.factorization p = k := by
          rw [← hpk, hp.factorization_pow, Finsupp.single_eq_same]
        have hk2 : 2 ≤ k := by
          by_contra hlt
          have hk1 : k = 1 := by omega
          rw [hk1, pow_one] at hpk
          exact hdnotp (hpk ▸ hp)
        refine ⟨hmin ▸ hp, hmin ▸ hfac ▸ hk2, ?_⟩
        rw [hmin, hfac, hpk]
      have himg_sub : S_pp.image φ ⊆ T := by
        intro s hs
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨hp, hk2, hpow⟩ := hprop d hd
        have hdI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
        have hple : d.minFac ≤ X := by
          have : d.minFac ≤ d := Nat.minFac_le (by omega)
          omega
        have hkle : d.factorization d.minFac ≤ X + 2 := by
          have h1 : d.factorization d.minFac < d.minFac ^ d.factorization d.minFac :=
            Nat.lt_pow_self hp.one_lt
          rw [← hpow] at h1
          omega
        exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hple⟩, hp⟩,
          Finset.mem_Icc.mpr ⟨hk2, hkle⟩⟩
      have hinj : Set.InjOn φ S_pp := by
        intro d1 hd1 d2 hd2 heq
        obtain ⟨_, _, h1⟩ := hprop d1 hd1
        obtain ⟨_, _, h2⟩ := hprop d2 hd2
        have hf1 : d1.minFac = d2.minFac := congrArg Sigma.fst heq
        have hf2 : d1.factorization d1.minFac = d2.factorization d2.minFac := by
          have := Sigma.mk.inj_iff.mp heq
          exact eq_of_heq this.2
        rw [h1, h2, hf2, hf1]
      have hrew : ∑ d ∈ S_pp, ArithmeticFunction.vonMangoldt d / (d : ℝ) =
          ∑ s ∈ S_pp.image φ, Real.log (s.1 : ℝ) / (s.1 : ℝ) ^ s.2 := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun d hd => ?_
        obtain ⟨hp, hk2, hpow⟩ := hprop d hd
        dsimp only [φ]
        conv_lhs => rw [hpow]
        rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
          ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow]
      rw [hrew]
      refine Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun s hs _ => ?_
      have hp : s.1.Prime := (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).1).2
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)) (by positivity)
    have hgeom : ∀ p : ℕ, 2 ≤ p →
        ∑ k ∈ Finset.Icc 2 (X + 2), Real.log (p : ℝ) / (p : ℝ) ^ k ≤
          Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      intro p hp
      have hp_pos : (0 : ℝ) < p := by positivity
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ p := by exact_mod_cast hp
        linarith
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
      have hsum : ((p : ℝ) - 1) * ∑ k ∈ Finset.Icc 2 (X + 2), (1 / (p : ℝ) ^ k) =
          1 / (p : ℝ) - 1 / (p : ℝ) ^ (X + 2) := by
        rw [Finset.mul_sum]
        have hstep : ∀ k : ℕ, 1 ≤ k → ((p : ℝ) - 1) * (1 / (p : ℝ) ^ k) =
            1 / (p : ℝ) ^ (k - 1) - 1 / (p : ℝ) ^ k := by
          intro k hk
          have hk1 : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hk1, pow_succ]
          conv_rhs => rhs; rw [hk1, pow_succ]
          have hne : (p : ℝ) ^ (k - 1) ≠ 0 := by positivity
          field_simp [hne, hp_pos.ne']
        have htele : ∀ M, 2 ≤ M →
            ∑ k ∈ Finset.Icc 2 M, (1 / (p : ℝ) ^ (k - 1) - 1 / (p : ℝ) ^ k) =
              1 / (p : ℝ) - 1 / (p : ℝ) ^ M := by
          intro M hM
          induction M, hM using Nat.le_induction with
          | base => simp [pow_one]
          | succ M hM ih =>
            have hsp : Finset.Icc 2 (M + 1) = insert (M + 1) (Finset.Icc 2 M) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsp, Finset.sum_insert (by simp), ih, show M + 1 - 1 = M by omega]
            ring
        calc ∑ k ∈ Finset.Icc 2 (X + 2), ((p : ℝ) - 1) * (1 / (p : ℝ) ^ k)
            = ∑ k ∈ Finset.Icc 2 (X + 2), (1 / (p : ℝ) ^ (k - 1) - 1 / (p : ℝ) ^ k) :=
              Finset.sum_congr rfl fun k hk => hstep k (by have := (Finset.mem_Icc.mp hk).1; omega)
          _ = 1 / (p : ℝ) - 1 / (p : ℝ) ^ (X + 2) := htele (X + 2) (by omega)
      have hgeom1 : ∑ k ∈ Finset.Icc 2 (X + 2), (1 / (p : ℝ) ^ k) ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        rw [le_div_iff₀ (mul_pos hp_pos hp1_pos)]
        have : (∑ k ∈ Finset.Icc 2 (X + 2), (1 / (p : ℝ) ^ k)) * ((p : ℝ) * ((p : ℝ) - 1)) =
            (p : ℝ) * (((p : ℝ) - 1) * ∑ k ∈ Finset.Icc 2 (X + 2), (1 / (p : ℝ) ^ k)) := by ring
        rw [this, hsum, mul_sub]
        have h1 : (p : ℝ) * (1 / (p : ℝ)) = 1 := by field_simp [hp_pos.ne']
        rw [h1]
        have h2 : 0 ≤ (p : ℝ) * (1 / (p : ℝ) ^ (X + 2)) := by positivity
        linarith
      calc ∑ k ∈ Finset.Icc 2 (X + 2), Real.log (p : ℝ) / (p : ℝ) ^ k
          = Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 2 (X + 2), (1 / (p : ℝ) ^ k) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ Real.log (p : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left hgeom1 hlog_nn
        _ = Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by ring
    have hlog_step : ∀ n : ℕ, 2 ≤ n →
        Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤
          16 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
      intro n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hlog_sq : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
        have h1 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)
        rw [Real.log_sqrt (Nat.cast_nonneg n)] at h1
        linarith
      have h1 : Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤
          8 * (Real.sqrt (n : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))) := by
        have hpos1 : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
        have hpos2 : (0 : ℝ) < (n : ℝ) * ((n : ℝ) + 1) := by positivity
        calc Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))
            ≤ (2 * Real.sqrt (n : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1)) :=
              div_le_div_of_nonneg_right hlog_sq hpos1.le
          _ ≤ (8 * Real.sqrt (n : ℝ)) / ((n : ℝ) * ((n : ℝ) + 1)) := by
              rw [div_le_div_iff₀ hpos1 hpos2]
              have hnn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
              have hlin : 2 * ((n : ℝ) * ((n : ℝ) + 1)) ≤ 8 * ((n : ℝ) * ((n : ℝ) - 1)) := by nlinarith
              nlinarith
          _ = 8 * (Real.sqrt (n : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))) := by ring
      exact h1.trans (by linarith [inv_sqrt_telescope_step n hn])
    calc |∑ d ∈ (Finset.Icc 1 X).filter (fun d => ¬ d.Prime),
          chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)|
        ≤ ∑ d ∈ (Finset.Icc 1 X).filter (fun d => ¬ d.Prime),
          ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
          rw [abs_div, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Nat.abs_cast]
          exact div_le_div_of_nonneg_right
            (by nlinarith [abs_chi4_le_one d, ArithmeticFunction.vonMangoldt_nonneg (n := d)])
            (Nat.cast_nonneg d)
      _ = ∑ d ∈ S_pp, ArithmeticFunction.vonMangoldt d / (d : ℝ) := hS_eq
      _ ≤ ∑ s ∈ T, Real.log (s.1 : ℝ) / (s.1 : ℝ) ^ s.2 := hS_le_T
      _ = ∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime,
            ∑ k ∈ Finset.Icc 2 (X + 2), Real.log (p : ℝ) / (p : ℝ) ^ k := by
          dsimp only [T]; rw [Finset.sum_sigma]
      _ ≤ ∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime,
            Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) :=
          Finset.sum_le_sum fun p hp => hgeom p (Finset.mem_filter.mp hp).2.two_le
      _ ≤ ∑ n ∈ Finset.Icc 2 X, Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n hn _ => ?_
          have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
          have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
          exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
      _ ≤ ∑ n ∈ Finset.Icc 2 X, 16 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) :=
          Finset.sum_le_sum fun n hn => hlog_step n (Finset.mem_Icc.mp hn).1
      _ = 16 * ∑ n ∈ Finset.Icc 2 X, (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
          rw [Finset.mul_sum]
      _ ≤ 16 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rcases lt_or_ge X 2 with hX2 | hX2
          · have hempty : Finset.Icc 2 X = ∅ := by
              ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
            rw [hempty, Finset.sum_empty]; norm_num
          · have htele : ∀ M, 2 ≤ M →
                ∑ n ∈ Finset.Icc 2 M, (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) =
                  1 - 1 / Real.sqrt (M : ℝ) := by
              intro M hM
              induction M, hM using Nat.le_induction with
              | base => simp
              | succ M hM ih =>
                have hsp : Finset.Icc 2 (M + 1) = insert (M + 1) (Finset.Icc 2 M) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hsp, Finset.sum_insert (by simp), ih, show M + 1 - 1 = M by omega]
                ring
            rw [htele X hX2]
            have : (0 : ℝ) ≤ 1 / Real.sqrt (X : ℝ) := by positivity
            linarith
      _ ≤ 20 := by norm_num
  have htri := abs_sub_abs_le_abs_sub
    (∑ d ∈ Finset.Icc 1 X, chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)) (A_prime X)
  have h100 := abs_sum_chi4_vonMangoldt_div_le X
  rw [hdiff] at htri
  have hsymm : |A_prime X| - |∑ d ∈ Finset.Icc 1 X, chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)| ≤
      |∑ d ∈ (Finset.Icc 1 X).filter (fun d => ¬ d.Prime),
        chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)| := by
    have h2 := abs_sub_abs_le_abs_sub (A_prime X)
      (∑ d ∈ Finset.Icc 1 X, chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ))
    rw [abs_sub_comm, hdiff] at h2
    exact h2
  linarith

private lemma abs_sum_chi4_prime_div_rpow_Ioc {s : ℝ} (hs : 1 ≤ s) {M N : ℕ}
    (hM : 3 ≤ M) (hMN : M ≤ N) :
    |∑ p ∈ (Finset.Ioc M N).filter Nat.Prime, chi4 p / (p : ℝ) ^ s| ≤
      240 / Real.log (M : ℝ) := by
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  rcases eq_or_lt_of_le hMN with rfl | hlt
  · simp; positivity
  let w (n : ℕ) : ℝ := 1 / (Real.log (n : ℝ) * (n : ℝ) ^ (s - 1))
  have hw_nn : ∀ n, 3 ≤ n → 0 ≤ w n := fun n hn => by
    dsimp [w]
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hrpow : 0 < (n : ℝ) ^ (s - 1) := Real.rpow_pos_of_pos (by positivity) _
    positivity
  have hw_anti : ∀ n, 3 ≤ n → w (n + 1) ≤ w n := fun n hn => by
    dsimp [w]
    have hlog1 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlog_le : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
    have hrpow1 : 0 < (n : ℝ) ^ (s - 1) := Real.rpow_pos_of_pos (by positivity) _
    have hrpow_le : (n : ℝ) ^ (s - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (s - 1) :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast Nat.le_succ n) (by linarith)
    exact one_div_le_one_div_of_le (mul_pos hlog1 hrpow1)
      (mul_le_mul hlog_le hrpow_le hrpow1.le (hlog1.le.trans hlog_le))
  have hA_diff : ∀ n : ℕ, 1 ≤ n →
      A_prime n - A_prime (n - 1) = if n.Prime then chi4 n * Real.log (n : ℝ) / (n : ℝ) else 0 := by
    intro n hn
    unfold A_prime
    have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n ∉ Finset.Icc 1 (n - 1) := by simp; omega
    rw [hsplit, Finset.filter_insert]
    by_cases hp : n.Prime
    · rw [if_pos hp, if_pos hp, Finset.sum_insert (fun h => hnot (Finset.mem_filter.mp h).1)]
      ring
    · rw [if_neg hp, if_neg hp, sub_self]
  have hrew : ∑ p ∈ (Finset.Ioc M N).filter Nat.Prime, chi4 p / (p : ℝ) ^ s =
      ∑ n ∈ Finset.Ioc M N, (A_prime n - A_prime (n - 1)) * w n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn3 : 3 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    rw [hA_diff n (by omega)]
    split_ifs with hp
    · dsimp [w]
      have hlog : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
      have hn_pos : (0 : ℝ) < n := by positivity
      have hrpow : (n : ℝ) * (n : ℝ) ^ (s - 1) = (n : ℝ) ^ s := by
        rw [← Real.rpow_one_add' hn_pos.le (by linarith)]
        congr 1; ring
      rw [← hrpow]
      have hrne : (n : ℝ) ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      field_simp [hlog, hn_pos.ne', hrne]
    · simp
  rw [hrew, abel_sum_Ioc A_prime w M N hlt]
  have h1 : |A_prime N * w N| ≤ 120 * w N := by
    rw [abs_mul, abs_of_nonneg (hw_nn N (by omega))]
    exact mul_le_mul_of_nonneg_right (abs_A_prime_le N) (hw_nn N (by omega))
  have h2 : |A_prime M * w (M + 1)| ≤ 120 * w (M + 1) := by
    rw [abs_mul, abs_of_nonneg (hw_nn (M + 1) (by omega))]
    exact mul_le_mul_of_nonneg_right (abs_A_prime_le M) (hw_nn (M + 1) (by omega))
  have h3 : |∑ n ∈ Finset.Ioc M (N - 1), A_prime n * (w n - w (n + 1))| ≤
      120 * (w (M + 1) - w N) := by
    calc |∑ n ∈ Finset.Ioc M (N - 1), A_prime n * (w n - w (n + 1))|
        ≤ ∑ n ∈ Finset.Ioc M (N - 1), |A_prime n * (w n - w (n + 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Ioc M (N - 1), 120 * (w n - w (n + 1)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn3 : 3 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
          have hnn : 0 ≤ w n - w (n + 1) := sub_nonneg.mpr (hw_anti n hn3)
          rw [abs_mul, abs_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_right (abs_A_prime_le n) hnn
      _ = 120 * ∑ n ∈ Finset.Ioc M (N - 1), (w n - w (n + 1)) := by rw [Finset.mul_sum]
      _ = 120 * (w (M + 1) - w N) := by
          congr 1
          have htele : ∀ K, M ≤ K → ∑ n ∈ Finset.Ioc M K, (w n - w (n + 1)) = w (M + 1) - w (K + 1) := by
            intro K hMK
            induction K, hMK using Nat.le_induction with
            | base => simp
            | succ K hMK ih =>
              have hsp : Finset.Ioc M (K + 1) = insert (K + 1) (Finset.Ioc M K) := by
                ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
              rw [hsp, Finset.sum_insert (by simp), ih]
              ring
          rw [htele (N - 1) (by omega), show N - 1 + 1 = N by omega]
  have hwM : w (M + 1) ≤ 1 / Real.log (M : ℝ) := by
    have hle1 : w (M + 1) ≤ w M := hw_anti M hM
    have hle2 : w M ≤ 1 / Real.log (M : ℝ) := by
      dsimp [w]
      have hr1 : 1 ≤ (M : ℝ) ^ (s - 1) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ M)) (by linarith)
      exact one_div_le_one_div_of_le hlogM_pos (by nlinarith)
    exact hle1.trans hle2
  have htri : |A_prime N * w N - A_prime M * w (M + 1) +
      ∑ n ∈ Finset.Ioc M (N - 1), A_prime n * (w n - w (n + 1))| ≤
      |A_prime N * w N| + |A_prime M * w (M + 1)| +
      |∑ n ∈ Finset.Ioc M (N - 1), A_prime n * (w n - w (n + 1))| :=
    (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  calc |A_prime N * w N - A_prime M * w (M + 1) +
        ∑ n ∈ Finset.Ioc M (N - 1), A_prime n * (w n - w (n + 1))|
      ≤ 120 * w N + 120 * w (M + 1) + 120 * (w (M + 1) - w N) := by linarith
    _ = 240 * w (M + 1) := by ring
    _ ≤ 240 * (1 / Real.log (M : ℝ)) := mul_le_mul_of_nonneg_left hwM (by norm_num)
    _ = 240 / Real.log (M : ℝ) := by ring

private lemma abs_log_one_sub_add_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.log (1 - t) + t| ≤ 2 * t ^ 2 := by
  have h1t : (1 : ℝ) / 2 ≤ 1 - t := by
    have := (abs_le.mp ht).2; linarith
  have h1t_pos : 0 < 1 - t := by linarith
  have hupper : Real.log (1 - t) + t ≤ 2 * t ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos h1t_pos
    nlinarith [sq_nonneg t]
  have hlower : -(2 * t ^ 2) ≤ Real.log (1 - t) + t := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1t_pos)
    rw [Real.log_inv] at h1
    have hinv : (1 - t)⁻¹ - 1 = t + t ^ 2 / (1 - t) := by
      field_simp [h1t_pos.ne']; ring
    rw [hinv] at h1
    have hdiv : t ^ 2 / (1 - t) ≤ 2 * t ^ 2 := by
      rw [div_le_iff₀ h1t_pos]
      nlinarith [sq_nonneg t]
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

private noncomputable def logProd (s : ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 3 N).filter Nat.Prime, Real.log (1 - chi4 p / (p : ℝ) ^ s)

private lemma abs_logProd_sub_le {s : ℝ} (hs : 1 ≤ s) {M N : ℕ} (hM : 3 ≤ M) (hMN : M ≤ N) :
    |logProd s N - logProd s M| ≤ 240 / Real.log (M : ℝ) + 2 / (M : ℝ) := by
  unfold logProd
  have hsplit : Finset.Icc 3 N = Finset.Icc 3 M ∪ Finset.Ioc M N := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 3 M) (Finset.Ioc M N) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1; simp only [Finset.mem_Ioc] at hx2; omega
  rw [hsplit, Finset.filter_union,
    Finset.sum_union (Finset.disjoint_filter_filter hdisj), add_sub_cancel_left]
  have hdecomp : ∑ p ∈ (Finset.Ioc M N).filter Nat.Prime, Real.log (1 - chi4 p / (p : ℝ) ^ s) =
      -(∑ p ∈ (Finset.Ioc M N).filter Nat.Prime, chi4 p / (p : ℝ) ^ s) +
      ∑ p ∈ (Finset.Ioc M N).filter Nat.Prime,
        (Real.log (1 - chi4 p / (p : ℝ) ^ s) + chi4 p / (p : ℝ) ^ s) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hdecomp]
  have h1 := abs_sum_chi4_prime_div_rpow_Ioc hs hM hMN
  have h2 : |∑ p ∈ (Finset.Ioc M N).filter Nat.Prime,
      (Real.log (1 - chi4 p / (p : ℝ) ^ s) + chi4 p / (p : ℝ) ^ s)| ≤ 2 / (M : ℝ) := by
    calc |∑ p ∈ (Finset.Ioc M N).filter Nat.Prime,
          (Real.log (1 - chi4 p / (p : ℝ) ^ s) + chi4 p / (p : ℝ) ^ s)|
        ≤ ∑ p ∈ (Finset.Ioc M N).filter Nat.Prime,
          |Real.log (1 - chi4 p / (p : ℝ) ^ s) + chi4 p / (p : ℝ) ^ s| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ (Finset.Ioc M N).filter Nat.Prime, 2 / (p : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpM : 3 < p := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1; omega
          have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hpM.le
          have hrpow_ge : (p : ℝ) ≤ (p : ℝ) ^ s := by
            simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ p) hs
          have habs_t : |chi4 p / (p : ℝ) ^ s| ≤ 1 / (p : ℝ) := by
            rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos (by linarith) s)]
            calc |chi4 p| / (p : ℝ) ^ s ≤ 1 / (p : ℝ) ^ s :=
                  div_le_div_of_nonneg_right (abs_chi4_le_one p) (by positivity)
              _ ≤ 1 / (p : ℝ) := one_div_le_one_div_of_le (by linarith) hrpow_ge
          have hhalf : |chi4 p / (p : ℝ) ^ s| ≤ 1 / 2 :=
            habs_t.trans (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
          have hsq : (chi4 p / (p : ℝ) ^ s) ^ 2 ≤ 1 / (p : ℝ) ^ 2 := by
            rw [← sq_abs]
            calc |chi4 p / (p : ℝ) ^ s| ^ 2 ≤ (1 / (p : ℝ)) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) habs_t 2
              _ = 1 / (p : ℝ) ^ 2 := by ring
          have hsq2 : 2 * (chi4 p / (p : ℝ) ^ s) ^ 2 ≤ 2 / (p : ℝ) ^ 2 := by
            have hmul := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 2 by norm_num)
            have heq : 2 * (1 / (p : ℝ) ^ 2) = 2 / (p : ℝ) ^ 2 := by ring
            linarith
          exact (abs_log_one_sub_add_le hhalf).trans hsq2
      _ ≤ ∑ n ∈ Finset.Ioc M N, 2 / (n : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ ∑ n ∈ Finset.Ioc M N, 2 * (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
          have hsub : 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) = 1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
            have h1 : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (show 0 < n - 1 by omega)
            have h2 : (0 : ℝ) < n := by positivity
            have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
              exact_mod_cast (show n - 1 + 1 = n by omega)
            field_simp [h1.ne', h2.ne']; linarith
          rw [hsub]
          have hle : (((n - 1 : ℕ) : ℝ) * (n : ℝ)) ≤ (n : ℝ) ^ 2 := by
            have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
            nlinarith
          have hrec := one_div_le_one_div_of_le (by
            have : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (show 0 < n - 1 by omega)
            positivity) hle
          calc 2 / (n : ℝ) ^ 2 = 2 * (1 / (n : ℝ) ^ 2) := by ring
            _ ≤ 2 * (1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ))) := mul_le_mul_of_nonneg_left hrec (by norm_num)
      _ = 2 * ∑ n ∈ Finset.Ioc M N, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ 2 * (1 / (M : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have htele : ∀ K, M ≤ K → ∑ n ∈ Finset.Ioc M K, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
              1 / (M : ℝ) - 1 / (K : ℝ) := by
            intro K hMK
            induction K, hMK using Nat.le_induction with
            | base => simp
            | succ K hMK ih =>
              have hsp : Finset.Ioc M (K + 1) = insert (K + 1) (Finset.Ioc M K) := by
                ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
              rw [hsp, Finset.sum_insert (by simp), ih, show K + 1 - 1 = K by omega]
              ring
          rw [htele N hMN]
          have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
          linarith
      _ = 2 / (M : ℝ) := by ring
  exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)

private lemma exists_tendsto_logProd {s : ℝ} (hs : 1 ≤ s) :
    ∃ g : ℝ, Tendsto (logProd s) atTop (𝓝 g) ∧
      ∀ M : ℕ, 3 ≤ M → |g - logProd s M| ≤ 240 / Real.log (M : ℝ) + 2 / (M : ℝ) := by
  have hcauchy : CauchySeq (logProd s) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hbound_zero : Tendsto (fun M : ℕ => 240 / Real.log (M : ℝ) + 2 / (M : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℕ => 240 / Real.log (M : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      have h2 : Tendsto (fun M : ℕ => 2 / (M : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using h1.add h2
    obtain ⟨M0, hM0⟩ := (Metric.tendsto_atTop.mp hbound_zero) (ε / 2) (by linarith)
    let M := max M0 3
    refine ⟨M, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hbm : |logProd s m - logProd s M| ≤ 240 / Real.log (M : ℝ) + 2 / (M : ℝ) :=
      abs_logProd_sub_le hs (le_max_right M0 3) hm
    have hbn : |logProd s n - logProd s M| ≤ 240 / Real.log (M : ℝ) + 2 / (M : ℝ) :=
      abs_logProd_sub_le hs (le_max_right M0 3) hn
    have hMsmall : 240 / Real.log (M : ℝ) + 2 / (M : ℝ) < ε / 2 := by
      have hpos : 0 ≤ 240 / Real.log (M : ℝ) + 2 / (M : ℝ) := by
        have hM3 : 3 ≤ M := le_max_right M0 3
        have : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
        positivity
      have := hM0 M (le_max_left M0 3)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hpos] at this
    have htri : |logProd s m - logProd s n| ≤
        |logProd s m - logProd s M| + |logProd s n - logProd s M| := by
      have heq : logProd s m - logProd s n = (logProd s m - logProd s M) - (logProd s n - logProd s M) := by ring
      rw [heq]; exact abs_sub _ _
    linarith
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨g, hg, fun M hM => ?_⟩
  have ht : Tendsto (fun N => |logProd s N - logProd s M|) atTop (𝓝 |g - logProd s M|) :=
    (hg.sub tendsto_const_nhds).abs
  exact le_of_tendsto ht (eventually_atTop.mpr ⟨M, fun N hN => abs_logProd_sub_le hs hM hN⟩)

private noncomputable def G_log (s : ℝ) : ℝ :=
  if hs : 1 ≤ s then (exists_tendsto_logProd hs).choose else 0

private lemma tendsto_logProd_G_log {s : ℝ} (hs : 1 ≤ s) :
    Tendsto (logProd s) atTop (𝓝 (G_log s)) := by
  unfold G_log; rw [dif_pos hs]
  exact (exists_tendsto_logProd hs).choose_spec.1

private lemma abs_G_log_sub_logProd {s : ℝ} (hs : 1 ≤ s) {M : ℕ} (hM : 3 ≤ M) :
    |G_log s - logProd s M| ≤ 240 / Real.log (M : ℝ) + 2 / (M : ℝ) := by
  unfold G_log; rw [dif_pos hs]
  exact (exists_tendsto_logProd hs).choose_spec.2 M hM

private lemma tendsto_G_log_nhdsWithin :
    Tendsto G_log (𝓝[>] 1) (𝓝 (G_log 1)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hbound_zero : Tendsto (fun M : ℕ => 240 / Real.log (M : ℝ) + 2 / (M : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℕ => 240 / Real.log (M : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun M : ℕ => 2 / (M : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using h1.add h2
  obtain ⟨M0, hM0⟩ := (Metric.tendsto_atTop.mp hbound_zero) (ε / 3) (by linarith)
  let M := max M0 3
  have hM3 : 3 ≤ M := le_max_right M0 3
  have hMsmall : 240 / Real.log (M : ℝ) + 2 / (M : ℝ) < ε / 3 := by
    have hpos : 0 ≤ 240 / Real.log (M : ℝ) + 2 / (M : ℝ) := by
      have : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
      positivity
    have := hM0 M (le_max_left M0 3)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hpos] at this
  have hcont : ContinuousAt (fun s => logProd s M) 1 := by
    unfold logProd
    have hcont_sum : ∀ (S : Finset ℕ) (f : ℕ → ℝ → ℝ),
        (∀ p ∈ S, ContinuousAt (f p) 1) → ContinuousAt (fun s => ∑ p ∈ S, f p s) 1 := by
      intro S f hf
      induction S using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | insert a s ha ih =>
        have h1 := hf a (Finset.mem_insert_self a s)
        have h2 := ih (fun p hp => hf p (Finset.mem_insert_of_mem hp))
        have h12 : ContinuousAt (fun x => f a x + ∑ p ∈ s, f p x) 1 := h1.add h2
        simpa only [Finset.sum_insert ha] using h12
    refine hcont_sum _ _ fun p hp => ?_
    have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hp_pos : (0 : ℝ) < p := by positivity
    have h1_ne : 1 - chi4 p / (p : ℝ) ^ (1 : ℝ) ≠ 0 := by
      rw [Real.rpow_one]
      have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp3
      have hle : |chi4 p / (p : ℝ)| ≤ 1 / 3 := by
        rw [abs_div, abs_of_pos hp_pos]
        exact (div_le_div_of_nonneg_right (abs_chi4_le_one p) hp_pos.le).trans
          (one_div_le_one_div_of_le (by norm_num) hpr)
      have := (abs_le.mp hle).2
      linarith
    have hrpow : ContinuousAt (fun s : ℝ => (p : ℝ) ^ s) 1 :=
      ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl hp_pos.ne')
    exact (continuousAt_const.sub (continuousAt_const.div hrpow (by simpa using hp_pos.ne'))).log h1_ne
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont (ε / 3) (by linarith)
  refine ⟨δ, hδpos, fun s hs1 hdist => ?_⟩
  have hs_ge : 1 ≤ s := le_of_lt hs1
  have h1 := abs_G_log_sub_logProd hs_ge hM3
  have h2 := abs_G_log_sub_logProd le_rfl hM3
  have h3 : |logProd s M - logProd 1 M| < ε / 3 := by
    have := hδ hdist; rwa [Real.dist_eq] at this
  rw [Real.dist_eq]
  have htri : |G_log s - G_log 1| ≤
      |G_log s - logProd s M| + |logProd s M - logProd 1 M| + |G_log 1 - logProd 1 M| := by
    have heq : G_log s - G_log 1 =
        (G_log s - logProd s M) + (logProd s M - logProd 1 M) - (G_log 1 - logProd 1 M) := by ring
    rw [heq]
    exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

private lemma exp_logProd_eq (s : ℝ) (hs : 1 ≤ s) (N : ℕ) :
    Real.exp (logProd s N) =
      ∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime, (1 - chi4 p / (p : ℝ) ^ s) := by
  unfold logProd
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hrpow : (p : ℝ) ≤ (p : ℝ) ^ s := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ p) hs
  have hpos : 0 < 1 - chi4 p / (p : ℝ) ^ s := by
    have hle : chi4 p / (p : ℝ) ^ s ≤ 1 / 3 := by
      calc chi4 p / (p : ℝ) ^ s ≤ |chi4 p| / (p : ℝ) ^ s :=
            div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ 1 / (p : ℝ) ^ s := div_le_div_of_nonneg_right (abs_chi4_le_one p) (by positivity)
        _ ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (hpr.trans hrpow)
    linarith
  exact Real.exp_log hpos

private lemma summable_chi4_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => chi4 n / (n : ℝ) ^ s) := by
  have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ s)⁻¹) := (Real.summable_nat_rpow_inv (p := s)).mpr hs
  refine Summable.of_norm_bounded (g := fun n : ℕ => ((n : ℝ) ^ s)⁻¹) h1 fun n => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) s), div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) s)) (abs_chi4_le_one n)

private noncomputable def L_s (s : ℝ) : ℝ := ∑' n : ℕ, chi4 n / (n : ℝ) ^ s

private lemma euler_sieve_step {s : ℝ} (hs : 1 < s) (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime)
    {p : ℕ} (hp : p.Prime) (hpS : p ∉ S) :
    (1 - chi4 p / (p : ℝ) ^ s) *
      (∑' n : ℕ, if (∀ q ∈ S, ¬ q ∣ n) then chi4 n / (n : ℝ) ^ s else 0) =
      ∑' n : ℕ, if (∀ q ∈ insert p S, ¬ q ∣ n) then chi4 n / (n : ℝ) ^ s else 0 := by
  let a (n : ℕ) : ℝ := if (∀ q ∈ S, ¬ q ∣ n) then chi4 n / (n : ℝ) ^ s else 0
  let c : ℝ := chi4 p / (p : ℝ) ^ s
  let b (n : ℕ) : ℝ := if p ∣ n then c * a (n / p) else 0
  have ha_sum : Summable a := by
    refine Summable.of_norm_bounded ((Real.summable_nat_rpow_inv (p := s)).mpr hs) fun n => ?_
    rw [Real.norm_eq_abs]; dsimp [a]; split_ifs
    · rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) s), div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) s)) (abs_chi4_le_one n)
    · rw [abs_zero]; exact inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) s)
  have hca_sum : Summable (fun m => c * a m) := ha_sum.mul_left c
  have hb_has : HasSum b (∑' m, c * a m) := by
    have hinj : Function.Injective (fun m : ℕ => p * m) := fun m1 m2 h => Nat.eq_of_mul_eq_mul_left hp.pos h
    have hcomp : ∀ m, b (p * m) = c * a m := fun m => by
      dsimp [b]; rw [if_pos (dvd_mul_right p m), Nat.mul_div_cancel_left m hp.pos]
    have hsupp : ∀ n, n ∉ Set.range (fun m : ℕ => p * m) → b n = 0 := fun n hn => by
      dsimp [b]; rw [if_neg]; intro hd; obtain ⟨m, rfl⟩ := hd; exact hn ⟨m, rfl⟩
    rw [← tsum_congr hcomp]
    have hhas := (hca_sum.congr fun m => (hcomp m).symm).hasSum
    exact (Function.Injective.hasSum_iff hinj hsupp).mp hhas
  have hb_sum : Summable b := hb_has.summable
  have htsum_b : ∑' n, b n = c * ∑' n, a n := by
    rw [hb_has.tsum_eq, tsum_mul_left]
  calc (1 - c) * ∑' n, a n = (∑' n, a n) - c * ∑' n, a n := by ring
    _ = (∑' n, a n) - ∑' n, b n := by rw [htsum_b]
    _ = ∑' n, (a n - b n) := (ha_sum.tsum_sub hb_sum).symm
    _ = ∑' n, if (∀ q ∈ insert p S, ¬ q ∣ n) then chi4 n / (n : ℝ) ^ s else 0 := by
        refine tsum_congr fun n => ?_
        by_cases hpn : p ∣ n
        · have hrhs : ¬ ∀ q ∈ insert p S, ¬ q ∣ n := fun h => h p (Finset.mem_insert_self p S) hpn
          rw [if_neg hrhs]
          obtain ⟨m, rfl⟩ := hpn
          rcases eq_or_ne m 0 with rfl | hm0
          · simp [a, b, chi4_zero]
          · dsimp [a, b]
            rw [if_pos (dvd_mul_right p m), Nat.mul_div_cancel_left m hp.pos]
            have hiff : (∀ q ∈ S, ¬ q ∣ p * m) ↔ (∀ q ∈ S, ¬ q ∣ m) := by
              constructor
              · intro h q hq hqm; exact h q hq (dvd_mul_of_dvd_right hqm p)
              · intro h q hq hqpm
                rcases (hS q hq).dvd_mul.mp hqpm with hqp | hqm
                · have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq (hS q hq) hp).mp hqp
                  exact hpS (hqeq ▸ hq)
                · exact h q hq hqm
            by_cases hmS : ∀ q ∈ S, ¬ q ∣ m
            · rw [if_pos (hiff.mpr hmS), if_pos hmS]
              dsimp [c]
              rw [chi4_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg p) (Nat.cast_nonneg m)]
              ring
            · rw [if_neg (fun h => hmS (hiff.mp h)), if_neg hmS, mul_zero, sub_self]
        · have hiff : (∀ q ∈ insert p S, ¬ q ∣ n) ↔ (∀ q ∈ S, ¬ q ∣ n) := by
            constructor
            · intro h q hq; exact h q (Finset.mem_insert_of_mem hq)
            · intro h q hq
              rcases Finset.mem_insert.mp hq with rfl | hqS
              · exact hpn
              · exact h q hqS
          dsimp [a, b]
          rw [if_neg hpn, sub_zero]
          by_cases hnS : ∀ q ∈ S, ¬ q ∣ n
          · rw [if_pos hnS, if_pos (hiff.mpr hnS)]
          · rw [if_neg hnS, if_neg (fun h => hnS (hiff.mp h))]

private lemma euler_sieve_finset {s : ℝ} (hs : 1 < s) (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    (∏ p ∈ S, (1 - chi4 p / (p : ℝ) ^ s)) * L_s s =
      ∑' n : ℕ, if (∀ q ∈ S, ¬ q ∣ n) then chi4 n / (n : ℝ) ^ s else 0 := by
  induction S using Finset.induction_on with
  | empty => simp [L_s]
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpS, mul_assoc, ih hS']
    exact euler_sieve_step hs S hS' hp hpS

private lemma exp_G_log_mul_L_s {s : ℝ} (hs : 1 < s) :
    Real.exp (G_log s) * L_s s = 1 := by
  have ht1 : Tendsto (fun N => Real.exp (logProd s N) * L_s s) atTop (𝓝 (Real.exp (G_log s) * L_s s)) :=
    ((Real.continuous_exp.tendsto (G_log s)).comp (tendsto_logProd_G_log hs.le)).mul tendsto_const_nhds
  have hrpow_sum : Summable (fun n : ℕ => ((n : ℝ) ^ s)⁻¹) :=
    (Real.summable_nat_rpow_inv (p := s)).mpr hs
  have htail : Tendsto (fun N : ℕ => ∑' n : ℕ, if N < n then ((n : ℝ) ^ s)⁻¹ else 0) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N => (∑' n : ℕ, ((n : ℝ) ^ s)⁻¹) - ∑ n ∈ Finset.range (N + 1), ((n : ℝ) ^ s)⁻¹)
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ∑' n : ℕ, ((n : ℝ) ^ s)⁻¹)).sub
        (hrpow_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    refine h1.congr fun N => ?_
    have hsplit := hrpow_sum.sum_add_tsum_nat_add (N + 1)
    have hsum_ite : Summable (fun n : ℕ => if N < n then ((n : ℝ) ^ s)⁻¹ else 0) :=
      hrpow_sum.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
        (fun n => by
          split_ifs
          · exact le_rfl
          · positivity)
    have hite : (∑' n : ℕ, if N < n then ((n : ℝ) ^ s)⁻¹ else 0) =
        ∑' k, (((k + (N + 1) : ℕ) : ℝ) ^ s)⁻¹ := by
      rw [← hsum_ite.sum_add_tsum_nat_add (N + 1)]
      have hz : ∑ i ∈ Finset.range (N + 1), (if N < i then ((i : ℝ) ^ s)⁻¹ else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => if_neg (by have := Finset.mem_range.mp hi; omega)
      rw [hz, zero_add]
      exact tsum_congr fun k => if_pos (by omega)
    rw [hite]; linarith
  have ht2 : Tendsto (fun N => Real.exp (logProd s N) * L_s s - 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ htail
    filter_upwards [eventually_ge_atTop 3] with N hN
    rw [Real.norm_eq_abs, exp_logProd_eq s hs.le N]
    let S := (Finset.Icc 3 N).filter Nat.Prime
    have hS : ∀ q ∈ S, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2
    rw [euler_sieve_finset hs S hS]
    let f (n : ℕ) : ℝ := if (∀ q ∈ S, ¬ q ∣ n) then chi4 n / (n : ℝ) ^ s else 0
    have hf_sum : Summable f := by
      refine Summable.of_norm_bounded hrpow_sum fun n => ?_
      rw [Real.norm_eq_abs]; dsimp [f]; split_ifs
      · rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) s), div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) s)) (abs_chi4_le_one n)
      · rw [abs_zero]; exact inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) s)
    have hf1 : f 1 = 1 := by
      dsimp [f]
      rw [if_pos (fun q hq hq1 => (hS q hq).not_dvd_one hq1), chi4_one, Nat.cast_one, Real.one_rpow, div_one]
    have hf_mid : ∀ n, n ≤ N → n ≠ 1 → f n = 0 := by
      intro n hn hne1
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [f, chi4_zero]
      · by_cases h2 : 2 ∣ n
        · simp [f, chi4_even h2]
        · dsimp [f]; rw [if_neg]; push Not
          have hn2 : 2 ≤ n := by omega
          have hmin_pr : n.minFac.Prime := Nat.minFac_prime hne1
          have hmin_dvd : n.minFac ∣ n := Nat.minFac_dvd n
          have hmin_ne2 : n.minFac ≠ 2 := fun h => h2 (h ▸ hmin_dvd)
          have hmin3 : 3 ≤ n.minFac := by have := hmin_pr.two_le; omega
          have hminN : n.minFac ≤ N := (Nat.minFac_le (by omega)).trans hn
          exact ⟨n.minFac, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmin3, hminN⟩, hmin_pr⟩, hmin_dvd⟩
    rw [hf_sum.tsum_eq_add_tsum_ite 1, hf1, add_sub_cancel_left]
    have hite_sum : Summable (fun n => if N < n then ((n : ℝ) ^ s)⁻¹ else 0) :=
      hrpow_sum.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
        (fun n => by
          split_ifs
          · exact le_rfl
          · positivity)
    have hrem_sum : Summable (fun n => if n = 1 then (0 : ℝ) else f n) := by
      refine Summable.of_norm_bounded hite_sum fun n => ?_
      by_cases hgt : N < n
      · rw [if_pos hgt, if_neg (by omega : n ≠ 1), Real.norm_eq_abs]
        dsimp [f]; split_ifs
        · rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) s), div_eq_mul_inv]
          exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) s)) (abs_chi4_le_one n)
        · rw [abs_zero]; exact inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) s)
      · rw [if_neg hgt]
        by_cases h1 : n = 1
        · simp [h1]
        · rw [if_neg h1, hf_mid n (by omega) h1, norm_zero]
    have hnorm : |∑' n, if n = 1 then (0 : ℝ) else f n| ≤
        ∑' n, ‖if n = 1 then (0 : ℝ) else f n‖ :=
      norm_tsum_le_tsum_norm hrem_sum.norm
    refine hnorm.trans (hrem_sum.norm.tsum_le_tsum (fun n => ?_) hite_sum)
    by_cases hgt : N < n
    · rw [if_pos hgt, if_neg (by omega : n ≠ 1), Real.norm_eq_abs]
      dsimp [f]; split_ifs
      · rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) s), div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) s)) (abs_chi4_le_one n)
      · rw [abs_zero]; exact inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) s)
    · rw [if_neg hgt]
      by_cases h1 : n = 1
      · simp [h1]
      · rw [if_neg h1, hf_mid n (by omega) h1, norm_zero]
  have ht1' : Tendsto (fun N => Real.exp (logProd s N) * L_s s) atTop (𝓝 1) := by
    simpa using ht2.add (tendsto_const_nhds (x := (1 : ℝ)))
  exact tendsto_nhds_unique ht1 ht1'

private lemma L_s_eq_paired {s : ℝ} (hs : 1 < s) :
    L_s s = ∑' k : ℕ, (1 / (4 * (k : ℝ) + 1) ^ s - 1 / (4 * (k : ℝ) + 3) ^ s) := by
  have hpair_sum : Summable (fun k : ℕ => 1 / (4 * (k : ℝ) + 1) ^ s - 1 / (4 * (k : ℝ) + 3) ^ s) := by
    have h1 : Summable (fun k : ℕ => 1 / (4 * (k : ℝ) + 1) ^ s) := by
      have h := (Real.summable_nat_rpow_inv (p := s)).mpr hs
      refine (h.comp_injective (fun a b hab => by dsimp at hab; omega : Function.Injective fun k => 4 * k + 1)).congr fun k => ?_
      dsimp only [Function.comp_def]; push_cast; rw [one_div]
    have h2 : Summable (fun k : ℕ => 1 / (4 * (k : ℝ) + 3) ^ s) := by
      have h := (Real.summable_nat_rpow_inv (p := s)).mpr hs
      refine (h.comp_injective (fun a b hab => by dsimp at hab; omega : Function.Injective fun k => 4 * k + 3)).congr fun k => ?_
      dsimp only [Function.comp_def]; push_cast; rw [one_div]
    exact h1.sub h2
  have hpartial : ∀ m : ℕ,
      ∑ n ∈ Finset.range (4 * m), chi4 n / (n : ℝ) ^ s =
        ∑ k ∈ Finset.range m, (1 / (4 * (k : ℝ) + 1) ^ s - 1 / (4 * (k : ℝ) + 3) ^ s) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : Finset.range (4 * (m + 1)) =
          Finset.range (4 * m) ∪ {4 * m, 4 * m + 1, 4 * m + 2, 4 * m + 3} := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega
      have hdisj : Disjoint (Finset.range (4 * m)) {4 * m, 4 * m + 1, 4 * m + 2, 4 * m + 3} := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_range] at hx1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx2; omega
      rw [hsplit, Finset.sum_union hdisj, ih, Finset.sum_range_succ]
      rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_insert (by simp only [Finset.mem_singleton]; omega), Finset.sum_singleton,
        chi4_four_mul, chi4_four_mul_add_one, chi4_four_mul_add_two, chi4_four_mul_add_three]
      push_cast
      ring
  have ht1 : Tendsto (fun m => ∑ n ∈ Finset.range (4 * m), chi4 n / (n : ℝ) ^ s) atTop (𝓝 (L_s s)) := by
    have h4 : Tendsto (fun m : ℕ => 4 * m) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => by omega⟩
    exact (summable_chi4_rpow hs).hasSum.tendsto_sum_nat.comp h4
  have ht2 : Tendsto (fun m => ∑ k ∈ Finset.range m,
      (1 / (4 * (k : ℝ) + 1) ^ s - 1 / (4 * (k : ℝ) + 3) ^ s)) atTop
      (𝓝 (∑' k : ℕ, (1 / (4 * (k : ℝ) + 1) ^ s - 1 / (4 * (k : ℝ) + 3) ^ s))) :=
    hpair_sum.hasSum.tendsto_sum_nat
  simp_rw [hpartial] at ht1
  exact tendsto_nhds_unique ht1 ht2

private lemma tendsto_L_s_nhdsWithin : Tendsto L_s (𝓝[>] 1) (𝓝 L) := by
  have hbound_sum : Summable (fun k : ℕ => (4 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
    have h := (Real.summable_nat_rpow_inv (p := 2)).mpr (by norm_num)
    refine ((h.comp_injective Nat.succ_injective).mul_left 4).congr fun k => ?_
    dsimp only [Function.comp_def]; push_cast; rw [Real.rpow_two, div_eq_mul_inv]
  have hdom : Tendsto (fun s : ℝ => ∑' k : ℕ, (1 / (4 * (k : ℝ) + 1) ^ s - 1 / (4 * (k : ℝ) + 3) ^ s))
      (𝓝[>] 1) (𝓝 L) := by
    unfold L
    refine tendsto_tsum_of_dominated_convergence hbound_sum ?_ ?_
    · intro k
      have h1 : ContinuousAt (fun s : ℝ => 1 / (4 * (k : ℝ) + 1) ^ s) 1 :=
        continuousAt_const.div
          (ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl (by positivity)))
          (by positivity)
      have h2 : ContinuousAt (fun s : ℝ => 1 / (4 * (k : ℝ) + 3) ^ s) 1 :=
        continuousAt_const.div
          (ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl (by positivity)))
          (by positivity)
      have hsub : Tendsto (fun s : ℝ => 1 / (4 * (k : ℝ) + 1) ^ s - 1 / (4 * (k : ℝ) + 3) ^ s)
          (𝓝[>] 1) (𝓝 (1 / (4 * (k : ℝ) + 1) ^ (1 : ℝ) - 1 / (4 * (k : ℝ) + 3) ^ (1 : ℝ))) :=
        (h1.sub h2).tendsto.mono_left nhdsWithin_le_nhds
      simpa [leibnizTerm] using hsub
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with s hs k
      have hs1 : 1 < s := hs.1
      have hs2 : s ≤ 2 := hs.2.le
      have ha : (0 : ℝ) < 4 * k + 1 := by positivity
      have hb : (0 : ℝ) < 4 * k + 3 := by positivity
      have hab : (4 * (k : ℝ) + 1) ≤ 4 * k + 3 := by linarith
      have hnn : 0 ≤ 1 / (4 * (k : ℝ) + 1) ^ s - 1 / (4 * (k : ℝ) + 3) ^ s := by
        have hle := Real.rpow_le_rpow ha.le hab (by linarith : (0 : ℝ) ≤ s)
        have := one_div_le_one_div_of_le (Real.rpow_pos_of_pos ha s) hle
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hratio_pos : 0 < (4 * (k : ℝ) + 1) / (4 * (k : ℝ) + 3) := div_pos ha hb
      have hratio_le : (4 * (k : ℝ) + 1) / (4 * (k : ℝ) + 3) ≤ 1 := (div_le_one hb).mpr hab
      have hrpow_cmp : ((4 * (k : ℝ) + 1) / (4 * (k : ℝ) + 3)) ^ (2 : ℝ) ≤
          ((4 * (k : ℝ) + 1) / (4 * (k : ℝ) + 3)) ^ s :=
        Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le hs2
      have hfac : 1 / (4 * (k : ℝ) + 1) ^ s - 1 / (4 * (k : ℝ) + 3) ^ s =
          (1 / (4 * (k : ℝ) + 1) ^ s) * (1 - ((4 * (k : ℝ) + 1) / (4 * (k : ℝ) + 3)) ^ s) := by
        rw [Real.div_rpow ha.le hb.le]
        have ha_s : (4 * (k : ℝ) + 1) ^ s ≠ 0 := (Real.rpow_pos_of_pos ha s).ne'
        have hb_s : (4 * (k : ℝ) + 3) ^ s ≠ 0 := (Real.rpow_pos_of_pos hb s).ne'
        field_simp [ha_s, hb_s]
      rw [hfac]
      have hge1 : (4 * (k : ℝ) + 1) ≤ (4 * (k : ℝ) + 1) ^ s := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 4 * k + 1) hs1.le
      have hinv1 : 1 / (4 * (k : ℝ) + 1) ^ s ≤ 1 / (4 * (k : ℝ) + 1) :=
        one_div_le_one_div_of_le ha hge1
      have hdiff2 : 1 - ((4 * (k : ℝ) + 1) / (4 * (k : ℝ) + 3)) ^ (2 : ℝ) =
          (16 * (k : ℝ) + 8) / (4 * (k : ℝ) + 3) ^ 2 := by
        rw [Real.rpow_two]
        field_simp [hb.ne']; ring
      have hmul : (1 / (4 * (k : ℝ) + 1) ^ s) * (1 - ((4 * (k : ℝ) + 1) / (4 * (k : ℝ) + 3)) ^ s) ≤
          (1 / (4 * (k : ℝ) + 1)) * ((16 * (k : ℝ) + 8) / (4 * (k : ℝ) + 3) ^ 2) := by
        refine mul_le_mul hinv1 (by linarith [hrpow_cmp, hdiff2])
          (by
            have : ((4 * (k : ℝ) + 1) / (4 * (k : ℝ) + 3)) ^ s ≤ 1 :=
              Real.rpow_le_one hratio_pos.le hratio_le (by linarith)
            linarith)
          (by positivity)
      refine hmul.trans ?_
      have hden_pos : (0 : ℝ) < (4 * (k : ℝ) + 1) * (4 * (k : ℝ) + 3) ^ 2 := by positivity
      have heq : (1 / (4 * (k : ℝ) + 1)) * ((16 * (k : ℝ) + 8) / (4 * (k : ℝ) + 3) ^ 2) =
          (16 * (k : ℝ) + 8) / ((4 * (k : ℝ) + 1) * (4 * (k : ℝ) + 3) ^ 2) := by
        field_simp [ha.ne', hb.ne']
      rw [heq, div_le_div_iff₀ hden_pos (by positivity)]
      nlinarith
  refine hdom.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (L_s_eq_paired hs).symm

private def Q (N : ℕ) : ℝ :=
  ∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime, (1 - chi4 p / (p : ℝ))

private lemma tendsto_Q : Tendsto Q atTop (𝓝 L⁻¹) := by
  have hexp_lim : Tendsto (fun s => Real.exp (G_log s) * L_s s) (𝓝[>] 1) (𝓝 (Real.exp (G_log 1) * L)) :=
    ((Real.continuous_exp.tendsto (G_log 1)).comp tendsto_G_log_nhdsWithin).mul tendsto_L_s_nhdsWithin
  have hconst_lim : Tendsto (fun s => Real.exp (G_log s) * L_s s) (𝓝[>] 1) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (exp_G_log_mul_L_s hs).symm
  have hprod1 : Real.exp (G_log 1) * L = 1 := tendsto_nhds_unique hexp_lim hconst_lim
  have hval : Real.exp (G_log 1) = L⁻¹ := by
    have hLne : L ≠ 0 := L_pos.ne'
    calc Real.exp (G_log 1) = Real.exp (G_log 1) * L * L⁻¹ := by field_simp [hLne]
      _ = 1 * L⁻¹ := by rw [hprod1]
      _ = L⁻¹ := one_mul _
  have hQ_eq : Q = fun N => Real.exp (logProd 1 N) := by
    funext N
    have h := (exp_logProd_eq 1 le_rfl N).symm
    simpa [Q] using h
  rw [hQ_eq, ← hval]
  exact (Real.continuous_exp.tendsto (G_log 1)).comp (tendsto_logProd_G_log le_rfl)

/- Section 5: Factor B(N) = Q(N) * C_err(N) and final dyadic limit -/

private lemma B_eq_Q_mul_C_err (N : ℕ) : B N = Q N * C_err N := by
  have hQ_eq : Q N = ∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
      (if p = 2 then 1 else 1 - chi4 p / (p : ℝ)) := by
    unfold Q
    by_cases hN2 : 2 ≤ N
    · have hsplit : (Finset.Icc 2 N).filter Nat.Prime =
          insert 2 ((Finset.Icc 3 N).filter Nat.Prime) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
        constructor
        · rintro ⟨⟨h2, hN⟩, hp⟩
          by_cases hp2 : p = 2
          · exact Or.inl hp2
          · exact Or.inr ⟨⟨by omega, hN⟩, hp⟩
        · rintro (rfl | ⟨⟨h3, hN⟩, hp⟩)
          · exact ⟨⟨le_rfl, hN2⟩, Nat.prime_two⟩
          · exact ⟨⟨by omega, hN⟩, hp⟩
      have hnot2 : 2 ∉ (Finset.Icc 3 N).filter Nat.Prime := by simp
      rw [hsplit, Finset.prod_insert hnot2, if_pos rfl, one_mul]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      rw [if_neg (by omega : p ≠ 2)]
    · have he1 : (Finset.Icc 3 N).filter Nat.Prime = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      have he2 : (Finset.Icc 2 N).filter Nat.Prime = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [he1, he2, Finset.prod_empty, Finset.prod_empty]
  rw [hQ_eq]
  unfold B C_err
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpr : p.Prime := (Finset.mem_filter.mp hp).2
  by_cases hp2 : p = 2
  · simp [hp2, cErr]
  · have hodd : p % 2 = 1 := hpr.eq_two_or_odd.resolve_left hp2
    by_cases hp1 : p % 4 = 1
    · have hc : chi4 p = 1 := by unfold chi4; simp [hp1]
      have hp5 : 5 ≤ p := by have := hpr.two_le; omega
      have hp5r : (5 : ℝ) ≤ p := by exact_mod_cast hp5
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1n : (p : ℝ) - 1 ≠ 0 := by linarith
      simp only [hp2, hp1, cErr, hc, ↓reduceIte]
      field_simp [hp0, hp1n]
    · have hp3 : p % 4 = 3 := by omega
      have hc : chi4 p = -1 := by unfold chi4; simp [hp3]
      have hp3r : (3 : ℝ) ≤ p := by have := hpr.two_le; exact_mod_cast (show 3 ≤ p by omega)
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1n : (p : ℝ) - 1 ≠ 0 := by linarith
      have hp21 : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      simp only [hp2, hp1, cErr, hc, ↓reduceIte]
      field_simp [hp0, hp1n, hp21]
      ring

private lemma tendsto_B : Tendsto B atTop (𝓝 (L⁻¹ * H_sum⁻¹)) := by
  have heq : B = fun N => Q N * C_err N := funext B_eq_Q_mul_C_err
  rw [heq]
  exact tendsto_Q.mul tendsto_C_err

end

end OMA.A005528R3H1

theorem OMA.solution : OMA.R_oeis_a005528_R3.H1 := by
  classical
  open Filter Finset OMA.A005528R3H1 in
  dsimp only [OMA.R_oeis_a005528_R3.H1]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c0 : ℝ := L⁻¹ * H_sum⁻¹
  have hB : Tendsto B atTop (nhds c0) := tendsto_B
  have hF : Tendsto (fun j : ℕ => ∑ d ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), F d / (d : ℝ))
      atTop (nhds (H_sum * (L * Real.log 2))) := tendsto_dyadic_F
  have hmain : Tendsto (fun j : ℕ =>
      (c0 / Real.log 2) * ∑ d ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), F d / (d : ℝ))
      atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := c0 / Real.log 2)).mul hF
    have hval : (c0 / Real.log 2) * (H_sum * (L * Real.log 2)) = 1 := by
      dsimp [c0]
      field_simp [L_pos.ne', H_sum_pos.ne', hlog2.ne']
    rwa [hval] at h
  have herr : Tendsto (fun j : ℕ =>
      (∑ d ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
        (((Finset.range d).filter (fun r => d ∣ r ^ 2 + 1)).card : ℝ) *
          (∏ p ∈ (Finset.Icc 2 d).filter Nat.Prime,
            if p = 2 then (if 2 ∣ d then (2 : ℝ) else 1)
            else if p ∣ d then 1
            else if p % 4 = 1 then ((p : ℝ) - 2) / (p - 1) else (p : ℝ) / (p - 1)) /
          ((d : ℝ) * Real.log 2)) -
      (c0 / Real.log 2) * ∑ d ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), F d / (d : ℝ))
      atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let M : ℝ := H_sum * (L * Real.log 2) + 1
    have hMpos : 0 < M := by
      have hHpos := H_sum_pos
      have hLpos := L_pos
      positivity
    obtain ⟨J1, hJ1'⟩ := (Metric.tendsto_atTop.mp hF) 1 zero_lt_one
    have hJ1 : ∀ j ≥ J1, ∑ d ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), F d / (d : ℝ) ≤ M := by
      intro j hj
      have hdj := hJ1' j hj
      rw [Real.dist_eq] at hdj
      linarith [(abs_lt.mp hdj).2]
    let δ : ℝ := ε * Real.log 2 / (2 * M)
    have hδpos : 0 < δ := by positivity
    obtain ⟨D0, hD0⟩ := (Metric.tendsto_atTop.mp hB) δ hδpos
    refine ⟨max J1 D0, fun j hj => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hrewrite : (∑ d ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
        (((Finset.range d).filter (fun r => d ∣ r ^ 2 + 1)).card : ℝ) *
          (∏ p ∈ (Finset.Icc 2 d).filter Nat.Prime,
            if p = 2 then (if 2 ∣ d then (2 : ℝ) else 1)
            else if p ∣ d then 1
            else if p % 4 = 1 then ((p : ℝ) - 2) / (p - 1) else (p : ℝ) / (p - 1)) /
          ((d : ℝ) * Real.log 2)) -
        (c0 / Real.log 2) * ∑ d ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), F d / (d : ℝ) =
        ∑ d ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
          ((B d - c0) / Real.log 2) * (F d / (d : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd1 : 1 ≤ d := (Nat.one_le_pow j 2 (by decide)).trans (Finset.mem_Ico.mp hd).1
      have hw := weight_eq_B_mul_F d hd1
      unfold roots at hw
      rw [hw]
      ring
    rw [hrewrite]
    have hle1 : |∑ d ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), ((B d - c0) / Real.log 2) * (F d / (d : ℝ))| ≤
        (δ / Real.log 2) * ∑ d ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), F d / (d : ℝ) := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
      have hdD0 : D0 ≤ d := by
        have h1 : D0 ≤ j := (le_max_right J1 D0).trans hj
        have h2 : j < 2 ^ j := Nat.lt_two_pow_self
        have h3 : 2 ^ j ≤ d := (Finset.mem_Ico.mp hd).1
        omega
      have hBd : |B d - c0| ≤ δ := by
        have := hD0 d hdD0
        rw [Real.dist_eq] at this
        exact this.le
      rw [abs_mul, abs_div, abs_of_pos hlog2,
        abs_of_nonneg (div_nonneg (F_nonneg d) (Nat.cast_nonneg d))]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hBd hlog2.le)
        (div_nonneg (F_nonneg d) (Nat.cast_nonneg d))
    have hFM : ∑ d ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), F d / (d : ℝ) ≤ M :=
      hJ1 j ((le_max_left J1 D0).trans hj)
    have hle2 : (δ / Real.log 2) * ∑ d ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), F d / (d : ℝ) ≤ ε / 2 := by
      calc (δ / Real.log 2) * ∑ d ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), F d / (d : ℝ)
          ≤ (δ / Real.log 2) * M := mul_le_mul_of_nonneg_left hFM (by positivity)
        _ = ε / 2 := by
            dsimp [δ]
            field_simp [hlog2.ne', hMpos.ne']
    linarith
  simpa only [sub_add_cancel, zero_add] using herr.add hmain
