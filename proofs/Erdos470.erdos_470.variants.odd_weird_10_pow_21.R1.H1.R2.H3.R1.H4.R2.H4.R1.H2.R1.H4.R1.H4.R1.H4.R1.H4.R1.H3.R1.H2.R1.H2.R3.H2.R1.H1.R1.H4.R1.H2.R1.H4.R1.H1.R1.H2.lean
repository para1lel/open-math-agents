import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1

/-! The 277 branch of @AndrewRegnier's reduction (PR #261939).
The fixed prefix is so close to abundant that the two smallest of the three
remaining prime factors already make it abundant, even at exponent one.
This uses the same proper-divisor obstruction as @Smart-turtle's 823 case
(desk note #2437175), here with an integer AM–GM estimate.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

private def B : ℕ := 3^3 * 7 * 13^2 * 19 * 31 * 277

private lemma short_product (x y z : ℕ) (hx : x ≤ y) (hy : y ≤ z)
    (bound : B*x*y*z < 10^21) : x*y < 5780^2 := by
  by_contra! h
  have hz : 5780 ≤ z := by
    by_contra! hz
    have := Nat.mul_le_mul (hx.trans hy) hy
    nlinarith
  rw [mul_assoc B x y] at bound
  have := Nat.mul_le_mul (Nat.mul_le_mul_left B h) hz
  exact (by decide : ¬ B * 5780^2 * 5780 < 10^21) (this.trans_lt bound)

private lemma pair_bound (x y : ℕ) (h : x*y < 5780^2) : 2*(x*y) ≤ 5780*(x+y) := by
  rcases le_total 11560 (x+y) with a|a
  · omega
  · have hs : 4*(x*y) ≤ (x+y)*(x+y) := by nlinarith [sq_nonneg ((x : ℤ)-y)]
    have := Nat.mul_le_mul_right (x+y) a
    nlinarith

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  simpa [Finset.sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i := 1) hp

private lemma sigma_prefix : σ 1 B = 10418995200 := by
  unfold B
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7*13^2*19*31) 277),
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7*13^2*19) 31),
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7*13^2) 19),
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7) (13^2)),
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3) 7),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 13),
      sigma_prime (by decide : Nat.Prime 7),sigma_prime (by decide : Nat.Prime 19),
      sigma_prime (by decide : Nat.Prime 31),sigma_prime (by norm_num : Nat.Prime 277)]
  norm_num [Finset.sum_range_succ]

private lemma coprime_prefix {p : ℕ} (hp : p.Prime) (h : 277 < p) : B.Coprime p := by
  have aux (q : ℕ) (h₀ : 0 < q) (h₁ : q ≤ 277) : q.Coprime p := by
    exact (hp.coprime_iff_not_dvd.mpr fun d => (h₁.trans_lt h).not_ge (Nat.le_of_dvd h₀ d)).symm
  exact ((((((aux 3 (by decide) (by decide)).pow_left 3).mul_left
    (aux 7 (by decide) (by decide))).mul_left ((aux 13 (by decide) (by decide)).pow_left 2)).mul_left
    (aux 19 (by decide) (by decide))).mul_left (aux 31 (by decide) (by decide))).mul_left
    (aux 277 (by decide) (by decide))

private lemma abundant_pair (x y : ℕ) (hx : 277 < x) (hxy : x < y)
    (px : x.Prime) (py : y.Prime) (h : x*y < 5780^2) : ¬ (B*x*y).Deficient := by
  intro bad
  have co : x.Coprime y :=
    (py.coprime_iff_not_dvd.mpr fun d => hxy.not_ge (Nat.le_of_dvd px.pos d)).symm
  have lt : σ 1 (B*x*y) < 2*(B*x*y) := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at bad
    omega
  rw [isMultiplicative_sigma.map_mul_of_coprime ((coprime_prefix py (hx.trans hxy)).mul_left co),
    isMultiplicative_sigma.map_mul_of_coprime (coprime_prefix px hx),sigma_prefix,
    sigma_prime px,sigma_prime py] at lt
  unfold B at lt
  nlinarith only [lt,pair_bound x y h,Nat.zero_le (x*y),Nat.zero_le (x+y)]

private def product (xs : List (ℕ × ℕ)) := (xs.map fun (p,e) => p^e).prod

private lemma prefix_dvd {slots : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ (fun s x => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧
      (s.2.2 = true → s.2.1 = x.2)) slots xs) :
    (slots.map fun s => s.1 ^ s.2.1).prod ∣ product xs := by
  induction h with
  | nil => exact dvd_refl 1
  | cons h _ ih =>
    simp only [product, List.map_cons,List.prod_cons] at ih ⊢
    apply Nat.mul_dvd_mul _ ih
    rw [h.2.1]
    exact Nat.pow_dvd_pow _ h.2.2.1

private lemma product_pos {xs : List (ℕ × ℕ)} (h : ∀ x ∈ xs, x.1.Prime) : 0 < product xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons p xs ih =>
    change 0 < p.1 ^ p.2 * product xs
    exact Nat.mul_pos (pow_pos (h p (by simp)).pos _) (ih fun q hq => h q (by simp [hq]))

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro xs ys spec ord
  change product (xs ++ ys) < 10^21 → (product (xs ++ ys)).Weird →
    (∀ d ∈ (product (xs ++ ys)).properDivisors, d.Deficient) → False
  intro bound _ prim
  obtain ⟨slots,tail,len⟩ := spec
  obtain ⟨⟨x,i⟩,⟨y,j⟩,⟨z,k⟩,rfl⟩ := List.length_eq_three.mp len
  rcases tail with ⟨hx,_,px,_,hi,hy,_,py,_,hj,hz,_,_,_,hk,_⟩
  let n := product (xs ++ [(x,i),(y,j),(z,k)])
  have div : B*x*y*z ∣ n := by
    have db : B ∣ product xs := prefix_dvd slots
    have dx : x ∣ x^i := dvd_pow_self x hi.ne'
    have dy : y ∣ y^j := dvd_pow_self y hj.ne'
    have dz : z ∣ z^k := dvd_pow_self z hk.ne'
    rw [mul_assoc B x y,mul_assoc B (x*y) z,mul_assoc x y z]
    unfold n product
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one]
    exact Nat.mul_dvd_mul db (Nat.mul_dvd_mul dx (Nat.mul_dvd_mul dy dz))
  have le := Nat.le_of_dvd (product_pos ord.1) div
  have hh := short_product x y z (by omega) (by omega) (le.trans_lt bound)
  have mem : B*x*y ∈ n.properDivisors := by
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) div,lt_of_lt_of_le ?_ le⟩
    have bp : 0 < B := by decide
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left (show 1 < z by omega)
      (Nat.mul_pos (Nat.mul_pos bp px.pos) py.pos)
  exact abundant_pair x y (by omega) (by omega) px py hh (prim _ mem)
