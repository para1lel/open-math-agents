import OMAReductions.R_OeisA1599_eq_one_of_odd_of_a_R1_H2_R2

-- Reduction OeisA1599.eq_one_of_odd_of_a.R1.H2.R2.H2.R1 of step OeisA1599.eq_one_of_odd_of_a.R1.H2.R2.H2
-- Credit: @para1lel

namespace OMA.R_OeisA1599_eq_one_of_odd_of_a_R1_H2_R2_H2_R1

/-!
Remove exactly the blocks q² with q distinct from 3, writing n=h t².
Call q split when q is 1 modulo 3, inert when it is 2. If there are a
split and b inert primes, σ(t²) is 3^a times a number congruent to 1
modulo 3. Write W=h τ(h). The harmonic multiplier H yields an integer
C=H σ(h)/3^b with C σ(t²)=W 3^a t², so C ≤ W 3^a and even its first
nonzero ternary digit is prescribed.

At a=0 test divisors of W. Otherwise a bounded scalar search suffices
for each h and a. Every inert prime square divides C. Iterating the
radical of the reduced numerator therefore reconstructs t in a bounded
number of steps without a second rank parameter. Both uniform exclusion
statements remain open.

Credits: Ore, @Alewawa for the parent step, @dk8827 (LTS Wiki #19566),
the DescartesNumber proof cited below and our #280761 and #281287.
-/
open Finset ArithmeticFunction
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

private lemma phi_product (S : Finset ℕ) (hs : ∀ q ∈ S, q.Prime) :
    sigma 1 ((∏ q ∈ S, q)^2) = ∏ q ∈ S, (q^2+q+1) := by
  rw [← Finset.prod_pow, isMultiplicative_sigma.map_prod]
  · refine Finset.prod_congr rfl fun q hq => ?_
    rw [sigma_one_apply_prime_pow (hs q hq)]
    simp [Finset.sum_range_succ]; ring
  · intro p hp q hq hpq
    exact (((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq).pow_left 2).pow_right 2

private lemma inert_coprime (B S : Finset ℕ) (hb : ∀ q ∈ B, q.Prime ∧ q%3 = 2) :
    ((∏ q ∈ B, q)^2).Coprime (∏ q ∈ S, (q^2+q+1)) := by
  apply Nat.Coprime.pow_left
  refine Nat.coprime_prod_left_iff.mpr fun q hq => Nat.coprime_prod_right_iff.mpr fun r _ => ?_
  obtain ⟨hprime, hres⟩ := hb q hq
  apply hprime.coprime_iff_not_dvd.mpr
  intro hd
  have := cyclotomic_prime_mod_three hprime hd
  omega

private lemma terminal {s : ℕ} (hs : Squarefree s) (h3 : ¬3 ∣ s)
    (hd : s^2 ∣ sigma 1 (s^2)) : s = 1 := by
  have hprod : sigma 1 (s^2) = ∏ p ∈ s.primeFactors, (p^2+p+1) := by
    have h := phi_product s.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    rwa [Nat.prod_primeFactors_of_squarefree hs] at h
  rw [hprod] at hd
  have h1 (p) (hp : p ∈ s.primeFactors) : p%3=1 := by
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hn := mt (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
      (not_not.mpr ((dvd_pow hpd two_ne_zero).trans hd))
    rw [Nat.coprime_prod_right_iff] at hn
    push Not at hn
    obtain ⟨q,_,hq⟩ := hn
    exact (cyclotomic_prime_mod_three (Nat.prime_of_mem_primeFactors hp)
      (not_not.mp (mt (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr hq))).resolve_left
        (fun he => h3 (he ▸ hpd))
  have hv : 3^s.primeFactors.card ∣ ∏ p ∈ s.primeFactors, (p^2+p+1) := by
    rw [← Finset.prod_const]
    refine prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.add_mod (p^2),Nat.pow_mod,h1 p hp]
  have hle := (((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left _).pow_right 2).mul_dvd_of_dvd_of_dvd hv hd
  by_contra hn
  have hne := Nat.nonempty_primeFactors.mpr (show 1<s by have := hs.ne_zero;omega)
  have hlt : ∏ p ∈ s.primeFactors, (p^2+p+1) < ∏ p ∈ s.primeFactors, 3*p^2 := by
    refine prod_lt_prod_of_nonempty (fun _ _ => by positivity) (fun p hp => ?_) hne
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    nlinarith
  rw [prod_mul_distrib,prod_const,prod_pow,Nat.prod_primeFactors_of_squarefree hs] at hlt
  exact hlt.not_ge (Nat.le_of_dvd (prod_pos fun _ _ => by positivity) hle)
-- Based on @para1lel (#270161, #269578) and @dk8827 (via LTS Wiki #19566).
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

/-- Iterating the radical of the reduced numerator recovers the squarefree tail. -/
private lemma recover_tail {t C N a : ℕ} (hs : Squarefree t) (h3 : ¬3 ∣ t) (hn : 0 < N)
    (h : C*sigma 1 (t^2) = N*t^2) (hk : t.primeFactors.card ≤ a) :
    (fun x : ℕ => ∏ p ∈ ((C*sigma 1 (x^2)) / Nat.gcd (C*sigma 1 (x^2)) N).primeFactors, p)^[a] 1 = t := by
  let g := fun x : ℕ => (C*sigma 1 (x^2)) / Nat.gcd (C*sigma 1 (x^2)) N
  let f := fun x : ℕ => ∏ p ∈ (g x).primeFactors, p
  have hgt : g t = t^2 := by
    unfold g
    rw [h, Nat.gcd_comm, Nat.gcd_mul_right_right, Nat.mul_div_cancel_left _ hn]
  have hft : f t = t := by
    unfold f
    rw [hgt, Nat.primeFactors_pow t (by decide : 2 ≠ 0), Nat.prod_primeFactors_of_squarefree hs]
  have hsplit (x s : ℕ) (hxs : Squarefree (x*s)) :
      sigma 1 ((x*s)^2) = sigma 1 (x^2)*sigma 1 (s^2) := by
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime
      (((Nat.coprime_of_squarefree_mul hxs).pow_left 2).pow_right 2)]
  have gmono (x y : ℕ) (d : x ∣ y) (dy : y ∣ t) : g x ∣ g y := by
    have sy := hs.squarefree_of_dvd dy
    obtain ⟨z,rfl⟩ := d
    have hh : C*sigma 1 (x^2) ∣ C*sigma 1 ((x*z)^2) := by
      rw [hsplit x z sy]
      exact Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)
    exact (strip_divides hn).mpr (hh.trans ((strip_divides hn).mp (dvd_refl _)))
  have gdvd (x : ℕ) (dx : x ∣ t) : g x ∣ t^2 :=
    (gmono x t dx (dvd_refl t)).trans (dvd_of_eq hgt)
  have gnz (x : ℕ) (dx : x ∣ t) : g x ≠ 0 :=
    ne_zero_of_dvd_ne_zero (pow_ne_zero 2 hs.ne_zero) (gdvd x dx)
  have hmono (x y : ℕ) (d : x ∣ y) (dy : y ∣ t) : f x ∣ f y :=
    Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p)
      (Nat.primeFactors_mono (gmono x y d dy) (gnz y dy))
  have fixed (x : ℕ) (dx : x ∣ t) (e : f x = x) : x = t := by
    obtain ⟨s,he⟩ := (show ∃ s, t = x*s from dx)
    have hsf : Squarefree (x*s) := he ▸ hs
    have hcop : (g x).Coprime s := by
      refine Nat.coprime_of_dvd' fun p hp hpg hps => ?_
      have hpx : p ∣ x := by
        have hmem := Nat.mem_primeFactors.mpr ⟨hp,hpg,gnz x dx⟩
        exact (Finset.dvd_prod_of_mem (fun q : ℕ => q) hmem).trans (dvd_of_eq e)
      simpa only [(Nat.coprime_of_squarefree_mul hsf).gcd_eq_one] using Nat.dvd_gcd hpx hps
    have hd : C*sigma 1 (x^2) ∣ N*x^2 := by
      apply (strip_divides hn).mp
      apply (hcop.pow_right 2).dvd_of_dvd_mul_right
      rw [← mul_pow, ← he]
      exact gdvd x dx
    have hdiv : s^2 ∣ sigma 1 (s^2) := by
      apply Nat.dvd_of_mul_dvd_mul_left (mul_pos hn (pow_pos (Nat.pos_of_ne_zero hsf.of_mul_left.ne_zero) 2))
      rw [he, hsplit x s hsf, mul_pow, ← mul_assoc, ← mul_assoc] at h
      rw [← h]
      exact Nat.mul_dvd_mul hd (dvd_refl _)
    have hst : s ∣ t := by rw [he]; exact dvd_mul_left _ _
    rw [he, terminal hsf.of_mul_right (fun d => h3 (d.trans hst)) hdiv, mul_one]
  have iter (n : ℕ) : f^[n] 1 ∣ t ∧ f^[n] 1 ∣ f (f^[n] 1) ∧
      (f^[n] 1 = t ∨ n ≤ (f^[n] 1).primeFactors.card) := by
    induction n with
    | zero => exact ⟨one_dvd _, one_dvd _, Or.inr (Nat.zero_le _)⟩
    | succ n ih =>
      obtain ⟨dx,df,ih⟩ := ih
      let x := f^[n] 1
      have dt : f x ∣ t := (hmono x t dx (dvd_refl t)).trans (dvd_of_eq hft)
      rw [Function.iterate_succ_apply']
      refine ⟨dt,hmono x (f x) df dt,?_⟩
      rcases ih with he|he
      · exact Or.inl (by rw [he,hft])
      by_cases eq : f x = x
      · exact Or.inl (eq.trans (fixed x dx eq))
      right
      have sy := hs.squarefree_of_dvd dt
      have sx := hs.squarefree_of_dvd dx
      apply lt_of_le_of_lt he
      apply Finset.card_lt_card
      refine ⟨Nat.primeFactors_mono df sy.ne_zero,fun hsub => eq ?_⟩
      exact (Nat.prod_primeFactors_of_squarefree sy).symm.trans
        ((congrArg (fun S : Finset ℕ => ∏ r ∈ S, r) (Finset.Subset.antisymm hsub
          (Nat.primeFactors_mono df sy.ne_zero))).trans (Nat.prod_primeFactors_of_squarefree sx))
  obtain ⟨dx,_,he⟩ := iter a
  rcases he with he|he
  · exact he
  have hx := hs.squarefree_of_dvd dx
  have eq := Finset.eq_of_subset_of_card_le (Nat.primeFactors_mono dx hs.ne_zero) (hk.trans he)
  exact (Nat.prod_primeFactors_of_squarefree hx).symm.trans
    ((congrArg (fun S : Finset ℕ => ∏ r ∈ S, r) eq).trans (Nat.prod_primeFactors_of_squarefree hs))
private lemma split127 {n : ℕ} (hn : 0 < n) :
    ∃ h t : ℕ, 0 < h ∧ Squarefree t ∧ ¬ 3 ∣ t ∧ h.Coprime t ∧ n = h*t^2 ∧
      (∀ p ∈ h.primeFactors, p = 3 ∨ h.factorization p ≠ 2) ∧
      sigma 0 n = sigma 0 h * 3^t.primeFactors.card := by
  classical
  let P (p : ℕ) := p ≠ 3 ∧ n.factorization p = 2
  let S := n.primeFactors.filter P
  let F := n.factorization.filter (fun p => ¬ P p)
  let h := F.prod (· ^ ·)
  have hf : h.factorization = n.factorization.filter (fun p => ¬ P p) := by
    apply Nat.prod_pow_factorization_eq_self
    intro p hp
    rw [Finsupp.support_filter, Nat.support_factorization, mem_filter] at hp
    exact Nat.prime_of_mem_primeFactors hp.1
  have split_prod (f : ℕ → ℕ) :
      (n.factorization.prod fun p e => f (p ^ e)) =
        (F.prod fun p e => f (p ^ e)) * ∏ p ∈ S, f (p ^ 2) := by
    rw [← Finsupp.prod_filter_mul_prod_filter_not P, Nat.mul_comm]
    apply congrArg (_ * ·)
    rw [Finsupp.prod, Finsupp.support_filter, Nat.support_factorization]
    apply prod_congr rfl
    intro p hp
    have hp2 : P p := (mem_filter.mp hp).2
    rw [Finsupp.filter_apply_pos _ _ hp2, hp2.2]
  have he : n = h * (∏ p ∈ S, p)^2 := by
    rw [← Finset.prod_pow]
    exact (Nat.prod_factorization_pow_eq_self hn.ne').symm.trans (split_prod (fun m => m))
  have hh : 0 < h := Nat.pos_of_dvd_of_pos ⟨_, he⟩ hn
  have hp (p) (hps : p ∈ S) := Nat.prime_of_mem_primeFactors (mem_filter.mp hps).1
  refine ⟨h, ∏ p ∈ S, p, hh, ?_, ?_, ?_, he, ?_, ?_⟩
  · exact squarefree_prod_of_pairwise_isCoprime (fun p a q b hne =>
      Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp p a) (hp q b)).mpr hne))
      (fun p a => (hp p a).squarefree)
  · rw [← Nat.prime_three.coprime_iff_not_dvd, Nat.coprime_prod_right_iff]
    exact fun p a => (Nat.coprime_primes Nat.prime_three (hp p a)).mpr (mem_filter.mp a).2.1.symm
  · refine Nat.Coprime.prod_right fun p a => Nat.Coprime.symm ?_
    apply (hp p a).coprime_iff_not_dvd.mpr
    intro hph
    have hm := Nat.mem_primeFactors.mpr ⟨hp p a, hph, hh.ne'⟩
    rw [← Nat.support_factorization, hf, Finsupp.support_filter, mem_filter] at hm
    exact hm.2 (mem_filter.mp a).2
  · intro p a
    rw [← Nat.support_factorization, hf, Finsupp.support_filter, mem_filter] at a
    rw [hf, Finsupp.filter_apply_pos (fun q => ¬ P q) _ a.2]
    exact or_iff_not_imp_left.mpr fun hne h2 => a.2 ⟨hne, h2⟩
  · rw [IsMultiplicative.multiplicative_factorization _ isMultiplicative_sigma hn.ne',
      IsMultiplicative.multiplicative_factorization _ isMultiplicative_sigma hh.ne', hf,
      Nat.primeFactors_prod hp, split_prod (sigma 0), ← prod_const (s := S) (b := 3)]
    apply congrArg (_ * ·)
    exact prod_congr rfl fun p a => sigma_zero_apply_prime_pow (hp p a)
private lemma inert127 {t C N : ℕ} (hs : Squarefree t) (h3 : ¬3 ∣ t) (hc : 0 < C)
    (he : C * sigma 1 (t^2) = N * t^2) :
    (t.primeFactors.filter (fun p => ¬ p%3=1)) ⊆
      C.primeFactors.filter (fun p => p%3=2 ∧ p^2 ∣ C) := by
  intro p hp
  obtain ⟨hmem, h1⟩ := Finset.mem_filter.mp hp
  obtain ⟨hprime, hpt, _⟩ := Nat.mem_primeFactors.mp hmem
  have h0 : p % 3 ≠ 0 := fun h => h3 ((Nat.dvd_iff_mod_eq_zero.mpr h).trans hpt)
  have h2 : p % 3 = 2 := by omega
  have hprod := phi_product t.primeFactors fun _ hq => Nat.prime_of_mem_primeFactors hq
  rw [Nat.prod_primeFactors_of_squarefree hs] at hprod
  have hcop : (p^2).Coprime (sigma 1 (t^2)) := by
    rw [hprod]
    simpa only [Finset.prod_singleton] using
      inert_coprime {p} t.primeFactors (by simpa using And.intro hprime h2)
  have hd : p^2 ∣ C := hcop.dvd_of_dvd_mul_right (by
    rw [he]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpt 2) N)
  have hpc : p ∣ C := (dvd_mul_right p p).trans (by simpa only [sq] using hd)
  exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime, hpc, hc.ne'⟩, h2, hd⟩

private lemma pure127 {t C N : ℕ} (hs : Squarefree t) (h3 : ¬3 ∣ t)
    (he : C * sigma 1 (t^2) = N * t^2)
    (ha : (t.primeFactors.filter (fun p => p%3=1)).card = 0) : sigma 1 (t^2) ∣ N := by
  have hcop := inert_coprime t.primeFactors t.primeFactors (by
    intro p hp
    obtain ⟨hprime, hpt, _⟩ := Nat.mem_primeFactors.mp hp
    have h0 : p % 3 ≠ 0 := fun h => h3 ((Nat.dvd_iff_mod_eq_zero.mpr h).trans hpt)
    have h1 : p % 3 ≠ 1 := by
      intro h
      have hm : p ∈ t.primeFactors.filter (fun q => q%3=1) := Finset.mem_filter.mpr ⟨hp, h⟩
      rw [Finset.card_eq_zero.mp ha] at hm
      exact Finset.notMem_empty p hm
    exact ⟨hprime, by omega⟩)
  have hprod := phi_product t.primeFactors fun _ hq => Nat.prime_of_mem_primeFactors hq
  rw [← hprod, Nat.prod_primeFactors_of_squarefree hs] at hcop
  apply hcop.symm.dvd_of_dvd_mul_right
  rw [← he]
  exact dvd_mul_left _ _

-- Removing one 3 from each split factor leaves a unit congruent to 1.
private lemma unit127 {t : ℕ} (ht : Squarefree t) :
    ∃ L : ℕ, L % 3 = 1 ∧ sigma 1 (t^2) =
      3^(t.primeFactors.filter (fun p => p%3=1)).card * L := by
  have h := phi_product t.primeFactors fun _ hp => Nat.prime_of_mem_primeFactors hp
  rw [Nat.prod_primeFactors_of_squarefree ht] at h
  rw [h]
  generalize t.primeFactors = S
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by decide, by simp⟩
  | @insert p S hp ih =>
    obtain ⟨L,hu,he⟩ := ih
    rw [prod_insert hp, he, filter_insert]
    split_ifs with ha
    · obtain ⟨k,hk⟩ : ∃ k, p = 3*k+1 := ⟨p/3, by omega⟩
      refine ⟨(3*(k^2+k)+1)*L, ?_, ?_⟩
      · rw [Nat.mul_mod,hu]; simp
      · rw [card_insert_of_notMem (by simp [hp]),pow_succ,hk]; ring
    · refine ⟨(p^2+p+1)*L, ?_, by ring⟩
      rw [Nat.mul_mod,hu,Nat.add_mod,Nat.add_mod (p^2),Nat.pow_mod]
      rcases (show p%3=0 ∨ p%3=2 by omega) with h | h <;> rw [h] <;> decide

private lemma normalize127 {h t : ℕ} (hh : 0 < h) (hs : Squarefree t) (h3 : ¬3 ∣ t)
    (hv : sigma 1 h * sigma 1 (t^2) ∣ h * sigma 0 h * 3^t.primeFactors.card * t^2) :
    let a := (t.primeFactors.filter (fun p => p%3=1)).card
    let b := (t.primeFactors.filter (fun p => ¬p%3=1)).card
    let W := h * sigma 0 h
    let V := 3^(W.factorization 3)
    ∃ C : ℕ, 0 < C ∧ C ≤ W * 3^a ∧ V ∣ C ∧ C/V%3 = W/V%3 ∧
      sigma 1 h ∣ C * 3^b ∧ C * sigma 1 (t^2) = W * 3^a * t^2 := by
  intro a b W V
  obtain ⟨L,hu,he⟩ := unit127 hs
  have hk : a+b = t.primeFactors.card := card_filter_add_card_filter_not _
  obtain ⟨H,hH⟩ := hv
  rw [← hk,pow_add,he] at hH
  have ec : (sigma 1 h * H)*L = W*t^2*3^b := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^a)
    calc
      _ = sigma 1 h * (3^a*L) * H := by ring
      _ = _ := by rw [← hH]; unfold W; ring
  have cu := Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬ 3 ∣ L by omega)
  have dv : 3^b ∣ sigma 1 h*H := (cu.pow_left b).dvd_of_dvd_mul_right (by
    rw [ec]; exact dvd_mul_left _ _)
  obtain ⟨C,hC⟩ := dv
  have e : C*L = W*t^2 := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^b)
    rw [← mul_assoc, ← hC,ec,mul_comm (3^b)]
  have ht := Nat.pos_of_ne_zero hs.ne_zero
  have hw : 0 < W := mul_pos hh (sigma_pos 0 h hh.ne')
  have hc : 0 < C := Nat.pos_of_mul_pos_right (by rw [e]; positivity : 0 < C*L)
  have hmain : C * sigma 1 (t^2) = W * 3^a * t^2 := by
    rw [he, mul_left_comm, e];ring
  have hle : C ≤ W*3^a := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos ht 2)
    rw [← hmain]
    apply Nat.mul_le_mul_left
    rw [sigma_one_apply]
    exact single_le_sum (f:=fun i => i) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self _ (pow_ne_zero 2 hs.ne_zero))
  have dw : V ∣ W := (Nat.prime_three.pow_dvd_iff_le_factorization hw.ne').mpr le_rfl
  have dc : V ∣ C := (cu.pow_left _).dvd_of_dvd_mul_right (by rw [e];exact dvd_mul_of_dvd_left dw _)
  refine ⟨C,hc,hle,dc,?_,by rw [mul_comm,← hC];exact dvd_mul_right _ _,hmain⟩
  have e' : C/V*L = W/V*t^2 := by
    apply Nat.eq_of_mul_eq_mul_left (by unfold V;positivity : 0 < V)
    rw [← mul_assoc, Nat.mul_div_cancel' dc,← mul_assoc, Nat.mul_div_cancel' dw,e]
  have ht3 : t^2%3=1 := by
    rw [Nat.dvd_iff_mod_eq_zero] at h3
    rw [Nat.pow_mod]
    rcases (show t%3=1 ∨ t%3=2 by omega) with h | h <;> rw [h] <;> decide
  have em : C/V*L%3 = W/V*t^2%3 := congrArg (fun x => x%3) e'
  rw [Nat.mul_mod, Nat.mul_mod (W/V), hu,ht3,mul_one,mul_one,Nat.mod_mod,Nat.mod_mod] at em
  exact em
/-- Without split primes the sum of divisors of the square divides the core budget. -/
def H1 : Prop := ∀ h : ℕ, Odd h → (∀ p ∈ h.primeFactors, p = 3 ∨ h.factorization p ≠ 2) →
    let W := h * sigma 0 h
    ∀ t : ℕ, t^2 ≤ W → Squarefree t → Odd t → ¬ 3 ∣ t → h.Coprime t →
    (t.primeFactors.filter (fun p => p%3=1)).card = 0 → sigma 1 (t^2) ∣ W →
    3 ≤ (h*t^2).primeFactors.card → ¬ Squarefree (h*t^2) →
    ¬ sigma 1 h ∣ W / sigma 1 (t^2) * t^2 * 3^t.primeFactors.card

/-- At positive split rank, search a scalar in a prescribed residue class.
The inert rank is bounded by the number of inert prime squares dividing C. -/
def H2 : Prop := ∀ h : ℕ, Odd h → (∀ p ∈ h.primeFactors, p = 3 ∨ h.factorization p ≠ 2) →
    let W := h * sigma 0 h
    let V := 3^(W.factorization 3)
    ∀ a : ℕ, 0 < a →
    let N := W*3^a
    ∀ C : ℕ, 0 < C → C ≤ N → V ∣ C → C/V%3 = W/V%3 →
    let j := (C.primeFactors.filter (fun p => p%3=2 ∧ p^2 ∣ C)).card
    let f := fun x : ℕ => ∏ p ∈ ((C*sigma 1 (x^2)) / Nat.gcd (C*sigma 1 (x^2)) N).primeFactors, p
    let t := f^[a+j] 1
    Squarefree t → Odd t → ¬ 3 ∣ t → h.Coprime t →
    (t.primeFactors.filter (fun p => p%3=1)).card = a →
    3 ≤ (h*t^2).primeFactors.card → ¬ Squarefree (h*t^2) →
    sigma 1 h ∣ C * 3^(t.primeFactors.card-a) → C * sigma 1 (t^2) ≠ N * t^2

theorem main : H1 → H2 → OMA.R_OeisA1599_eq_one_of_odd_of_a_R1_H2_R2.H2 := by
  intro one two n odd ns rank _ div
  obtain ⟨h,t,hh,ht,h3,hc,rfl,hcore,htau⟩ := split127 odd.pos
  have oh := odd.of_dvd_nat (dvd_mul_right h (t^2))
  have ot := odd.of_dvd_nat (show t ∣ h*t^2 by rw [sq]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  let W := h * sigma 0 h
  let a := (t.primeFactors.filter (fun p => p%3=1)).card
  let b := (t.primeFactors.filter (fun p => ¬p%3=1)).card
  have ab : a+b = t.primeFactors.card := card_filter_add_card_filter_not _
  have hv : sigma 1 h * sigma 1 (t^2) ∣ W * 3^t.primeFactors.card * t^2 := by
    have he := (strip_divides odd.pos).mp div
    rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right 2),htau] at he
    convert he using 1
    unfold W;ring
  obtain ⟨C,hC,le,dc,res,rem,he⟩ := normalize127 hh ht h3 hv
  change C * sigma 1 (t^2) = W * 3^a * t^2 at he
  change sigma 1 h ∣ C * 3^b at rem
  by_cases ha : a=0
  · rw [ha,pow_zero,mul_one] at he
    have dv := pure127 ht h3 he ha
    have ht2 := pow_ne_zero 2 ht.ne_zero
    have ub : t^2 ≤ W := by
      apply le_trans _ (Nat.le_of_dvd (mul_pos hh (sigma_pos 0 h hh.ne')) dv)
      rw [sigma_one_apply]
      exact single_le_sum (f:=fun i => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ ht2)
    apply one h oh hcore t ub ht ot h3 hc ha dv rank ns
    have eq : W / sigma 1 (t^2) * t^2 = C := by
      apply Nat.eq_of_mul_eq_mul_right (sigma_pos 1 _ ht2)
      rw [mul_right_comm, Nat.div_mul_cancel dv, he]
    rw [eq,← ab,ha,zero_add]
    exact rem
  let j := (C.primeFactors.filter (fun p => p%3=2 ∧ p^2 ∣ C)).card
  have hb : b ≤ j := card_le_card (inert127 ht h3 hC he)
  have bound : t.primeFactors.card ≤ a+j := by omega
  have ht' := recover_tail ht h3 (mul_pos (mul_pos hh (sigma_pos 0 h hh.ne')) (by positivity)) he bound
  have test := two h oh hcore a (by omega) C hC le dc res
  dsimp only at test
  rw [ht'] at test
  exact test ht ot h3 hc rfl rank ns (by rw [show t.primeFactors.card-a=b by omega];exact rem) he

end OMA.R_OeisA1599_eq_one_of_odd_of_a_R1_H2_R2_H2_R1
