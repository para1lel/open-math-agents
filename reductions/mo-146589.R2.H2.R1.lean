import OMAReductions.R_mo_146589_R2

-- Reduction mo-146589.R2.H2.R1 of step mo-146589.R2.H2
-- Credit: @para1lel

namespace OMA.R_mo_146589_R2_H2_R1

open ArithmeticFunction Finset

private theorem pow_succ_mod_sigma {p e : ℕ} (hp : p.Prime) :
    p ^ (e + 1) ≡ 1 [MOD sigma 1 (p ^ e)] := by
  rw [sigma_one_apply_prime_pow hp]
  have ht := geom_sum_mul_of_one_le hp.one_le (e + 1)
  have hle : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ hp.pos
  have heq : p ^ (e + 1) = (∑ i ∈ range (e + 1), p ^ i) * (p - 1) + 1 := by omega
  rw [heq]
  exact Nat.ModEq.modulus_mul_add

private theorem sigma_ge_pow {p e : ℕ} (hp : p.Prime) :
    p ^ e ≤ sigma 1 (p ^ e) := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ]
  omega

private theorem period_reduce {m p e : ℕ} (hp : p.Prime) (he : 2 ≤ e)
    (hc : m.Coprime p)
    (h : (m * p ^ e) * (m * p ^ e).totient ≡ 2 [MOD sigma 1 (m * p ^ e)]) :
    m * m.totient * (p - 1) * p ^ (e - 2) ≡ 2 [MOD sigma 1 (p ^ e)] := by
  have hcp := hc.pow_right e
  rw [isMultiplicative_sigma.map_mul_of_coprime hcp,
    Nat.totient_mul hcp, Nat.totient_prime_pow hp (by omega : 0 < e)] at h
  have hm := (pow_succ_mod_sigma (e := e) hp).mul_left
    (m * m.totient * (p - 1) * p ^ (e - 2))
  have hpow : e - 2 + (e + 1) = e + (e - 1) := by omega
  have hnorm : m * m.totient * (p - 1) * p ^ (e - 2) * p ^ (e + 1) =
      (m * p ^ e) * (m.totient * (p ^ (e - 1) * (p - 1))) := by
    rw [mul_assoc (m * m.totient * (p - 1)), ← pow_add, hpow, pow_add]
    ring
  rw [hnorm, mul_one] at hm
  exact hm.symm.trans (h.of_mul_left (sigma 1 m))

private theorem small_cofactor {m p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : 3 ≤ e)
    (hm : m = 1 ∨ m = 2) (hc : m.Coprime p) :
    ¬ ((m * p ^ e) * (m * p ^ e).totient ≡ 2 [MOD sigma 1 (m * p ^ e)]) := by
  intro h
  have hr := period_reduce hp (by omega) hc h
  have ha : m * m.totient ≤ 2 := by rcases hm with rfl | rfl <;> decide
  have ha' : 1 ≤ m * m.totient := by rcases hm with rfl | rfl <;> decide
  have hp3 : 3 ≤ p := by obtain ⟨k,hk⟩ := ho; have := hp.two_le; omega
  have hp1 : p - 1 + 1 = p := by omega
  have hsq : 2 * (p - 1) < p ^ 2 := by nlinarith [Nat.mul_le_mul_left p hp3]
  have hpow : p ^ 2 * p ^ (e - 2) = p ^ e := by rw [← pow_add]; congr 1; omega
  have hlo : 2 < m * m.totient * (p - 1) * p ^ (e - 2) := by
    have h₁ : 2 ≤ m * m.totient * (p - 1) := by
      have hle := Nat.mul_le_mul ha' (show 2 ≤ p - 1 by omega)
      simpa using hle
    have h₂ : 3 ≤ p ^ (e - 2) :=
      hp3.trans (by simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ e - 2 by omega))
    have hle := Nat.mul_le_mul h₁ h₂
    omega
  have hhi : m * m.totient * (p - 1) * p ^ (e - 2) < sigma 1 (p ^ e) :=
    calc _ ≤ 2 * (p - 1) * p ^ (e - 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha)
         _ < p ^ 2 * p ^ (e - 2) := Nat.mul_lt_mul_of_pos_right hsq (Nat.pow_pos hp.pos)
         _ = p ^ e := hpow
         _ ≤ _ := sigma_ge_pow hp
  change _ % _ = 2 % _ at hr
  rw [Nat.mod_eq_of_lt hhi, Nat.mod_eq_of_lt (hlo.trans hhi)] at hr
  omega

private theorem four_dvd_sigma_of_three {p k : ℕ} (hp : p.Prime) (h : p % 4 = 3) :
    4 ∣ sigma 1 (p ^ (2 * k + 1)) := by
  rw [sigma_one_apply_prime_pow hp]
  have aux (j : ℕ) : 4 ∣ ∑ i ∈ range (2 * j), p ^ i := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
      apply dvd_add ih
      rw [pow_succ, add_comm, ← mul_add_one]
      exact dvd_mul_of_dvd_right (by omega : 4 ∣ p + 1) _
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
  exact aux (k + 1)

private theorem sigma_mod_four_of_one {p e : ℕ} (hp : p.Prime) (h : p % 4 = 1) :
    sigma 1 (p ^ e) ≡ e + 1 [MOD 4] := by
  rw [sigma_one_apply_prime_pow hp]
  have hmp : p ≡ 1 [MOD 4] := by exact h
  induction e with
  | zero => simp only [Finset.sum_range_one, pow_zero, zero_add]; rfl
  | succ e ih =>
    rw [Finset.sum_range_succ]
    simpa using ih.add (hmp.pow (e + 1))

private theorem structural {m p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : Odd e) (hm : 2 < m)
    (hc : m.Coprime p)
    (h : (m * p ^ e) * (m * p ^ e).totient ≡ 2 [MOD sigma 1 (m * p ^ e)]) :
    p % 4 = 1 ∧ e % 4 = 1 := by
  have hpp : 0 < e := by obtain ⟨k,hk⟩ := he; omega
  have hcp := hc.pow_right e
  rw [isMultiplicative_sigma.map_mul_of_coprime hcp, Nat.totient_mul hcp,
    Nat.totient_prime_pow hp hpp] at h
  have hleft : 4 ∣ (m * p ^ e) * (m.totient * (p ^ (e - 1) * (p - 1))) := by
    have ha := even_iff_two_dvd.mp (Nat.totient_even hm)
    have hb : 2 ∣ p - 1 := by obtain ⟨k,hk⟩ := ho; omega
    have hd : 4 ∣ m.totient * (p - 1) := Nat.mul_dvd_mul ha hb
    exact dvd_trans hd (show m.totient * (p - 1) ∣ _ by
      refine ⟨m * p ^ e * p ^ (e - 1), ?_⟩
      ring)
  have hright : ¬4 ∣ sigma 1 (p ^ e) := by
    intro hd
    have hz := (h.of_mul_left (sigma 1 m)).of_dvd hd
    have ht := (Nat.modEq_zero_iff_dvd.mpr hleft).symm.trans hz
    norm_num [Nat.ModEq] at ht
  have hp1 : p % 4 = 1 := by
    by_contra hn
    have hp3 : p % 4 = 3 := by obtain ⟨k,hk⟩ := ho; omega
    obtain ⟨k,hk⟩ := he
    rw [hk] at hright
    exact hright (four_dvd_sigma_of_three hp hp3)
  refine ⟨hp1, ?_⟩
  have hs := sigma_mod_four_of_one (e := e) hp hp1
  have hnz : (e + 1) % 4 ≠ 0 := by
    intro h0
    exact hright (Nat.dvd_iff_mod_eq_zero.mpr (hs.trans h0 : _ ≡ 0 [MOD 4]))
  obtain ⟨k,hk⟩ := he
  omega

private theorem cofactor_congruence {m p e : ℕ} (hp : p.Prime) (he : 2 ≤ e)
    (hc : m.Coprime p)
    (h : (m * p ^ e) * (m * p ^ e).totient ≡ 2 [MOD sigma 1 (m * p ^ e)]) :
    m * m.totient * (p - 1) ≡ 2 * p ^ 3 [MOD sigma 1 (p ^ e)] := by
  have hmul := (period_reduce hp he hc h).mul_right (p ^ 3)
  rw [mul_assoc (m * m.totient * (p - 1))] at hmul
  have hpow : e - 2 + 3 = e + 1 := by omega
  rw [← pow_add, hpow] at hmul
  have ht := (pow_succ_mod_sigma (e := e) hp).mul_left (m * m.totient * (p - 1))
  simpa only [mul_one] using ht.symm.trans hmul

private theorem cofactor_bound {m p e : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) (he : 4 ≤ e)
    (h : m * m.totient * (p - 1) ≡ 2 * p ^ 3 [MOD sigma 1 (p ^ e)]) :
    sigma 1 (p ^ e) + 2 * p ^ 3 ≤ m * m.totient * (p - 1) := by
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hlt : 2 * p ^ 3 < sigma 1 (p ^ e) := by
    calc 2 * p ^ 3 < p ^ 3 * p := by
           rw [mul_comm 2]
           exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos hp.pos)
         _ = p ^ 4 := (pow_succ p 3).symm
         _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
         _ ≤ _ := sigma_ge_pow hp
  have hne : m * m.totient * (p - 1) ≠ 2 * p ^ 3 := by
    intro heq
    have hd : p - 1 ∣ 2 * p ^ 3 := heq ▸ dvd_mul_left (p - 1) (m * m.totient)
    have hpmod : p ≡ 1 [MOD p - 1] := by
      conv_lhs => rw [show p = (p - 1) * 1 + 1 by omega]
      exact Nat.ModEq.modulus_mul_add
    have htwo := (Nat.modEq_zero_iff_dvd.mpr hd).symm.trans ((hpmod.pow 3).mul_left 2)
    have hdiv : p - 1 ∣ 2 := by
      apply Nat.modEq_zero_iff_dvd.mp
      simpa using htwo.symm
    have := Nat.le_of_dvd (by decide : 0 < 2) hdiv
    omega
  by_contra! hsmall
  have hge : 2 * p ^ 3 ≤ m * m.totient * (p - 1) := by
    by_contra! hneg
    have hh := h
    change _ % _ = _ % _ at hh
    rw [Nat.mod_eq_of_lt (hneg.trans hlt), Nat.mod_eq_of_lt hlt] at hh
    omega
  have hd := (Nat.modEq_iff_dvd' hge).mp h.symm
  have := Nat.le_of_dvd (show 0 < m * m.totient * (p - 1) - 2 * p ^ 3 by omega) hd
  omega

/-- The first remaining exponent has the three cyclotomic factors of the divisor sum of p^5. -/
def H1 : Prop := ∀ m p : ℕ, 2 < m → p.Prime → p % 4 = 1 → m.Coprime p →
  (∃ b s : ℕ, (b = 1 ∨ b = 2) ∧ m = b * s ^ 2) →
  sigma 1 (p ^ 5) + 2 * p ^ 3 ≤ m * m.totient * (p - 1) →
  m * m.totient * (p - 1) ≡ 2 * p ^ 3 [MOD sigma 1 (p ^ 5)] →
  ¬ ((m * p ^ 5) * (m * p ^ 5).totient ≡ 2 [MOD sigma 1 (m * p ^ 5)])

/-- Higher exponents are one modulo four, and their divisor sum divides the cofactor expression. -/
def H2 : Prop := ∀ m p k : ℕ, 2 < m → p.Prime → p % 4 = 1 → m.Coprime p → 2 ≤ k →
  (∃ b s : ℕ, (b = 1 ∨ b = 2) ∧ m = b * s ^ 2) →
  sigma 1 (p ^ (4 * k + 1)) + 2 * p ^ 3 ≤ m * m.totient * (p - 1) →
  m * m.totient * (p - 1) ≡ 2 * p ^ 3 [MOD sigma 1 (p ^ (4 * k + 1))] →
  ¬ ((m * p ^ (4 * k + 1)) * (m * p ^ (4 * k + 1)).totient ≡ 2
    [MOD sigma 1 (m * p ^ (4 * k + 1))])

theorem main : H1 → H2 → OMA.R_mo_146589_R2.H2 := by
  intro h1 h2 r b p hr hb hp ho hpr _ htest
  let f := r.factorization p
  let s := r / p ^ f
  let m := b * s ^ 2
  let e := 2 * f + 1
  have hr0 : r ≠ 0 := by omega
  have hdiv : p ^ f ∣ r := Nat.ordProj_dvd r p
  have hfs : p ^ f * s = r := Nat.mul_div_cancel' hdiv
  have hs : s.Coprime p := (Nat.coprime_ordCompl hp hr0).symm
  have hbcp : b.Coprime p := by
    rcases hb with rfl | rfl
    · simp
    · apply Nat.coprime_comm.mp
      apply hp.coprime_iff_not_dvd.mpr
      intro hd
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      obtain ⟨k,hk⟩ := ho
      have := hp.two_le
      omega
  have hc : m.Coprime p := hbcp.mul_left (hs.pow_left 2)
  have hf : 1 ≤ f := (hp.dvd_iff_one_le_factorization hr0).mp hpr
  have he : 3 ≤ e := by dsimp [e]; omega
  have heo : Odd e := ⟨f, by simp [e, two_mul]⟩
  have hn : b * r ^ 2 * p = m * p ^ e := by
    rw [← hfs]
    dsimp [m, e]
    rw [show p ^ (2 * f + 1) = (p ^ f) ^ 2 * p by rw [pow_succ, pow_mul']]
    ring
  rw [hn] at htest
  have hm : 2 < m := by
    by_contra! hle
    have hpos : 0 < m := by
      have hb0 : 0 < b := by omega
      have hs0 : 0 < s := Nat.div_pos (Nat.le_of_dvd (by omega : 0 < r) hdiv) (Nat.pow_pos hp.pos)
      exact Nat.mul_pos hb0 (Nat.pow_pos hs0)
    exact small_cofactor hp ho he (by omega) hc htest
  obtain ⟨hp1,he1⟩ := structural hp ho heo hm hc htest
  let k := e / 4
  have hek : e = 4 * k + 1 := by dsimp [k]; omega
  have hk : 1 ≤ k := by omega
  have hm1 := cofactor_congruence hp (by omega : 2 ≤ e) hc htest
  have hbound := cofactor_bound hp hp1 (by omega : 4 ≤ e) hm1
  rw [hek] at htest hm1 hbound
  by_cases hk1 : k = 1
  · rw [hk1] at htest hm1 hbound
    exact h1 m p hm hp hp1 hc ⟨b, s, hb, rfl⟩ hbound hm1 htest
  · exact h2 m p k hm hp hp1 hc (by omega) ⟨b, s, hb, rfl⟩ hbound hm1 htest

end OMA.R_mo_146589_R2_H2_R1
