import OMAStatements.S_oeis_a064709

-- Credit: @para1lel

namespace OMA.R_oeis_a064709_R1

private def Smooth (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p = 2 ∨ p = 3

private theorem smooth_of_six_dvd {n : ℕ} (hn : n ≠ 0) (h6 : 6 ∣ n) (hc : n.primeFactors.card = 2) : Smooth n := by
  have htwo := Nat.prime_two.mem_primeFactors ((by decide : 2 ∣ 6).trans h6) hn
  have hthree := Nat.prime_three.mem_primeFactors ((by decide : 3 ∣ 6).trans h6) hn
  have hs : ({2, 3} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    rcases (show p = 2 ∨ p = 3 by simpa using hp) with rfl | rfl
    · exact htwo
    · exact hthree
  have he : ({2, 3} : Finset ℕ) = n.primeFactors :=
    Finset.eq_of_subset_of_card_le hs (by rw [hc]; decide)
  intro p hp hd
  have hm := hp.mem_primeFactors hd hn
  rw [← he] at hm
  simpa using hm

private theorem smooth_of_six_mul {n : ℕ} (hn : n ≠ 0) (hc : (6 * n).primeFactors.card = 2) : Smooth n := by
  intro p hp hd
  exact smooth_of_six_dvd (by positivity) ⟨n, rfl⟩ hc p hp (dvd_mul_of_dvd_right hd 6)

private theorem smooth_mul {n : ℕ} (hn : n ≠ 0) (hs : Smooth n) :
    n = 2 ^ n.factorization 2 * 3 ^ n.factorization 3 := by
  have hsub : n.primeFactors ⊆ ({2, 3} : Finset ℕ) := by
    intro p hp
    exact by simpa using hs p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := Nat.prod_primeFactors_pow_factorization hn
    _ = ∏ p ∈ ({2, 3} : Finset ℕ), p ^ n.factorization p := by
      apply Finset.prod_subset hsub
      intro p _ hp
      have hz : n.factorization p = 0 :=
        Finsupp.notMem_support_iff.1 (Nat.support_factorization n ▸ hp)
      rw [hz, pow_zero]
    _ = _ := by simp

private theorem smooth_odd {n : ℕ} (hn : n ≠ 0) (hs : Smooth n) (h2 : ¬ 2 ∣ n) :
    ∃ b : ℕ, n = 3 ^ b := by
  exact ⟨n.primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd hn
    (fun hp hd => (hs _ hp hd).resolve_left (fun he => h2 (he ▸ hd)))⟩

private theorem smooth_without_three {n : ℕ} (hn : n ≠ 0) (hs : Smooth n) (h3 : ¬ 3 ∣ n) :
    ∃ a : ℕ, n = 2 ^ a := by
  exact ⟨n.primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd hn
    (fun hp hd => (hs _ hp hd).resolve_right (fun he => h3 (he ▸ hd)))⟩

private theorem mod_three_power_two_period {m : ℕ} (h : 3 ^ 2 ≡ 1 [MOD m]) (b : ℕ) :
    3 ^ b ≡ 3 ^ (b % 2) [MOD m] := by
  have hp := h.pow (b / 2)
  calc
    3 ^ b = (3 ^ 2) ^ (b / 2) * 3 ^ (b % 2) := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    _ ≡ 3 ^ (b % 2) [MOD m] := by simpa using hp.mul_right (3 ^ (b % 2))

private theorem pow_two_sub_one_bound (a b : ℕ) (he : 3 ^ b + 1 = 2 ^ a) : 3 ^ b ≤ 9 := by
  by_cases ha : 3 ≤ a
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ha
    have hd : 8 ∣ 2 ^ a := by rw [hk, pow_add]; exact ⟨2 ^ k, rfl⟩
    rw [← he] at hd
    have hm := (mod_three_power_two_period (by decide : 3 ^ 2 ≡ 1 [MOD 8]) b).add_right 1
    have h' := (hm.dvd_iff (dvd_refl 8)).1 hd
    have hlt := Nat.mod_lt b (by decide : 0 < 2)
    interval_cases hr : b % 2 <;> norm_num [hr] at h'
  · have hle : 2 ^ a ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega

private theorem four_dvd_of_large_pow_two {a x : ℕ} (hd : x ∣ 2 ^ a) (hx : 2 < x) : 4 ∣ x := by
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
  have hj : 2 ≤ j := by
    by_contra! hn
    have := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) (show j ≤ 1 by omega)
    omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [pow_add]
  exact ⟨2 ^ k, rfl⟩

private theorem pow_two_add_one_bound (a b : ℕ) (he : 2 ^ a + 1 = 3 ^ b) : 2 ^ a ≤ 9 := by
  by_cases ha : 2 ≤ a
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ha
    have hd : 4 ∣ 2 ^ a := by rw [hk, pow_add]; exact ⟨2 ^ k, rfl⟩
    have hm : 3 ^ b ≡ 1 [MOD 4] := by
      rw [← he]
      exact (Nat.modEq_zero_iff_dvd.2 hd).add_right 1
    have hb : b % 2 = 0 := by
      have hmod := (mod_three_power_two_period (by decide : 3 ^ 2 ≡ 1 [MOD 4]) b).symm.trans hm
      have hlt := Nat.mod_lt b (by decide : 0 < 2)
      interval_cases hr : b % 2
      · rfl
      · simp [Nat.ModEq] at hmod
    let z := 3 ^ (b / 2)
    have hpow : z ^ 2 = 3 ^ b := by
      dsimp [z]
      rw [← pow_mul]
      congr 1
      omega
    have hzpos : 0 < z := Nat.pow_pos (by decide)
    let u := z - 1
    have hzu : z = u + 1 := by dsimp [u]; omega
    have hfact : u * (u + 2) = 2 ^ a := by
      have he' : (u + 1) ^ 2 = 2 ^ a + 1 := by rw [← hzu, hpow, he]
      have hr : (u + 1) ^ 2 = u * (u + 2) + 1 := by ring
      omega
    have hzle : z ≤ 3 := by
      by_contra! hz
      have hu := four_dvd_of_large_pow_two (show u ∣ 2 ^ a from ⟨u + 2, hfact.symm⟩) (by omega)
      have hv := four_dvd_of_large_pow_two (show u + 2 ∣ 2 ^ a from ⟨u, by rw [mul_comm, hfact]⟩) (by omega)
      omega
    have hsq := Nat.pow_le_pow_left hzle 2
    omega
  · have hle : 2 ^ a ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- Consecutive positive integers supported on the primes 2 and 3 have small lower endpoint. -/
private theorem adjacent_smooth_bound {n : ℕ} (hn : n ≠ 0) (h : Smooth n) (h' : Smooth (n + 1)) : n ≤ 9 := by
  by_cases hn1 : n = 1
  · omega
  by_cases h2 : 2 ∣ n
  · obtain ⟨b, hb⟩ := smooth_odd (by omega) h' (by omega)
    have h3 : ¬ 3 ∣ n := by
      intro hd
      have hbpos : 0 < b := by
        by_contra! hb0
        have : b = 0 := by omega
        simp [this] at hb
        omega
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hbpos
      have hnext : 3 ∣ n + 1 := by rw [hb, pow_add]; exact ⟨3 ^ c, rfl⟩
      omega
    obtain ⟨a, ha⟩ := smooth_without_three hn h h3
    rw [ha]
    exact pow_two_add_one_bound a b (by omega)
  · obtain ⟨b, hb⟩ := smooth_odd hn h h2
    have h3 : ¬ 3 ∣ n + 1 := by
      intro hd
      have hbpos : 0 < b := by
        by_contra! hb0
        have : b = 0 := by omega
        simp [this] at hb
        omega
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hbpos
      have hcur : 3 ∣ n := by rw [hb, pow_add]; exact ⟨3 ^ c, rfl⟩
      omega
    obtain ⟨a, ha⟩ := smooth_without_three (by omega) h' h3
    rw [hb]
    exact pow_two_sub_one_bound a b (by omega)

private def Run (m : ℕ) : Prop := ∀ i : Fin 9, (m + i.val).primeFactors.card = 2

private theorem no_small_run {m : ℕ} (hm : m < 60) : ¬ Run m := by
  have h : ∀ m : Fin 60, ¬ Run m := by unfold Run; decide +kernel
  exact h ⟨m, hm⟩

private theorem run_mod_six {m : ℕ} (hm : 60 ≤ m) (hr : Run m) : m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 := by
  have hex : ¬ ∃ i : Fin 3, 6 ∣ m + i.val := by
    rintro ⟨i, d, hd⟩
    have hd' : m + (i.val + 6) = 6 * (d + 1) := by omega
    have h1 := smooth_of_six_mul (show d ≠ 0 by omega) (hd ▸ hr ⟨i.val, by omega⟩)
    have h2 := smooth_of_six_mul (show d + 1 ≠ 0 by omega) (hd' ▸ hr ⟨i.val + 6, by omega⟩)
    have := adjacent_smooth_bound (by omega : d ≠ 0) h1 h2
    omega
  by_contra! h
  have hcase : m % 6 = 0 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
  rcases hcase with h0 | h4 | h5
  · exact hex ⟨0, by change 6 ∣ m + 0; omega⟩
  · exact hex ⟨2, by change 6 ∣ m + 2; omega⟩
  · exact hex ⟨1, by change 6 ∣ m + 1; omega⟩

private theorem run_mod_thirty {m : ℕ} (hm : 60 ≤ m) (hr : Run m) :
    1 ≤ m % 30 ∧ m % 30 ≤ 21 := by
  have hfail (i : Fin 9) (hd : 30 ∣ m + i.val) : False := by
    have hs := smooth_of_six_dvd (by omega : m + i.val ≠ 0) ((by decide : 6 ∣ 30).trans hd) (hr i)
    have := hs 5 (by decide) ((by decide : 5 ∣ 30).trans hd)
    omega
  constructor
  · by_contra! h
    exact hfail 0 (by change 30 ∣ m + 0; omega)
  · by_contra! h
    exact hfail ⟨30 - m % 30, by omega⟩ (by dsimp; omega)

private theorem centered {m j : ℕ} (hm : 60 ≤ m) (hr : Run m) (hj : j < 9) (hd : 6 ∣ m + j) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ m + j = 2 ^ a * 3 ^ b := by
  have hmn : m + j ≠ 0 := by omega
  have h2 : 2 ∣ m + j := (by decide : 2 ∣ 6).trans hd
  have h3 : 3 ∣ m + j := (by decide : 3 ∣ 6).trans hd
  have hs := smooth_of_six_dvd hmn hd (hr ⟨j, hj⟩)
  have ha : 0 < (m + j).factorization 2 := by
    have hnz := (Finsupp.mem_support_iff.1 (Nat.support_factorization (m + j) ▸ Nat.prime_two.mem_primeFactors h2 hmn))
    omega
  have hb : 0 < (m + j).factorization 3 := by
    have hnz := (Finsupp.mem_support_iff.1 (Nat.support_factorization (m + j) ▸ Nat.prime_three.mem_primeFactors h3 hmn))
    omega
  exact ⟨_, _, ha, hb, smooth_mul hmn hs⟩

private theorem center_shape {m j : ℕ} (hm : 60 ≤ m) (hr : Run m) (hj : j < 9) (hd : 6 ∣ m + j) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ 60 + j ≤ 2 ^ a * 3 ^ b ∧
      1 ≤ (2 ^ a * 3 ^ b - j) % 30 ∧ (2 ^ a * 3 ^ b - j) % 30 ≤ 21 ∧
      ∀ i : Fin 9, ((2 ^ a * 3 ^ b - j) + i.val).primeFactors.card = 2 := by
  obtain ⟨a, b, ha, hb, he⟩ := centered hm hr hj hd
  have hstart : 2 ^ a * 3 ^ b - j = m := by omega
  obtain ⟨hlo, hhi⟩ := run_mod_thirty hm hr
  exact ⟨a, b, ha, hb, by omega, hstart.symm ▸ hlo, hstart.symm ▸ hhi, fun i => by rw [hstart]; exact hr i⟩

/-- The block from 141 through 148 has exactly eight terms. -/
theorem sharp_example : (∀ i : Fin 8, (141 + i.val).primeFactors.card = 2) ∧
    (140 : ℕ).primeFactors.card ≠ 2 ∧ (149 : ℕ).primeFactors.card ≠ 2 := by
  decide +kernel

/-- Exclude a smooth center at offset three. -/
def H1 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → 63 ≤ 2 ^ a * 3 ^ b →
  1 ≤ (2 ^ a * 3 ^ b - 3) % 30 → (2 ^ a * 3 ^ b - 3) % 30 ≤ 21 →
  ∃ i : Fin 9, ((2 ^ a * 3 ^ b - 3) + i.val).primeFactors.card ≠ 2

/-- Exclude a smooth center at offset four. -/
def H2 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → 64 ≤ 2 ^ a * 3 ^ b →
  1 ≤ (2 ^ a * 3 ^ b - 4) % 30 → (2 ^ a * 3 ^ b - 4) % 30 ≤ 21 →
  ∃ i : Fin 9, ((2 ^ a * 3 ^ b - 4) + i.val).primeFactors.card ≠ 2

/-- Exclude a smooth center at offset five. -/
def H3 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → 65 ≤ 2 ^ a * 3 ^ b →
  1 ≤ (2 ^ a * 3 ^ b - 5) % 30 → (2 ^ a * 3 ^ b - 5) % 30 ≤ 21 →
  ∃ i : Fin 9, ((2 ^ a * 3 ^ b - 5) + i.val).primeFactors.card ≠ 2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a064709.main := by
  intro h1 h2 h3
  rintro ⟨m, hg⟩
  have hr : Run m := fun i => hg i.val i.isLt
  by_cases hm : 60 ≤ m
  · rcases run_mod_six hm hr with h | h | h
    · obtain ⟨a, b, ha, hb, hsize, hlo, hhi, hr'⟩ := center_shape hm hr (j := 5) (by decide) (by omega)
      obtain ⟨i, hi⟩ := h3 a b ha hb hsize hlo hhi
      exact hi (hr' i)
    · obtain ⟨a, b, ha, hb, hsize, hlo, hhi, hr'⟩ := center_shape hm hr (j := 4) (by decide) (by omega)
      obtain ⟨i, hi⟩ := h2 a b ha hb hsize hlo hhi
      exact hi (hr' i)
    · obtain ⟨a, b, ha, hb, hsize, hlo, hhi, hr'⟩ := center_shape hm hr (j := 3) (by decide) (by omega)
      obtain ⟨i, hi⟩ := h1 a b ha hb hsize hlo hhi
      exact hi (hr' i)
  · exact no_small_run (by omega) hr

/-- The three smooth-centered exclusions are jointly equivalent to the exact claim. -/
theorem residual_iff : (type_of% @OMA.S_oeis_a064709.main) ↔ H1 ∧ H2 ∧ H3 := by
  classical
  constructor
  · intro h
    have fails (m : ℕ) : ∃ i : Fin 9, (m + i.val).primeFactors.card ≠ 2 := by
      by_contra! he
      exact h ⟨m, fun i hi => he ⟨i, hi⟩⟩
    exact ⟨fun a b _ _ _ _ _ => fails (2 ^ a * 3 ^ b - 3),
      fun a b _ _ _ _ _ => fails (2 ^ a * 3 ^ b - 4),
      fun a b _ _ _ _ _ => fails (2 ^ a * 3 ^ b - 5)⟩
  · rintro ⟨h1, h2, h3⟩
    exact main h1 h2 h3

end OMA.R_oeis_a064709_R1
