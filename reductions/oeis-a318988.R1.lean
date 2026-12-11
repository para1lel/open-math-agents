import OMAStatements.S_oeis_a318988

-- Credit: @para1lel

namespace OMA.R_oeis_a318988_R1

open OMA.S_oeis_a318988

private def divisor (m : ℕ) : ℕ := if 3 ∣ m then 3 else 1

private def core (m : ℕ) : ℕ := (m + 1) * (m + 2) / (6 / divisor m)

private def left (m : ℕ) : ℕ := m / divisor m

private def right (m : ℕ) : ℕ := (m + 3) / divisor m

private def adjusted (m x : ℕ) : ℕ :=
  if 2 ∣ core m ∧ 2 ∣ x then 2 * x.totient else x.totient

private theorem denominator_dvd (m : ℕ) : 6 / divisor m ∣ (m + 1) * (m + 2) := by
  have h2 : 2 ∣ (m + 1) * (m + 2) := by
    by_cases h : 2 ∣ m + 1
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right (by omega : 2 ∣ m + 2) _
  by_cases h : 3 ∣ m
  · simpa [divisor, h] using h2
  · have h3 : 3 ∣ (m + 1) * (m + 2) := by
      by_cases h' : 3 ∣ m + 1
      · exact dvd_mul_of_dvd_left h' _
      · exact dvd_mul_of_dvd_right (by omega : 3 ∣ m + 2) _
    simpa [divisor, h] using (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3

private theorem core_eq (m : ℕ) : 6 / divisor m * core m = (m + 1) * (m + 2) :=
  Nat.mul_div_cancel' (denominator_dvd m)

private theorem core_pos (m : ℕ) : 0 < core m := by
  by_contra! h
  have hz : core m = 0 := by omega
  have he := core_eq m
  rw [hz, mul_zero] at he
  exact (Nat.ne_of_gt (by positivity : 0 < (m + 1) * (m + 2))) he.symm

private theorem left_eq (m : ℕ) : divisor m * left m = m := by
  apply Nat.mul_div_cancel'
  by_cases h : 3 ∣ m <;> simp [divisor, h]

private theorem right_eq (m : ℕ) : divisor m * right m = m + 3 := by
  apply Nat.mul_div_cancel'
  by_cases h : 3 ∣ m
  · simp [divisor, h]
  · simp [divisor, h]

private theorem six_tet {m : ℕ} (hm : 1 ≤ m) : 6 * tet m = m * (m + 1) * (m + 2) := by
  have he := Nat.descFactorial_eq_factorial_mul_choose (m + 2) 3
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ] at he
  have hm' : m + 2 - 2 = m := by omega
  have hm'' : m + 2 - 1 = m + 1 := by omega
  simpa [tet, hm', hm'', Nat.factorial, mul_assoc] using he.symm

private theorem tet_mul {m : ℕ} (hm : 1 ≤ m) :
    tet m = core m * left m ∧ tet (m + 1) = core m * right m := by
  have hc := core_eq m
  have hl := left_eq m
  have hr := right_eq m
  have hd : (6 / divisor m) * divisor m = 6 := by
    by_cases h : 3 ∣ m <;> simp [divisor, h]
  constructor <;> apply Nat.mul_left_cancel (by decide : 0 < 6)
  · calc
      6 * tet m = m * ((m + 1) * (m + 2)) := by rw [six_tet hm, mul_assoc]
      _ = (divisor m * left m) * ((6 / divisor m) * core m) := by rw [hl, hc]
      _ = ((6 / divisor m) * divisor m) * (core m * left m) := by ring
      _ = 6 * (core m * left m) := by rw [hd]
  · calc
      6 * tet (m + 1) = (m + 3) * ((m + 1) * (m + 2)) := by
        rw [six_tet (by omega : 1 ≤ m + 1)]
        ring
      _ = (divisor m * right m) * ((6 / divisor m) * core m) := by rw [hr, hc]
      _ = ((6 / divisor m) * divisor m) * (core m * right m) := by ring
      _ = 6 * (core m * right m) := by rw [hd]

private theorem core_gcd_dvd_two {m x : ℕ} (hx : x ∣ m ∨ x ∣ m + 3) :
    (core m).gcd x ∣ 2 := by
  have h₁ := Nat.gcd_dvd_left (core m) x
  have h₂ := Nat.gcd_dvd_right (core m) x
  have hprod : (core m).gcd x ∣ (m + 1) * (m + 2) := by
    rw [← core_eq m]
    exact dvd_mul_of_dvd_right h₁ _
  have hnear : (core m).gcd x ∣ m * (m + 3) := by
    rcases hx with hx | hx
    · exact dvd_mul_of_dvd_left (h₂.trans hx) _
    · exact dvd_mul_of_dvd_right (h₂.trans hx) _
  have hpoly : (m + 1) * (m + 2) = m * (m + 3) + 2 := by ring
  rw [hpoly] at hprod
  exact (Nat.dvd_add_iff_right hnear).2 hprod

private theorem adjusted_eq {m x : ℕ} (hx : x ∣ m ∨ x ∣ m + 3) :
    (core m * x).totient = (core m).totient * adjusted m x := by
  have hg := core_gcd_dvd_two hx
  have he := Nat.totient_gcd_mul_totient_mul (core m) x
  unfold adjusted
  split
  · rename_i h
    have h₂ : 2 ∣ (core m).gcd x := Nat.dvd_gcd h.1 h.2
    have hg' := Nat.dvd_antisymm hg h₂
    rw [hg'] at he
    have hφ : Nat.totient 2 = 1 := by decide
    rw [hφ, one_mul, mul_assoc, mul_comm x.totient 2] at he
    exact he
  · rename_i h
    have hg' : (core m).gcd x = 1 := by
      have hd : (core m).gcd x ≤ 2 := Nat.le_of_dvd (by decide) hg
      have hzero : (core m).gcd x ≠ 0 := by
        intro hz
        rw [hz] at hg
        omega
      by_contra! hn
      have htwo : (core m).gcd x = 2 := by omega
      exact h ⟨htwo ▸ Nat.gcd_dvd_left _ _, htwo ▸ Nat.gcd_dvd_right _ _⟩
    simpa [hg'] using he

/-- Cancel the common positive factor from each pair of adjacent tetrahedra. -/
theorem adjacent_iff {m : ℕ} (hm : 1 ≤ m) :
    (tet m).totient = (tet (m + 1)).totient ↔ adjusted m (left m) = adjusted m (right m) := by
  obtain ⟨hl, hr⟩ := tet_mul hm
  have hleft : left m ∣ m := ⟨divisor m, by rw [mul_comm, left_eq]⟩
  have hright : right m ∣ m + 3 := ⟨divisor m, by rw [mul_comm, right_eq]⟩
  rw [hl, hr, adjusted_eq (Or.inl hleft), adjusted_eq (Or.inr hright)]
  exact Nat.mul_left_cancel_iff (Nat.totient_pos.2 (core_pos m))

private theorem quotient_facts {m : ℕ} (hm : 18 ≤ m) :
    (left m + 1 ≤ right m ∧ right m ≤ left m + 3) ∧ 6 ≤ left m ∧
    (left m % 2 = m % 2 ∧ right m % 2 = (m + 3) % 2) ∧
    (left m % 4 = 0 ↔ m % 4 = 0) := by
  have hl := left_eq m
  have hr := right_eq m
  by_cases h : 3 ∣ m <;> simp only [divisor, h, if_true, if_false, one_mul] at hl hr <;> omega

private theorem even_core_forces_rem {m : ℕ} (hc : 2 ∣ core m) : m % 4 = 2 ∨ m % 4 = 3 := by
  have he := core_eq m
  have h4 : 4 ∣ (m + 1) * (m + 2) := by
    obtain ⟨t, ht⟩ := hc
    by_cases h : 3 ∣ m
    · refine ⟨t, ?_⟩
      rw [← he, ht]
      simp [divisor, h]
      omega
    · refine ⟨3 * t, ?_⟩
      rw [← he, ht]
      simp [divisor, h]
      omega
  have hprod : ((m + 1) * (m + 2)) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.1 h4
  rw [Nat.mul_mod, Nat.add_mod m 1, Nat.add_mod m 2] at hprod
  have hlt := Nat.mod_lt m (by decide : 0 < 4)
  interval_cases h : m % 4
  · norm_num at hprod
  · norm_num at hprod
  · omega
  · omega

private theorem prime_totient_bound {p x : ℕ} (hp : p.Prime) (hd : p ∣ x) (hx : x ≠ 0) :
    p * x.totient ≤ (p - 1) * x := by
  have hmem := hp.mem_primeFactors hd hx
  have hproduct : (∏ q ∈ x.primeFactors.erase p, (1 - (q : ℚ)⁻¹)) ≤ 1 := by
    apply Finset.prod_le_one
    · intro q hq
      have hq' := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).one_lt
      have hqR : (1 : ℚ) ≤ q := by exact_mod_cast hq'.le
      have := one_div_le_one_div_of_le (show (0 : ℚ) < 1 by norm_num) hqR
      simpa [one_div, sub_nonneg] using this
    · intro q _
      exact sub_le_self _ (by positivity)
  have hpR : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hmul : (p : ℚ) * (1 - (p : ℚ)⁻¹) = p - 1 := by field_simp
  have he := Nat.totient_eq_mul_prod_factors x
  rw [← Finset.mul_prod_erase _ _ hmem] at he
  have hb : (p : ℚ) * (x.totient : ℚ) ≤ ((p : ℚ) - 1) * x := by
    calc
      _ = ((p : ℚ) - 1) * x * ∏ q ∈ x.primeFactors.erase p, (1 - (q : ℚ)⁻¹) := by
        rw [he, ← hmul]
        ring
      _ ≤ ((p : ℚ) - 1) * x * 1 := by
        apply mul_le_mul_of_nonneg_left hproduct
        have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hp.one_lt.le
        exact mul_nonneg (sub_nonneg.mpr hp1) (by positivity)
      _ = _ := mul_one _
  have hcast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
    rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  rw [← hcast] at hb
  exact_mod_cast hb

private theorem even_totient_bound {x : ℕ} (hx : 2 ∣ x) : 2 * x.totient ≤ x := by
  by_cases h : x = 0
  · simp [h]
  · simpa using prime_totient_bound Nat.prime_two hx h

private theorem right_not_prime {m : ℕ} (hm : 18 ≤ m)
    (he : adjusted m (left m) = adjusted m (right m)) : ¬ (right m).Prime := by
  intro hp
  obtain ⟨⟨hgap, _⟩, hsize, ⟨hl, hr⟩, h4⟩ := quotient_facts hm
  have htwo : ¬ 2 ∣ right m := by
    intro hd
    have := (Nat.dvd_prime hp).1 hd
    omega
  have hleft : 2 ∣ left m := by omega
  have hf : (right m).totient = right m - 1 := Nat.totient_prime hp
  have hlt : (left m).totient < left m := Nat.totient_lt _ (by omega)
  unfold adjusted at he
  have hneg : ¬ (2 ∣ core m ∧ 2 ∣ right m) := fun h => htwo h.2
  rw [if_neg hneg, hf] at he
  split at he
  · rename_i h
    have hrem : m % 4 = 2 := by
      rcases even_core_forces_rem h.1 with h' | h' <;> omega
    have hnot4 : left m % 4 ≠ 0 := fun h' => by have := h4.1 h'; omega
    rcases hleft with ⟨z, hz⟩
    have hzOdd : Odd z := Nat.not_even_iff_odd.1 (by rintro ⟨t, ht⟩; omega)
    have hφ := Nat.totient_lt z (by omega)
    rw [hz, Nat.totient_two_mul_of_odd hzOdd] at he
    omega
  · omega

private theorem totient_ne_sub_two {n : ℕ} (hn : 6 ≤ n) : n.totient ≠ n - 2 := by
  intro he
  by_cases hp : n.Prime
  · have := Nat.totient_prime hp
    omega
  let p := n.minFac
  have hpp : p.Prime := Nat.minFac_prime (by omega)
  have hp2 : 2 ≤ p := hpp.two_le
  obtain ⟨a, ha⟩ := Nat.minFac_dvd n
  change n = p * a at ha
  have hsq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hp
  have hpa : p ≤ a := by
    by_contra! h
    have hlt := Nat.mul_lt_mul_of_pos_left h hpp.pos
    rw [pow_two, ha] at hsq
    omega
  have ha3 : 3 ≤ a := by
    by_contra! h
    have hle := Nat.mul_le_mul (show p ≤ 2 by omega) (show a ≤ 2 by omega)
    omega
  have hb := prime_totient_bound hpp ⟨a, ha⟩ (by omega)
  rw [he] at hb
  have hidentity : p * (n - 2) + 2 * p = n * p := by
    calc
      _ = (n - 2 + 2) * p := by ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 2 ≤ n)]
  have hidentity' : (p - 1) * n + n = n * p := by
    calc
      _ = (p - 1 + 1) * n := by ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p), mul_comm]
  have hle := Nat.mul_le_mul_left p ha3
  omega

private theorem left_original_not_prime {m : ℕ} (hm : 18 ≤ m)
    (he : adjusted m (left m) = adjusted m (right m)) : ¬ m.Prime := by
  intro hp
  have htwo : ¬ 2 ∣ m := by
    intro hd
    have := (Nat.dvd_prime hp).1 hd
    omega
  have hthree : ¬ 3 ∣ m := by
    intro hd
    have := (Nat.dvd_prime hp).1 hd
    omega
  have hleft : left m = m := by simp [left, divisor, hthree]
  have hright : right m = m + 3 := by simp [right, divisor, hthree]
  have hright_even : 2 ∣ m + 3 := by omega
  have hf := Nat.totient_prime hp
  unfold adjusted at he
  rw [hleft, hright, if_neg (show ¬ (2 ∣ core m ∧ 2 ∣ m) from fun h => htwo h.2), hf] at he
  split at he
  · rename_i h
    have hrem : m % 4 = 3 := by
      rcases even_core_forces_rem h.1 with h' | h' <;> omega
    obtain ⟨z, hz⟩ := hright_even
    have hodd : Odd z := Nat.not_even_iff_odd.1 (by rintro ⟨t, ht⟩; omega)
    rw [hz, Nat.totient_two_mul_of_odd hodd] at he
    exact totient_ne_sub_two (by omega : 6 ≤ z) (by omega)
  · have := even_totient_bound hright_even
    omega

private theorem right_original_not_prime {m : ℕ} (hm : 18 ≤ m)
    (he : adjusted m (left m) = adjusted m (right m)) : ¬ (m + 3).Prime := by
  intro hp
  have hthree : ¬ 3 ∣ m := by
    intro hd
    have := (Nat.dvd_prime hp).1 (show 3 ∣ m + 3 by omega)
    omega
  have hright : right m = m + 3 := by simp [right, divisor, hthree]
  exact right_not_prime hm he (hright.symm ▸ hp)

private def coincides (m : ℕ) : Prop := adjusted m (left m) = adjusted m (right m)

private instance (m : ℕ) : Decidable (coincides m) := inferInstanceAs (Decidable (_ = _))

private def run (k : ℕ) : Prop := coincides k ∧ coincides (k + 1) ∧ coincides (k + 2)

private instance (k : ℕ) : Decidable (run k) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private theorem small_no_run {k : ℕ} (hk : 1 ≤ k) (hlarge : k < 345) : ¬ run k := by
  have h : ∀ r : Fin 345, 1 ≤ r.val → ¬ run r := by decide +kernel
  exact h ⟨k, hlarge⟩ hk

private theorem run_composite {k : ℕ} (hk : 18 ≤ k) (hr : run k) :
    ∀ i : Fin 6, ¬ (k + i.val).Prime := by
  obtain ⟨h0, h1, h2⟩ := hr
  intro i
  fin_cases i
  · exact left_original_not_prime hk h0
  · exact left_original_not_prime (by omega) h1
  · exact left_original_not_prime (by omega) h2
  · exact right_original_not_prime hk h0
  · exact right_original_not_prime (by omega : 18 ≤ k + 1) h1
  · exact right_original_not_prime (by omega : 18 ≤ k + 2) h2

private def smallPrimes : Finset ℕ := {5, 7, 11, 13, 17, 19}

private def densityFactor (p : ℕ) : ℚ := 1 - (p : ℚ)⁻¹

private theorem density_mono {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    densityFactor p ≤ densityFactor q := by
  apply sub_le_sub_left
  simpa only [one_div] using one_div_le_one_div_of_le
    (show (0 : ℚ) < p by exact_mod_cast hp) (show (p : ℚ) ≤ q by exact_mod_cast hpq)

private theorem density_nonneg {q : ℕ} (hq : 0 < q) : 0 ≤ densityFactor q := by
  simpa [densityFactor] using density_mono (p := 1) (by decide) hq

-- The density comparison and residue table follow the approach of @thehalvo.
private theorem seven_prime_factors {w : ℕ} (hw : 114 < w) (h2 : ¬ 2 ∣ w) (h3 : ¬ 3 ∣ w)
    (hedge : 2 * w.totient ≤ w + 3) : 7 ≤ w.primeFactors.card := by
  by_contra! hcard
  let P := w.primeFactors
  let S := smallPrimes
  have hs : S.card = 6 := by decide
  have hcard' : (P \ S).card ≤ (S \ P).card :=
    Finset.card_sdiff_le_card_sdiff_iff.mpr (hs ▸ (show P.card ≤ 6 by dsimp [P]; omega))
  have low : ∀ p ∈ S, 0 < p ∧ p ≤ 19 := by decide
  have hi {p : ℕ} (hp : p ∈ P \ S) : 19 ≤ p := by
    obtain ⟨hpP, hpS⟩ := Finset.mem_sdiff.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hpP
    have hd := Nat.dvd_of_mem_primeFactors hpP
    have ht : ∀ r : Fin 19, r.val.Prime → r.val ≠ 2 → r.val ≠ 3 → r.val ∈ S := by decide
    by_contra! hl
    exact hpS (ht ⟨p, hl⟩ hprime (fun h => h2 (h ▸ hd)) (fun h => h3 (h ▸ hd)))
  have boundMissing : (∏ p ∈ S \ P, densityFactor p) ≤ densityFactor 19 ^ (S \ P).card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hp
      exact density_nonneg (low p (Finset.mem_sdiff.mp hp).1).1
    · intro p hp
      obtain ⟨hpos, hle⟩ := low p (Finset.mem_sdiff.mp hp).1
      exact density_mono hpos hle
  have boundExtra : densityFactor 19 ^ (P \ S).card ≤ ∏ p ∈ P \ S, densityFactor p := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hp
      norm_num [densityFactor]
    · intro p hp
      exact density_mono (by decide) (hi hp)
  have expBound : densityFactor 19 ^ (S \ P).card ≤ densityFactor 19 ^ (P \ S).card :=
    pow_le_pow_of_le_one (by norm_num [densityFactor]) (by norm_num [densityFactor]) hcard'
  have products : (∏ p ∈ S, densityFactor p) ≤ ∏ p ∈ P, densityFactor p := by
    rw [← S.prod_inter_mul_prod_sdiff P, ← P.prod_inter_mul_prod_sdiff S, Finset.inter_comm P S]
    apply mul_le_mul_of_nonneg_left (boundMissing.trans (expBound.trans boundExtra))
    exact Finset.prod_nonneg fun p hp => density_nonneg (low p (Finset.mem_inter.mp hp).1).1
  have value : (∏ p ∈ S, densityFactor p) = (165888 : ℚ) / 323323 := by
    norm_num [S, smallPrimes, densityFactor, Finset.prod_insert]
  rw [value] at products
  have bound := mul_le_mul_of_nonneg_left products (show (0 : ℚ) ≤ w by positivity)
  change (w : ℚ) * _ ≤ w * ∏ p ∈ w.primeFactors, (1 - (p : ℚ)⁻¹) at bound
  rw [← Nat.totient_eq_mul_prod_factors] at bound
  have : 165888 * w ≤ 323323 * w.totient := by
    exact_mod_cast (show 165888 * (w : ℚ) ≤ 323323 * w.totient by linarith)
  omega

private theorem eligible_step (k : ℕ) (h9 : k % 36 ≠ 9) (h22 : k % 36 ≠ 22) :
    ∃ i : Fin 3, ((k + i.val) % 4 = 0 ∧ ¬ 9 ∣ k + i.val + 3) ∨
      ((k + i.val) % 4 = 1 ∧ ¬ 9 ∣ k + i.val) := by
  have table : ∀ r : Fin 36, r.val ≠ 9 → r.val ≠ 22 → ∃ i : Fin 3,
      ((r.val + i.val) % 4 = 0 ∧ ¬ 9 ∣ r.val + i.val + 3) ∨
      ((r.val + i.val) % 4 = 1 ∧ ¬ 9 ∣ r.val + i.val) := by decide
  let r : Fin 36 := ⟨k % 36, Nat.mod_lt _ (by decide)⟩
  have hr : k ≡ r.val [MOD 36] := by simp [Nat.ModEq, r]
  obtain ⟨i, hi⟩ := table r h9 h22
  have hm := hr.add_right i.val
  have h4 : (k + i.val) % 4 = (r.val + i.val) % 4 := hm.of_dvd (by decide : 4 ∣ 36)
  exact ⟨i, by simpa only [h4, hm.dvd_iff (by decide : 9 ∣ 36),
    (hm.add_right 3).dvd_iff (by decide : 9 ∣ 36)] using hi⟩

private theorem run_dense {k : ℕ} (hk : 345 ≤ k) (h9 : k % 36 ≠ 9) (h22 : k % 36 ≠ 22)
    (hr : run k) : ∃ j : Fin 6, 7 ≤ (k + j.val).primeFactors.card := by
  obtain ⟨i, hi⟩ := eligible_step k h9 h22
  let m := k + i.val
  have hm : 345 ≤ m := by dsimp [m]; omega
  have he : coincides m := by
    dsimp [m]
    fin_cases i
    · exact hr.1
    · exact hr.2.1
    · exact hr.2.2
  change adjusted m (left m) = adjusted m (right m) at he
  change (m % 4 = 0 ∧ ¬ 9 ∣ m + 3) ∨ (m % 4 = 1 ∧ ¬ 9 ∣ m) at hi
  have hc : ¬ 2 ∣ core m := by
    intro hd
    have := even_core_forces_rem hd
    omega
  simp only [adjusted, hc, false_and, if_false] at he
  obtain ⟨⟨hgap, hgap'⟩, _, ⟨hl, hr'⟩, _⟩ := quotient_facts (by omega : 18 ≤ m)
  have hleft := left_eq m
  have hright := right_eq m
  rcases hi with ⟨h4, h9'⟩ | ⟨h4, h9'⟩
  · have hsize : 114 < right m := by
      by_cases h : 3 ∣ m <;> simp [divisor, h] at hright <;> omega
    have h3 : ¬ 3 ∣ right m := by
      by_cases h : 3 ∣ m <;> simp [divisor, h] at hright <;> omega
    have hb := even_totient_bound (show 2 ∣ left m by omega)
    have hdense := seven_prime_factors hsize (by omega) h3 (by omega : 2 * (right m).totient ≤ right m + 3)
    have hdvd : right m ∣ m + 3 := ⟨divisor m, by rw [mul_comm, right_eq]⟩
    have hcard := hdense.trans (Finset.card_le_card (Nat.primeFactors_mono hdvd (by omega)))
    exact ⟨⟨i.val + 3, by omega⟩, by simpa [m, Nat.add_assoc] using hcard⟩
  · have hsize : 114 < left m := by
      by_cases h : 3 ∣ m <;> simp [divisor, h] at hleft <;> omega
    have h3 : ¬ 3 ∣ left m := by
      by_cases h : 3 ∣ m <;> simp [divisor, h] at hleft <;> omega
    have hb := even_totient_bound (show 2 ∣ right m by omega)
    have hdense := seven_prime_factors hsize (by omega) h3 (by omega : 2 * (left m).totient ≤ left m + 3)
    have hdvd : left m ∣ m := ⟨divisor m, by rw [mul_comm, left_eq]⟩
    have hcard := hdense.trans (Finset.card_le_card (Nat.primeFactors_mono hdvd (by omega)))
    exact ⟨⟨i.val, by omega⟩, hcard⟩

private theorem run_iff {k : ℕ} (hk : 1 ≤ k) : run k ↔
    (tet k).totient = (tet (k + 1)).totient ∧
    (tet (k + 1)).totient = (tet (k + 2)).totient ∧
    (tet (k + 2)).totient = (tet (k + 3)).totient := by
  unfold run coincides
  rw [← adjacent_iff hk, ← adjacent_iff (by omega : 1 ≤ k + 1),
    ← adjacent_iff (by omega : 1 ≤ k + 2)]

/-- Exclude normalized equalities in the two exceptional residue classes. -/
def H1 : Prop := ∀ k : ℕ, 345 ≤ k → (k % 36 = 9 ∨ k % 36 = 22) →
  (∀ i : Fin 6, ¬ (k + i.val).Prime) → ¬ run k

/-- Elsewhere only composite windows with a seven-prime member remain. -/
def H2 : Prop := ∀ k : ℕ, 345 ≤ k → k % 36 ≠ 9 → k % 36 ≠ 22 →
  (∀ i : Fin 6, ¬ (k + i.val).Prime) → (∃ j : Fin 6, 7 ≤ (k + j.val).primeFactors.card) → ¬ run k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a318988.main := by
  intro h1 h2
  rintro ⟨k, hk, htet⟩
  have hr := (run_iff hk).2 htet
  by_cases hlarge : 345 ≤ k
  · have hc := run_composite (by omega) hr
    by_cases he : k % 36 = 9 ∨ k % 36 = 22
    · exact h1 k hlarge he hc hr
    · have h9 : k % 36 ≠ 9 := fun h => he (Or.inl h)
      have h22 : k % 36 ≠ 22 := fun h => he (Or.inr h)
      exact h2 k hlarge h9 h22 hc (run_dense hlarge h9 h22 hr) hr
  · exact small_no_run hk (by omega) hr

/-- The two residual classes are jointly equivalent to the exact target. -/
theorem residual_iff : (type_of% @OMA.S_oeis_a318988.main) ↔ H1 ∧ H2 := by
  constructor
  · intro h
    constructor
    · intro k hk _ _ hr
      exact h ⟨k, by omega, (run_iff (by omega)).1 hr⟩
    · intro k hk _ _ _ _ hr
      exact h ⟨k, by omega, (run_iff (by omega)).1 hr⟩
  · rintro ⟨h1, h2⟩
    exact main h1 h2

end OMA.R_oeis_a318988_R1
