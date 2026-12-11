import OMAStatements.S_oeis_a232861

namespace OMA.R_oeis_a232861_R1

open OMA.S_oeis_a232861 (pr)

private theorem nth_prime_lower (i : ℕ) (hi : 1 ≤ i) :
    2 * i + 1 ≤ Nat.nth Nat.Prime i := by
  induction i, hi using Nat.le_induction with
  | base => exact Nat.add_two_le_nth_prime 1
  | succ i hi ih =>
    have hp := Nat.prime_nth_prime i
    have hq := Nat.prime_nth_prime (i + 1)
    have hlt : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i + 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
    have hmin := Nat.add_two_le_nth_prime (i + 1)
    have hoddP := hp.eq_two_or_odd.resolve_left (by omega)
    have hoddQ := hq.eq_two_or_odd.resolve_left (by omega)
    omega

/-- From the second index onward the indexed prime is at least twice the index minus one. -/
theorem prime_lower {k : ℕ} (hk : 2 ≤ k) : 2 * k - 1 ≤ pr k := by
  have h := nth_prime_lower (k - 1) (by omega)
  unfold pr
  omega

private theorem no_small_dvd {p d : ℕ} (hp : p.Prime) (hd : d.Prime) (hlt : d < p) : ¬ d ∣ p := by
  intro h
  rcases (Nat.dvd_prime hp).mp h with he | he
  · have := hd.two_le
    omega
  · omega

/-- Every sextuple in the tail is centered at a multiple of six. -/
theorem center_multiple_six {k : ℕ} (hk : 8 < k) (hl : (k - 1).Prime)
    (hr : (k + 1).Prime) : 6 ∣ k := by
  have h2 := hl.eq_two_or_odd.resolve_left (by omega)
  have h3l := no_small_dvd hl Nat.prime_three (by omega)
  have h3r := no_small_dvd hr Nat.prime_three (by omega)
  rw [Nat.dvd_iff_mod_eq_zero] at h3l h3r
  have hpar : 2 ∣ k := by omega
  have hmleft : k % 3 = ((k - 1) % 3 + 1) % 3 := by
    have he : k - 1 + 1 = k := by omega
    calc
      k % 3 = (k - 1 + 1) % 3 := congrArg (· % 3) he.symm
      _ = ((k - 1) % 3 + 1) % 3 := Nat.add_mod (k - 1) 1 3
  have hmright : (k + 1) % 3 = (k % 3 + 1) % 3 := by
    exact Nat.add_mod k 1 3
  have hthree : 3 ∣ k := by
    rw [Nat.dvd_iff_mod_eq_zero]
    rcases (show (k - 1) % 3 = 1 ∨ (k - 1) % 3 = 2 by omega) with h | h
    · have hbad : k % 3 = 2 := by simpa [h] using hmleft
      exact (h3r (by simp [hmright, hbad])).elim
    · simpa [h] using hmleft
  exact (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd hpar hthree

private theorem prime_cast_ne_zero {d m : ℕ} (hd : d.Prime) (hm : m.Prime) (hlt : d < m) :
    (m : ZMod d) ≠ 0 := fun h => no_small_dvd hm hd hlt ((ZMod.natCast_eq_zero_iff _ _).mp h)

private theorem sextuple_nonzeros {k d : ℕ} (hk : 8 < k) (hd : d.Prime) (hd7 : d ≤ 7)
    (h₁ : (k - 1).Prime) (h₂ : (k + 1).Prime)
    (h₃ : (pr k - k).Prime) (h₄ : (pr k + k).Prime)
    (h₅ : (k * pr k - 1).Prime) (h₆ : (k * pr k + 1).Prime) :
    let x := (k : ZMod d)
    let y := (pr k : ZMod d)
    y ≠ 0 ∧ x - 1 ≠ 0 ∧ x + 1 ≠ 0 ∧ y - x ≠ 0 ∧ y + x ≠ 0 ∧
      x * y - 1 ≠ 0 ∧ x * y + 1 ≠ 0 := by
  dsimp only
  have hpk := prime_lower (k := k) (by omega)
  have hpr : (pr k).Prime := Nat.prime_nth_prime (k - 1)
  have hmul : pr k ≤ k * pr k := by
    simpa using Nat.mul_le_mul_right (pr k) (show 1 ≤ k by omega)
  have hp := prime_cast_ne_zero hd hpr (by omega)
  have hleft := prime_cast_ne_zero hd h₁ (by omega)
  have hright := prime_cast_ne_zero hd h₂ (by omega)
  have hminus := prime_cast_ne_zero hd h₃ (by omega)
  have hplus := prime_cast_ne_zero hd h₄ (by omega)
  have hprodleft := prime_cast_ne_zero hd h₅ (by omega)
  have hprodright := prime_cast_ne_zero hd h₆ (by omega)
  simp only [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub (show k ≤ pr k by omega),
    Nat.cast_sub (show 1 ≤ k * pr k by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    at hleft hright hminus hplus hprodleft hprodright
  exact ⟨hp, hleft, hright, hminus, hplus, hprodleft, hprodright⟩

private theorem local_five (x y : ZMod 5) :
    (y ≠ 0 ∧ x - 1 ≠ 0 ∧ x + 1 ≠ 0 ∧ y - x ≠ 0 ∧ y + x ≠ 0 ∧
      x * y - 1 ≠ 0 ∧ x * y + 1 ≠ 0) ↔
    y ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1 ∧ (x = 0 ∨ y = 1 ∨ y = -1) := by
  decide +revert

private theorem local_seven (x y : ZMod 7) :
    (y ≠ 0 ∧ x - 1 ≠ 0 ∧ x + 1 ≠ 0 ∧ y - x ≠ 0 ∧ y + x ≠ 0 ∧
      x * y - 1 ≠ 0 ∧ x * y + 1 ≠ 0) ↔
    y ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1 ∧ (x = 0 ∨ y = 1 ∨ y = -1) := by
  decide +revert

/-- Modulo five and seven, either the index vanishes or the indexed prime is ±1. -/
theorem residue_restrictions {k : ℕ} (hk : 8 < k)
    (h₁ : (k - 1).Prime) (h₂ : (k + 1).Prime)
    (h₃ : (pr k - k).Prime) (h₄ : (pr k + k).Prime)
    (h₅ : (k * pr k - 1).Prime) (h₆ : (k * pr k + 1).Prime) :
    6 ∣ k ∧ ((k : ZMod 5) = 0 ∨ (pr k : ZMod 5) = 1 ∨ (pr k : ZMod 5) = -1) ∧
      ((k : ZMod 7) = 0 ∨ (pr k : ZMod 7) = 1 ∨ (pr k : ZMod 7) = -1) := by
  have h5 := sextuple_nonzeros hk (by decide : Nat.Prime 5) (by decide) h₁ h₂ h₃ h₄ h₅ h₆
  have h7 := sextuple_nonzeros hk (by decide : Nat.Prime 7) (by decide) h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨center_multiple_six hk h₁ h₂, (local_five _ _).mp h5 |>.2.2.2,
    (local_seven _ _).mp h7 |>.2.2.2⟩

/-- The explicit residue sieve and the four linear prime tests have cofinal survivors. -/
def H1 : Prop := ∀ B : ℕ, ∃ k > B, 8 < k ∧ 6 ∣ k ∧
  ((k : ZMod 5) = 0 ∨ (pr k : ZMod 5) = 1 ∨ (pr k : ZMod 5) = -1) ∧
  ((k : ZMod 7) = 0 ∨ (pr k : ZMod 7) = 1 ∨ (pr k : ZMod 7) = -1) ∧
  (k - 1).Prime ∧ (k + 1).Prime ∧ (pr k - k).Prime ∧ (pr k + k).Prime

/-- After cofinally many cutoffs, the first survivor also passes the product twin-prime test. -/
def H2 : Prop := ∀ B : ℕ, ∃ C ≥ B, ∀ k > C, 8 < k → 6 ∣ k →
  ((k : ZMod 5) = 0 ∨ (pr k : ZMod 5) = 1 ∨ (pr k : ZMod 5) = -1) →
  ((k : ZMod 7) = 0 ∨ (pr k : ZMod 7) = 1 ∨ (pr k : ZMod 7) = -1) →
  (k - 1).Prime → (k + 1).Prime → (pr k - k).Prime → (pr k + k).Prime →
  (∀ j > C, 8 < j → 6 ∣ j →
    ((j : ZMod 5) = 0 ∨ (pr j : ZMod 5) = 1 ∨ (pr j : ZMod 5) = -1) →
    ((j : ZMod 7) = 0 ∨ (pr j : ZMod 7) = 1 ∨ (pr j : ZMod 7) = -1) →
    (j - 1).Prime → (j + 1).Prime → (pr j - j).Prime → (pr j + j).Prime → k ≤ j) →
  (k * pr k - 1).Prime ∧ (k * pr k + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a232861.main := by
  classical
  intro h₁ h₂
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨C, hBC, hC⟩ := h₂ B
  let k := Nat.find (h₁ C)
  have hk := Nat.find_spec (h₁ C)
  change C < k ∧ _ at hk
  obtain ⟨hCk, hk8, hk6, hk5, hk7, hL, hR, hM, hP⟩ := hk
  obtain ⟨hPL, hPR⟩ := hC k hCk hk8 hk6 hk5 hk7 hL hR hM hP
    (fun j hj hj8 hj6 hj5 hj7 hjL hjR hjM hjP =>
      Nat.find_min' (h₁ C) ⟨hj, hj8, hj6, hj5, hj7, hjL, hjR, hjM, hjP⟩)
  exact ⟨k, ⟨by omega, hL, hR, hM, hP, hPL, hPR⟩, by omega⟩

/-- The two local-sieved obligations are also necessary for infinitude. -/
theorem target_iff_survivors : (type_of% @OMA.S_oeis_a232861.main) ↔ H1 ∧ H2 := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => main h₁ h₂⟩
  constructor
  · intro B
    obtain ⟨k, ⟨_, hL, hR, hM, hP, hPL, hPR⟩, hk⟩ := h.exists_gt (B + 8)
    obtain ⟨h6, h5, h7⟩ := residue_restrictions (by omega) hL hR hM hP hPL hPR
    exact ⟨k, by omega, by omega, h6, h5, h7, hL, hR, hM, hP⟩
  · intro B
    obtain ⟨k, ⟨_, hL, hR, hM, hP, hPL, hPR⟩, hk⟩ := h.exists_gt (B + 8)
    obtain ⟨h6, h5, h7⟩ := residue_restrictions (by omega) hL hR hM hP hPL hPR
    refine ⟨k - 1, by omega, fun j hj _ _ _ _ _ _ _ _ hmin => ?_⟩
    have hjk := hmin k (by omega) (by omega) h6 h5 h7 hL hR hM hP
    have he : j = k := by omega
    subst j
    exact ⟨hPL, hPR⟩

end OMA.R_oeis_a232861_R1
