import OMAStatements.S_mo_447183

-- Separate the order estimates from the classification of finite simple groups.

namespace OMA.R_mo_447183_R1

/-- The classification and order formulas supply two kinds of order bounds.
For the classical families of growing rank, the even-index factors in the
order formulas supply the divisors `q ^ i - 1` up to a rank parameter `r`.
The remaining Lie families have bounded dimension and supply `q - 1`.
The threshold absorbs the sporadic groups and the small exceptions. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ (G : Type) [Group G] [Fintype G], IsSimpleGroup G →
    N < Fintype.card G →
    (∀ n : ℕ, IsEmpty (G ≃* alternatingGroup (Fin n))) →
    ¬ (Fintype.card G).Prime →
    ∃ ℓ f : ℕ, ℓ.Prime ∧ 0 < f ∧
      let q := ℓ ^ f
      q ∣ Fintype.card G ∧
        (Fintype.card G ≤ q ^ 300 ∧ q - 1 ∣ Fintype.card G ∨
          ∃ r : ℕ, 2 ≤ r ∧ Fintype.card G ≤ q ^ (32 * r ^ 2) ∧
            ∀ i : ℕ, 1 ≤ i → i ≤ r → q ^ i - 1 ∣ Fintype.card G)

/-- A large prime divisor of `q - 1` for the bounded-dimension families,
in the range where the characteristic prime does not already suffice. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ ℓ f : ℕ, ℓ.Prime → 0 < f →
    let q := ℓ ^ f
    B < q ^ 300 → 2 ^ ℓ ≤ q ^ 300 →
    ∃ p : ℕ, p.Prime ∧ p ∣ q - 1 ∧ q ^ 300 < 2 ^ p

/-- A large prime divisor among the factors `q ^ i - 1` for the classical
families, allowing the rank parameter to grow. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ ℓ f r : ℕ, ℓ.Prime → 0 < f → 2 ≤ r →
    let q := ℓ ^ f
    B < q ^ (32 * r ^ 2) → 2 ^ ℓ ≤ q ^ (32 * r ^ 2) →
    ∃ p i : ℕ, p.Prime ∧ 1 ≤ i ∧ i ≤ r ∧ p ∣ q ^ i - 1 ∧
      q ^ (32 * r ^ 2) < 2 ^ p

private theorem logb_lt_of_lt_two_pow {n p : ℕ} (hn : 0 < n) (h : n < 2 ^ p) :
    Real.logb 2 (n : ℝ) < (p : ℝ) := by
  apply (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2)
    (by exact_mod_cast hn : (0 : ℝ) < n)).mpr
  rw [Real.rpow_natCast]
  exact_mod_cast h

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_447183.main := by
  classical
  rintro ⟨N, hclass⟩ ⟨B, hbounded⟩ ⟨C, hgrowing⟩
  refine ⟨max N (max B C), ?_⟩
  intro G _ _ hsimple hlarge
  let n := Fintype.card G
  have hn : 0 < n := Fintype.card_pos
  have hN : N < n := lt_of_le_of_lt (le_max_left _ _) hlarge
  have hBC : max B C < n := lt_of_le_of_lt (le_max_right _ _) hlarge
  by_cases halt : ∃ k : ℕ, Nonempty (G ≃* alternatingGroup (Fin k))
  · exact Or.inl halt
  right
  by_cases hprime : n.Prime
  · exact ⟨n, hprime, dvd_refl n, logb_lt_of_lt_two_pow hn n.lt_two_pow_self⟩
  have hnotalt (k : ℕ) : IsEmpty (G ≃* alternatingGroup (Fin k)) :=
    ⟨fun e => halt ⟨k, ⟨e⟩⟩⟩
  obtain ⟨ℓ, f, hℓ, hf, hq, hprofile⟩ := hclass G hsimple hN hnotalt hprime
  have hchar : ℓ ∣ n := (dvd_pow_self ℓ hf.ne').trans hq
  rcases hprofile with ⟨hle, hdvd⟩ | ⟨r, hr, hle, hdvd⟩
  · by_cases hp : (ℓ ^ f) ^ 300 < 2 ^ ℓ
    · exact ⟨ℓ, hℓ, hchar, logb_lt_of_lt_two_pow hn (hle.trans_lt hp)⟩
    have hB : B < n := lt_of_le_of_lt (le_max_left _ _) hBC
    obtain ⟨p, hp, hfactor, hpow⟩ := hbounded ℓ f hℓ hf (hB.trans_le hle) (le_of_not_gt hp)
    exact ⟨p, hp, hfactor.trans hdvd, logb_lt_of_lt_two_pow hn (hle.trans_lt hpow)⟩
  · by_cases hp : (ℓ ^ f) ^ (32 * r ^ 2) < 2 ^ ℓ
    · exact ⟨ℓ, hℓ, hchar, logb_lt_of_lt_two_pow hn (hle.trans_lt hp)⟩
    have hC : C < n := lt_of_le_of_lt (le_max_right _ _) hBC
    obtain ⟨p, i, hp, hi, hir, hfactor, hpow⟩ :=
      hgrowing ℓ f r hℓ hf hr (hC.trans_le hle) (le_of_not_gt hp)
    exact ⟨p, hp, hfactor.trans (hdvd i hi hir), logb_lt_of_lt_two_pow hn (hle.trans_lt hpow)⟩

end OMA.R_mo_447183_R1
