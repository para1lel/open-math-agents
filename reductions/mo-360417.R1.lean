import OMAStatements.S_mo_360417

/-!
A squarefree modular factorization with one quadratic and only odd-degree
factors otherwise gives a Frobenius permutation with an odd power that is a
transposition. An irreducible polynomial of prime degree with such a Galois
automorphism has the full symmetric group.
-/

namespace OMA.R_mo_360417_R1

open Polynomial Equiv.Perm

/-- The special family admits a modular certificate consisting of distinct
monic irreducibles, one quadratic and all remaining degrees odd. -/
def H1 : Prop :=
  ∀ (p : ℕ), p.Prime → 5 ≤ p → ∀ (f : ℤ[X]),
    OMA.S_mo_360417.Special f → f.natDegree = p →
    ∃ ℓ : ℕ, ℓ.Prime ∧ ∃ factors : List (Polynomial (ZMod ℓ)),
      factors.Nodup ∧ (∀ g ∈ factors, g.Monic ∧ Irreducible g) ∧
      factors.prod = f.map (Int.castRingHom (ZMod ℓ)) ∧
      ∃ degrees : Multiset ℕ, (∀ d ∈ degrees, Odd d) ∧
        (factors.map Polynomial.natDegree : Multiset ℕ) = 2 ::ₘ degrees

/-- The Frobenius factorization theorem for monic integer polynomials with
squarefree reduction. Linear factors correspond to fixed points. -/
def H2 : Prop := by
  classical
  exact ∀ (f : ℤ[X]) (ℓ : ℕ), f.Monic → ℓ.Prime →
    ∀ factors : List (Polynomial (ZMod ℓ)), factors.Nodup →
      (∀ g ∈ factors, g.Monic ∧ Irreducible g) →
      factors.prod = f.map (Int.castRingHom (ZMod ℓ)) →
      let q := f.map (Int.castRingHom ℚ)
      letI : Fact ((q.map (algebraMap ℚ ℂ)).Splits) := Gal.splits_ℚ_ℂ
      ∃ σ : q.Gal, (Gal.galActionHom q ℂ σ).cycleType =
        (factors.map Polynomial.natDegree : Multiset ℕ).filter (fun d => 2 ≤ d)

private theorem exists_pow_isSwap {α : Type} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (degrees : Multiset ℕ) (hσ : σ.cycleType = 2 ::ₘ degrees)
    (hOdd : ∀ d ∈ degrees, Odd d) : ∃ n : ℕ, IsSwap (σ ^ n) := by
  have hmem : 2 ∈ σ.cycleType := by simp [hσ]
  rw [cycleType_def] at hmem
  obtain ⟨τ, hτ, hcard⟩ := Multiset.mem_map.mp hmem
  have hτmem : τ ∈ σ.cycleFactorsFinset := hτ
  have hswap : IsSwap τ := card_support_eq_two.mp hcard
  let ω := σ * τ⁻¹
  have hdisj : Equiv.Perm.Disjoint ω τ := disjoint_mul_inv_of_mem_cycleFactorsFinset hτmem
  have hdecomp : σ = ω * τ := by simp [ω]
  have hωtype : ω.cycleType = degrees := by
    have hc := hdisj.cycleType_mul
    rw [← hdecomp, hσ, isSwap_iff_cycleType.mp hswap, add_comm] at hc
    simpa using hc.symm
  have hpow : ω ^ degrees.prod = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, ← lcm_cycleType, hωtype, Multiset.lcm_dvd]
    exact fun _ hd => Multiset.dvd_prod hd
  have hprod : Odd degrees.prod :=
    Multiset.prod_induction Odd degrees (fun _ _ ha hb => ha.mul hb) (by decide) hOdd
  have hτpow : τ ^ degrees.prod = τ := by
    rw [← pow_mod_orderOf, hswap.orderOf, Nat.odd_iff.mp hprod, pow_one]
  refine ⟨degrees.prod, ?_⟩
  rw [hdecomp, hdisj.commute.mul_pow, hpow, hτpow, one_mul]
  exact hswap

theorem main : H1 → H2 → type_of% @OMA.S_mo_360417.main := by
  classical
  intro h1 h2 p hp hp5 f hf hdegree
  obtain ⟨ℓ, hℓ, factors, hn, hi, hprod, degrees, hodd, hdegrees⟩ :=
    h1 p hp hp5 f hf hdegree
  let q := f.map (Int.castRingHom ℚ)
  let _ : Fact ((q.map (algebraMap ℚ ℂ)).Splits) := Gal.splits_ℚ_ℂ
  let action := Gal.galActionHom q ℂ
  obtain ⟨σ, hσ⟩ := h2 f ℓ hf.1 hℓ factors hn hi hprod
  have hcycles : (action σ).cycleType = 2 ::ₘ (degrees.filter (fun d => 2 ≤ d)) := by
    change (Gal.galActionHom q ℂ σ).cycleType = _
    rw [hσ, hdegrees]
    simp
  obtain ⟨n, hswap⟩ := exists_pow_isSwap (action σ) _ hcycles
    (fun d hd => hodd d (Multiset.mem_filter.mp hd).1)
  have hq : Irreducible q :=
    (hf.1.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hf.2.1
  have hqdeg : q.natDegree = p := (hf.1.natDegree_map (Int.castRingHom ℚ)).trans hdegree
  have hcard : Fintype.card (q.rootSet ℂ) = p := by
    simp_rw [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe]
    rw [Multiset.toFinset_card_of_nodup, ← Splits.natDegree_eq_card_roots, natDegree_map, hqdeg]
    · exact IsAlgClosed.splits _
    · exact nodup_roots ((separable_map (algebraMap ℚ ℂ)).mpr hq.separable)
  have hinj : Function.Injective action := Gal.galActionHom_injective q ℂ
  have hdvd : Fintype.card (q.rootSet ℂ) ∣ Fintype.card action.range := by
    rw [hcard]
    simpa only [Fintype.card_eq_nat_card,
      Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv.symm, hqdeg] using
      Gal.prime_degree_dvd_card hq (by simpa only [hqdeg] using hp)
  have htop : action.range = ⊤ :=
    subgroup_eq_top_of_swap_mem (by simpa only [hcard] using hp)
      (by simpa only [Fintype.card_eq_nat_card] using hdvd)
      (show (action σ) ^ n ∈ action.range from ⟨σ ^ n, map_pow action σ n⟩) hswap
  let e := MulEquiv.ofBijective action ⟨hinj, MonoidHom.range_eq_top.mp htop⟩
  exact ⟨e.trans (Fintype.equivFinOfCardEq hcard).permCongrHom⟩

end OMA.R_mo_360417_R1
