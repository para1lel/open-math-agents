import OMAStatements.S_oeis_a216170
import Mathlib

-- Reduction oeis-a216170.R1
-- Credit: @para1lel
/-!
# Polynomial pseudoprimes and local power residues

Write P = nB with (m+1)B = n^(m−1)+m. Here are unconditional results.

* For m = 2 we prove infinitude, including an exact characterization
  of the Cipolla indices k ≥ 3 and infinitely many composite indices.
  For m = 3 neither n = 2^k − 1 nor n = 2^k + 1 can work.
* For any finite range of m we construct arbitrarily large common prime
  inputs passing the test modulo n, with B free of any given initial
  range of primes. The construction splits X^d − 2 at auxiliary primes.
* For each m, `first_band` constructs arbitrarily large inputs passing
  the test modulo n and at all prime powers of B below a cutoff 2Y.
  At least R distinct primes in [Y,2Y) divide B exactly once, for any
  prescribed R. In fact every possible root prime in that interval occurs.
* Conversely all successful inputs for a finite range of m lie in a
  common periodic set of arbitrarily small density (`sparse_inputs`).
  The proof uses a second moment and root spacing over composite moduli.

For q^e exactly dividing B, put h = gcd(q−1,n(B/q^e)−1) and K = φ(q^e)/h.
We prove that the test at q^e is equivalent to 2 being a K-th power there.
H1 concerns the odd parts of K, weighted by the reciprocal product of the
2-parts. For H2 each summand tests a single exposed prime via the nonzero
additive characters of a cyclic 2-group. Only primes q with
v₂(q−1) > v₂(P−1) can contribute. For q ≡ 1 mod 8 the threshold increases
by one, even when e > 1. Both estimates for m ≥ 3 remain open.

The quadratic input was suggested by @perturbedmuffin in note #639099.
The proof adapts the splitting lemmas from mo-331710 via the LTS Wiki.
The original source locations appear at the corresponding lemmas.
-/
namespace OMA.R_oeis_a216170_R1
open OMA.S_oeis_a216170


section PrimeSupply
open Polynomial

/-- In `ℤ[X]`, a nonconstant monic polynomial has arbitrarily large prime divisors of its values. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0fb2378a7802556daa5e27631ebd99891498866c/proofs/mo-331710.lean#L10 (via LTS Wiki)
private lemma exists_prime_dvd_eval (g : Polynomial ℤ) (_hg_monic : g.Monic) (hdeg : 1 ≤ g.natDegree)
    (B : ℕ) : ∃ (p : ℕ) (m : ℤ), B < p ∧ Nat.Prime p ∧ (p : ℤ) ∣ g.eval m := by
  by_cases hc0 : g.coeff 0 = 0
  · obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 1)
    refine ⟨p, 0, by omega, hp, ?_⟩
    rw [← Polynomial.coeff_zero_eq_eval_zero, hc0]
    exact dvd_zero _
  · set c : ℤ := g.coeff 0
    have hc_ne : c ≠ 0 := hc0
    -- Write g = C c + X * g₁
    have hX : Polynomial.X ∣ g - Polynomial.C c := by
      rw [Polynomial.X_dvd_iff]
      simp [c]
    obtain ⟨g₁, hg₁⟩ := hX
    have hg_eq : ∀ x : ℤ, g.eval x = c + x * g₁.eval x := by
      intro x
      have := congrArg (fun q : Polynomial ℤ => q.eval x) hg₁
      simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X] at this
      linarith
    -- For k = (B.factorial : ℤ) * n, g(k * c) = c * (1 + k * g₁(k * c)).
    -- Since g is monic of degree ≥ 1, |g(x)| → ∞, so for large n we have |1 + k * g₁(k * c)| ≥ 2.
    have hne_const : ∃ n : ℕ, 2 ≤ (1 + ((B.factorial : ℤ) * n) * g₁.eval ((B.factorial : ℤ) * n * c)).natAbs := by
      -- Since g is nonconstant over ℤ, g(x) takes each of {0, c, -c} at most finitely many times.
      let S : Finset ℤ := {0, c, -c}
      let roots : Finset ℤ := (g - Polynomial.C 0).roots.toFinset ∪
        (g - Polynomial.C c).roots.toFinset ∪ (g - Polynomial.C (-c)).roots.toFinset
      let step : ℤ := (B.factorial : ℤ) * c
      have hstep_ne : step ≠ 0 := mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero B) hc_ne
      have hinj : Function.Injective (fun n : ℕ => (n : ℤ) * step) := by
        intro a b hab
        exact Nat.cast_injective (mul_right_cancel₀ hstep_ne hab)
      have hinf : (Set.range (fun n : ℕ => (n : ℤ) * step)).Infinite :=
        Set.infinite_range_of_injective hinj
      obtain ⟨_, ⟨n, rfl⟩, hnotmem⟩ := hinf.exists_notMem_finset roots
      refine ⟨n, ?_⟩
      set k : ℤ := (B.factorial : ℤ) * n
      set q : ℤ := 1 + k * g₁.eval (k * c)
      have hkc : k * c = (n : ℤ) * step := by dsimp [k, step]; ring
      have hg_val : g.eval (k * c) = c * q := by
        rw [hg_eq (k * c)]
        dsimp [q]
        ring
      have hnot0 : q ≠ 0 := by
        intro hq0
        have hroot : g.eval ((n : ℤ) * step) = 0 := by rw [← hkc, hg_val, hq0, mul_zero]
        apply hnotmem
        rw [Finset.mem_union, Finset.mem_union]
        left; left
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (by
          intro h0
          have h1 : (g - Polynomial.C 0).natDegree = g.natDegree := by simp
          rw [h0, Polynomial.natDegree_zero] at h1
          omega)]
        simp [Polynomial.IsRoot, hroot]
      have hnot1 : q ≠ 1 := by
        intro hq1
        have hroot : (g - Polynomial.C c).eval ((n : ℤ) * step) = 0 := by
          simp [← hkc, hg_val, hq1]
        apply hnotmem
        rw [Finset.mem_union, Finset.mem_union]
        left; right
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (by
          intro h0
          have h1 : (g - Polynomial.C c).natDegree = g.natDegree := by
            rw [Polynomial.natDegree_sub_C]
          rw [h0, Polynomial.natDegree_zero] at h1
          omega)]
        exact hroot
      have hnotm1 : q ≠ -1 := by
        intro hqm1
        have hroot : (g - Polynomial.C (-c)).eval ((n : ℤ) * step) = 0 := by
          simp [← hkc, hg_val, hqm1]
        apply hnotmem
        rw [Finset.mem_union]
        right
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (by
          intro h0
          have h1 : (g - Polynomial.C (-c)).natDegree = g.natDegree := by
            rw [Polynomial.natDegree_sub_C]
          rw [h0, Polynomial.natDegree_zero] at h1
          omega)]
        exact hroot
      omega
    obtain ⟨n, hn⟩ := hne_const
    set k : ℤ := (B.factorial : ℤ) * n
    set q : ℤ := 1 + k * g₁.eval (k * c)
    set p : ℕ := q.natAbs.minFac
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have hp_dvd_q : (p : ℤ) ∣ q := by
      have h1 : p ∣ q.natAbs := Nat.minFac_dvd q.natAbs
      exact Int.natCast_dvd.mpr h1
    have hpB : B < p := by
      by_contra hle
      push Not at hle
      have hp_dvd_fact : (p : ℤ) ∣ (B.factorial : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp.pos hle)
      have hp_dvd_k : (p : ℤ) ∣ k := dvd_mul_of_dvd_left hp_dvd_fact _
      have hp_dvd_prod : (p : ℤ) ∣ k * g₁.eval (k * c) := dvd_mul_of_dvd_left hp_dvd_k _
      have hp_dvd_1 : (p : ℤ) ∣ 1 := by
        have : (1 : ℤ) = q - k * g₁.eval (k * c) := by dsimp [q]; ring
        rw [this]
        exact dvd_sub hp_dvd_q hp_dvd_prod
      have hp1 : p ∣ 1 := Int.natCast_dvd_natCast.mp hp_dvd_1
      exact hp.not_dvd_one hp1
    refine ⟨p, k * c, hpB, hp, ?_⟩
    have hg_val : g.eval (k * c) = c * q := by
      rw [hg_eq (k * c)]
      dsimp [q]
      ring
    rw [hg_val]
    exact dvd_mul_of_dvd_right hp_dvd_q c

/-- Clearing denominators of a polynomial over `ℚ` yields an integer polynomial. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0fb2378a7802556daa5e27631ebd99891498866c/proofs/mo-331710.lean#L124 (via LTS Wiki)
private lemma exists_int_poly_mul (q : Polynomial ℚ) :
    ∃ (M : ℕ) (q' : Polynomial ℤ), 0 < M ∧
      q'.map (algebraMap ℤ ℚ) = Polynomial.C (M : ℚ) * q := by
  let denoms : Finset ℕ := q.support.image (fun i => (q.coeff i).den)
  let M : ℕ := ∏ d ∈ denoms, d
  have hM_pos : 0 < M := by
    refine Finset.prod_pos fun d hd => ?_
    rcases Finset.mem_image.mp hd with ⟨i, _, rfl⟩
    exact (q.coeff i).pos
  have hdiv : ∀ i : ℕ, ∃ z : ℤ, (z : ℚ) = (M : ℚ) * q.coeff i := by
    intro i
    by_cases hi : i ∈ q.support
    · have hden : (q.coeff i).den ∣ M :=
        Finset.dvd_prod_of_mem _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
      obtain ⟨k, hk⟩ := hden
      refine ⟨(q.coeff i).num * (k : ℤ), ?_⟩
      have hmul : (M : ℚ) * q.coeff i = ((q.coeff i).num : ℚ) * (k : ℚ) := by
        have hq : ((q.coeff i).den : ℚ) * q.coeff i = ((q.coeff i).num : ℚ) := by
          have := Rat.num_div_den (q.coeff i)
          have hden_ne : ((q.coeff i).den : ℚ) ≠ 0 := by exact_mod_cast (q.coeff i).pos.ne'
          calc ((q.coeff i).den : ℚ) * q.coeff i
              = ((q.coeff i).den : ℚ) * (((q.coeff i).num : ℚ) / ((q.coeff i).den : ℚ)) := by rw [this]
            _ = ((q.coeff i).num : ℚ) := mul_div_cancel₀ _ hden_ne
        rw [hk]
        push_cast
        calc ((q.coeff i).den : ℚ) * (k : ℚ) * q.coeff i
            = (k : ℚ) * (((q.coeff i).den : ℚ) * q.coeff i) := by ring
          _ = ((q.coeff i).num : ℚ) * (k : ℚ) := by rw [hq]; ring
      rw [hmul]
      push_cast
      rfl
    · rw [Polynomial.notMem_support_iff.mp hi, mul_zero]
      exact ⟨0, by simp⟩
  choose z hz using hdiv
  let q' : Polynomial ℤ := ∑ i ∈ q.support, Polynomial.monomial i (z i)
  refine ⟨M, q', hM_pos, ?_⟩
  ext i
  simp only [q', Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hi : i ∈ q.support
  · simp [hi, hz i]
  · simp [hi, Polynomial.notMem_support_iff.mp hi]

/-- Every element of a number field has a nonzero natural multiple that is integral over `ℤ`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0fb2378a7802556daa5e27631ebd99891498866c/proofs/mo-331710.lean#L169 (via LTS Wiki)
private lemma exists_pos_nat_mul_integral {K : Type} [Field K] [NumberField K] (x : K) :
    ∃ (c : ℕ), 0 < c ∧ IsIntegral ℤ ((c : K) * x) := by
  have hint : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  obtain ⟨M, q', hM_pos, hq'⟩ := exists_int_poly_mul (minpoly ℚ x)
  have hM_ne : (M : ℚ) ≠ 0 := by exact_mod_cast hM_pos.ne'
  set d : ℕ := (minpoly ℚ x).natDegree
  have hq'_deg : q'.natDegree = d := by
    have h1 : (q'.map (algebraMap ℤ ℚ)).natDegree = q'.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ) _
    rw [← h1, hq', Polynomial.natDegree_C_mul hM_ne]
  have hq'_lc : q'.coeff d = (M : ℤ) := by
    have h1 : ((q'.coeff d : ℤ) : ℚ) = (M : ℚ) := by
      have h2 := congrArg (fun p => p.coeff d) hq'
      simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul, eq_intCast] at h2
      have hmon : (minpoly ℚ x).coeff d = 1 := (minpoly.monic hint).coeff_natDegree
      rw [hmon, mul_one] at h2
      exact h2
    exact_mod_cast h1
  -- The polynomial P(Y) = ∑ j ≤ d, q'.coeff j * M^(d - 1 - j) * Y^j (for j < d) + Y^d is monic
  -- and vanishes at M * x!
  let P : Polynomial ℤ :=
    Polynomial.X ^ d + ∑ j ∈ Finset.range d, Polynomial.C (q'.coeff j * (M : ℤ) ^ (d - 1 - j)) * Polynomial.X ^ j
  have hP_monic : P.Monic := by
    have hlt : (∑ j ∈ Finset.range d, Polynomial.C (q'.coeff j * (M : ℤ) ^ (d - 1 - j)) * Polynomial.X ^ j).degree <
        (Polynomial.X ^ d : Polynomial ℤ).degree := by
      rw [Polynomial.degree_X_pow, Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (by have := Finset.mem_range.mp hj; omega)]
    exact (Polynomial.monic_X_pow d).add_of_left hlt
  have hP_eval : Polynomial.aeval ((M : K) * x) P = 0 := by
    have hroot : Polynomial.aeval x (minpoly ℚ x) = 0 := minpoly.aeval ℚ x
    have hq'_root : Polynomial.aeval x q' = 0 := by
      have hmap : Polynomial.aeval x (q'.map (algebraMap ℤ ℚ)) = Polynomial.aeval x q' := by
        rw [Polynomial.aeval_map_algebraMap]
      rw [← hmap, hq', map_mul, hroot, mul_zero]
    -- Show M^(d - 1) * aeval x q' = aeval (M * x) P
    have hd_pos : 0 < d := minpoly.natDegree_pos hint
    have hsum_q' : Polynomial.aeval x q' = ∑ j ∈ Finset.range (d + 1), (q'.coeff j : K) * x ^ j := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (f := algebraMap ℤ K) (n := d + 1)
        (by rw [hq'_deg]; omega)]
      simp
    have hmul_eq : (M : K) ^ (d - 1) * Polynomial.aeval x q' = Polynomial.aeval ((M : K) * x) P := by
      rw [hsum_q', Finset.sum_range_succ, mul_add, Finset.mul_sum]
      simp only [P, map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul,
        eq_intCast, map_intCast, map_natCast]
      rw [add_comm]
      congr 1
      · rw [hq'_lc, mul_pow]
        have hpow : (M : K) ^ (d - 1) * (M : K) = (M : K) ^ d := by
          rw [← pow_succ, Nat.sub_add_cancel hd_pos]
        push_cast
        calc (M : K) ^ (d - 1) * ((M : K) * x ^ d)
            = ((M : K) ^ (d - 1) * (M : K)) * x ^ d := by ring
          _ = (M : K) ^ d * x ^ d := by rw [hpow]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjd : j < d := Finset.mem_range.mp hj
        rw [mul_pow]
        have hexp : d - 1 - j + j = d - 1 := by omega
        calc (M : K) ^ (d - 1) * ((q'.coeff j : K) * x ^ j)
            = (q'.coeff j : K) * (M : K) ^ (d - 1 - j + j) * x ^ j := by rw [hexp]; ring
          _ = (q'.coeff j : K) * (M : K) ^ (d - 1 - j) * ((M : K) ^ j * x ^ j) := by rw [pow_add]; ring
    rw [← hmul_eq, hq'_root, mul_zero]
  exact ⟨M, hM_pos, ⟨P, hP_monic, hP_eval⟩⟩

/-- Given a monic `f ∈ ℤ[X]` irreducible over `ℚ` and a bound `B`, there is a prime `p > B`
modulo which `f` has `f.natDegree` distinct roots in `ZMod p`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0fb2378a7802556daa5e27631ebd99891498866c/proofs/mo-331710.lean#L238 (via LTS Wiki)
private lemma exists_prime_splitting_poly (f : Polynomial ℤ) (hf_monic : f.Monic)
    (hf_irr : Irreducible (f.map (algebraMap ℤ ℚ))) (B : ℕ) :
    ∃ (p : ℕ), B < p ∧ Nat.Prime p ∧
      ∃ a : Fin f.natDegree → ZMod p, Function.Injective a ∧
        ∀ i, (f.map (Int.castRingHom (ZMod p))).eval (a i) = 0 := by
  classical
  set d : ℕ := f.natDegree
  let fQ : Polynomial ℚ := f.map (algebraMap ℤ ℚ)
  have hfQ_deg : fQ.natDegree = d :=
    Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ) f
  -- Splitting field L of fQ over ℚ
  let L := fQ.SplittingField
  have : NumberField L :=
    { to_charZero := inferInstance
      to_finiteDimensional := inferInstance }
  obtain ⟨β₀, hβ₀⟩ := Field.exists_primitive_element ℚ L
  obtain ⟨mβ, hmβ_pos, hβ_int⟩ := exists_pos_nat_mul_integral β₀
  let β : L := (mβ : L) * β₀
  have hβ_adjoin : IntermediateField.adjoin ℚ ({β} : Set L) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ IntermediateField.adjoin ℚ ({β₀} : Set L) := hβ₀.symm ▸ trivial
    have hβ₀_mem : β₀ ∈ IntermediateField.adjoin ℚ ({β} : Set L) := by
      have hβ_mem : β ∈ IntermediateField.adjoin ℚ ({β} : Set L) :=
        IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton β)
      have hm_mem : algebraMap ℚ L (mβ : ℚ)⁻¹ ∈ IntermediateField.adjoin ℚ ({β} : Set L) :=
        IntermediateField.algebraMap_mem _ (mβ : ℚ)⁻¹
      have heq : β₀ = algebraMap ℚ L (mβ : ℚ)⁻¹ * β := by
        dsimp [β]
        have hm_ne : (mβ : L) ≠ 0 := by exact_mod_cast hmβ_pos.ne'
        rw [← mul_assoc]
        have : algebraMap ℚ L (mβ : ℚ)⁻¹ * (mβ : L) = 1 := by
          rw [map_inv₀, map_natCast, inv_mul_cancel₀ hm_ne]
        rw [this, one_mul]
      rw [heq]
      exact mul_mem hm_mem hβ_mem
    exact (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hβ₀_mem)) hy
  let g : Polynomial ℤ := minpoly ℤ β
  have hg_monic : g.Monic := minpoly.monic hβ_int
  have hg_map : g.map (algebraMap ℤ ℚ) = minpoly ℚ β :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ_int).symm
  have hg_deg : 1 ≤ g.natDegree := by
    have h1 : g.natDegree = (minpoly ℚ β).natDegree := by
      rw [← hg_map, Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)]
    rw [h1]
    exact minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral β)
  -- The d distinct roots of fQ in L
  have hsplits : (fQ.map (algebraMap ℚ L)).Splits := Polynomial.SplittingField.splits fQ
  have hsep : fQ.Separable := hf_irr.separable
  have hnodup : (fQ.map (algebraMap ℚ L)).roots.Nodup := Polynomial.nodup_roots hsep.map
  have hcard_roots : (fQ.map (algebraMap ℚ L)).roots.card = d := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplits,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ L).injective, hfQ_deg]
  let rootsFinset : Finset L := (fQ.map (algebraMap ℚ L)).roots.toFinset
  have hroots_card : rootsFinset.card = d := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard_roots]
  let rootEquiv : Fin d ≃ rootsFinset := (Fintype.equivFinOfCardEq (by simp [hroots_card])).symm
  let r : Fin d → L := fun i => (rootEquiv i).1
  have hr_inj : Function.Injective r := fun i j hij => rootEquiv.injective (Subtype.ext hij)
  have hr_root : ∀ i : Fin d, Polynomial.aeval (r i) f = 0 := by
    intro i
    have hmem : r i ∈ (fQ.map (algebraMap ℚ L)).roots :=
      Multiset.mem_toFinset.mp (rootEquiv i).2
    have hev : (fQ.map (algebraMap ℚ L)).eval (r i) = 0 :=
      (Polynomial.mem_roots (Polynomial.map_ne_zero hf_irr.ne_zero)).mp hmem
    have h1 : Polynomial.aeval (r i) (f.map (algebraMap ℤ ℚ)) = Polynomial.aeval (r i) f :=
      Polynomial.aeval_map_algebraMap ℚ (r i) f
    rw [← h1, Polynomial.aeval_def, ← Polynomial.eval_map]
    exact hev
  -- Write each r i = Hi(β) / Mi, then clear to a single M1
  have hr_poly : ∀ i : Fin d, ∃ (Mi : ℕ) (Hi : Polynomial ℤ), 0 < Mi ∧
      (Mi : L) * r i = Polynomial.aeval β Hi := by
    intro i
    have hy : r i ∈ (IntermediateField.adjoin ℚ ({β} : Set L)).toSubalgebra := hβ_adjoin.symm ▸ trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic β),
      Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨q, hq⟩ := hy
    change Polynomial.aeval β q = r i at hq
    obtain ⟨Mi, Hi, hMi, hHi⟩ := exists_int_poly_mul q
    refine ⟨Mi, Hi, hMi, ?_⟩
    have h1 : Polynomial.aeval β (Hi.map (algebraMap ℤ ℚ)) = Polynomial.aeval β Hi :=
      Polynomial.aeval_map_algebraMap ℚ β Hi
    rw [← h1, hHi, map_mul, Polynomial.aeval_C, hq]
    simp
  choose Mi Hi hMi hHi using hr_poly
  let M1 : ℕ := ∏ i : Fin d, Mi i
  have hM1_pos : 0 < M1 := Finset.prod_pos fun i _ => hMi i
  let H : Fin d → Polynomial ℤ := fun i =>
    let qi : ℕ := M1 / Mi i
    Polynomial.C (qi : ℤ) * Hi i
  have hH_eq : ∀ i : Fin d, (M1 : L) * r i = Polynomial.aeval β (H i) := by
    intro i
    have hdvd : Mi i ∣ M1 := Finset.dvd_prod_of_mem Mi (Finset.mem_univ i)
    dsimp [H]
    rw [map_mul, Polynomial.aeval_C, ← hHi i, ← mul_assoc]
    congr 1
    have hq_eq : ((M1 : ℤ) / (Mi i : ℤ)) * (Mi i : ℤ) = (M1 : ℤ) :=
      Int.ediv_mul_cancel (Int.natCast_dvd_natCast.mpr hdvd)
    have hq_L := congrArg (Int.cast : ℤ → L) hq_eq
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at hq_L
    rw [eq_intCast]
    exact hq_L.symm
  -- For each i, P i is divisible by g in ℤ[X]
  let P : Fin d → Polynomial ℤ := fun i =>
    ∑ j ∈ Finset.range (d + 1), Polynomial.C (f.coeff j * (M1 : ℤ) ^ (d - j)) * (H i) ^ j
  have hP_dvd : ∀ i : Fin d, g ∣ P i := by
    intro i
    have hP_zero : Polynomial.aeval β (P i) = 0 := by
      have h1 : Polynomial.aeval β (P i) = (M1 : L) ^ d * Polynomial.aeval (r i) f := by
        conv_rhs =>
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (f := algebraMap ℤ L) (n := d + 1)
            (by omega)]
        rw [Finset.mul_sum]
        simp only [P, map_sum, map_mul, map_pow, eq_intCast, map_intCast,
          map_natCast]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [← hH_eq i, mul_pow]
        have hexp : d - j + j = d := by omega
        calc (f.coeff j : L) * (M1 : L) ^ (d - j) * ((M1 : L) ^ j * r i ^ j)
            = (M1 : L) ^ (d - j + j) * ((f.coeff j : L) * r i ^ j) := by rw [pow_add]; ring
          _ = (M1 : L) ^ d * ((f.coeff j : L) * r i ^ j) := by rw [hexp]
      rw [h1, hr_root i, mul_zero]
    -- Use g.map ℚ = minpoly ℚ β and Gauss/monicity to get g ∣ P i in ℤ[X]
    have hdvdQ : (minpoly ℚ β) ∣ (P i).map (algebraMap ℤ ℚ) := by
      refine minpoly.dvd ℚ β ?_
      rw [Polynomial.aeval_map_algebraMap]
      exact hP_zero
    rw [← hg_map] at hdvdQ
    have hrem : ((P i) %ₘ g).map (algebraMap ℤ ℚ) = 0 := by
      rw [Polynomial.map_modByMonic _ hg_monic]
      exact Polynomial.modByMonic_eq_zero_iff_dvd (hg_monic.map _) |>.mpr hdvdQ
    have hrem0 : (P i) %ₘ g = 0 :=
      Polynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ) (by simpa using hrem)
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hg_monic).mp hrem0
  -- For each i ≠ j, U * g + V * (H i - H j) = C Mij in ℤ[X]
  have hcop_pair : ∀ i j : Fin d, i ≠ j → ∃ (Mij : ℕ) (U V : Polynomial ℤ), 0 < Mij ∧
      U * g + V * (H i - H j) = Polynomial.C (Mij : ℤ) := by
    intro i j hij
    have hne : Polynomial.aeval β (H i - H j) ≠ 0 := by
      rw [map_sub, ← hH_eq i, ← hH_eq j, ← mul_sub]
      exact mul_ne_zero (by exact_mod_cast hM1_pos.ne') (sub_ne_zero.mpr (fun h => hij (hr_inj h)))
    have hndvd : ¬ (minpoly ℚ β) ∣ ((H i - H j).map (algebraMap ℤ ℚ)) := by
      intro hdvd
      apply hne
      obtain ⟨q, hq⟩ := hdvd
      have h1 : Polynomial.aeval β ((H i - H j).map (algebraMap ℤ ℚ)) = Polynomial.aeval β (H i - H j) :=
        Polynomial.aeval_map_algebraMap ℚ β (H i - H j)
      rw [← h1, hq, map_mul, minpoly.aeval, zero_mul]
    have hcop : IsCoprime (minpoly ℚ β) ((H i - H j).map (algebraMap ℤ ℚ)) :=
      (minpoly.irreducible (Algebra.IsIntegral.isIntegral β)).coprime_iff_not_dvd.mpr hndvd
    obtain ⟨U₀, V₀, hUV⟩ := hcop
    obtain ⟨Mu, U₁, hMu, hU₁⟩ := exists_int_poly_mul U₀
    obtain ⟨Mv, V₁, hMv, hV₁⟩ := exists_int_poly_mul V₀
    refine ⟨Mu * Mv, Polynomial.C (Mv : ℤ) * U₁, Polynomial.C (Mu : ℤ) * V₁,
      Nat.mul_pos hMu hMv, ?_⟩
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ)
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hg_map, hU₁, hV₁]
    have h1 : Polynomial.C ((algebraMap ℤ ℚ) (Mv : ℤ)) * (Polynomial.C (Mu : ℚ) * U₀) * minpoly ℚ β +
        Polynomial.C ((algebraMap ℤ ℚ) (Mu : ℤ)) * (Polynomial.C (Mv : ℚ) * V₀) * Polynomial.map (algebraMap ℤ ℚ) (H i - H j) =
        Polynomial.C ((algebraMap ℤ ℚ) ((Mu * Mv : ℕ) : ℤ)) * (U₀ * minpoly ℚ β + V₀ * Polynomial.map (algebraMap ℤ ℚ) (H i - H j)) := by
      simp only [eq_intCast, Int.cast_natCast, Nat.cast_mul, map_mul]
      ring
    rw [h1, hUV, mul_one]
  have hMpair : ∃ M_pair : ℕ, ∀ i j : Fin d, i ≠ j → ∃ (Mij : ℕ) (U V : Polynomial ℤ),
      0 < Mij ∧ Mij ≤ M_pair ∧ U * g + V * (H i - H j) = Polynomial.C (Mij : ℤ) := by
    let pairs : Finset (Fin d × Fin d) := Finset.univ.filter fun p => p.1 ≠ p.2
    have hex : ∀ p : pairs, ∃ (Mij : ℕ) (U V : Polynomial ℤ), 0 < Mij ∧
        U * g + V * (H p.1.1 - H p.1.2) = Polynomial.C (Mij : ℤ) := fun p =>
      hcop_pair p.1.1 p.1.2 (Finset.mem_filter.mp p.2).2
    choose Mij U V hMij hUV using hex
    refine ⟨Finset.univ.sup Mij, fun i j hij => ?_⟩
    let p : pairs := ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
    exact ⟨Mij p, U p, V p, hMij p, Finset.le_sup (Finset.mem_univ p), hUV p⟩
  obtain ⟨M_pair, hM_pair⟩ := hMpair
  let B' : ℕ := max B (max M1 M_pair)
  obtain ⟨p, m, hpB', hp, hpgm⟩ := exists_prime_dvd_eval g hg_monic hg_deg B'
  have : Fact p.Prime := ⟨hp⟩
  have hpB : B < p := lt_of_le_of_lt (le_max_left _ _) hpB'
  have hp_M1 : M1 < p := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hpB'
  have hp_Mpair : M_pair < p := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hpB'
  have hM1_ne_p : (M1 : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hM1_pos hp_M1
  let a : Fin d → ZMod p := fun i => (M1 : ZMod p)⁻¹ * (((H i).eval m : ℤ) : ZMod p)
  have ha_inj : Function.Injective a := by
    intro i j hij
    by_contra hne
    obtain ⟨Mij, U, V, hMij_pos, hMij_le, hUV⟩ := hM_pair i j hne
    have hMij_ne : (Mij : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hMij_pos (lt_of_le_of_lt hMij_le hp_Mpair)
    have hev := congrArg (fun q : Polynomial ℤ => ((q.eval m : ℤ) : ZMod p)) hUV
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
      Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast] at hev
    have hgm0 : ((g.eval m : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpgm
    have hHij : (((H i).eval m : ℤ) : ZMod p) = (((H j).eval m : ℤ) : ZMod p) :=
      mul_left_cancel₀ (inv_ne_zero hM1_ne_p) hij
    rw [hgm0, mul_zero, zero_add, hHij, sub_self, mul_zero] at hev
    exact hMij_ne hev.symm
  let fp : Polynomial (ZMod p) := f.map (Int.castRingHom (ZMod p))
  have hfp_deg : fp.natDegree = d := hf_monic.natDegree_map (Int.castRingHom (ZMod p))
  have ha_root : ∀ i : Fin d, fp.eval (a i) = 0 := by
    intro i
    obtain ⟨Q, hQ⟩ := hP_dvd i
    have hPm0 : (((P i).eval m : ℤ) : ZMod p) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hQ, Polynomial.eval_mul]
      exact dvd_mul_of_dvd_left hpgm _
    have hPm_eq : (((P i).eval m : ℤ) : ZMod p) = (M1 : ZMod p) ^ d * fp.eval (a i) := by
      conv_rhs => rw [Polynomial.eval_eq_sum_range' (n := d + 1) (by omega)]
      rw [Finset.mul_sum]
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_pow, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
        fp, Polynomial.coeff_map, eq_intCast]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      dsimp [a]
      rw [mul_pow]
      have hpow : (M1 : ZMod p) ^ d * (M1 : ZMod p)⁻¹ ^ j = (M1 : ZMod p) ^ (d - j) := by
        have : (M1 : ZMod p) ^ d = (M1 : ZMod p) ^ (d - j) * (M1 : ZMod p) ^ j := by
          rw [← pow_add, Nat.sub_add_cancel hjd]
        rw [this, mul_assoc, ← mul_pow, mul_inv_cancel₀ hM1_ne_p, one_pow, mul_one]
      have hterm : (f.coeff j : ZMod p) * (M1 : ZMod p) ^ (d - j) * (((H i).eval m : ℤ) : ZMod p) ^ j =
          (M1 : ZMod p) ^ d * ((f.coeff j : ZMod p) * ((M1 : ZMod p)⁻¹ ^ j *
            (((H i).eval m : ℤ) : ZMod p) ^ j)) := by
        rw [← hpow]; ring
      simpa [Polynomial.eval_intCast, Polynomial.eval_natCast] using hterm
    rw [hPm_eq] at hPm0
    exact (mul_eq_zero.mp hPm0).resolve_left (pow_ne_zero d hM1_ne_p)
  exact ⟨p, hpB, hp, a, ha_inj, ha_root⟩

private lemma split_two {d : ℕ} (hd : 0 < d) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ 2 < p ∧ p.Prime ∧ ∃ a : Fin d → ZMod p,
      Function.Injective a ∧ ∀ i, a i ^ d = 2 := by
  let f : ℤ[X] := X^d - C 2
  have mon : f.Monic := monic_X_pow_sub_C _ hd.ne'
  have deg : f.degree = d := by rw [degree_eq_natDegree mon.ne_zero, show f.natDegree=d from natDegree_X_pow_sub_C]
  have irr : Irreducible f := by
    have prime : (Ideal.span {(2:ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by decide : (2:ℤ) ≠ 0)).mpr (by norm_num)
    apply irreducible_of_eisenstein_criterion prime _ _ _ _ mon.isPrimitive
    · rw [mon.leadingCoeff,Ideal.mem_span_singleton];decide
    · intro i hi
      rw [deg,Nat.cast_lt] at hi
      rw [Ideal.mem_span_singleton]
      simp only [f,coeff_sub,coeff_X_pow,if_neg hi.ne,coeff_C,zero_sub,dvd_neg]
      split <;> norm_num
    · rw [deg];exact_mod_cast hd
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    simp only [f,coeff_sub,coeff_X_pow,if_neg hd.ne,coeff_C]
    decide
  obtain ⟨p,hi,hp,a,inj,roots⟩ := exists_prime_splitting_poly f mon
    (mon.irreducible_iff_irreducible_map_fraction_map.mp irr) (B+2)
  have df : f.natDegree = d := natDegree_X_pow_sub_C
  refine ⟨p,by omega,by omega,hp,fun i => a (Fin.cast df.symm i),
    inj.comp (Fin.castOrderIso df.symm).injective,fun i => ?_⟩
  simpa [f,sub_eq_zero] using roots (Fin.cast df.symm i)

-- If all d roots exist, the remainder of p−1 modulo d must be zero:
-- otherwise all d roots solve a nonconstant binomial of smaller degree.
private theorem large_index {d : ℕ} (hd : 0 < d) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ 2 < p ∧ d * orderOf (2 : ZMod p) ∣ p-1 := by
  classical
  obtain ⟨p,b,u,hp,a,inj,ha⟩ := split_two hd B
  let _ : Fact p.Prime := ⟨hp⟩
  have nt : (2:ZMod p) ≠ 0 := by
    have v : ¬ p ∣ 2 := fun h => u.not_ge (Nat.le_of_dvd (by decide) h)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp v
  let k := (p-1)/d
  let t := (p-1)%d
  have div : t+d*k=p-1 := Nat.mod_add_div _ _
  have pow (i : Fin d) : a i ^ t * 2^k = 1 := by
    have nz : a i ≠ 0 := fun z => nt (by rw [← ha i,z,zero_pow hd.ne'])
    rw [← ha i,← pow_mul,← pow_add,div,ZMod.pow_card_sub_one_eq_one nz]
  have z : t = 0 := by
    by_contra! bad
    have tp : 0 < t := Nat.pos_of_ne_zero bad
    let g : (ZMod p)[X] := X^t - C ((2:ZMod p)^k)⁻¹
    have mem (i : Fin d) : a i ∈ g.roots.toFinset := by
      rw [Multiset.mem_toFinset,mem_roots (X_pow_sub_C_ne_zero tp _)]
      simp only [IsRoot.def,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero]
      exact eq_inv_of_mul_eq_one_left (pow i)
    have count := Finset.card_le_card_of_injOn (s:=Finset.univ) (t:=g.roots.toFinset) a
      (fun i _ => mem i) inj.injOn
    rw [Finset.card_univ,Fintype.card_fin] at count
    exact (Nat.mod_lt (p-1) hd).not_ge
      ((count.trans g.roots.toFinset_card_le).trans (card_roots_X_pow_sub_C tp _))
  have eq := pow ⟨0,hd⟩
  rw [z,pow_zero,one_mul] at eq
  rw [z,zero_add] at div
  exact ⟨p,b,hp,u,div ▸ Nat.mul_dvd_mul_left d (orderOf_dvd_of_pow_eq_one eq)⟩

end PrimeSupply

-- The denominator is removed from p^(m-1)+m. A factor of p−1
-- survives the division both here and in the exponent pB−1.
private def cofactor (m p : ℕ) := (p^(m-1)+m)/(m+1)

private lemma from_split {p m L : ℕ} (hp : 1 < p) (b : p.Coprime m) (hm : 1 < m)
    (d : (m+1)*L ∣ p-1) :
    1 < cofactor m p ∧ (m+1)*cofactor m p = p^(m-1)+m ∧
    p.Coprime (cofactor m p) ∧ L ∣ cofactor m p - 1 ∧ L ∣ p*cofactor m p - 1 := by
  have pow := Nat.one_lt_pow (show m-1 ≠ 0 by omega) hp
  have h := Nat.sub_dvd_pow_sub_pow p 1 (m-1)
  rw [one_pow] at h
  obtain ⟨t,et⟩ := d.trans h
  have eq : p^(m-1)+m=(m+1)*(1+L*t) := by rw [mul_add,mul_one,← mul_assoc];omega
  have c : cofactor m p = 1+L*t := by
    rw [cofactor,eq,Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
  have prod : (m+1)*cofactor m p = p^(m-1)+m := by rw [c,eq]
  have up : 1 < cofactor m p := by
    apply (Nat.mul_lt_mul_left (Nat.succ_pos m)).mp
    rw [prod,mul_one];omega
  have one : 1 ≡ cofactor m p [MOD L] := by
    apply (Nat.modEq_iff_dvd' up.le).mpr
    rw [c,Nat.add_sub_cancel_left]; exact Nat.dvd_mul_right _ _
  refine ⟨up,prod,Nat.coprime_of_dvd ?_,(Nat.modEq_iff_dvd' up.le).mp one,?_⟩
  · intro q pr qp div
    have w := dvd_mul_of_dvd_right div (m+1)
    rw [prod] at w
    have u := (Nat.dvd_add_right (dvd_pow qp (show m-1 ≠ 0 by omega))).mp w
    exact Nat.not_coprime_of_dvd_of_dvd pr.one_lt qp u b
  have ep : 1 ≡ p [MOD L] := (Nat.modEq_iff_dvd' hp.le).mpr
    ((Nat.dvd_mul_left _ _).trans d)
  apply (Nat.modEq_iff_dvd' (show 1 ≤ p*cofactor m p from Nat.mul_pos (by omega) (by omega))).mp
  simpa only [one_mul] using ep.mul one

private lemma local_power {p z : ℕ} (dv : orderOf (2 : ZMod p) ∣ z) :
    2^z ≡ 1 [MOD p] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  obtain ⟨k,rfl⟩ := dv
  rw [pow_mul,pow_orderOf_eq_one,one_pow]

private def Chosen (m W p : ℕ) : Prop := p.Prime ∧ m < p ∧ W < p ∧
    (m+1) * (W.factorial * orderOf (2 : ZMod p)) ∣ p-1

private theorem simultaneous (M W A : ℕ) :
    ∃ p : ℕ, A < p ∧ p.Prime ∧ ∀ m : ℕ, 1 < m → m ≤ M → Chosen m W p := by
  obtain ⟨p,b,hp,_,d⟩ := large_index
    (Nat.mul_pos (Nat.factorial_pos (M+1)) (Nat.factorial_pos W)) (A+M+W)
  refine ⟨p,by omega,hp,fun m _ hm => ⟨hp,by omega,by omega,?_⟩⟩
  rw [← mul_assoc]
  have div : m+1 ∣ (M+1).factorial := Nat.dvd_factorial (by omega) (by omega)
  exact (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right div W.factorial) _).trans d

private lemma partial_test {m p W : ℕ} (hm : 1 < m) (h : Chosen m W p) :
    1 < cofactor m p ∧ p.Coprime (cofactor m p) ∧
    (m+1)*(p*cofactor m p) = p^m + m*p ∧
    2^(p*cofactor m p-1) ≡ 1 [MOD p] ∧
    (∀ q : ℕ, q.Prime → q ∣ cofactor m p → W < q) ∧
    W.factorial ∣ p*cofactor m p - 1 := by
  obtain ⟨hp,b,_,d⟩ := h
  obtain ⟨u,prod,cop,a,e⟩ := from_split hp.one_lt (Nat.coprime_of_lt_prime (by omega) b hp) hm d
  refine ⟨u,cop,?_,local_power ((Nat.dvd_mul_left _ _).trans e),?_,
    (Nat.dvd_mul_right _ _).trans e⟩
  · rw [mul_left_comm,prod,mul_add,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ m),mul_comm p m]
  intro q qp dv
  by_contra! le
  have t := (Nat.dvd_factorial qp.pos le).trans ((Nat.dvd_mul_right _ _).trans a)
  have mod := (Nat.modEq_iff_dvd' u.le).mpr t
  exact qp.not_dvd_one ((mod.dvd_iff dvd_rfl).mpr dv)

-- The quadratic specialization n = 2^k - 1 is due to @perturbedmuffin
-- (note #639099), using Cipolla's construction (OEIS A210454).
private def cp_value (k : ℕ) : ℕ := (4 ^ k - 1) / 3

private lemma cp_identity (k : ℕ) : 3 * cp_value k + 1 = 4 ^ k := by
  have h : (4 : ℕ) ^ k ≡ 1 [MOD 3] := by
    simpa using (show (4 : ℕ) ≡ 1 [MOD 3] by decide).pow k
  have h1 := Nat.one_le_pow k 4 (by decide)
  have hd := (Nat.modEq_iff_dvd' h1).mp h.symm
  unfold cp_value
  rw [Nat.mul_div_cancel' hd, Nat.sub_add_cancel h1]

private lemma cp_step (k : ℕ) : cp_value (k + 1) = 4 * cp_value k + 1 := by
  have h := cp_identity (k + 1)
  rw [pow_succ, ← cp_identity k] at h
  omega

private lemma cp_mod_three (k : ℕ) : cp_value k ≡ k [MOD 3] := by
  unfold Nat.ModEq
  induction k with
  | zero => decide
  | succ k ih => rw [cp_step]; omega

private lemma cp_odd {k : ℕ} (hk : 0 < k) : Odd (cp_value k) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [cp_step, Nat.odd_iff]
  omega

private lemma cp_square (k : ℕ) : 3 * cp_value k + 1 = (2 ^ k) ^ 2 := by
  rw [cp_identity, ← pow_mul, Nat.mul_comm k, pow_mul]
  rfl

private lemma cp_bound {k : ℕ} (hk : 3 ≤ k) : 2 ^ k + 1 < cp_value k := by
  have h : 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  nlinarith [cp_square k]

private lemma cp_gt {k : ℕ} (hk : 3 ≤ k) : k < cp_value k :=
  Nat.lt_two_pow_self.trans ((Nat.lt_succ_self _).trans (cp_bound hk))

private lemma cp_composite {k : ℕ} (hk : 3 ≤ k) : ¬ (cp_value k).Prime := by
  intro hp
  have hd : cp_value k ∣ (2 ^ k + 1) * (2 ^ k - 1) := by
    rw [← Nat.sq_sub_sq, ← cp_square, one_pow, Nat.add_sub_cancel]
    exact dvd_mul_left _ _
  have hb := cp_bound hk
  have h2 : k < 2 ^ k := Nat.lt_two_pow_self
  rcases hp.dvd_mul.mp hd with h | h
  · have := Nat.le_of_dvd (by omega) h
    omega
  · have := Nat.le_of_dvd (by omega) h
    omega

private lemma cp_form {k : ℕ} (hk : 3 ≤ k) :
    ∃ n : ℕ, 0 < n ∧ (2 + 1) * cp_value k = n ^ 2 + 2 * n := by
  have h2 : k < 2 ^ k := Nat.lt_two_pow_self
  refine ⟨2 ^ k - 1, by omega, ?_⟩
  have h := cp_square k
  have hs : (2 ^ k) ^ 2 = (2 ^ k - 1 + 1) ^ 2 := by rw [Nat.sub_add_cancel (by omega)]
  rw [hs, add_sq, mul_one, one_pow] at h
  exact Nat.add_right_cancel h

private lemma cp_pow_iff (m j : ℕ) :
    (4 : ZMod m) ^ j = 1 ↔ 4 ^ j ≡ 1 [MOD m] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  norm_num

-- Every smaller positive power of four is strictly between 1 and the modulus.
private lemma cp_order {k : ℕ} (hk : 3 ≤ k) : orderOf (4 : ZMod (cp_value k)) = k := by
  rw [orderOf_eq_iff (by omega : 0 < k), cp_pow_iff, ← cp_identity k]
  refine ⟨?_, ?_⟩
  · rw [mul_comm]
    exact Nat.ModEq.modulus_mul_add
  · intro j hj hj0 he
    have h := Nat.pow_le_pow_right (by decide : 0 < 4) (show j + 1 ≤ k from hj)
    rw [pow_succ, ← cp_identity k] at h
    have h1 := Nat.one_lt_pow hj0.ne' (by decide : 1 < 4)
    have h2 := (cp_pow_iff _ _).mp he
    exact h1.ne' (h2.eq_of_lt_of_lt (by omega) (by omega))

-- A proper divisor of 2*k is at most k, and even 2^k is too small.
private lemma cp_order_two {k : ℕ} (hk : 3 ≤ k) :
    orderOf (2 : ZMod (cp_value k)) = 2 * k := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by omega) ?_ ?_
  · simp only [pow_mul, show (2 : ZMod (cp_value k)) ^ 2 = 4 by norm_num,
      ← orderOf_dvd_iff_pow_eq_one, cp_order hk, dvd_refl]
  · intro p hp hd he
    have hj := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos
    have hjk : 2 * k / p ≤ k :=
      (Nat.div_le_div_left hp.two_le (by decide)).trans_eq (Nat.mul_div_cancel_left k (by decide))
    have hb := (Nat.pow_le_pow_right (by decide : 0 < 2) hjk).trans_lt
      ((Nat.lt_succ_self _).trans (cp_bound hk))
    have h1 := Nat.one_lt_pow hj.ne' (by decide : 1 < 2)
    have hm : 2 ^ (2 * k / p) ≡ 1 [MOD cp_value k] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      exact he
    exact h1.ne' (hm.eq_of_lt_of_lt hb (h1.trans hb))

private lemma cp_index {k : ℕ} (hk : 3 ≤ k) :
    IsBaseTwoFermatPseudoprime (cp_value k) ↔ k ∣ 2 * cp_value (k - 1) := by
  have h := cp_step (k - 1)
  rw [Nat.sub_add_cancel (by omega)] at h
  have he : cp_value k - 1 = 2 * (2 * cp_value (k - 1)) := by omega
  have hb := cp_gt hk
  unfold IsBaseTwoFermatPseudoprime
  rw [and_iff_right (by omega : 1 < cp_value k), and_iff_right (cp_composite hk),
      he, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      ← orderOf_dvd_iff_pow_eq_one, cp_order_two hk, Nat.mul_dvd_mul_iff_left (by decide)]

private lemma cp_cancel_two (k a : ℕ) : k / k.gcd 2 ∣ a ↔ k ∣ 2 * a := by
  by_cases he : 2 ∣ k
  · rw [Nat.gcd_eq_right_iff_dvd.mpr he, Nat.div_dvd_iff_dvd_mul he (by decide)]
  · have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr he).symm
    rw [hc.gcd_eq_one, Nat.div_one]
    exact ⟨fun h => dvd_mul_of_dvd_right h _, hc.dvd_of_dvd_mul_left⟩

-- The factor 2 allows exactly one factor of 2 in an even index.
private theorem cp_criterion {k : ℕ} (hk : 3 ≤ k) :
    IsBaseTwoFermatPseudoprime (cp_value k) ↔ ¬ 3 ∣ k ∧ ¬ 4 ∣ k ∧
      4 ^ (k - 1) ≡ 1 [MOD k / k.gcd 2] := by
  have hi := cp_identity (k - 1)
  have hq : 4 ^ (k - 1) - 1 = 3 * cp_value (k - 1) := by omega
  have hm : 4 ^ (k - 1) ≡ 1 [MOD k / k.gcd 2] ↔ k ∣ 3 * (2 * cp_value (k - 1)) := by
    rw [show (4 ^ (k - 1) ≡ 1 [MOD k / k.gcd 2]) ↔
        (1 ≡ 4 ^ (k - 1) [MOD k / k.gcd 2]) from ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩,
        Nat.modEq_iff_dvd' (by omega), hq, cp_cancel_two, mul_left_comm 2 3]
  rw [cp_index hk, hm]
  constructor
  · intro hd
    refine ⟨fun h3 => ?_, fun h4 => ?_, dvd_mul_of_dvd_right hd _⟩
    · have h := (show Nat.Coprime 3 2 by decide).dvd_of_dvd_mul_left (dvd_trans h3 hd)
      have := ((cp_mod_three (k - 1)).dvd_iff (dvd_refl 3)).mp h
      omega
    · have ho := Nat.odd_iff.mp (cp_odd (show 0 < k - 1 by omega))
      have := dvd_trans h4 hd
      omega
  · rintro ⟨h3, _, hd⟩
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.dvd_of_dvd_mul_left hd

private theorem cp_odd_criterion {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) :
    IsBaseTwoFermatPseudoprime (cp_value k) ↔ ¬ 3 ∣ k ∧ 4 ^ (k - 1) ≡ 1 [MOD k] := by
  have h4 : ¬ 4 ∣ k := by rw [Nat.odd_iff] at ho; omega
  rw [cp_criterion hk, (Nat.coprime_two_right.mpr ho).gcd_eq_one,
    Nat.div_one, and_iff_right h4]

private theorem cp_even_criterion {u : ℕ} (hu : 3 ≤ 2 * u) :
    IsBaseTwoFermatPseudoprime (cp_value (2 * u)) ↔
      ¬ 3 ∣ u ∧ Odd u ∧ 4 ^ (2 * u - 1) ≡ 1 [MOD u] := by
  rw [cp_criterion hu, Nat.gcd_eq_right_iff_dvd.mpr (dvd_mul_right 2 u),
    show 2 * u / 2 = u by omega, Nat.odd_iff]
  constructor <;> rintro ⟨h3, h2, hm⟩ <;> exact ⟨by omega, by omega, hm⟩

private theorem cp_even_example : IsBaseTwoFermatPseudoprime (cp_value 946) := by
  refine (cp_even_criterion (by decide : 3 ≤ 2 * 473)).mpr ⟨by decide, by decide, ?_⟩
  have h : 4 ^ 35 ≡ 1 [MOD 473] := by decide
  rw [show 2 * 473 - 1 = 35 * 27 by decide, pow_mul]
  have hp := h.pow 27
  rw [one_pow] at hp
  exact hp

private theorem cp_prime {k : ℕ} (hp : k.Prime) (hk : 3 < k) :
    IsBaseTwoFermatPseudoprime (cp_value k) := by
  have ho := hp.odd_of_ne_two (by omega)
  rw [cp_odd_criterion hk.le ho]
  refine ⟨fun h => hk.ne' ((hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp h), ?_⟩
  exact Nat.ModEq.pow_card_sub_one_eq_one hp ((Nat.coprime_two_left.mpr ho).pow_left 2)

-- Every successful index produces another successful index, now composite.
private theorem cp_lift {k : ℕ} (hk : 3 ≤ k) (h : IsBaseTwoFermatPseudoprime (cp_value k)) :
    IsBaseTwoFermatPseudoprime (cp_value (cp_value k)) := by
  rw [cp_odd_criterion (hk.trans (cp_gt hk).le) (cp_odd (by omega))]
  refine ⟨fun h3 => (cp_criterion hk |>.mp h).1 (((cp_mod_three k).dvd_iff (dvd_refl 3)).mp h3), ?_⟩
  have h4 := h.2.2.pow 2
  rw [← pow_mul, mul_comm (cp_value k - 1), pow_mul, one_pow] at h4
  exact h4

private theorem cp_composite_indices :
    Set.Infinite {k : ℕ | 3 ≤ k ∧ IsBaseTwoFermatPseudoprime k ∧
      IsBaseTwoFermatPseudoprime (cp_value k)} := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨p, hbp, hp⟩ := Nat.exists_infinite_primes (b + 4)
  have h := cp_prime hp (by omega)
  have hb := cp_gt (show 3 ≤ p by omega)
  exact ⟨cp_value p, ⟨by omega, h, cp_lift (by omega) h⟩, by omega⟩

private theorem cipolla_infinite :
    Set.Infinite {p : ℕ | IsBaseTwoFermatPseudoprime p ∧
      ∃ n : ℕ, 0 < n ∧ (2 + 1) * p = n ^ 2 + 2 * n} := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨k, ⟨hk, _, hp⟩, hbk⟩ := cp_composite_indices.exists_gt b
  exact ⟨cp_value k, ⟨hp, cp_form hk⟩, hbk.trans (cp_gt hk)⟩
private lemma cb_three {Q j n P : ℕ} (hq : 3 < Q)
    (hf : (2 : ZMod Q) ^ (P - 1) = 1) (hp : 1 < P) (e : 4 * P = n ^ 3 + 3 * n)
    (z : ZMod Q) (hz : z ^ 2 + z + 1 = 0) (hs : z ^ 2 = ((2 : ZMod Q) ^ j) ^ 2) :
    n % 3 = 1 := by
  have hc : z ^ 3 = 1 := by linear_combination (z - 1) * hz
  have hn : z ≠ 1 := by
    intro h
    subst z
    have h3 : ((3 : ℕ) : ZMod Q) = 0 := by push_cast; linear_combination hz
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hq) ((ZMod.natCast_eq_zero_iff ..).mp h3)
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have ho : orderOf z = 3 := orderOf_eq_prime hc hn
  have hd : 3 ∣ 2 * (P - 1) := by
    rw [← ho]
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul, hs, ← pow_mul _ j, ← pow_mul, mul_comm _ (P - 1), pow_mul, hf, one_pow]
  have hn3 : n ^ 3 % 3 = 1 := by omega
  rw [Nat.pow_mod] at hn3
  have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases this with h | h | h <;> rw [h] at hn3 <;> first | exact h | contradiction

private lemma cb_four {Q j t : ℕ} (hq : 3 < Q) (hf : (2 : ZMod Q) ^ t = 1)
    (hj : 2 ∣ j) (hc : ((2 : ZMod Q) ^ j) ^ 3 = -1) (ht : t % 4 = 2) : False := by
  obtain ⟨a, rfl⟩ := hj
  obtain ⟨b, hb⟩ : ∃ b, t = 2 * (2 * b + 1) := ⟨t / 4, by omega⟩
  have h : ((2 : ZMod Q) ^ t) ^ (a * 3) = (-1) ^ (2 * b + 1) := by
    rw [← hc, ← pow_mul, ← pow_mul, ← pow_mul, hb]
    congr 1
    ring
  rw [hf, one_pow, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul] at h
  have h2 : ((2 : ℕ) : ZMod Q) = 0 := by push_cast; linear_combination h
  exact (Nat.not_dvd_of_pos_of_lt (by decide) (show 2 < Q by omega))
    ((ZMod.natCast_eq_zero_iff ..).mp h2)

private theorem cubic_barrier {k n P : ℕ} (s : n = 2^k+1 ∨ n+1 = 2^k)
    (e : 4*P = n^3+3*n) : ¬ IsBaseTwoFermatPseudoprime P := by
  intro hp
  have hp1 := hp.1
  by_cases hk : k ≤ 2
  · have hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 5 := by
      interval_cases k <;> norm_num at s <;> omega
    have hP : P = 9 ∨ P = 35 := by
      rcases hn with rfl | rfl | rfl | rfl | rfl <;> norm_num at e <;> omega
    have hf := hp.2.2
    rcases hP with rfl | rfl <;> revert hf <;> decide
  obtain _ | j := k
  · omega
  let x := 2 ^ j
  rw [pow_succ, mul_comm (2 ^ j) 2] at s
  change n = 2 * x + 1 ∨ n + 1 = 2 * x at s
  have hj : 2 ≤ j := by omega
  have hx : 4 ≤ x := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have hx2 : 4 * x ≤ x ^ 2 := by nlinarith
  have flt (Q : ℕ) (hQ : 4 * Q = n ^ 2 + 3) : (2 : ZMod Q) ^ (P - 1) = 1 := by
    have he : P = n * Q := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
      rw [e, mul_left_comm 4 n, hQ]
      ring
    have hd : Q ∣ P := ⟨n, by rw [he, mul_comm]⟩
    simpa using (ZMod.natCast_eq_natCast_iff _ _ Q).mpr (hp.2.2.of_dvd hd)
  rcases s with hn | hn
  · let Q := x ^ 2 + x + 1
    have hq : 3 < Q := by dsimp [Q]; omega
    have hf := flt Q (by rw [hn]; dsimp [Q]; ring)
    have hz : ((2 : ZMod Q) ^ j) ^ 2 + (2 : ZMod Q) ^ j + 1 = 0 := by
      have h : ((x ^ 2 + x + 1 : ℕ) : ZMod Q) = 0 := ZMod.natCast_self Q
      simpa only [x, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using h
    have hn3 := cb_three (j := j) hq hf hp1 e _ hz rfl
    have hd : 3 ∣ x := by omega
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
  · let Q := x ^ 2 + 1 - x
    have hqx : Q + x = x ^ 2 + 1 := by dsimp [Q]; omega
    have hq : 3 < Q := by omega
    have hf := flt Q (by nlinarith [congrArg (fun a : ℕ => a ^ 2) hn])
    have hz : (-(2 : ZMod Q) ^ j) ^ 2 + -(2 : ZMod Q) ^ j + 1 = 0 := by
      have h := congrArg (Nat.cast : ℕ → ZMod Q) hqx
      rw [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at h
      simp only [x, Nat.cast_pow, Nat.cast_ofNat] at h
      linear_combination -h
    have hn3 := cb_three (j := j) hq hf hp1 e _ hz (neg_sq _)
    have hj2 : 2 ∣ j := by
      by_contra hodd
      have he : j = 2 * (j / 2) + 1 := by omega
      have hx3 : x % 3 = 2 := by
        unfold x
        rw [he, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
        norm_num
      omega
    have hc : ((2 : ZMod Q) ^ j) ^ 3 = -1 := by
      linear_combination ((2 : ZMod Q) ^ j + 1) * hz
    apply cb_four hq hf hj2 hc
    have hx4 : 4 ∣ x := Nat.pow_dvd_pow 2 hj
    have hn16 : n % 16 = 7 ∨ n % 16 = 15 := by omega
    have hm := Nat.pow_mod n 3 16
    rcases hn16 with h | h <;> rw [h] at hm <;> norm_num at hm <;> omega
private theorem dy_prime (m U t : ℕ) (hm : 1 < m) :
    ∃ q : ℕ, U < q ∧ q ≤ (1 + (m + 1) * U.factorial * (t + 1)) ^ (m - 1) ∧
      q.Prime ∧ q ∣ (1 + (m + 1) * U.factorial * (t + 1)) ^ (m - 1) + m := by
  let D := (m + 1) * U.factorial
  let a := 1 + D * (t + 1)
  have hD : 0 < D := Nat.mul_pos (Nat.succ_pos m) (Nat.factorial_pos U)
  have ha : 1 < a := Nat.lt_add_of_pos_right (Nat.mul_pos hD (Nat.succ_pos t))
  have hp : 1 < a ^ (m - 1) := Nat.one_lt_pow (by omega) ha
  have hd : D ∣ a ^ (m - 1) - 1 := by
    have h := Nat.sub_dvd_pow_sub_pow a 1 (m - 1)
    rw [one_pow] at h
    exact dvd_trans (show D ∣ a - 1 by simp [a]) h
  obtain ⟨b, hb⟩ := hd
  have hb' : 0 < b := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, mul_zero] at hb
    omega
  have hB : 1 < 1 + U.factorial * b :=
    Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.factorial_pos U) hb')
  obtain ⟨q, hq, hdiv⟩ := Nat.exists_prime_and_dvd hB.ne'
  have hqU : U < q := by
    by_contra! hle
    exact hq.not_dvd_one ((Nat.dvd_add_iff_left
      (dvd_mul_of_dvd_left (hq.dvd_factorial.mpr hle) b)).mpr hdiv)
  have heq : a ^ (m - 1) = 1 + (m + 1) * (U.factorial * b) := by
    rw [← mul_assoc]
    change a ^ (m - 1) = 1 + D * b
    omega
  refine ⟨q, hqU, (Nat.le_of_dvd (by omega) hdiv).trans ?_, hq, ?_⟩
  · change 1 + U.factorial * b ≤ a ^ (m - 1)
    rw [heq]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos m)) _
  · change q ∣ a ^ (m - 1) + m
    rw [heq, show 1 + (m + 1) * (U.factorial * b) + m =
      (m + 1) * (1 + U.factorial * b) by ring]
    exact dvd_mul_of_dvd_right hdiv _

open Finset in
private theorem dy_hits (m D X q : ℕ) (hm : 1 < m) (hq : q.Prime) (hD : ¬q ∣ D) :
    ((range X).filter fun t => q ∣ (1 + D * (t + 1)) ^ (m - 1) + m).card ≤
      m * (X / q + 1) := by
  let _ : Fact q.Prime := ⟨hq⟩
  let roots := Polynomial.nthRoots (m - 1) (-(m : ZMod q))
  have hr : roots.toFinset.card ≤ m := roots.toFinset_card_le.trans
    ((Polynomial.card_nthRoots _ _).trans (Nat.sub_le _ _))
  have hD' : (D : ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff D q).mp hD
  refine le_trans (b := (roots.toFinset ×ˢ range (X / q + 1)).card) ?_ ?_
  · apply card_le_card_of_injOn (fun t : ℕ => ((1 + D * (t + 1) : ZMod q), t / q))
    · intro t ht
      obtain ⟨htX, hd⟩ := mem_filter.mp ht
      refine mem_product.mpr ⟨?_, mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp htX).le))⟩
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_nthRoots (show 0 < m - 1 by omega)).mpr
      apply eq_neg_of_add_eq_zero_left
      have h := (ZMod.natCast_eq_zero_iff _ q).mpr hd
      push_cast at h
      exact h
    · intro t _ u _ h
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      have htu : (t : ZMod q) = (u : ZMod q) :=
        add_right_cancel (mul_left_cancel₀ hD' (add_left_cancel h₁))
      have hmod := (ZMod.natCast_eq_natCast_iff' t u q).mp htu
      exact (Nat.div_add_mod t q).symm.trans (by rw [h₂, hmod, Nat.div_add_mod])
  · rw [card_product, card_range]
    exact Nat.mul_le_mul_right _ hr

open Finset in
private theorem dy_cover (P : ℕ → Prop) (T : ℕ → Finset ℕ) (W R m X : ℕ)
    (hs : ∀ Y : ℕ, W < Y → ∀ S : Finset ℕ,
      (∀ q ∈ S, Y ≤ q ∧ q < 2 * Y ∧ P q) → S.card ≤ R)
    (ht : ∀ q, P q → (T q).card ≤ m * (X / q + 1))
    (n U : ℕ) (hU : W < U) :
    ∃ F : Finset ℕ, F.card ≤ R * m * (2 * (X / U) + n) ∧
      ∀ q, P q → U ≤ q → q < U * 2 ^ n → T q ⊆ F := by
  classical
  induction n generalizing U with
  | zero =>
    refine ⟨∅, by simp, fun q _ h₁ h₂ => ?_⟩
    simp only [pow_zero, mul_one] at h₂
    exact (h₂.not_ge h₁).elim
  | succ n ih =>
    obtain ⟨F, hF, hsub⟩ := ih (2 * U) (by omega)
    let S := (Ico U (2 * U)).filter P
    have hS : S.card ≤ R := hs U hU S fun q hq => by
      obtain ⟨h, hp⟩ := mem_filter.mp hq
      exact ⟨(mem_Ico.mp h).1, (mem_Ico.mp h).2, hp⟩
    have hsum : (S.biUnion T).card ≤ R * (m * (X / U + 1)) := by
      refine card_biUnion_le.trans ((sum_le_card_nsmul S (fun q => (T q).card)
        (m * (X / U + 1)) ?_).trans ?_)
      · intro q hq
        obtain ⟨h, hp⟩ := mem_filter.mp hq
        exact (ht q hp).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
          (Nat.div_le_div_left (mem_Ico.mp h).1 (by omega)) _))
      · rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ hS
    refine ⟨F ∪ S.biUnion T, ?_, ?_⟩
    · calc
        _ ≤ F.card + (S.biUnion T).card := card_union_le _ _
        _ ≤ R * m * (2 * (X / (2 * U)) + n) + R * (m * (X / U + 1)) :=
          Nat.add_le_add hF hsum
        _ = R * m * (2 * (X / (2 * U)) + n + (X / U + 1)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by
          rw [Nat.mul_comm 2 U, ← Nat.div_div_eq_div_mul]
          omega)
    · intro q hp hlo hhi t hq
      by_cases h : q < 2 * U
      · exact mem_union_right _ (mem_biUnion.mpr
          ⟨q, mem_filter.mpr ⟨mem_Ico.mpr ⟨hlo, h⟩, hp⟩, hq⟩)
      · rw [pow_succ, show U * (2 ^ n * 2) = 2 * U * 2 ^ n by ring] at hhi
        exact mem_union_left _ (hsub q hp (le_of_not_gt h) hhi hq)

private theorem dy_budget (C m D U : ℕ) (hU : 4 * C ≤ U) :
    ∃ k : ℕ, D < 2 ^ k ∧ C * (2 * (2 ^ k / U) + k * 2 * m) < 2 ^ k := by
  let s := D + 8 * (C * m)
  refine ⟨s * 2, lt_of_le_of_lt (by dsimp [s]; omega) Nat.lt_two_pow_self, ?_⟩
  have h₁ := (Nat.mul_le_mul_right (2 ^ (s * 2) / U) hU).trans
    (Nat.mul_div_le (2 ^ (s * 2)) U)
  have h₂ : 2 * C * (s * 2 * 2 * m) < 2 ^ (s * 2) := by
    calc
      _ = 8 * (C * m) * s := by ring
      _ ≤ s * s := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
      _ = s ^ 2 := (sq s).symm
      _ < (2 ^ s) ^ 2 := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
      _ = _ := (pow_mul _ _ _).symm
  nlinarith only [h₁, h₂]

open Finset in
private theorem rich_roots (m W R : ℕ) (hm : 1 < m) :
    ∃ Y : ℕ, W < Y ∧ ∃ S : Finset ℕ, R ≤ S.card ∧
      ∀ q ∈ S, Y ≤ q ∧ q < 2 * Y ∧ q.Prime ∧ ∃ a : ℕ, q ∣ a ^ (m - 1) + m := by
  by_contra h
  let U := W + m + 1 + 4 * (R * m)
  have hU : W < U := by dsimp [U]; omega
  have hmU : m + 1 ≤ U := by dsimp [U]; omega
  let D := (m + 1) * U.factorial
  obtain ⟨k, hD, hsmall⟩ := dy_budget (R * m) m D U (by dsimp [U]; omega)
  let X := 2 ^ k
  let P := fun q : ℕ => U < q ∧ q.Prime ∧ ∃ a : ℕ, q ∣ a ^ (m - 1) + m
  let T := fun q : ℕ => (range X).filter fun t => q ∣ (1 + D * (t + 1)) ^ (m - 1) + m
  have hs : ∀ Y : ℕ, W < Y → ∀ S : Finset ℕ,
      (∀ q ∈ S, Y ≤ q ∧ q < 2 * Y ∧ P q) → S.card ≤ R := by
    intro Y hY S hS
    by_contra! hR
    apply h ⟨Y, hY, S, hR.le, ?_⟩
    intro q hq
    obtain ⟨h₁, h₂, _, hp⟩ := hS q hq
    exact ⟨h₁, h₂, hp⟩
  have ht : ∀ q, P q → (T q).card ≤ m * (X / q + 1) := by
    rintro q ⟨hu, hp, _⟩
    apply dy_hits m D X q hm hp
    intro hd
    rcases hp.dvd_mul.mp hd with hd | hd
    · exact hu.not_ge ((Nat.le_of_dvd (Nat.succ_pos m) hd).trans hmU)
    · exact hu.not_ge (hp.dvd_factorial.mp hd)
  obtain ⟨F, hF, hsub⟩ := dy_cover P T W R m X hs ht (k * 2 * m) U hU
  have hX : 0 < X := Nat.pow_pos (by decide)
  have hcover : range X ⊆ F := by
    intro t htX
    have ht' : t + 1 ≤ X := mem_range.mp htX
    obtain ⟨q, hu, hq, hp, hd⟩ := dy_prime m U t hm
    have ha : 1 + D * (t + 1) ≤ X ^ 2 := by
      calc
        _ ≤ X + D * X := Nat.add_le_add hX (Nat.mul_le_mul_left _ ht')
        _ = (D + 1) * X := by ring
        _ ≤ X * X := Nat.mul_le_mul_right _ hD
        _ = X ^ 2 := (sq X).symm
    have hb : q < U * 2 ^ (k * 2 * m) := by
      calc
        q ≤ (X ^ 2) ^ (m - 1) := hq.trans (Nat.pow_le_pow_left ha _)
        _ ≤ (X ^ 2) ^ m := Nat.pow_le_pow_right (by positivity) (Nat.sub_le _ _)
        _ = 2 ^ (k * 2 * m) := by rw [pow_mul, pow_mul]
        _ < _ := lt_mul_of_one_lt_left (by positivity) (by omega)
    exact hsub q ⟨hu, hp, 1 + D * (t + 1), hd⟩ hu.le hb (mem_filter.mpr ⟨htX, hd⟩)
  exact hsmall.not_ge ((card_range X).symm.le.trans ((card_le_card hcover).trans hF))
private theorem el_scale {q u y z : ℕ} (hy : y ≡ z [MOD q]) (hu : q ∣ u) :
    y * u ≡ z * u [MOD q ^ 2] := by
  rw [sq]
  exact Nat.ModEq.of_dvd (mul_dvd_mul_left q hu) (hy.mul_right' u)

private theorem el_pow {q u : ℕ} (hu : q ∣ u) (a n : ℕ) :
    (a + u) ^ n ≡ a ^ n + n * a ^ (n - 1) * u [MOD q ^ 2] := by
  have h : a + u ≡ a [MOD q] := by
    simpa only [add_zero] using (Nat.ModEq.refl a).add (Nat.modEq_zero_iff_dvd.mpr hu)
  induction n with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
    rw [pow_succ (a + u), mul_add]
    refine ((ih.mul_right a).add (el_scale (h.pow n) hu)).trans ?_
    apply congrArg (· % (q ^ 2))
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel, pow_succ]
      ring

private theorem el_triangle {q k a : ℕ} (hq : q.Prime) (big : 2 < q)
    (hk : k ≡ a [MOD q]) :
    (∑ i ∈ Finset.range k, i) ≡ ∑ i ∈ Finset.range a, i [MOD q] := by
  have htwo : q.Coprime 2 :=
    hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) big)
  have heq (n : ℕ) : n * (n - 1) + n = n ^ 2 := by
    cases n with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel]; ring
  apply Nat.ModEq.cancel_right_of_coprime htwo
  apply Nat.ModEq.add_right_cancel hk
  rw [Finset.sum_range_id_mul_two, Finset.sum_range_id_mul_two, heq, heq]
  exact hk.pow 2

private theorem el_sum {q x : ℕ} (hq : q.Prime) (big : 2 < q) (hx : x ≡ 1 [MOD q]) (a : ℕ) :
    ∃ d : ℕ, q ∣ d ∧ ∀ k : ℕ, k ≡ a [MOD q] →
      (∑ i ∈ Finset.range k, x ^ i) ≡ k + d [MOD q ^ 2] := by
  have hx1 : 1 ≤ x := by
    by_contra! hlt
    exact hq.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (by simpa only [show x = 0 by omega] using hx.symm))
  have hu : q ∣ x - 1 := (Nat.modEq_iff_dvd' hx1).mp hx.symm
  refine ⟨(∑ i ∈ Finset.range a, i) * (x - 1), dvd_mul_of_dvd_right hu _, ?_⟩
  intro k hk
  have hpow (i : ℕ) : x ^ i ≡ 1 + i * (x - 1) [MOD q ^ 2] := by
    simpa only [Nat.add_sub_of_le hx1, one_pow, mul_one] using el_pow hu 1 i
  have hs : (∑ i ∈ Finset.range k, x ^ i) ≡
      ∑ i ∈ Finset.range k, (1 + i * (x - 1)) [MOD q ^ 2] :=
    Nat.ModEq.sum fun i _ => hpow i
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
    smul_eq_mul, mul_one] at hs
  exact hs.trans ((Nat.ModEq.refl k).add (el_scale (el_triangle hq big hk) hu))

private theorem el_shift {q y m : ℕ} (hm : 1 < m) (hq : q.Prime) (big : m + 1 < q)
    (hy : ¬q ∣ y) : ∃ r : ℕ, q ∣ r ∧ ¬q ^ 2 ∣ (y + r) ^ (m - 1) + m := by
  by_cases h : q ^ 2 ∣ y ^ (m - 1) + m
  · refine ⟨q, dvd_refl _, ?_⟩
    intro h'
    have hh := ((el_pow (dvd_refl q) y (m - 1)).add (Nat.ModEq.refl m)).dvd_iff (dvd_refl _)
    have hd := hh.mp h'
    rw [add_right_comm] at hd
    have he := (Nat.dvd_add_right h).mp hd
    rw [mul_comm _ q, sq] at he
    have hf := Nat.dvd_of_mul_dvd_mul_left hq.pos he
    rcases hq.dvd_mul.mp hf with hsmall | hpow
    · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hsmall
    · exact hy (hq.dvd_of_dvd_pow hpow)
  · exact ⟨0, dvd_zero _, by simpa only [add_zero] using h⟩

private theorem select_lift {m q a x : ℕ} (hm : 1 < m) (hq : q.Prime) (big : m+1 < q)
    (h : q ∣ a^(m-1)+m) (hx : x ≡ 1 [MOD q]) :
    ∃ b : ℕ, b.Coprime (q^2) ∧ ∀ k : ℕ, k ≡ b [MOD q^2] →
      let n := ∑ i ∈ Finset.range k, x^i
      q ∣ n^(m-1)+m ∧ ¬ q^2 ∣ n^(m-1)+m := by
  have ha : ¬q ∣ a := by
    intro hqa
    have hd : q ∣ a ^ (m - 1) := dvd_pow hqa (by omega)
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((Nat.dvd_add_right hd).mp h)
  have hadd (u : ℕ) (hu : q ∣ u) : a + u ≡ a [MOD q] := by
    simpa only [add_zero] using (Nat.ModEq.refl a).add (Nat.modEq_zero_iff_dvd.mpr hu)
  obtain ⟨d, hd, hs⟩ := el_sum hq (by omega) hx a
  have hy := mt ((hadd d hd).dvd_iff (dvd_refl _)).mp ha
  obtain ⟨r, hr, hr'⟩ := el_shift hm hq big hy
  have hb := hadd r hr
  refine ⟨a + r, (hq.coprime_iff_not_dvd.mpr (mt (hb.dvd_iff (dvd_refl _)).mp ha)).symm.pow_right 2, ?_⟩
  intro k hk
  have hq2 : q ∣ q ^ 2 := dvd_pow (dvd_refl _) (by decide)
  have hka := (Nat.ModEq.of_dvd hq2 hk).trans hb
  have hn := hs k hka
  have hna := ((Nat.ModEq.of_dvd hq2 hn).trans (hka.add (Nat.ModEq.refl d))).trans (hadd d hd)
  have hnr := hn.trans (hk.add (Nat.ModEq.refl d))
  rw [add_right_comm a r d] at hnr
  exact ⟨(((hna.pow (m - 1)).add (Nat.ModEq.refl m)).dvd_iff (dvd_refl _)).mpr h,
    mt (((hnr.pow (m - 1)).add (Nat.ModEq.refl m)).dvd_iff (dvd_refl _)).mp hr'⟩

-- A repunit with prime length k larger than its radix x satisfies the
-- Fermat congruence on the entire input even when the input is composite.
private def rep (x k : ℕ) := ∑ i ∈ Finset.range k, x^i

private lemma rep_size {x : ℕ} (pos : 0 < x) (k : ℕ) : k ≤ rep x k := by
  calc
    k = ∑ _i ∈ Finset.range k, (1:ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun _ _ => Nat.one_le_iff_ne_zero.mpr (by positivity))

private lemma rep_eq {x : ℕ} (pos : 0 < x) (k : ℕ) :
    rep x k * (x-1) + 1 = x^k := by
  simpa only [rep,Nat.sub_add_cancel (show 1 ≤ x from pos)] using geom_sum_mul_add (x-1) k

private lemma rep_prime {x k : ℕ} (hx : 1 < x) (hk : k.Prime) (b : x < k) :
    rep x k ≡ 1 [MOD k] := by
  have f : x^k ≡ x [MOD k] := by
    have : Fact k.Prime := ⟨hk⟩
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_pow, ZMod.pow_card]
  apply Nat.ModEq.cancel_right_of_coprime
    (Nat.coprime_of_lt_prime (by omega : x-1 ≠ 0) (by omega) hk)
  apply Nat.ModEq.add_right_cancel (c := 1) (Nat.ModEq.refl _)
  rw [rep_eq (by omega),one_mul,Nat.sub_add_cancel (by omega : 1 ≤ x)]
  exact f

private lemma rep_blocks {x c l : ℕ} (per : x^l ≡ 1 [MOD c]) (j : ℕ) :
    rep x (l*j) ≡ j*rep x l [MOD c] := by
  induction j with
  | zero => simp [rep]; rfl
  | succ j ih =>
    rw [Nat.mul_succ, Nat.succ_mul,rep, Finset.sum_range_add]
    refine ih.add ?_
    apply Nat.ModEq.sum
    intro i _
    rw [pow_add,pow_mul]
    simpa only [one_pow,one_mul] using (per.pow j).mul_right (x^i)

private lemma rep_odd {x c k : ℕ} (cop : x.Coprime c) (kp : 0 < k)
    (h : k ≡ 1 [MOD c*c.totient]) : rep x k ≡ 1 [MOD c] := by
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' kp).mp h.symm
  have e : k = c.totient*(c*t)+1 := by rw [mul_left_comm, ← mul_assoc, ← ht];omega
  rw [e,rep,geom_sum_succ]
  have w := rep_blocks (Nat.ModEq.pow_totient cop) (c*t)
  have z : c ∣ c*t*rep x c.totient := by rw [mul_assoc];exact Nat.dvd_mul_right _ _
  have a := w.trans (Nat.modEq_zero_iff_dvd.mpr z)
  simpa only [rep,mul_zero,zero_add] using (a.mul_left x).add_right 1

private lemma rep_control {D L k : ℕ} (b : L ≤ 2^D) (pos : 0 < L) (kp : 0 < k)
    (h : k ≡ 1 [MOD L*L.totient]) : rep (2^D) k ≡ 1 [MOD L] := by
  obtain ⟨e,c,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  have co := Nat.coprime_two_left.mpr odd
  have ec : e ≤ D := by
    by_contra! lt
    have le : 2^e ≤ L := Nat.le_of_dvd pos (by rw [eq]; exact Nat.dvd_mul_right _ _)
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) lt).not_ge (le.trans b)
  rw [eq,← Nat.modEq_and_modEq_iff_modEq_mul (co.pow_left e)]
  constructor
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero kp.ne'
    rw [rep,geom_sum_succ]
    have z := Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 2 ec)
    simpa only [rep,zero_mul,zero_add] using (z.mul_right (rep (2^D) a)).add_right 1
  · have d : c ∣ L := by rw [eq]; exact Nat.dvd_mul_left _ _
    exact rep_odd (co.pow_left D) kp (h.of_dvd (Nat.mul_dvd_mul d (Nat.totient_dvd_of_dvd d)))


-- The auxiliary modulus controls the ordinary and the odd parts of L.
-- No prime in the chosen interval divides it.
private lemma coprime_period {L q : ℕ} (hq : q.Prime)
    (small : ∀ p : ℕ, p.Prime → p ∣ L → p < q) : q.Coprime (L*L.totient) := by
  have c := hq.coprime_iff_not_dvd.mpr (fun e => (lt_irrefl _) (small q hq e))
  refine c.mul_right (hq.coprime_iff_not_dvd.mpr (fun d => ?_))
  have w := dvd_mul_of_dvd_left d (∏ p ∈ L.primeFactors, p)
  rw [Nat.totient_mul_prod_primeFactors] at w
  obtain ⟨p,hp,t⟩ := (hq.prime.dvd_finsetProd_iff _).mp (c.dvd_of_dvd_mul_left w)
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
  have le := Nat.le_of_dvd (Nat.sub_pos_of_lt pr.one_lt) t
  have lt := small p pr dv
  omega

private lemma prime_length (S : Finset ℕ) (b : ℕ → ℕ) {P : ℕ} (pos : 0 < P)
    (hs : ∀ q ∈ S, Nat.Prime q ∧ q.Coprime P ∧ (b q).Coprime (q^2)) (A : ℕ) :
    ∃ k : ℕ, A < k ∧ k.Prime ∧ k ≡ 1 [MOD P] ∧ ∀ q ∈ S, k ≡ b q [MOD q^2] := by
  let Q := ∏ q ∈ S, q^2
  have nz : ∀ q ∈ S, q^2 ≠ 0 := fun q h => pow_ne_zero 2 (hs q h).1.ne_zero
  have qp : 0 < Q := Finset.prod_pos (fun q h => Nat.pos_of_ne_zero (nz q h))
  obtain ⟨u,hu⟩ := Nat.chineseRemainderOfFinset b (fun q => q^2) S nz
    (fun i hi j hj ne => (((Nat.coprime_primes (hs i hi).1 (hs j hj).1).mpr ne).pow_left 2).pow_right 2)
  have co : Q.Coprime P := Nat.coprime_prod_left_iff.mpr
    (fun q h => (hs q h).2.1.pow_left 2)
  obtain ⟨a,hq,hp⟩ := Nat.chineseRemainder co u 1
  have ac : a.Coprime (Q*P) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_iff_gcd_eq_one,hq.gcd_eq,← Nat.coprime_iff_gcd_eq_one]
      apply Nat.coprime_prod_right_iff.mpr
      intro q h
      rw [Nat.coprime_iff_gcd_eq_one,(hu q h).gcd_eq]
      exact (hs q h).2.2
    · rw [Nat.coprime_iff_gcd_eq_one,hp.gcd_eq,Nat.gcd_one_left]
  obtain ⟨k,lt,pr,ck⟩ := Nat.forall_exists_prime_gt_and_modEq A (Nat.mul_pos qp pos).ne' ac
  obtain ⟨qk,pk⟩ := (Nat.modEq_and_modEq_iff_modEq_mul co).mpr ck
  refine ⟨k,lt,pr,pk.trans hp,fun q h => ?_⟩
  exact ((qk.trans hq).of_dvd (Finset.dvd_prod_of_mem (fun q : ℕ => q^2) h)).trans (hu q h)

-- Taking twice (Y-1)! accommodates q-1 for every odd prime q in [Y,2Y).
private def stride (Y : ℕ) := 2*(Y-1).factorial

private lemma stride_div {Y q : ℕ} (hy : 2 < Y) (hq : q.Prime) (l : Y ≤ q) (u : q < 2*Y) :
    q-1 ∣ stride Y := by
  obtain ⟨t,eq⟩ := hq.odd_of_ne_two (by omega)
  rw [show q-1=2*t by omega]
  exact Nat.mul_dvd_mul_left _ (Nat.dvd_factorial (by omega) (by omega))

private lemma stride_bounds {m Y : ℕ} (big : m+4 < Y) :
    0 < stride Y ∧ (m+1)*stride Y ≤ 2^stride Y ∧
    ∀ p : ℕ, p.Prime → p ∣ (m+1)*stride Y → p < Y := by
  have hp : 0 < (Y-1).factorial := Nat.factorial_pos _
  have ge := Nat.le_of_dvd hp (Nat.dvd_factorial (show 0 < Y-1 by omega) le_rfl)
  have d : 4 ≤ stride Y := by unfold stride;omega
  refine ⟨by omega, ?_, ?_⟩
  · have a : ∀ z : ℕ, 4 ≤ z → z*z ≤ 2^z := by
      intro z hz
      induction z, hz using Nat.le_induction with
      | base => decide
      | succ n hn ih => rw [pow_succ]; nlinarith
    exact (Nat.mul_le_mul_right _ (show m+1 ≤ stride Y by unfold stride;omega)).trans (a _ d)
  intro p pr dv
  rcases pr.dvd_mul.mp dv with e|e
  · have := Nat.le_of_dvd (Nat.succ_pos _) e;omega
  rcases pr.dvd_mul.mp e with e|e
  · have := Nat.le_of_dvd (by decide : 0 < 2) e;omega
  · have := pr.dvd_factorial.mp e;omega


private lemma fermat_period {q d : ℕ} (hq : q.Prime) (odd : 2 < q) (div : q-1 ∣ d) :
    2^d ≡ 1 [MOD q] := by
  obtain ⟨j,rfl⟩ := div
  rw [pow_mul]
  simpa only [one_pow] using (Nat.ModEq.pow_card_sub_one_eq_one hq
    (Nat.coprime_of_lt_prime (by decide : 2 ≠ 0) odd hq).symm).pow j

private lemma select_parameters {m Y : ℕ} (hm : 1 < m) (big : m+4 < Y) {S : Finset ℕ}
    (hs : ∀ q ∈ S, Y ≤ q ∧ q < 2*Y ∧ q.Prime ∧ ∃ a : ℕ, q ∣ a^(m-1)+m) (A : ℕ) :
    ∃ k : ℕ, let n := rep (2^stride Y) k
      A < n ∧ (m+1)*(stride Y*k) ∣ n-1 ∧ n ∣ 2^(stride Y*k)-1 ∧
      ∀ q ∈ S, q ∣ n^(m-1)+m ∧ ¬ q^2 ∣ n^(m-1)+m := by
  let D := stride Y
  let L := (m+1)*D
  obtain ⟨dp,bound,smooth⟩ := stride_bounds big
  have lp : 0 < L := Nat.mul_pos (Nat.succ_pos _) dp
  have per : ∀ q ∈ S, ∃ b : ℕ, b.Coprime (q^2) ∧ ∀ k : ℕ, k ≡ b [MOD q^2] →
      let n := rep (2^D) k; q ∣ n^(m-1)+m ∧ ¬ q^2 ∣ n^(m-1)+m := by
    intro q h
    obtain ⟨l,u,hq,a,ha⟩ := hs q h
    exact select_lift hm hq (by omega) ha
      (fermat_period hq (by omega) (stride_div (by omega) hq l u))
  choose! b hb test using per
  have valid : ∀ q ∈ S, Nat.Prime q ∧ q.Coprime (L*L.totient) ∧ (b q).Coprime (q^2) := by
    intro q h
    obtain ⟨l,_,hq,_⟩ := hs q h
    exact ⟨hq,coprime_period hq (fun p pr dv => (smooth p pr dv).trans_le l),hb q h⟩
  obtain ⟨k,kb,kp,ck,tests⟩ := prime_length S b (Nat.mul_pos lp (Nat.totient_pos.mpr lp))
    valid (A+2^D)
  have bound' : L ≤ 2^D := bound
  have co : L.Coprime k := (Nat.coprime_of_lt_prime lp.ne' (by omega) kp).symm
  have a := rep_control bound' lp kp.pos ck
  have c := rep_prime (Nat.one_lt_two_pow (show D ≠ 0 from dp.ne')) kp (by omega)
  have r := rep_size (Nat.two_pow_pos D) k
  have both : rep (2^D) k ≡ 1 [MOD L*k] :=
    (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨a,c⟩
  refine ⟨k, lt_of_lt_of_le (by omega : A < k) r, ?_, ?_,
    fun q h => test q h k (tests q h)⟩
  · rw [← mul_assoc]
    exact (Nat.modEq_iff_dvd' (kp.one_lt.le.trans r)).mp both.symm
  · rw [pow_mul,← rep_eq (Nat.two_pow_pos (stride Y)) k,Nat.add_sub_cancel]
    exact Nat.dvd_mul_right _ _


-- No primality assumption on the input n. The modulus D is divisible by
-- every positive integer below Y, including m and each selected q minus one.
private lemma rep_factors {n m Y k : ℕ} (hm : 1 < m) (big : m+4 < Y) (hn : 1 < n)
    (d : (m+1)*(stride Y*k) ∣ n-1) (e : n ∣ 2^(stride Y*k)-1) :
    let B := cofactor m n
    1 < B ∧ n.Coprime B ∧ (m+1)*B = n^(m-1)+m ∧
    (m+1)*(n*B) = n^m + m*n ∧ 2^(n*B-1) ≡ 1 [MOD n] ∧
    stride Y ∣ n*B-1 ∧ ∀ p : ℕ, p.Prime → p ∣ B → Y ≤ p := by
  let D := stride Y
  let B := cofactor m n
  have sub : ∀ j : ℕ, 0 < j → j < Y → j ∣ D := fun j jp jy =>
    dvd_mul_of_dvd_right (Nat.dvd_factorial jp (show j ≤ Y-1 by omega)) _
  have inp : 1 ≡ n [MOD D*k] := (Nat.modEq_iff_dvd' hn.le).mpr ((Nat.dvd_mul_left _ _).trans d)
  have cop : n.Coprime m := by
    rw [Nat.coprime_iff_gcd_eq_one,
      (inp.of_dvd (dvd_mul_of_dvd_left (sub m (by omega) (by omega)) k)).symm.gcd_eq,
      Nat.gcd_one_left]
  obtain ⟨up,prod,co,bd,exp⟩ := from_split hn cop hm d
  have one : 1 ≡ B [MOD D*k] := (Nat.modEq_iff_dvd' up.le).mpr bd
  refine ⟨up,co,prod, ?_,?_,(Nat.dvd_mul_right _ _).trans exp, ?_⟩
  · rw [mul_left_comm,prod,mul_add,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ m),mul_comm n m]
  · exact ((Nat.modEq_iff_dvd' (Nat.two_pow_pos _)).mpr
      (e.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 exp))).symm
  · intro p pr dv
    by_contra! lt
    exact pr.not_dvd_one ((one.dvd_iff (dvd_mul_of_dvd_left (sub p pr.pos lt) k)).mpr dv)


-- All prime divisors in the bottom interval are prescribed. They occur
-- exactly once, and each passes the Fermat test for the polynomial value.
private def FirstBand (m Y n : ℕ) (S : Finset ℕ) : Prop :=
  let B := cofactor m n
  1 < n ∧ 1 < B ∧ n.Coprime B ∧ (m+1)*(n*B) = n^m+m*n ∧
  2^(n*B-1) ≡ 1 [MOD n] ∧
  (∀ p : ℕ, p.Prime → p ∣ B → p < 2*Y → p ∈ S) ∧
  ∀ q ∈ S, q.Prime ∧ Y ≤ q ∧ q < 2*Y ∧ q ∣ B ∧ ¬q^2 ∣ B ∧ q-1 ∣ n*B-1

private theorem first_band (m W R : ℕ) (hm : 1 < m) :
    ∃ Y : ℕ, W < Y ∧ ∃ S : Finset ℕ, R ≤ S.card ∧
      ∀ A : ℕ, ∃ n : ℕ, A < n ∧ FirstBand m Y n S := by
  classical
  obtain ⟨Y,hy,T,ct,ht⟩ := rich_roots m (W+m+4) R hm
  let S := (Finset.Ico Y (2*Y)).filter (fun q => q.Prime ∧ ∃ a : ℕ, q ∣ a^(m-1)+m)
  have sub : T ⊆ S := by
    intro q h
    obtain ⟨l,u,hq,e⟩ := ht q h
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨l,u⟩,hq,e⟩
  have full : ∀ q ∈ S, Y ≤ q ∧ q < 2*Y ∧ q.Prime ∧ ∃ a : ℕ, q ∣ a^(m-1)+m := by
    intro q h
    obtain ⟨i,j⟩ := Finset.mem_filter.mp h
    obtain ⟨l,u⟩ := Finset.mem_Ico.mp i
    exact ⟨l,u,j⟩
  refine ⟨Y,by omega,S,ct.trans (Finset.card_le_card sub),fun A => ?_⟩
  obtain ⟨k,gt,d,e,test⟩ := select_parameters hm (by omega) full (A+1)
  let n := rep (2^stride Y) k
  change A+1 < n at gt
  have up : 1 < n := by omega
  obtain ⟨bg,co,f,ident,fer,st,rough⟩ := rep_factors hm (by omega) up d e
  refine ⟨n,by omega,up,bg,co,ident,fer,?_,?_⟩
  · intro p hp pb pu
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨rough p hp pb,pu⟩,hp,n,?_⟩
    rw [← f]
    exact dvd_mul_of_dvd_right pb _
  intro q h
  obtain ⟨l,u,pr,_⟩ := full q h
  obtain ⟨hit,sq⟩ := test q h
  change q ∣ n^(m-1)+m at hit
  change ¬q^2 ∣ n^(m-1)+m at sq
  rw [← f] at hit sq
  exact ⟨pr,l,u,(Nat.coprime_of_lt_prime (by omega) (by omega) pr).dvd_of_dvd_mul_left hit,
    fun dv => sq (dvd_mul_of_dvd_right dv _),(stride_div (by omega) pr l u).trans st⟩


-- The input side itself has very few possible residue classes. A prime
-- divisor p of n, larger than m+1, forces a congruence on n/p, since p
-- acts as 1 modulo the order of 2. This test is periodic in n.
private noncomputable def orderTwo (p : ℕ) := orderOf (2 : ZMod p)

private lemma order_test {p k : ℕ} (h : 2^k ≡ 1 [MOD p]) : orderTwo p ∣ k := by
  have e := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  push_cast at e
  exact orderOf_dvd_of_pow_eq_one e

private lemma test_order_bounds {p : ℕ} (pr : p.Prime) (odd : 2 < p) :
    orderTwo p ∣ p-1 ∧ p < 2^orderTwo p := by
  have d := order_test (fermat_period pr odd (dvd_refl _))
  have u := Nat.pos_of_dvd_of_pos d (show 0 < p-1 by omega)
  have h := local_power (p := p) (dvd_refl (orderOf (2 : ZMod p)))
  have a : p ∣ 2^orderTwo p - 1 := (Nat.modEq_iff_dvd' (Nat.two_pow_pos _)).mp h.symm
  have w := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_two_pow u.ne')) a
  exact ⟨d, by omega⟩

private def Admissible (T : Finset ℕ) (m n : ℕ) :=
  ∀ p ∈ T, p ∣ n → n^m + m*n ≡ m+1 [MOD orderTwo p]

private lemma necessary {m n P : ℕ} (hm : 1 < m)
    (val : (m+1)*P = n^m + m*n) (test : IsBaseTwoFermatPseudoprime P)
    {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p ∧ m+1 < p) : Admissible T m n := by
  intro p hp pn
  obtain ⟨pr,big⟩ := hT p hp
  have d : p ∣ P := by
    apply (Nat.coprime_of_lt_prime (by omega) big pr).dvd_of_dvd_mul_left
    rw [val]
    exact dvd_add (dvd_pow pn (by omega : m ≠ 0)) (dvd_mul_of_dvd_right pn _)
  have o := order_test (test.2.2.of_dvd d)
  rw [← val]
  simpa only [mul_one] using ((Nat.modEq_iff_dvd' test.1.le).mpr o).symm.mul_left (m+1)

private lemma periodic_test {m n w L : ℕ} {T : Finset ℕ} (a : Admissible T m n)
    (eq : w ≡ n [MOD L]) (period : ∀ p ∈ T, p*orderTwo p ∣ L) : Admissible T m w := by
  intro p h d
  have u := eq.of_dvd (period p h)
  have pn := (u.dvd_iff (Nat.dvd_mul_right _ _)).mp d
  have v := u.of_dvd (Nat.dvd_mul_left _ _)
  exact ((v.pow m).add (v.mul_left m)).trans (a p h pn)

private lemma large_mass (L : ℕ) (B : ℝ) : ∃ T : Finset ℕ,
    (∀ p ∈ T, Nat.Prime p ∧ L < p) ∧ B < ∑ p ∈ T, (1:ℝ)/p := by
  classical
  by_contra! neg
  let f := ({p : ℕ | Nat.Prime p} : Set ℕ).indicator (fun p => (1:ℝ)/p)
  have nonneg : 0 ≤ f := fun p => by
    simp only [f,Set.indicator_apply];split <;> positivity
  apply not_summable_one_div_on_primes
  apply summable_of_sum_le nonneg (c := (∑ p ∈ Finset.range (L+1), f p) + B)
  intro s
  let t := s.filter (fun p => p.Prime ∧ L < p)
  have le : ∑ p ∈ t, f p ≤ B := by
    have hv : ∀ p ∈ t, Nat.Prime p ∧ L < p := fun p h => (Finset.mem_filter.mp h).2
    rw [Finset.sum_congr (s₂ := t) rfl (g := fun p => (1:ℝ)/p)
      (fun p h => Set.indicator_of_mem (hv p h).1 _)]
    exact neg t hv
  have c : ∑ p ∈ s \ t, f p ≤ ∑ p ∈ Finset.range (L+1), f p := by
    rw [← Finset.sum_filter_of_ne (p := fun p : ℕ => p ≤ L) (by
      intro p h ne
      have hp : p.Prime := by
        by_contra npr
        exact ne (Set.indicator_of_notMem npr _)
      obtain ⟨hs,ht⟩ := Finset.mem_sdiff.mp h
      exact le_of_not_gt (fun g => ht (Finset.mem_filter.mpr ⟨hs,hp,g⟩)))]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun p h => Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Finset.mem_filter.mp h).2))
      (fun p _ _ => nonneg p)
  rw [← Finset.sum_sdiff (show t ⊆ s from Finset.filter_subset _ _)]
  exact add_le_add c le

open Polynomial in
private theorem sp_annihilate {R : Type*} [CommRing R] [Nontrivial R] {K d : ℕ}
    (S : Finset ℕ) (span : ∀ a ∈ S, ∀ b ∈ S, a ≤ b + K)
    (p : Polynomial R) (hp : p.Monic) (hd : p.natDegree = d) (c : R)
    (roots : ∀ a ∈ S, c * p.eval (a : R) = 0) (hs : d < S.card) :
    c * (K.factorial : R) ^ d = 0 := by
  induction d generalizing S p c with
  | zero =>
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hs
    simpa [hp.natDegree_eq_zero.mp hd] using roots a ha
  | succ d ih =>
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    let a := S.min' hS
    have ha : a ∈ S := S.min'_mem hS
    let q := p /ₘ (X - C (a : R))
    have hq : q.Monic := by
      show (p /ₘ (X - C (a : R))).leadingCoeff = 1
      rw [leadingCoeff_divByMonic_of_monic (monic_X_sub_C (a : R)) ?_, hp.leadingCoeff]
      rw [degree_X_sub_C, degree_eq_natDegree hp.ne_zero, hd]
      exact_mod_cast Nat.succ_pos d
    have hqd : q.natDegree = d := by
      unfold q
      rw [natDegree_divByMonic p (monic_X_sub_C (a : R)),
        natDegree_X_sub_C, hd, Nat.succ_sub_one]
    rw [pow_succ', ← mul_assoc]
    refine ih (S.erase a) (fun x hx y hy => span x (Finset.mem_erase.mp hx).2 y
      (Finset.mem_erase.mp hy).2) q hq hqd (c * K.factorial) ?_ ?_
    · intro b hb
      obtain ⟨hne, hbS⟩ := Finset.mem_erase.mp hb
      have hab : a ≤ b := S.min'_le b hbS
      obtain ⟨k, hk⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt (lt_of_le_of_ne hab hne.symm))
        (Nat.sub_le_iff_le_add'.mpr (span b hbS a ha))
      have hcast : (K.factorial : R) = ((b : R) - a) * k := by
        rw [hk, Nat.cast_mul, Nat.cast_sub hab]
      have hdiv : p.eval (a : R) + ((b : R) - a) * q.eval (b : R) = p.eval (b : R) := by
        have he := modByMonic_add_div p (X - C (a : R))
        rw [modByMonic_X_sub_C_eq_C_eval] at he
        have hev := congrArg (eval (b : R)) he
        rw [eval_add, eval_C, eval_mul, eval_sub, eval_X, eval_C] at hev
        exact hev
      have hz := roots b hbS
      rw [← hdiv, mul_add, roots a ha, zero_add] at hz
      rw [hcast]
      calc
        _ = c * (((b : R) - a) * q.eval (b : R)) * k := by ac_rfl
        _ = 0 := by rw [hz, zero_mul]
    · rw [Finset.card_erase_of_mem ha]
      omega

open Polynomial in
private theorem sp_roots {t K m : ℕ} (hm : 1 < m) (gt : (K.factorial)^m < t)
    (S : Finset ℕ) (span : ∀ a ∈ S, ∀ b ∈ S, a ≤ b + K)
    (roots : ∀ a ∈ S, a^m + m*a ≡ m+1 [MOD t]) : S.card ≤ m := by
  have hpos := pow_pos (Nat.factorial_pos K) m
  have : Nontrivial (ZMod t) := ZMod.nontrivial_iff.mpr (by omega)
  let r : Polynomial (ZMod t) := C (m : ZMod t) * X - C ((m + 1 : ℕ) : ZMod t)
  have hr : r.natDegree < m := by
    apply lt_of_le_of_lt _ hm
    exact (natDegree_sub_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans_eq natDegree_X) (by rw [natDegree_C]; exact Nat.zero_le _))
  have hp : (X ^ m + r).Monic :=
    monic_X_pow_add (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr hr))
  have hd : (X ^ m + r).natDegree = m := by
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    rwa [natDegree_X_pow]
  have hz : ∀ a ∈ S, (1 : ZMod t) * (X ^ m + r).eval (a : ZMod t) = 0 := by
    intro a ha
    simpa only [one_mul, eval_add, eval_pow, eval_X, r, eval_sub, eval_C, eval_mul,
      ← add_sub_assoc, sub_eq_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using
      (ZMod.natCast_eq_natCast_iff _ _ t).mpr (roots a ha)
  by_contra! hs
  have h := sp_annihilate S span _ hp hd 1 hz hs
  rw [one_mul, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff] at h
  exact gt.not_ge (Nat.le_of_dvd hpos h)
private def ms_hit (p n : ℕ) : ℝ := if p ∣ n then 1 else 0

private theorem ms_hits (N p : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ms_hit p n = ((N / p : ℕ) : ℝ) := by
  have hs : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico, Nat.lt_succ_iff]
  rw [hs, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [ms_hit, Nat.add_comm 1, Finset.sum_boole, Nat.card_multiples]

private theorem ms_pair (N p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    ∑ n ∈ Finset.Icc 1 N, ms_hit p n * ms_hit q n ≤
      N * ((1 : ℝ) / p) * (1 / q) + (if p = q then N * ((1 : ℝ) / p) else 0) := by
  by_cases h : p = q
  · subst q
    have hsq (n : ℕ) : ms_hit p n * ms_hit p n = ms_hit p n := by
      unfold ms_hit
      split <;> simp
    simp only [hsq, ms_hits, if_true]
    apply le_add_of_nonneg_of_le (by positivity)
    rw [← mul_div_assoc, mul_one]
    exact Nat.cast_div_le
  · have hc := (Nat.coprime_primes hp hq).2 h
    have hmul (n : ℕ) : ms_hit p n * ms_hit q n = ms_hit (p * q) n := by
      have hd : p * q ∣ n ↔ p ∣ n ∧ q ∣ n :=
        ⟨fun ha => ⟨dvd_trans (dvd_mul_right p q) ha, dvd_trans (dvd_mul_left q p) ha⟩,
         fun ha => hc.mul_dvd_of_dvd_of_dvd ha.1 ha.2⟩
      by_cases hpn : p ∣ n <;> simp [ms_hit, hd, hpn]
    simp only [hmul, ms_hits, if_neg h, add_zero]
    apply Nat.cast_div_le.trans
    rw [Nat.cast_mul, ← mul_div_assoc, mul_one, ← mul_div_assoc, mul_one, div_mul_eq_div_div]

private theorem ms_second (T : Finset ℕ) (N : ℕ) (pr : ∀ p ∈ T, Nat.Prime p) :
    let H := ∑ p ∈ T, (1 : ℝ) / p
    ∑ n ∈ Finset.Icc 1 N, (∑ p ∈ T, ms_hit p n) ^ 2 ≤ N * H * H + N * H := by
  intro H
  calc
    _ = ∑ p ∈ T, ∑ q ∈ T, ∑ n ∈ Finset.Icc 1 N, ms_hit p n * ms_hit q n := by
      simp only [sq, Finset.sum_mul]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ p ∈ T, (N * ((1 : ℝ) / p) * H + N * ((1 : ℝ) / p)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      calc
        _ ≤ ∑ q ∈ T, (N * ((1 : ℝ) / p) * (1 / q) +
            (if p = q then N * ((1 : ℝ) / p) else 0)) :=
          Finset.sum_le_sum fun q hq => ms_pair N p q (pr p hp) (pr q hq)
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hp, ← Finset.mul_sum]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

private theorem ms_variance (T : Finset ℕ) (N : ℕ) (pr : ∀ p ∈ T, Nat.Prime p)
    (big : 2 * T.card ≤ N) :
    let H := ∑ p ∈ T, (1 : ℝ) / p
    ∑ n ∈ Finset.Icc 1 N, ((∑ p ∈ T, ms_hit p n) - H) ^ 2 ≤ 2 * N * H := by
  intro H
  let w (n : ℕ) := ∑ p ∈ T, ms_hit p n
  have hH : 0 ≤ H := by unfold H; positivity
  have hmean : N * H ≤ (∑ n ∈ Finset.Icc 1 N, w n) + T.card := by
    unfold H w
    rw [Finset.mul_sum, Finset.sum_comm]
    calc
      _ ≤ ∑ p ∈ T, ((∑ n ∈ Finset.Icc 1 N, ms_hit p n) + 1) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpos := (pr p hp).pos
        rw [ms_hits, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), mul_comm _ (p : ℝ)]
        exact_mod_cast (Nat.lt_mul_div_succ N hpos).le
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsecond : ∑ n ∈ Finset.Icc 1 N, w n ^ 2 ≤ N * H * H + N * H :=
    ms_second T N pr
  calc
    _ = (∑ n ∈ Finset.Icc 1 N, w n ^ 2) - 2 * H * (∑ n ∈ Finset.Icc 1 N, w n) + N * H ^ 2 := by
      change (∑ n ∈ Finset.Icc 1 N, (w n - H) ^ 2) = _
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    _ ≤ _ := by
      have hb : 2 * (T.card : ℝ) ≤ N := by exact_mod_cast big
      linarith only [hsecond, mul_le_mul_of_nonneg_left hmean (show 0 ≤ 2 * H by positivity),
        mul_le_mul_of_nonneg_right hb hH]

private theorem ms_density (T : Finset ℕ) (N : ℕ) (pr : ∀ p ∈ T, Nat.Prime p)
    (big : 2 * T.card ≤ N) (E : Finset ℕ) (sub : E ⊆ Finset.Icc 1 N) :
    let H := ∑ p ∈ T, (1 : ℝ) / p
    (E.card : ℝ) * H ^ 2 ≤ 4 * N * H + 2 * H * ∑ p ∈ T, ((E.filter (fun n => p ∣ n)).card : ℝ) := by
  intro H
  let w (n : ℕ) := ∑ p ∈ T, ms_hit p n
  have hv : ∑ n ∈ E, (w n - H) ^ 2 ≤ 4 * N * H := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _).trans
    apply (ms_variance T N pr big).trans
    have hH : 0 ≤ H := by unfold H; positivity
    change 2 * (N : ℝ) * H ≤ _
    gcongr
    norm_num
  have hw : ∑ n ∈ E, w n = ∑ p ∈ T, ((E.filter (fun n => p ∣ n)).card : ℝ) := by
    unfold w ms_hit
    rw [Finset.sum_comm]
    simp only [Finset.sum_boole]
  calc
    _ = ∑ _n ∈ E, H ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ E, ((w n - H) ^ 2 + 2 * H * w n) := by
      refine Finset.sum_le_sum fun n _ => ?_
      linarith only [sq_nonneg (w n)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw]
      exact add_le_add_left hv _

private lemma one_fiber {E T : Finset ℕ} {N m K p : ℕ} (hm : 1 < m)
    (ok : ∀ n ∈ E, Admissible T m n) (sub : E ⊆ Finset.Icc 1 N)
    (mem : p ∈ T) (pr : p.Prime) (odd : 2 < p) (kp : 0 < K)
    (gt : K.factorial^m < orderTwo p) :
    (E.filter (fun n => p ∣ n)).card ≤ m * (N / p / K + 1) := by
  let F := E.filter (fun n => p ∣ n)
  let U := F.image (fun n => n/p)
  have inj : Set.InjOn (fun n => n/p) (↑F : Set ℕ) := by
    intro a ha b hb e
    have u := congrArg (fun z => z*p) e
    change a/p*p = b/p*p at u
    rwa [Nat.div_mul_cancel (Finset.mem_filter.mp ha).2,
      Nat.div_mul_cancel (Finset.mem_filter.mp hb).2] at u
  have image : F.card = U.card := (Finset.card_image_of_injOn inj).symm
  have test : ∀ u ∈ U, u^m+m*u ≡ m+1 [MOD orderTwo p] := by
    intro u h
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨e,pn⟩ := Finset.mem_filter.mp hn
    have one := (Nat.modEq_iff_dvd' pr.one_lt.le).mpr (test_order_bounds pr odd).1
    have eq : n/p ≡ n [MOD orderTwo p] := by
      simpa only [mul_one,Nat.div_mul_cancel pn] using one.mul_left (n/p)
    exact ((eq.pow m).add (eq.mul_left m)).trans (ok n e p mem pn)
  change F.card ≤ _
  rw [image, ← Finset.card_range (N/p/K+1)]
  apply Finset.card_le_mul_card_image_of_maps_to (f := fun u => u/K)
  · intro u h
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp h
    have le := (Finset.mem_Icc.mp (sub (Finset.mem_filter.mp hn).1)).2
    exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr
      (Nat.div_le_div_right (Nat.div_le_div_right le)))
  intro v _
  refine sp_roots hm gt _ ?_ (fun u h => test u (Finset.mem_filter.mp h).1)
  intro a ha b hb
  have l := Nat.div_add_mod a K
  have r := Nat.div_add_mod b K
  rw [(Finset.mem_filter.mp ha).2] at l
  rw [(Finset.mem_filter.mp hb).2] at r
  have := Nat.mod_lt a kp
  omega

private lemma incidence_sum {E T : Finset ℕ} {N m K : ℕ} (hm : 1 < m)
    (ok : ∀ n ∈ E, Admissible T m n) (sub : E ⊆ Finset.Icc 1 N) (kp : 0 < K)
    (hT : ∀ p ∈ T, Nat.Prime p ∧ 2 < p ∧ K.factorial^m < orderTwo p ∧ p*K ≤ N) :
    (∑ p ∈ T, ((E.filter (fun n => p ∣ n)).card:ℝ))*K ≤
      2*m*N * ∑ p ∈ T, (1:ℝ)/p := by
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p mem
  obtain ⟨pr,odd,gt,le⟩ := hT p mem
  have b := one_fiber hm ok sub mem pr odd kp gt
  have d : N/p/K*(p*K) ≤ N := by rw [Nat.div_div_eq_div_mul];exact Nat.div_mul_le_self _ _
  have c : (E.filter (fun n => p ∣ n)).card*K*p ≤ 2*m*N := by
    calc
      _ ≤ m*(N/p/K+1)*K*p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ b)
      _ = m*(N/p/K*(p*K) + p*K) := by ring
      _ ≤ m*(N+N) := Nat.mul_le_mul_left m (Nat.add_le_add d le)
      _ = _ := by ring
  rw [← mul_div_assoc,mul_one]
  exact (le_div_iff₀ (by exact_mod_cast pr.pos : (0:ℝ) < p)).mpr (by exact_mod_cast c)


private lemma sieve_bound {E T : Finset ℕ} {N m K J : ℕ} (hm : 1 < m)
    (ok : ∀ n ∈ E, Admissible T m n) (sub : E ⊆ Finset.Icc 1 N)
    (many : 2*T.card ≤ N) (jp : 0 < J) (width : 8*m*J ≤ K)
    (mass : 8*(J:ℝ) < ∑ p ∈ T, (1:ℝ)/p)
    (hT : ∀ p ∈ T, Nat.Prime p ∧ 2 < p ∧ K.factorial^m < orderTwo p ∧ p*K ≤ N) :
    E.card * J ≤ N := by
  let H := ∑ p ∈ T, (1:ℝ)/p
  let F := ∑ p ∈ T, ((E.filter (fun n => p ∣ n)).card:ℝ)
  have kp : 0 < K := lt_of_lt_of_le (by positivity) width
  have h : 0 < H := lt_trans (by positivity) mass
  have v : (E.card:ℝ)*H^2 ≤ 4*N*H + 2*H*F := ms_density T N (fun p hp => (hT p hp).1) many E sub
  have w : F*(8*m*J) ≤ 2*m*N*H :=
    le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast width : 8*(m:ℝ)*J ≤ K)
      (by unfold F;positivity)) (incidence_sum hm ok sub kp hT)
  have small : (4:ℝ)*J*F ≤ N*H := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2*m)
    linarith only [w]
  have bound : (E.card:ℝ)*J ≤ N := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos h)
    change 8*(J:ℝ) < H at mass
    linarith only [mul_le_mul_of_nonneg_right v (Nat.cast_nonneg (α := ℝ) J),
      mul_le_mul_of_nonneg_right small h.le,
      mul_le_mul_of_nonneg_right mass.le (show 0 ≤ (N:ℝ)*H by positivity)]
  exact_mod_cast bound

-- Arbitrarily sparse periodic covers, even for the union of the input
-- sets for any finite range of exponents. In particular the upper Banach
-- density vanishes. The period can be huge; no rate in the input is used.
private theorem sparse_inputs (M J : ℕ) (jp : 0 < J) :
    ∃ L : ℕ, 0 < L ∧ ∃ U : Finset ℕ, U ⊆ Finset.Icc 1 L ∧ U.card * J ≤ L ∧
      ∀ m n P : ℕ, 1 < m → m ≤ M → 0 < n → (m+1)*P = n^m+m*n →
        IsBaseTwoFermatPseudoprime P → (n-1)%L+1 ∈ U := by
  classical
  let D := (M+1)*J
  let K := 8*(M+1)*D
  have dp : 0 < D := by unfold D;positivity
  have kp : 0 < K := by unfold K;positivity
  obtain ⟨T,ht,mass⟩ := large_mass (M+2+2^(K.factorial^M)) (8*D)
  have t : ∀ p ∈ T, Nat.Prime p ∧ M+2 < p ∧ K.factorial^M < orderTwo p := by
    intro p h
    obtain ⟨pr,b⟩ := ht p h
    have above : M+2 < p := lt_of_le_of_lt (Nat.le_add_right _ _) b
    have z := (test_order_bounds pr (by omega)).2
    refine ⟨pr,above,?_⟩
    by_contra! le
    have x := Nat.pow_le_pow_right (by decide : 0 < 2) le
    omega
  let f := fun p => p*orderTwo p*K
  let L := (2*T.card+1) * ∏ p ∈ T, f p
  have fp : ∀ p ∈ T, 0 < f p := by
    intro p h
    obtain ⟨pr,_,gt⟩ := t p h
    exact Nat.mul_pos (Nat.mul_pos pr.pos (by omega)) kp
  have lp : 0 < L := Nat.mul_pos (Nat.succ_pos _) (Finset.prod_pos fp)
  have dl : ∀ p ∈ T, f p ∣ L := fun p h => dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem f h) _
  have many : 2*T.card ≤ L := (Nat.le_succ _).trans (Nat.le_of_dvd lp (Nat.dvd_mul_right _ _))
  let V := fun m => (Finset.Icc 1 L).filter (Admissible T m)
  let I := Finset.Icc 2 M
  have bound : ∀ m ∈ I, (V m).card*D ≤ L := by
    intro m h
    obtain ⟨hm,le⟩ := Finset.mem_Icc.mp h
    refine sieve_bound (m := m) (K := K) hm (fun n a => (Finset.mem_filter.mp a).2)
      (Finset.filter_subset _ _) many dp (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (le.trans (Nat.le_succ M)))) mass ?_
    intro p hp
    obtain ⟨pr,b,gt⟩ := t p hp
    refine ⟨pr,by omega,(Nat.pow_le_pow_right (Nat.factorial_pos K) le).trans_lt gt,?_⟩
    have ord : 0 < orderTwo p := by omega
    exact (Nat.mul_le_mul_right K (Nat.le_mul_of_pos_right p ord)).trans (Nat.le_of_dvd lp (dl p hp))
  refine ⟨L,lp,I.biUnion V,?_,?_,?_⟩
  · intro n h
    obtain ⟨m,_,v⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_filter.mp v).1
  · have count : (I.biUnion V).card * D ≤ (M+1)*L := by
      calc
        _ ≤ (∑ i ∈ I, (V i).card)*D := Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ = ∑ i ∈ I, (V i).card*D := Finset.sum_mul ..
        _ ≤ ∑ _i ∈ I, L := Finset.sum_le_sum bound
        _ = I.card*L := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (by rw [show I = Finset.Icc 2 M from rfl,Nat.card_Icc];omega)
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos M)
    rw [mul_left_comm]
    exact count
  intro m n P hm le pos val hP
  have a : Admissible T m n := necessary hm val hP (fun p h => ⟨(t p h).1, by
    have := (t p h).2.1;omega⟩)
  refine Finset.mem_biUnion.mpr ⟨m,Finset.mem_Icc.mpr ⟨hm,le⟩,Finset.mem_filter.mpr ⟨?_,?_⟩⟩
  · have := Nat.mod_lt (n-1) lp
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · apply periodic_test a (L := L)
    · simpa only [Nat.sub_add_cancel pos] using (Nat.mod_modEq (n-1) L).add_right 1
    · exact fun p h => (Nat.dvd_mul_right _ _).trans (dl p h)

-- Any primitive root works. The index tests below are independent of it.
private def Represents (Q a : ℕ) : Prop :=
  ∃ g : (ZMod Q)ˣ, orderOf g = Q.totient ∧ (g : ZMod Q)^a = 2

private noncomputable def logTwo (Q : ℕ) : ℕ := by
  classical
  exact if h : ∃ a, Represents Q a then Nat.find h else 0

private lemma logTwo_spec {q : ℕ} (hq : q.Prime) (odd : 2 < q) (e : ℕ) :
    Represents (q^e) (logTwo (q^e)) := by
  classical
  have qp := hq.pos
  let _ : NeZero (q^e) := ⟨by positivity⟩
  let _ : IsCyclic (ZMod (q^e))ˣ := ZMod.isCyclic_units_of_prime_pow q hq (by omega) e
  obtain ⟨g,gen⟩ := IsCyclic.exists_monoid_generator (α := (ZMod (q^e))ˣ)
  have o : orderOf g = (q^e).totient := by
    rw [orderOf_eq_card_of_forall_mem_zpowers (g := g) (fun u => ?_),
      Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
    obtain ⟨k,hk⟩ := (Submonoid.mem_powers_iff u g).mp (gen u)
    exact Subgroup.mem_zpowers_iff.mpr ⟨k,by simpa using hk⟩
  have co : Nat.Coprime 2 (q^e) :=
    (Nat.coprime_of_lt_prime (by decide : 2 ≠ 0) odd hq).symm.pow_right e
  obtain ⟨a,ha⟩ := (Submonoid.mem_powers_iff _ g).mp (gen (ZMod.unitOfCoprime 2 co))
  have h : ∃ a, Represents (q^e) a := by
    refine ⟨a,g,o,?_⟩
    rw [← Units.val_pow_eq_pow_val,ha,ZMod.coe_unitOfCoprime];norm_num
  rw [logTwo,dif_pos h]
  exact Nat.find_spec h

private lemma log_test {Q z a : ℕ} (r : Represents Q a) :
    2^z ≡ 1 [MOD Q] ↔ Q.totient ∣ a*z := by
  obtain ⟨g,o,hg⟩ := r
  rw [← ZMod.natCast_eq_natCast_iff,← o,orderOf_dvd_iff_pow_eq_one,pow_mul]
  push_cast
  rw [← hg]
  constructor
  · intro h
    apply Units.ext
    rwa [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,Units.val_one]
  · intro h
    rw [← Units.val_pow_eq_pow_val,← Units.val_pow_eq_pow_val,h,Units.val_one]

private lemma strip_gcd {u z : ℕ} (hu : 0 < u) (a : ℕ) :
    u ∣ a*z ↔ u/(u.gcd z) ∣ a := by
  let d := u.gcd z
  have hd : 0 < d := Nat.gcd_pos_of_pos_left z hu
  have eq : d*(u/d) = u := by rw [mul_comm,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  have ez : d*(z/d) = z := by rw [mul_comm,Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
  change u ∣ a*z ↔ u/d ∣ a
  constructor
  · intro h
    apply (Nat.coprime_div_gcd_div_gcd hd).dvd_of_dvd_mul_right
    rw [← Nat.mul_dvd_mul_iff_left hd,mul_left_comm,ez,eq]
    exact h
  · intro h
    rw [← eq,← ez,mul_left_comm]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_left h _)

private def primary (B q : ℕ) := q ^ B.factorization q

private def rootIndex (n B q : ℕ) :=
  let Q := primary B q
  Q.totient / ((q-1).gcd (n*(B/Q)-1))

private lemma remove_primary {n B q : ℕ} (hn : 0 < n) (hb : 0 < B)
    (h : q ∈ B.primeFactors) :
    (primary B q).totient.gcd (n*B-1) = (q-1).gcd (n*(B / primary B q)-1) := by
  obtain ⟨pr,dv,ne⟩ := Nat.mem_primeFactors.mp h
  have ep := (pr.dvd_iff_one_le_factorization ne).mp dv
  have u := pr.one_lt
  have nb := Nat.mul_pos hn hb
  have co : q.Coprime (n*B-1) :=
    Nat.Coprime.of_dvd_left (dvd_mul_of_dvd_right dv n)
      ((Nat.coprime_self_sub_right nb).mpr (Nat.coprime_one_right _))
  have one : q ≡ 1 [MOD q-1] := ((Nat.modEq_iff_dvd' u.le).mpr (dvd_refl _)).symm
  have e : B ≡ B / primary B q [MOD q-1] := by
    simpa only [primary,Nat.ordProj_mul_ordCompl_eq_self,one_pow,one_mul] using
      (one.pow (B.factorization q)).mul_right (B / primary B q)
  have qd : primary B q ∣ B := (pr.pow_dvd_iff_le_factorization ne).mpr le_rfl
  have bp := Nat.div_pos (Nat.le_of_dvd hb qd) (Nat.pos_of_dvd_of_pos qd hb)
  have a := (e.mul_left n).sub_right (a := 1) nb (Nat.mul_pos hn bp)
  rw [primary,Nat.totient_prime_pow pr ep,(co.pow_left _).gcd_mul_left_cancel,
    Nat.gcd_comm, a.gcd_eq, Nat.gcd_comm]
  rfl

private lemma index_formula {n B q : ℕ} (hn : 0 < n) (hb : 0 < B)
    (h : q ∈ B.primeFactors) :
    0 < rootIndex n B q ∧
    rootIndex n B q * ((q-1).gcd (n*(B / primary B q)-1)) = (primary B q).totient := by
  have qp := (Nat.prime_of_mem_primeFactors h).pos
  have t : 0 < (primary B q).totient := Nat.totient_pos.mpr (pow_pos qp _)
  simp only [rootIndex,← remove_primary hn hb h]
  have d := Nat.gcd_dvd_left (primary B q).totient (n*B-1)
  exact ⟨Nat.div_pos (Nat.le_of_dvd t d) (Nat.pos_of_dvd_of_pos d t),Nat.div_mul_cancel d⟩

private theorem primary_test {n B q : ℕ} (hn : 0 < n) (hb : 0 < B)
    (h : q ∈ B.primeFactors) (odd : 2 < q) :
    2^(n*B-1) ≡ 1 [MOD primary B q] ↔ rootIndex n B q ∣ logTwo (primary B q) := by
  have pr := Nat.prime_of_mem_primeFactors h
  have lg : Represents (primary B q) (logTwo (primary B q)) := logTwo_spec pr odd _
  have tp : 0 < (primary B q).totient := Nat.totient_pos.mpr (pow_pos pr.pos _)
  rw [log_test lg,strip_gcd tp,remove_primary hn hb h]
  rfl

private theorem root_test {n B q : ℕ} (hn : 0 < n) (hb : 0 < B)
    (h : q ∈ B.primeFactors) (odd : 2 < q) :
    2^(n*B-1) ≡ 1 [MOD primary B q] ↔
      ∃ x : (ZMod (primary B q))ˣ, (x : ZMod (primary B q)) ^ rootIndex n B q = 2 := by
  have pr := Nat.prime_of_mem_primeFactors h
  constructor
  · intro H
    obtain ⟨k,eq⟩ := (primary_test hn hb h odd).mp H
    obtain ⟨g,_,hg⟩ : Represents (primary B q) (logTwo (primary B q)) :=
      logTwo_spec pr odd (B.factorization q)
    refine ⟨g^k,?_⟩
    rw [Units.val_pow_eq_pow_val,← pow_mul,mul_comm,← eq]
    exact hg
  · rintro ⟨x,hx⟩
    have qp := pr.pos
    let _ : NeZero (primary B q) := ⟨(pow_pos qp _).ne'⟩
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    obtain ⟨a,ha⟩ := Nat.gcd_dvd_right (primary B q).totient (n*B-1)
    rw [remove_primary hn hb h] at ha
    rw [← hx,← pow_mul,ha,← mul_assoc,(index_formula hn hb h).2,pow_mul,
      ← Units.val_pow_eq_pow_val,ZMod.pow_totient,Units.val_one,one_pow]

-- In this pool only the test at the cofactor remains. We allow both
-- prime inputs (simultaneous) and composite ones (first_band).
private def Input (m n : ℕ) : Prop :=
  let B := cofactor m n
  1 < n ∧ 1 < B ∧ n.Coprime B ∧ (m+1)*(n*B) = n^m+m*n ∧
    2^(n*B-1) ≡ 1 [MOD n] ∧ ∀ q ∈ B.primeFactors, 2 < q

private lemma prime_input {m p W : ℕ} (hm : 1 < m) (h : Chosen m W p) (w : 2 ≤ W) :
    Input m p := by
  obtain ⟨a,b,c,d,f,_⟩ := partial_test hm h
  exact ⟨h.1.one_lt,a,b,c,d,fun q v => w.trans_lt
    (f q (Nat.prime_of_mem_primeFactors v) (Nat.dvd_of_mem_primeFactors v))⟩

private lemma band_input {m n Y : ℕ} {S : Finset ℕ} (b : FirstBand m Y n S) (w : 2 < Y) :
    Input m n ∧ ∀ q ∈ S, rootIndex n (cofactor m n) q = 1 := by
  obtain ⟨u,v,co,e,t,hf,hs⟩ := b
  refine ⟨⟨u,v,co,e,t,fun q h => ?_⟩,fun q h => ?_⟩
  · by_cases lt : q < 2*Y
    · exact w.trans_le (hs q (hf q (Nat.prime_of_mem_primeFactors h)
        (Nat.dvd_of_mem_primeFactors h) lt)).2.1
    omega
  obtain ⟨pr,lo,hi,d,ns,div⟩ := hs q h
  have z := v.ne_zero
  have f : (cofactor m n).factorization q = 1 := by
    rw [pr.pow_dvd_iff_le_factorization z] at ns
    have := (pr.dvd_iff_one_le_factorization z).mp d
    omega
  have mem := Nat.mem_primeFactors.mpr ⟨pr,d,z⟩
  simp only [rootIndex,← remove_primary (by omega : 0 < n) (by omega : 0 < cofactor m n) mem]
  rw [primary,f,pow_one,Nat.totient_prime pr,Nat.gcd_eq_left div]
  exact Nat.div_self (by omega : 0 < q-1)

private theorem cofactor_test {n B : ℕ} (hn : 0 < n) (hb : 0 < B)
    (odd : ∀ q ∈ B.primeFactors, 2 < q) :
    2^(n*B-1) ≡ 1 [MOD B] ↔
    ∀ q ∈ B.primeFactors, rootIndex n B q ∣ logTwo (primary B q) := by
  constructor
  · intro a q h
    apply (primary_test hn hb h (odd q h)).mp
    exact a.of_dvd (((Nat.prime_of_mem_primeFactors h).pow_dvd_iff_le_factorization hb.ne').mpr le_rfl)
  intro f
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd' (Nat.two_pow_pos _),Nat.dvd_iff_prime_pow_dvd_dvd]
  intro q k pr d
  by_cases zero : k = 0
  · rw [zero,pow_zero]; exact one_dvd _
  have h := Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self q zero).trans d,hb.ne'⟩
  have a := (primary_test hn hb h (odd q h)).mpr (f q h)
  exact (pow_dvd_pow q ((pr.pow_dvd_iff_le_factorization hb.ne').mp d)).trans
    ((Nat.modEq_iff_dvd' (Nat.two_pow_pos _)).mp a.symm)

private def evenIndex (k : ℕ) := 2^k.factorization 2

private def oddIndex (k : ℕ) := k / evenIndex k

private lemma split_index {k a : ℕ} (h : 0 < k) :
    k ∣ a ↔ oddIndex k ∣ a ∧ evenIndex k ∣ a := by
  have e : evenIndex k * oddIndex k = k := Nat.ordProj_mul_ordCompl_eq_self k 2
  have c : (evenIndex k).Coprime (oddIndex k) :=
    (Nat.coprime_ordCompl Nat.prime_two h.ne').pow_left _
  constructor
  · intro d
    rw [← e] at d
    exact ⟨(Nat.dvd_mul_left _ _).trans d,(Nat.dvd_mul_right _ _).trans d⟩
  · rintro ⟨b,d⟩
    exact e ▸ c.mul_dvd_of_dvd_of_dvd d b

-- The odd part of the power-residue condition is imposed on the inputs.
-- For the remaining part we use the nonzero frequencies on the cyclic
-- group of order 2^v₂(K). The sum is empty when K is odd.
private noncomputable def off (k a : ℕ) : ℝ :=
  let _ : NeZero (evenIndex k) := ⟨(Nat.two_pow_pos _).ne'⟩
  ∑ j ∈ (Finset.univ : Finset (ZMod (evenIndex k))).erase 0,
    (ZMod.stdAddChar (j * (a : ZMod (evenIndex k)))).re

private lemma dyadic_projector (k a : ℕ) :
    (1 + off k a) * (evenIndex k : ℝ)⁻¹ = if evenIndex k ∣ a then 1 else 0 := by
  have l : 0 < evenIndex k := Nat.two_pow_pos _
  let _ : NeZero (evenIndex k) := ⟨l.ne'⟩
  have h := congrArg Complex.re (AddChar.sum_mulShift (a : ZMod (evenIndex k))
    (ZMod.isPrimitive_stdAddChar _))
  rw [Complex.re_sum,← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod (evenIndex k))),
    zero_mul,AddChar.map_zero_eq_one,Complex.one_re] at h
  simp only [ZMod.natCast_eq_zero_iff,ZMod.card] at h
  unfold off
  rw [h]
  split
  · simp [l.ne']
  · simp

private noncomputable def localOff (n B q : ℕ) :=
  off (rootIndex n B q) (logTwo (primary B q))

private noncomputable def weight (n B : ℕ) : ℝ :=
  ∏ q ∈ B.primeFactors, (evenIndex (rootIndex n B q) : ℝ)⁻¹

private noncomputable def oscillation (n B : ℕ) : ℝ :=
  (∑ T ∈ B.primeFactors.powerset.erase ∅, ∏ q ∈ T, localOff n B q) * weight n B

private def OddPartOK (n B : ℕ) : Prop :=
  ∀ q ∈ B.primeFactors, oddIndex (rootIndex n B q) ∣ logTwo (primary B q)

private lemma expansion {n B : ℕ} (hn : 0 < n) (hb : 0 < B)
    (odd : ∀ q ∈ B.primeFactors, 2 < q) (f : OddPartOK n B) :
    weight n B + oscillation n B = if 2^(n*B-1) ≡ 1 [MOD B] then 1 else 0 := by
  have eq : (∀ q ∈ B.primeFactors, evenIndex (rootIndex n B q) ∣ logTwo (primary B q)) ↔
      2^(n*B-1) ≡ 1 [MOD B] := by
    rw [cofactor_test hn hb odd]
    exact ⟨fun a q h => (split_index (index_formula hn hb h).1).mpr ⟨f q h,a q h⟩,
      fun a q h => ((split_index (index_formula hn hb h).1).mp (a q h)).2⟩
  calc
    _ = (∏ q ∈ B.primeFactors, (1 + localOff n B q)) * weight n B := by
      rw [Finset.prod_one_add,← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _),
        Finset.prod_empty,add_mul,one_mul];rfl
    _ = ∏ q ∈ B.primeFactors, (if evenIndex (rootIndex n B q) ∣ logTwo (primary B q)
          then (1:ℝ) else 0) := by
      unfold weight
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun q _ => dyadic_projector _ _
    _ = _ := by simp only [Finset.prod_ite_zero,eq,Finset.prod_const_one]

private noncomputable def screened (m X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range X).filter fun n => Input m n ∧ OddPartOK n (cofactor m n)

private noncomputable def mass (m X : ℕ) : ℝ :=
  ∑ n ∈ screened m X, weight n (cofactor m n)

private noncomputable def remainderSum (m X : ℕ) : ℝ :=
  ∑ n ∈ screened m X, oscillation n (cofactor m n)

private lemma screen_value {m n X : ℕ} (mem : n ∈ screened m X) :
    weight n (cofactor m n) + oscillation n (cofactor m n) =
      if 2^(n*cofactor m n-1) ≡ 1 [MOD cofactor m n] then 1 else 0 := by
  classical
  obtain ⟨_,⟨a,b,_,_,_,odd⟩,f⟩ := Finset.mem_filter.mp mem
  exact expansion (by omega) (by omega) odd f

private lemma large_count {m X A : ℕ} (gt : (A:ℝ)+1 < mass m X + remainderSum m X) :
    ∃ P : ℕ, (IsBaseTwoFermatPseudoprime P ∧
      ∃ n : ℕ, 0 < n ∧ (m+1)*P = n^m+m*n) ∧ A < P := by
  classical
  let hits := (screened m X).filter (fun n => 2^(n*cofactor m n-1) ≡ 1 [MOD cofactor m n])
  have card : mass m X + remainderSum m X = (hits.card : ℝ) := by
    rw [mass,remainderSum,← Finset.sum_add_distrib]
    calc
      _ = ∑ _n ∈ hits, (1:ℝ) := by
        unfold hits
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl (fun _ h => screen_value h)
      _ = _ := by simp
  have ex : ∃ n ∈ hits, A < n := by
    by_contra! neg
    have u : hits ⊆ Finset.range (A+1) :=
      fun n h => Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (neg n h))
    have t := Finset.card_le_card u
    rw [Finset.card_range] at t
    rw [card] at gt
    exact gt.not_ge (by exact_mod_cast t)
  obtain ⟨n,mem,lt⟩ := ex
  obtain ⟨h,pass⟩ := Finset.mem_filter.mp mem
  obtain ⟨_,⟨a,b,co,e,first,_⟩,_⟩ := Finset.mem_filter.mp h
  have l := Nat.le_mul_of_pos_right n (show 0 < cofactor m n by omega)
  exact ⟨n*cofactor m n,⟨⟨a.trans_le l,Nat.not_prime_mul a.ne' b.ne',
    (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨first,pass⟩⟩,n,by omega,e⟩,lt.trans_le l⟩

-- The 2-adic part of the local test is independent of the multiplicity
-- except through nB. In the class 1 mod 8 we gain one more bit.
private lemma local_height {q n B : ℕ} (hn : 1 < n) (hb : 1 < B)
    (h : q ∈ B.primeFactors) (odd : 2 < q) :
    (rootIndex n B q).factorization 2 =
      (q-1).factorization 2 - (n*B-1).factorization 2 := by
  obtain ⟨pr,dv,ne⟩ := Nat.mem_primeFactors.mp h
  have e := (pr.dvd_iff_one_le_factorization ne).mp dv
  have z : n*B-1 ≠ 0 := by have := Nat.le_mul_of_pos_right n (by omega : 0 < B);omega
  have a : (primary B q).totient ≠ 0 :=
    (Nat.totient_pos.mpr (pow_pos pr.pos (B.factorization q))).ne'
  have no : ¬2 ∣ q^(B.factorization q-1) := fun d =>
    odd.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp (Nat.prime_two.dvd_of_dvd_pow d))
  have v : (primary B q).totient.factorization 2 = (q-1).factorization 2 := by
    rw [primary,Nat.totient_prime_pow pr e,Nat.factorization_mul (pow_pos pr.pos _).ne'
      (by omega),Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd no,zero_add]
  simp only [rootIndex,← remove_primary (by omega : 0 < n) (by omega : 0 < B) h]
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),Finsupp.tsub_apply,
    Nat.factorization_gcd a z,Finsupp.inf_apply,v]
  omega

private lemma even_log {q e : ℕ} (pr : q.Prime) (hi : 2 < q) (ep : 0 < e)
    (mod8 : q % 8 = 1) : 2 ∣ logTwo (q^e) := by
  let _ : Fact q.Prime := ⟨pr⟩
  have co := Nat.coprime_of_lt_prime (by decide : 2 ≠ 0) hi pr
  obtain ⟨x,sq⟩ := (ZMod.exists_sq_eq_two_iff (p := q) (by omega)).mpr (Or.inl mod8)
  have nz : x ≠ 0 := by
    intro z
    have ne : (2:ZMod q) ≠ 0 := by
      have nd : ¬q ∣ 2 := fun d => hi.not_ge (Nat.le_of_dvd (by decide) d)
      simpa using mt (ZMod.natCast_eq_zero_iff 2 q).mp nd
    exact ne (by rw [sq,z,zero_mul])
  let b := (q-1)/2
  let t := b*q^(e-1)
  have eb : 2*b = q-1 := by dsimp [b];omega
  have euler : (q^e).totient = t*2 := by
    rw [Nat.totient_prime_pow pr ep,← eb];dsimp [t];ring
  have tp : 0 < t := by
    have c := Nat.totient_pos.mpr (pow_pos pr.pos e)
    rw [euler] at c;omega
  have a : 2^t ≡ 1 [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    rw [sq,← pow_two,show t = b*q^(e-1) by rfl,pow_mul,← pow_mul x 2 b,eb,
      ZMod.pow_card_sub_one_eq_one nz,one_pow]
  have cp : q.Coprime (2^t+1) := by
    apply pr.coprime_iff_not_dvd.mpr
    exact fun d => hi.not_ge (Nat.le_of_dvd (by decide : 0 < 1+1)
      (((a.add_right 1).dvd_iff (dvd_refl q)).mp d))
  have d := Nat.ModEq.pow_totient (co.symm.pow_right e)
  rw [euler,pow_mul] at d
  have dd := (Nat.modEq_iff_dvd' (Nat.one_le_pow 2 _ (Nat.two_pow_pos t))).mp d.symm
  rw [show (2^t)^2-1=(2^t+1)*(2^t-1) by simpa using Nat.sq_sub_sq (2^t) 1] at dd
  have h := (Nat.modEq_iff_dvd' (Nat.two_pow_pos t)).mpr
    ((cp.pow_left e).dvd_of_dvd_mul_left dd)
  have w := (log_test (logTwo_spec pr hi e)).mp h.symm
  rw [euler,mul_comm _ t,Nat.mul_dvd_mul_iff_left tp] at w
  exact w

-- Only primes above this valuation threshold can still cause a loss.
private def exposed (n B : ℕ) : Finset ℕ := B.primeFactors.filter fun q =>
  (n*B-1).factorization 2 + (if q % 8 = 1 then 1 else 0) < (q-1).factorization 2

private lemma exposed_of_failure {q n B : ℕ} (hn : 1 < n) (hb : 1 < B)
    (h : q ∈ B.primeFactors) (odd : 2 < q)
    (fail : ¬evenIndex (rootIndex n B q) ∣ logTwo (primary B q)) : q ∈ exposed n B := by
  refine Finset.mem_filter.mpr ⟨h,?_⟩
  rw [evenIndex,local_height hn hb h odd] at fail
  by_contra! le
  split at le
  next e =>
    obtain ⟨pr,dv,ne⟩ := Nat.mem_primeFactors.mp h
    apply fail
    apply dvd_trans (pow_dvd_pow 2 (show (q-1).factorization 2 -
      (n*B-1).factorization 2 ≤ 1 by omega))
    rw [pow_one]
    exact even_log pr odd ((pr.dvd_iff_one_le_factorization ne).mp dv) e
  next =>
    rw [Nat.sub_eq_zero_of_le (by omega),pow_zero] at fail
    exact fail (one_dvd _)

private noncomputable def deficit (n B q : ℕ) : ℝ :=
  1 - (1 + localOff n B q) * (evenIndex (rootIndex n B q) : ℝ)⁻¹

private noncomputable def loss (m X : ℕ) : ℝ :=
  ∑ n ∈ screened m X, let B := cofactor m n
    weight n B * ∑ q ∈ exposed n B, deficit n B q

private lemma loss_bound (m X : ℕ) : -remainderSum m X ≤ loss m X := by
  classical
  rw [remainderSum,← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro n mem
  let B := cofactor m n
  change -oscillation n B ≤ weight n B * ∑ q ∈ exposed n B, deficit n B q
  obtain ⟨_,⟨hn,hb,_,_,_,odd⟩,ok⟩ := Finset.mem_filter.mp mem
  change 1 < B at hb
  have nonneg (q : ℕ) (_ : q ∈ exposed n B) : 0 ≤ deficit n B q := by
    unfold deficit localOff
    rw [dyadic_projector]
    split <;> norm_num
  have wp : 0 ≤ weight n B := Finset.prod_nonneg (fun _ _ => by positivity)
  have wl : weight n B ≤ 1 := by
    apply Finset.prod_le_one (fun _ _ => by positivity)
    intro q _
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.two_pow_pos _ : 1 ≤ evenIndex (rootIndex n B q)))
  have eq := expansion (n := n) (B := B) (by omega) (by omega) odd ok
  split at eq
  next =>
    exact (show -oscillation n B ≤ 0 by linarith).trans (mul_nonneg wp (Finset.sum_nonneg nonneg))
  next fail =>
    rw [cofactor_test (by omega : 0 < n) (by omega : 0 < B) odd] at fail
    push Not at fail
    obtain ⟨q,h,bad⟩ := fail
    have no : ¬evenIndex (rootIndex n B q) ∣ logTwo (primary B q) :=
      fun d => bad ((split_index (index_formula (by omega : 0 < n) (by omega : 0 < B) h).1).mpr
        ⟨ok q h,d⟩)
    have ex := exposed_of_failure hn hb h (odd q h) no
    have one : deficit n B q = 1 := by
      unfold deficit localOff
      rw [dyadic_projector,if_neg no,sub_zero]
    have le : 1 ≤ ∑ p ∈ exposed n B, deficit n B p :=
      one.symm.le.trans (Finset.single_le_sum nonneg ex)
    exact (show -oscillation n B ≤ weight n B by linarith).trans (le_mul_of_one_le_right wp le)

/-- Divergence of the total reciprocal dyadic index after imposing only
    the odd parts of the power-residue conditions at the cofactor. -/
def H1 : Prop := ∀ m : ℕ, 3 ≤ m → ∀ Z : ℝ, ∃ X : ℕ, Z < mass m X

/-- A first-moment bound over individual exposed primes. A bounded
    initial loss is allowed. Several failures on one input count separately. -/
def H2 : Prop := ∀ m : ℕ, 3 ≤ m → ∃ c C : ℝ, c < 1 ∧
  ∀ X : ℕ, loss m X ≤ c * mass m X + C

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a216170.main := by
  intro h₁ h₂ m hm
  by_cases small : m = 2
  · subst m; exact cipolla_infinite
  obtain ⟨c,C,lt,bnd⟩ := h₂ m (by omega)
  apply Set.infinite_of_forall_exists_gt
  intro A
  obtain ⟨X,high⟩ := h₁ m (by omega) (((A:ℝ)+1+C)/(1-c))
  rw [div_lt_iff₀ (by linarith : 0 < 1-c)] at high
  exact large_count (m := m) (X := X) (A := A) (by linarith [loss_bound m X,bnd X])


end OMA.R_oeis_a216170_R1
