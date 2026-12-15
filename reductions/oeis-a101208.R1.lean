import OMAStatements.S_oeis_a101208

-- Reduction oeis-a101208.R1 of A101208: positive residual indices of 2.
-- Credit: @para1lel
/-
We work at the pole of the prime Dirichlet series. Splitting completely in
ℚ(ζ_d, 2^(1/d)) has coefficient κ(d), including the correction when 8 divides d.
The Kummer degrees, both directions of this density calculation, the exact
finite exclusion formula and its uniform lower bound are proved below.
See Moree, arXiv:1112.5090, for the near-primitive-root density problem.

Put 4^(u-1) < p ≤ 4^u. By a Brun–Titchmarsh bound and a count of prime
divisors of short Mersenne products the part q > 2^(u-⌊√u⌋) of the sieve
has a convergent reciprocal sum. The two open estimates are on smaller q.
Neither uses d. Together they give the exact Dirichlet density for every d.
The last computation verifies existence for all 1 ≤ d ≤ 10000 without them.
-/
noncomputable section
namespace OMA.R_oeis_a101208_R1

-- Prime-ideal sums adapted from @julianibarz, retaining original source credit below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4bf6e5b29d4083161e47677d25499497c136347c/proofs/mo-115253.lean#L10-L979 (via LTS Wiki)
/-! Prime-ideal Dirichlet sums from the Dedekind zeta pole and Euler product.
Adapted from Chris Birkbeck, Riccardo Brasca and the contributors to
CBirkbeck/chebotarev-density, revision
a00054a0e6bbc394b0e81de750db0cd2efc8bd88, under Apache-2.0.
The Euler product originally comes from flt-regular-bernoulli.
The comparison of rational reduction counts is independent of that source. -/
noncomputable section

open Filter Topology

theorem tendsto_log_one_div_sub_one_atTop :
    Tendsto (fun s : ℝ ↦ Real.log (1 / (s - 1))) (𝓝[>] (1 : ℝ)) atTop := by
  refine Real.tendsto_log_atTop.comp ?_
  have h1 : Tendsto (fun s : ℝ ↦ s - 1) (𝓝[>] (1 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_sub_right 1).tendsto' 1 0 (by ring)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun s hs ↦ by
        simp only [Set.mem_Ioi] at hs ⊢
        linarith)
  simpa only [one_div] using! h1.inv_tendsto_nhdsGT_zero

end
noncomputable section

open NumberField
open scoped Topology nonZeroDivisors

namespace Chebotarev

section NumberFieldEulerProduct

variable (L : Type*) [Field L] [NumberField L]

private abbrev NonzeroIdeal : Type _ := {I : Ideal (𝓞 L) // I ≠ ⊥}

private noncomputable def idealNormMultiplicity (n : ℕ) : ℕ :=
  Nat.card {I : NonzeroIdeal L // Ideal.absNorm I.1 = n}

lemma idealNormMultiplicity_zero : idealNormMultiplicity L 0 = 0 := by
  unfold idealNormMultiplicity
  rw [Nat.card_eq_zero]
  exact Or.inl ⟨fun ⟨⟨I, hI⟩, hnorm⟩ ↦ hI (Ideal.absNorm_eq_zero_iff.mp hnorm)⟩

lemma dedekindZeta_eq_tsum_idealNormMultiplicity {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta L s =
      ∑' n : ℕ, (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s) := by
  unfold NumberField.dedekindZeta LSeries
  refine tsum_congr fun n ↦ ?_
  unfold LSeries.term
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    simp [idealNormMultiplicity_zero, Complex.zero_cpow (neg_ne_zero.mpr hs0)]
  · simp only [hn.ne', ↓reduceIte]
    rw [Complex.cpow_neg, div_eq_mul_inv]
    congr 1
    unfold idealNormMultiplicity
    have hequiv : {I : Ideal (𝓞 L) // Ideal.absNorm I = n} ≃
        {I : NonzeroIdeal L // Ideal.absNorm I.1 = n} := by
      refine {
        toFun := fun ⟨I, hI⟩ ↦ ⟨⟨I, ?_⟩, hI⟩
        invFun := fun ⟨⟨I, _⟩, hI⟩ ↦ ⟨I, hI⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
      intro h
      rw [h, Ideal.absNorm_bot] at hI
      lia
    exact_mod_cast Nat.card_congr hequiv

lemma sum_idealNormMultiplicity_isBigO :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (idealNormMultiplicity L k : ℝ))
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ)) := by
  classical
  have h_finite : ∀ (b : ℕ), {I : NonzeroIdeal L | Ideal.absNorm I.1 = b}.Finite := fun b ↦
    Set.Finite.preimage (f := fun I : NonzeroIdeal L ↦ I.1) (fun _ _ _ _ ↦ Subtype.ext)
      (Ideal.finite_setOf_absNorm_eq (S := 𝓞 L) b)
  have h_sum_card : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, idealNormMultiplicity L k =
      Nat.card {I : NonzeroIdeal L // Ideal.absNorm I.1 ≤ n} := fun n ↦ by
    have key := Finset.card_preimage_eq_sum_card_image_eq (f := fun I : NonzeroIdeal L ↦
      Ideal.absNorm I.1) (s := Finset.Icc 1 n) (fun b _ ↦ h_finite b)
    rw [show ((fun I : NonzeroIdeal L ↦ Ideal.absNorm I.1) ⁻¹' ↑(Finset.Icc 1 n)) =
        {I : NonzeroIdeal L | Ideal.absNorm I.1 ≤ n} by
      ext ⟨I, hI⟩
      simp only [Set.mem_preimage, Finset.coe_Icc, Set.mem_Icc, Set.mem_setOf_eq]
      exact ⟨fun h ↦ h.2, fun h ↦
        ⟨Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hI), h⟩⟩] at key
    exact key.symm
  have h_card_bridge : ∀ n : ℕ,
      Nat.card {I : NonzeroIdeal L // Ideal.absNorm I.1 ≤ n} =
      Nat.card {I : (Ideal (𝓞 L))⁰ // ((Ideal.absNorm I.1 : ℕ) : ℝ) ≤ (n : ℝ)} :=
    fun n ↦ Nat.card_congr
      { toFun := fun ⟨⟨I, hI⟩, hn⟩ ↦
          ⟨⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩, by exact_mod_cast hn⟩
        invFun := fun ⟨⟨I, hI⟩, hn⟩ ↦
          ⟨⟨I, mem_nonZeroDivisors_iff_ne_zero.mp hI⟩, by exact_mod_cast hn⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  refine Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
    (((NumberField.Ideal.tendsto_norm_le_div_atTop₀ L).comp
      tendsto_natCast_atTop_atTop).congr' ?_)
  filter_upwards with n
  simp only [Function.comp_apply, Real.rpow_one]
  rw [← Nat.cast_sum, h_sum_card n, h_card_bridge n]
  push_cast
  rfl

lemma summable_idealNormMultiplicity_mul_cpow_neg {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ ↦ ‖(idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s)‖ := by
  classical
  have h_lss : LSeriesSummable (fun n : ℕ ↦ ((idealNormMultiplicity L n : ℝ) : ℂ)) s :=
    LSeriesSummable_of_sum_norm_bigO_and_nonneg
      (f := fun n ↦ (idealNormMultiplicity L n : ℝ))
      (sum_idealNormMultiplicity_isBigO L) (fun _ ↦ Nat.cast_nonneg _) zero_le_one
      (by exact_mod_cast hs)
  have h_term_eq : LSeries.term (fun n : ℕ ↦ ((idealNormMultiplicity L n : ℝ) : ℂ)) s =
      fun n ↦ (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s) := by
    funext n
    simp only [LSeries.term]
    split_ifs with hn
    · subst hn
      simp [idealNormMultiplicity_zero]
    · simp [Complex.cpow_neg, div_eq_mul_inv]
  exact (h_term_eq ▸ h_lss :
    Summable fun n ↦ (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s)).norm

private noncomputable def insertPiEquiv {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι)
    (ha : a ∉ s) : ({i // i ∈ insert a s} → ℕ) ≃ ℕ × ({i // i ∈ s} → ℕ) :=
  ((Finset.subtypeInsertEquivOption ha).arrowCongr (Equiv.refl ℕ)).trans Equiv.piOptionEquivProd

@[simp] private lemma insertPiEquiv_fst {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι)
    (ha : a ∉ s) (e : {i // i ∈ insert a s} → ℕ) :
    (insertPiEquiv a s ha e).1 = e ⟨a, Finset.mem_insert_self a s⟩ := rfl

@[simp] private lemma insertPiEquiv_snd {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι)
    (ha : a ∉ s) (e : {i // i ∈ insert a s} → ℕ) (i : {i // i ∈ s}) :
    (insertPiEquiv a s ha e).2 i = e ⟨i.1, Finset.mem_insert_of_mem i.2⟩ := rfl

private lemma prodInsertAttach {ι : Type*} [DecidableEq ι] (g : ι → ℂ) (a : ι) (s : Finset ι)
    (ha : a ∉ s) (e : {i // i ∈ insert a s} → ℕ) :
    ∏ i ∈ (insert a s).attach, g i.1 ^ e i =
      g a ^ (insertPiEquiv a s ha e).1 *
        ∏ i ∈ s.attach, g i.1 ^ (insertPiEquiv a s ha e).2 i := by
  rw [insertPiEquiv_fst]
  conv_rhs => rw [show (∏ i ∈ s.attach, g i.1 ^ (insertPiEquiv a s ha e).2 i)
    = ∏ i ∈ s.attach, g i.1 ^ e ⟨i.1, Finset.mem_insert_of_mem i.2⟩ from
    Finset.prod_congr rfl fun i _ ↦ by rw [insertPiEquiv_snd]]
  rw [Finset.attach_insert, Finset.prod_insert, Finset.prod_image]
  · exact fun x _ y _ h ↦ Subtype.ext (Subtype.mk.inj h)
  · simpa only [Finset.mem_image, Finset.mem_attach, Subtype.mk.injEq, true_and,
      Subtype.exists, exists_prop, exists_eq_right] using ha

private lemma finsetGeometricProd_summable_and_hasSum {ι : Type*} (g : ι → ℂ)
    (hg : ∀ i, ‖g i‖ < 1) (s : Finset ι) :
    (Summable fun e : {i // i ∈ s} → ℕ ↦ ‖∏ i ∈ s.attach, g i.1 ^ e i‖) ∧
      HasSum (fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i)
        (∏ i ∈ s, (1 - g i)⁻¹) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    refine ⟨?_, ?_⟩
    · have h1 : (fun e : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ ‖∏ i ∈ Finset.attach ∅, g i.1 ^ e i‖)
          = fun _ ↦ (1 : ℝ) := by
        funext e
        simp [Finset.attach_empty]
      rw [h1]
      exact (hasSum_unique (fun _ : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ (1 : ℝ))).summable
    · have h1 : (fun e : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ ∏ i ∈ Finset.attach ∅, g i.1 ^ e i)
          = fun _ ↦ (1 : ℂ) := by
        funext e
        simp [Finset.attach_empty]
      rw [h1]
      exact hasSum_unique (fun _ : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ (1 : ℂ))
  | insert a s ha ih =>
    obtain ⟨ihsum, ihhas⟩ := ih
    rw [Finset.prod_insert ha]
    have hgeo : HasSum (fun n : ℕ ↦ g a ^ n) (1 - g a)⁻¹ :=
      hasSum_geometric_of_norm_lt_one (hg a)
    have hgeosum : Summable (fun n : ℕ ↦ ‖g a ^ n‖) := by
      simp_rw [norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg _) (hg a)
    have hprodsum : Summable (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
        g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i) :=
      summable_mul_of_summable_norm (f := fun n : ℕ ↦ g a ^ n)
        (g := fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i) hgeosum ihsum
    have hHsum : Summable (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
        ‖g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i‖) :=
      Summable.mul_norm (f := fun n : ℕ ↦ g a ^ n)
        (g := fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i) hgeosum ihsum
    have hHhas : HasSum (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
        g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i) ((1 - g a)⁻¹ * ∏ i ∈ s, (1 - g i)⁻¹) :=
      HasSum.mul (f := fun n : ℕ ↦ g a ^ n)
        (g := fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i) hgeo ihhas hprodsum
    refine ⟨?_, ?_⟩
    · have heq : (fun e : {i // i ∈ insert a s} → ℕ ↦ ‖∏ i ∈ (insert a s).attach, g i.1 ^ e i‖)
          = (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
              ‖g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i‖) ∘ insertPiEquiv a s ha := by
        funext e
        rw [Function.comp_apply, prodInsertAttach g a s ha e]
      rw [heq]
      exact (insertPiEquiv a s ha).summable_iff.mpr hHsum
    · have heq : (fun e : {i // i ∈ insert a s} → ℕ ↦ ∏ i ∈ (insert a s).attach, g i.1 ^ e i)
          = (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
              g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i) ∘ insertPiEquiv a s ha := by
        funext e
        rw [Function.comp_apply, prodInsertAttach g a s ha e]
      rw [heq]
      exact (insertPiEquiv a s ha).hasSum_iff.mpr hHhas

private lemma prod_natCast_cpow {ι : Type*} (S : Finset ι) (m : ι → ℕ) (z : ℂ) :
    (∏ i ∈ S, (m i : ℂ) ^ z) = ((∏ i ∈ S, m i : ℕ) : ℂ) ^ z := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow]

lemma norm_absNorm_cpow_neg_lt_one {s : ℂ} (hs : 1 < s.re)
    (𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
    ‖(Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)‖ < 1 := by
  have hne0 : Ideal.absNorm 𝔭.1 ≠ 0 := fun h ↦ 𝔭.2.2 (Ideal.absNorm_eq_zero_iff.mp h)
  have hne1 : Ideal.absNorm 𝔭.1 ≠ 1 := fun h ↦ 𝔭.2.1.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have h2 : 2 ≤ Ideal.absNorm 𝔭.1 := by lia
  rw [Complex.norm_natCast_cpow_of_pos (by lia), Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast h2.trans_lt' one_lt_two) (by linarith)

theorem absNorm_prod_pow_of_primeIdeal
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (e : S → ℕ) :
    Ideal.absNorm (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭) =
      ∏ 𝔭 ∈ S.attach, Ideal.absNorm 𝔭.1.1 ^ e 𝔭 := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun 𝔭 _ ↦ map_pow Ideal.absNorm 𝔭.1.1 (e 𝔭)

theorem prod_absNorm_cpow_eq_absNorm_prod_pow_cpow {s : ℂ}
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (e : S → ℕ) :
    (∏ 𝔭 ∈ S.attach, (Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-(e 𝔭 : ℂ) * s)) =
      (Ideal.absNorm (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭) : ℂ) ^ (-s) := by
  have hinner : ∀ 𝔭 ∈ S.attach,
      (Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-(e 𝔭 : ℂ) * s) =
        ((Ideal.absNorm 𝔭.1.1 ^ e 𝔭 : ℕ) : ℂ) ^ (-s) := fun 𝔭 _ ↦ by
    rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul]
    ring_nf
  rw [Finset.prod_congr rfl hinner, prod_natCast_cpow, absNorm_prod_pow_of_primeIdeal]

private instance instFiniteAbsNormFiber (n : ℕ) :
    Finite {I : NonzeroIdeal L // Ideal.absNorm I.1 = n} :=
  Set.Finite.to_subtype <| Set.Finite.of_finite_image (f := fun I : NonzeroIdeal L ↦ I.1)
    ((Ideal.finite_setOf_absNorm_eq (S := 𝓞 L) n).subset (by rintro _ ⟨⟨I, _⟩, rfl, rfl⟩; rfl))
    (fun _ _ _ _ ↦ Subtype.ext)

private lemma tsum_absNormFiber {M : Type*} [AddCommGroup M] [TopologicalSpace M] [T2Space M]
    [IsTopologicalAddGroup M] (n : ℕ) (g : ℕ → M) :
    (∑' y : {I : NonzeroIdeal L // Ideal.absNorm I.1 = n}, g (Ideal.absNorm y.1.1))
      = idealNormMultiplicity L n • g n :=
  (tsum_congr fun y : {I : NonzeroIdeal L // Ideal.absNorm I.1 = n} ↦ by rw [y.2]).trans
    (tsum_const (g n))

theorem hasSum_nonzeroIdeal_absNorm_cpow {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : NonzeroIdeal L ↦ (Ideal.absNorm I.1 : ℂ) ^ (-s))
      (NumberField.dedekindZeta L s) := by
  classical
  set e := Equiv.sigmaFiberEquiv (fun I : NonzeroIdeal L ↦ Ideal.absNorm I.1)
  have hval : ∀ n : ℕ, (∑' y : {I : NonzeroIdeal L // Ideal.absNorm I.1 = n},
      (Ideal.absNorm (y.1).1 : ℂ) ^ (-s)) = (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s) :=
    fun n ↦ by rw [tsum_absNormFiber L n fun k ↦ (k : ℂ) ^ (-s), nsmul_eq_mul]
  have hnorm : ∀ n : ℕ, (∑' y : {I : NonzeroIdeal L // Ideal.absNorm I.1 = n},
      ‖(Ideal.absNorm (y.1).1 : ℂ) ^ (-s)‖) = ‖(idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s)‖ :=
    fun n ↦ by
      rw [tsum_absNormFiber L n fun k ↦ ‖(k : ℂ) ^ (-s)‖, nsmul_eq_mul, norm_mul,
        Complex.norm_natCast]
  have hsummable : Summable fun I : NonzeroIdeal L ↦ ‖(Ideal.absNorm I.1 : ℂ) ^ (-s)‖ := by
    rw [← e.summable_iff]
    refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun _ ↦ Summable.of_finite, ?_⟩
    exact (summable_idealNormMultiplicity_mul_cpow_neg L hs).congr fun n ↦ (hnorm n).symm
  have hsummable_sigma : Summable fun p : Σ n, {I : NonzeroIdeal L // Ideal.absNorm I.1 = n} ↦
      (Ideal.absNorm (e p).1 : ℂ) ^ (-s) :=
    (e.summable_iff (f := fun I : NonzeroIdeal L ↦ (Ideal.absNorm I.1 : ℂ) ^ (-s))).mpr
      hsummable.of_norm
  have hval_sum : (∑' I : NonzeroIdeal L, (Ideal.absNorm I.1 : ℂ) ^ (-s))
      = NumberField.dedekindZeta L s := by
    rw [dedekindZeta_eq_tsum_idealNormMultiplicity L hs,
      ← e.tsum_eq (fun I ↦ (Ideal.absNorm I.1 : ℂ) ^ (-s)), hsummable_sigma.tsum_sigma]
    exact tsum_congr hval
  exact hval_sum ▸ hsummable.of_norm.hasSum

open UniqueFactorizationMonoid in

private theorem factorization_primePow_apply
    (𝔭 𝔮 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (n : ℕ) :
    factorization (𝔭.1 ^ n) 𝔮.1 = if 𝔮 = 𝔭 then n else 0 := by
  rw [factorization_pow, Finsupp.smul_apply, smul_eq_mul, factorization_eq_count,
    normalizedFactors_irreducible (Ideal.prime_of_isPrime 𝔭.2.2 𝔭.2.1).irreducible,
    normalize_eq, Multiset.count_singleton]
  split_ifs <;> simp_all [Subtype.ext_iff]

open UniqueFactorizationMonoid in

private theorem factorization_prod_primePow_apply
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (e : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℕ)
    (𝔮 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
    factorization (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭.1) 𝔮.1 =
      ∑ 𝔭 ∈ S.attach, factorization (𝔭.1.1 ^ e 𝔭.1) 𝔮.1 := by
  classical
  induction S using Finset.induction with
  | empty => rw [Finset.attach_empty, Finset.prod_empty, Finset.sum_empty, factorization_one,
      Finsupp.coe_zero, Pi.zero_apply]
  | insert a s ha ih =>
    rw [Finset.attach_insert, Finset.prod_insert, Finset.sum_insert,
      factorization_mul (pow_ne_zero _ a.2.2)
        (Finset.prod_ne_zero_iff.mpr (fun 𝔭 _ ↦ pow_ne_zero _ 𝔭.1.2.2)), Finsupp.add_apply,
      Finset.prod_image (fun x _ y _ h ↦ Subtype.ext (by simpa using h)),
      Finset.sum_image (fun x _ y _ h ↦ Subtype.ext (by simpa using h)), ih] <;>
    · rw [Finset.mem_image]
      rintro ⟨x, -, hx⟩
      exact ha ((Subtype.mk.inj hx) ▸ x.2)

open UniqueFactorizationMonoid in

private theorem factorization_prod_primePow_eq
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (e : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℕ)
    (𝔮 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
    factorization (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭.1) 𝔮.1 = if 𝔮 ∈ S then e 𝔮 else 0 := by
  classical
  rw [factorization_prod_primePow_apply L S e 𝔮]
  simp_rw [factorization_primePow_apply L]
  by_cases h𝔮 : 𝔮 ∈ S
  · rw [if_pos h𝔮, Finset.sum_eq_single (⟨𝔮, h𝔮⟩ : {x // x ∈ S})]
    · rw [if_pos rfl]
    · rintro b _ hb
      rw [if_neg (fun h ↦ hb (Subtype.ext h.symm))]
    · exact fun h ↦ absurd (Finset.mem_attach S _) h
  · rw [if_neg h𝔮, Finset.sum_eq_zero]
    rintro ⟨b, hb⟩ -
    rw [if_neg (fun h : 𝔮 = b ↦ h𝔮 (h.symm ▸ hb))]

open UniqueFactorizationMonoid in

private noncomputable def primeFactorsOf (𝔞 : NonzeroIdeal L) :
    Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} :=
  (normalizedFactors 𝔞.1).toFinset.attach.map
    (⟨fun p : {x // x ∈ (normalizedFactors 𝔞.1).toFinset} ↦ (⟨p.1, by
        have hp := p.2
        rw [Multiset.mem_toFinset] at hp
        exact ⟨Ideal.isPrime_of_prime (prime_of_normalized_factor p.1 hp),
          (prime_of_normalized_factor p.1 hp).ne_zero⟩⟩ :
        {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}),
      fun a b h ↦ Subtype.ext (congrArg
        (fun x : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦ (x : Ideal (𝓞 L))) h)⟩ :
      {x // x ∈ (normalizedFactors 𝔞.1).toFinset} ↪ {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})

open UniqueFactorizationMonoid in

private theorem mem_primeFactorsOf (𝔞 : NonzeroIdeal L) (p : Ideal (𝓞 L))
    (hp : p ∈ normalizedFactors 𝔞.1) :
    ∃ 𝔭 ∈ primeFactorsOf L 𝔞, 𝔭.1 = p := by
  refine ⟨⟨p, ⟨Ideal.isPrime_of_prime (prime_of_normalized_factor p hp),
      (prime_of_normalized_factor p hp).ne_zero⟩⟩, ?_, rfl⟩
  rw [primeFactorsOf, Finset.mem_map]
  exact ⟨⟨p, by rwa [Multiset.mem_toFinset]⟩, Finset.mem_attach _ _, rfl⟩

open UniqueFactorizationMonoid in
private theorem factorization_idealOfExp_eq
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (f : S →₀ ℕ) (𝔮 : S) :
    factorization (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ f 𝔭) 𝔮.1.1 = f 𝔮 := by
  classical
  have hprod : (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ (fun q ↦ if h : q ∈ S then f ⟨q, h⟩ else 0) 𝔭.1)
      = ∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ f 𝔭 :=
    Finset.prod_congr rfl fun 𝔭 _ ↦ by simp only [dif_pos 𝔭.2]
  rw [← hprod, factorization_prod_primePow_eq L S
    (fun q ↦ if h : q ∈ S then f ⟨q, h⟩ else 0) 𝔮.1, if_pos 𝔮.2, dif_pos 𝔮.2]

open UniqueFactorizationMonoid in
private theorem prod_primePow_count_eq (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (𝔞 : NonzeroIdeal L) (hsupp : ∀ p ∈ normalizedFactors 𝔞.1, ∃ 𝔭 ∈ S, 𝔭.1 = p) :
    (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ (normalizedFactors 𝔞.1).count 𝔭.1.1) = 𝔞.1 := by
  classical
  rw [show (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ (normalizedFactors 𝔞.1).count 𝔭.1.1)
      = ∏ p ∈ S.image (fun 𝔭 ↦ 𝔭.1), p ^ (normalizedFactors 𝔞.1).count p by
    rw [Finset.prod_image (fun x _ y _ h ↦ Subtype.ext h), ← Finset.prod_attach S
      (fun p ↦ p.1 ^ (normalizedFactors 𝔞.1).count p.1)]]
  rw [← Finset.prod_subset (s₁ := (normalizedFactors 𝔞.1).toFinset)
    (s₂ := S.image (fun 𝔭 ↦ 𝔭.1))
    (fun p hp ↦ by
      rw [Multiset.mem_toFinset] at hp
      obtain ⟨𝔭, h𝔭S, rfl⟩ := hsupp p hp
      exact Finset.mem_image.mpr ⟨𝔭, h𝔭S, rfl⟩)
    (fun p _ hp ↦ by
      rw [Multiset.mem_toFinset] at hp
      rw [Multiset.count_eq_zero_of_notMem hp, pow_zero])]
  conv_rhs => rw [← finprod_pow_count_eq_of_subsingleton_units 𝔞.2]
  exact (finprod_eq_finsetProd_of_mulSupport_subset _ (by
    intro p hp
    simp only [Function.mem_mulSupport] at hp
    rw [Finset.mem_coe, Multiset.mem_toFinset]
    by_contra hc
    rw [Multiset.count_eq_zero_of_notMem hc, pow_zero] at hp
    exact hp rfl)).symm

omit [NumberField L] in

private theorem weight_prod_primePow (w : Ideal (𝓞 L) → ℂ) (hw_one : w ⊤ = 1)
    (hw_mul : ∀ {𝔞 𝔟 : Ideal (𝓞 L)}, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → w (𝔞 * 𝔟) = w 𝔞 * w 𝔟)
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (e : S → ℕ) :
    w (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭) = ∏ 𝔭 ∈ S.attach, (w 𝔭.1.1) ^ e 𝔭 := by
  classical
  have wpow : ∀ (𝔭 : Ideal (𝓞 L)) (_ : 𝔭 ≠ ⊥) (k : ℕ), w (𝔭 ^ k) = (w 𝔭) ^ k := by
    intro 𝔭 h𝔭 k
    induction k with
    | zero => simpa using hw_one
    | succ n ih => rw [pow_succ, hw_mul (pow_ne_zero _ h𝔭) h𝔭, ih, pow_succ]
  have key : ∀ T : Finset S, w (∏ 𝔭 ∈ T, 𝔭.1.1 ^ e 𝔭) = ∏ 𝔭 ∈ T, (w 𝔭.1.1) ^ e 𝔭 := by
    intro T
    induction T using Finset.induction with
    | empty => simpa using hw_one
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        hw_mul (pow_ne_zero _ a.1.2.2)
          (Finset.prod_ne_zero_iff.mpr (fun 𝔭 _ ↦ pow_ne_zero _ 𝔭.1.2.2)),
        wpow a.1.1 a.1.2.2, ih]
  exact key S.attach

private theorem weighted_prod_eulerFactor_eq_tsum {s : ℂ} (hs : 1 < s.re)
    (w : Ideal (𝓞 L) → ℂ) (hw_one : w ⊤ = 1)
    (hw_mul : ∀ {𝔞 𝔟 : Ideal (𝓞 L)}, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → w (𝔞 * 𝔟) = w 𝔞 * w 𝔟)
    (hw_norm : ∀ 𝔞, ‖w 𝔞‖ ≤ 1)
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (idealOfExp : (S →₀ ℕ) → NonzeroIdeal L)
    (hidealOfExp : ∀ e : S →₀ ℕ,
      (idealOfExp e).1 = ∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭)
    (hinj : Function.Injective idealOfExp) :
    (∏ 𝔭 ∈ S, (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹)
      = ∑' 𝔞 : Set.range idealOfExp,
          w 𝔞.1.1 * (Ideal.absNorm 𝔞.1.1 : ℂ) ^ (-s) := by
  classical
  have hg : ∀ 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      ‖w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)‖ < 1 := fun 𝔭 ↦
    ((norm_mul_le_of_le (hw_norm _) le_rfl).trans_eq (one_mul _)).trans_lt
      (norm_absNorm_cpow_neg_lt_one L hs 𝔭)
  have hHS := (finsetGeometricProd_summable_and_hasSum
    (fun 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)) hg S).2
  have hsummand : ∀ e : S →₀ ℕ,
      (∏ 𝔭 ∈ S.attach, (w 𝔭.1.1 * (Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-s)) ^ e 𝔭)
        = w (idealOfExp e).1 * (Ideal.absNorm (idealOfExp e).1 : ℂ) ^ (-s) := fun e ↦ by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib,
      show (∏ 𝔭 ∈ S.attach, ((Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-s)) ^ e 𝔭)
        = ∏ 𝔭 ∈ S.attach, (Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-(e 𝔭 : ℂ) * s) from
      Finset.prod_congr rfl fun 𝔭 _ ↦ by
        rw [← Complex.cpow_nat_mul]
        ring_nf,
      prod_absNorm_cpow_eq_absNorm_prod_pow_cpow L S (fun 𝔭 ↦ e 𝔭),
      ← weight_prod_primePow L w hw_one hw_mul S (fun 𝔭 ↦ e 𝔭), hidealOfExp e]
  have hHS' : HasSum
      (fun e : S →₀ ℕ ↦ w (idealOfExp e).1 * (Ideal.absNorm (idealOfExp e).1 : ℂ) ^ (-s))
      (∏ 𝔭 ∈ S, (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹) := by
    have hbase := (Finsupp.equivFunOnFinite (α := S) (M := ℕ)).hasSum_iff.mpr hHS
    refine hbase.congr_fun fun e ↦ ?_
    simp only [Function.comp_apply, Finsupp.equivFunOnFinite_apply]
    exact (hsummand e).symm
  rw [← hHS'.tsum_eq]
  exact (tsum_range
    (fun 𝔞 : NonzeroIdeal L ↦ w 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s)) hinj).symm

open UniqueFactorizationMonoid in

theorem weighted_eulerProduct_eq_tsum {s : ℂ} (hs : 1 < s.re)
    (w : Ideal (𝓞 L) → ℂ) (hw_one : w ⊤ = 1)
    (hw_mul : ∀ {𝔞 𝔟 : Ideal (𝓞 L)}, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → w (𝔞 * 𝔟) = w 𝔞 * w 𝔟)
    (hw_norm : ∀ 𝔞, ‖w 𝔞‖ ≤ 1) :
    (∏' 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹)
      = ∑' 𝔞 : NonzeroIdeal L, w 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s) := by
  classical
  set P := {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}
  set Dw : NonzeroIdeal L → ℂ := fun 𝔞 ↦ w 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s) with hDw
  set idealOfExp : (S : Finset P) → (S →₀ ℕ) → NonzeroIdeal L :=
    fun S e ↦ ⟨∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭,
      Finset.prod_ne_zero_iff.mpr (fun 𝔭 _ ↦ pow_ne_zero _ 𝔭.1.2.2)⟩ with hidealOfExp
  have hnormD : Summable fun 𝔞 : NonzeroIdeal L ↦ ‖Dw 𝔞‖ := by
    refine ((hasSum_nonzeroIdeal_absNorm_cpow L hs).summable.norm).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun 𝔞 ↦ ?_)
    rw [hDw]
    exact (norm_mul_le_of_le (hw_norm _) le_rfl).trans_eq (one_mul _)
  have hinj : ∀ S : Finset P, Function.Injective (idealOfExp S) := by
    intro S e e' h
    rw [hidealOfExp, Subtype.mk.injEq] at h
    ext 𝔮
    rw [← factorization_idealOfExp_eq L S e 𝔮, ← factorization_idealOfExp_eq L S e' 𝔮, h]
  have hmem : ∀ (S : Finset P) (𝔞 : NonzeroIdeal L),
      (∀ p ∈ normalizedFactors 𝔞.1, ∃ 𝔭 ∈ S, 𝔭.1 = p) →
      𝔞 ∈ Set.range (idealOfExp S) := by
    intro S 𝔞 hsupp
    refine ⟨Finsupp.onFinset S.attach
      (fun 𝔭 ↦ (normalizedFactors 𝔞.1).count 𝔭.1.1) (by simp), ?_⟩
    rw [hidealOfExp, Subtype.ext_iff]
    simpa only [Finsupp.onFinset_apply] using prod_primePow_count_eq L S 𝔞 hsupp
  have hpartial : ∀ S : Finset P,
      (∏ 𝔭 ∈ S, (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹)
        = ∑' 𝔞 : Set.range (idealOfExp S), Dw 𝔞.1 := by
    intro S
    exact weighted_prod_eulerFactor_eq_tsum L hs w hw_one hw_mul hw_norm S (idealOfExp S)
      (fun e ↦ rfl) (hinj S)
  refine HasProd.tprod_eq ?_
  rw [HasProd, SummationFilter.unconditional, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F, hF⟩ := ((tendsto_tsum_compl_atTop_zero (fun 𝔞 ↦ ‖Dw 𝔞‖)).eventually
    (gt_mem_nhds hε)).exists
  refine ⟨F.biUnion (primeFactorsOf L), fun S hS ↦ ?_⟩
  have hF_sub : ∀ 𝔞 ∈ F, 𝔞 ∈ Set.range (idealOfExp S) := by
    intro 𝔞 h𝔞F
    refine hmem S 𝔞 fun p hp ↦ ?_
    obtain ⟨𝔭, h𝔭, rfl⟩ := mem_primeFactorsOf L 𝔞 p hp
    exact ⟨𝔭, hS (Finset.mem_biUnion.mpr ⟨𝔞, h𝔞F, h𝔭⟩), rfl⟩
  rw [dist_eq_norm, hpartial S]
  have hsplit : ∑' 𝔞 : NonzeroIdeal L, Dw 𝔞 =
      (∑' 𝔞 : Set.range (idealOfExp S), Dw 𝔞.1) +
        ∑' 𝔞 : ↥(Set.range (idealOfExp S))ᶜ, Dw 𝔞.1 :=
    (hnormD.of_norm.tsum_subtype_add_tsum_subtype_compl _).symm
  rw [hsplit, sub_add_cancel_left, norm_neg]
  refine (norm_tsum_le_tsum_norm (hnormD.subtype _)).trans_lt ?_
  refine lt_of_le_of_lt ?_ hF
  refine (hnormD.subtype _).tsum_le_tsum_of_inj
    (fun 𝔞 : ↥(Set.range (idealOfExp S))ᶜ ↦
      (⟨𝔞.1, fun h ↦ 𝔞.2 (hF_sub 𝔞.1 h)⟩ : {x // x ∉ F}))
    (fun x y h ↦ Subtype.ext (congrArg (fun z : {x // x ∉ F} ↦ (z : NonzeroIdeal L)) h))
    (fun _ _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) (hnormD.subtype _)

open UniqueFactorizationMonoid in

theorem dedekindZeta_eq_tprod_primeIdeal {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta L s =
      ∏' 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (1 - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹ := by
  have hw := weighted_eulerProduct_eq_tsum L hs (fun _ ↦ 1) (by simp) (by simp) (by simp)
  simp only [one_mul] at hw
  exact (hw.trans (hasSum_nonzeroIdeal_absNorm_cpow L hs).tsum_eq).symm

end NumberFieldEulerProduct

end Chebotarev
end
noncomputable section

open Filter NumberField Topology Set

namespace Chebotarev

variable {K : Type*} [Field K] [NumberField K] {S : Set (Ideal (𝓞 K))} {δ : ℝ}

private def primeIdealZetaSum (S : Set (Ideal (𝓞 K))) (s : ℝ) : ℝ :=
  ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
    (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)

theorem primeIdealZetaSum_def (S : Set (Ideal (𝓞 K))) (s : ℝ) :
    primeIdealZetaSum S s =
      ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) := rfl

private theorem summable_nonzeroIdeal_absNorm_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun I : NonzeroIdeal K ↦ (Ideal.absNorm I.1 : ℝ) ^ (-s)) :=
  ((hasSum_nonzeroIdeal_absNorm_cpow K (s := (s : ℂ)) (by simpa using hs)).summable.norm).congr
    fun I ↦ (Complex.norm_natCast_cpow_of_pos
      (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp I.2)) _).trans <| by
      rw [Complex.neg_re, Complex.ofReal_re]

theorem summable_prime_absNorm_rpow (S : Set (Ideal (𝓞 K))) {s : ℝ} (hs : 1 < s) :
    Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) := by
  have hi : Function.Injective
      (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
        (⟨𝔭.1, 𝔭.2.2.2⟩ : NonzeroIdeal K)) :=
    fun a b hab ↦ Subtype.ext (Subtype.mk_eq_mk.mp hab)
  exact ((summable_nonzeroIdeal_absNorm_rpow hs).comp_injective hi).congr fun _ ↦ rfl

theorem primeIdealZetaSum_union_of_disjoint {T : Set (Ideal (𝓞 K))} (hDisj : Disjoint S T) {s : ℝ}
    (hs : 1 < s) :
    primeIdealZetaSum (S ∪ T) s = primeIdealZetaSum S s + primeIdealZetaSum T s := by
  let eS : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ≃
      ↑{x : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∪ T ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} | (x.1 : Ideal (𝓞 K)) ∈ S} :=
    { toFun := fun 𝔭 ↦ ⟨⟨𝔭.1, Or.inl 𝔭.2.1, 𝔭.2.2.1, 𝔭.2.2.2⟩, 𝔭.2.1⟩
      invFun := fun x ↦ ⟨x.1.1, x.2, x.1.2.2.1, x.1.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eT : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ T ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ≃
      ↑{x : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∪ T ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} | (x.1 : Ideal (𝓞 K)) ∈ S}ᶜ :=
    { toFun := fun 𝔭 ↦ ⟨⟨𝔭.1, Or.inr 𝔭.2.1, 𝔭.2.2.1, 𝔭.2.2.2⟩,
        fun h ↦ hDisj.le_bot ⟨h, 𝔭.2.1⟩⟩
      invFun := fun x ↦ ⟨x.1.1, x.1.2.1.resolve_left x.2, x.1.2.2.1, x.1.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [primeIdealZetaSum_def, primeIdealZetaSum_def, primeIdealZetaSum_def,
    ← (summable_prime_absNorm_rpow (S ∪ T) hs).tsum_subtype_add_tsum_subtype_compl
      {x | (x.1 : Ideal (𝓞 K)) ∈ S},
    ← eS.tsum_eq (fun x ↦ (Ideal.absNorm (x.1 : Ideal (𝓞 K)) : ℝ) ^ (-s)),
    ← eT.tsum_eq (fun x ↦ (Ideal.absNorm (x.1 : Ideal (𝓞 K)) : ℝ) ^ (-s))]
  rfl

variable (K)

private theorem summable_prime2_absNorm_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) :=
  ((summable_prime_absNorm_rpow (univ : Set (Ideal (𝓞 K))) hs).comp_injective
    (Equiv.subtypeEquivRight fun _ ↦ ⟨fun h ↦ ⟨mem_univ _, h⟩, fun h ↦ h.2⟩).injective).congr
    fun _ ↦ rfl

private theorem two_le_absNorm_of_prime {𝔭 : Ideal (𝓞 K)} (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥) :
    (2 : ℝ) ≤ (Ideal.absNorm 𝔭 : ℝ) :=
  have : (2 : ℕ) ≤ Ideal.absNorm 𝔭 := Nat.two_le_iff _ |>.2
    ⟨mt Ideal.absNorm_eq_zero_iff.1 hne, mt Ideal.absNorm_eq_one_iff.1 hp.ne_top⟩
  mod_cast this

private theorem absNorm_rpow_neg_lt_one {𝔭 : Ideal (𝓞 K)} (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥) {s : ℝ}
    (hs : 1 < s) : (Ideal.absNorm 𝔭 : ℝ) ^ (-s) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg
    (by have := two_le_absNorm_of_prime K hp hne; linarith) (by linarith)

private theorem primeIdealHigherTail_term_le {𝔭 : Ideal (𝓞 K)} (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥)
    {s : ℝ} (hs : 1 < s) :
    (Ideal.absNorm 𝔭 : ℝ) ^ (-(2 : ℝ) * s) / (1 - (Ideal.absNorm 𝔭 : ℝ) ^ (-s)) ≤
      2 * (Ideal.absNorm 𝔭 : ℝ) ^ (-(2 : ℝ)) := by
  set x : ℝ := (Ideal.absNorm 𝔭 : ℝ)
  have hx : (2 : ℝ) ≤ x := two_le_absNorm_of_prime K hp hne
  have hxs_half : x ^ (-s) ≤ 1 / 2 :=
    calc x ^ (-s) ≤ (2 : ℝ) ^ (-s) := Real.rpow_le_rpow_of_nonpos zero_lt_two hx (by linarith)
      _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  have hden_pos : (0 : ℝ) < 1 - x ^ (-s) := by linarith
  have hinv_le : (1 - x ^ (-s))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hden_pos (by norm_num)]; linarith
  have hexp : x ^ (-(2 : ℝ) * s) ≤ x ^ (-(2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
  rw [div_eq_mul_inv]
  calc x ^ (-(2 : ℝ) * s) * (1 - x ^ (-s))⁻¹
      ≤ x ^ (-(2 : ℝ)) * 2 := mul_le_mul hexp hinv_le (by positivity) (by positivity)
    _ = 2 * x ^ (-(2 : ℝ)) := by ring

theorem primeIdealZetaHigherTail_bounded :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ) * s) / (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) ≤ C := by
  refine ⟨2 * ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
    (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ)), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [mem_Ioi] at hs
  have hbound : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ) * s) / (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) ≤
        2 * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ)) := fun 𝔭 ↦
    primeIdealHigherTail_term_le K 𝔭.2.1 𝔭.2.2 hs
  have hnonneg : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (0 : ℝ) ≤ (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ) * s) / (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) :=
    fun 𝔭 ↦ div_nonneg (Real.rpow_nonneg (by positivity) _)
      (by have := absNorm_rpow_neg_lt_one K 𝔭.2.1 𝔭.2.2 hs; linarith)
  have hsummable_rhs : Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      2 * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ))) :=
    (summable_prime2_absNorm_rpow K one_lt_two).mul_left 2
  calc ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ) * s) / (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))
      ≤ ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
          2 * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ)) :=
        (Summable.of_nonneg_of_le hnonneg hbound hsummable_rhs).tsum_le_tsum hbound hsummable_rhs
    _ = 2 * ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
          (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ)) := tsum_mul_left

private theorem primeIdealZetaSum_univ_eq_tsum_prime2 (s : ℝ) :
    primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s =
      ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}, (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) := by
  rw [primeIdealZetaSum_def, ← (Equiv.subtypeEquivRight fun 𝔭 ↦
    ⟨fun h ↦ ⟨mem_univ _, h⟩, fun h ↦ h.2⟩).tsum_eq
    fun 𝔭 ↦ (Ideal.absNorm (𝔭.1 : Ideal (𝓞 K)) : ℝ) ^ (-s)]
  rfl

private theorem one_sub_absNorm_rpow_pos {𝔭 : Ideal (𝓞 K)} (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥)
    {s : ℝ} (hs : 1 < s) : (0 : ℝ) < 1 - (Ideal.absNorm 𝔭 : ℝ) ^ (-s) := by
  have := absNorm_rpow_neg_lt_one K hp hne hs
  linarith

private theorem neg_log_one_sub_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 ≤ - Real.log (1 - x) - x ∧ - Real.log (1 - x) - x ≤ x ^ 2 / (1 - x) := by
  have hden : 0 < 1 - x := by linarith
  have habs : |x| < 1 := by rwa [abs_of_nonneg hx0]
  refine ⟨by have := Real.log_le_sub_one_of_pos hden; linarith, ?_⟩
  have key := Real.abs_log_sub_add_sum_range_le habs 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_one, Nat.cast_zero, zero_add,
    div_one, abs_of_nonneg hx0, Nat.reduceAdd] at key
  linarith [(abs_le.mp key).1]

private theorem summable_neg_log_one_sub_absNorm_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      - Real.log (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))) := by
  refine ((Real.summable_log_one_add_of_summable
    (summable_prime2_absNorm_rpow K hs).neg).neg).congr fun 𝔭 ↦ ?_
  rw [sub_eq_add_neg]

private theorem log_dedekindZeta_re_eq_tsum_neg_log_one_sub {s : ℝ} (hs : 1 < s) :
    Real.log (dedekindZeta K (s : ℂ)).re =
      ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (- Real.log (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))) := by
  set g : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℝ :=
    fun 𝔭 ↦ (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))⁻¹ with hg
  have hgpos : ∀ 𝔭, 0 < g 𝔭 :=
    fun 𝔭 ↦ inv_pos.mpr (one_sub_absNorm_rpow_pos K 𝔭.2.1 𝔭.2.2 hs)
  have hlogsum : Summable (fun 𝔭 ↦ Real.log (g 𝔭)) := by
    refine (summable_neg_log_one_sub_absNorm_rpow K hs).congr (fun 𝔭 ↦ ?_)
    rw [hg, Real.log_inv]
  have hCprod : HasProd (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      (1 - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ)))⁻¹)
      ((Real.exp (∑' 𝔭, Real.log (g 𝔭)) : ℝ) : ℂ) := by
    refine ((Real.hasProd_of_hasSum_log hgpos hlogsum.hasSum).map Complex.ofRealHom
      Complex.continuous_ofReal).congr_fun fun 𝔭 ↦ ?_
    rw [Function.comp_apply, Complex.ofRealHom_eq_coe, hg]
    push_cast [Complex.ofReal_cpow (show (0 : ℝ) ≤ (Ideal.absNorm 𝔭.1 : ℝ) by positivity)]
    ring
  have hre : (dedekindZeta K (s : ℂ)).re = Real.exp (∑' 𝔭, Real.log (g 𝔭)) := by
    rw [dedekindZeta_eq_tprod_primeIdeal K (by simpa using hs), hCprod.tprod_eq,
      Complex.ofReal_re]
  rw [hre, Real.log_exp]
  exact tsum_congr fun 𝔭 ↦ by rw [hg, Real.log_inv]

private theorem abs_tsum_neg_log_one_sub_sub_rpow_le :
    ∃ C : ℝ, ∀ᶠ (s : ℝ) in 𝓝[>] (1 : ℝ),
      |∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (- Real.log (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))
          - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))| ≤ C := by
  obtain ⟨C, hC⟩ := primeIdealZetaHigherTail_bounded K
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with s hs_tail hs1
  simp only [mem_Ioi] at hs1
  set f : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℝ :=
    fun 𝔭 ↦ - Real.log (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)
  set h : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℝ :=
    fun 𝔭 ↦ (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ) * s) / (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) with hh
  have hxbound : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) < 1 := fun 𝔭 ↦ absNorm_rpow_neg_lt_one K 𝔭.2.1 𝔭.2.2 hs1
  have hxnn : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (0 : ℝ) ≤ (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) := fun 𝔭 ↦ Real.rpow_nonneg (by positivity) _
  have hfnn : ∀ 𝔭, 0 ≤ f 𝔭 := fun 𝔭 ↦ (neg_log_one_sub_sub_le (hxnn 𝔭) (hxbound 𝔭)).1
  have hfle : ∀ 𝔭, f 𝔭 ≤ h 𝔭 := fun 𝔭 ↦ by
    refine (neg_log_one_sub_sub_le (hxnn 𝔭) (hxbound 𝔭)).2.trans_eq ?_
    rw [hh]
    congr 1
    rw [← Real.rpow_natCast ((Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) 2, ← Real.rpow_mul (by positivity)]
    ring_nf
  have hsummh : Summable h := by
    have hnn : ∀ 𝔭, 0 ≤ h 𝔭 := fun 𝔭 ↦ by
      rw [hh]
      exact div_nonneg (Real.rpow_nonneg (by positivity) _)
        (one_sub_absNorm_rpow_pos K 𝔭.2.1 𝔭.2.2 hs1).le
    refine Summable.of_nonneg_of_le hnn (fun 𝔭 ↦ primeIdealHigherTail_term_le K 𝔭.2.1 𝔭.2.2 hs1)
      ((summable_prime2_absNorm_rpow K one_lt_two).mul_left 2)
  have hsummf : Summable f := Summable.of_nonneg_of_le hfnn hfle hsummh
  rw [abs_of_nonneg (tsum_nonneg hfnn)]
  calc ∑' 𝔭, f 𝔭 ≤ ∑' 𝔭, h 𝔭 := hsummf.tsum_le_tsum hfle hsummh
    _ ≤ C := hs_tail

theorem logDedekindZeta_sub_primeIdealZetaSum_bounded :
    ∃ C : ℝ, ∀ᶠ (s : ℝ) in 𝓝[>] (1 : ℝ), |Real.log (dedekindZeta K (s : ℂ)).re
      - primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s| ≤ C := by
  obtain ⟨C, hC⟩ := abs_tsum_neg_log_one_sub_sub_rpow_le K
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with s hs_bound hs1
  simp only [mem_Ioi] at hs1
  rwa [log_dedekindZeta_re_eq_tsum_neg_log_one_sub K hs1,
    primeIdealZetaSum_univ_eq_tsum_prime2 K s,
    ← (summable_neg_log_one_sub_absNorm_rpow K hs1).tsum_sub
      (summable_prime2_absNorm_rpow K hs1)]

theorem logDedekindZeta_sub_log_inv_sub_one_bounded :
    ∃ C : ℝ, ∀ᶠ (s : ℝ) in 𝓝[>] (1 : ℝ),
      |Real.log (dedekindZeta K (s : ℂ)).re - Real.log (1 / (s - 1))| ≤ C := by
  set r := dedekindZeta_residue K
  have hrpos : 0 < r := dedekindZeta_residue_pos K
  have hF : Tendsto (fun s : ℝ ↦ (s - 1) * (dedekindZeta K (s : ℂ)).re)
      (𝓝[>] (1 : ℝ)) (𝓝 r) := by
    refine ((Complex.continuous_re.tendsto _).comp
      (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)).congr fun s ↦ ?_
    rw [Function.comp_apply, show ((s : ℂ) - 1) = ((s - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul]
  refine ⟨max |Real.log (r / 2)| |Real.log (2 * r)|, ?_⟩
  have hev : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      (s - 1) * (dedekindZeta K (s : ℂ)).re ∈ Ioo (r / 2) (2 * r) :=
    hF.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [hev, self_mem_nhdsWithin] with s hF_s hs1
  simp only [mem_Ioi] at hs1
  have hsm1 : (0 : ℝ) < s - 1 := by linarith
  obtain ⟨hlo, hhi⟩ := hF_s
  have hFpos : (0 : ℝ) < (s - 1) * (dedekindZeta K (s : ℂ)).re := by linarith
  have hζpos : (0 : ℝ) < (dedekindZeta K (s : ℂ)).re := (mul_pos_iff_of_pos_left hsm1).mp hFpos
  rw [one_div, Real.log_inv, sub_neg_eq_add,
    ← Real.log_mul hζpos.ne' hsm1.ne', mul_comm]
  exact abs_le_max_abs_abs (Real.log_lt_log (by linarith) hlo).le (Real.log_lt_log hFpos hhi).le

theorem log_minus_bounded_le_primeIdealZetaSum :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ),
      Real.log (1 / (s - 1)) - C
        ≤ primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s := by
  obtain ⟨C₁, h₁⟩ := logDedekindZeta_sub_primeIdealZetaSum_bounded K
  obtain ⟨C₂, h₂⟩ := logDedekindZeta_sub_log_inv_sub_one_bounded K
  refine ⟨C₁ + C₂, ?_⟩
  filter_upwards [h₁, h₂] with s hs₁ hs₂
  linarith [abs_le.mp hs₁, abs_le.mp hs₂]

theorem primeIdealZetaSum_le_log_plus_bounded :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ),
      primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s
        ≤ Real.log (1 / (s - 1)) + C := by
  obtain ⟨C₁, h₁⟩ := logDedekindZeta_sub_primeIdealZetaSum_bounded K
  obtain ⟨C₂, h₂⟩ := logDedekindZeta_sub_log_inv_sub_one_bounded K
  refine ⟨C₁ + C₂, ?_⟩
  filter_upwards [h₁, h₂] with s hs₁ hs₂
  linarith [abs_le.mp hs₁, abs_le.mp hs₂]

end Chebotarev
end

section
open NumberField Filter Set
open scoped Topology
namespace WeakDensity436
noncomputable section

private abbrev Fibr (K : Type*) [Field K] [NumberField K] (p : ℕ) :=
  {I : Ideal (𝓞 K) // I.absNorm=p}

lemma count_homs (K : Type*) [Field K] [NumberField K] (p : ℕ) (hp : p.Prime) :
    Nat.card (𝓞 K →+* ZMod p)=Nat.card (Fibr K p) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have sur (f : 𝓞 K →+* ZMod p) : Function.Surjective f := fun x => ⟨(x.val:ℕ),by simp⟩
  let g (f : 𝓞 K →+* ZMod p) : Fibr K p :=
    ⟨RingHom.ker f, (Nat.card_congr (f.quotientKerEquivOfSurjective (sur f)).toEquiv).trans (by simp [Nat.card_eq_fintype_card])⟩
  apply Nat.card_congr (Equiv.ofBijective g ⟨?_,?_⟩)
  · intro f h eq
    have e : RingHom.ker f=RingHom.ker h := congrArg Subtype.val eq
    ext x
    have d : x-((f x).val:ℕ) ∈ RingHom.ker f := by change f _=0; simp
    rw [e] at d
    change h _=0 at d
    simpa using (sub_eq_zero.mp (by simpa only [map_sub,map_natCast,ZMod.natCast_zmod_val] using d)).symm
  · rintro ⟨I,hi⟩
    letI := (Ideal.absNorm_ne_zero_iff I).mp (hi ▸ hp.ne_zero)
    letI := Fintype.ofFinite (𝓞 K ⧸ I)
    let e := ZMod.ringEquivOfPrime (𝓞 K ⧸ I) hp (by rw [←Nat.card_eq_fintype_card]; exact hi)
    refine ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk I),Subtype.ext ?_⟩
    ext x
    change e.symm (Ideal.Quotient.mk I x)=0 ↔ x∈I
    rw [map_eq_zero_iff _ e.symm.injective,Ideal.Quotient.eq_zero_iff_mem]

private abbrev Targets (K : Type*) [Field K] [NumberField K] (B : ℕ) : Set (Ideal (𝓞 K)) :=
  {I | B < I.absNorm ∧ I.absNorm.Prime}

lemma project {K : Type*} [Field K] [NumberField K] (I : Ideal (𝓞 K)) (h : I.IsPrime) (nz : I ≠ ⊥) :
    (I.under ℤ).absNorm.Prime ∧ (I.under ℤ).absNorm ^ I.inertiaDeg ℤ = I.absNorm := by
  letI := h
  letI : NeZero I := ⟨nz⟩
  exact ⟨Nat.absNorm_under_prime I,Ideal.absNorm_pow_inertiaDeg (I.under ℤ) I⟩

lemma fiber_bound {K : Type*} [Field K] [NumberField K] (S : Set (Ideal (𝓞 K))) (q : Nat.Primes) :
    let A := {I : Ideal (𝓞 K) // I∈S ∧ I.IsPrime ∧ I ≠ ⊥}
    let g (I : A) : Nat.Primes := ⟨(I.val.under ℤ).absNorm,(project I.val I.2.2.1 I.2.2.2).1⟩
    Finite (g ⁻¹' {q} : Set A) ∧ Nat.card (g ⁻¹' {q} : Set A) ≤ Module.finrank ℚ K := by
  classical
  dsimp only
  let T := Ideal.span ({(q.val:ℤ)} : Set ℤ)
  have tn : T≠⊥ := by simp [T,q.property.ne_zero]
  letI : T.IsMaximal := ((Ideal.span_singleton_prime (by exact_mod_cast q.property.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp q.property)).isMaximal tn
  let U := IsDedekindDomain.primesOverFinset T (𝓞 K)
  let A := {I : Ideal (𝓞 K) // I∈S ∧ I.IsPrime ∧ I ≠ ⊥}
  let g (I : A) : Nat.Primes := ⟨(I.val.under ℤ).absNorm,(project I.val I.2.2.1 I.2.2.2).1⟩
  let j (x : (g ⁻¹' {q} : Set A)) : U := ⟨x.1.1, by
    apply (IsDedekindDomain.mem_primesOverFinset_iff tn _).mpr
    refine ⟨x.1.2.2.1,?_⟩
    have eq : (x.1.1.under ℤ).absNorm = q.val := congrArg Subtype.val (show g x.1=q from x.2)
    rw [Ideal.liesOver_iff,← Int.ideal_span_absNorm_eq_self (x.1.1.under ℤ),eq]⟩
  have ji : Function.Injective j := fun _ _ eq => Subtype.ext (Subtype.ext (congrArg (fun v:U => (v:Ideal (𝓞 K))) eq))
  refine ⟨Finite.of_injective j ji,(Nat.card_le_card_of_injective j ji).trans ?_⟩
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe,U] using
    Ideal.card_primesOverFinset_le_finrank (S := 𝓞 K) (K := ℚ) (L := K) tn

end
end WeakDensity436
namespace Chebotarev
open Set
open scoped ENNReal
theorem tsum_comp_le_card_fibre_mul {β γ : Type*} (g : β → γ) (f : γ → ℝ≥0∞) (d : ℕ)
    (hfin : ∀ y, Finite (g ⁻¹' {y} : Set β)) (hfib : ∀ y, Nat.card (g ⁻¹' {y} : Set β) ≤ d) :
    ∑' b, f (g b) ≤ (d : ℝ≥0∞) * ∑' y, f y := by
  rw [← ENNReal.tsum_fiberwise (fun b ↦ f (g b)) g, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum (fun y ↦ ?_)
  rw [tsum_congr (fun b : (g ⁻¹' {y} : Set β) ↦ by rw [b.2])]
  haveI := hfin y
  letI := Fintype.ofFinite (g ⁻¹' {y} : Set β)
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  gcongr
  exact_mod_cast hfib y

/-- **Fibre-counting bound for real-valued sums.** The `ℝ`-valued companion of
`tsum_comp_le_card_fibre_mul`: for nonnegative summable `FA, FK` with `FA b ≤ FK (g b)` and every
fibre `g ⁻¹' {y}` finite of size `≤ d`, the sum `Σ_b FA b` is at most `d · Σ_y FK y`. -/
theorem tsum_real_comp_le_card_fibre_mul {β γ : Type*} (g : β → γ) (FA : β → ℝ)
    (FK : γ → ℝ) (d : ℕ) (hsummA : Summable FA) (hsummK : Summable FK) (hnonnegA : ∀ b, 0 ≤ FA b)
    (hnonnegK : ∀ y, 0 ≤ FK y) (hterm : ∀ b, FA b ≤ FK (g b))
    (hfin : ∀ y, Finite (g ⁻¹' {y} : Set β)) (hfib : ∀ y, Nat.card (g ⁻¹' {y} : Set β) ≤ d) :
    ∑' b, FA b ≤ (d : ℝ) * ∑' y, FK y := by
  have hchain : ∑' b, ENNReal.ofReal (FA b)
      ≤ (d : ℝ≥0∞) * ∑' y, ENNReal.ofReal (FK y) :=
    calc ∑' b, ENNReal.ofReal (FA b) ≤ ∑' b, ENNReal.ofReal (FK (g b)) :=
          ENNReal.tsum_le_tsum fun b ↦ ENNReal.ofReal_le_ofReal (hterm b)
      _ ≤ (d : ℝ≥0∞) * ∑' y, ENNReal.ofReal (FK y) :=
          tsum_comp_le_card_fibre_mul g (ENNReal.ofReal <| FK ·) d hfin hfib
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonnegA hsummA,
    ← ENNReal.ofReal_tsum_of_nonneg hnonnegK hsummK] at hchain
  rw [← ENNReal.toReal_ofReal (tsum_nonneg hnonnegA),
    ← ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg d) (tsum_nonneg hnonnegK)),
    ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hchain
end Chebotarev
open NumberField Filter Set Chebotarev
open scoped Topology
namespace WeakDensity436
noncomputable section

lemma high_tail (K : Type*) [Field K] [NumberField K] (B : ℕ) :
    ∃ C : ℝ, ∀ s : ℝ, 1<s → primeIdealZetaSum (Targets K B)ᶜ s ≤ C := by
  classical
  let S := (Targets K B)ᶜ
  let A := {I : Ideal (𝓞 K) // I∈S ∧ I.IsPrime ∧ I ≠ ⊥}
  let g (I:A) : Nat.Primes := ⟨(I.val.under ℤ).absNorm,(project I.val I.2.2.1 I.2.2.2).1⟩
  let w (n:ℕ) : ℝ := (n:ℝ)^(-(2:ℝ))+(if n≤B then 1 else 0)
  have ws : Summable w := (Real.summable_nat_rpow.mpr (by norm_num : -(2:ℝ)< -1)).add (by
    apply summable_of_hasFiniteSupport
    apply (Set.finite_Iic B).subset
    intro n hn
    by_contra h; exact hn (if_neg h))
  have wn (n:ℕ) : 0≤w n := add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by split_ifs <;> norm_num)
  refine ⟨Module.finrank ℚ K * ∑' q:Nat.Primes, w q.val,fun s hs => ?_⟩
  apply Chebotarev.tsum_real_comp_le_card_fibre_mul g _ _ _
    (summable_prime_absNorm_rpow S hs) (ws.comp_injective Subtype.val_injective)
    (fun _ => by positivity) (fun q => wn q.val)
    _ (fun q => (fiber_bound S q).1) (fun q => (fiber_bound S q).2)
  intro I
  let J := I.val
  have primes := (g I).property
  have eq : (g I).val ^ J.inertiaDeg ℤ=J.absNorm := (project J I.2.2.1 I.2.2.2).2
  letI : J.IsPrime := I.2.2.1
  letI : J.LiesOver (J.under ℤ) := Ideal.over_under J
  have fpos := Ideal.inertiaDeg_pos J ℤ
  have lo : (1:ℝ)≤(g I).val := by exact_mod_cast primes.one_le
  have pn : 0 < (g I).val := primes.pos
  have normlo : (g I).val ≤ J.absNorm := by rw [←eq]; exact Nat.le_self_pow (by omega) _
  change (J.absNorm:ℝ)^(-s) ≤ w (g I).val
  by_cases small : (g I).val ≤ B
  · have o : (J.absNorm:ℝ)^(-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast primes.one_le.trans normlo) (by linarith)
    dsimp [w]; rw [if_pos small]; linarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (g I).val) (-(2:ℝ))]
  · have deg : 2≤J.inertiaDeg ℤ := by
      by_contra hh
      have e : J.inertiaDeg ℤ=1 := by omega
      rw [e,pow_one] at eq
      exact I.2.1 (show B<J.absNorm ∧ J.absNorm.Prime by rw [←eq]; exact ⟨by omega,primes⟩)
    dsimp only [w]; rw [if_neg small,add_zero,←eq,Nat.cast_pow,
      ←Real.rpow_natCast ((g I).val:ℝ) (J.inertiaDeg ℤ),←Real.rpow_mul (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le lo
    have hh : (2:ℝ)≤J.inertiaDeg ℤ := by exact_mod_cast deg
    nlinarith [mul_le_mul hh hs.le (by norm_num) (by positivity : (0:ℝ)≤J.inertiaDeg ℤ)]
end
end WeakDensity436
end
-- Rational prime fibers from the same source, lines 2100-2163 and 2176-2204.
noncomputable section
open NumberField Filter Set WeakDensity436
open Chebotarev hiding primeIdealZetaSum
open scoped NumberField Topology Classical

namespace ShiftedNorm

private def weight (s : ℝ) (q : Nat.Primes) : ℝ := (q.val : ℝ) ^ (-s)

private theorem weight_summable {s : ℝ} (hs : 1 < s) : Summable (weight s) :=
  (Real.summable_nat_rpow.mpr (by linarith : -s < -1)).comp_injective
    Nat.Primes.coe_nat_injective

private theorem ideal_count_summable (K : Type*) [Field K] [NumberField K] (B : ℕ)
    {s : ℝ} (hs : 1 < s) :
    Summable (fun q : Nat.Primes => if B < q.val then
      (Nat.card (Fibr K q.val) : ℝ) * weight s q else 0) ∧
    (∑' q : Nat.Primes, if B < q.val then
      (Nat.card (Fibr K q.val) : ℝ) * weight s q else 0) =
      Chebotarev.primeIdealZetaSum (Targets K B) s := by
  classical
  let A := {I : Ideal (𝓞 K) // I ∈ Targets K B ∧ I.IsPrime ∧ I ≠ ⊥}
  let V (q : Nat.Primes) := {I : Fibr K q.val // B < q.val}
  let e : (Σ q : Nat.Primes, V q) ≃ A :=
    { toFun := fun ⟨q, ⟨I, h⟩⟩ =>
        ⟨I.val, ⟨by change B < I.val.absNorm ∧ I.val.absNorm.Prime; simp only [I.property]; exact ⟨h, q.property⟩,
          Ideal.isPrime_of_irreducible_absNorm (by rw [I.property]; exact q.property),
          fun hn => q.property.ne_zero (by rw [← I.property, hn, Ideal.absNorm_bot])⟩⟩
      invFun := fun ⟨I, h⟩ => ⟨⟨I.absNorm, h.1.2⟩, ⟨⟨I, rfl⟩, h.1.1⟩⟩
      left_inv := by
        rintro ⟨q, ⟨⟨I, hI⟩, h⟩⟩
        obtain ⟨p, hp⟩ := q
        dsimp at hI
        subst p
        rfl
      right_inv := fun _ => rfl }
  let w : (Σ q : Nat.Primes, V q) → ℝ := fun a => weight s a.1
  have he (a : Σ q : Nat.Primes, V q) : ((e a).val.absNorm : ℝ) ^ (-s) = w a := by
    rcases a with ⟨q, ⟨I, hI⟩⟩
    change (I.val.absNorm : ℝ) ^ (-s) = weight s q
    rw [I.property]
    rfl
  have hw : Summable w :=
    ((summable_prime_absNorm_rpow (Targets K B) hs).comp_injective e.injective).congr he
  have hfib (q : Nat.Primes) : (∑' a : V q, w ⟨q, a⟩) =
      if B < q.val then (Nat.card (Fibr K q.val) : ℝ) * weight s q else 0 := by
    by_cases h : B < q.val
    · letI : Fintype (Fibr K q.val) :=
        (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) q.val).fintype
      let v : V q ≃ Fibr K q.val := Equiv.subtypeUnivEquiv (fun _ => h)
      letI := Fintype.ofEquiv (Fibr K q.val) v.symm
      rw [if_pos h, tsum_fintype]
      simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      norm_cast
      rw [Fintype.card_congr v, Nat.card_eq_fintype_card]
    · letI : IsEmpty (V q) := ⟨fun a => h a.property⟩
      simp [h]
  refine ⟨((summable_sigma_of_nonneg (fun a => by dsimp [w, weight]; positivity)).mp hw).2.congr
      hfib, ?_⟩
  simp_rw [← hfib]
  rw [← hw.tsum_sigma]
  have eq := e.tsum_eq (fun a : A => (a.val.absNorm : ℝ) ^ (-s))
  simpa only [he, Chebotarev.primeIdealZetaSum] using eq

private theorem ideal_count_le (L : Type*) [Field L] [NumberField L] (q : Nat.Primes) :
    Nat.card (Fibr L q.val) ≤ Module.finrank ℚ L := by
  let A := {I : Ideal (𝓞 L) // I ∈ (univ : Set (Ideal (𝓞 L))) ∧ I.IsPrime ∧ I ≠ ⊥}
  let g (I : A) : Nat.Primes := ⟨(I.val.under ℤ).absNorm,
    (project I.val I.property.2.1 I.property.2.2).1⟩
  let j (I : Fibr L q.val) : (g ⁻¹' {q} : Set A) := by
    have hP : I.val.IsPrime := Ideal.isPrime_of_irreducible_absNorm (by rw [I.property]; exact q.property)
    have hn : I.val ≠ ⊥ := fun h => q.property.ne_zero
      (by rw [← I.property, h, Ideal.absNorm_bot])
    letI : I.val.IsPrime := hP
    letI : I.val.LiesOver (I.val.under ℤ) := Ideal.over_under I.val
    refine ⟨⟨I.val, mem_univ _, hP, hn⟩, ?_⟩
    apply Set.mem_singleton_iff.mpr
    apply Subtype.ext
    change (I.val.under ℤ).absNorm = q.val
    have h := project I.val hP hn
    apply (Nat.prime_dvd_prime_iff_eq h.1 q.property).mp
    have he : (I.val.under ℤ).absNorm ^ I.val.inertiaDeg ℤ = q.val := h.2.trans I.property
    exact (dvd_pow_self _ (by have := Ideal.inertiaDeg_pos I.val ℤ; omega)).trans
      (dvd_of_eq he)
  have bound := fiber_bound (K := L) univ q
  haveI : Finite (g ⁻¹' {q} : Set A) := bound.1
  exact (Nat.card_le_card_of_injective j
    (fun x y h => by
      apply Subtype.ext
      have e := congrArg (fun a : (g ⁻¹' {q} : Set A) => a.val.val) h
      change x.val = y.val at e
      exact e)).trans bound.2

end ShiftedNorm
end
open Finset
-- Brun–Titchmarsh adapted from @julianibarz, with Selberg core by @senamakel.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4bf6e5b29d4083161e47677d25499497c136347c/proofs/mo-115253.lean#L990-L2009 (via LTS Wiki)
section

open scoped Classical
open Finset

namespace HilbertDB.BrunTitchmarsh

variable {ι : Type*} [DecidableEq ι]
/-- The Selberg function `h(p) = g(p)/(1 - g(p))` attached to a local density `g`. -/
private noncomputable def hFun (g : ι → ℝ) (p : ι) : ℝ := g p / (1 - g p)

/-- Selberg's normaliser `G = Σ_{S ∈ D} Π_{p ∈ S} h(p)` for a support family `D`. -/
private noncomputable def selbergG (g : ι → ℝ) (D : Finset (Finset ι)) : ℝ :=
  ∑ S ∈ D, ∏ p ∈ S, hFun g p

/-- The optimal Selberg weights
`λ_S = (-1)^{|S|} (Π_{p∈S} g(p)⁻¹) G⁻¹ Σ_{T ∈ D, S ⊆ T} Π_{p∈T} h(p)`. -/
private noncomputable def selbergWeight (g : ι → ℝ) (D : Finset (Finset ι)) (S : Finset ι) : ℝ :=
  (-1) ^ S.card * (∏ p ∈ S, (g p)⁻¹) / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p

/-- Inclusion-exclusion over an interval `[U, T]` of the subset lattice. -/
theorem sum_interval_neg_one_pow {U T : Finset ι} (hUT : U ⊆ T) :
    ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card = if T = U then (-1) ^ U.card else 0 := by
  have h1 : ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card
      = ∑ V ∈ (T \ U).powerset, (-1 : ℝ) ^ U.card * (-1) ^ V.card := by
    refine Finset.sum_nbij' (fun S => S \ U) (fun V => U ∪ V) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hS ⊢
      exact sdiff_subset_sdiff hS.1 le_rfl
    · intro V hV
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hV ⊢
      refine ⟨union_subset hUT (hV.trans sdiff_subset), subset_union_left⟩
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hS
      exact union_sdiff_of_subset hS.2
    · intro V hV
      simp only [mem_powerset, mem_coe] at hV
      have : Disjoint U V := by
        rw [disjoint_iff_ne]; intro a ha b hb hab; subst hab
        have := hV hb; simp at this; exact this.2 ha
      exact union_sdiff_cancel_left this
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hS
      rw [← pow_add, add_comm, card_sdiff_add_card_eq_card hS.2]
  have h2 : ∑ V ∈ (T \ U).powerset, ((-1 : ℝ)) ^ V.card = if T \ U = ∅ then 1 else 0 := by
    have := congrArg (Int.cast : ℤ → ℝ) (sum_powerset_neg_one_pow_card (x := T \ U))
    push_cast at this
    rw [this]
  rw [h1, ← mul_sum, h2]
  have : T \ U = ∅ ↔ T = U := by
    constructor
    · intro h; exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp h) hUT
    · intro h; subst h; simp
  by_cases hT : T = U
  · simp [hT]
  · rw [if_neg (by rwa [this]), if_neg hT, mul_zero]

section Abstract

variable {Q : Finset ι} {g : ι → ℝ} {D : Finset (Finset ι)}

theorem hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {p : ι} (hp : p ∈ Q) :
    0 < hFun g p := div_pos (hg0 p hp) (by linarith [hg1 p hp])

theorem prod_hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S : Finset ι}
    (hS : S ⊆ Q) : 0 < ∏ p ∈ S, hFun g p :=
  prod_pos fun p hp => hFun_pos hg0 hg1 (hS hp)

/-- `G ≥ 1`, since the empty set contributes `1`. -/
theorem one_le_selbergG (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : 1 ≤ selbergG g D := by
  unfold selbergG
  have := single_le_sum (f := fun S => ∏ p ∈ S, hFun g p)
    (fun S hS => (prod_hFun_pos hg0 hg1 (hDQ S hS)).le) hemp
  simpa using this

theorem selbergWeight_mul_prod (hg0 : ∀ p ∈ Q, 0 < g p) {S : Finset ι} (hS : S ⊆ Q) :
    selbergWeight g D S * ∏ p ∈ S, g p
      = (-1) ^ S.card / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p := by
  unfold selbergWeight
  have h : (∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun p hp => inv_mul_cancel₀ (hg0 p (hS hp)).ne'
  calc _ = (-1) ^ S.card / selbergG g D * (∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p) *
        ((∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p) := by ring
    _ = _ := by rw [h, mul_one]

/-- The diagonalising variables `y_U = Σ_{S ∈ D, U ⊆ S} λ_S g(S)` of the Selberg weights. -/
theorem selbergY (hg0 : ∀ p ∈ Q, 0 < g p) (hDQ : ∀ S ∈ D, S ⊆ Q)
    (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (U : Finset ι) :
    ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / selbergG g D else 0 := by
  set G := selbergG g D
  set hS : Finset ι → ℝ := fun T => ∏ p ∈ T, hFun g p
  have e1 : ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = ∑ S ∈ D, ∑ T ∈ D, if U ⊆ S ∧ S ⊆ T then (-1) ^ S.card / G * hS T else 0 := by
    rw [sum_filter]
    refine sum_congr rfl fun S hSD => ?_
    by_cases hU : U ⊆ S
    · rw [if_pos hU, selbergWeight_mul_prod hg0 (hDQ S hSD), mul_sum, sum_filter]
      refine sum_congr rfl fun T _ => ?_
      by_cases hST : S ⊆ T <;> simp [hU, hST, hS, G]
    · rw [if_neg hU]; symm
      exact sum_eq_zero fun T _ => by simp [hU]
  rw [e1, sum_comm]
  have e2 : ∀ T ∈ D, (∑ S ∈ D, if U ⊆ S ∧ S ⊆ T then (-1) ^ S.card / G * hS T else 0)
      = if T = U then (-1) ^ U.card / G * hS U else 0 := by
    intro T hT
    rw [← sum_filter]
    by_cases hUT : U ⊆ T
    · have hf : D.filter (fun S => U ⊆ S ∧ S ⊆ T) = T.powerset.filter (fun S => U ⊆ S) := by
        ext S; simp only [mem_filter, mem_powerset]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨hdown T hT S h2, h1, h2⟩
      rw [hf, ← sum_mul, ← sum_div, sum_interval_neg_one_pow hUT]
      by_cases hTU : T = U
      · subst hTU; simp
      · simp [hTU]
    · have hTU : T ≠ U := by rintro rfl; exact hUT le_rfl
      rw [if_neg hTU]
      refine sum_eq_zero fun S hS' => ?_
      simp only [mem_filter] at hS'
      exact absurd (hS'.2.1.trans hS'.2.2) hUT
  rw [sum_congr rfl e2, sum_ite_eq']
  split_ifs <;> ring

theorem prod_union_eq (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S₁ S₂ : Finset ι}
    (h₁ : S₁ ⊆ Q) (h₂ : S₂ ⊆ Q) :
    ∏ p ∈ S₁ ∪ S₂, g p = (∏ p ∈ S₁, g p) * (∏ p ∈ S₂, g p) *
      ∑ U ∈ Q.powerset, if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0 := by
  have hinv : (∏ p ∈ S₁ ∩ S₂, g p)⁻¹ = ∑ U ∈ (S₁ ∩ S₂).powerset, (∏ p ∈ U, hFun g p)⁻¹ := by
    rw [← prod_inv_distrib]
    have : ∀ p ∈ S₁ ∩ S₂, (g p)⁻¹ = 1 + (hFun g p)⁻¹ := by
      intro p hp
      have hp' : p ∈ Q := h₁ (mem_inter.mp hp).1
      have a := hg0 p hp'; have b := hg1 p hp'
      unfold hFun; rw [inv_div]; field_simp; ring
    rw [prod_congr rfl this, prod_one_add]
    exact sum_congr rfl fun U _ => by rw [prod_inv_distrib]
  have hsum : ∑ U ∈ Q.powerset, (if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0)
      = ∑ U ∈ (S₁ ∩ S₂).powerset, (∏ p ∈ U, hFun g p)⁻¹ := by
    rw [← sum_filter]
    congr 1
    ext U; simp only [mem_filter, mem_powerset, subset_inter_iff]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨h.1.trans h₁, h⟩
  have hne : (∏ p ∈ S₁ ∩ S₂, g p) ≠ 0 :=
    (prod_pos fun p hp => hg0 p (h₁ (mem_inter.mp hp).1)).ne'
  rw [hsum, ← hinv, ← prod_union_inter (s₁ := S₁) (s₂ := S₂)]
  field_simp

/-- The Selberg quadratic form evaluated at the optimal weights equals `1 / G`. -/
theorem selberg_mainTerm (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D) :
    ∑ S₁ ∈ D, ∑ S₂ ∈ D, selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
      = 1 / selbergG g D := by
  set G := selbergG g D with hG
  set a : Finset ι → ℝ := fun S => selbergWeight g D S * ∏ p ∈ S, g p
  set w : Finset ι → ℝ := fun U => (∏ p ∈ U, hFun g p)⁻¹
  have hG1 : 1 ≤ G := one_le_selbergG hg0 hg1 hDQ hemp
  have e1 : ∀ S₁ ∈ D, ∀ S₂ ∈ D,
      selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
        = ∑ U ∈ Q.powerset, w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0)) := by
    intro S₁ h₁ S₂ h₂
    rw [prod_union_eq hg0 hg1 (hDQ _ h₁) (hDQ _ h₂), mul_sum, mul_sum]
    refine sum_congr rfl fun U _ => ?_
    by_cases u1 : U ⊆ S₁ <;> by_cases u2 : U ⊆ S₂ <;> simp [u1, u2, a, w] <;> ring
  rw [sum_congr rfl fun S₁ h₁ => sum_congr rfl fun S₂ h₂ => e1 S₁ h₁ S₂ h₂]
  have eswap : ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∑ U ∈ Q.powerset,
      w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0))
      = ∑ U ∈ Q.powerset, w U * ((∑ S ∈ D with U ⊆ S, a S) * (∑ S ∈ D with U ⊆ S, a S)) := by
    simp_rw [sum_filter, sum_mul_sum, mul_sum]
    conv_lhs => arg 2; ext S₁; rw [sum_comm]
    rw [sum_comm]
  rw [eswap]
  have hy : ∀ U, ∑ S ∈ D with U ⊆ S, a S
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0 :=
    selbergY hg0 hDQ hdown
  simp_rw [hy]
  have e3 : ∀ U ∈ Q.powerset, w U * ((if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0) *
      (if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0))
      = if U ∈ D then (∏ p ∈ U, hFun g p) / G ^ 2 else 0 := by
    intro U hU
    split_ifs with hUD
    · have hpos := prod_hFun_pos hg0 hg1 (hDQ U hUD)
      simp only [w]
      field_simp
      rw [← pow_mul, mul_comm (U.card) 2, pow_mul]; simp
    · simp
  rw [sum_congr rfl e3, ← sum_filter]
  have : Q.powerset.filter (fun U => U ∈ D) = D := by
    ext U; simp only [mem_filter, mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨hDQ U h, h⟩⟩
  rw [this, ← sum_div]
  change G / G ^ 2 = 1 / G
  field_simp

/-- The optimal Selberg weights satisfy `|λ_S| ≤ 1`. -/
theorem abs_selbergWeight_le (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    {S : Finset ι} (hS : S ∈ D) : |selbergWeight g D S| ≤ 1 := by
  set G := selbergG g D with hG
  set hp : Finset ι → ℝ := fun T => ∏ p ∈ T, hFun g p
  have hG1 : 1 ≤ G := one_le_selbergG hg0 hg1 hDQ hemp
  have hSQ := hDQ S hS
  have hnn : ∀ T ⊆ Q, 0 ≤ hp T := fun T hT => (prod_hFun_pos hg0 hg1 hT).le
  have hginv : 0 < ∏ p ∈ S, (g p)⁻¹ := prod_pos fun p h => inv_pos.mpr (hg0 p (hSQ h))
  have habs : |selbergWeight g D S|
      = (∏ p ∈ S, (g p)⁻¹) * (∑ T ∈ D with S ⊆ T, hp T) / G := by
    unfold selbergWeight
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hginv, abs_of_pos (by linarith : (0:ℝ) < G),
      abs_of_nonneg (sum_nonneg fun T hT => hnn T (hDQ T (mem_filter.mp hT).1))]
    ring
  rw [habs, div_le_one (by linarith)]
  have key : ∀ T ∈ D.filter (fun T => S ⊆ T),
      (∏ p ∈ S, (g p)⁻¹) * hp T = ∑ W ∈ S.powerset, hp (W ∪ (T \ S)) := by
    intro T hT
    have hST := (mem_filter.mp hT).2
    have h1 : hp T = hp S * hp (T \ S) := by
      simp only [hp]; rw [mul_comm, prod_sdiff hST]
    have h2 : (∏ p ∈ S, (g p)⁻¹) * hp S = ∏ p ∈ S, (1 + hFun g p) := by
      simp only [hp]; rw [← prod_mul_distrib]
      refine prod_congr rfl fun p h => ?_
      have a := hg0 p (hSQ h); have b := hg1 p (hSQ h)
      have c : 1 - g p ≠ 0 := by linarith
      unfold hFun; field_simp; ring
    rw [h1, ← mul_assoc, h2, prod_one_add, sum_mul]
    refine sum_congr rfl fun W hW => ?_
    simp only [hp]
    rw [prod_union]
    exact disjoint_of_subset_left (mem_powerset.mp hW) disjoint_sdiff
  rw [mul_sum, sum_congr rfl key, sum_comm, ← sum_product']
  rw [← sum_image (s := S.powerset ×ˢ D.filter (fun T => S ⊆ T)) (g := fun x => x.1 ∪ (x.2 \ S))
    (f := hp)]
  · apply sum_le_sum_of_subset_of_nonneg
    · intro U hU
      simp only [mem_image, mem_product, mem_powerset, mem_filter] at hU
      obtain ⟨⟨W, T⟩, ⟨hW, hT, _⟩, rfl⟩ := hU
      exact hdown T hT _ (union_subset (hW.trans (by assumption)) sdiff_subset)
    · intro U hU _
      exact hnn U (hDQ U hU)
  · intro x hx y hy hxy
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powerset, mem_filter] at hx hy
    simp only at hxy
    have e1 : x.1 = (x.1 ∪ (x.2 \ S)) ∩ S := by
      rw [union_inter_distrib_right, sdiff_inter_self, union_empty, inter_eq_left.mpr hx.1]
    have e2 : y.1 = (y.1 ∪ (y.2 \ S)) ∩ S := by
      rw [union_inter_distrib_right, sdiff_inter_self, union_empty, inter_eq_left.mpr hy.1]
    have f1 : x.2 = S ∪ (x.1 ∪ (x.2 \ S)) := by
      rw [← union_assoc, union_eq_left.mpr hx.1, union_sdiff_of_subset hx.2.2]
    have f2 : y.2 = S ∪ (y.1 ∪ (y.2 \ S)) := by
      rw [← union_assoc, union_eq_left.mpr hy.1, union_sdiff_of_subset hy.2.2]
    exact Prod.ext (by rw [e1, e2, hxy]) (by rw [f1, f2, hxy])

theorem selbergWeight_empty (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : selbergWeight g D ∅ = 1 := by
  have hG1 : 1 ≤ selbergG g D := one_le_selbergG hg0 hg1 hDQ hemp
  unfold selbergWeight
  simp only [card_empty, pow_zero, prod_empty, one_mul, empty_subset, filter_true_of_mem,
    implies_true]
  change 1 / selbergG g D * selbergG g D = 1
  field_simp

/-- **Selberg's upper-bound sieve, abstract form.**

`A` is a finite family of objects, `E a` is the set of primes dividing `a`, `Q` is the finite
set of sieving primes, and `D` is any down-closed family of subsets of `Q` containing `∅` (the
support of the Selberg weights; for the classical sieve, the sets of primes with product `< z`).
If for every `S ⊆ Q` the number of `a` divisible by all of `S` is `X * Π_{p∈S} g p + r S`, with
`0 < g p < 1`, then the number of `a` free of all primes of `Q` is at most
`X / G + Σ_{S₁, S₂ ∈ D} |r (S₁ ∪ S₂)|`, where `G = selbergG g D`. -/
theorem selberg_sieve_abstract {α : Type*} (A : Finset α) (E : α → Finset ι)
    (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    (X : ℝ) (r : Finset ι → ℝ)
    (hr : ∀ S ⊆ Q, ((A.filter (fun a => S ⊆ E a)).card : ℝ) = X * ∏ p ∈ S, g p + r S) :
    ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ X / selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
  set lam := selbergWeight g D
  have step1 : ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ ∑ a ∈ A, (∑ S ∈ D, if S ⊆ E a then lam S else 0) ^ 2 := by
    rw [card_filter]; push_cast
    refine sum_le_sum fun a _ => ?_
    split_ifs with hd
    · have : (∑ S ∈ D, if S ⊆ E a then lam S else 0) = lam ∅ := by
        have e := sum_ite_eq' D ∅ lam
        rw [if_pos hemp] at e
        rw [← e]
        refine sum_congr rfl fun S hS => ?_
        by_cases hS0 : S = ∅
        · subst hS0; simp
        · have : ¬ S ⊆ E a := by
            intro h
            apply hS0
            exact subset_empty.mp fun x hx =>
              (disjoint_left.mp hd (hDQ S hS hx) (h hx)).elim
          simp [this, hS0, Ne.symm hS0]
      have e1 : lam ∅ = 1 := selbergWeight_empty hg0 hg1 hDQ hemp
      rw [this, e1]; norm_num
    · positivity
  have step2 : ∑ a ∈ A, (∑ S ∈ D, if S ⊆ E a then lam S else 0) ^ 2
      = ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ *
          ((A.filter (fun a => S₁ ∪ S₂ ⊆ E a)).card : ℝ) := by
    simp_rw [sq, sum_mul_sum, card_filter]
    push_cast
    rw [sum_comm]
    refine sum_congr rfl fun S₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun S₂ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases h1 : S₁ ⊆ E a <;> by_cases h2 : S₂ ⊆ E a <;> simp [h1, h2, union_subset_iff]
  have step3 : ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ *
          ((A.filter (fun a => S₁ ∪ S₂ ⊆ E a)).card : ℝ)
      = X * (∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * ∏ p ∈ S₁ ∪ S₂, g p)
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * r (S₁ ∪ S₂) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S₁ h₁ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S₂ h₂ => ?_
    rw [hr _ (union_subset (hDQ _ h₁) (hDQ _ h₂))]; ring
  have step4 : ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * r (S₁ ∪ S₂)
      ≤ ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
    refine sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => ?_
    have a1 := abs_selbergWeight_le hg0 hg1 hDQ hdown hemp h₁
    have a2 := abs_selbergWeight_le hg0 hg1 hDQ hdown hemp h₂
    calc lam S₁ * lam S₂ * r (S₁ ∪ S₂) ≤ |lam S₁ * lam S₂ * r (S₁ ∪ S₂)| := le_abs_self _
      _ = |lam S₁| * |lam S₂| * |r (S₁ ∪ S₂)| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * 1 * |r (S₁ ∪ S₂)| := by gcongr
      _ = _ := by ring
  rw [selberg_mainTerm hg0 hg1 hDQ hdown hemp] at step3
  calc _ ≤ _ := step1
    _ = _ := step2
    _ = _ := step3
    _ ≤ X / selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
      rw [mul_one_div]; linarith

end Abstract
/-! ## Counting residue conditions -/


theorem count_periodic_mul (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hper : ∀ n, P n ↔ P (n % m)) (q : ℕ) :
    Nat.count P (m * q) = q * Nat.count P m := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hfun : (fun k => P (m * q + k)) = P := by
      funext k; apply propext
      rw [hper (m * q + k), hper k, Nat.mul_add_mod]
    rw [Nat.mul_succ, Nat.count_add, ih]
    have : Nat.count (fun k => P (m * q + k)) m = Nat.count P m := by
      simp_rw [hfun]
    rw [this]; ring

/-- Counting a periodic set in an initial segment: if `P` is `m`-periodic with `K` solutions
in `[0, m)`, then the number of solutions in `[0, N)` is `N K / m` up to an error of at most `K`. -/
theorem card_filter_range_periodic (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hm : 0 < m)
    (hper : ∀ n, P n ↔ P (n % m)) (N : ℕ) :
    |(((range N).filter P).card : ℝ) - N * ((range m).filter P).card / m|
      ≤ ((range m).filter P).card := by
  rw [← Nat.count_eq_card_filter_range, ← Nat.count_eq_card_filter_range]
  set K := Nat.count P m
  have hN : N = m * (N / m) + N % m := (Nat.div_add_mod N m).symm
  have hc : Nat.count P N = (N / m) * K + Nat.count P (N % m) := by
    conv_lhs => rw [hN]
    rw [Nat.count_add, count_periodic_mul P hper]
    congr 1
    congr 1
    funext k; apply propext
    rw [hper (m * (N / m) + k), hper k, Nat.mul_add_mod]
  have hle : Nat.count P (N % m) ≤ K := Nat.count_monotone P (Nat.mod_lt N hm).le
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsR : ((N % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt N hm
  have hNR : (N : ℝ) = m * ((N / m : ℕ) : ℝ) + ((N % m : ℕ) : ℝ) := by exact_mod_cast hN
  rw [hc, abs_le]
  push_cast
  have hleR : ((Nat.count P (N % m) : ℕ) : ℝ) ≤ K := by exact_mod_cast hle
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have e : (N : ℝ) * K / m = ((N / m : ℕ) : ℝ) * K + ((N % m : ℕ) : ℝ) * K / m := by
    rw [hNR]; field_simp
  have h2 : ((N % m : ℕ) : ℝ) * K / m ≤ K := by
    rw [div_le_iff₀ hmR]; nlinarith
  have h3 : 0 ≤ ((N % m : ℕ) : ℝ) * K / m := by positivity
  rw [e]
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.count P (N % m))]


theorem card_filter_range_mul (F : ℕ → Prop) [DecidablePred F] {p : ℕ} (hp : 0 < p) (m : ℕ) :
    ((range (p * m)).filter F).card
      = ∑ j ∈ range p, ((range m).filter (fun t => F (j + p * t))).card := by
  have : ((range (p * m)).filter F).card
      = ((range p ×ˢ range m).filter (fun x => F (x.1 + p * x.2))).card := by
    refine Finset.card_nbij' (fun r => (r % p, r / p)) (fun x => x.1 + p * x.2) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hr ⊢
      refine ⟨⟨Nat.mod_lt _ hp, ?_⟩, by rw [Nat.mod_add_div]; exact hr.2⟩
      exact Nat.div_lt_of_lt_mul hr.1
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hx ⊢
      refine ⟨?_, hx.2⟩
      calc x.1 + p * x.2 < p + p * x.2 := by omega
        _ = p * (x.2 + 1) := by ring
        _ ≤ p * m := Nat.mul_le_mul_left _ hx.1.2
    · intro r _
      simp only [Nat.mod_add_div]
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hx
      simp only
      refine Prod.ext ?_ ?_
      · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx.1.1]
      · simp only [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx.1.1, zero_add]
  rw [this, card_filter, sum_product]
  refine sum_congr rfl fun j _ => ?_
  rw [card_filter]

theorem card_filter_range_shift (P : ℕ → Prop) [DecidablePred P] {m p : ℕ} (hm : 0 < m) (hpm : Nat.Coprime p m)
    (hper : ∀ n, P n ↔ P (n % m)) (j : ℕ) :
    ((range m).filter (fun t => P (j + p * t))).card = ((range m).filter P).card := by
  set f : ℕ → ℕ := fun t => (j + p * t) % m
  have hinj : Set.InjOn f (range m) := by
    intro t ht t' ht' h
    simp only [coe_range, Set.mem_Iio] at ht ht'
    have h1 : j + p * t ≡ j + p * t' [MOD m] := h
    have h2 := Nat.ModEq.add_left_cancel' j h1
    have h3 := Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hpm) h2
    have := Nat.mod_eq_of_lt ht; have := Nat.mod_eq_of_lt ht'
    unfold Nat.ModEq at h3; omega
  have himg : (range m).image f = range m := by
    apply eq_of_subset_of_card_le
    · intro u hu
      simp only [mem_image, mem_range] at hu ⊢
      obtain ⟨t, _, rfl⟩ := hu
      exact Nat.mod_lt _ hm
    · rw [card_image_of_injOn hinj]
  have hfilt : (range m).filter (fun t => P (j + p * t)) = (range m).filter (fun t => P (f t)) := by
    refine filter_congr fun t _ => ?_
    simp only [f]; exact hper _
  have himg2 : (range m).filter P = ((range m).filter (fun t => P (f t))).image f := by
    ext u
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hu, hP⟩
      rw [← himg] at hu
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
      exact ⟨t, ⟨ht, hP⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hP⟩, rfl⟩
      exact ⟨mem_range.mpr (Nat.mod_lt _ hm), hP⟩
  rw [hfilt, himg2, card_image_of_injOn (hinj.mono (filter_subset _ _))]

/-- Chinese remainder count: if each condition `C p` is `p`-periodic, the number of residues
modulo `Π_{p∈S} p` satisfying all of them is `Π_{p∈S} ω(p)`. -/
theorem card_filter_range_prod (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (hSc : (S : Set ℕ).Pairwise Nat.Coprime) :
    ((range (∏ p ∈ S, p)).filter (fun r => ∀ p ∈ S, C p r)).card
      = ∏ p ∈ S, ((range p).filter (C p)).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, 0 < q := fun q hq => hS q (mem_insert_of_mem hq)
    have hSc' : (S : Set ℕ).Pairwise Nat.Coprime := hSc.mono (by simp)
    have hm : 0 < ∏ q ∈ S, q := prod_pos fun q hq => hS' q hq
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq =>
      hSc (by simp) (by simp [hq]) (fun h => hpS (h ▸ hq))
    rw [prod_insert hpS, prod_insert hpS, card_filter_range_mul (fun r => ∀ q ∈ insert p S, C q r) hp, ← ih hS' hSc']
    have hperS : ∀ n, (∀ q ∈ S, C q n) ↔ (∀ q ∈ S, C q (n % ∏ q ∈ S, q)) := by
      intro n
      refine forall₂_congr fun q hq => ?_
      have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
      rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
    have step : ∀ j ∈ range p,
        ((range (∏ q ∈ S, q)).filter (fun t => ∀ q ∈ insert p S, C q (j + p * t))).card
          = if C p j then ((range (∏ q ∈ S, q)).filter (fun r => ∀ q ∈ S, C q r)).card else 0 := by
      intro j hj
      have hj' : ∀ t, C p (j + p * t) ↔ C p j := by
        intro t
        rw [hper p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hj)]
      simp_rw [forall_mem_insert, hj']
      split_ifs with hc
      · simp only [hc, true_and]
        convert card_filter_range_shift (fun n => ∀ q ∈ S, C q n) hm hcop hperS j using 2 <;> (ext; simp)
      · simp [hc]
    rw [sum_congr rfl step, ← sum_filter, sum_const, smul_eq_mul]

/-- The number `ω(p)` of residues `r ∈ [0, p)` that are removed by the local condition `C p`. -/
private noncomputable def omega (C : ℕ → ℕ → Prop) (p : ℕ) : ℕ := ((range p).filter (C p)).card

/-- The classical Selberg support: sets of primes from `Q` whose product is `< z`. -/
private noncomputable def levelFamily (Q : Finset ℕ) (z : ℕ) : Finset (Finset ℕ) :=
  Q.powerset.filter (fun S => ∏ p ∈ S, p < z)

/-- The number of `n < N` meeting every condition `C p`, `p ∈ S`, is `N Π_{p∈S} ω(p)/p` up to an
error of at most `Π_{p∈S} ω(p)`. -/
theorem card_residue_error (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (hSc : (S : Set ℕ).Pairwise Nat.Coprime) (N : ℕ) :
    |(((range N).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
        - N * ∏ p ∈ S, ((omega C p : ℝ) / p)| ≤ ∏ p ∈ S, (omega C p : ℝ) := by
  have hm : 0 < ∏ p ∈ S, p := prod_pos fun p hp => hS p hp
  have hper' : ∀ n, (∀ p ∈ S, C p n) ↔ (∀ p ∈ S, C p (n % ∏ q ∈ S, q)) := by
    intro n
    refine forall₂_congr fun q hq => ?_
    have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
    rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
  have hcount := card_filter_range_periodic (fun n => ∀ p ∈ S, C p n) hm hper' N
  have hK := card_filter_range_prod C hper S hS hSc
  have hK' : (((range (∏ p ∈ S, p)).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
      = ∏ p ∈ S, (omega C p : ℝ) := by
    have e : ∏ i ∈ S, omega C i = ∏ p ∈ S, ((range p).filter (C p)).card := rfl
    rw [← Nat.cast_prod, e, ← hK]
  rw [hK'] at hcount
  convert hcount using 3
  rw [prod_div_distrib]; push_cast; ring

/-- **Selberg's sieve for residue conditions.** For each prime `p ∈ Q` let `C p` be a
`p`-periodic condition on `ℕ` holding for `ω(p)` residues, with `0 < ω(p) < p`. Then the number
of `n < N` satisfying no condition `C p`, `p ∈ Q`, is at most
`N / G + Σ_{S₁,S₂ ∈ D} Π_{p ∈ S₁ ∪ S₂} ω(p)`, with `G = selbergG (ω/p) D`, for any down-closed
support family `D ∋ ∅` of subsets of `Q`. -/
theorem selberg_residue (N : ℕ) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 0 < p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p)
    (D : Finset (Finset ℕ)) (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D)
    (hemp : ∅ ∈ D) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) D
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) := by
  set g : ℕ → ℝ := fun p => (omega C p : ℝ) / p
  have hg0 : ∀ p ∈ Q, 0 < g p := fun p hp =>
    div_pos (by exact_mod_cast hω0 p hp) (by exact_mod_cast hQ p hp)
  have hg1 : ∀ p ∈ Q, g p < 1 := fun p hp => by
    have : (0 : ℝ) < p := by exact_mod_cast hQ p hp
    simp only [g]; rw [div_lt_one this]; exact_mod_cast hω1 p hp
  set E : ℕ → Finset ℕ := fun n => Q.filter (fun p => C p n)
  set r : Finset ℕ → ℝ := fun S =>
    (((range N).filter (fun n => S ⊆ E n)).card : ℝ) - N * ∏ p ∈ S, g p
  have key := selberg_sieve_abstract (range N) E hg0 hg1 hDQ hdown hemp (N : ℝ) r
    (fun S _ => by simp only [r]; rw [add_sub_cancel])
  have hrem : ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)|
      ≤ ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) := by
    refine sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => ?_
    have hSQ : S₁ ∪ S₂ ⊆ Q := union_subset (hDQ _ h₁) (hDQ _ h₂)
    have hc : ((range N).filter (fun n => S₁ ∪ S₂ ⊆ E n)).card
        = ((range N).filter (fun n => ∀ p ∈ S₁ ∪ S₂, C p n)).card := by
      congr 1; ext n
      simp only [E, mem_filter, subset_iff]
      exact ⟨fun h => ⟨h.1, fun p hp => (h.2 hp).2⟩, fun h => ⟨h.1, fun p hp => ⟨hSQ hp, h.2 p hp⟩⟩⟩
    have := card_residue_error C hper (S₁ ∪ S₂) (fun p hp => hQ p (hSQ hp))
      (hQc.mono (by exact_mod_cast hSQ)) N
    simp only [r]; rw [hc]
    exact this
  have k2 := key.trans (add_le_add le_rfl hrem)
  have hc : ((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card
      = ((range N).filter (fun n => Disjoint Q (E n))).card := by
    congr 1; ext n
    simp only [E, disjoint_left, mem_filter, not_and]
    exact ⟨fun h => ⟨h.1, fun p hp _ => h.2 p hp⟩, fun h => ⟨h.1, fun p hp => h.2 hp hp⟩⟩
  have hc' : (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      = (((range N).filter (fun n => Disjoint Q (E n))).card : ℝ) := by
    exact_mod_cast hc
  rw [hc']
  exact k2

theorem levelFamily_subset {Q : Finset ℕ} {z : ℕ} : ∀ S ∈ levelFamily Q z, S ⊆ Q :=
  fun S hS => mem_powerset.mp (mem_filter.mp hS).1

theorem levelFamily_down {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 0 < p) {z : ℕ} :
    ∀ S ∈ levelFamily Q z, ∀ T ⊆ S, T ∈ levelFamily Q z := by
  intro S hS T hT
  simp only [levelFamily, mem_filter, mem_powerset] at hS ⊢
  refine ⟨hT.trans hS.1, lt_of_le_of_lt ?_ hS.2⟩
  exact prod_le_prod_of_subset_of_one_le' hT fun p hp _ => hQ p (hS.1 hp)

theorem empty_mem_levelFamily {Q : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) : ∅ ∈ levelFamily Q z := by
  simp only [levelFamily, mem_filter, empty_mem_powerset, prod_empty, true_and]; omega

/-- Distinct subsets of a pairwise coprime family of numbers `≥ 2` have distinct products. -/
theorem prod_injOn {Q : Finset ℕ} (hQ2 : ∀ p ∈ Q, 2 ≤ p) (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    {S T : Finset ℕ} (hS : S ⊆ Q) (hT : T ⊆ Q) (h : ∏ p ∈ S, p = ∏ p ∈ T, p) : S = T := by
  have key : ∀ {S T : Finset ℕ}, S ⊆ Q → T ⊆ Q → ∏ p ∈ S, p = ∏ p ∈ T, p → S ⊆ T := by
    intro S T hS hT h p hp
    by_contra hpT
    have hdvd : p ∣ ∏ q ∈ T, q := h ▸ dvd_prod_of_mem (fun i : ℕ => i) hp
    have hcop : Nat.Coprime p (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq =>
      hQc (hS hp) (hT hq) (fun e => hpT (e ▸ hq))
    have := Nat.Coprime.eq_one_of_dvd hcop hdvd
    have := hQ2 p (hS hp)
    omega
  exact Subset.antisymm (key hS hT h) (key hT hS h.symm)

theorem card_levelFamily_le {Q : Finset ℕ} (hQ2 : ∀ p ∈ Q, 2 ≤ p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime) (z : ℕ) :
    (levelFamily Q z).card ≤ z := by
  have := card_le_card_of_injOn (s := levelFamily Q z) (t := range z) (fun S => ∏ p ∈ S, p)
    (fun S hS => by
      simp only [levelFamily, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS
      simp only [coe_range, Set.mem_Iio]; exact hS.2)
    (fun S hS T hT h => by
      simp only [levelFamily, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS hT
      exact prod_injOn hQ2 hQc hS.1 hT.1 h)
  simpa using this

/-- **Selberg's sieve at level `z`, with a crude explicit remainder.** With the classical support
`levelFamily Q z` (products of primes `< z`), the number of `n < N` meeting no condition `C p`,
`p ∈ Q`, is at most `N / G + z ^ 4`. -/
theorem selberg_residue_level (N z : ℕ) (hz : 2 ≤ z) (Q : Finset ℕ) (hQ2 : ∀ p ∈ Q, 2 ≤ p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) (levelFamily Q z) + (z : ℝ) ^ 4 := by
  have hQ : ∀ p ∈ Q, 0 < p := fun p hp => by have := hQ2 p hp; omega
  have key := selberg_residue N Q hQ hQc C hper hω0 hω1 (levelFamily Q z) levelFamily_subset
    (levelFamily_down hQ) (empty_mem_levelFamily hz)
  refine key.trans (add_le_add le_rfl ?_)
  have hterm : ∀ S₁ ∈ levelFamily Q z, ∀ S₂ ∈ levelFamily Q z,
      ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) ≤ (z : ℝ) ^ 2 := by
    intro S₁ h₁ S₂ h₂
    have h₁' := h₁; have h₂' := h₂
    simp only [levelFamily, mem_filter, mem_powerset] at h₁' h₂'
    have hSQ : S₁ ∪ S₂ ⊆ Q := union_subset h₁'.1 h₂'.1
    have a : ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) ≤ ∏ p ∈ S₁ ∪ S₂, (p : ℝ) :=
      prod_le_prod (fun p _ => by positivity)
        (fun p hp => by exact_mod_cast (hω1 p (hSQ hp)).le)
    have b : ∏ p ∈ S₁ ∪ S₂, p ≤ (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p := by
      rw [← prod_union_inter]
      exact Nat.le_mul_of_pos_right _ (prod_pos fun p hp => hQ p (h₁'.1 (mem_inter.mp hp).1))
    have c : (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p ≤ z * z :=
      Nat.mul_le_mul h₁'.2.le h₂'.2.le
    have : ((∏ p ∈ S₁ ∪ S₂, p : ℕ) : ℝ) ≤ (z : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast b.trans c
    push_cast at this
    linarith
  calc ∑ S₁ ∈ levelFamily Q z, ∑ S₂ ∈ levelFamily Q z, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ)
      ≤ ∑ S₁ ∈ levelFamily Q z, ∑ S₂ ∈ levelFamily Q z, (z : ℝ) ^ 2 :=
        sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => hterm S₁ h₁ S₂ h₂
    _ = ((levelFamily Q z).card : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ (z : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        have h1 : ((levelFamily Q z).card : ℝ) ≤ z := by exact_mod_cast card_levelFamily_le hQ2 hQc z
        have h0 : (0 : ℝ) ≤ ((levelFamily Q z).card : ℝ) := Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) (by positivity)
    _ = (z : ℝ) ^ 4 := by ring

/-- `selbergG` only depends on `g` on the primes of `Q`. -/
theorem selbergG_congr {Q : Finset ℕ} {D : Finset (Finset ℕ)} (hDQ : ∀ S ∈ D, S ⊆ Q)
    {g g' : ℕ → ℝ} (h : ∀ p ∈ Q, g p = g' p) : selbergG g D = selbergG g' D := by
  unfold selbergG hFun
  exact sum_congr rfl fun S hS => prod_congr rfl fun p hp => by rw [h p (hDQ S hS hp)]

/-! ## Selberg's G ≥ log z for the one-dimensional prime sieve -/

theorem hFun_inv_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ hFun (fun p : ℕ => 1 / (p : ℝ)) p := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp
  unfold hFun
  apply div_nonneg (by positivity)
  rw [sub_nonneg, div_le_one (by linarith)]; linarith

/-- Truncated geometric series: `Σ_{1 ≤ k < K} p^{-k} ≤ 1/(p-1) = h(p)`. -/
theorem geom_le_hFun {p : ℕ} (hp : 2 ≤ p) (K : ℕ) :
    ∑ k ∈ Ico 1 K, (1 / (p : ℝ)) ^ k ≤ hFun (fun p : ℕ => 1 / (p : ℝ)) p := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have := geom_sum_Ico_le_of_lt_one (m := 1) (n := K) (x := 1 / (p : ℝ)) (by positivity)
    (by rw [div_lt_one (by linarith)]; linarith)
  simpa [hFun] using this

/-- For a set `S` of primes, the `m < z` with prime support exactly `S` contribute at most
`Π_{p∈S} 1/(p-1)` to the harmonic sum. -/
theorem sum_fiber_le_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (z : ℕ) :
    ∑ m ∈ (Ico 1 z).filter (fun m => m.primeFactors = S), 1 / (m : ℝ)
      ≤ ∏ p ∈ S, hFun (fun p : ℕ => 1 / (p : ℝ)) p := by
  set F := (Ico 1 z).filter (fun m => m.primeFactors = S)
  set φ : ℕ → ((a : ℕ) → a ∈ S → ℕ) := fun m => fun p _ => m.factorization p
  have hF : ∀ m ∈ F, m ≠ 0 ∧ m < z ∧ m.primeFactors = S := by
    intro m hm
    simp only [F, mem_filter, mem_Ico] at hm
    exact ⟨by omega, hm.1.2, hm.2⟩
  have hinj : Set.InjOn φ F := by
    intro m hm m' hm' h
    obtain ⟨h0, -, hpf⟩ := hF m hm
    obtain ⟨h0', -, hpf'⟩ := hF m' hm'
    refine Nat.eq_of_factorization_eq h0 h0' fun p => ?_
    by_cases hp : p ∈ S
    · exact congrFun (congrFun h p) hp
    · have a : p ∉ m.factorization.support := by rw [Nat.support_factorization, hpf]; exact hp
      have b : p ∉ m'.factorization.support := by rw [Nat.support_factorization, hpf']; exact hp
      rw [Finsupp.notMem_support_iff.mp a, Finsupp.notMem_support_iff.mp b]
  have himg : F.image φ ⊆ S.pi (fun _ => Ico 1 z) := by
    intro f hf
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hf
    obtain ⟨h0, hz, hpf⟩ := hF m hm
    rw [mem_pi]
    intro p hp
    simp only [φ, mem_Ico]
    have hp' : p ∈ m.factorization.support := by rw [Nat.support_factorization, hpf]; exact hp
    exact ⟨Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp'),
      (Nat.factorization_lt p h0).trans hz⟩
  have hterm : ∀ m ∈ F, ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (φ m x.1 x.2) = 1 / (m : ℝ) := by
    intro m hm
    obtain ⟨h0, -, hpf⟩ := hF m hm
    simp only [φ]
    rw [prod_attach S (fun p => (1 / (p : ℝ)) ^ m.factorization p)]
    have e : (m : ℝ) = ∏ p ∈ S, (p : ℝ) ^ m.factorization p := by
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization h0]
      rw [hpf]; push_cast; rfl
    rw [e]; simp only [div_pow, one_pow]; rw [prod_div_distrib, prod_const_one]
  have hnn : ∀ f ∈ S.pi (fun _ => Ico 1 z),
      0 ≤ ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2) := fun f _ =>
    prod_nonneg fun x _ => by positivity
  calc ∑ m ∈ F, 1 / (m : ℝ)
      = ∑ m ∈ F, ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (φ m x.1 x.2) :=
        (sum_congr rfl hterm).symm
    _ = ∑ f ∈ F.image φ, ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2) :=
        (sum_image (f := fun f => ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2)) hinj).symm
    _ ≤ ∑ f ∈ S.pi (fun _ => Ico 1 z), ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2) :=
        sum_le_sum_of_subset_of_nonneg himg fun f hf _ => hnn f hf
    _ = ∏ p ∈ S, ∑ k ∈ Ico 1 z, (1 / (p : ℝ)) ^ k :=
        (prod_sum S (fun _ => Ico 1 z) (fun p k => (1 / (p : ℝ)) ^ k)).symm
    _ ≤ ∏ p ∈ S, hFun (fun p : ℕ => 1 / (p : ℝ)) p :=
        prod_le_prod (fun p _ => sum_nonneg fun k _ => by positivity)
          (fun p hp => geom_le_hFun (hS p hp).two_le z)

/-- **Selberg's `G` dominates the harmonic sum** (one-dimensional prime case). If `Q` is a set
of primes containing every prime `< z`, then with `g(p) = 1/p`,
`Σ_{1 ≤ m < z} 1/m ≤ G = Σ_{S ⊆ Q, Π S < z} Π_{p∈S} 1/(p-1)`. -/
theorem harmonic_le_selbergG (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (z : ℕ) (hQz : ∀ p, p.Prime → p < z → p ∈ Q) :
    ∑ m ∈ Ico 1 z, 1 / (m : ℝ) ≤ selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z) := by
  have hmaps : ∀ m ∈ Ico 1 z, m.primeFactors ∈ levelFamily Q z := by
    intro m hm
    rw [mem_Ico] at hm
    have h0 : m ≠ 0 := by omega
    simp only [levelFamily, mem_filter, mem_powerset]
    refine ⟨fun p hp => ?_, ?_⟩
    · have hpp := Nat.prime_of_mem_primeFactors hp
      exact hQz p hpp (lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp))
        hm.2)
    · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)) hm.2
  rw [← sum_fiberwise_of_maps_to hmaps]
  unfold selbergG
  refine sum_le_sum fun S hS => ?_
  have hSQ : S ⊆ Q := mem_powerset.mp (mem_filter.mp hS).1
  exact sum_fiber_le_prod S (fun p hp => hQ p (hSQ hp)) z

/-- `log z ≤ Σ_{1 ≤ m < z} 1/m` for `z ≥ 1`. -/
theorem log_le_sum_Ico_inv (z : ℕ) (hz : 1 ≤ z) :
    Real.log z ≤ ∑ m ∈ Ico 1 z, 1 / (m : ℝ) := by
  obtain ⟨n, rfl⟩ : ∃ n, z = n + 1 := ⟨z - 1, by omega⟩
  have h := log_add_one_le_harmonic n
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  have e : Ico 1 (n + 1) = Icc 1 n := by ext; simp [mem_Ico, mem_Icc]
  rw [e]; simpa using h

/-- **`G ≥ log z`** for the one-dimensional prime sieve: `Q` a set of primes containing all
primes `< z`, `g(p) = 1/p`, support `levelFamily Q z`. -/
theorem log_le_selbergG (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (z : ℕ) (hz : 1 ≤ z) (hQz : ∀ p, p.Prime → p < z → p ∈ Q) :
    Real.log z ≤ selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z) :=
  (log_le_sum_Ico_inv z hz).trans (harmonic_le_selbergG Q hQ z hQz)

/-! ## Removing the primes dividing `q` from `G` -/

theorem selbergG_le_prod_mul (z q : ℕ) (hq : q ≠ 0) :
    selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily ((range z).filter Nat.Prime) z)
      ≤ (∏ p ∈ q.primeFactors, (1 + hFun (fun p : ℕ => 1 / (p : ℝ)) p)) *
        selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z) := by
  set g : ℕ → ℝ := fun p : ℕ => 1 / (p : ℝ)
  set P := q.primeFactors
  set LF := levelFamily ((range z).filter Nat.Prime) z
  set LFq := levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z
  set H : Finset ℕ → ℝ := fun S => ∏ p ∈ S, hFun g p
  have hH : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → 0 ≤ H S := fun S hS =>
    prod_nonneg fun p hp => hFun_inv_nonneg (hS p hp).two_le
  set ψ : Finset ℕ → Finset ℕ × Finset ℕ := fun S => (S ∩ P, S \ P)
  have hinj : Set.InjOn ψ LF := by
    intro S _ T _ h
    simp only [ψ, Prod.mk.injEq] at h
    rw [← sdiff_union_inter S P, ← sdiff_union_inter T P, h.1, h.2]
  have himg : LF.image ψ ⊆ P.powerset ×ˢ LFq := by
    intro x hx
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hx
    simp only [LF, levelFamily, mem_filter, mem_powerset] at hS
    simp only [ψ, mem_product, mem_powerset, LFq, levelFamily, mem_filter]
    refine ⟨inter_subset_right, ?_, ?_⟩
    · intro p hp
      rw [mem_sdiff] at hp
      have h1 := hS.1 hp.1
      rw [mem_filter] at h1 ⊢
      exact ⟨h1.1, h1.2, fun hd => hp.2 (Nat.mem_primeFactors.mpr ⟨h1.2, hd, hq⟩)⟩
    · refine lt_of_le_of_lt ?_ hS.2
      exact prod_le_prod_of_subset_of_one_le' sdiff_subset
        fun p hp _ => (mem_filter.mp (hS.1 hp)).2.one_lt.le
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hLFq : ∀ S ∈ LFq, ∀ p ∈ S, p.Prime := fun S hS p hp => by
    simp only [LFq, levelFamily, mem_filter, mem_powerset] at hS
    exact (mem_filter.mp (hS.1 hp)).2.1
  calc selbergG g LF = ∑ S ∈ LF, H (ψ S).1 * H (ψ S).2 := by
        unfold selbergG; refine sum_congr rfl fun S _ => ?_
        simp only [H, ψ]; rw [prod_inter_mul_prod_sdiff]
    _ = ∑ x ∈ LF.image ψ, H x.1 * H x.2 :=
        (sum_image (f := fun x => H x.1 * H x.2) hinj).symm
    _ ≤ ∑ x ∈ P.powerset ×ˢ LFq, H x.1 * H x.2 :=
        sum_le_sum_of_subset_of_nonneg himg fun x hx _ =>
          mul_nonneg (hH _ fun p hp => hPp p (mem_powerset.mp (mem_product.mp hx).1 hp))
            (hH _ (hLFq _ (mem_product.mp hx).2))
    _ = (∑ A ∈ P.powerset, H A) * ∑ B ∈ LFq, H B := by rw [sum_product, sum_mul_sum]
    _ = _ := by rw [prod_one_add]; rfl

/-- `φ(q)/q = Π_{p ∣ q} (1 - 1/p)` and `Π_{p∣q} (1 + h(p)) · φ(q)/q = 1` for `h(p) = 1/(p-1)`. -/
theorem prod_one_add_hFun_mul_totient (q : ℕ) (hq : q ≠ 0) :
    (∏ p ∈ q.primeFactors, (1 + hFun (fun p : ℕ => 1 / (p : ℝ)) p)) * ((Nat.totient q : ℝ) / q) = 1 := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors q)
  push_cast at h
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  rw [h, mul_div_cancel_left₀ _ hq0, ← prod_mul_distrib]
  refine prod_eq_one fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (p : ℝ) ≠ 0 := by linarith
  unfold hFun
  field_simp
  ring

/-- **Selberg's `G` for primes not dividing `q`:** `(φ(q)/q) log z ≤ G_q`, where
`G_q = Σ_{S ⊆ {p < z prime, p ∤ q}, Π S < z} Π_{p∈S} 1/(p-1)`. -/
theorem totient_mul_log_le_selbergG (z q : ℕ) (hz : 1 ≤ z) (hq : q ≠ 0) :
    (Nat.totient q : ℝ) / q * Real.log z
      ≤ selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z) := by
  have hG := log_le_selbergG ((range z).filter Nat.Prime) (fun p hp => (mem_filter.mp hp).2) z hz
    (fun p hp hpz => mem_filter.mpr ⟨mem_range.mpr hpz, hp⟩)
  have hsplit := selbergG_le_prod_mul z q hq
  have hone := prod_one_add_hFun_mul_totient q hq
  have hr : 0 ≤ (Nat.totient q : ℝ) / q := by positivity
  calc (Nat.totient q : ℝ) / q * Real.log z
      ≤ (Nat.totient q : ℝ) / q * selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter Nat.Prime) z) := mul_le_mul_of_nonneg_left hG hr
    _ ≤ (Nat.totient q : ℝ) / q * ((∏ p ∈ q.primeFactors, (1 + hFun (fun p : ℕ => 1 / (p : ℝ)) p)) *
        selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z)) :=
        mul_le_mul_of_nonneg_left hsplit hr
    _ = _ := by rw [← mul_assoc, mul_comm ((Nat.totient q : ℝ) / q), hone, one_mul]

/-- **Selberg sieve on `r + q j`.** The number of `j < N` with `r + q j` a prime `≥ z` is at most
`N / G_q + z^4` (no coprimality assumption on `r, q` needed). -/
theorem sifted_count (r q N z : ℕ) (hq : 1 ≤ q) (hz : 2 ≤ z) :
    (((range N).filter (fun j => (r + q * j).Prime ∧ z ≤ r + q * j)).card : ℝ)
      ≤ N / selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z) + (z : ℝ) ^ 4 := by
  set Q := (range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)
  have hQ2 : ∀ p ∈ Q, 2 ≤ p := fun p hp => (mem_filter.mp hp).2.1.two_le
  have hQc : (Q : Set ℕ).Pairwise Nat.Coprime := fun p hp p' hp' hne =>
    (Nat.coprime_primes (mem_filter.mp hp).2.1 (mem_filter.mp hp').2.1).mpr hne
  set C : ℕ → ℕ → Prop := fun ℓ j => ℓ ∣ r + q * j
  have hper : ∀ ℓ n, C ℓ n ↔ C ℓ (n % ℓ) := by
    intro ℓ n
    simp only [C]
    have e : r + q * n = (r + q * (n % ℓ)) + ℓ * (q * (n / ℓ)) := by
      conv_lhs => rw [← Nat.mod_add_div n ℓ]
      ring
    rw [e]
    exact Nat.dvd_add_left (dvd_mul_right _ _)
  have hω : ∀ ℓ ∈ Q, omega C ℓ = 1 := by
    intro ℓ hℓ
    have hℓp := (mem_filter.mp hℓ).2.1
    have hcop : Nat.Coprime q ℓ := ((Nat.Prime.coprime_iff_not_dvd hℓp).mpr (mem_filter.mp hℓ).2.2).symm
    have hP : ∀ n, ℓ ∣ n ↔ ℓ ∣ n % ℓ := fun n => (Nat.dvd_mod_iff (dvd_refl ℓ)).symm
    have := card_filter_range_shift (fun t => ℓ ∣ t) hℓp.pos hcop hP r
    unfold omega
    simp only [C]
    rw [this]
    have e : (range ℓ).filter (fun t => ℓ ∣ t) = {0} := by
      ext t
      simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; exact Nat.eq_zero_of_dvd_of_lt h2 h1
      · rintro rfl; exact ⟨hℓp.pos, dvd_zero ℓ⟩
    rw [e, card_singleton]
  have hω0 : ∀ p ∈ Q, 0 < omega C p := fun p hp => by rw [hω p hp]; omega
  have hω1 : ∀ p ∈ Q, omega C p < p := fun p hp => by rw [hω p hp]; have := hQ2 p hp; omega
  have key := selberg_residue_level N z hz Q hQ2 hQc C hper hω0 hω1
  have hG : selbergG (fun p => (omega C p : ℝ) / p) (levelFamily Q z)
      = selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z) :=
    selbergG_congr levelFamily_subset fun p hp => by rw [hω p hp]; simp
  rw [hG] at key
  refine le_trans ?_ key
  have hsub : (range N).filter (fun j => (r + q * j).Prime ∧ z ≤ r + q * j)
      ⊆ (range N).filter (fun n => ∀ p ∈ Q, ¬ C p n) := by
    intro j hj
    rw [mem_filter] at hj ⊢
    refine ⟨hj.1, fun ℓ hℓ hd => ?_⟩
    have hℓp := (mem_filter.mp hℓ).2.1
    have hℓz := mem_range.mp (mem_filter.mp hℓ).1
    rcases hj.2.1.eq_one_or_self_of_dvd ℓ hd with h | h
    · exact hℓp.one_lt.ne' h
    · omega
  have hcR : (((range N).filter (fun j => (r + q * j).Prime ∧ z ≤ r + q * j)).card : ℝ)
      ≤ (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  refine le_of_le_of_eq hcR ?_
  congr 2
  ext n; simp only [mem_filter]

/-- **Sieve form of Brun–Titchmarsh in progressions.** For `q ≥ 1`, `z ≥ 2` and any `a`,
`#{p ≤ x prime : p ≡ a (mod q)} ≤ z + (⌊x/q⌋ + 1) / ((φ(q)/q) log z) + z^4`. -/
theorem primes_AP_le_sieve (x q a z : ℕ) (hq : 1 ≤ q) (hz : 2 ≤ z) :
    (((range (x + 1)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ)
      ≤ z + ((x / q : ℕ) + 1 : ℝ) / ((Nat.totient q : ℝ) / q * Real.log z) + (z : ℝ) ^ 4 := by
  set A := (range (x + 1)).filter (fun p => p.Prime ∧ p % q = a % q)
  set B := (range (x / q + 1)).filter
    (fun j => (a % q + q * j).Prime ∧ z ≤ a % q + q * j)
  have hsub : A ⊆ (range z).filter Nat.Prime ∪ B.image (fun j => a % q + q * j) := by
    intro p hp
    simp only [A, mem_filter, mem_range] at hp
    rw [mem_union]
    by_cases hpz : p < z
    · left; exact mem_filter.mpr ⟨mem_range.mpr hpz, hp.2.1⟩
    · right
      refine mem_image.mpr ⟨p / q, ?_, ?_⟩
      · have e : a % q + q * (p / q) = p := by rw [← hp.2.2]; exact Nat.mod_add_div p q
        simp only [B, mem_filter, mem_range, e]
        refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)), hp.2.1, by omega⟩
      · rw [← hp.2.2]; exact Nat.mod_add_div p q
  have hcard : (A.card : ℝ) ≤ z + B.card := by
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 : ((range z).filter Nat.Prime).card ≤ z := (card_filter_le _ _).trans (card_range z).le
    have h3 := card_image_le (s := B) (f := fun j => a % q + q * j)
    have : A.card ≤ z + B.card := by omega
    exact_mod_cast this
  have hB := sifted_count (a % q) q (x / q + 1) z hq hz
  have hGq := totient_mul_log_le_selbergG z q (by omega) (by omega)
  have hlog : 0 < Real.log z := Real.log_pos (by exact_mod_cast hz)
  have hpos : 0 < (Nat.totient q : ℝ) / q * Real.log z := by
    have : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
    have : (0 : ℝ) < q := by exact_mod_cast hq
    positivity
  have hdiv : ((x / q + 1 : ℕ) : ℝ) / selbergG (fun p : ℕ => 1 / (p : ℝ))
        (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z)
      ≤ ((x / q : ℕ) + 1 : ℝ) / ((Nat.totient q : ℝ) / q * Real.log z) := by
    push_cast
    exact div_le_div_of_nonneg_left (by positivity) hpos hGq
  linarith

/-! ## Choosing the level `z = ⌈t^{1/5}⌉` -/

theorem level_choice (t : ℝ) (ht : 1 < t) :
    2 ≤ ⌈t ^ (1 / 5 : ℝ)⌉₊ ∧ Real.log t / 5 ≤ Real.log ⌈t ^ (1 / 5 : ℝ)⌉₊ ∧
      (⌈t ^ (1 / 5 : ℝ)⌉₊ : ℝ) + (⌈t ^ (1 / 5 : ℝ)⌉₊ : ℝ) ^ 4 ≤ 160 * t / Real.log t := by
  set u := t ^ (1 / 5 : ℝ) with hu
  have hu1 : 1 < u := Real.one_lt_rpow ht (by norm_num)
  have hu5 : u ^ 5 = t := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hlogt : Real.log t = 5 * Real.log u := by
    rw [← hu5, Real.log_pow]; norm_num
  have hz2 : 1 < ⌈u⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hu1)
  have hzle : (⌈u⌉₊ : ℝ) ≤ 2 * u := by
    have := Nat.ceil_lt_add_one (show 0 ≤ u by linarith); linarith
  have hzge : u ≤ ⌈u⌉₊ := Nat.le_ceil u
  refine ⟨hz2, ?_, ?_⟩
  · rw [hlogt]
    have := Real.log_le_log (by linarith) hzge
    linarith
  · have hlpos : 0 < Real.log t := Real.log_pos ht
    have hlu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hz4 : (⌈u⌉₊ : ℝ) ^ 4 ≤ (2 * u) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hzle 4
    rw [le_div_iff₀ hlpos]
    have hu4 : 1 ≤ u ^ 3 := one_le_pow₀ hu1.le
    have h1 : (⌈u⌉₊ : ℝ) + (⌈u⌉₊ : ℝ) ^ 4 ≤ 32 * u ^ 4 := by nlinarith
    have h2 : Real.log t ≤ 5 * u := by linarith
    have h3 : 0 ≤ (⌈u⌉₊ : ℝ) + (⌈u⌉₊ : ℝ) ^ 4 := by positivity
    calc ((⌈u⌉₊ : ℝ) + (⌈u⌉₊ : ℝ) ^ 4) * Real.log t ≤ (32 * u ^ 4) * (5 * u) :=
          mul_le_mul h1 h2 hlpos.le (by positivity)
      _ = 160 * u ^ 5 := by ring
      _ = 160 * t := by rw [hu5]

/-- **Brun–Titchmarsh in arithmetic progressions.** For `1 ≤ q < x` and any `a`,
`#{p ≤ x prime : p ≡ a (mod q)} ≤ 170 x / (φ(q) log(x/q))`. -/
theorem brun_titchmarsh_AP (x q a : ℕ) (hq : 1 ≤ q) (hqx : q < x) :
    (((range (x + 1)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ)
      ≤ 170 * x / (Nat.totient q * Real.log ((x : ℝ) / q)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hqxR : (q : ℝ) < x := by exact_mod_cast hqx
  set t : ℝ := (x : ℝ) / q with ht
  have ht1 : 1 < t := by rw [ht, lt_div_iff₀ hq0]; linarith
  obtain ⟨hz2, hlz, herr⟩ := level_choice t ht1
  set z := ⌈t ^ (1 / 5 : ℝ)⌉₊
  have h := primes_AP_le_sieve x q a z hq hz2
  have hL : 0 < Real.log t := Real.log_pos ht1
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hφq : (Nat.totient q : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hnum : ((x / q : ℕ) + 1 : ℝ) ≤ 2 * t := by
    have : ((x / q : ℕ) : ℝ) ≤ t := Nat.cast_div_le
    linarith
  have hden : (Nat.totient q : ℝ) / q * (Real.log t / 5)
      ≤ (Nat.totient q : ℝ) / q * Real.log z :=
    mul_le_mul_of_nonneg_left hlz (by positivity)
  have hmain : ((x / q : ℕ) + 1 : ℝ) / ((Nat.totient q : ℝ) / q * Real.log z)
      ≤ 10 * x / (Nat.totient q * Real.log t) := by
    calc ((x / q : ℕ) + 1 : ℝ) / ((Nat.totient q : ℝ) / q * Real.log z)
        ≤ (2 * t) / ((Nat.totient q : ℝ) / q * (Real.log t / 5)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 10 * x / (Nat.totient q * Real.log t) := by rw [ht]; field_simp; ring
  have herr' : 160 * t / Real.log t ≤ 160 * x / (Nat.totient q * Real.log t) := by
    have e : 160 * t / Real.log t = 160 * x / (q * Real.log t) := by rw [ht]; field_simp
    rw [e]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hφq hL.le)
  have e : 170 * (x : ℝ) / (Nat.totient q * Real.log t)
      = 10 * x / (Nat.totient q * Real.log t) + 160 * x / (Nat.totient q * Real.log t) := by ring
  linarith

end HilbertDB.BrunTitchmarsh

end
private lemma band_log {t : ℕ} (ht : 4 ≤ t) {y : ℝ}
    (hy : (2 : ℝ)^(t^2-t) ≤ y) : (t : ℝ)^2 ≤ 4 * Real.log y := by
  have ht' : 2*t ≤ t^2 := by nlinarith
  have he : (t : ℝ)^2 ≤ 2 * ((t^2-t : ℕ) : ℝ) := by
    exact_mod_cast (show t^2 ≤ 2 * (t^2-t) by omega)
  have h := Real.log_le_log (by positivity) hy
  rw [Real.log_pow] at h
  have h2 : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (t^2-t))]

private def band_primes (k : ℕ) :=
  (Nat.primesLE (2^(k+1))).filter fun q => 2^k < q

private lemma band_chebyshev {t k : ℕ} (ht : 4 ≤ t) (hk : t^2-t ≤ k) :
    ((band_primes k).card : ℝ) * (t : ℝ)^2 ≤ 24 * (2 : ℝ)^k := by
  calc
    _ = ∑ _q ∈ band_primes k, (t : ℝ)^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ q ∈ band_primes k, 4 * Real.log q := by
      refine sum_le_sum fun q hq => band_log ht ?_
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans
        (mem_filter.mp hq).2.le
    _ ≤ 4 * Chebyshev.theta ((2^(k+1) : ℕ) : ℝ) := by
      rw [← mul_sum, Chebyshev.theta_eq_sum_primesLE_log]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun q _ _ => Real.log_natCast_nonneg q)) (by norm_num)
    _ ≤ 4 * (Real.log 4 * ((2^(k+1) : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x (by positivity)) (by norm_num)
    _ ≤ 4 * (3 * ((2^(k+1) : ℕ) : ℝ)) := by
      gcongr
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    _ = _ := by push_cast; rw [pow_succ]; ring

private lemma band_union {s : Finset ℕ} {f : ℕ → Finset ℕ} {A B : ℝ}
    (hA : 0 ≤ A) (h : ∀ i ∈ s, ((f i).card : ℝ) * A ≤ B) :
    ((s.biUnion f).card : ℝ) * A ≤ s.card * B := by
  have hu : ((s.biUnion f).card : ℝ) ≤ ∑ i ∈ s, ((f i).card : ℝ) := by
    exact_mod_cast card_biUnion_le (s := s) (t := f)
  refine (mul_le_mul_of_nonneg_right hu hA).trans ?_
  rw [sum_mul]
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum h

open scoped Classical in
private theorem band_count (bt : ∀ x q a : ℕ, 1 ≤ q → q < x →
    (((range (x+1)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ) ≤
      170 * x / (Nat.totient q * Real.log ((x : ℝ)/q))) {t u : ℕ} (ht : 4 ≤ t) (hu : t^2 ≤ u) :
    (((range (2^(2*u)+1)).filter (fun p => p.Prime ∧ ∃ q : ℕ, q.Prime ∧
      2^(u-t) < q ∧ q ≤ 2^(u+t) ∧ q ∣ p-1)).card : ℝ) * (t : ℝ)^3 ≤
      10000000 * (2 : ℝ)^(2*u) := by
  let X : ℕ := 2^(2*u)
  let I := Ico (u-t) (u+t)
  let P := fun q : ℕ => (range (X+1)).filter fun p => p.Prime ∧ p % q = 1 % q
  let U := fun k : ℕ => (band_primes k).biUnion P
  have ht' : 2*t ≤ t^2 := by nlinarith
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hcover : ((range (X+1)).filter (fun p => p.Prime ∧ ∃ q : ℕ, q.Prime ∧
      2^(u-t) < q ∧ q ≤ 2^(u+t) ∧ q ∣ p-1)) ⊆ I.biUnion U := by
    intro p hp
    obtain ⟨hpx, hpr, q, hq, hl, hr, hd⟩ := mem_filter.mp hp
    let k := Nat.log 2 (q-1)
    have hq2 := hq.two_le
    have hq0 : q-1 ≠ 0 := by omega
    have hkl : u-t ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
    have hku : k < u+t := Nat.log_lt_of_lt_pow hq0 (by omega)
    have hlow : 2^k ≤ q-1 := Nat.pow_log_le_self 2 hq0
    have hhigh : q-1 < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) (q-1)
    refine mem_biUnion.mpr ⟨k, mem_Ico.mpr ⟨hkl, hku⟩, mem_biUnion.mpr ⟨q, ?_, ?_⟩⟩
    · exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, hq⟩, by omega⟩
    · exact mem_filter.mpr ⟨hpx, hpr, ((Nat.modEq_iff_dvd' hpr.one_le).mpr hd).symm⟩
  have hbin : ∀ k ∈ I, ((U k).card : ℝ) * (t : ℝ)^4 ≤ 16320 * X := by
    intro k hk
    obtain ⟨hkl, hku⟩ := mem_Ico.mp hk
    have hqbound : ∀ q ∈ band_primes k,
        ((P q).card : ℝ) * ((2 : ℝ)^k * (t : ℝ)^2) ≤ 680 * X := by
      intro q hq
      obtain ⟨hmem, hlow⟩ := mem_filter.mp hq
      obtain ⟨hhigh, hpr⟩ := Nat.mem_primesLE.mp hmem
      have hmax := hhigh.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hku)
      have hlt : q < X := hmax.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
      have hmul : 2^(t^2-t) * q ≤ X := by
        refine (Nat.mul_le_mul_left _ hmax).trans ?_
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have hqpos : (0 : ℝ) < q := by exact_mod_cast hpr.pos
      have hlog := band_log ht (y := (X : ℝ)/q)
        ((le_div_iff₀ hqpos).mpr (by exact_mod_cast hmul))
      have hphi : (2 : ℝ)^k ≤ Nat.totient q := by
        rw [Nat.totient_prime hpr]
        exact_mod_cast (show 2^k ≤ q-1 by omega)
      have hden : 0 < (Nat.totient q : ℝ) * Real.log ((X : ℝ)/q) :=
        mul_pos (lt_of_lt_of_le (by positivity) hphi)
          (by linarith [show 0 < (t : ℝ)^2 by positivity])
      have hb := (le_div_iff₀ hden).mp (bt X q 1 hpr.one_le hlt)
      calc
        _ ≤ ((P q).card : ℝ) * (Nat.totient q * (4 * Real.log ((X : ℝ)/q))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hphi hlog (by positivity) (by positivity))
            (by positivity)
        _ = 4 * (((P q).card : ℝ) * (Nat.totient q * Real.log ((X : ℝ)/q))) := by ring
        _ ≤ 4 * (170 * X) := mul_le_mul_of_nonneg_left hb (by norm_num)
        _ = _ := by ring
    have hsum := band_union (by positivity) hqbound
    apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < 2^k)
    calc
      _ = (((U k).card : ℝ) * (2^k * (t : ℝ)^2)) * (t : ℝ)^2 := by ring
      _ ≤ ((band_primes k).card * (680 * (X : ℝ))) * (t : ℝ)^2 :=
        mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = ((band_primes k).card * (t : ℝ)^2) * (680 * (X : ℝ)) := by ring
      _ ≤ (24 * (2 : ℝ)^k) * (680 * (X : ℝ)) :=
        mul_le_mul_of_nonneg_right (band_chebyshev ht (by omega : t^2-t ≤ k)) (by positivity)
      _ = _ := by ring
  have hI : (I.card : ℝ) = 2 * (t : ℝ) := by
    exact_mod_cast (show I.card = 2*t by unfold I; rw [Nat.card_Ico]; omega)
  have hX : (X : ℝ) = (2 : ℝ)^(2*u) := by simp [X]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hcover))
    (by positivity : 0 ≤ (t : ℝ)^3)).trans ?_
  apply le_of_mul_le_mul_right _ ht0
  rw [mul_assoc, ← pow_succ, ← hX]
  refine (band_union (by positivity) hbin).trans ?_
  rw [hI]
  nlinarith [show 0 ≤ (X : ℝ)*t by positivity]
section IndexTransfer
open NumberField WeakDensity436
open scoped NumberField

private def SplitsTwo (d p : ℕ) : Prop :=
  2 < p ∧ d * orderOf (2 : ZMod p) ∣ p-1

-- Any place of residue degree one detects d roots of unity and a d-th root of 2.
-- A collision would send a vanishing geometric sum to d in the residue field.
private theorem residue_index {d : ℕ} (hd : 0 < d) {K : Type} [Field K] [NumberField K]
    {ζ a : K} (hz : IsPrimitiveRoot ζ d) (ha : a^d = 2) (p : Nat.Primes)
    (big : d+2 < p.val) (c : 0 < Nat.card (Fibr K p.val)) : SplitsTwo d p.val := by
  rw [← count_homs K p.val p.property] at c
  obtain ⟨f⟩ := (Nat.card_pos_iff.mp c).1
  let _ : Fact p.val.Prime := ⟨p.property⟩
  let z : 𝓞 K := ⟨ζ, hz.isIntegral hd⟩
  let b : 𝓞 K := ⟨a, IsIntegral.of_pow hd (by rw [ha]; exact_mod_cast isIntegral_natCast (R := ℤ) (B := K) 2)⟩
  have zd : z^d = 1 := RingOfIntegers.ext hz.pow_eq_one
  have bd : b^d = 2 := by
    apply RingOfIntegers.ext
    change a^d = ((2 : 𝓞 K) : K)
    rw [ha]
    exact (map_ofNat (algebraMap (𝓞 K) K) 2).symm
  have cd : (f z)^d = 1 := by rw [← map_pow, zd, map_one]
  have cb : (f b)^d = 2 := by rw [← map_pow, bd, map_ofNat]
  have nz : f z ≠ 0 := fun h => zero_ne_one (α := ZMod p.val) (by rwa [h, zero_pow hd.ne'] at cd)
  have nb : f b ≠ 0 := by
    intro bad
    rw [bad,zero_pow hd.ne'] at cb
    have eq : ((2 : ℕ) : ZMod p.val) = 0 := by simpa using cb.symm
    exact (show 2 < p.val by omega).not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp eq))
  have dv : d ∣ p.val - 1 := by
    by_contra nd
    have en : z^(p.val-1) ≠ 1 := by
      intro e
      exact nd (hz.dvd_of_pow_eq_one _ (congrArg (fun x : 𝓞 K => (x : K)) e))
    have vanish : ∑ i ∈ range d, (z^(p.val-1))^i = 0 := by
      apply (mul_eq_zero.mp (show (∑ i ∈ range d, (z^(p.val-1))^i) * (z^(p.val-1)-1) = 0 by
        rw [geom_sum_mul, ← pow_mul, Nat.mul_comm, pow_mul, zd, one_pow, sub_self])).resolve_right
      exact sub_ne_zero.mpr en
    have he := congrArg f vanish
    rw [map_sum, map_zero] at he
    simp only [map_pow,ZMod.pow_card_sub_one_eq_one nz,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at he
    exact (show d < p.val by omega).not_ge (Nat.le_of_dvd hd ((ZMod.natCast_eq_zero_iff _ _).mp he))
  obtain ⟨j,e⟩ := dv
  have ct := ZMod.pow_card_sub_one_eq_one nb
  rw [e,pow_mul,cb] at ct
  exact ⟨by omega,e.symm ▸ Nat.mul_dvd_mul_left d (orderOf_dvd_of_pow_eq_one ct)⟩

end IndexTransfer

open Filter ShiftedNorm
open scoped Topology Classical

private def κ (d : ℕ) : ℝ := (if 8 ∣ d then 2 else 1) / ((d : ℝ) * d.totient)
private def poleLog (s : ℝ) := Real.log (1 / (s-1))
private def pmass (P : ℕ → Prop) (s : ℝ) :=
  ∑' p : Nat.Primes, if P p.val then weight s p else 0

private lemma kpos {d : ℕ} (h : 0 < d) : 0 < κ d := by
  have hp := Nat.totient_pos.mpr h
  unfold κ
  split_ifs <;> positivity

private lemma wpos (s : ℝ) (q : Nat.Primes) : 0 ≤ weight s q := by
  unfold weight; positivity

private lemma wsum (P : ℕ → Prop) {s : ℝ} (hs : 1 < s) :
    Summable (fun p : Nat.Primes => if P p.val then weight s p else 0) := by
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) (weight_summable hs) <;>
    split_ifs <;> first | exact wpos _ _ | exact le_rfl

section Density
open NumberField WeakDensity436 Chebotarev
open scoped NumberField

private theorem split_pole {d : ℕ} (hd : 0 < d) (K : Type) [Field K] [NumberField K]
    {ζ a : K} (hz : IsPrimitiveRoot ζ d) (ha : a^d = 2)
    (deg : (if 8 ∣ d then 2 else 1) * Module.finrank ℚ K ≤ d * d.totient) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), κ d * poleLog s - C ≤ pmass (SplitsTwo d) s := by
  have kp := kpos hd
  have tp := Nat.totient_pos.mpr hd
  have ub : κ d * (Module.finrank ℚ K : ℝ) ≤ 1 := by
    rw [κ,div_mul_eq_mul_div,div_le_one (by positivity)]
    split_ifs at deg ⊢ <;> exact_mod_cast deg
  obtain ⟨X,hX⟩ := log_minus_bounded_le_primeIdealZetaSum K
  obtain ⟨Y,hY⟩ := high_tail K (d+2)
  refine ⟨κ d * (X+Y), ?_⟩
  filter_upwards [hX, self_mem_nhdsWithin] with s hs ss
  change 1 < s at ss
  let T := Targets K (d+2)
  have total := primeIdealZetaSum_union_of_disjoint (S:=T) disjoint_compl_right ss
  rw [Set.union_compl_self] at total
  have low : poleLog s - (X+Y) ≤ primeIdealZetaSum T s := by
    unfold poleLog
    linarith [show primeIdealZetaSum Tᶜ s ≤ Y from hY s ss]
  rw [← mul_sub]
  refine (mul_le_mul_of_nonneg_left low kp.le).trans ?_
  obtain ⟨cs,ce⟩ := ideal_count_summable K (d+2) ss
  rw [show T = Targets K (d+2) from rfl, ← ce, ← tsum_mul_left]
  apply (cs.mul_left (κ d)).tsum_le_tsum _ (wsum (SplitsTwo d) ss)
  intro q
  by_cases hb : d + 2 < q.val
  · rw [if_pos hb]
    by_cases hc : 0 < Nat.card (Fibr K q.val)
    · rw [if_pos (residue_index hd hz ha q hb hc), ← mul_assoc]
      have ine : κ d * (Nat.card (Fibr K q.val) : ℝ) ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (ideal_count_le K q)) kp.le) ub
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ine (wpos s q)
    · rw [Nat.eq_zero_of_not_pos hc,Nat.cast_zero,zero_mul,mul_zero]
      split_ifs <;> first | exact wpos _ _ | exact le_rfl
  · rw [if_neg hb,mul_zero]
    split_ifs <;> first | exact wpos _ _ | exact le_rfl

end Density

open Polynomial in
private theorem radical_field_aux {F : Type} [Field F] [NumberField F]
    {d n c : ℕ} (hn : 0 < n) (hnc : n * c = d)
    (hF : Module.finrank ℚ F = d.totient) {ζ b : F}
    (hζ : IsPrimitiveRoot ζ d) (hb : b ^ c = 2) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      c * Module.finrank ℚ K ≤ d * d.totient ∧ ∃ ζ a : K, IsPrimitiveRoot ζ d ∧ a ^ d = 2 := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) b) hn
  have hp : aeval x (X ^ n - C b) = 0 := by simp [hx]
  have hi : IsIntegral F x := ⟨_, monic_X_pow_sub_C b hn.ne', hp⟩
  let K := IntermediateField.adjoin F {x}
  have : FiniteDimensional F K := IntermediateField.adjoin.finiteDimensional hi
  have : NumberField K := NumberField.of_module_finite F K
  have hK : Module.finrank F K ≤ n := by
    have h := natDegree_le_of_dvd (minpoly.dvd F x hp) (X_pow_sub_C_ne_zero hn b)
    rw [natDegree_X_pow_sub_C] at h
    exact (IntermediateField.adjoin.finrank hi).le.trans h
  refine ⟨K, inferInstance, inferInstance, ?_, algebraMap F K ζ,
    IntermediateField.AdjoinSimple.gen F x, hζ.map_of_injective (algebraMap F K).injective, ?_⟩
  · rw [← Module.finrank_mul_finrank ℚ F K, hF]
    calc
      _ ≤ c * (d.totient * n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hK)
      _ = n * c * d.totient := by ring
      _ = d * d.totient := by rw [hnc]
  · apply Subtype.ext
    change x ^ d = 2
    rw [← hnc, pow_mul, hx, ← map_pow, hb, map_ofNat]

private theorem radical_field (d : ℕ) (hd : 0 < d) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      (if 8 ∣ d then 2 else 1) * Module.finrank ℚ K ≤ d * d.totient ∧
        ∃ ζ a : K, IsPrimitiveRoot ζ d ∧ a ^ d = 2 := by
  have : NeZero d := ⟨hd.ne'⟩
  let F := CyclotomicField d ℚ
  have : IsCyclotomicExtension {d} ℚ F := by
    convert! CyclotomicField.isCyclotomicExtension d ℚ using 1
  have hF : Module.finrank ℚ F = d.totient :=
    IsCyclotomicExtension.finrank F (Polynomial.cyclotomic.irreducible_rat hd)
  let ζ := IsCyclotomicExtension.zeta d ℚ F
  have hζ : IsPrimitiveRoot ζ d := IsCyclotomicExtension.zeta_spec d ℚ F
  by_cases h : 8 ∣ d
  · rw [if_pos h]
    let z := ζ ^ (d / 8)
    have hz : IsPrimitiveRoot z 8 := hζ.pow hd (Nat.div_mul_cancel h).symm
    have hz4 : z ^ 4 = -1 := (hz.pow (by decide) (show 8 = 4 * 2 from rfl)).eq_neg_one_of_two_right
    have hb : (z - z ^ 3) ^ 2 = 2 := by linear_combination (z ^ 2 - 2) * hz4
    have h2 : 2 ∣ d := dvd_trans (by decide : 2 ∣ 8) h
    exact radical_field_aux (by omega) (Nat.div_mul_cancel h2) hF hζ hb
  · rw [if_neg h]
    exact radical_field_aux hd (Nat.mul_one d) hF hζ (pow_one (2 : F))

/-- Lower Dirichlet density for primes with 2-index divisible by d. -/
theorem multiples_lower {d : ℕ} (hd : 0 < d) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), κ d * poleLog s - C ≤ pmass (SplitsTwo d) s := by
  obtain ⟨K, f, k, deg, z, a, hz, ha⟩ := radical_field d hd
  exact split_pole hd K hz ha deg

-- A q beyond the upper end of the band forces very small order.
private def mersenneProduct (y : ℕ) := ∏ i ∈ range y, (2^(i+1)-1 : ℕ)

private lemma mersenne_pos (y : ℕ) : 0 < mersenneProduct y :=
  prod_pos fun i _ => Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))

private lemma mersenne_card (y : ℕ) : (mersenneProduct y).primeFactors.card ≤ y*y := by
  apply (Nat.pow_le_pow_iff_right (show 1 < (2:ℕ) by decide)).mp
  calc
    _ = ∏ _ ∈ (mersenneProduct y).primeFactors, (2:ℕ) := (prod_const _).symm
    _ ≤ ∏ p ∈ (mersenneProduct y).primeFactors, p := prod_le_prod (fun _ _ => Nat.zero_le _)
      fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ mersenneProduct y := Nat.le_of_dvd (mersenne_pos y) (Nat.prod_primeFactors_dvd _)
    _ ≤ ∏ _ ∈ range y, (2:ℕ)^y := by
      exact prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi =>
        (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (mem_range.mp hi))
    _ = _ := by rw [prod_const,card_range,pow_mul]

private lemma small_order_mem {p q u t : ℕ} (hp : p.Prime) (hu : t ≤ u)
    (b : p ≤ 2^(2*u)) (v : 2^(u+t) < q) (h : SplitsTwo q p) :
    p ∈ (mersenneProduct (2^(u-t))).primeFactors := by
  let r := orderOf (2 : ZMod p)
  have pp := h.1
  have lo : 0 < q*r := Nat.pos_of_dvd_of_pos h.2 (by omega)
  have rp : 0 < r := Nat.pos_of_mul_pos_left lo
  have ub : r < 2^(u-t) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=q)
    calc
      q*r ≤ p-1 := Nat.le_of_dvd (by omega) h.2
      _ < 2^(2*u) := by omega
      _ = 2^(u+t)*2^(u-t) := by rw [← pow_add, show u+t+(u-t)=2*u by omega]
      _ ≤ q*2^(u-t) := Nat.mul_le_mul_right _ v.le
  have mo : 1 ≡ 2^r [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    exact (pow_orderOf_eq_one _).symm
  refine Nat.mem_primeFactors.mpr ⟨hp, ?_, (mersenne_pos _).ne'⟩
  have dvd := (Nat.modEq_iff_dvd' (Nat.one_lt_two_pow rp.ne').le).mp mo
  refine dvd.trans ?_
  unfold mersenneProduct
  have term := dvd_prod_of_mem (fun i => (2^(i+1)-1 : ℕ)) (mem_range.mpr (show r-1 < 2^(u-t) by omega))
  change 2^(r-1+1)-1 ∣ ∏ i ∈ range (2^(u-t)), (2^(i+1)-1 : ℕ) at term
  rw [show r-1+1 = r by omega] at term
  exact term

private lemma cube_pow {t : ℕ} (ht : 4 ≤ t) : t^3 ≤ 2^(t+t) := by
  induction t,ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [show t+1+(t+1) = t+t+2 by omega, pow_add]
    have a := Nat.pow_le_pow_left (show 4*(t+1) ≤ 5*t by omega) 3
    nlinarith


-- A shell costs at most four times its relative count in the reciprocal sum.
-- Compare with the p-series of exponent 3/2 and use ceiling base-four logs
-- to assign each prime in a finite partial sum to its shell.
private theorem recip_shells (bad : ℕ → Prop) [DecidablePred bad] (C : ℝ) (c : 0 < C)
    (hb : ∀ k : ℕ, 16 ≤ k → (((range (2^(2*k)+1)).filter
      (fun p => p.Prime ∧ 2^(2*(k-1)) < p ∧ bad p)).card : ℝ) * (Nat.sqrt k : ℝ)^3 ≤
      C * (2:ℝ)^(2*k)) :
    Summable (fun p : Nat.Primes => if bad p.val then (p.val:ℝ)⁻¹ else 0) := by
  let S (k : ℕ) := (range (2^(2*k)+1)).filter
    (fun p => p.Prime ∧ 2^(2*(k-1)) < p ∧ bad p)
  let M (k : ℕ) := ((S k).card : ℝ) / (2:ℝ)^(2*(k-1))
  have nn (k : ℕ) : 0 ≤ M k := by unfold M; positivity
  have sm : Summable M := by
    have ps : Summable (fun k : ℕ => ((k:ℝ)^(3/2:ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    refine Summable.of_norm_bounded_eventually_nat (ps.mul_left (32 * |C|)) ?_
    filter_upwards [eventually_ge_atTop 16] with k hk
    have kp : 0 < k := by omega
    have sp := Nat.sqrt_pos.mpr kp
    have h : (k:ℝ) ≤ (2*(Nat.sqrt k:ℝ))^2 := by
      have hn : k ≤ (2*Nat.sqrt k)^2 := (Nat.lt_succ_sqrt' k).le.trans
        (Nat.pow_le_pow_left (by omega) 2)
      exact_mod_cast hn
    have hpow : (k:ℝ)^(3/2:ℝ) ≤ (2*(Nat.sqrt k:ℝ))^3 := by
      refine (Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 3/2)).trans_eq ?_
      rw [← Real.rpow_natCast_mul (by positivity), show (↑(2:ℕ):ℝ) * (3/2) = 3 by norm_num,
        Real.rpow_ofNat]
    rw [Real.norm_of_nonneg (nn k),abs_of_pos c,← div_eq_mul_inv]
    unfold M
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ ((S k).card : ℝ) * (2*(Nat.sqrt k:ℝ))^3 :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 8 * (((S k).card : ℝ) * (Nat.sqrt k:ℝ)^3) := by ring
      _ ≤ 8 * (C * (2:ℝ)^(2*k)) := mul_le_mul_of_nonneg_left (hb k hk) (by norm_num)
      _ = _ := by rw [show 2*k = 2*(k-1)+2 by omega, pow_add]; ring
  refine summable_of_sum_le (c := ∑' k, M k) ?_ ?_
  · intro p
    change 0 ≤ if bad p.val then (p.val:ℝ)⁻¹ else 0
    split <;> positivity
  intro s
  let t := s.filter fun p => bad p.val
  let f := fun p : Nat.Primes => Nat.clog 4 p.val
  rw [← sum_filter, ← sum_fiberwise_of_maps_to (s := t) (t := t.image f) (g := f)
    (fun p hp => mem_image_of_mem f hp) (fun p => (p.val:ℝ)⁻¹)]
  refine le_trans (sum_le_sum ?_) (sm.sum_le_tsum (t.image f) (fun k _ => nn k))
  intro k _
  let F := t.filter fun p => f p = k
  have mem (p : Nat.Primes) (hp : p ∈ F) : p.val ∈ S k := by
    obtain ⟨ht,he⟩ := mem_filter.mp hp
    rw [← he]
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),p.prop,?_,(mem_filter.mp ht).2⟩
    · rw [pow_mul,show (2:ℕ)^2 = 4 by decide]
      exact Nat.le_pow_clog (by decide) p.val
    · rw [pow_mul,show (2:ℕ)^2 = 4 by decide]
      exact Nat.pow_pred_clog_lt_self (by decide) p.prop.one_lt
  have count : F.card ≤ (S k).card :=
    card_le_card_of_injOn (fun p => p.val) (fun p hp => mem p hp) (fun _ _ _ _ => Subtype.ext)
  calc
    _ ≤ ∑ _p ∈ F, ((2:ℝ)^(2*(k-1)))⁻¹ := by
      refine sum_le_sum (fun p hp => inv_anti₀ (by positivity) ?_)
      exact_mod_cast (mem_filter.mp (mem p hp)).2.2.1.le
    _ = (F.card : ℝ) / (2:ℝ)^(2*(k-1)) := by rw [sum_const,nsmul_eq_mul,div_eq_mul_inv]
    _ ≤ M k := div_le_div_of_nonneg_right (by exact_mod_cast count) (by positivity)
private def BelowBand (q p : ℕ) : Prop := ∃ u : ℕ,
  16 ≤ u ∧ 2^(2*(u-1)) < p ∧ p ≤ 2^(2*u) ∧ q ≤ 2^(u-Nat.sqrt u)

private def Wide (p : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ SplitsTwo q p ∧ ¬ BelowBand q p

/-- Large prime factors of the residual index cost only a finite sum of reciprocals. -/
theorem wide_summable : Summable (fun p : Nat.Primes => if Wide p.val then (p.val:ℝ)⁻¹ else 0) := by
  refine recip_shells Wide 10000001 (by norm_num) ?_
  intro u hu
  let t := Nat.sqrt u
  have ht : 4 ≤ t := Nat.le_sqrt.mpr hu
  have htu : t ≤ u := Nat.sqrt_le_self _
  let S := (range (2^(2*u)+1)).filter (fun p => p.Prime ∧ 2^(2*(u-1)) < p ∧ Wide p)
  let A := (range (2^(2*u)+1)).filter (fun p => p.Prime ∧ ∃ q : ℕ, q.Prime ∧
      2^(u-t) < q ∧ q ≤ 2^(u+t) ∧ q ∣ p-1)
  let B := (mersenneProduct (2^(u-t))).primeFactors
  have incl : S ⊆ A ∪ B := by
    intro p hp
    obtain ⟨b,pr,l,q,pq,c,n⟩ := mem_filter.mp hp
    have ub : p ≤ 2^(2*u) := Nat.le_of_lt_succ (mem_range.mp b)
    have ll : 2^(u-t) < q := lt_of_not_ge fun le => n ⟨u,hu,l,ub,le⟩
    rcases le_or_gt q (2^(u+t)) with high|high
    · exact mem_union_left _ (mem_filter.mpr ⟨b,pr,q,pq,ll,high,(Nat.dvd_mul_right _ _).trans c.2⟩)
    · exact mem_union_right _ (small_order_mem pr htu ub high c)
  have mid : (A.card:ℝ) * (t:ℝ)^3 ≤ 10000000 * (2:ℝ)^(2*u) :=
    band_count HilbertDB.BrunTitchmarsh.brun_titchmarsh_AP ht (Nat.le_sqrt'.mp le_rfl)
  have small : (B.card:ℝ) * (t:ℝ)^3 ≤ (2:ℝ)^(2*u) := by
    have bd : B.card * t^3 ≤ 2^(2*u) := by
      refine (Nat.mul_le_mul (mersenne_card _) (cube_pow ht)).trans ?_
      rw [← pow_add,← pow_add,show u-t+(u-t)+(t+t) = 2*u by omega]
    exact_mod_cast bd
  have hc : (S.card:ℝ) ≤ A.card + (B.card:ℝ) := by
    exact_mod_cast (card_le_card incl).trans (card_union_le A B)
  change (S.card:ℝ) * (t:ℝ)^3 ≤ _
  linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ (t:ℝ)^3 by positivity)]

section FullFibers
open NumberField WeakDensity436 Chebotarev
open scoped NumberField

private lemma generated (d : ℕ) (hd : 0 < d) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (ζ a : K),
      IsPrimitiveRoot ζ d ∧ a^d = 2 ∧ IntermediateField.adjoin ℚ ({ζ,a} : Set K) = ⊤ := by
  obtain ⟨L, l, h, _, z, b, hz, hb⟩ := radical_field d hd
  let K := IntermediateField.adjoin ℚ ({z,b} : Set L)
  let ζ : K := ⟨z, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let a : K := ⟨b, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  letI : NumberField K := NumberField.mk
  refine ⟨K, inferInstance, inferInstance, ζ, a,
    IsPrimitiveRoot.of_map_of_injective (f := K.val) hz K.val.injective, ?_, ?_⟩
  · apply K.val.injective
    rw [map_pow, map_ofNat]; exact hb
  apply IntermediateField.map_injective K.val
  refine (IntermediateField.adjoin_map ℚ ({ζ,a} : Set K) K.val).trans ?_
  rw [Set.image_insert_eq, Set.image_singleton]
  change K = IntermediateField.map K.val ⊤
  ext x
  rw [IntermediateField.mem_map]
  exact ⟨fun hx => ⟨⟨x,hx⟩, trivial, rfl⟩, fun ⟨y,_,e⟩ => e ▸ y.property⟩

private lemma pole_upper {d : ℕ} (hd : 0 < d) (K : Type) [Field K] [NumberField K]
    (deg : d * d.totient ≤ (if 8 ∣ d then 2 else 1) * Module.finrank ℚ K)
    (B : ℕ) (hf : ∀ q : Nat.Primes, B < q.val → SplitsTwo d q.val →
      Module.finrank ℚ K ≤ Nat.card (Fibr K q.val)) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), pmass (SplitsTwo d) s ≤ κ d * poleLog s + C := by
  have kp := kpos hd
  have tp := Nat.totient_pos.mpr hd
  have lb : 1 ≤ κ d * (Module.finrank ℚ K : ℝ) := by
    rw [κ,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
    split_ifs at deg ⊢ <;> exact_mod_cast deg
  let init (q : Nat.Primes) : ℝ := if q.val ≤ B then 1 else 0
  have si : Summable init := by
    have sn : Summable (fun m : ℕ => if m ≤ B then (1:ℝ) else 0) := by
      apply summable_of_hasFiniteSupport
      exact (Set.finite_Iic B).subset (fun m h => by by_contra neg; exact h (if_neg neg))
    exact sn.comp_injective Nat.Primes.coe_nat_injective
  obtain ⟨X,hX⟩ := primeIdealZetaSum_le_log_plus_bounded K
  refine ⟨κ d * X + ∑' q, init q, ?_⟩
  filter_upwards [hX, self_mem_nhdsWithin] with s hs ss
  change 1 < s at ss
  let T := Targets K B
  have total := primeIdealZetaSum_union_of_disjoint (S:=T) disjoint_compl_right ss
  rw [Set.union_compl_self] at total
  have nonneg : 0 ≤ primeIdealZetaSum Tᶜ s := tsum_nonneg fun _ => by positivity
  have ub : primeIdealZetaSum T s ≤ poleLog s + X := by unfold poleLog; linarith
  obtain ⟨cs,ce⟩ := ideal_count_summable K B ss
  rw [← add_assoc, ← mul_add]
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left ub kp.le) _)
  rw [show T = Targets K B from rfl, ← ce, ← tsum_mul_left, ← (cs.mul_left (κ d)).tsum_add si]
  apply (wsum (SplitsTwo d) ss).tsum_le_tsum _ ((cs.mul_left (κ d)).add si)
  intro q
  unfold init
  by_cases hq : B < q.val
  · rw [if_neg hq.not_ge,add_zero,if_pos hq, ← mul_assoc]
    split_ifs with hc
    · have h1 := lb.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hf q hq hc)) kp.le)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (wpos s q)
    · exact mul_nonneg (by positivity) (wpos s q)
  · rw [if_neg hq, mul_zero, zero_add, if_pos (le_of_not_gt hq)]
    split_ifs
    · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast q.property.one_le) (by linarith)
    · norm_num

end FullFibers

section ManyMaps
open NumberField WeakDensity436
open scoped NumberField

private theorem degree_lower_dvd_twice {F : Type} [Field F] [NumberField F]
    {d h : ℕ} [NeZero d] [IsCyclotomicExtension {d} ℚ F] {x : F}
    (hx : x ^ d = 2 ^ h) : d ∣ 2 * h := by
  have hd := NeZero.pos d
  have hx0 : x ≠ 0 := by
    intro he
    rw [he, zero_pow hd.ne'] at hx
    exact (pow_ne_zero h (two_ne_zero : (2 : F) ≠ 0)) hx.symm
  let ζ := IsCyclotomicExtension.zeta d ℚ F
  have hz : IsPrimitiveRoot ζ d := IsCyclotomicExtension.zeta_spec d ℚ F
  have hi := Polynomial.cyclotomic.irreducible_rat hd
  let c := IsCyclotomicExtension.fromZetaAut hz.inv hi
  have hc : c ζ = ζ⁻¹ := IsCyclotomicExtension.fromZetaAut_spec hz.inv hi
  have : IsGalois ℚ F := IsCyclotomicExtension.isGalois {d} ℚ F
  have : IsMulCommutative (F ≃ₐ[ℚ] F) := IsCyclotomicExtension.isMulCommutative {d} ℚ F
  -- Inversion on roots of unity commutes with every automorphism.
  have hr : x * c x ∈ Set.range (algebraMap ℚ F) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    have hu : (σ x / x) ^ d = 1 := by
      rw [div_pow, ← map_pow, hx, map_pow, map_ofNat, div_self (pow_ne_zero h two_ne_zero)]
    obtain ⟨j, -, hj⟩ := hz.eq_pow_of_pow_eq_one hu
    have hs : σ x = ζ ^ j * x := ((eq_div_iff hx0).mp hj).symm
    rw [map_mul, ← AlgEquiv.mul_apply σ c, mul_comm' σ c, AlgEquiv.mul_apply,
      hs, map_mul, map_pow, hc, inv_pow, mul_mul_mul_comm,
      mul_inv_cancel₀ (pow_ne_zero j (hz.ne_zero hd.ne')), one_mul]
  obtain ⟨q, hq⟩ := hr
  have hq' : q ^ d = 2 ^ (2 * h) := by
    apply (algebraMap ℚ F).injective
    rw [map_pow, hq, mul_pow, ← map_pow, hx, map_pow, map_ofNat, map_pow,
      map_ofNat, two_mul, pow_add]
  have hv := congrArg (padicValRat 2) hq'
  have hv2 : padicValRat 2 2 = 1 := by simpa using padicValRat.self (p := 2) one_lt_two
  rw [padicValRat.pow, padicValRat.pow, hv2, mul_one] at hv
  exact Int.natCast_dvd_natCast.mp ⟨_, hv.symm⟩

private theorem degree_lower_eighth_root {F : Type} [Field F] [NumberField F]
    {n : ℕ} [NeZero n] [IsCyclotomicExtension {n} ℚ F]
    (h4 : 4 ∣ n) {b : F} (hb : b ^ 2 = 2) : 8 ∣ n := by
  let i := IsCyclotomicExtension.zeta n ℚ F ^ (n / 4)
  have hi : IsPrimitiveRoot i 4 :=
    (IsCyclotomicExtension.zeta_spec n ℚ F).pow (NeZero.pos n) (Nat.div_mul_cancel h4).symm
  have hi2 : i ^ 2 = -1 :=
    (hi.pow (by decide) (show 4 = 2 * 2 from rfl)).eq_neg_one_of_two_right
  let u := (1 + i) / b
  have hu2 : u ^ 2 = i := by
    rw [show u = (1 + i) / b from rfl, div_pow, hb, div_eq_iff two_ne_zero]
    linear_combination hi2
  have hu4 : u ^ 4 = -1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hu2, hi2]
  have hu : IsPrimitiveRoot u 8 := by
    apply IsPrimitiveRoot.iff_orderOf.mpr
    apply orderOf_eq_prime_pow (p := 2) (n := 2)
    · change u ^ 4 ≠ 1
      rw [hu4]
      norm_num
    · change u ^ (4 * 2) = 1
      rw [pow_mul, hu4]
      norm_num
  have h8 := NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot hu
  have hn : Even n := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) h4)
  rwa [IsCyclotomicExtension.Rat.torsionOrder_eq (n := n), if_pos hn] at h8

private theorem degree_lower_sqrt {F : Type} [Field F] [NumberField F]
    {d : ℕ} [NeZero d] [IsCyclotomicExtension {d} ℚ F] (hd : 2 ∣ d)
    {b : F} (hb : b ^ 2 = 2) : 8 ∣ d := by
  by_cases h4 : 4 ∣ d
  · exact degree_lower_eighth_root h4 hb
  -- Adjoin a fourth root of unity by moving to conductor 2d.
  let n := 2 * d
  have hn : 0 < n := Nat.mul_pos (by decide) (NeZero.pos d)
  have : NeZero n := ⟨hn.ne'⟩
  let L := CyclotomicField n ℚ
  have : IsCyclotomicExtension {n} ℚ L := by
    convert! CyclotomicField.isCyclotomicExtension n ℚ using 1
  let z := IsCyclotomicExtension.zeta n ℚ L ^ 2
  have hz : IsPrimitiveRoot z d := (IsCyclotomicExtension.zeta_spec n ℚ L).pow hn rfl
  let E := IntermediateField.adjoin ℚ {z}
  have : IsCyclotomicExtension {d} ℚ E := hz.intermediateField_adjoin_isCyclotomicExtension ℚ
  let f := E.val.comp (IsCyclotomicExtension.algEquiv {d} ℚ F E).toAlgHom
  have hb' : (f b) ^ 2 = 2 := by rw [← map_pow, hb, map_ofNat]
  have h4' : 4 ∣ n := Nat.mul_dvd_mul_left 2 hd
  have h8 : 8 ∣ 2 * d := degree_lower_eighth_root h4' hb'
  exact (h4 (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h8)).elim

private theorem degree_lower_norm {F : Type} [Field F] [NumberField F]
    {d h : ℕ} [NeZero d] [IsCyclotomicExtension {d} ℚ F] (hh : 0 < h)
    {x : F} (hx : x ^ d = 2 ^ h) : d ≤ (if 8 ∣ d then 2 else 1) * h := by
  have hdv := degree_lower_dvd_twice hx
  by_cases h8 : 8 ∣ d
  · rw [if_pos h8]
    exact Nat.le_of_dvd (by omega) hdv
  rw [if_neg h8, one_mul]
  by_contra! hlt
  have he : d = 2 * h := (Nat.eq_of_dvd_of_lt_two_mul (by omega) hdv (by omega)).symm
  have : NeZero h := ⟨hh.ne'⟩
  let ζ := IsCyclotomicExtension.zeta d ℚ F
  have hz : IsPrimitiveRoot ζ d := IsCyclotomicExtension.zeta_spec d ℚ F
  have hy : (x ^ 2 / 2) ^ h = 1 := by
    rw [div_pow, ← pow_mul, ← he, hx, div_self (pow_ne_zero h two_ne_zero)]
  obtain ⟨j, -, hj⟩ := (hz.pow (NeZero.pos d) he).eq_pow_of_pow_eq_one hy
  have hsq : (x / ζ ^ j) ^ 2 = 2 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 (pow_ne_zero j (hz.ne_zero (NeZero.ne d)))),
      pow_right_comm ζ j 2, hj]
    exact (mul_div_cancel₀ _ two_ne_zero).symm
  exact h8 (degree_lower_sqrt (d := d) ⟨h, he⟩ hsq)

private theorem degree_lower {K : Type} [Field K] [NumberField K] {d : ℕ} (hd : 0 < d)
    {ζ a : K} (hz : IsPrimitiveRoot ζ d) (ha : a ^ d = 2) :
    d * d.totient ≤ (if 8 ∣ d then 2 else 1) * Module.finrank ℚ K := by
  have : NeZero d := ⟨hd.ne'⟩
  let F := IntermediateField.adjoin ℚ {ζ}
  have : IsCyclotomicExtension {d} ℚ F := hz.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : NumberField F := NumberField.of_module_finite ℚ F
  have hF : Module.finrank ℚ F = d.totient := IsCyclotomicExtension.Rat.finrank d F
  have hx : Algebra.norm F a ^ d = 2 ^ Module.finrank F K := by
    rw [← map_pow, ha, ← map_ofNat (algebraMap F K) 2, Algebra.norm_algebraMap]
  have h := degree_lower_norm Module.finrank_pos hx
  rw [← Module.finrank_mul_finrank ℚ F K, hF, mul_comm d.totient, ← mul_assoc]
  exact Nat.mul_le_mul_right _ h
-- Adapted from @julianibarz, proofs/mo-115253.lean, two_integer_maps and count_ge_two.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/26141
private theorem reductions_separate {K L E : Type} [Field K] [Field L] [NumberField K]
    [NumberField L] [Finite E] (u : E → (𝓞 K →+* 𝓞 L)) (hu : Function.Injective u) :
    ∃ B : ℕ, ∀ p : Nat.Primes, B < p.val →
      ∀ (k : Type) [Field k] [CharP k p.val] (j : 𝓞 L →+* k),
        Function.Injective (fun a : E => j.comp (u a)) := by
  classical
  have sep : ∀ a b : E, ∃ x : 𝓞 K, a ≠ b → u a x ≠ u b x := by
    intro a b
    by_cases h : a = b
    · exact ⟨0, fun hn => (hn h).elim⟩
    by_contra! he
    exact h (hu (RingHom.ext fun x => (he x).2))
  choose x hx using sep
  let I (a b : E) : Ideal (𝓞 L) := Ideal.span {u a (x a b) - u b (x a b)}
  obtain ⟨B, hB⟩ := (Set.finite_range (fun t : E × E => (I t.1 t.2).absNorm)).bddAbove
  refine ⟨B, fun p hp k _ _ j a b hab => ?_⟩
  by_contra hne
  have hn : (I a b).absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp
    (by simpa [I, sub_eq_zero] using hx a b hne)
  have hle : I a b ≤ RingHom.ker j := by
    rw [show I a b = Ideal.span {u a (x a b) - u b (x a b)} from rfl,
      Ideal.span_le, Set.singleton_subset_iff]
    change j (u a (x a b) - u b (x a b)) = 0
    exact (map_sub j _ _).trans (sub_eq_zero.mpr (DFunLike.congr_fun hab (x a b)))
  have h := hle (I a b).absNorm_mem
  change j ((I a b).absNorm : 𝓞 L) = 0 at h
  rw [map_natCast, CharP.cast_eq_zero_iff k p.val] at h
  have hsmall : (I a b).absNorm ≤ B := hB ⟨(a, b), rfl⟩
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h).not_gt (hsmall.trans_lt hp)

private theorem many_reductions (K : Type) [Field K] [NumberField K] :
    ∃ B : ℕ, ∀ p : Nat.Primes, B < p.val →
      (∀ (k : Type) [Field k] [CharP k p.val] (f : 𝓞 K →+* k) (x : 𝓞 K),
        ∃ z : ℕ, f x = (z : k)) → Module.finrank ℚ K ≤ Nat.card (𝓞 K →+* ZMod p.val) := by
  classical
  let L := IntermediateField.normalClosure ℚ K (AlgebraicClosure ℚ)
  let _ : NumberField L := NumberField.mk
  let E := K →ₐ[ℚ] AlgebraicClosure ℚ
  let v (f : E) : K →ₐ[ℚ] L :=
    f.codRestrict L.toSubalgebra (by
      intro x
      change f x ∈ ⨆ t : E, t.fieldRange
      exact (le_iSup (fun t : E => t.fieldRange) f) ⟨x, rfl⟩)
  let u (f : E) : 𝓞 K →+* 𝓞 L := RingOfIntegers.mapRingHom (v f).toRingHom
  have hu : Function.Injective u := by
    intro f g h
    have e : (v f).toRingHom = (v g).toRingHom := by
      apply IsFractionRing.ringHom_ext (A := 𝓞 K) (K := K) (L := L)
      intro x
      exact congrArg (fun z : 𝓞 L => (z : L)) (DFunLike.congr_fun h x)
    apply AlgHom.ext
    intro x
    exact congrArg (fun r : K →+* L => (r x : AlgebraicClosure ℚ)) e
  obtain ⟨B, hB⟩ := reductions_separate u hu
  refine ⟨B, fun p hp h => ?_⟩
  let _ : Fact (Nat.Prime p.val) := ⟨p.property⟩
  let P : Ideal ℤ := Ideal.span {(p.val : ℤ)}
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  let k := 𝓞 L ⧸ Q
  let _ : Field k := Ideal.Quotient.field Q
  let _ : CharP (ℤ ⧸ P) p.val := ringChar.of_eq (Int.ringChar_idealQuot p.val)
  let _ : CharP k p.val := CharP.of_ringHom_of_ne_zero
    (algebraMap (ℤ ⧸ P) (𝓞 L ⧸ Q)) p.val p.property.ne_zero
  let j : 𝓞 L →+* k := Ideal.Quotient.mk Q
  let i : ZMod p.val →+* k := ZMod.castHom (dvd_refl p.val) k
  let e : ZMod p.val ≃+* i.range := RingEquiv.ofBijective i.rangeRestrict
    ⟨i.injective_codRestrict.mpr i.injective, i.rangeRestrict_surjective⟩
  let w (a : E) : 𝓞 K →+* i.range := (j.comp (u a)).codRestrict i.range (by
    intro x
    obtain ⟨z, hz⟩ := h k (j.comp (u a)) x
    exact RingHom.mem_range.mpr ⟨(z : ZMod p.val), (map_natCast i z).trans hz.symm⟩)
  let r (a : E) : 𝓞 K →+* ZMod p.val := e.symm.toRingHom.comp (w a)
  have hr : Function.Injective r := by
    intro a b hab
    apply hB p hp k j
    apply RingHom.ext
    intro x
    have he : w a x = w b x := e.symm.injective (DFunLike.congr_fun hab x)
    exact congrArg (fun y : i.range => (y : k)) he
  have : Finite (𝓞 K →+* ZMod p.val) := by
    let b := Module.Free.chooseBasis ℤ (𝓞 K)
    let t (φ : 𝓞 K →+* ZMod p.val) := fun i => φ (b i)
    apply Finite.of_injective t
    intro f g hfg
    have hlin : f.toIntAlgHom.toLinearMap = g.toIntAlgHom.toLinearMap :=
      b.ext (fun i => congrFun hfg i)
    ext y
    exact LinearMap.congr_fun hlin y
  calc
    Module.finrank ℚ K = Nat.card E := by
      rw [Nat.card_eq_fintype_card]
      exact (AlgHom.card ℚ K (AlgebraicClosure ℚ)).symm
    _ ≤ Nat.card (𝓞 K →+* ZMod p.val) := Nat.card_le_card_of_injective r hr
private theorem prime_values_clear {K : Type} [Field K] [NumberField K] {s : Set K}
    (gen : IntermediateField.adjoin ℚ s = ⊤) (x : 𝓞 K) :
    ∃ z : ℤ, z ≠ 0 ∧ algebraMap (𝓞 K) K (z • x) ∈ Subring.closure s := by
  have hx : algebraMap (𝓞 K) K x ∈ Submodule.span ℚ (Submonoid.closure s : Set K) := by
    rw [← Algebra.adjoin_eq_span, IntermediateField.adjoin_eq_top_iff.mp gen]
    exact Submodule.mem_top
  obtain ⟨y, hy, z, he⟩ := (IsLocalization.mem_span_iff (nonZeroDivisors ℤ)).mp hx
  rw [← Algebra.adjoin_eq_span, Algebra.adjoin_int] at hy
  refine ⟨z.val, nonZeroDivisors.coe_ne_zero z, ?_⟩
  rw [map_zsmul, he, ← IsScalarTower.algebraMap_smul ℚ, smul_smul,
    IsLocalization.mk'_spec', map_one, one_smul]
  exact hy

private theorem prime_values {K : Type} [Field K] [NumberField K] {d : ℕ}
    (hd : 0 < d) {ζ a : K} (hz : IsPrimitiveRoot ζ d) (ha : a ^ d = 2)
    (gen : IntermediateField.adjoin ℚ ({ζ, a} : Set K) = ⊤) :
    ∃ B : ℕ, ∀ p : Nat.Primes, B < p.val → 2 < p.val →
      d * orderOf (2 : ZMod p.val) ∣ p.val - 1 →
      ∀ (k : Type) [Field k] [CharP k p.val] (f : 𝓞 K →+* k) (x : 𝓞 K),
        ∃ z : ℕ, f x = (z : k) := by
  classical
  let b := RingOfIntegers.basis K
  choose z hz0 hzmem using fun i => prime_values_clear gen (b i)
  refine ⟨Finset.univ.sup (fun i => (z i).natAbs), ?_⟩
  intro p hp _ hdiv k _ _ f x
  let : Fact p.val.Prime := ⟨p.2⟩
  let S := (⊥ : Subfield k).toSubring.comap f
  have hS : Subring.closure ({ζ, a} : Set K) ≤ S.map (algebraMap (𝓞 K) K) := by
    apply Subring.closure_le.mpr
    intro y hy
    obtain ⟨m, hm, hm1⟩ : ∃ m : ℕ, y ^ d = (m : K) ∧
        (m : ZMod p.val) ^ orderOf (2 : ZMod p.val) = 1 := by
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · exact ⟨1, by simpa using hz.pow_eq_one, by simp⟩
      · rw [Set.mem_singleton_iff.mp hy]
        exact ⟨2, by simpa using ha, by simp⟩
    have hyint : IsIntegral ℤ y := IsIntegral.of_pow hd (hm.symm ▸ isIntegral_natCast m)
    let t : 𝓞 K := ⟨y, hyint⟩
    have ht : t ^ d = (m : 𝓞 K) := by
      apply RingOfIntegers.coe_injective
      rw [map_pow, map_natCast]
      exact hm
    refine ⟨t, ?_, rfl⟩
    change f t ∈ (⊥ : Subfield k)
    apply (Subfield.mem_bot_iff_pow_eq_self k p.val).mpr
    have hm1' := congrArg (ZMod.castHom (dvd_refl p.val) k) hm1
    rw [map_pow, map_natCast, map_one] at hm1'
    obtain ⟨u, hu⟩ := hdiv
    calc
      f t ^ p.val = f t ^ (p.val - 1 + 1) := by rw [Nat.sub_add_cancel p.2.one_le]
      _ = f t := by
        rw [pow_succ, hu, pow_mul, pow_mul, ← map_pow, ht, map_natCast, hm1', one_pow, one_mul]
  have hf : f x ∈ (⊥ : Subfield k) := by
    rw [← b.sum_repr x, map_sum]
    refine sum_mem fun i hi => ?_
    rw [map_zsmul]
    apply zsmul_mem
    have hn : (z i : k) ≠ 0 := by
      rw [Ne, CharP.intCast_eq_zero_iff k p.val, Int.natCast_dvd]
      exact fun h => (not_le_of_gt hp) ((Nat.le_of_dvd (Int.natAbs_pos.mpr (hz0 i)) h).trans
        (Finset.le_sup (f := fun i => (z i).natAbs) hi))
    obtain ⟨t, ht, he⟩ := Subring.mem_map.mp (hS (hzmem i))
    have ht' : f t ∈ (⊥ : Subfield k) := ht
    rw [RingOfIntegers.coe_injective he, map_zsmul, zsmul_eq_mul] at ht'
    rw [← mul_div_cancel_left₀ (f (b i)) hn]
    exact (⊥ : Subfield k).div_mem ht' ((⊥ : Subfield k).intCast_mem (z i))
  rw [← ZMod.fieldRange_castHom_eq_bot p.val] at hf
  obtain ⟨t, ht⟩ := RingHom.mem_fieldRange.mp hf
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective t
  exact ⟨n, by rw [← ht, map_natCast]⟩
private theorem multiples_upper {d : ℕ} (hd : 0 < d) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), pmass (SplitsTwo d) s ≤ κ d * poleLog s + C := by
  obtain ⟨K,f,h,z,a,hz,ha,gen⟩ := generated d hd
  obtain ⟨A,g⟩ := prime_values hd hz ha gen
  obtain ⟨B,b⟩ := many_reductions K
  apply pole_upper hd K (degree_lower hd hz ha) (A+B)
  intro q hq split
  rw [← count_homs K q.val q.property]
  exact b q (by omega) (g q (by omega) split.1 split.2)

end ManyMaps

/-- A bounded error at the pole is stronger than the assertion of Dirichlet density. -/
private def LogMass (P : ℕ → Prop) (c : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), |pmass P s - c * poleLog s| ≤ C

theorem multiples_mass {d : ℕ} (hd : 0 < d) : LogMass (SplitsTwo d) (κ d) := by
  obtain ⟨A,lo⟩ := multiples_lower hd
  obtain ⟨B,hi⟩ := multiples_upper hd
  refine ⟨max A B, ?_⟩
  filter_upwards [lo,hi] with s ls hs
  rw [abs_le]
  constructor <;> linarith [le_max_left A B,le_max_right A B]

-- The correction at 8 changes only the step from 4∥d to 8∣2d.
private def loss (d q : ℕ) : ℝ :=
  (if q = 2 ∧ 4 ∣ d ∧ ¬8 ∣ d then 2 else 1) /
    ((q : ℝ) * (if q ∣ d then (q : ℝ) else (q : ℝ) - 1))

private lemma even_factor {q d : ℕ} (pq : q.Prime) :
    (if 8 ∣ d*q then (2:ℝ) else 1) = (if 8 ∣ d then (2:ℝ) else 1) *
      (if q = 2 ∧ 4 ∣ d ∧ ¬8 ∣ d then 2 else 1) := by
  by_cases two : q = 2
  · subst q; split_ifs <;> first | norm_num; done | omega
  have co : Nat.Coprime 8 q := (Nat.coprime_two_left.mpr (pq.odd_of_ne_two two)).pow_left 3
  have iff : 8 ∣ d*q ↔ 8 ∣ d := ⟨co.dvd_of_dvd_mul_right,fun h => dvd_mul_of_dvd_left h q⟩
  simp only [iff,two,false_and,if_false,mul_one]

private theorem step_coeff {d q : ℕ} (pq : q.Prime) : κ (d*q) = κ d * loss d q := by
  have phi : ((d*q).totient : ℝ) = (d.totient:ℝ) * (if q ∣ d then (q : ℝ) else (q : ℝ)-1) := by
    split_ifs with h
    · rw [mul_comm d q,Nat.totient_mul_of_prime_of_dvd pq h,Nat.cast_mul,mul_comm]
    · rw [Nat.totient_mul (pq.coprime_iff_not_dvd.mpr h).symm,Nat.totient_prime pq,
        Nat.cast_mul,Nat.cast_sub pq.one_le,Nat.cast_one]
  rw [κ,κ,loss,even_factor pq,phi,Nat.cast_mul,div_mul_div_comm]
  congr 1
  ring

private lemma loss_step {d q r : ℕ} (pq : q.Prime) (pr : r.Prime) (ne : q ≠ r) :
    loss (d*r) q = loss d q := by
  have dv : q ∣ d*r ↔ q ∣ d := by
    have nd := pq.coprime_iff_not_dvd.mp ((Nat.coprime_primes pq pr).mpr ne)
    rw [pq.dvd_mul,or_iff_left nd]
  by_cases h : q = 2
  · subst q
    have co := Nat.coprime_two_left.mpr (pr.odd_of_ne_two (Ne.symm ne))
    have de (a : ℕ) : 2^a ∣ d*r ↔ 2^a ∣ d :=
      ⟨(co.pow_left a).dvd_of_dvd_mul_right,fun g => dvd_mul_of_dvd_left g r⟩
    have f : 4 ∣ d*r ↔ 4 ∣ d := de 2
    have e : 8 ∣ d*r ↔ 8 ∣ d := de 3
    simp only [loss,f,e,dv]
  · simp only [loss,h,false_and,dv]

private def major (q : ℕ) : ℝ := 1 / ((q:ℝ) * ((q:ℝ)-1))

private lemma loss_le {d q : ℕ} (pq : q.Prime) : 0 ≤ loss d q ∧ loss d q ≤ major q := by
  have q1 : 1 < (q:ℝ) := by exact_mod_cast pq.one_lt
  have u : 0 < (q:ℝ)-1 := sub_pos.mpr q1
  have qp : 0 < (q:ℝ) := by linarith
  unfold loss major
  by_cases h : q = 2
  · subst q
    split_ifs <;> first | norm_num; done | omega
  simp only [h,false_and,if_false]
  split_ifs
  · refine ⟨by positivity, div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_⟩
    exact mul_le_mul_of_nonneg_left (by linarith) qp.le
  · exact ⟨by positivity, le_rfl⟩

private def Clear (d : ℕ) (Q : Finset ℕ) (p : ℕ) : Prop :=
  SplitsTwo d p ∧ ∀ q ∈ Q, ¬SplitsTwo (d*q) p

private def coefficient (d : ℕ) (Q : Finset ℕ) : ℝ :=
  κ d * ∏ q ∈ Q, (1-loss d q)

private lemma clear_insert {q d : ℕ} {Q : Finset ℕ} (pq : q.Prime) (nq : q ∉ Q)
    (pr : ∀ r ∈ Q, r.Prime) (p : ℕ) :
    Clear (d*q) Q p ↔ Clear d Q p ∧ SplitsTwo (d*q) p := by
  constructor
  · rintro ⟨⟨hp,h⟩,e⟩
    have base : d * orderOf (2 : ZMod p) ∣ p-1 :=
      (show d * orderOf (2 : ZMod p) ∣ d*q * orderOf (2 : ZMod p) by
        rw [mul_right_comm d]; exact Nat.dvd_mul_right _ _).trans h
    refine ⟨⟨⟨hp,base⟩,?_⟩,hp,h⟩
    intro r hr non
    apply e r hr
    refine ⟨hp,?_⟩
    obtain ⟨x,ex⟩ := base
    let k := d * orderOf (2 : ZMod p)
    have pos : 0 < k := Nat.pos_of_dvd_of_pos (dvd_of_mul_right_dvd (show k*q ∣ p-1 by
      unfold k; rwa [mul_right_comm d])) (by omega)
    have test (u : ℕ) : d*u * orderOf (2 : ZMod p) ∣ p-1 ↔ u ∣ x := by
      rw [mul_right_comm d,ex,Nat.mul_dvd_mul_iff_left pos]
    have co := (Nat.coprime_primes pq (pr r hr)).mpr (show q ≠ r by rintro rfl; contradiction)
    rw [mul_assoc d q]
    exact (test _).mpr (co.mul_dvd_of_dvd_of_dvd ((test _).mp h) ((test _).mp non.2))
  · rintro ⟨⟨_,e⟩,b⟩
    refine ⟨b,fun r hr c => e r hr ⟨b.1, ?_⟩⟩
    have dvd : d*r ∣ d*q*r := by rw [mul_right_comm d q]; exact Nat.dvd_mul_right _ _
    rw [mul_comm _ (orderOf (2 : ZMod p))]
    exact (Nat.mul_dvd_mul_left _ dvd).trans ((mul_comm _ _).dvd.trans c.2)

private lemma mass_insert {q d : ℕ} {Q : Finset ℕ} (pq : q.Prime) (nq : q ∉ Q)
    (pr : ∀ r ∈ Q, r.Prime) {s : ℝ} (hs : 1 < s) :
    pmass (Clear d (insert q Q)) s = pmass (Clear d Q) s - pmass (Clear (d*q) Q) s := by
  unfold pmass
  rw [← (wsum (Clear d Q) hs).tsum_sub (wsum (Clear (d*q) Q) hs)]
  apply tsum_congr
  intro p
  have e : Clear d (insert q Q) p.val ↔ Clear d Q p.val ∧ ¬SplitsTwo (d*q) p.val := by
    simp only [Clear,forall_mem_insert]; tauto
  simp only [e,clear_insert pq nq pr]
  by_cases a : Clear d Q p.val <;> by_cases b : SplitsTwo (d*q) p.val <;> simp [a,b]

private lemma coeff_insert {q d : ℕ} {Q : Finset ℕ} (pq : q.Prime) (nq : q ∉ Q)
    (pr : ∀ r ∈ Q, r.Prime) :
    coefficient d (insert q Q) = coefficient d Q - coefficient (d*q) Q := by
  have prod : (∏ r ∈ Q, (1-loss (d*q) r)) = ∏ r ∈ Q, (1-loss d r) := by
    refine prod_congr rfl fun r hr => ?_
    rw [loss_step (pr r hr) pq (show r ≠ q by rintro rfl; contradiction)]
  unfold coefficient
  rw [prod_insert nq,prod,step_coeff pq];ring

/-- Exact mass after excluding any finite set of primes from the quotient index. -/
theorem finite_mass (Q : Finset ℕ) (pr : ∀ q ∈ Q, q.Prime) {d : ℕ} (hd : 0 < d) :
    LogMass (Clear d Q) (coefficient d Q) := by
  induction Q using Finset.induction_on generalizing d with
  | empty =>
    have eq : Clear d ∅ = SplitsTwo d := by funext p; simp [Clear]
    rw [eq]; simpa [coefficient] using multiples_mass hd
  | @insert q Q nq ih =>
    have h := pr q (mem_insert_self _ _)
    have t : ∀ r ∈ Q, r.Prime := fun r hr => pr r (mem_insert_of_mem hr)
    obtain ⟨X,hx⟩ := ih t hd
    obtain ⟨Y,hy⟩ := ih t (Nat.mul_pos hd h.pos)
    refine ⟨X+Y, ?_⟩
    filter_upwards [hx,hy,self_mem_nhdsWithin] with s a b hs
    rw [mass_insert h nq t (show 1 < s from hs),coeff_insert h nq t]
    rw [abs_le] at a b ⊢
    constructor <;> linarith

private lemma maj_range {q : ℕ} (h : 2 ≤ q) : 0 ≤ major q ∧ major q ≤ 1 := by
  have b : 2 ≤ (q:ℝ) := by exact_mod_cast h
  have w : 1 ≤ (q:ℝ) * ((q:ℝ)-1) := by nlinarith
  exact ⟨one_div_nonneg.mpr (by linarith),one_div_le_one_div_of_le (by norm_num) w |>.trans (by norm_num)⟩

private lemma tail_floor (N : ℕ) (h : 129 ≤ N) :
    127/128 ≤ ∏ i ∈ Ico 129 N, (1-major i) := by
  suffices 127/128 + 1/((N:ℝ)-1) ≤ ∏ i ∈ Ico 129 N, (1-major i) by
    have n : 129 ≤ (N:ℝ) := by exact_mod_cast h
    exact le_trans (le_add_of_nonneg_right (one_div_nonneg.mpr (by linarith))) this
  induction N,h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [prod_Ico_succ_top hn]
    have b : 129 ≤ (n:ℝ) := by exact_mod_cast hn
    have u : 0 < (n:ℝ) - 1 := by linarith
    have v : 0 < (n:ℝ) := by linarith
    have eq : major n = 1 / ((n:ℝ)-1) - 1 / n := by unfold major; field_simp; ring
    have hm := maj_range (show 2 ≤ n by omega)
    have le : 1/((n:ℝ)-1) ≤ 1/128 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have non : 0 ≤ 1-major n := sub_nonneg.mpr hm.2
    push_cast
    rw [add_sub_cancel_right]
    nlinarith [mul_le_mul_of_nonneg_right ih non, mul_le_mul_of_nonneg_right le hm.1]

private def smallPrimes : Finset ℕ :=
  {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127}

set_option maxHeartbeats 1800000 in
private lemma artin_floor : 37/100 ≤ (∏ q ∈ smallPrimes, (1-major q)) * (127/128) := by
  norm_num [smallPrimes,prod_insert,major]

private lemma uniform_floor {d : ℕ} (hd : 0 < d) (Q : Finset ℕ) (pr : ∀ q ∈ Q, q.Prime) :
    37/100 * κ d ≤ coefficient d Q := by
  let N := Q.sup id + 129
  let T := smallPrimes ∪ Ico 129 N
  have sub : Q ⊆ T := by
    intro q hq
    by_cases low : q < 129
    · have check : ∀ i ∈ range 129, Nat.Prime i → i ∈ smallPrimes := by decide +kernel
      exact mem_union_left _ (check q (mem_range.mpr low) (pr q hq))
    · have u : q ≤ Q.sup id := le_sup (f:=id) hq
      exact mem_union_right _ (mem_Ico.mpr ⟨by omega,by unfold N; omega⟩)
  have bnd : ∀ q ∈ smallPrimes, 2 ≤ q ∧ q < 129 := by decide +kernel
  have rangeT : ∀ q ∈ T, 2 ≤ q := by
    intro q hq
    rcases mem_union.mp hq with h|h
    · exact (bnd q h).1
    · exact (show 2 ≤ 129 by decide).trans (mem_Ico.mp h).1
  have dis : Disjoint smallPrimes (Ico 129 N) :=
    disjoint_left.mpr fun q h g => (bnd q h).2.not_ge (mem_Ico.mp g).1
  rw [mul_comm,coefficient]
  apply mul_le_mul_of_nonneg_left _ (kpos hd).le
  calc
    _ ≤ (∏ q ∈ smallPrimes, (1-major q)) * (127/128) := artin_floor
    _ ≤ ∏ q ∈ T, (1-major q) := by
      rw [show T = _ from rfl,prod_union dis]
      exact mul_le_mul_of_nonneg_left (tail_floor N (by unfold N;omega))
        (prod_nonneg fun i hi => sub_nonneg.mpr (maj_range (bnd i hi).1).2)
    _ ≤ ∏ q ∈ Q, (1-major q) := prod_le_prod_of_subset_of_le_one sub
      (fun q h => sub_nonneg.mpr (maj_range (rangeT q h)).2)
      (fun q h _ => sub_le_self _ (maj_range (rangeT q h)).1)
    _ ≤ _ := prod_le_prod (fun q h => sub_nonneg.mpr (maj_range (pr q h).two_le).2)
      (fun q h => sub_le_sub_left (loss_le (d:=d) (pr q h)).2 _)

private def ExactIdx (d p : ℕ) : Prop := 2 < p ∧ p - 1 = d * orderOf (2 : ZMod p)
private def predicted (d : ℕ) : ℝ := ⨅ B : ℕ, coefficient d B.primesLE

private lemma coeff_floor {d : ℕ} (hd : 0 < d) (B : ℕ) :
    37/100 * κ d ≤ coefficient d B.primesLE :=
  uniform_floor hd _ fun _ h => (Nat.mem_primesLE.mp h).2

private lemma predicted_floor {d : ℕ} (hd : 0 < d) :
    37/100 * κ d ≤ predicted d := le_ciInf (coeff_floor hd)

private lemma predicted_le {d : ℕ} (hd : 0 < d) (B : ℕ) :
    predicted d ≤ coefficient d B.primesLE := by
  apply ciInf_le _ B
  exact ⟨_,Set.forall_mem_range.mpr (coeff_floor hd)⟩

private lemma poleTop : Tendsto poleLog (𝓝[>] (1 : ℝ)) atTop := tendsto_log_one_div_sub_one_atTop

private lemma exact_clear {d p : ℕ} {Q : Finset ℕ} (pr : ∀ q ∈ Q, q.Prime)
    (h : ExactIdx d p) : Clear d Q p := by
  refine ⟨⟨h.1,h.2.symm.dvd⟩, ?_⟩
  have v : 0 < d * orderOf (2 : ZMod p) := h.2 ▸ Nat.sub_pos_of_lt (by have := h.1;omega)
  intro q hq c
  have g := c.2
  rw [h.2, mul_right_comm d q] at g
  exact (pr q hq).not_dvd_one (Nat.dvd_of_mul_dvd_mul_left v (by rwa [mul_one]))

private lemma mass_mono {s : ℝ} (hs : 1 < s) {P R : ℕ → Prop}
    (h : ∀ p, P p → R p) : pmass P s ≤ pmass R s := by
  refine (wsum P hs).tsum_le_tsum ?_ (wsum R hs)
  intro q
  split_ifs with a b <;> first | exact le_rfl | exact wpos _ _ | exact (b (h _ a)).elim

/-- Upper Dirichlet density at most the Euler product, unconditionally. -/
theorem index_ceiling {d : ℕ} (hd : 0 < d) (z : ℝ) (hz : predicted d < z) :
    ∀ᶠ s in 𝓝[>] (1 : ℝ), pmass (ExactIdx d) s / poleLog s < z := by
  obtain ⟨B,hb⟩ := exists_lt_of_ciInf_lt hz
  have pr : ∀ q ∈ Nat.primesLE B, q.Prime := fun _ h => (Nat.mem_primesLE.mp h).2
  obtain ⟨C,cs⟩ := finite_mass _ pr hd
  filter_upwards [cs,poleTop.eventually_gt_atTop 0,
      (poleTop.const_mul_atTop (sub_pos.mpr hb)).eventually_gt_atTop C,
      self_mem_nhdsWithin] with s h pos big hs
  have u := mass_mono (show 1 < s from hs) (P := ExactIdx d) (R := Clear d B.primesLE)
    (fun _ he => exact_clear pr he)
  apply (div_lt_iff₀ pos).mpr
  change C < (z - coefficient d B.primesLE) * poleLog s at big
  linarith [(abs_le.mp h).2]

-- Neither distribution estimate will involve the target d.
private def dividesMersenne (q p : ℕ) : Prop :=
  ∃ m : ℕ, p = q*m+1 ∧ p ∣ 2^m-1

private lemma mersenne_of_split {q p : ℕ} (h : SplitsTwo q p) : dividesMersenne q p := by
  obtain ⟨hp,l,e⟩ := h
  rw [mul_assoc] at e
  refine ⟨orderOf (2 : ZMod p)*l,by omega,?_⟩
  rw [← Nat.modEq_iff_dvd' (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))),
    ← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [pow_mul,pow_orderOf_eq_one,one_pow]

private def shell (u : ℕ) : Finset Nat.Primes := (Ioc (4^(u-1)) (4^u)).subtype Nat.Prime

private lemma in_shell {p : Nat.Primes} {u : ℕ} : p ∈ shell u ↔ Nat.clog 4 p.val = u := by
  refine (Finset.mem_subtype (p := Nat.Prime) (s := Ioc (4^(u-1)) (4^u)) (a := p)).trans ?_
  rw [mem_Ioc,← Nat.lt_clog_iff_pow_lt (by decide : 1 < 4),
    ← Nat.clog_le_iff_le_pow (by decide : 1 < 4)]
  have pos := Nat.clog_pos (by decide : 1 < 4) p.prop.one_lt
  omega

private lemma of_shell {p u : ℕ} (hu : 16 ≤ u) (lo : 2^(2*(u-1)) < p) (hi : p ≤ 2^(2*u)) :
    Nat.clog 4 p = u := by
  rw [pow_mul] at lo hi
  have a := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 4)).mpr (show 4^(u-1) < p from lo)
  have b := Nat.clog_le_of_le_pow (show p ≤ 4^u from hi)
  omega

private def Moderate (p : ℕ) : Prop := ∃ q : ℕ, q.Prime ∧
    Nat.sqrt (Nat.clog 4 p) < q ∧ q ≤ 2^(Nat.clog 4 p-Nat.sqrt (Nat.clog 4 p)) ∧ dividesMersenne q p

private def Tiny (B p : ℕ) : Prop := 16 ≤ Nat.clog 4 p ∧
  ∃ q : ℕ, q.Prime ∧ B < q ∧ q ≤ Nat.sqrt (Nat.clog 4 p) ∧ dividesMersenne q p

private lemma obstruction {B p d : ℕ} (h : Clear d B.primesLE p) (ne : ¬ExactIdx d p) :
    Tiny B p ∨ Moderate p ∨ Wide p := by
  have hp := h.1.1
  obtain ⟨l,hl⟩ := h.1.2
  have nl : l ≠ 1 := by rintro rfl; rw [mul_one] at hl; exact ne ⟨hp,hl⟩
  obtain ⟨q,pq,dq⟩ := Nat.exists_prime_and_dvd nl
  have sq : SplitsTwo (d*q) p := by
    refine ⟨hp,?_⟩
    rw [hl,mul_right_comm d]
    exact Nat.mul_dvd_mul_left _ dq
  have large : B < q := lt_of_not_ge fun b => h.2 q (Nat.mem_primesLE.mpr ⟨b,pq⟩) sq
  have split : SplitsTwo q p := by
    refine ⟨hp,?_⟩
    have g := sq.2
    rw [mul_assoc] at g
    exact dvd_of_mul_left_dvd g
  by_cases b : BelowBand q p
  · obtain ⟨u,hu,lo,hi,hq⟩ := b
    have e := of_shell hu lo hi
    rcases le_or_gt q (Nat.sqrt u) with small|mid
    · exact .inl ⟨by rwa [e],q,pq,large,by rwa [e],mersenne_of_split split⟩
    · exact .inr (.inl ⟨q,pq,by rwa [e],by rwa [e],mersenne_of_split split⟩)
  exact .inr (.inr ⟨q,pq,split,b⟩)

private lemma recip_mass {P : ℕ → Prop}
    (sm : Summable (fun p : Nat.Primes => if P p.val then (p.val:ℝ)⁻¹ else 0)) :
    ∃ C : ℝ, ∀ s : ℝ, 1 < s → pmass P s ≤ C := by
  refine ⟨_,fun s hs => (wsum P hs).tsum_le_tsum ?_ sm⟩
  intro p
  split_ifs
  · have v : 1 ≤ (p.val:ℝ) := by exact_mod_cast p.prop.one_le
    rw [weight,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le v (by linarith)
  · exact le_rfl

private def SmallCount (C : ℝ) : Prop := ∀ u : ℕ, 16 ≤ u → ∀ q : ℕ, q.Prime → q ≤ Nat.sqrt u →
  (((shell u).filter (fun p => dividesMersenne q p.val)).card : ℝ) ≤
    C * (shell u).card * major q

private def MediumCount (D : ℝ) : Prop := ∀ u : ℕ, 16 ≤ u →
  (((range (4^u+1)).filter (fun p => p.Prime ∧ 4^(u-1) < p ∧
    ∃ q : ℕ, q.Prime ∧ Nat.sqrt u < q ∧ q ≤ 2^(u-Nat.sqrt u) ∧ dividesMersenne q p)).card : ℝ)
    * (Nat.sqrt u : ℝ)^3 ≤ D * (4:ℝ)^u

private lemma medium_recip {D : ℝ} (hd : 0 < D) (h : MediumCount D) :
    Summable (fun p : Nat.Primes => if Moderate p.val then (p.val:ℝ)⁻¹ else 0) := by
  apply recip_shells _ D hd
  intro u hu
  refine le_trans ?_ ((h u hu).trans_eq (by rw [pow_mul]; norm_num))
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨ub,pp,lb,m⟩ := mem_filter.mp hp
  have e := of_shell hu lb (Nat.le_of_lt_succ (mem_range.mp ub))
  unfold Moderate at m
  rw [e] at m
  rw [pow_mul] at lb ub
  exact mem_filter.mpr ⟨ub,pp,lb,m⟩

private lemma majors {B : ℕ} (hb : 0 < B) (t : ℕ) :
    (∑ q ∈ Ioc B t, major q) ≤ 1 / (B:ℝ) := by
  by_cases h : B ≤ t
  · suffices (∑ q ∈ Ioc B t, major q) = 1 / (B:ℝ) - 1 / (t:ℝ) from
      this.trans_le (sub_le_self _ (by positivity))
    induction t,h using Nat.le_induction with
    | base => simp
    | succ t ht ih =>
      rw [sum_Ioc_succ_top ht,ih,major,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      have hp : 0 < (t:ℝ) := by exact_mod_cast (hb.trans_le ht)
      field_simp
      ring
  · rw [Ioc_eq_empty_of_le (lt_of_not_ge h).le,sum_empty]
    positivity

private lemma tiny_count {C : ℝ} (hc : 0 < C) (h : SmallCount C) {B u : ℕ} (hb : 0 < B)
    (hu : 16 ≤ u) :
    (((shell u).filter (fun p => Tiny B p.val)).card : ℝ) ≤ C * (shell u).card * (1/B) := by
  let T := (Ioc B (Nat.sqrt u)).filter Nat.Prime
  let U := fun q => (shell u).filter (fun p => dividesMersenne q p.val)
  have sub : (shell u).filter (fun p => Tiny B p.val) ⊆ T.biUnion U := by
    intro p hp
    obtain ⟨ps,_,q,pq,gt,le,div⟩ := mem_filter.mp hp
    rw [in_shell.mp ps] at le
    exact mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨gt,le⟩,pq⟩,mem_filter.mpr ⟨ps,div⟩⟩
  calc
    _ ≤ ∑ q ∈ T, ((U q).card:ℝ) := by exact_mod_cast (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ q ∈ T, C * (shell u).card * major q := by
      apply sum_le_sum
      intro q hq
      obtain ⟨le,pq⟩ := mem_filter.mp hq
      exact h u hu q pq (mem_Ioc.mp le).2
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_) (majors hb (Nat.sqrt u))
      intro j hj _
      have w := (mem_Ioc.mp hj).1
      exact (maj_range (by omega : 2 ≤ j)).1

private lemma shell_lower {u : ℕ} {p : Nat.Primes} (hp : p ∈ shell u) {s : ℝ} (hs : 1 < s) :
    ((4:ℝ)^u)^(-s) ≤ weight s p := by
  have a : p.val ≤ 4^u := (Nat.clog_le_iff_le_pow (by decide : 1 < 4)).mp (in_shell.mp hp).le
  have b : 0 < p.val := p.prop.pos
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast a) (by linarith)

private lemma shell_upper {u : ℕ} {p : Nat.Primes} (hp : p ∈ shell u) {s : ℝ} (hs : 1 < s)
    (h2 : s ≤ 2) : weight s p ≤ 16 * ((4:ℝ)^u)^(-s) := by
  have ub : (4:ℝ)^u ≤ 4*(p.val:ℝ) := by
    have e := in_shell.mp hp
    have a := Nat.pow_pred_clog_lt_self (by decide : 1 < 4) p.prop.one_lt
    have b := Nat.clog_pos (by decide : 1 < 4) p.prop.one_lt
    rw [e] at a b
    exact_mod_cast (show 4^u ≤ 4*p.val by
      rw [show 4^u = 4*4^(u-1) by rw [← pow_succ',Nat.sub_add_cancel b]]
      exact Nat.mul_le_mul_left _ a.le)
  have pos : 0 < p.val := p.prop.pos
  have m : (4:ℝ)^s ≤ 16 := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) h2).trans
    (by norm_num)
  unfold weight
  rw [Real.rpow_neg (by positivity),Real.rpow_neg (by positivity),← one_div,← div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine (Real.rpow_le_rpow (by positivity) ub (by linarith : 0 ≤ s)).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  exact mul_le_mul_of_nonneg_right m (by positivity)

private lemma tiny_shell {C : ℝ} (hc : 0 < C) (h : SmallCount C) {B u : ℕ} (hb : 0 < B)
    (hu : 16 ≤ u) {s : ℝ} (hs : 1 < s) (h2 : s ≤ 2) :
    (∑ p ∈ shell u with Tiny B p.val, weight s p) ≤ 16*C/B * ∑ p ∈ shell u, weight s p := by
  let T := (shell u).filter (fun p => Tiny B p.val)
  let a := ((4:ℝ)^u)^(-s)
  have ub := sum_le_card_nsmul T (weight s) (16*a) fun _ hp => shell_upper (mem_filter.mp hp).1 hs h2
  have lb := card_nsmul_le_sum (shell u) (weight s) a fun _ hp => shell_lower hp hs
  rw [nsmul_eq_mul] at ub lb
  calc
    _ ≤ (T.card:ℝ)*(16*a) := ub
    _ ≤ (C * (shell u).card * (1/B)) * (16*a) :=
      mul_le_mul_of_nonneg_right (tiny_count hc h hb hu) (by unfold a; positivity)
    _ = 16*C/B * ((shell u).card*a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lb (by positivity)

private lemma one_shell {u : ℕ} (hu : 16 ≤ u) {p : Nat.Primes} (hp : p ∈ shell u) :
    SplitsTwo 1 p.val := by
  have lb : 2 < p.val := by
    have b : 4^1 < p.val := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 4)).mp (by
      rw [in_shell.mp hp];omega)
    omega
  have t := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr (p.prop.odd_of_ne_two lb.ne'))
  rw [Nat.totient_prime p.prop,← ZMod.natCast_eq_natCast_iff] at t
  push_cast at t
  exact ⟨lb,by rw [one_mul];exact orderOf_dvd_iff_pow_eq_one.mpr t⟩

private lemma tiny_mass {C : ℝ} (hc : 0 < C) (h : SmallCount C) {B : ℕ} (hb : 0 < B)
    {s : ℝ} (hs : 1 < s) (h2 : s ≤ 2) :
    pmass (Tiny B) s ≤ 16*C/B * pmass (SplitsTwo 1) s := by
  refine (wsum (Tiny B) hs).tsum_le_of_sum_le ?_
  intro S
  let F := S.filter (fun p => Tiny B p.val)
  let f (p : Nat.Primes) := Nat.clog 4 p.val
  let I := F.image f
  have big (u : ℕ) (hu : u ∈ I) : 16 ≤ u := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    exact (mem_filter.mp hp).2.1
  have dis : (I : Set ℕ).PairwiseDisjoint shell := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun p a b => ne ((in_shell.mp a).symm.trans (in_shell.mp b))
  rw [← sum_filter,← sum_fiberwise_of_maps_to (s:=F) (t:=I) (g:=f) (fun p hp => mem_image_of_mem f hp)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((wsum (SplitsTwo 1) hs).sum_le_tsum
    (I.biUnion shell) (by intro p _; split_ifs <;> first | exact le_rfl | exact wpos _ _))
    (by positivity : 0 ≤ 16*C/B))
  rw [sum_biUnion dis, mul_sum]
  apply sum_le_sum
  intro u hu
  have eq : (∑ p ∈ shell u, if SplitsTwo 1 p.val then weight s p else 0) = ∑ p ∈ shell u, weight s p :=
    sum_congr rfl fun p hp => if_pos (one_shell (big u hu) hp)
  rw [eq]
  refine le_trans ?_ (tiny_shell hc h hb (big u hu) hs h2)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => wpos _ _)
  exact fun p hp => mem_filter.mpr ⟨in_shell.mpr (mem_filter.mp hp).2,(mem_filter.mp (mem_filter.mp hp).1).2⟩

private lemma union_mass (P R : ℕ → Prop) {s : ℝ} (hs : 1 < s) :
    pmass (fun p => P p ∨ R p) s ≤ pmass P s + pmass R s := by
  unfold pmass
  rw [← (wsum P hs).tsum_add (wsum R hs)]
  refine (wsum (fun p => P p ∨ R p) hs).tsum_le_tsum ?_ ((wsum P hs).add (wsum R hs))
  intro p
  by_cases a : P p.val <;> by_cases b : R p.val <;> simp [a,b,wpos]

private lemma compare_mass {d B : ℕ} {s : ℝ} (hs : 1 < s) :
    pmass (Clear d B.primesLE) s ≤ pmass (ExactIdx d) s +
      (pmass (Tiny B) s + (pmass Moderate s + pmass Wide s)) := by
  refine le_trans (mass_mono hs (R:=fun p => ExactIdx d p ∨ Tiny B p ∨ Moderate p ∨ Wide p)
    fun p h => or_iff_not_imp_left.mpr (obstruction h)) ?_
  exact (union_mass _ _ hs).trans (add_le_add le_rfl ((union_mass _ _ hs).trans
    (add_le_add le_rfl (union_mass _ _ hs))))

/-- The two estimates for *prime* q suffice simultaneously for all exact indices. -/
theorem exact_density {C D : ℝ} (hc : 0 < C) (h : SmallCount C) (hd : 0 < D) (g : MediumCount D)
    {d : ℕ} (hp : 0 < d) :
    Tendsto (fun s => pmass (ExactIdx d) s / poleLog s) (𝓝[>] (1 : ℝ)) (𝓝 (predicted d)) := by
  refine tendsto_order.mpr ⟨?_,index_ceiling hp⟩
  intro a ha
  obtain ⟨B,hb,b⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop (16*C) |>.eventually
      (gt_mem_nhds (sub_pos.mpr ha)))).exists
  let δ : ℝ := 16*C/B
  have dp : 0 ≤ δ := by unfold δ; positivity
  have slack : 0 < predicted d - a - δ := sub_pos.mpr b
  obtain ⟨U,fin⟩ := finite_mass B.primesLE (fun _ hq => (Nat.mem_primesLE.mp hq).2) hp
  obtain ⟨V,top⟩ := multiples_upper (show 0 < 1 by decide)
  obtain ⟨M,m⟩ := recip_mass (medium_recip hd g)
  obtain ⟨W,w⟩ := recip_mass wide_summable
  have endpt : ∀ᶠ s in 𝓝[>] (1 : ℝ), s < 2 :=
    (gt_mem_nhds (by norm_num : (1:ℝ) < 2) : Set.Iio (2:ℝ) ∈ 𝓝 1) |> nhdsWithin_le_nhds
  filter_upwards [fin,top,poleTop.eventually_gt_atTop 0,self_mem_nhdsWithin,endpt,
    (poleTop.const_mul_atTop slack).eventually_gt_atTop (U + δ*V + M + W)] with s f t pos hs h2 big
  change 1 < s at hs
  change U + δ*V + M + W < (predicted d - a - δ)*poleLog s at big
  have one : κ 1 = 1 := by norm_num [κ]
  rw [one,one_mul] at t
  have small : pmass (Tiny B) s ≤ δ * (poleLog s + V) :=
    (tiny_mass hc h hb hs h2.le).trans (mul_le_mul_of_nonneg_left t dp)
  apply (lt_div_iff₀ pos).mpr
  linarith only [big,(abs_le.mp f).1,compare_mass (B:=B) (d:=d) hs,small,m s hs,w s hs,
    mul_le_mul_of_nonneg_right (predicted_le hp B) pos.le]

private lemma unbounded_mass {P : ℕ → Prop} (M : ℕ)
    (h : ∀ A : ℝ, ∃ s : ℝ, 1 < s ∧ A < pmass P s) :
    ∃ p : ℕ, p.Prime ∧ M < p ∧ P p := by
  by_contra no
  let S : Finset Nat.Primes := (range (M+1)).subtype Nat.Prime
  obtain ⟨s,hs,lt⟩ := h S.card
  apply lt.not_ge
  unfold pmass
  rw [tsum_eq_sum (s:=S)]
  · have upper := sum_le_card_nsmul S (fun p => if P p.val then weight s p else 0) (1:ℝ)
      (fun p _ => by
        split_ifs
        · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast p.prop.one_le) (by linarith)
        · norm_num)
    simpa using upper
  · intro p np
    have b : M < p.val := by
      by_contra! small
      exact np ((Finset.mem_subtype (p:=Nat.Prime) (s:=range (M+1)) (a:=p)).mpr
        (mem_range.mpr (Nat.lt_succ_of_le small)))
    exact if_neg fun t => no ⟨p.val,p.prop,b,t⟩

private lemma above_one : ∀ᶠ s in 𝓝[>] (1 : ℝ), 1 < s := self_mem_nhdsWithin

/-- Unconditionally, for every finite cut-off one can avoid all those extra factors. -/
theorem avoids_primes {d : ℕ} (hd : 0 < d) (B M : ℕ) :
    ∃ p : ℕ, p.Prime ∧ M < p ∧ Clear d B.primesLE p := by
  refine unbounded_mass M fun A => ?_
  obtain ⟨C,f⟩ := finite_mass B.primesLE (fun _ h => (Nat.mem_primesLE.mp h).2) hd
  have pos := (show 0 < 37/100 * κ d by have := kpos hd; positivity).trans_le (coeff_floor hd B)
  obtain ⟨s,t,hs,b⟩ := (f.and (above_one.and
    ((poleTop.const_mul_atTop pos).eventually_gt_atTop (A+C)))).exists
  refine ⟨s,hs,?_⟩
  change A+C < coefficient d B.primesLE * poleLog s at b
  linarith [(abs_le.mp t).1]

private lemma realizes {d : ℕ} (hp : 0 < d)
    (h : Tendsto (fun s => pmass (ExactIdx d) s / poleLog s) (𝓝[>] (1 : ℝ)) (𝓝 (predicted d)))
    (M : ℕ) : ∃ p : ℕ, p.Prime ∧ M < p ∧ ExactIdx d p := by
  refine unbounded_mass M fun A => ?_
  have pos := (show 0 < 37/100 * κ d by have := kpos hp; positivity).trans_le (predicted_floor hp)
  have v := half_pos pos
  obtain ⟨s,lt,gt,hs,b⟩ := ((h.eventually_const_lt (half_lt_self pos)).and
    ((poleTop.eventually_gt_atTop 0).and (above_one.and
      ((poleTop.const_mul_atTop v).eventually_gt_atTop A)))).exists
  exact ⟨s,hs,lt_trans b ((lt_div_iff₀ gt).mp lt)⟩


/-
The witnesses below come from Bill McEachen's OEIS A101208 b-file, with the
first 612 terms from Eric Chen (https://oeis.org/A101208/b101208.txt).
We use only their index property.
For p = n*k+1 we certify order k simultaneously modulo every prime divisor q
of p. Thus q = i*k+1. Trial division on this progression suffices for the few
rows with k ≤ n. The modular powers and factor coverage adapt the A179383
certificate, following the ladder in A233549 (via the LTS wiki)
https://github.com/lefttosolve2/open-math-agents/blob/efd9f219734fd1719e0741ccba32058836d4cb1f/proofs/OeisA233549.conjecture_1.R1.H1.R1.H1.lean#L240-L261
-/
private def ciLadder (p : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ prev e => (prev (e/32)^32 * 2^(e%32)) % p)

private def ciPow (p e : ℕ) := ciLadder p (e.log2/5+1) e

private lemma ciPow_mod (p e : ℕ) : ciPow p e ≡ 2^e [MOD p] := by
  have step (d n : ℕ) (hn : n < 32^d) : (ciLadder p d n : ZMod p) = (2 : ZMod p)^n := by
    induction d generalizing n with
    | zero => rw [show n = 0 by simpa using hn, pow_zero]; exact Nat.cast_one
    | succ d ih =>
      rw [pow_succ] at hn
      change (↑((ciLadder p d (n/32)^32 * 2^(n%32)) % p : ℕ) : ZMod p) = _
      rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,ih _ (by omega),Nat.cast_pow,
        Nat.cast_ofNat,← pow_mul,← pow_add]
      congr 1; omega
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_ofNat]
  apply step
  rw [show (32 : ℕ) = 2^5 from rfl, ← pow_mul]
  exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

private def ciTrial (x b : ℕ) : Bool :=
  decide (2 ≤ x ∧ x < (b+1)*(b+1) ∧ x.gcd b.factorial = 1)

private lemma ciTrial_ok {x b : ℕ} (h : ciTrial x b = true) : x.Prime := by
  obtain ⟨hx,hs,he⟩ := of_decide_eq_true h
  refine Nat.prime_def_le_sqrt.mpr ⟨hx, fun m hm hm' hdiv => ?_⟩
  have hb := Nat.sqrt_lt.mpr hs
  have h1 := Nat.dvd_gcd hdiv (Nat.dvd_factorial (by omega) (show m ≤ b by omega))
  rw [he] at h1
  have := Nat.eq_one_of_dvd_one h1
  omega

private def ciPrime (x : ℕ) :=
  if x ≤ 100 then decide x.Prime else ciTrial x (if x < 10000 then 100 else 1400)

private lemma ciPrime_ok {x : ℕ} (h : ciPrime x = true) : x.Prime := by
  unfold ciPrime at h
  split at h
  · exact of_decide_eq_true h
  · exact ciTrial_ok h

private lemma ciFactor {r : ℕ} (hr : r.Prime) (fs : List ℕ)
    (h : r ∣ fs.prod) (hf : ∀ x ∈ fs, x.Prime) : r ∈ fs := by
  induction fs with
  | nil => exact (hr.not_dvd_one (by simpa using h)).elim
  | cons x xs ih =>
    rw [List.prod_cons] at h
    rw [List.mem_cons]
    rcases hr.dvd_mul.mp h with ht | ht
    · exact Or.inl (((Nat.dvd_prime (hf x (by simp))).mp ht).resolve_left hr.ne_one)
    · exact Or.inr (ih ht fun y hy => hf y (by simp [hy]))

private def ciOrder (p k : ℕ) (fs : List ℕ) : Bool :=
  decide (ciPow p k % p = 1 % p ∧ fs.prod^16 % k = 0) &&
    fs.all fun d => ciPrime d && decide (p.gcd (ciPow p (k/d) - 1) = 1)

private lemma ciOrder_ok {p k : ℕ} {fs : List ℕ} (hk : 0 < k)
    (h : ciOrder p k fs = true) {q : ℕ} (hq : q ∣ p) (nq : q ≠ 1) :
    orderOf (2 : ZMod q) = k ∧ (2 : ZMod q)^k = 1 := by
  simp only [ciOrder,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨hp,c⟩,t⟩ := h
  have a : (2 : ZMod q)^k = 1 := by
    have e := ((ciPow_mod p k).symm.trans hp).of_dvd hq
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr e
  refine ⟨orderOf_eq_of_pow_and_pow_div_prime hk a ?_,a⟩
  intro r hr dr eq
  have m := ciFactor hr fs (hr.dvd_of_dvd_pow (dr.trans (Nat.dvd_of_mod_eq_zero c)))
    (fun x hx => ciPrime_ok (t x hx).1)
  have e : 2^(k/r) ≡ 1 [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using eq)
  have hd := (((ciPow_mod p (k/r)).of_dvd hq).trans e).symm.dvd'
  have g := Nat.dvd_gcd hq hd
  rw [(t r m).2] at g
  exact nq (Nat.eq_one_of_dvd_one g)

private def ciSieve (p k : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i prev => prev && decide (p % (k*(i+1)+1) ≠ 0))

private lemma ciSieve_ok {p k b : ℕ} (h : ciSieve p k b = true)
    {i : ℕ} (hi : 0 < i) (hu : i ≤ b) : ¬ k*i+1 ∣ p := by
  induction b with
  | zero => omega
  | succ b ih =>
    change (ciSieve p k b && decide (p % (k*(b+1)+1) ≠ 0)) = true at h
    rw [Bool.and_eq_true,decide_eq_true_eq] at h
    rcases hu.eq_or_lt with e | l
    · rw [e]; exact fun d => h.2 (Nat.mod_eq_zero_of_dvd d)
    · exact ih h.1 (by omega)

private def ciGood (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p - 1 = n * orderOf (2 : ZMod p)

private def ciCheck (n k b : ℕ) (fs : List ℕ) : Bool :=
  let p := n*k+1
  decide (0 < k ∧ 2 < p ∧ p < (k*(b+1)+1)^2) && ciOrder p k fs && ciSieve p k b

private lemma ciCheck_ok {n k b : ℕ} {fs : List ℕ} (h : ciCheck n k b fs = true) :
    ciGood n := by
  let p := n*k+1
  change (decide (0 < k ∧ 2 < p ∧ p < (k*(b+1)+1)^2) && ciOrder p k fs &&
    ciSieve p k b) = true at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk,hp,bound⟩,ord⟩,s⟩ := h
  refine ⟨p,?_,by omega,?_⟩
  · by_contra bad
    let q := p.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have : Fact q.Prime := ⟨hq⟩
    have d : q ∣ p := Nat.minFac_dvd p
    obtain ⟨ho,he⟩ := ciOrder_ok hk ord d hq.ne_one
    have dvd : k ∣ q-1 := by
      rw [← ho]
      apply ZMod.orderOf_dvd_card_sub_one
      intro hz
      rw [hz,zero_pow hk.ne'] at he
      exact zero_ne_one he
    obtain ⟨i,hi⟩ := dvd
    have h2 := hq.two_le
    have eq : q = k*i+1 := by omega
    have ip : 0 < i := Nat.pos_of_ne_zero (by intro z; rw [z,mul_zero] at eq; omega)
    have iu : i ≤ b := by
      have lt : q^2 < (k*(b+1)+1)^2 := (Nat.minFac_sq_le_self (by omega) bad).trans_lt bound
      by_contra big
      rw [eq] at lt
      exact lt.not_ge (Nat.pow_le_pow_left
        (Nat.add_le_add_right (Nat.mul_le_mul_left k (by omega : b+1 ≤ i)) 1) 2)
    exact ciSieve_ok s ip iu (eq ▸ d)
  · rw [(ciOrder_ok hk ord (dvd_refl p) (by omega)).1]
    exact Nat.add_sub_cancel _ _

-- The mixed-radix digits store the distinct prime factors in descending order,
-- each decreased by one. The quotient stores k divided by their product, minus one.
private def ciDigit (d : ℕ) (tail : List ℕ) := if d = 0 then [] else (d+1)::tail

private def ciRow (n x : ℕ) : Bool :=
  let fs := ciDigit (x%2000000) <| ciDigit (x/2000000%600) <| ciDigit (x/1200000000%50) <|
    ciDigit (x/60000000000%13) <| ciDigit (x/780000000000%3) <| ciDigit (x/2340000000000%2) []
  let k := (x/4680000000000+1)*fs.prod
  ciCheck n k (if n < k then 0 else if n < 9*k then 2 else 21) fs

private def ciRows (hi : ℕ) : List ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun lo => decide (hi ≤ lo))
    (fun x _ rest lo => ciRow (lo+1) x && rest (lo+1))

private def ciSpan (lo hi : ℕ) : Prop := ∀ n, lo < n → n ≤ hi → ciGood n

private lemma ciRows_ok {lo hi : ℕ} (xs : List ℕ) (h : ciRows hi xs lo = true) :
    ciSpan lo hi := by
  intro n l u
  induction xs generalizing lo with
  | nil => exact (l.not_ge (u.trans (of_decide_eq_true h))).elim
  | cons x xs ih =>
    change (ciRow (lo+1) x && ciRows hi xs (lo+1)) = true at h
    rw [Bool.and_eq_true] at h
    by_cases e : n = lo+1
    · rw [e]
      exact ciCheck_ok (by exact h.1 : ciRow (lo+1) x = true)
    · exact ih h.2 (by omega)

private lemma ciMerge {lo mid hi : ℕ} (a : ciSpan lo mid) (b : ciSpan mid hi) :
    ciSpan lo hi := by
  intro n l u
  exact (le_or_gt n mid).elim (a n l) (fun h => b n h u)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo100 : ciSpan 0 100 :=
  ciRows_ok [
    1,2,2000006,4680002000006,18720002000004,4,2000082,9360000000002,4680002000010,4000004,
    1204000004,2000072,4681208000016,9360004000004,4681204000016,32760000000001,4681204000006,6,1204000052,4681204000012,
    62408000046,4681204000004,1224000030,18720000000004,1204000102,36000028,1208000010,1204000016,4681212000088,112,
    2000010,121680000000002,4681204000042,78,4681208000060,1208000030,1204000058,28,4680002000456,14040002000040,
    1204000070,4000016,4742412000022,1204000096,4680002000030,32760002000006,9361204000030,4680002000010,4681208000052,46,
    2000658,4680002000126,4680002000430,336,2000442,9360004000012,2000136,8000010,4681304000066,2000232,
    56161208000012,4680002000040,4681204000136,1204000016,2000576,4680002000196,4681204000016,131040002000028,1212000166,4680002000030,
    23401204000066,18720000000004,1304000060,8000030,1232000046,4680002000306,1232000040,640,1204000036,2408000040,
    18720002000004,222,4680002000880,1236000052,4681204000028,14041208000040,229321208000006,12000096,4681204000156,262,
    4681204000042,79561204000004,1224000100,18724812000018,2000606,46,1208001668,4000408,4681256000112,4680002000102] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo200 : ciSpan 100 200 :=
  ciRows_ok [
    62432000022,1092,2000310,14041204000036,2000012,4681224000018,23401204000010,2000460,2000640,4000066,
    2000282,24000030,4680002000568,4680002000262,2001150,14040002000366,4742412000018,96,4680002001102,52,
    4681212000126,9360004000030,4680002000460,4681220000112,74880002000016,396,79561204000070,4000508,1204000006,8000022,
    4680002001306,145080002000016,4680002001122,1132560000000002,4680002000466,396,74880002000016,12000096,1208000066,4681204000012,
    4681208000030,14041204000036,4681208000240,4681208000018,23401204000126,4681224000112,4680002002088,1232000138,4680002003910,4681208000042,
    4681204000192,32761204000012,4681220000100,5682,23462412000012,2000660,4681204000508,2068,102961204000022,20000046,
    1212000222,2110,4742408000018,2000096,4681204000066,3360,2000882,1220000022,4681224000366,12000016,
    4680002002212,4681204000006,4681208000060,8000136,2000262,592,28081212000012,8000106,9361204000190,14040002000058,
    4681204001608,2140,2000750,2412000018,1204000222,4681208000222,1208000522,14040002000726,1212000082,98280002000010,
    23462424000016,229320002000004,4680002000192,56000126,64812000028,4744820000012,4681212000520,4681208000012,4681204000876,4812000030] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo300 : ciSpan 200 300 :=
  ciRows_ok [
    4681204000408,20000028,585001204000006,32760002000088,1220000630,112,4680002000306,4000078,1204001758,2412000018,
    62420000082,9422412000022,42121204000004,36000066,4742408000046,2000112,2000448,4000016,2003510,32760002000222,
    1208000100,2408000030,4681204000070,2998,9361204000112,42,62408000388,2000966,1208003300,4000358,
    1204000112,1152,2004800,2408000112,4681224000228,304201204000010,9361204000040,9579960000000001,4680002001696,180,
    1204000106,74880020000016,4681208000108,4681220000040,1208000700,4656,1236000040,14041208000010,4681220000070,4681224000036,
    4681204002272,1212000138,2009520,70200002000030,2000970,14040002000028,62412000192,88921208000010,1204001948,4681204000672,
    60841212000012,2420000016,4681212000022,8000940,4680002001782,4742408000058,4681244000148,1212000088,4742412000190,1212,
    2003670,62436000036,64836000042,9360004000570,62408000012,1236000028,1204000270,2408000006,1208001090,62420000016,
    42121208000022,8000502,62424000292,4681208000408,4680002000600,93600004000006,374400002000002,12000030,4742408000066,3862,
    4681208000028,37502408000012,1376000112,36000102,4680002002886,2590,4681224000082,9362424000030,1220000088,23401204000004] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo400 : ciSpan 300 400 :=
  ciRows_ok [
    4681280000238,3328,2004482,4000060,5584832000018,1542,1204000732,1204000156,1212000442,500761204000006,
    4681208000072,4000070,4681204000070,51542412000016,2000058,1204000010,37441204000006,14041204000042,1244000036,24000112,
    79561204000028,1878,23401204000078,14041208000042,9422412000018,40,4681204000052,4000292,4680002000022,257400002000006,
    1204002616,64812000070,1224000040,70201204000162,9361204001102,4812000016,46864820000012,14041208000010,4742424000096,62408000030,
    1204011242,6352,9422420000012,124812000012,4680002000136,2250,1208001258,14041204000042,4681204000420,51481204000102,
    2001870,3732,93601204000006,44000088,23401204000282,4742412000018,2005868,4812000178,1280000130,952,
    1204000486,4681236000088,64820000012,2007588,2005736,4000178,37441204000268,37442420000022,1304000072,150,
    18721208000330,2000808,2000976,4001102,67224000028,1208000498,28081212000192,4681208000190,4680002001326,904836000030,
    18782408000022,4002062,4681204000576,60000072,23401204000022,9360004000022,4680002000016,4680002003708,4680002005572,4000918,
    1316000156,8000108,4681208000180,2408000060,4681272000040,4680002000438,1232001008,131040032000028,4680002000030,121680004000030] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo500 : ciSpan 400 500 :=
  ciRows_ok [
    4681220000126,810,46864820000018,669241204000004,9361204000016,140000166,4680002004690,4680002000358,4744812000586,14040002000330,
    4680002002398,1204001600,121681204000052,2408000130,4681236000078,224640012000040,4681204000232,2408000016,4742484000052,1224000018,
    4680002007866,4820000022,23401204000156,4824000052,4681204001048,444601204000012,1344000082,4681204000166,4681220000570,4001222,
    4681208000042,1230,4681260000060,5638,2003658,1212001696,4681204000232,1048,62412000190,4812000012,
    1204006010,120000210,64880000042,1208000306,4680002000330,112322408000022,64812000108,294840002000004,1236000618,8000058,
    2002818,182521208000010,4680002001608,4742408000028,4681260000106,2000910,9361204000036,9484812000036,4747224000022,1220000270,
    4742412000012,2420000036,23462408000028,4681212000022,46801220000088,32761208000058,4681208001986,4681220000070,2001360,8001236,
    23401204000136,2420000240,4742444000166,8000030,2000250,4742408000088,2001008,32761204000046,1208000970,20000040,
    2000520,24000430,4680002001050,1204001776,46800002000010,176000108,4681204000198,60000046,62420000112,2424000052,
    1204000856,60841212000028,1220000270,15472,753481204000022,12000708,4681204000388,9360004000438,4681204000096,9361204000078] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo600 : ciSpan 500 600 :=
  ciRows_ok [
    4680002002548,9362424000028,4680002003910,32760002000096,60902408000006,164000096,4680002000336,1212000010,4681320000106,9360004000036,
    79236000036,65520004000004,42121208000012,4742412000060,4680002000760,294840002000060,4680002003108,9360004000004,4681208000136,1132560000000002,
    1236000066,4681224000018,1212000820,163801204000106,4680002002850,51542408000006,56161224000126,112321208000018,1204000138,2420000058,
    62408001012,9361204000430,9361204002616,4000522,79622432000030,1212000336,1256000156,51480002000002,1204000256,14041204000226,
    62412000828,18720008000196,1220001296,1208000060,1204003018,42121208000100,4680002000348,1204000970,2000796,1860,
    4680002001696,14040002000102,4680002001062,12000136,2004602,14102412000010,4681236000352,4681224000046,4681204000928,2003642,
    1208000256,4681208000196,4681208001470,2001096,4742408000078,14041204001302,79622408000006,4000018,4742420000546,2412000042,
    1208003906,4681220000060,4747256000036,4681208000058,4681204000018,4000498,10272024000018,32760002000130,4680002003312,4680002001200,
    9361204000568,232,42184812000012,112,2006360,12000600,1244000280,70201204000016,4681220000616,5416,
    4680002000042,8000292,1204001830,56000190,23401204000010,907224000042,4742444000040,2412000100,2000786,62412000016] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo700 : ciSpan 600 700 :=
  ciRows_ok [
    4742408000012,32761208000036,23462408000036,145081204000066,28142412000082,4956,1208002082,12000046,248041204000010,4680002002082,
    4681244000192,1244000100,1224001480,19236000030,4681332000126,60000072,4681204002356,2338,1208008166,4681232000030,
    2015600,1600560000000006,4681404000232,145081204000058,2005812,2412000150,2003346,4681232000082,9361204001452,12,
    62412000162,2472000040,4681208002550,4681232000190,4681204000750,14040002000586,4681204000388,3136,1208000570,64820000028,
    5587232000060,4681232000066,1204000640,3739320002000004,62444000100,4004050,23401204000130,4681208000088,1204000466,14041244000130,
    4681204000772,60841212000072,4681356000136,4680002001542,2000226,4681204000682,1212000210,12000312,1212000576,1208000312,
    4681204001830,42121208000148,18782408000028,8000418,37441204000238,3930,56161224000250,4680002000058,1272000060,4004138,
    42184820000030,12000028,9422424000028,84240036000022,4680002004362,32761232000070,2003036,8740,1208003186,37440004000052,
    4681208000420,374400004000052,4680002011410,4681220000282,4681272000072,14040002000108,46864820000018,44000028,4681236000586,4000196,
    4680002004026,1356000240,1208000352,4812000358,4680002000262,3322,4681212000156,126360002000006,4681208000058,62420000346] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo800 : ciSpan 700 800 :=
  ciRows_ok [
    4680002025672,93600004000006,64824000210,9362424000030,865801204000030,4681204000018,2008706,62424000042,9422412000018,1193401204000010,
    4681272000126,2000238,18784836000066,2686,2001498,1236000228,1292000190,4001866,4681212001870,24000172,
    4680002010638,28080012000178,1376000106,14041220000228,4681244000162,12032000030,4681212000876,1696,1376000280,13758,
    4744812000042,4681212000162,4680002001782,4812000222,4680002000466,9360004000012,4744812000060,238,4681204004000,4680002001948,
    4680002000058,23462408000012,2013590,2002028,23401204000012,32760002000232,2005386,1204002520,904836000052,6520,
    18721208001438,7192,4681212000222,13566,23462424000072,2001788,4681236000072,32000600,4680002006150,4001692,
    4680002003526,12478,37441204000348,2000936,1392000156,2472000250,2006078,1208000196,2022540,56000486,
    4681208001180,4681212000312,135721204000004,14040002000448,9361204000382,80000102,4742412000040,4680002011940,4680002004750,14040002000222,
    1212006778,8000336,19624812000018,6636,23462408000256,9484820000012,1212001096,9422420000052,28081212000408,4001722,
    4680002002776,4681204000106,4681392000108,28084812000018,4681204002410,14102456000066,904820000012,14040002000078,4681212002280,4681224000022] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo900 : ciSpan 800 900 :=
  ciRows_ok [
    2001200,2436000502,4681208001152,2005506,4680002028410,18720008000052,2006378,64856000040,4681204001578,14040002000102,
    24304824000028,4681204000268,453961204000006,37442408000070,9361204001150,2003168,173222412000018,4742408000102,67224000028,14104812000096,
    4681208000462,8160,37441204000232,2444000040,1208002592,127220000100,2000498,14041224000088,4744824000238,3556,
    1204002860,4680002000306,4681316000138,14106,5707224000028,121680002000002,1260000082,23401204000166,1272000150,1208000336,
    2000640,4680002005656,1220000112,32761208000106,1256000556,159120008000006,4681272000306,37440004000180,1232000096,102960004000022,
    4747224000382,9361204001116,4681204001510,814320008000006,1340000112,8001696,1208003676,14436000036,1400000138,1224000138,
    4744832000106,4680002002220,4680002051058,4001912,62456000618,561602412000010,2004638,1204000250,4744860000096,32760002000106,
    9422408001150,7840,4742408000598,9360004000606,4744844000148,4681204000460,4681204000336,121680000000002,4681208001062,3852,
    9422424000016,222,1212000592,14041204001746,907220000030,6420,4680002006100,8000060,4680002033150,12001300,
    4744832000022,4742420000192,4680002001582,1096,1204000192,9360004001122,4681224000222,12032000180,4680002000940,1212000136] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo1000 : ciSpan 900 1000 :=
  ciRows_ok [
    2050332,2408000682,2012490,1998,1204006598,2686,1204013240,904824000040,4680002006760,4002338,
    4681212000046,8000130,72032000070,4007320,1208000498,62408000210,23401204000882,4000126,140401220000030,60841204000006,
    23401204000330,162,4681208004230,2000940,4742424000690,92000210,4681204000918,1256000192,2011316,32000658,
    1284000700,14041244000088,4681212000568,12456,2008526,2000082,4681204002962,4000096,9422420000088,14041256000042,
    4680002010588,132000166,23401204000078,586,4681220001258,23130,23462408000388,14944820000016,1220000030,4001618,
    4681212000228,1272000058,62408000750,243360004000052,154441232000072,32761204000346,2005208,60000198,4681204000520,28080012000078,
    1204004506,14041204000036,3205800002000006,107702424000018,2010728,4680002004512,23462424000030,2005736,1224000808,11970,
    4680002005086,32761204000196,2001612,4004518,4742412000106,8000598,4747272000058,2408000100,4744836000502,14040002000018,
    229321208000012,2424000030,1256000082,5412,374401204000030,19236000060,1204000408,4680002007392,23401204000976,6948,
    62460000190,36000796,1232000108,4742408000372,72036000190,32761208000006,4680002003078,4820000238,4680002005002,20000058] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo1100 : ciSpan 1000 1100 :=
  ciRows_ok [
    4681392000106,12056000040,1204013596,14041208000112,1204001438,18724812000150,4681344000316,2002152,4744812000310,9360004001062,
    1244000336,1220000282,4747280000066,14040002000162,4681280000106,2408000006,2005112,112322408000012,1204000108,62436000070,
    4681220001408,104000192,1284000136,3498,1208002296,7220000070,1244000540,64812000352,4747224000100,18720008000612,
    23401204000022,28080012000156,2032932,36000880,1212000100,2007018,74942432000018,20000910,2014626,4000058,
    2009520,164000772,67256000088,4680002000570,1244000918,145080002000226,4681204000292,12002670,23462420000066,92000100,
    149822420000066,1244000238,1256000768,37442408000198,2007242,1320,1208005232,12910,1204001276,594360002000060,
    4681220000282,4680002001450,1340000732,819000002000010,4681356000148,9484824000058,4681220000486,107641204000172,62436000180,4681284000046,
    1260000108,3000,1212000210,718,4680002024102,107641204000058,9422420000046,145142412000018,4681292000060,2010,
    18721208000952,374400004000016,23462436000052,14041212000082,4681204003726,24000520,4681212000270,2444000082,4681212001012,12001068,
    9361204001306,14041232000028,4680002032832,67576,4742408000088,14460,4680002010390,150,4680002011070,62504000060] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo1200 : ciSpan 1100 1200 :=
  ciRows_ok [
    4680002006868,18720008000420,904812000310,1684800000000018,453960002000006,4680002001048,4680002000040,266760002000028,4752036000396,9360004003388,
    4680002006882,8001128,4681212002398,580320008000018,224641212000072,18721208000346,135782408000040,9360004000460,4680002012472,8000358,
    62624000130,37442408000012,84302408000018,2010938,4681208000858,42121208000042,9361204000126,2436000036,4681260000150,56000990,
    4681292000066,482040002000012,4681220001860,8003636,4680002000408,700,678600002000072,14040002001996,4742408000838,1212002010,
    2004000,12032000022,4742408000358,2412000408,1260000462,124824000028,2003406,4681236000130,1204007218,725401204000012,
    4742412000058,2424000066,121681204000100,2408000396,2005646,62408001380,4681204000072,2456000070,4747232000052,37442432000030,
    1224000732,2412000210,23401204000606,2003216,472742420000016,70262412000058,4680002005778,247232000018,37441204000010,3718,
    4680002007368,14040002000030,74432000112,32000820,4742412000276,8220,2013396,163862408000006,2010390,74432000042,
    2024120,374400004000006,1356000148,4007212,4680002003208,121680004000030,79561204000330,519481208000006,453961212000030,4003546,
    4681224000520,4747260000042,4681244000030,1422,23401204000316,9422408000178,2012712,49260,4681204008698,2420000078] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo1300 : ciSpan 1200 1300 :=
  ciRows_ok [
    4752036000196,93724812000010,1204009160,4681284000096,1236000738,60000466,18721208000982,37440004000082,67224000018,12001656,
    9361204000066,149822412000010,4681204000990,7236000112,2001278,2412000226,5584812000030,4836000100,79561204000030,248041204000042,
    4681256000036,12036000088,9422420000028,14041260000052,1212001222,70200002000618,2000682,62412000466,4680002021850,8004216,
    1208000006,8001872,1244000586,104000238,1212000012,14102408000012,4680002006366,3256,3407040002000002,145080002000042,
    28147236000042,30210,23462436000162,107641204000052,1364000106,32000172,2014778,12000420,4681236000066,2492000082,
    4681208002310,14041204000616,62420000028,20000462,1204000852,4001278,1204000858,84244836000022,4680002008080,4681272000040,
    4742408000238,8015120,64832000750,5166,37441204000946,176000166,9361204000586,14041272000066,4681204000130,9362432000072,
    4681256000126,37440004000012,4681212000732,200000162,1208004702,149761204000010,79561204000570,4681220000102,9361204000498,1193400002000018,
    1256001048,9642,1204005280,276182408000006,2000016,145081208000180,4681256000060,2856,9361204001668,906,
    64820000952,4681212000616,4680002002998,3432,1220000292,20000052,62436000520,80000726,2006966,4681204001372] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo1400 : ciSpan 1300 1400 :=
  ciRows_ok [
    4681204018190,32760002000010,28081212000658,2412000348,1208001548,4482,4680002006088,64856000036,112321208000060,52,
    4681212000190,4680002002790,191942412000022,16086,4680002046020,32761208000006,224641212000058,4824000040,1832000382,407160002000010,
    4680002025356,8015678,4681284000096,2013228,23462436000072,4680002005296,4681212002136,121680004000004,1232001612,1717561204000022,
    1204003580,1208004156,1404000190,8007488,4681212003022,44000130,62676000156,8000946,4744916000078,62460000232,
    4680002004288,4681224000036,2022650,18720004000004,62424000178,14102408000006,1208004098,62412000082,1204002202,4681260000192,
    4744824000100,12032000028,2020352,1006201204000012,42184836000028,2391480002000004,23462412000036,23462408000006,4681208004492,8001048,
    23401204000856,88921208000036,4681204008092,14041224000366,1204000078,12001290,2269801204000030,4832000096,4680002002952,4002080,
    2026262,14041284000178,1204015606,2408000658,4681224002052,4812000282,2035752,145081212000012,9422472000138,14040002001380,
    62420002776,9360004001900,3407040002000002,17106,4681212000046,8000066,23401204006840,9361204003528,2005800,2432000042,
    1208004942,4072,2042220,168480020000036,23462408000312,2003922,4742408000418,4680002003088,4742564000162,120000088] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo1500 : ciSpan 1400 1500 :=
  ciRows_ok [
    1404000502,14041204000180,37441204003888,4681212000700,4681204002718,4681208000420,62460000058,2432000096,4681204001306,32760002000016,
    4681208000640,23401204000852,2012696,4956000106,1204004792,2412000460,4742408004092,444600002000002,4681392000162,107641204000058,
    62472000082,112320008000016,4681304000250,32761260000052,46862420000082,6342,2022026,37441204000018,79622408000028,8001488,
    1208003966,9828,1212001782,4681220000226,9422444000232,64884000136,18721208000612,7232000418,23401204000348,12000310,
    154441232000060,2484000378,4680002020440,1212003322,2000852,14436000058,79622408000112,2408000006,4681208005716,8010078,
    23401204000250,1332000240,4681204006352,32760002000886,1220001552,46800020000042,23462412000466,4681204000346,23462444000270,4681224000172,
    4680002010266,32760002001212,4680002011482,62432000040,4681204001782,4744812000108,2069898,145080002000228,374462412000036,1860,
    1212000196,9360004000006,4680002008422,204000240,4680002021382,5584824000022,37441204000690,60000646,42121208000106,62408000072,
    4681220000522,32000366,1204000576,1027224000022,4680002009940,4681212000336,1232001438,1608,2013036,9487224000108,
    4680002003792,2269800002000002,1356000546,4680002002340,62408000756,1666,1472000400,20000136,23401204002556,88921208000060] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo1600 : ciSpan 1500 1600 :=
  ciRows_ok [
    62432004390,260000150,4681244000156,36000630,46801220000072,23670,4681532000256,1232000268,2028660,2412000612,
    1204005736,3528,1204013186,23462424000030,4681208003636,4681236000072,4680002004456,4832000156,9422444000880,20001062,
    4680002002026,4920000082,4681204002206,1332000166,1340000162,4844000502,64856000198,18844836000058,1316000070,4680002000672,
    4747256000232,2002646,4680002001692,4832000072,81660000042,2130,64884000138,9360004000418,4681236000828,14041260000148,
    4681204001050,14040002000004,74520000070,2000990,67260000040,112320008000046,4681212001810,18784820000040,4681204000600,20002310,
    74881232000046,9360004000010,4681256000138,8000462,2019390,1220001480,4680002003060,14040002005386,4680002007522,24000658,
    4680002015816,12004492,4680002004512,219961204000028,4681204000100,14102436000042,1232000786,11908,1208001192,65522408000066,
    4681272000178,1212000568,4681204001752,14040002000078,4680002006202,18722408000022,4681260000556,8000606,4742424000198,4681232000066,
    4742564000102,4681208002212,62616000768,80000238,2032932,4744812000336,1212004800,62412000070,9361204010852,2080,
    4680002003846,8004020,4752072000042,70201204001878,9422456000102,5985720002000004,4681204002466,7516,4680002002550,32761212000018] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo1700 : ciSpan 1600 1700 :=
  ciRows_ok [
    1212000462,13102,4680002012432,4681280000072,1232000432,4832000348,4742412001708,32000700,4742436001032,3778,
    4744836000022,1208001566,4680002004918,79561204000018,37440002000002,2408000768,2024168,42184812000030,4681208000096,4681208000016,
    5584860000066,379081220000040,4681204000502,92000358,64820000222,4681208002860,4681204013182,62412001102,1224000136,12000042,
    4681208003852,32000112,4680002007962,4759236000030,2006262,9361204000738,4681256000030,876,4681204000070,4681224000100,
    4681204004788,4680002004218,1224000486,70201236000052,4680002000810,21660000052,23462412000448,786240000000012,4681208008640,4680002006196,
    4681256000112,2001626,2004800,2408001426,5584860000058,1522,9422408002776,4680002000838,2087886,2020758,
    60841212000196,294840002000006,1208012378,2460000102,1232000136,32760002000606,4681212000676,4680002003312,4680002014886,7220000072,
    2026430,9361204000312,4681236001558,4680002003162,4681212002472,4681220000012,4681204008622,37956,9361204005658,4001596,
    1376000180,2408001236,64880000078,4747224000036,9422408000036,132000210,64884000108,28080012000172,4681280000682,104000082,
    4681236000280,4681272000456,62592000150,3592,1204007012,20001612,62484000192,2484000502,9361204008838,32761204000148] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo1800 : ciSpan 1700 1800 :=
  ciRows_ok [
    2002592,2408000238,229384812000018,88920002000004,4681204003322,60000196,72036000042,79622420000016,64916000078,4000162,
    67284000250,2548,4681204002542,4880000042,4680002008866,2010890,4680002009678,28080012000508,2001486,37442420000052,
    1244001162,4680002000946,5592024000130,62544000100,140401232000030,27240,1236004020,34588,2045196,4681212000016,
    1256000646,1280000372,4681208000210,3432,72024000108,2410,248041204000036,32822408000022,1340000316,1224000148,
    64856000172,2752,4681236000256,2012610,4681212013762,24000366,1204019120,1212001212,4681208002800,9362516000078,
    4742412000082,60000330,4681204011896,4884000276,64820000432,5584812000036,4681204009238,79622420000016,102961244000190,4001606,
    1220001438,8004930,1224001170,84241236000180,2032116,304201204000010,4681224000606,9600,4680002075616,4680002001486,
    1340001248,4742444000088,4681208004450,44000310,2012618,9362408000130,2004876,4836000060,5584832000078,4681212000810,
    374401204000166,51481204000592,1256000102,4742412000012,2009136,11526,9422420000036,145080002000010,64884000330,4916000130,
    23401204000690,1208000078,4766456000052,9618,4681204008088,4680002024406,1127881212000010,8208,1212006960,32760002001228] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo1900 : ciSpan 1800 1900 :=
  ciRows_ok [
    72140000088,2472000372,42184820000022,14040002000652,904832000130,32760002000786,23401204004098,24001498,1220000310,72001278,
    62652000250,2003768,1212010690,4000490,4680002010426,51481204000430,4680002013366,2436000522,2001666,4681212000226,
    2100192,124820000028,4680002013648,8000708,1236000442,95110,4681292000136,4752024000172,1204006006,32000148,
    4681304000442,29332,4680002000388,4824000178,4680002033460,14947220000028,1204019582,205922408000030,4681400000136,4002730,
    4681292000276,2408001060,4680002002592,4680002015400,4681212000198,31656,79284000052,8000366,80464812000018,4681364000138,
    1220001180,4681236000042,4681236001930,11496,4681256000046,976,4680002056896,140000196,1204001696,4680002004950,
    4742408000838,2080,4681224003180,37441204000150,74880002000016,10390,4681204012162,2017850,4680002008680,4001318,
    23462420000042,9362408000210,4681220000928,1366,1208000478,14040002000268,9422408000640,15748,1204070768,12000646,
    4744904000106,14041224000016,1280001582,4681212000732,62408000150,4812001278,4681220000058,1220000456,2015876,51481204000042,
    4680002000336,9422480000072,37502436000096,8003580,62484000078,4006580,4680002011490,2436000030,914436000046,23462412000012] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo2000 : ciSpan 1900 2000 :=
  ciRows_ok [
    4681212006268,4681204000358,42121208001740,20001008,4680002000250,51542412000028,62456000240,1280000262,1344000592,7280000042,
    6186961204000006,20028,4680002009628,4001992,4681316000088,2046770,4680002017490,62580,1292000112,1316000096,
    62408000046,8000102,4681292000336,14102436000066,4681236000772,14040002006546,4681208007876,7272000088,4680002006426,12056000036,
    248102412000040,4680002002548,62408000018,40288,72072000072,44000256,24314432000022,24610,2066946,1236000150,
    4680002003328,9972,4680002001180,2460000042,1204000822,247220000022,4681356000742,1344000106,1204010606,32761220000036,
    4759244000072,9422408000060,1280000660,14107232000096,23462412000030,70201208000196,4681244003202,18720008000052,1220005188,4836000022,
    4681512000190,14041280000130,4681244001222,9361204003498,37502412000196,32760002000522,4681272000502,1600560000000006,18721208000040,2412000826,
    4680002000106,2001426,4680002010612,4872000180,1212000448,43972,4744836000078,70201224000016,1204022992,14041244000100,
    4681212001998,24000100,1232001170,4681236000042,1220001318,21870,1212001708,1204000718,64812003118,8001228,
    4681244000042,9362412000096,62412000952,32822408000016,1204004720,1244000876,4744844000100,4008362,62556000250,14432000036] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo2100 : ciSpan 2000 2100 :=
  ciRows_ok [
    98281220000568,36000708,4747280000066,1204008218,4680002002142,18844832000022,2004078,23496,4742408000148,132000240,
    2037378,3664441204000006,4680002000448,4681284000276,62436000106,4001170,4747220000052,407224820000012,1232000022,463320002000004,
    1332000282,9360004006528,4742412001618,4681212000520,62408002658,32761204000646,4681204022062,67224000016,4744920000148,36000478,
    4752036000060,1204000138,2029916,4680002005646,4680002005442,1204000682,1212005986,4744824000016,62480000432,4005022,
    1208001152,4680002010846,4681236000030,2099496,4681392000178,8005416,5584836000058,70200000000001,2035616,4680002002238,
    4742412000508,14040002006546,2034672,2484000172,1284000856,80000640,4680002024106,1326,904824000040,1204005226,
    62444000060,70200002000196,1204010956,12000796,4680002032256,173161208000018,4681232000172,1208003120,9361204004092,38332,
    37441204002128,4742444000028,4681212000976,31326,1204030168,4680002005652,4680002000738,4009418,1204001276,4001180,
    4681224002620,12490,5601656000042,14102424000066,1392000180,4824000388,1244000028,4001128,18784824000448,70200002000756,
    1236002236,70201220000042,4754444000036,9816,1424000810,2408000100,42121208000682,247244000042,9361204020898,32761212000276] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo2200 : ciSpan 2100 2200 :=
  ciRows_ok [
    9422444000102,4681204001606,46801220000270,1220000030,4681232000126,72000418,4744904000108,1204001438,4681204003708,12001230,
    4681220001122,2432000040,4680002007620,4020368,2005650,1224000226,2037308,92000150,60841212000612,1232000136,
    1208001452,104000310,1292000568,1236001230,2012268,2492000096,61744812000012,1208001398,1304002332,9360004004390,
    103022424000022,4681284000466,23401204000280,2424003922,2052806,1208001150,4742424000138,4680002002392,56161224000058,4747220000022,
    2010332,294840000000001,5587224000036,26296,4681208001032,2408002296,1212001428,70201208000606,4681212000420,18720008002212,
    4680002009318,2420000022,9422408002908,4812000100,79622408000072,62432000250,2000676,127244000058,42121208000592,4003168,
    4680002002802,9362424000018,72104000096,1332000190,4680002013750,121680004000180,1204025620,2398,4681212001180,627122408000022,
    2080910,32760002002730,4752024000070,247220000028,64812000096,1212004516,1204027238,4680002000430,4681212000852,1208000448,
    2015360,7272000066,4744820000022,2000148,93660000066,12002692,2113142,74947232000058,4681204011548,14041212000562,
    580321208000046,4005226,4681204000432,9360004000102,1212001200,4681208000462,1376000096,18720008000040,2006570,294840002000082] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo2300 : ciSpan 2200 2300 :=
  ciRows_ok [
    4681208006618,4004260,4680002007638,145081204000078,10230480002000002,12001122,1208004126,107641204000018,9422472000136,4680002006196,
    374401204000012,1284000130,60907236000058,12072,907220000036,28084812000012,4744824000088,2444000478,2052050,1220003448,
    4681256000652,20000810,1356000616,67224000016,4681208004482,6270,711422408000016,9422412000460,4747220000180,26820,
    1204018756,70200002000012,56161224000148,2408000508,1224000210,4680002004932,64812000262,2436000600,37441204002712,1220000052,
    4681236002692,20000172,2041886,4681208003180,4681204003792,2408000150,4681208002140,8220,74436000042,7546,
    23462412000508,32761232000228,1496000508,9362420000162,1664000346,36000856,62420000952,132000136,4680002001752,4681284000126,
    585062408000006,36000366,4681204004812,8000192,37441204001102,4680002005412,4680002026590,62412001656,4681208009766,4681208000042,
    2009418,14041208000270,42121208000490,4681232000280,2015382,912056000046,4680002001200,24000156,4742444000126,79560002000002,
    4742408000030,23401204000312,2067530,154441232000018,4681204006072,18720008000756,1204002472,32760002000718,74492000066,4681204000508,
    4681332000310,4680002013750,1236001162,12024000018,4681332000442,4001050,4680002018538,112324820000012,24304836000022,62432000036] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo2400 : ciSpan 2300 2400 :=
  ciRows_ok [
    2036928,23401204000078,4742472000178,9484812000010,60907220000040,80000462,4680002023916,669241204000010,4681220005742,2436000028,
    4742472000072,19918,79561204000976,107641204000010,42121208000310,5584812000030,4681212000042,252000130,4742472000240,4742408000070,
    4680002010708,4681212000150,79561204000106,4681208000570,285481212000030,20001570,23462420000408,127220000156,1204022806,32760002000940,
    102961244000030,1193401212000016,1208003832,14041212001488,131041244000028,28204812000066,4680002002140,163801204000070,1244002728,2002952,
    4680002029268,9362424000228,2003330,88921208000016,1220003778,8000250,64892000280,23462432000256,2002268,4752044000036,
    907244000136,4812000348,1208001092,4003412,2000858,79622412000036,9361204010452,2408000222,2000586,272000180,
    4681284000358,42378,4681204002220,4742432000460,9422460000082,194140,62408003088,2391480000000001,4681204000010,14041212001060,
    2047638,23401204001752,4680002014590,126361208000006,1204010452,7224000180,1208021756,205920004000004,4681376000256,4681220000100,
    4681364001008,8000852,5584836000022,358,4742424001326,2420000178,62516000070,9361204002676,42182408000102,4003462,
    42184812000042,145081212000042,4681404000820,4836000136,4681244000052,14041224000138,4681260000226,8014716,62532000130,37440004000162] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo2500 : ciSpan 2400 2500 :=
  ciRows_ok [
    149822420000028,145142408000006,23401204000078,2048478,1204013626,374402412000016,5584836000352,196560004000042,24307220000036,9362456000198,
    23401204005590,1244000078,9422472001216,42184812000022,1204022348,4006078,42184820000012,32760002000178,23401204003216,28749240002000002,
    4680002013648,33468,4681212002236,4680002000570,4742432000070,9362408000138,4681204000232,1256000456,117062424000022,1740,
    5584832000046,64812000028,1224001720,4005880,4681260000040,1204002410,79622420000330,26848,4681280000432,127244000042,
    4680002024988,18720008000990,2013882,304262412000010,4681204001032,124832000238,1416001542,1212000190,9361204000732,19762,
    2011130,1304000330,2036060,18724812000102,454022408000006,20000462,1204032602,23462408000358,4681256000036,904812000060,
    62424000310,132056000136,1212002388,4812000316,2008820,2456000460,4681340000088,9422432000030,1344000292,204000630,
    5592024000030,4004230,67376000138,40582,1496000210,1212008272,37502444000136,4680002014292,2153718,120000172,
    1204005430,60003060,4680002038320,62460000462,4680002050262,121680004000052,1208002670,23462432000052,2149496,14040002001668,
    753481204000042,594361208000066,4747256000042,4680002001626,4681280000630,1360,4681244000046,4681204002556,2006010,1212000682] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo2600 : ciSpan 2500 2600 :=
  ciRows_ok [
    5587220000162,46804820000028,4744832000378,14041232000148,4681224000946,2424000108,62472001236,62460000228,4681280000316,2296,
    2016138,28327220000018,4742432000438,12010728,4681208000400,23462456000046,28144812000112,2444000292,62652000130,46800020000042,
    1532000306,4681236000172,67256000540,14040002000070,18721208002472,70201212000408,4681316000130,9360004001320,4742412003642,36001152,
    4742520000108,1244000178,4680002000138,12032000058,56224820000012,145081204000172,4744820000316,70264812000012,65016000150,1212002436,
    2045160,8006736,4681416000196,14040002002998,4681260000348,14041220000088,28081204000006,1224000598,4681220001986,14041284000112,
    1316000108,3718,9422412002206,28207236000022,4680002009856,4680002003298,2022636,2460000808,2082786,9360004000838,
    154441232000046,14040002004176,12453480002000010,23401204000136,67224000150,4680002004362,4680002004006,14040002004272,4680002047736,126360002000006,
    135782408000072,4681220000430,4681236003850,4680002008100,1256000102,8001530,1127881220000028,37440004000004,62408011656,4681208000690,
    814321208000006,11320,4681224000112,79560002000002,4680002003880,72001278,62408000072,4680002009412,4747220000400,4681212000270,
    1376000430,70200002000004,4681204012552,65926,1212000352,4680002027396,9361204001152,2408000522,117001204000012,4004642] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo2700 : ciSpan 2600 2700 :=
  ciRows_ok [
    4681284000348,4742412000088,2700361204000016,1212001950,4680002046572,12036000096,4681224000172,14040002000016,2025968,14830,
    1476000400,4681208003930,2044656,36002970,121681204000418,14041260000036,64920000108,8001446,72092000082,4681204005716,
    4754504000060,3027960002000002,65124000180,56000102,23401204000976,4005880,1204004228,14041212000166,43024832000018,24004480,
    2063742,124812000016,4681236001480,42138,1224006898,145080002000568,4680002008388,4681208000130,2055818,352,
    4681204001998,79622432000058,64820000016,62408000228,4744992000150,4680002002388,1496000330,4010266,4680002046806,4744812000058,
    4681260000862,1212000880,2033460,4920000096,4680002006112,9422456000078,904820000196,18720008001542,62420000022,4681212000178,
    4681292000348,2688,4681236003358,24000268,65582408000640,28087220000072,904836000070,1204004336,4681212007522,14041220000138,
    4681224000018,232,9361204001608,132000276,1204001612,1204004356,4681224001578,7456,4680002034542,9361204000256,
    64832000348,14041220000652,37502432000108,4742420000066,42120002000004,4020,4680002005098,32000462,5587220000070,4681204003642,
    4681208005302,1204019602,4680002053638,9484812000030,4681304000058,24001300,1320000156,2484000190,1208011782,4742408000282] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo2800 : ciSpan 2700 2800 :=
  ciRows_ok [
    64844001606,4681208004110,1244000700,1132560004000010,23401204000490,65550,1236001732,4742492000138,4754436000088,23401204000576,
    904812000690,4007120,4681356000486,18722408000192,1220000312,1208005526,4680002013330,70200002000046,177902412000012,7224000100,
    1347840002000016,2412000078,9422456000070,1260001306,4681236000240,2412007852,1260001552,132024000018,290222412000058,7224000028,
    4681204000238,42182408000256,4680002037338,17748,4742408000640,14041208000088,1284000838,14040002005232,4680002000240,14041204002850,
    23401204002710,20001170,1272001522,65520004000004,1600560002000006,14040002001090,1204016068,2026782,2022396,2420000036,
    4681292000180,18048,2002292,294841204000040,9361204003658,1224003540,4742420000316,500761204000004,2124758,32761220000022,
    1577222408000012,9362408000006,4681404000280,4742460000240,1452000210,4000270,5584844000222,121742408000006,4742408000028,9362412000028,
    2010938,14041208000448,1204030490,12084000072,4681212011250,4008208,79561204000210,32760002004936,4680002004176,1304000088,
    4680002006216,4904000108,56161224001878,36001372,23462408000330,43126200002000002,4681220000228,2006562,1620000690,46800020000052,
    4681212000708,12032000052,4680002050838,4015580,4681232002280,2010978,28987220000040,448,1208001758,2025522] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo2900 : ciSpan 2800 2900 :=
  ciRows_ok [
    4680002072088,4742492000066,9422408000006,2009810,4681220000088,4836000070,62408000156,4680002001170,4680002016920,72000838,
    117907224000022,1232005748,42182408000022,156000150,79622424000052,9362408000858,2269801204000022,4824000886,4681280000192,4680002004590,
    2053068,70201232000028,64832000022,8000352,1204000738,9362420000292,62408000348,4681204001492,4681204018058,30132,
    4681644000682,542880004000012,4681208006310,4832000046,4681212000052,1412000408,4681208000162,2608,4680002002682,1260000486,
    1208015580,2420004870,1208013006,23462432000058,1236007522,4003910,1584000250,360000210,9422408000856,4902,
    4742484000682,14102492000082,1208001296,374402408000010,4742420000112,8001108,1204009402,4680002011830,4680002015922,14102460000042,
    18721208000156,70200002000682,4742556000108,1232000292,4681208000180,8001486,42121208001810,904856000046,4681332000750,37442412000040,
    4681208012112,2424000078,4681212000316,28084812000238,121742436000112,14041236000162,2003876,4680002012540,1204047236,56160024000058,
    23401204013102,22078,67236000238,14041204005860,4744812003168,8000256,2002578,14040002001662,64836000502,9362412000556,
    4680002118672,1204002802,4681236000660,9362420000046,4681236000262,2484000372,4681272000382,4000036,1208012978,32760002000478] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo3000 : ciSpan 2900 3000 :=
  ciRows_ok [
    9361204010320,44000046,4681224000562,1204000162,4681232000382,42121208000382,4681220000430,4680002000042,9361204002752,4836000270,
    79561204001668,4742432000046,23401204002766,2456000156,4773672000060,2034318,4680002010830,26456000130,4680002005152,9360004001068,
    4681208020406,4681232000196,2000742,2009930,23462412000420,32761212000030,1392001530,24316,23462412000820,17782,
    1220000732,14041320000382,4681392000928,144628,5707280000060,2000990,4681280000070,2408000100,4681304001128,64824000018,
    4680002072576,4681204001872,43024820000012,2436000070,4680002007450,2420000838,79236000060,28081212000456,67260000316,248041204000256,
    4681232006336,14040002002916,4681204005880,669241204000010,1204003328,32761204000306,98281220000040,42184824000052,62412000138,14102424000156,
    4681204006690,14492000088,23401204006826,2078310,4681204002466,51542408000036,1256001426,4742432000162,4681236000772,54286,
    5587272000070,2071442,18721208005520,332342408000028,18784836000036,44000508,1212029758,4001008,5584832000222,62424000078,
    4680002004126,14432000028,117001224000876,4003372,2020508,4007648,907224000058,173161236000040,23462424002052,594360002000388,
    4681224000928,4920000070,1909440002000408,4820000432,1208010650,14041204000442,4680002007546,4742432000190,23462408001162,4681212000060] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo3100 : ciSpan 3000 3100 :=
  ciRows_ok [
    4681204004228,324000232,1292000312,4681208002080,4681204024610,14040002002550,4752032000066,60000718,4680002001092,98281220000012,
    4681208004860,2018972,43024820000078,236728,4681208001978,44000166,4680002015226,4820000928,62460001486,1204000192,
    1272001776,4681204006828,79561204001776,272000156,1204003778,1807244000040,4681404000348,1256001092,64872000796,144000096,
    4680002001596,4026626,9422412000378,4681208003136,9361204005278,4681400000156,4681204002346,8010140,1244003208,163862408000016,
    4681272000646,4681224000592,4681204010890,4680002002632,4681220001558,32761244000166,4681208000348,44000612,2041080,58,
    4742408001740,4681224000312,18782408000006,14040002002790,62564000238,4916000070,4744880000292,7244000646,4681256000066,14040002000126,
    4680002052626,4681280000126,510184820000028,116000106,1560000432,4681220001258,23462412000316,79244000156,2012540,37440004000630,
    1236000876,1165321208000010,1320002296,149762420000030,4681244000570,2063838,374401204000070,879840004000006,4681212017928,4742420000138,
    1208004228,107641204000456,907256000102,4680002001380,9361204004792,32000672,2052222,7244000070,4744812002136,24004870,
    1212007348,70200002001566,1208005416,2504000070,1208000226,8000280,1204080862,2412007686,248041204000180,38333880002000002] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo3200 : ciSpan 3100 3200 :=
  ciRows_ok [
    1256000676,14040002001906,4680002000030,2412000658,62412003636,145081204000438,4744992000102,4744964000102,4681208009322,4680002002878,
    4681356000226,4000012,4681272000616,14041212000742,4742540000078,4742412000852,4680002000966,261656000042,1154444000046,8000280,
    62480000310,9362408000006,1212000072,2021226,1212011130,12009718,149822420000166,4681204000250,28142412000150,4681204001050,
    4681220000642,32761232000042,4681204003606,4680002009280,4681204000046,18720008000282,4681204001276,580320008000042,79256000682,1212000522,
    2007432,49548,2171042,9484832000018,5587280000072,121682408000010,4681204005118,1220004986,38344844000088,32822420000018,
    2017098,14040002005646,1208000012,9362432000030,46862420000016,14041220000268,4680002005658,2408004930,4681212002502,37440004000196,
    4680002076492,9282,4681224001752,62408000006,4681224000088,4742412001666,1280002422,4002136,1452001510,4742544000082,
    42121208000150,51481204000066,1204013906,9048,37502412000546,8122,43024812000010,4681208004336,4747220000282,145080002000378,
    4747220001438,14041220000190,4747220000192,37502424000028,1208017032,32824832000022,1208002790,62412000042,4681232001030,21312,
    1165321208000088,176000198,1204066490,4021012,4681320000180,14102408000612,42182408000738,9048,4681204013668,4824000078] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo3300 : ciSpan 3200 3300 :=
  ciRows_ok [
    1204000910,32007726,4681212002002,117001224000102,4681204013312,9362420000658,1272000630,20000106,4747260000130,32761244000052,
    4742424000196,4744884000066,4742424000478,48116000066,4742408000448,1280000438,64856001276,70,5707232000042,1592000240,
    1272002592,4681244000388,23462408000228,332281204000036,1280000100,2648880004000006,1146601204000040,79561204000192,4681212003630,2420000112,
    4681256001510,62432000162,1412001090,46812032000018,1232000282,10264820000030,2106956,12276,62724000198,168480008000036,
    4680002002502,144000382,2003862,62592000138,1204000226,463321208000012,4742724000282,4681220000498,4745012000196,141078,
    1220000388,9422420000036,2064432,32760002006778,1280001030,18721208000382,2087552,21378,1204004492,2004176,
    4681220000448,893881204000042,4742408001542,2408000498,1220003966,60000880,1027236000070,32761204000928,904812000876,12001930,
    1208043590,4681208000462,4680002037780,1132560004000042,4680002024412,2000432,1224002440,32005100,1208001278,22716,
    4680002136378,4681212000592,1204027280,2920321204000004,74942420000016,37442424000502,1376000190,12000522,67292000060,2408001992,
    4680002002028,4680002046398,4742412001048,1912,4680002015012,132032000030,4744820000400,14041272000418,62484000210,1344000918] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo3400 : ciSpan 3300 3400 :=
  ciRows_ok [
    4680002014826,12006718,64812000676,260000238,37502412000568,145080002000312,74460000640,4680002038458,84241236000040,12156,
    23401204000066,24002272,4680002005952,31726,1284000108,4681224001050,4680002009256,19272000040,23401204003592,36000772,
    1208002112,4824000058,140401204000030,1232000316,4681204049942,80004656,2137622,12132000082,62432001986,4680002000478,
    9361204008838,2038166,23401204007308,140400060000072,4680002000232,2446,1460000198,4744812000162,62420000822,5584844000088,
    10264880000052,4681280000108,18784964000108,9058,173161208000018,134436000030,1404000408,2006426,4681204000330,2564000088,
    67232000400,12002556,4681212000262,32761220000058,1356000268,96092000058,1204015670,14040002007876,4681208014388,1204000742,
    4680002068748,8014418,4680002003582,1232000282,2012780,72000268,4681512000162,70918,2043888,88982408000030,
    4680002019996,70201220000256,1224029200,380000366,4681204004006,14460000036,4680002018310,4681244002206,4680002013410,4681204003846,
    4680002002236,20000442,121681204000166,67232000030,9361204005076,4680002029866,2022122,4681220003580,37441204007330,79561204000786,
    4742412000568,8272,42184836000102,14041232000192,1208008038,4681212001636,4681208007876,4744836000240,1232000306,2420000082] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo3500 : ciSpan 3400 3500 :=
  ciRows_ok [
    62460000556,1050,1204048480,117001224000046,4680002000280,44004966,4681364001458,4005272,4681224000756,14040002002178,
    4759244000148,37441204000276,23401204003738,9360004002860,1260000388,12032000148,4681220000280,23462480000060,1284000996,62484000126,
    9422408000040,4680002022066,64860000060,1008,62460000256,70200002001062,2047278,62424000166,64820000606,14104812000162,
    18784944000150,62408001092,1304000060,4000268,4681204003540,23462420000352,4681244000222,14041208001192,4680002032082,4680002001948,
    4742408004338,2408000756,4681212005308,4680002003876,23401204003822,32822456000078,4680002035568,4680002005640,4761684000112,15766,
    62408002296,3589622408000010,2101692,4021390,4680002011488,12004072,4681208000676,20002388,2059746,32822408000012,
    907244000066,2054521208000010,4681220000262,70201224000138,2077616,374432000052,62424002916,56227220000012,4680002004620,117808,
    64832000070,37782,2368736,4744832000156,2075538,88984812000312,23401204000652,277024812000010,9361204003078,4681244000156,
    4681204039928,4001012,4681452000136,1204025848,62516000136,44000378,904916000130,2000660,4681272000112,2082,
    753481204000088,42121208000106,160024812000018,9362412001422,4744872000046,9362424000430,4681316001422,8000546,2135886,4680002002308] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo3600 : ciSpan 3500 3600 :=
  ciRows_ok [
    4681204000768,7280000226,79622420000078,4824000052,4742436000232,4744892000070,4744836000042,14040002002068,4681412001008,7280000082,
    4681204059068,8000006,64824000672,4884000112,9361204000498,67236000162,2322036,32822408000016,904812000306,72000336,
    1524000306,351001220000018,4681204024420,1284002616,4680002017430,5016000196,4752120000156,10008,93662408000006,1132560004000066,
    2021738,2000646,4681212024358,31068,2030706,7304000060,1208009532,32761212000102,67272000072,4681260000178,
    4752060000106,4005442,4742420000306,44000112,1220017482,4003060,4681232000262,14041212004200,4681208000070,4681204004968,
    2010242,176000378,5584860000082,9742,4681320000066,2008950,4680002116578,2480000106,4681204002710,67304000112,
    4681236000042,4681284000312,5584832000178,1208003166,4742492001086,4884000126,62444000150,2010852,4681212007540,22278,
    4747220000100,37502420000060,4752024000382,18048,4681212000616,1316000196,4759244000366,12007516,1256000198,23401204004326,
    18784812000618,229321208000030,4681208003010,4002658,1208001200,9362424000858,4680002030346,32761272000042,2134908,2412000372,
    2004942,32824820000012,1284002238,18720008000078,4742424000660,1204006636,4681212000366,12072000070,2013170,14040002000616] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo3700 : ciSpan 3600 3700 :=
  ciRows_ok [
    1027232000262,276182408000010,64844000196,4742408003168,79320000100,4836001162,1204000852,51542408000180,65582408000760,9484812000040,
    9361204017806,14040002000150,65156000190,9360004005476,98281220000306,1662,4744880000112,67566,4681460000346,248041204000190,
    4680002000358,4742460000726,1204004728,9487224000016,4681260000036,20050,4681232000280,1332000082,62424005002,65522408000040,
    1220014400,2424000058,2022572,24906,4681220000198,4681212002446,19624812000060,44000546,2011586,7158,
    2219168,32761332000108,1236010036,1232001636,4681212009006,4680002006372,4742408000312,2000976,4680002046572,247292000058,
    4681476000162,23401204000882,4681212000388,14041224000606,9422436000036,32001230,1212003298,23462412000070,1220008080,4681212003298,
    62408005646,124820000456,1224000486,93602412000022,46801220000012,4832000106,4759260000040,4681292000102,4742420000310,1320,
    4681208004992,8000010,4680002012240,19260000060,4680002044586,28081212000058,4681208000222,70200002002550,23462424000478,21644000162,
    4747224000106,176000418,1220006316,51481204001038,4680002038592,4028866,18721208000418,4004126,1244006202,20002392,
    9361204002398,2013686,4681224000352,44772,4681280000066,3432,4681476000282,37440004001180,4681284000060,1224006778] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo3800 : ciSpan 3700 3800 :=
  ciRows_ok [
    1208001708,9360004013008,62432000540,32001860,2043608,32562,1224003498,4680002010788,2015496,4940000106,
    2018210,2516000456,4680002052630,215280012000046,62412000570,4681208018516,23462420000028,304262408000010,4680002015766,9360004000036,
    4742408000880,2408000016,1224011838,1220000456,74942412000016,219961204000010,79622420000042,4744824000036,1027236000072,10902,
    4681280000198,369784820000018,4681208005398,120000448,98281220000028,56160024000018,1212003078,4681208010060,67280001020,4680002000646,
    62540000072,43024812000072,4742420003540,12000676,64812001986,4680002067186,1212005296,64836000042,1027220000372,70201256000030,
    1256002370,1208001558,62408002086,40062,9422412000196,4742432000238,4752116000192,12013966,99184820000018,18844832000018,
    1224018300,382,4681452001446,28142412000102,4681208008376,7292000148,9422520000222,14040002000726,1220040350,7236000178,
    60902412000058,1304000072,1208018460,70201212000016,4681424000226,219961204000046,60907236000066,4681256000310,4681236002692,1320000466,
    1220000690,4680002014956,62408004908,8562,4681284001018,20000016,9422408007726,4681208002790,4742436000052,4747220000166,
    43024836000088,2006528,1208005448,37440004000100,4680002036900,904812000508,2256488,103087224000022,4680002014556,4880000238] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo3900 : ciSpan 3800 3900 :=
  ciRows_ok [
    9361204004260,53718,5599256000078,1224002836,62436001620,2080,4680002055926,14041224001192,4681204012490,36000108,
    4747364000112,14102432000256,1332000102,4017782,4742544000268,7224000016,1159244000040,4681204003700,4680002074382,64884000108,
    28147292000070,32001776,62432001596,84001720,4681204006576,144000606,636481204000136,64812000358,1204040882,14944812000108,
    4747220000570,3528,1220015766,212422,4754456000052,32760002001786,4680002001608,70500,4680002044272,2424000718,
    1284000262,60009520,23401204002578,4681204000786,1904000652,84240036000096,4681344000768,4008646,42184812000198,294841220000012,
    19624824000352,32827220000078,23462432000136,4836000102,4681236001876,26730,4680002027550,12018180,1292004260,14041208000562,
    4680002027538,252032000046,904880000280,3166,4680002073458,1040000642,37502436000330,72072000162,42121208000562,14040002002686,
    907236000036,65522408000028,67356000256,14107224000022,4742472000046,1376000756,64820001438,9362412000358,4681212000700,120000570,
    2050772,51481204000352,64836001608,1256000478,4680002007906,5196,18784856000166,374400004000028,4744824000310,9360004018730,
    4681232003676,5584820000148,1212001062,4020982,248102420000018,6760,4680002002998,14041204000112,4681232003360,67236000102] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo4000 : ciSpan 3900 4000 :=
  ciRows_ok [
    1204019210,24003760,641161204000022,23401204000042,4680002007642,4742420000432,4744812004636,1424000196,1208003876,70200002000616,
    28081212001566,24000690,4742408000256,56001626,4681208000750,4680002005556,4680002000598,14107232000040,2021838,9362444000078,
    37441204002062,8026686,23462408002292,1236003298,4681244000190,8008820,4681212001996,2412000336,4681496000756,8001150,
    74520000106,1224001542,4681332000606,98808,74460000072,5506,4742408011158,12080000268,2043158,4680002002130,
    18784824000156,18724820000102,62432002160,4681204000498,102961232000022,4681204004968,4680002000460,4752024000250,62420000072,2472000226,
    2003918,74881232000040,67232000058,18720008000030,4680002002718,6285241204000006,4680002005118,84000738,4680002002842,14041212001008,
    4680002012702,32782,4681220000270,62424000228,64844000990,4681280000336,2135058,7316000096,4681220000382,29346,
    121681204001062,4680002000268,4681208001522,119068,4680002000396,500761204000126,37502516000100,32000946,4680002048090,4742412001618,
    72060000112,4027790,1204006708,2412002236,9361204008016,4680002007078,4680002033246,4681204001932,1220081526,9360004003036,
    62420001486,90658,4742456000358,93522,2102666,173222408000018,4742408007906,2600000126,42121208000876,83688] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo4100 : ciSpan 4000 4100 :=
  ciRows_ok [
    1208071932,1343161204000012,60841212001320,32760002008962,1236001698,4000438,1208006910,8001522,117001224000366,9360004008862,
    62412000042,9422460000072,64920000088,12004158,9361204006450,1180,4680002000346,480001170,4681204000586,64844000042,
    1212026986,480000820,4680002019440,43578,62576000310,4812000616,1204020532,4742408002616,1784000388,88982408000010,
    4742408009462,14102408000372,1208021060,36000040,4681204000630,32761204001998,4681204007876,32761292000052,4681204030706,32000138,
    4681244001522,4681400000226,4681208019842,2009520,1224004228,4681392000268,4681496000568,276,4147232000112,104000130,
    4742520000148,14104824000862,1220000502,2408000658,533584812000022,8932,74432000408,9360004005782,18721208005790,1204018432,
    4681212002416,12032000178,4681204032970,4138,4681320001380,12084000250,4681452000466,1220000232,804961208000172,9360004003460,
    5584856000036,2412001950,62444000292,24001470,4681280002548,14040002012618,4681208000148,192000732,4681256000036,6562,
    64856001876,14102408000042,62460000718,4680002012210,4681204006448,2624000162,1204147948,8004548,18782408000270,24003462,
    4681208004326,62516000316,1316004362,2408002010,2039198,9362412000598,1364000382,44001408,4681292000280,4680002001888] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo4200 : ciSpan 4100 4200 :=
  ciRows_ok [
    4681204000612,4017230,9361204007038,62412000330,4680002123582,191446,1236003700,67256000150,1208004048,145080002000046,
    79561204000928,62436000046,4680002008970,4680002001620,914436000130,1236002010,64820004582,124884000232,1320000070,2492000240,
    4776072000088,2456000108,4742408001062,4742408004482,154502432000100,4681212001458,4681344000148,4680002000918,64824002112,37440004001212,
    4742436000976,64860000078,1272000672,23401204000828,4681524000180,8004260,4680002019750,2420007242,19624836000046,1232000276,
    4680002007206,12024022,1332000180,12024000172,1204035542,28110,60902412000210,67332000102,2075796,14041260000070,
    67244000082,80000232,9422408000228,79622408000096,1272000138,1260003202,4742412003048,12007926,64904000130,4681260000046,
    2059068,4681208006916,4681304001746,32761236000162,4681204003066,32001068,62412005838,14102412000606,907244000738,18724824000058,
    2024970,23462408000280,1208023172,56002332,4681204012588,9360004000088,62408003078,2424000112,64856000606,2027406,
    4680002211558,32761280000060,4681204014890,32761208000150,2143248,4002,1204025408,4681204002616,4681204012390,1132560004000108,
    4744812001222,124836000430,4681316001248,14040002004090,4681280000382,14041204000256,4681204002886,24001488,9361204015738,8016986] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo4300 : ciSpan 4200 4300 :=
  ciRows_ok [
    64860000546,32761460000162,4681220000330,1664000672,4681224000352,14041224000162,4744836000196,74894432000022,62436000936,4742412000576,
    4680002145132,1208000232,2005572,9362408001012,4681416000586,14040002003346,1560002088,56287224000018,23401204000016,1204010090,
    4681404000292,4812000502,2015270,172,2078652,18142,1204009472,42184824000096,2025236,37442480000042,
    1220001200,4820000952,1236006142,70506,62424002692,1224000826,2003136,2432000486,904820000070,35406,
    4680002393136,18720008003582,4744832000066,37502412001048,248041204000004,2424000598,62420008442,56000880,4681364000400,252000820,
    4681280000066,1204003468,9422432000136,1096,4681220031336,700,4681212003526,56000382,62412004786,2000438,
    5584832000156,9360004001800,4681560000280,18720008000810,776880002000166,7236000046,4681208002632,107641204000568,1280001048,182088,
    18721208001782,4742436000072,2010600,9362424000598,4681208001810,37502412000448,491462424000052,92000282,907224000102,9362420000180,
    1284000102,14041204003718,79622412000400,1292001150,4742436001192,14041236000222,98281220000018,4844000030,1204040542,24003322,
    4759244000096,2001758,5712044000060,2412001372,72032000060,9361204001180,1232003888,168482432000036,4681364001068,62424000438] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo4400 : ciSpan 4300 4400 :=
  ciRows_ok [
    23462460000102,93724812000016,62456000180,48676,4680002060090,2480000820,112321208002242,4680002027582,42121208000618,4000570,
    4681472000148,12420,9361204000756,14041232000078,2057118,67224000330,62460000060,127260000106,23401204001612,162,
    86472000102,116000600,4680002016878,70200002001258,5584844000250,84000358,121742424000022,14040002001296,4681220000156,4681208004336,
    1652002272,42184824000042,248102432000156,14460001150,18784820000256,17496,1204007038,14107272000052,4752060000346,4680002057526,
    4681284000222,336960000000072,98342420000106,18844812000070,9422460000418,1600567220000012,64812000148,1232001860,1292000106,84000310,
    9361204035770,272000936,1256003676,23401204000366,67332000138,28081212000280,4681232001900,9362412004018,1208002410,4002236,
    4681224000028,12390,4681204014142,1472000280,4680002006970,2412002796,1320005022,2408000520,79622412000156,14040002003846,
    4680002062038,33664812000016,4776072000058,2420001380,1272002026,2432000232,1208001048,7232000760,62532000198,126361212000046,
    1032044000276,32011316,67236000690,1580000228,9422484000190,32000358,64824002082,4744944000180,121681204000228,18720008001212,
    4681220006828,35278,1204004006,4681292000372,4680002001482,1204001662,4680002043606,14041424000138,4681208005986,32760002000046] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo4500 : ciSpan 4400 4500 :=
  ciRows_ok [
    2118372,2412007590,1236018396,1208003388,4681208005860,80000540,4681212003582,17190,2002016,14102492000066,
    4744812000490,4681212002752,692640002000148,9362408004200,4773660000036,44000268,2198688,8032466,67256000256,62424001318,
    4681204000708,2696000166,23462436000078,9360004000936,2030180,2480400004000058,62600000280,4681212002446,1208027792,4681204000708,
    1204009660,2460000432,4744944000192,9362444000036,14442481204000006,2112770,2000928,132000330,1204053916,4812000562,
    23401204001570,4680002011068,64824000222,1220007680,96144000126,4884000190,9361204022170,9484812000108,4681204006946,290160004000006,
    4752060000066,4742408000198,4681208000418,8004176,4681292000250,1208006120,4681332000136,23401204001278,4680002014106,62484000306,
    19624812000040,32761256000058,2103866,4744824000030,1220008706,248041204000028,4680002003606,14040002020962,4681244000738,5584812000508,
    28081212001666,2408002052,4681232000018,9282,5584884000150,32760002000906,1512000196,18722408004930,4681208002376,514800004000036,
    121742408000072,37442456000096,23401204005278,65004000226,1204014070,4680002000786,62424000256,14456000166,2145288,74880032000130,
    1208006718,2006976,10264812000642,4680002007866,4681332001068,2392,4742420000022,12006300,37502432000028,62412001096] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo4600 : ciSpan 4500 4600 :=
  ciRows_ok [
    4681208008818,12000886,42182408000310,4744884000112,9422504000352,4680002003312,4681620000276,70201220000070,4742420000016,14102412000276,
    187201236000040,60000408,1204034686,542880004000012,1416000150,14040002011446,4681392000136,37442424000066,18782408002220,19236000240,
    2061168,9362432000346,62424001752,1208005478,4680002020388,1193400002000162,4681212003766,1236002698,64820001830,112320008000310,
    4681208006388,2070656,1027220000228,4681236000966,1284001128,70200002001302,81656000282,5584836000072,64836000408,4742408001870,
    4742412007698,145080002000156,4742436002136,384000640,62420000240,9484812000316,1236005412,4681220000420,60904812000136,4681232000330,
    2087382,72000378,4742408001542,112322408000196,4681204004602,4680002097552,4681224001608,23462424000138,64836002296,3118,
    4744812003322,580320008000070,262984812000018,1376000408,2002952,140000130,4681204016426,28087224000046,62424004002,9362424001230,
    1232003346,2000676,4681204004932,2444000292,1260000136,1204014796,1232005716,20000096,4742616000270,4681332000856,
    4680002004272,4002206,4681208009318,216000126,4680002006366,84000616,4681204000646,96092000060,9422480000568,19840,
    1204022192,4812000612,2064236,4920000178,1204010176,1204000600,2129916,51481204001212,2000018,37442436000106] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo4700 : ciSpan 4600 4700 :=
  ciRows_ok [
    4742492000058,14040002009586,4681204018450,14102408000616,4681340000136,4742412000228,2034182,1204001300,4681256000646,18720008000190,
    79622412000270,14040002004000,60902412000232,56160024000336,1232001698,18721208000348,4680002003606,1230,121742432000070,1212000768,
    84241236000448,4681260000070,4680002018898,4001470,4742408000046,18442,154441232000108,67232000166,4681236001558,2016,
    4742504001236,145081204000046,23401204006100,32001470,4680002024006,4744892000210,248102408000130,20002686,1244000348,786240004000012,
    4742420000072,14104820000016,9361204006982,4680002004650,5584836000196,224644812000018,907280000238,33288,4742420001668,2412001822,
    60902412000016,9422408000682,4752032000042,9360004004512,1356004020,4680002008146,1208006072,212866,67236000058,14041260000442,
    37441204000522,124844000036,4681204040356,46801220000108,4742420002088,9362420000828,290222412000088,4744812000316,4681236000396,32761204000358,
    4681232004338,24304812000016,904812004720,79561204000640,42182408000822,62672000352,2201072,4681500000420,1208006202,5280,
    37502544000082,2420005226,1208002538,904860000072,4681272000742,444601204000046,9361204003186,10264812000078,64992000108,1165321204000004,
    4681204036010,121742420000028,2024676,8024888,1424000150,8006970,907232000108,124812000606,4680002110646,2037368] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo4800 : ciSpan 4700 4800 :=
  ciRows_ok [
    4681404000108,9362472000096,112384812000040,2424000690,4681212021738,28750,4680002015568,32761204003318,4681752000700,44000162,
    1027244000046,44001092,56161224000148,4681244000058,5587236000276,4680002016068,2001492,12017182,4681416000316,2492000052,
    4742456000268,4680002003370,4681220000352,2074730,4680002025152,233220,79561204003322,9362420000030,5584860000178,25522,
    64824000822,62520000562,1500001326,4680002014436,4680002003768,2010938,1204055338,4002052,2187710,5584836000082,
    4681208003928,12028606,1236002128,4506,37502484000088,14040002001786,37502436000042,62408006270,1212011350,18720008003252,
    4681220003258,224000172,1224010288,294841204000102,4681500000262,145142420000280,4681356001228,32001032,4744880000096,12024000066,
    4742592000138,36000660,60841212002530,81660000070,1220008730,4812001038,4681316000070,2081016,4761680000042,32822432000040,
    4680002081942,37502412000222,4680002137200,518688,2016566,4812000316,42121208000372,4744812000180,4681208000708,62424000940,
    67260000072,20680,24304832000108,116000462,435241236000046,356000268,4681236000112,28987220000022,4681208003022,32760002001360,
    2085998,32001108,28142412000078,24001282,753481204000672,4681204006570,62444000240,51542408000442,9361204001102,46802420000022] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo4900 : ciSpan 4800 4900 :=
  ciRows_ok [
    4742412001012,14432000522,4680002000540,2048730,37441204002002,2412001380,1212005500,2420001032,4742456000058,163482,
    4680002066808,67220000238,4681204000310,4681412000240,1220000640,32760002002346,4681320003538,4744872000102,2169018,9422432000708,
    4681376000256,2420008692,24307220000022,36000756,2000448,9360004000886,4681204012652,2001180,4680002083872,4742456000330,
    4744832000066,9362408000016,62408000690,144000618,4681292000642,4681220000372,2008008,70200002000990,46864820000166,1424000180,
    23462444000108,14040002006792,5592024000430,1208002728,1224015072,9362456000456,4681332000460,2017902,1236012982,4030780,
    1204080952,1316000642,79412000126,22276,1027256000088,2412000312,1424000352,56000130,10264812000612,145081232000082,
    2062140,4006606,4680002014152,1204000466,2244812,496080004000106,1204010732,201241220000198,904836000096,24004176,
    74456000166,247220000108,4681656000270,4681292000060,1204026820,103027220000022,4681208011676,124916000108,86516000082,1400000232,
    1041656000042,8008422,4742408009532,1340000486,2004876,2504000162,4742412003700,32796,1032072000078,1038,
    2195862,191942412000010,4681220002728,14104824000270,4744884001542,204000156,2075616,14952024000030,2095790,18782408001306] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo5000 : ciSpan 4900 5000 :=
  ciRows_ok [
    1280001372,132001186,1212016480,4007252,304201204000010,4820000108,4681204002236,4742424000028,1204027298,24000820,
    64844000192,107641204000586,2095736,33178,43024812000336,1220004000,4681212001656,14040002000106,4744832000430,2620,
    4681204073642,4944000378,62408005736,1204003456,4681236003448,12024000210,4742460000072,904812000166,4680002017316,72000750,
    60907244000066,2002356,1932000682,32761224001030,74432000030,72000768,2040236,14040002002802,1280002130,14040002011676,
    1212011718,622440002000066,46864820000262,312000268,697382408000012,4742604000166,4681212000042,4681292001606,4744812000576,2436000052,
    4681204001720,247260000042,1364001446,140000172,4681332000460,1236001398,2179452,88921208000150,1364000088,642,
    18782408002338,56000138,4681204003622,28081212000438,23401204002730,12023070,37502420000738,95176,4681208004000,124856000072,
    60841212001692,80464820000028,933660000060,56001380,1316007332,65582408000028,67332000280,70262424000022,1212001752,1212000178,
    4742456000438,4860000690,1232006310,24000990,1208019012,586,1220007536,1208009550,1544000336,163862408000180,
    2005742,121682420000022,61747220000042,24007282,42121208000270,67220000102,4681204006072,14041236000162,4680002085410,9362472000240] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo5100 : ciSpan 5000 5100 :=
  ciRows_ok [
    4680002060936,46800020000150,2054666,108084000102,42121208000600,4003078,4681224007236,9361204004258,1204000718,4681244000378,
    1220010512,1212005076,903240002000096,4812001222,4681212006550,4001426,4744820000822,77698,4680002011212,904832000096,
    2054012,98640,4681232005716,4832000028,9422412000022,2408009292,62408011548,4681232000282,74484000058,20001662,
    46864820000066,20002350,57064824000022,8698,4681204001222,32760002003832,4681208001326,65522408000156,1220012196,2001450,
    248041204000066,4095596,4681232001096,4742420000796,4680002040786,4019818,64904000226,4680002007672,1256004132,112320008000010,
    4681204010992,1304000082,28984812000066,4880001048,4744812000966,4003910,4747224000640,145081204000004,62408032620,1212000306,
    18784812000382,9362408000100,4744832000100,20000012,9361204022468,7244000030,2018718,4681220001228,79561204001428,37440004000126,
    23462484000126,44908,23462408001162,51481204000918,62532000330,9422420000270,4681204000138,4681212008236,62424009108,2046198,
    4681596000886,20004732,4681220000400,32761204000852,907224000108,266052,62408000052,1204000576,4742420001450,156000280,
    62492000250,4681204007296,4680002026590,32761224000630,1236005668,2424000198,4680002002908,14040002003946,4681204009436,1260000796] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo5200 : ciSpan 5100 5200 :=
  ciRows_ok [
    4680002000312,124956000348,4681208000396,9361204004702,5584884000078,32761212000138,98342420000096,145081212000256,62472005778,224000652,
    4681204001248,37440004000088,37441204001162,8008562,4742676000178,4147224000036,37502432000126,8008608,2165886,12000640,
    4681244000810,11502,18721208001542,32760002000046,1724000438,14041204002392,2130686,904836000196,4744824001278,182584812000012,
    4747260000420,145080002005260,4744824000630,72000240,64820000600,20000592,1204024978,4680002020872,9422432000198,4681224000222,
    4680002044536,72000112,4681332000606,26848,4742424000400,32761404000108,1224000690,416582408000006,907224000232,37440004000042,
    4681272000976,561601220000018,4681204010936,9360004000030,2306238,4680002003118,2082192,14041304000630,4744836000240,9360004000276,
    4681644000408,3082,37441204000180,2116200,4680002356830,3159000002000012,4747316000592,8110,4745052000150,14104812000546,
    37502444000618,4680002022636,9361204011368,4083398,23401204000228,4015726,4742420006246,12021556,4680002003516,4147224000112,
    4681212001950,9362424000136,4680002017782,64856000100,304262408000010,2576000660,4681292000060,4680002091950,1204113278,2408003538,
    2026182,134484000052,46801220000616,4744904000108,4681260000616,1208018742,37502424000382,28204812000018,72084000102,14102424000112] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo5300 : ciSpan 5200 5300 :=
  ciRows_ok [
    72032000786,245710,8827224000018,4742460000096,1232009648,65100,4680002079450,4681204002236,46862420000226,95266,
    4742472000102,62652000348,86460000148,51481204000006,1212001432,12001732,2037488,124832000096,4681208006690,1220001180,
    64832004408,120001180,4680002037180,37441204000112,4681212005002,4680002000112,62480000060,1496000508,4742420002308,294841208000096,
    4681224000418,25732,84307236000070,2391481204000006,4680002001578,2024082,62408009318,14176,62532000466,7236000046,
    4681208010596,24004326,42184820000828,67256000196,67260000280,121682420000082,4681236000042,134444000046,10267220000372,44000060,
    28147220000348,1220014176,1208029572,2424005502,4742408001216,2432000642,4680002022050,4920000126,1032036000058,62424001152,
    4681304000162,200002220,79622424000040,20128,5584812000508,14564000232,62408001192,1212006142,4681204024328,127244000030,
    4681224003022,4680002016248,4742492000238,43402,79622480000106,70200002000372,23462456000130,176000100,1232001306,4680002008242,
    1212065518,4747220000036,4681220001878,4680002004512,1208000820,8039312,4681208002818,4011518,2004456,84000228,
    4680002005518,4681208006342,4681364000262,2412000108,1208002850,79561204000148,4680002007018,4884000760,9361204002662,4680002015646] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo5400 : ciSpan 5300 5400 :=
  ciRows_ok [
    2128200,144000732,1700000652,28080012000192,907232000088,4747220000660,23401204001752,14041204001782,2027996,4681224003190,
    9422408006142,1344001212,4680002017320,4004272,1280005590,163801204000012,1208035280,369721208000060,4681460000490,1224002338,
    4681232002436,60000708,1236005272,4681272000520,4681208015736,4011070,72060000418,18724824000072,23462424001810,68170,
    4742456002440,2133492,4742616000486,8006576,4742432005782,4742492000066,2079396,56003370,4742444001758,79236000166,
    4681472000190,4681204018946,2009322,7220000106,1212009966,29926,1204014448,64844000306,79284000106,4010722,
    23401204020746,8003448,28142412001498,79622484000070,2005146,62408001558,1416000420,138976,64844004336,32761224000562,
    1256001656,18724824000018,2014010,1256000058,4680002016902,24000268,117001224000100,79230,580321208000036,4680002000822,
    23462424000058,1832000826,62412013536,4681212004518,4747304000066,32761208000358,62544002310,2604000358,2162790,1212023752,
    1316004270,4681208003000,74881232000262,9360004004480,2022228,80002350,67376000568,37441204000408,10264832000100,392000240,
    4742408003876,14041220000042,1204091150,4681260000150,6074444000036,4681232000498,64844000102,452001222,4680002012790,14041236000190] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo5500 : ciSpan 5400 5500 :=
  ciRows_ok [
    4681236002886,4880000742,64892000460,14040002029398,1256000088,2444000312,1041692000130,62420000928,1232003136,4742412000100,
    64820006228,1244003570,4742420003040,56001116,62420000070,21432,2045288,48990,4681652000772,2300690,
    4681220002392,84002886,4744824003120,28080012001150,4747316000562,1582,1204045640,1272002332,4744812001170,8001300,
    2435262,18720008003622,4742432002272,19244000036,4681316000198,182521208000330,4681224002706,14504000072,1208000310,64920000072,
    4680002055828,2444000190,10264976000226,4680002155626,102961244000136,4018118,2125538,18722408000046,5601656000166,2424000456,
    1560000442,4681224001086,62444000852,32760002004408,4680002027750,4681224000112,1204005502,12011256,468001212000100,4681208008698,
    4680002001296,4832000448,4681212022716,4000852,1284001950,32761208000378,4744872000070,14041208014410,4747260000270,4742424000576,
    42121208000196,2015648,4681208007228,23462420000058,1256001306,1208005580,1204014418,8000540,4681424000226,1212001422,
    67236002776,4681220000088,9361204001606,70200002000270,9361204019236,2472000222,1208005470,1220000312,1204008178,32002350,
    4680002002052,2032082,1400003676,9360004007716,1256004522,8003330,4681304001438,19726,4680002011896,4742436000642] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo5600 : ciSpan 5500 5600 :=
  ciRows_ok [
    62408005562,15900,1284004336,132000478,62532000292,9362532000268,4681644000568,1220001102,4744904000060,192003256,
    4681272001950,4856000042,4681820000522,9360004016882,4681232008218,4680002025462,4681220002856,14041236000280,1224001878,4680002005740,
    4680002000858,9362420001200,9361204003462,51481204001438,79561204003462,36001662,1258982408000006,37442408000240,229321208001186,4742408000738,
    1204013396,9422424000078,904812000148,9360004000772,4681320000652,212000352,1232006256,14104812000018,347224812000016,4681392000196,
    1260000910,74882432000022,2243390,14041208000058,5592032000190,9484824000022,23462408000448,56161224001102,4681244008328,4747244000096,
    64824000030,4681212000082,93662412000036,14041208002886,79236000232,1204045496,62420003412,46924820000030,23462408000280,4681280000940,
    4681272000886,374400004001152,62444000642,1244004048,2002752,7236001068,4680002052726,4681208000126,4681208000508,14040002003390,
    4680002012658,81692000078,67376000886,18720008000732,65220000396,127236000066,112384820000018,21812000226,1460000448,2046350,
    9422544000508,4680002007756,1212010888,8002422,4681392000646,52384812000036,4742412000456,145080002001180,1212023662,90372,
    1208076678,14040002007822,4681472000616,14041220000448,4744812001822,14102408001398,4747344000100,5584820000102,4681224002136,4003040] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo5700 : ciSpan 5600 5700 :=
  ciRows_ok [
    4680002013996,8002410,9361204000366,678601204000072,248102408000018,9360004003672,28081212001030,2408001498,62564001372,42121208000250,
    4680002006216,4680002022228,64880000660,93602412000072,4680002001258,4006570,4681284000336,12024000396,79561204005652,4742408000738,
    1236001998,44003546,62480000540,2036900,4742460000618,4680002012612,4742576000346,32760002000270,4747284000336,9362412000306,
    2076102,20001060,4681208002520,9360004001986,1027232000028,2017970,62432001878,4000718,416582408000058,17026,
    2089272,126130,62408005260,10272036000100,9361204001276,4681260000198,4681244004582,26626,4680002095092,23462532000178,
    4681204002970,14102412000880,1460000546,2424000682,62424000388,4680002003228,4744844000886,4744820000066,4742576000372,14041204000828,
    62712000250,7412000136,2031182,28082408000006,4681204030706,21644000078,4680002089808,23462420000030,18721208010512,12002682,
    4747224000066,107641204000336,18721208000280,360361204000012,18784920000066,1208018438,4744836000280,252084000088,18721208002338,6870,
    904860000112,32760002005812,4681204032140,4742576000130,64824000400,14102472000190,62412001062,14041280000058,4680002023292,4681232001128,
    4680002020476,126427232000018,4680002066430,2408003630,1204005688,37502420000088,2064968,23166,18784844000040,32760002001578] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo5800 : ciSpan 5700 5800 :=
  ciRows_ok [
    79561204002896,14041208000232,904820001986,2018538,4681340000306,9362408000642,4681392000642,18721208000810,72032000190,620000478,
    42182408000760,20002062,1220000102,9362456000598,1220013240,229382408000006,2336000676,24001932,62516000210,1204008706,
    1204011830,18724820000016,4680002063598,42121208000630,56227224000046,4680002001666,112321208000006,2045832,74616000192,4681292000070,
    1356002896,64812003796,4680002007078,4681304000826,23401204002098,124824000030,62432000738,32760002006970,1412000396,2008818,
    4681220011466,7348,904856000136,25912,4681224001722,132044000072,1284007620,42121208000022,1204040758,224640012000046,
    79622432000042,62408000166,4754436001102,276000460,4742424000306,2021378,23401204000312,14102484000060,1783081208000190,56000438,
    4681212036738,4681332000112,1034456000070,14102424000408,2275940,4007330,4681320000336,216000148,4680002013932,58362,
    248041204000006,1224002550,64872000276,27436,37502436000022,18724836000198,37502424000478,18724832000058,23462420000456,1292000226,
    4681236000546,124836000156,4680002035362,4680002002706,1204049738,9360004004522,4681208001900,42121208000282,1304001192,4001530,
    2081118,9360004007158,4747220000058,519544812000012,4681204015288,4680002012852,1204030318,32761236000250,4680002117040,9198] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo5900 : ciSpan 5800 5900 :=
  ciRows_ok [
    4681204034630,4009900,1316001752,163801204000148,753542408000040,140402412000030,4680002101116,13108,4680002002616,14770,
    1244003580,4680002004446,23401204002908,2484000540,2067270,11632,4680002000586,14041412000150,1232017206,1272000232,
    1204005170,72000172,2196050,9360004002382,4681220002016,74880032000262,67472000240,1208011908,9422612000162,37442444000112,
    4747236000112,9360004005188,2154156,37564820000226,1260006352,1236003208,1032024000126,46800020000156,23401204005022,1469522408000006,
    4681204011092,51542420000336,4742796000238,1208002802,62460004492,164001530,4747244000156,12120000148,4681204003718,23458,
    4681376000256,4742424000148,1212001038,4681280000046,5594432000082,1208007540,4742564000772,56162424000232,4680002024922,93662412000016,
    23462424000030,14456000096,4681500000312,12001276,4680002040168,294841208000078,1208052918,14040002003228,4681208014716,9362432000388,
    1256000066,44001570,4681320001018,14040002008088,1204003120,4742408001282,2139968,9360004001008,904880000192,4005736,
    4744860000520,2420000586,1556000852,4681244001318,4742472001360,70200002000138,23462408000378,2504000100,374462408000070,2456001236,
    1208011002,14040002003612,62600000546,4742408000100,4681208012240,5000000222,907260000138,84000352,4681424000136,37441204000228] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo6000 : ciSpan 5900 6000 :=
  ciRows_ok [
    4680002011086,4008950,1204163116,37442408000018,23401204020928,14041284000348,4680002053266,1224003778,4681224001720,229321208000058,
    23401204021340,2662,64812005022,2412007186,4742412001776,64812000598,64844000418,8848,1556000352,272000562,
    67272000198,4681208003250,4681208016480,1220007150,67304000270,2412001452,4680002234028,4023676,4680002052956,65842,
    215281292000126,219961204001950,1208023116,32761208000366,9422412002272,14041204001096,62412004648,145080002000012,1916000928,107641204000040,
    2018520,32006732,2030186,4010180,4681204026176,7220000270,1208074286,14102412001008,4747224000166,4680002001950,
    2456810,36000138,4681356000336,2456001096,1212004800,2043498,9361204012400,56001548,4747256000568,205922408000022,
    1204000046,44000280,2322770,145080002000066,62424010558,32001620,4681416000192,4812000052,9422424000772,23401204001618,
    1204109200,163801204001458,4681364000312,9362412001038,1224004566,14041204000886,62732000508,19284000180,1212012540,2084220,
    603784820000012,14436000178,4742408003040,200000372,154441232000096,2516000162,4681208040038,2041256,4681232010210,7244000036,
    4681220000012,12828,1244003250,4681320000070,229321208000196,4681204020680,23462412000028,8002272,4680002087070,24001318] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo6100 : ciSpan 6000 6100 :=
  ciRows_ok [
    2270592,134504000148,79561204001722,46801220000226,62424000562,41520,4681272000372,132000130,1620000726,12132000178,
    4742504000070,14041224000088,56161224000928,44004638,4681212004936,72002670,79622408000976,4681208002028,9361204003342,4681316000996,
    62408003462,132060000066,1272001122,3298,72116000136,131040004000028,1220015148,257401212000270,1204039442,4680002000228,
    4681224000078,372060000042,62412000040,9362432000018,1272002886,4681224007582,4745096000162,4744820001408,81744000096,2424000046,
    4742420000822,4812003516,2055690,4680002055816,102961244000448,116002578,115316000270,5592024000016,9422480000100,112322408000072,
    64976000166,4680002022620,4742472000462,7256000078,62480000828,38230,4681208006052,12007332,4681400001626,210601244000060,
    4681212012600,72000292,4680002027610,1280000768,4681212041176,7220000822,904820001758,62412006210,4759292000096,2408011526,
    4681272000088,4004210,1212037462,74880004000016,2123006,62412007158,28081212003516,4747236000262,4681376000136,4000490,
    1304000352,22290,421267224000042,1212009900,4680002032340,20006546,4680002031906,1256000306,121742432000036,32842,
    2304330,1208004138,1224001200,81816,9422412000136,18720008000352,1212022078,4681320000382,4680002015450,4681256000172] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo6200 : ciSpan 6100 6200 :=
  ciRows_ok [
    1260010722,12008598,1224027430,9361204000312,9361204011592,32822408000052,4681224032362,4681208003322,4742484000292,224000408,
    4681424000150,32761204001060,24307220000046,14480000082,4681496000238,1204002836,5712024000088,14041204000280,4680002094540,37440004001300,
    4744820001398,20001320,1496000162,23462408000400,18784820000070,45292,1208067866,12072000066,2043968,2444002286,
    4681212013678,14041244000078,1376000576,12125880002000002,4681208004800,8018838,9422408005260,594361204000004,23462412000796,14041208008110,
    4742420000058,14119236000096,1452001008,12056000060,2034840,4023560,18784820000276,4742660000150,2006396,124812000268,
    62504001288,65644820000030,1356000162,76422,4680002034582,1272000126,4680002172170,4744832000256,1208048022,2456000222,
    5584820000082,36006520,4681292000562,2073350,4681284002062,4742408003300,4681224005308,2004260,907232000256,23401204001102,
    2028018,51542412000088,5592044000190,112320008000012,4744836002002,1204001596,1032120000082,9362408000438,4776144000100,1280000858,
    37502432000018,2412000148,67236000306,5000000138,2265332,261656000040,64824001998,14041208000112,4681208002752,2504001018,
    4681272009376,21656000178,62412006172,37442432000096,1244010140,70262412000282,4681212003676,4824000108,5584820000546,129442] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo6300 : ciSpan 6200 6300 :=
  ciRows_ok [
    9422432000112,14616000126,4680002067900,2059368,4680002056466,4742408000250,4742532000190,200000346,4680002013462,23401204000036,
    62408016252,4742420000708,5594456000070,32761220000022,4681304000462,8004252,62556000540,8004518,4680002134856,4681256000052,
    4744812001782,4744856000172,4761804000126,102960044000136,4681244007726,4681204005232,178744824000042,4681212001636,210601244000126,37440004000066,
    1208005386,4681344000108,98344812000010,24307232000030,1204040288,72044000072,1364001450,12010110,4681208006276,4824000310,
    56161224000196,51481204002266,1584000946,60907244000028,2059076,4742460000052,4680002025146,2408001596,23401204002682,4742456000166,
    9422420001408,2013216,5594432000040,2432000138,1244002860,14041260000070,4680002002938,134432000028,2063838,4742420000112,
    64820000910,48607220000028,4681232001776,12000166,9422564000250,14041204000256,4752072000066,1204005700,62604000312,145081208000058,
    4742460001530,200001662,2064852,44001408,4681212006142,140401260000042,9422436000346,84976,1204001432,2576000156,
    4681220014028,28080012000546,1220004560,23401204008208,4759284000046,4680002026862,914444000190,360000316,72024000162,4880000946,
    4681208007668,4742592000148,43024836000138,14040002006778,2061978,14041208000148,1344000292,4681220004462,4681204000570,1256000352] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo6400 : ciSpan 6300 6400 :=
  ciRows_ok [
    4681208004282,32761220000180,4742420001200,127220000388,4681204012400,2444002086,42184832000058,14041212000726,62432002010,192132,
    3205864812000018,4680002001830,173222436000072,37442408000280,4681212001426,9361204000498,5584824000082,252036000100,79260000096,5587220000180,
    4681284000508,72001422,74942432000072,14944812000148,1204056086,8007308,4681236002080,4001372,18784872000336,4681260000166,
    248041204000138,67220001258,4681232000348,21792000102,1204028660,62424000016,4744856001020,4742444000448,4680002035050,14040002026416,
    4680002021088,2420000660,9361204003018,4681208002286,28081212000856,5712024000102,1224004902,1284002550,4681284001320,38668,
    2046770,4681208000316,79561204000876,296000430,4742420000462,4742520000240,1208009180,4681204004672,4742412002250,112322408000196,
    1152056000052,5302,4742480001030,2017142412000010,62700002656,9362424000732,4759260000316,37440004001296,56227224000058,32761256000172,
    9422472000106,904860000060,64820000022,212000906,4680002112206,120001020,4680002111790,1127881220000012,1256001470,14041212001212,
    37502420000016,9362516000222,4747232001128,5584812000022,23462516000070,18722408002016,4744872000760,62420000568,79404000166,1900,
    121681204001170,44006300,4744820000970,111666,19624812000046,23462444000070,4681496000172,19356000102,1208026686,4680002029586] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo6500 : ciSpan 6400 6500 :=
  ciRows_ok [
    5592024000150,9360004015738,1260000400,32822408000070,1224006960,14196,62444000306,9360004002740,62412008628,12015796,
    4681280000166,70201376000096,1236005022,4681476000366,4680002020706,1750320004000004,2007992,65644820000016,4681212011800,4680002011170,
    67332000316,56174432000060,10267332000102,308880060000066,23401204012490,12000760,4680002056268,2517841212000010,1284001998,12021726,
    72056000708,180,9422600000148,51542408000046,4747292000408,1204078276,5587224000178,556982408000052,4681244000250,67232000082,
    42121208001050,4681224001566,62408000592,4680002047440,4681224002160,74894432000028,4744856000456,1220000966,62564000508,4004648,
    6074436000040,1208007210,1256002436,37442492000072,4681580001092,62408000330,4681220011470,141656000078,1280001290,4681272000108,
    1204141670,20002422,4680002022110,627122408000010,4680002010498,296000478,4681232009966,102961244000066,4681212001752,132000262,
    72044000282,9362460000126,4681244013146,14041204000936,67292000198,79622420000100,1496000420,4681208004270,1220000136,379081204000040,
    4681236000822,84242432000018,72132000250,37441204001972,4681204025410,4681212006916,62408022452,14041236000066,42182408000072,4038316,
    1208058150,500761204000226,904820002128,104003228,4681256000042,124844000060,62544001606,14041284000250,121681204000346,14041220000640] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo6600 : ciSpan 6500 6600 :=
  ciRows_ok [
    1208002080,145081208000466,904820000546,8008190,4680002106680,4075376,9422412004672,14040002006316,4681340001236,4004230,
    4681204000240,54250,4681204030816,72138,4681204000642,4744832000546,2275668,192000316,4681236004348,594360002000012,
    4681212004288,4009612,1320000502,4742408003022,4747232000136,69000,9361204006046,32761224000312,37441204000250,84000760,
    4742408001050,88921208000268,10274432000036,4742424000408,86460000150,145081208000630,2182296,9360004003202,2053046,14040002001720,
    4747292000316,112320008000348,4744884000106,8019288,2056736,2604000178,4742420002052,795662436000022,2235368,18516,
    24304832000060,32761204000966,580321208000040,4681292000378,1236002896,1316000126,4680002000508,4681236003180,19752024000228,4001482,
    4680002008466,148278,2038766,2034366,1204018438,8001116,4681212002250,228,60841212000478,4681292000276,
    904844000486,112384824000022,4680002008290,72312,62420001662,222,2139492,4681524000352,1212007432,56161224000028,
    64812005170,14104880000112,4681364002740,2000630,64892000078,4681208000562,65012001116,5584856000100,1039392000100,127236000198,
    42184812000036,4008100,2117672,12001296,28147224000358,62436004128,64976001032,14040002024622,62676000166,10846] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo6700 : ciSpan 6600 6700 :=
  ciRows_ok [
    1204004482,4681204004078,18782408000108,37502412001788,4742520000438,60841212000130,4680002014868,19624820000012,2022348,80006718,
    904944000348,1043641208000006,23401204000658,37442408000022,4681280000052,11586,4681204003988,912600002000006,229384820000036,14107220000196,
    1224009460,14041212001912,64872000058,24004860,67260000640,14041340000196,80467244000100,4742420006120,79561204003690,8003388,
    4742420000102,4020902,60904812000316,2604000742,4681204011002,64844000088,4681208047296,4860000270,248102412000058,2017230,
    2038448,4681320000498,2210670,163862408000042,187201280000096,145081204000042,4680002053170,58578,2932608,24005350,
    1212000012,294841204000046,67356000420,6884280002000022,1332004240,46924820000012,4742412006316,44002128,9422480000682,154440002000016,
    1344000172,18844892000148,4681232008862,8006652,62540000808,4956000192,4742408011382,907232000022,1204000502,21672000078,
    2204001732,163862412000016,1220094686,12052768,4681272000162,65012000250,62652000396,14040002019576,229382408000420,4001758,
    4680002102912,9362444000396,4681204021820,2048280,23401204005850,44656,9422408000042,159124812000042,4742532000102,65522408000190,
    64812001788,62408004228,23462420000030,23462412000180,4680002003526,29242,4680002008286,104638,1208005050,1232000858] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo6800 : ciSpan 6700 6800 :=
  ciRows_ok [
    1424000400,70200002002062,4680002094098,512000600,4681424000270,8013618,4776072000052,1232000210,4681212007950,4681292000348,
    18784812000256,1032024000100,23462444000348,4007948,2075430,14040002000570,5584856000276,4824001708,23462444000130,12024000156,
    2275668,2540000250,23401204000018,18721208001720,1236000630,46802420000210,2007102,96826,4681220006856,4681204030160,
    2654942,1212026386,4680002027090,2408004002,23462420000420,84000858,86456000366,4025968,2048646,1236000336,
    4680002000378,4742420000106,37502676000486,1212000612,4681284000822,4930,18721208005098,14041356000172,1244000058,32761212000012,
    4742412000576,4824002136,4681260000478,260000676,67404000270,67220000058,2240088,13468,5832044000106,2007150,
    1260006162,36001236,4744992000130,1208039520,1260000966,296002836,1652000460,904812000192,37441204004522,200000210,
    23401204000126,32760002007488,24304844000042,4681204001038,4681224001662,2002502,98281220000400,4042432,4681232003768,42121208003732,
    4680002172008,2420005860,4680002009132,4860000400,24307220000070,24000486,65096000250,1204019608,4681204009546,5568,
    1284026880,2016518,2041980,4022272,4742424001228,67224000232,4680002073858,48120,79561204005742,7186] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo6900 : ciSpan 6800 6900 :=
  ciRows_ok [
    1260006130,145081256000100,4681208034212,4681224000196,2080308,5594432000022,4681208009208,9484812000112,62484000708,14040002012966,
    1272002902,121742424000060,42121208001542,8004876,60902412000576,39022,4742424000070,360000190,1320001906,4742412000478,
    4681204000598,19608,4680002039702,23401204000828,62408000238,9362412004936,62592000276,2033772,1165321208000030,4057726,
    23401204033766,1204000232,43024812000336,254436000276,4680002063690,4680002014542,4681256000862,4824000016,62544000280,18724812000010,
    4681244003988,2460000226,1236000036,23401204002346,4680002114298,32760002000612,2011086,53086,4681292001170,4003676,
    4680002063862,14041220002086,4681364000250,4680002016690,4742420000562,1236003298,62604001096,93150,1956001108,64812003322,
    4744820000990,37564812000012,4742420002656,4011830,67224001486,4824000882,4680002005820,4680002022062,121681204000400,372024000096,
    4742424002416,1208012148,454022412000018,9362408000478,5584860000498,4681260000276,907236000646,4680002066862,1872000522,2412000306,
    4680002006316,4680002001510,62472000600,24304832000052,4681224000856,39156,4681208025356,187200020000040,4681424000430,322270,
    4681208003388,84241236000112,4681204029610,8005152,4681224004800,12004240,4681232000180,72006450,1580000388,4681580000226] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo7000 : ciSpan 6900 7000 :=
  ciRows_ok [
    1220043578,8055200,4680002069778,14040002003850,4681416001408,23002,62756000226,1400000562,4680002026986,37442444000072,
    1161656000106,4680002000018,1500000562,33667220000066,18721208007698,14041204002632,37441204028558,2420001068,4681204010908,9360004003528,
    1224004152,4216132,4681224005476,1244002968,4681236010092,14041212001422,4681208007758,4003822,4681620000646,4680002001282,
    9422444000268,14041220000640,4742412000738,584000952,865862432000030,20004662,4680002017316,2456002692,62412000586,4681204000060,
    2168480,102960032000022,62432002620,1193400002000126,2063112,10650,2176982,1208058270,1638001204000012,4006358,
    4680002104848,8022510,1416004788,14107236000036,4680002031980,4680002035506,4681244001216,4681280004288,18721208000486,9492024000016,
    23401204000016,121680004002878,2516322,9422408001600,4681232002766,4680002018586,248102408000660,56001428,1280011716,81222,
    4761732000178,2000646,435241212000046,18722408009186,4742424001782,14436000060,907244000418,32761256000240,1032024000568,4681204004800,
    210601244000276,2424001486,4742424000520,187200032000040,1224002860,4742408000148,4681316003582,70262424000042,9361204007128,88921208000052,
    9422412001296,62408001566,4773680000046,9360004008446,42121208008860,14040002007590,57187224000018,42182408000070,1212023916,132036000058] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo7100 : ciSpan 7000 7100 :=
  ciRows_ok [
    62408005442,575640002000030,4747320000162,2111120,62412000996,32761320000066,4681652000546,44001788,1376001452,9362412000640,
    72092000102,62472001062,2173496,87832,4681204005416,24001876,1212062986,36024708,2013830,14041220000366,
    4747220000136,4742516000136,4681208002086,627182408000022,4680002087316,12032000100,9361204008262,70200002000990,72060000180,45552,
    4681344000568,4820000238,4680002044388,8028602,2044158,4681224004812,4681208000306,164000138,79622408000028,9361204000498,
    4681236002766,14102412000270,57072024000102,2004440,9361204004876,2504000502,4747280000396,4006366,4681204001068,4836000280,
    2195478,4742420000106,2084000606,9360004006396,1220037588,2408003328,753481204000396,134472000096,1232003250,4681204015060,
    2161772,4742436000052,62436000162,476000486,1244000466,5587224000060,4681204011932,2039540,4681208001432,4681472000270,
    43024820000072,4681204001096,2436620,72002286,4680002040938,4681204093810,4681208001948,4076302,1500000276,50022,
    4681212000438,4681260000448,23401204002616,2152716,23462484000078,1200,42121208002616,70262420000060,4754592000156,70200002001558,
    4742408002178,1256000046,1208033288,2456000838,4680002080448,18721208000352,1364001510,540000400,1284001552,1260001626] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo7200 : ciSpan 7100 7200 :=
  ciRows_ok [
    4681212019750,4032302,38344824000172,9362408002082,435241224000046,32000198,4681208008166,14040002001108,85144836000030,312000508,
    28147220000108,4742456000276,4681224004786,8006298,4742436000232,74432001498,4680002003180,15160,4681220002670,4680002000612,
    5584812001668,8044262,4681212005658,4680002097582,9361204010320,132660,4744812000036,4940000108,4681208015772,4018132,
    4744836000270,13512024000018,9422520000508,4904000108,1212004336,119992,4680002038790,4680002006792,4681204002080,1204000346,
    62424003510,4681204003342,904856000052,92003700,9422412004210,5902,4681212005856,4681260000190,67280000102,72001380,
    4680002094462,35392,4747220000226,4681232001320,4680002010788,9422432001510,79561204008116,4681220001900,4681364001318,7232000096,
    4680002054498,32761204000130,1220004816,1204018048,4742432000546,116007206,5841660000036,70200002000640,4744904000238,4005700,
    4680002207186,1400000502,4747220000096,144003060,904812000130,4824000088,1224010780,14104904000078,4681220008512,1204109806,
    4742516001060,4003546,4742520000306,18724920000082,42182408000028,420001092,4681212019750,14041220002098,24304884000046,296000276,
    1260003388,37564820000012,914456000066,3066,1292003048,37502540000078,4681272007120,1932024000018,4681400001746,20005842] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo7300 : ciSpan 7200 7300 :=
  ciRows_ok [
    4681204032970,4680002000466,4680002004702,14041344000226,74432000952,200000456,4681512000330,229321208000192,1344006216,145080002000600,
    1224003462,62408005526,79561204003846,7340000180,4680002102250,9360004001558,2042348,145081208000102,1526456000040,1424000232,
    4680002013696,4001722,248102424000042,14040002004132,1236002002,4000876,98281220000046,907220000690,4680002114670,9360004003256,
    5592024000540,5272,42121208001090,176000982,1556000316,4742504000280,4680002082890,107641204000018,4681204057388,4681232000136,
    4680002071866,9487224000028,4680002021138,14040002060132,65582408000108,1268281232000028,4680002356260,191942412000040,1584001888,4681332000226,
    79316000276,4681208001228,904880000190,7252,4681204163018,4681204017838,4680002006948,56001018,4681700001062,72032000268,
    2305440,28084812000180,4681204027672,2408000126,4681204003916,14104832000042,2005866,32761236000190,4681224004240,4680002022638,
    4681204008428,70201212000010,4681256004348,2444002850,4681232004650,1208002502,2075288,4747304000070,9422712000166,37442456000100,
    4681244001008,4681220005098,2031566,1244000042,4681272001122,32761204001096,1256003466,9362484000126,62424003330,1878,
    67220001398,4681208010770,4680002046270,56164824000136,1224000078,32005398,1260024682,37442420000270,1208000786,9361204012036] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo7400 : ciSpan 7300 7400 :=
  ciRows_ok [
    907224000172,4680002016338,62592001740,36008086,37502472000042,60000996,1208001018,4681220000030,10267220000108,4681204006822,
    1236005296,192000378,4681204081970,2424000976,1416000238,2094770,4680002124576,257988,2478110,36000022,
    4680002000222,14102412000036,1232001282,4747220000232,4681212000862,2408004018,904820000442,4011446,4681220001162,278478,
    1580000568,2035436,4681204005470,14041204002710,4681232003888,32000028,4744920000066,134432000096,62436004582,9422460000408,
    4681292000640,374400004000006,4752032000568,84000708,62444004720,464000330,4681204009412,9422408003636,4680002047302,21680000130,
    4680002003162,9362408000540,4681412000196,12007476,4747220001800,2039418,4744872000520,14040002082188,4680002073672,462,
    62436013576,32760002000928,4681208074452,62444000078,4680002019750,2504000742,4680002011086,84058,4680002008892,29026,
    2041610,1304000228,64844000690,8000196,62540000858,70372,42184812000190,14040002006958,1400000250,14104820000210,
    2133708,12031222,4744860000192,92002266,4680002065422,14041208000046,121742412000028,1256000598,1224006088,4001878,
    4742412000682,112322408000012,4744812000040,4681220004272,62408018168,62444000150,4681208031248,476000838,4680002222042,4856000448] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo7500 : ciSpan 7400 7500 :=
  ciRows_ok [
    10264844000430,4742412001050,4681232004482,14041356000940,4681212006426,24015076,2109378,37442600000150,5584856000126,20004156,
    1320000358,4681260002548,62412001152,23401204001162,2265398,62408000352,62408000066,2412000190,37502436000466,37441204000432,
    5587224001290,21656000438,4680002018012,9361204007992,60841212000232,8036562,1256005170,1204033070,1152056000268,37440004003258,
    1232004678,4916001068,4681356000640,44000600,72032000280,62408002266,914432000018,2604000408,56234432000022,42898,
    62676000388,2444000138,9422432000070,2035290,9361204006100,12024622,4681272004506,46807220000022,1496003120,14040002002800,
    4681224002698,62408000006,1212039838,4744812001320,4681220000732,1208016656,62456001426,14040002011688,248102436000166,276182408000036,
    1700000502,7404000240,912036000700,14041260000082,4681244003010,15970,4681212007680,32761224000606,904916000460,70201224000112,
    1232038838,9361204000852,4754432000022,4681204009718,121742424000346,14041244000162,230224812000012,150196,62516000490,70200002001186,
    4681208008580,594360002000270,1284000556,294841204001912,2000156,400260,1204085932,14041220000346,1320002140,4892000676,
    4681204002788,2055102,62436001552,18722408000066,4742412001230,8272,23462436000568,23401204002766,1232007282,74484000066] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo7600 : ciSpan 7500 7600 :=
  ciRows_ok [
    23401204007642,18722408000042,62408003876,9484832000058,18721208001128,127232000030,2508918,14041220010498,4744820000262,252024000162,
    907224000162,4000966,904916000112,132024000030,1332000232,1256000768,1224002028,259260000046,2101050,51542420000060,
    4681260001612,12032000156,1204013248,62424000738,1208028596,9492056000046,4680002090630,32003592,4681208002202,4681280000172,
    9361204007410,67224001212,60841212000738,7356000108,4681204048856,296000196,9422420000270,127280000066,4680002105970,1204024820,
    18721208012852,7256000150,60904812000358,124812000226,1220006606,132056000162,4742576000862,182521208000192,62504000162,4681212001876,
    229320002000004,2014086,4681204004786,4742408000126,9422424001978,1204003216,1280002052,32019840,5584812000036,4742484000096,
    79561204008068,4752104000088,1212022012,2005098,2115860,18722408003850,24304820000192,140000606,4681204075820,146472000058,
    64892000108,4744856000586,2251032,8022572,2022642,4010860,4742408033646,200000166,23401204023742,1452001566,
    1376000400,12000222,4742408000238,4008170,4766532000178,97570,1332001128,14041204015268,9361204008968,14460000046,
    4681208009172,14041260000096,4681932000498,70201204001428,4742760000256,1212009402,4681204003372,247236000072,1332002712,18722408000052] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo7700 : ciSpan 7600 7700 :=
  ciRows_ok [
    1304004972,12003532,23401204021400,70200002001068,38344820000100,92000250,1820000508,4744832000052,4680002095946,259906,
    2774342,4680002020046,18784824000312,2436002296,38347224000162,2420000096,4744880000136,4680002006072,4681208005322,42121208000570,
    4681292002068,252024000106,4681220001422,4681204000058,28984812000030,37482,1208013998,62432001380,4742412003966,14041204000918,
    2061818,132024000070,62412004596,16606,4681208008242,1212002902,64884000130,32004336,4742700000166,93724812000022,
    4681224005692,107641204001200,9422472000178,64824000066,1404000562,267016,2715878,4681204007740,4680002022900,56962,
    2099118,2046662,2119772,5594444000040,4680002277750,7220000060,4681232000946,4681204006652,4744832000040,62412000172,
    1027260000388,22900,10267232000100,1232001570,1364001150,8009202,4742456000940,4742420000306,4680002027480,4680002023566,
    4681212011788,62456000408,4681220000858,20002236,2064222,4681204017488,4680002034210,486722408000006,1236013788,2444000150,
    24304916000112,18844812000030,4742412002398,1244001992,1212024438,4744916000060,61747224000108,7284000466,4154436000040,127224000466,
    4681280000756,28081212002286,1204203766,332281204000180,1712000478,15276,4680002005986,4681208000456,1208021138,2024438] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo7800 : ciSpan 7700 7800 :=
  ciRows_ok [
    4681460001282,14041208000786,1204085468,2578,4742436003910,32761320000442,4681232002446,72036000456,1376000388,16,
    4681208015628,9362420000378,4681292000826,60000732,4681284001102,4759236000078,1212027058,248102408000072,4680002004930,8004336,
    4681244000612,8002802,4681244005572,1232001450,4681284003136,396000498,72024001372,43290,2072700,5260320004000004,
    115340000126,4680002012918,62412008160,7224000222,2008038,18720008010666,4681236003690,2760000312,64844006528,4680002006228,
    23462408000222,392000276,2097966,4681392000102,907304000136,32761208000180,454022412000042,37502412000222,2053268,32761280000316,
    4681212008086,8001150,46864820000396,14040002000708,2064870,14041392000112,67416000162,18967236000036,4680002030210,22,
    2077488,145152024000016,136624812000022,1476000268,67224003922,18724812003010,1344000102,4029878,4744836000198,24003778,
    115304000172,4681204022572,2092236,70201316000078,4681204041896,8003526,1204001482,4892000400,304262420000126,145080002003792,
    62420002280,51481204003922,904860000238,2408000442,4742412008596,9362456000502,2361182,9422420000312,4742408008760,90352,
    4680002224472,4055500,2156360,12006028,4681284000906,9361204020808,4744812000180,14102484000150,4681272002380,4681236000568] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo7900 : ciSpan 7800 7900 :=
  ciRows_ok [
    1204098142,37440004002616,1284000108,4681292000382,4681220012378,4680002001422,4742432004420,18720008000742,4681392000400,4681256000940,
    4681208034146,1224004390,9422600000292,2420000772,4681208019866,57570,67220002296,18724832000018,9361204033090,2003000,
    9422412000882,70201208000366,10264812000240,32760002001732,2057880,14040002011826,42121208000442,2104932,4680002160552,2532000072,
    4681204065518,127236000136,2201556,124872000040,4680002281242,70272024000016,65496000372,51481204004972,1204002356,2916,
    1208050872,36003388,1208050286,4680002009376,2332836,70201204003582,1256003802,2460000046,4680002167610,125470,
    28147220000396,32822444000660,42121208003346,15216,4681412000178,71596,4681220001020,4021396,4680002050626,9361204013008,
    4744856000366,102960044000280,4681356000438,28758,1220010606,25866,4680002086286,2259656,1316005562,2120040002000226,
    1204097380,28144812000030,4759292000108,131542,4681560000348,62408001432,4681208002556,3328,4742472000162,12670,
    64832000652,9362420000388,4680002229552,18721208002310,4742516000928,9360004010728,1656001282,14520000162,4680002007876,4002620,
    2081838,62864000312,2004720,24031188,46862420000232,51682,4681244000478,70201208000886,4680002060396,1212005440] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo8000 : ciSpan 7900 8000 :=
  ciRows_ok [
    1032080000046,23401204000022,10264884000060,62408003700,4680002077212,2412000690,1236000540,1256000196,28147224000136,4832000976,
    4681204004450,4681212000546,2071352,27142,4744824002476,64880000546,4742424000238,12005406,4680002047512,2004128,
    74456000108,59122,2001530,4680002056502,72044000180,2484000852,18784956000088,5584812000042,1204051826,9360004005178,
    1208052882,46862420000088,4680002093948,128656,4759280000072,12001230,1204044118,70200002000270,1476001180,23462516000150,
    23401204016566,2532000180,4744836000348,2009748,904940000196,346322408000442,4747256000096,14104812000042,23462576000096,9362420000250,
    4680002187506,252056000078,42182408001192,47047220000088,5587232000336,182584812000022,9361204016192,32761204001228,1027244000310,9362408004020,
    43024836000126,70200002000838,4747316000490,4681304000810,2082192,8130408,112321208000586,116001180,4680002145752,4832000262,
    62436000658,4681220000760,62592000826,114912,904824001200,20003546,19747244000040,127340000316,2359730,4681212005812,
    1204005926,4747260000046,4680002153000,1232000642,62516000612,86286,4681320001068,4759260000198,79561204001180,126361212000010,
    1596000408,2035362,4680002551652,99562,67320000096,32761204000460,4681596000382,18722408000166,4681220011986,2492000256] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo8100 : ciSpan 8000 8100 :=
  ciRows_ok [
    62696000162,2424001216,4681204065980,70201212000990,81692000096,8005952,28144812000330,98342420000070,62516000616,70200002004200,
    4742420003538,4744880000448,67524000180,14444000070,4681244002052,1302,4680002022638,580320008000166,72116000270,62424000562,
    2454848,32761220000372,4680002040992,2412002332,1224010612,2612000166,4681356002308,1208018040,4681204065716,2424004018,
    4744812002656,67224000346,1208004372,21802,23462408002082,14041236003372,67224000498,4742412000018,4680002033460,23462424000082,
    4681340000388,14556000112,4747220000502,62424001948,4742424002938,4003118,1764002692,9360004002370,2146916,18720008001086,
    4680002001162,1032032000166,2085060,14102436000372,1232023002,365040004000078,1204101110,216000262,5584820000180,70262412000178,
    42184872000042,425881232000022,4680002087700,1600560012000018,1404002026,18722408002268,1208023398,1208058578,4744856000136,144001428,
    4681256000910,9360004002776,19747224000046,42184836000066,4680002053548,42184832000036,1292006966,4681316000066,81716000106,37442436000072,
    4681204000990,132000088,753542412000222,70262456000112,37502444000052,18724836000138,79244001248,127304000066,4681232001318,44710,
    1236008928,1208002268,4742532000690,32760002026308,4680002003966,18724820000486,4681304002748,124904000600,1204098772,51481204001438] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo8200 : ciSpan 8100 8200 :=
  ciRows_ok [
    4742412002682,8008712,4681212001932,4860000508,4680002174820,12072000732,4680002056400,62424002926,4681304001606,14107232000102,
    4681320002608,37441204000130,56222424000082,80001038,62408000028,4681204009678,64844000618,5060000162,81776000156,70996,
    4742420000652,9362436000612,37502516000166,1236001810,4747400000448,2504002766,28144812000010,4992000190,2998196,12004296,
    177902424000082,18721208000306,1208013872,4680002011922,4744836000570,4747272000042,62460001428,814324812000030,1224007506,4681424000448,
    4681332000196,14041204000100,2434302,2000918,72036000156,2130,210662444000150,904944000096,62412000268,2436001128,
    2117118,243360000000052,1424000556,26106,4681212011328,62432002542,72024000162,1492982408000046,4742408041112,107641204000010,
    62532000348,20482,4681204020046,51481204000190,248102420000042,23296,67232002052,37440004002902,81644000052,79622456000130,
    9422408001930,9361204011176,64820001522,588508,4681204000210,4820000858,2187128,374400004000096,1204028348,2039312,
    64880000592,9362432000660,4681412000522,26422,23401204004506,4844000172,9422424001530,4680002006450,79272000460,7224000546,
    215344836000046,20000570,4681304000250,14041208001830,4681204031540,182521208000088,914544000078,2456002110,1404002236,2436000040] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo8300 : ciSpan 8200 8300 :=
  ciRows_ok [
    1204024922,24307232000058,5587256000108,904820000970,23401204000616,79561204000040,2311298,62408002296,4742408021568,37442432000276,
    2022158,1232006948,4744812005736,12006958,1284000952,14041204000946,9422460000430,4124428,4680002070570,2008760,
    2209332,360000700,4681208009838,32760002030468,24304820000036,1324440002000070,2201598,14040002141906,4681236003852,28082412000378,
    56161224000210,140000130,37502456001950,396000460,74480000190,744121208000018,454022412000028,127224000432,4681316001696,4009622,
    4681284000228,70200002000196,79561204000172,9422412000012,64824000612,476000642,1224019842,28080012001722,62436003040,14040002000012,
    1524001360,70201204007332,9361204017092,37440004000006,4680002001012,2006732,23401204000148,28087232000162,4681392000418,2002098,
    18784820002542,18720008005232,1208011466,75502,4681260001480,2408001888,2128046,1260005170,1232005556,24002140,
    4681244004642,20160,2103812,4976000646,10264920000078,1304000112,4681220004446,80000520,23462412002286,2412000036,
    4681224003060,4681204009172,1204006868,294841212000652,4752156000420,14540000106,23401204000400,14432000138,1204034702,124824000268,
    1724000676,4681272001752,2083356,7676000240,79561204000400,2436001452,23401204000018,253750,4681204013456,9361204006700] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo8400 : ciSpan 8300 8400 :=
  ciRows_ok [
    64812003546,55932,1560001230,14928,1090502424000040,9362412001236,62516000138,70201204002068,3917000,29332,
    4680002104178,80001062,5584836000178,139244000030,4681220008598,294840002001426,914540000316,75040,1212000396,9484824000046,
    1284005166,21684000078,4681280001900,1418102412000018,4680002051748,14480000508,23401204004258,336,4681376000226,70262412000238,
    4680002065928,4744880000042,4742540000382,12200000226,67220000030,4003696,4680002046020,80003190,121742408000018,1212000336,
    23401204008680,9362420000138,1232000718,1272000082,4680002235438,1418040002000018,4681204022026,62412000556,72032000022,26736,
    64824001978,144298,2141772,32760002000388,4680002076248,1204023562,4744812000018,4681224000982,4742412001620,44000162,
    1584000640,88984812000100,4754436000226,1220004440,904836000136,125024000190,1356000240,12006702,62408026226,32761204000312,
    1280004158,64812000256,64872000228,4681204046060,1232006982,20002160,60841212001008,125012000210,4681208013440,1284001372,
    905024000138,7256000430,4747220001612,12027700,1424000940,32761204006046,229321208000462,2066292,1364005418,26812,
    23401204011886,62408004782,4680002002908,12022228,9422412000732,14041208003466,4744824000556,56002392,67292000070,858] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo8500 : ciSpan 8400 8500 :=
  ciRows_ok [
    62912001522,7280001428,9422424000330,88921208000880,1208004000,16272,1892000660,37442436000082,4761660000156,192000786,
    4680002119068,70200002004152,4680002246348,134436000172,4680002005556,176003538,4742456000282,4681204015772,229321208000358,32832072000096,
    1204058726,4000546,2158562,205982408000022,4742420010092,81022,5587244000238,1204022390,2031080,8008740,
    4747224001656,4681560000238,4744904000072,2408006780,1027224000676,14102436000106,28147224000148,101020,4154504000060,4001228,
    4754492000192,4681220002110,1212007228,62436000600,60841212000432,18844844000156,5587220000156,14041232000198,62564000088,127224000990,
    417424812000010,2062602,112321208001108,449280000000096,4742504000910,64992000148,79561204001566,20023956,4681212000700,64944000126,
    1204311802,28080012001060,4681204015270,4681220001102,23401204001152,14102408000420,4681232007582,23462412001912,4680002077782,14040002001948,
    62424004228,114198,9422432000240,4681204011058,1212011800,2033082,4681260001996,4832001612,4680002002670,18720008000352,
    1220011958,164000280,112321208000418,67284000046,4680002261450,4000198,5584812000046,4812002392,2012240,28122,
    23401204006672,1208067426,79622408000396,70262432000150,4681224000820,14102432000070,4681332000540,18722408002268,4680002045942,62436000910] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo8600 : ciSpan 8500 8600 :=
  ciRows_ok [
    9422436000310,4681212000756,4744820003768,2504000060,1212011490,5587220000046,46862420000192,1212000148,248041204000756,182521208000088,
    4681204002098,4002292,37502412000072,182582408000060,4680002085428,32761204000910,4761720000072,4742408000052,4681236000028,4012268,
    2055888,37442424000312,912140000156,70201208000066,9422412001290,4820002338,4742408013258,37440004000366,46801220001668,4680002080928,
    9422420003208,294841256000112,4681272003642,2612000348,2124978,2412000102,4681460001248,12164000126,4681280000052,1208003928,
    1272003916,4681204005682,4681204011272,4904000238,2147976,98281220000022,4680002074520,14041212004078,4744832003208,620000438,
    113347220000058,124836000106,1208007992,4742444000306,79260000040,1580000738,4680002125508,8025800,4681204010038,2021400,
    1204113842,4681392000546,4747256000082,51481204000148,98281212000010,4681460000292,4681204029568,4680002002272,2050320,23401204000568,
    1256000478,2121138,4681204004602,7244000172,907232000102,18720008001318,4681364000676,4744832000198,2741666,1220000042,
    4681236004020,14040002009930,4681236000876,1280000108,4681212007126,456000822,580321208000886,1208009436,4681224010710,9362456000108,
    9422492000420,32761256000058,112321208004560,42184812000130,24307220000016,62616000222,1376001276,18720008005076,8021582408000006,4944000108] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo8700 : ciSpan 8600 8700 :=
  ciRows_ok [
    4680002029566,9360004011778,4681244001662,112384836000036,2129208,37440004006358,4681236012588,1343161204000018,4681304001428,4010836,
    4742444001522,117062424000052,4680002112018,4680002009282,905012000162,580320008000042,4744844000420,8017658,81692000358,23462424000096,
    5587224000348,14041212001530,62432005332,14040002003120,62420004492,2520000196,4681204048108,2047856,4680002011160,14041320000126,
    2044118,19860,67260001212,8050458,4744916000270,14952024000102,79622408000082,4019506,62456000136,1256000310,
    4680002003582,164001200,4680002015360,14102484000190,1204059706,60000826,4744880000918,124916000138,4747232000232,48822,
    912084000156,74436000130,67244000420,28082412001930,9422444000172,294841212000016,121681204008232,14041220001032,1232005682,4742436000036,
    4680002129628,294841236000112,23401204092478,37442412000012,1204065586,36001996,64844000088,5587260000358,62516000432,32761356000256,
    4742436002398,9361204001552,4680002030312,7220000718,23462444000192,4681204009832,1272021616,313561232000072,67236001326,332000910,
    4681364000672,4681212000546,28147304000162,14114432000040,458702420000018,4681340001162,65016000250,4820001930,62408004786,70201232000058,
    62436003066,32761260000462,4680002008362,4681256001482,4744836000028,2460000430,4681208047526,294902412000078,4744860000078,2091572] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo8800 : ciSpan 8700 8800 :=
  ciRows_ok [
    60904812000238,172,4681212010882,4680002036696,62412001212,14532000192,4681532000940,14944904000106,4681232000348,4904000348,
    4681208003342,47188,32227236000036,24002710,81740000130,4744880000240,4680002011908,224640012000046,1208018222,4008596,
    28081212001776,4680002079146,4680002100390,5594456000052,4681208007450,2408008730,4680002175758,12032001380,4681260000490,46812024000042,
    1400000162,1392000330,5584836000138,14102436000726,4742460002140,2010888,9422544000256,4681204006130,2096000522,1204004968,
    42182408000040,4812000810,174064836000022,70201232000166,79561204002346,92766,4745160000276,1220008232,4681212006840,21716000156,
    79561204000828,7224001092,4681208005076,135782408000010,1320006946,62456001306,9361204009420,4681416000228,248041204000162,20003670,
    4681204004798,36024676,60907224000072,2090748,1204163978,9499256000088,37502420000966,1220000682,1039272000072,5076000280,
    4680002250582,14104856000046,1724000810,415552,4681260000606,341641212000036,37502408000150,60001116,4681512000690,14119272000172,
    4681272001656,70200002005272,2866010,12002178,23401204001438,2484001302,1236012240,4681340000112,2059796,36004026,
    4681532000388,464000396,154502432000178,20478,4681204010270,65000000112,4680002142770,42184860000052,56161224001578,32761204000498] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo8900 : ciSpan 8800 8900 :=
  ciRows_ok [
    2133068,4681212002632,86472000276,1740000606,1224001972,205922408000178,9422520000130,12002350,2217396,4029568,
    1208001746,594422420000030,1208047776,14041316000240,2182602,27580,4747232000042,37440004000280,4680002303916,62420001656,
    4742408001578,216000256,1204017316,14041220001068,37441204000138,800000630,37502424000672,121681204001380,561601220000058,42182408000352,
    2200130,113908,9422504000172,24304836000148,4681356000952,1232018636,4681204013126,182582408000028,1208024042,55108,
    4681272001626,37442556000082,9422712000270,4681272000280,28142412001366,650521208000006,4681284000156,2516000990,2234588,4860000508,
    5601660000106,1404000462,4680002013612,2412010656,4680002111958,8003726,4742480000178,4023668,23401204000408,32760002012702,
    4681204017400,12011442,4742600000682,4031728,4759244000136,4681260000822,4681204016032,70200002009420,1212011866,24001912,
    121742412000072,8000238,1208029632,27526,23401204004870,70200002009342,4681320003580,74894432000060,1232023290,772,
    5584832000178,37990,904812001486,4681244001360,5601656000070,9362412000490,4744940000102,62436000192,4681204007648,32761204000166,
    4680002031246,1220002616,1208150060,14612000858,4681256000052,9362412001906,2012576,103386,1584001018,32760002009586] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo9000 : ciSpan 8900 9000 :=
  ciRows_ok [
    4681224000448,4824002068,24304824000156,4681320000192,86480000178,294841204000352,795601204000018,1256005322,1236001290,4680002008368,
    1416002998,36001366,74432001732,46800020000306,117001224000196,145081224000508,62412021736,5587232000058,2431250,32001696,
    1204005826,4012420,62420000466,1204035052,4681284000348,739236000058,2162702,1212002688,1212008242,4680002027742,
    2124702,14040002096826,1232006520,56000396,1220010596,24006310,1272003048,200000946,64932002068,4752032000052,
    4681260014436,4680002019888,4681204000100,1792441204000016,1412000562,4030136,62616001228,62420010270,4681212000238,287700,
    4681356001492,5380,18784880000348,4681224003766,23401204000876,4681204002790,18721208002616,4681236003580,4680002371856,4681256000408,
    79561204000676,94062,9361204016606,904832000108,224702412000016,46802420000126,4681280002728,116001228,4680002060616,14112036000100,
    1204095700,1204022540,2023812,9362516000066,1204053268,12001978,4752084000418,12036003570,1260002476,14040002002686,
    1204098626,4872000520,4744812004546,67220000130,18721208000012,4759244000228,4681208080598,2017416,4742756001192,4038602,
    753481204000082,20013690,1176092000106,4754444000226,4681204005938,4744860000150,224641212000642,8014668,64884004516,2008166] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo9100 : ciSpan 9000 9100 :=
  ciRows_ok [
    2109792,9362420002268,1204069808,4681204007948,1204007918,124812000312,23401204004242,2436003412,4752044000348,24010398,
    37502412001746,51481204000382,37502408001326,4680002009280,4681332000700,5226,753481204000576,14041224000190,4681204019266,4742412003018,
    4742408004110,70200002001876,1212047268,64824000618,4680002053172,9362436000880,1260000256,904856000108,1220110650,134432000418,
    4682112000630,67060,4681272003468,127220000928,4680002031726,38347232000036,907224000660,23462408001008,1596000852,14480000082,
    1204011862,60004672,4744976000240,23462408000448,1244000262,4680002014322,4680002027178,2544000192,4681204052456,4012496,
    4752044000382,64880000178,23401204004830,39732,2002578,2432000130,1292002938,4026596,4681236000082,14041316000928,
    2191692,14040002001620,4747344000112,14041212000682,5592032000102,18720008000442,1620000352,40945321208000006,1132561204000028,51481204000018,
    19624904000096,62436000106,64812003606,2436002730,4754432000396,1224005086,1204183502,132000382,1224013006,140001236,
    4754472000088,14040002007702,23401204005868,122584820000022,62412001888,84242436000066,2120502,4681204000856,4681260000442,4742420000072,
    4680002146562,9361204001720,1208026028,78156,79561204002062,6286,4681208011260,24020146,4681208025578,62504000112] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo9200 : ciSpan 9100 9200 :=
  ciRows_ok [
    79622408000822,37780,1260003760,60004636,64812004930,33966,1159244000030,1165321208000072,4681416000672,142156,
    4754432000366,59742,46864820000148,1127881212000010,19624880000100,9422412003162,86460000148,7224000786,1027232000408,44770,
    37441204014478,552001018,2117022,62556001150,4681204006688,92000750,9422412002740,70201208001030,4681220005440,37440004004072,
    64824001498,4744824000100,64884000162,4681204022900,4681204030970,374456000052,4742408008442,216000130,4747224000660,14041204002110,
    4681340001108,36004998,285544824000030,20001698,4681220001180,115570,62412010486,4680002140142,5832032000172,72001048,
    18721208000502,145142444000042,4681208013708,145902,4742492000198,1244005152,67236000112,51542408001398,5584812000348,37440004001360,
    4681212003490,4681224000198,2099430,248041204000006,18784820000382,4680002016266,561601220000052,62624000192,2581908,4026320,
    4681356000910,4680002038046,2930336,51481204000976,64860001452,12005812,322984812000010,540000456,4744820000388,4680002044536,
    4680002138318,9362420000630,23462484000256,60000372,62432002590,4681208002728,1204230860,18784824000312,4680002116902,2492000180,
    1292000592,4744812000040,4742408001248,4742408001992,67220005530,64812003456,62924000880,14041204004218,79622420001180,4742408001582] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo9300 : ciSpan 9200 9300 :=
  ciRows_ok [
    4681232000540,388502412000012,1208038902,1676000462,62444000448,452000522,67220000966,37442472000088,4742432002140,329662,
    9422592001366,51481204001668,4752080000112,14196,2015906,2007212,42121208004338,2444000130,2212410,285481260000078,
    4680002013006,70200002001986,5721644000096,2544000222,4680002002968,8018910,74604000180,2046060,4680002518760,22072,
    2031318,2057526,62436001480,104002542,62444001102,219961204001426,2011272,260009430,1320000138,11620,
    4681212011730,18720008000106,4681532000292,940681212000100,37502492000088,112320008000952,1204082720,512000306,1224013632,14040002000928,
    2392130,1208016828,4742420002632,14102472000088,159184812000058,234127224000016,1560001212,13146,64812000852,833040002000178,
    18784832000268,14104920000078,8954456000042,2004390,1256010956,300002620,1400000646,14041412000108,4681212011578,4681400000268,
    1392001438,864000592,192784812000010,60019776,4744832000466,107702420000166,1208003180,4681212008668,4680002073680,70201244000072,
    1204014722,70201280000126,753481204000676,9422408003658,4680002006792,4018130,4680002106180,12012276,1204095338,72001090,
    4680002268206,907256000372,23462460000760,70200002005098,23462444000058,156000742,4681320001696,2456001732,112321208005002,4747280000096] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo9400 : ciSpan 9300 9400 :=
  ciRows_ok [
    5584820000040,33720000108,4680002000772,4002800,4681208013668,524000576,62880000292,365041260000078,4680002201952,4681304000562,
    62844000238,62424000112,62420018700,18844812000150,98281220000928,70201236000196,62504001222,70200002001596,1204036832,9361204010722,
    28081212001900,36011676,1204000136,14041212002832,4681452000966,70201280000052,4681260000466,60216,4744836000966,4860000640,
    4742820000592,1532000400,2027672,112322408000330,1208058942,8622,4742444000078,4742472000940,4681784000490,4742412000082,
    4682016000466,2592000190,1204110916,19320000096,1224002068,88984836000040,5707232000310,107702408000348,4742436001522,8036720,
    4681204032050,8001912,4773732000096,324000180,4742652000196,14040002056628,4680002088128,23401204004870,453961212001480,9360004001300,
    4742460000990,4744872000282,1204120916,70201204003796,4680002058072,80000192,2428638,2007416,697382408000486,4681204001300,
    4681272002080,14114484000058,1152032000232,172096,72056000316,9362424001018,64832000456,4004648,4681204026176,1332001722,
    5584916000198,372072000040,318302444000222,124824000178,4742492000498,9360004006958,2211558,2102700,2216660,252072000046,
    10272056000072,56160024000130,4681224012966,32822408000352,1260004260,2013590,23401204021588,70201316000088,2222150,62460000310] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo9500 : ciSpan 9400 9500 :=
  ciRows_ok [
    10264844000238,166678,1244006468,32761332000070,1236000690,37442432000022,4744956000312,8166,2897880,18967224000016,
    4681404001102,14041208005196,4681212034612,14041208001530,904880000256,4681232000366,4681316000108,7244000346,64904001698,1304000418,
    1208014556,8057372,112321208001422,4761644000052,42121208000388,4681212002376,23401204004218,28081212000612,64964000166,56000268,
    4680002031858,4004002,136624832000106,150082,24304856000060,145081236000522,67256000358,32761212002796,4681220013522,14040002006426,
    4759236000052,9362556000940,4681204030222,1212002346,4681208016090,5016000192,4681224002748,12044000642,4744812001068,32822424000336,
    42185016000162,2060396,1292004702,79622504000100,4681204090198,37564832000028,914432000082,4824000330,4742412000600,28147224000040,
    4742436006448,32824812000066,4680002126690,12001450,2050772,94902,4681292000672,9422408000198,4680002261126,18724836000262,
    4680002017712,124824000166,2525456,4001372,4742436001050,62408004522,1220020982,14040002004888,4680002266476,2007488,
    1204055546,4742432000240,842401204000180,1416000502,1208001480,9160,4680002051828,4008092,4681452001522,4681204014400,
    4680002217312,4681260000100,23462412000456,88984812000012,62480001152,6840,4681212034960,224644812000036,4681244001408,907260000108] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo9600 : ciSpan 9500 9600 :=
  ciRows_ok [
    1320001552,932000826,1280008746,14041208001008,907220002250,2412000570,1256005106,1027224000156,18784812001086,14102444000040,
    4742436000946,9361204003922,1376000228,4064792,4681284000562,407224812000010,4681212023052,4836000690,4681208017256,14041204000876,
    4680002008608,192000618,1212041548,9361204011310,93720000112,1812044000102,4680002205186,2003636,4680002220536,4680002008860,
    10264892000108,1224013678,5606520000078,379236000036,2105766,224001296,1272003168,35670,4742424007158,4680002011616,
    4680002116928,65522408000700,2018690,44007330,62412003988,23401204000316,4681204123378,70201204003510,1224012276,2604001152,
    290222412000072,4844000828,904832002730,56016446,4681208014928,1584000196,4681260000520,127280000156,4680002224250,2408005412,
    1224015936,11118,4680002440338,1208000240,4680002030780,37440004000418,64832005478,294841204000112,1344001032,862,
    23462472000180,62436002550,4680002073452,4680002014172,23462412000082,4014668,4752092000462,196560084000082,4742516000768,276182408000108,
    62408009538,8003612,5584856000576,127224000150,4681204013762,4681208001150,19624832000508,1392002130,2164116,37312,
    2209542,1212001876,4680002186628,9362432000130,904844000226,4742436001020,4681208023812,4048562,1208038638,14040002006142] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo9700 : ciSpan 9600 9700 :=
  ciRows_ok [
    2022480,372032000106,18721208012346,2278320,67224000030,182521208000070,926532000072,2412006120,4680002033090,4920000382,
    4681204017320,1208001608,4681212006618,14102408001108,4681224012952,120000336,1292008086,14040002004998,1400005778,79622484000066,
    72024001050,4681204007458,4681220028278,9362408001258,62472001102,313582,4681204007458,215281204000046,23401204052726,122080,
    10264944000138,4904000478,9361204000672,1807260000100,4681204000672,201304820000016,23401204007078,56160024001360,2148866,64812001878,
    13507220000108,4681208000358,2020230,23462424000108,1208018796,14041204016138,2053046,8013062,4761660000456,4681256000756,
    1524002080,1212004480,4680002137992,70201272000102,38347244000148,20002112,1232001488,12001032,4742420003670,14944812000042,
    9422456001752,7620000232,4680002000270,9361204002422,4680002012118,68766,23462420001782,257462412000126,904812001708,4742424001620,
    248041204001326,1204006300,4681224009870,4680002058510,4681404000682,4681204014518,4681260019840,4681560000210,64872000330,36002152,
    4680002180232,4932000652,42121208002476,112384824000250,2007672,42121208001948,1208003346,4020248,4681224006898,14102412000078,
    4680002079692,248041204001620,4680002094572,2420014032,23462424000156,92000592,42121208000276,32000570,64820001732,70200002000190] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo9800 : ciSpan 9700 9800 :=
  ciRows_ok [
    23462412001458,91872,62436006378,14102408000358,2014620,36007212,4681292001776,1664000238,4681272006042,2456000222,
    1204050496,18782408000420,1500000546,286062,86600000148,62432001032,64932000658,12013290,1204319048,1236001212,
    18784824000508,112322408000012,905000000172,145081260000066,62564000540,9362408003532,4681244002296,37440000000002,4744812000366,17430,
    62412000658,4681204000906,62600001306,140400056000030,4681204000190,1292000156,2048672,60841212000070,4759260000598,64944000358,
    117001224000306,23462460000072,4681356001090,4681208000262,4742424001228,4061120,4681204036526,32761204002436,1320012756,82216,
    5592036000036,2408000172,5707280000108,32005050,62408002440,14104820000130,1620001978,4033502,4681760000852,4027106,
    4742424008962,144001470,4681556000346,4681224000646,1204042222,4680002004788,74520000198,14041212000058,1204051418,9360004008446,
    10272024000052,62412005416,86460000280,4681224000108,2138862,2472000292,4681212024610,9360004066462,1556001192,23462432000382,
    4744932000946,7244000192,1204007560,62412000226,62724000976,4752024000222,4681208006196,24304812000028,62412007296,14456000136,
    1204089500,4681284000096,62520003966,4044280,5714432000082,9422424001438,1992000936,2424001150,4681204009276,4018748] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo9900 : ciSpan 9800 9900 :=
  ciRows_ok [
    4681204001992,9362432005506,431464836000030,2306576,4681244009478,164000210,1208001278,14041212006790,62532002388,46800020000810,
    1224009490,62444002472,4744872000372,32761204002968,2112000462,48972,2719081204000096,33684000096,1208003466,1224001300,
    4681496001530,94032,4680002250152,84009202,79376000352,9360004001522,62408012640,4680002024780,4680002083022,145984832000018,
    4680002339556,4681212006690,1204000586,224647232000028,2221398,4680002096166,60902412000022,132001950,4742408000388,15192024000016,
    4752092000126,32760002014722,64880004446,1208004362,121681204000256,14102408000750,4681320000738,36003802,46867220000442,9362420000228,
    18721208001566,32761260000180,4742424005568,4680002016882,4681260002458,18722408000022,4754484000382,32000282,4681280000760,4680002042088,
    2092040,98808,4681700000420,1086,2024328,14040002027240,1272001510,107702408000148,9361204007900,18724836000282,
    4747320000096,224000642,1496000708,37440004001740,1204035068,2042390,4681204041412,24045736,4680002053616,2432000828,
    1204245910,9484812000012,62456001128,1284002616,2124296,145081260000036,67220000430,12092000240,42182408000358,9362604000136,
    42184820000156,2230308,5584824000040,9362412001482,4752032000630,44000630,1364001230,53730,4681212019840,14040002013186] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma ciTo10000 : ciSpan 9900 10000 :=
  ciRows_ok [
    9361204050440,32761204001062,2035962,112324812000112,23401204021498,60841212000910,1032036000382,1204222346,4747244001432,14041740000430,
    1204121660,4680002017626,1556000822,9362412000768,4680002053638,4681204020388,4681224018286,2412001696,4680002130266,28080012000640,
    9361204022768,127364000232,4742516000336,4680002021880,1416000136,18724832000060,42121208001788,2520000378,5592092000130,9362576000330,
    1212079228,1220012478,1224001708,220022408000100,1212014712,120000546,2052252,360001606,23401204010708,4681204000708,
    4680002002308,32761208000072,2040003622,32003876,4742420000882,173706,1320003738,74436001060,5587232000058,373048,
    4680002066336,32822412000028,23462424001498,121682408000442,1204011068,14040002003846,4680002252340,32014812,4681204025600,9220,
    1208030660,124860000486,4744812000658,9422532000148,1204035746,4016810,4681212003636,9360004001480,1232035596,134442,
    18721208002286,2029026,2106876,4680002038152,23462408001446,46924820000028,121681204002548,2408003448,2323578,482041204000012,
    67260000256,46812024000156,4742520001450,4010398,23462424000430,32761204006256,4681512000316,4752044000276,4766540000088,31320,
    4680002038376,4681220000228,4681304000262,399666,4790516000108,64812001068,2027748,121680004000940,42121208000438,8009748] (by decide +kernel)

theorem index_first {n : ℕ} (hn : 0 < n) (u : n ≤ 10000) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p - 1 = n * orderOf (2 : ZMod p) :=
  (ciMerge (ciMerge (ciMerge (ciMerge (ciMerge (ciMerge ciTo100 (ciMerge ciTo200 ciTo300)) (ciMerge ciTo400 (ciMerge ciTo500 ciTo600))) (ciMerge (ciMerge ciTo700 (ciMerge ciTo800 ciTo900)) (ciMerge ciTo1000 (ciMerge ciTo1100 ciTo1200)))) (ciMerge (ciMerge (ciMerge ciTo1300 (ciMerge ciTo1400 ciTo1500)) (ciMerge ciTo1600 (ciMerge ciTo1700 ciTo1800))) (ciMerge (ciMerge ciTo1900 (ciMerge ciTo2000 ciTo2100)) (ciMerge (ciMerge ciTo2200 ciTo2300) (ciMerge ciTo2400 ciTo2500))))) (ciMerge (ciMerge (ciMerge (ciMerge ciTo2600 (ciMerge ciTo2700 ciTo2800)) (ciMerge ciTo2900 (ciMerge ciTo3000 ciTo3100))) (ciMerge (ciMerge ciTo3200 (ciMerge ciTo3300 ciTo3400)) (ciMerge ciTo3500 (ciMerge ciTo3600 ciTo3700)))) (ciMerge (ciMerge (ciMerge ciTo3800 (ciMerge ciTo3900 ciTo4000)) (ciMerge ciTo4100 (ciMerge ciTo4200 ciTo4300))) (ciMerge (ciMerge ciTo4400 (ciMerge ciTo4500 ciTo4600)) (ciMerge (ciMerge ciTo4700 ciTo4800) (ciMerge ciTo4900 ciTo5000)))))) (ciMerge (ciMerge (ciMerge (ciMerge (ciMerge ciTo5100 (ciMerge ciTo5200 ciTo5300)) (ciMerge ciTo5400 (ciMerge ciTo5500 ciTo5600))) (ciMerge (ciMerge ciTo5700 (ciMerge ciTo5800 ciTo5900)) (ciMerge ciTo6000 (ciMerge ciTo6100 ciTo6200)))) (ciMerge (ciMerge (ciMerge ciTo6300 (ciMerge ciTo6400 ciTo6500)) (ciMerge ciTo6600 (ciMerge ciTo6700 ciTo6800))) (ciMerge (ciMerge ciTo6900 (ciMerge ciTo7000 ciTo7100)) (ciMerge (ciMerge ciTo7200 ciTo7300) (ciMerge ciTo7400 ciTo7500))))) (ciMerge (ciMerge (ciMerge (ciMerge ciTo7600 (ciMerge ciTo7700 ciTo7800)) (ciMerge ciTo7900 (ciMerge ciTo8000 ciTo8100))) (ciMerge (ciMerge ciTo8200 (ciMerge ciTo8300 ciTo8400)) (ciMerge ciTo8500 (ciMerge ciTo8600 ciTo8700)))) (ciMerge (ciMerge (ciMerge ciTo8800 (ciMerge ciTo8900 ciTo9000)) (ciMerge ciTo9100 (ciMerge ciTo9200 ciTo9300))) (ciMerge (ciMerge ciTo9400 (ciMerge ciTo9500 ciTo9600)) (ciMerge (ciMerge ciTo9700 ciTo9800) (ciMerge ciTo9900 ciTo10000))))))) n hn u
/-- For prime q ≤ ⌊√u⌋, bound the number of primes p = qm+1 in the shell with
p dividing 2^m−1 by a constant times the shell prime count divided by q(q−1). -/
def H1 : Prop := ∃ C : ℝ, 0 < C ∧ SmallCount C

/-- For ⌊√u⌋ < q ≤ 2^(u-⌊√u⌋), bound the union over primes q by
O(4^u/⌊√u⌋³). Only one occurrence is counted for each prime p. -/
def H2 : Prop := ∃ D : ℝ, 0 < D ∧ MediumCount D

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a101208.main := by
  rintro ⟨C,hc,h⟩ ⟨D,hd,g⟩ n hn
  by_cases small : n ≤ 10000
  · exact index_first hn small
  obtain ⟨p,pp,_,gt,eq⟩ := realizes hn (exact_density hc h hd g hn) n
  exact ⟨p,pp,gt.ne',eq⟩

end OMA.R_oeis_a101208_R1
