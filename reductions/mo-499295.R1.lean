import OMAStatements.S_mo_499295
import Mathlib

/-!
A continuous locally injective map from a compact Hausdorff manifold is a
topological immersion. For the projective product, the inverse total class has
coefficient one on the monomial taking the power `2^i - 1` in each binary factor.
The remaining geometric input is the existence of the upper-bound map and the
realization and rank-vanishing properties of the characteristic classes.
-/

namespace OMA.R_mo_499295_R1

open OMA.S_mo_499295 Set Topology TopologicalSpace Finset
open scoped BigOperators

private abbrev BinaryIndex (n : ℕ) := ↥n.bitIndices.toFinset

private theorem bitIndices_length (n : ℕ) :
    n.bitIndices.length = (Nat.digits 2 n).count 1 := by
  induction n using Nat.binaryRecFromOne with
  | zero => simp
  | one => decide
  | bit b n hn ih =>
    rw [Nat.digits_two_eq_bits, Nat.bits_append_bit n b (fun h => (hn h).elim)]
    have h : n.bitIndices.length = (n.bits.map fun b => cond b 1 0).count 1 := by
      rwa [← Nat.digits_two_eq_bits]
    cases b
    · simpa [Nat.bitIndices_bit_false] using h
    · simp [h]

private theorem binary_degree (n : ℕ) :
    (∑ i : BinaryIndex n, (2 ^ i.1 - 1 : ℕ)) = n - (Nat.digits 2 n).count 1 := by
  rw [Finset.sum_coe_sort n.bitIndices.toFinset (fun i : ℕ => 2 ^ i - 1), Finset.sum_tsub_distrib]
  · rw [Finset.sum_toFinset_bitIndices_two_pow, Finset.sum_const, smul_eq_mul, mul_one,
      List.toFinset_card_of_nodup Nat.bitIndices_nodup, bitIndices_length]
  · intro i _
    exact Nat.one_le_pow i 2 (by decide)

private theorem binary_count_le (n : ℕ) : (Nat.digits 2 n).count 1 ≤ n := by
  rw [← bitIndices_length, ← List.toFinset_card_of_nodup Nat.bitIndices_nodup]
  calc
    n.bitIndices.toFinset.card = ∑ i ∈ n.bitIndices.toFinset, (1 : ℕ) := by simp
    _ ≤ ∑ i ∈ n.bitIndices.toFinset, 2 ^ i :=
      Finset.sum_le_sum fun i _ => Nat.one_le_pow i 2 (by decide)
    _ = n := Finset.sum_toFinset_bitIndices_two_pow n

private theorem geometric_inverse {R : Type*} [CommRing R] [CharP R 2]
    (x : R) (i : ℕ) (hx : x ^ (2 ^ i + 1) = 0) :
    (1 + x) ^ (2 ^ i + 1) * (∑ j : Fin (2 ^ i), x ^ j.1) = 1 := by
  let m : ℕ := 2 ^ i
  have hm : 0 < m := by dsimp [m]; positivity
  have hs : (∑ j : Fin m, x ^ j.1) * (1 + x) = 1 + x ^ m := by
    rw [Fin.sum_univ_eq_sum_range]
    simpa only [sub_eq_add_neg, CharTwo.neg_eq] using geom_sum_mul_neg x m
  have hp : (1 + x) ^ m = 1 + x ^ m := by
    simpa only [one_pow] using add_pow_char_pow (p := 2) (1 : R) x i
  have hz : x ^ m * x ^ m = 0 := by
    rw [← pow_add]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ m + m by omega)
    rw [hk, pow_add, show x ^ (m + 1) = 0 from hx, zero_mul]
  change (1 + x) ^ (m + 1) * (∑ j : Fin m, x ^ j.1) = 1
  calc
    _ = (1 + x) ^ m * ((∑ j : Fin m, x ^ j.1) * (1 + x)) := by
      rw [pow_succ]
      ac_rfl
    _ = (1 + x ^ m) ^ 2 := by rw [hs, hp, pow_two]
    _ = 1 := by rw [add_pow_char (p := 2), one_pow, pow_two, hz, add_zero]

private theorem inverse_coefficient {R : Type*} [CommRing R] [CharP R 2]
    (n : ℕ) (x : BinaryIndex n → R) (normal : R) (c : R →+ ZMod 2)
    (hnil : ∀ i, x i ^ (2 ^ i.1 + 1) = 0)
    (hinv : (∏ i, (1 + x i) ^ (2 ^ i.1 + 1)) * normal = 1)
    (hc : ∀ k : ∀ i : BinaryIndex n, Fin (2 ^ i.1),
      c (∏ i, x i ^ (k i).1) = if ∀ i, (k i).1 = 2 ^ i.1 - 1 then 1 else 0) :
    c normal = 1 := by
  classical
  let w := ∏ i, (1 + x i) ^ (2 ^ i.1 + 1)
  let v := ∏ i, ∑ j : Fin (2 ^ i.1), x i ^ j.1
  have hv : w * v = 1 := by
    dsimp [w, v]
    rw [← Finset.prod_mul_distrib]
    simp only [geometric_inverse _ _ (hnil _), Finset.prod_const_one]
  have hnv : normal = v := by
    calc
      normal = (w * v) * normal := by rw [hv, one_mul]
      _ = v * (w * normal) := by ac_rfl
      _ = v := by rw [show w * normal = 1 from hinv, mul_one]
  rw [hnv]
  change c (∏ i : BinaryIndex n, ∑ j : Fin (2 ^ i.1), x i ^ j.1) = 1
  rw [Fintype.prod_sum, map_sum]
  let ktop (i : BinaryIndex n) : Fin (2 ^ i.1) :=
    ⟨2 ^ i.1 - 1, Nat.sub_lt (by positivity) (by decide)⟩
  rw [Finset.sum_eq_single ktop]
  · exact (hc ktop).trans (if_pos (fun _ => rfl))
  · intro k _ hk
    rw [hc, if_neg]
    intro hall
    exact hk (funext fun i => Fin.ext (hall i))
  · simp

private theorem small_of_secondCountable {X : Type*} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] : Small.{0} X := by
  let B := countableBasis X
  apply small_of_injective (f := fun (x : X) (i : ℕ) =>
    ∃ U : B, Encodable.encode U = i ∧ x ∈ U.1)
  intro x y h
  by_contra hxy
  have hx : x ∈ ({y} : Set X)ᶜ := hxy
  obtain ⟨U, hU, hxU, hsub⟩ := (isBasis_countableBasis X).mem_nhds_iff.mp
    (isOpen_compl_singleton.mem_nhds hx)
  let V : B := ⟨U, hU⟩
  have hh := (Iff.of_eq (congrFun h (Encodable.encode V))).mp ⟨V, rfl, hxU⟩
  obtain ⟨W, hW, hyW⟩ := hh
  have hWV := Encodable.encode_injective hW
  have hyU : y ∈ U := by
    rw [hWV] at hyW
    exact hyW
  exact (hsub hyU) rfl

private theorem embedding_locally_of_injOn {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f)
    {x : X} {U : Set X} (hU : IsOpen U) (hx : x ∈ U) (hinj : Set.InjOn f U) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ Topology.IsEmbedding (fun y : V => f y) := by
  obtain ⟨V, ⟨hxV, hV⟩, hsub⟩ := (hasBasis_opens_closure x).mem_iff.mp (hU.mem_nhds hx)
  let _ : CompactSpace (closure V) := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have hrestrict (z : closure V) : z.1 ∈ U := hsub z.2
  have hinjC : Function.Injective (fun z : closure V => f z) := fun a b e =>
    Subtype.ext (hinj (hrestrict a) (hrestrict b) e)
  have hemb := ((hf.comp continuous_subtype_val).isClosedEmbedding hinjC).isEmbedding
  exact ⟨V, hV, hxV, hemb.comp (Topology.IsEmbedding.inclusion subset_closure)⟩

/-- Construct a continuous, locally injective map at the claimed upper bound. -/
def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M],
    ∃ f : M → EuclideanSpace ℝ (Fin (2 * n - (Nat.digits 2 n).count 1)), Continuous f ∧
      ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ Set.InjOn f U

/-- Realize the tangent and normal classes for an immersion of the projective
product. Its normal class has zero coefficient in the indicated monomial when
its total degree exceeds the codimension. -/
def H2 : Prop :=
  ∀ (n D : ℕ), 2 ≤ n → D < n + ∑ i : BinaryIndex n, (2 ^ i.1 - 1 : ℕ) →
    AdmitsTopologicalImmersion (ProjectiveProduct n) D →
    ∃ (R : Type) (_ : CommRing R) (_ : CharP R 2)
      (x : BinaryIndex n → R) (normal : R) (c : R →+ ZMod 2),
      (∀ i, x i ^ (2 ^ i.1 + 1) = 0) ∧
      (∏ i, (1 + x i) ^ (2 ^ i.1 + 1)) * normal = 1 ∧
      (∀ k : ∀ i : BinaryIndex n, Fin (2 ^ i.1),
        c (∏ i, x i ^ (k i).1) = if ∀ i, (k i).1 = 2 ^ i.1 - 1 then 1 else 0) ∧
      c normal = 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_499295.main := by
  intro hu hl n hn
  dsimp only
  constructor
  · intro M _ _ _ _ _
    let _ : Small.{0} M := small_of_secondCountable
    let e : Shrink.{0} M ≃ M := (equivShrink.{0} M).symm
    let _ : TopologicalSpace (Shrink.{0} M) := TopologicalSpace.induced e inferInstance
    let E : Shrink.{0} M ≃ₜ M := e.toHomeomorphOfIsInducing ⟨rfl⟩
    let _ : T2Space (Shrink.{0} M) := E.isEmbedding.t2Space
    let _ : SecondCountableTopology (Shrink.{0} M) := E.secondCountableTopology
    let _ : CompactSpace (Shrink.{0} M) := E.symm.compactSpace
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (Shrink.{0} M) := E.symm.chartedSpace
    obtain ⟨f, hf, hfU⟩ := hu n hn (Shrink.{0} M)
    refine ⟨f ∘ E.symm, hf.comp E.symm.continuous, fun x => ?_⟩
    obtain ⟨U, hU, hx, hinj⟩ := hfU (E.symm x)
    apply embedding_locally_of_injOn (hf.comp E.symm.continuous) (hU.preimage E.symm.continuous) hx
    exact fun _ ha _ hb h => E.symm.injective (hinj ha hb h)
  · intro hf
    have hcount := binary_count_le n
    have hdegree : 2 * n - (Nat.digits 2 n).count 1 - 1 < n + ∑ i : BinaryIndex n, (2 ^ i.1 - 1 : ℕ) := by
      rw [binary_degree]
      omega
    obtain ⟨R, hr, hchar, x, normal, c, hnil, hinv, hc, hz⟩ := hl n _ hn hdegree hf
    let _ := hr
    let _ := hchar
    exact (zero_ne_one : (0 : ZMod 2) ≠ 1) (hz.symm.trans (inverse_coefficient n x normal c hnil hinv hc))

end OMA.R_mo_499295_R1
