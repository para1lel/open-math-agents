import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H2_R1_H2_R2_H2_R1
import Mathlib

/-! The signed cubic Fourier moment modulo `2*N+1` counts integer progressions exactly. -/

-- Credit: @para1lel

namespace APCyclicEmbedding

/-- Integer three-term progressions, indexed by their start and positive step. -/
def positiveTriples (N : ℕ) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)

/-- Oriented cyclic three-term progressions, including the zero-step diagonal. -/
def cyclicTriples {N : ℕ} [NeZero N] (A : Finset (ZMod N)) : Finset (ZMod N × ZMod N) :=
  Finset.univ.filter (fun p => p.1 ∈ A ∧ p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)

theorem card_positiveTriples (N : ℕ) (S : Finset ℕ) :
    (positiveTriples N S).card =
      ∑ x ∈ S, ((Finset.Icc 1 N).filter (fun d => x + d ∈ S ∧ x + 2 * d ∈ S)).card := by
  unfold positiveTriples
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

private theorem cast_eq_of_mem_Icc {N a b : ℕ} (ha : a ∈ Finset.Icc 1 N)
    (hb : b ∈ Finset.Icc 1 N) (h : (a : ZMod N) = (b : ZMod N)) : a = b := by
  obtain ⟨ha₁, haN⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hb₁, hbN⟩ := Finset.mem_Icc.mp hb
  have cast_shift {n : ℕ} (hn : 1 ≤ n) :
      ((n - 1 : ℕ) : ZMod N) + 1 = (n : ZMod N) := by
    have he := congrArg (fun k : ℕ => (k : ZMod N)) (Nat.sub_add_cancel hn)
    simpa only [Nat.cast_add, Nat.cast_one] using he
  have hshift := add_right_cancel ((cast_shift ha₁).trans (h.trans (cast_shift hb₁).symm))
  have hval := congrArg ZMod.val hshift
  rw [ZMod.val_natCast_of_lt (by omega : a - 1 < N),
    ZMod.val_natCast_of_lt (by omega : b - 1 < N)] at hval
  omega

theorem card_cyclicImage {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N) :
    (S.image (fun x : ℕ => (x : ZMod N))).card = S.card := by
  exact Finset.card_image_of_injOn (fun _ hx _ hy h => cast_eq_of_mem_Icc (hS hx) (hS hy) h)

private theorem positiveTriples_spec {N : ℕ} {S : Finset ℕ} {p : ℕ × ℕ}
    (hp : p ∈ positiveTriples N S) : p.1 ∈ S ∧ 0 < p.2 ∧ p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S := by
  obtain ⟨hprod, hmid, hend⟩ := Finset.mem_filter.mp hp
  obtain ⟨hstart, hstep⟩ := Finset.mem_product.mp hprod
  exact ⟨hstart, (Finset.mem_Icc.mp hstep).1, hmid, hend⟩

-- The left summand supplies the diagonal. The Boolean chooses the orientation in the right summand.
private abbrev OrientedInput (N : ℕ) (S : Finset ℕ) :=
  ↥S ⊕ (Bool × ↥(positiveTriples N S))

private def orderedEndpoints {N : ℕ} {S : Finset ℕ} : OrientedInput N S → ℕ × ℕ
  | .inl x => (x.val, x.val)
  | .inr (false, p) => (p.val.1, p.val.1 + 2 * p.val.2)
  | .inr (true, p) => (p.val.1 + 2 * p.val.2, p.val.1)

private theorem orderedEndpoints_injective {N : ℕ} {S : Finset ℕ} :
    Function.Injective (orderedEndpoints (N := N) (S := S)) := by
  intro a b h
  rcases a with x | ⟨dir, p⟩ <;> rcases b with y | ⟨dir', q⟩
  · exact congrArg Sum.inl (Subtype.ext (congrArg Prod.fst h))
  · have hq := (positiveTriples_spec q.property).2.1
    cases dir' <;> simp only [orderedEndpoints, Prod.mk.injEq] at h <;> omega
  · have hp := (positiveTriples_spec p.property).2.1
    cases dir <;> simp only [orderedEndpoints, Prod.mk.injEq] at h <;> omega
  · have hp := (positiveTriples_spec p.property).2.1
    have hq := (positiveTriples_spec q.property).2.1
    cases dir <;> cases dir' <;> simp only [orderedEndpoints, Prod.mk.injEq] at h
    · exact congrArg (fun r => Sum.inr (false, r)) (Subtype.ext (Prod.ext h.1 (by omega)))
    · omega
    · omega
    · exact congrArg (fun r => Sum.inr (true, r)) (Subtype.ext (Prod.ext h.2 (by omega)))

private theorem orderedEndpoints_mem {N : ℕ} {S : Finset ℕ} (u : OrientedInput N S) :
    (orderedEndpoints u).1 ∈ S ∧ (orderedEndpoints u).2 ∈ S := by
  rcases u with x | ⟨dir, p⟩
  · exact ⟨x.property, x.property⟩
  · obtain ⟨hstart, _, _, hend⟩ := positiveTriples_spec p.property
    cases dir
    · exact ⟨hstart, hend⟩
    · exact ⟨hend, hstart⟩

private def orientedAP {N : ℕ} {S : Finset ℕ} : OrientedInput N S → ZMod N × ZMod N
  | .inl x => (x.val, 0)
  | .inr (false, p) => (p.val.1, p.val.2)
  | .inr (true, p) => (↑(p.val.1 + 2 * p.val.2), -(p.val.2 : ZMod N))

private theorem orientedAP_endpoints {N : ℕ} {S : Finset ℕ} (u : OrientedInput N S) :
    ((orientedAP u).1, (orientedAP u).1 + 2 * (orientedAP u).2) =
      (((orderedEndpoints u).1 : ZMod N), ((orderedEndpoints u).2 : ZMod N)) := by
  rcases u with x | ⟨dir, p⟩
  · simp [orientedAP, orderedEndpoints]
  · cases dir
    · simp [orientedAP, orderedEndpoints]
    · simp [orientedAP, orderedEndpoints]

private theorem orientedAP_mem {N : ℕ} [NeZero N] {S : Finset ℕ} (u : OrientedInput N S) :
    orientedAP u ∈ cyclicTriples (S.image (fun x : ℕ => (x : ZMod N))) := by
  let A := S.image (fun x : ℕ => (x : ZMod N))
  have cast_mem {x : ℕ} (hx : x ∈ S) : (x : ZMod N) ∈ A := Finset.mem_image_of_mem _ hx
  change orientedAP u ∈ cyclicTriples A
  rcases u with x | ⟨dir, p⟩
  · simpa [orientedAP, cyclicTriples] using cast_mem x.property
  · obtain ⟨hstart, _, hmid, hend⟩ := positiveTriples_spec p.property
    cases dir
    · have hmid' := cast_mem hmid
      have hend' := cast_mem hend
      push_cast at hmid' hend'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cast_mem hstart, hmid', hend'⟩
    · simp only [orientedAP, cyclicTriples, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨cast_mem hend, ?_, ?_⟩
      · rw [show (↑(p.val.1 + 2 * p.val.2) : ZMod N) + -(p.val.2 : ZMod N) =
            ↑(p.val.1 + p.val.2) by push_cast; ring]
        exact cast_mem hmid
      · rw [show (↑(p.val.1 + 2 * p.val.2) : ZMod N) + 2 * -(p.val.2 : ZMod N) =
            (p.val.1 : ZMod N) by push_cast; ring]
        exact cast_mem hstart

private theorem orientedAP_injective {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N) :
    Function.Injective (orientedAP (N := N) (S := S)) := by
  intro u v h
  have hends := congrArg (fun q : ZMod N × ZMod N => (q.1, q.1 + 2 * q.2)) h
  rw [orientedAP_endpoints u, orientedAP_endpoints v] at hends
  exact orderedEndpoints_injective (Prod.ext
    (cast_eq_of_mem_Icc (hS (orderedEndpoints_mem u).1) (hS (orderedEndpoints_mem v).1)
      (congrArg Prod.fst hends))
    (cast_eq_of_mem_Icc (hS (orderedEndpoints_mem u).2) (hS (orderedEndpoints_mem v).2)
      (congrArg Prod.snd hends)))

/-- Each integer progression gives two distinct cyclic orientations, in addition to the diagonal. -/
theorem card_add_two_mul_positiveTriples_le_cyclicTriples {N : ℕ} [NeZero N] {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) :
    S.card + 2 * (positiveTriples N S).card ≤
      (cyclicTriples (S.image (fun x : ℕ => (x : ZMod N)))).card := by
  let f : OrientedInput N S → ↥(cyclicTriples (S.image (fun x : ℕ => (x : ZMod N)))) :=
    fun u => ⟨orientedAP u, orientedAP_mem u⟩
  have hf : Function.Injective f := fun _ _ h => orientedAP_injective hS (congrArg Subtype.val h)
  simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool] using
    Fintype.card_le_of_injective f hf

end APCyclicEmbedding

open scoped BigOperators
open Finset

namespace APCyclicFourier

variable {N : ℕ} [NeZero N]

/-- The complex-valued indicator of a finite subset of `ZMod N`. -/
def indicator (A : Finset (ZMod N)) (x : ZMod N) : ℂ := if x ∈ A then 1 else 0

/-- The number of ordered pairs `(x,d)` forming a cyclic three-term progression, including
zero gaps and counting both orientations. -/
def cyclicThreeAPCount (A : Finset (ZMod N)) : ℕ :=
  (univ.filter fun p : ZMod N × ZMod N =>
    p.1 ∈ A ∧ p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A).card

private theorem sum_dft_kernel (f : ZMod N → ℂ) (x : ZMod N) :
    (∑ k : ZMod N, ZMod.stdAddChar (k * x) * ZMod.dft f k) = (N : ℂ) * f x := by
  have h := congrFun (ZMod.dft.symm_apply_apply f) x
  rw [ZMod.invDFT_apply, smul_eq_mul] at h
  exact (inv_mul_eq_iff_eq_mul₀ (NeZero.ne (N : ℂ))).mp h

/-- Fourier expansion of the oriented cyclic progression sum for any complex-valued function. -/
theorem dft_cyclic_threeAP_identity (f : ZMod N → ℂ) :
    (N : ℂ) * (∑ x : ZMod N, ∑ d : ZMod N, f x * f (x + d) * f (x + 2 * d)) =
      ∑ k : ZMod N, ZMod.dft f k ^ 2 * ZMod.dft f (-(2 * k)) := by
  calc
    _ = ∑ x : ZMod N, ∑ y : ZMod N, f x * f y * ((N : ℂ) * f (2 * y - x)) := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun d => ?_
      change (N : ℂ) * (f x * f (x + d) * f (x + 2 * d)) =
        f x * f (x + d) * ((N : ℂ) * f (2 * (x + d) - x))
      rw [show 2 * (x + d) - x = x + 2 * d by ring]
      ring
    _ = ∑ k : ZMod N, ∑ x : ZMod N, ∑ y : ZMod N,
        f x * f y * (ZMod.stdAddChar (k * (2 * y - x)) * ZMod.dft f k) := by
      simp only [← sum_dft_kernel, mul_sum]
      calc
        _ = ∑ x : ZMod N, ∑ k : ZMod N, ∑ y : ZMod N,
            f x * f y * (ZMod.stdAddChar (k * (2 * y - x)) * ZMod.dft f k) :=
          sum_congr rfl fun x _ => sum_comm
        _ = _ := sum_comm
    _ = _ := by
      refine sum_congr rfl fun k _ => ?_
      rw [pow_two]
      calc
        _ = (ZMod.dft f k * ZMod.dft f (-(2 * k))) * ZMod.dft f k := by
          nth_rw 2 [ZMod.dft_apply f k]
          rw [sum_mul, sum_mul]
          refine sum_congr rfl fun x _ => ?_
          rw [ZMod.dft_apply f (-(2 * k)), mul_sum, sum_mul]
          refine sum_congr rfl fun y _ => ?_
          rw [show k * (2 * y - x) = -(x * k) + -(y * -(2 * k)) by ring,
            AddChar.map_add_eq_mul]
          simp only [smul_eq_mul]
          ring
        _ = _ := by ring

/-- The oriented progression sum of the indicator is its finite progression count. -/
theorem indicator_cyclic_sum (A : Finset (ZMod N)) :
    (∑ x : ZMod N, ∑ d : ZMod N,
      indicator A x * indicator A (x + d) * indicator A (x + 2 * d)) =
      (cyclicThreeAPCount A : ℂ) := by
  rw [← Fintype.sum_prod_type (fun p : ZMod N × ZMod N =>
    indicator A p.1 * indicator A (p.1 + p.2) * indicator A (p.1 + 2 * p.2)),
    cyclicThreeAPCount, ← sum_boole]
  refine sum_congr rfl fun p _ => ?_
  by_cases h₁ : p.1 ∈ A <;> by_cases h₂ : p.1 + p.2 ∈ A <;>
    by_cases h₃ : p.1 + 2 * p.2 ∈ A <;> simp [indicator, h₁, h₂, h₃]

end APCyclicFourier

open scoped BigOperators
open Finset

namespace APIntegerFourier

variable {N : ℕ}

/-- The integer progression count, with each progression counted once at its positive gap. -/
def integerThreeAPCount (N : ℕ) (S : Finset ℕ) : ℕ :=
  ∑ x ∈ S, ((Icc 1 N).filter (fun d => x + d ∈ S ∧ x + 2 * d ∈ S)).card

end APIntegerFourier

open scoped BigOperators
open Finset

namespace APUnwrappedFourier

private theorem positiveTriple_of_midpoint {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 N)
    {a b c : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a < b) (hmid : a + c = 2 * b) :
    (a, b - a) ∈ APCyclicEmbedding.positiveTriples N S := by
  have hbN := (mem_Icc.mp (hS hb)).2
  have hadd : a + (b - a) = b := by omega
  have hend : a + 2 * (b - a) = c := by omega
  refine mem_filter.mpr ⟨mem_product.mpr ⟨ha, mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_, ?_⟩
  · change a + (b - a) ∈ S
    rwa [hadd]
  · change a + 2 * (b - a) ∈ S
    rwa [hend]

private def orientedPair {N M : ℕ} {S : Finset ℕ} :
    ↥S ⊕ (Bool × ↥(APCyclicEmbedding.positiveTriples N S)) → ZMod M × ZMod M
  | .inl a => (a.val, 0)
  | .inr (false, q) => (q.val.1, q.val.2)
  | .inr (true, q) => (↑(q.val.1 + 2 * q.val.2), -(q.val.2 : ZMod M))

private theorem exists_orientedPair {N M : ℕ} [NeZero M] {S : Finset ℕ}
    (hS : S ⊆ Icc 1 N) (hM : 2 * N < M) {p : ZMod M × ZMod M}
    (hp : p ∈ APCyclicEmbedding.cyclicTriples (S.image (fun x : ℕ => (x : ZMod M)))) :
    ∃ q : ↥S ⊕ (Bool × ↥(APCyclicEmbedding.positiveTriples N S)), orientedPair q = p := by
  obtain ⟨_, ha, hb, hc⟩ := mem_filter.mp hp
  obtain ⟨a, ha, ha'⟩ := mem_image.mp ha
  obtain ⟨b, hb, hb'⟩ := mem_image.mp hb
  obtain ⟨c, hc, hc'⟩ := mem_image.mp hc
  have haN := (mem_Icc.mp (hS ha)).2
  have hbN := (mem_Icc.mp (hS hb)).2
  have hcN := (mem_Icc.mp (hS hc)).2
  have hcast : ((a + c : ℕ) : ZMod M) = ((2 * b : ℕ) : ZMod M) := by
    push_cast
    rw [ha', hb', hc']
    ring
  have hmid := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (by omega : a + c < M),
    ZMod.val_natCast_of_lt (by omega : 2 * b < M)] at hmid
  have hgap : (b : ZMod M) - a = p.2 := by rw [ha', hb']; ring
  rcases lt_trichotomy a b with hab | hab | hab
  · let q : ↥(APCyclicEmbedding.positiveTriples N S) :=
      ⟨(a, b - a), positiveTriple_of_midpoint hS ha hb hc hab hmid⟩
    refine ⟨.inr (false, q), Prod.ext ha' ?_⟩
    change ((b - a : ℕ) : ZMod M) = p.2
    rwa [Nat.cast_sub hab.le]
  · refine ⟨.inl ⟨a, ha⟩, Prod.ext ha' ?_⟩
    change (0 : ZMod M) = p.2
    simpa only [hab, sub_self] using hgap
  · have hcb : c < b := by omega
    have hrev : c + a = 2 * b := by omega
    let q : ↥(APCyclicEmbedding.positiveTriples N S) :=
      ⟨(c, b - c), positiveTriple_of_midpoint hS hc hb ha hcb hrev⟩
    refine ⟨.inr (true, q), Prod.ext ?_ ?_⟩
    · change ((c + 2 * (b - c) : ℕ) : ZMod M) = p.1
      rw [show c + 2 * (b - c) = a by omega, ha']
    · change -((b - c : ℕ) : ZMod M) = p.2
      rw [Nat.cast_sub hcb.le, hb', hc']
      ring

/-- When `2 * N < M`, every cyclic progression in the image of `[1,N]` comes from an
integer progression or the diagonal. Each positive integer gap contributes two orientations. -/
theorem cyclicThreeAPCount_image_of_two_mul_lt {N M : ℕ} [NeZero M] (S : Finset ℕ)
    (hS : S ⊆ Icc 1 N) (hM : 2 * N < M) :
    APCyclicFourier.cyclicThreeAPCount (S.image (fun x : ℕ => (x : ZMod M))) =
      S.card + 2 * APIntegerFourier.integerThreeAPCount N S := by
  change (APCyclicEmbedding.cyclicTriples (S.image (fun x : ℕ => (x : ZMod M)))).card = _
  rw [show APIntegerFourier.integerThreeAPCount N S =
    (APCyclicEmbedding.positiveTriples N S).card from (APCyclicEmbedding.card_positiveTriples N S).symm]
  apply le_antisymm
  · classical
    let A := APCyclicEmbedding.cyclicTriples (S.image (fun x : ℕ => (x : ZMod M)))
    have hpre (p : ↥A) : ∃ q, orientedPair (N := N) (S := S) q = p.val :=
      exists_orientedPair hS hM p.property
    let f (p : ↥A) := (hpre p).choose
    have hf : Function.Injective f := by
      intro p q hpq
      apply Subtype.ext
      exact (hpre p).choose_spec.symm.trans
        ((congrArg (orientedPair (M := M)) hpq).trans (hpre q).choose_spec)
    simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool] using
      Fintype.card_le_of_injective f hf
  · have hNM : N ≤ M := by omega
    have hIcc : Icc 1 N ⊆ Icc 1 M := Icc_subset_Icc_right hNM
    have hsub : APCyclicEmbedding.positiveTriples N S ⊆ APCyclicEmbedding.positiveTriples M S := by
      intro p hp
      obtain ⟨hprod, hmid, hend⟩ := mem_filter.mp hp
      obtain ⟨hstart, hgap⟩ := mem_product.mp hprod
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hstart, hIcc hgap⟩, hmid, hend⟩
    have hcard := card_le_card hsub
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hcard) _).trans
      (APCyclicEmbedding.card_add_two_mul_positiveTriples_le_cyclicTriples (hS.trans hIcc))

/-- The cyclic count at modulus `2 * N + 1` is exactly the diagonal plus twice the
positive-gap integer count. -/
theorem cyclicThreeAPCount_image (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 N) :
    APCyclicFourier.cyclicThreeAPCount (S.image (fun x : ℕ => (x : ZMod (2 * N + 1)))) =
      S.card + 2 * APIntegerFourier.integerThreeAPCount N S :=
  cyclicThreeAPCount_image_of_two_mul_lt S hS (Nat.lt_succ_self _)

/-- The cubic Fourier sum at modulus `2 * N + 1`, with the signed frequency `-2*k`. -/
theorem dft_cubic_sum (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 N) :
    let f := APCyclicFourier.indicator (S.image (fun x : ℕ => (x : ZMod (2 * N + 1))))
    (∑ k : ZMod (2 * N + 1), ZMod.dft f k ^ 2 * ZMod.dft f (-(2 * k))) =
      (2 * (N : ℂ) + 1) * ((S.card : ℂ) + 2 * (APIntegerFourier.integerThreeAPCount N S : ℂ)) := by
  dsimp only
  rw [← APCyclicFourier.dft_cyclic_threeAP_identity, APCyclicFourier.indicator_cyclic_sum,
    cyclicThreeAPCount_image N S hS]
  push_cast
  rfl

/-- The real part of the signed cubic Fourier sum recovers the integer count and its diagonal. -/
theorem re_dft_cubic_sum (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 N) :
    let f := APCyclicFourier.indicator (S.image (fun x : ℕ => (x : ZMod (2 * N + 1))))
    (∑ k : ZMod (2 * N + 1), ZMod.dft f k ^ 2 * ZMod.dft f (-(2 * k))).re =
      (2 * (N : ℝ) + 1) * ((S.card : ℝ) + 2 * (APIntegerFourier.integerThreeAPCount N S : ℝ)) := by
  have h := congrArg Complex.re (dft_cubic_sum N S hS)
  simpa using h

end APUnwrappedFourier

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H2_R1_H2_R2_H2_R1.H1 := APUnwrappedFourier.re_dft_cubic_sum
