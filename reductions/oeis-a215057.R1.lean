import OMAStatements.S_oeis_a215057

/-!
Source: https://oeis.org/A215057
Credit: @coolab342

For odd primes the roots of `X^64 + 1` are exactly the units of order 128.
Thus their number is 64 for primes equal to one modulo 128 and zero for
other odd primes. The prime two contributes one root. This evaluates the
local factors in the Bateman–Horn prediction and separates the numerical
certification of its constant from the prime-value asymptotic.
-/

namespace OMA.R_oeis_a215057_R1

open Filter OMA.S_oeis_a215057
open scoped Topology

private theorem order_root {p : ℕ} [Fact p.Prime] (hp₂ : p ≠ 2) (u : (ZMod p)ˣ) :
    (u : ZMod p) ^ 64 + 1 = 0 ↔ orderOf u = 128 := by
  have hp : p.Prime := Fact.out
  have ht : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hp.two_le
    omega
  have hneg : (-1 : ZMod p) ≠ 1 := by
    intro h
    apply ht
    linear_combination -h
  constructor
  · intro hu
    have hu' : (u : ZMod p) ^ 64 = -1 := eq_neg_of_add_eq_zero_left hu
    have h64 : ¬u ^ 64 = 1 := by
      intro h
      have h' := congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) h
      exact hneg (hu'.symm.trans (by simpa using h'))
    have h128 : u ^ 128 = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one, show 128 = 64 * 2 by decide, pow_mul, hu']
      norm_num
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime_pow (p := 2) (n := 6) h64 h128
  · intro hu
    have h64 : (u : ZMod p) ^ 64 ≠ 1 := by
      intro h
      have h' : u ^ 64 = 1 := Units.ext (by simpa using h)
      have hd := orderOf_dvd_of_pow_eq_one h'
      rw [hu] at hd
      exact (by decide : ¬128 ∣ 64) hd
    have h128 : (u : ZMod p) ^ 128 = 1 := by
      have h := pow_orderOf_eq_one u
      rw [hu] at h
      simpa using congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) h
    have hs : ((u : ZMod p) ^ 64) ^ 2 = 1 := by rwa [← pow_mul]
    rw [(sq_eq_one_iff.mp hs).resolve_left h64, neg_add_cancel]

private theorem root_count (p : ℕ) [Fact p.Prime] :
    ((Finset.univ : Finset (ZMod p)).filter fun x => x ^ 64 + 1 = 0).card =
      if p = 2 then 1 else if p % 128 = 1 then 64 else 0 := by
  have hp : p.Prime := Fact.out
  by_cases hp₂ : p = 2
  · have htwo : ((Finset.univ : Finset (ZMod 2)).filter fun x => x ^ 64 + 1 = 0).card = 1 := by decide
    subst p
    simpa using htwo
  simp only [if_neg hp₂]
  let : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
  have hcard : ((Finset.univ : Finset (ZMod p)).filter fun x => x ^ 64 + 1 = 0).card =
      ((Finset.univ : Finset (ZMod p)ˣ).filter fun u => orderOf u = 128).card := by
    symm
    refine Finset.card_bij (fun u _ => (u : ZMod p)) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact (order_root hp₂ u).2 hu
    · exact fun _ _ _ _ h => Units.ext h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hx' : x ≠ 0 := by
        rintro rfl
        norm_num at hx
      let u := Units.mk0 x hx'
      exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, (order_root hp₂ u).1 hx⟩, rfl⟩
  rw [hcard]
  have hequiv : 128 ∣ Fintype.card (ZMod p)ˣ ↔ p % 128 = 1 := by
    rw [ZMod.card_units]
    have hp₁ := hp.one_lt
    constructor
    · rintro ⟨j, hj⟩
      omega
    · intro h
      exact ⟨p / 128, by omega⟩
  split_ifs with h
  · rw [IsCyclic.card_orderOf_eq_totient (hequiv.2 h)]
    decide
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.2
    intro u hu
    have he := (Finset.mem_filter.1 hu).2
    have hd : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
    rw [he] at hd
    exact h (hequiv.1 hd)

private theorem residue_count (p : ℕ) [Fact p.Prime] :
    ((Finset.range p).filter fun x : ℕ => (x : ZMod p) ^ 64 + 1 = 0).card =
      ((Finset.univ : Finset (ZMod p)).filter fun x => x ^ 64 + 1 = 0).card := by
  refine Finset.card_bij (fun x _ => (x : ZMod p)) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩
  · intro x hx y hy h
    have hx' := Finset.mem_range.1 (Finset.mem_filter.1 hx).1
    have hy' := Finset.mem_range.1 (Finset.mem_filter.1 hy).1
    simpa only [ZMod.val_natCast_of_lt hx', ZMod.val_natCast_of_lt hy'] using congrArg ZMod.val h
  · intro z hz
    refine ⟨z.val, Finset.mem_filter.2 ⟨Finset.mem_range.2 (ZMod.val_lt z), ?_⟩, ZMod.natCast_zmod_val z⟩
    simpa only [ZMod.natCast_zmod_val z] using (Finset.mem_filter.1 hz).2

private theorem factor_products (m : ℕ) :
    (∏ p ∈ (Finset.range m).filter Nat.Prime,
      (1 - (((Finset.range p).filter fun x : ℕ => (x : ZMod p) ^ 64 + 1 = 0).card : ℝ) / p) /
        (1 - 1 / (p : ℝ))) =
    ∏ p ∈ (Finset.range m).filter Nat.Prime,
      (1 - ((if p = 2 then 1 else if p % 128 = 1 then 64 else 0 : ℕ) : ℝ) / p) /
        (1 - 1 / (p : ℝ)) := by
  apply Finset.prod_congr rfl
  intro p hp
  let : Fact p.Prime := ⟨(Finset.mem_filter.1 hp).2⟩
  rw [residue_count p, root_count p]

/-- The Bateman–Horn asymptotic for `X^64 + 1` at arbitrary integer cutoffs,
using the ordered Euler product from its local root counts. -/
def H1 : Prop := ∀ S : ℝ,
  Tendsto (fun m : ℕ => ∏ p ∈ (Finset.range m).filter Nat.Prime,
    (1 - (((Finset.range p).filter fun x : ℕ => (x : ZMod p) ^ 64 + 1 = 0).card : ℝ) / p) /
      (1 - 1 / (p : ℝ))) atTop (𝓝 S) →
  Tendsto (fun x : ℕ =>
    (((Finset.Icc 2 (x - 1)).filter (fun b => (1 + b ^ 64).Prime)).card : ℝ) / li x)
    atTop (𝓝 (S / 64))

/-- The numerical certification for the ordered product after evaluating
each local root count. -/
def H2 : Prop := ∃ S : ℝ,
  Tendsto (fun m : ℕ => ∏ p ∈ (Finset.range m).filter Nat.Prime,
    (1 - ((if p = 2 then 1 else if p % 128 = 1 then 64 else 0 : ℕ) : ℝ) / p) /
      (1 - 1 / (p : ℝ))) atTop (𝓝 S) ∧
  |S / 64 - 616053 / 10 ^ 7| ≤ 1 / 10 ^ 7

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a215057.main := by
  intro h₁ ⟨S, h₂, hnum⟩
  have hprod := h₂.congr (fun m => (factor_products m).symm)
  refine ⟨S / 64, hnum, ?_⟩
  have hpow : Tendsto (fun n : ℕ => (10 : ℕ) ^ n) atTop atTop :=
    (strictMono_nat_of_lt_succ (fun n => Nat.pow_lt_pow_right (by decide : 1 < 10) (Nat.lt_succ_self n))).tendsto_atTop
  simpa only [Function.comp_def, Nat.cast_pow, Nat.cast_ofNat, a] using (h₁ S hprod).comp hpow

end OMA.R_oeis_a215057_R1
