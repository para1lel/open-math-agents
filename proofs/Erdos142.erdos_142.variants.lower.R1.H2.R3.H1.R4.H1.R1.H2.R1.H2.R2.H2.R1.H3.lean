import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H2_R1_H2_R2_H2_R1
import Mathlib

-- Credit: @para1lel

namespace APFiberIncrement
open Finset

def Good (N : ℕ) (S : Finset ℕ) (F : ℝ) : Prop := ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
  (∀ j ∈ Icc 1 M, a+d*j ∈ Icc 1 N) ∧ (N : ℝ)/F ≤ M ∧
  ⌈(3/2 : ℝ)*((S.card : ℝ)/N)*M⌉₊ ≤ ((Icc 1 M).filter fun j => a+d*j ∈ S).card

def fiber (S : Finset ℕ) (q r : ℕ) := S.filter fun x => x%q=r

/-- A progression starting with index one drops at most its residue representative. -/
theorem counts {N q r : ℕ} {S : Finset ℕ} (hs : S ⊆ Icc 1 N) (hq : 0 < q) :
    (fiber S q r).card ≤ 1 + ((Icc 1 ((N-r)/q)).filter fun j => r+q*j ∈ S).card := by
  classical
  let U := fiber S q r
  have hc : U.card ≤ (U.erase r).card + 1 := by
    by_cases h : r ∈ U
    · rw [card_erase_add_one h]
    · simp [erase_eq_of_notMem h]
  have inj := @card_le_card_of_injOn ℕ ℕ (U.erase r) ((Icc 1 ((N-r)/q)).filter fun j => r+q*j ∈ S) (fun x => x/q)
  have hb : (U.erase r).card ≤ ((Icc 1 ((N-r)/q)).filter fun j => r+q*j ∈ S).card := by
    apply inj
    · intro x hx
      obtain ⟨hn,hu⟩ := mem_erase.mp hx
      obtain ⟨hS,hmod⟩ := mem_filter.mp hu
      have eqn := Nat.mod_add_div x q
      rw [hmod] at eqn
      have hN := (mem_Icc.mp (hs hS)).2
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le hq).mpr ?_⟩,eqn.symm ▸ hS⟩
      · change 1 ≤ x/q
        apply Nat.one_le_iff_ne_zero.mpr
        intro hz
        simp [hz] at eqn
        exact hn eqn.symm
      · change (x/q)*q ≤ N-r
        rw [Nat.mul_comm]; omega
    · intro x hx y hy he
      have hx' := (mem_filter.mp (mem_erase.mp hx).2).2
      have hy' := (mem_filter.mp (mem_erase.mp hy).2).2
      have ex := Nat.mod_add_div x q
      have ey := Nat.mod_add_div y q
      change x/q = y/q at he
      rw [hx',he] at ex
      rw [hy'] at ey
      exact ex.symm.trans ey
  change U.card ≤ _
  omega

theorem of_fiber {N q r : ℕ} {S : Finset ℕ} {F : ℝ} (hN : 0<N) (hs : S ⊆ Icc 1 N)
    (hq : 0<q) (hpos : 1 ≤ (N-r)/q) (hreal : (N:ℝ)/F ≤ (((N-r)/q : ℕ):ℝ))
    (hd : 3*S.card*((N-r)/q) ≤ 2*N*((fiber S q r).card-1)) : Good N S F := by
  let M := (N-r)/q
  refine ⟨r,q,M,hq,hpos,?_,hreal,?_⟩
  · intro j hj
    obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
    have hu := (Nat.le_div_iff_mul_le hq).mp hj'
    rw [Nat.mul_comm] at hu
    have hv : 0<q*j := Nat.mul_pos hq hj
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · have hc := counts (r:=r) hs hq
    have hb : (fiber S q r).card-1 ≤ ((Icc 1 M).filter fun j => r+q*j ∈ S).card := by dsimp [M]; omega
    have hn := hd.trans (Nat.mul_le_mul_left (2*N) hb)
    have hp : (0:ℝ)<N := by exact_mod_cast hN
    change ⌈(3/2:ℝ)*(S.card/N)*(M:ℝ)⌉₊ ≤ _
    apply Nat.ceil_le.mpr
    have hb' : (3:ℝ)*S.card*M ≤ 2*N*(((Icc 1 M).filter fun j => r+q*j ∈ S).card:ℝ) := by exact_mod_cast hn
    field_simp
    nlinarith
end APFiberIncrement

namespace APProjectedCount
open Finset APFiberIncrement

/-- Without a long increment, every residue count stays below its ceiling budget. -/
theorem fiber_cap {S : Finset ℕ} {N q : ℕ} {F : ℝ} (hN : 4*q ≤ N) (hq : 0<q) (hs : S ⊆ Icc 1 N)
    (hF : (2*q:ℕ) ≤ F) (hbad : ¬ Good N S F) {r : ℕ} (hr : r<q) :
    (fiber S q r).card ≤ (3*S.card+2*q-1)/(2*q) := by
  by_contra! hk
  let M := (N-r)/q
  have h := Nat.mod_add_div (N-r) q
  have hmod := Nat.mod_lt (N-r) hq
  have hu : q*M ≤ N := by dsimp [M]; omega
  have hlo : N ≤ (2*q)*M := by dsimp [M]; rw [Nat.mul_assoc]; omega
  have hpos : 1 ≤ M := Nat.div_pos (by omega) hq
  have hfpos : (0:ℝ)<F := lt_of_lt_of_le (by exact_mod_cast (by omega : 0<2*q)) hF
  apply hbad
  apply of_fiber (q:=q) (r:=r) (by omega) hs hq hpos
  · apply (div_le_iff₀ hfpos).mpr
    have hu' : (N:ℝ) ≤ ((2*q:ℕ):ℝ)*(M:ℝ) := by exact_mod_cast hlo
    exact hu'.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hF (show (0:ℝ)≤M by positivity))
  · change (3*S.card+2*q-1)/(2*q) < (fiber S q r).card at hk
    have hd := Nat.mod_add_div (3*S.card+2*q-1) (2*q)
    have hrm := Nat.mod_lt (3*S.card+2*q-1) (by omega : 0<2*q)
    have hx : 3*S.card ≤ (2*q)*((3*S.card+2*q-1)/(2*q)) := by omega
    have hz : (3*S.card+2*q-1)/(2*q) ≤ (fiber S q r).card-1 := by omega
    calc
      _ ≤ ((2*q)*((3*S.card+2*q-1)/(2*q)))*M := Nat.mul_le_mul_right _ hx
      _ = 2*(q*M)*((3*S.card+2*q-1)/(2*q)) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hu) hz

end APProjectedCount

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H2_R1_H2_R2_H2_R1.H3 := by
  intro N S F hs hbad q r hq hr hN hF
  exact APProjectedCount.fiber_cap hN hq hs hF hbad hr
