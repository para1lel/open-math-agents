import OMAStatements.S_oeis_a236397
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic

namespace OMA.R_oeis_a236397_R1

open OMA.S_oeis_a236397
open scoped BigOperators

private theorem noTwoOnes : ∀ a b c : ZMod 3, a + b + c = 0 →
    ¬ ((a = 1 ∧ b = 1 ∧ c ≠ 1) ∨ (a = 1 ∧ b ≠ 1 ∧ c = 1) ∨
      (a ≠ 1 ∧ b = 1 ∧ c = 1)) := by decide

private theorem equalDigits : ∀ a b c : ZMod 3, a + b + c = 0 →
    (a = 1 ↔ b = 1) → (b = 1 ↔ c = 1) → a = b ∧ b = c := by decide

private theorem tripleLifts : ∀ a b c : ZMod 2,
    ¬ ((a = 1 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 1) ∨
      (a = 0 ∧ b = 1 ∧ c = 1)) →
    ∃ x y z : ZMod 3, (if x = 1 then 1 else 0) = a ∧ (if y = 1 then 1 else 0) = b ∧
      (if z = 1 then 1 else 0) = c ∧ x + y + z = 0 := by decide

private theorem sameProjection : ∀ a b : ZMod 3,
    ((if a = 1 then 1 else 0 : ZMod 2) = (if b = 1 then 1 else 0 : ZMod 2)) ↔
      (a = 1 ↔ b = 1) := by decide

private theorem projectionOne : ∀ a : ZMod 3,
    (if a = 1 then 1 else 0 : ZMod 2) = 1 ↔ a = 1 := by decide

private theorem projectionZero : ∀ a : ZMod 3,
    (if a = 1 then 1 else 0 : ZMod 2) = 0 ↔ a ≠ 1 := by decide

section

variable {n : ℕ}
variable (project : F3Vec n → F2Vec n)
variable (project_apply : ∀ x i, project x i = if x i = 1 then 1 else 0)
include project_apply

private theorem fiber_card (p : F2Vec n) :
    (Finset.univ.filter fun x => project x = p).card = weight p := by
  let choices (i : Fin n) : Finset (ZMod 3) := if p i = 0 then {0, 2} else {1}
  have same : (Finset.univ.filter fun x => project x = p) = Fintype.piFinset choices := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, funext_iff]
    apply forall_congr'
    intro i
    rw [project_apply]
    exact (by decide : ∀ (a : ZMod 3) (b : ZMod 2),
      (if a = 1 then 1 else 0) = b ↔ a ∈ (if b = 0 then {0, 2} else {1} : Finset (ZMod 3)))
        (x i) (p i)
  rw [same, Fintype.card_piFinset, weight]
  have hc (i : Fin n) : (choices i).card = if p i = 0 then 2 else 1 := by
    by_cases h : p i = 0
    · simpa [choices, h] using (by decide : ({(0 : ZMod 3), 2} : Finset (ZMod 3)).card = 2)
    · simp [choices, h]
  simp only [hc]
  rw [Finset.prod_ite]
  simp

private theorem lift_card (S : Finset (F2Vec n)) :
    (Finset.univ.filter fun x => project x ∈ S).card = S.sum weight := by
  let fiber (p : F2Vec n) := Finset.univ.filter fun x => project x = p
  have fibers : (Finset.univ.filter fun x => project x ∈ S) = S.biUnion fiber := by
    ext x
    simp [fiber]
  rw [fibers, Finset.card_biUnion (t := fiber)]
  · exact Finset.sum_congr rfl fun p _ => fiber_card project project_apply p
  · intro p _ q _ hpq
    apply Finset.disjoint_left.mpr
    intro x hp hq
    exact hpq ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2)

private theorem lift_cap_iff (S : Finset (F2Vec n)) :
    IsCapSet (Finset.univ.filter fun x => project x ∈ S) ↔ IsSunflowerFree S := by
  have mem_lift {x : F3Vec n} : (x ∈ Finset.univ.filter fun y => project y ∈ S) ↔
      project x ∈ S := by simp
  constructor
  · intro cap p hp q hq r hr hneq
    by_contra h
    have witnesses := fun i : Fin n => tripleLifts (p i) (q i) (r i) (fun hi => h ⟨i, hi⟩)
    choose x y z hx hy hz hsum using witnesses
    have px : project x = p := funext fun i => (project_apply x i).trans (hx i)
    have py : project y = q := funext fun i => (project_apply y i).trans (hy i)
    have pz : project z = r := funext fun i => (project_apply z i).trans (hz i)
    refine cap x (mem_lift.mpr (px ▸ hp)) y (mem_lift.mpr (py ▸ hq)) z
      (mem_lift.mpr (pz ▸ hr)) (fun ⟨hxy, hyz⟩ => hneq ⟨?_, ?_⟩) (funext hsum)
    · rw [← px, ← py, hxy]
    · rw [← py, ← pz, hyz]
  · intro sunflower x hx y hy z hz hneq hsum
    have hzero (i : Fin n) : x i + y i + z i = 0 := congrFun hsum i
    have hp : project x = project y ∧ project y = project z := by
      by_contra hp
      obtain ⟨i, hi⟩ := sunflower _ (mem_lift.mp hx) _ (mem_lift.mp hy) _ (mem_lift.mp hz) hp
      simp only [project_apply, projectionOne, projectionZero] at hi
      exact noTwoOnes (x i) (y i) (z i) (hzero i) hi
    have heq (i : Fin n) : x i = y i ∧ y i = z i := by
      have hxy := congrFun hp.1 i
      have hyz := congrFun hp.2 i
      simp only [project_apply, sameProjection] at hxy hyz
      exact equalDigits (x i) (y i) (z i) (hzero i) hxy hyz
    exact hneq ⟨funext fun i => (heq i).1, funext fun i => (heq i).2⟩

end

private theorem weight_le_max {n : ℕ} {S : Finset (F2Vec n)} (hS : IsSunflowerFree S) :
    S.sum weight ≤ maxSunflowerWeight n := by
  classical
  unfold maxSunflowerWeight
  exact Finset.le_sup (f := fun T : Finset (F2Vec n) => T.sum weight) (b := S)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hS⟩)

/-- For each base cap set, build one of at least twice the size in one extra
coordinate, closed under independently exchanging the digits 0 and 2. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → ∀ C : Finset (F3Vec n), IsCapSet C →
    ∃ D : Finset (F3Vec (n + 1)), IsCapSet D ∧
      (∀ x ∈ D, ∀ y, (∀ i, x i = 1 ↔ y i = 1) → y ∈ D) ∧ 2 * C.card ≤ D.card

/-- Bound the size of cap sets with this symmetry in odd dimension by twice
the ordinary cap-set maximum in the preceding dimension. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → ∀ D : Finset (F3Vec (n + 1)), IsCapSet D →
    (∀ x ∈ D, ∀ y, (∀ i, x i = 1 ↔ y i = 1) → y ∈ D) → D.card ≤ 2 * maxCapSetSize n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236397.main := by
  classical
  intro lower upper n hn
  let project (x : F3Vec (n + 1)) (i : Fin (n + 1)) : ZMod 2 := if x i = 1 then 1 else 0
  have project_apply (x i) : project x i = if x i = 1 then 1 else 0 := rfl
  apply le_antisymm
  · unfold maxSunflowerWeight
    apply Finset.sup_le
    intro S hS
    rw [← lift_card project project_apply S]
    let D := Finset.univ.filter fun x => project x ∈ S
    have cap : IsCapSet D := (lift_cap_iff project project_apply S).mpr (Finset.mem_filter.mp hS).2
    apply upper n hn D cap
    intro x hx y hxy
    have peq : project x = project y := funext fun i => (sameProjection (x i) (y i)).mpr (hxy i)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, peq ▸ (Finset.mem_filter.mp hx).2⟩
  · have bound : maxCapSetSize n ≤ maxSunflowerWeight (n + 1) / 2 := by
      unfold maxCapSetSize
      apply Finset.sup_le
      intro C hC
      obtain ⟨D, cap, closed, size⟩ := lower n hn C (Finset.mem_filter.mp hC).2
      let S := D.image project
      have lift_eq : (Finset.univ.filter fun x => project x ∈ S) = D := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_image]
        refine ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
        rintro ⟨y, hy, heq⟩
        exact closed y hy x fun i => (sameProjection (y i) (x i)).mp (congrFun heq i)
      have free := (lift_cap_iff project project_apply S).mp (lift_eq.symm ▸ cap)
      have weighted := weight_le_max free
      rw [← lift_card project project_apply S, lift_eq] at weighted
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by
        rw [Nat.mul_comm]
        exact size.trans weighted)
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp bound

end OMA.R_oeis_a236397_R1
