import OMAReductions.R_oeis_a269363_R2_H1_R1

-- Step oeis-a269363.R2.H1.R1.H2: hypothesis H2 of reduction oeis-a269363.R2.H1.R1
-- Credit: @para1lel

open OMA.S_oeis_a269363

namespace SparseRatio

/-
For n ≡ 3 or 5 modulo 6 the differences (n+4)x − ny obtained from
Fibbinary x,y are invariant under a permutation of an interval of integers.
Appending binary digits gives one direction of invariance. Finiteness gives
the other direction, which lets us add 1 to any small difference. Starting
at 0, we reach ⌊n/16⌋, then −(n % 16), and finally −1. Appending 01 to
both integers now gives a representation of (n+4)/n as a ratio.
-/

private lemma twice {x : ℕ} (hx : IsFibbinary x) : IsFibbinary (2*x) := by
  intro i
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ i =>
    rw [Nat.testBit_succ, Nat.testBit_succ _ (i+1), Nat.mul_div_cancel_left x (by decide : 0 < 2)]
    exact hx i

private lemma append01 {x : ℕ} (hx : IsFibbinary x) : IsFibbinary (4*x+1) := by
  intro i
  have e : (4*x+1)/2 = 2*x := by omega
  cases i with
  | zero => simp [Nat.testBit_succ, e, Nat.testBit_zero]
  | succ i =>
    rw [Nat.testBit_succ, Nat.testBit_succ _ (i+1), e]
    exact twice hx i

private def Reach (n z : ℤ) : Prop :=
  ∃ x y : ℕ, IsFibbinary x ∧ IsFibbinary y ∧ (n+4)*x - n*y = z

private lemma digits {n z : ℤ} (h : Reach n z) :
    Reach n (2*z) ∧ Reach n (4*z+n+4) ∧ Reach n (4*z-n) ∧ Reach n (4*z+4) := by
  obtain ⟨x,y,hx,hy,rfl⟩ := h
  have x4 : IsFibbinary (4*x) := by simpa [← mul_assoc] using twice (twice hx)
  have y4 : IsFibbinary (4*y) := by simpa [← mul_assoc] using twice (twice hy)
  refine ⟨⟨2*x,2*y,twice hx,twice hy,?_⟩,⟨4*x+1,4*y,append01 hx,y4,?_⟩,
    ⟨4*x,4*y+1,x4,append01 hy,?_⟩,⟨4*x+1,4*y+1,append01 hx,append01 hy,?_⟩⟩ <;>
    push_cast <;> ring

private def step (n z : ℤ) : ℤ :=
  if 6*z < -(n+4) then 4*z+n+4 else if 6*z > n then 4*z-n else 2*z

private def band (n z : ℤ) : Prop := -(n+4) ≤ 3*z ∧ 3*z ≤ n

private lemma stay {n z : ℤ} (hn : n % 6 = 3 ∨ n % 6 = 5) (hz : band n z) :
    band n (step n z) := by
  unfold step
  unfold band at *
  split_ifs <;> omega

private lemma step_inj {n : ℤ} (hn : n % 6 = 3 ∨ n % 6 = 5) :
    Function.Injective (step n) := by
  intro a b e
  unfold step at e
  split_ifs at e <;> omega

private lemma back {n z : ℤ} (hn : n % 6 = 3 ∨ n % 6 = 5) (hz : band n z)
    (h : Reach n (step n z)) : Reach n z := by
  let S := {x : ℤ | band n x ∧ Reach n x}
  have fin : S.Finite := (Set.finite_Icc (-(n+4)) n).subset (by
    intro x hx
    have h' := hx.1
    unfold band at h'
    exact ⟨by omega, by omega⟩)
  letI : Finite S := fin.to_subtype
  let f : S → S := fun x => ⟨step n x.val, stay hn x.property.1, by
    obtain ⟨a,b,c,_⟩ := digits x.property.2
    unfold step
    split_ifs <;> assumption⟩
  have hf : Function.Injective f := fun _ _ e =>
    Subtype.ext (step_inj hn (congrArg Subtype.val e))
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective hf ⟨step n z,stay hn hz,h⟩
  have eq : x.val = z := step_inj hn (congrArg Subtype.val hx)
  rw [← eq]
  exact x.property.2

private lemma inc {n z : ℤ} (hn : n % 6 = 3 ∨ n % 6 = 5) (hn' : 0 ≤ n)
    (hz : -(n+4) ≤ 12*(z+1)) (hz' : 12*(z+1) ≤ n) (h : Reach n z) : Reach n (z+1) := by
  apply back hn (by unfold band; omega)
  rw [show step n (z+1) = 2*(z+1) by unfold step; split_ifs <;> omega]
  apply back hn (by unfold band; omega)
  rw [show step n (2*(z+1)) = 4*z+4 by unfold step; split_ifs <;> omega]
  exact (digits h).2.2.2

private lemma climb {n a b : ℤ} (hn : n % 6 = 3 ∨ n % 6 = 5) (hn' : 0 ≤ n)
    (ha : -(n+4) ≤ 12*(a+1)) (hb : 12*b ≤ n) (hab : a ≤ b) (h : Reach n a) :
    Reach n b := by
  induction b, hab using Int.le_induction with
  | base => exact h
  | succ b hle ih => exact inc hn hn' (by omega) hb (ih (by omega))

private lemma minus_one {n : ℤ} (hn : n % 6 = 3 ∨ n % 6 = 5) (lo : 164 ≤ n) :
    Reach n (-1) := by
  have zero : Reach n 0 := by
    have e : IsFibbinary 0 := by intro i; simp
    exact ⟨0,0,e,e,by simp⟩
  have t : Reach n (n/16) := climb hn (by omega) (by omega) (by omega) (by omega) zero
  have neg := (digits (digits (digits t).1).1).2.2.1
  exact climb hn (by omega) (by omega) (by omega) (by omega) neg

private def IsDigit (a : ℕ) : Prop := a%4 = 1 ∧ IsFibbinary a

private def Ratio (n : ℕ) : Prop :=
  ∃ x y, IsDigit x ∧ IsDigit y ∧ (n+4)*x = n*y

private lemma large {n : ℕ} (hn : n % 6 = 3 ∨ n % 6 = 5) (lo : 164 ≤ n) : Ratio n := by
  obtain ⟨x,y,hx,hy,e⟩ := minus_one (n := (n:ℤ)) (by omega) (by omega)
  refine ⟨4*x+1,4*y+1,⟨by omega,append01 hx⟩,⟨by omega,append01 hy⟩,?_⟩
  zify
  push_cast
  linear_combination 4*e

private def checkDigit (x : ℕ) : Prop :=
  x%4 = 1 ∧ x < 2^21 ∧ ∀ i : Fin 21,
    ¬ (x.testBit i.val = true ∧ x.testBit (i.val+1) = true)

private instance (x : ℕ) : Decidable (checkDigit x) := by unfold checkDigit; infer_instance

private lemma checked {x : ℕ} (h : checkDigit x) : IsDigit x := by
  refine ⟨h.1, fun i => ?_⟩
  by_cases hi : i < 21
  · exact h.2.2 ⟨i,hi⟩
  · have e : x < 2^i := lt_of_lt_of_le h.2.1
      (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_eq_false_of_lt e]

-- Multipliers for n = 15,17,21,23,...,159,161, in that order.
private def multiplier (n : ℕ) : ℕ :=
  ([71, 1, 13, 3, 11, 5, 1, 119, 15, 13, 53, 187, 1491, 45, 9, 4463, 279,
    1, 1, 495, 111, 57, 1, 51, 3, 29, 5749, 11, 343, 13, 25, 79, 187, 145,
    45, 355, 43, 21, 1, 259, 19, 249, 121, 231, 7, 141, 861, 15, 1675, 1] : List ℕ).getD ((n-15+1)/3) 0

private lemma ratio {n : ℕ} (h : n%6 = 3 ∨ n%6 = 5) (lo : 15 ≤ n) : Ratio n := by
  by_cases hn : 164 ≤ n
  · exact large h hn
  have cert : ∀ j : Fin 164, 15 ≤ j.val → (j.val%6 = 3 ∨ j.val%6 = 5) →
      let t := multiplier j.val
      checkDigit (j.val*t) ∧ checkDigit ((j.val+4)*t) := by decide +kernel
  obtain ⟨x,y⟩ := cert ⟨n,by omega⟩ lo h
  exact ⟨n*multiplier n,(n+4)*multiplier n,checked x,checked y,by ring⟩

private def Good (n : ℕ) : Prop :=
  ∃ L R : List ℕ, (∀ a ∈ L, IsDigit a) ∧ (∀ a ∈ R, IsDigit a) ∧
    (n*L.prod = R.prod ∨ n*L.prod = 3*R.prod)

private lemma cons {a : ℕ} {L : List ℕ} (ha : IsDigit a) (h : ∀ x ∈ L, IsDigit x) :
    ∀ x ∈ a :: L, IsDigit x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact ha
  · exact h x hx

private lemma times_three {n : ℕ} (g : Good n) : Good (3*n) := by
  obtain ⟨l,r,hl,hr,h|h⟩ := g
  · exact ⟨l,r,hl,hr,.inr (by rw [mul_assoc, h])⟩
  · refine ⟨l,9::r,hl,cons (checked (by decide)) hr,.inl ?_⟩
    rw [mul_assoc, h, List.prod_cons]
    ring

private lemma transport {n m a b : ℕ} (g : Good m) (ha : IsDigit a) (hb : IsDigit b)
    (h : n*a = m*b) : Good n := by
  obtain ⟨l,r,hl,hr,e⟩ := g
  refine ⟨a::l,b::r,cons ha hl,cons hb hr,?_⟩
  rw [List.prod_cons, List.prod_cons, ← mul_assoc, h, mul_right_comm]
  rcases e with e|e
  · exact .inl (by rw [e,mul_comm])
  · exact .inr (by rw [e,mul_assoc,mul_comm r.prod])

private lemma start {n : ℕ} (h : n%2 = 1) (lo : n ≤ 17) : Good n := by
  have one : Good 1 := ⟨[],[],by simp,by simp,.inl rfl⟩
  have three := times_three one
  have five : Good 5 := transport (a := 1) (b := 5) one (checked (by decide))
    (checked (by decide)) rfl
  have cases : n=1 ∨ n=3 ∨ n=5 ∨ n=7 ∨ n=9 ∨ n=11 ∨ n=13 ∨ n=15 ∨ n=17 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact one
  · exact three
  · exact five
  · exact transport (a := 9) (b := 21) three (checked (by decide)) (checked (by decide)) rfl
  · exact times_three three
  · exact transport (a := 9) (b := 33) three (checked (by decide)) (checked (by decide)) rfl
  · exact transport (a := 5) (b := 65) one (checked (by decide)) (checked (by decide)) rfl
  · exact times_three five
  · exact transport (a := 1) (b := 17) one (checked (by decide)) (checked (by decide)) rfl

-- One of n−4, n and n+4 is three times a smaller odd integer.
private lemma odd_good (n : ℕ) (h : n%2 = 1) : Good n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n ≤ 17
    · exact start h h0
    have descend (m : ℕ) (hm : m%6 = 3) (b : m ≤ n+4) : Good m := by
      obtain ⟨k,hk⟩ : 3 ∣ m := by omega
      rw [hk]
      exact times_three (ih k (by omega) (by omega))
    have cases : n%6 = 1 ∨ n%6 = 3 ∨ n%6 = 5 := by omega
    rcases cases with a|a|a
    · obtain ⟨x,y,hx,hy,e⟩ := ratio (n := n-4) (.inl (by omega)) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at e
      exact transport (descend (n-4) (by omega) (by omega)) hx hy e
    · exact descend n a (by omega)
    · obtain ⟨x,y,hx,hy,e⟩ := ratio (.inr a) (by omega)
      exact transport (descend (n+4) (by omega) (by omega)) hy hx e.symm

end SparseRatio

theorem OMA.solution : OMA.R_oeis_a269363_R2_H1_R1.H2 := by
  intro p hp h
  exact SparseRatio.odd_good p (hp.mod_two_eq_one_iff_ne_two.mpr h)

