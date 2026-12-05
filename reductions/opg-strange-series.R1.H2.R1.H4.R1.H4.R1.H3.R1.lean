import OMAReductions.R_opg_strange_series_R1_H2_R1_H4_R1_H4_R1

-- Reduction opg-strange-series.R1.H2.R1.H4.R1.H4.R1.H3.R1 of step opg-strange-series.R1.H2.R1.H4.R1.H4.R1.H3
-- Credit: @para1lel

namespace OMA.R_opg_strange_series_R1_H2_R1_H4_R1_H4_R1_H3_R1

open OMA.S_opg_strange_series

/-- The eighteen accelerated steps produce an affine ternary progression. A single rounding
formula recovers the original seed from its endpoint and stride. -/
def H1 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3*v+1)/2
  ∀ r q : ℕ, 7167 ≤ r → r < 262144 → r % 1024 = 1023 →
    r ∉ ([25599,52223,58367,91135,104447,107519,156671,209919,222207] : List ℕ) →
    let a := T^[18] r
    let b := T^[18] (r+262144) - a
    let y := a+b*q
    a < b ∧ (∃ p, f^[p] (r+262144*q) = y) ∧ (524288*y+b)/(2*b) = r+262144*q+1

/-- A rounded multiplicative contraction on the resulting progressions of odd stride. -/
def H2 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3*v+1)/2
  ∀ r y : ℕ, 7167 ≤ r → r < 262144 → r % 1024 = 1023 →
    r ∉ ([25599,52223,58367,91135,104447,107519,156671,209919,222207] : List ℕ) →
    let a := T^[18] r
    let b := T^[18] (r+262144) - a
    y % b = a → ∃ k, f^[k] y + 1 < (524288*y+b)/(2*b)

theorem main : H1 → H2 → OMA.R_opg_strange_series_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro first contract n _ _ hn
  let r := n % 262144
  let q := n / 262144
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3*v+1)/2
  let a := T^[18] r
  let b := T^[18] (r+262144) - a
  let test := fun x : ℕ => decide (7167 ≤ x ∧ x < 262144 ∧ x % 1024 = 1023 ∧
      x ∉ ([25599,52223,58367,91135,104447,107519,156671,209919,222207] : List ℕ))
  have ok : test r = true := by
    apply (List.all_eq_true (p := test)).mp ?_ r hn
    dsimp only [test]
    decide +kernel
  simp only [test, decide_eq_true_eq] at ok
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ok
  obtain ⟨hab,⟨p,hp⟩,hround⟩ := first r q h₁ h₂ h₃ h₄
  have hy : (a+b*q)%b = a := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hab]
  obtain ⟨k,hk⟩ := contract r (a+b*q) h₁ h₂ h₃ h₄ hy
  have hdecomp : r+262144*q = n := Nat.mod_add_div _ _
  rw [← hdecomp]
  refine ⟨k+p,?_⟩
  rw [Function.iterate_add_apply,hp]
  change f^[k] (a+b*q)+1 < (524288*(a+b*q)+b)/(2*b) at hk
  rw [hround] at hk
  exact Nat.lt_of_succ_lt_succ hk

end OMA.R_opg_strange_series_R1_H2_R1_H4_R1_H4_R1_H3_R1
