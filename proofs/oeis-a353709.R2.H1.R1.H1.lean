import OMAReductions.R_oeis_a353709_R2_H1_R1
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Fintype.Pigeonhole

-- Credit: @para1lel
-- The carry-free two-mask cover and the greedy indexing arguments come from
-- @Air-crypto's merged R2 reduction (#175414).

open Filter Topology OMA.S_oeis_a353709
open scoped BigOperators

namespace OMA.RecurrentBinaryFaces

private theorem terms_length (n : ℕ) : (terms n).length = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih, Nat.add_assoc]

private theorem at_one (n : ℕ) : a n = (terms n).getD 1 0 := by
  unfold a
  rw [List.getD_reverse n (by rw [terms_length]; omega), terms_length]
  congr 1
  omega

private theorem at_zero (n : ℕ) : a (n + 1) = (terms n).getD 0 0 := by
  rw [at_one, terms]
  rfl

private theorem a_add_two (n : ℕ) : a (n + 2) = next (terms n) := by
  rw [at_zero (n + 1), terms]
  rfl

private theorem terms_reverse (n : ℕ) : (terms n).reverse = (List.range (n + 2)).map a := by
  induction n with
  | zero => simp [terms, show List.range 2 = [0, 1] by decide, show a 0 = 0 from rfl,
      show a 1 = 1 from rfl]
  | succ n ih =>
    rw [terms, List.reverse_cons, ih, show n + 1 + 2 = (n + 2) + 1 by omega,
      List.range_succ (n := n + 2), List.map_append, ← a_add_two]
    rfl

private theorem occurs_of_mem_terms {m n : ℕ} (h : m ∈ terms n) : ∃ j, a j = m := by
  rw [← List.mem_reverse, terms_reverse, List.mem_map] at h
  obtain ⟨j, _, hj⟩ := h
  exact ⟨j, hj⟩

private theorem pow_and_eq_zero_of_lt {m k : ℕ} (hm : m < 2 ^ k) : 2 ^ k &&& m = 0 := by
  simp [Nat.two_pow_and, Nat.testBit_lt_two_pow hm]

private theorem next_spec (l : List ℕ) :
    next l ∉ l ∧ next l &&& l.getD 0 0 = 0 ∧ next l &&& l.getD 1 0 = 0 := by
  let b := l.sum + l.getD 0 0 + l.getD 1 0 + 1
  have hb : b < 2 ^ b := Nat.lt_two_pow_self
  apply Nat.sInf_mem (s := {m : ℕ | m ∉ l ∧ m &&& l.getD 0 0 = 0 ∧ m &&& l.getD 1 0 = 0})
  refine ⟨2 ^ b, ?_, ?_, ?_⟩
  · intro hm
    have hsum := List.single_le_sum (fun v (_ : v ∈ l) => Nat.zero_le v) _ hm
    have hlt : l.sum < 2 ^ b := (show l.sum ≤ b by dsimp [b]; omega).trans_lt hb
    exact hlt.not_ge hsum
  · apply pow_and_eq_zero_of_lt
    dsimp [b] at hb ⊢
    omega
  · apply pow_and_eq_zero_of_lt
    dsimp [b] at hb ⊢
    omega

private theorem recent_disjoint (n : ℕ) : a (n + 2) &&& a (n + 1) = 0 ∧ a (n + 2) &&& a n = 0 := by
  rw [a_add_two, at_zero n, at_one n]
  exact (next_spec (terms n)).2

private theorem submask_occurs {n m : ℕ} (hmask : m &&& a n = m) : ∃ j, a j = m := by
  by_cases he : m = a n
  · exact ⟨n, he.symm⟩
  have hlt : m < a n := lt_of_le_of_ne (hmask ▸ Nat.and_le_right) he
  obtain _ | _ | n := n
  · change m < 0 at hlt
    omega
  · change m < 1 at hlt
    exact ⟨0, (show a 0 = 0 from rfl).trans (by omega)⟩
  · by_contra hmissing
    have inherit {x : ℕ} (hx : a (n + 2) &&& x = 0) : m &&& x = 0 := by
      calc
        m &&& x = (m &&& a (n + 2)) &&& x := by rw [hmask]
        _ = 0 := by rw [Nat.and_assoc, hx, Nat.and_zero]
    have hd := recent_disjoint n
    have hle : next (terms n) ≤ m := by
      apply Nat.sInf_le (s := {x : ℕ | x ∉ terms n ∧
        x &&& (terms n).getD 0 0 = 0 ∧ x &&& (terms n).getD 1 0 = 0})
      exact ⟨fun h => hmissing (occurs_of_mem_terms h),
        at_zero n ▸ inherit hd.1, at_one n ▸ inherit hd.2⟩
    exact hlt.not_ge ((a_add_two n).trans_le hle)

private theorem two_colors : ∃ color : ℕ → Bool, ∀ m : ℕ, ∀ b : Bool,
    (∀ i, m.testBit i = true → color i = b) → ∃ j, a j = m := by
  classical
  choose u v hd ho using fun n : ℕ => OMA.BitPairHistory.two_mask_cover (2 ^ n - 1)
  let seq (n i : ℕ) := (a (u n)).testBit i
  obtain ⟨color, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq seq
  refine ⟨color, fun m b hm => ?_⟩
  have he : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (m + 1), seq (φ n) i = color i := by
    apply (eventually_all_finset _).2
    intro i _
    exact (tendsto_pi_nhds.1 hlim i) (isOpen_discrete ({color i} : Set Bool) |>.mem_nhds rfl)
  obtain ⟨n, hn, hn'⟩ := (he.and (eventually_ge_atTop (m + 1))).exists
  have hs (i : ℕ) (hi : m.testBit i = true) : i < m + 1 := by
    have h := Nat.ge_two_pow_of_testBit hi
    have h' := Nat.lt_two_pow_self (n := i)
    omega
  let index := if b then u (φ n) else v (φ n)
  apply submask_occurs (n := index)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases hi : m.testBit i with
  | false => rfl
  | true =>
    have h := hn i (Finset.mem_range.mpr (hs i hi))
    rw [hm i hi] at h
    change (a (u (φ n))).testBit i = b at h
    have hlt : i < φ n := lt_of_lt_of_le (hs i hi) (hn'.trans (hφ.id_le n))
    have hor := congrArg (fun x : ℕ => x.testBit i) (ho (φ n))
    simp only [Nat.testBit_or, Nat.testBit_two_pow_sub_one, decide_eq_true hlt] at hor
    cases b <;> simp_all [index]

private theorem bit_false_of_disjoint {x y b : ℕ} (hxy : x &&& y = 0)
    (hx : x.testBit b = true) : y.testBit b = false := by
  have h := congrArg (fun x : ℕ => x.testBit b) hxy
  simpa [Nat.testBit_and, hx] using h

theorem unbounded : OMA.R_oeis_a353709_R2_H1_R1.H1 := by
  intro k
  obtain ⟨color, hcolor⟩ := two_colors
  obtain ⟨b, hb⟩ := Finite.exists_infinite_fiber color
  have hinf : (color ⁻¹' {b}).Infinite := Set.infinite_coe_iff.mp hb
  obtain ⟨s, hs, hcard⟩ := hinf.exists_subset_card_eq k
  refine ⟨s, hcard, frequently_atTop.mpr fun N => ?_⟩
  let C := (Finset.range (N + 2)).sup a
  obtain ⟨p, hp, hpC⟩ := hinf.exists_gt C
  let t := insert p s
  have ht : (t : Set ℕ) ⊆ color ⁻¹' {b} := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp
    · exact hs hx
  obtain ⟨j, hj⟩ := hcolor (∑ x ∈ t, 2 ^ x) b (fun x hx => by
    have hm := List.mem_toFinset.mpr (Nat.mem_bitIndices.mpr hx)
    rw [Finset.toFinset_bitIndices_sum_two_pow] at hm
    exact Set.mem_singleton_iff.mp (ht hm))
  have hlarge : C < a j := calc
    C < p := hpC
    _ < 2 ^ p := Nat.lt_two_pow_self
    _ ≤ ∑ x ∈ t, 2 ^ x :=
      Finset.single_le_sum (fun x _ => Nat.zero_le (2 ^ x)) (Finset.mem_insert_self _ _)
    _ = a j := hj.symm
  have hjlate : N + 2 ≤ j := by
    by_contra! hlt
    exact hlarge.not_ge (Finset.le_sup (Finset.mem_range.mpr hlt))
  let i := j - 2
  have hieq : i + 2 = j := Nat.sub_add_cancel (by omega)
  have hmid (x : ℕ) (hx : x ∈ s) : (a (i + 2)).testBit x = true := by
    apply Nat.mem_bitIndices.mp
    apply List.mem_toFinset.mp
    rw [hieq, hj, Finset.toFinset_bitIndices_sum_two_pow]
    exact Finset.mem_insert_of_mem hx
  have hd := recent_disjoint i
  exact ⟨i, by omega, fun x hx => bit_false_of_disjoint hd.2 (hmid x hx),
    Or.inl fun x hx => bit_false_of_disjoint hd.1 (hmid x hx)⟩

end OMA.RecurrentBinaryFaces

theorem OMA.solution : OMA.R_oeis_a353709_R2_H1_R1.H1 := OMA.RecurrentBinaryFaces.unbounded
