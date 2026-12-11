import OMAStatements.S_oeis_a069227

-- Reduction oeis-a069227.R1 of A069227: a(1)=1, a(2)=2; a(n+2) = (a(n+1) + a(n))/b(n) where b(n) = gcd(a(n+1) + a(n), 4).
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a069227_R1

open OMA.S_oeis_a069227 (a)

/-- The state at time `n` consists of terms `n + 1` and `n + 2` of A069227. -/
private def adjacent (n : ℕ) : ℕ × ℕ := (a (n + 1), a (n + 2))

private def advance (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.2, (p.1 + p.2) / (p.1 + p.2).gcd 4)

private theorem adjacent_succ (n : ℕ) : adjacent (n + 1) = advance (adjacent n) := by
  apply Prod.ext
  · rfl
  · change a (n + 3) = (a (n + 1) + a (n + 2)) / (a (n + 1) + a (n + 2)).gcd 4
    conv_lhs => rw [a]
    rw [Nat.add_comm (a (n + 2)) (a (n + 1))]

private theorem adjacent_pos (n : ℕ) : 0 < (adjacent n).1 ∧ 0 < (adjacent n).2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [adjacent_succ]
    refine ⟨ih.2, Nat.div_pos (Nat.le_of_dvd ?_ (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_right _ (by decide))⟩
    exact Nat.add_pos_left ih.1 _

private theorem adjacent_coprime (n : ℕ) : (adjacent n).1.Coprime (adjacent n).2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [adjacent_succ]
    exact Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
      (Nat.coprime_add_self_right.mpr ih.symm)

private theorem first_le_four_second (n : ℕ) : (adjacent n).1 ≤ 4 * (adjacent n).2 := by
  cases n with
  | zero => decide
  | succ n =>
    rw [adjacent_succ]
    let s := (adjacent n).1 + (adjacent n).2
    change (adjacent n).2 ≤ 4 * (s / s.gcd 4)
    calc
      (adjacent n).2 ≤ s := Nat.le_add_left _ _
      _ = s / s.gcd 4 * s.gcd 4 := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
      _ ≤ s / s.gcd 4 * 4 :=
        Nat.mul_le_mul_left _ (Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _))
      _ = _ := Nat.mul_comm _ _

private theorem repeat_forward {i j : ℕ} (h : adjacent i = adjacent j) (k : ℕ) :
    adjacent (i + k) = adjacent (j + k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, adjacent_succ, adjacent_succ, ih]

private theorem no_repeat_of_tendsto (h : Filter.Tendsto a Filter.atTop Filter.atTop)
    {i j : ℕ} (hij : i < j) : adjacent i ≠ adjacent j := by
  intro heq
  let d := j - i
  have hd : 0 < d := by dsimp [d]; omega
  have hperiod : adjacent i = adjacent (i + d) := by
    rwa [show i + d = j by dsimp [d]; omega]
  have hcycle (k : ℕ) : adjacent (i + k * d) = adjacent i := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        adjacent (i + (k + 1) * d) = adjacent (i + k * d) := by
          simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
            (repeat_forward hperiod (k * d)).symm
        _ = adjacent i := ih
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp h ((adjacent i).2 + 1))
  have hNd : N ≤ N * d := by
    simpa using (Nat.mul_le_mul_left N (show 1 ≤ d by omega))
  have hlarge := hN (i + N * d + 2) (by omega)
  have hsmall := congrArg Prod.snd (hcycle N)
  change a (i + N * d + 2) = (adjacent i).2 at hsmall
  omega

private theorem tendsto_of_injective (h : Function.Injective adjacent) :
    Filter.Tendsto a Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  let states : Set (ℕ × ℕ) := Set.Iic (4 * b, b)
  have hs : states.Finite := Set.finite_Iic _
  obtain ⟨N, hN⟩ := (hs.preimage h.injOn).bddAbove
  apply Filter.eventually_atTop.mpr
  refine ⟨N + 3, fun n hn => ?_⟩
  by_contra! hbn
  let k := n - 2
  have hk : k + 2 = n := by dsimp [k]; omega
  have hb : (adjacent k).2 ≤ b := by change a (k + 2) ≤ b; rw [hk]; omega
  have hmem : k ∈ adjacent ⁻¹' states :=
    ⟨(first_le_four_second k).trans (Nat.mul_le_mul_left 4 hb), hb⟩
  have := hN hmem
  omega

private theorem gcd_four (s : ℕ) :
    s.gcd 4 = if s % 4 = 0 then 4 else if s % 4 = 2 then 2 else 1 := by
  rw [Nat.gcd_comm s 4, Nat.gcd_rec 4 s]
  have h : s % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases hs : s % 4 <;> decide

private def oddPair (p : ℕ × ℕ) : Prop := p.1 % 2 = 1 ∧ p.2 % 2 = 1

private theorem advance_mixed {p : ℕ × ℕ} (hm : p.1 % 2 ≠ p.2 % 2) :
    advance p = (p.2, p.1 + p.2) ∧ (p.1 + p.2) % 2 = 1 := by
  have hs : (p.1 + p.2) % 2 = 1 := by
    rw [Nat.add_mod]
    omega
  have h0 : (p.1 + p.2) % 4 ≠ 0 := by omega
  have h2 : (p.1 + p.2) % 4 ≠ 2 := by omega
  exact ⟨by simp [advance, gcd_four, h0, h2], hs⟩

private theorem not_both_even {p : ℕ × ℕ} (hc : p.1.Coprime p.2) :
    ¬ (p.1 % 2 = 0 ∧ p.2 % 2 = 0) := by
  intro h
  have hd := Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr h.1)
    (Nat.dvd_iff_mod_eq_zero.mpr h.2)
  rw [hc.gcd_eq_one] at hd
  exact (by decide : ¬ 2 ∣ 1) hd

private theorem reaches_odd_pair (i : ℕ) : ∃ n ≥ i, oddPair (adjacent n) := by
  have hn := not_both_even (adjacent_coprime i)
  by_cases h : oddPair (adjacent i)
  · exact ⟨i, le_rfl, h⟩
  have hm : (adjacent i).1 % 2 ≠ (adjacent i).2 % 2 := by
    change ¬ ((adjacent i).1 % 2 = 1 ∧ (adjacent i).2 % 2 = 1) at h
    omega
  have hs : (advance (adjacent i)).2 % 2 = 1 := by
    rw [(advance_mixed hm).1]
    exact (advance_mixed hm).2
  by_cases hy : (adjacent i).2 % 2 = 1
  · exact ⟨i + 1, by omega, adjacent_succ i ▸ ⟨hy, hs⟩⟩
  · have hs' : (advance (adjacent i)).1 % 2 ≠ (advance (adjacent i)).2 % 2 := by
      change (adjacent i).2 % 2 ≠ _
      omega
    refine ⟨i + 1 + 1, by omega, ?_⟩
    rw [adjacent_succ (i + 1), adjacent_succ i]
    refine ⟨hs, ?_⟩
    rw [(advance_mixed hs').1]
    exact (advance_mixed hs').2

private theorem halve_odd_pair {n : ℕ} (ho : oddPair (adjacent n))
    (hq : ¬ 4 ∣ (adjacent n).1 + (adjacent n).2) :
    oddPair (adjacent (n + 1)) ∧
      2 * (adjacent (n + 1)).2 = (adjacent n).1 + (adjacent n).2 := by
  obtain ⟨hx, hy⟩ := ho
  have hs : ((adjacent n).1 + (adjacent n).2) % 2 = 0 := by
    rw [Nat.add_mod, hx, hy]
  rw [Nat.dvd_iff_mod_eq_zero] at hq
  have hr : ((adjacent n).1 + (adjacent n).2) % 4 = 2 := by omega
  rw [adjacent_succ]
  simp only [advance, gcd_four, hr, Nat.reduceEqDiff, ↓reduceIte, oddPair]
  refine ⟨⟨hy, ?_⟩, ?_⟩ <;> omega

private def gap (p : ℕ × ℕ) : ℕ := (p.1 - p.2) + (p.2 - p.1)

private theorem fixed_of_no_quarter {i : ℕ}
    (hq : ∀ n ≥ i, ¬ 4 ∣ (adjacent n).1 + (adjacent n).2) :
    ∃ n, adjacent n = (1, 1) := by
  obtain ⟨j, hj, hjodd⟩ := reaches_odd_pair i
  let P (g : ℕ) : Prop := ∃ n ≥ i, oddPair (adjacent n) ∧ gap (adjacent n) = g
  have hex : ∃ g, P g := ⟨gap (adjacent j), j, hj, hjodd, rfl⟩
  classical
  obtain ⟨n, hn, ho, hg⟩ := Nat.find_spec hex
  obtain ⟨ho', hz⟩ := halve_odd_pair ho (hq n hn)
  have hmin : Nat.find hex ≤ gap (adjacent (n + 1)) :=
    Nat.find_min' hex (show P _ from ⟨n + 1, by omega, ho', rfl⟩)
  have hfst : (adjacent (n + 1)).1 = (adjacent n).2 := rfl
  have heq : (adjacent n).1 = (adjacent n).2 := by
    rw [← hg] at hmin
    simp only [gap, hfst] at hmin
    omega
  have hc := adjacent_coprime n
  rw [heq, Nat.coprime_self] at hc
  apply Exists.intro n
  exact Prod.ext (heq.trans hc) hc

/-- `x + 2*y` at the next odd pair, projected through any intervening plain sums. -/
private def oddPairWeight (p : ℕ × ℕ) : ℕ :=
  if p.2 % 2 = 0 then 3 * p.1 + 5 * p.2
  else if p.1 % 2 = 0 then 2 * p.1 + 3 * p.2
  else p.1 + 2 * p.2

private theorem weight_without_contraction {p : ℕ × ℕ} (hc : p.1.Coprime p.2)
    (hp : 0 < p.2) (hh : (p.1 + p.2) % 8 ≠ 4) :
    oddPairWeight p ≤ oddPairWeight (advance p) ∧
      (4 ∣ p.1 + p.2 → oddPairWeight p < oddPairWeight (advance p)) := by
  by_cases hm : p.1 % 2 ≠ p.2 % 2
  · obtain ⟨hnext, hsum⟩ := advance_mixed hm
    have hneq : (p.1 + p.2) % 4 ≠ 0 := by omega
    rw [hnext, Nat.dvd_iff_mod_eq_zero]
    by_cases he : p.2 % 2 = 0
    · simp [oddPairWeight, he, hsum, hneq]
      omega
    · have hx : p.1 % 2 = 0 := by omega
      simp [oddPairWeight, he, hx, hsum, hneq]
      omega
  · have hn := not_both_even hc
    have hx : p.1 % 2 = 1 := by omega
    have hy : p.2 % 2 = 1 := by omega
    have hsum : (p.1 + p.2) % 2 = 0 := by rw [Nat.add_mod, hx, hy]
    by_cases hfour : (p.1 + p.2) % 4 = 0
    · have hz : ((p.1 + p.2) / 4) % 2 = 0 := by omega
      have hnext : advance p = (p.2, (p.1 + p.2) / 4) := by
        simp [advance, gcd_four, hfour]
      rw [hnext]
      simp only [oddPairWeight, hx, hy, hz, Nat.one_ne_zero, ↓reduceIte]
      omega
    · have htwo : (p.1 + p.2) % 4 = 2 := by omega
      have hz : ((p.1 + p.2) / 2) % 2 = 1 := by omega
      have hnext : advance p = (p.2, (p.1 + p.2) / 2) := by
        simp [advance, gcd_four, htwo]
      rw [hnext, Nat.dvd_iff_mod_eq_zero]
      simp only [oddPairWeight, hx, hy, hz, Nat.one_ne_zero, ↓reduceIte, hfour,
        false_implies, and_true]
      omega

private theorem fixed_of_repeat_without_contraction {i j : ℕ} (hij : i < j)
    (hr : adjacent i = adjacent j)
    (hcontract : ∀ n ≥ i, ((adjacent n).1 + (adjacent n).2) % 8 ≠ 4) :
    ∃ n, adjacent n = (1, 1) := by
  have hstep (n : ℕ) (hn : i ≤ n) := weight_without_contraction (adjacent_coprime n)
    (adjacent_pos n).2 (hcontract n hn)
  have hmono (n : ℕ) (hn : i ≤ n) (k : ℕ) :
      oddPairWeight (adjacent n) ≤ oddPairWeight (adjacent (n + k)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, adjacent_succ (n + k)]
      exact ih.trans (hstep (n + k) (by omega)).1
  apply fixed_of_no_quarter (i := i)
  intro n hn hd
  have hstrict := (hstep n hn).2 hd
  rw [← adjacent_succ] at hstrict
  have hle := hmono (n + 1) (by omega) (j - i - 1)
  rw [show n + 1 + (j - i - 1) = j + (n - i) by omega] at hle
  have hre := repeat_forward hr (n - i)
  rw [Nat.add_sub_of_le hn] at hre
  rw [← hre] at hle
  exact (not_lt_of_ge hle) hstrict

/-- The orbit never reaches the fixed pair `(1, 1)`. -/
def H1 : Prop := ∀ n : ℕ, (a (n + 1), a (n + 2)) ≠ (1, 1)

/-- A state whose sum is `4` modulo `8` never occurs again. Such a step divides by four
and has an odd quotient, so the weight at the next odd pair strictly decreases. -/
def H2 : Prop := ∀ i j : ℕ, i < j →
  (a (i + 1) + a (i + 2)) % 8 = 4 → (a (i + 1), a (i + 2)) ≠ (a (j + 1), a (j + 2))

/-- Bounded visits in the scalar sequence force a repeated pair. Every repeating tail either
reaches the unique coprime fixed pair or contains a sum congruent to `4` modulo `8`. -/
theorem divergence_iff : Filter.Tendsto a Filter.atTop Filter.atTop ↔ H1 ∧ H2 := by
  constructor
  · intro h
    refine ⟨?_, fun i j hij _ => no_repeat_of_tendsto h hij⟩
    intro n hn
    change adjacent n = (1, 1) at hn
    have hs : adjacent (n + 1) = (1, 1) := by
      rw [adjacent_succ, hn]
      decide
    exact no_repeat_of_tendsto h (show n < n + 1 by omega) (hn.trans hs.symm)
  · rintro ⟨hfixed, hquarter⟩
    apply tendsto_of_injective
    suffices h : ∀ i j, i < j → adjacent i ≠ adjacent j by
      intro i j hij
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact False.elim (h i j hlt hij)
      · exact heq
      · exact False.elim (h j i hgt hij.symm)
    intro i j hij heq
    have hq (n : ℕ) (hn : i ≤ n) : ((adjacent n).1 + (adjacent n).2) % 8 ≠ 4 := by
      intro hd
      have hre := repeat_forward heq (n - i)
      rw [Nat.add_sub_of_le hn] at hre
      exact hquarter n (j + (n - i)) (by omega) hd hre
    obtain ⟨n, hn⟩ := fixed_of_repeat_without_contraction hij heq hq
    exact hfixed n hn

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069227.main := by
  intro h1 h2
  exact divergence_iff.mpr ⟨h1, h2⟩

end OMA.R_oeis_a069227_R1
