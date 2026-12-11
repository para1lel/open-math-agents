import OMAStatements.S_oeis_a174216

/-!
Source: https://oeis.org/A174216

The last reset at `r` gives the affine segment `auxiliary (n - 9) = n + r - 4`.
Its only possible eligible index is `2 * r - 5`. Thus the required ratio follows
from cofinality of the resets whose affine segment reaches this point, together
with a sublinear delay from `2 * r - 4` to the next such reset.
-/

namespace OMA.R_oeis_a174216_R1

open OMA.S_oeis_a174216 Filter
open scoped Topology

private theorem aux_step (n : ℕ) (hn : 9 ≤ n) :
    auxiliary (n + 1 - 9) = 2 * (n + 1) - 4 ∨
      auxiliary (n + 1 - 9) = auxiliary (n - 9) + 1 := by
  rw [show n + 1 - 9 = (n - 9) + 1 by omega]
  simp only [auxiliary]
  rw [show n - 9 + 10 = n + 1 by omega]
  split <;> split <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem aux_piece (n : ℕ) (hn : 16 ≤ n) :
    ∃ r : ℕ, 16 ≤ r ∧ r ≤ n ∧ auxiliary (r - 9) = 2 * r - 4 ∧
      (∀ j : ℕ, r < j → j ≤ n → auxiliary (j - 9) ≠ 2 * j - 4) ∧
      auxiliary (n - 9) = n + r - 4 := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨16, le_rfl, le_rfl, by decide, by omega, by decide⟩
  | succ n hn ih =>
    by_cases h : auxiliary (n + 1 - 9) = 2 * (n + 1) - 4
    · exact ⟨n + 1, by omega, le_rfl, h, by omega, by simpa [two_mul] using h⟩
    · obtain ⟨r, hr, hrn, hreset, hlast, hval⟩ := ih
      refine ⟨r, hr, by omega, hreset, ?_, ?_⟩
      · intro j hrj hj
        by_cases hje : j = n + 1
        · simpa [hje] using h
        · exact hlast j hrj (by omega)
      · have hstep := (aux_step n (by omega)).resolve_left h
        omega

private theorem aux_affine (r n : ℕ) (hr : 16 ≤ r) (hrn : r ≤ n)
    (hreset : auxiliary (r - 9) = 2 * r - 4)
    (hquiet : ∀ j : ℕ, r < j → j ≤ n → auxiliary (j - 9) ≠ 2 * j - 4) :
    auxiliary (n - 9) = n + r - 4 := by
  induction n, hrn using Nat.le_induction with
  | base => simpa [two_mul] using hreset
  | succ n hrn ih =>
    have hprev := ih (fun j hj hjn => hquiet j hj (by omega))
    have hstep := (aux_step n (by omega)).resolve_left (hquiet (n + 1) (by omega) le_rfl)
    omega

private theorem eligible_after_start (n : ℕ) (hn : 15 < n) :
    Eligible n ↔ ∃ r : ℕ, (16 ≤ r ∧ auxiliary (r - 9) = 2 * r - 4 ∧
      ∀ j : ℕ, r < j → j ≤ 2 * r - 5 → auxiliary (j - 9) ≠ 2 * j - 4) ∧
      n = 2 * r - 5 := by
  constructor
  · intro h
    have heq := (h.resolve_left (by omega)).2
    obtain ⟨r, hr, hrn, hreset, hquiet, hval⟩ := aux_piece n (by omega)
    have hnform : n = 2 * r - 5 := by omega
    exact ⟨r, ⟨hr, hreset, by simpa [← hnform] using hquiet⟩, hnform⟩
  · rintro ⟨r, ⟨hr, hreset, hquiet⟩, hnform⟩
    have hval := aux_affine r n hr (by omega) hreset (by simpa [← hnform] using hquiet)
    exact Or.inr ⟨hn, by omega⟩

/-- Resets whose ensuing unit-increment segment reaches `2 * r - 5` are cofinal. -/
def H1 : Prop :=
  let quiet := fun r : ℕ => 16 ≤ r ∧ auxiliary (r - 9) = 2 * r - 4 ∧
    ∀ j : ℕ, r < j → j ≤ 2 * r - 5 → auxiliary (j - 9) ≠ 2 * j - 4
  ∀ N : ℕ, ∃ r : ℕ, N ≤ r ∧ quiet r

/-- The delay after the end of one such segment and before the next such reset
is sublinear relative to its starting index. -/
def H2 : Prop :=
  let quiet := fun r : ℕ => 16 ≤ r ∧ auxiliary (r - 9) = 2 * r - 4 ∧
    ∀ j : ℕ, r < j → j ≤ 2 * r - 5 → auxiliary (j - 9) ≠ 2 * j - 4
  ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r s : ℕ, R ≤ r → r < s → quiet r → quiet s →
    (∀ j : ℕ, r < j → j < s → ¬ quiet j) → (s : ℝ) - (2 * r - 4) ≤ ε * r

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a174216.main := by
  intro hcofinal hdelay
  let quiet := fun r : ℕ => 16 ≤ r ∧ auxiliary (r - 9) = 2 * r - 4 ∧
    ∀ j : ℕ, r < j → j ≤ 2 * r - 5 → auxiliary (j - 9) ≠ 2 * j - 4
  have hquiet_min {r : ℕ} (hr : quiet r) : 16 ≤ r := hr.1
  have hmake {r : ℕ} (hr : quiet r) : Eligible (2 * r - 5) := by
    have := hquiet_min hr
    exact (eligible_after_start _ (by omega)).2 ⟨r, hr, rfl⟩
  have hinf : (Set.ofPred Eligible).Infinite := by
    intro hfin
    obtain ⟨N, hN⟩ := hfin.bddAbove
    obtain ⟨r, hr, hquiet⟩ := hcofinal (N + 1)
    have hm := hN (hmake hquiet)
    have := hquiet_min hquiet
    change 2 * r - 5 ≤ N at hm
    omega
  let a := Nat.nth Eligible
  have hmono : StrictMono a := Nat.nth_strictMono hinf
  have hrange : Set.range a = Set.ofPred Eligible := Nat.range_nth_of_infinite hinf
  have hmem (k : ℕ) : Eligible (a k) := Nat.nth_mem_of_infinite hinf k
  have hstart : a 0 = 15 := by
    have hle : a 0 ≤ 15 := by
      change Nat.nth Eligible 0 ≤ 15
      rw [Nat.nth_zero]
      exact Nat.sInf_le (show 15 ∈ Set.ofPred Eligible from Or.inl rfl)
    rcases hmem 0 with heq | hlt
    · exact heq
    · omega
  refine ⟨a, hstart, hmono, hrange, ?_⟩
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨R, hR⟩ := hdelay (ε / 4) (by positivity)
  obtain ⟨B : ℕ, hB⟩ := exists_nat_gt (6 / ε)
  refine ⟨max (2 * R + 16) B, fun k hk => ?_⟩
  have hk₀ : 0 < k := by omega
  have ha : 15 < a k := hstart ▸ hmono hk₀
  have hab : a k < a (k + 1) := hmono (Nat.lt_succ_self k)
  obtain ⟨r, hr, har⟩ := (eligible_after_start (a k) ha).1 (hmem k)
  obtain ⟨s, hs, has⟩ := (eligible_after_start (a (k + 1)) (ha.trans hab)).1 (hmem (k + 1))
  have hr₀ := hquiet_min hr
  have hs₀ := hquiet_min hs
  have hrs : r < s := by omega
  have hno (j : ℕ) (hrj : r < j) (hjs : j < s) (hj : quiet j) : False := by
    have hj₀ := hquiet_min hj
    have hjmem : 2 * j - 5 ∈ Set.ofPred Eligible := hmake hj
    rw [← hrange] at hjmem
    obtain ⟨i, hi⟩ := hjmem
    have hki : k < i := hmono.lt_iff_lt.1 (by omega)
    have hik : i < k + 1 := hmono.lt_iff_lt.1 (by omega)
    omega
  have hlower : 2 * r - 4 ≤ s := by
    by_contra! h
    exact (hr.2.2 s hrs (by omega)) hs.2.1
  have hidx : k ≤ a k := hmono.id_le k
  have hupper := hR r s (by omega) hrs hr hs hno
  have har' : (a k : ℝ) = 2 * (r : ℝ) - 5 := by
    have heq : a k + 5 = 2 * r := by omega
    have : (a k : ℝ) + 5 = 2 * (r : ℝ) := by exact_mod_cast heq
    linarith
  have has' : (a (k + 1) : ℝ) = 2 * (s : ℝ) - 5 := by
    have heq : a (k + 1) + 5 = 2 * s := by omega
    have : (a (k + 1) : ℝ) + 5 = 2 * (s : ℝ) := by exact_mod_cast heq
    linarith
  have hr_le : (r : ℝ) ≤ a k := by exact_mod_cast (show r ≤ a k by omega)
  have hfloor : (2 : ℝ) * r - 4 ≤ s := by
    have : 2 * r ≤ s + 4 := by omega
    have : (2 : ℝ) * r ≤ (s : ℝ) + 4 := by exact_mod_cast this
    linarith
  have hdenom : (0 : ℝ) < a k := by exact_mod_cast (show 0 < a k by omega)
  have hB_le : (B : ℝ) ≤ a k := by exact_mod_cast (show B ≤ a k by omega)
  have hsize : 6 < ε * (a k : ℝ) := by
    have hlarge : 6 / ε < (a k : ℝ) := hB.trans_le hB_le
    rw [div_lt_iff₀ hε] at hlarge
    simpa [mul_comm] using hlarge
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hdenom]
    nlinarith [hfloor, har', has']
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hdenom]
    have hbound := mul_le_mul_of_nonneg_left hr_le (le_of_lt hε)
    nlinarith [hupper, hbound, har', has']

end OMA.R_oeis_a174216_R1
