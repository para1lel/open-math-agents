import OMAStatements.S_oeis_a231366

/-!
Any nonconsecutive collision has an abundant larger index, and the smaller
index is at least half the larger one. The finite check rules out such
collisions through 512. The remaining cases separate gap two from larger gaps.
-/

namespace OMA.R_oeis_a231366_R1

open OMA.S_oeis_a231366 (antisigma)
open scoped BigOperators

private abbrev sigma := ArithmeticFunction.sigma 1

private def tri (n : ℕ) : ℕ := ∑ d ∈ Finset.range (n + 1), d

private theorem tri_succ (n : ℕ) : tri (n + 1) = tri n + (n + 1) := by
  unfold tri
  rw [Finset.sum_range_succ]

private theorem tri_mul_two (n : ℕ) : tri n * 2 = n * (n + 1) := by
  simpa [tri, mul_comm] using Finset.sum_range_id_mul_two (n + 1)

private theorem tri_eq (n : ℕ) : tri n = n * (n + 1) / 2 := by
  simpa [tri, mul_comm] using Finset.sum_range_id (n + 1)

private theorem tri_mono : Monotone tri := by
  intro n m h
  unfold tri
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

private theorem tri_add (n m : ℕ) : tri (n + m) = tri n + tri m + n * m := by
  have he : (n + m) * (n + m + 1) = n * (n + 1) + m * (m + 1) + 2 * (n * m) := by ring
  have h₁ := tri_mul_two (n + m)
  have h₂ := tri_mul_two n
  have h₃ := tri_mul_two m
  omega

private theorem sigma_le_tri (n : ℕ) : sigma n ≤ tri n := by
  rw [ArithmeticFunction.sigma_one_apply, tri]
  refine Finset.sum_le_sum_of_subset ?_
  intro d hd
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.divisor_le hd))

private theorem self_le_sigma {n : ℕ} (h : 0 < n) : n ≤ sigma n := by
  rw [ArithmeticFunction.sigma_one_apply]
  exact Finset.single_le_sum (f := fun d : ℕ => d) (fun d _ => Nat.zero_le d)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)

private theorem proper_le_half {n d : ℕ} (hn : 0 < n) (hd : d ∈ n.properDivisors) : d ≤ n / 2 := by
  obtain ⟨⟨k, hk⟩, hlt⟩ := Nat.mem_properDivisors.mp hd
  have hk2 : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp_all
  have h := Nat.mul_le_mul_left d hk2
  rw [Nat.mul_comm d 2] at h
  omega

private theorem sigma_le_self_add_tri_half {n : ℕ} (hn : 0 < n) :
    sigma n ≤ n + tri (n / 2) := by
  rw [ArithmeticFunction.sigma_one_apply, ← Nat.insert_self_properDivisors (by omega : n ≠ 0),
    Finset.sum_insert Nat.self_notMem_properDivisors, tri]
  exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset fun d hd =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (proper_le_half hn hd))) n

private theorem antisigma_eq (n : ℕ) : antisigma n = tri n - sigma n := by
  rw [antisigma, tri_eq]

private theorem collision_half {n m : ℕ} (hn : 0 < n) (h : antisigma n = antisigma m) :
    m ≤ 2 * n := by
  by_contra! hfar
  have hm : 0 < m := by omega
  have hhalf : 0 < m / 2 := by omega
  have hle : n + m / 2 ≤ m - 1 := by omega
  have hg := tri_mono hle
  rw [tri_add] at hg
  have ht := tri_succ (m - 1)
  rw [show m - 1 + 1 = m by omega] at ht
  have hp : 0 < n * (m / 2) := Nat.mul_pos hn hhalf
  simp only [antisigma_eq] at h
  have hs := sigma_le_self_add_tri_half hm
  omega

private theorem collision_abundant {n m : ℕ} (hn : 0 < n) (hd : n + 2 ≤ m)
    (h : antisigma n = antisigma m) : 2 * m < sigma m := by
  have hnear := collision_half hn h
  have ht : tri n ≤ tri (m - 2) := tri_mono (by omega)
  have h₁ := tri_succ (m - 2)
  have h₂ := tri_succ (m - 1)
  rw [show m - 2 + 1 = m - 1 by omega] at h₁
  rw [show m - 1 + 1 = m by omega] at h₂
  simp only [antisigma_eq] at h
  have hsn := sigma_le_tri n
  have hsm := sigma_le_tri m
  have hs := self_le_sigma hn
  omega

private theorem collision_gap {n m : ℕ} (hn : n ≤ m) (h : antisigma n = antisigma m) :
    (m - n) * (m + n + 1) = 2 * (sigma m - sigma n) := by
  have hm : m = n + (m - n) := by omega
  have he : m * (m + 1) = n * (n + 1) + (m - n) * (m + n + 1) := by
    generalize m - n = d at hm ⊢
    rw [hm]
    ring
  simp only [antisigma_eq] at h
  have h₁ := tri_mul_two n
  have h₂ := tri_mul_two m
  have hsn := sigma_le_tri n
  have hsm := sigma_le_tri m
  omega

private def check (n : ℕ) : Bool :=
  decide (antisigma (n + 1) < antisigma (n + 3)) &&
    (if n + 4 ≤ 512 then decide (antisigma (n + 1) < antisigma (n + 4)) else true)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checked : (List.range 510).all check = true := by decide +kernel

private theorem checked_two {n : ℕ} (hn : 0 < n) (hb : n + 2 ≤ 512) :
    antisigma n < antisigma (n + 2) := by
  have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked (n - 1)
    (List.mem_range.mpr (by omega)))).1
  simpa only [show n - 1 + 1 = n by omega, show n - 1 + 3 = n + 2 by omega] using
    (of_decide_eq_true h : antisigma (n - 1 + 1) < antisigma (n - 1 + 3))

private theorem checked_three {n : ℕ} (hn : 0 < n) (hb : n + 3 ≤ 512) :
    antisigma n < antisigma (n + 3) := by
  have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked (n - 1)
    (List.mem_range.mpr (by omega)))).2
  have hp : n - 1 + 4 ≤ 512 := by omega
  rw [if_pos hp] at h
  simpa only [show n - 1 + 1 = n by omega, show n - 1 + 4 = n + 3 by omega] using
    (of_decide_eq_true h : antisigma (n - 1 + 1) < antisigma (n - 1 + 4))

private theorem checked_gap {n m : ℕ} (hn : 0 < n) (hd : n + 2 ≤ m) (hb : m ≤ 512) :
    antisigma n < antisigma m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h₂ : m = n + 2
    · subst m
      exact checked_two hn hb
    by_cases h₃ : m = n + 3
    · subst m
      exact checked_three hn hb
    have h := ih (m - 2) (by omega) (by omega) (by omega)
    have h' := checked_two (n := m - 2) (by omega) (by omega)
    rw [show m - 2 + 2 = m by omega] at h'
    exact h.trans h'

/-- A gap-two collision beyond the prefix would require this exact divisor-sum increment. -/
def H1 : Prop := ∀ n : ℕ, 510 < n → 2 * (n + 2) < sigma (n + 2) →
  sigma (n + 2) ≠ sigma n + 2 * n + 3

/-- For larger gaps, the remaining candidates have an abundant larger index. -/
def H2 : Prop := ∀ n m : ℕ, 0 < n → 512 < m → n + 3 ≤ m → m ≤ 2 * n →
  2 * m < sigma m → (m - n) * (m + n + 1) ≠ 2 * (sigma m - sigma n)

private def fibre (k : ℕ) : Set ℕ := {n | 0 < n ∧ antisigma n = k}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a231366.main := by
  intro h₁ h₂
  have adjacent {k n m : ℕ} (hn : n ∈ fibre k) (hm : m ∈ fibre k) (hlt : n < m) :
      m = n + 1 := by
    obtain ⟨hn₀, hn₁⟩ := hn
    obtain ⟨_, hm₁⟩ := hm
    have hc := hn₁.trans hm₁.symm
    by_contra! h
    have hd : n + 2 ≤ m := by omega
    by_cases hm₀ : m ≤ 512
    · exact (checked_gap hn₀ hd hm₀).ne hc
    have ha := collision_abundant hn₀ hd hc
    have hg := collision_gap hlt.le hc
    by_cases hgap : m = n + 2
    · subst m
      have he : n + 2 - n = 2 := by omega
      rw [he] at hg
      exact h₁ n (by omega) ha (by omega)
    · exact h₂ n m hn₀ (by omega) (by omega) (collision_half hn₀ hc) ha hg
  have pair {k n : ℕ} (hn : n ∈ fibre k) (hs : n + 1 ∈ fibre k) :
      fibre k = {n, n + 1} := by
    ext m
    constructor
    · intro hm
      have hl : n ≤ m := by
        by_contra! hlt
        have he := adjacent hm hs (by omega)
        omega
      have hu : m ≤ n + 1 := by
        by_contra! hlt
        have he := adjacent hn hm (by omega)
        omega
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact hn
      · exact hs
  have twice (k : ℕ) : OMA.S_oeis_a231366.multiplicity k = 2 ↔
      ∃ n : ℕ, 0 < n ∧ antisigma n = k ∧ antisigma (n + 1) = k := by
    change (fibre k).encard = 2 ↔ _
    constructor
    · intro h
      have hl : 1 < (fibre k).encard := by rw [h]; decide
      obtain ⟨a, b, ha, hb, hab⟩ := Set.one_lt_encard_iff.mp hl
      rcases lt_or_gt_of_ne hab with hl | hl
      · refine ⟨a, ha.1, ha.2, ?_⟩
        rw [← adjacent ha hb hl]
        exact hb.2
      · refine ⟨b, hb.1, hb.2, ?_⟩
        rw [← adjacent hb ha hl]
        exact ha.2
    · rintro ⟨n, hn, h, hs⟩
      rw [pair ⟨hn, h⟩ ⟨by omega, hs⟩, Set.encard_pair (by omega : n ≠ n + 1)]
  refine ⟨⟨⟨0, (twice 0).2 ⟨1, by decide, by decide +kernel, by decide +kernel⟩⟩, ?_⟩, twice⟩
  rintro _ ⟨k, rfl⟩
  change (fibre k).encard ≤ 2
  by_cases h : (fibre k).encard ≤ 1
  · exact h.trans (by decide)
  · obtain ⟨n, m, hn, hm, hne⟩ := Set.one_lt_encard_iff.mp (lt_of_not_ge h)
    rcases lt_or_gt_of_ne hne with hl | hl
    · rw [pair hn (adjacent hn hm hl ▸ hm), Set.encard_pair (by omega : n ≠ n + 1)]
    · rw [pair hm (adjacent hm hn hl ▸ hn), Set.encard_pair (by omega : m ≠ m + 1)]

end OMA.R_oeis_a231366_R1
