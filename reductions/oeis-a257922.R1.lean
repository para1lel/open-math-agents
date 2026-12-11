import OMAStatements.S_oeis_a257922

-- Reduction oeis-a257922.R1: practical-number criterion and a congruence sieve for both sandwiches.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a257922_R1

open OMA.S_oeis_a257922 (Practical T pr)

private theorem le_divisor_sum {n : ℕ} (hn : 0 < n) : n ≤ ∑ d ∈ n.divisors, d :=
  Finset.single_le_sum (f := id) (fun d _ => Nat.zero_le d) (Nat.mem_divisors_self n hn.ne')

private theorem prime_factor_bounds {n : ℕ} (hn : Practical n) :
    ∀ p ∈ n.primeFactors,
      p ≤ 1 + ∑ d ∈ n.divisors.filter (fun d => ∀ q ∈ d.primeFactors, q < p), d := by
  intro p hp
  have hpn := Nat.le_of_mem_primeFactors hp
  have hpos := Nat.pos_of_mem_primeFactors hp
  obtain ⟨s, hs, hk⟩ := hn.2 (p - 1) (le_trans (by omega : p - 1 ≤ n) (le_divisor_sum hn.1))
  have hsub : s ⊆ n.divisors.filter (fun d => ∀ q ∈ d.primeFactors, q < p) := by
    intro d hd
    refine Finset.mem_filter.mpr ⟨hs hd, ?_⟩
    intro q hq
    have hqd := Nat.le_of_mem_primeFactors hq
    have hds : d ≤ ∑ e ∈ s, e := Finset.single_le_sum (f := id) (fun e _ => Nat.zero_le e) hd
    omega
  have hsum := Finset.sum_le_sum_of_subset (f := id) hsub
  change ∑ d ∈ s, d ≤ ∑ d ∈ n.divisors.filter (fun d => ∀ q ∈ d.primeFactors, q < p), d at hsum
  omega

private theorem three_dvd_of_practical_mod_four {n : ℕ} (h : Practical n)
    (hn : 4 ≤ n) (hr : n % 4 = 2) : 3 ∣ n := by
  by_contra h3
  obtain ⟨s, hs, hsum⟩ := h.2 4 (hn.trans (le_divisor_sum h.1))
  have hsub : s ⊆ ({1, 2} : Finset ℕ) := by
    intro d hd
    have hdvd := (Nat.mem_divisors.mp (hs hd)).1
    have hdpos := Nat.pos_of_dvd_of_pos hdvd h.1
    have hdle : d ≤ ∑ e ∈ s, e := Finset.single_le_sum (f := id) (fun e _ => Nat.zero_le e) hd
    have hne3 : d ≠ 3 := by
      rintro rfl
      exact h3 hdvd
    have hne4 : d ≠ 4 := by
      rintro rfl
      have := Nat.mod_eq_zero_of_dvd hdvd
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hle := Finset.sum_le_sum_of_subset (f := id) hsub
  rw [show (∑ d ∈ ({1, 2} : Finset ℕ), id d) = 3 by decide] at hle
  change (∑ d ∈ s, d) ≤ 3 at hle
  omega

private theorem prime_mod_ne_zero {p d : ℕ} (hp : p.Prime) (hd : 2 ≤ d)
    (hlt : d < p) : p % d ≠ 0 := fun hz =>
  hlt.ne ((Nat.dvd_prime_two_le hp hd).mp (Nat.dvd_of_mod_eq_zero hz))

private theorem twin_center_mod_six {m : ℕ} (hm : 4 < m)
    (hleft : (m - 1).Prime) (hright : (m + 1).Prime) : m % 6 = 0 := by
  have h2 := prime_mod_ne_zero hright (by decide : 2 ≤ 2) (by omega)
  have h3l := prime_mod_ne_zero hleft (by decide : 2 ≤ 3) (by omega)
  have h3r := prime_mod_ne_zero hright (by decide : 2 ≤ 3) (by omega)
  have hd2 : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
  have hd3 : 3 ∣ m := by
    apply Nat.dvd_of_mod_eq_zero
    by_contra hn
    have hdecomp := Nat.mod_add_div m 3
    rcases (show m % 3 = 1 ∨ m % 3 = 2 by omega) with hl | hr
    · exact h3l (Nat.mod_eq_zero_of_dvd ⟨m / 3, by omega⟩)
    · exact h3r (Nat.mod_eq_zero_of_dvd ⟨m / 3 + 1, by omega⟩)
  exact Nat.mod_eq_zero_of_dvd ((by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd hd2 hd3)

private theorem prime_sandwich_mod_twelve {p : ℕ} (hp : p.Prime) (hlt : 4 < p)
    (hleft : Practical (p - 1)) (hright : Practical (p + 1)) : p % 12 = 5 ∨ p % 12 = 7 := by
  have hodd := prime_mod_ne_zero hp (by decide : 2 ≤ 2) (by omega)
  by_cases h : p % 4 = 1
  · have h3 := Nat.mod_eq_zero_of_dvd (three_dvd_of_practical_mod_four hright (by omega) (by omega))
    left
    omega
  · have h3 := Nat.mod_eq_zero_of_dvd (three_dvd_of_practical_mod_four hleft (by omega) (by omega))
    right
    omega

/-- The sufficiency direction of the Stewart–Sierpiński criterion. For each prime factor `p`,
the filtered divisors are precisely the divisors of the part supported on primes smaller than `p`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n →
  (∀ p ∈ n.primeFactors,
    p ≤ 1 + ∑ d ∈ n.divisors.filter (fun d => ∀ q ∈ d.primeFactors, q < p), d) → Practical n

/-- Unbounded twin-prime centers among multiples of six, with the indexed prime in either allowed
residue class and the three divisor-sum conditions given by the practical-number criterion. -/
def H2 : Prop := ∀ N : ℕ, ∃ k : ℕ, N < 6 * k ∧ 5 < 6 * k ∧
  (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧
  (pr (6 * k) % 12 = 5 ∨ pr (6 * k) % 12 = 7) ∧
  ∀ n ∈ ({6 * k, pr (6 * k) - 1, pr (6 * k) + 1} : Finset ℕ),
    ∀ p ∈ n.primeFactors,
      p ≤ 1 + ∑ d ∈ n.divisors.filter (fun d => ∀ q ∈ d.primeFactors, q < p), d

theorem screened_of_infinite (h : Set.Infinite {m : ℕ | T m}) : H2 := by
  intro N
  obtain ⟨m, hm, hlarge⟩ := h.exists_gt (max N 5)
  obtain ⟨hmpr, hml, hmr, hpl, hpr⟩ := hm
  have hm5 : 5 < m := lt_of_le_of_lt (le_max_right N 5) hlarge
  have hm6 := twin_center_mod_six (by omega) hml hmr
  obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hm6
  have hp : (pr (6 * k)).Prime := Nat.prime_nth_prime _
  have hidx : 6 * k - 1 ≤ pr (6 * k) :=
    Nat.le_nth fun hf => (Nat.infinite_setOfPred_prime hf).elim
  refine ⟨k, lt_of_le_of_lt (le_max_left N 5) hlarge, hm5, hml, hmr,
    prime_sandwich_mod_twelve hp (by omega) hpl hpr, ?_⟩
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · exact prime_factor_bounds hmpr
  · exact prime_factor_bounds hpl
  · exact prime_factor_bounds hpr

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257922.main := by
  intro hs h
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨k, hlarge, hk, hml, hmr, _, hbounds⟩ := h N
  have hp : (pr (6 * k)).Prime := Nat.prime_nth_prime _
  have hp2 := hp.two_le
  refine ⟨6 * k, ⟨?_, hml, hmr, ?_, ?_⟩, hlarge⟩
  · exact hs _ (by omega) (hbounds _ (by simp))
  · exact hs _ (by omega) (hbounds _ (by simp))
  · exact hs _ (by omega) (hbounds _ (by simp))

end OMA.R_oeis_a257922_R1
