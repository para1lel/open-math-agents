import OMAReductions.R_Erdos889_erdos_889_variants_general_R2
import Mathlib

-- Step Erdos889.erdos_889.variants.general.R2.H1
-- Credit: @para1lel

/-
Independent proof of hypothesis H1 of Erdos889.erdos_889.variants.general.R2:
for every fixed `l : ℕ`, `v_l l (m! - l) → ⊤` as `m → ∞`.
For any target `b : ℕ`, we construct by induction a finite set `S` of `b + 1` primes
strictly greater than `l` via Euclid's infinitude of primes. For all `m ≥ max l (S.sup id)`,
every `p ∈ S` divides `(m! - l) + l = m!` and cannot divide `(m! - l) + i` for `i < l`
(otherwise `p ∣ l - i` with `0 < l - i ≤ l < p`), giving `b + 1 ≤ v (m! - l) l ≤ v_l l (m! - l)`.
-/

namespace OMA.E889R2H1

open Filter Topology Finset

private lemma exists_finset_primes_gt (l : ℕ) :
    ∀ k : ℕ, ∃ S : Finset ℕ, S.card = k ∧ ∀ p ∈ S, p.Prime ∧ l < p
  | 0 => ⟨∅, rfl, by simp⟩
  | k + 1 => by
    obtain ⟨S, hcard, hS⟩ := exists_finset_primes_gt l k
    obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max l (S.sup id) + 1)
    have hp_not_mem : p ∉ S := by
      intro hmem
      have hle : p ≤ S.sup id := Finset.le_sup (f := id) hmem
      have hmax : S.sup id ≤ max l (S.sup id) := le_max_right _ _
      omega
    refine ⟨insert p S, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hp_not_mem, hcard]
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hqS
      · exact ⟨hp_prime, by omega⟩
      · exact hS q hqS

private lemma main_proof : OMA.R_Erdos889_erdos_889_variants_general_R2.H1 := by
  intro l
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro b
  obtain ⟨S, hcard, hS⟩ := exists_finset_primes_gt l (b + 1)
  refine eventually_atTop.mpr ⟨max l (S.sup id), fun m hm => ?_⟩
  have hlm : l ≤ m := (le_max_left _ _).trans hm
  have hl_fac : l ≤ m.factorial := hlm.trans (Nat.self_le_factorial m)
  have hadd : m.factorial - l + l = m.factorial := Nat.sub_add_cancel hl_fac
  have hsub : S ⊆ ((m.factorial - l) + l).primeFactors.filter
      (fun p => ∀ i ∈ Finset.range l, ¬ p ∣ (m.factorial - l) + i) := by
    intro p hpS
    obtain ⟨hp_prime, hlp⟩ := hS p hpS
    have hpm : p ≤ m := (Finset.le_sup (f := id) hpS).trans ((le_max_right _ _).trans hm)
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [hadd, Nat.mem_primeFactors]
      exact ⟨hp_prime, Nat.dvd_factorial hp_prime.pos hpm, Nat.factorial_ne_zero m⟩
    · intro i hi hdvd_i
      have hil : i < l := Finset.mem_range.mp hi
      have hdvd_fac : p ∣ (m.factorial - l + i) + (l - i) := by
        have heq : (m.factorial - l + i) + (l - i) = m.factorial := by omega
        rw [heq]
        exact Nat.dvd_factorial hp_prime.pos hpm
      have hdvd_diff : p ∣ l - i := (Nat.dvd_add_right hdvd_i).mp hdvd_fac
      have hp_le : p ≤ l - i := Nat.le_of_dvd (by omega) hdvd_diff
      omega
  have hv_ge : b + 1 ≤ Erdos889.v (m.factorial - l) l := by
    rw [← hcard]
    exact Finset.card_le_card hsub
  have hv_le_vl : (Erdos889.v (m.factorial - l) l : ℕ∞) ≤ Erdos889.v_l l (m.factorial - l) :=
    le_iSup₂ (f := fun k (_ : k ≥ l) => (Erdos889.v (m.factorial - l) k : ℕ∞)) l le_rfl
  exact (ENat.natCast_lt_natCast.mpr (by omega : b < Erdos889.v (m.factorial - l) l)).trans_le
    hv_le_vl

end OMA.E889R2H1

theorem OMA.solution : OMA.R_Erdos889_erdos_889_variants_general_R2.H1 :=
  OMA.E889R2H1.main_proof
