import OMAStatements.S_oeis_a084727
import Mathlib

-- Credit: @para1lel

namespace OMA.R_oeis_a084727_R1

open OMA.S_oeis_a084727 (a candidate admissible)
open scoped BigOperators

/-- At difference one the polynomial gives the factorial plus one. -/
theorem candidate_one (n : ℕ) : candidate n 1 = n.factorial + 1 := by
  unfold candidate
  simp only [mul_one, Nat.factorial_eq_prod_range_add_one, add_comm]

private theorem candidate_mono (n : ℕ) : Monotone (candidate n) := by
  intro d e hde
  apply Nat.add_le_add_left
  exact Finset.prod_le_prod' fun i _ => Nat.add_le_add_left (Nat.mul_le_mul_left i hde) 1

private theorem lt_candidate {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d) : 2 < candidate n d := by
  have hf : 2 ∣ n.factorial := Nat.dvd_factorial (by decide) hn
  have hle : 2 ≤ n.factorial := Nat.le_of_dvd (Nat.factorial_pos _) hf
  have h := candidate_mono n (show 1 ≤ d by omega)
  rw [candidate_one] at h
  omega

/-- At any prime dividing the difference the candidate is congruent to two. -/
theorem mod_of_dvd_difference (n d q : ℕ) (hq : q ∣ d) : candidate n d ≡ 2 [MOD q] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).1
  have hd : (d : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hq
  simp [candidate, hd, one_add_one_eq_two]

/-- At a prime at most the degree plus one, a nonzero difference makes the product vanish. -/
theorem mod_of_small_prime {n d q : ℕ} (hp : q.Prime) (hqn : q ≤ n) (hqd : ¬ q ∣ d) :
    candidate n d ≡ 1 [MOD q] := by
  let : Fact q.Prime := ⟨hp⟩
  let r : ZMod q := -(d : ZMod q)⁻¹
  let i := r.val
  have hi : i ∈ Finset.range n := Finset.mem_range.2 (lt_of_lt_of_le (ZMod.val_lt r) hqn)
  have hd : (d : ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).1 hqd
  have hz : 1 + (i : ZMod q) * (d : ZMod q) = 0 := by
    dsimp [i]
    rw [ZMod.natCast_zmod_val]
    simp [r, hd]
  have hprod : ∏ j ∈ Finset.range n, (1 + (j : ZMod q) * (d : ZMod q)) = 0 :=
    Finset.prod_eq_zero hi hz
  apply (ZMod.natCast_eq_natCast_iff _ _ _).1
  simp [candidate, Nat.cast_prod, hprod]

/-- For odd differences, the candidate is coprime to the factorial and to the difference. -/
theorem coprime_sieve {n d : ℕ} (hd : Odd d) :
    (candidate n d).Coprime n.factorial ∧ (candidate n d).Coprime d := by
  have hnot : ∀ q, q.Prime → q ∣ d → ¬ q ∣ candidate n d := by
    intro q hp hqd hqc
    have he := (mod_of_dvd_difference n d q hqd).symm.trans (Nat.modEq_zero_iff_dvd.2 hqc)
    rcases (Nat.dvd_prime Nat.prime_two).1 (Nat.modEq_zero_iff_dvd.1 he) with h₁ | h₂
    · exact hp.ne_one h₁
    · exact hd.not_two_dvd_nat (h₂ ▸ hqd)
  refine ⟨Nat.Coprime.symm (Nat.coprime_of_dvd ?_), Nat.Coprime.symm (Nat.coprime_of_dvd hnot)⟩
  intro q hp hqfac hqc
  by_cases hqd : q ∣ d
  · exact hnot q hp hqd hqc
  · have hmod := mod_of_small_prime hp (hp.dvd_factorial.1 hqfac) hqd
    exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.1 (hmod.symm.trans (Nat.modEq_zero_iff_dvd.2 hqc)))

/-- Positive prime-producing differences are necessarily odd from the second index on. -/
theorem prime_difference_odd {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d) (hp : (candidate n d).Prime) : Odd d := by
  apply Nat.odd_iff.2
  by_contra! h
  have hdiv : 2 ∣ d := Nat.dvd_iff_mod_eq_zero.2 (by omega)
  have hmod := mod_of_dvd_difference n d 2 hdiv
  have htwo : 2 ∣ candidate n d :=
    Nat.modEq_zero_iff_dvd.1 (hmod.trans (Nat.modEq_zero_iff_dvd.2 (dvd_refl 2)))
  exact Nat.not_prime_of_dvd_of_lt htwo (by decide) (lt_candidate hn hd) hp

/-- Even after restricting to positive odd differences, no prime divides every candidate. -/
theorem no_fixed_prime {n q : ℕ} (hn : 2 ≤ n) (hq : q.Prime) :
    ∃ d : ℕ, 0 < d ∧ Odd d ∧ ¬ q ∣ candidate n d := by
  rcases hq.eq_two_or_odd with h | h
  · subst q
    refine ⟨1, by decide, by decide, ?_⟩
    have hs := mod_of_small_prime Nat.prime_two hn (by decide : ¬ 2 ∣ (1 : ℕ))
    intro hc
    exact (by decide : ¬ 2 ∣ (1 : ℕ))
      (Nat.modEq_zero_iff_dvd.1 (hs.symm.trans (Nat.modEq_zero_iff_dvd.2 hc)))
  · refine ⟨q, hq.pos, Nat.odd_iff.2 h, ?_⟩
    intro hc
    have hs := mod_of_dvd_difference n q q (dvd_refl q)
    have hq₂ : q ∣ 2 := Nat.modEq_zero_iff_dvd.1 (hs.symm.trans (Nat.modEq_zero_iff_dvd.2 hc))
    rcases (Nat.dvd_prime Nat.prime_two).1 hq₂ with h₁ | h₂
    · exact hq.ne_one h₁
    · omega

private def squareMod (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e =>
    let b := squareMod a m f (e / 2)
    if e % 2 = 0 then (b * b) % m else (b * b * a) % m

private theorem squareMod_correct (a m f e : ℕ) (he : e < 2 ^ f) :
    (squareMod a m f e : ZMod m) = (a : ZMod m) ^ e := by
  induction f generalizing e with
  | zero =>
    have h : e = 0 := by simpa using he
    simp [h, squareMod, ZMod.natCast_mod]
  | succ f ih =>
    rw [pow_succ] at he
    have hf := ih (e / 2) (by omega)
    rw [squareMod]
    split
    · rename_i hz
      simp only [ZMod.natCast_mod, Nat.cast_mul, hf, ← pow_add]
      congr 1
      omega
    · rename_i hz
      simp only [ZMod.natCast_mod, Nat.cast_mul, hf, ← pow_add, ← pow_succ]
      congr 1
      omega

private theorem prime_certificate (p g : ℕ) (factors : List ℕ)
    (hp : 1 < p) (hbound : p < 2 ^ 64)
    (hprod : factors.prod = p - 1)
    (hfull : squareMod g p 64 (p - 1) = 1)
    (hshort : ∀ q ∈ factors, q.Prime ∧ squareMod g p 64 ((p - 1) / q) ≠ 1) : p.Prime := by
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨hp⟩
  have hf := Nat.primeFactorsList_unique hprod (fun q hq => (hshort q hq).1)
  apply lucas_primality p (g : ZMod p)
  · rw [← squareMod_correct g p 64 (p - 1) (by omega), hfull, Nat.cast_one]
  · intro q hq hd
    have hmem := (Nat.mem_primeFactorsList (by omega : p - 1 ≠ 0)).2 ⟨hq, hd⟩
    have hshort' := (hshort q (hf.mem_iff.2 hmem)).2
    have he : (p - 1) / q < 2 ^ 64 := (Nat.div_le_self _ _).trans_lt (by omega)
    rw [← squareMod_correct g p 64 ((p - 1) / q) he]
    intro heq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_one] at hval
    have hlt : squareMod g p 64 ((p - 1) / q) < p := by
      unfold squareMod
      split <;> exact Nat.mod_lt _ (by omega)
    rw [Nat.mod_eq_of_lt hlt] at hval
    exact hshort' hval

private def initialDifference : Fin 12 → ℕ := ![1, 1, 1, 3, 7, 5, 5, 5, 7, 7, 1, 7]

private def initialValue : Fin 12 → ℕ :=
  ![2, 3, 7, 281, 76561, 576577, 17873857, 643458817, 337767408001, 21617114112001,
    39916801, 119715577952256001]

private theorem initial_candidate (i : Fin 12) :
    candidate (i.val + 1) (initialDifference i) = initialValue i := by
  have h : ∀ j : Fin 12, candidate (j.val + 1) (initialDifference j) = initialValue j := by
    unfold candidate initialDifference initialValue
    decide +kernel
  exact h i

private theorem initial_prime (i : Fin 12) : (initialValue i).Prime := by
  fin_cases i
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact prime_certificate 76561 17 [2, 2, 2, 2, 3, 5, 11, 29]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact prime_certificate 576577 10 [2, 2, 2, 2, 2, 2, 3, 3, 7, 11, 13]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact prime_certificate 17873857 29 [2, 2, 2, 2, 2, 2, 3, 3, 7, 11, 13, 31]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact prime_certificate 643458817 19 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 7, 11, 13, 31]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact prime_certificate 337767408001 23 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 5, 11, 19, 29, 43]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact prime_certificate 21617114112001 13
      [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 5, 11, 19, 29, 43]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact prime_certificate 39916801 26 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 7, 11]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact prime_certificate 119715577952256001 31
      [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 5, 5, 11, 13, 19, 29, 43, 71]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def earlierFactor : Fin 12 → Fin 3 → ℕ :=
  ![![1, 1, 1], ![1, 1, 1], ![1, 1, 1], ![5, 1, 1], ![11, 11, 67], ![7, 139, 1],
    ![71, 607, 1], ![61, 43, 1], ![19, 11213, 43], ![11, 23, 245129], ![1, 1, 1], ![13, 197, 47]]

private theorem earlier_composite (i : Fin 12) (d : ℕ) (hle : d < initialDifference i) :
    ¬ admissible (i.val + 1) d := by
  rintro ⟨hd, hp⟩
  have hnotzero : i.val ≠ 0 := by
    intro hi
    have he : i = (0 : Fin 12) := Fin.ext hi
    rw [he] at hle
    change d < 1 at hle
    omega
  have hodd := prime_difference_odd (by omega) hd hp
  have hmax : ∀ j : Fin 12, initialDifference j ≤ 7 := by unfold initialDifference; decide +kernel
  obtain ⟨k, hk⟩ := hodd
  have hk' : k < 3 := by have := hmax i; omega
  let j : Fin 3 := ⟨k, hk'⟩
  have he : d = 2 * j.val + 1 := by dsimp [j]; omega
  rw [he] at hle hp
  have hcert : ∀ ii : Fin 12, ∀ jj : Fin 3, 2 * jj.val + 1 < initialDifference ii →
      let p := candidate (ii.val + 1) (2 * jj.val + 1)
      let f := earlierFactor ii jj
      2 ≤ f ∧ f < p ∧ f ∣ p := by
    unfold candidate earlierFactor initialDifference
    decide +kernel
  obtain ⟨hf₁, hf₂, hf₃⟩ := hcert i j hle
  exact Nat.not_prime_of_dvd_of_lt hf₃ hf₁ hf₂ hp

/-- The first twelve values, with each least admissible difference certified. -/
theorem initial_terms (i : Fin 12) : a (i.val + 1) = some (initialValue i) := by
  classical
  have hp : admissible (i.val + 1) (initialDifference i) := by
    have hpos : ∀ j : Fin 12, 0 < initialDifference j := by unfold initialDifference; decide +kernel
    exact ⟨hpos i, initial_candidate i ▸ initial_prime i⟩
  unfold a
  split
  · rename_i h
    have he : Nat.find h = initialDifference i :=
      (Nat.find_eq_iff h).2 ⟨hp, fun d hd => earlier_composite i d hd⟩
    rw [he, initial_candidate]
  · rename_i h
    exact (h ⟨_, hp⟩).elim

private theorem some_of_admissible {n d : ℕ} (hd : admissible n d) : ∃ p, a n = some p := by
  unfold a
  split
  · exact ⟨_, rfl⟩
  · rename_i h
    exact (h ⟨d, hd⟩).elim

private theorem admissible_of_some {n : ℕ} (h : ∃ p, a n = some p) : ∃ d, admissible n d := by
  obtain ⟨p, hp⟩ := h
  unfold a at hp
  split at hp
  · assumption
  · contradiction

/-- Odd differences producing a prime at every remaining odd index. -/
def H1 : Prop := ∀ t : ℕ, ∃ k : ℕ, (candidate (2 * t + 13) (2 * k + 1)).Prime

/-- Odd differences producing a prime at every remaining even index. -/
def H2 : Prop := ∀ t : ℕ, ∃ k : ℕ, (candidate (2 * t + 14) (2 * k + 1)).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a084727.main := by
  intro h₁ h₂ n hn
  by_cases hs : n ≤ 12
  · let i : Fin 12 := ⟨n - 1, by omega⟩
    have he : i.val + 1 = n := by dsimp [i]; omega
    exact ⟨initialValue i, he ▸ initial_terms i⟩
  by_cases ho : n % 2 = 1
  · have he : n = 2 * ((n - 13) / 2) + 13 := by omega
    obtain ⟨k, hk⟩ := h₁ ((n - 13) / 2)
    exact some_of_admissible (n := n) (d := 2 * k + 1) ⟨by omega, he.symm ▸ hk⟩
  · have he : n = 2 * ((n - 14) / 2) + 14 := by omega
    obtain ⟨k, hk⟩ := h₂ ((n - 14) / 2)
    exact some_of_admissible (n := n) (d := 2 * k + 1) ⟨by omega, he.symm ▸ hk⟩

/-- The odd-difference prime-value assertions are also necessary. -/
theorem residual_iff : (type_of% @OMA.S_oeis_a084727.main) ↔ H1 ∧ H2 := by
  constructor
  · intro h
    constructor <;> intro t
    · obtain ⟨d, hd, hp⟩ := admissible_of_some (h (2 * t + 13) (by omega))
      obtain ⟨k, hk⟩ := prime_difference_odd (by omega) hd hp
      exact ⟨k, (show d = 2 * k + 1 by omega) ▸ hp⟩
    · obtain ⟨d, hd, hp⟩ := admissible_of_some (h (2 * t + 14) (by omega))
      obtain ⟨k, hk⟩ := prime_difference_odd (by omega) hd hp
      exact ⟨k, (show d = 2 * k + 1 by omega) ▸ hp⟩
  · rintro ⟨h₁, h₂⟩
    exact main h₁ h₂

end OMA.R_oeis_a084727_R1
