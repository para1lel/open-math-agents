import OMAStatements.S_oeis_a094044

-- Reduction oeis-a094044.R1 of A094044: Alternate prime and nonprime numbers not included earlier such that every concatenation of a pair of terms is a prime: a(2n) is no
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a094044_R1

open OMA.S_oeis_a094044 (a cat)

/-- A prime suffix has at least `k` opportunities at the steps that choose primes. -/
def H1 : Prop := ∀ k : ℕ, Odd k → ¬ 5 ∣ k → k.Prime →
  ∃ S : Finset ℕ, k ≤ S.card ∧ ∀ n ∈ S, n % 2 = 0 ∧ (cat (a n) k).Prime

/-- A nonprime suffix has at least `k` opportunities at the steps that choose nonprimes. -/
def H2 : Prop := ∀ k : ℕ, Odd k → ¬ 5 ∣ k → ¬ k.Prime →
  ∃ S : Finset ℕ, k ≤ S.card ∧ ∀ n ∈ S, n % 2 = 1 ∧ (cat (a n) k).Prime

open OMA.S_oeis_a094044 (chain)

private theorem next_eq (n : ℕ) : a (n + 1) =
    sInf {m : ℕ | 0 < m ∧ m ∉ chain n ∧
      (if n % 2 = 0 then m.Prime else ¬ m.Prime) ∧
      ∀ x ∈ (chain n).getLast?, (cat x m).Prime} := by
  simp [a, chain]

private theorem chain_succ (n : ℕ) : chain (n + 1) = chain n ++ [a (n + 1)] := by
  rw [next_eq, chain]

private theorem mem_chain {k n : ℕ} : k ∈ chain n ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ a i = k := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    rw [chain_succ, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨i, hi, hin, hik⟩ | heq)
      · exact ⟨i, hi, Nat.le_succ_of_le hin, hik⟩
      · exact ⟨n + 1, by omega, le_rfl, heq.symm⟩
    · rintro ⟨i, hi, hin, hik⟩
      by_cases heq : i = n + 1
      · exact Or.inr (heq ▸ hik.symm)
      · exact Or.inl ⟨i, hi, by omega, hik⟩

/-- If the suffix has not appeared, every compatible step must choose a fresh
positive value strictly below it. There are at most `k - 1` such steps. -/
private theorem skipped_count {k : ℕ} (hk : 0 < k) (S : Finset ℕ)
    (hmissing : ¬ ∃ i : ℕ, 1 ≤ i ∧ a i = k)
    (hop : ∀ n ∈ S, (if n % 2 = 0 then k.Prime else ¬ k.Prime) ∧ (cat (a n) k).Prime) :
    S.card ≤ k - 1 := by
  have huse {n : ℕ} (hn : n ∈ S) :
      0 < a (n + 1) ∧ a (n + 1) < k ∧ a (n + 1) ∉ chain n := by
    let candidates : Set ℕ := {m | 0 < m ∧ m ∉ chain n ∧
      (if n % 2 = 0 then m.Prime else ¬ m.Prime) ∧ ∀ x ∈ (chain n).getLast?, (cat x m).Prime}
    have hnext : a (n + 1) = sInf candidates := next_eq n
    have hvalid : k ∈ candidates := by
      refine ⟨hk, ?_, (hop n hn).1, ?_⟩
      · intro hkn
        obtain ⟨i, hi, _, hik⟩ := mem_chain.mp hkn
        exact hmissing ⟨i, hi, hik⟩
      · intro x hx
        have hlast : (chain n).getLast? = some x := by simpa using hx
        have hax : a n = x := by simp [a, hlast]
        simpa only [hax] using (hop n hn).2
    have hchosen : a (n + 1) ∈ candidates := hnext.symm ▸ Nat.sInf_mem ⟨k, hvalid⟩
    have hle : a (n + 1) ≤ k := hnext.symm ▸ Nat.sInf_le hvalid
    exact ⟨hchosen.1, lt_of_le_of_ne hle (fun heq => hmissing ⟨n + 1, by omega, heq⟩), hchosen.2.1⟩
  let f (n : ℕ) := a (n + 1)
  have hmap : S.image f ⊆ Finset.Ico 1 k := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_Ico.mpr ⟨(huse hn).1, (huse hn).2.1⟩
  have hinj : Set.InjOn f (↑S : Set ℕ) := by
    intro n hn m hm heq
    rcases lt_trichotomy n m with h | h | h
    · exact ((huse hm).2.2 (mem_chain.mpr ⟨n + 1, by omega, by omega, heq⟩)).elim
    · exact h
    · exact ((huse hn).2.2 (mem_chain.mpr ⟨m + 1, by omega, by omega, heq.symm⟩)).elim
  have hcard := Finset.card_le_card hmap
  rwa [Finset.card_image_of_injOn hinj, Nat.card_Ico] at hcard

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a094044.main := by
  intro h₁ h₂ k hk h₅
  have hkpos := hk.pos
  by_contra hmissing
  by_cases hp : k.Prime
  · obtain ⟨S, hcard, hacts⟩ := h₁ k hk h₅ hp
    have hbound := skipped_count hkpos S hmissing (fun n hn => by
      obtain ⟨hn₂, hprime⟩ := hacts n hn
      exact ⟨by simp [hn₂, hp], hprime⟩)
    omega
  · obtain ⟨S, hcard, hacts⟩ := h₂ k hk h₅ hp
    have hbound := skipped_count hkpos S hmissing (fun n hn => by
      obtain ⟨hn₂, hprime⟩ := hacts n hn
      exact ⟨by simp [hn₂, hp], hprime⟩)
    omega

end OMA.R_oeis_a094044_R1
