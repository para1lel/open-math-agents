import OMAStatements.S_oeis_a228956

namespace OMA.R_oeis_a228956_R1

open Equiv Equiv.Perm

private theorem full_cycle_order {n : ℕ} (hn : 0 < n) (p : Perm (Fin (n + 1)))
    (hcycle : p.cycleType.card = 1)
    (edges : ∀ x : Fin (n + 1), (2 * Int.natAbs ((x.val : ℤ) - ((p x).val : ℤ)) + 1).Prime ∧
      (2 * (x.val + (p x).val) + 1).Prime) :
    ∃ s : Perm (Fin (n + 1)), ∀ k : Fin (n + 1),
      (2 * Int.natAbs (((s k).val : ℤ) - ((s (k + 1)).val : ℤ)) + 1).Prime ∧
      (2 * ((s k).val + (s (k + 1)).val) + 1).Prime := by
  have support : p.support = Finset.univ := by
    ext x
    simp only [mem_support, Finset.mem_univ, iff_true]
    intro fixed
    have h := (edges x).1
    exact Nat.not_prime_one (by simpa [fixed] using h)
  have cycle : p.IsCycle := card_cycleType_eq_one.mp hcycle
  have typeEq : (finRotate (n + 1)).cycleType = p.cycleType := by
    rw [cycleType_finRotate_of_le (by omega), cycle.cycleType, support, Finset.card_univ,
      Fintype.card_fin]
  obtain ⟨s, conj⟩ := isConj_iff.mp (isConj_of_cycleType_eq typeEq)
  refine ⟨s, fun k => ?_⟩
  have eq : s (k + 1) = p (s k) := by
    have eval := congrArg (fun w : Perm (Fin (n + 1)) => w (s k)) conj
    simpa [mul_apply, finRotate_apply] using eval
  rw [eq]
  exact edges (s k)

/-- Hall's subset inequality for the bipartite relation of prime-compatible
successors. It gives a spanning directed cycle cover. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ S : Finset (Fin (n + 1)), S.card ≤
    (Finset.univ.filter fun y : Fin (n + 1) => ∃ x ∈ S,
      (2 * Int.natAbs ((x.val : ℤ) - (y.val : ℤ)) + 1).Prime ∧
      (2 * (x.val + y.val) + 1).Prime).card

/-- A compatible cycle cover with more than one cycle can be rewired to have
strictly fewer cycles, while keeping both prime tests at every changed edge. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ p : Perm (Fin (n + 1)), 1 < p.cycleType.card →
    (∀ x : Fin (n + 1), (2 * Int.natAbs ((x.val : ℤ) - ((p x).val : ℤ)) + 1).Prime ∧
      (2 * (x.val + (p x).val) + 1).Prime) →
    ∃ r : Perm (Fin (n + 1)), (p * r).cycleType.card < p.cycleType.card ∧
      ∀ x : Fin (n + 1), r x ≠ x →
        (2 * Int.natAbs ((x.val : ℤ) - ((p (r x)).val : ℤ)) + 1).Prime ∧
        (2 * (x.val + (p (r x)).val) + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a228956.main := by
  intro hall rewire n hn
  by_cases small : n < 5
  · interval_cases n <;> decide +kernel
  have hlarge : 5 ≤ n := by omega
  let R (x y : Fin (n + 1)) : Prop :=
    (2 * Int.natAbs ((x.val : ℤ) - (y.val : ℤ)) + 1).Prime ∧ (2 * (x.val + y.val) + 1).Prime
  let _ : DecidableRel R := fun x y => by dsimp [R]; infer_instance
  have hHall : ∀ S : Finset (Fin (n + 1)), S.card ≤
      (Finset.univ.filter fun y => ∃ x ∈ S, R x y).card := by
    simpa only [R] using hall n hlarge
  have matchCover : ∃ f : Fin (n + 1) → Fin (n + 1), Function.Injective f ∧ ∀ x, R x (f x) := by
    apply (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp
    intro S
    convert hHall S using 2
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨f, inj, hf⟩ := matchCover
  let p : Perm (Fin (n + 1)) := Equiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩
  have covers (b : ℕ) (existsCover : ∃ q : Perm (Fin (n + 1)),
      (∀ x, R x (q x)) ∧ q.cycleType.card ≤ b) :
      ∃ q : Perm (Fin (n + 1)), (∀ x, R x (q x)) ∧ q.cycleType.card = 1 := by
    induction b using Nat.strong_induction_on with
    | h b ih =>
      obtain ⟨q, hq, le⟩ := existsCover
      have pos : 0 < q.cycleType.card := by
        apply card_cycleType_pos.mpr
        intro id
        have bad := hq 0
        exact Nat.not_prime_one (by simpa [id, R] using bad.1)
      by_cases one : q.cycleType.card = 1
      · exact ⟨q, hq, one⟩
      · obtain ⟨r, strict, changed⟩ := rewire n hlarge q (by omega) hq
        apply ih (q * r).cycleType.card (strict.trans_le le)
        refine ⟨q * r, fun x => ?_, le_rfl⟩
        change R x (q (r x))
        by_cases fixed : r x = x
        · simpa only [fixed] using hq x
        · exact changed x fixed
  obtain ⟨q, hq, one⟩ := covers p.cycleType.card ⟨p, hf, le_rfl⟩
  exact full_cycle_order hn q one hq

end OMA.R_oeis_a228956_R1
