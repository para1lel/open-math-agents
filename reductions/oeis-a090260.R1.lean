import OMAStatements.S_oeis_a090260

-- Reduction oeis-a090260.R1 of A090260.
-- Credit: @para1lel

namespace OMA.R_oeis_a090260_R1

open OMA.S_oeis_a090260 (a concat)

private theorem next_mem {n : ℕ} (h : 0 < a (n + 1)) :
    0 < a (n + 1) ∧ (∀ i ≤ n, a i ≠ a (n + 1)) ∧
      (concat (concat (a (n + 1)) (a n)) (a (n + 1))).Prime := by
  let C : Set ℕ := {x | 0 < x ∧ (∀ i ≤ n, a i ≠ x) ∧ (concat (concat x (a n)) x).Prime}
  have heq : a (n + 1) = sInf C := by rw [a]
  have hm : a (n + 1) ∈ C := heq ▸ Nat.sInf_mem (Nat.nonempty_of_pos_sInf (heq ▸ h))
  exact hm

private theorem next_le {n x : ℕ} (hx : 0 < x) (hfresh : ∀ i ≤ n, a i ≠ x)
    (hp : (concat (concat x (a n)) x).Prime) : a (n + 1) ≤ x := by
  rw [a]
  exact Nat.sInf_le (s := {y | 0 < y ∧ (∀ i ≤ n, a i ≠ y) ∧ (concat (concat y (a n)) y).Prime})
    ⟨hx, hfresh, hp⟩

private theorem next_pos {n x : ℕ} (hx : 0 < x) (hfresh : ∀ i ≤ n, a i ≠ x)
    (hp : (concat (concat x (a n)) x).Prime) : 0 < a (n + 1) := by
  rw [a]
  let C : Set ℕ := {y | 0 < y ∧ (∀ i ≤ n, a i ≠ y) ∧ (concat (concat y (a n)) y).Prime}
  have hm : sInf C ∈ C := Nat.sInf_mem ⟨x, hx, hfresh, hp⟩
  exact hm.1

/-- Once the least-choice set is empty, all later terms are zero. -/
theorem zero_absorbing {n : ℕ} (h : a n = 0) : a (n + 1) = 0 := by
  by_contra! hn
  obtain ⟨hpos, hfresh, hp⟩ := next_mem (Nat.pos_of_ne_zero hn)
  have hne : a (n + 1) ≠ 1 := by
    intro heq
    exact hfresh 0 (Nat.zero_le n) (by simpa [a] using heq.symm)
  rw [h] at hp
  let x := a (n + 1)
  have heq : x * (10 ^ (Nat.digits 10 x).length + 1) = concat (concat x 0) x := by
    simp [concat, Nat.digits_zero, Nat.mul_add]
  have hpow : 0 < (10 : ℕ) ^ (Nat.digits 10 x).length := by positivity
  exact Nat.not_prime_of_mul_eq heq hne (by omega) hp

private theorem zero_of_le {n k : ℕ} (hn : a n = 0) (h : n ≤ k) : a k = 0 := by
  induction h with
  | refl => exact hn
  | step _ ih => exact zero_absorbing ih

/-- A positive sequence of greedy choices has no repeated terms. -/
theorem injective_of_positive (h : ∀ n : ℕ, 0 < a n) : Function.Injective a := by
  have hlt (i j : ℕ) (hij : i < j) : a i ≠ a j := by
    cases j with
    | zero => omega
    | succ n => exact (next_mem (h (n + 1))).2.1 i (by omega)
  intro i j heq
  rcases lt_trichotomy i j with hl | he | hg
  · exact False.elim (hlt i j hl heq)
  · exact he
  · exact False.elim (hlt j i hg heq.symm)

/-- The greedy step always has at least one available prime sandwich. -/
def H1 : Prop := ∀ n : ℕ, ∃ x : ℕ, 0 < x ∧ (∀ i ≤ n, a i ≠ x) ∧
  (concat (concat x (a n)) x).Prime

/-- After any prefix missing a coprime target, there is a prime sandwich for that target. -/
def H2 : Prop := ∀ m N : ℕ, 0 < m → Nat.Coprime m 10 → (∀ i ≤ N, a i ≠ m) →
  ∃ n : ℕ, N ≤ n ∧ (concat (concat m (a n)) m).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a090260.main := by
  intro h₁ h₂ m hm hcop
  by_contra! hmiss
  have hall (n : ℕ) : 0 < a n := by
    cases n with
    | zero => simp [a]
    | succ n =>
      obtain ⟨x, hx, hfresh, hp⟩ := h₁ n
      exact next_pos hx hfresh hp
  have hinj := injective_of_positive hall
  let S : Set ℕ := {n | (concat (concat m (a n)) m).Prime}
  have hS : S.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨n, hn, hp⟩ := h₂ m (N + 1) hm hcop (fun i _ => hmiss i)
    exact ⟨n, hp, by omega⟩
  let f : ℕ → ℕ := fun n => a (n + 1)
  have hf : Function.Injective f := fun _ _ he => Nat.succ.inj (hinj he)
  have hfin : (f ⁻¹' Set.Iic m).Finite := (Set.finite_Iic m).preimage hf.injOn
  exact hS (hfin.subset fun n hn => next_le hm (fun i _ => hmiss i) hn)

/-- Coverage also implies continued greedy steps and prime opportunities after missing prefixes. -/
theorem conditions_of_target (h : type_of% @OMA.S_oeis_a090260.main) : H1 ∧ H2 := by
  have hall (n : ℕ) : 0 < a n := by
    by_contra! hn
    have hz : a n = 0 := by omega
    let C : Set ℕ := {m | 0 < m ∧ Nat.Coprime m 10}
    have hinf : C.Infinite := by
      apply Set.infinite_of_forall_exists_gt
      intro N
      refine ⟨1 + 10 * N, ⟨by omega, ?_⟩, by omega⟩
      rw [Nat.coprime_add_mul_left_left]
      exact Nat.coprime_one_left 10
    have hfin : (a '' Set.Iio n).Finite := (Set.finite_Iio n).image a
    apply hinf (hfin.subset ?_)
    intro m hm
    obtain ⟨j, hj⟩ := h m hm.1 hm.2
    have hjn : j < n := by
      by_contra! hge
      have hj0 := zero_of_le hz hge
      have hm0 := hm.1
      omega
    exact ⟨j, hjn, hj⟩
  constructor
  · intro n
    exact ⟨a (n + 1), next_mem (hall (n + 1))⟩
  · intro m N hm hcop hmiss
    obtain ⟨j, hj⟩ := h m hm hcop
    have hlt : N < j := by
      by_contra! hle
      exact hmiss j hle hj
    cases j with
    | zero => omega
    | succ n => exact ⟨n, by omega, hj ▸ (next_mem (hall (n + 1))).2.2⟩

end OMA.R_oeis_a090260_R1
