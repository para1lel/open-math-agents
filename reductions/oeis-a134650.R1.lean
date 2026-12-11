import OMAStatements.S_oeis_a134650

namespace OMA.R_oeis_a134650_R1

open OMA.S_oeis_a134650

private theorem primes_increasing : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem sums_increasing :
    StrictMono (fun i => Nat.nth Nat.Prime i + Nat.nth Nat.Prime (i + 1)) := by
  intro i j hij
  exact Nat.add_lt_add (primes_increasing hij) (primes_increasing (by omega : i + 1 < j + 1))

private theorem odd_nth_prime {i : ℕ} (hi : 0 < i) : Odd (Nat.nth Nat.Prime i) := by
  have h := primes_increasing hi
  rw [Nat.nth_prime_zero_eq_two] at h
  exact Nat.odd_iff.mpr ((Nat.prime_nth_prime i).eq_two_or_odd.resolve_left (by omega))

private theorem even_sum {i : ℕ} (hi : 0 < i) :
    Even (Nat.nth Nat.Prime i + Nat.nth Nat.Prime (i + 1)) :=
  (odd_nth_prime hi).add_odd (odd_nth_prime (by omega))

/-- An even consecutive-prime sum has its midpoint strictly between its endpoints.
The prime-count rank of the midpoint therefore recovers the upper endpoint. -/
theorem midpoint_rank {i t : ℕ} (hi : 0 < i)
    (ht : t = Nat.nth Nat.Prime i + Nat.nth Nat.Prime (i + 1)) :
    Nat.count Nat.Prime (t / 2) = i + 1 ∧ ¬ (t / 2).Prime := by
  have hlt := primes_increasing (Nat.lt_succ_self i)
  change Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i + 1) at hlt
  have hev := even_sum hi
  rw [← ht] at hev
  obtain ⟨k, hk⟩ := hev
  have hl : Nat.nth Nat.Prime i < t / 2 := by omega
  have hr : t / 2 < Nat.nth Nat.Prime (i + 1) := by omega
  have ha : ¬ Nat.count Nat.Prime (t / 2) ≤ i := fun h =>
    hl.not_ge ((Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp h)
  have hb : Nat.count Nat.Prime (t / 2) ≤ i + 1 :=
    (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mpr hr.le
  have he : Nat.count Nat.Prime (t / 2) = i + 1 := by omega
  refine ⟨he, fun hp => ?_⟩
  have heq := Nat.nth_count hp
  rw [he] at heq
  exact hr.ne heq.symm

/-- For each smaller summand, one rank query identifies the only possible complementary pair. -/
theorem representation_iff {n : ℕ} (hn : 2 ≤ n) :
    let p := Nat.nth Nat.Prime
    let s := p n + p (n + 1)
    (∃ x y : ℕ, IsConsecSum x ∧ IsConsecSum y ∧ s = x + y) ↔
      ∃ i : ℕ, 0 < i ∧ i < n ∧ 2 * (p i + p (i + 1)) ≤ s ∧
        let t := s - (p i + p (i + 1))
        let k := Nat.count Nat.Prime (t / 2)
        1 < k ∧ ¬ (t / 2).Prime ∧ t = p (k - 1) + p k := by
  let p := Nat.nth Nat.Prime
  let s := p n + p (n + 1)
  have hs : 12 ≤ s := by
    have h := sums_increasing.monotone hn
    change Nat.nth Nat.Prime 2 + Nat.nth Nat.Prime 3 ≤ s at h
    rw [Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven] at h
    exact h
  have hse := even_sum (show 0 < n by omega)
  change Even s at hse
  have hordered {i j : ℕ} (hij : i ≤ j) (hsum : s = (p i + p (i + 1)) + (p j + p (j + 1))) :
      ∃ i : ℕ, 0 < i ∧ i < n ∧ 2 * (p i + p (i + 1)) ≤ s ∧
        let t := s - (p i + p (i + 1))
        let k := Nat.count Nat.Prime (t / 2)
        1 < k ∧ ¬ (t / 2).Prime ∧ t = p (k - 1) + p k := by
    have hp0 : p 0 + p (0 + 1) = 5 := by simp [p, Nat.nth_prime_one_eq_three]
    have hi : 0 < i := by
      by_contra! hz
      have e : i = 0 := by omega
      subst i
      rw [hp0] at hsum
      by_cases hj : j = 0
      · subst j
        rw [hp0] at hsum
        omega
      · have hje := even_sum (Nat.pos_of_ne_zero hj)
        change Even (p j + p (j + 1)) at hje
        obtain ⟨u, hu⟩ := hse
        obtain ⟨v, hv⟩ := hje
        omega
    have hj := hi.trans_le hij
    have hle := sums_increasing.monotone hij
    change p i + p (i + 1) ≤ p j + p (j + 1) at hle
    have hpos : 0 < p j := (Nat.prime_nth_prime j).pos
    have hsmall : p i + p (i + 1) < s := by omega
    have hin : i < n := sums_increasing.lt_iff_lt.mp hsmall
    let t := s - (p i + p (i + 1))
    have ht : t = p j + p (j + 1) := by dsimp [t]; omega
    obtain ⟨hk, hcomp⟩ := midpoint_rank hj ht
    refine ⟨i, hi, hin, by omega, ?_⟩
    change 1 < Nat.count Nat.Prime (t / 2) ∧ ¬ (t / 2).Prime ∧ _
    rw [hk, Nat.add_sub_cancel]
    exact ⟨by omega, hcomp, ht⟩
  constructor
  · rintro ⟨x, y, ⟨i, rfl⟩, ⟨j, rfl⟩, h⟩
    rcases le_total i j with hij | hji
    · exact hordered hij h
    · exact hordered hji (h.trans (Nat.add_comm _ _))
  · rintro ⟨i, _, _, hi, h⟩
    let t := s - (p i + p (i + 1))
    let k := Nat.count Nat.Prime (t / 2)
    have hk : 1 < k := h.1
    have ht : t = p (k - 1) + p k := h.2.2
    refine ⟨p i + p (i + 1), t, ⟨i, rfl⟩, ⟨k - 1, ?_⟩, ?_⟩
    · change t = p (k - 1) + p (k - 1 + 1)
      rwa [show k - 1 + 1 = k by omega]
    · change 2 * (p i + p (i + 1)) ≤ s at hi
      change s = (p i + p (i + 1)) + (s - (p i + p (i + 1)))
      omega

/-- Eventually each target divisible by three passes a complementary midpoint test. -/
def H1 : Prop := ∃ B : ℕ, ∀ n ≥ B,
  let p := Nat.nth Nat.Prime
  let s := p n + p (n + 1)
  s % 3 = 0 → ∃ i : ℕ, 0 < i ∧ i < n ∧ 2 * (p i + p (i + 1)) ≤ s ∧
    let t := s - (p i + p (i + 1))
    let k := Nat.count Nat.Prime (t / 2)
    1 < k ∧ ¬ (t / 2).Prime ∧ t = p (k - 1) + p k

/-- Eventually each target outside the zero residue passes the same test. -/
def H2 : Prop := ∃ B : ℕ, ∀ n ≥ B,
  let p := Nat.nth Nat.Prime
  let s := p n + p (n + 1)
  s % 3 ≠ 0 → ∃ i : ℕ, 0 < i ∧ i < n ∧ 2 * (p i + p (i + 1)) ≤ s ∧
    let t := s - (p i + p (i + 1))
    let k := Nat.count Nat.Prime (t / 2)
    1 < k ∧ ¬ (t / 2).Prime ∧ t = p (k - 1) + p k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a134650.main := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  let N := max 2 (max A B)
  let p := Nat.nth Nat.Prime
  refine (Set.finite_Iic (p N + p (N + 1))).subset ?_
  rintro m ⟨⟨n, rfl⟩, hm⟩
  change p n + p (n + 1) ≤ p N + p (N + 1)
  by_contra! hn
  have hin : N < n := sums_increasing.lt_iff_lt.mp hn
  have hn₂ : 2 ≤ n := (le_max_left 2 _).trans hin.le
  have hAn : A ≤ n := (le_max_left A B).trans ((le_max_right 2 _).trans hin.le)
  have hBn : B ≤ n := (le_max_right A B).trans ((le_max_right 2 _).trans hin.le)
  apply hm
  apply (representation_iff hn₂).mpr
  by_cases hr : (p n + p (n + 1)) % 3 = 0
  · exact hA n hAn hr
  · exact hB n hBn hr

/-- Finiteness is equivalent to the two eventual complementary rank tests. -/
theorem target_iff_rank_tests : (type_of% @OMA.S_oeis_a134650.main) ↔ H1 ∧ H2 := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => main h₁ h₂⟩
  obtain ⟨M, hM⟩ := h.bddAbove
  let N := max 2 (M + 1)
  let p := Nat.nth Nat.Prime
  have represent (n : ℕ) (hn : N ≤ n) :
      ∃ x y : ℕ, IsConsecSum x ∧ IsConsecSum y ∧ p n + p (n + 1) = x + y := by
    by_contra hbad
    have hb := hM (show p n + p (n + 1) ∈
        {m : ℕ | IsConsecSum m ∧ ¬ ∃ x y : ℕ, IsConsecSum x ∧ IsConsecSum y ∧ m = x + y}
      from ⟨⟨n, rfl⟩, hbad⟩)
    have hl : M + 1 ≤ n := (le_max_right 2 _).trans hn
    have hnp := primes_increasing.id_le n
    change n ≤ p n at hnp
    omega
  have ht (n : ℕ) (hn : N ≤ n) : 2 ≤ n := (le_max_left 2 _).trans hn
  exact ⟨⟨N, fun n hn _ => (representation_iff (ht n hn)).mp (represent n hn)⟩,
    ⟨N, fun n hn _ => (representation_iff (ht n hn)).mp (represent n hn)⟩⟩

end OMA.R_oeis_a134650_R1
