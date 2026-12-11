import OMAStatements.S_oeis_a100481

namespace OMA.R_oeis_a100481_R1

open OMA.S_oeis_a100481 (a largestPrimeFactor)

private theorem count_step (n : ℕ) :
    Nat.primeCounting (n + 1) = Nat.primeCounting n + if (n + 1).Prime then 1 else 0 :=
  Nat.count_succ _ _

private theorem image_strict : StrictMono (fun n : ℕ => n + Nat.primeCounting n) := by
  intro x y hxy
  have hc := Nat.monotone_primeCounting hxy.le
  change x + Nat.primeCounting x < y + Nat.primeCounting y
  omega

/-- The positive values missed by n + π(n) are exactly the primes plus their zero-based ranks. -/
theorem in_image_iff (m : ℕ) (hm : 0 < m) :
    (∃ n : ℕ, 1 ≤ n ∧ n + Nat.primeCounting n = m) ↔
    ∀ j : ℕ, m ≠ Nat.nth Nat.Prime j + j := by
  have hskip (j : ℕ) :
      let q := Nat.nth Nat.Prime j
      q - 1 + Nat.primeCounting (q - 1) = q + j - 1 ∧
      q + Nat.primeCounting q = q + j + 1 := by
    dsimp only
    have hq := Nat.prime_nth_prime j
    have hprev : Nat.primeCounting (Nat.nth Nat.Prime j - 1) = j := by simp
    have he : Nat.nth Nat.Prime j - 1 + 1 = Nat.nth Nat.Prime j := by
      have := hq.two_le
      omega
    have hcount := count_step (Nat.nth Nat.Prime j - 1)
    rw [he, hprev, if_pos hq] at hcount
    omega
  constructor
  · rintro ⟨n, _, hn⟩ j rfl
    let q := Nat.nth Nat.Prime j
    obtain ⟨hl, hr⟩ := hskip j
    change n + Nat.primeCounting n = q + j at hn
    change q - 1 + Nat.primeCounting (q - 1) = q + j - 1 at hl
    change q + Nat.primeCounting q = q + j + 1 at hr
    by_cases h : n < q
    · have hh : n + Nat.primeCounting n ≤ q - 1 + Nat.primeCounting (q - 1) :=
        image_strict.monotone (by omega : n ≤ q - 1)
      have hq := Nat.add_two_le_nth_prime j
      change j + 2 ≤ q at hq
      omega
    · have hh : q + Nat.primeCounting q ≤ n + Nat.primeCounting n :=
        image_strict.monotone (by omega : q ≤ n)
      omega
  · intro h
    let n := Nat.find (show ∃ n : ℕ, m ≤ n + Nat.primeCounting n from ⟨m, by omega⟩)
    have hn : m ≤ n + Nat.primeCounting n := Nat.find_spec (show ∃ n : ℕ,
      m ≤ n + Nat.primeCounting n from ⟨m, by omega⟩)
    have hnpos : 0 < n := by
      by_contra! hnzero
      have he : n = 0 := by omega
      simp [he] at hn
      omega
    have hmin : ¬ m ≤ n - 1 + Nat.primeCounting (n - 1) :=
      Nat.find_min (show ∃ n : ℕ, m ≤ n + Nat.primeCounting n from ⟨m, by omega⟩)
        (by omega : n - 1 < n)
    have hstep := count_step (n - 1)
    rw [show n - 1 + 1 = n by omega] at hstep
    by_cases hp : n.Prime
    · rw [if_pos hp] at hstep
      have hrank : Nat.nth Nat.Prime (Nat.primeCounting (n - 1)) = n := by
        rw [Nat.primeCounting_sub_one]
        exact Nat.nth_count hp
      have hneq := h (Nat.primeCounting (n - 1))
      rw [hrank] at hneq
      exact ⟨n, by omega, by omega⟩
    · rw [if_neg hp] at hstep
      exact ⟨n, by omega, by omega⟩

/-- The largest prime factor is p exactly when p divides the value and every prime divisor is at most p. -/
theorem largest_factor_iff {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) :
    largestPrimeFactor m = p ↔ p ∣ m ∧ ∀ q : ℕ, q.Prime → q ∣ m → q ≤ p := by
  unfold largestPrimeFactor
  constructor
  · intro h
    have hne : m.primeFactors.Nonempty := by
      by_contra! hempty
      rw [hempty, Finset.sup_empty] at h
      have ht := hp.two_le
      change 0 = p at h
      omega
    obtain ⟨q, hq, he⟩ := Finset.exists_mem_eq_sup _ hne id
    have heq : p = q := h.symm.trans he
    exact ⟨(Nat.mem_primeFactors.mp (heq.symm ▸ hq)).2.1, fun q hq hqd =>
      h ▸ Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hq, hqd, hm⟩)⟩
  · rintro ⟨hd, hall⟩
    apply le_antisymm
    · exact Finset.sup_le fun q hq => hall q (Nat.mem_primeFactors.mp hq).1 (Nat.mem_primeFactors.mp hq).2.1
    · exact Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hp, hd, hm⟩)

private theorem largest_two_iff {m : ℕ} (hm : 0 < m) :
    largestPrimeFactor m = 2 ↔ ∃ k > 0, m = 2 ^ k := by
  constructor
  · intro h
    obtain ⟨hd, hall⟩ := (largest_factor_iff hm.ne' Nat.prime_two).mp h
    have he : m.primeFactors = {2} := by
      ext p
      simp only [Finset.mem_singleton]
      constructor
      · intro hp
        obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
        have hle := hall p hpp hpd
        have hge := hpp.two_le
        omega
      · rintro rfl
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hm.ne'⟩
    have hprod := Nat.prod_primeFactors_pow_factorization hm.ne'
    rw [he, Finset.prod_singleton] at hprod
    refine ⟨m.factorization 2, ?_, hprod⟩
    by_contra! hk
    have hzero : m.factorization 2 = 0 := by omega
    rw [hzero, pow_zero] at hprod
    omega
  · rintro ⟨k, hk, rfl⟩
    simp [largestPrimeFactor, Nat.primeFactors_prime_pow hk.ne' Nat.prime_two]

/-- An even missed value above two has an odd zero-based prime rank. -/
theorem omitted_even_rank {m j : ℕ} (hm : 2 < m) (h2 : 2 ∣ m)
    (h : m = Nat.nth Nat.Prime j + j) : Odd j := by
  have hq := Nat.prime_nth_prime j
  have he : Nat.nth Nat.Prime j ≠ 2 := by
    intro he
    have hr := Nat.primeCounting'_nth_eq j
    rw [he, show Nat.primeCounting' 2 = 0 by decide] at hr
    omega
  have hord := hq.eq_two_or_odd.resolve_left he
  have hj : j % 2 = 1 := by omega
  exact ⟨j / 2, by omega⟩

private theorem arbitrarily_large_images {p : ℕ}
    (h : ∀ B : ℕ, ∃ m > B, largestPrimeFactor m = p ∧
      ∀ j : ℕ, m ≠ Nat.nth Nat.Prime j + j) : {n : ℕ | 1 ≤ n ∧ a n = p}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨m, hm, hfactor, hskip⟩ := h (B + Nat.primeCounting B)
  obtain ⟨n, hn, he⟩ := (in_image_iff m (by omega)).mpr hskip
  have hgreater : B < n := by
    by_contra! hle
    have hc := image_strict.monotone hle
    change n + Nat.primeCounting n ≤ B + Nat.primeCounting B at hc
    omega
  exact ⟨n, ⟨hn, by simpa [a, he] using hfactor⟩, hgreater⟩

/-- Arbitrarily large powers of two avoid the omitted values at odd zero-based prime ranks. -/
def H1 : Prop := ∀ B : ℕ, ∃ k : ℕ, 2 < 2 ^ k ∧ B < 2 ^ k ∧
  ∀ j : ℕ, Odd j → 2 ^ k ≠ Nat.nth Nat.Prime j + j

/-- For each odd prime p, arbitrarily large positive p-smooth multiples of p
avoid every value of the skipped prime-rank sequence. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ B : ℕ, ∃ m > B,
  p ∣ m ∧ (∀ q : ℕ, q.Prime → q ∣ m → q ≤ p) ∧
  ∀ j : ℕ, m ≠ Nat.nth Nat.Prime j + j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a100481.main := by
  intro h₁ h₂ p hp
  apply arbitrarily_large_images
  intro B
  by_cases hp2 : p = 2
  · subst p
    obtain ⟨k, hk, hB, hskip⟩ := h₁ B
    have hk0 : k ≠ 0 := by intro he; simp [he] at hk
    have hd : 2 ∣ 2 ^ k := dvd_pow (dvd_refl _) hk0
    refine ⟨2 ^ k, hB, (largest_two_iff (by omega)).mpr ⟨k, by omega, rfl⟩, fun j he => ?_⟩
    exact hskip j (omitted_even_rank hk hd he) he
  · obtain ⟨m, hm, hd, hall, hskip⟩ := h₂ p hp hp2 B
    exact ⟨m, hm, (largest_factor_iff (by omega) hp).mpr ⟨hd, hall⟩, hskip⟩

/-- The smooth-number avoidance problems are equivalent to the original conjecture. -/
theorem target_iff_avoidance : (type_of% @OMA.S_oeis_a100481.main) ↔ H1 ∧ H2 := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => main h₁ h₂⟩
  have hex (p B : ℕ) (hp : p.Prime) : ∃ m > B, largestPrimeFactor m = p ∧
      ∀ j : ℕ, m ≠ Nat.nth Nat.Prime j + j := by
    obtain ⟨n, ⟨hn, he⟩, hB⟩ := (h p hp).exists_gt B
    let m := n + Nat.primeCounting n
    exact ⟨m, by dsimp [m]; omega, he, (in_image_iff m (by dsimp [m]; omega)).mp ⟨n, hn, rfl⟩⟩
  constructor
  · intro B
    obtain ⟨m, hm, hfac, hskip⟩ := hex 2 (B + 2) Nat.prime_two
    obtain ⟨k, _, rfl⟩ := (largest_two_iff (by omega)).mp hfac
    exact ⟨k, by omega, by omega, fun j _ => hskip j⟩
  · intro p hp _ B
    obtain ⟨m, hm, hfac, hskip⟩ := hex p B hp
    obtain ⟨hd, hall⟩ := (largest_factor_iff (by omega) hp).mp hfac
    exact ⟨m, hm, hd, hall, hskip⟩

end OMA.R_oeis_a100481_R1
