import OMAStatements.S_oeis_a094540

/-!
Source: https://oeis.org/A094540
Credit: @Dugongue

Digits six and eight can occur only among even perfect numbers. The
Euclid–Euler correspondence identifies these digits with Mersenne exponents
congruent to one and three modulo four, respectively, with exponent two
contributing a single extra six. Odd perfect numbers do not affect the ratio.
-/

namespace OMA.R_oeis_a094540_R1

open Filter ArithmeticFunction
open scoped Topology

/- The next four lemmas use Aaron Anderson's Euclid–Euler proof from
`Archive.Wiedijk100Theorems.PerfectNumbers` (Apache 2.0). -/
private theorem sigma_two_pow (k : ℕ) : ArithmeticFunction.sigma 1 (2 ^ k) = mersenne (k + 1) := by
  simp_rw [sigma_one_apply, mersenne, ← one_add_one_eq_two, ← geom_sum_mul_add 1 (k + 1)]
  norm_num

private theorem split_two_pow {n : ℕ} (hn : 0 < n) : ∃ k m : ℕ, n = 2 ^ k * m ∧ ¬Even m := by
  have h := Nat.finiteMultiplicity_iff.2 ⟨Nat.prime_two.ne_one, hn⟩
  obtain ⟨m, hm⟩ := pow_multiplicity_dvd 2 n
  refine ⟨multiplicity 2 n, m, hm, ?_⟩
  rw [even_iff_two_dvd]
  have hg := h.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
  contrapose hg
  rcases hg with ⟨k, rfl⟩
  exact ⟨k, by rw [pow_succ, mul_assoc, ← hm]⟩

private theorem perfect_of_mersenne (k : ℕ) (hp : (mersenne (k + 1)).Prime) :
    Nat.Perfect (2 ^ k * mersenne (k + 1)) := by
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul, ← mul_assoc, ← pow_succ', ← sigma_one_apply,
    mul_comm, isMultiplicative_sigma.map_mul_of_coprime ((Odd.coprime_two_right (by simp)).pow_right _),
    sigma_two_pow]
  · simp [hp, sigma_one_apply]
  · positivity

private theorem mersenne_of_even_perfect {n : ℕ} (hev : Even n) (hp : Nat.Perfect n) :
    ∃ k : ℕ, (mersenne (k + 1)).Prime ∧ n = 2 ^ k * mersenne (k + 1) := by
  have hn := hp.2
  rcases split_two_pow hn with ⟨k, m, rfl, hm⟩
  use k
  rw [even_iff_two_dvd] at hm
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hn, ← sigma_one_apply,
    isMultiplicative_sigma.map_mul_of_coprime (Nat.prime_two.coprime_pow_of_not_dvd hm).symm,
    sigma_two_pow, ← mul_assoc, ← pow_succ'] at hp
  obtain ⟨j, rfl⟩ := ((Odd.coprime_two_right (by simp)).pow_right _).dvd_of_dvd_mul_left
    (Dvd.intro _ hp)
  rw [← mul_assoc, mul_comm _ (mersenne _), mul_assoc] at hp
  have h := mul_left_cancel₀ (by positivity) hp
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, ← succ_mersenne, add_mul,
    one_mul, add_comm] at h
  have hj := add_left_cancel h
  cases Nat.sum_properDivisors_dvd (by rw [hj]; exact ⟨mersenne (k + 1), by ring⟩) with
  | inl h₁ =>
    have hj₁ : j = 1 := hj.symm.trans h₁
    rw [hj₁, mul_one, Nat.sum_properDivisors_eq_one_iff_prime] at h₁
    simp [h₁, hj₁]
  | inr h₁ =>
    have hcon := hj.symm.trans h₁
    rw [← one_mul j, ← mul_assoc, mul_one] at hcon
    have hcon' := mul_right_cancel₀ ?_ hcon
    · exfalso
      cases k with
      | zero =>
        apply hm
        rw [← hcon', pow_zero, one_mul, one_mul] at hev
        rw [← hcon', one_mul]
        exact even_iff_two_dvd.mp hev
      | succ k =>
        apply ne_of_lt _ hcon'
        rw [mersenne, ← Nat.pred_eq_sub_one, Nat.lt_pred_iff, ← pow_one (Nat.succ 1)]
        exact pow_lt_pow_right₀ (Nat.lt_succ_self 1) (Nat.succ_lt_succ k.succ_pos)
    · contrapose hm
      simp [hm]

private theorem perfect_map_mono : StrictMono (fun k : ℕ => 2 ^ k * mersenne (k + 1)) := by
  intro k l hkl
  have hk : 0 < mersenne (k + 1) := by
    simpa only [show mersenne 0 = 0 by decide] using strictMono_mersenne (Nat.zero_lt_succ k)
  have hpow : (2 : ℕ) ^ k < 2 ^ l := Nat.pow_lt_pow_right (by decide) hkl
  exact (Nat.mul_lt_mul_of_pos_right hpow hk).trans_le
    (Nat.mul_le_mul_left _ (strictMono_mersenne.monotone (by omega)))

private theorem power_four_residue (j : ℕ) : (2 : ℕ) ^ (4 * (j + 1)) ≡ 6 [MOD 10] := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 4 * (j + 1 + 1) = 4 * (j + 1) + 4 by omega, pow_add]
    exact (ih.mul_right (2 ^ 4)).trans (by decide)

private theorem power_two_residue (j : ℕ) : (2 : ℕ) ^ (4 * j + 2) ≡ 4 [MOD 10] := by
  cases j with
  | zero => decide
  | succ j =>
    rw [pow_add]
    exact ((power_four_residue j).mul_right (2 ^ 2)).trans (by decide)

private theorem digit_of_power_residue (k a : ℕ) (ha : 1 ≤ a)
    (h : (2 : ℕ) ^ k ≡ a [MOD 10]) :
    2 ^ k * mersenne (k + 1) ≡ a * (2 * a - 1) [MOD 10] := by
  rw [mersenne, pow_succ']
  have hp : 1 ≤ (2 : ℕ) * 2 ^ k := Nat.succ_le_of_lt (by positivity)
  exact h.mul ((h.mul_left 2).sub hp (by omega) (Nat.ModEq.refl 1))

private theorem perfect_digits (k : ℕ) (hp : (mersenne (k + 1)).Prime) :
    ((2 ^ k * mersenne (k + 1)) % 10 = 6 ↔ k = 1 ∨ k % 4 = 0) ∧
    ((2 ^ k * mersenne (k + 1)) % 10 = 8 ↔ k % 4 = 2) := by
  have hk : 0 < k := by have := hp.of_mersenne.two_le; omega
  by_cases h₁ : k = 1
  · subst k
    decide
  have heven : k % 2 = 0 := by
    obtain ⟨j, hj⟩ := hp.of_mersenne.odd_of_ne_two (by omega)
    omega
  have hres : k % 4 = 0 ∨ k % 4 = 2 := by omega
  rcases hres with h₀ | h₂
  · have heq : k = 4 * ((k / 4 - 1) + 1) := by omega
    have hh : (2 : ℕ) ^ k ≡ 6 [MOD 10] := heq ▸ power_four_residue (k / 4 - 1)
    have hd := (digit_of_power_residue k 6 (by decide) hh).trans (show 6 * (2 * 6 - 1) ≡ 6 [MOD 10] by decide)
    change _ % 10 = 6 at hd
    simp [hd, h₀, h₁]
  · have heq : k = 4 * (k / 4) + 2 := by omega
    have hh : (2 : ℕ) ^ k ≡ 4 [MOD 10] := heq ▸ power_two_residue (k / 4)
    have hd := (digit_of_power_residue k 4 (by decide) hh).trans (show 4 * (2 * 4 - 1) ≡ 8 [MOD 10] by decide)
    change _ % 10 = 8 at hd
    simp [hd, h₂, h₁]

private theorem count_transfer (f : ℕ → ℕ) (hf : Function.Injective f) (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] (n m : ℕ)
    (hcut : ∀ k, k < n ↔ f k < m)
    (hmem : ∀ v, Q v ↔ ∃ k, P k ∧ f k = v) : Nat.count P n = Nat.count Q m := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  refine Finset.card_bij (fun k _ => f k) ?_ (fun _ _ _ _ eq => hf eq) ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨(hcut k).1 hk.1, (hmem _).2 ⟨k, hk.2, rfl⟩⟩
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_range] at hv
    obtain ⟨k, hk, rfl⟩ := (hmem _).1 hv.2
    exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 ((hcut k).2 hv.1), hk⟩, rfl⟩

private theorem extra_two (n : ℕ) (hn : 1 < n) :
    Nat.count (fun k => (mersenne (k + 1)).Prime ∧ (k = 1 ∨ k % 4 = 0)) n =
    Nat.count (fun k => (mersenne (k + 1)).Prime ∧ k % 4 = 0) n + 1 := by
  simp only [Nat.count_eq_card_filter_range]
  have heq : (Finset.range n).filter (fun k => (mersenne (k + 1)).Prime ∧ (k = 1 ∨ k % 4 = 0)) =
      insert 1 ((Finset.range n).filter (fun k => (mersenne (k + 1)).Prime ∧ k % 4 = 0)) := by
    ext k
    by_cases h : k = 1
    · subst k
      have hp : (mersenne (1 + 1)).Prime := by decide
      simp [hp, hn]
    · simp [h]
  rw [heq, Finset.card_insert_of_notMem (by simp)]

/-- Infinitely many Mersenne-prime exponents are three modulo four. -/
def H1 : Prop := {k : ℕ | (mersenne (k + 1)).Prime ∧ k % 4 = 2}.Infinite

/-- Among Mersenne-prime exponents below a common bound, the ratio of
class one to class three modulo four tends to three halves. -/
def H2 : Prop := Tendsto (fun m : ℕ =>
    (Nat.count (fun k => (mersenne (k + 1)).Prime ∧ k % 4 = 0) m : ℝ) /
    Nat.count (fun k => (mersenne (k + 1)).Prime ∧ k % 4 = 2) m) atTop (𝓝 (3 / 2))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a094540.main := by
  intro h₁ h₂
  classical
  let f := fun k : ℕ => 2 ^ k * mersenne (k + 1)
  let P₆ := fun k : ℕ => (mersenne (k + 1)).Prime ∧ (k = 1 ∨ k % 4 = 0)
  let P₈ := fun k : ℕ => (mersenne (k + 1)).Prime ∧ k % 4 = 2
  have hp₈ : (Set.ofPred P₈).Infinite := h₁
  have hperfect : (Set.ofPred Nat.Perfect).Infinite := by
    apply Set.infinite_of_injective_forall_mem (f := fun n => f (Nat.nth P₈ n))
      (perfect_map_mono.injective.comp (Nat.nth_injective hp₈))
    intro n
    exact perfect_of_mersenne _ (Nat.nth_mem_of_infinite hp₈ n).1
  let N := Nat.nth Nat.Perfect
  have hNat : Tendsto N atTop atTop := (Nat.nth_strictMono hperfect).tendsto_atTop
  have hf : StrictMono f := perfect_map_mono
  let exists_cut := fun n : ℕ => show ∃ k, N n ≤ f k from ⟨N n, hf.id_le _⟩
  let C := fun n : ℕ => Nat.find (exists_cut n)
  have hC : ∀ n k, k < C n ↔ f k < N n := by
    intro n k
    refine ⟨fun h => lt_of_not_ge (Nat.find_min (exists_cut n) h), fun h => ?_⟩
    by_contra! hle
    exact (not_le_of_gt h) ((Nat.find_spec (exists_cut n)).trans (hf.monotone hle))
  have hCtop : Tendsto C atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [hNat.eventually_gt_atTop (f k)] with n hn
    exact ((hC n k).2 hn).le
  have hcount (d : ℕ) (P : ℕ → Prop) [DecidablePred P] (hd : Even d)
      (hP : ∀ k, P k ↔ (mersenne (k + 1)).Prime ∧ f k % 10 = d) (n : ℕ) :
      ((Finset.range n).filter fun j => OMA.S_oeis_a094540.a j = d).card = Nat.count P (C n) := by
    let Q := fun v : ℕ => Nat.Perfect v ∧ v % 10 = d
    have hQ : ∀ v, Q v ↔ ∃ k, P k ∧ f k = v := by
      intro v
      constructor
      · rintro ⟨hv, hvd⟩
        have hev : Even v := by
          rcases hd with ⟨a, ha⟩
          exact ⟨v / 10 * 5 + a, by omega⟩
        obtain ⟨k, hk, rfl⟩ := mersenne_of_even_perfect hev hv
        exact ⟨k, (hP k).2 ⟨hk, hvd⟩, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨perfect_of_mersenne k ((hP k).1 hk).1, ((hP k).1 hk).2⟩
    rw [count_transfer f hf.injective P Q _ _ (hC n) hQ, ← Nat.count_eq_card_filter_range]
    refine count_transfer N (Nat.nth_injective hperfect) _ Q n (N n)
      (fun _ => (Nat.nth_lt_nth hperfect).symm) ?_
    intro v
    constructor
    · rintro ⟨hv, hvd⟩
      obtain ⟨j, -, rfl⟩ := Nat.exists_lt_card_nth_eq hv
      exact ⟨j, hvd, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Nat.nth_mem_of_infinite hperfect j, hj⟩
  have h6 := hcount 6 P₆ (by decide) (fun k => ⟨
    fun ⟨hp, hr⟩ => ⟨hp, (perfect_digits k hp).1.2 hr⟩,
    fun ⟨hp, hd⟩ => ⟨hp, (perfect_digits k hp).1.1 hd⟩⟩)
  have h8 := hcount 8 P₈ (by decide) (fun k => ⟨
    fun ⟨hp, hr⟩ => ⟨hp, (perfect_digits k hp).2.2 hr⟩,
    fun ⟨hp, hd⟩ => ⟨hp, (perfect_digits k hp).2.1 hd⟩⟩)
  have hdiverge : Tendsto (Nat.count P₈) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (Nat.count_monotone P₈) fun b =>
      ⟨Nat.nth P₈ b, (Nat.count_nth_of_infinite hp₈ b).ge⟩
  have hcast : Tendsto (fun n : ℕ => (Nat.count P₈ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hdiverge
  have hlimit := ((h₂.add (hcast.const_div_atTop (1 : ℝ))).comp hCtop)
  rw [add_zero] at hlimit
  refine hlimit.congr' ?_
  filter_upwards [hCtop.eventually_gt_atTop 1] with n hn
  simp only [Function.comp_apply, h6 n, h8 n]
  rw [extra_two _ hn, Nat.cast_add, Nat.cast_one, add_div]

end OMA.R_oeis_a094540_R1
