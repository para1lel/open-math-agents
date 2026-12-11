import OMAStatements.S_oeis_a237524

/-!
The band `2*k+2 ≤ n ≤ 4*k+3` has witnesses with even product and totient
exactly `2^k`. Two fixed blocks extend the finite seeds. Doubling every
entry multiplies the totient of an even product by `2^k`.
-/

namespace OMA.R_oeis_a237524_R1

private def Rep (k n t : ℕ) : Prop :=
  ∃ w : List ℕ, w.length = k ∧ (∀ x ∈ w, 0 < x) ∧ w.sum = n ∧
    2 ∣ w.prod ∧ w.prod.totient = t ^ k

private def phiSmall (n : ℕ) : ℕ := Nat.count (fun j => n.gcd j = 1) n

private theorem phiSmall_eq (n : ℕ) : phiSmall n = n.totient := by
  change Nat.count (Nat.Coprime n) n = n.totient
  rw [Nat.count_eq_card_filter_range, Nat.totient]

private def seeds3 : Array (List ℕ × ℕ × ℕ) := #[
  ([2, 2, 4], 4, 1),
  ([1, 4, 4], 4, 1),
  ([1, 4, 5], 2, 5),
  ([1, 2, 8], 4, 1),
  ([1, 3, 8], 3, 3),
  ([1, 2, 10], 2, 5),
  ([1, 3, 10], 1, 15),
  ([1, 2, 12], 3, 3)
]

private def seeds4 : Array (List ℕ × ℕ × ℕ) := #[
  ([2, 2, 2, 4], 5, 1),
  ([1, 2, 4, 4], 5, 1),
  ([1, 2, 4, 5], 3, 5),
  ([1, 2, 2, 8], 5, 1),
  ([1, 1, 4, 8], 5, 1),
  ([1, 1, 5, 8], 3, 5),
  ([1, 1, 4, 10], 3, 5),
  ([1, 2, 2, 12], 4, 3),
  ([1, 1, 4, 12], 4, 3),
  ([1, 1, 5, 12], 2, 15)
]

private def seeds5 : Array (List ℕ × ℕ × ℕ) := #[
  ([2, 2, 2, 2, 4], 6, 1),
  ([1, 2, 2, 4, 4], 6, 1),
  ([1, 1, 4, 4, 4], 6, 1),
  ([1, 2, 2, 2, 8], 6, 1),
  ([1, 1, 2, 4, 8], 6, 1),
  ([1, 1, 2, 5, 8], 4, 5),
  ([1, 1, 2, 4, 10], 4, 5),
  ([1, 1, 1, 8, 8], 6, 1),
  ([1, 1, 2, 4, 12], 5, 3),
  ([1, 1, 1, 8, 10], 4, 5),
  ([1, 1, 2, 2, 16], 6, 1),
  ([1, 1, 1, 4, 16], 6, 1)
]

private def seeds6 : Array (List ℕ × ℕ × ℕ) := #[
  ([2, 2, 2, 2, 2, 4], 7, 1),
  ([1, 2, 2, 2, 4, 4], 7, 1),
  ([1, 1, 2, 4, 4, 4], 7, 1),
  ([1, 2, 2, 2, 2, 8], 7, 1),
  ([1, 1, 2, 2, 4, 8], 7, 1),
  ([1, 1, 1, 4, 4, 8], 7, 1),
  ([1, 1, 1, 4, 5, 8], 5, 5),
  ([1, 1, 1, 2, 8, 8], 7, 1),
  ([1, 1, 1, 3, 8, 8], 6, 3),
  ([1, 1, 1, 2, 8, 10], 5, 5),
  ([1, 1, 2, 2, 2, 16], 7, 1),
  ([1, 1, 1, 2, 4, 16], 7, 1),
  ([1, 1, 1, 2, 4, 17], 3, 17),
  ([1, 1, 1, 2, 6, 16], 6, 3)
]

private def seeds7 : Array (List ℕ × ℕ × ℕ) := #[
  ([2, 2, 2, 2, 2, 2, 4], 8, 1),
  ([1, 2, 2, 2, 2, 4, 4], 8, 1),
  ([1, 1, 2, 2, 4, 4, 4], 8, 1),
  ([1, 1, 1, 4, 4, 4, 4], 8, 1),
  ([1, 1, 2, 2, 2, 4, 8], 8, 1),
  ([1, 1, 1, 2, 4, 4, 8], 8, 1),
  ([1, 1, 1, 2, 4, 5, 8], 6, 5),
  ([1, 1, 1, 2, 2, 8, 8], 8, 1),
  ([1, 1, 1, 1, 4, 8, 8], 8, 1),
  ([1, 1, 1, 1, 5, 8, 8], 6, 5),
  ([1, 1, 2, 2, 2, 2, 16], 8, 1),
  ([1, 1, 1, 2, 2, 4, 16], 8, 1),
  ([1, 1, 1, 1, 4, 4, 16], 8, 1),
  ([1, 1, 1, 1, 4, 4, 17], 4, 17),
  ([1, 1, 1, 1, 2, 8, 16], 8, 1),
  ([1, 1, 1, 1, 2, 8, 17], 4, 17)
]

private def seeds8 : Array (List ℕ × ℕ × ℕ) := #[
  ([2, 2, 2, 2, 2, 2, 2, 4], 9, 1),
  ([1, 2, 2, 2, 2, 2, 4, 4], 9, 1),
  ([1, 1, 2, 2, 2, 4, 4, 4], 9, 1),
  ([1, 1, 1, 2, 4, 4, 4, 4], 9, 1),
  ([1, 1, 2, 2, 2, 2, 4, 8], 9, 1),
  ([1, 1, 1, 2, 2, 4, 4, 8], 9, 1),
  ([1, 1, 1, 1, 4, 4, 4, 8], 9, 1),
  ([1, 1, 1, 2, 2, 2, 8, 8], 9, 1),
  ([1, 1, 1, 1, 2, 4, 8, 8], 9, 1),
  ([1, 1, 1, 1, 2, 5, 8, 8], 7, 5),
  ([1, 1, 2, 2, 2, 2, 2, 16], 9, 1),
  ([1, 1, 1, 1, 1, 8, 8, 8], 9, 1),
  ([1, 1, 1, 1, 2, 4, 4, 16], 9, 1),
  ([1, 1, 1, 1, 1, 8, 8, 10], 7, 5),
  ([1, 1, 1, 1, 2, 2, 8, 16], 9, 1),
  ([1, 1, 1, 1, 1, 4, 8, 16], 9, 1),
  ([1, 1, 1, 1, 1, 4, 8, 17], 5, 17),
  ([1, 1, 1, 1, 1, 4, 10, 16], 7, 5)
]

private def seed (k i : ℕ) : List ℕ × ℕ × ℕ :=
  match k with
  | 3 => seeds3[i]!
  | 4 => seeds4[i]!
  | 5 => seeds5[i]!
  | 6 => seeds6[i]!
  | 7 => seeds7[i]!
  | 8 => seeds8[i]!
  | _ => ([], 0, 0)

private def checkSeed (k i : ℕ) : Bool :=
  let (w, e, m) := seed k i
  decide (w.length = k ∧ w.sum = 2 * k + 2 + i ∧ 0 < e ∧ Nat.gcd 2 m = 1 ∧
    w.prod = 2 ^ e * m ∧ 2 ^ (e - 1) * phiSmall m = 2 ^ k) &&
    w.all fun x => decide (0 < x)

private theorem checkSeed_sound {k i : ℕ} (h : checkSeed k i = true) :
    Rep k (2 * k + 2 + i) 2 := by
  cases hs : seed k i with
  | mk w pair =>
    obtain ⟨e, m⟩ := pair
    simp only [checkSeed, hs, Bool.and_eq_true_iff, decide_eq_true_eq] at h
    obtain ⟨⟨hlen, hsum, he, hc, hprod, hphi⟩, hpos⟩ := h
    have hh : e = e - 1 + 1 := by omega
    have hdiv : 2 ∣ 2 ^ e := by rw [hh, pow_succ']; exact dvd_mul_right _ _
    refine ⟨w, hlen, fun x hx => of_decide_eq_true (List.all_eq_true.mp hpos x hx), hsum, ?_, ?_⟩
    · rw [hprod]; exact dvd_mul_of_dvd_left hdiv _
    · rw [hprod, Nat.totient_mul ((Nat.coprime_pow_left_iff he 2 m).mpr hc),
        Nat.totient_prime_pow Nat.prime_two he]
      simpa only [Nat.reduceSub, mul_one, phiSmall_eq] using hphi

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checkedSeed3 : ((List.range 8).all (checkSeed 3)) = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checkedSeed4 : ((List.range 10).all (checkSeed 4)) = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checkedSeed5 : ((List.range 12).all (checkSeed 5)) = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checkedSeed6 : ((List.range 14).all (checkSeed 6)) = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checkedSeed7 : ((List.range 16).all (checkSeed 7)) = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checkedSeed8 : ((List.range 18).all (checkSeed 8)) = true := by decide

private theorem checkedSeed (k : ℕ) (hk : 3 ≤ k) (hu : k ≤ 8) :
    ((List.range (2 * k + 2)).all (checkSeed k)) = true := by
  interval_cases k
  · exact checkedSeed3
  · exact checkedSeed4
  · exact checkedSeed5
  · exact checkedSeed6
  · exact checkedSeed7
  · exact checkedSeed8

private theorem phi_scale (d p : ℕ) (hp : 2 ∣ p) :
    (2 ^ d * p).totient = 2 ^ d * p.totient := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_assoc, Nat.totient_mul_of_prime_of_dvd Nat.prime_two
      (dvd_mul_of_dvd_right hp _), ih, ← mul_assoc]

private theorem append_power {k n : ℕ} (h : Rep k n 2) (v : List ℕ)
    (hv : ∀ x ∈ v, 0 < x) (hp : v.prod = 2 ^ v.length) :
    Rep (k + v.length) (n + v.sum) 2 := by
  obtain ⟨w, hw, hpos, hs, he, hphi⟩ := h
  refine ⟨w ++ v, by simp [hw], ?_, by simp [hs], ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hpos x hx
    · exact hv x hx
  · rw [List.prod_append]; exact dvd_mul_of_dvd_left he _
  · rw [List.prod_append, hp, mul_comm w.prod (2 ^ v.length), phi_scale _ _ he, hphi, pow_add, mul_comm]

private theorem append_two {k n : ℕ} (h : Rep k n 2) : Rep (k + 1) (n + 2) 2 := by
  exact append_power h [2] (by simp) (by decide)

private theorem append_six {k n : ℕ} (h : Rep k n 2) : Rep (k + 6) (n + 24) 2 := by
  exact append_power h [1, 1, 1, 1, 4, 16] (by simp) (by decide)

/-- Every total in the band has an even-product witness with totient `2^k`. -/
theorem band (k n : ℕ) (hk : 3 ≤ k) (hl : 2 * k + 2 ≤ n) (hu : n ≤ 4 * k + 3) :
    Rep k n 2 := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    by_cases hb : k ≤ 8
    · let i := n - (2 * k + 2)
      have hi : i < 2 * k + 2 := by dsimp [i]; omega
      have hc := List.all_eq_true.mp (checkedSeed k hk hb) i (List.mem_range.mpr hi)
      have hn : 2 * k + 2 + i = n := by dsimp [i]; omega
      exact hn ▸ checkSeed_sound hc
    · by_cases hm : n ≤ 4 * k + 1
      · have hr := append_two (ih (k - 1) (by omega) (n - 2) (by omega) (by omega) (by omega))
        have he : k - 1 + 1 = k := by omega
        have hn : n - 2 + 2 = n := by omega
        rwa [he, hn] at hr
      · have hr := append_six (ih (k - 6) (by omega) (n - 24) (by omega) (by omega) (by omega))
        have he : k - 6 + 6 = k := by omega
        have hn : n - 24 + 24 = n := by omega
        rwa [he, hn] at hr

private theorem sum_double (w : List ℕ) : (w.map (2 * ·)).sum = 2 * w.sum := by
  induction w with
  | nil => rfl
  | cons x w ih => simp [ih, Nat.mul_add]

private theorem prod_double (w : List ℕ) : (w.map (2 * ·)).prod = 2 ^ w.length * w.prod := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih, pow_succ]
    ac_rfl

private theorem double {k n t : ℕ} (h : Rep k n t) : Rep k (2 * n) (2 * t) := by
  obtain ⟨w, hw, hpos, hs, he, hphi⟩ := h
  refine ⟨w.map (2 * ·), by simpa using hw, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact Nat.mul_pos (by decide) (hpos x hx)
  · rw [sum_double, hs]
  · rw [prod_double]; exact dvd_mul_of_dvd_right he _
  · rw [prod_double, hw, phi_scale _ _ he, hphi, mul_pow]

private theorem asFunction {k n t : ℕ} (h : Rep k n t) :
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧
      ∃ u : ℕ, Nat.totient (∏ i, x i) = u ^ k := by
  obtain ⟨w, rfl, hp, hs, _, ht⟩ := h
  refine ⟨w.get, fun i => hp _ (List.get_mem _ _), ?_, t, ?_⟩
  · rw [← List.sum_ofFn, List.ofFn_get, hs]
  · rwa [← List.prod_ofFn, List.ofFn_get]

/-- Odd totals beyond the certified band, for triples. -/
def H1 : Prop := ∀ n : ℕ, 15 < n → n % 2 = 1 → ∃ t : ℕ, Rep 3 n t

/-- Odd totals beyond the certified band, for all larger arities. -/
def H2 : Prop := ∀ k n : ℕ, 4 ≤ k → 4 * k + 3 < n → n % 2 = 1 → ∃ t : ℕ, Rep k n t

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237524.main := by
  intro h₁ h₂ k n hk hn
  have lift (n : ℕ) (hn : 2 * k + 1 < n) : ∃ t : ℕ, Rep k n t := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hb : n ≤ 4 * k + 3
      · exact ⟨2, band k n hk (by omega) hb⟩
      · by_cases ho : n % 2 = 1
        · by_cases h : k = 3
          · subst k; exact h₁ n (by omega) ho
          · exact h₂ k n (by omega) (by omega) ho
        · obtain ⟨t, ht⟩ := ih (n / 2) (by omega) (by omega)
          have he : 2 * (n / 2) = n := by omega
          exact ⟨2 * t, he ▸ double ht⟩
  obtain ⟨t, ht⟩ := lift n hn
  exact asFunction ht

end OMA.R_oeis_a237524_R1
