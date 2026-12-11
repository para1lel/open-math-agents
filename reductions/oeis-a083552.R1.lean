import OMAStatements.S_oeis_a083552

-- Credit: @para1lel

namespace OMA.R_oeis_a083552_R1

open OMA.S_oeis_a083552

private def Sieve (L : ℕ) (T : Finset ℕ) (M r : ℕ) : Prop :=
  0 < M ∧ 6 ∣ M ∧
  (∀ s : ℕ, s = 0 ∨ s = 6 ∨ s = L → M.Coprime (r + s)) ∧
  ∀ j ∈ T, ∃ q : ℕ, q.Prime ∧ q ∣ M ∧ q ∣ r + j

private theorem small_residue_nondiv {q j s : ℕ} (hj : j < q) (hs : s < q)
    (hne : s ≠ j) : ¬ q ∣ q - j + s := by
  intro hd
  rcases lt_or_gt_of_ne hne with h | h
  · have hp : 0 < q - j + s := by omega
    have := Nat.le_of_dvd hp hd
    omega
  · have he : q - j + s = q + (s - j) := by omega
    rw [he] at hd
    have hd' := (Nat.dvd_add_iff_right (dvd_refl q)).2 hd
    have hp : 0 < s - j := by omega
    have := Nat.le_of_dvd hp hd'
    omega

private theorem sieve_exists {L : ℕ} (hL : 6 ∣ L) (T : Finset ℕ)
    (hT : ∀ j ∈ T, 0 < j ∧ j < L ∧ j ≠ 6) : ∃ M r : ℕ, Sieve L T M r := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨6, 1, by decide, dvd_refl 6, ?_, by simp⟩
    intro s hs
    have hd : 6 ∣ s := by rcases hs with rfl | rfl | rfl <;> simp [hL]
    obtain ⟨t, rfl⟩ := hd
    rw [mul_comm 6 t]
    exact (Nat.coprime_add_mul_right_right 6 1 t).2 (Nat.coprime_one_right 6)
  | @insert j U hj ih =>
    obtain ⟨hj0, hjL, hj6⟩ := hT j (Finset.mem_insert_self j U)
    obtain ⟨M, r, hM, hM6, hgood, hbad⟩ := ih (fun k hk => hT k (Finset.mem_insert_of_mem hk))
    obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (max M L + 1)
    have hMq : M < q := by omega
    have hLq : L < q := by omega
    have hqM : q.Coprime M := hqp.coprime_iff_not_dvd.2 (fun hd => (not_le_of_gt hMq) (Nat.le_of_dvd hM hd))
    obtain ⟨r', hrq, hrM⟩ := Nat.chineseRemainder hqM (q - j) r
    refine ⟨M * q, r', Nat.mul_pos hM hqp.pos, hM6.trans (dvd_mul_right M q), ?_, ?_⟩
    · intro s hs
      have hMs : M.Coprime (r' + s) := by
        apply Nat.coprime_of_dvd
        intro p hp hpM hps
        have hp' := ((hrM.add_right s).dvd_iff hpM).1 hps
        exact (hp.coprime_iff_not_dvd.1 ((hgood s hs).of_dvd_left hpM)) hp'
      have hqs : q.Coprime (r' + s) := by
        apply hqp.coprime_iff_not_dvd.2
        have hjq : j < q := hjL.trans hLq
        have hsL : s ≤ L := by rcases hs with rfl | rfl | rfl <;> omega
        have hsj : s ≠ j := by
          intro he
          subst s
          rcases hs with h | h | h <;> omega
        exact mt ((hrq.add_right s).dvd_iff (dvd_refl q)).1
          (small_residue_nondiv hjq (hsL.trans_lt hLq) hsj)
      exact hMs.mul_left hqs
    · intro k hk
      rcases Finset.mem_insert.1 hk with rfl | hk
      · refine ⟨q, hqp, dvd_mul_left q M, ?_⟩
        apply ((hrq.add_right k).dvd_iff (dvd_refl q)).2
        rw [Nat.sub_add_cancel (by omega : k ≤ q)]
      · obtain ⟨p, hp, hpM, hpkr⟩ := hbad k hk
        exact ⟨p, hp, hpM.trans (dvd_mul_right M q), ((hrM.add_right k).dvd_iff hpM).2 hpkr⟩

private theorem affine_forbidden {q M r : ℕ} (hqp : q.Prime) (hqM : ¬ q ∣ M)
    (hq : 4 < q) : ((Finset.range 4).filter fun t => q ∣ r + M * (t + 1)).card ≤ 1 := by
  apply Finset.card_le_one_iff.2
  intro u v hu hv
  rw [Finset.mem_filter, Finset.mem_range] at hu hv
  by_contra hne
  have hn {a b : ℕ} (hab : a < b) (hb : b < 4)
      (ha' : q ∣ r + M * (a + 1)) (hb' : q ∣ r + M * (b + 1)) : False := by
    have hd := Nat.dvd_sub hb' ha'
    have he : r + M * (b + 1) - (r + M * (a + 1)) = M * (b - a) := by
      rw [Nat.add_sub_add_left, ← Nat.mul_sub]
      congr 1
      omega
    rw [he] at hd
    have hd' := (hqp.dvd_mul.1 hd).resolve_left hqM
    have hle := Nat.le_of_dvd (by omega : 0 < b - a) hd'
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact hn h hv.1 hu.2 hv.2
  · exact hn h hu.1 hv.2 hu.2

/-- The three affine forms left by the sieve have no fixed prime divisor. -/
private theorem local_admissible {L M r : ℕ} {U : Finset ℕ} (h : Sieve L U M r)
    (q : ℕ) (hq : q.Prime) : ∃ t : ℕ, ¬ q ∣ r + M * (t + 1) ∧
      ¬ q ∣ r + M * (t + 1) + 6 ∧ ¬ q ∣ r + M * (t + 1) + L := by
  obtain ⟨hM, hM6, hgood, _⟩ := h
  by_cases hqM : q ∣ M
  · refine ⟨0, ?_, ?_, ?_⟩
    all_goals
      have hnd (s : ℕ) (hs : s = 0 ∨ s = 6 ∨ s = L) : ¬ q ∣ r + M * (0 + 1) + s := by
        have hs' := hq.coprime_iff_not_dvd.1 ((hgood s hs).of_dvd_left hqM)
        rw [show r + M * (0 + 1) + s = M + (r + s) by ring]
        exact mt (Nat.dvd_add_iff_right hqM).2 hs'
    · simpa using hnd 0 (Or.inl rfl)
    · exact hnd 6 (Or.inr (Or.inl rfl))
    · exact hnd L (Or.inr (Or.inr rfl))
  · have hq5 : 4 < q := by
      have hn2 : q ≠ 2 := fun he => hqM (he ▸ (by decide : 2 ∣ 6).trans hM6)
      have hn3 : q ≠ 3 := fun he => hqM (he ▸ (by decide : 3 ∣ 6).trans hM6)
      have hn4 : q ≠ 4 := by rintro rfl; norm_num at hq
      have := hq.two_le
      omega
    let F (s : ℕ) := (Finset.range 4).filter fun t => q ∣ (r + s) + M * (t + 1)
    have hc (s : ℕ) : (F s).card ≤ 1 := affine_forbidden hq hqM hq5
    have hcard : ((F 0 ∪ F 6) ∪ F L).card ≤ 3 := by
      have ha := Finset.card_union_le (F 0 ∪ F 6) (F L)
      have hb := Finset.card_union_le (F 0) (F 6)
      have := hc 0; have := hc 6; have := hc L
      omega
    have hn : ¬ Finset.range 4 ⊆ (F 0 ∪ F 6) ∪ F L := by
      intro hs
      have hl := Finset.card_le_card hs
      rw [Finset.card_range] at hl
      omega
    obtain ⟨t, ht, hnot⟩ := Finset.not_subset.1 hn
    simp only [F, Finset.mem_union, Finset.mem_filter, ht, true_and, not_or] at hnot
    refine ⟨t, by simpa using hnot.1.1, ?_, ?_⟩
    · simpa [add_right_comm] using hnot.1.2
    · simpa [add_right_comm] using hnot.2

private theorem consecutive_nth {x y : ℕ} (hx : x.Prime) (hy : y.Prime) (hxy : x < y)
    (hbetween : ∀ z : ℕ, x < z → z < y → ¬ z.Prime) :
    Nat.count Nat.Prime y = Nat.count Nat.Prime x + 1 := by
  have hlt : Nat.count Nat.Prime x < Nat.count Nat.Prime y :=
    (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).1 (by simpa [Nat.nth_count hx, Nat.nth_count hy] using hxy)
  by_contra hne
  have hy' : Nat.count Nat.Prime x + 1 < Nat.count Nat.Prime y := by omega
  let z := Nat.nth Nat.Prime (Nat.count Nat.Prime x + 1)
  have hxz : x < z := by
    rw [← Nat.nth_count hx]
    exact (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).2 (Nat.lt_succ_self _)
  have hzy : z < y := by
    rw [← Nat.nth_count hy]
    exact (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).2 hy'
  exact hbetween z hxz hzy (Nat.prime_nth_prime _)

private theorem sieve_gap_fiber (m : ℕ) (hm : 1 ≤ m)
    (h : ∀ M r : ℕ, 0 < M → 6 ∣ M →
      (∀ q : ℕ, q.Prime → ∃ t : ℕ, ¬ q ∣ r + M * (t + 1) ∧
        ¬ q ∣ r + M * (t + 1) + 6 ∧ ¬ q ∣ r + M * (t + 1) + (6 + 6 * m)) →
      {t : ℕ | (r + M * (t + 1)).Prime ∧ (r + M * (t + 1) + 6).Prime ∧
        (r + M * (t + 1) + (6 + 6 * m)).Prime}.Infinite) :
    {n : ℕ | 1 ≤ n ∧ a n = m}.Infinite := by
  let L := 6 + 6 * m
  let T := (Finset.range L).filter fun j => 0 < j ∧ j ≠ 6
  have hL : 6 ∣ L := ⟨1 + m, by dsimp [L]; ring⟩
  have hT : ∀ j ∈ T, 0 < j ∧ j < L ∧ j ≠ 6 := by
    intro j hj
    have hj' := Finset.mem_filter.1 hj
    exact ⟨hj'.2.1, Finset.mem_range.1 hj'.1, hj'.2.2⟩
  obtain ⟨M, r, hsieve⟩ := sieve_exists hL T hT
  have hinf := h M r hsieve.1 hsieve.2.1 (local_admissible hsieve)
  apply Set.infinite_iff_exists_gt.2
  intro B
  obtain ⟨t, ht, htB⟩ := hinf.exists_gt (Nat.nth Nat.Prime B)
  let x := r + M * (t + 1)
  have hM := hsieve.1
  have hxB : Nat.nth Nat.Prime B < x := by
    have htM := Nat.mul_le_mul_right (t + 1) (show 1 ≤ M by omega)
    simp only [one_mul] at htM
    dsimp [x]
    omega
  have hxM : M ≤ x := by
    have htM := Nat.mul_le_mul_left M (show 1 ≤ t + 1 by omega)
    simp only [mul_one] at htM
    dsimp [x]
    omega
  obtain ⟨hx, hx6, hxL⟩ := ht
  change x.Prime at hx
  change (x + 6).Prime at hx6
  change (x + L).Prime at hxL
  have hblocked {j : ℕ} (hj0 : 0 < j) (hjL : j < L) (hj6 : j ≠ 6) : ¬ (x + j).Prime := by
    obtain ⟨q, hq, hqM, hqr⟩ := hsieve.2.2.2 j (Finset.mem_filter.2 ⟨Finset.mem_range.2 hjL, hj0, hj6⟩)
    have hqj : q ∣ x + j := by
      rw [show x + j = (r + j) + M * (t + 1) by dsimp [x]; ring]
      exact Nat.dvd_add hqr (dvd_mul_of_dvd_left hqM _)
    intro hxp
    have hqle := Nat.le_of_dvd hsieve.1 hqM
    exact ((Nat.dvd_prime hxp).1 hqj).elim hq.ne_one (by omega)
  have hcon1 := consecutive_nth hx hx6 (show x < x + 6 by omega) (by
    intro z hz hzx
    have he : z = x + (z - x) := by omega
    rw [he]
    exact hblocked (by omega) (by dsimp [L]; omega) (by omega))
  have hcon2 := consecutive_nth hx6 hxL (show x + 6 < x + L by dsimp [L]; omega) (by
    intro z hz hzx
    have he : z = x + (z - x) := by omega
    rw [he]
    exact hblocked (by omega) (by omega) (by omega))
  let n := Nat.count Nat.Prime x + 1
  have hn : 1 ≤ n := by omega
  have hnB : B < n := by
    have hlt : B < Nat.count Nat.Prime x :=
      (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).1 (by rw [Nat.nth_count hx]; exact hxB)
    omega
  have hn0 : Nat.nth Nat.Prime (n - 1) = x := by
    rw [show n - 1 = Nat.count Nat.Prime x by omega, Nat.nth_count hx]
  have hn1 : Nat.nth Nat.Prime n = x + 6 := by
    rw [show n = Nat.count Nat.Prime (x + 6) by omega, Nat.nth_count hx6]
  have hn2 : Nat.nth Nat.Prime (n + 1) = x + L := by
    rw [show n + 1 = Nat.count Nat.Prime (x + L) by omega, Nat.nth_count hxL]
  have hd0 : d n = 6 := by unfold d; rw [hn1, hn0]; omega
  have hd1 : d (n + 1) = 6 * m := by
    unfold d
    rw [Nat.add_sub_cancel, hn2, hn1]
    dsimp [L]
    omega
  refine ⟨n, ⟨hn, ?_⟩, hnB⟩
  unfold a
  rw [hd0, hd1]
  change (6 * 1).lcm (6 * m) / (6 * 1).gcd (6 * m) = m
  rw [Nat.lcm_mul_left, Nat.gcd_mul_left]
  simp

private theorem gap_pos {n : ℕ} (hn : 1 ≤ n) : 0 < d n := by
  have hlt : n - 1 < n := by omega
  exact Nat.sub_pos_of_lt ((Nat.nth_lt_nth Nat.infinite_setOfPred_prime).2 hlt)

/-- The value one occurs exactly at equal consecutive prime gaps. -/
theorem one_fiber {n : ℕ} (hn : 1 ≤ n) : a n = 1 ↔ d n = d (n + 1) := by
  have hpos := gap_pos hn
  have hd₁ := Nat.gcd_dvd_left (d n) (d (n + 1))
  have hd₂ := Nat.gcd_dvd_right (d n) (d (n + 1))
  have hl₁ := Nat.dvd_lcm_left (d n) (d (n + 1))
  have hl₂ := Nat.dvd_lcm_right (d n) (d (n + 1))
  constructor
  · intro he
    have hgl := Nat.mul_div_cancel' (hd₁.trans hl₁)
    change (d n).gcd (d (n + 1)) * a n = _ at hgl
    rw [he, mul_one] at hgl
    exact Nat.dvd_antisymm (hl₁.trans (hgl ▸ hd₂)) (hl₂.trans (hgl ▸ hd₁))
  · intro he
    unfold a
    rw [← he, Nat.lcm_self, Nat.gcd_self, Nat.div_self hpos]

/-- Infinitely many triples of consecutive primes in arithmetic progression. -/
def H1 : Prop := {n : ℕ | 1 ≤ n ∧ d n = d (n + 1)}.Infinite

/-- Affine triples for larger targets, at offsets zero, six and six plus six times the target. -/
def H2 : Prop := ∀ m : ℕ, 2 ≤ m → ∀ M r : ℕ, 0 < M → 6 ∣ M →
  (∀ q : ℕ, q.Prime → ∃ t : ℕ, ¬ q ∣ r + M * (t + 1) ∧
    ¬ q ∣ r + M * (t + 1) + 6 ∧ ¬ q ∣ r + M * (t + 1) + (6 + 6 * m)) →
  {t : ℕ | (r + M * (t + 1)).Prime ∧ (r + M * (t + 1) + 6).Prime ∧
    (r + M * (t + 1) + (6 + 6 * m)).Prime}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083552.main := by
  intro h1 h2 m hm
  by_cases he : m = 1
  · subst m
    exact h1.mono fun n hn => ⟨hn.1, (one_fiber hn.1).2 hn.2⟩
  · exact sieve_gap_fiber m hm (h2 m (by omega))

end OMA.R_oeis_a083552_R1
