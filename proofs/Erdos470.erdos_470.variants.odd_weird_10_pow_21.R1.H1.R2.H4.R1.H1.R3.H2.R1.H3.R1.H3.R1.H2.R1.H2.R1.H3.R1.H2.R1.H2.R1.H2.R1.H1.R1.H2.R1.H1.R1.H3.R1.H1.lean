import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1

-- Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1
-- Credit: @para1lel (basic sigmaPE / complement conventions adapted from merged Erdos470 proofs)

namespace Erdos470H3R1H1

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => simp only [sigmaPE]; exact Nat.le_add_left _ _

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring

private lemma sigmaPE_ge_add_one {p e : ℕ} (he : 1 ≤ e) : p + 1 ≤ sigmaPE p e := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  rw [sigmaPE_succ_eq]
  have h1 : 1 ≤ sigmaPE p k := sigmaPE_pos p k
  have h2 : p * 1 ≤ p * sigmaPE p k := Nat.mul_le_mul_left p h1
  omega

private lemma sigmaPE_mul_pred_lt {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    (p - 1) * sigmaPE p e < p * p ^ e := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    rw [sigmaPE, mul_add]
    have h1 : (p - 1) * p ^ (e + 1) + p ^ (e + 1) = p * p ^ (e + 1) := by
      have : p - 1 + 1 = p := by omega
      calc (p - 1) * p ^ (e + 1) + p ^ (e + 1)
          = (p - 1 + 1) * p ^ (e + 1) := by ring
        _ = p * p ^ (e + 1) := by rw [this]
    have h2 : p * p ^ e = p ^ (e + 1) := by rw [← pow_succ']
    omega

private lemma sigmaPE_mul_70_lt {p : ℕ} (hp : 71 ≤ p) (e : ℕ) :
    70 * sigmaPE p e < 71 * p ^ e := by
  have hlt := sigmaPE_mul_pred_lt (by omega : 2 ≤ p) e
  have h1 : 70 * p ≤ 71 * (p - 1) := by omega
  have h2 : 70 * sigmaPE p e * p < 71 * p ^ e * p := by
    calc 70 * sigmaPE p e * p
        = 70 * p * sigmaPE p e := by ring
      _ ≤ 71 * (p - 1) * sigmaPE p e := Nat.mul_le_mul_right _ h1
      _ = 71 * ((p - 1) * sigmaPE p e) := by ring
      _ < 71 * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left hlt (by decide)
      _ = 71 * p ^ e * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h2

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma sum_div_split {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
  rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit := sum_div_split hn
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega

-- Subset-sum reachability inside m.properDivisors
private def Reach (m k : ℕ) : Prop :=
  ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = k

private def HasCov (m R : ℕ) : Prop :=
  ∀ k ≤ R, k ≠ 2 → k ≠ 5 → k ≠ 6 → k ≠ 26 → Reach m k

private lemma reach_of_dvd {m n k : ℕ} (hmn : m ∣ n) (hn : 0 < n) (hr : Reach m k) :
    Reach n k := by
  rcases hr with ⟨T, hT, hsum⟩
  refine ⟨T, fun d hd => ?_, hsum⟩
  have hdm := Nat.mem_properDivisors.mp (hT hd)
  exact Nat.mem_properDivisors.mpr ⟨hdm.1.trans hmn, lt_of_lt_of_le hdm.2 (Nat.le_of_dvd hn hmn)⟩

-- Step 1: Base coverage of 2079 = 3^3 * 7 * 11 up to 1734 (holes only 2, 5, 6, 26)
private def maskOfList : List ℕ → ℕ
  | [] => 1
  | d :: ds => let m := maskOfList ds; m ||| (m <<< d)

private lemma maskOfList_sound (L : List ℕ) (hnd : L.Nodup) :
    ∀ k, (maskOfList L).testBit k = true → ∃ T ⊆ L.toFinset, ∑ d ∈ T, d = k := by
  induction L with
  | nil =>
    intro k hk
    cases k with
    | zero => exact ⟨∅, by simp, by simp⟩
    | succ k => simp [maskOfList, Nat.testBit_succ] at hk
  | cons d ds ih =>
    intro k hk
    rw [List.nodup_cons] at hnd
    simp only [maskOfList, Nat.testBit_or, Bool.or_eq_true] at hk
    rcases hk with h1 | h2
    · obtain ⟨T, hT, hsum⟩ := ih hnd.2 k h1
      exact ⟨T, hT.trans (by intro x hx; simp [List.mem_toFinset.mp hx]), hsum⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [ge_iff_le, decide_eq_true_eq, Bool.and_eq_true] at h2
      obtain ⟨T, hT, hsum⟩ := ih hnd.2 (k - d) h2.2
      have hdT : d ∉ T := fun h => hnd.1 (List.mem_toFinset.mp (hT h))
      refine ⟨insert d T, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · simp
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp (hT hxT)))
      · rw [Finset.sum_insert hdT, hsum]; omega

private def divs2079 : List ℕ :=
  [1, 3, 7, 9, 11, 21, 27, 33, 63, 77, 99, 189, 231, 297, 693]

private lemma divs2079_nodup : divs2079.Nodup := by decide

private lemma divs2079_sub : ∀ d ∈ divs2079, d ∈ (2079 : ℕ).properDivisors := by decide

private lemma mask2079_ok :
    ∀ k : Fin 1735, k.1 ≠ 2 → k.1 ≠ 5 → k.1 ≠ 6 → k.1 ≠ 26 →
      (maskOfList divs2079).testBit k.1 = true := by decide +kernel

private lemma hasCov_2079 : HasCov 2079 1734 := by
  intro k hk h2 h5 h6 h26
  have hbit := mask2079_ok ⟨k, by omega⟩ h2 h5 h6 h26
  obtain ⟨T, hT, hsum⟩ := maskOfList_sound divs2079 divs2079_nodup k hbit
  exact ⟨T, fun d hd => divs2079_sub d (List.mem_toFinset.mp (hT hd)), hsum⟩

-- Step 2: Residue promotion by 3 and 11, and coprime prime-power promotion
private lemma image_mul_properDivisors {m p : ℕ} (hp : 0 < p) {T : Finset ℕ}
    (hT : T ⊆ m.properDivisors) :
    T.image (p * ·) ⊆ (p * m).properDivisors ∧ ∑ d ∈ T.image (p * ·), d = p * ∑ d ∈ T, d := by
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    have hdm := Nat.mem_properDivisors.mp (hT hd)
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left p hdm.1, Nat.mul_lt_mul_of_pos_left hdm.2 hp⟩
  · rw [Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hp hab), ← Finset.mul_sum]

private lemma hasCov_mul_3 {m R : ℕ} (h2079 : 2079 ∣ m) (hm : 0 < m) (hR : 1734 ≤ R)
    (hcov : HasCov m R) : HasCov (3 * m) (3 * R) := by
  intro k hk h2 h5 h6 h26
  by_cases hle : k ≤ R
  · exact reach_of_dvd (dvd_mul_left m 3) (by omega) (hcov k hle h2 h5 h6 h26)
  · have hk92 : 92 ≤ k := by omega
    have h3m_gt11 : 11 < 3 * m := by have := Nat.le_of_dvd hm h2079; omega
    have h11_dvd : 11 ∣ 3 * m := ((by decide : 11 ∣ 2079).trans h2079).trans (dvd_mul_left m 3)
    have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2m
    · have hq : 27 ≤ k / 3 ∧ k / 3 ≤ R := by omega
      obtain ⟨T, hT, hsum⟩ := hcov (k / 3) hq.2 (by omega) (by omega) (by omega) (by omega)
      have ⟨himg, himg_sum⟩ := image_mul_properDivisors (by decide : 0 < 3) hT
      exact ⟨T.image (3 * ·), himg, by rw [himg_sum, hsum]; omega⟩
    · have hq : 27 ≤ (k - 1) / 3 ∧ (k - 1) / 3 ≤ R := by omega
      obtain ⟨T, hT, hsum⟩ := hcov ((k - 1) / 3) hq.2 (by omega) (by omega) (by omega) (by omega)
      have ⟨himg, himg_sum⟩ := image_mul_properDivisors (by decide : 0 < 3) hT
      have h1not : 1 ∉ T.image (3 * ·) := by
        intro hx; obtain ⟨d, _, hd⟩ := Finset.mem_image.mp hx; omega
      refine ⟨insert 1 (T.image (3 * ·)), ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Nat.mem_properDivisors.mpr ⟨one_dvd _, by omega⟩
        · exact himg hx'
      · rw [Finset.sum_insert h1not, himg_sum, hsum]; omega
    · have hq : 27 ≤ (k - 11) / 3 ∧ (k - 11) / 3 ≤ R := by omega
      obtain ⟨T, hT, hsum⟩ := hcov ((k - 11) / 3) hq.2 (by omega) (by omega) (by omega) (by omega)
      have ⟨himg, himg_sum⟩ := image_mul_properDivisors (by decide : 0 < 3) hT
      have h11not : 11 ∉ T.image (3 * ·) := by
        intro hx; obtain ⟨d, _, hd⟩ := Finset.mem_image.mp hx; omega
      refine ⟨insert 11 (T.image (3 * ·)), ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Nat.mem_properDivisors.mpr ⟨h11_dvd, h3m_gt11⟩
        · exact himg hx'
      · rw [Finset.sum_insert h11not, himg_sum, hsum]; omega

private def rep11 : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => {1}
  | 2 => {3, 21}
  | 3 => {3}
  | 4 => {1, 3}
  | 5 => {27}
  | 6 => {1, 27}
  | 7 => {7}
  | 8 => {1, 7}
  | 9 => {9}
  | _ => {1, 9}

private lemma rep11_props :
    ∀ r : Fin 11, (∑ x ∈ rep11 r.1, x) % 11 = r.1 ∧
      (∑ x ∈ rep11 r.1, x) ≤ 28 ∧
      (∀ x ∈ rep11 r.1, x ∣ 189 ∧ ¬ 11 ∣ x ∧ x ≤ 27) := by decide

private lemma hasCov_mul_11 {m R : ℕ} (h2079 : 2079 ∣ m) (hm : 0 < m) (hR : 1734 ≤ R)
    (hcov : HasCov m R) : HasCov (11 * m) (11 * R) := by
  intro k hk h2 h5 h6 h26
  by_cases hle : k ≤ R
  · exact reach_of_dvd (dvd_mul_left m 11) (by omega) (hcov k hle h2 h5 h6 h26)
  · have hk325 : 325 ≤ k := by omega
    have h189 : 189 ∣ 11 * m := ((by decide : 189 ∣ 2079).trans h2079).trans (dvd_mul_left m 11)
    have h11m_gt27 : 27 < 11 * m := by have := Nat.le_of_dvd hm h2079; omega
    let r : Fin 11 := ⟨k % 11, Nat.mod_lt k (by decide)⟩
    have ⟨hrmod, hrle, hrel⟩ := rep11_props r
    let s := ∑ x ∈ rep11 r.1, x
    have hq : 27 ≤ (k - s) / 11 ∧ (k - s) / 11 ≤ R := by
      have : s ≤ 28 := hrle
      omega
    have hks_dvd : 11 ∣ k - s := by
      have : s % 11 = k % 11 := hrmod
      have : s ≤ k := by omega
      omega
    obtain ⟨T, hT, hsum⟩ := hcov ((k - s) / 11) hq.2 (by omega) (by omega) (by omega) (by omega)
    have ⟨himg, himg_sum⟩ := image_mul_properDivisors (by decide : 0 < 11) hT
    have hdisj : Disjoint (rep11 r.1) (T.image (11 * ·)) := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hxB
      exact (hrel (11 * d) hxA).2.1 (dvd_mul_right 11 d)
    refine ⟨rep11 r.1 ∪ T.image (11 * ·), ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hxA | hxB
      · have hxp := hrel x hxA
        exact Nat.mem_properDivisors.mpr ⟨hxp.1.trans h189, by omega⟩
      · exact himg hxB
    · rw [Finset.sum_union hdisj, himg_sum, hsum]
      change s + 11 * ((k - s) / 11) = k
      rw [Nat.mul_div_cancel' hks_dvd]
      have : s ≤ k := by omega
      omega

private lemma hasCov_3_7_11 {a b : ℕ} (ha : 3 ≤ a) (hb : 1 ≤ b) :
    HasCov (3 ^ a * 7 * 11 ^ b) (1734 * 3 ^ (a - 3) * 11 ^ (b - 1)) := by
  obtain ⟨da, rfl⟩ : ∃ da, a = da + 3 := ⟨a - 3, by omega⟩
  obtain ⟨db, rfl⟩ : ∃ db, b = db + 1 := ⟨b - 1, by omega⟩
  have h1 : ∀ x : ℕ, HasCov (3 ^ (x + 3) * 7 * 11) (1734 * 3 ^ x) := by
    intro x
    induction x with
    | zero => simpa using hasCov_2079
    | succ x ih =>
      have h2079 : 2079 ∣ 3 ^ (x + 3) * 7 * 11 := by
        refine ⟨3 ^ x, ?_⟩
        calc 3 ^ (x + 3) * 7 * 11 = (3 ^ 3 * 7 * 11) * 3 ^ x := by rw [pow_add]; ring
          _ = 2079 * 3 ^ x := by norm_num
      have hR : 1734 ≤ 1734 * 3 ^ x := Nat.le_mul_of_pos_right 1734 (by positivity)
      have hstep := hasCov_mul_3 h2079 (by positivity) hR ih
      have hm : 3 * (3 ^ (x + 3) * 7 * 11) = 3 ^ (x + 1 + 3) * 7 * 11 := by rw [pow_add, pow_add]; ring
      have hR' : 3 * (1734 * 3 ^ x) = 1734 * 3 ^ (x + 1) := by rw [pow_succ]; ring
      rwa [hm, hR'] at hstep
  have h2 : ∀ y : ℕ, HasCov (3 ^ (da + 3) * 7 * 11 ^ (y + 1)) (1734 * 3 ^ da * 11 ^ y) := by
    intro y
    induction y with
    | zero => simpa using h1 da
    | succ y ih =>
      have h2079 : 2079 ∣ 3 ^ (da + 3) * 7 * 11 ^ (y + 1) := by
        refine ⟨3 ^ da * 11 ^ y, ?_⟩
        calc 3 ^ (da + 3) * 7 * 11 ^ (y + 1)
            = (3 ^ 3 * 7 * 11) * (3 ^ da * 11 ^ y) := by rw [pow_add, pow_succ]; ring
          _ = 2079 * (3 ^ da * 11 ^ y) := by norm_num
      have hR : 1734 ≤ 1734 * 3 ^ da * 11 ^ y := by
        have h3 : 1 ≤ 3 ^ da := Nat.one_le_pow _ _ (by decide)
        have h11 : 1 ≤ 11 ^ y := Nat.one_le_pow _ _ (by decide)
        nlinarith
      have hstep := hasCov_mul_11 h2079 (by positivity) hR ih
      have hm : 11 * (3 ^ (da + 3) * 7 * 11 ^ (y + 1)) = 3 ^ (da + 3) * 7 * 11 ^ (y + 1 + 1) := by
        rw [pow_succ]; ring
      have hR' : 11 * (1734 * 3 ^ da * 11 ^ y) = 1734 * 3 ^ da * 11 ^ (y + 1) := by
        rw [pow_succ]; ring
      rwa [hm, hR'] at hstep
  simpa using h2 db

private lemma hasCov_mul_coprime_prime_pow {m p R : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hndvd : ¬ p ∣ m) (hR : 1734 ≤ R) (hgap : 3 * p + 26 ≤ R) (hcov : HasCov m R) :
    ∀ e : ℕ, HasCov (m * p ^ e) (R * sigmaPE p e) := by
  intro e
  induction e with
  | zero => simpa [sigmaPE] using hcov
  | succ e ih =>
    intro k hk h2 h5 h6 h26
    have hppos : 0 < p := hp.pos
    have hpe_pos : 0 < p ^ (e + 1) := pow_pos hppos (e + 1)
    have hRe_ge : R ≤ R * sigmaPE p e := Nat.le_mul_of_pos_right R (sigmaPE_pos p e)
    have hRsucc : R * sigmaPE p (e + 1) = R + p * (R * sigmaPE p e) := by
      rw [sigmaPE_succ_eq]; ring
    rw [hRsucc] at hk
    by_cases hle : k ≤ R
    · exact reach_of_dvd (dvd_mul_right m (p ^ (e + 1))) (Nat.mul_pos hm hpe_pos)
        (hcov k hle h2 h5 h6 h26)
    · let Re := R * sigmaPE p e
      let y0 := (k - 27) / p
      let y : ℕ :=
        if Re < y0 then Re
        else if y0 = 2 then 1
        else if y0 = 5 then 4
        else if y0 = 6 then 4
        else if y0 = 26 then 25
        else y0
      have hy_le : y ≤ Re := by
        dsimp only [y]; split_ifs <;> omega
      have hy_ok : y ≠ 2 ∧ y ≠ 5 ∧ y ≠ 6 ∧ y ≠ 26 := by
        dsimp only [y]; split_ifs <;> omega
      have hrem : 27 ≤ k - p * y ∧ k - p * y ≤ R := by
        have hdiv : p * y0 ≤ k - 27 ∧ k - 27 < p * y0 + p := by
          have h1 := Nat.mul_div_le (k - 27) p
          have h2' := Nat.lt_div_mul_add (a := k - 27) hppos
          rw [Nat.mul_comm] at h2'
          exact ⟨h1, by omega⟩
        dsimp only [y]
        split_ifs with hgt hy2 hy5 hy6 hy26
        · have h1 : p * (Re + 1) ≤ p * y0 := Nat.mul_le_mul_left p (by omega)
          have h2' : p * (Re + 1) = p * Re + p := by ring
          have hk' : k ≤ R + p * Re := hk
          exact ⟨by omega, by omega⟩
        · rw [hy2] at hdiv; exact ⟨by omega, by omega⟩
        · rw [hy5] at hdiv; exact ⟨by omega, by omega⟩
        · rw [hy6] at hdiv; exact ⟨by omega, by omega⟩
        · rw [hy26] at hdiv; exact ⟨by omega, by omega⟩
        · exact ⟨by omega, by omega⟩
      have hpy_le : p * y ≤ k := by omega
      obtain ⟨T0, hT0, hsum0⟩ := hcov (k - p * y) hrem.2 (by omega) (by omega) (by omega) (by omega)
      obtain ⟨T1, hT1, hsum1⟩ := ih y hy_le hy_ok.1 hy_ok.2.1 hy_ok.2.2.1 hy_ok.2.2.2
      have ⟨himg, himg_sum⟩ := image_mul_properDivisors hppos hT1
      have hpm_eq : p * (m * p ^ e) = m * p ^ (e + 1) := by rw [pow_succ]; ring
      rw [hpm_eq] at himg
      have hdisj : Disjoint T0 (T1.image (p * ·)) := by
        rw [Finset.disjoint_left]
        intro x hx0 hx1
        obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx1
        have hdm := (Nat.mem_properDivisors.mp (hT0 hx0)).1
        exact hndvd ((dvd_mul_right p d).trans hdm)
      refine ⟨T0 ∪ T1.image (p * ·), ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_union.mp hx with hx0 | hx1
        · have hxm := Nat.mem_properDivisors.mp (hT0 hx0)
          exact Nat.mem_properDivisors.mpr
            ⟨hxm.1.trans (dvd_mul_right m (p ^ (e + 1))),
             lt_of_lt_of_le hxm.2 (Nat.le_mul_of_pos_right m hpe_pos)⟩
        · exact himg hx1
      · rw [Finset.sum_union hdisj, hsum0, himg_sum, hsum1]; omega

-- Step 3: Prime lower bounds and coprimality helpers
private lemma primes_ge_69 {p0 p1 p2 p3 p4 : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h0 : 69 ≤ p0) (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) :
    71 ≤ p0 ∧ 73 ≤ p1 ∧ 79 ≤ p2 ∧ 83 ≤ p3 ∧ 89 ≤ p4 := by
  have hcheck : ∀ x : Fin 89, 69 ≤ x.1 → x.1.Prime → x.1 = 71 ∨ x.1 = 73 ∨ x.1 = 79 ∨ x.1 = 83 := by
    decide +kernel
  have hchk : ∀ x, x < 89 → 69 ≤ x → x.Prime → x = 71 ∨ x = 73 ∨ x = 79 ∨ x = 83 :=
    fun x hx => hcheck ⟨x, hx⟩
  have hp0' : 71 ≤ p0 := by
    by_contra hlt; push Not at hlt
    have := hchk p0 (by omega) h0 hp0; omega
  have hp1' : 73 ≤ p1 := by
    by_contra hlt; push Not at hlt
    have := hchk p1 (by omega) (by omega) hp1; omega
  have hp2' : 79 ≤ p2 := by
    by_contra hlt; push Not at hlt
    have := hchk p2 (by omega) (by omega) hp2; omega
  have hp3' : 83 ≤ p3 := by
    by_contra hlt; push Not at hlt
    have := hchk p3 (by omega) (by omega) hp3; omega
  have hp4' : 89 ≤ p4 := by
    by_contra hlt; push Not at hlt
    have := hchk p4 (by omega) (by omega) hp4; omega
  exact ⟨hp0', hp1', hp2', hp3', hp4'⟩

private lemma primes_1mod3_ge_71 {p0 p1 p2 p3 p4 : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hm0 : p0 % 3 = 1) (hm1 : p1 % 3 = 1) (hm2 : p2 % 3 = 1) (hm3 : p3 % 3 = 1) (hm4 : p4 % 3 = 1)
    (h0 : 71 ≤ p0) (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) :
    109 ≤ p4 := by
  have hcheck : ∀ x : Fin 109, 71 ≤ x.1 → x.1 % 3 = 1 → x.1.Prime →
      x.1 = 73 ∨ x.1 = 79 ∨ x.1 = 97 ∨ x.1 = 103 := by decide +kernel
  have hchk : ∀ x, x < 109 → 71 ≤ x → x % 3 = 1 → x.Prime →
      x = 73 ∨ x = 79 ∨ x = 97 ∨ x = 103 := fun x hx => hcheck ⟨x, hx⟩
  by_contra hlt; push Not at hlt
  have h4 := hchk p4 hlt (by omega) hm4 hp4
  have h3 := hchk p3 (by omega) (by omega) hm3 hp3
  have h2 := hchk p2 (by omega) (by omega) hm2 hp2
  have h1 := hchk p1 (by omega) (by omega) hm1 hp1
  have h0' := hchk p0 (by omega) h0 hm0 hp0
  omega

private lemma prime_1mod3_ge_175 {p3 p4 : ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hm3 : p3 % 3 = 1) (hm4 : p4 % 3 = 1)
    (h3 : 175 ≤ p3) (h34 : p3 < p4) : 193 ≤ p4 := by
  have hcheck : ∀ x : Fin 193, 175 ≤ x.1 → x.1 % 3 = 1 → x.1.Prime → x.1 = 181 := by decide +kernel
  have hchk : ∀ x, x < 193 → 175 ≤ x → x % 3 = 1 → x.Prime → x = 181 := fun x hx => hcheck ⟨x, hx⟩
  by_contra hlt; push Not at hlt
  have h4 := hchk p4 hlt (by omega) hm4 hp4
  have h3' := hchk p3 (by omega) h3 hm3 hp3
  omega

private lemma coprime_pow_of_ne_prime {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Nat.Coprime (p ^ e) q :=
  ((Nat.coprime_primes hp hq).mpr hne).pow_left e

private lemma not_dvd_of_coprime {p m : ℕ} (hp : p.Prime) (h : Nat.Coprime m p) : ¬ p ∣ m := by
  intro hd
  have := Nat.dvd_gcd hd (dvd_refl p)
  rw [h.gcd_eq_one] at this
  exact hp.ne_one (Nat.dvd_one.mp this)

-- Step 4: Prefix gcd filter over all 85 valid (a, b, c, d) tuples
private def prefixB (a b c d : ℕ) : ℕ := 3 ^ a * 7 * 11 ^ b * 29 ^ c * 67 ^ d

private def prefixSig (a b c d : ℕ) : ℕ :=
  sigmaPE 3 a * 8 * sigmaPE 11 b * sigmaPE 29 c * sigmaPE 67 d

private def prefixTupleOk (a b c d : ℕ) : Bool :=
  let B := prefixB a b c d
  if B * 3024658859 < 10 ^ 21 then
    let g := Nat.gcd (prefixSig a b c d) (2 * B)
    (2 % g != 0 && 6 % g != 0 && 26 % g != 0) ||
    (((a == 3 && b == 1 && c == 4 && d == 1) ||
      (a == 3 && b == 4 && c == 1 && d == 1) ||
      (a == 6 && b == 4 && c == 1 && d == 1)) &&
      (2 % g != 0 && 26 % g != 0))
  else true

private lemma prefix_all_ok :
    ∀ a : Fin 11, ∀ b : Fin 5, ∀ c : Fin 4, ∀ d : Fin 3,
      prefixTupleOk (a.1 + 3) (b.1 + 1) (c.1 + 1) (d.1 + 1) = true := by decide +kernel

-- Step 5: Pure integer 4-variable AM-GM closing the 3 surviving prefix tuples
private lemma amgm4 (a b c d : ℕ) : 256 * (a * b * c * d) ≤ (a + b + c + d) ^ 4 := by
  have h1 : 4 * (a * b) ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
  have h2 : 4 * (c * d) ≤ (c + d) ^ 2 := by nlinarith [sq_nonneg ((c : ℤ) - d)]
  have h3 : 4 * ((a + b) * (c + d)) ≤ ((a + b) + (c + d)) ^ 2 := by
    nlinarith [sq_nonneg ((a + b : ℤ) - (c + d))]
  have h4 : 16 * (a * b * c * d) ≤ ((a + b) * (c + d)) ^ 2 := by
    calc 16 * (a * b * c * d) = (4 * (a * b)) * (4 * (c * d)) := by ring
      _ ≤ (a + b) ^ 2 * (c + d) ^ 2 := Nat.mul_le_mul h1 h2
      _ = ((a + b) * (c + d)) ^ 2 := by ring
  have h5 : 16 * ((a + b) * (c + d)) ^ 2 ≤ ((a + b) + (c + d)) ^ 4 := by
    calc 16 * ((a + b) * (c + d)) ^ 2 = (4 * ((a + b) * (c + d))) ^ 2 := by ring
      _ ≤ (((a + b) + (c + d)) ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
      _ = ((a + b) + (c + d)) ^ 4 := by ring
  calc 256 * (a * b * c * d) = 16 * (16 * (a * b * c * d)) := by ring
    _ ≤ 16 * ((a + b) * (c + d)) ^ 2 := Nat.mul_le_mul_left 16 h4
    _ ≤ ((a + b) + (c + d)) ^ 4 := h5
    _ = (a + b + c + d) ^ 4 := by ring

private lemma amgm_prod4_bound {p0 p1 p2 p3 M u1 u2 d : ℕ}
    (hP : p0 * p1 * p2 * p3 ≤ M)
    (hu1 : M * u1 ^ 4 ≤ 256 * d ^ 4)
    (hu2 : M * u2 ^ 2 ≤ 36 * d ^ 2) :
    (d + u1 + u2) * (p0 * p1 * p2 * p3) ≤
      d * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1)) := by
  set P := p0 * p1 * p2 * p3
  set Q1 := p1 * p2 * p3 + p0 * p2 * p3 + p0 * p1 * p3 + p0 * p1 * p2
  set Q2 := (p0 * p1 + p2 * p3) + (p0 * p2 + p1 * p3) + (p0 * p3 + p1 * p2)
  have hexp : P + Q1 + Q2 ≤ (p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) := by
    dsimp only [P, Q1, Q2]; linarith
  have hQ1_pow : 256 * P ^ 3 ≤ Q1 ^ 4 := by
    have h := amgm4 (p1 * p2 * p3) (p0 * p2 * p3) (p0 * p1 * p3) (p0 * p1 * p2)
    have heq : (p1 * p2 * p3) * (p0 * p2 * p3) * (p0 * p1 * p3) * (p0 * p1 * p2) = P ^ 3 := by
      dsimp only [P]; ring
    rwa [heq] at h
  have hQ1_lin : u1 * P ≤ d * Q1 := by
    have h4 : (u1 * P) ^ 4 ≤ (d * Q1) ^ 4 := by
      calc (u1 * P) ^ 4 = u1 ^ 4 * P * P ^ 3 := by ring
        _ ≤ u1 ^ 4 * M * P ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hP)
        _ = (M * u1 ^ 4) * P ^ 3 := by ring
        _ ≤ (256 * d ^ 4) * P ^ 3 := Nat.mul_le_mul_right _ hu1
        _ = d ^ 4 * (256 * P ^ 3) := by ring
        _ ≤ d ^ 4 * Q1 ^ 4 := Nat.mul_le_mul_left _ hQ1_pow
        _ = (d * Q1) ^ 4 := by ring
    by_contra hlt; push Not at hlt
    have := Nat.pow_lt_pow_left hlt (by decide : 4 ≠ 0)
    omega
  have hQ2_sq : 36 * P ≤ Q2 ^ 2 := by
    set x := p0 * p1 + p2 * p3
    set y := p0 * p2 + p1 * p3
    set z := p0 * p3 + p1 * p2
    have hx : 4 * P ≤ x ^ 2 := by
      have : 4 * (p0 * p1 * (p2 * p3)) ≤ (p0 * p1 + p2 * p3) ^ 2 := by
        nlinarith [sq_nonneg ((p0 * p1 : ℤ) - p2 * p3)]
      calc 4 * P = 4 * (p0 * p1 * (p2 * p3)) := by dsimp only [P]; ring
        _ ≤ x ^ 2 := this
    have hy : 4 * P ≤ y ^ 2 := by
      have : 4 * (p0 * p2 * (p1 * p3)) ≤ (p0 * p2 + p1 * p3) ^ 2 := by
        nlinarith [sq_nonneg ((p0 * p2 : ℤ) - p1 * p3)]
      calc 4 * P = 4 * (p0 * p2 * (p1 * p3)) := by dsimp only [P]; ring
        _ ≤ y ^ 2 := this
    have hz : 4 * P ≤ z ^ 2 := by
      have : 4 * (p0 * p3 * (p1 * p2)) ≤ (p0 * p3 + p1 * p2) ^ 2 := by
        nlinarith [sq_nonneg ((p0 * p3 : ℤ) - p1 * p2)]
      calc 4 * P = 4 * (p0 * p3 * (p1 * p2)) := by dsimp only [P]; ring
        _ ≤ z ^ 2 := this
    have hxy : 4 * P ≤ x * y := by
      by_contra hlt; push Not at hlt
      have : (x * y) ^ 2 < (4 * P) ^ 2 := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
      have : (4 * P) ^ 2 ≤ x ^ 2 * y ^ 2 := by
        calc (4 * P) ^ 2 = (4 * P) * (4 * P) := by ring
          _ ≤ x ^ 2 * y ^ 2 := Nat.mul_le_mul hx hy
      have : (x * y) ^ 2 = x ^ 2 * y ^ 2 := by ring
      omega
    have hyz : 4 * P ≤ y * z := by
      by_contra hlt; push Not at hlt
      have : (y * z) ^ 2 < (4 * P) ^ 2 := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
      have : (4 * P) ^ 2 ≤ y ^ 2 * z ^ 2 := by
        calc (4 * P) ^ 2 = (4 * P) * (4 * P) := by ring
          _ ≤ y ^ 2 * z ^ 2 := Nat.mul_le_mul hy hz
      have : (y * z) ^ 2 = y ^ 2 * z ^ 2 := by ring
      omega
    have hzx : 4 * P ≤ z * x := by
      by_contra hlt; push Not at hlt
      have : (z * x) ^ 2 < (4 * P) ^ 2 := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
      have : (4 * P) ^ 2 ≤ z ^ 2 * x ^ 2 := by
        calc (4 * P) ^ 2 = (4 * P) * (4 * P) := by ring
          _ ≤ z ^ 2 * x ^ 2 := Nat.mul_le_mul hz hx
      have : (z * x) ^ 2 = z ^ 2 * x ^ 2 := by ring
      omega
    have hsq : Q2 ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + 2 * (x * y + y * z + z * x) := by
      dsimp only [Q2, x, y, z]; ring
    omega
  have hQ2_lin : u2 * P ≤ d * Q2 := by
    have h2 : (u2 * P) ^ 2 ≤ (d * Q2) ^ 2 := by
      calc (u2 * P) ^ 2 = u2 ^ 2 * P * P := by ring
        _ ≤ u2 ^ 2 * M * P := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hP)
        _ = (M * u2 ^ 2) * P := by ring
        _ ≤ (36 * d ^ 2) * P := Nat.mul_le_mul_right _ hu2
        _ = d ^ 2 * (36 * P) := by ring
        _ ≤ d ^ 2 * Q2 ^ 2 := Nat.mul_le_mul_left _ hQ2_sq
        _ = (d * Q2) ^ 2 := by ring
    by_contra hlt; push Not at hlt
    have := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
    omega
  calc (d + u1 + u2) * P = d * P + u1 * P + u2 * P := by ring
    _ ≤ d * P + d * Q1 + d * Q2 := Nat.add_le_add (Nat.add_le_add_left hQ1_lin _) hQ2_lin
    _ = d * (P + Q1 + Q2) := by ring
    _ ≤ d * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1)) := Nat.mul_le_mul_left d hexp

private lemma small_p3_bound {p0 p1 p2 p3 : ℕ}
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (hle : p3 ≤ 174) :
    175 ^ 4 * (p0 * p1 * p2 * p3) ≤ 174 ^ 4 * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1)) := by
  have f0 : 175 * p0 ≤ 174 * (p0 + 1) := by omega
  have f1 : 175 * p1 ≤ 174 * (p1 + 1) := by omega
  have f2 : 175 * p2 ≤ 174 * (p2 + 1) := by omega
  have f3 : 175 * p3 ≤ 174 * (p3 + 1) := by omega
  calc 175 ^ 4 * (p0 * p1 * p2 * p3)
      = (175 * p0) * (175 * p1) * (175 * p2) * (175 * p3) := by ring
    _ ≤ (174 * (p0 + 1)) * (174 * (p1 + 1)) * (174 * (p2 + 1)) * (174 * (p3 + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul f0 f1) f2) f3
    _ = 174 ^ 4 * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1)) := by ring

private lemma close_amgm {B S p0 p1 p2 p3 M u1 u2 d : ℕ}
    (hd : 0 < d) (hP : p0 * p1 * p2 * p3 ≤ M)
    (hu1 : M * u1 ^ 4 ≤ 256 * d ^ 4) (hu2 : M * u2 ^ 2 ≤ 36 * d ^ 2)
    (hrat : 2 * B * d ≤ S * (d + u1 + u2))
    (hdef : S * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1)) < 2 * B * (p0 * p1 * p2 * p3)) :
    False := by
  have ham := amgm_prod4_bound hP hu1 hu2
  have h1 : 2 * B * (p0 * p1 * p2 * p3) * d ≤ S * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1)) * d := by
    calc 2 * B * (p0 * p1 * p2 * p3) * d
        = (2 * B * d) * (p0 * p1 * p2 * p3) := by ring
      _ ≤ (S * (d + u1 + u2)) * (p0 * p1 * p2 * p3) := Nat.mul_le_mul_right _ hrat
      _ = S * ((d + u1 + u2) * (p0 * p1 * p2 * p3)) := by ring
      _ ≤ S * (d * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1))) := Nat.mul_le_mul_left S ham
      _ = S * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1)) * d := by ring
  have h2 := Nat.mul_lt_mul_of_pos_right hdef hd
  omega

-- Main core theorem on explicit exponents and primes
private lemma core {a b c d p0 p1 p2 p3 p4 e0 e1 e2 e3 e4 : ℕ}
    (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h69 : 69 ≤ p0) (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (he0 : 0 < e0) (he1 : 0 < e1) (he2 : 0 < e2) (he3 : 0 < e3) (he4 : 0 < e4)
    (hlt : prefixB a b c d * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 < 10 ^ 21)
    (hw : (prefixB a b c d * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).Weird)
    (hdef : ∀ x ∈ (prefixB a b c d * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).properDivisors,
      x.Deficient) : False := by
  have ⟨hp0_71, hp1_73, hp2_79, hp3_83, hp4_89⟩ :=
    primes_ge_69 hp0 hp1 hp2 hp3 hp4 h69 h01 h12 h23 h34
  set B := prefixB a b c d
  set n := B * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4
  have hpe0 : p0 ≤ p0 ^ e0 := Nat.le_self_pow he0.ne' p0
  have hpe1 : p1 ≤ p1 ^ e1 := Nat.le_self_pow he1.ne' p1
  have hpe2 : p2 ≤ p2 ^ e2 := Nat.le_self_pow he2.ne' p2
  have hpe3 : p3 ≤ p3 ^ e3 := Nat.le_self_pow he3.ne' p3
  have hpe4 : p4 ≤ p4 ^ e4 := Nat.le_self_pow he4.ne' p4
  have h5min : 3024658859 ≤ p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
    have h1 : 71 * 73 * 79 * 83 * 89 ≤ p0 * p1 * p2 * p3 * p4 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp0_71 hp1_73) hp2_79) hp3_83) hp4_89
    have h2 : p0 * p1 * p2 * p3 * p4 ≤ p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpe0 hpe1) hpe2) hpe3) hpe4
    omega
  have hB_ge : 4039497 ≤ B := by
    have h3 : 3 ^ 3 ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) ha
    have h11 : 11 ^ 1 ≤ 11 ^ b := Nat.pow_le_pow_right (by decide) hb
    have h29 : 29 ^ 1 ≤ 29 ^ c := Nat.pow_le_pow_right (by decide) hc
    have h67 : 67 ^ 1 ≤ 67 ^ d := Nat.pow_le_pow_right (by decide) hd
    have hmul : 3 ^ 3 * 7 * 11 ^ 1 * 29 ^ 1 * 67 ^ 1 ≤ B :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 7 h3) h11) h29) h67
    simpa [B, prefixB] using hmul
  have hB_prod_lt : B * 3024658859 < 10 ^ 21 := by
    have h1 : B * 3024658859 ≤ n := by
      have : B * 3024658859 ≤ B * (p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) :=
        Nat.mul_le_mul_left B h5min
      have heq : B * (p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) = n := by dsimp only [n]; ring
      omega
    omega
  have hB_le : B ≤ 330615797224 := by omega
  have hp0_le : p0 ≤ 756 := by
    by_contra hgt; push Not at hgt
    have hpow : 757 ^ 5 ≤ p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
      have h0' : 757 ≤ p0 ^ e0 := by omega
      have h1' : 757 ≤ p1 ^ e1 := by omega
      have h2' : 757 ≤ p2 ^ e2 := by omega
      have h3' : 757 ≤ p3 ^ e3 := by omega
      have h4' : 757 ≤ p4 ^ e4 := by omega
      calc 757 ^ 5 = 757 * 757 * 757 * 757 * 757 := by ring
        _ ≤ p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0' h1') h2') h3') h4'
    have hbig : 4039497 * 757 ^ 5 ≤ n := by
      calc 4039497 * 757 ^ 5
          ≤ B * (p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := Nat.mul_le_mul hB_ge hpow
        _ = n := by dsimp only [n]; ring
    omega
  have hp4_le : p4 ≤ 7284274 := by
    by_contra hgt; push Not at hgt
    have h4min : 71 * 73 * 79 * 83 ≤ p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := by
      have h1 : 71 * 73 * 79 * 83 ≤ p0 * p1 * p2 * p3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp0_71 hp1_73) hp2_79) hp3_83
      have h2 : p0 * p1 * p2 * p3 ≤ p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpe0 hpe1) hpe2) hpe3
      omega
    have hbig : 4039497 * (71 * 73 * 79 * 83) * 7284275 ≤ n := by
      calc 4039497 * (71 * 73 * 79 * 83) * 7284275
          ≤ B * (p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) * p4 ^ e4 :=
            Nat.mul_le_mul (Nat.mul_le_mul hB_ge h4min) (by omega)
        _ = n := by dsimp only [n]; ring
    omega
  -- Coprimality chain
  have hp3_prime : Nat.Prime 3 := by decide
  have hp7_prime : Nat.Prime 7 := by decide
  have hp11_prime : Nat.Prime 11 := by decide
  have hp29_prime : Nat.Prime 29 := by decide
  have hp67_prime : Nat.Prime 67 := by decide
  have hcop_base : ∀ q : ℕ, q.Prime → 68 ≤ q → Nat.Coprime B q := by
    intro q hq hq68
    have c3 := coprime_pow_of_ne_prime (e := a) hp3_prime hq (by omega)
    have c7 := (Nat.coprime_primes hp7_prime hq).mpr (by omega)
    have c11 := coprime_pow_of_ne_prime (e := b) hp11_prime hq (by omega)
    have c29 := coprime_pow_of_ne_prime (e := c) hp29_prime hq (by omega)
    have c67 := coprime_pow_of_ne_prime (e := d) hp67_prime hq (by omega)
    exact (((c3.mul_left c7).mul_left c11).mul_left c29).mul_left c67
  -- Compute sigma(n) explicitly
  have hsig_B : ∑ x ∈ B.divisors, x = prefixSig a b c d := by
    have c37 : Nat.Coprime (3 ^ a) 7 := coprime_pow_of_ne_prime hp3_prime hp7_prime (by decide)
    have c37_11 : Nat.Coprime (3 ^ a * 7) (11 ^ b) :=
      ((coprime_pow_of_ne_prime hp3_prime hp11_prime (by decide)).mul_left
        ((Nat.coprime_primes hp7_prime hp11_prime).mpr (by decide))).pow_right b
    have c3711_29 : Nat.Coprime (3 ^ a * 7 * 11 ^ b) (29 ^ c) :=
      (((coprime_pow_of_ne_prime hp3_prime hp29_prime (by decide)).mul_left
        ((Nat.coprime_primes hp7_prime hp29_prime).mpr (by decide))).mul_left
        (coprime_pow_of_ne_prime hp11_prime hp29_prime (by decide))).pow_right c
    have c371129_67 : Nat.Coprime (3 ^ a * 7 * 11 ^ b * 29 ^ c) (67 ^ d) :=
      ((((coprime_pow_of_ne_prime hp3_prime hp67_prime (by decide)).mul_left
        ((Nat.coprime_primes hp7_prime hp67_prime).mpr (by decide))).mul_left
        (coprime_pow_of_ne_prime hp11_prime hp67_prime (by decide))).mul_left
        (coprime_pow_of_ne_prime hp29_prime hp67_prime (by decide))).pow_right d
    dsimp only [B, prefixB, prefixSig]
    rw [sum_divisors_mul_coprime c371129_67, sum_divisors_mul_coprime c3711_29,
        sum_divisors_mul_coprime c37_11, sum_divisors_mul_coprime c37,
        sum_divisors_prime_pow_eq_sigmaPE hp3_prime a,
        sum_divisors_prime_pow_eq_sigmaPE hp11_prime b,
        sum_divisors_prime_pow_eq_sigmaPE hp29_prime c,
        sum_divisors_prime_pow_eq_sigmaPE hp67_prime d]
    have h7 : ∑ x ∈ (7 : ℕ).divisors, x = 8 := by decide
    rw [h7]
  have hcop_p0 : Nat.Coprime B p0 := hcop_base p0 hp0 (by omega)
  have hcop_p1 : Nat.Coprime (B * p0 ^ e0) p1 :=
    (hcop_base p1 hp1 (by omega)).mul_left (coprime_pow_of_ne_prime hp0 hp1 (by omega))
  have hcop_p2 : Nat.Coprime (B * p0 ^ e0 * p1 ^ e1) p2 :=
    ((hcop_base p2 hp2 (by omega)).mul_left (coprime_pow_of_ne_prime hp0 hp2 (by omega))).mul_left
      (coprime_pow_of_ne_prime hp1 hp2 (by omega))
  have hcop_p3 : Nat.Coprime (B * p0 ^ e0 * p1 ^ e1 * p2 ^ e2) p3 :=
    (((hcop_base p3 hp3 (by omega)).mul_left (coprime_pow_of_ne_prime hp0 hp3 (by omega))).mul_left
      (coprime_pow_of_ne_prime hp1 hp3 (by omega))).mul_left (coprime_pow_of_ne_prime hp2 hp3 (by omega))
  have hcop_p4 : Nat.Coprime (B * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) p4 :=
    ((((hcop_base p4 hp4 (by omega)).mul_left (coprime_pow_of_ne_prime hp0 hp4 (by omega))).mul_left
      (coprime_pow_of_ne_prime hp1 hp4 (by omega))).mul_left
      (coprime_pow_of_ne_prime hp2 hp4 (by omega))).mul_left (coprime_pow_of_ne_prime hp3 hp4 (by omega))
  have hsig_n4 : ∑ x ∈ (B * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3).divisors, x =
      prefixSig a b c d * sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 := by
    rw [sum_divisors_mul_coprime (hcop_p3.pow_right e3),
        sum_divisors_mul_coprime (hcop_p2.pow_right e2),
        sum_divisors_mul_coprime (hcop_p1.pow_right e1),
        sum_divisors_mul_coprime (hcop_p0.pow_right e0),
        hsig_B,
        sum_divisors_prime_pow_eq_sigmaPE hp0 e0,
        sum_divisors_prime_pow_eq_sigmaPE hp1 e1,
        sum_divisors_prime_pow_eq_sigmaPE hp2 e2,
        sum_divisors_prime_pow_eq_sigmaPE hp3 e3]
  have hsig_n : ∑ x ∈ n.divisors, x =
      prefixSig a b c d * sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 := by
    dsimp only [n]
    rw [sum_divisors_mul_coprime (hcop_p4.pow_right e4), hsig_n4,
        sum_divisors_prime_pow_eq_sigmaPE hp4 e4]
  -- Build subset-sum coverage of n up to R_n
  set R0 := 1734 * 3 ^ (a - 3) * 11 ^ (b - 1)
  have hR0_ge : 1734 ≤ R0 := by
    have h1 : 1 ≤ 3 ^ (a - 3) := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ 11 ^ (b - 1) := Nat.one_le_pow _ _ (by decide)
    calc 1734 = 1734 * 1 * 1 := by decide
      _ ≤ 1734 * 3 ^ (a - 3) * 11 ^ (b - 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 1734 h1) h2
  have hcov0 : HasCov (3 ^ a * 7 * 11 ^ b) R0 := hasCov_3_7_11 ha hb
  have hnd29 : ¬ 29 ∣ 3 ^ a * 7 * 11 ^ b := not_dvd_of_coprime hp29_prime
    (((coprime_pow_of_ne_prime hp3_prime hp29_prime (by decide)).mul_left
      ((Nat.coprime_primes hp7_prime hp29_prime).mpr (by decide))).mul_left
      (coprime_pow_of_ne_prime hp11_prime hp29_prime (by decide)))
  have hcov1 : HasCov (3 ^ a * 7 * 11 ^ b * 29 ^ c) (R0 * sigmaPE 29 c) :=
    hasCov_mul_coprime_prime_pow (by positivity) hp29_prime hnd29 hR0_ge (by omega) hcov0 c
  have hR1_ge : 52020 ≤ R0 * sigmaPE 29 c := by
    have hs29 : 30 ≤ sigmaPE 29 c := sigmaPE_ge_add_one hc
    calc 52020 = 1734 * 30 := by decide
      _ ≤ R0 * sigmaPE 29 c := Nat.mul_le_mul hR0_ge hs29
  have hnd67 : ¬ 67 ∣ 3 ^ a * 7 * 11 ^ b * 29 ^ c := not_dvd_of_coprime hp67_prime
    ((((coprime_pow_of_ne_prime hp3_prime hp67_prime (by decide)).mul_left
      ((Nat.coprime_primes hp7_prime hp67_prime).mpr (by decide))).mul_left
      (coprime_pow_of_ne_prime hp11_prime hp67_prime (by decide))).mul_left
      (coprime_pow_of_ne_prime hp29_prime hp67_prime (by decide)))
  have hcov2 : HasCov B (R0 * sigmaPE 29 c * sigmaPE 67 d) :=
    hasCov_mul_coprime_prime_pow (by positivity) hp67_prime hnd67 (by omega) (by omega) hcov1 d
  have hR2_ge : 3537360 ≤ R0 * sigmaPE 29 c * sigmaPE 67 d := by
    have hs67 : 68 ≤ sigmaPE 67 d := sigmaPE_ge_add_one hd
    calc 3537360 = 52020 * 68 := by decide
      _ ≤ R0 * sigmaPE 29 c * sigmaPE 67 d := Nat.mul_le_mul hR1_ge hs67
  have hcov3 : HasCov (B * p0 ^ e0) (R0 * sigmaPE 29 c * sigmaPE 67 d * sigmaPE p0 e0) :=
    hasCov_mul_coprime_prime_pow (by omega) hp0 (not_dvd_of_coprime hp0 hcop_p0) (by omega) (by omega) hcov2 e0
  have hR3_ge : 254689920 ≤ R0 * sigmaPE 29 c * sigmaPE 67 d * sigmaPE p0 e0 := by
    have hsp0 : 72 ≤ sigmaPE p0 e0 := by have := sigmaPE_ge_add_one (p := p0) he0; omega
    calc 254689920 = 3537360 * 72 := by decide
      _ ≤ R0 * sigmaPE 29 c * sigmaPE 67 d * sigmaPE p0 e0 := Nat.mul_le_mul hR2_ge hsp0
  have hcov4 : HasCov (B * p0 ^ e0 * p1 ^ e1)
      (R0 * sigmaPE 29 c * sigmaPE 67 d * sigmaPE p0 e0 * sigmaPE p1 e1) :=
    hasCov_mul_coprime_prime_pow (Nat.mul_pos (by omega) (pow_pos hp0.pos e0)) hp1
      (not_dvd_of_coprime hp1 hcop_p1) (by omega) (by omega) hcov3 e1
  have hR4_ge : 254689920 ≤ R0 * sigmaPE 29 c * sigmaPE 67 d * sigmaPE p0 e0 * sigmaPE p1 e1 :=
    hR3_ge.trans (Nat.le_mul_of_pos_right _ (sigmaPE_pos p1 e1))
  have hcov5 : HasCov (B * p0 ^ e0 * p1 ^ e1 * p2 ^ e2)
      (R0 * sigmaPE 29 c * sigmaPE 67 d * sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2) :=
    hasCov_mul_coprime_prime_pow (Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos hp0.pos e0)) (pow_pos hp1.pos e1))
      hp2 (not_dvd_of_coprime hp2 hcop_p2) (by omega) (by omega) hcov4 e2
  have hR5_ge : 254689920 ≤ R0 * sigmaPE 29 c * sigmaPE 67 d * sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 :=
    hR4_ge.trans (Nat.le_mul_of_pos_right _ (sigmaPE_pos p2 e2))
  have hcov6 : HasCov (B * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3)
      (R0 * sigmaPE 29 c * sigmaPE 67 d * sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3) :=
    hasCov_mul_coprime_prime_pow
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos hp0.pos e0)) (pow_pos hp1.pos e1)) (pow_pos hp2.pos e2))
      hp3 (not_dvd_of_coprime hp3 hcop_p3) (by omega) (by omega) hcov5 e3
  have hR6_ge : 254689920 ≤ R0 * sigmaPE 29 c * sigmaPE 67 d * sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 :=
    hR5_ge.trans (Nat.le_mul_of_pos_right _ (sigmaPE_pos p3 e3))
  set Rn := R0 * sigmaPE 29 c * sigmaPE 67 d * sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4
  have hcov_n : HasCov n Rn :=
    hasCov_mul_coprime_prime_pow
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos hp0.pos e0)) (pow_pos hp1.pos e1)) (pow_pos hp2.pos e2)) (pow_pos hp3.pos e3))
      hp4 (not_dvd_of_coprime hp4 hcop_p4) (by omega) (by omega) hcov6 e4
  -- Compare Delta = sigma(n) - 2*n against Rn
  have hRn_ge : 1734 * n ≤ 2079 * Rn := by
    have h2079_R0 : 2079 * R0 = 1734 * (3 ^ a * 7 * 11 ^ b) := by
      dsimp only [R0]
      have h3a : 3 ^ 3 * 3 ^ (a - 3) = 3 ^ a := by rw [← pow_add, Nat.add_sub_of_le ha]
      have h11b : 11 * 11 ^ (b - 1) = 11 ^ b := by rw [← pow_succ', Nat.sub_add_cancel hb]
      calc 2079 * (1734 * 3 ^ (a - 3) * 11 ^ (b - 1))
          = 1734 * ((3 ^ 3 * 3 ^ (a - 3)) * 7 * (11 * 11 ^ (b - 1))) := by ring
        _ = 1734 * (3 ^ a * 7 * 11 ^ b) := by rw [h3a, h11b]
    have hmul := Nat.mul_le_mul
      (Nat.mul_le_mul
        (Nat.mul_le_mul
          (Nat.mul_le_mul
            (Nat.mul_le_mul
              (Nat.mul_le_mul (sigmaPE_ge_pow 29 c) (sigmaPE_ge_pow 67 d))
              (sigmaPE_ge_pow p0 e0))
            (sigmaPE_ge_pow p1 e1))
          (sigmaPE_ge_pow p2 e2))
        (sigmaPE_ge_pow p3 e3))
      (sigmaPE_ge_pow p4 e4)
    calc 1734 * n
        = 1734 * (3 ^ a * 7 * 11 ^ b) * (29 ^ c * 67 ^ d * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by
          dsimp only [n, B, prefixB]; ring
      _ = 2079 * R0 * (29 ^ c * 67 ^ d * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by
          rw [h2079_R0]
      _ ≤ 2079 * R0 * (sigmaPE 29 c * sigmaPE 67 d * sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4) :=
          Nat.mul_le_mul_left _ hmul
      _ = 2079 * Rn := by dsimp only [Rn]; ring
  have hsig_upper : ∑ x ∈ n.divisors, x ≤ 2 * n + Rn := by
    have b3 : 2 * sigmaPE 3 a < 3 * 3 ^ a := sigmaPE_mul_pred_lt (p := 3) (by decide) a
    have b11 : 10 * sigmaPE 11 b < 11 * 11 ^ b := sigmaPE_mul_pred_lt (p := 11) (by decide) b
    have b29 : 28 * sigmaPE 29 c < 29 * 29 ^ c := sigmaPE_mul_pred_lt (p := 29) (by decide) c
    have b67 : 66 * sigmaPE 67 d < 67 * 67 ^ d := sigmaPE_mul_pred_lt (p := 67) (by decide) d
    have bp0 : 70 * sigmaPE p0 e0 < 71 * p0 ^ e0 := sigmaPE_mul_70_lt hp0_71 e0
    have bp1 : 70 * sigmaPE p1 e1 < 71 * p1 ^ e1 := sigmaPE_mul_70_lt (by omega) e1
    have bp2 : 70 * sigmaPE p2 e2 < 71 * p2 ^ e2 := sigmaPE_mul_70_lt (by omega) e2
    have bp3 : 70 * sigmaPE p3 e3 < 71 * p3 ^ e3 := sigmaPE_mul_70_lt (by omega) e3
    have bp4 : 70 * sigmaPE p4 e4 < 71 * p4 ^ e4 := sigmaPE_mul_70_lt (by omega) e4
    have hcomb : (2 * 7 * 10 * 28 * 66 * 70 ^ 5) * ∑ x ∈ n.divisors, x ≤
        (3 * 8 * 11 * 29 * 67 * 71 ^ 5) * n := by
      rw [hsig_n]
      dsimp only [prefixSig, n, B, prefixB]
      have hB_up : (2 * 7 * 10 * 28 * 66) * (sigmaPE 3 a * 8 * sigmaPE 11 b * sigmaPE 29 c * sigmaPE 67 d) ≤
          (3 * 8 * 11 * 29 * 67) * (3 ^ a * 7 * 11 ^ b * 29 ^ c * 67 ^ d) := by
        calc (2 * 7 * 10 * 28 * 66) * (sigmaPE 3 a * 8 * sigmaPE 11 b * sigmaPE 29 c * sigmaPE 67 d)
            = (2 * sigmaPE 3 a) * (7 * 8) * (10 * sigmaPE 11 b) * (28 * sigmaPE 29 c) * (66 * sigmaPE 67 d) := by ring
          _ ≤ (3 * 3 ^ a) * (7 * 8) * (11 * 11 ^ b) * (29 * 29 ^ c) * (67 * 67 ^ d) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ b3.le) b11.le) b29.le) b67.le
          _ = (3 * 8 * 11 * 29 * 67) * (3 ^ a * 7 * 11 ^ b * 29 ^ c * 67 ^ d) := by ring
      have hP_up : 70 ^ 5 * (sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4) ≤
          71 ^ 5 * (p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by
        calc 70 ^ 5 * (sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4)
            = (70 * sigmaPE p0 e0) * (70 * sigmaPE p1 e1) * (70 * sigmaPE p2 e2) * (70 * sigmaPE p3 e3) * (70 * sigmaPE p4 e4) := by ring
          _ ≤ (71 * p0 ^ e0) * (71 * p1 ^ e1) * (71 * p2 ^ e2) * (71 * p3 ^ e3) * (71 * p4 ^ e4) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul bp0.le bp1.le) bp2.le) bp3.le) bp4.le
          _ = 71 ^ 5 * (p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by ring
      calc (2 * 7 * 10 * 28 * 66 * 70 ^ 5) *
              (sigmaPE 3 a * 8 * sigmaPE 11 b * sigmaPE 29 c * sigmaPE 67 d *
               sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4)
          = ((2 * 7 * 10 * 28 * 66) * (sigmaPE 3 a * 8 * sigmaPE 11 b * sigmaPE 29 c * sigmaPE 67 d)) *
            (70 ^ 5 * (sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4)) := by ring
        _ ≤ ((3 * 8 * 11 * 29 * 67) * (3 ^ a * 7 * 11 ^ b * 29 ^ c * 67 ^ d)) *
            (71 ^ 5 * (p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4)) := Nat.mul_le_mul hB_up hP_up
        _ = (3 * 8 * 11 * 29 * 67 * 71 ^ 5) *
            (3 ^ a * 7 * 11 ^ b * 29 ^ c * 67 ^ d * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by ring
    have hconst : 2079 * (3 * 8 * 11 * 29 * 67 * 71 ^ 5) ≤ (2 * 2079 + 1734) * (2 * 7 * 10 * 28 * 66 * 70 ^ 5) := by decide +kernel
    have hfin : (2079 * (2 * 7 * 10 * 28 * 66 * 70 ^ 5)) * ∑ x ∈ n.divisors, x ≤
        (2079 * (2 * 7 * 10 * 28 * 66 * 70 ^ 5)) * (2 * n + Rn) := by
      calc (2079 * (2 * 7 * 10 * 28 * 66 * 70 ^ 5)) * ∑ x ∈ n.divisors, x
          = 2079 * ((2 * 7 * 10 * 28 * 66 * 70 ^ 5) * ∑ x ∈ n.divisors, x) := by ring
        _ ≤ 2079 * ((3 * 8 * 11 * 29 * 67 * 71 ^ 5) * n) := Nat.mul_le_mul_left 2079 hcomb
        _ = (2079 * (3 * 8 * 11 * 29 * 67 * 71 ^ 5)) * n := by ring
        _ ≤ ((2 * 2079 + 1734) * (2 * 7 * 10 * 28 * 66 * 70 ^ 5)) * n := Nat.mul_le_mul_right n hconst
        _ = (2 * 7 * 10 * 28 * 66 * 70 ^ 5) * (2 * 2079 * n + 1734 * n) := by ring
        _ ≤ (2 * 7 * 10 * 28 * 66 * 70 ^ 5) * (2 * 2079 * n + 2079 * Rn) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add_left hRn_ge _)
        _ = (2079 * (2 * 7 * 10 * 28 * 66 * 70 ^ 5)) * (2 * n + Rn) := by ring
    exact Nat.le_of_mul_le_mul_left hfin (by decide)
  -- Weird => Delta in {2, 6, 26}
  have hn_pos : 0 < n := by
    have : 0 < B := by omega
    have : 0 < p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by omega
    have heq : n = B * (p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by dsimp only [n]; ring
    rw [heq]; exact Nat.mul_pos (by omega) (by omega)
  have hAb : 2 * n < ∑ x ∈ n.divisors, x := by
    have h1 : n < ∑ x ∈ n.properDivisors, x := hw.1
    have hsp := sum_div_split hn_pos
    omega
  set Delta := (∑ x ∈ n.divisors, x) - 2 * n
  have hD_le : Delta ≤ Rn := by omega
  have hD_hole : Delta = 2 ∨ Delta = 5 ∨ Delta = 6 ∨ Delta = 26 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨T, hT, hsum⟩ := hcov_n Delta hD_le hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2
    exact hw.2 (pseudoperfect_of_complement hn_pos hAb hT hsum)
  have h2_dvd_sig : 2 ∣ ∑ x ∈ n.divisors, x := by
    rw [hsig_n]
    dsimp only [prefixSig]
    exact ⟨sigmaPE 3 a * 4 * sigmaPE 11 b * sigmaPE 29 c * sigmaPE 67 d *
      sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4, by ring⟩
  have h2_dvd_D : 2 ∣ Delta := by
    obtain ⟨k, hk⟩ := h2_dvd_sig
    exact ⟨k - n, by omega⟩
  have hD_26 : Delta = 2 ∨ Delta = 6 ∨ Delta = 26 := by
    rcases hD_hole with h | h | h | h
    · exact Or.inl h
    · rw [h] at h2_dvd_D; exact absurd h2_dvd_D (by decide)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  -- Prefix exponent bounds and gcd divisibility on Delta
  have ha_le : a ≤ 13 := by
    by_contra hgt; push Not at hgt
    have h1 : 3 ^ 14 ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) hgt
    have h2 : 11 ≤ 11 ^ b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 11) hb
    have h3 : 29 ≤ 29 ^ c := by simpa using Nat.pow_le_pow_right (by decide : 0 < 29) hc
    have h4 : 67 ≤ 67 ^ d := by simpa using Nat.pow_le_pow_right (by decide : 0 < 67) hd
    have : 3 ^ 14 * 7 * 11 * 29 * 67 ≤ B :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 7 h1) h2) h3) h4
    omega
  have hb_le : b ≤ 5 := by
    by_contra hgt; push Not at hgt
    have h1 : 3 ^ 3 ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) ha
    have h2 : 11 ^ 6 ≤ 11 ^ b := Nat.pow_le_pow_right (by decide) hgt
    have h3 : 29 ≤ 29 ^ c := by simpa using Nat.pow_le_pow_right (by decide : 0 < 29) hc
    have h4 : 67 ≤ 67 ^ d := by simpa using Nat.pow_le_pow_right (by decide : 0 < 67) hd
    have : 3 ^ 3 * 7 * 11 ^ 6 * 29 * 67 ≤ B :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 7 h1) h2) h3) h4
    omega
  have hc_le : c ≤ 4 := by
    by_contra hgt; push Not at hgt
    have h1 : 3 ^ 3 ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) ha
    have h2 : 11 ≤ 11 ^ b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 11) hb
    have h3 : 29 ^ 5 ≤ 29 ^ c := Nat.pow_le_pow_right (by decide) hgt
    have h4 : 67 ≤ 67 ^ d := by simpa using Nat.pow_le_pow_right (by decide : 0 < 67) hd
    have : 3 ^ 3 * 7 * 11 * 29 ^ 5 * 67 ≤ B :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 7 h1) h2) h3) h4
    omega
  have hd_le : d ≤ 3 := by
    by_contra hgt; push Not at hgt
    have h1 : 3 ^ 3 ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) ha
    have h2 : 11 ≤ 11 ^ b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 11) hb
    have h3 : 29 ≤ 29 ^ c := by simpa using Nat.pow_le_pow_right (by decide : 0 < 29) hc
    have h4 : 67 ^ 4 ≤ 67 ^ d := Nat.pow_le_pow_right (by decide) hgt
    have : 3 ^ 3 * 7 * 11 * 29 * 67 ^ 4 ≤ B :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 7 h1) h2) h3) h4
    omega
  set g := Nat.gcd (prefixSig a b c d) (2 * B)
  have hg_dvd_D : g ∣ Delta := by
    have hg1 : g ∣ ∑ x ∈ n.divisors, x := by
      rw [hsig_n]
      exact (Nat.gcd_dvd_left _ _).trans ⟨sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4, by ring⟩
    have hg2 : g ∣ 2 * n := by
      exact (Nat.gcd_dvd_right _ _).trans ⟨p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4, by dsimp only [n]; ring⟩
    exact Nat.dvd_sub hg1 hg2
  have hpok := prefix_all_ok ⟨a - 3, by omega⟩ ⟨b - 1, by omega⟩ ⟨c - 1, by omega⟩ ⟨d - 1, by omega⟩
  rw [show a - 3 + 3 = a by omega, show b - 1 + 1 = b by omega,
      show c - 1 + 1 = c by omega, show d - 1 + 1 = d by omega] at hpok
  unfold prefixTupleOk at hpok
  rw [if_pos hB_prod_lt] at hpok
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hpok
  have hsurv : ((a = 3 ∧ b = 1 ∧ c = 4 ∧ d = 1) ∨
                (a = 3 ∧ b = 4 ∧ c = 1 ∧ d = 1) ∨
                (a = 6 ∧ b = 4 ∧ c = 1 ∧ d = 1)) ∧ Delta = 6 := by
    rcases hpok with ⟨⟨h2n, h6n⟩, h26n⟩ | ⟨hcase, h2n, h26n⟩
    · rcases hD_26 with h | h | h
      · rw [h] at hg_dvd_D; exact absurd (Nat.mod_eq_zero_of_dvd hg_dvd_D) h2n
      · rw [h] at hg_dvd_D; exact absurd (Nat.mod_eq_zero_of_dvd hg_dvd_D) h6n
      · rw [h] at hg_dvd_D; exact absurd (Nat.mod_eq_zero_of_dvd hg_dvd_D) h26n
    · have hD6 : Delta = 6 := by
        rcases hD_26 with h | h | h
        · rw [h] at hg_dvd_D; exact absurd (Nat.mod_eq_zero_of_dvd hg_dvd_D) h2n
        · exact h
        · rw [h] at hg_dvd_D; exact absurd (Nat.mod_eq_zero_of_dvd hg_dvd_D) h26n
      have hcase' : (a = 3 ∧ b = 1 ∧ c = 4 ∧ d = 1) ∨
                    (a = 3 ∧ b = 4 ∧ c = 1 ∧ d = 1) ∨
                    (a = 6 ∧ b = 4 ∧ c = 1 ∧ d = 1) := by
        rcases hcase with (⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩) | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
        · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
      exact ⟨hcase', hD6⟩
  -- For all 3 surviving tuples: B >= 5376570507 and 3 | prefixSig a b c d
  have hB_big : 5376570507 ≤ B ∧ 3 ∣ prefixSig a b c d := by
    dsimp only [B]
    rcases hsurv.1 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨by decide +kernel, by decide +kernel⟩
    · exact ⟨by decide +kernel, by decide +kernel⟩
    · exact ⟨by decide +kernel, by decide +kernel⟩
  -- Hence e0 = e1 = e2 = e3 = e4 = 1
  have he_eq_1 : e0 = 1 ∧ e1 = 1 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 1 := by
    have hcontra_ge2 : 71 * 3024658859 ≤ p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 → False := by
      intro hbig
      have : 5376570507 * (71 * 3024658859) ≤ n := by
        calc 5376570507 * (71 * 3024658859)
            ≤ B * (p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := Nat.mul_le_mul hB_big.1 hbig
          _ = n := by dsimp only [n]; ring
      omega
    have he0_1 : e0 = 1 := by
      by_contra hne
      have hge2 : 2 ≤ e0 := by omega
      have hsq : 71 * 71 ≤ p0 ^ e0 := by
        calc 71 * 71 = 71 ^ 2 := by ring
          _ ≤ p0 ^ 2 := Nat.pow_le_pow_left hp0_71 2
          _ ≤ p0 ^ e0 := Nat.pow_le_pow_right hp0.pos hge2
      have hbig : 71 * 3024658859 ≤ p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
        calc 71 * 3024658859 = (71 * 71) * 73 * 79 * 83 * 89 := by decide
          _ ≤ p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hsq (hp1_73.trans hpe1))
              (hp2_79.trans hpe2)) (hp3_83.trans hpe3)) (hp4_89.trans hpe4)
      exact hcontra_ge2 hbig
    have he1_1 : e1 = 1 := by
      by_contra hne
      have hge2 : 2 ≤ e1 := by omega
      have hsq : 71 * 73 ≤ p1 ^ e1 := by
        calc 71 * 73 ≤ 73 ^ 2 := by decide
          _ ≤ p1 ^ 2 := Nat.pow_le_pow_left hp1_73 2
          _ ≤ p1 ^ e1 := Nat.pow_le_pow_right hp1.pos hge2
      have hbig : 71 * 3024658859 ≤ p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
        calc 71 * 3024658859 = 71 * (71 * 73) * 79 * 83 * 89 := by decide
          _ ≤ p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp0_71.trans hpe0) hsq)
              (hp2_79.trans hpe2)) (hp3_83.trans hpe3)) (hp4_89.trans hpe4)
      exact hcontra_ge2 hbig
    have he2_1 : e2 = 1 := by
      by_contra hne
      have hge2 : 2 ≤ e2 := by omega
      have hsq : 71 * 79 ≤ p2 ^ e2 := by
        calc 71 * 79 ≤ 79 ^ 2 := by decide
          _ ≤ p2 ^ 2 := Nat.pow_le_pow_left hp2_79 2
          _ ≤ p2 ^ e2 := Nat.pow_le_pow_right hp2.pos hge2
      have hbig : 71 * 3024658859 ≤ p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
        calc 71 * 3024658859 = 71 * 73 * (71 * 79) * 83 * 89 := by decide
          _ ≤ p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp0_71.trans hpe0) (hp1_73.trans hpe1))
              hsq) (hp3_83.trans hpe3)) (hp4_89.trans hpe4)
      exact hcontra_ge2 hbig
    have he3_1 : e3 = 1 := by
      by_contra hne
      have hge2 : 2 ≤ e3 := by omega
      have hsq : 71 * 83 ≤ p3 ^ e3 := by
        calc 71 * 83 ≤ 83 ^ 2 := by decide
          _ ≤ p3 ^ 2 := Nat.pow_le_pow_left hp3_83 2
          _ ≤ p3 ^ e3 := Nat.pow_le_pow_right hp3.pos hge2
      have hbig : 71 * 3024658859 ≤ p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
        calc 71 * 3024658859 = 71 * 73 * 79 * (71 * 83) * 89 := by decide
          _ ≤ p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp0_71.trans hpe0) (hp1_73.trans hpe1))
              (hp2_79.trans hpe2)) hsq) (hp4_89.trans hpe4)
      exact hcontra_ge2 hbig
    have he4_1 : e4 = 1 := by
      by_contra hne
      have hge2 : 2 ≤ e4 := by omega
      have hsq : 71 * 89 ≤ p4 ^ e4 := by
        calc 71 * 89 ≤ 89 ^ 2 := by decide
          _ ≤ p4 ^ 2 := Nat.pow_le_pow_left hp4_89 2
          _ ≤ p4 ^ e4 := Nat.pow_le_pow_right hp4.pos hge2
      have hbig : 71 * 3024658859 ≤ p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
        calc 71 * 3024658859 = 71 * 73 * 79 * 83 * (71 * 89) := by decide
          _ ≤ p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp0_71.trans hpe0) (hp1_73.trans hpe1))
              (hp2_79.trans hpe2)) (hp3_83.trans hpe3)) hsq
      exact hcontra_ge2 hbig
    exact ⟨he0_1, he1_1, he2_1, he3_1, he4_1⟩
  rcases he_eq_1 with ⟨rfl, rfl, rfl, rfl, rfl⟩
  -- 9 | n and sigma(n) = 2*n + 6 => ¬ 9 | sigma(n) => each p_i % 3 = 1
  have h9_ndvd_sig : ¬ 9 ∣ ∑ x ∈ n.divisors, x := by
    have h9n : 9 ∣ n := by
      have h93 : 9 ∣ 3 ^ a := (by decide : 9 ∣ 3 ^ 3).trans (Nat.pow_dvd_pow 3 ha)
      exact h93.trans ⟨7 * 11 ^ b * 29 ^ c * 67 ^ d * p0 ^ 1 * p1 ^ 1 * p2 ^ 1 * p3 ^ 1 * p4 ^ 1, by
        dsimp only [n, B, prefixB]; ring⟩
    have hsig_eq : ∑ x ∈ n.divisors, x = 2 * n + 6 := by omega
    rw [hsig_eq]
    intro h9
    obtain ⟨k, hk⟩ := h9n
    obtain ⟨m, hm⟩ := h9
    omega
  have hmod1 : ∀ q : ℕ, q.Prime → 71 ≤ q → (q + 1) ∣ (sigmaPE p0 1 * sigmaPE p1 1 * sigmaPE p2 1 * sigmaPE p3 1 * sigmaPE p4 1) → q % 3 = 1 := by
    intro q hq hq71 hqdvd
    have hnd3 : ¬ 3 ∣ q := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq hp3_prime hq).mp h; omega
    have hnd3_1 : ¬ 3 ∣ (q + 1) := by
      intro h3q
      have h9 : 9 ∣ ∑ x ∈ n.divisors, x := by
        rw [hsig_n]
        have : 3 * 3 ∣ prefixSig a b c d * (sigmaPE p0 1 * sigmaPE p1 1 * sigmaPE p2 1 * sigmaPE p3 1 * sigmaPE p4 1) :=
          Nat.mul_dvd_mul hB_big.2 (h3q.trans hqdvd)
        simpa [mul_assoc] using this
      exact h9_ndvd_sig h9
    omega
  have hsp1 (q : ℕ) : sigmaPE q 1 = q + 1 := by simp [sigmaPE]; ring
  have hm0 : p0 % 3 = 1 := hmod1 p0 hp0 hp0_71
    (by rw [hsp1 p0]; exact ⟨sigmaPE p1 1 * sigmaPE p2 1 * sigmaPE p3 1 * sigmaPE p4 1, by ring⟩)
  have hm1 : p1 % 3 = 1 := hmod1 p1 hp1 (by omega)
    (by rw [hsp1 p1]; exact ⟨sigmaPE p0 1 * sigmaPE p2 1 * sigmaPE p3 1 * sigmaPE p4 1, by ring⟩)
  have hm2 : p2 % 3 = 1 := hmod1 p2 hp2 (by omega)
    (by rw [hsp1 p2]; exact ⟨sigmaPE p0 1 * sigmaPE p1 1 * sigmaPE p3 1 * sigmaPE p4 1, by ring⟩)
  have hm3 : p3 % 3 = 1 := hmod1 p3 hp3 (by omega)
    (by rw [hsp1 p3]; exact ⟨sigmaPE p0 1 * sigmaPE p1 1 * sigmaPE p2 1 * sigmaPE p4 1, by ring⟩)
  have hm4 : p4 % 3 = 1 := hmod1 p4 hp4 (by omega)
    (by rw [hsp1 p4]; exact ⟨sigmaPE p0 1 * sigmaPE p1 1 * sigmaPE p2 1 * sigmaPE p3 1, by ring⟩)
  have hp4_109 : 109 ≤ p4 := primes_1mod3_ge_71 hp0 hp1 hp2 hp3 hp4 hm0 hm1 hm2 hm3 hm4 hp0_71 h01 h12 h23 h34
  -- Proper divisor B * p0 * p1 * p2 * p3 must be deficient
  have hdef4 : prefixSig a b c d * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1)) <
      2 * B * (p0 * p1 * p2 * p3) := by
    set d4 := B * p0 ^ 1 * p1 ^ 1 * p2 ^ 1 * p3 ^ 1
    have hd4_mem : d4 ∈ n.properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨⟨p4 ^ 1, rfl⟩, ?_⟩
      have hd4_pos : 0 < d4 := by
        dsimp only [d4]
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (by omega)
      have : d4 * 1 < d4 * p4 := Nat.mul_lt_mul_of_pos_left (by omega) hd4_pos
      simpa [n, d4] using this
    have hd4_def := hdef d4 hd4_mem
    unfold Nat.Deficient at hd4_def
    have hd4_pos : 0 < d4 := by
      dsimp only [d4]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (by omega)
    have hsp := sum_div_split hd4_pos
    have hlt_sig : ∑ x ∈ d4.divisors, x < 2 * d4 := by omega
    rw [hsig_n4, hsp1 p0, hsp1 p1, hsp1 p2, hsp1 p3] at hlt_sig
    have hlhs : prefixSig a b c d * (p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) =
        prefixSig a b c d * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1)) := by ring
    have hrhs : 2 * d4 = 2 * B * (p0 * p1 * p2 * p3) := by dsimp only [d4]; ring
    omega
  have hP_lt : B * (p0 * p1 * p2 * p3) * p4 < 10 ^ 21 := by
    have : B * (p0 * p1 * p2 * p3) * p4 = n := by dsimp only [n]; ring
    omega
  -- Close each of the 3 surviving prefix tuples via integer AM-GM
  rcases hsurv.1 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · -- (3, 1, 4, 1): unconditional p4 >= 109
    have hP_le : p0 * p1 * p2 * p3 ≤ 93121983 := by
      have h1 : B * (p0 * p1 * p2 * p3) * 109 ≤ B * (p0 * p1 * p2 * p3) * p4 :=
        Nat.mul_le_mul_left _ hp4_109
      have hBval : B = 98519292333 := by dsimp only [B]; decide +kernel
      rw [hBval] at h1 hP_lt
      omega
    exact close_amgm (d := 1000000) (M := 93121983) (u1 := 40718) (u2 := 621)
      (by decide) hP_le (by decide +kernel) (by decide +kernel) (by dsimp only [B]; decide +kernel) hdef4
  · -- (3, 4, 1, 1): split p3 <= 174 vs p3 >= 175 (=> p4 >= 193)
    by_cases h174 : p3 ≤ 174
    · have hs := small_p3_bound h01 h12 h23 h174
      have hrat : 2 * B * 174 ^ 4 ≤ prefixSig 3 4 1 1 * 175 ^ 4 := by dsimp only [B]; decide +kernel
      have h1 : 2 * B * (p0 * p1 * p2 * p3) * 174 ^ 4 ≤
          prefixSig 3 4 1 1 * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1)) * 174 ^ 4 := by
        calc 2 * B * (p0 * p1 * p2 * p3) * 174 ^ 4
            = (2 * B * 174 ^ 4) * (p0 * p1 * p2 * p3) := by ring
          _ ≤ (prefixSig 3 4 1 1 * 175 ^ 4) * (p0 * p1 * p2 * p3) := Nat.mul_le_mul_right _ hrat
          _ = prefixSig 3 4 1 1 * (175 ^ 4 * (p0 * p1 * p2 * p3)) := by ring
          _ ≤ prefixSig 3 4 1 1 * (174 ^ 4 * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1))) :=
              Nat.mul_le_mul_left _ hs
          _ = prefixSig 3 4 1 1 * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1)) * 174 ^ 4 := by ring
      have h2 := Nat.mul_lt_mul_of_pos_right hdef4 (by decide : 0 < 174 ^ 4)
      omega
    · have hp4_193 : 193 ≤ p4 := prime_1mod3_ge_175 hp3 hp4 hm3 hm4 (by omega) h34
      have hP_le : p0 * p1 * p2 * p3 ≤ 963689984 := by
        have h1 : B * (p0 * p1 * p2 * p3) * 193 ≤ B * (p0 * p1 * p2 * p3) * p4 :=
          Nat.mul_le_mul_left _ hp4_193
        have hBval : B = 5376570507 := by dsimp only [B]; decide +kernel
        rw [hBval] at h1 hP_lt
        omega
      exact close_amgm (d := 1000000) (M := 963689984) (u1 := 22702) (u2 := 193)
        (by decide) hP_le (by decide +kernel) (by decide +kernel) (by dsimp only [B]; decide +kernel) hdef4
  · -- (6, 4, 1, 1): unconditional p4 >= 109
    have hP_le : p0 * p1 * p2 * p3 ≤ 63198153 := by
      have h1 : B * (p0 * p1 * p2 * p3) * 109 ≤ B * (p0 * p1 * p2 * p3) * p4 :=
        Nat.mul_le_mul_left _ hp4_109
      have hBval : B = 145167403689 := by dsimp only [B]; decide +kernel
      rw [hBval] at h1 hP_lt
      omega
    exact close_amgm (d := 1000000) (M := 63198153) (u1 := 44862) (u2 := 754)
      (by decide) hP_le (by decide +kernel) (by decide +kernel) (by dsimp only [B]; decide +kernel) hdef4

end Erdos470H3R1H1

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro xs ys ⟨hxs, hys, hlen⟩ _ n hlt hw hdef
  rcases xs with _ | ⟨⟨p3, a⟩, xs⟩; · simp at hxs
  rcases xs with _ | ⟨⟨p7, e7⟩, xs⟩; · simp at hxs
  rcases xs with _ | ⟨⟨p11, b⟩, xs⟩; · simp at hxs
  rcases xs with _ | ⟨⟨p29, c⟩, xs⟩; · simp at hxs
  rcases xs with _ | ⟨⟨p67, d⟩, xs⟩; · simp at hxs
  rcases xs with _ | ⟨_, _⟩; swap; · simp at hxs
  rcases ys with _ | ⟨⟨p0, e0⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨p1, e1⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨p2, e2⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨p3', e3⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨p4, e4⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨_, _⟩; swap; · simp at hlen
  simp only [List.forall₂_cons, List.Forall₂.nil, and_true] at hxs
  rcases hxs with ⟨⟨_, rfl, ha, _⟩, ⟨_, rfl, _, he7⟩, ⟨_, rfl, hb, _⟩, ⟨_, rfl, hc, _⟩, ⟨_, rfl, hd, _⟩⟩
  have he7_eq : e7 = 1 := (he7 trivial).symm
  subst he7_eq
  simp only [List.foldr] at hys
  rcases hys with ⟨h69, _, hp0, _, he0, h01, _, hp1, _, he1, h12, _, hp2, _, he2,
    h23, _, hp3, _, he3, h34, _, hp4, _, he4, _⟩
  have hn : n = Erdos470H3R1H1.prefixB a b c d * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3' ^ e3 * p4 ^ e4 := by
    dsimp only [n, Erdos470H3R1H1.prefixB]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    ring
  rw [hn] at hlt hw hdef
  exact Erdos470H3R1H1.core ha hb hc hd hp0 hp1 hp2 hp3 hp4 h69
    (by omega) (by omega) (by omega) (by omega) he0 he1 he2 he3 he4 hlt hw hdef
