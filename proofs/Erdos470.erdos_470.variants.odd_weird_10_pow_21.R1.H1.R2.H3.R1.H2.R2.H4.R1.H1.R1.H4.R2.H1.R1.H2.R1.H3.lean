import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1

/-
The 315 seed has divisor sum 624. Bounding the four remaining
geometric sums restricts the fifth prime to 347 through 467 and the
last prime to under 6000. Establish coverage of the middle interval
for each pair, lift it through all prime powers, and use divisibility
by 13 to exclude the only remaining small excess.

Uses the interval and complement argument of S105 by @adammcarter, PR #242664.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)
namespace Seed317

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => simp only [sigmaPE]; exact Nat.le_add_left _ _

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring

private lemma sigmaPE_mul_sub_add_one {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    simp only [sigmaPE]
    have h1 : (sigmaPE p e + p ^ (e + 1)) * (p - 1) + 1 =
        (sigmaPE p e * (p - 1) + 1) + p ^ (e + 1) * (p - 1) := by ring
    rw [h1, ih]
    have h2 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h2, show 1 + (p - 1) = p by omega, ← pow_succ]

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p * p ^ e := by
  have h := sigmaPE_mul_sub_add_one hp e
  rw [pow_succ'] at h
  omega

private lemma sigmaPE_mul_sub_lt_of_le {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE p e * (b - 1) < p ^ e * b := by
  have hp1 : 1 ≤ p := by omega
  have h1 : sigmaPE p e * (p - 1) < p * p ^ e := sigmaPE_mul_sub_lt hp1 e
  have h2 : (b - 1) * p ≤ b * (p - 1) := by
    have ha : (b - 1) * p + p = b * p := by
      have : b - 1 + 1 = b := by omega
      calc (b - 1) * p + p = (b - 1 + 1) * p := by ring
        _ = b * p := by rw [this]
    have hc : b * (p - 1) + b = b * p := by
      have : p - 1 + 1 = p := by omega
      calc b * (p - 1) + b = b * (p - 1 + 1) := by ring
        _ = b * p := by rw [this]
    omega
  have h3 : (sigmaPE p e * (b - 1)) * p < (p ^ e * b) * p := by
    calc (sigmaPE p e * (b - 1)) * p
        = sigmaPE p e * ((b - 1) * p) := by ring
      _ ≤ sigmaPE p e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = b * (sigmaPE p e * (p - 1)) := by ring
      _ < b * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = (p ^ e * b) * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3
private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

/- ### Verified merged interval-list subset-sum certifier -/

private def ValidIvs (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

private def pushIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if a ≤ iv.1 ∧ iv.1 ≤ b + 1 then (a, max b iv.2) :: rest
    else iv :: (a, b) :: rest

private lemma validIvs_pushIv {S : Finset ℕ} {iv : ℕ × ℕ} {acc : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : ValidIvs S acc) :
    ValidIvs S (pushIv iv acc) := by
  cases acc with
  | nil =>
    intro j hj t ht1 ht2
    simp only [pushIv, List.mem_singleton] at hj
    subst hj
    exact hiv t ht1 ht2
  | cons hd tl =>
    rcases hd with ⟨a, b⟩
    dsimp only [pushIv]
    split_ifs with h
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · by_cases htb : t ≤ b
        · exact hacc (a, b) (List.mem_cons_self ..) t ht1 htb
        · exact hiv t (by omega) (by omega)
      · exact hacc j (List.mem_cons_of_mem _ htl) t ht1 ht2
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · exact hiv t ht1 ht2
      · exact hacc j htl t ht1 ht2

private def mergeIvsRev : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys, acc => xs ++ ys ++ acc
  | _ + 1, [], [], acc => acc
  | fuel + 1, x :: xs, [], acc => mergeIvsRev fuel xs [] (pushIv x acc)
  | fuel + 1, [], y :: ys, acc => mergeIvsRev fuel [] ys (pushIv y acc)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x.1 ≤ y.1 then mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
    else mergeIvsRev fuel (x :: xs) ys (pushIv y acc)

private lemma validIvs_mergeIvsRev {S : Finset ℕ} :
    ∀ (fuel : ℕ) (xs ys acc : List (ℕ × ℕ)),
      ValidIvs S xs → ValidIvs S ys → ValidIvs S acc →
      ValidIvs S (mergeIvsRev fuel xs ys acc)
  | 0, xs, ys, acc, hxs, hys, hacc => by
    intro j hj t ht1 ht2
    simp only [mergeIvsRev, List.mem_append] at hj
    rcases hj with (h | h) | h
    · exact hxs j h t ht1 ht2
    · exact hys j h t ht1 ht2
    · exact hacc j h t ht1 ht2
  | _ + 1, [], [], acc, _, _, hacc => hacc
  | fuel + 1, x :: xs, [], acc, hxs, _, hacc =>
    validIvs_mergeIvsRev fuel xs [] (pushIv x acc)
      (fun j hj => hxs j (List.mem_cons_of_mem _ hj))
      (fun _ h => nomatch h)
      (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
  | fuel + 1, [], y :: ys, acc, _, hys, hacc =>
    validIvs_mergeIvsRev fuel [] ys (pushIv y acc)
      (fun _ h => nomatch h)
      (fun j hj => hys j (List.mem_cons_of_mem _ hj))
      (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)
  | fuel + 1, x :: xs, y :: ys, acc, hxs, hys, hacc => by
    dsimp only [mergeIvsRev]
    split_ifs
    · exact validIvs_mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
        (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hys
        (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
    · exact validIvs_mergeIvsRev fuel (x :: xs) ys (pushIv y acc)
        hxs (fun j hj => hys j (List.mem_cons_of_mem _ hj))
        (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)

private def mergeIvs (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeIvsRev (xs.length + ys.length + 1) xs ys []).reverse

private lemma validIvs_mergeIvs {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : ValidIvs S xs) (hys : ValidIvs S ys) :
    ValidIvs S (mergeIvs xs ys) := by
  intro j hj t ht1 ht2
  exact validIvs_mergeIvsRev _ xs ys [] hxs hys (fun _ h => nomatch h) j (List.mem_reverse.mp hj) t ht1 ht2

private def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs ivs (ivs.map fun iv => (iv.1 + x, iv.2 + x))

private lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : ValidIvs S ivs) :
    ValidIvs (insert x S) (stepIvs ivs x) := by
  apply validIvs_mergeIvs
  · intro j hj t ht1 ht2
    obtain ⟨T, hT, hs⟩ := h j hj t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x S), hs⟩
  · intro j hj t ht1 ht2
    obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hj
    obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
    have hnx : x ∉ T := fun hxt => hx (hT hxt)
    refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
    rw [Finset.sum_insert hnx, hs]; omega

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

private lemma validIvs_subsetSumIvs : ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro j hj t ht1 ht2
    simp only [subsetSumIvs, List.mem_singleton] at hj
    subst hj
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp; omega
  | x :: xs, hnd => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    have hnot : x ∉ xs.toFinset := by simpa [List.mem_toFinset] using hx
    have ih := validIvs_subsetSumIvs xs hnd'
    have hstep := validIvs_stepIvs hnot ih
    simpa [subsetSumIvs, List.toFinset_cons] using hstep

private def nodupBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs

private lemma nodup_of_nodupBool : ∀ {l : List ℕ}, nodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_nodupBool h.2⟩
    intro hmem
    have : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [h.1] at this; cases this

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega

private def Cov (u N : ℕ) : Prop :=
  ∀ t, u ≤ t → t + u ≤ ∑ d ∈ N.properDivisors, d → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t

private lemma propsum {N : ℕ} (hN : 0 < N) :
    ∑ d ∈ N.properDivisors, d + N = ∑ d ∈ N.divisors, d := by
  rw [← Nat.insert_self_properDivisors hN.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  ring

private lemma prop_mono {d N : ℕ} (h : d ∣ N) (hN : N ≠ 0) : d.properDivisors ⊆ N.properDivisors := by
  intro x hx
  rw [Nat.mem_properDivisors] at hx ⊢
  exact ⟨hx.1.trans h, lt_of_lt_of_le hx.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) h)⟩

private lemma propsum_mono {d N : ℕ} (h : d ∣ N) (hN : N ≠ 0) :
    ∑ x ∈ d.properDivisors, x ≤ ∑ x ∈ N.properDivisors, x :=
  Finset.sum_le_sum_of_subset (prop_mono h hN)

private lemma sig_mul_pow {m p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (k : ℕ) :
    ∑ d ∈ (m * p ^ k).divisors, d = (∑ d ∈ m.divisors, d) * sigmaPE p k := by
  have hcop : Nat.Coprime m (p ^ k) :=
    Nat.Coprime.pow_right k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd).symm
  rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp]

private lemma lift_core {u : ℕ} {A X : Finset ℕ} {p W : ℕ} (hp : 0 < p)
    (hdis : ∀ d ∈ A, ¬ p ∣ d)
    (hX : ∀ t, u ≤ t → t + u ≤ ∑ d ∈ X, d → ∃ T ⊆ X, ∑ d ∈ T, d = t)
    (hres : ∀ c, c < p → ∃ R ⊆ A, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, u ≤ t → t < u * p + W → ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ A, d + (2*u) * p ≤ p * ∑ d ∈ X, d) :
    ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d ∧
    ∀ t, u ≤ t → t + u ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
  have hinj : ∀ x ∈ X, ∀ y ∈ X, p * x = p * y → x = y := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_left hp h
  have himg : ∀ S ⊆ X, ∑ d ∈ S.image (p * ·), d = p * ∑ d ∈ S, d := by
    intro S hS
    rw [Finset.sum_image (fun x hx y hy h => hinj x (hS hx) y (hS hy) h), Finset.mul_sum]
  have hdisj : Disjoint A (X.image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd himg'
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg'
    exact hdis _ hd (dvd_mul_right p y)
  have hsum : ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d := by
    rw [Finset.sum_union hdisj, himg X (Finset.Subset.refl X)]
  refine ⟨hsum, ?_⟩
  have half : ∀ t, u ≤ t → 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    by_cases hl : t < u * p + W
    · exact hlow t ht1 hl
    · obtain ⟨R, hR, hRW, hRc⟩ := hres (t % p) (Nat.mod_lt _ hp)
      have hrt : ∑ d ∈ R, d ≤ t := by omega
      have hdiv : p ∣ t - ∑ d ∈ R, d := (Nat.modEq_iff_dvd' hrt).mp hRc
      obtain ⟨x, hx⟩ := hdiv
      have hx1 : u ≤ x := by
        have h0 : p * u = u * p := Nat.mul_comm p u
        have : p * u ≤ p * x := by rw [← hx]; omega
        exact Nat.le_of_mul_le_mul_left this hp
      have hx2 : x + u ≤ ∑ d ∈ X, d := by
        have h1 : 2 * (p * x) ≤ 2 * t := by omega
        have h2 : p * (2 * x + (2*u)) ≤ p * (2 * ∑ d ∈ X, d) := by nlinarith
        have := Nat.le_of_mul_le_mul_left h2 hp
        omega
      obtain ⟨T2, hT2, hs2⟩ := hX x hx1 hx2
      have hsub : T2.image (p * ·) ⊆ X.image (p * ·) := Finset.image_subset_image hT2
      have hdj : Disjoint R (T2.image (p * ·)) := Disjoint.mono hR hsub hdisj
      refine ⟨R ∪ T2.image (p * ·), Finset.union_subset_union hR hsub, ?_⟩
      rw [Finset.sum_union hdj, himg T2 hT2, hs2]
      omega
  intro t ht1 ht2
  by_cases hh : 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d
  · exact half t ht1 hh
  · obtain ⟨T, hT, hs⟩ := half (∑ d ∈ A, d + p * ∑ d ∈ X, d - t) (by omega) (by omega)
    refine ⟨(A ∪ X.image (p * ·)) \ T, Finset.sdiff_subset, ?_⟩
    have := Finset.sum_sdiff (f := fun d : ℕ => d) hT
    omega

private lemma prop_eq {m p k : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (hm : 0 < m) :
    (m * p ^ (k + 1)).properDivisors = m.divisors ∪ ((m * p ^ k).properDivisors).image (p * ·) ∧
    ∑ d ∈ (m * p ^ (k + 1)).properDivisors, d =
      ∑ d ∈ m.divisors, d + p * ∑ d ∈ (m * p ^ k).properDivisors, d := by
  have hp2 := hp.two_le
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  have hN : 0 < m * p ^ (k + 1) := Nat.mul_pos hm (pow_pos hp.pos _)
  have hN' : 0 < m * p ^ k := Nat.mul_pos hm hpk
  have hpow : m * p ^ (k + 1) = p * (m * p ^ k) := by rw [pow_succ]; ring
  set Y := m.divisors ∪ ((m * p ^ k).properDivisors).image (p * ·)
  have hsub : Y ⊆ (m * p ^ (k + 1)).properDivisors := by
    intro d hd
    rcases Finset.mem_union.mp hd with h | h
    · rw [Nat.mem_divisors] at h
      rw [Nat.mem_properDivisors]
      refine ⟨h.1.trans ⟨p ^ (k + 1), rfl⟩, ?_⟩
      have := Nat.le_of_dvd hm h.1
      have : m < m * p ^ (k + 1) := by
        have h2 : 2 ≤ p ^ (k + 1) := le_trans hp2 (Nat.le_self_pow (by omega) p)
        nlinarith
      omega
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      rw [Nat.mem_properDivisors] at hy ⊢
      rw [hpow]
      exact ⟨Nat.mul_dvd_mul_left p hy.1, Nat.mul_lt_mul_of_pos_left hy.2 hp.pos⟩
  have hsig1 := sig_mul_pow hp hnd (k + 1)
  have hsig0 := sig_mul_pow hp hnd k
  have hps1 := propsum hN
  have hps0 := propsum hN'
  rw [sigmaPE_succ_eq] at hsig1
  have hdisj : Disjoint m.divisors (((m * p ^ k).properDivisors).image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd himg'
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg'
    exact hnd ((dvd_mul_right p y).trans (Nat.dvd_of_mem_divisors hd))
  have hYsum : ∑ d ∈ Y, d = ∑ d ∈ m.divisors, d + p * ∑ d ∈ (m * p ^ k).properDivisors, d := by
    rw [Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
      Finset.mul_sum]
  have hPsum : ∑ d ∈ (m * p ^ (k + 1)).properDivisors, d =
      ∑ d ∈ m.divisors, d + p * ∑ d ∈ (m * p ^ k).properDivisors, d := by
    have e1 : ∑ d ∈ (m * p ^ (k + 1)).properDivisors, d + p * (m * p ^ k) =
        (∑ d ∈ m.divisors, d) + p * ((∑ d ∈ m.divisors, d) * sigmaPE p k) := by
      rw [← hpow, hps1, hsig1]; ring
    rw [← hsig0, ← hps0] at e1
    have e2 : p * (∑ d ∈ (m * p ^ k).properDivisors, d + m * p ^ k) =
        p * ∑ d ∈ (m * p ^ k).properDivisors, d + p * (m * p ^ k) := by ring
    omega
  refine ⟨?_, hPsum⟩
  apply Finset.Subset.antisymm _ hsub
  intro d hd
  by_contra hnot
  have hsd := Finset.sum_sdiff (f := fun d : ℕ => d) hsub
  have hpos : 0 < ∑ x ∈ (m * p ^ (k + 1)).properDivisors \ Y, x :=
    Finset.sum_pos' (fun x _ => Nat.zero_le x)
      ⟨d, Finset.mem_sdiff.mpr ⟨hd, hnot⟩, Nat.pos_of_mem_properDivisors hd⟩
  omega

private lemma cov_lift {u : ℕ} {m p k : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (hm : 0 < m) (W : ℕ)
    (hcov : Cov u (m * p ^ k))
    (hres : ∀ c, c < p → ∃ R ⊆ m.divisors, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, u ≤ t → t < u * p + W →
      ∃ T ⊆ (m * p ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ m.divisors, d + (2*u) * p ≤ p * ∑ d ∈ (m * p ^ k).properDivisors, d) :
    Cov u (m * p ^ (k + 1)) := by
  obtain ⟨hY, hS⟩ := prop_eq (k := k) hp hnd hm
  have hdis : ∀ d ∈ m.divisors, ¬ p ∣ d := fun d hd h => hnd (h.trans (Nat.dvd_of_mem_divisors hd))
  rw [hY] at hlow
  have := (lift_core hp.pos hdis hcov hres hlow hcond).2
  intro t ht1 ht2
  rw [hS] at ht2
  rw [hY]
  exact this t ht1 ht2

private lemma three_le_prop {M : ℕ} (h3 : 3 ∣ M) (hM : 0 < M) : M ≤ 3 * ∑ d ∈ M.properDivisors, d := by
  obtain ⟨j, rfl⟩ := h3
  have hj : j ∈ (3 * j).properDivisors := by
    rw [Nat.mem_properDivisors]; exact ⟨⟨3, by ring⟩, by omega⟩
  have := Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) hj
  omega

private lemma not_dvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

private lemma no_prod {p m n : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) (hn : ¬ p ∣ n) : ¬ p ∣ m * n :=
  fun h => (hp.dvd_mul.mp h).elim hm hn

private def rootChk (u m s : ℕ) (l : List ℕ) : Bool :=
  nodupBool l && l.all (fun d => Nat.beq (m % d) 0 && Nat.blt d m) &&
    (subsetSumIvs l).any (fun iv => Nat.ble iv.1 u && Nat.ble (s - m - u) iv.2)

private lemma root_ok {u m s : ℕ} (hm : 0 < m) (hs : ∑ d ∈ m.divisors, d = s)
    (l : List ℕ) (h : rootChk u m s l = true) : Cov u m := by
  simp only [rootChk, Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  have hv := validIvs_subsetSumIvs l (nodup_of_nodupBool h1)
  have hsub : l.toFinset ⊆ m.properDivisors := by
    intro d hd
    have h := List.all_eq_true.mp h2 d (List.mem_toFinset.mp hd)
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h.1,h.2⟩
  intro t ht hu
  have := propsum hm
  obtain ⟨iv,hiv,hc⟩ := List.any_eq_true.mp h3
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨T,hT,he⟩ := hv iv hiv t (by omega) (by omega)
  exact ⟨T, hT.trans hsub, he⟩


private lemma sigma315 : ∑ d ∈ (315 : ℕ).divisors, d = 624 := by
  rw [show 315 = 3 ^ 2 * 5 ^ 1 * 7 ^ 1 by decide, sig_mul_pow (by decide) (by decide),
    sig_mul_pow (by decide) (by decide), sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma large_prop {M : ℕ} (hd : 315 ∣ M) (hp : 0 < M) :
    103 * M ≤ 105 * ∑ d ∈ M.properDivisors, d := by
  obtain ⟨a,rfl⟩ := hd
  have ha : 0 < a := by omega
  have hsum := sigma315
  have h := propsum (by decide : 0 < 315)
  rw [hsum] at h
  have hs : ∑ d ∈ (315 : ℕ).properDivisors, d = 309 := Nat.add_right_cancel
    (show (∑ d ∈ (315 : ℕ).properDivisors, d) + 315 = 309 + 315 from h)
  have hsub : (315 : ℕ).properDivisors.image (· * a) ⊆ (315*a).properDivisors := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    have hh := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul hh.1 (dvd_refl a), Nat.mul_lt_mul_of_pos_right hh.2 ha⟩
  have hle := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) hsub
  rw [Finset.sum_image (fun d _ e _ h => Nat.eq_of_mul_eq_mul_right ha h), ← Finset.sum_mul, hs] at hle
  omega

private def Res (p n : ℕ) : Prop := ∀ c, c < p → ∃ R : Finset ℕ,
    (∀ d ∈ R, d ∣ n) ∧ ∑ d ∈ R, d ≤ 13000 ∧ (∑ d ∈ R, d) % p = c

private lemma repeat_prime {u m p n w : ℕ} (hp : p.Prime) (hlo : 5 ≤ p)
    (hm : 0 < m) (hnd : ¬ p ∣ m) (hd : n ∣ m) (hres : Res p n)
    (h3 : 3 ∣ m) (h6 : 315 ∣ m * p ^ w)
    (hl : u * p + 13000 + 10*u ≤ 9 * (m * p ^ w) / 10) (hc : Cov u (m * p ^ w)) :
    ∀ k, w ≤ k → Cov u (m * p ^ k)
  | 0, hk => by have hw : w = 0 := by omega
                subst w
                exact hc
  | k + 1, hk => by
    by_cases he : k + 1 = w
    · rw [he]; exact hc
    have ih := repeat_prime hp hlo hm hnd hd hres h3 h6 hl hc k (by omega)
    have hM : 0 < m * p ^ k := Nat.mul_pos hm (pow_pos hp.pos _)
    have hprop := large_prop (h6.trans (Nat.mul_dvd_mul_left m (pow_dvd_pow p (by omega : w ≤ k)))) hM
    have hh := Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp.pos (by omega : w ≤ k))
    refine cov_lift hp hnd hm 13000 ih ?_ ?_ ?_
    · intro c hc
      obtain ⟨R,hR,hs⟩ := hres c hc
      exact ⟨R, fun d hd' => Nat.mem_divisors.mpr ⟨(hR d hd').trans hd,hm.ne'⟩,hs⟩
    · intro t ht hu
      obtain ⟨T,hT,hs⟩ := ih t ht (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨p, by rw [pow_succ _ k, mul_assoc]⟩ (Nat.mul_pos hm (pow_pos hp.pos _)).ne'), hs⟩
    · have hm3 := three_le_prop h3 hm
      have hb := propsum_mono (dvd_mul_right m (p ^ k)) hM.ne'
      have := propsum hm
      have hm5 := Nat.mul_le_mul_right (∑ d ∈ (m*p^k).properDivisors, d) hlo
      have haux := Nat.mul_le_mul_left (p - 5) (show 2*u ≤ ∑ d ∈ (m*p^k).properDivisors, d by omega)
      rw [Nat.sub_mul, Nat.sub_mul] at haux
      rw [mul_comm (2*u) p]
      omega

private def baseL : List ℕ := [315,105,63,45,35,21,15,9,7,5,3,1]

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private lemma not315 {p : ℕ} (hp : p.Prime) (hl : 7 < p) : ¬ p ∣ 315 := by
  rw [show 315 = 3 ^ 2 * 5 ^ 1 * 7 ^ 1 by decide]
  exact no_prod hp (no_prod hp (not_dvd_pow hp (by decide) (by omega))
    (not_dvd_pow hp (by decide) (by omega))) (not_dvd_pow hp (by decide) (by omega))

private lemma prime_gap {p : ℕ} (hp : p.Prime) {a b : ℕ} (ha : a ≤ p)
    (h : ∀ n ∈ Finset.Ico a b, ¬ Nat.Prime n) : b ≤ p := by
  by_contra! hb
  exact h p (Finset.mem_Ico.mpr ⟨ha,hb⟩) hp

private lemma sig315p {p : ℕ} (hp : p.Prime) (hl : 7 < p) :
    ∑ d ∈ (315*p).divisors, d = 624 * (1+p) := by
  rw [show 315*p = 315*p^1 by ring, sig_mul_pow hp (not315 hp hl), sigma315,
    sigmaPE_succ_eq p 0]
  change 624 * (1 + p * 1) = _
  rw [mul_one]

private lemma pair_res {a b : ℕ}
    (hp : (311 ≤ a ∧ a ≤ 317 ∧ 347 ≤ b ∧ b ≤ 479) ∨
      (311 ≤ b ∧ b ≤ 317 ∧ 347 ≤ a ∧ a ≤ 479)) : Res a (315*b) := by
  intro c hc
  have hcases : (3+b ≤ c+a ∧ c+a ≤ 306+b) ∨ (3+b ≤ c+2*a ∧ c+2*a ≤ 306+b) ∨
      (3 ≤ c ∧ c ≤ 306) ∨ (3+b ≤ c ∧ c ≤ 306+b) ∨
      (3+3*b ≤ c+2*a ∧ c+2*a ≤ 306+3*b) ∨ (3+5*b ≤ c+3*a ∧ c+3*a ≤ 306+5*b) := by omega
  have hcov : Cov 3 315 := root_ok (by decide) sigma315 baseL.tail (by decide +kernel)
  have hpi : ∑ d ∈ (315 : ℕ).properDivisors, d = 309 := by
    have := propsum (by decide : 0 < 315)
    rw [sigma315] at this
    exact Nat.add_right_cancel (show (∑ d ∈ (315 : ℕ).properDivisors, d) + 315 = 309 + 315 from this)
  have hbnd : 311 ≤ b ∧ b ≤ 479 := by omega
  have solve (v j : ℕ) (hv : v ∣ 315) (hv0 : 1 ≤ v) (hv7 : v ≤ 7)
      (hs : 3+v*b ≤ c+j*a ∧ c+j*a ≤ 306+v*b) :
      ∃ R : Finset ℕ, (∀ d ∈ R, d ∣ 315*b) ∧ ∑ d ∈ R, d ≤ 13000 ∧ (∑ d ∈ R, d) % a = c := by
    obtain ⟨R,hR,hS⟩ := hcov (c+j*a-v*b) (by omega) (by rw [hpi]; omega)
    have hlow := Nat.mul_le_mul hv0 hbnd.1
    have hu := Nat.mul_le_mul hv7 hbnd.2
    have hnot : v*b ∉ R := by
      intro hd
      have ht := Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) hd
      omega
    have hsum : ∑ d ∈ insert (v*b) R, d = c+j*a := by rw [Finset.sum_insert hnot,hS]; omega
    refine ⟨insert (v*b) R, ?_, by omega, ?_⟩
    · intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact Nat.mul_dvd_mul hv (dvd_refl b)
      exact dvd_mul_of_dvd_left (Nat.mem_properDivisors.mp (hR hd)).1 _
    rw [hsum,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hc]
  rcases hcases with h|h|h|h|h|h
  · exact solve 1 1 (by decide) (by decide) (by decide) (by simpa using h)
  · exact solve 1 2 (by decide) (by decide) (by decide) (by simpa using h)
  · obtain ⟨R,hR,hS⟩ := hcov c h.1 (by rw [hpi]; omega)
    exact ⟨R, fun d hd => dvd_mul_of_dvd_left (Nat.mem_properDivisors.mp (hR hd)).1 _,
      by omega, by rw [hS, Nat.mod_eq_of_lt hc]⟩
  · exact solve 1 0 (by decide) (by decide) (by decide) (by simpa using h)
  · exact solve 3 2 (by decide) (by decide) (by decide) h
  exact solve 5 3 (by decide) (by decide) (by decide) h

private def Pair (p q : ℕ) := p = 317 ∧ 347 ≤ q ∧ q ≤ 468

private lemma root_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : Pair p q)
    (l : List ℕ) (ht : rootChk 630 (315*p*q) (624*(1+p)*(1+q)) l = true) :
    Cov 630 (315*p*q) := by
  unfold Pair at h
  have hlo : 7 < p := by omega
  have hhi : p < q := by omega
  have hp0 := hp.pos
  have hq0 := hq.pos
  refine root_ok (by positivity) ?_ l ht
  have hn : ¬ q ∣ 315 * p := no_prod hq (not315 hq (by omega)) (by
    intro hd; have := (Nat.dvd_prime hp).mp hd; have := hq.two_le; omega)
  rw [show 315*p*q = 315*p*q^1 by ring, sig_mul_pow hq hn, sig315p hp hlo,
    sigmaPE_succ_eq q 0]
  simp only [sigmaPE, mul_one]

set_option maxHeartbeats 5000000 in
private lemma root_pair_cases {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : Pair p q) :
    Cov 630 (315*p*q) := by
  have he := h.1
  have hlist : ∀ x ∈ Finset.Icc 347 468, Nat.Prime x → x ∈ ([347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467] : List ℕ) := by decide +kernel
  have hh := hlist q (Finset.mem_Icc.mpr h.2) hq
  subst p
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact root_pair hp hq h [11549895, 6929937, 4949955, 3849965, 2309979, 1649985, 989991, 769993, 549995, 329997, 109999, 109305, 99855, 36435, 33285, 21861, 19971, 15615, 14265, 12145, 11095, 7287, 6657, 5205, 4755, 3123, 2853, 2429, 2219, 1735, 1585, 1041, 951, 347, 317, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [11616465, 6969879, 4978485, 3872155, 2323293, 1659495, 995697, 774431, 553165, 331899, 110633, 109935, 99855, 36645, 33285, 21987, 19971, 15705, 14265, 12215, 11095, 7329, 6657, 5235, 4755, 3141, 2853, 2443, 2219, 1745, 1585, 1047, 951, 349, 317, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [11749605, 7049763, 5035545, 3916535, 2349921, 1678515, 1007109, 783307, 559505, 335703, 111901, 111195, 99855, 37065, 33285, 22239, 19971, 15885, 14265, 12355, 11095, 7413, 6657, 5295, 4755, 3177, 2853, 2471, 2219, 1765, 1585, 1059, 951, 353, 317, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [11949315, 7169589, 5121135, 3983105, 2389863, 1707045, 1024227, 796621, 569015, 341409, 113803, 113085, 99855, 37695, 33285, 22617, 19971, 16155, 14265, 12565, 11095, 7539, 6657, 5385, 4755, 3231, 2853, 2513, 2219, 1795, 1585, 1077, 951, 359, 317, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [12215595, 7329357, 5235255, 4071865, 2443119, 1745085, 1047051, 814373, 581695, 349017, 116339, 115605, 99855, 38535, 33285, 23121, 19971, 16515, 14265, 12845, 11095, 7707, 6657, 5505, 4755, 3303, 2853, 2569, 2219, 1835, 1585, 1101, 951, 367, 317, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [12415305, 7449183, 5320845, 4138435, 2483061, 1773615, 1064169, 827687, 591205, 354723, 118241, 117495, 99855, 39165, 33285, 23499, 19971, 16785, 14265, 13055, 11095, 7833, 6657, 5595, 4755, 3357, 2853, 2611, 2219, 1865, 1585, 1119, 951, 373, 317, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [12615015, 7569009, 5406435, 4205005, 2523003, 1802145, 1081287, 841001, 600715, 360429, 120143, 119385, 99855, 39795, 33285, 23877, 19971, 17055, 14265, 13265, 11095, 7959, 6657, 5685, 4755, 3411, 2853, 2653, 2219, 1895, 1585, 1137, 951, 379, 317, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [12748155, 7648893, 5463495, 4249385, 2549631, 1821165, 1092699, 849877, 607055, 364233, 121411, 120645, 99855, 40215, 33285, 24129, 19971, 17235, 14265, 13405, 11095, 8043, 6657, 5745, 4755, 3447, 2853, 2681, 2219, 1915, 1585, 1149, 951, 383, 317, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [12947865, 7768719, 5549085, 4315955, 2589573, 1849695, 1109817, 863191, 616565, 369939, 123313, 122535, 99855, 40845, 33285, 24507, 19971, 17505, 14265, 13615, 11095, 8169, 6657, 5835, 4755, 3501, 2853, 2723, 2219, 1945, 1585, 1167, 951, 389, 317, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [13214145, 7928487, 5663205, 4404715, 2642829, 1887735, 1132641, 880943, 629245, 377547, 125849, 125055, 99855, 41685, 33285, 25011, 19971, 17865, 14265, 13895, 11095, 8337, 6657, 5955, 4755, 3573, 2853, 2779, 2219, 1985, 1585, 1191, 951, 397, 317, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [13347285, 8008371, 5720265, 4449095, 2669457, 1906755, 1144053, 889819, 635585, 381351, 127117, 126315, 99855, 42105, 33285, 25263, 19971, 18045, 14265, 14035, 11095, 8421, 6657, 6015, 4755, 3609, 2853, 2807, 2219, 2005, 1585, 1203, 951, 401, 317, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [13613565, 8168139, 5834385, 4537855, 2722713, 1944795, 1166877, 907571, 648265, 388959, 129653, 128835, 99855, 42945, 33285, 25767, 19971, 18405, 14315, 14265, 11095, 8589, 6657, 6135, 4755, 3681, 2863, 2853, 2219, 2045, 1585, 1227, 951, 409, 317, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [13946415, 8367849, 5977035, 4648805, 2789283, 1992345, 1195407, 929761, 664115, 398469, 132823, 131985, 99855, 43995, 33285, 26397, 19971, 18855, 14665, 14265, 11095, 8799, 6657, 6285, 4755, 3771, 2933, 2853, 2219, 2095, 1585, 1257, 951, 419, 317, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14012985, 8407791, 6005565, 4670995, 2802597, 2001855, 1201113, 934199, 667285, 400371, 133457, 132615, 99855, 44205, 33285, 26523, 19971, 18945, 14735, 14265, 11095, 8841, 6657, 6315, 4755, 3789, 2947, 2853, 2219, 2105, 1585, 1263, 951, 421, 317, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14345835, 8607501, 6148215, 4781945, 2869167, 2049405, 1229643, 956389, 683135, 409881, 136627, 135765, 99855, 45255, 33285, 27153, 19971, 19395, 15085, 14265, 11095, 9051, 6657, 6465, 4755, 3879, 3017, 2853, 2219, 2155, 1585, 1293, 951, 431, 317, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14412405, 8647443, 6176745, 4804135, 2882481, 2058915, 1235349, 960827, 686305, 411783, 137261, 136395, 99855, 45465, 33285, 27279, 19971, 19485, 15155, 14265, 11095, 9093, 6657, 6495, 4755, 3897, 3031, 2853, 2219, 2165, 1585, 1299, 951, 433, 317, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14612115, 8767269, 6262335, 4870705, 2922423, 2087445, 1252467, 974141, 695815, 417489, 139163, 138285, 99855, 46095, 33285, 27657, 19971, 19755, 15365, 14265, 11095, 9219, 6657, 6585, 4755, 3951, 3073, 2853, 2219, 2195, 1585, 1317, 951, 439, 317, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14745255, 8847153, 6319395, 4915085, 2949051, 2106465, 1263879, 983017, 702155, 421293, 140431, 139545, 99855, 46515, 33285, 27909, 19971, 19935, 15505, 14265, 11095, 9303, 6657, 6645, 4755, 3987, 3101, 2853, 2219, 2215, 1585, 1329, 951, 443, 317, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14944965, 8966979, 6404985, 4981655, 2988993, 2134995, 1280997, 996331, 711665, 426999, 142333, 141435, 99855, 47145, 33285, 28287, 20205, 19971, 15715, 14265, 11095, 9429, 6735, 6657, 4755, 4041, 3143, 2853, 2245, 2219, 1585, 1347, 951, 449, 317, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15211245, 9126747, 6519105, 5070415, 3042249, 2173035, 1303821, 1014083, 724345, 434607, 144869, 143955, 99855, 47985, 33285, 28791, 20565, 19971, 15995, 14265, 11095, 9597, 6855, 6657, 4755, 4113, 3199, 2853, 2285, 2219, 1585, 1371, 951, 457, 317, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15344385, 9206631, 6576165, 5114795, 3068877, 2192055, 1315233, 1022959, 730685, 438411, 146137, 145215, 99855, 48405, 33285, 29043, 20745, 19971, 16135, 14265, 11095, 9681, 6915, 6657, 4755, 4149, 3227, 2853, 2305, 2219, 1585, 1383, 951, 461, 317, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15410955, 9246573, 6604695, 5136985, 3082191, 2201565, 1320939, 1027397, 733855, 440313, 146771, 145845, 99855, 48615, 33285, 29169, 20835, 19971, 16205, 14265, 11095, 9723, 6945, 6657, 4755, 4167, 3241, 2853, 2315, 2219, 1585, 1389, 951, 463, 317, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15544095, 9326457, 6661755, 5181365, 3108819, 2220585, 1332351, 1036273, 740195, 444117, 148039, 147105, 99855, 49035, 33285, 29421, 21015, 19971, 16345, 14265, 11095, 9807, 7005, 6657, 4755, 4203, 3269, 2853, 2335, 2219, 1585, 1401, 951, 467, 317, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)

private lemma start_pair {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (h : Pair p q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) : Cov 630 (315*p^a*q^b) := by
  have hc := root_pair_cases hp hq h
  unfold Pair at h
  have hl : 311 ≤ p := by omega
  have hpr : p < q := by omega
  have hu : q ≤ 479 := by omega
  have hnp : ¬ p ∣ 315 * q := no_prod hp (not315 hp (by omega)) (by
    intro hd; have := (Nat.dvd_prime hq).mp hd; omega)
  have hnq : ¬ q ∣ 315 * p^a := no_prod hq (not315 hq (by omega)) (not_dvd_pow hq hp (by omega))
  rw [mul_right_comm] at hc
  have hmin : 30000000 ≤ 315*q*p := le_trans (by decide : 30000000 ≤ 315*311*311)
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 311 ≤ q)) hl)
  have hq0 := hq.pos
  have hp0 := repeat_prime (u := 630) (m := 315*q) (w := 1) hp (by omega) (by positivity) hnp
    (dvd_refl _) (pair_res (a := p) (b := q) (by omega)) (dvd_mul_of_dvd_left (by decide) _)
    (dvd_mul_of_dvd_left (dvd_mul_right 315 q) _) (by rw [pow_one]; omega)
    (by rw [pow_one]; exact hc) a ha
  rw [mul_right_comm] at hp0
  have hmin' : 30000000 ≤ 315*p^a*q := by
    rw [mul_right_comm]; exact hmin.trans (Nat.mul_le_mul_left _ (pow_ge_self hp.pos ha))
  exact repeat_prime (u := 630) (m := 315*p^a) (w := 1) hq (by omega) (by positivity) hnq
    (Nat.mul_dvd_mul_left 315 (dvd_pow_self p (by omega : a ≠ 0))) (pair_res (a := q) (b := p) (by omega))
    (dvd_mul_of_dvd_left (by decide) _) (dvd_mul_of_dvd_left (dvd_mul_right 315 _) _)
    (by rw [pow_one]; omega) (by rw [pow_one]; exact hp0) b hb

private lemma high_lift {m q a : ℕ} (hq : q.Prime) (hl : 300 ≤ q) (hu : q < 6000)
    (hn : ¬ q ∣ m) (hd : 315 ∣ m) (hm : 30000000 ≤ m) (hc : Cov 630 m) :
    Cov 630 (m*q^a) := by
  have hs : 0 < m := by omega
  have hsum := large_prop hd hs
  have hres : Res q m := by
    intro c h
    by_cases h' : q < 630
    · obtain ⟨R,hR,he⟩ := hc (c+3*q) (by omega) (by omega)
      exact ⟨R,fun d hd => (Nat.mem_properDivisors.mp (hR hd)).1,by omega,
        by rw [he,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]⟩
    obtain ⟨R,hR,he⟩ := hc (c+q) (by omega) (by omega)
    exact ⟨R,fun d hd => (Nat.mem_properDivisors.mp (hR hd)).1,by omega,
      by rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt h]⟩
  exact repeat_prime (u := 630) (w := 0) hq (by omega) hs hn (dvd_refl _) hres
    ((by decide : 3 ∣ 315).trans hd) (dvd_mul_of_dvd_left hd _)
    (by rw [pow_zero,mul_one]; omega) (by rw [pow_zero,mul_one]; exact hc) a (Nat.zero_le _)

private lemma gap315 {m : ℕ} (hd : 315 ∣ m) (hm : 315 < m) (ht : 624 ∣ ∑ d ∈ m.divisors, d) (h13 : ¬ 13 ∣ m)
    (hs : m.Abundant) (hc : Cov 630 m) : m.Pseudoperfect := by
  have h6n : 6 ∣ 2*m := Nat.mul_dvd_mul_left 2 ((by decide : 3 ∣ 315).trans hd)
  have hp := propsum (by omega : 0 < m)
  unfold Nat.Abundant at hs
  have hab : 2*m < ∑ d ∈ m.divisors, d := by omega
  let t := (∑ d ∈ m.divisors, d) - 2*m
  have ht' : 6 ∣ t := Nat.dvd_sub ((by decide : 6 ∣ 624).trans ht) h6n
  have hsol : ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t := by
    by_cases hh : 630 ≤ t
    · exact hc t hh (by
        have := Nat.le_of_dvd (by omega : 0 < m) hd
        obtain ⟨k,hk⟩ := hd
        unfold t; omega)
    have hl : t ≠ 312 := by
      have hsig : 13 ∣ ∑ d ∈ m.divisors, d := (by decide : 13 ∣ 624).trans ht
      intro h312
      unfold t at h312
      have h2m : 13 ∣ 2*m := by omega
      exact h13 (((by decide : Nat.Prime 13).dvd_mul.mp h2m).resolve_left (by decide))
    have hcheck : ∀ i : Fin 105, i.val ≠ 52 → (subsetSumIvs baseL).any
        (fun iv => Nat.ble iv.1 (6*i.val) && Nat.ble (6*i.val) iv.2) = true := by decide +kernel
    obtain ⟨i,hi⟩ := ht'
    obtain ⟨iv,hiv,hc'⟩ := List.any_eq_true.mp (hcheck ⟨i,by omega⟩ (by change i ≠ 52; omega))
    change (Nat.ble iv.1 (6*i) && Nat.ble (6*i) iv.2) = true at hc'
    simp only [Bool.and_eq_true, Nat.ble_eq] at hc'
    have hv := validIvs_subsetSumIvs baseL (by decide) iv hiv
    obtain ⟨T,hT,hE⟩ := hv t (by omega) (by omega)
    refine ⟨T, ?_, hE⟩
    have hlo : ∀ d ∈ baseL, d ∣ 315 ∧ d ≤ 315 := by decide
    intro d h
    have hd' := hlo d (List.mem_toFinset.mp (hT h))
    exact Nat.mem_properDivisors.mpr ⟨hd'.1.trans hd,by omega⟩
  obtain ⟨T,hT,heq⟩ := hsol
  exact pseudoperfect_of_complement (by omega) hab hT heq

private lemma upper_ratio {r x y z c i j k a b f g : ℕ}
    (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hl : 7 < r) (hrx : r < x) (hxy : x < y) (hyz : y < z)
    (hw : (315 * r^c * x^i * y^j * z^k).Weird)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hf : 2 ≤ f) (hg : 2 ≤ g)
    (har : a ≤ r) (hbx : b ≤ x) (hfy : f ≤ y) (hgz : g ≤ z)
    (hbound : 624*a*b*f*g ≤ 630*((a-1)*(b-1)*(f-1)*(g-1))) : False := by
  let N := 315 * r^c * x^i * y^j * z^k
  change N.Weird at hw
  have nr := not315 hr hl
  have nx : ¬ x ∣ 315 * r^c := no_prod hx (not315 hx (by omega)) (not_dvd_pow hx hr (by omega))
  have ny : ¬ y ∣ 315 * r^c * x^i := no_prod hy (no_prod hy (not315 hy (by omega)) (not_dvd_pow hy hr (by omega))) (not_dvd_pow hy hx (by omega))
  have nz : ¬ z ∣ 315 * r^c * x^i * y^j := no_prod hz (no_prod hz (no_prod hz (not315 hz (by omega)) (not_dvd_pow hz hr (by omega))) (not_dvd_pow hz hx (by omega))) (not_dvd_pow hz hy (by omega))
  have hsig : (∑ d ∈ N.divisors, d) = 624 * sigmaPE r c * sigmaPE x i * sigmaPE y j * sigmaPE z k := by
    change (∑ d ∈ (315 * r ^ c * x ^ i * y ^ j * z ^ k).divisors, d) = _
    rw [sig_mul_pow hz nz, sig_mul_pow hy ny, sig_mul_pow hx nx, sig_mul_pow hr nr, sigma315]
  have h1 := (sigmaPE_mul_sub_lt_of_le ha har c).le
  have h2 := (sigmaPE_mul_sub_lt_of_le hb hbx i).le
  have h3 := (sigmaPE_mul_sub_lt_of_le hf hfy j).le
  have h4 := (sigmaPE_mul_sub_lt_of_le hg hgz k).le
  have hall := Nat.mul_le_mul_left 624 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4)
  let d := (a-1)*(b-1)*(f-1)*(g-1)
  have hd : 0 < d := by unfold d; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have he : (∑ d ∈ N.divisors, d)*d ≤ 2*N*d := by
    rw [hsig]
    calc
      _ = 624 * (sigmaPE r c * (a-1) * (sigmaPE x i * (b-1)) * (sigmaPE y j * (f-1)) * (sigmaPE z k * (g-1))) := by unfold d; ring
      _ ≤ 624 * (r^c * a * (x^i * b) * (y^j * f) * (z^k * g)) := hall
      _ = (624*a*b*f*g) * (r^c * x^i * y^j * z^k) := by ring
      _ ≤ (630*d) * (r^c * x^i * y^j * z^k) := Nat.mul_le_mul_right _ hbound
      _ = _ := by unfold N; ring
  have hle := Nat.le_of_mul_le_mul_right he hd
  have hs := propsum (by unfold N; have := hr.pos; have := hx.pos; have := hy.pos; have := hz.pos; positivity : 0 < N)
  have ha' := hw.1
  unfold Nat.Abundant at ha'
  omega

set_option maxHeartbeats 2000000 in
private lemma close_pair {r x y z c i j k : ℕ} (hr : r.Prime) (hx : x.Prime) (hy : y.Prime)
    (hz : z.Prime) (hr0 : r = 317) (hx0 : 339 ≤ x) (hxy : x+2 ≤ y) (hyz : y+2 ≤ z)
    (hc : 1 ≤ c) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hw : (315 * r ^ c * x ^ i * y ^ j * z ^ k).Weird) : False := by
  have hl : 311 ≤ r := by omega
  have hrx : r < x := by omega
  have h347 : 347 ≤ x := prime_gap hx (a := 339) hx0 (by decide +kernel)
  have hhi : x ≤ 468 := by
    by_contra! h
    exact upper_ratio hr hx hy hz (by omega) hrx (by omega) (by omega) hw
      (by decide : 2 ≤ 317) (by decide : 2 ≤ 469) (by decide : 2 ≤ 469) (by decide : 2 ≤ 469)
      (by omega) (by omega) (by omega) (by omega) (by decide)
  have hz6 : z < 6000 := by
    by_contra! hbad
    exact upper_ratio hr hx hy hz (by omega) hrx (by omega) (by omega) hw
      (by decide : 2 ≤ 317) (by decide : 2 ≤ 347) (by decide : 2 ≤ 349) (by decide : 2 ≤ 6000)
      (by omega) (by omega) (by omega) hbad (by decide)
  have hpair : Pair r x := ⟨hr0,h347,hhi⟩
  let A : ℕ := 315
  let B := A * r ^ c
  let C := B * x ^ i
  let D := C * y ^ j
  let N := D * z ^ k
  change N.Weird at hw
  have dA : 315 ∣ A := dvd_refl _
  have mA : 315 ≤ A := le_rfl
  have lr := pow_ge_self hr.pos hc
  have lx := pow_ge_self hx.pos hi
  have ly := pow_ge_self hy.pos hj
  have lz := pow_ge_self hz.pos hk
  have lb : A * r ≤ B := Nat.mul_le_mul_left _ lr
  have lc : B * x ≤ C := Nat.mul_le_mul_left _ lx
  have ld : C * y ≤ D := Nat.mul_le_mul_left _ ly
  have ln : D * z ≤ N := Nat.mul_le_mul_left _ lz
  have gB : A < B := lt_of_lt_of_le (show A < A * r by simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < r) (by omega : 0 < A)) lb
  have gC : B < C := lt_of_lt_of_le (show B < B * x by simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < x) (by omega : 0 < B)) lc
  have gD : C < D := lt_of_lt_of_le (show C < C * y by simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < y) (by omega : 0 < C)) ld
  have gN : D < N := lt_of_lt_of_le (show D < D * z by simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < z) (by omega : 0 < D)) ln
  have dB : 315 ∣ B := dvd_mul_of_dvd_left dA _
  have dC : 315 ∣ C := dvd_mul_of_dvd_left dB _
  have dD : 315 ∣ D := dvd_mul_of_dvd_left dC _
  have dN : 315 ∣ N := dvd_mul_of_dvd_left dD _
  have nr := not315 hr (by omega)
  have nx : ¬ x ∣ B := no_prod hx (not315 hx (by omega)) (not_dvd_pow hx hr (by omega))
  have ny : ¬ y ∣ C := no_prod hy (no_prod hy (not315 hy (by omega)) (not_dvd_pow hy hr (by omega))) (not_dvd_pow hy hx (by omega))
  have nz : ¬ z ∣ D := no_prod hz (no_prod hz (no_prod hz (not315 hz (by omega)) (not_dvd_pow hz hr (by omega))) (not_dvd_pow hz hx (by omega))) (not_dvd_pow hz hy (by omega))
  have hmin : 30000000 ≤ C :=
    le_trans (by decide : 30000000 ≤ 315*311*347)
      (Nat.mul_le_mul ((Nat.mul_le_mul_left _ hl).trans lb) (h347.trans lx))
  have hsig : (∑ d ∈ N.divisors, d) = 624 * sigmaPE r c * sigmaPE x i * sigmaPE y j * sigmaPE z k := by
    change (∑ d ∈ (315 * r ^ c * x ^ i * y ^ j * z ^ k).divisors, d) = _
    rw [sig_mul_pow hz nz, sig_mul_pow hy ny, sig_mul_pow hx nx, sig_mul_pow hr nr, sigma315]
  have cC : Cov 630 C := start_pair hr hx hpair hc hi
  have cD : Cov 630 D := high_lift hy (by omega) (by omega) ny dC hmin cC
  have cN : Cov 630 N := high_lift hz (by omega) hz6 nz dD (by omega) cD
  refine hw.2 (gap315 dN (by omega) ?_ ?_ hw.1 cN)
  · rw [hsig]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 624 _) _) _) _
  · have h13 : Nat.Prime 13 := by decide
    exact no_prod h13 (no_prod h13 (no_prod h13 (no_prod h13 (by decide : ¬ 13 ∣ 315)
      (not_dvd_pow h13 hr (by omega))) (not_dvd_pow h13 hx (by omega))) (not_dvd_pow h13 hy (by omega))) (not_dvd_pow h13 hz (by omega))

end Seed317

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1.H3 := by
  intro xs ys ⟨hxs,hys,hlen⟩ _
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3, a⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5, b⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7, c⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p, e⟩, xs4, he, hxs4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs4 with rfl
  rcases h3 with ⟨_,rfl,_,ha⟩
  rcases h5 with ⟨_,rfl,_,hb⟩
  rcases h7 with ⟨_,rfl,_,hc⟩
  rcases he with ⟨hp,rfl,he1,_⟩
  have hea : a = 2 := (ha rfl).symm
  have heb : b = 1 := (hb rfl).symm
  have hec : c = 1 := (hc rfl).symm
  subst a b c
  rcases ys with _ | ⟨⟨x,i⟩, _ | ⟨⟨y,j⟩, _ | ⟨⟨z,k⟩, _ | _⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hl,_,hx,_,hi,hxy,_,hy,_,hj,hyz,_,hz,_,hk,_⟩
  intro n _ hw _
  have hne : n = 315 * 317^e * x^i * y^j * z^k := by
    dsimp only [n]; simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil]; ring
  rw [hne] at hw
  exact Seed317.close_pair hp hx hy hz rfl hl hxy hyz he1 hi hj hk hw
