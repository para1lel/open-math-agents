import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R3

/-
Lift from 405p. A single factor of five forces multiples of six. For
higher exponents of five the two premises leave p = 17,19,29,31. The
first two intervals miss only 2,7,11 below the lower margin, and the
last two also miss 22. A deficient-prefix search excludes those values.
At 17 and 19 we prune branches using the residue modulo 3 for excess 2
and even exponents for odd excess. The size bound controls the final lift
since deficiency forces the fourth prime to be at least 29.

Uses the interval and near-perfect search of S105 by @adammcarter, PR #242664.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)
namespace FiveValuations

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

private def Cov (N : ℕ) : Prop :=
  ∀ t, 108 ≤ t → t + 108 ≤ ∑ d ∈ N.properDivisors, d → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t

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

private lemma lift_core {A X : Finset ℕ} {p W : ℕ} (hp : 0 < p)
    (hdis : ∀ d ∈ A, ¬ p ∣ d)
    (hX : ∀ t, 108 ≤ t → t + 108 ≤ ∑ d ∈ X, d → ∃ T ⊆ X, ∑ d ∈ T, d = t)
    (hres : ∀ c, c < p → ∃ R ⊆ A, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 108 ≤ t → t < 108 * p + W → ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ A, d + 216 * p ≤ p * ∑ d ∈ X, d) :
    ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d ∧
    ∀ t, 108 ≤ t → t + 108 ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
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
  have half : ∀ t, 108 ≤ t → 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    by_cases hl : t < 108 * p + W
    · exact hlow t ht1 hl
    · obtain ⟨R, hR, hRW, hRc⟩ := hres (t % p) (Nat.mod_lt _ hp)
      have hrt : ∑ d ∈ R, d ≤ t := by omega
      have hdiv : p ∣ t - ∑ d ∈ R, d := (Nat.modEq_iff_dvd' hrt).mp hRc
      obtain ⟨x, hx⟩ := hdiv
      have hx1 : 108 ≤ x := by
        have h0 : p * 108 = 108 * p := Nat.mul_comm p 108
        have : p * 108 ≤ p * x := by rw [← hx]; omega
        exact Nat.le_of_mul_le_mul_left this hp
      have hx2 : x + 108 ≤ ∑ d ∈ X, d := by
        have h1 : 2 * (p * x) ≤ 2 * t := by omega
        have h2 : p * (2 * x + 216) ≤ p * (2 * ∑ d ∈ X, d) := by nlinarith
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

private lemma cov_lift {m p k : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (hm : 0 < m) (W : ℕ)
    (hcov : Cov (m * p ^ k))
    (hres : ∀ c, c < p → ∃ R ⊆ m.divisors, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 108 ≤ t → t < 108 * p + W →
      ∃ T ⊆ (m * p ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ m.divisors, d + 216 * p ≤ p * ∑ d ∈ (m * p ^ k).properDivisors, d) :
    Cov (m * p ^ (k + 1)) := by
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

private def rootChk (m s : ℕ) (l : List ℕ) : Bool :=
  nodupBool l && l.all (fun d => Nat.beq (m % d) 0 && Nat.blt d m) &&
    (subsetSumIvs l).any (fun iv => Nat.ble iv.1 108 && Nat.ble (s - m - 108) iv.2)

private lemma root_ok {m s : ℕ} (hm : 0 < m) (hs : ∑ d ∈ m.divisors, d = s)
    (l : List ℕ) (h : rootChk m s l = true) : Cov m := by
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

private lemma repeat_three {m : ℕ} (h5 : 5 ∣ m) (h35 : 35 ≤ m) (hnd : ¬ 3 ∣ m)
    (h0 : Cov (m * 3 ^ 4)) :
    ∀ e, 4 ≤ e → Cov (m * 3 ^ e)
  | 0, he => by omega
  | k+1, he => by
    by_cases hk : k+1 = 4
    · rw [hk]; exact h0
    have ih := repeat_three h5 h35 hnd h0 k (by omega)
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hnd (dvd_zero _))
    have hmp : 0 < m * 3 ^ k := by positivity
    have hmp' : 0 < m * 3 ^ (k+1) := by positivity
    have hdiv : m * 3 ^ k ∣ m * 3 ^ (k+1) := ⟨3, by rw [pow_succ, mul_assoc]⟩
    have hbig : m * 81 ≤ m * 3 ^ k :=
      Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 4 ≤ k))
    have h3 : 3 ∣ m * 3 ^ k := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    have hprop := three_le_prop h3 hmp
    refine cov_lift (by decide) hnd hm 5 ih ?_ ?_ ?_
    · intro c hc
      interval_cases c
      · exact ⟨∅, Finset.empty_subset _, by decide⟩
      · exact ⟨{1}, Finset.singleton_subset_iff.mpr (Nat.mem_divisors.mpr ⟨one_dvd _,hm.ne'⟩), by decide⟩
      · exact ⟨{5}, Finset.singleton_subset_iff.mpr (Nat.mem_divisors.mpr ⟨h5,hm.ne'⟩), by decide⟩
    · intro t ht hu
      obtain ⟨T,hT,hs⟩ := ih t ht (by omega)
      exact ⟨T, hT.trans (prop_mono hdiv hmp'.ne'), hs⟩
    · have hh := propsum_mono (dvd_mul_right m (3 ^ k)) hmp.ne'
      have := propsum hm
      omega

private def Res (p n : ℕ) : Prop := ∀ c, c < p → ∃ R : Finset ℕ,
    (∀ d ∈ R, d ∣ n) ∧ ∑ d ∈ R, d ≤ 240 ∧ (∑ d ∈ R, d) % p = c

private lemma repeat_prime {m p n : ℕ} (hp : p.Prime) (hlo : 5 ≤ p) (hhi : p ≤ 79)
    (hm : 0 < m) (hnd : ¬ p ∣ m) (hd : n ∣ m) (hres : Res p n)
    (h3 : 3 ∣ m) (h6 : 100000 ≤ m * p) (hc : Cov (m * p)) :
    ∀ k, 1 ≤ k → Cov (m * p ^ k)
  | 0, hk => by omega
  | 1, _ => by simpa using hc
  | k + 2, _ => by
    have ih := repeat_prime hp hlo hhi hm hnd hd hres h3 h6 hc (k+1) (by omega)
    have hM : 0 < m * p ^ (k + 1) := by positivity
    have hprop := three_le_prop (dvd_mul_of_dvd_left h3 (p ^ (k + 1))) hM
    have hbig := h6.trans (Nat.mul_le_mul_left m (Nat.le_self_pow (by omega : k + 1 ≠ 0) p))
    refine cov_lift hp hnd hm 240 ih ?_ ?_ ?_
    · intro c hc
      obtain ⟨R,hR,hs⟩ := hres c hc
      exact ⟨R, fun d hd' => Nat.mem_divisors.mpr ⟨(hR d hd').trans hd,hm.ne'⟩,hs⟩
    · intro t ht hu
      obtain ⟨T,hT,hs⟩ := ih t ht (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨p, by rw [pow_succ _ (k+1), mul_assoc]⟩ (by positivity)), hs⟩
    · have hm3 := three_le_prop h3 hm
      have hb := propsum_mono (dvd_mul_right m (p ^ (k+1))) hM.ne'
      have := propsum hm
      exact le_trans (by omega) (Nat.mul_le_mul_right _ hlo)

private def hit (ivs : List (ℕ × ℕ)) (t : ℕ) : Bool :=
  ivs.any (fun iv => Nat.ble iv.1 t && Nat.ble t iv.2)

private lemma hit_ok {l : List ℕ} (hl : nodupBool l = true) {t : ℕ}
    (h : hit (subsetSumIvs l) t = true) : ∃ R ⊆ l.toFinset, ∑ d ∈ R, d = t := by
  obtain ⟨iv,hiv,hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc
  exact validIvs_subsetSumIvs l (nodup_of_nodupBool hl) iv hiv t hc.1 hc.2

private def resChk (p : ℕ) (l : List ℕ) : Bool :=
  let ivs := subsetSumIvs l
  (List.range p).all (fun c => (List.range 3).any (fun j => hit ivs (c + p * j)))

private lemma res_ok {p m : ℕ} (hp : p ≤ 79) (l : List ℕ) (hn : nodupBool l = true)
    (hd : ∀ d ∈ l, d ∣ m) (h : resChk p l = true) : Res p m := by
  intro c hc
  have h0 := List.all_eq_true.mp h c (List.mem_range.mpr hc)
  obtain ⟨j,hj,ht⟩ := List.any_eq_true.mp h0
  obtain ⟨R,hR,hs⟩ := hit_ok hn ht
  refine ⟨R, fun d h => hd d (List.mem_toFinset.mp (hR h)),?_,?_⟩
  · have hj2 : j ≤ 2 := Nat.le_of_lt_succ (List.mem_range.mp hj)
    have hb := Nat.mul_le_mul hp hj2
    omega
  · rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

private def baseL : List ℕ := [405,135,81,45,27,15,9,5,3,1]

private lemma small_six {n t : ℕ} (hd : 405 ∣ n) (hb : 405 < n) (ht : t < 108) (h6 : 6 ∣ t) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = t := by
  have chk : (List.range 18).all (fun j => hit (subsetSumIvs baseL) (6*j)) = true := by decide +kernel
  obtain ⟨j,rfl⟩ := h6
  obtain ⟨T,hT,h⟩ := hit_ok (l := baseL) (by decide) (List.all_eq_true.mp chk j (List.mem_range.mpr (by omega)))
  refine ⟨T, ?_, h⟩
  intro d h'
  have hdiv : ∀ d ∈ baseL, d ∣ 405 := by decide
  have hd' := hdiv d (List.mem_toFinset.mp (hT h'))
  exact Nat.mem_properDivisors.mpr ⟨hd'.trans hd, lt_of_le_of_lt (Nat.le_of_dvd (by decide) hd') hb⟩

private lemma approximate (j : ℕ) (h : j ≤ 110) :
    ∃ U ⊆ (405 : ℕ).properDivisors, (∑ d ∈ U, d) ≤ j ∧ j ≤ (∑ d ∈ U, d) + 1 := by
  have cert : ∀ i : Fin 111, (subsetSumIvs baseL.tail).any
      (fun iv => Nat.ble iv.1 iv.2 && Nat.ble iv.1 i.val && Nat.ble i.val (iv.2 + 1)) = true := by decide +kernel
  obtain ⟨iv,hiv,hl⟩ := List.any_eq_true.mp (cert ⟨j,by omega⟩)
  change (Nat.ble iv.1 iv.2 && Nat.ble iv.1 j && Nat.ble j (iv.2 + 1)) = true at hl
  simp only [Bool.and_eq_true, Nat.ble_eq] at hl
  have hv := validIvs_subsetSumIvs baseL.tail (by decide) iv hiv
  obtain ⟨U,hU,hs⟩ := hv (min j iv.2) (by omega) (by omega)
  have hsubl : ∀ d ∈ baseL.tail, 405 % d = 0 ∧ d < 405 := by decide
  refine ⟨U, ?_, by omega, by omega⟩
  intro d hd
  have hd' := hsubl d (List.mem_toFinset.mp (hU hd))
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hd'.1,hd'.2⟩

private lemma low_q {M q k t : ℕ} (hp : q.Prime) (hnd : ¬ q ∣ M) (hd : 405 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hbig : 2*q + 216 ≤ ∑ d ∈ M.properDivisors, d)
    (ht : 108 ≤ t) (ht' : t < 108*q + (108 + 2*q)) :
    ∃ U ⊆ (M * q ^ (k + 1)).properDivisors, ∑ d ∈ U, d = t := by
  let j := (t - 108) / q
  have hj : j ≤ 110 := by
    apply Nat.le_of_lt_succ
    exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
  obtain ⟨U,hU,hlo,hhi⟩ := approximate j hj
  have hsub := hU.trans (prop_mono hd hM.ne')
  have hl : q * (∑ d ∈ U, d) ≤ t - 108 :=
    (Nat.mul_le_mul_left _ hlo).trans (Nat.mul_div_le _ _)
  have hh : t - 108 < q * (j + 1) := by
    rw [Nat.mul_succ]
    have hh := Nat.mod_add_div (t - 108) q
    have hm := Nat.mod_lt (t - 108) hp.pos
    unfold j
    omega
  have hupper := Nat.mul_le_mul_left q hhi
  rw [Nat.mul_add] at hupper
  obtain ⟨T,hT,hs⟩ := hcov (t - q * ∑ d ∈ U, d) (by omega) (by rw [Nat.mul_succ] at hh; omega)
  have hdis : Disjoint T (U.image (q * ·)) := by
    rw [Finset.disjoint_left]
    intro d ht hu
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hu
    exact hnd ((dvd_mul_right q x).trans (Nat.mem_properDivisors.mp (hT ht)).1)
  refine ⟨T ∪ U.image (q * ·), ?_, ?_⟩
  · rw [(prop_eq (k := k) hp hnd hM).1]
    exact Finset.union_subset_union (hT.trans Nat.properDivisors_subset_divisors)
      (Finset.image_mono _ (hsub.trans (prop_mono (N := M * q ^ k) ⟨q ^ k, rfl⟩ (Nat.mul_ne_zero hM.ne' (pow_pos hp.pos _).ne'))))
  · rw [Finset.sum_union hdis, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
      ← Finset.mul_sum, hs]
    omega

private lemma cov_qlift {M q : ℕ} (hq : q.Prime) (hq9 : 9 ≤ q) (hnd : ¬ q ∣ M) (hd : 405 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hlarge : 10000 ≤ M) (hbig : 2 * q + 216 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov (M * q ^ e)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov_qlift hq hq9 hnd hd hM hcov hlarge hbig k
    refine cov_lift hq hnd hM (108 + 2 * q) ih ?_ ?_ ?_
    · intro c hc
      have hlo : 108 < q * (108 / q + 1) := by
        rw [Nat.mul_succ]
        have := Nat.mod_add_div 108 q
        have := Nat.mod_lt 108 hq.pos
        omega
      have hhi := Nat.mul_div_le 108 q
      obtain ⟨T,hT,hs⟩ := hcov (c + q * (108 / q + 1)) (by omega) (by rw [Nat.mul_succ]; omega)
      refine ⟨T,hT.trans Nat.properDivisors_subset_divisors,by rw [Nat.mul_succ] at hs; omega,?_⟩
      rw [hs,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
    · intro t ht hlt
      exact low_q hq hnd hd hM hcov hbig ht hlt
    · have h1 := propsum_mono (d := M) (N := M * q ^ k) ⟨q ^ k, rfl⟩
        (Nat.mul_ne_zero hM.ne' (pow_pos hq.pos _).ne')
      have h2 := propsum hM
      have h3 := three_le_prop ((by decide : 3 ∣ 405).trans hd) hM
      have aux := Nat.mul_le_mul_right ((∑ d ∈ M.properDivisors, d) - 216) hq9
      rw [Nat.mul_sub, Nat.mul_sub] at aux
      have hx := Nat.mul_le_mul_left q (show 216 ≤ ∑ d ∈ M.properDivisors, d by omega)
      have hy := Nat.mul_le_mul_left q h1
      omega

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private lemma root_test {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (h79 : p ≤ 79)
    (l : List ℕ) (hr : rootChk (405*p) (726*(1+p)) l = true) (hs : resChk p baseL = true) :
    Cov (5 * p * 3 ^ 4) ∧ Res p 405 := by
  have hh : ∑ d ∈ (405*p).divisors, d = 726*(1+p) := by
    rw [show 405*p = 3 ^ 4 * 5 ^ 1 * p ^ 1 by ring,
      sig_mul_pow hp (no_prod hp (not_dvd_pow hp (by decide) (by omega)) (not_dvd_pow hp (by decide) (by omega))),
      sig_mul_pow (by decide) (by decide), sum_divisors_prime_pow_eq_sigmaPE (by decide)]
    rw [sigmaPE_succ_eq p 0]
    change 726 * (1 + p * 1) = _
    rw [mul_one]
  rw [show 5 * p * 3 ^ 4 = 405*p by ring]
  exact ⟨root_ok (by omega) hh l hr, res_ok h79 baseL (by decide) (by decide) hs⟩

private lemma root_cases {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (h79 : p ≤ 79) :
    Cov (5 * p * 3 ^ 4) ∧ Res p 405 := by
  have wh : ∀ p ∈ Finset.Icc 7 79, Nat.Prime p → p ∈ ([7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79] : List ℕ) := by decide +kernel
  have h := wh p (Finset.mem_Icc.mpr ⟨h7,h79⟩) hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact root_test hp h7 h79 [945, 567, 405, 315, 189, 135, 105, 81, 63, 45, 35, 27, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [1485, 891, 495, 405, 297, 165, 135, 99, 81, 55, 45, 33, 27, 15, 11, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [1755, 1053, 585, 405, 351, 195, 135, 117, 81, 65, 45, 39, 27, 15, 13, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [2295, 1377, 765, 459, 405, 255, 153, 135, 85, 81, 51, 45, 27, 17, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [2565, 1539, 855, 513, 405, 285, 171, 135, 95, 81, 57, 45, 27, 19, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [3105, 1863, 1035, 621, 405, 345, 207, 135, 115, 81, 69, 45, 27, 23, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [3915, 2349, 1305, 783, 435, 405, 261, 145, 135, 87, 81, 45, 29, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [4185, 2511, 1395, 837, 465, 405, 279, 155, 135, 93, 81, 45, 31, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [4995, 2997, 1665, 999, 555, 405, 333, 185, 135, 111, 81, 45, 37, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [5535, 3321, 1845, 1107, 615, 405, 369, 205, 135, 123, 81, 45, 41, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [5805, 3483, 1935, 1161, 645, 405, 387, 215, 135, 129, 81, 45, 43, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [6345, 3807, 2115, 1269, 705, 423, 405, 235, 141, 135, 81, 47, 45, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [7155, 4293, 2385, 1431, 795, 477, 405, 265, 159, 135, 81, 53, 45, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [7965, 4779, 2655, 1593, 885, 531, 405, 295, 177, 135, 81, 59, 45, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [8235, 4941, 2745, 1647, 915, 549, 405, 305, 183, 135, 81, 61, 45, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [9045, 5427, 3015, 1809, 1005, 603, 405, 335, 201, 135, 81, 67, 45, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [9585, 5751, 3195, 1917, 1065, 639, 405, 355, 213, 135, 81, 71, 45, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [9855, 5913, 3285, 1971, 1095, 657, 405, 365, 219, 135, 81, 73, 45, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [10665, 6399, 3555, 2133, 1185, 711, 405, 395, 237, 135, 81, 79, 45, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)

private lemma initial {e a p b : ℕ} (hp : p.Prime) (h7 : 11 ≤ p) (h79 : p ≤ 79)
    (he : 7 ≤ e) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Cov (3 ^ e * 5 ^ a * p ^ b) ∧ 120000 ≤ 3 ^ e * 5 ^ a * p ^ b ∧ 405 ∣ 3 ^ e * 5 ^ a * p ^ b := by
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have n3p : ¬ 3 ∣ p := fun h => (by omega : 3 ≠ p) ((Nat.prime_dvd_prime_iff_eq h3 hp).mp h)
  have n5p : ¬ 5 ∣ p := fun h => (by omega : 5 ≠ p) ((Nat.prime_dvd_prime_iff_eq h5 hp).mp h)
  have hp0 := hp.pos
  have he0 : 2187 ≤ 3 ^ e := Nat.pow_le_pow_right (by decide : 0 < 3) he
  have ha0 := pow_ge_self (q := 5) (by decide) ha
  have hb0 := pow_ge_self hp.pos hb
  have h81 : 81 ∣ 3 ^ e := pow_dvd_pow 3 (by omega : 4 ≤ e)
  have h405 : 405 ∣ 3 ^ e * 5 ^ a := Nat.mul_dvd_mul h81 (dvd_pow_self 5 (by omega : a ≠ 0))
  obtain ⟨hraw,hres⟩ := root_cases hp (by omega) h79
  have c3 := repeat_three (dvd_mul_right 5 p) (by omega) (no_prod h3 (by decide) n3p) hraw e (by omega)
  rw [show 5 * p * 3 ^ e = 3 ^ e * p * 5 by ring] at c3
  have rp : Res 5 81 := res_ok (by decide) [81,27,9,3,1] (by decide) (by decide) (by decide +kernel)
  have c5 := repeat_prime h5 le_rfl (by decide) (by positivity) (no_prod h5 (not_dvd_pow h5 h3 (by decide)) n5p)
    (dvd_mul_of_dvd_left h81 p) rp (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : e ≠ 0)) p)
    (by have := Nat.mul_le_mul he0 h7; omega) c3 a ha
  rw [show 3 ^ e * p * 5 ^ a = 3 ^ e * 5 ^ a * p by ring] at c5
  have hm := Nat.mul_le_mul he0 ha0
  have hm' := Nat.mul_le_mul hm h7
  exact ⟨repeat_prime hp (by omega) h79 (by positivity) (no_prod hp (not_dvd_pow hp h3 (by omega))
    (not_dvd_pow hp h5 (by omega))) h405 hres ((by decide : 3 ∣ 405).trans h405) (by omega) c5 b hb,
    le_trans (by omega) (Nat.mul_le_mul_left _ hb0), dvd_mul_of_dvd_left h405 _⟩

private lemma bound_sum {M : ℕ} (hd : 405 ∣ M) (hm : 0 < M) :
    M ≤ 2 * ∑ d ∈ M.properDivisors, d := by
  obtain ⟨d,rfl⟩ := (by decide : 15 ∣ 405).trans hd
  have h : ({3 * d,5 * d} : Finset ℕ) ⊆ (15 * d).properDivisors := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact Nat.mem_properDivisors.mpr ⟨⟨5, by ring⟩, by omega⟩
    · exact Nat.mem_properDivisors.mpr ⟨⟨3, by ring⟩, by omega⟩
  have ht := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) h
  rw [Finset.sum_pair (by omega)] at ht
  omega

private lemma advance {M q a : ℕ} (hM : Cov M) (hm : 10000 ≤ M) (hd : 405 ∣ M)
    (hq : q.Prime) (h9 : 9 ≤ q) (hnd : ¬ q ∣ M) (hbound : 4 * q + 432 ≤ M) : Cov (M * q ^ a) := by
  have pos : 0 < M := by omega
  have hs := bound_sum hd pos
  exact cov_qlift hq h9 hnd hd pos hM hm (by omega) a

private lemma last_prime {M q a : ℕ} (hm : 10000 ≤ M) (hd : 405 ∣ M) (hq : q.Prime)
    (hnd : ¬ q ∣ M) (hq9 : 9 ≤ q) (h6 : 6 ∣ ∑ d ∈ M.divisors, d) (hdef : M.Deficient)
    (hab : (M * q ^ a).Abundant) : 2 * q + 216 ≤ ∑ d ∈ M.properDivisors, d := by
  let S := ∑ d ∈ M.divisors, d
  have hsum := propsum (by omega : 0 < M)
  unfold Nat.Deficient at hdef
  have hgap : S + 6 ≤ 2 * M := by
    have h3 : 3 ∣ M := (by decide : 3 ∣ 405).trans hd
    have h6' : 6 ∣ 2 * M := Nat.mul_dvd_mul_left 2 h3
    unfold S
    omega
  have pos : 0 < q ^ a := pow_pos hq.pos _
  have hsum' := propsum (Nat.mul_pos (by omega : 0 < M) pos)
  rw [sig_mul_pow hq hnd] at hsum'
  unfold Nat.Abundant at hab
  have hab' : 2 * M * q ^ a < S * sigmaPE q a := by
    unfold S
    rw [mul_assoc]
    omega
  have hs : 2 * M * (q - 1) < S * q := by
    exact Nat.lt_of_mul_lt_mul_right (calc 2 * M * (q - 1) * q ^ a = 2 * M * q ^ a * (q - 1) := by ring
      _ < S * sigmaPE q a * (q - 1) := Nat.mul_lt_mul_of_pos_right hab' (by have := hq.two_le; omega)
      _ = S * (sigmaPE q a * (q - 1)) := by ring
      _ ≤ S * (q * q ^ a) := Nat.mul_le_mul_left _ (sigmaPE_mul_sub_lt hq.pos a).le
      _ = S * q * q ^ a := by ring)
  have hu := Nat.mul_le_mul_right q hgap
  rw [Nat.add_mul] at hu
  rw [Nat.mul_sub, Nat.mul_one] at hs
  have hu' : 7 * M < 4 * S := by
    by_contra! hsmall
    have ha' := Nat.mul_le_mul_right q hsmall
    have hq' := Nat.mul_le_mul_left M hq9
    rw [Nat.mul_assoc, Nat.mul_assoc] at ha'
    rw [Nat.mul_assoc] at hs
    omega
  change (∑ d ∈ M.properDivisors, d) + M = S at hsum
  omega

private lemma five_once {n p : ℕ} (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hbig : 80000 < n) (h3 : 3 ^ 5 ∣ n) (hp : p.Prime) (hpd : p ∣ n)
    (h11 : 11 ≤ p) (h14 : p < 15) (h25 : 25 ∣ n) : False := by
  have hall : ∀ i ∈ Finset.Ico 11 15, Nat.Prime i → i = 11 ∨ i = 13 := by decide
  have h := hall p (Finset.mem_Ico.mpr ⟨h11,h14⟩) hp
  have hc : Nat.Coprime (3 ^ 5 * 5 ^ 2) p := by rcases h with rfl|rfl <;> decide
  have hd : 3 ^ 5 * 5 ^ 2 * p ∣ n := hc.mul_dvd_of_dvd_of_dvd
    ((by decide : Nat.Coprime (3 ^ 5) (5 ^ 2)).mul_dvd_of_dvd_of_dvd h3 h25) hpd
  have hs := hdef _ (Nat.mem_properDivisors.mpr ⟨hd,by omega⟩)
  have ht := propsum (by omega : 0 < 3 ^ 5 * 5 ^ 2 * p)
  rw [show 3 ^ 5 * 5 ^ 2 * p = 3 ^ 5 * 5 ^ 2 * p ^ 1 by ring,
    sig_mul_pow hp (by rcases h with rfl|rfl <;> decide), sig_mul_pow (by decide) (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide), pow_one] at ht
  change (∑ d ∈ (3 ^ 5 * 5 ^ 2 * p).properDivisors, d) + 3 ^ 5 * 5 ^ 2 * p =
    364 * 31 * (1 + p ^ 1) at ht
  rw [pow_one] at ht
  unfold Nat.Deficient at hs
  omega

private lemma sig_all { e a p b r c x i y j z k : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hp1 : 7 ≤ p) (hpr : p + 2 ≤ r) (hrx : r + 2 ≤ x) (hxy : x + 2 ≤ y) (hyz : y + 2 ≤ z) :
    ∑ d ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).divisors, d =
      sigmaPE 3 e * sigmaPE 5 a * sigmaPE p b * sigmaPE r c * sigmaPE x i * sigmaPE y j * sigmaPE z k := by
  have h5 : Nat.Prime 5 := by decide
  have h3 : Nat.Prime 3 := by decide
  have s0 := sum_divisors_prime_pow_eq_sigmaPE h3 e
  have s1 := congrArg (· * sigmaPE 5 a) s0
  rw [← sig_mul_pow h5 (not_dvd_pow h5 h3 (by omega))] at s1
  have s2 := congrArg (· * sigmaPE p b) s1
  rw [← sig_mul_pow hp (no_prod hp (not_dvd_pow hp h3 (by omega)) (not_dvd_pow hp h5 (by omega)))] at s2
  have s3 := congrArg (· * sigmaPE r c) s2
  rw [← sig_mul_pow hr (no_prod hr (no_prod hr (not_dvd_pow hr h3 (by omega)) (not_dvd_pow hr h5 (by omega))) (not_dvd_pow hr hp (by omega)))] at s3
  have s4 := congrArg (· * sigmaPE x i) s3
  rw [← sig_mul_pow hx (no_prod hx (no_prod hx (no_prod hx (not_dvd_pow hx h3 (by omega)) (not_dvd_pow hx h5 (by omega))) (not_dvd_pow hx hp (by omega))) (not_dvd_pow hx hr (by omega)))] at s4
  have s5 := congrArg (· * sigmaPE y j) s4
  rw [← sig_mul_pow hy (no_prod hy (no_prod hy (no_prod hy (no_prod hy (not_dvd_pow hy h3 (by omega)) (not_dvd_pow hy h5 (by omega))) (not_dvd_pow hy hp (by omega))) (not_dvd_pow hy hr (by omega))) (not_dvd_pow hy hx (by omega)))] at s5
  have s6 := congrArg (· * sigmaPE z k) s5
  rw [← sig_mul_pow hz (no_prod hz (no_prod hz (no_prod hz (no_prod hz (no_prod hz (not_dvd_pow hz h3 (by omega)) (not_dvd_pow hz h5 (by omega))) (not_dvd_pow hz hp (by omega))) (not_dvd_pow hz hr (by omega))) (not_dvd_pow hz hx (by omega))) (not_dvd_pow hz hy (by omega)))] at s6
  exact s6

private lemma prime_gap {p : ℕ} (hp : p.Prime) {a b : ℕ} (ha : a ≤ p)
    (h : ∀ n ∈ Finset.Ico a b, ¬ Nat.Prime n) : b ≤ p := by
  by_contra! hb
  exact h p (Finset.mem_Ico.mpr ⟨ha,hb⟩) hp

private lemma ratio { e a p b r c x i y j z k P R X Y Z : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hp1 : 7 ≤ p) (hpr : p + 2 ≤ r) (hrx : r + 2 ≤ x) (hxy : x + 2 ≤ y) (hyz : y + 2 ≤ z)
    (hp2 : 2 ≤ P) (hr2 : 2 ≤ R) (hx2 : 2 ≤ X) (hy2 : 2 ≤ Y) (hz2 : 2 ≤ Z)
    (hp3 : P ≤ p) (hr3 : R ≤ r) (hx3 : X ≤ x) (hy3 : Y ≤ y) (hz3 : Z ≤ z)
    (hW : (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).Weird)
    (hcoef : 3 * (5 * P * R * X * Y * Z) ≤
      4 * (4 * (P-1) * (R-1) * (X-1) * (Y-1) * (Z-1))) : False := by
  have s6 := sig_all (e := e) (a := a) (b := b) (c := c) (i := i) (j := j) (k := k) hp hr hx hy hz hp1 hpr hrx hxy hyz
  have b0 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 5) le_rfl a).le
  have b1 := (sigmaPE_mul_sub_lt_of_le hp2 hp3 b).le
  have b2 := (sigmaPE_mul_sub_lt_of_le hr2 hr3 c).le
  have b3 := (sigmaPE_mul_sub_lt_of_le hx2 hx3 i).le
  have b4 := (sigmaPE_mul_sub_lt_of_le hy2 hy3 j).le
  have b5 := (sigmaPE_mul_sub_lt_of_le hz2 hz3 k).le
  have hv := Nat.mul_le_mul_left (sigmaPE 3 e)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b0 b1) b2) b3) b4) b5)
  let d := 4 * (P-1) * (R-1) * (X-1) * (Y-1) * (Z-1)
  have h3e : sigmaPE 3 e * 2 ≤ 3 ^ e * 3 :=
    (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 3) le_rfl e).le
  have hm : sigmaPE 3 e * (5 * P * R * X * Y * Z) ≤ 2 * 3 ^ e * d := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    calc _ = sigmaPE 3 e * 2 * (5 * P * R * X * Y * Z) := by ring
      _ ≤ 3 ^ e * 3 * (5 * P * R * X * Y * Z) := Nat.mul_le_mul_right _ h3e
      _ = 3 ^ e * (3 * (5 * P * R * X * Y * Z)) := by ring
      _ ≤ 3 ^ e * (4 * d) := Nat.mul_le_mul_left _ hcoef
      _ = _ := by ring
  have hle : (sigmaPE 3 e * sigmaPE 5 a * sigmaPE p b * sigmaPE r c * sigmaPE x i * sigmaPE y j * sigmaPE z k) * d ≤ 2 * (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) * d := by
    calc _ = sigmaPE 3 e * ((sigmaPE 5 a * (5-1)) * (sigmaPE p b * (P-1)) * (sigmaPE r c * (R-1)) *
          (sigmaPE x i * (X-1)) * (sigmaPE y j * (Y-1)) * (sigmaPE z k * (Z-1))) := by unfold d; norm_num; ring
      _ ≤ _ := hv
      _ = sigmaPE 3 e * (5 * P * R * X * Y * Z) * (5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) := by ring
      _ ≤ 2 * 3 ^ e * d * (5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) := Nat.mul_le_mul_right _ hm
      _ = _ := by ring
  have hd : 0 < d := by
    have bp : 0 < P-1 := by omega
    have br : 0 < R-1 := by omega
    have bx : 0 < X-1 := by omega
    have by' : 0 < Y-1 := by omega
    have bz : 0 < Z-1 := by omega
    unfold d
    positivity
  have hh := Nat.le_of_mul_le_mul_right hle hd
  have ha := hW.1
  unfold Nat.Abundant at ha
  have hs := propsum (N := 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) (by
    have := hp.pos; have := hr.pos; have := hx.pos; have := hy.pos; have := hz.pos; positivity)
  rw [s6] at hs
  omega

/- ### Near-perfect search: semantics -/

private def NB : ℕ := 10 ^ 21

private def Ds (low : Bool) : List ℕ := if low then [2,7,11] else [2,7,11,22]

section
variable {low : Bool}

private def Sol (D : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | u, s, _, [] => s = 2 * (6561 * u) + D ∧ 6561 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (6561 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (low : Bool) (k u s lo hi : ℕ) : Prop :=
  0 < u → s < 2 * (6561 * u) → ∀ D ∈ Ds low, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (6561 * (u * T)) + D ∧ 6561 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
      (∀ b, 2 ≤ b → b ≤ lo → W * (b - 1) ^ ys.length ≤ T * b ^ ys.length) ∧ 0 < T ∧
      (∀ x ∈ ys.head?, x.1 ≤ T)
  | [], u, s, lo, h => by
    refine ⟨1, 1, by simpa using h.1, by simpa using h.2, by simp, ?_, by norm_num, by simp⟩
    intro b _ _; simp
  | (q, e) :: ys, u, s, lo, h => by
    obtain ⟨hlo, hq, he, _, hrest⟩ := h
    obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys _ _ _ hrest
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hqe : q ≤ q ^ e := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ e := Nat.pow_le_pow_right hq1 he
    refine ⟨sigmaPE q e * W, q ^ e * T, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · calc s * (sigmaPE q e * W) = s * sigmaPE q e * W := by ring
        _ = 2 * (6561 * (u * q ^ e * T)) + D := hW
        _ = 2 * (6561 * (u * (q ^ e * T))) + D := by ring
    · calc 6561 * (u * (q ^ e * T)) = 6561 * (u * q ^ e * T) := by ring
        _ < NB := hsz
    · have h1 : lo ^ ys.length ≤ (q + 2) ^ ys.length := Nat.pow_le_pow_left (by omega) _
      have h2 : lo ≤ q ^ e := le_trans hlo hqe
      calc lo ^ ((q, e) :: ys).length = lo * lo ^ ys.length := by
            simp [List.length_cons, pow_succ, Nat.mul_comm]
        _ ≤ q ^ e * T := Nat.mul_le_mul h2 (le_trans h1 hpow)
    · intro b hb hblo
      have hA : sigmaPE q e * (b - 1) < q ^ e * b := sigmaPE_mul_sub_lt_of_le hb (by omega) e
      have hB := hrat b hb (by omega)
      calc sigmaPE q e * W * (b - 1) ^ ((q, e) :: ys).length
          = (sigmaPE q e * (b - 1)) * (W * (b - 1) ^ ys.length) := by
            simp only [List.length_cons, pow_succ]; ring
        _ ≤ (q ^ e * b) * (T * b ^ ys.length) := Nat.mul_le_mul hA.le hB
        _ = q ^ e * T * b ^ ((q, e) :: ys).length := by
            simp only [List.length_cons, pow_succ]; ring
    · exact Nat.mul_pos (pow_pos hq.pos e) hT
    · intro x hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      subst hx
      exact le_trans hqe (Nat.le_mul_of_pos_right _ hT)

private lemma sol_lo {D u s lo lo' q e : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ((q, e) :: ys)) (hl : lo' ≤ q) : Sol D u s lo' ((q, e) :: ys) :=
  ⟨hl, h.2⟩

private lemma Ds_pos {D : ℕ} (hD : D ∈ Ds low) : 0 < D := by
  cases low <;> simp [Ds] at hD <;> omega

/- abundance and size consequences at a loop position q ≤ lo -/
private lemma sol_cond {D u s lo q : ℕ} {ys : List (ℕ × ℕ)} (hD : 0 < D) (hq : 2 ≤ q) (hql : q ≤ lo)
    (h : Sol D u s lo ys) :
    2 * (6561 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 6561 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (6561 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (6561 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (6561 * u) * (q - 1) ^ ys.length)
          = 2 * (6561 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 6561 * u * q ^ ys.length ≤ 6561 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 6561 * (u * T) := by ring
      _ < NB := hsz

/- the node filters are implied by a solution -/
private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ys) : Nat.gcd s (2 * (6561 * u)) ∣ D := by
  obtain ⟨W,T,hW,-,-,-,-,-⟩ := sol_total D ys u s lo h
  let g := Nat.gcd s (2 * (6561 * u))
  have hs : g ∣ s * W := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  rw [hW] at hs
  have hu : g ∣ 2 * (6561 * (u * T)) := by
    rw [show 2 * (6561 * (u * T)) = 2 * (6561 * u) * T by ring]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right s (2 * (6561 * u))) T
  exact (Nat.dvd_add_right hu).mp hs

/- ### Near-perfect search: checker -/

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0)

private def okB (low : Bool) (u s : ℕ) : Bool :=
  ((Ds low).any fun D => Nat.beq (D % Nat.gcd s (2 * (6561 * u))) 0) && Nat.blt s (2 * (6561 * u))

private def lastE (m s D q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (m * pe) NB then
      !(Nat.beq (s * se) (2 * m * pe + D)) && lastE m s D q f (pe * q) (se + pe * q)
    else true

private def lastQ (m s D qhi : ℕ) : ℕ → ℕ → Bool
  | 0, q => Nat.blt qhi q
  | f + 1, q => if Nat.ble q qhi then lastE m s D q 80 q (1 + q) && lastQ m s D qhi f (q + 1) else true

private def lastD (u s lo D : ℕ) : Bool :=
  let m := 6561 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (low : Bool) (u s lo : ℕ) : Bool :=
  (Ds low).all (lastD u s lo)

-- If the remaining exponents are all one, reduction mod 3 forces
-- every remaining prime to be 1 mod 3, since the target excess is two.
private lemma sol_extra (q : ℕ) (hq : 11 ≤ q) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), q ≤ lo →
    Sol 2 u s lo ys → (s * 2 ^ ys.length) % 3 = 2 ∨ 6561 * u * q ^ (ys.length + 1) < NB
  | [], _, _, _, _, h => by
    left
    rw [List.length_nil, pow_zero, mul_one, h.1]
    omega
  | (p,e) :: ys, u, s, lo, hqlo, h => by
    obtain ⟨hlo,hp,he,_,ht⟩ := h
    have hqp : q ≤ p := le_trans hqlo hlo
    rw [List.length_cons]
    by_cases he1 : e = 1
    · subst e
      rcases sol_extra q hq ys _ _ _ (by omega) ht with heq|hlt
      · left
        rw [show sigmaPE p 1 = 1 + p by simp [sigmaPE],mul_right_comm] at heq
        have hne : p % 3 ≠ 0 := by
          intro h0
          exact (by omega : 3 ≠ p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0))
        have hr : p % 3 = 1 := by
          by_contra! h1
          have hb : (1 + p) % 3 = 0 := by omega
          rw [Nat.mul_mod, hb, mul_zero] at heq
          contradiction
        rw [pow_succ, ← mul_assoc, Nat.mul_mod]
        rw [Nat.mul_mod, show (1+p) % 3 = 2 by omega] at heq
        exact heq
      · right
        rw [pow_one] at hlt
        calc 6561 * u * q ^ (ys.length + 1 + 1) = 6561 * (u * q) * q ^ (ys.length + 1) := by ring
          _ ≤ 6561 * (u * p) * q ^ (ys.length + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hqp))
          _ < NB := hlt
    · right
      obtain ⟨W,T,_,hsz,hpow,_,_,_⟩ := sol_total 2 ys _ _ _ ht
      have hp2 : q ^ 2 ≤ p ^ e := (Nat.pow_le_pow_left hqp 2).trans (Nat.pow_le_pow_right hp.pos (by omega))
      have hT : q ^ ys.length ≤ T := (Nat.pow_le_pow_left (by omega : q ≤ p + 2) _).trans hpow
      calc 6561 * u * q ^ (ys.length + 1 + 1) = 6561 * (u * q ^ 2 * q ^ ys.length) := by ring
        _ ≤ 6561 * (u * p ^ e * T) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp2) hT)
        _ < NB := hsz

private def condB (low : Bool) (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (6561 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (6561 * u * q ^ k) NB &&
    (!low || Nat.beq ((s * 2 ^ k) % 3) 2 || Nat.blt (6561 * u * q ^ (k+1)) NB)

private def eLoop (low : Bool) (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (6561 * u * pe * q ^ (k - 1)) NB then
      (if okB low (u * pe) (s * se) then next (u * pe) (s * se) (q + 2) else true) &&
        eLoop low k u s next q f (pe * q) (se + pe * q)
    else true

private def qLoop (low : Bool) (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if Nat.blt q hi && condB low k u s q then
      (if wheelB q then eLoop low k u s next q 80 q (1 + q) else true) && qLoop low k u s hi next f (q + 2)
    else true

private def skipB (sk : List (ℕ × ℕ × ℕ × ℕ)) (k u s lo : ℕ) : Bool :=
  sk.any fun x => Nat.beq x.1 k && Nat.beq x.2.1 u && Nat.beq x.2.2.1 s && Nat.beq x.2.2.2 lo

private def chkN (low : Bool) (sk : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | 1, u, s, lo, _ => leafB low u s lo
  | k + 2, u, s, lo, hi => qLoop low (k + 2) u s hi
      (fun u' s' lo' => skipB sk (k + 1) u' s' lo' || chkN low sk (k + 1) u' s' lo' NB) 1000000000 lo

/- ### Near-perfect search: soundness -/

private lemma beqF {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases h' : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h') h

private lemma okB_of {D u s : ℕ} (hD : D ∈ Ds low) (hd : Nat.gcd s (2 * (6561 * u)) ∣ D)
    (hlt : s < 2 * (6561 * u)) : okB low u s = true := by
  simp only [okB, Bool.and_eq_true, Nat.blt_eq]
  exact ⟨List.any_eq_true.mpr ⟨D,hD,by simp only [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hd⟩, hlt⟩

private lemma wheelB_of {q : ℕ} (hq : q.Prime) (h11 : 11 ≤ q) : wheelB q = true := by
  have hne : ∀ p, p.Prime → p ≤ 7 → q % p ≠ 0 := by
    intro p hp hp7 h0
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  have h3 := hne 3 (by norm_num) (by norm_num)
  have h5 := hne 5 (by norm_num) (by norm_num)
  have h7 := hne 7 (by norm_num) (by norm_num)
  simp only [wheelB, beqF h3, beqF h5, beqF h7]; rfl

private lemma lastE_sound {m s D q e : ℕ} (hq : 1 ≤ q) (hsz : m * q ^ e < NB) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → j ≤ e → lastE m s D q f pe se = true →
      s * sigmaPE q e ≠ 2 * m * q ^ e + D
  | 0, _, _, _, _, _, _, h => by simp [lastE] at h
  | f + 1, j, pe, se, hpe, hse, hj, h => by
    simp only [lastE] at h
    split_ifs at h with hb
    · rw [Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · intro heq
        have h1 := h.1
        rw [hpe, hse, heq] at h1
        simp at h1
      · refine lastE_sound hq hsz f (j + 1) (pe * q) (se + pe * q) ?_ ?_ hlt h.2
        · rw [hpe, pow_succ]
        · rw [hse, hpe]; simp only [sigmaPE]; rw [pow_succ]
    · exfalso
      have h1 : m * q ^ j ≤ m * q ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq hj)
      rw [hpe] at hb
      simp only [Nat.blt_eq] at hb
      omega

private lemma lastQ_sound {m s D qhi : ℕ} : ∀ (f q0 : ℕ), lastQ m s D qhi f q0 = true →
    ∀ q, q0 ≤ q → q ≤ qhi → lastE m s D q 80 q (1 + q) = true
  | 0, q0, h, q, h1, h2 => by simp only [lastQ, Nat.blt_eq] at h; omega
  | f + 1, q0, h, q, h1, h2 => by
    simp only [lastQ] at h
    split_ifs at h with hb
    · rw [Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact h.1
      · exact lastQ_sound f (q0 + 1) h.2 q hlt h2
    · simp only [Nat.ble_eq] at hb; omega

private lemma leaf_window {m s D q e : ℕ} (hD : 0 < D) (hs : s < 2 * m) (hq : 2 ≤ q) (he : 1 ≤ e)
    (heq : s * sigmaPE q e = 2 * m * q ^ e + D) :
    (s - D + (2 * m - s) - 1) / (2 * m - s) ≤ q ∧ q ≤ (s - 1) / (2 * m - s) + 1 := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, 2 * m = s + d := ⟨2 * m - s, by omega⟩
  have hdd : 2 * m - s = d := by omega
  rw [hdd]
  have hd0 : 0 < d := by omega
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hY := sigmaPE_mul_sub_lt (p := r + 1) (by omega) e'
  have hZ := sigmaPE_ge_pow (r + 1) e'
  set Y := sigmaPE (r + 1) e'
  set Z := (r + 1) ^ e'
  have hsig : sigmaPE (r + 1) (e' + 1) = Y + (r + 1) * Z := by
    simp only [sigmaPE, Y, Z]; rw [pow_succ]; ring
  have hX : (r + 1) ^ (e' + 1) = (r + 1) * Z := by rw [pow_succ]; ring
  rw [hsig, hX, hd] at heq
  simp only [Nat.add_sub_cancel] at hY
  have hkey : s * Y = d * ((r + 1) * Z) + D := by nlinarith [heq]
  have hZ0 : 0 < Z := pow_pos (by omega) e'
  constructor
  · have h1 : Z * s ≤ Z * (d * (r + 1) + D) := by
      have : s * Z ≤ s * Y := Nat.mul_le_mul_left s hZ
      nlinarith
    have h2 : s ≤ d * (r + 1) + D := Nat.le_of_mul_le_mul_left h1 hZ0
    have h3 : (s - D + d - 1) / d < r + 1 + 1 := by
      rw [Nat.div_lt_iff_lt_mul hd0]
      have : d * (r + 1) + d = (r + 1 + 1) * d := by ring
      omega
    omega
  · have hs0 : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h0 | h0
      · subst h0; omega
      · exact h0
    have h1 : s * Y * r < s * ((r + 1) * Z) := by
      rw [Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hY hs0
    have h2 : ((r + 1) * Z) * (d * r) < ((r + 1) * Z) * s := by
      rw [hkey] at h1; nlinarith
    have h3 : d * r < s := Nat.lt_of_mul_lt_mul_left h2
    have h4 : r ≤ (s - 1) / d := by
      rw [Nat.le_div_iff_mul_le hd0]
      have : r * d = d * r := Nat.mul_comm r d
      omega
    omega

private lemma leaf_sound {u s lo hi : ℕ} (h : leafB low u s lo = true) : Good low 1 u s lo hi := by
  intro _ hdef D hD ys hlen _ hsol
  rcases ys with _ | ⟨⟨q, e⟩, _ | ⟨y, ys⟩⟩
  · simp at hlen
  · obtain ⟨hlo, hq, he, _, heq, hsz⟩ := hsol
    have hD' : lastD u s lo D = true := List.all_eq_true.mp h D hD
    have hD0 := Ds_pos hD
    have heq' : s * sigmaPE q e = 2 * (6561 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 6561 * u * q ^ e < NB := by
      calc 6561 * u * q ^ e = 6561 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (6561 * u) - s) - 1) / (2 * (6561 * u) - s)) = true then
        (s - D + (2 * (6561 * u) - s) - 1) / (2 * (6561 * u) - s) else lo) ≤ q := by
      split_ifs <;> omega
    have hE := lastQ_sound _ _ hD' q hq0 hw2
    exact lastE_sound (by have := hq.two_le; omega) hsz' 80 1 q (1 + q) (pow_one q).symm
      (by simp [sigmaPE]) he hE heq'
  · simp at hlen

private lemma eLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hk : 1 ≤ k')
    (hq : q.Prime) (hu : 0 < u)
    (hnext : ∀ u' s', next u' s' (q + 2) = true → Good low k' u' s' (q + 2) NB) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → eLoop low (k' + 1) u s next q f pe se = true →
      ∀ D ∈ Ds low, ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (6561 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (6561 * u * q ^ j * q ^ k') NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hpos : 0 < u * q ^ j := Nat.mul_pos hu (pow_pos hq.pos _)
        have hok := okB_of hD (sol_filter hsol) hdef
        have h1 := h.1
        rw [if_pos hok] at h1
        refine hnext _ _ h1 hpos hdef D hD ys hlen ?_ hsol
        intro x hx
        have hx1 := hhd x hx
        have : T ≤ 6561 * (u * q ^ j * T) := by
          have hp : 0 < 6561 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 6561 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 6561 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 6561 * u * q ^ j * q ^ k' ≤ 6561 * (u * q ^ e * T) := by
        calc 6561 * u * q ^ j * q ^ k' ≤ 6561 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 6561 * (u * q ^ e * T) := by ring
      omega

private lemma qLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hk : 1 ≤ k') (hu : 0 < u)
    (hnext : ∀ q u' s', q % 2 = 1 → 11 ≤ q → next u' s' (q + 2) = true → Good low k' u' s' (q + 2) NB) :
    ∀ (f q : ℕ), q % 2 = 1 → 11 ≤ q → qLoop low (k' + 1) u s hi next f q = true →
      ∀ D ∈ Ds low, ∀ ys : List (ℕ × ℕ), ys.length = k' + 1 → (∀ x ∈ ys.head?, x.1 < hi) →
        Sol D u s q ys → False
  | 0, _, _, _, h => by simp [qLoop] at h
  | f + 1, q, hodd, h11, h => by
    intro D hD ys hlen hhd hsol
    simp only [qLoop] at h
    rcases ys with _ | ⟨⟨q1, e1⟩, ys⟩
    · simp at hlen
    have hlen' : ys.length = k' := by simpa using hlen
    have hhd' : q1 < hi := hhd (q1, e1) (by simp)
    by_cases hb : (Nat.blt q hi && condB low (k' + 1) u s q) = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      obtain ⟨hlo, hq, he, hdefq, hrest⟩ := hsol
      rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
      · have h1 := h.1
        rw [if_pos (wheelB_of hq h11)] at h1
        have hne : ys ≠ [] := by
          intro h0; rw [h0] at hlen'; simp at hlen'; omega
        exact eLoop_sound hk hq hu (hnext q · · hodd h11) 80 1 q (1 + q) (pow_one q).symm
          (by simp [sigmaPE]) h1 D hD e1 ys he hlen' (hdefq hne) hrest
      · have hodd1 : q1 % 2 = 1 := by
          rcases hq.eq_two_or_odd with h2 | h2
          · omega
          · exact h2
        exact qLoop_sound hk hu hnext f (q + 2) (by omega) (by omega) h.2 D hD _ hlen hhd
          ⟨by omega, hq, he, hdefq, hrest⟩
    · exfalso
      apply hb
      have hD0 := Ds_pos hD
      obtain ⟨c1, c2⟩ := sol_cond (lo := q) (q := q) hD0 (by omega) le_rfl hsol
      simp only [List.length_cons] at c1 c2
      rw [hlen'] at c1 c2
      have hqh : q < hi := lt_of_le_of_lt hsol.1 hhd'
      simp only [condB, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq]
      refine ⟨hqh, ⟨c1,c2⟩, ?_⟩
      cases low
      · exact Or.inl (Or.inl rfl)
      have hD' : D = 2 ∨ D = 7 ∨ D = 11 := by simpa [Ds] using hD
      by_cases h2 : D = 2
      · subst D
        have hx := sol_extra q h11 _ _ _ _ le_rfl hsol
        rw [hlen] at hx
        exact hx.imp_left Or.inr
      right
      obtain ⟨hlo,hq,he,_,ht⟩ := hsol
      obtain ⟨W,T,hW,hsz,hpow,_,_,_⟩ := sol_total D ys _ _ _ ht
      have he2 : 2 ≤ e1 := by
        by_contra! hlt
        have he1 : e1 = 1 := by omega
        have hqodd : q1 % 2 = 1 := (hq.eq_two_or_odd).resolve_left (by omega)
        have hd : 2 ∣ s * sigmaPE q1 e1 * W := by
          have hd' : 2 ∣ sigmaPE q1 e1 := by
            rw [he1, show sigmaPE q1 1 = 1 + q1 by simp [sigmaPE]]
            omega
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd' _) _
        omega
      have hp2 : q ^ 2 ≤ q1 ^ e1 := (Nat.pow_le_pow_left hlo 2).trans (Nat.pow_le_pow_right hq.pos he2)
      have hT : q ^ ys.length ≤ T := (Nat.pow_le_pow_left (by omega : q ≤ q1 + 2) _).trans hpow
      rw [← hlen']
      calc 6561 * u * q ^ (ys.length + 1 + 1) = 6561 * (u * q ^ 2 * q ^ ys.length) := by ring
        _ ≤ 6561 * (u * q1 ^ e1 * T) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp2) hT)
        _ < NB := hsz

private lemma chkN_sound (sk : List (ℕ × ℕ × ℕ × ℕ))
    (hsk : ∀ x ∈ sk, Good low x.1 x.2.1 x.2.2.1 x.2.2.2 NB) :
    ∀ (k u s lo hi : ℕ), chkN low sk k u s lo hi = true → lo % 2 = 1 → 11 ≤ lo → Good low k u s lo hi
  | 0, _, _, _, _, h, _, _ => by simp [chkN] at h
  | 1, u, s, lo, hi, h, _, _ => leaf_sound h
  | k + 2, u, s, lo, hi, h, hodd, h11 => by
    intro hu hdef D hD ys hlen hhd hsol
    refine qLoop_sound (k' := k + 1) (by omega) hu ?_ 1000000000 lo hodd h11 h D hD ys hlen hhd hsol
    intro q u' s' hq hq11 hn
    rcases Bool.or_eq_true_iff.mp hn with hskp | hc
    · obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp hskp
      simp only [Bool.and_eq_true, Nat.beq_eq] at hxe
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hxe
      have := hsk x hx
      rw [h1, h2, h3, h4] at this
      exact this
    · exact chkN_sound sk hsk (k + 1) u' s' (q + 2) NB hc (by omega) (by omega)

private lemma good_split {k u s lo h hi : ℕ} (h1 : Good low k u s lo h) (h2 : Good low k u s h hi) :
    Good low k u s lo hi := by
  intro hu hdef D hD ys hlen hhd hsol
  rcases ys with _ | ⟨⟨q, e⟩, ys⟩
  · exact h1 hu hdef D hD [] hlen (by simp) hsol
  · by_cases hq : q < h
    · exact h1 hu hdef D hD _ hlen (by simpa using hq) hsol
    · exact h2 hu hdef D hD _ hlen hhd (sol_lo hsol (by omega))

private lemma sk_nil : ∀ x ∈ ([] : List (ℕ × ℕ × ℕ × ℕ)), Good low x.1 x.2.1 x.2.2.1 x.2.2.2 NB := by simp

private lemma sk_cons {x : ℕ × ℕ × ℕ × ℕ} {l : List (ℕ × ℕ × ℕ × ℕ)}
    (h : Good low x.1 x.2.1 x.2.2.1 x.2.2.2 NB) (t : ∀ y ∈ l, Good low y.1 y.2.1 y.2.2.1 y.2.2.2 NB) :
    ∀ y ∈ x :: l, Good low y.1 y.2.1 y.2.2.1 y.2.2.2 NB := List.forall_mem_cons.2 ⟨h, t⟩

private lemma good_of_okB {k u s lo hi : ℕ} (h : okB low u s = false) : Good low k u s lo hi := by
  intro _ hdef D hD ys _ _ hsol
  rw [okB_of hD (sol_filter hsol) hdef] at h
  cases h

end


private lemma small_gap {p n t : ℕ} (wh : p = 17 ∨ p = 19 ∨ p = 29 ∨ p = 31)
    (hd : 2025 * p ∣ n) (hb : 2025 * p < n) (ht : t < 108) (hex : t ∉ Ds (decide (p < 23))) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = t := by
  let L := [81,75,45,27,25,15,9,5,3,1,p]
  have hdiv : ∀ d ∈ L, d ∣ 2025 * p := by rcases wh with rfl|rfl|rfl|rfl <;> unfold L <;> decide
  have nd : nodupBool L = true := by rcases wh with rfl|rfl|rfl|rfl <;> unfold L <;> decide
  have chk : ∀ j ∈ Finset.range 108, j ∉ Ds (decide (p < 23)) → hit (subsetSumIvs L) j = true := by
    rcases wh with rfl|rfl|rfl|rfl <;> unfold L <;> decide +kernel
  obtain ⟨T,hT,h'⟩ := hit_ok (l := L) nd (chk t (Finset.mem_range.mpr ht) hex)
  refine ⟨T, ?_, h'⟩
  intro d h''
  have hd' := hdiv d (List.mem_toFinset.mp (hT h''))
  exact Nat.mem_properDivisors.mpr ⟨hd'.trans hd, lt_of_le_of_lt (Nat.le_of_dvd (by omega) hd') hb⟩

private theorem nearL0 : Good true 3 49773025 653068845481 85 NB :=
  (chkN_sound [] sk_nil 3 49773025 653068845481 85 NB (by decide +kernel) rfl (by decide))

private theorem nearL1 : Good true 2 64268419675 843319891262108 1125 NB :=
  (chkN_sound [] sk_nil 2 64268419675 843319891262108 1125 NB (by decide +kernel) rfl (by decide))

private theorem nearL2 : Good true 2 65985296425 865828429285118 1155 NB :=
  (chkN_sound [] sk_nil 2 65985296425 865828429285118 1155 NB (by decide +kernel) rfl (by decide))

private theorem nearL3 : Good true 2 67015422475 879333552098924 1173 NB :=
  (chkN_sound [] sk_nil 2 67015422475 879333552098924 1173 NB (by decide +kernel) rfl (by decide))

private theorem nearL4 : Good true 2 67358797825 883835259703526 1179 NB :=
  (chkN_sound [] sk_nil 2 67358797825 883835259703526 1179 NB (by decide +kernel) rfl (by decide))

private theorem nearL5 : Good true 2 68732299225 901842090121934 1203 NB :=
  (chkN_sound [] sk_nil 2 68732299225 901842090121934 1203 NB (by decide +kernel) rfl (by decide))

private theorem nearL6 : Good true 2 69075674575 906343797726536 1209 NB :=
  (chkN_sound [] sk_nil 2 69075674575 906343797726536 1209 NB (by decide +kernel) rfl (by decide))

private theorem nearL7 : Good true 2 69419049925 910845505331138 1215 NB :=
  (chkN_sound [] sk_nil 2 69419049925 910845505331138 1215 NB (by decide +kernel) rfl (by decide))

private theorem nearL8 : Good true 3 57229225 750284600767 91 NB :=
  (good_split (chkN_sound [(2, 64268419675, 843319891262108, 1125), (2, 65985296425, 865828429285118, 1155), (2, 67015422475, 879333552098924, 1173), (2, 67358797825, 883835259703526, 1179), (2, 68732299225, 901842090121934, 1203), (2, 69075674575, 906343797726536, 1209), (2, 69419049925, 910845505331138, 1215)] (sk_cons nearL1 (sk_cons nearL2 (sk_cons nearL3 (sk_cons nearL4 (sk_cons nearL5 (sk_cons nearL6 (sk_cons nearL7 sk_nil))))))) 3 57229225 750284600767 91 1229 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 57229225 750284600767 1229 NB (by decide +kernel) rfl (by decide)))

private theorem nearL9 : Good true 2 217430255425 2852700434307542 559 NB :=
  (chkN_sound [] sk_nil 2 217430255425 2852700434307542 559 NB (by decide +kernel) rfl (by decide))

private theorem nearL10 : Good true 2 222139799425 2914434124736498 565 NB :=
  (chkN_sound [] sk_nil 2 222139799425 2914434124736498 565 NB (by decide +kernel) rfl (by decide))

private theorem nearL11 : Good true 2 226899802825 2976828657525086 571 NB :=
  (chkN_sound [] sk_nil 2 226899802825 2976828657525086 571 NB (by decide +kernel) rfl (by decide))

private theorem nearL12 : Good true 2 400171075 5250025412632 573 NB :=
  (chkN_sound [] sk_nil 2 400171075 5250025412632 573 NB (by decide +kernel) rfl (by decide))

private theorem nearL13 : Good true 2 408580975 5360165805904 585 NB :=
  (chkN_sound [] sk_nil 2 408580975 5360165805904 585 NB (by decide +kernel) rfl (by decide))

private theorem nearL14 : Good true 2 241482569425 3167977310048642 589 NB :=
  (chkN_sound [] sk_nil 2 241482569425 3167977310048642 589 NB (by decide +kernel) rfl (by decide))

private theorem nearL15 : Good true 3 700825 9178366106 99 NB :=
  (good_split (chkN_sound [(2, 217430255425, 2852700434307542, 559), (2, 222139799425, 2914434124736498, 565), (2, 226899802825, 2976828657525086, 571), (2, 400171075, 5250025412632, 573), (2, 408580975, 5360165805904, 585), (2, 241482569425, 3167977310048642, 589)] (sk_cons nearL9 (sk_cons nearL10 (sk_cons nearL11 (sk_cons nearL12 (sk_cons nearL13 (sk_cons nearL14 sk_nil)))))) 3 700825 9178366106 99 593 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 700825 9178366106 593 NB (by decide +kernel) rfl (by decide)))

private theorem nearL16 : Good true 2 33239703475 436155582729932 453 NB :=
  (chkN_sound [] sk_nil 2 33239703475 436155582729932 453 NB (by decide +kernel) rfl (by decide))

private theorem nearL17 : Good true 2 33681916825 441945258606878 459 NB :=
  (chkN_sound [] sk_nil 2 33681916825 441945258606878 459 NB (by decide +kernel) rfl (by decide))

private theorem nearL18 : Good true 2 34124130175 447734934483824 465 NB :=
  (chkN_sound [] sk_nil 2 34124130175 447734934483824 465 NB (by decide +kernel) rfl (by decide))

private theorem nearL19 : Good true 2 35892983575 470893637991608 489 NB :=
  (chkN_sound [] sk_nil 2 35892983575 470893637991608 489 NB (by decide +kernel) rfl (by decide))

private theorem nearL20 : Good true 2 36335196925 476683313868554 495 NB :=
  (chkN_sound [] sk_nil 2 36335196925 476683313868554 495 NB (by decide +kernel) rfl (by decide))

private theorem nearL21 : Good true 2 38104050325 499842017376338 519 NB :=
  (chkN_sound [] sk_nil 2 38104050325 499842017376338 519 NB (by decide +kernel) rfl (by decide))

private theorem nearL22 : Good true 2 38546263675 505631693253284 525 NB :=
  (chkN_sound [] sk_nil 2 38546263675 505631693253284 525 NB (by decide +kernel) rfl (by decide))

private theorem nearL23 : Good true 2 39872903725 523000720884122 543 NB :=
  (chkN_sound [] sk_nil 2 39872903725 523000720884122 543 NB (by decide +kernel) rfl (by decide))

private theorem nearL24 : Good true 2 40315117075 528790396761068 549 NB :=
  (chkN_sound [] sk_nil 2 40315117075 528790396761068 549 NB (by decide +kernel) rfl (by decide))

private theorem nearL25 : Good true 2 42083970475 551949100268852 573 NB :=
  (chkN_sound [] sk_nil 2 42083970475 551949100268852 573 NB (by decide +kernel) rfl (by decide))

private theorem nearL26 : Good true 2 42968397175 563528452022744 585 NB :=
  (chkN_sound [] sk_nil 2 42968397175 563528452022744 585 NB (by decide +kernel) rfl (by decide))

private theorem nearL27 : Good true 2 44295037225 580897479653582 603 NB :=
  (chkN_sound [] sk_nil 2 44295037225 580897479653582 603 NB (by decide +kernel) rfl (by decide))

private theorem nearL28 : Good true 2 44737250575 586687155530528 609 NB :=
  (chkN_sound [] sk_nil 2 44737250575 586687155530528 609 NB (by decide +kernel) rfl (by decide))

private theorem nearL29 : Good true 2 45179463925 592476831407474 615 NB :=
  (chkN_sound [] sk_nil 2 45179463925 592476831407474 615 NB (by decide +kernel) rfl (by decide))

private theorem nearL30 : Good true 2 46506103975 609845859038312 633 NB :=
  (chkN_sound [] sk_nil 2 46506103975 609845859038312 633 NB (by decide +kernel) rfl (by decide))

private theorem nearL31 : Good true 2 47390530675 621425210792204 645 NB :=
  (chkN_sound [] sk_nil 2 47390530675 621425210792204 645 NB (by decide +kernel) rfl (by decide))

private theorem nearL32 : Good true 2 48717170725 638794238423042 663 NB :=
  (chkN_sound [] sk_nil 2 48717170725 638794238423042 663 NB (by decide +kernel) rfl (by decide))

private theorem nearL33 : Good true 2 49159384075 644583914299988 669 NB :=
  (chkN_sound [] sk_nil 2 49159384075 644583914299988 669 NB (by decide +kernel) rfl (by decide))

private theorem nearL34 : Good true 2 49601597425 650373590176934 675 NB :=
  (chkN_sound [] sk_nil 2 49601597425 650373590176934 675 NB (by decide +kernel) rfl (by decide))

private theorem nearL35 : Good true 2 50928237475 667742617807772 693 NB :=
  (chkN_sound [] sk_nil 2 50928237475 667742617807772 693 NB (by decide +kernel) rfl (by decide))

private theorem nearL36 : Good true 2 51370450825 673532293684718 699 NB :=
  (chkN_sound [] sk_nil 2 51370450825 673532293684718 699 NB (by decide +kernel) rfl (by decide))

private theorem nearL37 : Good true 2 51812664175 679321969561664 705 NB :=
  (chkN_sound [] sk_nil 2 51812664175 679321969561664 705 NB (by decide +kernel) rfl (by decide))

private theorem nearL38 : Good true 2 53581517575 702480673069448 729 NB :=
  (chkN_sound [] sk_nil 2 53581517575 702480673069448 729 NB (by decide +kernel) rfl (by decide))

private theorem nearL39 : Good true 2 54023730925 708270348946394 735 NB :=
  (chkN_sound [] sk_nil 2 54023730925 708270348946394 735 NB (by decide +kernel) rfl (by decide))

private theorem nearL40 : Good true 2 55350370975 725639376577232 753 NB :=
  (chkN_sound [] sk_nil 2 55350370975 725639376577232 753 NB (by decide +kernel) rfl (by decide))

private theorem nearL41 : Good true 2 58003651075 760377431838908 789 NB :=
  (chkN_sound [] sk_nil 2 58003651075 760377431838908 789 NB (by decide +kernel) rfl (by decide))

private theorem nearL42 : Good true 2 59772504475 783536135346692 813 NB :=
  (chkN_sound [] sk_nil 2 59772504475 783536135346692 813 NB (by decide +kernel) rfl (by decide))

private theorem nearL43 : Good true 2 60214717825 789325811223638 819 NB :=
  (chkN_sound [] sk_nil 2 60214717825 789325811223638 819 NB (by decide +kernel) rfl (by decide))

private theorem nearL44 : Good true 2 60656931175 795115487100584 825 NB :=
  (chkN_sound [] sk_nil 2 60656931175 795115487100584 825 NB (by decide +kernel) rfl (by decide))

private theorem nearL45 : Good true 2 61983571225 812484514731422 843 NB :=
  (chkN_sound [] sk_nil 2 61983571225 812484514731422 843 NB (by decide +kernel) rfl (by decide))

private theorem nearL46 : Good true 2 62867997925 824063866485314 855 NB :=
  (chkN_sound [] sk_nil 2 62867997925 824063866485314 855 NB (by decide +kernel) rfl (by decide))

private theorem nearL47 : Good true 2 64636851325 847222569993098 879 NB :=
  (chkN_sound [] sk_nil 2 64636851325 847222569993098 879 NB (by decide +kernel) rfl (by decide))

private theorem nearL48 : Good true 2 66405704725 870381273500882 903 NB :=
  (chkN_sound [] sk_nil 2 66405704725 870381273500882 903 NB (by decide +kernel) rfl (by decide))

private theorem nearL49 : Good true 2 66847918075 876170949377828 909 NB :=
  (chkN_sound [] sk_nil 2 66847918075 876170949377828 909 NB (by decide +kernel) rfl (by decide))

private theorem nearL50 : Good true 2 67290131425 881960625254774 915 NB :=
  (chkN_sound [] sk_nil 2 67290131425 881960625254774 915 NB (by decide +kernel) rfl (by decide))

private theorem nearL51 : Good true 2 69058984825 905119328762558 939 NB :=
  (chkN_sound [] sk_nil 2 69058984825 905119328762558 939 NB (by decide +kernel) rfl (by decide))

private theorem nearL52 : Good true 2 73038904975 957226411655072 993 NB :=
  (chkN_sound [] sk_nil 2 73038904975 957226411655072 993 NB (by decide +kernel) rfl (by decide))

private theorem nearL53 : Good true 2 73481118325 963016087532018 999 NB :=
  (chkN_sound [] sk_nil 2 73481118325 963016087532018 999 NB (by decide +kernel) rfl (by decide))

private theorem nearL54 : Good true 2 73923331675 968805763408964 1005 NB :=
  (chkN_sound [] sk_nil 2 73923331675 968805763408964 1005 NB (by decide +kernel) rfl (by decide))

private theorem nearL55 : Good true 2 75249971725 986174791039802 1023 NB :=
  (chkN_sound [] sk_nil 2 75249971725 986174791039802 1023 NB (by decide +kernel) rfl (by decide))

private theorem nearL56 : Good true 2 79672105225 1044071549809262 1083 NB :=
  (chkN_sound [] sk_nil 2 79672105225 1044071549809262 1083 NB (by decide +kernel) rfl (by decide))

private theorem nearL57 : Good true 2 80556531925 1055650901563154 1095 NB :=
  (chkN_sound [] sk_nil 2 80556531925 1055650901563154 1095 NB (by decide +kernel) rfl (by decide))

private theorem nearL58 : Good true 2 81883171975 1073019929193992 1113 NB :=
  (chkN_sound [] sk_nil 2 81883171975 1073019929193992 1113 NB (by decide +kernel) rfl (by decide))

private theorem nearL59 : Good true 2 82325385325 1078809605070938 1119 NB :=
  (chkN_sound [] sk_nil 2 82325385325 1078809605070938 1119 NB (by decide +kernel) rfl (by decide))

private theorem nearL60 : Good true 2 82767598675 1084599280947884 1125 NB :=
  (chkN_sound [] sk_nil 2 82767598675 1084599280947884 1125 NB (by decide +kernel) rfl (by decide))

private theorem nearL61 : Good true 2 84978665425 1113547660332614 1155 NB :=
  (chkN_sound [] sk_nil 2 84978665425 1113547660332614 1155 NB (by decide +kernel) rfl (by decide))

private theorem nearL62 : Good true 3 73702225 964945979491 103 NB :=
  (good_split (chkN_sound [(2, 33239703475, 436155582729932, 453), (2, 33681916825, 441945258606878, 459), (2, 34124130175, 447734934483824, 465), (2, 35892983575, 470893637991608, 489), (2, 36335196925, 476683313868554, 495), (2, 38104050325, 499842017376338, 519), (2, 38546263675, 505631693253284, 525), (2, 39872903725, 523000720884122, 543), (2, 40315117075, 528790396761068, 549), (2, 42083970475, 551949100268852, 573)] (sk_cons nearL16 (sk_cons nearL17 (sk_cons nearL18 (sk_cons nearL19 (sk_cons nearL20 (sk_cons nearL21 (sk_cons nearL22 (sk_cons nearL23 (sk_cons nearL24 (sk_cons nearL25 sk_nil)))))))))) 3 73702225 964945979491 103 573 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 42968397175, 563528452022744, 585), (2, 44295037225, 580897479653582, 603), (2, 44737250575, 586687155530528, 609), (2, 45179463925, 592476831407474, 615), (2, 46506103975, 609845859038312, 633), (2, 47390530675, 621425210792204, 645), (2, 48717170725, 638794238423042, 663), (2, 49159384075, 644583914299988, 669), (2, 49601597425, 650373590176934, 675), (2, 50928237475, 667742617807772, 693)] (sk_cons nearL26 (sk_cons nearL27 (sk_cons nearL28 (sk_cons nearL29 (sk_cons nearL30 (sk_cons nearL31 (sk_cons nearL32 (sk_cons nearL33 (sk_cons nearL34 (sk_cons nearL35 sk_nil)))))))))) 3 73702225 964945979491 573 693 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 51370450825, 673532293684718, 699), (2, 51812664175, 679321969561664, 705), (2, 53581517575, 702480673069448, 729), (2, 54023730925, 708270348946394, 735), (2, 55350370975, 725639376577232, 753), (2, 58003651075, 760377431838908, 789), (2, 59772504475, 783536135346692, 813), (2, 60214717825, 789325811223638, 819), (2, 60656931175, 795115487100584, 825), (2, 61983571225, 812484514731422, 843)] (sk_cons nearL36 (sk_cons nearL37 (sk_cons nearL38 (sk_cons nearL39 (sk_cons nearL40 (sk_cons nearL41 (sk_cons nearL42 (sk_cons nearL43 (sk_cons nearL44 (sk_cons nearL45 sk_nil)))))))))) 3 73702225 964945979491 693 843 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 62867997925, 824063866485314, 855), (2, 64636851325, 847222569993098, 879), (2, 66405704725, 870381273500882, 903), (2, 66847918075, 876170949377828, 909), (2, 67290131425, 881960625254774, 915), (2, 69058984825, 905119328762558, 939), (2, 73038904975, 957226411655072, 993), (2, 73481118325, 963016087532018, 999), (2, 73923331675, 968805763408964, 1005), (2, 75249971725, 986174791039802, 1023)] (sk_cons nearL46 (sk_cons nearL47 (sk_cons nearL48 (sk_cons nearL49 (sk_cons nearL50 (sk_cons nearL51 (sk_cons nearL52 (sk_cons nearL53 (sk_cons nearL54 (sk_cons nearL55 sk_nil)))))))))) 3 73702225 964945979491 843 1023 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 79672105225, 1044071549809262, 1083), (2, 80556531925, 1055650901563154, 1095), (2, 81883171975, 1073019929193992, 1113), (2, 82325385325, 1078809605070938, 1119), (2, 82767598675, 1084599280947884, 1125), (2, 84978665425, 1113547660332614, 1155)] (sk_cons nearL56 (sk_cons nearL57 (sk_cons nearL58 (sk_cons nearL59 (sk_cons nearL60 (sk_cons nearL61 sk_nil)))))) 3 73702225 964945979491 1023 1171 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 73702225 964945979491 1171 NB (by decide +kernel) rfl (by decide)))))))

private theorem nearL63 : Good true 2 123271844575 1617446140900616 409 NB :=
  (chkN_sound [] sk_nil 2 123271844575 1617446140900616 409 NB (by decide +kernel) rfl (by decide))

private theorem nearL64 : Good true 2 130648107175 1714108946457128 421 NB :=
  (chkN_sound [] sk_nil 2 130648107175 1714108946457128 421 NB (by decide +kernel) rfl (by decide))

private theorem nearL65 : Good true 2 138238692175 1813576960397384 433 NB :=
  (chkN_sound [] sk_nil 2 138238692175 1813576960397384 433 NB (by decide +kernel) rfl (by decide))

private theorem nearL66 : Good true 2 322227775 4227293189392 435 NB :=
  (chkN_sound [] sk_nil 2 322227775 4227293189392 435 NB (by decide +kernel) rfl (by decide))

private theorem nearL67 : Good true 2 142114355575 1864362920511416 439 NB :=
  (chkN_sound [] sk_nil 2 142114355575 1864362920511416 439 NB (by decide +kernel) rfl (by decide))

private theorem nearL68 : Good true 2 146043599575 1915850182721384 445 NB :=
  (chkN_sound [] sk_nil 2 146043599575 1915850182721384 445 NB (by decide +kernel) rfl (by decide))

private theorem nearL69 : Good true 2 150026424175 1968038747027288 451 NB :=
  (chkN_sound [] sk_nil 2 150026424175 1968038747027288 451 NB (by decide +kernel) rfl (by decide))

private theorem nearL70 : Good true 2 335622925 4402618713376 453 NB :=
  (chkN_sound [] sk_nil 2 335622925 4402618713376 453 NB (by decide +kernel) rfl (by decide))

private theorem nearL71 : Good true 2 340087975 4461060554704 459 NB :=
  (chkN_sound [] sk_nil 2 340087975 4461060554704 459 NB (by decide +kernel) rfl (by decide))

private theorem nearL72 : Good true 2 158152815175 2074519781926904 463 NB :=
  (chkN_sound [] sk_nil 2 158152815175 2074519781926904 463 NB (by decide +kernel) rfl (by decide))

private theorem nearL73 : Good true 2 362413225 4753269761344 489 NB :=
  (chkN_sound [] sk_nil 2 362413225 4753269761344 489 NB (by decide +kernel) rfl (by decide))

private theorem nearL74 : Good true 2 179406453175 2352995155854824 493 NB :=
  (chkN_sound [] sk_nil 2 179406453175 2352995155854824 493 NB (by decide +kernel) rfl (by decide))

private theorem nearL75 : Good true 2 366878275 4811711602672 495 NB :=
  (chkN_sound [] sk_nil 2 366878275 4811711602672 495 NB (by decide +kernel) rfl (by decide))

private theorem nearL76 : Good true 2 188282972575 2469294420097544 505 NB :=
  (chkN_sound [] sk_nil 2 188282972575 2469294420097544 505 NB (by decide +kernel) rfl (by decide))

private theorem nearL77 : Good true 2 192801603175 2528496005362808 511 NB :=
  (chkN_sound [] sk_nil 2 192801603175 2528496005362808 511 NB (by decide +kernel) rfl (by decide))

private theorem nearL78 : Good true 2 384738475 5045478967984 519 NB :=
  (chkN_sound [] sk_nil 2 384738475 5045478967984 519 NB (by decide +kernel) rfl (by decide))

private theorem nearL79 : Good true 2 201999606175 2649003082181144 523 NB :=
  (chkN_sound [] sk_nil 2 201999606175 2649003082181144 523 NB (by decide +kernel) rfl (by decide))

private theorem nearL80 : Good true 2 389203525 5103920809312 525 NB :=
  (chkN_sound [] sk_nil 2 389203525 5103920809312 525 NB (by decide +kernel) rfl (by decide))

private theorem nearL81 : Good true 2 402598675 5279246333296 543 NB :=
  (chkN_sound [] sk_nil 2 402598675 5279246333296 543 NB (by decide +kernel) rfl (by decide))

private theorem nearL82 : Good true 2 407063725 5337688174624 549 NB :=
  (chkN_sound [] sk_nil 2 407063725 5337688174624 549 NB (by decide +kernel) rfl (by decide))

private theorem nearL83 : Good true 2 451714225 5922106587904 609 NB :=
  (chkN_sound [] sk_nil 2 451714225 5922106587904 609 NB (by decide +kernel) rfl (by decide))

private theorem nearL84 : Good true 3 744175 9740306888 105 NB :=
  (good_split (chkN_sound [(2, 123271844575, 1617446140900616, 409), (2, 130648107175, 1714108946457128, 421), (2, 138238692175, 1813576960397384, 433), (2, 322227775, 4227293189392, 435), (2, 142114355575, 1864362920511416, 439), (2, 146043599575, 1915850182721384, 445), (2, 150026424175, 1968038747027288, 451), (2, 335622925, 4402618713376, 453), (2, 340087975, 4461060554704, 459), (2, 158152815175, 2074519781926904, 463)] (sk_cons nearL63 (sk_cons nearL64 (sk_cons nearL65 (sk_cons nearL66 (sk_cons nearL67 (sk_cons nearL68 (sk_cons nearL69 (sk_cons nearL70 (sk_cons nearL71 (sk_cons nearL72 sk_nil)))))))))) 3 744175 9740306888 105 463 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 362413225, 4753269761344, 489), (2, 179406453175, 2352995155854824, 493), (2, 366878275, 4811711602672, 495), (2, 188282972575, 2469294420097544, 505), (2, 192801603175, 2528496005362808, 511), (2, 384738475, 5045478967984, 519), (2, 201999606175, 2649003082181144, 523), (2, 389203525, 5103920809312, 525), (2, 402598675, 5279246333296, 543), (2, 407063725, 5337688174624, 549)] (sk_cons nearL73 (sk_cons nearL74 (sk_cons nearL75 (sk_cons nearL76 (sk_cons nearL77 (sk_cons nearL78 (sk_cons nearL79 (sk_cons nearL80 (sk_cons nearL81 (sk_cons nearL82 sk_nil)))))))))) 3 744175 9740306888 463 549 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 451714225, 5922106587904, 609)] (sk_cons nearL83 sk_nil) 3 744175 9740306888 549 615 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 744175 9740306888 615 NB (by decide +kernel) rfl (by decide)))))

private theorem nearL85 : Good true 2 29861568025 391825760260298 363 NB :=
  (chkN_sound [] sk_nil 2 29861568025 391825760260298 363 NB (by decide +kernel) rfl (by decide))

private theorem nearL86 : Good true 2 30357882175 398320109877872 369 NB :=
  (chkN_sound [] sk_nil 2 30357882175 398320109877872 369 NB (by decide +kernel) rfl (by decide))

private theorem nearL87 : Good true 2 32343138775 424297508348168 393 NB :=
  (chkN_sound [] sk_nil 2 32343138775 424297508348168 393 NB (by decide +kernel) rfl (by decide))

private theorem nearL88 : Good true 2 32839452925 430791857965742 399 NB :=
  (chkN_sound [] sk_nil 2 32839452925 430791857965742 399 NB (by decide +kernel) rfl (by decide))

private theorem nearL89 : Good true 2 34824709525 456769256436038 423 NB :=
  (chkN_sound [] sk_nil 2 34824709525 456769256436038 423 NB (by decide +kernel) rfl (by decide))

private theorem nearL90 : Good true 2 35817337825 469757955671186 435 NB :=
  (chkN_sound [] sk_nil 2 35817337825 469757955671186 435 NB (by decide +kernel) rfl (by decide))

private theorem nearL91 : Good true 2 37306280275 489241004523908 453 NB :=
  (chkN_sound [] sk_nil 2 37306280275 489241004523908 453 NB (by decide +kernel) rfl (by decide))

private theorem nearL92 : Good true 2 37802594425 495735354141482 459 NB :=
  (chkN_sound [] sk_nil 2 37802594425 495735354141482 459 NB (by decide +kernel) rfl (by decide))

private theorem nearL93 : Good true 2 38298908575 502229703759056 465 NB :=
  (chkN_sound [] sk_nil 2 38298908575 502229703759056 465 NB (by decide +kernel) rfl (by decide))

private theorem nearL94 : Good true 2 40284165175 528207102229352 489 NB :=
  (chkN_sound [] sk_nil 2 40284165175 528207102229352 489 NB (by decide +kernel) rfl (by decide))

private theorem nearL95 : Good true 2 40780479325 534701451846926 495 NB :=
  (chkN_sound [] sk_nil 2 40780479325 534701451846926 495 NB (by decide +kernel) rfl (by decide))

private theorem nearL96 : Good true 2 42765735925 560678850317222 519 NB :=
  (chkN_sound [] sk_nil 2 42765735925 560678850317222 519 NB (by decide +kernel) rfl (by decide))

private theorem nearL97 : Good true 2 43262050075 567173199934796 525 NB :=
  (good_split (chkN_sound [] sk_nil 2 43262050075 567173199934796 525 1875 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 43262050075 567173199934796 1875 NB (by decide +kernel) rfl (by decide)))

private theorem nearL98 : Good true 2 44750992525 586656248787518 543 NB :=
  (chkN_sound [] sk_nil 2 44750992525 586656248787518 543 NB (by decide +kernel) rfl (by decide))

private theorem nearL99 : Good true 2 45247306675 593150598405092 549 NB :=
  (chkN_sound [] sk_nil 2 45247306675 593150598405092 549 NB (by decide +kernel) rfl (by decide))

private theorem nearL100 : Good true 2 47232563275 619127996875388 573 NB :=
  (chkN_sound [] sk_nil 2 47232563275 619127996875388 573 NB (by decide +kernel) rfl (by decide))

private theorem nearL101 : Good true 2 48225191575 632116696110536 585 NB :=
  (chkN_sound [] sk_nil 2 48225191575 632116696110536 585 NB (by decide +kernel) rfl (by decide))

private theorem nearL102 : Good true 2 49714134025 651599744963258 603 NB :=
  (chkN_sound [] sk_nil 2 49714134025 651599744963258 603 NB (by decide +kernel) rfl (by decide))

private theorem nearL103 : Good true 2 50210448175 658094094580832 609 NB :=
  (chkN_sound [] sk_nil 2 50210448175 658094094580832 609 NB (by decide +kernel) rfl (by decide))

private theorem nearL104 : Good true 2 50706762325 664588444198406 615 NB :=
  (chkN_sound [] sk_nil 2 50706762325 664588444198406 615 NB (by decide +kernel) rfl (by decide))

private theorem nearL105 : Good true 2 52195704775 684071493051128 633 NB :=
  (chkN_sound [] sk_nil 2 52195704775 684071493051128 633 NB (by decide +kernel) rfl (by decide))

private theorem nearL106 : Good true 2 53188333075 697060192286276 645 NB :=
  (chkN_sound [] sk_nil 2 53188333075 697060192286276 645 NB (by decide +kernel) rfl (by decide))

private theorem nearL107 : Good true 2 54677275525 716543241138998 663 NB :=
  (chkN_sound [] sk_nil 2 54677275525 716543241138998 663 NB (by decide +kernel) rfl (by decide))

private theorem nearL108 : Good true 2 55173589675 723037590756572 669 NB :=
  (chkN_sound [] sk_nil 2 55173589675 723037590756572 669 NB (by decide +kernel) rfl (by decide))

private theorem nearL109 : Good true 2 55669903825 729531940374146 675 NB :=
  (chkN_sound [] sk_nil 2 55669903825 729531940374146 675 NB (by decide +kernel) rfl (by decide))

private theorem nearL110 : Good true 2 57158846275 749014989226868 693 NB :=
  (chkN_sound [] sk_nil 2 57158846275 749014989226868 693 NB (by decide +kernel) rfl (by decide))

private theorem nearL111 : Good true 2 57655160425 755509338844442 699 NB :=
  (chkN_sound [] sk_nil 2 57655160425 755509338844442 699 NB (by decide +kernel) rfl (by decide))

private theorem nearL112 : Good true 2 58151474575 762003688462016 705 NB :=
  (chkN_sound [] sk_nil 2 58151474575 762003688462016 705 NB (by decide +kernel) rfl (by decide))

private theorem nearL113 : Good true 2 60136731175 787981086932312 729 NB :=
  (chkN_sound [] sk_nil 2 60136731175 787981086932312 729 NB (by decide +kernel) rfl (by decide))

private theorem nearL114 : Good true 2 60633045325 794475436549886 735 NB :=
  (chkN_sound [] sk_nil 2 60633045325 794475436549886 735 NB (by decide +kernel) rfl (by decide))

private theorem nearL115 : Good true 2 62121987775 813958485402608 753 NB :=
  (chkN_sound [] sk_nil 2 62121987775 813958485402608 753 NB (by decide +kernel) rfl (by decide))

private theorem nearL116 : Good true 2 67581443425 885396331195922 819 NB :=
  (chkN_sound [] sk_nil 2 67581443425 885396331195922 819 NB (by decide +kernel) rfl (by decide))

private theorem nearL117 : Good true 2 68077757575 891890680813496 825 NB :=
  (chkN_sound [] sk_nil 2 68077757575 891890680813496 825 NB (by decide +kernel) rfl (by decide))

private theorem nearL118 : Good true 2 69566700025 911373729666218 843 NB :=
  (chkN_sound [] sk_nil 2 69566700025 911373729666218 843 NB (by decide +kernel) rfl (by decide))

private theorem nearL119 : Good true 2 70559328325 924362428901366 855 NB :=
  (chkN_sound [] sk_nil 2 70559328325 924362428901366 855 NB (by decide +kernel) rfl (by decide))

private theorem nearL120 : Good true 2 72544584925 950339827371662 879 NB :=
  (chkN_sound [] sk_nil 2 72544584925 950339827371662 879 NB (by decide +kernel) rfl (by decide))

private theorem nearL121 : Good true 2 74529841525 976317225841958 903 NB :=
  (chkN_sound [] sk_nil 2 74529841525 976317225841958 903 NB (by decide +kernel) rfl (by decide))

private theorem nearL122 : Good true 2 75026155675 982811575459532 909 NB :=
  (chkN_sound [] sk_nil 2 75026155675 982811575459532 909 NB (by decide +kernel) rfl (by decide))

private theorem nearL123 : Good true 2 75522469825 989305925077106 915 NB :=
  (chkN_sound [] sk_nil 2 75522469825 989305925077106 915 NB (by decide +kernel) rfl (by decide))

private theorem nearL124 : Good true 2 77507726425 1015283323547402 939 NB :=
  (chkN_sound [] sk_nil 2 77507726425 1015283323547402 939 NB (by decide +kernel) rfl (by decide))

private theorem nearL125 : Good true 3 82719025 1082391602929 109 NB :=
  (good_split (chkN_sound [(2, 29861568025, 391825760260298, 363), (2, 30357882175, 398320109877872, 369), (2, 32343138775, 424297508348168, 393), (2, 32839452925, 430791857965742, 399), (2, 34824709525, 456769256436038, 423), (2, 35817337825, 469757955671186, 435), (2, 37306280275, 489241004523908, 453), (2, 37802594425, 495735354141482, 459), (2, 38298908575, 502229703759056, 465), (2, 40284165175, 528207102229352, 489)] (sk_cons nearL85 (sk_cons nearL86 (sk_cons nearL87 (sk_cons nearL88 (sk_cons nearL89 (sk_cons nearL90 (sk_cons nearL91 (sk_cons nearL92 (sk_cons nearL93 (sk_cons nearL94 sk_nil)))))))))) 3 82719025 1082391602929 109 489 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 40780479325, 534701451846926, 495), (2, 42765735925, 560678850317222, 519), (2, 43262050075, 567173199934796, 525), (2, 44750992525, 586656248787518, 543), (2, 45247306675, 593150598405092, 549), (2, 47232563275, 619127996875388, 573), (2, 48225191575, 632116696110536, 585), (2, 49714134025, 651599744963258, 603), (2, 50210448175, 658094094580832, 609), (2, 50706762325, 664588444198406, 615)] (sk_cons nearL95 (sk_cons nearL96 (sk_cons nearL97 (sk_cons nearL98 (sk_cons nearL99 (sk_cons nearL100 (sk_cons nearL101 (sk_cons nearL102 (sk_cons nearL103 (sk_cons nearL104 sk_nil)))))))))) 3 82719025 1082391602929 489 615 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 52195704775, 684071493051128, 633), (2, 53188333075, 697060192286276, 645), (2, 54677275525, 716543241138998, 663), (2, 55173589675, 723037590756572, 669), (2, 55669903825, 729531940374146, 675), (2, 57158846275, 749014989226868, 693), (2, 57655160425, 755509338844442, 699), (2, 58151474575, 762003688462016, 705), (2, 60136731175, 787981086932312, 729), (2, 60633045325, 794475436549886, 735)] (sk_cons nearL105 (sk_cons nearL106 (sk_cons nearL107 (sk_cons nearL108 (sk_cons nearL109 (sk_cons nearL110 (sk_cons nearL111 (sk_cons nearL112 (sk_cons nearL113 (sk_cons nearL114 sk_nil)))))))))) 3 82719025 1082391602929 615 735 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 62121987775, 813958485402608, 753), (2, 67581443425, 885396331195922, 819), (2, 68077757575, 891890680813496, 825), (2, 69566700025, 911373729666218, 843), (2, 70559328325, 924362428901366, 855), (2, 72544584925, 950339827371662, 879), (2, 74529841525, 976317225841958, 903), (2, 75026155675, 982811575459532, 909), (2, 75522469825, 989305925077106, 915), (2, 77507726425, 1015283323547402, 939)] (sk_cons nearL115 (sk_cons nearL116 (sk_cons nearL117 (sk_cons nearL118 (sk_cons nearL119 (sk_cons nearL120 (sk_cons nearL121 (sk_cons nearL122 (sk_cons nearL123 (sk_cons nearL124 sk_nil)))))))))) 3 82719025 1082391602929 735 939 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 82719025 1082391602929 939 NB (by decide +kernel) rfl (by decide))))))

private theorem nearL126 : Good true 2 28876135825 378866281945814 315 NB :=
  (chkN_sound [] sk_nil 2 28876135825 378866281945814 315 NB (by decide +kernel) rfl (by decide))

private theorem nearL127 : Good true 2 30536744275 400584731229332 333 NB :=
  (chkN_sound [] sk_nil 2 30536744275 400584731229332 333 NB (by decide +kernel) rfl (by decide))

private theorem nearL128 : Good true 2 31090280425 407824214323838 339 NB :=
  (chkN_sound [] sk_nil 2 31090280425 407824214323838 339 NB (by decide +kernel) rfl (by decide))

private theorem nearL129 : Good true 2 33304425025 436782146701862 363 NB :=
  (good_split (chkN_sound [] sk_nil 2 33304425025 436782146701862 363 2133 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 33304425025 436782146701862 2133 NB (by decide +kernel) rfl (by decide)))

private theorem nearL130 : Good true 2 33857961175 444021629796368 369 NB :=
  (good_split (chkN_sound [] sk_nil 2 33857961175 444021629796368 369 2069 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 33857961175 444021629796368 2069 NB (by decide +kernel) rfl (by decide)))

private theorem nearL131 : Good true 2 36072105775 472979562174392 393 NB :=
  (good_split (chkN_sound [] sk_nil 2 36072105775 472979562174392 393 1913 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 36072105775 472979562174392 1913 NB (by decide +kernel) rfl (by decide)))

private theorem nearL132 : Good true 2 36625641925 480219045268898 399 NB :=
  (good_split (chkN_sound [] sk_nil 2 36625641925 480219045268898 399 1871 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 36625641925 480219045268898 1871 NB (by decide +kernel) rfl (by decide)))

private theorem nearL133 : Good true 2 38839786525 509176977646922 423 NB :=
  (good_split (chkN_sound [] sk_nil 2 38839786525 509176977646922 423 1787 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 38839786525 509176977646922 1787 NB (by decide +kernel) rfl (by decide)))

private theorem nearL134 : Good true 2 39946858825 523655943835934 435 NB :=
  (good_split (chkN_sound [] sk_nil 2 39946858825 523655943835934 435 1755 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 39946858825 523655943835934 1755 NB (by decide +kernel) rfl (by decide)))

private theorem nearL135 : Good true 2 42161003425 552613876213958 459 NB :=
  (good_split (chkN_sound [] sk_nil 2 42161003425 552613876213958 459 1743 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 42161003425 552613876213958 1743 NB (by decide +kernel) rfl (by decide)))

private theorem nearL136 : Good true 2 42714539575 559853359308464 465 NB :=
  (chkN_sound [] sk_nil 2 42714539575 559853359308464 465 NB (by decide +kernel) rfl (by decide))

private theorem nearL137 : Good true 2 44928684175 588811291686488 489 NB :=
  (chkN_sound [] sk_nil 2 44928684175 588811291686488 489 NB (by decide +kernel) rfl (by decide))

private theorem nearL138 : Good true 2 45482220325 596050774780994 495 NB :=
  (chkN_sound [] sk_nil 2 45482220325 596050774780994 495 NB (by decide +kernel) rfl (by decide))

private theorem nearL139 : Good true 2 47696364925 625008707159018 519 NB :=
  (chkN_sound [] sk_nil 2 47696364925 625008707159018 519 NB (by decide +kernel) rfl (by decide))

private theorem nearL140 : Good true 2 48249901075 632248190253524 525 NB :=
  (chkN_sound [] sk_nil 2 48249901075 632248190253524 525 NB (by decide +kernel) rfl (by decide))

private theorem nearL141 : Good true 2 49910509525 653966639537042 543 NB :=
  (chkN_sound [] sk_nil 2 49910509525 653966639537042 543 NB (by decide +kernel) rfl (by decide))

private theorem nearL142 : Good true 2 50464045675 661206122631548 549 NB :=
  (chkN_sound [] sk_nil 2 50464045675 661206122631548 549 NB (by decide +kernel) rfl (by decide))

private theorem nearL143 : Good true 2 52678190275 690164055009572 573 NB :=
  (chkN_sound [] sk_nil 2 52678190275 690164055009572 573 NB (by decide +kernel) rfl (by decide))

private theorem nearL144 : Good true 2 53785262575 704643021198584 585 NB :=
  (chkN_sound [] sk_nil 2 53785262575 704643021198584 585 NB (by decide +kernel) rfl (by decide))

private theorem nearL145 : Good true 2 55445871025 726361470482102 603 NB :=
  (chkN_sound [] sk_nil 2 55445871025 726361470482102 603 NB (by decide +kernel) rfl (by decide))

private theorem nearL146 : Good true 2 55999407175 733600953576608 609 NB :=
  (chkN_sound [] sk_nil 2 55999407175 733600953576608 609 NB (by decide +kernel) rfl (by decide))

private theorem nearL147 : Good true 2 56552943325 740840436671114 615 NB :=
  (chkN_sound [] sk_nil 2 56552943325 740840436671114 615 NB (by decide +kernel) rfl (by decide))

private theorem nearL148 : Good true 2 60981232525 798756301427162 663 NB :=
  (chkN_sound [] sk_nil 2 60981232525 798756301427162 663 NB (by decide +kernel) rfl (by decide))

private theorem nearL149 : Good true 2 61534768675 805995784521668 669 NB :=
  (chkN_sound [] sk_nil 2 61534768675 805995784521668 669 NB (by decide +kernel) rfl (by decide))

private theorem nearL150 : Good true 2 62088304825 813235267616174 675 NB :=
  (chkN_sound [] sk_nil 2 62088304825 813235267616174 675 NB (by decide +kernel) rfl (by decide))

private theorem nearL151 : Good true 2 63748913275 834953716899692 693 NB :=
  (chkN_sound [] sk_nil 2 63748913275 834953716899692 693 NB (by decide +kernel) rfl (by decide))

private theorem nearL152 : Good true 2 64302449425 842193199994198 699 NB :=
  (chkN_sound [] sk_nil 2 64302449425 842193199994198 699 NB (by decide +kernel) rfl (by decide))

private theorem nearL153 : Good true 2 64855985575 849432683088704 705 NB :=
  (chkN_sound [] sk_nil 2 64855985575 849432683088704 705 NB (by decide +kernel) rfl (by decide))

private theorem nearL154 : Good true 2 67070130175 878390615466728 729 NB :=
  (chkN_sound [] sk_nil 2 67070130175 878390615466728 729 NB (by decide +kernel) rfl (by decide))

private theorem nearL155 : Good true 2 67623666325 885630098561234 735 NB :=
  (chkN_sound [] sk_nil 2 67623666325 885630098561234 735 NB (by decide +kernel) rfl (by decide))

private theorem nearL156 : Good true 2 80908533925 1059377692829378 879 NB :=
  (chkN_sound [] sk_nil 2 80908533925 1059377692829378 879 NB (by decide +kernel) rfl (by decide))

private theorem nearL157 : Good true 3 92256025 1206580515751 115 NB :=
  (good_split (chkN_sound [(2, 28876135825, 378866281945814, 315), (2, 30536744275, 400584731229332, 333), (2, 31090280425, 407824214323838, 339), (2, 33304425025, 436782146701862, 363), (2, 33857961175, 444021629796368, 369), (2, 36072105775, 472979562174392, 393), (2, 36625641925, 480219045268898, 399), (2, 38839786525, 509176977646922, 423), (2, 39946858825, 523655943835934, 435), (2, 42161003425, 552613876213958, 459)] (sk_cons nearL126 (sk_cons nearL127 (sk_cons nearL128 (sk_cons nearL129 (sk_cons nearL130 (sk_cons nearL131 (sk_cons nearL132 (sk_cons nearL133 (sk_cons nearL134 (sk_cons nearL135 sk_nil)))))))))) 3 92256025 1206580515751 115 459 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 42714539575, 559853359308464, 465), (2, 44928684175, 588811291686488, 489), (2, 45482220325, 596050774780994, 495), (2, 47696364925, 625008707159018, 519), (2, 48249901075, 632248190253524, 525), (2, 49910509525, 653966639537042, 543), (2, 50464045675, 661206122631548, 549), (2, 52678190275, 690164055009572, 573), (2, 53785262575, 704643021198584, 585), (2, 55445871025, 726361470482102, 603)] (sk_cons nearL136 (sk_cons nearL137 (sk_cons nearL138 (sk_cons nearL139 (sk_cons nearL140 (sk_cons nearL141 (sk_cons nearL142 (sk_cons nearL143 (sk_cons nearL144 (sk_cons nearL145 sk_nil)))))))))) 3 92256025 1206580515751 459 603 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 55999407175, 733600953576608, 609), (2, 56552943325, 740840436671114, 615), (2, 60981232525, 798756301427162, 663), (2, 61534768675, 805995784521668, 669), (2, 62088304825, 813235267616174, 675), (2, 63748913275, 834953716899692, 693), (2, 64302449425, 842193199994198, 699), (2, 64855985575, 849432683088704, 705), (2, 67070130175, 878390615466728, 729), (2, 67623666325, 885630098561234, 735)] (sk_cons nearL146 (sk_cons nearL147 (sk_cons nearL148 (sk_cons nearL149 (sk_cons nearL150 (sk_cons nearL151 (sk_cons nearL152 (sk_cons nearL153 (sk_cons nearL154 (sk_cons nearL155 sk_nil)))))))))) 3 92256025 1206580515751 603 735 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 80908533925, 1059377692829378, 879)] (sk_cons nearL156 sk_nil) 3 92256025 1206580515751 735 NB (by decide +kernel) rfl (by decide)))))

private theorem nearL158 : Good true 2 57741687025 757632351118838 259 NB :=
  (chkN_sound [] sk_nil 2 57741687025 757632351118838 259 NB (by decide +kernel) rfl (by decide))

private theorem nearL159 : Good true 2 60469269025 793350431104322 265 NB :=
  (chkN_sound [] sk_nil 2 60469269025 793350431104322 265 NB (by decide +kernel) rfl (by decide))

private theorem nearL160 : Good true 2 63259795225 829891192394654 271 NB :=
  (chkN_sound [] sk_nil 2 63259795225 829891192394654 271 NB (by decide +kernel) rfl (by decide))

private theorem nearL161 : Good true 2 69029680225 905440758889862 283 NB :=
  (chkN_sound [] sk_nil 2 69029680225 905440758889862 283 NB (by decide +kernel) rfl (by decide))

private theorem nearL162 : Good true 2 75051342025 984281050604462 295 NB :=
  (chkN_sound [] sk_nil 2 75051342025 984281050604462 295 NB (by decide +kernel) rfl (by decide))

private theorem nearL163 : Good true 2 84555916225 1108711597962722 313 NB :=
  (chkN_sound [] sk_nil 2 84555916225 1108711597962722 313 NB (by decide +kernel) rfl (by decide))

private theorem nearL164 : Good true 2 273632425 3587804579476 315 NB :=
  (chkN_sound [] sk_nil 2 273632425 3587804579476 315 NB (by decide +kernel) rfl (by decide))

private theorem nearL165 : Good true 2 87849996025 1151833809691838 319 NB :=
  (chkN_sound [] sk_nil 2 87849996025 1151833809691838 319 NB (by decide +kernel) rfl (by decide))

private theorem nearL166 : Good true 2 91207020025 1195778702725802 325 NB :=
  (chkN_sound [] sk_nil 2 91207020025 1195778702725802 325 NB (by decide +kernel) rfl (by decide))

private theorem nearL167 : Good true 2 289368475 3793474905688 333 NB :=
  (chkN_sound [] sk_nil 2 289368475 3793474905688 333 NB (by decide +kernel) rfl (by decide))

private theorem nearL168 : Good true 2 105264558025 1379785087910138 349 NB :=
  (chkN_sound [] sk_nil 2 105264558025 1379785087910138 349 NB (by decide +kernel) rfl (by decide))

private theorem nearL169 : Good true 2 108936303025 1427843387468342 355 NB :=
  (chkN_sound [] sk_nil 2 108936303025 1427843387468342 355 NB (by decide +kernel) rfl (by decide))

private theorem nearL170 : Good true 2 112670992225 1476724368331394 361 NB :=
  (chkN_sound [] sk_nil 2 112670992225 1476724368331394 361 NB (by decide +kernel) rfl (by decide))

private theorem nearL171 : Good true 2 128239191025 1680475104832082 385 NB :=
  (chkN_sound [] sk_nil 2 128239191025 1680475104832082 385 NB (by decide +kernel) rfl (by decide))

private theorem nearL172 : Good true 2 132288601225 1733469492219374 391 NB :=
  (chkN_sound [] sk_nil 2 132288601225 1733469492219374 391 NB (by decide +kernel) rfl (by decide))

private theorem nearL173 : Good true 2 347067325 4547599435132 399 NB :=
  (chkN_sound [] sk_nil 2 347067325 4547599435132 399 NB (by decide +kernel) rfl (by decide))

private theorem nearL174 : Good true 2 140576254225 1841926310908502 403 NB :=
  (chkN_sound [] sk_nil 2 140576254225 1841926310908502 403 NB (by decide +kernel) rfl (by decide))

private theorem nearL175 : Good true 2 144814497025 1897388742210338 409 NB :=
  (chkN_sound [] sk_nil 2 144814497025 1897388742210338 409 NB (by decide +kernel) rfl (by decide))

private theorem nearL176 : Good true 2 153479815225 2010781648728554 421 NB :=
  (chkN_sound [] sk_nil 2 153479815225 2010781648728554 421 NB (by decide +kernel) rfl (by decide))

private theorem nearL177 : Good true 2 368048725 4821826536748 423 NB :=
  (chkN_sound [] sk_nil 2 368048725 4821826536748 423 NB (by decide +kernel) rfl (by decide))

private theorem nearL178 : Good true 2 166949874025 2187041118292238 439 NB :=
  (chkN_sound [] sk_nil 2 166949874025 2187041118292238 439 NB (by decide +kernel) rfl (by decide))

private theorem nearL179 : Good true 2 171565782025 2247439637423162 445 NB :=
  (chkN_sound [] sk_nil 2 171565782025 2247439637423162 445 NB (by decide +kernel) rfl (by decide))

private theorem nearL180 : Good true 2 176244634225 2308660837858934 451 NB :=
  (chkN_sound [] sk_nil 2 176244634225 2308660837858934 451 NB (by decide +kernel) rfl (by decide))

private theorem nearL181 : Good true 2 394275475 5164610413768 453 NB :=
  (chkN_sound [] sk_nil 2 394275475 5164610413768 453 NB (by decide +kernel) rfl (by decide))

private theorem nearL182 : Good true 2 399520825 5233167189172 459 NB :=
  (chkN_sound [] sk_nil 2 399520825 5233167189172 459 NB (by decide +kernel) rfl (by decide))

private theorem nearL183 : Good true 2 185791171225 2433571282645022 463 NB :=
  (chkN_sound [] sk_nil 2 185791171225 2433571282645022 463 NB (by decide +kernel) rfl (by decide))

private theorem nearL184 : Good true 2 404766175 5301723964576 465 NB :=
  (chkN_sound [] sk_nil 2 404766175 5301723964576 465 NB (by decide +kernel) rfl (by decide))

private theorem nearL185 : Good true 2 190658856025 2497260526995338 469 NB :=
  (chkN_sound [] sk_nil 2 190658856025 2497260526995338 469 NB (by decide +kernel) rfl (by decide))

private theorem nearL186 : Good true 2 195589485025 2561772452650502 475 NB :=
  (chkN_sound [] sk_nil 2 195589485025 2561772452650502 475 NB (by decide +kernel) rfl (by decide))

private theorem nearL187 : Good true 2 200583058225 2627107059610514 481 NB :=
  (chkN_sound [] sk_nil 2 200583058225 2627107059610514 481 NB (by decide +kernel) rfl (by decide))

private theorem nearL188 : Good true 2 221186793025 2896672300499042 505 NB :=
  (chkN_sound [] sk_nil 2 221186793025 2896672300499042 505 NB (by decide +kernel) rfl (by decide))

private theorem nearL189 : Good true 2 226495087225 2966120313983294 511 NB :=
  (chkN_sound [] sk_nil 2 226495087225 2966120313983294 511 NB (by decide +kernel) rfl (by decide))

private theorem nearL190 : Good true 2 451974325 5918734943212 519 NB :=
  (chkN_sound [] sk_nil 2 451974325 5918734943212 519 NB (by decide +kernel) rfl (by decide))

private theorem nearL191 : Good true 2 237300508225 3107484384866342 523 NB :=
  (chkN_sound [] sk_nil 2 237300508225 3107484384866342 523 NB (by decide +kernel) rfl (by decide))

private theorem nearL192 : Good true 2 457219675 5987291718616 525 NB :=
  (chkN_sound [] sk_nil 2 457219675 5987291718616 525 NB (by decide +kernel) rfl (by decide))

private theorem nearL193 : Good true 2 472955725 6192962044828 543 NB :=
  (chkN_sound [] sk_nil 2 472955725 6192962044828 543 NB (by decide +kernel) rfl (by decide))

private theorem nearL194 : Good true 2 478201075 6261518820232 549 NB :=
  (chkN_sound [] sk_nil 2 478201075 6261518820232 549 NB (by decide +kernel) rfl (by decide))

private theorem nearL195 : Good true 2 265415584225 3475291484908802 553 NB :=
  (chkN_sound [] sk_nil 2 265415584225 3475291484908802 553 NB (by decide +kernel) rfl (by decide))

private theorem nearL196 : Good true 2 271227432025 3551320948831838 559 NB :=
  (chkN_sound [] sk_nil 2 271227432025 3551320948831838 559 NB (by decide +kernel) rfl (by decide))

private theorem nearL197 : Good true 2 277102224025 3628173094059722 565 NB :=
  (chkN_sound [] sk_nil 2 277102224025 3628173094059722 565 NB (by decide +kernel) rfl (by decide))

private theorem nearL198 : Good true 2 345879253225 4527843657686414 631 NB :=
  (chkN_sound [] sk_nil 2 345879253225 4527843657686414 631 NB (by decide +kernel) rfl (by decide))

private theorem nearL199 : Good true 3 874225 11426129234 123 NB :=
  (good_split (chkN_sound [(2, 57741687025, 757632351118838, 259), (2, 60469269025, 793350431104322, 265), (2, 63259795225, 829891192394654, 271), (2, 69029680225, 905440758889862, 283), (2, 75051342025, 984281050604462, 295), (2, 84555916225, 1108711597962722, 313), (2, 273632425, 3587804579476, 315), (2, 87849996025, 1151833809691838, 319), (2, 91207020025, 1195778702725802, 325), (2, 289368475, 3793474905688, 333)] (sk_cons nearL158 (sk_cons nearL159 (sk_cons nearL160 (sk_cons nearL161 (sk_cons nearL162 (sk_cons nearL163 (sk_cons nearL164 (sk_cons nearL165 (sk_cons nearL166 (sk_cons nearL167 sk_nil)))))))))) 3 874225 11426129234 123 333 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 105264558025, 1379785087910138, 349), (2, 108936303025, 1427843387468342, 355), (2, 112670992225, 1476724368331394, 361), (2, 128239191025, 1680475104832082, 385), (2, 132288601225, 1733469492219374, 391), (2, 347067325, 4547599435132, 399), (2, 140576254225, 1841926310908502, 403), (2, 144814497025, 1897388742210338, 409), (2, 153479815225, 2010781648728554, 421), (2, 368048725, 4821826536748, 423)] (sk_cons nearL168 (sk_cons nearL169 (sk_cons nearL170 (sk_cons nearL171 (sk_cons nearL172 (sk_cons nearL173 (sk_cons nearL174 (sk_cons nearL175 (sk_cons nearL176 (sk_cons nearL177 sk_nil)))))))))) 3 874225 11426129234 333 423 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 166949874025, 2187041118292238, 439), (2, 171565782025, 2247439637423162, 445), (2, 176244634225, 2308660837858934, 451), (2, 394275475, 5164610413768, 453), (2, 399520825, 5233167189172, 459), (2, 185791171225, 2433571282645022, 463), (2, 404766175, 5301723964576, 465), (2, 190658856025, 2497260526995338, 469), (2, 195589485025, 2561772452650502, 475), (2, 200583058225, 2627107059610514, 481)] (sk_cons nearL178 (sk_cons nearL179 (sk_cons nearL180 (sk_cons nearL181 (sk_cons nearL182 (sk_cons nearL183 (sk_cons nearL184 (sk_cons nearL185 (sk_cons nearL186 (sk_cons nearL187 sk_nil)))))))))) 3 874225 11426129234 423 481 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 221186793025, 2896672300499042, 505), (2, 226495087225, 2966120313983294, 511), (2, 451974325, 5918734943212, 519), (2, 237300508225, 3107484384866342, 523), (2, 457219675, 5987291718616, 525), (2, 472955725, 6192962044828, 543), (2, 478201075, 6261518820232, 549), (2, 265415584225, 3475291484908802, 553), (2, 271227432025, 3551320948831838, 559), (2, 277102224025, 3628173094059722, 565)] (sk_cons nearL188 (sk_cons nearL189 (sk_cons nearL190 (sk_cons nearL191 (sk_cons nearL192 (sk_cons nearL193 (sk_cons nearL194 (sk_cons nearL195 (sk_cons nearL196 (sk_cons nearL197 sk_nil)))))))))) 3 874225 11426129234 481 565 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 345879253225, 4527843657686414, 631)] (sk_cons nearL198 sk_nil) 3 874225 11426129234 565 635 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 874225 11426129234 635 NB (by decide +kernel) rfl (by decide)))))))

private theorem nearL200 : Good true 2 49814229175 653625541482368 235 NB :=
  (chkN_sound [] sk_nil 2 49814229175 653625541482368 235 NB (by decide +kernel) rfl (by decide))

private theorem nearL201 : Good true 2 52412801575 687647684187776 241 NB :=
  (chkN_sound [] sk_nil 2 52412801575 687647684187776 241 NB (by decide +kernel) rfl (by decide))

private theorem nearL202 : Good true 2 57808142575 758281392722048 253 NB :=
  (chkN_sound [] sk_nil 2 57808142575 758281392722048 253 NB (by decide +kernel) rfl (by decide))

private theorem nearL203 : Good true 2 60604911175 794892958550912 259 NB :=
  (chkN_sound [] sk_nil 2 60604911175 794892958550912 259 NB (by decide +kernel) rfl (by decide))

private theorem nearL204 : Good true 2 63467745175 832367665420928 265 NB :=
  (chkN_sound [] sk_nil 2 63467745175 832367665420928 265 NB (by decide +kernel) rfl (by decide))

private theorem nearL205 : Good true 2 66396644575 870705513332096 271 NB :=
  (chkN_sound [] sk_nil 2 66396644575 870705513332096 271 NB (by decide +kernel) rfl (by decide))

private theorem nearL206 : Good true 2 72452639575 949970632277888 283 NB :=
  (chkN_sound [] sk_nil 2 72452639575 949970632277888 283 NB (by decide +kernel) rfl (by decide))

private theorem nearL207 : Good true 2 78772896175 1032688315388288 295 NB :=
  (chkN_sound [] sk_nil 2 78772896175 1032688315388288 295 NB (by decide +kernel) rfl (by decide))

private theorem nearL208 : Good true 2 88748771575 1163238397862528 313 NB :=
  (chkN_sound [] sk_nil 2 88748771575 1163238397862528 313 NB (by decide +kernel) rfl (by decide))

private theorem nearL209 : Good true 2 287200975 3764253985024 315 NB :=
  (chkN_sound [] sk_nil 2 287200975 3764253985024 315 NB (by decide +kernel) rfl (by decide))

private theorem nearL210 : Good true 2 92206194175 1208481374102912 319 NB :=
  (chkN_sound [] sk_nil 2 92206194175 1208481374102912 319 NB (by decide +kernel) rfl (by decide))

private theorem nearL211 : Good true 2 95729682175 1254587491384448 325 NB :=
  (chkN_sound [] sk_nil 2 95729682175 1254587491384448 325 NB (by decide +kernel) rfl (by decide))

private theorem nearL212 : Good true 2 110484288175 1447643370922112 349 NB :=
  (chkN_sound [] sk_nil 2 110484288175 1447643370922112 349 NB (by decide +kernel) rfl (by decide))

private theorem nearL213 : Good true 2 114338103175 1498065193409408 355 NB :=
  (chkN_sound [] sk_nil 2 114338103175 1498065193409408 355 NB (by decide +kernel) rfl (by decide))

private theorem nearL214 : Good true 2 118257983575 1549350156937856 361 NB :=
  (chkN_sound [] sk_nil 2 118257983575 1549350156937856 361 NB (by decide +kernel) rfl (by decide))

private theorem nearL215 : Good true 2 336750025 4411609765888 369 NB :=
  (chkN_sound [] sk_nil 2 336750025 4411609765888 369 NB (by decide +kernel) rfl (by decide))

private theorem nearL216 : Good true 2 134598159175 1763121421463168 385 NB :=
  (chkN_sound [] sk_nil 2 134598159175 1763121421463168 385 NB (by decide +kernel) rfl (by decide))

private theorem nearL217 : Good true 2 138848366575 1818722090197376 391 NB :=
  (chkN_sound [] sk_nil 2 138848366575 1818722090197376 391 NB (by decide +kernel) rfl (by decide))

private theorem nearL218 : Good true 2 358771825 4699323446272 393 NB :=
  (chkN_sound [] sk_nil 2 358771825 4699323446272 393 NB (by decide +kernel) rfl (by decide))

private theorem nearL219 : Good true 2 364277275 4771251866368 399 NB :=
  (chkN_sound [] sk_nil 2 364277275 4771251866368 399 NB (by decide +kernel) rfl (by decide))

private theorem nearL220 : Good true 2 147546977575 1932512850789248 403 NB :=
  (chkN_sound [] sk_nil 2 147546977575 1932512850789248 403 NB (by decide +kernel) rfl (by decide))

private theorem nearL221 : Good true 2 386299075 5058965546752 423 NB :=
  (chkN_sound [] sk_nil 2 386299075 5058965546752 423 NB (by decide +kernel) rfl (by decide))

private theorem nearL222 : Good true 2 170449649575 2232094720489088 433 NB :=
  (chkN_sound [] sk_nil 2 170449649575 2232094720489088 433 NB (by decide +kernel) rfl (by decide))

private theorem nearL223 : Good true 2 397309975 5202822386944 435 NB :=
  (chkN_sound [] sk_nil 2 397309975 5202822386944 435 NB (by decide +kernel) rfl (by decide))

private theorem nearL224 : Good true 2 175228380175 2294600517552512 439 NB :=
  (chkN_sound [] sk_nil 2 175228380175 2294600517552512 439 NB (by decide +kernel) rfl (by decide))

private theorem nearL225 : Good true 2 180073176175 2357969455657088 445 NB :=
  (chkN_sound [] sk_nil 2 180073176175 2357969455657088 445 NB (by decide +kernel) rfl (by decide))

private theorem nearL226 : Good true 2 184984037575 2422201534802816 451 NB :=
  (chkN_sound [] sk_nil 2 184984037575 2422201534802816 451 NB (by decide +kernel) rfl (by decide))

private theorem nearL227 : Good true 2 413826325 5418607647232 453 NB :=
  (chkN_sound [] sk_nil 2 413826325 5418607647232 453 NB (by decide +kernel) rfl (by decide))

private theorem nearL228 : Good true 2 419331775 5490536067328 459 NB :=
  (chkN_sound [] sk_nil 2 419331775 5490536067328 459 NB (by decide +kernel) rfl (by decide))

private theorem nearL229 : Good true 2 195003956575 2553255116217728 463 NB :=
  (chkN_sound [] sk_nil 2 195003956575 2553255116217728 463 NB (by decide +kernel) rfl (by decide))

private theorem nearL230 : Good true 2 205288137175 2687761261797248 475 NB :=
  (chkN_sound [] sk_nil 2 205288137175 2687761261797248 475 NB (by decide +kernel) rfl (by decide))

private theorem nearL231 : Good true 2 210529325575 2756309046148736 481 NB :=
  (chkN_sound [] sk_nil 2 210529325575 2756309046148736 481 NB (by decide +kernel) rfl (by decide))

private theorem nearL232 : Good true 2 446859025 5850178167808 489 NB :=
  (chkN_sound [] sk_nil 2 446859025 5850178167808 489 NB (by decide +kernel) rfl (by decide))

private theorem nearL233 : Good true 2 221209898575 2895994037975168 493 NB :=
  (chkN_sound [] sk_nil 2 221209898575 2895994037975168 493 NB (by decide +kernel) rfl (by decide))

private theorem nearL234 : Good true 2 452364475 5922106587904 495 NB :=
  (chkN_sound [] sk_nil 2 452364475 5922106587904 495 NB (by decide +kernel) rfl (by decide))

private theorem nearL235 : Good true 2 232154733175 3039131593966208 505 NB :=
  (chkN_sound [] sk_nil 2 232154733175 3039131593966208 505 NB (by decide +kernel) rfl (by decide))

private theorem nearL236 : Good true 2 237726248575 3111995083523456 511 NB :=
  (chkN_sound [] sk_nil 2 237726248575 3111995083523456 511 NB (by decide +kernel) rfl (by decide))

private theorem nearL237 : Good true 2 278576687575 3646207459576448 553 NB :=
  (chkN_sound [] sk_nil 2 278576687575 3646207459576448 553 NB (by decide +kernel) rfl (by decide))

private theorem nearL238 : Good true 2 284676726175 3725976077462912 559 NB :=
  (chkN_sound [] sk_nil 2 284676726175 3725976077462912 559 NB (by decide +kernel) rfl (by decide))

private theorem nearL239 : Good true 2 290842830175 3806607836390528 565 NB :=
  (chkN_sound [] sk_nil 2 290842830175 3806607836390528 565 NB (by decide +kernel) rfl (by decide))

private theorem nearL240 : Good true 2 297074999575 3888102736359296 571 NB :=
  (chkN_sound [] sk_nil 2 297074999575 3888102736359296 571 NB (by decide +kernel) rfl (by decide))

private theorem nearL241 : Good true 2 523935325 6857176049152 573 NB :=
  (chkN_sound [] sk_nil 2 523935325 6857176049152 573 NB (by decide +kernel) rfl (by decide))

private theorem nearL242 : Good true 2 534946225 7001032889344 585 NB :=
  (chkN_sound [] sk_nil 2 534946225 7001032889344 585 NB (by decide +kernel) rfl (by decide))

private theorem nearL243 : Good true 2 316167900175 4137766282512512 589 NB :=
  (chkN_sound [] sk_nil 2 316167900175 4137766282512512 589 NB (by decide +kernel) rfl (by decide))

private theorem nearL244 : Good true 2 322664331175 4222713746645888 595 NB :=
  (chkN_sound [] sk_nil 2 322664331175 4222713746645888 595 NB (by decide +kernel) rfl (by decide))

private theorem nearL245 : Good true 2 329226827575 4308524351820416 601 NB :=
  (chkN_sound [] sk_nil 2 329226827575 4308524351820416 601 NB (by decide +kernel) rfl (by decide))

private theorem nearL246 : Good true 2 551462575 7216818149632 603 NB :=
  (chkN_sound [] sk_nil 2 551462575 7216818149632 603 NB (by decide +kernel) rfl (by decide))

private theorem nearL247 : Good true 3 917575 11988070016 129 NB :=
  (good_split (chkN_sound [(2, 49814229175, 653625541482368, 235), (2, 52412801575, 687647684187776, 241), (2, 57808142575, 758281392722048, 253), (2, 60604911175, 794892958550912, 259), (2, 63467745175, 832367665420928, 265), (2, 66396644575, 870705513332096, 271), (2, 72452639575, 949970632277888, 283), (2, 78772896175, 1032688315388288, 295), (2, 88748771575, 1163238397862528, 313), (2, 287200975, 3764253985024, 315)] (sk_cons nearL200 (sk_cons nearL201 (sk_cons nearL202 (sk_cons nearL203 (sk_cons nearL204 (sk_cons nearL205 (sk_cons nearL206 (sk_cons nearL207 (sk_cons nearL208 (sk_cons nearL209 sk_nil)))))))))) 3 917575 11988070016 129 315 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 92206194175, 1208481374102912, 319), (2, 95729682175, 1254587491384448, 325), (2, 110484288175, 1447643370922112, 349), (2, 114338103175, 1498065193409408, 355), (2, 118257983575, 1549350156937856, 361), (2, 336750025, 4411609765888, 369), (2, 134598159175, 1763121421463168, 385), (2, 138848366575, 1818722090197376, 391), (2, 358771825, 4699323446272, 393), (2, 364277275, 4771251866368, 399)] (sk_cons nearL210 (sk_cons nearL211 (sk_cons nearL212 (sk_cons nearL213 (sk_cons nearL214 (sk_cons nearL215 (sk_cons nearL216 (sk_cons nearL217 (sk_cons nearL218 (sk_cons nearL219 sk_nil)))))))))) 3 917575 11988070016 315 399 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 147546977575, 1932512850789248, 403), (2, 386299075, 5058965546752, 423), (2, 170449649575, 2232094720489088, 433), (2, 397309975, 5202822386944, 435), (2, 175228380175, 2294600517552512, 439), (2, 180073176175, 2357969455657088, 445), (2, 184984037575, 2422201534802816, 451), (2, 413826325, 5418607647232, 453), (2, 419331775, 5490536067328, 459), (2, 195003956575, 2553255116217728, 463)] (sk_cons nearL220 (sk_cons nearL221 (sk_cons nearL222 (sk_cons nearL223 (sk_cons nearL224 (sk_cons nearL225 (sk_cons nearL226 (sk_cons nearL227 (sk_cons nearL228 (sk_cons nearL229 sk_nil)))))))))) 3 917575 11988070016 399 463 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 205288137175, 2687761261797248, 475), (2, 210529325575, 2756309046148736, 481), (2, 446859025, 5850178167808, 489), (2, 221209898575, 2895994037975168, 493), (2, 452364475, 5922106587904, 495), (2, 232154733175, 3039131593966208, 505), (2, 237726248575, 3111995083523456, 511)] (sk_cons nearL230 (sk_cons nearL231 (sk_cons nearL232 (sk_cons nearL233 (sk_cons nearL234 (sk_cons nearL235 (sk_cons nearL236 sk_nil))))))) 3 917575 11988070016 463 519 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 278576687575, 3646207459576448, 553), (2, 284676726175, 3725976077462912, 559), (2, 290842830175, 3806607836390528, 565), (2, 297074999575, 3888102736359296, 571), (2, 523935325, 6857176049152, 573), (2, 534946225, 7001032889344, 585), (2, 316167900175, 4137766282512512, 589), (2, 322664331175, 4222713746645888, 595), (2, 329226827575, 4308524351820416, 601), (2, 551462575, 7216818149632, 603)] (sk_cons nearL237 (sk_cons nearL238 (sk_cons nearL239 (sk_cons nearL240 (sk_cons nearL241 (sk_cons nearL242 (sk_cons nearL243 (sk_cons nearL244 (sk_cons nearL245 (sk_cons nearL246 sk_nil)))))))))) 3 917575 11988070016 519 603 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 917575 11988070016 603 NB (by decide +kernel) rfl (by decide)))))))

private theorem nearL248 : Good true 2 27649374175 362791965876704 225 NB :=
  (good_split (chkN_sound [] sk_nil 2 27649374175 362791965876704 225 2225 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 27649374175 362791965876704 2225 NB (by decide +kernel) rfl (by decide)))

private theorem nearL249 : Good true 2 29881162225 391944891706082 243 NB :=
  (good_split (chkN_sound [] sk_nil 2 29881162225 391944891706082 243 2243 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 29881162225 391944891706082 2243 NB (by decide +kernel) rfl (by decide)))

private theorem nearL250 : Good true 2 31369020925 411380175592334 255 NB :=
  (good_split (chkN_sound [] sk_nil 2 31369020925 411380175592334 255 2015 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 31369020925 411380175592334 2015 NB (by decide +kernel) rfl (by decide)))

private theorem nearL251 : Good true 2 34344738325 450250743364838 279 NB :=
  (good_split (chkN_sound [] sk_nil 2 34344738325 450250743364838 279 1719 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 34344738325 450250743364838 1719 NB (by decide +kernel) rfl (by decide)))

private theorem nearL252 : Good true 2 35088667675 459968385307964 285 NB :=
  (good_split (chkN_sound [] sk_nil 2 35088667675 459968385307964 285 1695 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 35088667675 459968385307964 1695 NB (by decide +kernel) rfl (by decide)))

private theorem nearL253 : Good true 2 38808314425 508556595023594 315 NB :=
  (chkN_sound [] sk_nil 2 38808314425 508556595023594 315 NB (by decide +kernel) rfl (by decide))

private theorem nearL254 : Good true 2 41040102475 537709520852972 333 NB :=
  (chkN_sound [] sk_nil 2 41040102475 537709520852972 333 NB (by decide +kernel) rfl (by decide))

private theorem nearL255 : Good true 2 41784031825 547427162796098 339 NB :=
  (chkN_sound [] sk_nil 2 41784031825 547427162796098 339 NB (by decide +kernel) rfl (by decide))

private theorem nearL256 : Good true 2 44759749225 586297730568602 363 NB :=
  (chkN_sound [] sk_nil 2 44759749225 586297730568602 363 NB (by decide +kernel) rfl (by decide))

private theorem nearL257 : Good true 2 45503678575 596015372511728 369 NB :=
  (chkN_sound [] sk_nil 2 45503678575 596015372511728 369 NB (by decide +kernel) rfl (by decide))

private theorem nearL258 : Good true 2 48479395975 634885940284232 393 NB :=
  (chkN_sound [] sk_nil 2 48479395975 634885940284232 393 NB (by decide +kernel) rfl (by decide))

private theorem nearL259 : Good true 2 53686901425 702909433886114 435 NB :=
  (chkN_sound [] sk_nil 2 53686901425 702909433886114 435 NB (by decide +kernel) rfl (by decide))

private theorem nearL260 : Good true 2 55918689475 732062359715492 453 NB :=
  (chkN_sound [] sk_nil 2 55918689475 732062359715492 453 NB (by decide +kernel) rfl (by decide))

private theorem nearL261 : Good true 2 56662618825 741780001658618 459 NB :=
  (chkN_sound [] sk_nil 2 56662618825 741780001658618 459 NB (by decide +kernel) rfl (by decide))

private theorem nearL262 : Good true 2 57406548175 751497643601744 465 NB :=
  (chkN_sound [] sk_nil 2 57406548175 751497643601744 465 NB (by decide +kernel) rfl (by decide))

private theorem nearL263 : Good true 2 60382265575 790368211374248 489 NB :=
  (chkN_sound [] sk_nil 2 60382265575 790368211374248 489 NB (by decide +kernel) rfl (by decide))

private theorem nearL264 : Good true 2 61126194925 800085853317374 495 NB :=
  (chkN_sound [] sk_nil 2 61126194925 800085853317374 495 NB (by decide +kernel) rfl (by decide))

private theorem nearL265 : Good true 2 64101912325 838956421089878 519 NB :=
  (chkN_sound [] sk_nil 2 64101912325 838956421089878 519 NB (by decide +kernel) rfl (by decide))

private theorem nearL266 : Good true 2 79724428675 1043026901895524 645 NB :=
  (chkN_sound [] sk_nil 2 79724428675 1043026901895524 645 NB (by decide +kernel) rfl (by decide))

private theorem nearL267 : Good true 3 123988225 1619606990521 133 NB :=
  (good_split (chkN_sound [(2, 27649374175, 362791965876704, 225), (2, 29881162225, 391944891706082, 243), (2, 31369020925, 411380175592334, 255), (2, 34344738325, 450250743364838, 279), (2, 35088667675, 459968385307964, 285), (2, 38808314425, 508556595023594, 315), (2, 41040102475, 537709520852972, 333), (2, 41784031825, 547427162796098, 339), (2, 44759749225, 586297730568602, 363), (2, 45503678575, 596015372511728, 369)] (sk_cons nearL248 (sk_cons nearL249 (sk_cons nearL250 (sk_cons nearL251 (sk_cons nearL252 (sk_cons nearL253 (sk_cons nearL254 (sk_cons nearL255 (sk_cons nearL256 (sk_cons nearL257 sk_nil)))))))))) 3 123988225 1619606990521 133 369 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 48479395975, 634885940284232, 393), (2, 53686901425, 702909433886114, 435), (2, 55918689475, 732062359715492, 453), (2, 56662618825, 741780001658618, 459), (2, 57406548175, 751497643601744, 465), (2, 60382265575, 790368211374248, 489), (2, 61126194925, 800085853317374, 495), (2, 64101912325, 838956421089878, 519)] (sk_cons nearL258 (sk_cons nearL259 (sk_cons nearL260 (sk_cons nearL261 (sk_cons nearL262 (sk_cons nearL263 (sk_cons nearL264 (sk_cons nearL265 sk_nil)))))))) 3 123988225 1619606990521 369 519 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 79724428675, 1043026901895524, 645)] (sk_cons nearL266 sk_nil) 3 123988225 1619606990521 519 647 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 123988225 1619606990521 647 NB (by decide +kernel) rfl (by decide)))))

private theorem nearL268 : Good true 2 28612871275 375403040906348 213 NB :=
  (good_split (chkN_sound [] sk_nil 2 28612871275 375403040906348 213 2213 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 28612871275 375403040906348 2213 NB (by decide +kernel) rfl (by decide)))

private theorem nearL269 : Good true 2 30240143575 396652269636896 225 NB :=
  (good_split (chkN_sound [] sk_nil 2 30240143575 396652269636896 225 2225 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 30240143575 396652269636896 2225 NB (by decide +kernel) rfl (by decide)))

private theorem nearL270 : Good true 2 32681052025 428526112732718 243 NB :=
  (good_split (chkN_sound [] sk_nil 2 32681052025 428526112732718 243 1863 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 32681052025 428526112732718 1863 NB (by decide +kernel) rfl (by decide)))

private theorem nearL271 : Good true 2 34308324325 449775341463266 255 NB :=
  (good_split (chkN_sound [] sk_nil 2 34308324325 449775341463266 255 1755 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 34308324325 449775341463266 1755 NB (by decide +kernel) rfl (by decide)))

private theorem nearL272 : Good true 2 37562868925 492273798924362 279 NB :=
  (chkN_sound [] sk_nil 2 37562868925 492273798924362 279 NB (by decide +kernel) rfl (by decide))

private theorem nearL273 : Good true 2 38376505075 502898413289636 285 NB :=
  (chkN_sound [] sk_nil 2 38376505075 502898413289636 285 NB (by decide +kernel) rfl (by decide))

private theorem nearL274 : Good true 2 42444685825 556021485116006 315 NB :=
  (chkN_sound [] sk_nil 2 42444685825 556021485116006 315 NB (by decide +kernel) rfl (by decide))

private theorem nearL275 : Good true 2 44885594275 587895328211828 333 NB :=
  (chkN_sound [] sk_nil 2 44885594275 587895328211828 333 NB (by decide +kernel) rfl (by decide))

private theorem nearL276 : Good true 2 45699230425 598519942577102 339 NB :=
  (chkN_sound [] sk_nil 2 45699230425 598519942577102 339 NB (by decide +kernel) rfl (by decide))

private theorem nearL277 : Good true 2 49767411175 651643014403472 369 NB :=
  (chkN_sound [] sk_nil 2 49767411175 651643014403472 369 NB (by decide +kernel) rfl (by decide))

private theorem nearL278 : Good true 2 57090136525 747264543690938 423 NB :=
  (chkN_sound [] sk_nil 2 57090136525 747264543690938 423 NB (by decide +kernel) rfl (by decide))

private theorem nearL279 : Good true 2 58717408825 768513772421486 435 NB :=
  (chkN_sound [] sk_nil 2 58717408825 768513772421486 435 NB (by decide +kernel) rfl (by decide))

private theorem nearL280 : Good true 2 61158317275 800387615517308 453 NB :=
  (chkN_sound [] sk_nil 2 61158317275 800387615517308 453 NB (by decide +kernel) rfl (by decide))

private theorem nearL281 : Good true 2 61971953425 811012229882582 459 NB :=
  (chkN_sound [] sk_nil 2 61971953425 811012229882582 459 NB (by decide +kernel) rfl (by decide))

private theorem nearL282 : Good true 2 62785589575 821636844247856 465 NB :=
  (chkN_sound [] sk_nil 2 62785589575 821636844247856 465 NB (by decide +kernel) rfl (by decide))

private theorem nearL283 : Good true 2 66040134175 864135301708952 489 NB :=
  (chkN_sound [] sk_nil 2 66040134175 864135301708952 489 NB (by decide +kernel) rfl (by decide))

private theorem nearL284 : Good true 2 66853770325 874759916074226 495 NB :=
  (chkN_sound [] sk_nil 2 66853770325 874759916074226 495 NB (by decide +kernel) rfl (by decide))

private theorem nearL285 : Good true 2 70108314925 917258373535322 519 NB :=
  (chkN_sound [] sk_nil 2 70108314925 917258373535322 519 NB (by decide +kernel) rfl (by decide))

private theorem nearL286 : Good true 2 70921951075 927882987900596 525 NB :=
  (chkN_sound [] sk_nil 2 70921951075 927882987900596 525 NB (by decide +kernel) rfl (by decide))

private theorem nearL287 : Good true 3 135606025 1770769060879 139 NB :=
  (good_split (chkN_sound [(2, 28612871275, 375403040906348, 213), (2, 30240143575, 396652269636896, 225), (2, 32681052025, 428526112732718, 243), (2, 34308324325, 449775341463266, 255), (2, 37562868925, 492273798924362, 279), (2, 38376505075, 502898413289636, 285), (2, 42444685825, 556021485116006, 315), (2, 44885594275, 587895328211828, 333), (2, 45699230425, 598519942577102, 339), (2, 49767411175, 651643014403472, 369)] (sk_cons nearL268 (sk_cons nearL269 (sk_cons nearL270 (sk_cons nearL271 (sk_cons nearL272 (sk_cons nearL273 (sk_cons nearL274 (sk_cons nearL275 (sk_cons nearL276 (sk_cons nearL277 sk_nil)))))))))) 3 135606025 1770769060879 139 369 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 57090136525, 747264543690938, 423), (2, 58717408825, 768513772421486, 435), (2, 61158317275, 800387615517308, 453), (2, 61971953425, 811012229882582, 459), (2, 62785589575, 821636844247856, 465), (2, 66040134175, 864135301708952, 489), (2, 66853770325, 874759916074226, 495), (2, 70108314925, 917258373535322, 519), (2, 70921951075, 927882987900596, 525)] (sk_cons nearL278 (sk_cons nearL279 (sk_cons nearL280 (sk_cons nearL281 (sk_cons nearL282 (sk_cons nearL283 (sk_cons nearL284 (sk_cons nearL285 (sk_cons nearL286 sk_nil))))))))) 3 135606025 1770769060879 369 551 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 135606025 1770769060879 551 NB (by decide +kernel) rfl (by decide))))

private theorem nearL288 : Good true 2 29995216075 393544737112436 189 NB :=
  (good_split (chkN_sound [] sk_nil 2 29995216075 393544737112436 189 2189 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 29995216075 393544737112436 2189 NB (by decide +kernel) rfl (by decide)))

private theorem nearL289 : Good true 2 30957629425 406104675530918 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 30957629425 406104675530918 195 2195 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 30957629425 406104675530918 2195 NB (by decide +kernel) rfl (by decide)))

private theorem nearL290 : Good true 2 33844869475 443784490786364 213 NB :=
  (good_split (chkN_sound [] sk_nil 2 33844869475 443784490786364 213 1817 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 33844869475 443784490786364 1817 NB (by decide +kernel) rfl (by decide)))

private theorem nearL291 : Good true 2 35769696175 468904367623328 225 NB :=
  (good_split (chkN_sound [] sk_nil 2 35769696175 468904367623328 225 1665 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 35769696175 468904367623328 1665 NB (by decide +kernel) rfl (by decide)))

private theorem nearL292 : Good true 2 38656936225 506584182878774 243 NB :=
  (chkN_sound [] sk_nil 2 38656936225 506584182878774 243 NB (by decide +kernel) rfl (by decide))

private theorem nearL293 : Good true 2 40581762925 531704059715738 255 NB :=
  (chkN_sound [] sk_nil 2 40581762925 531704059715738 255 NB (by decide +kernel) rfl (by decide))

private theorem nearL294 : Good true 2 44431416325 581943813389666 279 NB :=
  (chkN_sound [] sk_nil 2 44431416325 581943813389666 279 NB (by decide +kernel) rfl (by decide))

private theorem nearL295 : Good true 2 45393829675 594503751808148 285 NB :=
  (chkN_sound [] sk_nil 2 45393829675 594503751808148 285 NB (by decide +kernel) rfl (by decide))

private theorem nearL296 : Good true 2 54055549825 707543197574486 339 NB :=
  (chkN_sound [] sk_nil 2 54055549825 707543197574486 339 NB (by decide +kernel) rfl (by decide))

private theorem nearL297 : Good true 2 57905203225 757782951248414 363 NB :=
  (chkN_sound [] sk_nil 2 57905203225 757782951248414 363 NB (by decide +kernel) rfl (by decide))

private theorem nearL298 : Good true 2 67529336725 883382335433234 423 NB :=
  (chkN_sound [] sk_nil 2 67529336725 883382335433234 423 NB (by decide +kernel) rfl (by decide))

private theorem nearL299 : Good true 2 69454163425 908502212270198 435 NB :=
  (chkN_sound [] sk_nil 2 69454163425 908502212270198 435 NB (by decide +kernel) rfl (by decide))

private theorem nearL300 : Good true 2 72341403475 946182027525644 453 NB :=
  (chkN_sound [] sk_nil 2 72341403475 946182027525644 453 NB (by decide +kernel) rfl (by decide))

private theorem nearL301 : Good true 2 73303816825 958741965944126 459 NB :=
  (chkN_sound [] sk_nil 2 73303816825 958741965944126 459 NB (by decide +kernel) rfl (by decide))

private theorem nearL302 : Good true 2 74266230175 971301904362608 465 NB :=
  (chkN_sound [] sk_nil 2 74266230175 971301904362608 465 NB (by decide +kernel) rfl (by decide))

private theorem nearL303 : Good true 2 78115883575 1021541658036536 489 NB :=
  (chkN_sound [] sk_nil 2 78115883575 1021541658036536 489 NB (by decide +kernel) rfl (by decide))

private theorem nearL304 : Good true 2 79078296925 1034101596455018 495 NB :=
  (chkN_sound [] sk_nil 2 79078296925 1034101596455018 495 NB (by decide +kernel) rfl (by decide))

private theorem nearL305 : Good true 2 83890363675 1096901288547428 525 NB :=
  (chkN_sound [] sk_nil 2 83890363675 1096901288547428 525 NB (by decide +kernel) rfl (by decide))

private theorem nearL306 : Good true 3 160402225 2093323069747 151 NB :=
  (good_split (chkN_sound [(2, 29995216075, 393544737112436, 189), (2, 30957629425, 406104675530918, 195), (2, 33844869475, 443784490786364, 213), (2, 35769696175, 468904367623328, 225), (2, 38656936225, 506584182878774, 243), (2, 40581762925, 531704059715738, 255), (2, 44431416325, 581943813389666, 279), (2, 45393829675, 594503751808148, 285), (2, 54055549825, 707543197574486, 339), (2, 57905203225, 757782951248414, 363)] (sk_cons nearL288 (sk_cons nearL289 (sk_cons nearL290 (sk_cons nearL291 (sk_cons nearL292 (sk_cons nearL293 (sk_cons nearL294 (sk_cons nearL295 (sk_cons nearL296 (sk_cons nearL297 sk_nil)))))))))) 3 160402225 2093323069747 151 363 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 67529336725, 883382335433234, 423), (2, 69454163425, 908502212270198, 435), (2, 72341403475, 946182027525644, 453), (2, 73303816825, 958741965944126, 459), (2, 74266230175, 971301904362608, 465), (2, 78115883575, 1021541658036536, 489), (2, 79078296925, 1034101596455018, 495), (2, 83890363675, 1096901288547428, 525)] (sk_cons nearL298 (sk_cons nearL299 (sk_cons nearL300 (sk_cons nearL301 (sk_cons nearL302 (sk_cons nearL303 (sk_cons nearL304 (sk_cons nearL305 sk_nil)))))))) 3 160402225 2093323069747 363 539 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 160402225 2093323069747 539 NB (by decide +kernel) rfl (by decide))))

private theorem nearL307 : Good true 2 39799858975 522070708889912 193 NB :=
  (chkN_sound [] sk_nil 2 39799858975 522070708889912 193 NB (by decide +kernel) rfl (by decide))

private theorem nearL308 : Good true 2 210558175 2761751629936 195 NB :=
  (chkN_sound [] sk_nil 2 210558175 2761751629936 195 NB (by decide +kernel) rfl (by decide))

private theorem nearL309 : Good true 2 42339648775 555297143448008 199 NB :=
  (chkN_sound [] sk_nil 2 42339648775 555297143448008 199 NB (by decide +kernel) rfl (by decide))

private theorem nearL310 : Good true 2 230195725 3017996626528 213 NB :=
  (chkN_sound [] sk_nil 2 230195725 3017996626528 213 NB (by decide +kernel) rfl (by decide))

private theorem nearL311 : Good true 2 243287425 3188826624256 225 NB :=
  (chkN_sound [] sk_nil 2 243287425 3188826624256 225 NB (by decide +kernel) rfl (by decide))

private theorem nearL312 : Good true 2 56216850775 736804016034008 229 NB :=
  (good_split (chkN_sound [] sk_nil 2 56216850775 736804016034008 229 1629 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 56216850775 736804016034008 1629 NB (by decide +kernel) rfl (by decide)))

private theorem nearL313 : Good true 2 59227941775 776180330510312 235 NB :=
  (chkN_sound [] sk_nil 2 59227941775 776180330510312 235 NB (by decide +kernel) rfl (by decide))

private theorem nearL314 : Good true 2 62317582975 816581624972984 241 NB :=
  (chkN_sound [] sk_nil 2 62317582975 816581624972984 241 NB (by decide +kernel) rfl (by decide))

private theorem nearL315 : Good true 2 262924975 3445071620848 243 NB :=
  (chkN_sound [] sk_nil 2 262924975 3445071620848 243 NB (by decide +kernel) rfl (by decide))

private theorem nearL316 : Good true 2 68732515975 900459153857432 253 NB :=
  (chkN_sound [] sk_nil 2 68732515975 900459153857432 253 NB (by decide +kernel) rfl (by decide))

private theorem nearL317 : Good true 2 72057807775 943935388279208 259 NB :=
  (chkN_sound [] sk_nil 2 72057807775 943935388279208 259 NB (by decide +kernel) rfl (by decide))

private theorem nearL318 : Good true 2 75461649775 988436602687352 265 NB :=
  (chkN_sound [] sk_nil 2 75461649775 988436602687352 265 NB (by decide +kernel) rfl (by decide))

private theorem nearL319 : Good true 2 302200075 3957561614032 279 NB :=
  (chkN_sound [] sk_nil 2 302200075 3957561614032 279 NB (by decide +kernel) rfl (by decide))

private theorem nearL320 : Good true 2 86144476975 1128090125829992 283 NB :=
  (chkN_sound [] sk_nil 2 86144476975 1128090125829992 283 NB (by decide +kernel) rfl (by decide))

private theorem nearL321 : Good true 2 308745925 4042976612896 285 NB :=
  (chkN_sound [] sk_nil 2 308745925 4042976612896 285 NB (by decide +kernel) rfl (by decide))

private theorem nearL322 : Good true 2 341475175 4470051607216 315 NB :=
  (chkN_sound [] sk_nil 2 341475175 4470051607216 315 NB (by decide +kernel) rfl (by decide))

private theorem nearL323 : Good true 2 361112725 4726296603808 333 NB :=
  (chkN_sound [] sk_nil 2 361112725 4726296603808 333 NB (by decide +kernel) rfl (by decide))

private theorem nearL324 : Good true 2 367658575 4811711602672 339 NB :=
  (chkN_sound [] sk_nil 2 367658575 4811711602672 339 NB (by decide +kernel) rfl (by decide))

private theorem nearL325 : Good true 2 131363208775 1719076502970008 349 NB :=
  (chkN_sound [] sk_nil 2 131363208775 1719076502970008 349 NB (by decide +kernel) rfl (by decide))

private theorem nearL326 : Good true 2 135945303775 1778952417173672 355 NB :=
  (chkN_sound [] sk_nil 2 135945303775 1778952417173672 355 NB (by decide +kernel) rfl (by decide))

private theorem nearL327 : Good true 2 140605948975 1839853311363704 361 NB :=
  (chkN_sound [] sk_nil 2 140605948975 1839853311363704 361 NB (by decide +kernel) rfl (by decide))

private theorem nearL328 : Good true 2 400387825 5238786596992 369 NB :=
  (chkN_sound [] sk_nil 2 400387825 5238786596992 369 NB (by decide +kernel) rfl (by decide))

private theorem nearL329 : Good true 2 160034031775 2093706687987512 385 NB :=
  (chkN_sound [] sk_nil 2 160034031775 2093706687987512 385 NB (by decide +kernel) rfl (by decide))

private theorem nearL330 : Good true 2 165087427975 2159732482109384 391 NB :=
  (chkN_sound [] sk_nil 2 165087427975 2159732482109384 391 NB (by decide +kernel) rfl (by decide))

private theorem nearL331 : Good true 2 426571225 5580446592448 393 NB :=
  (chkN_sound [] sk_nil 2 426571225 5580446592448 393 NB (by decide +kernel) rfl (by decide))

private theorem nearL332 : Good true 2 191532661975 2505236152514264 421 NB :=
  (chkN_sound [] sk_nil 2 191532661975 2505236152514264 421 NB (by decide +kernel) rfl (by decide))

private theorem nearL333 : Good true 2 459300475 6007521586768 423 NB :=
  (chkN_sound [] sk_nil 2 459300475 6007521586768 423 NB (by decide +kernel) rfl (by decide))

private theorem nearL334 : Good true 2 231855097975 3031990450508552 463 NB :=
  (chkN_sound [] sk_nil 2 231855097975 3031990450508552 463 NB (by decide +kernel) rfl (by decide))

private theorem nearL335 : Good true 2 505121425 6605426578816 465 NB :=
  (chkN_sound [] sk_nil 2 505121425 6605426578816 465 NB (by decide +kernel) rfl (by decide))

private theorem nearL336 : Good true 2 237929646775 3111340984453208 469 NB :=
  (chkN_sound [] sk_nil 2 237929646775 3111340984453208 469 NB (by decide +kernel) rfl (by decide))

private theorem nearL337 : Good true 2 244082745775 3191716498384232 475 NB :=
  (chkN_sound [] sk_nil 2 244082745775 3191716498384232 475 NB (by decide +kernel) rfl (by decide))

private theorem nearL338 : Good true 2 250314394975 3273116992301624 481 NB :=
  (chkN_sound [] sk_nil 2 250314394975 3273116992301624 481 NB (by decide +kernel) rfl (by decide))

private theorem nearL339 : Good true 2 531304825 6947086574272 489 NB :=
  (chkN_sound [] sk_nil 2 531304825 6947086574272 489 NB (by decide +kernel) rfl (by decide))

private theorem nearL340 : Good true 2 263013343975 3438992920095512 493 NB :=
  (chkN_sound [] sk_nil 2 263013343975 3438992920095512 493 NB (by decide +kernel) rfl (by decide))

private theorem nearL341 : Good true 2 537850675 7032501573136 495 NB :=
  (chkN_sound [] sk_nil 2 537850675 7032501573136 495 NB (by decide +kernel) rfl (by decide))

private theorem nearL342 : Good true 2 276026493775 3608968767834872 505 NB :=
  (chkN_sound [] sk_nil 2 276026493775 3608968767834872 505 NB (by decide +kernel) rfl (by decide))

private theorem nearL343 : Good true 2 282650893975 3695494161684104 511 NB :=
  (chkN_sound [] sk_nil 2 282650893975 3695494161684104 511 NB (by decide +kernel) rfl (by decide))

private theorem nearL344 : Good true 3 1090975 14235833144 153 NB :=
  (good_split (chkN_sound [(2, 39799858975, 522070708889912, 193), (2, 210558175, 2761751629936, 195), (2, 42339648775, 555297143448008, 199), (2, 230195725, 3017996626528, 213), (2, 243287425, 3188826624256, 225), (2, 56216850775, 736804016034008, 229), (2, 59227941775, 776180330510312, 235), (2, 62317582975, 816581624972984, 241), (2, 262924975, 3445071620848, 243), (2, 68732515975, 900459153857432, 253)] (sk_cons nearL307 (sk_cons nearL308 (sk_cons nearL309 (sk_cons nearL310 (sk_cons nearL311 (sk_cons nearL312 (sk_cons nearL313 (sk_cons nearL314 (sk_cons nearL315 (sk_cons nearL316 sk_nil)))))))))) 3 1090975 14235833144 153 253 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 72057807775, 943935388279208, 259), (2, 75461649775, 988436602687352, 265), (2, 302200075, 3957561614032, 279), (2, 86144476975, 1128090125829992, 283), (2, 308745925, 4042976612896, 285)] (sk_cons nearL317 (sk_cons nearL318 (sk_cons nearL319 (sk_cons nearL320 (sk_cons nearL321 sk_nil))))) 3 1090975 14235833144 253 307 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 341475175, 4470051607216, 315), (2, 361112725, 4726296603808, 333), (2, 367658575, 4811711602672, 339), (2, 131363208775, 1719076502970008, 349), (2, 135945303775, 1778952417173672, 355), (2, 140605948975, 1839853311363704, 361), (2, 400387825, 5238786596992, 369), (2, 160034031775, 2093706687987512, 385), (2, 165087427975, 2159732482109384, 391), (2, 426571225, 5580446592448, 393)] (sk_cons nearL322 (sk_cons nearL323 (sk_cons nearL324 (sk_cons nearL325 (sk_cons nearL326 (sk_cons nearL327 (sk_cons nearL328 (sk_cons nearL329 (sk_cons nearL330 (sk_cons nearL331 sk_nil)))))))))) 3 1090975 14235833144 307 393 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 191532661975, 2505236152514264, 421), (2, 459300475, 6007521586768, 423)] (sk_cons nearL332 (sk_cons nearL333 sk_nil)) 3 1090975 14235833144 393 433 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 231855097975, 3031990450508552, 463), (2, 505121425, 6605426578816, 465), (2, 237929646775, 3111340984453208, 469), (2, 244082745775, 3191716498384232, 475), (2, 250314394975, 3273116992301624, 481), (2, 531304825, 6947086574272, 489), (2, 263013343975, 3438992920095512, 493), (2, 537850675, 7032501573136, 495), (2, 276026493775, 3608968767834872, 505), (2, 282650893975, 3695494161684104, 511)] (sk_cons nearL334 (sk_cons nearL335 (sk_cons nearL336 (sk_cons nearL337 (sk_cons nearL338 (sk_cons nearL339 (sk_cons nearL340 (sk_cons nearL341 (sk_cons nearL342 (sk_cons nearL343 sk_nil)))))))))) 3 1090975 14235833144 433 511 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1090975 14235833144 511 NB (by decide +kernel) rfl (by decide)))))))

private theorem nearL345 : Good true 2 33949212925 445457388494378 175 NB :=
  (chkN_sound [] sk_nil 2 33949212925 445457388494378 175 NB (by decide +kernel) rfl (by decide))

private theorem nearL346 : Good true 2 36344907325 476799073669646 181 NB :=
  (chkN_sound [] sk_nil 2 36344907325 476799073669646 181 NB (by decide +kernel) rfl (by decide))

private theorem nearL347 : Good true 2 41381310325 542678763188198 193 NB :=
  (chkN_sound [] sk_nil 2 41381310325 542678763188198 193 NB (by decide +kernel) rfl (by decide))

private theorem nearL348 : Good true 2 218924725 2870768141644 195 NB :=
  (chkN_sound [] sk_nil 2 218924725 2870768141644 195 NB (by decide +kernel) rfl (by decide))

private theorem nearL349 : Good true 2 44022018925 577216767531482 199 NB :=
  (good_split (chkN_sound [] sk_nil 2 44022018925 577216767531482 199 1791 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 44022018925 577216767531482 1791 NB (by decide +kernel) rfl (by decide)))

private theorem nearL350 : Good true 2 49548450325 649489095386066 211 NB :=
  (good_split (chkN_sound [] sk_nil 2 49548450325 649489095386066 211 1707 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 49548450325 649489095386066 1707 NB (by decide +kernel) rfl (by decide)))

private theorem nearL351 : Good true 2 239342575 3137128072312 213 NB :=
  (chkN_sound [] sk_nil 2 239342575 3137128072312 213 NB (by decide +kernel) rfl (by decide))

private theorem nearL352 : Good true 2 252954475 3314701359424 225 NB :=
  (chkN_sound [] sk_nil 2 252954475 3314701359424 225 NB (by decide +kernel) rfl (by decide))

private theorem nearL353 : Good true 2 58450632925 765888385087982 229 NB :=
  (chkN_sound [] sk_nil 2 58450632925 765888385087982 229 NB (by decide +kernel) rfl (by decide))

private theorem nearL354 : Good true 2 61581369925 806819027767298 235 NB :=
  (chkN_sound [] sk_nil 2 61581369925 806819027767298 235 NB (by decide +kernel) rfl (by decide))

private theorem nearL355 : Good true 2 64793778325 848815110169286 241 NB :=
  (chkN_sound [] sk_nil 2 64793778325 848815110169286 241 NB (by decide +kernel) rfl (by decide))

private theorem nearL356 : Good true 2 273372325 3581061290092 243 NB :=
  (chkN_sound [] sk_nil 2 273372325 3581061290092 243 NB (by decide +kernel) rfl (by decide))

private theorem nearL357 : Good true 2 71463609325 936003594141278 253 NB :=
  (chkN_sound [] sk_nil 2 71463609325 936003594141278 253 NB (by decide +kernel) rfl (by decide))

private theorem nearL358 : Good true 2 286984225 3758634577204 255 NB :=
  (chkN_sound [] sk_nil 2 286984225 3758634577204 255 NB (by decide +kernel) rfl (by decide))

private theorem nearL359 : Good true 2 74921031925 981195995711282 259 NB :=
  (chkN_sound [] sk_nil 2 74921031925 981195995711282 259 NB (by decide +kernel) rfl (by decide))

private theorem nearL360 : Good true 2 78460125925 1027453837003958 265 NB :=
  (chkN_sound [] sk_nil 2 78460125925 1027453837003958 265 NB (by decide +kernel) rfl (by decide))

private theorem nearL361 : Good true 2 82080891325 1074777118019306 271 NB :=
  (chkN_sound [] sk_nil 2 82080891325 1074777118019306 271 NB (by decide +kernel) rfl (by decide))

private theorem nearL362 : Good true 2 314208025 4113781151428 279 NB :=
  (chkN_sound [] sk_nil 2 314208025 4113781151428 279 NB (by decide +kernel) rfl (by decide))

private theorem nearL363 : Good true 2 321013975 4202567794984 285 NB :=
  (chkN_sound [] sk_nil 2 321013975 4202567794984 285 NB (by decide +kernel) rfl (by decide))

private theorem nearL364 : Good true 2 109713048325 1435872397361558 313 NB :=
  (chkN_sound [] sk_nil 2 109713048325 1435872397361558 313 NB (by decide +kernel) rfl (by decide))

private theorem nearL365 : Good true 2 375461575 4912860943432 333 NB :=
  (chkN_sound [] sk_nil 2 375461575 4912860943432 333 NB (by decide +kernel) rfl (by decide))

private theorem nearL366 : Good true 2 382267525 5001647586988 339 NB :=
  (chkN_sound [] sk_nil 2 382267525 5001647586988 339 NB (by decide +kernel) rfl (by decide))

private theorem nearL367 : Good true 2 136582938925 1786934785981982 349 NB :=
  (chkN_sound [] sk_nil 2 136582938925 1786934785981982 349 NB (by decide +kernel) rfl (by decide))

private theorem nearL368 : Good true 2 141347103925 1849174223114738 355 NB :=
  (chkN_sound [] sk_nil 2 141347103925 1849174223114738 355 NB (by decide +kernel) rfl (by decide))

private theorem nearL369 : Good true 2 146192940325 1912479099970166 361 NB :=
  (chkN_sound [] sk_nil 2 146192940325 1912479099970166 361 NB (by decide +kernel) rfl (by decide))

private theorem nearL370 : Good true 2 409491325 5356794161212 363 NB :=
  (chkN_sound [] sk_nil 2 409491325 5356794161212 363 NB (by decide +kernel) rfl (by decide))

private theorem nearL371 : Good true 2 416297275 5445580804768 369 NB :=
  (chkN_sound [] sk_nil 2 416297275 5445580804768 369 NB (by decide +kernel) rfl (by decide))

private theorem nearL372 : Good true 2 171647193325 2244985080087386 391 NB :=
  (chkN_sound [] sk_nil 2 171647193325 2244985080087386 391 NB (by decide +kernel) rfl (by decide))

private theorem nearL373 : Good true 2 443521075 5800727378992 393 NB :=
  (chkN_sound [] sk_nil 2 443521075 5800727378992 393 NB (by decide +kernel) rfl (by decide))

private theorem nearL374 : Good true 2 477550825 6244660596772 423 NB :=
  (chkN_sound [] sk_nil 2 477550825 6244660596772 423 NB (by decide +kernel) rfl (by decide))

private theorem nearL375 : Good true 2 491162725 6422233883884 435 NB :=
  (chkN_sound [] sk_nil 2 491162725 6422233883884 435 NB (by decide +kernel) rfl (by decide))

private theorem nearL376 : Good true 2 216620910925 2832397513853882 439 NB :=
  (chkN_sound [] sk_nil 2 216620910925 2832397513853882 439 NB (by decide +kernel) rfl (by decide))

private theorem nearL377 : Good true 2 222610146925 2910618546826718 445 NB :=
  (chkN_sound [] sk_nil 2 222610146925 2910618546826718 445 NB (by decide +kernel) rfl (by decide))

private theorem nearL378 : Good true 2 228681054325 2989905019522226 451 NB :=
  (chkN_sound [] sk_nil 2 228681054325 2989905019522226 451 NB (by decide +kernel) rfl (by decide))

private theorem nearL379 : Good true 2 511580575 6688593814552 453 NB :=
  (chkN_sound [] sk_nil 2 511580575 6688593814552 453 NB (by decide +kernel) rfl (by decide))

private theorem nearL380 : Good true 2 518386525 6777380458108 459 NB :=
  (chkN_sound [] sk_nil 2 518386525 6777380458108 459 NB (by decide +kernel) rfl (by decide))

private theorem nearL381 : Good true 2 241067883325 3151674284081258 463 NB :=
  (chkN_sound [] sk_nil 2 241067883325 3151674284081258 463 NB (by decide +kernel) rfl (by decide))

private theorem nearL382 : Good true 2 525192475 6866167101664 465 NB :=
  (chkN_sound [] sk_nil 2 525192475 6866167101664 465 NB (by decide +kernel) rfl (by decide))

private theorem nearL383 : Good true 2 247383804925 3234157075944782 469 NB :=
  (chkN_sound [] sk_nil 2 247383804925 3234157075944782 469 NB (by decide +kernel) rfl (by decide))

private theorem nearL384 : Good true 3 1134325 14797773926 159 NB :=
  (good_split (chkN_sound [(2, 33949212925, 445457388494378, 175), (2, 36344907325, 476799073669646, 181), (2, 41381310325, 542678763188198, 193), (2, 218924725, 2870768141644, 195), (2, 44022018925, 577216767531482, 199), (2, 49548450325, 649489095386066, 211), (2, 239342575, 3137128072312, 213), (2, 252954475, 3314701359424, 225), (2, 58450632925, 765888385087982, 229), (2, 61581369925, 806819027767298, 235)] (sk_cons nearL345 (sk_cons nearL346 (sk_cons nearL347 (sk_cons nearL348 (sk_cons nearL349 (sk_cons nearL350 (sk_cons nearL351 (sk_cons nearL352 (sk_cons nearL353 (sk_cons nearL354 sk_nil)))))))))) 3 1134325 14797773926 159 235 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 64793778325, 848815110169286, 241), (2, 273372325, 3581061290092, 243), (2, 71463609325, 936003594141278, 253), (2, 286984225, 3758634577204, 255), (2, 74921031925, 981195995711282, 259), (2, 78460125925, 1027453837003958, 265), (2, 82080891325, 1074777118019306, 271), (2, 314208025, 4113781151428, 279), (2, 321013975, 4202567794984, 285), (2, 109713048325, 1435872397361558, 313)] (sk_cons nearL355 (sk_cons nearL356 (sk_cons nearL357 (sk_cons nearL358 (sk_cons nearL359 (sk_cons nearL360 (sk_cons nearL361 (sk_cons nearL362 (sk_cons nearL363 (sk_cons nearL364 sk_nil)))))))))) 3 1134325 14797773926 235 313 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 375461575, 4912860943432, 333), (2, 382267525, 5001647586988, 339), (2, 136582938925, 1786934785981982, 349), (2, 141347103925, 1849174223114738, 355), (2, 146192940325, 1912479099970166, 361), (2, 409491325, 5356794161212, 363), (2, 416297275, 5445580804768, 369), (2, 171647193325, 2244985080087386, 391), (2, 443521075, 5800727378992, 393)] (sk_cons nearL365 (sk_cons nearL366 (sk_cons nearL367 (sk_cons nearL368 (sk_cons nearL369 (sk_cons nearL370 (sk_cons nearL371 (sk_cons nearL372 (sk_cons nearL373 sk_nil))))))))) 3 1134325 14797773926 313 397 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 477550825, 6244660596772, 423), (2, 491162725, 6422233883884, 435), (2, 216620910925, 2832397513853882, 439), (2, 222610146925, 2910618546826718, 445), (2, 228681054325, 2989905019522226, 451), (2, 511580575, 6688593814552, 453), (2, 518386525, 6777380458108, 459), (2, 241067883325, 3151674284081258, 463), (2, 525192475, 6866167101664, 465), (2, 247383804925, 3234157075944782, 469)] (sk_cons nearL374 (sk_cons nearL375 (sk_cons nearL376 (sk_cons nearL377 (sk_cons nearL378 (sk_cons nearL379 (sk_cons nearL380 (sk_cons nearL381 (sk_cons nearL382 (sk_cons nearL383 sk_nil)))))))))) 3 1134325 14797773926 397 469 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1134325 14797773926 469 NB (by decide +kernel) rfl (by decide))))))

private theorem nearL385 : Good true 2 32844178075 430947515562356 169 NB :=
  (chkN_sound [] sk_nil 2 32844178075 430947515562356 169 NB (by decide +kernel) rfl (by decide))

private theorem nearL386 : Good true 2 35246635075 462373491854924 175 NB :=
  (chkN_sound [] sk_nil 2 35246635075 462373491854924 175 NB (by decide +kernel) rfl (by decide))

private theorem nearL387 : Good true 2 37733884675 494905367606468 181 NB :=
  (chkN_sound [] sk_nil 2 37733884675 494905367606468 181 NB (by decide +kernel) rfl (by decide))

private theorem nearL388 : Good true 2 42962761675 563286817486484 193 NB :=
  (good_split (chkN_sound [] sk_nil 2 42962761675 563286817486484 193 1737 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 42962761675 563286817486484 1737 NB (by decide +kernel) rfl (by decide)))

private theorem nearL389 : Good true 2 227291275 2979784653352 195 NB :=
  (chkN_sound [] sk_nil 2 227291275 2979784653352 195 NB (by decide +kernel) rfl (by decide))

private theorem nearL390 : Good true 2 45704389075 599136391614956 199 NB :=
  (good_split (chkN_sound [] sk_nil 2 45704389075 599136391614956 199 1683 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 45704389075 599136391614956 1683 NB (by decide +kernel) rfl (by decide)))

private theorem nearL391 : Good true 2 51442021675 674153238248828 211 NB :=
  (chkN_sound [] sk_nil 2 51442021675 674153238248828 211 NB (by decide +kernel) rfl (by decide))

private theorem nearL392 : Good true 2 248489425 3256259518096 213 NB :=
  (chkN_sound [] sk_nil 2 248489425 3256259518096 213 NB (by decide +kernel) rfl (by decide))

private theorem nearL393 : Good true 2 262621525 3440576094592 225 NB :=
  (chkN_sound [] sk_nil 2 262621525 3440576094592 225 NB (by decide +kernel) rfl (by decide))

private theorem nearL394 : Good true 2 60684415075 794972754141956 229 NB :=
  (chkN_sound [] sk_nil 2 60684415075 794972754141956 229 NB (by decide +kernel) rfl (by decide))

private theorem nearL395 : Good true 2 63934798075 837457725024284 235 NB :=
  (chkN_sound [] sk_nil 2 63934798075 837457725024284 235 NB (by decide +kernel) rfl (by decide))

private theorem nearL396 : Good true 2 67269973675 881048595365588 241 NB :=
  (chkN_sound [] sk_nil 2 67269973675 881048595365588 241 NB (by decide +kernel) rfl (by decide))

private theorem nearL397 : Good true 2 283819675 3717050959336 243 NB :=
  (chkN_sound [] sk_nil 2 283819675 3717050959336 243 NB (by decide +kernel) rfl (by decide))

private theorem nearL398 : Good true 2 74194702675 971548034425124 253 NB :=
  (chkN_sound [] sk_nil 2 74194702675 971548034425124 253 NB (by decide +kernel) rfl (by decide))

private theorem nearL399 : Good true 2 297951775 3901367535832 255 NB :=
  (chkN_sound [] sk_nil 2 297951775 3901367535832 255 NB (by decide +kernel) rfl (by decide))

private theorem nearL400 : Good true 2 77784256075 1018456603143356 259 NB :=
  (chkN_sound [] sk_nil 2 77784256075 1018456603143356 259 NB (by decide +kernel) rfl (by decide))

private theorem nearL401 : Good true 2 326215975 4270000688824 279 NB :=
  (chkN_sound [] sk_nil 2 326215975 4270000688824 279 NB (by decide +kernel) rfl (by decide))

private theorem nearL402 : Good true 2 92990395675 1217149872606044 283 NB :=
  (chkN_sound [] sk_nil 2 92990395675 1217149872606044 283 NB (by decide +kernel) rfl (by decide))

private theorem nearL403 : Good true 2 333282025 4362158977072 285 NB :=
  (chkN_sound [] sk_nil 2 333282025 4362158977072 285 NB (by decide +kernel) rfl (by decide))

private theorem nearL404 : Good true 2 101102221075 1323131904091244 295 NB :=
  (chkN_sound [] sk_nil 2 101102221075 1323131904091244 295 NB (by decide +kernel) rfl (by decide))

private theorem nearL405 : Good true 2 368612275 4822950418312 315 NB :=
  (chkN_sound [] sk_nil 2 368612275 4822950418312 315 NB (by decide +kernel) rfl (by decide))

private theorem nearL406 : Good true 2 389810425 5099425283056 333 NB :=
  (chkN_sound [] sk_nil 2 389810425 5099425283056 333 NB (by decide +kernel) rfl (by decide))

private theorem nearL407 : Good true 2 396876475 5191583571304 339 NB :=
  (chkN_sound [] sk_nil 2 396876475 5191583571304 339 NB (by decide +kernel) rfl (by decide))

private theorem nearL408 : Good true 2 141802669075 1854793068993956 349 NB :=
  (chkN_sound [] sk_nil 2 141802669075 1854793068993956 349 NB (by decide +kernel) rfl (by decide))

private theorem nearL409 : Good true 2 146748904075 1919396029055804 355 NB :=
  (chkN_sound [] sk_nil 2 146748904075 1919396029055804 355 NB (by decide +kernel) rfl (by decide))

private theorem nearL410 : Good true 2 151779931675 1985104888576628 361 NB :=
  (chkN_sound [] sk_nil 2 151779931675 1985104888576628 361 NB (by decide +kernel) rfl (by decide))

private theorem nearL411 : Good true 2 425140675 5560216724296 363 NB :=
  (chkN_sound [] sk_nil 2 425140675 5560216724296 363 NB (by decide +kernel) rfl (by decide))

private theorem nearL412 : Good true 2 432206725 5652375012544 369 NB :=
  (chkN_sound [] sk_nil 2 432206725 5652375012544 369 NB (by decide +kernel) rfl (by decide))

private theorem nearL413 : Good true 2 195080686075 2550588145266356 409 NB :=
  (chkN_sound [] sk_nil 2 195080686075 2550588145266356 409 NB (by decide +kernel) rfl (by decide))

private theorem nearL414 : Good true 2 206753800675 2703017954028548 421 NB :=
  (chkN_sound [] sk_nil 2 206753800675 2703017954028548 421 NB (by decide +kernel) rfl (by decide))

private theorem nearL415 : Good true 2 495801175 6481799606776 423 NB :=
  (chkN_sound [] sk_nil 2 495801175 6481799606776 423 NB (by decide +kernel) rfl (by decide))

private theorem nearL416 : Good true 3 1177675 15359714708 165 NB :=
  (good_split (chkN_sound [(2, 32844178075, 430947515562356, 169), (2, 35246635075, 462373491854924, 175), (2, 37733884675, 494905367606468, 181), (2, 42962761675, 563286817486484, 193), (2, 227291275, 2979784653352, 195), (2, 45704389075, 599136391614956, 199), (2, 51442021675, 674153238248828, 211), (2, 248489425, 3256259518096, 213), (2, 262621525, 3440576094592, 225), (2, 60684415075, 794972754141956, 229)] (sk_cons nearL385 (sk_cons nearL386 (sk_cons nearL387 (sk_cons nearL388 (sk_cons nearL389 (sk_cons nearL390 (sk_cons nearL391 (sk_cons nearL392 (sk_cons nearL393 (sk_cons nearL394 sk_nil)))))))))) 3 1177675 15359714708 165 229 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 63934798075, 837457725024284, 235), (2, 67269973675, 881048595365588, 241), (2, 283819675, 3717050959336, 243), (2, 74194702675, 971548034425124, 253), (2, 297951775, 3901367535832, 255), (2, 77784256075, 1018456603143356, 259), (2, 326215975, 4270000688824, 279), (2, 92990395675, 1217149872606044, 283), (2, 333282025, 4362158977072, 285), (2, 101102221075, 1323131904091244, 295)] (sk_cons nearL395 (sk_cons nearL396 (sk_cons nearL397 (sk_cons nearL398 (sk_cons nearL399 (sk_cons nearL400 (sk_cons nearL401 (sk_cons nearL402 (sk_cons nearL403 (sk_cons nearL404 sk_nil)))))))))) 3 1177675 15359714708 229 295 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 368612275, 4822950418312, 315), (2, 389810425, 5099425283056, 333), (2, 396876475, 5191583571304, 339), (2, 141802669075, 1854793068993956, 349), (2, 146748904075, 1919396029055804, 355), (2, 151779931675, 1985104888576628, 361), (2, 425140675, 5560216724296, 363), (2, 432206725, 5652375012544, 369)] (sk_cons nearL405 (sk_cons nearL406 (sk_cons nearL407 (sk_cons nearL408 (sk_cons nearL409 (sk_cons nearL410 (sk_cons nearL411 (sk_cons nearL412 sk_nil)))))))) 3 1177675 15359714708 295 369 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 195080686075, 2550588145266356, 409), (2, 206753800675, 2703017954028548, 421), (2, 495801175, 6481799606776, 423)] (sk_cons nearL413 (sk_cons nearL414 (sk_cons nearL415 sk_nil))) 3 1177675 15359714708 369 423 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1177675 15359714708 423 NB (by decide +kernel) rfl (by decide))))))

private theorem nearL417 : Good true 2 36471142525 478246633124078 183 NB :=
  (good_split (chkN_sound [] sk_nil 2 36471142525 478246633124078 183 1847 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 36471142525 478246633124078 1847 NB (by decide +kernel) rfl (by decide)))

private theorem nearL418 : Good true 2 37680130675 494013005644652 189 NB :=
  (good_split (chkN_sound [] sk_nil 2 37680130675 494013005644652 189 1743 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 37680130675 494013005644652 1743 NB (by decide +kernel) rfl (by decide)))

private theorem nearL419 : Good true 2 38889118825 509779378165226 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 38889118825 509779378165226 195 1635 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 38889118825 509779378165226 1635 NB (by decide +kernel) rfl (by decide)))

private theorem nearL420 : Good true 2 42516083275 557078495726948 213 NB :=
  (chkN_sound [] sk_nil 2 42516083275 557078495726948 213 NB (by decide +kernel) rfl (by decide))

private theorem nearL421 : Good true 2 44934059575 588611240768096 225 NB :=
  (chkN_sound [] sk_nil 2 44934059575 588611240768096 225 NB (by decide +kernel) rfl (by decide))

private theorem nearL422 : Good true 2 48561024025 635910358329818 243 NB :=
  (chkN_sound [] sk_nil 2 48561024025 635910358329818 243 NB (by decide +kernel) rfl (by decide))

private theorem nearL423 : Good true 2 57023941075 746274965973836 285 NB :=
  (chkN_sound [] sk_nil 2 57023941075 746274965973836 285 NB (by decide +kernel) rfl (by decide))

private theorem nearL424 : Good true 2 63068881825 825106828576706 315 NB :=
  (chkN_sound [] sk_nil 2 63068881825 825106828576706 315 NB (by decide +kernel) rfl (by decide))

private theorem nearL425 : Good true 2 66695846275 872405946138428 333 NB :=
  (chkN_sound [] sk_nil 2 66695846275 872405946138428 333 NB (by decide +kernel) rfl (by decide))

private theorem nearL426 : Good true 2 67904834425 888172318659002 339 NB :=
  (chkN_sound [] sk_nil 2 67904834425 888172318659002 339 NB (by decide +kernel) rfl (by decide))

private theorem nearL427 : Good true 2 93293585575 1219266141591056 465 NB :=
  (chkN_sound [] sk_nil 2 93293585575 1219266141591056 465 NB (by decide +kernel) rfl (by decide))

private theorem nearL428 : Good true 3 201498025 2627728753429 169 NB :=
  (good_split (chkN_sound [(2, 36471142525, 478246633124078, 183), (2, 37680130675, 494013005644652, 189), (2, 38889118825, 509779378165226, 195), (2, 42516083275, 557078495726948, 213), (2, 44934059575, 588611240768096, 225), (2, 48561024025, 635910358329818, 243), (2, 57023941075, 746274965973836, 285), (2, 63068881825, 825106828576706, 315), (2, 66695846275, 872405946138428, 333), (2, 67904834425, 888172318659002, 339)] (sk_cons nearL417 (sk_cons nearL418 (sk_cons nearL419 (sk_cons nearL420 (sk_cons nearL421 (sk_cons nearL422 (sk_cons nearL423 (sk_cons nearL424 (sk_cons nearL425 (sk_cons nearL426 sk_nil)))))))))) 3 201498025 2627728753429 169 339 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 93293585575, 1219266141591056, 465)] (sk_cons nearL427 sk_nil) 3 201498025 2627728753429 339 NB (by decide +kernel) rfl (by decide)))

private theorem nearL429 : Good true 2 39138901525 513121801936562 183 NB :=
  (good_split (chkN_sound [] sk_nil 2 39138901525 513121801936562 183 1703 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 39138901525 513121801936562 1703 NB (by decide +kernel) rfl (by decide)))

private theorem nearL430 : Good true 2 40436323675 530037905297108 189 NB :=
  (good_split (chkN_sound [] sk_nil 2 40436323675 530037905297108 189 1659 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 40436323675 530037905297108 1659 NB (by decide +kernel) rfl (by decide)))

private theorem nearL431 : Good true 2 41733745825 546954008657654 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 41733745825 546954008657654 195 1547 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 41733745825 546954008657654 1547 NB (by decide +kernel) rfl (by decide)))

private theorem nearL432 : Good true 2 45626012275 597702318739292 213 NB :=
  (chkN_sound [] sk_nil 2 45626012275 597702318739292 213 NB (by decide +kernel) rfl (by decide))

private theorem nearL433 : Good true 2 48220856575 631534525460384 225 NB :=
  (chkN_sound [] sk_nil 2 48220856575 631534525460384 225 NB (by decide +kernel) rfl (by decide))

private theorem nearL434 : Good true 2 59897655925 783779455705298 279 NB :=
  (chkN_sound [] sk_nil 2 59897655925 783779455705298 279 NB (by decide +kernel) rfl (by decide))

private theorem nearL435 : Good true 2 61195078075 800695559065844 285 NB :=
  (chkN_sound [] sk_nil 2 61195078075 800695559065844 285 NB (by decide +kernel) rfl (by decide))

private theorem nearL436 : Good true 2 67682188825 885276075868574 315 NB :=
  (chkN_sound [] sk_nil 2 67682188825 885276075868574 315 NB (by decide +kernel) rfl (by decide))

private theorem nearL437 : Good true 2 71574455275 936024385950212 333 NB :=
  (chkN_sound [] sk_nil 2 71574455275 936024385950212 333 NB (by decide +kernel) rfl (by decide))

private theorem nearL438 : Good true 3 216237025 2819350560091 175 NB :=
  (good_split (chkN_sound [(2, 39138901525, 513121801936562, 183), (2, 40436323675, 530037905297108, 189), (2, 41733745825, 546954008657654, 195), (2, 45626012275, 597702318739292, 213), (2, 48220856575, 631534525460384, 225), (2, 59897655925, 783779455705298, 279), (2, 61195078075, 800695559065844, 285), (2, 67682188825, 885276075868574, 315), (2, 71574455275, 936024385950212, 333)] (sk_cons nearL429 (sk_cons nearL430 (sk_cons nearL431 (sk_cons nearL432 (sk_cons nearL433 (sk_cons nearL434 (sk_cons nearL435 (sk_cons nearL436 (sk_cons nearL437 sk_nil))))))))) 3 216237025 2819350560091 175 337 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 216237025 2819350560091 337 NB (by decide +kernel) rfl (by decide)))

private theorem nearL439 : Good true 2 41900816725 549224249416934 183 NB :=
  (good_split (chkN_sound [] sk_nil 2 41900816725 549224249416934 183 1619 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 41900816725 549224249416934 1619 NB (by decide +kernel) rfl (by decide)))

private theorem nearL440 : Good true 2 43289794075 567330543353756 189 NB :=
  (chkN_sound [] sk_nil 2 43289794075 567330543353756 189 NB (by decide +kernel) rfl (by decide))

private theorem nearL441 : Good true 2 44678771425 585436837290578 195 NB :=
  (chkN_sound [] sk_nil 2 44678771425 585436837290578 195 NB (by decide +kernel) rfl (by decide))

private theorem nearL442 : Good true 2 48845703475 639755719101044 213 NB :=
  (chkN_sound [] sk_nil 2 48845703475 639755719101044 213 NB (by decide +kernel) rfl (by decide))

private theorem nearL443 : Good true 2 51623658175 675968306974688 225 NB :=
  (chkN_sound [] sk_nil 2 51623658175 675968306974688 225 NB (by decide +kernel) rfl (by decide))

private theorem nearL444 : Good true 2 64124454325 838924952406086 279 NB :=
  (chkN_sound [] sk_nil 2 64124454325 838924952406086 279 NB (by decide +kernel) rfl (by decide))

private theorem nearL445 : Good true 2 65513431675 857031246342908 285 NB :=
  (chkN_sound [] sk_nil 2 65513431675 857031246342908 285 NB (by decide +kernel) rfl (by decide))

private theorem nearL446 : Good true 2 72458318425 947562716027018 315 NB :=
  (chkN_sound [] sk_nil 2 72458318425 947562716027018 315 NB (by decide +kernel) rfl (by decide))

private theorem nearL447 : Good true 2 76625250475 1001881597837484 333 NB :=
  (chkN_sound [] sk_nil 2 76625250475 1001881597837484 333 NB (by decide +kernel) rfl (by decide))

private theorem nearL448 : Good true 2 78014227825 1019987891774306 339 NB :=
  (chkN_sound [] sk_nil 2 78014227825 1019987891774306 339 NB (by decide +kernel) rfl (by decide))

private theorem nearL449 : Good true 3 231496225 3017715656137 181 NB :=
  (good_split (chkN_sound [(2, 41900816725, 549224249416934, 183), (2, 43289794075, 567330543353756, 189), (2, 44678771425, 585436837290578, 195), (2, 48845703475, 639755719101044, 213), (2, 51623658175, 675968306974688, 225), (2, 64124454325, 838924952406086, 279), (2, 65513431675, 857031246342908, 285), (2, 72458318425, 947562716027018, 315), (2, 76625250475, 1001881597837484, 333), (2, 78014227825, 1019987891774306, 339)] (sk_cons nearL439 (sk_cons nearL440 (sk_cons nearL441 (sk_cons nearL442 (sk_cons nearL443 (sk_cons nearL444 (sk_cons nearL445 (sk_cons nearL446 (sk_cons nearL447 (sk_cons nearL448 sk_nil)))))))))) 3 231496225 3017715656137 181 339 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 231496225 3017715656137 339 NB (by decide +kernel) rfl (by decide)))

private theorem nearL450 : Good true 2 47707115725 625110980381342 193 NB :=
  (chkN_sound [] sk_nil 2 47707115725 625110980381342 193 NB (by decide +kernel) rfl (by decide))

private theorem nearL451 : Good true 2 252390925 3306834188476 195 NB :=
  (chkN_sound [] sk_nil 2 252390925 3306834188476 195 NB (by decide +kernel) rfl (by decide))

private theorem nearL452 : Good true 2 50751499525 664895263865378 199 NB :=
  (chkN_sound [] sk_nil 2 50751499525 664895263865378 199 NB (by decide +kernel) rfl (by decide))

private theorem nearL453 : Good true 2 57122735725 748145666837114 211 NB :=
  (chkN_sound [] sk_nil 2 57122735725 748145666837114 211 NB (by decide +kernel) rfl (by decide))

private theorem nearL454 : Good true 2 275929975 3613653855448 213 NB :=
  (chkN_sound [] sk_nil 2 275929975 3613653855448 213 NB (by decide +kernel) rfl (by decide))

private theorem nearL455 : Good true 2 291622675 3818200300096 225 NB :=
  (chkN_sound [] sk_nil 2 291622675 3818200300096 225 NB (by decide +kernel) rfl (by decide))

private theorem nearL456 : Good true 2 67385761525 882225861303878 229 NB :=
  (chkN_sound [] sk_nil 2 67385761525 882225861303878 229 NB (by decide +kernel) rfl (by decide))

private theorem nearL457 : Good true 2 74698559725 977749050954494 241 NB :=
  (chkN_sound [] sk_nil 2 74698559725 977749050954494 241 NB (by decide +kernel) rfl (by decide))

private theorem nearL458 : Good true 2 315161725 4125019967068 243 NB :=
  (chkN_sound [] sk_nil 2 315161725 4125019967068 243 NB (by decide +kernel) rfl (by decide))

private theorem nearL459 : Good true 2 82387982725 1078181355276662 253 NB :=
  (chkN_sound [] sk_nil 2 82387982725 1078181355276662 253 NB (by decide +kernel) rfl (by decide))

private theorem nearL460 : Good true 2 330854425 4329566411716 255 NB :=
  (chkN_sound [] sk_nil 2 330854425 4329566411716 255 NB (by decide +kernel) rfl (by decide))

private theorem nearL461 : Good true 2 94628288725 1238034401769074 271 NB :=
  (chkN_sound [] sk_nil 2 94628288725 1238034401769074 271 NB (by decide +kernel) rfl (by decide))

private theorem nearL462 : Good true 2 362239825 4738659301012 279 NB :=
  (chkN_sound [] sk_nil 2 362239825 4738659301012 279 NB (by decide +kernel) rfl (by decide))

private theorem nearL463 : Good true 2 103259273725 1350739492770122 283 NB :=
  (chkN_sound [] sk_nil 2 103259273725 1350739492770122 283 NB (by decide +kernel) rfl (by decide))

private theorem nearL464 : Good true 2 370086175 4840932523336 285 NB :=
  (chkN_sound [] sk_nil 2 370086175 4840932523336 285 NB (by decide +kernel) rfl (by decide))

private theorem nearL465 : Good true 2 112266883525 1468353698442722 295 NB :=
  (chkN_sound [] sk_nil 2 112266883525 1468353698442722 295 NB (by decide +kernel) rfl (by decide))

private theorem nearL466 : Good true 2 126484469725 1653979596960782 313 NB :=
  (chkN_sound [] sk_nil 2 126484469725 1653979596960782 313 NB (by decide +kernel) rfl (by decide))

private theorem nearL467 : Good true 2 409317925 5352298634956 315 NB :=
  (chkN_sound [] sk_nil 2 409317925 5352298634956 315 NB (by decide +kernel) rfl (by decide))

private theorem nearL468 : Good true 2 131411977525 1718309453802578 319 NB :=
  (chkN_sound [] sk_nil 2 131411977525 1718309453802578 319 NB (by decide +kernel) rfl (by decide))

private theorem nearL469 : Good true 2 432856975 5659118301928 333 NB :=
  (chkN_sound [] sk_nil 2 432856975 5659118301928 333 NB (by decide +kernel) rfl (by decide))

private theorem nearL470 : Good true 2 191828872525 2506938271142942 385 NB :=
  (chkN_sound [] sk_nil 2 191828872525 2506938271142942 385 NB (by decide +kernel) rfl (by decide))

private theorem nearL471 : Good true 2 197886254725 2585995471999394 391 NB :=
  (chkN_sound [] sk_nil 2 197886254725 2585995471999394 391 NB (by decide +kernel) rfl (by decide))

private theorem nearL472 : Good true 2 511320475 6681850525168 393 NB :=
  (chkN_sound [] sk_nil 2 511320475 6681850525168 393 NB (by decide +kernel) rfl (by decide))

private theorem nearL473 : Good true 2 519166825 6784123747492 399 NB :=
  (chkN_sound [] sk_nil 2 519166825 6784123747492 399 NB (by decide +kernel) rfl (by decide))

private theorem nearL474 : Good true 2 210283487725 2747791709715962 403 NB :=
  (chkN_sound [] sk_nil 2 210283487725 2747791709715962 403 NB (by decide +kernel) rfl (by decide))

private theorem nearL475 : Good true 2 216623338525 2830530746576078 409 NB :=
  (chkN_sound [] sk_nil 2 216623338525 2830530746576078 409 NB (by decide +kernel) rfl (by decide))

private theorem nearL476 : Good true 2 229585508725 2999690656299974 421 NB :=
  (chkN_sound [] sk_nil 2 229585508725 2999690656299974 421 NB (by decide +kernel) rfl (by decide))

private theorem nearL477 : Good true 2 550552225 7193216636788 423 NB :=
  (chkN_sound [] sk_nil 2 550552225 7193216636788 423 NB (by decide +kernel) rfl (by decide))

private theorem nearL478 : Good true 2 242924303725 3173759680695422 433 NB :=
  (chkN_sound [] sk_nil 2 242924303725 3173759680695422 433 NB (by decide +kernel) rfl (by decide))

private theorem nearL479 : Good true 2 566244925 7397763081436 435 NB :=
  (chkN_sound [] sk_nil 2 566244925 7397763081436 435 NB (by decide +kernel) rfl (by decide))

private theorem nearL480 : Good true 3 1307725 17045537054 183 NB :=
  (good_split (chkN_sound [(2, 47707115725, 625110980381342, 193), (2, 252390925, 3306834188476, 195), (2, 50751499525, 664895263865378, 199), (2, 57122735725, 748145666837114, 211), (2, 275929975, 3613653855448, 213), (2, 291622675, 3818200300096, 225), (2, 67385761525, 882225861303878, 229), (2, 74698559725, 977749050954494, 241), (2, 315161725, 4125019967068, 243), (2, 82387982725, 1078181355276662, 253)] (sk_cons nearL450 (sk_cons nearL451 (sk_cons nearL452 (sk_cons nearL453 (sk_cons nearL454 (sk_cons nearL455 (sk_cons nearL456 (sk_cons nearL457 (sk_cons nearL458 (sk_cons nearL459 sk_nil)))))))))) 3 1307725 17045537054 183 253 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 330854425, 4329566411716, 255), (2, 94628288725, 1238034401769074, 271), (2, 362239825, 4738659301012, 279), (2, 103259273725, 1350739492770122, 283), (2, 370086175, 4840932523336, 285), (2, 112266883525, 1468353698442722, 295), (2, 126484469725, 1653979596960782, 313), (2, 409317925, 5352298634956, 315), (2, 131411977525, 1718309453802578, 319), (2, 432856975, 5659118301928, 333)] (sk_cons nearL460 (sk_cons nearL461 (sk_cons nearL462 (sk_cons nearL463 (sk_cons nearL464 (sk_cons nearL465 (sk_cons nearL466 (sk_cons nearL467 (sk_cons nearL468 (sk_cons nearL469 sk_nil)))))))))) 3 1307725 17045537054 253 333 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 191828872525, 2506938271142942, 385), (2, 197886254725, 2585995471999394, 391), (2, 511320475, 6681850525168, 393), (2, 519166825, 6784123747492, 399), (2, 210283487725, 2747791709715962, 403), (2, 216623338525, 2830530746576078, 409), (2, 229585508725, 2999690656299974, 421), (2, 550552225, 7193216636788, 423), (2, 242924303725, 3173759680695422, 433), (2, 566244925, 7397763081436, 435)] (sk_cons nearL470 (sk_cons nearL471 (sk_cons nearL472 (sk_cons nearL473 (sk_cons nearL474 (sk_cons nearL475 (sk_cons nearL476 (sk_cons nearL477 (sk_cons nearL478 (sk_cons nearL479 sk_nil)))))))))) 3 1307725 17045537054 333 435 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1307725 17045537054 435 NB (by decide +kernel) rfl (by decide)))))

private theorem nearL481 : Good true 2 49288567075 645719034679628 193 NB :=
  (chkN_sound [] sk_nil 2 49288567075 645719034679628 193 NB (by decide +kernel) rfl (by decide))

private theorem nearL482 : Good true 2 260757475 3415850700184 195 NB :=
  (chkN_sound [] sk_nil 2 260757475 3415850700184 195 NB (by decide +kernel) rfl (by decide))

private theorem nearL483 : Good true 2 52433869675 686814887948852 199 NB :=
  (chkN_sound [] sk_nil 2 52433869675 686814887948852 199 NB (by decide +kernel) rfl (by decide))

private theorem nearL484 : Good true 2 59016307075 772809809699876 211 NB :=
  (chkN_sound [] sk_nil 2 59016307075 772809809699876 211 NB (by decide +kernel) rfl (by decide))

private theorem nearL485 : Good true 2 285076825 3732785301232 213 NB :=
  (chkN_sound [] sk_nil 2 285076825 3732785301232 213 NB (by decide +kernel) rfl (by decide))

private theorem nearL486 : Good true 2 301289725 3944075035264 225 NB :=
  (chkN_sound [] sk_nil 2 301289725 3944075035264 225 NB (by decide +kernel) rfl (by decide))

private theorem nearL487 : Good true 2 77174755075 1009982536150796 241 NB :=
  (chkN_sound [] sk_nil 2 77174755075 1009982536150796 241 NB (by decide +kernel) rfl (by decide))

private theorem nearL488 : Good true 2 85119076075 1113725795560508 253 NB :=
  (chkN_sound [] sk_nil 2 85119076075 1113725795560508 253 NB (by decide +kernel) rfl (by decide))

private theorem nearL489 : Good true 2 341821975 4472299370344 255 NB :=
  (chkN_sound [] sk_nil 2 341821975 4472299370344 255 NB (by decide +kernel) rfl (by decide))

private theorem nearL490 : Good true 2 89237152675 1167499032871652 259 NB :=
  (chkN_sound [] sk_nil 2 89237152675 1167499032871652 259 NB (by decide +kernel) rfl (by decide))

private theorem nearL491 : Good true 2 374247775 4894878838408 279 NB :=
  (chkN_sound [] sk_nil 2 374247775 4894878838408 279 NB (by decide +kernel) rfl (by decide))

private theorem nearL492 : Good true 2 382354225 5000523705424 285 NB :=
  (chkN_sound [] sk_nil 2 382354225 5000523705424 285 NB (by decide +kernel) rfl (by decide))

private theorem nearL493 : Good true 2 115988437675 1516760963226548 295 NB :=
  (chkN_sound [] sk_nil 2 115988437675 1516760963226548 295 NB (by decide +kernel) rfl (by decide))

private theorem nearL494 : Good true 2 130677325075 1708506396860588 313 NB :=
  (chkN_sound [] sk_nil 2 130677325075 1708506396860588 313 NB (by decide +kernel) rfl (by decide))

private theorem nearL495 : Good true 2 422886475 5528748040504 315 NB :=
  (chkN_sound [] sk_nil 2 422886475 5528748040504 315 NB (by decide +kernel) rfl (by decide))

private theorem nearL496 : Good true 2 135768175675 1774957018213652 319 NB :=
  (chkN_sound [] sk_nil 2 135768175675 1774957018213652 319 NB (by decide +kernel) rfl (by decide))

private theorem nearL497 : Good true 2 140956303675 1842675377970908 325 NB :=
  (chkN_sound [] sk_nil 2 140956303675 1842675377970908 325 NB (by decide +kernel) rfl (by decide))

private theorem nearL498 : Good true 2 447205825 5845682641552 333 NB :=
  (chkN_sound [] sk_nil 2 447205825 5845682641552 333 NB (by decide +kernel) rfl (by decide))

private theorem nearL499 : Good true 2 455312275 5951327508568 339 NB :=
  (chkN_sound [] sk_nil 2 455312275 5951327508568 339 NB (by decide +kernel) rfl (by decide))

private theorem nearL500 : Good true 2 162681589675 2126226201041852 349 NB :=
  (chkN_sound [] sk_nil 2 162681589675 2126226201041852 349 NB (by decide +kernel) rfl (by decide))

private theorem nearL501 : Good true 2 536376775 7007776178728 399 NB :=
  (chkN_sound [] sk_nil 2 536376775 7007776178728 399 NB (by decide +kernel) rfl (by decide))

private theorem nearL502 : Good true 2 223804222675 2923844947012652 409 NB :=
  (chkN_sound [] sk_nil 2 223804222675 2923844947012652 409 NB (by decide +kernel) rfl (by decide))

private theorem nearL503 : Good true 2 237196078075 3098581557057116 421 NB :=
  (chkN_sound [] sk_nil 2 237196078075 3098581557057116 421 NB (by decide +kernel) rfl (by decide))

private theorem nearL504 : Good true 2 568802575 7430355646792 423 NB :=
  (chkN_sound [] sk_nil 2 568802575 7430355646792 423 NB (by decide +kernel) rfl (by decide))

private theorem nearL505 : Good true 2 585015475 7641645380824 435 NB :=
  (chkN_sound [] sk_nil 2 585015475 7641645380824 435 NB (by decide +kernel) rfl (by decide))

private theorem nearL506 : Good true 3 1351075 17607477836 189 NB :=
  (good_split (chkN_sound [(2, 49288567075, 645719034679628, 193), (2, 260757475, 3415850700184, 195), (2, 52433869675, 686814887948852, 199), (2, 59016307075, 772809809699876, 211), (2, 285076825, 3732785301232, 213), (2, 301289725, 3944075035264, 225), (2, 77174755075, 1009982536150796, 241), (2, 85119076075, 1113725795560508, 253), (2, 341821975, 4472299370344, 255), (2, 89237152675, 1167499032871652, 259)] (sk_cons nearL481 (sk_cons nearL482 (sk_cons nearL483 (sk_cons nearL484 (sk_cons nearL485 (sk_cons nearL486 (sk_cons nearL487 (sk_cons nearL488 (sk_cons nearL489 (sk_cons nearL490 sk_nil)))))))))) 3 1351075 17607477836 189 259 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 374247775, 4894878838408, 279), (2, 382354225, 5000523705424, 285), (2, 115988437675, 1516760963226548, 295), (2, 130677325075, 1708506396860588, 313), (2, 422886475, 5528748040504, 315), (2, 135768175675, 1774957018213652, 319), (2, 140956303675, 1842675377970908, 325), (2, 447205825, 5845682641552, 333), (2, 455312275, 5951327508568, 339), (2, 162681589675, 2126226201041852, 349)] (sk_cons nearL491 (sk_cons nearL492 (sk_cons nearL493 (sk_cons nearL494 (sk_cons nearL495 (sk_cons nearL496 (sk_cons nearL497 (sk_cons nearL498 (sk_cons nearL499 (sk_cons nearL500 sk_nil)))))))))) 3 1351075 17607477836 259 349 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 536376775, 7007776178728, 399), (2, 223804222675, 2923844947012652, 409), (2, 237196078075, 3098581557057116, 421), (2, 568802575, 7430355646792, 423), (2, 585015475, 7641645380824, 435)] (sk_cons nearL501 (sk_cons nearL502 (sk_cons nearL503 (sk_cons nearL504 (sk_cons nearL505 sk_nil))))) 3 1351075 17607477836 349 435 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1351075 17607477836 435 NB (by decide +kernel) rfl (by decide)))))

private theorem nearL507 : Good true 2 50870018425 666327088977914 195 NB :=
  (chkN_sound [] sk_nil 2 50870018425 666327088977914 195 NB (by decide +kernel) rfl (by decide))

private theorem nearL508 : Good true 2 55614372475 728151251872772 213 NB :=
  (chkN_sound [] sk_nil 2 55614372475 728151251872772 213 NB (by decide +kernel) rfl (by decide))

private theorem nearL509 : Good true 2 66684531925 872407631960774 255 NB :=
  (chkN_sound [] sk_nil 2 66684531925 872407631960774 255 NB (by decide +kernel) rfl (by decide))

private theorem nearL510 : Good true 2 73010337325 954839849153918 279 NB :=
  (chkN_sound [] sk_nil 2 73010337325 954839849153918 279 NB (by decide +kernel) rfl (by decide))

private theorem nearL511 : Good true 2 74591788675 975447903452204 285 NB :=
  (chkN_sound [] sk_nil 2 74591788675 975447903452204 285 NB (by decide +kernel) rfl (by decide))

private theorem nearL512 : Good true 2 82499045425 1078488174943634 315 NB :=
  (chkN_sound [] sk_nil 2 82499045425 1078488174943634 315 NB (by decide +kernel) rfl (by decide))

private theorem nearL513 : Good true 2 87243399475 1140312337838492 333 NB :=
  (chkN_sound [] sk_nil 2 87243399475 1140312337838492 333 NB (by decide +kernel) rfl (by decide))

private theorem nearL514 : Good true 2 88824850825 1160920392136778 339 NB :=
  (chkN_sound [] sk_nil 2 88824850825 1160920392136778 339 NB (by decide +kernel) rfl (by decide))

private theorem nearL515 : Good true 2 95150656225 1243352609329922 363 NB :=
  (chkN_sound [] sk_nil 2 95150656225 1243352609329922 363 NB (by decide +kernel) rfl (by decide))

private theorem nearL516 : Good true 2 96732107575 1263960663628208 369 NB :=
  (chkN_sound [] sk_nil 2 96732107575 1263960663628208 369 NB (by decide +kernel) rfl (by decide))

private theorem nearL517 : Good true 3 263575225 3434675716381 193 NB :=
  (good_split (chkN_sound [(2, 50870018425, 666327088977914, 195), (2, 55614372475, 728151251872772, 213), (2, 66684531925, 872407631960774, 255), (2, 73010337325, 954839849153918, 279), (2, 74591788675, 975447903452204, 285), (2, 82499045425, 1078488174943634, 315), (2, 87243399475, 1140312337838492, 333), (2, 88824850825, 1160920392136778, 339), (2, 95150656225, 1243352609329922, 363), (2, 96732107575, 1263960663628208, 369)] (sk_cons nearL507 (sk_cons nearL508 (sk_cons nearL509 (sk_cons nearL510 (sk_cons nearL511 (sk_cons nearL512 (sk_cons nearL513 (sk_cons nearL514 (sk_cons nearL515 (sk_cons nearL516 sk_nil)))))))))) 3 263575225 3434675716381 193 369 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 263575225 3434675716381 369 NB (by decide +kernel) rfl (by decide)))

private theorem nearL518 : Good true 2 54116239825 708734512032326 199 NB :=
  (chkN_sound [] sk_nil 2 54116239825 708734512032326 199 NB (by decide +kernel) rfl (by decide))

private theorem nearL519 : Good true 2 60909878425 797473952562638 211 NB :=
  (chkN_sound [] sk_nil 2 60909878425 797473952562638 211 NB (by decide +kernel) rfl (by decide))

private theorem nearL520 : Good true 2 294223675 3851916747016 213 NB :=
  (chkN_sound [] sk_nil 2 294223675 3851916747016 213 NB (by decide +kernel) rfl (by decide))

private theorem nearL521 : Good true 2 310956775 4069949770432 225 NB :=
  (chkN_sound [] sk_nil 2 310956775 4069949770432 225 NB (by decide +kernel) rfl (by decide))

private theorem nearL522 : Good true 2 79650950425 1042216021347098 241 NB :=
  (chkN_sound [] sk_nil 2 79650950425 1042216021347098 241 NB (by decide +kernel) rfl (by decide))

private theorem nearL523 : Good true 2 336056425 4396999305556 243 NB :=
  (chkN_sound [] sk_nil 2 336056425 4396999305556 243 NB (by decide +kernel) rfl (by decide))

private theorem nearL524 : Good true 2 87850169425 1149270235844354 253 NB :=
  (chkN_sound [] sk_nil 2 87850169425 1149270235844354 253 NB (by decide +kernel) rfl (by decide))

private theorem nearL525 : Good true 2 352789525 4615032328972 255 NB :=
  (chkN_sound [] sk_nil 2 352789525 4615032328972 255 NB (by decide +kernel) rfl (by decide))

private theorem nearL526 : Good true 2 92100376825 1204759640303726 259 NB :=
  (chkN_sound [] sk_nil 2 92100376825 1204759640303726 259 NB (by decide +kernel) rfl (by decide))

private theorem nearL527 : Good true 2 96450982825 1261557242903594 265 NB :=
  (chkN_sound [] sk_nil 2 96450982825 1261557242903594 265 NB (by decide +kernel) rfl (by decide))

private theorem nearL528 : Good true 2 436455025 5705197446052 315 NB :=
  (chkN_sound [] sk_nil 2 436455025 5705197446052 315 NB (by decide +kernel) rfl (by decide))

private theorem nearL529 : Good true 2 140124373825 1831604582624726 319 NB :=
  (chkN_sound [] sk_nil 2 140124373825 1831604582624726 319 NB (by decide +kernel) rfl (by decide))

private theorem nearL530 : Good true 2 145478965825 1901484166629554 325 NB :=
  (chkN_sound [] sk_nil 2 145478965825 1901484166629554 325 NB (by decide +kernel) rfl (by decide))

private theorem nearL531 : Good true 2 461554675 6032246981176 333 NB :=
  (chkN_sound [] sk_nil 2 461554675 6032246981176 333 NB (by decide +kernel) rfl (by decide))

private theorem nearL532 : Good true 2 469921225 6141263492884 339 NB :=
  (chkN_sound [] sk_nil 2 469921225 6141263492884 339 NB (by decide +kernel) rfl (by decide))

private theorem nearL533 : Good true 2 167901319825 2194084484053826 349 NB :=
  (chkN_sound [] sk_nil 2 167901319825 2194084484053826 349 NB (by decide +kernel) rfl (by decide))

private theorem nearL534 : Good true 2 173757904825 2270505058761134 355 NB :=
  (chkN_sound [] sk_nil 2 173757904825 2270505058761134 355 NB (by decide +kernel) rfl (by decide))

private theorem nearL535 : Good true 2 179714888425 2348233831608938 361 NB :=
  (chkN_sound [] sk_nil 2 179714888425 2348233831608938 361 NB (by decide +kernel) rfl (by decide))

private theorem nearL536 : Good true 2 503387425 6577329539716 363 NB :=
  (chkN_sound [] sk_nil 2 503387425 6577329539716 363 NB (by decide +kernel) rfl (by decide))

private theorem nearL537 : Good true 2 511753975 6686346051424 369 NB :=
  (chkN_sound [] sk_nil 2 511753975 6686346051424 369 NB (by decide +kernel) rfl (by decide))

private theorem nearL538 : Good true 3 1394425 18169418618 195 NB :=
  (good_split (chkN_sound [(2, 54116239825, 708734512032326, 199), (2, 60909878425, 797473952562638, 211), (2, 294223675, 3851916747016, 213), (2, 310956775, 4069949770432, 225), (2, 79650950425, 1042216021347098, 241), (2, 336056425, 4396999305556, 243), (2, 87850169425, 1149270235844354, 253), (2, 352789525, 4615032328972, 255), (2, 92100376825, 1204759640303726, 259), (2, 96450982825, 1261557242903594, 265)] (sk_cons nearL518 (sk_cons nearL519 (sk_cons nearL520 (sk_cons nearL521 (sk_cons nearL522 (sk_cons nearL523 (sk_cons nearL524 (sk_cons nearL525 (sk_cons nearL526 (sk_cons nearL527 sk_nil)))))))))) 3 1394425 18169418618 195 265 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 1394425 18169418618 265 283 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 436455025, 5705197446052, 315), (2, 140124373825, 1831604582624726, 319), (2, 145478965825, 1901484166629554, 325), (2, 461554675, 6032246981176, 333), (2, 469921225, 6141263492884, 339), (2, 167901319825, 2194084484053826, 349), (2, 173757904825, 2270505058761134, 355), (2, 179714888425, 2348233831608938, 361), (2, 503387425, 6577329539716, 363), (2, 511753975, 6686346051424, 369)] (sk_cons nearL528 (sk_cons nearL529 (sk_cons nearL530 (sk_cons nearL531 (sk_cons nearL532 (sk_cons nearL533 (sk_cons nearL534 (sk_cons nearL535 (sk_cons nearL536 (sk_cons nearL537 sk_nil)))))))))) 3 1394425 18169418618 283 369 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1394425 18169418618 369 NB (by decide +kernel) rfl (by decide)))))

private theorem nearL539 : Good true 2 67575201025 884091504700118 243 NB :=
  (chkN_sound [] sk_nil 2 67575201025 884091504700118 243 NB (by decide +kernel) rfl (by decide))

private theorem nearL540 : Good true 2 70939941325 927930752867066 255 NB :=
  (chkN_sound [] sk_nil 2 70939941325 927930752867066 255 NB (by decide +kernel) rfl (by decide))

private theorem nearL541 : Good true 2 77669421925 1015609249200962 279 NB :=
  (chkN_sound [] sk_nil 2 77669421925 1015609249200962 279 NB (by decide +kernel) rfl (by decide))

private theorem nearL542 : Good true 2 79351792075 1037528873284436 285 NB :=
  (chkN_sound [] sk_nil 2 79351792075 1037528873284436 285 NB (by decide +kernel) rfl (by decide))

private theorem nearL543 : Good true 2 87763642825 1147126993701806 315 NB :=
  (chkN_sound [] sk_nil 2 87763642825 1147126993701806 315 NB (by decide +kernel) rfl (by decide))

private theorem nearL544 : Good true 2 92810753275 1212885865952228 333 NB :=
  (chkN_sound [] sk_nil 2 92810753275 1212885865952228 333 NB (by decide +kernel) rfl (by decide))

private theorem nearL545 : Good true 2 94493123425 1234805490035702 339 NB :=
  (chkN_sound [] sk_nil 2 94493123425 1234805490035702 339 NB (by decide +kernel) rfl (by decide))

private theorem nearL546 : Good true 2 102904974175 1344403610453072 369 NB :=
  (chkN_sound [] sk_nil 2 102904974175 1344403610453072 369 NB (by decide +kernel) rfl (by decide))

private theorem nearL547 : Good true 3 280395025 3653270680579 199 NB :=
  (good_split (chkN_sound [(2, 67575201025, 884091504700118, 243), (2, 70939941325, 927930752867066, 255), (2, 77669421925, 1015609249200962, 279), (2, 79351792075, 1037528873284436, 285), (2, 87763642825, 1147126993701806, 315), (2, 92810753275, 1212885865952228, 333), (2, 94493123425, 1234805490035702, 339), (2, 102904974175, 1344403610453072, 369)] (sk_cons nearL539 (sk_cons nearL540 (sk_cons nearL541 (sk_cons nearL542 (sk_cons nearL543 (sk_cons nearL544 (sk_cons nearL545 (sk_cons nearL546 sk_nil)))))))) 3 280395025 3653270680579 199 389 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 280395025 3653270680579 389 NB (by decide +kernel) rfl (by decide)))

private theorem nearL548 : Good true 2 79845591925 1044115381190258 255 NB :=
  (chkN_sound [] sk_nil 2 79845591925 1044115381190258 255 NB (by decide +kernel) rfl (by decide))

private theorem nearL549 : Good true 2 87419877325 1142771952641306 279 NB :=
  (chkN_sound [] sk_nil 2 87419877325 1142771952641306 279 NB (by decide +kernel) rfl (by decide))

private theorem nearL550 : Good true 3 315595225 4110690477127 211 NB :=
  (good_split (chkN_sound [(2, 79845591925, 1044115381190258, 255), (2, 87419877325, 1142771952641306, 279)] (sk_cons nearL548 (sk_cons nearL549 sk_nil)) 3 315595225 4110690477127 211 299 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 315595225 4110690477127 299 NB (by decide +kernel) rfl (by decide)))

private theorem nearL551 : Good true 2 339957925 4447573975936 225 NB :=
  (chkN_sound [] sk_nil 2 339957925 4447573975936 225 NB (by decide +kernel) rfl (by decide))

private theorem nearL552 : Good true 2 367398475 4804968313288 243 NB :=
  (chkN_sound [] sk_nil 2 367398475 4804968313288 243 NB (by decide +kernel) rfl (by decide))

private theorem nearL553 : Good true 2 96043449475 1255903556695892 253 NB :=
  (chkN_sound [] sk_nil 2 96043449475 1255903556695892 253 NB (by decide +kernel) rfl (by decide))

private theorem nearL554 : Good true 2 385692175 5043231204856 255 NB :=
  (chkN_sound [] sk_nil 2 385692175 5043231204856 255 NB (by decide +kernel) rfl (by decide))

private theorem nearL555 : Good true 2 100690049275 1316541462599948 259 NB :=
  (chkN_sound [] sk_nil 2 100690049275 1316541462599948 259 NB (by decide +kernel) rfl (by decide))

private theorem nearL556 : Good true 2 105446411275 1378608945853412 265 NB :=
  (chkN_sound [] sk_nil 2 105446411275 1378608945853412 265 NB (by decide +kernel) rfl (by decide))

private theorem nearL557 : Good true 2 110312535475 1442106006456284 271 NB :=
  (chkN_sound [] sk_nil 2 110312535475 1442106006456284 271 NB (by decide +kernel) rfl (by decide))

private theorem nearL558 : Good true 2 130874654275 1710390022361852 295 NB :=
  (chkN_sound [] sk_nil 2 130874654275 1710390022361852 295 NB (by decide +kernel) rfl (by decide))

private theorem nearL559 : Good true 2 147448746475 1926613596459812 313 NB :=
  (chkN_sound [] sk_nil 2 147448746475 1926613596459812 313 NB (by decide +kernel) rfl (by decide))

private theorem nearL560 : Good true 2 477160675 6234545662696 315 NB :=
  (chkN_sound [] sk_nil 2 477160675 6234545662696 315 NB (by decide +kernel) rfl (by decide))

private theorem nearL561 : Good true 2 153192968275 2001547275857948 319 NB :=
  (chkN_sound [] sk_nil 2 153192968275 2001547275857948 319 NB (by decide +kernel) rfl (by decide))

private theorem nearL562 : Good true 3 1524475 19855240964 213 NB :=
  (good_split (chkN_sound [(2, 339957925, 4447573975936, 225), (2, 367398475, 4804968313288, 243), (2, 96043449475, 1255903556695892, 253), (2, 385692175, 5043231204856, 255), (2, 100690049275, 1316541462599948, 259), (2, 105446411275, 1378608945853412, 265), (2, 110312535475, 1442106006456284, 271)] (sk_cons nearL551 (sk_cons nearL552 (sk_cons nearL553 (sk_cons nearL554 (sk_cons nearL555 (sk_cons nearL556 (sk_cons nearL557 sk_nil))))))) 3 1524475 19855240964 213 275 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 130874654275, 1710390022361852, 295), (2, 147448746475, 1926613596459812, 313), (2, 477160675, 6234545662696, 315), (2, 153192968275, 2001547275857948, 319)] (sk_cons nearL558 (sk_cons nearL559 (sk_cons nearL560 (sk_cons nearL561 sk_nil)))) 3 1524475 19855240964 275 331 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1524475 19855240964 331 NB (by decide +kernel) rfl (by decide))))

private theorem nearL563 : Good true 2 388293175 5076947651776 243 NB :=
  (chkN_sound [] sk_nil 2 388293175 5076947651776 243 NB (by decide +kernel) rfl (by decide))

private theorem nearL564 : Good true 2 101505636175 1326992437263584 253 NB :=
  (chkN_sound [] sk_nil 2 101505636175 1326992437263584 253 NB (by decide +kernel) rfl (by decide))

private theorem nearL565 : Good true 2 407627275 5328697122112 255 NB :=
  (chkN_sound [] sk_nil 2 407627275 5328697122112 255 NB (by decide +kernel) rfl (by decide))

private theorem nearL566 : Good true 2 106416497575 1391062677464096 259 NB :=
  (chkN_sound [] sk_nil 2 106416497575 1391062677464096 259 NB (by decide +kernel) rfl (by decide))

private theorem nearL567 : Good true 2 111443363575 1456643414486624 265 NB :=
  (chkN_sound [] sk_nil 2 111443363575 1456643414486624 265 NB (by decide +kernel) rfl (by decide))

private theorem nearL568 : Good true 2 116586234175 1523734648331168 271 NB :=
  (chkN_sound [] sk_nil 2 116586234175 1523734648331168 271 NB (by decide +kernel) rfl (by decide))

private theorem nearL569 : Good true 2 446295475 5832196062784 279 NB :=
  (chkN_sound [] sk_nil 2 446295475 5832196062784 279 NB (by decide +kernel) rfl (by decide))

private theorem nearL570 : Good true 2 127219989175 1662448606486304 283 NB :=
  (chkN_sound [] sk_nil 2 127219989175 1662448606486304 283 NB (by decide +kernel) rfl (by decide))

private theorem nearL571 : Good true 2 455962525 5958070797952 285 NB :=
  (chkN_sound [] sk_nil 2 455962525 5958070797952 285 NB (by decide +kernel) rfl (by decide))

private theorem nearL572 : Good true 2 138317762575 1807204551929504 295 NB :=
  (chkN_sound [] sk_nil 2 138317762575 1807204551929504 295 NB (by decide +kernel) rfl (by decide))

private theorem nearL573 : Good true 2 591301225 7720317090304 369 NB :=
  (chkN_sound [] sk_nil 2 591301225 7720317090304 369 NB (by decide +kernel) rfl (by decide))

private theorem nearL574 : Good true 2 236341649575 3085462487560544 385 NB :=
  (chkN_sound [] sk_nil 2 236341649575 3085462487560544 385 NB (by decide +kernel) rfl (by decide))

private theorem nearL575 : Good true 3 1611175 20979122528 225 NB :=
  (good_split (chkN_sound [(2, 388293175, 5076947651776, 243), (2, 101505636175, 1326992437263584, 253), (2, 407627275, 5328697122112, 255), (2, 106416497575, 1391062677464096, 259), (2, 111443363575, 1456643414486624, 265), (2, 116586234175, 1523734648331168, 271), (2, 446295475, 5832196062784, 279), (2, 127219989175, 1662448606486304, 283), (2, 455962525, 5958070797952, 285), (2, 138317762575, 1807204551929504, 295)] (sk_cons nearL563 (sk_cons nearL564 (sk_cons nearL565 (sk_cons nearL566 (sk_cons nearL567 (sk_cons nearL568 (sk_cons nearL569 (sk_cons nearL570 (sk_cons nearL571 (sk_cons nearL572 sk_nil)))))))))) 3 1611175 20979122528 225 295 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 591301225, 7720317090304, 369), (2, 236341649575, 3085462487560544, 385)] (sk_cons nearL573 (sk_cons nearL574 sk_nil)) 3 1611175 20979122528 295 NB (by decide +kernel) rfl (by decide)))

private theorem nearL576 : Good true 2 123230315275 1609335087653228 333 NB :=
  (chkN_sound [] sk_nil 2 123230315275 1609335087653228 333 NB (by decide +kernel) rfl (by decide))

private theorem nearL577 : Good true 2 125464097425 1638419456707202 339 NB :=
  (chkN_sound [] sk_nil 2 125464097425 1638419456707202 339 NB (by decide +kernel) rfl (by decide))

private theorem nearL578 : Good true 3 372297025 4847394842329 229 NB :=
  (good_split (chkN_sound [(2, 123230315275, 1609335087653228, 333), (2, 125464097425, 1638419456707202, 339)] (sk_cons nearL576 (sk_cons nearL577 sk_nil)) 3 372297025 4847394842329 229 341 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 372297025 4847394842329 341 NB (by decide +kernel) rfl (by decide)))

private theorem nearL579 : Good true 3 392238025 5106449542831 235 NB :=
  (good_split (chkN_sound [] sk_nil 3 392238025 5106449542831 235 337 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 392238025 5106449542831 337 NB (by decide +kernel) rfl (by decide)))

private theorem nearL580 : Good true 3 412699225 5372247532717 241 NB :=
  (chkN_sound [] sk_nil 3 412699225 5372247532717 241 NB (by decide +kernel) rfl (by decide))

private theorem nearL581 : Good true 2 137488867225 1796038226650382 283 NB :=
  (chkN_sound [] sk_nil 2 137488867225 1796038226650382 283 NB (by decide +kernel) rfl (by decide))

private theorem nearL582 : Good true 2 628582225 8204710044388 363 NB :=
  (chkN_sound [] sk_nil 2 628582225 8204710044388 363 NB (by decide +kernel) rfl (by decide))

private theorem nearL583 : Good true 3 1741225 22664944874 243 NB :=
  (good_split (chkN_sound [(2, 137488867225, 1796038226650382, 283)] (sk_cons nearL581 sk_nil) 3 1741225 22664944874 243 283 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 628582225, 8204710044388, 363)] (sk_cons nearL582 sk_nil) 3 1741225 22664944874 283 NB (by decide +kernel) rfl (by decide)))

private theorem nearL584 : Good true 3 455182225 5924073380641 253 NB :=
  (chkN_sound [] sk_nil 3 455182225 5924073380641 253 NB (by decide +kernel) rfl (by decide))

private theorem nearL585 : Good true 2 156925533325 2049240875848634 295 NB :=
  (chkN_sound [] sk_nil 2 156925533325 2049240875848634 295 NB (by decide +kernel) rfl (by decide))

private theorem nearL586 : Good true 3 1827925 23788826438 255 NB :=
  (good_split (chkN_sound [(2, 156925533325, 2049240875848634, 295)] (sk_cons nearL585 sk_nil) 3 1827925 23788826438 255 299 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1827925 23788826438 299 NB (by decide +kernel) rfl (by decide)))

private theorem nearL587 : Good true 3 522808225 6802386822907 271 NB :=
  (chkN_sound [] sk_nil 3 522808225 6802386822907 271 NB (by decide +kernel) rfl (by decide))

private theorem nearL588 : Good true 3 2001325 26036589566 279 NB :=
  (chkN_sound [] sk_nil 3 2001325 26036589566 279 NB (by decide +kernel) rfl (by decide))

private theorem nearL589 : Good true 3 570493225 7421645564671 283 NB :=
  (chkN_sound [] sk_nil 3 570493225 7421645564671 283 NB (by decide +kernel) rfl (by decide))

private theorem nearL590 : Good true 3 2044675 26598530348 285 NB :=
  (chkN_sound [] sk_nil 3 2044675 26598530348 285 NB (by decide +kernel) rfl (by decide))

private theorem nearL591 : Good true 3 2261425 29408234258 315 NB :=
  (chkN_sound [] sk_nil 3 2261425 29408234258 315 NB (by decide +kernel) rfl (by decide))

private theorem nearL592 : Good true 4 7225 93656797 19 NB :=
  (good_split (chkN_sound [(3, 49773025, 653068845481, 85), (3, 57229225, 750284600767, 91), (3, 700825, 9178366106, 99), (3, 73702225, 964945979491, 103), (3, 744175, 9740306888, 105), (3, 82719025, 1082391602929, 109), (3, 92256025, 1206580515751, 115), (3, 874225, 11426129234, 123), (3, 917575, 11988070016, 129), (3, 123988225, 1619606990521, 133)] (sk_cons nearL0 (sk_cons nearL8 (sk_cons nearL15 (sk_cons nearL62 (sk_cons nearL84 (sk_cons nearL125 (sk_cons nearL157 (sk_cons nearL199 (sk_cons nearL247 (sk_cons nearL267 sk_nil)))))))))) 4 7225 93656797 19 133 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 135606025, 1770769060879, 139), (3, 160402225, 2093323069747, 151), (3, 1090975, 14235833144, 153), (3, 1134325, 14797773926, 159), (3, 1177675, 15359714708, 165), (3, 201498025, 2627728753429, 169), (3, 216237025, 2819350560091, 175), (3, 231496225, 3017715656137, 181), (3, 1307725, 17045537054, 183), (3, 1351075, 17607477836, 189)] (sk_cons nearL287 (sk_cons nearL306 (sk_cons nearL344 (sk_cons nearL384 (sk_cons nearL416 (sk_cons nearL428 (sk_cons nearL438 (sk_cons nearL449 (sk_cons nearL480 (sk_cons nearL506 sk_nil)))))))))) 4 7225 93656797 133 189 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 263575225, 3434675716381, 193), (3, 1394425, 18169418618, 195), (3, 280395025, 3653270680579, 199), (3, 315595225, 4110690477127, 211), (3, 1524475, 19855240964, 213), (3, 1611175, 20979122528, 225), (3, 372297025, 4847394842329, 229), (3, 392238025, 5106449542831, 235), (3, 412699225, 5372247532717, 241), (3, 1741225, 22664944874, 243)] (sk_cons nearL517 (sk_cons nearL538 (sk_cons nearL547 (sk_cons nearL550 (sk_cons nearL562 (sk_cons nearL575 (sk_cons nearL578 (sk_cons nearL579 (sk_cons nearL580 (sk_cons nearL583 sk_nil)))))))))) 4 7225 93656797 189 243 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 455182225, 5924073380641, 253), (3, 1827925, 23788826438, 255), (3, 522808225, 6802386822907, 271), (3, 2001325, 26036589566, 279), (3, 570493225, 7421645564671, 283), (3, 2044675, 26598530348, 285), (3, 2261425, 29408234258, 315)] (sk_cons nearL584 (sk_cons nearL586 (sk_cons nearL587 (sk_cons nearL588 (sk_cons nearL589 (sk_cons nearL590 (sk_cons nearL591 sk_nil))))))) 4 7225 93656797 243 NB (by decide +kernel) rfl (by decide)))))

private theorem nearL593 : Good true 2 90823962925 1191662896513076 459 NB :=
  (chkN_sound [] sk_nil 2 90823962925 1191662896513076 459 NB (by decide +kernel) rfl (by decide))

private theorem nearL594 : Good true 2 92016400075 1207274200834208 465 NB :=
  (chkN_sound [] sk_nil 2 92016400075 1207274200834208 465 NB (by decide +kernel) rfl (by decide))

private theorem nearL595 : Good true 2 102748334425 1347775939724396 519 NB :=
  (chkN_sound [] sk_nil 2 102748334425 1347775939724396 519 NB (by decide +kernel) rfl (by decide))

private theorem nearL596 : Good true 2 114672705925 1503888982935716 579 NB :=
  (chkN_sound [] sk_nil 2 114672705925 1503888982935716 579 NB (by decide +kernel) rfl (by decide))

private theorem nearL597 : Good true 2 115865143075 1519500287256848 585 NB :=
  (chkN_sound [] sk_nil 2 115865143075 1519500287256848 585 NB (by decide +kernel) rfl (by decide))

private theorem nearL598 : Good true 2 119442454525 1566334200220244 603 NB :=
  (chkN_sound [] sk_nil 2 119442454525 1566334200220244 603 NB (by decide +kernel) rfl (by decide))

private theorem nearL599 : Good true 2 121827328825 1597556808862508 615 NB :=
  (chkN_sound [] sk_nil 2 121827328825 1597556808862508 615 NB (by decide +kernel) rfl (by decide))

private theorem nearL600 : Good true 2 125404640275 1644390721825904 633 NB :=
  (chkN_sound [] sk_nil 2 125404640275 1644390721825904 633 NB (by decide +kernel) rfl (by decide))

private theorem nearL601 : Good true 2 127789514575 1675613330468168 645 NB :=
  (chkN_sound [] sk_nil 2 127789514575 1675613330468168 645 NB (by decide +kernel) rfl (by decide))

private theorem nearL602 : Good true 2 139713886075 1831726373679488 705 NB :=
  (chkN_sound [] sk_nil 2 139713886075 1831726373679488 705 NB (by decide +kernel) rfl (by decide))

private theorem nearL603 : Good true 2 144483634675 1894171590964016 729 NB :=
  (chkN_sound [] sk_nil 2 144483634675 1894171590964016 729 NB (by decide +kernel) rfl (by decide))

private theorem nearL604 : Good true 3 198739525 2601884053522 63 NB :=
  (good_split (chkN_sound [(2, 90823962925, 1191662896513076, 459), (2, 92016400075, 1207274200834208, 465), (2, 102748334425, 1347775939724396, 519)] (sk_cons nearL593 (sk_cons nearL594 (sk_cons nearL595 sk_nil))) 3 198739525 2601884053522 63 525 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 114672705925, 1503888982935716, 579), (2, 115865143075, 1519500287256848, 585), (2, 119442454525, 1566334200220244, 603), (2, 121827328825, 1597556808862508, 615), (2, 125404640275, 1644390721825904, 633), (2, 127789514575, 1675613330468168, 645)] (sk_cons nearL596 (sk_cons nearL597 (sk_cons nearL598 (sk_cons nearL599 (sk_cons nearL600 (sk_cons nearL601 sk_nil)))))) 3 198739525 2601884053522 525 655 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 139713886075, 1831726373679488, 705), (2, 144483634675, 1894171590964016, 729)] (sk_cons nearL602 (sk_cons nearL603 sk_nil)) 3 198739525 2601884053522 655 729 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 198739525 2601884053522 729 901 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 198739525 2601884053522 901 NB (by decide +kernel) rfl (by decide))))))

private theorem nearL605 : Good true 2 59155959925 776200765386176 273 NB :=
  (chkN_sound [] sk_nil 2 59155959925 776200765386176 273 NB (by decide +kernel) rfl (by decide))

private theorem nearL606 : Good true 2 60465685975 793322841093224 279 NB :=
  (chkN_sound [] sk_nil 2 60465685975 793322841093224 279 NB (by decide +kernel) rfl (by decide))

private theorem nearL607 : Good true 2 61775412025 810444916800272 285 NB :=
  (chkN_sound [] sk_nil 2 61775412025 810444916800272 285 NB (by decide +kernel) rfl (by decide))

private theorem nearL608 : Good true 2 67014316225 878933219628464 309 NB :=
  (chkN_sound [] sk_nil 2 67014316225 878933219628464 309 NB (by decide +kernel) rfl (by decide))

private theorem nearL609 : Good true 2 68324042275 896055295335512 315 NB :=
  (chkN_sound [] sk_nil 2 68324042275 896055295335512 315 NB (by decide +kernel) rfl (by decide))

private theorem nearL610 : Good true 2 72253220425 947421522456656 333 NB :=
  (chkN_sound [] sk_nil 2 72253220425 947421522456656 333 NB (by decide +kernel) rfl (by decide))

private theorem nearL611 : Good true 2 73562946475 964543598163704 339 NB :=
  (chkN_sound [] sk_nil 2 73562946475 964543598163704 339 NB (by decide +kernel) rfl (by decide))

private theorem nearL612 : Good true 2 78801850675 1033031900991896 363 NB :=
  (chkN_sound [] sk_nil 2 78801850675 1033031900991896 363 NB (by decide +kernel) rfl (by decide))

private theorem nearL613 : Good true 2 80111576725 1050153976698944 369 NB :=
  (chkN_sound [] sk_nil 2 80111576725 1050153976698944 369 NB (by decide +kernel) rfl (by decide))

private theorem nearL614 : Good true 2 81421302775 1067276052405992 375 NB :=
  (chkN_sound [] sk_nil 2 81421302775 1067276052405992 375 NB (by decide +kernel) rfl (by decide))

private theorem nearL615 : Good true 2 86660206975 1135764355234184 399 NB :=
  (chkN_sound [] sk_nil 2 86660206975 1135764355234184 399 NB (by decide +kernel) rfl (by decide))

private theorem nearL616 : Good true 2 91899111175 1204252658062376 423 NB :=
  (chkN_sound [] sk_nil 2 91899111175 1204252658062376 423 NB (by decide +kernel) rfl (by decide))

private theorem nearL617 : Good true 2 94518563275 1238496809476472 435 NB :=
  (chkN_sound [] sk_nil 2 94518563275 1238496809476472 435 NB (by decide +kernel) rfl (by decide))

private theorem nearL618 : Good true 2 98447741425 1289863036597616 453 NB :=
  (chkN_sound [] sk_nil 2 98447741425 1289863036597616 453 NB (by decide +kernel) rfl (by decide))

private theorem nearL619 : Good true 2 99757467475 1306985112304664 459 NB :=
  (chkN_sound [] sk_nil 2 99757467475 1306985112304664 459 NB (by decide +kernel) rfl (by decide))

private theorem nearL620 : Good true 2 101067193525 1324107188011712 465 NB :=
  (chkN_sound [] sk_nil 2 101067193525 1324107188011712 465 NB (by decide +kernel) rfl (by decide))

private theorem nearL621 : Good true 2 106306097725 1392595490839904 489 NB :=
  (chkN_sound [] sk_nil 2 106306097725 1392595490839904 489 NB (by decide +kernel) rfl (by decide))

private theorem nearL622 : Good true 2 114164454025 1495327945082192 525 NB :=
  (chkN_sound [] sk_nil 2 114164454025 1495327945082192 525 NB (by decide +kernel) rfl (by decide))

private theorem nearL623 : Good true 2 118093632175 1546694172203336 543 NB :=
  (chkN_sound [] sk_nil 2 118093632175 1546694172203336 543 NB (by decide +kernel) rfl (by decide))

private theorem nearL624 : Good true 2 119403358225 1563816247910384 549 NB :=
  (chkN_sound [] sk_nil 2 119403358225 1563816247910384 549 NB (by decide +kernel) rfl (by decide))

private theorem nearL625 : Good true 2 127261714525 1666548702152672 585 NB :=
  (chkN_sound [] sk_nil 2 127261714525 1666548702152672 585 NB (by decide +kernel) rfl (by decide))

private theorem nearL626 : Good true 2 131190892675 1717914929273816 603 NB :=
  (chkN_sound [] sk_nil 2 131190892675 1717914929273816 603 NB (by decide +kernel) rfl (by decide))

private theorem nearL627 : Good true 2 133810344775 1752159080687912 615 NB :=
  (chkN_sound [] sk_nil 2 133810344775 1752159080687912 615 NB (by decide +kernel) rfl (by decide))

private theorem nearL628 : Good true 2 137739522925 1803525307809056 633 NB :=
  (chkN_sound [] sk_nil 2 137739522925 1803525307809056 633 NB (by decide +kernel) rfl (by decide))

private theorem nearL629 : Good true 2 140358975025 1837769459223152 645 NB :=
  (chkN_sound [] sk_nil 2 140358975025 1837769459223152 645 NB (by decide +kernel) rfl (by decide))

private theorem nearL630 : Good true 2 144288153175 1889135686344296 663 NB :=
  (chkN_sound [] sk_nil 2 144288153175 1889135686344296 663 NB (by decide +kernel) rfl (by decide))

private theorem nearL631 : Good true 2 146907605275 1923379837758392 675 NB :=
  (chkN_sound [] sk_nil 2 146907605275 1923379837758392 675 NB (by decide +kernel) rfl (by decide))

private theorem nearL632 : Good true 3 218287675 2853679284508 69 NB :=
  (good_split (chkN_sound [(2, 59155959925, 776200765386176, 273), (2, 60465685975, 793322841093224, 279), (2, 61775412025, 810444916800272, 285), (2, 67014316225, 878933219628464, 309), (2, 68324042275, 896055295335512, 315), (2, 72253220425, 947421522456656, 333), (2, 73562946475, 964543598163704, 339), (2, 78801850675, 1033031900991896, 363), (2, 80111576725, 1050153976698944, 369), (2, 81421302775, 1067276052405992, 375)] (sk_cons nearL605 (sk_cons nearL606 (sk_cons nearL607 (sk_cons nearL608 (sk_cons nearL609 (sk_cons nearL610 (sk_cons nearL611 (sk_cons nearL612 (sk_cons nearL613 (sk_cons nearL614 sk_nil)))))))))) 3 218287675 2853679284508 69 375 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 86660206975, 1135764355234184, 399), (2, 91899111175, 1204252658062376, 423), (2, 94518563275, 1238496809476472, 435), (2, 98447741425, 1289863036597616, 453), (2, 99757467475, 1306985112304664, 459), (2, 101067193525, 1324107188011712, 465), (2, 106306097725, 1392595490839904, 489), (2, 114164454025, 1495327945082192, 525), (2, 118093632175, 1546694172203336, 543), (2, 119403358225, 1563816247910384, 549)] (sk_cons nearL615 (sk_cons nearL616 (sk_cons nearL617 (sk_cons nearL618 (sk_cons nearL619 (sk_cons nearL620 (sk_cons nearL621 (sk_cons nearL622 (sk_cons nearL623 (sk_cons nearL624 sk_nil)))))))))) 3 218287675 2853679284508 375 549 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 127261714525, 1666548702152672, 585), (2, 131190892675, 1717914929273816, 603), (2, 133810344775, 1752159080687912, 615), (2, 137739522925, 1803525307809056, 633), (2, 140358975025, 1837769459223152, 645), (2, 144288153175, 1889135686344296, 663), (2, 146907605275, 1923379837758392, 675)] (sk_cons nearL625 (sk_cons nearL626 (sk_cons nearL627 (sk_cons nearL628 (sk_cons nearL629 (sk_cons nearL630 (sk_cons nearL631 sk_nil))))))) 3 218287675 2853679284508 549 681 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 218287675 2853679284508 681 NB (by decide +kernel) rfl (by decide)))))

private theorem nearL633 : Good true 2 50183359075 658360597284728 213 NB :=
  (chkN_sound [] sk_nil 2 50183359075 658360597284728 213 NB (by decide +kernel) rfl (by decide))

private theorem nearL634 : Good true 2 53037388975 695626291470656 225 NB :=
  (chkN_sound [] sk_nil 2 53037388975 695626291470656 225 NB (by decide +kernel) rfl (by decide))

private theorem nearL635 : Good true 2 57318433825 751524832749548 243 NB :=
  (chkN_sound [] sk_nil 2 57318433825 751524832749548 243 NB (by decide +kernel) rfl (by decide))

private theorem nearL636 : Good true 2 60172463725 788790526935476 255 NB :=
  (chkN_sound [] sk_nil 2 60172463725 788790526935476 255 NB (by decide +kernel) rfl (by decide))

private theorem nearL637 : Good true 2 64453508575 844689068214368 273 NB :=
  (chkN_sound [] sk_nil 2 64453508575 844689068214368 273 NB (by decide +kernel) rfl (by decide))

private theorem nearL638 : Good true 2 65880523525 863321915307332 279 NB :=
  (chkN_sound [] sk_nil 2 65880523525 863321915307332 279 NB (by decide +kernel) rfl (by decide))

private theorem nearL639 : Good true 2 67307538475 881954762400296 285 NB :=
  (chkN_sound [] sk_nil 2 67307538475 881954762400296 285 NB (by decide +kernel) rfl (by decide))

private theorem nearL640 : Good true 2 73015598275 956486150772152 309 NB :=
  (chkN_sound [] sk_nil 2 73015598275 956486150772152 309 NB (by decide +kernel) rfl (by decide))

private theorem nearL641 : Good true 2 74442613225 975118997865116 315 NB :=
  (chkN_sound [] sk_nil 2 74442613225 975118997865116 315 NB (by decide +kernel) rfl (by decide))

private theorem nearL642 : Good true 2 78723658075 1031017539144008 333 NB :=
  (chkN_sound [] sk_nil 2 78723658075 1031017539144008 333 NB (by decide +kernel) rfl (by decide))

private theorem nearL643 : Good true 2 80150673025 1049650386236972 339 NB :=
  (chkN_sound [] sk_nil 2 80150673025 1049650386236972 339 NB (by decide +kernel) rfl (by decide))

private theorem nearL644 : Good true 2 88712762725 1161447468794756 375 NB :=
  (chkN_sound [] sk_nil 2 88712762725 1161447468794756 375 NB (by decide +kernel) rfl (by decide))

private theorem nearL645 : Good true 2 92993807575 1217346010073648 393 NB :=
  (chkN_sound [] sk_nil 2 92993807575 1217346010073648 393 NB (by decide +kernel) rfl (by decide))

private theorem nearL646 : Good true 2 94420822525 1235978857166612 399 NB :=
  (chkN_sound [] sk_nil 2 94420822525 1235978857166612 399 NB (by decide +kernel) rfl (by decide))

private theorem nearL647 : Good true 2 100128882325 1310510245538468 423 NB :=
  (chkN_sound [] sk_nil 2 100128882325 1310510245538468 423 NB (by decide +kernel) rfl (by decide))

private theorem nearL648 : Good true 2 102982912225 1347775939724396 435 NB :=
  (chkN_sound [] sk_nil 2 102982912225 1347775939724396 435 NB (by decide +kernel) rfl (by decide))

private theorem nearL649 : Good true 2 107263957075 1403674481003288 453 NB :=
  (chkN_sound [] sk_nil 2 107263957075 1403674481003288 453 NB (by decide +kernel) rfl (by decide))

private theorem nearL650 : Good true 2 108690972025 1422307328096252 459 NB :=
  (chkN_sound [] sk_nil 2 108690972025 1422307328096252 459 NB (by decide +kernel) rfl (by decide))

private theorem nearL651 : Good true 2 110117986975 1440940175189216 465 NB :=
  (chkN_sound [] sk_nil 2 110117986975 1440940175189216 465 NB (by decide +kernel) rfl (by decide))

private theorem nearL652 : Good true 2 115826046775 1515471563561072 489 NB :=
  (chkN_sound [] sk_nil 2 115826046775 1515471563561072 489 NB (by decide +kernel) rfl (by decide))

private theorem nearL653 : Good true 3 237835825 3105474515494 75 NB :=
  (good_split (chkN_sound [(2, 50183359075, 658360597284728, 213), (2, 53037388975, 695626291470656, 225), (2, 57318433825, 751524832749548, 243), (2, 60172463725, 788790526935476, 255), (2, 64453508575, 844689068214368, 273), (2, 65880523525, 863321915307332, 279), (2, 67307538475, 881954762400296, 285), (2, 73015598275, 956486150772152, 309), (2, 74442613225, 975118997865116, 315), (2, 78723658075, 1031017539144008, 333)] (sk_cons nearL633 (sk_cons nearL634 (sk_cons nearL635 (sk_cons nearL636 (sk_cons nearL637 (sk_cons nearL638 (sk_cons nearL639 (sk_cons nearL640 (sk_cons nearL641 (sk_cons nearL642 sk_nil)))))))))) 3 237835825 3105474515494 75 333 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 80150673025, 1049650386236972, 339), (2, 88712762725, 1161447468794756, 375), (2, 92993807575, 1217346010073648, 393), (2, 94420822525, 1235978857166612, 399), (2, 100128882325, 1310510245538468, 423), (2, 102982912225, 1347775939724396, 435), (2, 107263957075, 1403674481003288, 453), (2, 108690972025, 1422307328096252, 459), (2, 110117986975, 1440940175189216, 465), (2, 115826046775, 1515471563561072, 489)] (sk_cons nearL643 (sk_cons nearL644 (sk_cons nearL645 (sk_cons nearL646 (sk_cons nearL647 (sk_cons nearL648 (sk_cons nearL649 (sk_cons nearL650 (sk_cons nearL651 (sk_cons nearL652 sk_nil)))))))))) 3 237835825 3105474515494 333 489 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 237835825 3105474515494 489 NB (by decide +kernel) rfl (by decide))))

private theorem nearL654 : Good true 2 38239439425 501743963611436 123 NB :=
  (chkN_sound [] sk_nil 2 38239439425 501743963611436 123 NB (by decide +kernel) rfl (by decide))

private theorem nearL655 : Good true 2 40135609975 526419896248064 129 NB :=
  (chkN_sound [] sk_nil 2 40135609975 526419896248064 129 NB (by decide +kernel) rfl (by decide))

private theorem nearL656 : Good true 2 49616462725 649799559431204 159 NB :=
  (chkN_sound [] sk_nil 2 49616462725 649799559431204 159 NB (by decide +kernel) rfl (by decide))

private theorem nearL657 : Good true 2 51512633275 674475492067832 165 NB :=
  (chkN_sound [] sk_nil 2 51512633275 674475492067832 165 NB (by decide +kernel) rfl (by decide))

private theorem nearL658 : Good true 2 66681997675 871882953160856 213 NB :=
  (chkN_sound [] sk_nil 2 66681997675 871882953160856 213 NB (by decide +kernel) rfl (by decide))

private theorem nearL659 : Good true 2 70474338775 921234818434112 225 NB :=
  (chkN_sound [] sk_nil 2 70474338775 921234818434112 225 NB (by decide +kernel) rfl (by decide))

private theorem nearL660 : Good true 2 76162850425 995262616343996 243 NB :=
  (chkN_sound [] sk_nil 2 76162850425 995262616343996 243 NB (by decide +kernel) rfl (by decide))

private theorem nearL661 : Good true 2 79955191525 1044614481617252 255 NB :=
  (chkN_sound [] sk_nil 2 79955191525 1044614481617252 255 NB (by decide +kernel) rfl (by decide))

private theorem nearL662 : Good true 2 85643703175 1118642279527136 273 NB :=
  (chkN_sound [] sk_nil 2 85643703175 1118642279527136 273 NB (by decide +kernel) rfl (by decide))

private theorem nearL663 : Good true 2 87539873725 1143318212163764 279 NB :=
  (chkN_sound [] sk_nil 2 87539873725 1143318212163764 279 NB (by decide +kernel) rfl (by decide))

private theorem nearL664 : Good true 3 316028425 4112655439438 99 NB :=
  (good_split (chkN_sound [(2, 38239439425, 501743963611436, 123), (2, 40135609975, 526419896248064, 129), (2, 49616462725, 649799559431204, 159), (2, 51512633275, 674475492067832, 165), (2, 66681997675, 871882953160856, 213), (2, 70474338775, 921234818434112, 225), (2, 76162850425, 995262616343996, 243), (2, 79955191525, 1044614481617252, 255), (2, 85643703175, 1118642279527136, 273), (2, 87539873725, 1143318212163764, 279)] (sk_cons nearL654 (sk_cons nearL655 (sk_cons nearL656 (sk_cons nearL657 (sk_cons nearL658 (sk_cons nearL659 (sk_cons nearL660 (sk_cons nearL661 (sk_cons nearL662 (sk_cons nearL663 sk_nil)))))))))) 3 316028425 4112655439438 99 279 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 316028425 4112655439438 279 NB (by decide +kernel) rfl (by decide)))

private theorem nearL665 : Good true 2 40604765575 532462981791728 123 NB :=
  (good_split (chkN_sound [] sk_nil 2 40604765575 532462981791728 123 1859 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 40604765575 532462981791728 1859 NB (by decide +kernel) rfl (by decide)))

private theorem nearL666 : Good true 2 42618225025 558649685814272 129 NB :=
  (good_split (chkN_sound [] sk_nil 2 42618225025 558649685814272 129 1599 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 42618225025 558649685814272 1599 NB (by decide +kernel) rfl (by decide)))

private theorem nearL667 : Good true 2 60739360075 794330022017168 183 NB :=
  (chkN_sound [] sk_nil 2 60739360075 794330022017168 183 NB (by decide +kernel) rfl (by decide))

private theorem nearL668 : Good true 2 62752819525 820516726039712 189 NB :=
  (chkN_sound [] sk_nil 2 62752819525 820516726039712 189 NB (by decide +kernel) rfl (by decide))

private theorem nearL669 : Good true 2 64766278975 846703430062256 195 NB :=
  (chkN_sound [] sk_nil 2 64766278975 846703430062256 195 NB (by decide +kernel) rfl (by decide))

private theorem nearL670 : Good true 2 70806657325 925263542129888 213 NB :=
  (chkN_sound [] sk_nil 2 70806657325 925263542129888 213 NB (by decide +kernel) rfl (by decide))

private theorem nearL671 : Good true 2 74833576225 977636950174976 225 NB :=
  (chkN_sound [] sk_nil 2 74833576225 977636950174976 225 NB (by decide +kernel) rfl (by decide))

private theorem nearL672 : Good true 2 80873954575 1056197062242608 243 NB :=
  (chkN_sound [] sk_nil 2 80873954575 1056197062242608 243 NB (by decide +kernel) rfl (by decide))

private theorem nearL673 : Good true 2 84900873475 1108570470287696 255 NB :=
  (chkN_sound [] sk_nil 2 84900873475 1108570470287696 255 NB (by decide +kernel) rfl (by decide))

private theorem nearL674 : Good true 2 90941251825 1187130582355328 273 NB :=
  (chkN_sound [] sk_nil 2 90941251825 1187130582355328 273 NB (by decide +kernel) rfl (by decide))

private theorem nearL675 : Good true 3 335576575 4364450670424 105 NB :=
  (good_split (chkN_sound [(2, 40604765575, 532462981791728, 123), (2, 42618225025, 558649685814272, 129), (2, 60739360075, 794330022017168, 183), (2, 62752819525, 820516726039712, 189), (2, 64766278975, 846703430062256, 195), (2, 70806657325, 925263542129888, 213), (2, 74833576225, 977636950174976, 225), (2, 80873954575, 1056197062242608, 243), (2, 84900873475, 1108570470287696, 255), (2, 90941251825, 1187130582355328, 273)] (sk_cons nearL665 (sk_cons nearL666 (sk_cons nearL667 (sk_cons nearL668 (sk_cons nearL669 (sk_cons nearL670 (sk_cons nearL671 (sk_cons nearL672 (sk_cons nearL673 (sk_cons nearL674 sk_nil)))))))))) 3 335576575 4364450670424 105 273 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 335576575 4364450670424 273 NB (by decide +kernel) rfl (by decide)))

private theorem nearL676 : Good true 2 64258027075 839653163594648 165 NB :=
  (chkN_sound [] sk_nil 2 64258027075 839653163594648 165 NB (by decide +kernel) rfl (by decide))

private theorem nearL677 : Good true 2 73719331675 962529236315816 189 NB :=
  (chkN_sound [] sk_nil 2 73719331675 962529236315816 189 NB (by decide +kernel) rfl (by decide))

private theorem nearL678 : Good true 2 76084657825 993248254496108 195 NB :=
  (chkN_sound [] sk_nil 2 76084657825 993248254496108 195 NB (by decide +kernel) rfl (by decide))

private theorem nearL679 : Good true 2 83180636275 1085405309036984 213 NB :=
  (chkN_sound [] sk_nil 2 83180636275 1085405309036984 213 NB (by decide +kernel) rfl (by decide))

private theorem nearL680 : Good true 3 394221025 5119836363382 123 NB :=
  (good_split (chkN_sound [(2, 64258027075, 839653163594648, 165), (2, 73719331675, 962529236315816, 189), (2, 76084657825, 993248254496108, 195), (2, 83180636275, 1085405309036984, 213)] (sk_cons nearL676 (sk_cons nearL677 (sk_cons nearL678 (sk_cons nearL679 sk_nil)))) 3 394221025 5119836363382 123 217 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 394221025 5119836363382 217 NB (by decide +kernel) rfl (by decide)))

private theorem nearL681 : Good true 3 413769175 5371631594368 129 NB :=
  (good_split (chkN_sound [] sk_nil 3 413769175 5371631594368 129 211 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 413769175 5371631594368 211 NB (by decide +kernel) rfl (by decide)))

private theorem nearL682 : Good true 3 511509925 6630607749298 159 NB :=
  (chkN_sound [] sk_nil 3 511509925 6630607749298 159 NB (by decide +kernel) rfl (by decide))

private theorem nearL683 : Good true 4 3258025 41965871831 21 NB :=
  (chkN_sound [(3, 198739525, 2601884053522, 63), (3, 218287675, 2853679284508, 69), (3, 237835825, 3105474515494, 75), (3, 316028425, 4112655439438, 99), (3, 335576575, 4364450670424, 105), (3, 394221025, 5119836363382, 123), (3, 413769175, 5371631594368, 129), (3, 511509925, 6630607749298, 159)] (sk_cons nearL604 (sk_cons nearL632 (sk_cons nearL653 (sk_cons nearL664 (sk_cons nearL675 (sk_cons nearL680 (sk_cons nearL681 (sk_cons nearL682 sk_nil)))))))) 4 3258025 41965871831 21 NB (by decide +kernel) rfl (by decide))

private theorem nearLLo2 : Good true 5 25 305071 11 23 :=
  chkN_sound [(4, 7225, 93656797, 19), (4, 3258025, 41965871831, 21)] (sk_cons nearL592 (sk_cons nearL683 sk_nil))
    5 25 305071 11 23 (by decide +kernel) rfl (by decide)

private theorem nearLLo4 : Good true 5 625 7685821 11 23 :=
  chkN_sound [] sk_nil
    5 625 7685821 11 23 (by decide +kernel) rfl (by decide)

private theorem nearLLo6 : Good true 5 15625 192204571 11 23 :=
  chkN_sound [] sk_nil
    5 15625 192204571 11 23 (by decide +kernel) rfl (by decide)

private theorem nearLLo8 : Good true 5 390625 4805173321 11 23 :=
  chkN_sound [] sk_nil
    5 390625 4805173321 11 23 (by decide +kernel) rfl (by decide)

private theorem nearLLo10 : Good true 5 9765625 120129392071 11 23 :=
  chkN_sound [] sk_nil
    5 9765625 120129392071 11 23 (by decide +kernel) rfl (by decide)

private theorem nearLLo12 : Good true 5 244140625 3003234860821 11 23 :=
  chkN_sound [] sk_nil
    5 244140625 3003234860821 11 23 (by decide +kernel) rfl (by decide)

private theorem nearLLo14 : Good true 5 6103515625 75080871579571 11 23 :=
  chkN_sound [] sk_nil
    5 6103515625 75080871579571 11 23 (by decide +kernel) rfl (by decide)

private theorem nearLLo16 : Good true 5 152587890625 1877021789548321 11 23 :=
  chkN_sound [] sk_nil
    5 152587890625 1877021789548321 11 23 (by decide +kernel) rfl (by decide)
private lemma checkedL {a : ℕ} (ha : 2 ≤ a)
    (h : 3^8*5^a*(11*13*17*19*21) < 10^21) :
    Good true 5 (5^a) (sigmaPE 3 8 * sigmaPE 5 a) 11 23 := by
  have ha' : a ≤ 16 := by
    by_contra! hn
    have h0 : 3^8*5^17*(11*13*17*19*21) ≤ 3^8*5^a*(11*13*17*19*21) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 5) hn))
    omega
  interval_cases a
  · exact nearLLo2
  · exact good_of_okB (by decide +kernel)
  · exact nearLLo4
  · exact good_of_okB (by decide +kernel)
  · exact nearLLo6
  · exact good_of_okB (by decide +kernel)
  · exact nearLLo8
  · exact good_of_okB (by decide +kernel)
  · exact nearLLo10
  · exact good_of_okB (by decide +kernel)
  · exact nearLLo12
  · exact good_of_okB (by decide +kernel)
  · exact nearLLo14
  · exact good_of_okB (by decide +kernel)
  · exact nearLLo16

private theorem nearH0 : Good false 2 75458725 989529515884 99 NB :=
  (good_split (chkN_sound [] sk_nil 2 75458725 989529515884 99 1863 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 75458725 989529515884 1863 2973 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 75458725 989529515884 2973 NB (by decide +kernel) rfl (by decide))))

private theorem nearH1 : Good false 2 7935612925 104031863287274 103 NB :=
  (good_split (chkN_sound [] sk_nil 2 7935612925 104031863287274 103 1623 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7935612925 104031863287274 1623 NB (by decide +kernel) rfl (by decide)))

private theorem nearH2 : Good false 2 80126275 1050112955632 105 NB :=
  (good_split (chkN_sound [] sk_nil 2 80126275 1050112955632 105 1245 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 80126275 1050112955632 1245 NB (by decide +kernel) rfl (by decide)))

private theorem nearH3 : Good false 2 8906463325 116693802194606 109 NB :=
  (chkN_sound [] sk_nil 2 8906463325 116693802194606 109 NB (by decide +kernel) rfl (by decide))

private theorem nearH4 : Good false 2 9933324325 130082742378914 115 NB :=
  (chkN_sound [] sk_nil 2 9933324325 130082742378914 115 NB (by decide +kernel) rfl (by decide))

private theorem nearH5 : Good false 2 94128925 1231863274876 123 NB :=
  (chkN_sound [] sk_nil 2 94128925 1231863274876 123 NB (by decide +kernel) rfl (by decide))

private theorem nearH6 : Good false 2 98796475 1292446714624 129 NB :=
  (chkN_sound [] sk_nil 2 98796475 1292446714624 129 NB (by decide +kernel) rfl (by decide))

private theorem nearH7 : Good false 2 117466675 1534780473616 153 NB :=
  (chkN_sound [] sk_nil 2 117466675 1534780473616 153 NB (by decide +kernel) rfl (by decide))

private theorem nearH8 : Good false 2 122134225 1595363913364 159 NB :=
  (chkN_sound [] sk_nil 2 122134225 1595363913364 159 NB (by decide +kernel) rfl (by decide))

private theorem nearH9 : Good false 2 126801775 1655947353112 165 NB :=
  (chkN_sound [] sk_nil 2 126801775 1655947353112 165 NB (by decide +kernel) rfl (by decide))

private theorem nearH10 : Good false 2 145471975 1898281112104 189 NB :=
  (chkN_sound [] sk_nil 2 145471975 1898281112104 189 NB (by decide +kernel) rfl (by decide))

private theorem nearH11 : Good false 2 28379481925 370296080979734 193 NB :=
  (chkN_sound [] sk_nil 2 28379481925 370296080979734 193 NB (by decide +kernel) rfl (by decide))

private theorem nearH12 : Good false 2 150139525 1958864551852 195 NB :=
  (chkN_sound [] sk_nil 2 150139525 1958864551852 195 NB (by decide +kernel) rfl (by decide))

private theorem nearH13 : Good false 2 30190491325 393863039041706 199 NB :=
  (chkN_sound [] sk_nil 2 30190491325 393863039041706 199 NB (by decide +kernel) rfl (by decide))

private theorem nearH14 : Good false 2 164142175 2140614871096 213 NB :=
  (chkN_sound [] sk_nil 2 164142175 2140614871096 213 NB (by decide +kernel) rfl (by decide))

private theorem nearH15 : Good false 2 173477275 2261781750592 225 NB :=
  (chkN_sound [] sk_nil 2 173477275 2261781750592 225 NB (by decide +kernel) rfl (by decide))

private theorem nearH16 : Good false 2 42232770325 550531814230034 235 NB :=
  (chkN_sound [] sk_nil 2 42232770325 550531814230034 235 NB (by decide +kernel) rfl (by decide))

private theorem nearH17 : Good false 2 44435853925 579187781230838 241 NB :=
  (chkN_sound [] sk_nil 2 44435853925 579187781230838 241 NB (by decide +kernel) rfl (by decide))

private theorem nearH18 : Good false 2 187479925 2443532069836 243 NB :=
  (chkN_sound [] sk_nil 2 187479925 2443532069836 243 NB (by decide +kernel) rfl (by decide))

private theorem nearH19 : Good false 2 49010052925 638680719063374 253 NB :=
  (chkN_sound [] sk_nil 2 49010052925 638680719063374 253 NB (by decide +kernel) rfl (by decide))

private theorem nearH20 : Good false 3 777925 10097239958 39 NB :=
  (good_split (chkN_sound [(2, 75458725, 989529515884, 99), (2, 7935612925, 104031863287274, 103), (2, 80126275, 1050112955632, 105), (2, 8906463325, 116693802194606, 109), (2, 9933324325, 130082742378914, 115), (2, 94128925, 1231863274876, 123), (2, 98796475, 1292446714624, 129), (2, 117466675, 1534780473616, 153), (2, 122134225, 1595363913364, 159), (2, 126801775, 1655947353112, 165)] (sk_cons nearH0 (sk_cons nearH1 (sk_cons nearH2 (sk_cons nearH3 (sk_cons nearH4 (sk_cons nearH5 (sk_cons nearH6 (sk_cons nearH7 (sk_cons nearH8 (sk_cons nearH9 sk_nil)))))))))) 3 777925 10097239958 39 165 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 145471975, 1898281112104, 189), (2, 28379481925, 370296080979734, 193), (2, 150139525, 1958864551852, 195), (2, 30190491325, 393863039041706, 199), (2, 164142175, 2140614871096, 213), (2, 173477275, 2261781750592, 225), (2, 42232770325, 550531814230034, 235), (2, 44435853925, 579187781230838, 241), (2, 187479925, 2443532069836, 243), (2, 49010052925, 638680719063374, 253)] (sk_cons nearH10 (sk_cons nearH11 (sk_cons nearH12 (sk_cons nearH13 (sk_cons nearH14 (sk_cons nearH15 (sk_cons nearH16 (sk_cons nearH17 (sk_cons nearH18 (sk_cons nearH19 sk_nil)))))))))) 3 777925 10097239958 165 253 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 777925 10097239958 253 NB (by decide +kernel) rfl (by decide))))

private theorem nearH21 : Good false 2 3428273425 44867351470214 99 NB :=
  (chkN_sound [] sk_nil 2 3428273425 44867351470214 99 NB (by decide +kernel) rfl (by decide))

private theorem nearH22 : Good false 2 360534198025 4717023695894029 103 NB :=
  (chkN_sound [] sk_nil 2 360534198025 4717023695894029 103 NB (by decide +kernel) rfl (by decide))

private theorem nearH23 : Good false 2 3640331575 47614332172472 105 NB :=
  (chkN_sound [] sk_nil 2 3640331575 47614332172472 105 NB (by decide +kernel) rfl (by decide))

private theorem nearH24 : Good false 2 404642293225 5291142662665951 109 NB :=
  (chkN_sound [] sk_nil 2 404642293225 5291142662665951 109 NB (by decide +kernel) rfl (by decide))

private theorem nearH25 : Good false 2 451295086225 5898225397864969 115 NB :=
  (chkN_sound [] sk_nil 2 451295086225 5898225397864969 115 NB (by decide +kernel) rfl (by decide))

private theorem nearH26 : Good false 2 4276506025 55855274279246 123 NB :=
  (chkN_sound [] sk_nil 2 4276506025 55855274279246 123 NB (by decide +kernel) rfl (by decide))

private theorem nearH27 : Good false 2 4488564175 58602254981504 129 NB :=
  (chkN_sound [] sk_nil 2 4488564175 58602254981504 129 NB (by decide +kernel) rfl (by decide))

private theorem nearH28 : Good false 2 1057781395225 13782060013345429 175 NB :=
  (chkN_sound [] sk_nil 2 1057781395225 13782060013345429 175 NB (by decide +kernel) rfl (by decide))

private theorem nearH29 : Good false 2 1132425864025 14751744201242503 181 NB :=
  (chkN_sound [] sk_nil 2 1132425864025 14751744201242503 181 NB (by decide +kernel) rfl (by decide))

private theorem nearH30 : Good false 2 6397087525 83325081301826 183 NB :=
  (chkN_sound [] sk_nil 2 6397087525 83325081301826 183 NB (by decide +kernel) rfl (by decide))

private theorem nearH31 : Good false 2 6609145675 86072062004084 189 NB :=
  (chkN_sound [] sk_nil 2 6609145675 86072062004084 189 NB (by decide +kernel) rfl (by decide))

private theorem nearH32 : Good false 2 1289348895025 16790003882317939 193 NB :=
  (chkN_sound [] sk_nil 2 1289348895025 16790003882317939 193 NB (by decide +kernel) rfl (by decide))

private theorem nearH33 : Good false 2 6821203825 88819042706342 195 NB :=
  (chkN_sound [] sk_nil 2 6821203825 88819042706342 195 NB (by decide +kernel) rfl (by decide))

private theorem nearH34 : Good false 2 1371627457225 17858579375496301 199 NB :=
  (chkN_sound [] sk_nil 2 1371627457225 17858579375496301 199 NB (by decide +kernel) rfl (by decide))

private theorem nearH35 : Good false 2 1543818675025 20094621667134313 211 NB :=
  (chkN_sound [] sk_nil 2 1543818675025 20094621667134313 211 NB (by decide +kernel) rfl (by decide))

private theorem nearH36 : Good false 2 7457378275 97059984813116 213 NB :=
  (chkN_sound [] sk_nil 2 7457378275 97059984813116 213 NB (by decide +kernel) rfl (by decide))

private theorem nearH37 : Good false 2 1821190735225 23695913367794551 229 NB :=
  (chkN_sound [] sk_nil 2 1821190735225 23695913367794551 229 NB (by decide +kernel) rfl (by decide))

private theorem nearH38 : Good false 3 35343025 457830117043 43 NB :=
  (good_split (chkN_sound [(2, 3428273425, 44867351470214, 99), (2, 360534198025, 4717023695894029, 103), (2, 3640331575, 47614332172472, 105), (2, 404642293225, 5291142662665951, 109), (2, 451295086225, 5898225397864969, 115), (2, 4276506025, 55855274279246, 123), (2, 4488564175, 58602254981504, 129)] (sk_cons nearH21 (sk_cons nearH22 (sk_cons nearH23 (sk_cons nearH24 (sk_cons nearH25 (sk_cons nearH26 (sk_cons nearH27 sk_nil))))))) 3 35343025 457830117043 43 137 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1057781395225, 13782060013345429, 175), (2, 1132425864025, 14751744201242503, 181), (2, 6397087525, 83325081301826, 183), (2, 6609145675, 86072062004084, 189), (2, 1289348895025, 16790003882317939, 193), (2, 6821203825, 88819042706342, 195), (2, 1371627457225, 17858579375496301, 199), (2, 1543818675025, 20094621667134313, 211), (2, 7457378275, 97059984813116, 213), (2, 1821190735225, 23695913367794551, 229)] (sk_cons nearH28 (sk_cons nearH29 (sk_cons nearH30 (sk_cons nearH31 (sk_cons nearH32 (sk_cons nearH33 (sk_cons nearH34 (sk_cons nearH35 (sk_cons nearH36 (sk_cons nearH37 sk_nil)))))))))) 3 35343025 457830117043 137 229 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 35343025 457830117043 229 NB (by decide +kernel) rfl (by decide))))

private theorem nearH39 : Good false 2 4557442075 59778849153452 73 NB :=
  (good_split (chkN_sound [] sk_nil 2 4557442075 59778849153452 73 2073 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4557442075 59778849153452 2073 3345 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4557442075 59778849153452 3345 4433 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4557442075 59778849153452 4433 NB (by decide +kernel) rfl (by decide)))))

private theorem nearH40 : Good false 2 65997475 865174034296 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 65997475 865174034296 75 1425 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 65997475 865174034296 1425 NB (by decide +kernel) rfl (by decide)))

private theorem nearH41 : Good false 2 6228172675 81525115420892 85 NB :=
  (chkN_sound [] sk_nil 2 6228172675 81525115420892 85 NB (by decide +kernel) rfl (by decide))

private theorem nearH42 : Good false 2 9222469075 120457946964212 103 NB :=
  (chkN_sound [] sk_nil 2 9222469075 120457946964212 103 NB (by decide +kernel) rfl (by decide))

private theorem nearH43 : Good false 2 93119725 1215920264416 105 NB :=
  (chkN_sound [] sk_nil 2 93119725 1215920264416 105 NB (by decide +kernel) rfl (by decide))

private theorem nearH44 : Good false 2 10350754675 135119139383228 109 NB :=
  (chkN_sound [] sk_nil 2 10350754675 135119139383228 109 NB (by decide +kernel) rfl (by decide))

private theorem nearH45 : Good false 2 11544133675 150622122754532 115 NB :=
  (chkN_sound [] sk_nil 2 11544133675 150622122754532 115 NB (by decide +kernel) rfl (by decide))

private theorem nearH46 : Good false 2 109393075 1426368002488 123 NB :=
  (chkN_sound [] sk_nil 2 109393075 1426368002488 123 NB (by decide +kernel) rfl (by decide))

private theorem nearH47 : Good false 2 1601624011075 20884880292429296 123 NB :=
  (chkN_sound [] sk_nil 2 1601624011075 20884880292429296 123 NB (by decide +kernel) rfl (by decide))

private theorem nearH48 : Good false 2 114817525 1496517248512 129 NB :=
  (chkN_sound [] sk_nil 2 114817525 1496517248512 129 NB (by decide +kernel) rfl (by decide))

private theorem nearH49 : Good false 2 147364225 1917412724656 165 NB :=
  (chkN_sound [] sk_nil 2 147364225 1917412724656 165 NB (by decide +kernel) rfl (by decide))

private theorem nearH50 : Good false 2 27058060675 351950458843412 175 NB :=
  (chkN_sound [] sk_nil 2 27058060675 351950458843412 175 NB (by decide +kernel) rfl (by decide))

private theorem nearH51 : Good false 2 28967467075 376713142689884 181 NB :=
  (chkN_sound [] sk_nil 2 28967467075 376713142689884 181 NB (by decide +kernel) rfl (by decide))

private theorem nearH52 : Good false 2 163637575 2127860462728 183 NB :=
  (chkN_sound [] sk_nil 2 163637575 2127860462728 183 NB (by decide +kernel) rfl (by decide))

private theorem nearH53 : Good false 2 169062025 2198009708752 189 NB :=
  (chkN_sound [] sk_nil 2 169062025 2198009708752 189 NB (by decide +kernel) rfl (by decide))

private theorem nearH54 : Good false 2 32981560075 428763883239692 193 NB :=
  (chkN_sound [] sk_nil 2 32981560075 428763883239692 193 NB (by decide +kernel) rfl (by decide))

private theorem nearH55 : Good false 2 174486475 2268158954776 195 NB :=
  (chkN_sound [] sk_nil 2 174486475 2268158954776 195 NB (by decide +kernel) rfl (by decide))

private theorem nearH56 : Good false 3 904075 11691541004 45 NB :=
  (good_split (chkN_sound [(2, 4557442075, 59778849153452, 73), (2, 65997475, 865174034296, 75), (2, 6228172675, 81525115420892, 85), (2, 9222469075, 120457946964212, 103), (2, 93119725, 1215920264416, 105), (2, 10350754675, 135119139383228, 109), (2, 11544133675, 150622122754532, 115), (2, 109393075, 1426368002488, 123), (2, 1601624011075, 20884880292429296, 123), (2, 114817525, 1496517248512, 129)] (sk_cons nearH39 (sk_cons nearH40 (sk_cons nearH41 (sk_cons nearH42 (sk_cons nearH43 (sk_cons nearH44 (sk_cons nearH45 (sk_cons nearH46 (sk_cons nearH47 (sk_cons nearH48 sk_nil)))))))))) 3 904075 11691541004 45 129 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 147364225, 1917412724656, 165), (2, 27058060675, 351950458843412, 175), (2, 28967467075, 376713142689884, 181), (2, 163637575, 2127860462728, 183), (2, 169062025, 2198009708752, 189), (2, 32981560075, 428763883239692, 193), (2, 174486475, 2268158954776, 195)] (sk_cons nearH49 (sk_cons nearH50 (sk_cons nearH51 (sk_cons nearH52 (sk_cons nearH53 (sk_cons nearH54 (sk_cons nearH55 sk_nil))))))) 3 904075 11691541004 129 203 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 904075 11691541004 203 NB (by decide +kernel) rfl (by decide))))

private theorem nearH57 : Good false 2 3390428425 44379495350138 75 NB :=
  (chkN_sound [] sk_nil 2 3390428425 44379495350138 75 NB (by decide +kernel) rfl (by decide))

private theorem nearH58 : Good false 2 367884706225 4804380233107507 91 NB :=
  (chkN_sound [] sk_nil 2 367884706225 4804380233107507 91 NB (by decide +kernel) rfl (by decide))

private theorem nearH59 : Good false 2 4505089825 58772845193426 99 NB :=
  (chkN_sound [] sk_nil 2 4505089825 58772845193426 99 NB (by decide +kernel) rfl (by decide))

private theorem nearH60 : Good false 2 797029345225 10371008284999141 133 NB :=
  (chkN_sound [] sk_nil 2 797029345225 10371008284999141 133 NB (by decide +kernel) rfl (by decide))

private theorem nearH61 : Good false 2 871711659025 11338961061960259 139 NB :=
  (chkN_sound [] sk_nil 2 871711659025 11338961061960259 139 NB (by decide +kernel) rfl (by decide))

private theorem nearH62 : Good false 2 1031108239225 13404406764472087 151 NB :=
  (chkN_sound [] sk_nil 2 1031108239225 13404406764472087 151 NB (by decide +kernel) rfl (by decide))

private theorem nearH63 : Good false 2 7013077975 91157882340824 153 NB :=
  (chkN_sound [] sk_nil 2 7013077975 91157882340824 153 NB (by decide +kernel) rfl (by decide))

private theorem nearH64 : Good false 2 7291743325 94756219801646 159 NB :=
  (chkN_sound [] sk_nil 2 7291743325 94756219801646 159 NB (by decide +kernel) rfl (by decide))

private theorem nearH65 : Good false 2 7570408675 98354557262468 165 NB :=
  (chkN_sound [] sk_nil 2 7570408675 98354557262468 165 NB (by decide +kernel) rfl (by decide))

private theorem nearH66 : Good false 2 1295282991025 16826425689713809 169 NB :=
  (chkN_sound [] sk_nil 2 1295282991025 16826425689713809 169 NB (by decide +kernel) rfl (by decide))

private theorem nearH67 : Good false 3 46444225 599722910137 49 NB :=
  (good_split (chkN_sound [(2, 3390428425, 44379495350138, 75), (2, 367884706225, 4804380233107507, 91), (2, 4505089825, 58772845193426, 99)] (sk_cons nearH57 (sk_cons nearH58 (sk_cons nearH59 sk_nil))) 3 46444225 599722910137 49 103 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 797029345225, 10371008284999141, 133), (2, 871711659025, 11338961061960259, 139), (2, 1031108239225, 13404406764472087, 151), (2, 7013077975, 91157882340824, 153), (2, 7291743325, 94756219801646, 159), (2, 7570408675, 98354557262468, 165), (2, 1295282991025, 16826425689713809, 169)] (sk_cons nearH60 (sk_cons nearH61 (sk_cons nearH62 (sk_cons nearH63 (sk_cons nearH64 (sk_cons nearH65 (sk_cons nearH66 sk_nil))))))) 3 46444225 599722910137 103 173 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 46444225 599722910137 173 NB (by decide +kernel) rfl (by decide))))

private theorem nearH68 : Good false 2 3602612725 47166333578546 63 NB :=
  (chkN_sound [] sk_nil 2 3602612725 47166333578546 63 NB (by decide +kernel) rfl (by decide))

private theorem nearH69 : Good false 2 4311323425 56295301367942 75 NB :=
  (chkN_sound [] sk_nil 2 4311323425 56295301367942 75 NB (by decide +kernel) rfl (by decide))

private theorem nearH70 : Good false 2 467808121225 6094346746737613 91 NB :=
  (chkN_sound [] sk_nil 2 467808121225 6094346746737613 91 NB (by decide +kernel) rfl (by decide))

private theorem nearH71 : Good false 2 5728744825 74553236946734 99 NB :=
  (chkN_sound [] sk_nil 2 5728744825 74553236946734 99 NB (by decide +kernel) rfl (by decide))

private theorem nearH72 : Good false 2 602463154225 7837979594512249 103 NB :=
  (chkN_sound [] sk_nil 2 602463154225 7837979594512249 103 NB (by decide +kernel) rfl (by decide))

private theorem nearH73 : Good false 2 6083100175 79117720841432 105 NB :=
  (chkN_sound [] sk_nil 2 6083100175 79117720841432 105 NB (by decide +kernel) rfl (by decide))

private theorem nearH74 : Good false 2 676169067025 8791956728504131 109 NB :=
  (chkN_sound [] sk_nil 2 676169067025 8791956728504131 109 NB (by decide +kernel) rfl (by decide))

private theorem nearH75 : Good false 3 59059225 760747315783 55 NB :=
  (good_split (chkN_sound [(2, 3602612725, 47166333578546, 63), (2, 4311323425, 56295301367942, 75), (2, 467808121225, 6094346746737613, 91), (2, 5728744825, 74553236946734, 99), (2, 602463154225, 7837979594512249, 103), (2, 6083100175, 79117720841432, 105), (2, 676169067025, 8791956728504131, 109)] (sk_cons nearH68 (sk_cons nearH69 (sk_cons nearH70 (sk_cons nearH71 (sk_cons nearH72 (sk_cons nearH73 (sk_cons nearH74 sk_nil))))))) 3 59059225 760747315783 55 113 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 59059225 760747315783 113 NB (by decide +kernel) rfl (by decide)))

private theorem nearH76 : Good false 2 504192304225 6560918947849513 85 NB :=
  (chkN_sound [] sk_nil 2 504192304225 6560918947849513 85 NB (by decide +kernel) rfl (by decide))

private theorem nearH77 : Good false 2 7099238425 92208526730138 99 NB :=
  (chkN_sound [] sk_nil 2 7099238425 92208526730138 99 NB (by decide +kernel) rfl (by decide))

private theorem nearH78 : Good false 2 746591043025 9694127050006243 103 NB :=
  (chkN_sound [] sk_nil 2 746591043025 9694127050006243 103 NB (by decide +kernel) rfl (by decide))

private theorem nearH79 : Good false 2 7538366575 97853946734024 105 NB :=
  (chkN_sound [] sk_nil 2 7538366575 97853946734024 105 NB (by decide +kernel) rfl (by decide))

private theorem nearH80 : Good false 2 837929698225 10874019830818417 109 NB :=
  (chkN_sound [] sk_nil 2 837929698225 10874019830818417 109 NB (by decide +kernel) rfl (by decide))

private theorem nearH81 : Good false 2 934537891225 12121657651677223 115 NB :=
  (chkN_sound [] sk_nil 2 934537891225 12121657651677223 115 NB (by decide +kernel) rfl (by decide))

private theorem nearH82 : Good false 2 8855751025 114790206745682 123 NB :=
  (chkN_sound [] sk_nil 2 8855751025 114790206745682 123 NB (by decide +kernel) rfl (by decide))

private theorem nearH83 : Good false 3 73188025 940903333981 61 NB :=
  (good_split (chkN_sound [(2, 504192304225, 6560918947849513, 85), (2, 7099238425, 92208526730138, 99), (2, 746591043025, 9694127050006243, 103), (2, 7538366575, 97853946734024, 105), (2, 837929698225, 10874019830818417, 109), (2, 934537891225, 12121657651677223, 115), (2, 8855751025, 114790206745682, 123)] (sk_cons nearH76 (sk_cons nearH77 (sk_cons nearH78 (sk_cons nearH79 (sk_cons nearH80 (sk_cons nearH81 (sk_cons nearH82 sk_nil))))))) 3 73188025 940903333981 61 123 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 73188025 940903333981 123 NB (by decide +kernel) rfl (by decide)))

private theorem nearH84 : Good false 2 13083037525 169736197995026 103 NB :=
  (chkN_sound [] sk_nil 2 13083037525 169736197995026 103 NB (by decide +kernel) rfl (by decide))

private theorem nearH85 : Good false 2 132100075 1713342190768 105 NB :=
  (chkN_sound [] sk_nil 2 132100075 1713342190768 105 NB (by decide +kernel) rfl (by decide))

private theorem nearH86 : Good false 2 14683628725 190395150949094 109 NB :=
  (chkN_sound [] sk_nil 2 14683628725 190395150949094 109 NB (by decide +kernel) rfl (by decide))

private theorem nearH87 : Good false 2 16376561725 212240263881386 115 NB :=
  (chkN_sound [] sk_nil 2 16376561725 212240263881386 115 NB (by decide +kernel) rfl (by decide))

private theorem nearH88 : Good false 3 1282525 16474444142 63 NB :=
  (good_split (chkN_sound [(2, 13083037525, 169736197995026, 103), (2, 132100075, 1713342190768, 105), (2, 14683628725, 190395150949094, 109), (2, 16376561725, 212240263881386, 115)] (sk_cons nearH84 (sk_cons nearH85 (sk_cons nearH86 (sk_cons nearH87 sk_nil)))) 3 1282525 16474444142 63 115 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1282525 16474444142 115 NB (by decide +kernel) rfl (by decide)))

private theorem nearH89 : Good false 3 105987025 1358610208033 73 NB :=
  (chkN_sound [] sk_nil 3 105987025 1358610208033 73 NB (by decide +kernel) rfl (by decide))

private theorem nearH90 : Good false 3 1534825 19663046234 75 NB :=
  (chkN_sound [] sk_nil 3 1534825 19663046234 75 NB (by decide +kernel) rfl (by decide))

private theorem nearH91 : Good false 3 144841225 1852843532293 85 NB :=
  (chkN_sound [] sk_nil 3 144841225 1852843532293 85 NB (by decide +kernel) rfl (by decide))

private theorem nearH92 : Good false 4 21025 265716841 31 NB :=
  (good_split (chkN_sound [(3, 777925, 10097239958, 39), (3, 35343025, 457830117043, 43), (3, 904075, 11691541004, 45), (3, 46444225, 599722910137, 49), (3, 59059225, 760747315783, 55), (3, 73188025, 940903333981, 61), (3, 1282525, 16474444142, 63), (3, 105987025, 1358610208033, 73), (3, 1534825, 19663046234, 75), (3, 144841225, 1852843532293, 85)] (sk_cons nearH20 (sk_cons nearH38 (sk_cons nearH56 (sk_cons nearH67 (sk_cons nearH75 (sk_cons nearH83 (sk_cons nearH88 (sk_cons nearH89 (sk_cons nearH90 (sk_cons nearH91 sk_nil)))))))))) 4 21025 265716841 31 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 21025 265716841 85 NB (by decide +kernel) rfl (by decide)))

private theorem nearH93 : Good false 2 63460787725 832228405390564 99 NB :=
  (chkN_sound [] sk_nil 2 63460787725 832228405390564 99 NB (by decide +kernel) rfl (by decide))

private theorem nearH94 : Good false 2 67386197275 883181164904272 105 NB :=
  (chkN_sound [] sk_nil 2 67386197275 883181164904272 105 NB (by decide +kernel) rfl (by decide))

private theorem nearH95 : Good false 2 122341930975 1596519798096184 189 NB :=
  (chkN_sound [] sk_nil 2 122341930975 1596519798096184 189 NB (by decide +kernel) rfl (by decide))

private theorem nearH96 : Good false 2 126267340525 1647472557609892 195 NB :=
  (chkN_sound [] sk_nil 2 126267340525 1647472557609892 195 NB (by decide +kernel) rfl (by decide))

private theorem nearH97 : Good false 2 138043569175 1800330836151016 213 NB :=
  (chkN_sound [] sk_nil 2 138043569175 1800330836151016 213 NB (by decide +kernel) rfl (by decide))

private theorem nearH98 : Good false 2 145894388275 1902236355178432 225 NB :=
  (chkN_sound [] sk_nil 2 145894388275 1902236355178432 225 NB (by decide +kernel) rfl (by decide))

private theorem nearH99 : Good false 2 157670616925 2055094633719556 243 NB :=
  (chkN_sound [] sk_nil 2 157670616925 2055094633719556 243 NB (by decide +kernel) rfl (by decide))

private theorem nearH100 : Good false 3 654234925 8492126585618 39 NB :=
  (good_split (chkN_sound [(2, 63460787725, 832228405390564, 99), (2, 67386197275, 883181164904272, 105)] (sk_cons nearH93 (sk_cons nearH94 sk_nil)) 3 654234925 8492126585618 39 147 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 122341930975, 1596519798096184, 189), (2, 126267340525, 1647472557609892, 195), (2, 138043569175, 1800330836151016, 213), (2, 145894388275, 1902236355178432, 225), (2, 157670616925, 2055094633719556, 243)] (sk_cons nearH95 (sk_cons nearH96 (sk_cons nearH97 (sk_cons nearH98 (sk_cons nearH99 sk_nil))))) 3 654234925 8492126585618 147 265 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 654234925 8492126585618 265 NB (by decide +kernel) rfl (by decide))))

private theorem nearH101 : Good false 2 55503876475 727641162178216 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 55503876475 727641162178216 75 1619 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 55503876475 727641162178216 1619 NB (by decide +kernel) rfl (by decide)))

private theorem nearH102 : Good false 2 96561538525 1258622550794752 129 NB :=
  (chkN_sound [] sk_nil 2 96561538525 1258622550794752 129 NB (by decide +kernel) rfl (by decide))

private theorem nearH103 : Good false 2 114809388325 1494614279068768 153 NB :=
  (chkN_sound [] sk_nil 2 114809388325 1494614279068768 153 NB (by decide +kernel) rfl (by decide))

private theorem nearH104 : Good false 2 119371350775 1553612211137272 159 NB :=
  (chkN_sound [] sk_nil 2 119371350775 1553612211137272 159 NB (by decide +kernel) rfl (by decide))

private theorem nearH105 : Good false 2 123933313225 1612610143205776 165 NB :=
  (chkN_sound [] sk_nil 2 123933313225 1612610143205776 165 NB (by decide +kernel) rfl (by decide))

private theorem nearH106 : Good false 2 142181163025 1848601871479792 189 NB :=
  (chkN_sound [] sk_nil 2 142181163025 1848601871479792 189 NB (by decide +kernel) rfl (by decide))

private theorem nearH107 : Good false 2 146743125475 1907599803548296 195 NB :=
  (chkN_sound [] sk_nil 2 146743125475 1907599803548296 195 NB (by decide +kernel) rfl (by decide))

private theorem nearH108 : Good false 3 760327075 9832988678084 45 NB :=
  (good_split (chkN_sound [(2, 55503876475, 727641162178216, 75), (2, 96561538525, 1258622550794752, 129), (2, 114809388325, 1494614279068768, 153), (2, 119371350775, 1553612211137272, 159), (2, 123933313225, 1612610143205776, 165), (2, 142181163025, 1848601871479792, 189), (2, 146743125475, 1907599803548296, 195)] (sk_cons nearH101 (sk_cons nearH102 (sk_cons nearH103 (sk_cons nearH104 (sk_cons nearH105 (sk_cons nearH106 (sk_cons nearH107 sk_nil))))))) 3 760327075 9832988678084 45 199 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 760327075 9832988678084 199 NB (by decide +kernel) rfl (by decide)))

private theorem nearH109 : Good false 3 49668808225 639814695121693 55 NB :=
  (chkN_sound [] sk_nil 3 49668808225 639814695121693 55 NB (by decide +kernel) rfl (by decide))

private theorem nearH110 : Good false 3 61551129025 791332111570351 61 NB :=
  (chkN_sound [] sk_nil 3 61551129025 791332111570351 61 NB (by decide +kernel) rfl (by decide))

private theorem nearH111 : Good false 3 1078603525 13855574955482 63 NB :=
  (chkN_sound [] sk_nil 3 1078603525 13855574955482 63 NB (by decide +kernel) rfl (by decide))

private theorem nearH112 : Good false 3 1184695675 15196437047948 69 NB :=
  (chkN_sound [] sk_nil 3 1184695675 15196437047948 69 NB (by decide +kernel) rfl (by decide))

private theorem nearH113 : Good false 3 1290787825 16537299140414 75 NB :=
  (chkN_sound [] sk_nil 3 1290787825 16537299140414 75 NB (by decide +kernel) rfl (by decide))

private theorem nearH114 : Good false 4 17682025 223477015411 31 NB :=
  (chkN_sound [(3, 654234925, 8492126585618, 39), (3, 760327075, 9832988678084, 45), (3, 49668808225, 639814695121693, 55), (3, 61551129025, 791332111570351, 61), (3, 1078603525, 13855574955482, 63), (3, 1184695675, 15196437047948, 69), (3, 1290787825, 16537299140414, 75)] (sk_cons nearH100 (sk_cons nearH108 (sk_cons nearH109 (sk_cons nearH110 (sk_cons nearH111 (sk_cons nearH112 (sk_cons nearH113 sk_nil))))))) 4 17682025 223477015411 31 NB (by decide +kernel) rfl (by decide))

private theorem nearHLo2 : Good false 5 25 305071 25 33 :=
  chkN_sound [(4, 21025, 265716841, 31), (4, 17682025, 223477015411, 31)] (sk_cons nearH92 (sk_cons nearH114 sk_nil))
    5 25 305071 25 33 (by decide +kernel) rfl (by decide)

private theorem nearH116 : Good false 2 6087263125 79876985285812 315 NB :=
  (good_split (chkN_sound [] sk_nil 2 6087263125 79876985285812 315 2315 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6087263125 79876985285812 2315 4315 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6087263125 79876985285812 4315 NB (by decide +kernel) rfl (by decide))))

private theorem nearH117 : Good false 2 6437329375 84455920748056 333 NB :=
  (good_split (chkN_sound [] sk_nil 2 6437329375 84455920748056 333 2333 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6437329375 84455920748056 2333 4333 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6437329375 84455920748056 4333 NB (by decide +kernel) rfl (by decide))))

private theorem nearH118 : Good false 2 6554018125 85982232568804 339 NB :=
  (good_split (chkN_sound [] sk_nil 2 6554018125 85982232568804 339 2339 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6554018125 85982232568804 2339 4339 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6554018125 85982232568804 4339 NB (by decide +kernel) rfl (by decide))))

private theorem nearH119 : Good false 2 7137461875 93613791672544 369 NB :=
  (good_split (chkN_sound [] sk_nil 2 7137461875 93613791672544 369 2259 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7137461875 93613791672544 2259 3383 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7137461875 93613791672544 3383 NB (by decide +kernel) rfl (by decide))))

private theorem nearH120 : Good false 2 7254150625 95140103493292 375 NB :=
  (good_split (chkN_sound [] sk_nil 2 7254150625 95140103493292 375 2183 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7254150625 95140103493292 2183 3315 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7254150625 95140103493292 3315 NB (by decide +kernel) rfl (by decide))))

private theorem nearH121 : Good false 2 7604216875 99719038955536 393 NB :=
  (good_split (chkN_sound [] sk_nil 2 7604216875 99719038955536 393 2057 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7604216875 99719038955536 2057 NB (by decide +kernel) rfl (by decide)))

private theorem nearH122 : Good false 2 7720905625 101245350776284 399 NB :=
  (good_split (chkN_sound [] sk_nil 2 7720905625 101245350776284 399 1995 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7720905625 101245350776284 1995 NB (by decide +kernel) rfl (by decide)))

private theorem nearH123 : Good false 2 8187660625 107350598059276 423 NB :=
  (good_split (chkN_sound [] sk_nil 2 8187660625 107350598059276 423 1895 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8187660625 107350598059276 1895 NB (by decide +kernel) rfl (by decide)))

private theorem nearH124 : Good false 2 8421038125 110403221700772 435 NB :=
  (good_split (chkN_sound [] sk_nil 2 8421038125 110403221700772 435 1871 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8421038125 110403221700772 1871 NB (by decide +kernel) rfl (by decide)))

private theorem nearH125 : Good false 2 8771104375 114982157163016 453 NB :=
  (good_split (chkN_sound [] sk_nil 2 8771104375 114982157163016 453 1833 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8771104375 114982157163016 1833 NB (by decide +kernel) rfl (by decide)))

private theorem nearH126 : Good false 2 8887793125 116508468983764 459 NB :=
  (good_split (chkN_sound [] sk_nil 2 8887793125 116508468983764 459 1799 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8887793125 116508468983764 1799 NB (by decide +kernel) rfl (by decide)))

private theorem nearH127 : Good false 2 9471236875 124140028087504 489 NB :=
  (chkN_sound [] sk_nil 2 9471236875 124140028087504 489 NB (by decide +kernel) rfl (by decide))

private theorem nearH128 : Good false 2 9587925625 125666339908252 495 NB :=
  (chkN_sound [] sk_nil 2 9587925625 125666339908252 495 NB (by decide +kernel) rfl (by decide))

private theorem nearH129 : Good false 2 10171369375 133297899011992 525 NB :=
  (chkN_sound [] sk_nil 2 10171369375 133297899011992 525 NB (by decide +kernel) rfl (by decide))

private theorem nearH130 : Good false 2 10521435625 137876834474236 543 NB :=
  (chkN_sound [] sk_nil 2 10521435625 137876834474236 543 NB (by decide +kernel) rfl (by decide))

private theorem nearH131 : Good false 2 10638124375 139403146294984 549 NB :=
  (chkN_sound [] sk_nil 2 10638124375 139403146294984 549 NB (by decide +kernel) rfl (by decide))

private theorem nearH132 : Good false 2 11104879375 145508393577976 573 NB :=
  (chkN_sound [] sk_nil 2 11104879375 145508393577976 573 NB (by decide +kernel) rfl (by decide))

private theorem nearH133 : Good false 2 11221568125 147034705398724 579 NB :=
  (chkN_sound [] sk_nil 2 11221568125 147034705398724 579 NB (by decide +kernel) rfl (by decide))

private theorem nearH134 : Good false 2 11338256875 148561017219472 585 NB :=
  (chkN_sound [] sk_nil 2 11338256875 148561017219472 585 NB (by decide +kernel) rfl (by decide))

private theorem nearH135 : Good false 2 11688323125 153139952681716 603 NB :=
  (chkN_sound [] sk_nil 2 11688323125 153139952681716 603 NB (by decide +kernel) rfl (by decide))

private theorem nearH136 : Good false 2 11805011875 154666264502464 609 NB :=
  (chkN_sound [] sk_nil 2 11805011875 154666264502464 609 NB (by decide +kernel) rfl (by decide))

private theorem nearH137 : Good false 2 11921700625 156192576323212 615 NB :=
  (chkN_sound [] sk_nil 2 11921700625 156192576323212 615 NB (by decide +kernel) rfl (by decide))

private theorem nearH138 : Good false 2 12271766875 160771511785456 633 NB :=
  (chkN_sound [] sk_nil 2 12271766875 160771511785456 633 NB (by decide +kernel) rfl (by decide))

private theorem nearH139 : Good false 2 12505144375 163824135426952 645 NB :=
  (chkN_sound [] sk_nil 2 12505144375 163824135426952 645 NB (by decide +kernel) rfl (by decide))

private theorem nearH140 : Good false 2 13088588125 171455694530692 675 NB :=
  (chkN_sound [] sk_nil 2 13088588125 171455694530692 675 NB (by decide +kernel) rfl (by decide))

private theorem nearH141 : Good false 2 13438654375 176034629992936 693 NB :=
  (chkN_sound [] sk_nil 2 13438654375 176034629992936 693 NB (by decide +kernel) rfl (by decide))

private theorem nearH142 : Good false 2 13555343125 177560941813684 699 NB :=
  (chkN_sound [] sk_nil 2 13555343125 177560941813684 699 NB (by decide +kernel) rfl (by decide))

private theorem nearH143 : Good false 2 15305674375 200455619124904 789 NB :=
  (chkN_sound [] sk_nil 2 15305674375 200455619124904 789 NB (by decide +kernel) rfl (by decide))

private theorem nearH144 : Good false 2 16005806875 209613490049392 825 NB :=
  (chkN_sound [] sk_nil 2 16005806875 209613490049392 825 NB (by decide +kernel) rfl (by decide))

private theorem nearH145 : Good false 2 16355873125 214192425511636 843 NB :=
  (chkN_sound [] sk_nil 2 16355873125 214192425511636 843 NB (by decide +kernel) rfl (by decide))

private theorem nearH146 : Good false 2 16589250625 217245049153132 855 NB :=
  (chkN_sound [] sk_nil 2 16589250625 217245049153132 855 NB (by decide +kernel) rfl (by decide))

private theorem nearH147 : Good false 3 19448125 254385303458 39 NB :=
  (good_split (chkN_sound [(2, 6087263125, 79876985285812, 315), (2, 6437329375, 84455920748056, 333), (2, 6554018125, 85982232568804, 339), (2, 7137461875, 93613791672544, 369), (2, 7254150625, 95140103493292, 375), (2, 7604216875, 99719038955536, 393), (2, 7720905625, 101245350776284, 399), (2, 8187660625, 107350598059276, 423), (2, 8421038125, 110403221700772, 435), (2, 8771104375, 114982157163016, 453)] (sk_cons nearH116 (sk_cons nearH117 (sk_cons nearH118 (sk_cons nearH119 (sk_cons nearH120 (sk_cons nearH121 (sk_cons nearH122 (sk_cons nearH123 (sk_cons nearH124 (sk_cons nearH125 sk_nil)))))))))) 3 19448125 254385303458 39 453 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 8887793125, 116508468983764, 459), (2, 9471236875, 124140028087504, 489), (2, 9587925625, 125666339908252, 495), (2, 10171369375, 133297899011992, 525), (2, 10521435625, 137876834474236, 543), (2, 10638124375, 139403146294984, 549), (2, 11104879375, 145508393577976, 573), (2, 11221568125, 147034705398724, 579), (2, 11338256875, 148561017219472, 585), (2, 11688323125, 153139952681716, 603)] (sk_cons nearH126 (sk_cons nearH127 (sk_cons nearH128 (sk_cons nearH129 (sk_cons nearH130 (sk_cons nearH131 (sk_cons nearH132 (sk_cons nearH133 (sk_cons nearH134 (sk_cons nearH135 sk_nil)))))))))) 3 19448125 254385303458 453 603 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 11805011875, 154666264502464, 609), (2, 11921700625, 156192576323212, 615), (2, 12271766875, 160771511785456, 633), (2, 12505144375, 163824135426952, 645), (2, 13088588125, 171455694530692, 675), (2, 13438654375, 176034629992936, 693), (2, 13555343125, 177560941813684, 699)] (sk_cons nearH136 (sk_cons nearH137 (sk_cons nearH138 (sk_cons nearH139 (sk_cons nearH140 (sk_cons nearH141 (sk_cons nearH142 sk_nil))))))) 3 19448125 254385303458 603 707 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 15305674375, 200455619124904, 789), (2, 16005806875, 209613490049392, 825), (2, 16355873125, 214192425511636, 843), (2, 16589250625, 217245049153132, 855)] (sk_cons nearH143 (sk_cons nearH144 (sk_cons nearH145 (sk_cons nearH146 sk_nil)))) 3 19448125 254385303458 707 857 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 19448125 254385303458 857 NB (by decide +kernel) rfl (by decide))))))

private theorem nearH148 : Good false 2 197037364375 2583697806321632 225 NB :=
  (chkN_sound [] sk_nil 2 197037364375 2583697806321632 225 NB (by decide +kernel) rfl (by decide))

private theorem nearH149 : Good false 2 212941725625 2791316380043906 243 NB :=
  (chkN_sound [] sk_nil 2 212941725625 2791316380043906 243 NB (by decide +kernel) rfl (by decide))

private theorem nearH150 : Good false 2 223544633125 2929728762525422 255 NB :=
  (chkN_sound [] sk_nil 2 223544633125 2929728762525422 255 NB (by decide +kernel) rfl (by decide))

private theorem nearH151 : Good false 2 239448994375 3137347336247696 273 NB :=
  (chkN_sound [] sk_nil 2 239448994375 3137347336247696 273 NB (by decide +kernel) rfl (by decide))

private theorem nearH152 : Good false 2 244750448125 3206553527488454 279 NB :=
  (chkN_sound [] sk_nil 2 244750448125 3206553527488454 279 NB (by decide +kernel) rfl (by decide))

private theorem nearH153 : Good false 2 250051901875 3275759718729212 285 NB :=
  (chkN_sound [] sk_nil 2 250051901875 3275759718729212 285 NB (by decide +kernel) rfl (by decide))

private theorem nearH154 : Good false 2 271257716875 3552584483692244 309 NB :=
  (chkN_sound [] sk_nil 2 271257716875 3552584483692244 309 NB (by decide +kernel) rfl (by decide))

private theorem nearH155 : Good false 2 276559170625 3621790674933002 315 NB :=
  (chkN_sound [] sk_nil 2 276559170625 3621790674933002 315 NB (by decide +kernel) rfl (by decide))

private theorem nearH156 : Good false 2 292463531875 3829409248655276 333 NB :=
  (chkN_sound [] sk_nil 2 292463531875 3829409248655276 333 NB (by decide +kernel) rfl (by decide))

private theorem nearH157 : Good false 2 297764985625 3898615439896034 339 NB :=
  (chkN_sound [] sk_nil 2 297764985625 3898615439896034 339 NB (by decide +kernel) rfl (by decide))

private theorem nearH158 : Good false 2 345478069375 4521471161062856 393 NB :=
  (chkN_sound [] sk_nil 2 345478069375 4521471161062856 393 NB (by decide +kernel) rfl (by decide))

private theorem nearH159 : Good false 2 350779523125 4590677352303614 399 NB :=
  (chkN_sound [] sk_nil 2 350779523125 4590677352303614 399 NB (by decide +kernel) rfl (by decide))

private theorem nearH160 : Good false 2 371985338125 4867502117266646 423 NB :=
  (chkN_sound [] sk_nil 2 371985338125 4867502117266646 423 NB (by decide +kernel) rfl (by decide))

private theorem nearH161 : Good false 2 382588245625 5005914499748162 435 NB :=
  (chkN_sound [] sk_nil 2 382588245625 5005914499748162 435 NB (by decide +kernel) rfl (by decide))

private theorem nearH162 : Good false 2 398492606875 5213533073470436 453 NB :=
  (chkN_sound [] sk_nil 2 398492606875 5213533073470436 453 NB (by decide +kernel) rfl (by decide))

private theorem nearH163 : Good false 2 403794060625 5282739264711194 459 NB :=
  (chkN_sound [] sk_nil 2 403794060625 5282739264711194 459 NB (by decide +kernel) rfl (by decide))

private theorem nearH164 : Good false 2 430301329375 5628770220914984 489 NB :=
  (chkN_sound [] sk_nil 2 430301329375 5628770220914984 489 NB (by decide +kernel) rfl (by decide))

private theorem nearH165 : Good false 3 883575625 11534365206793 43 NB :=
  (good_split (chkN_sound [(2, 197037364375, 2583697806321632, 225), (2, 212941725625, 2791316380043906, 243), (2, 223544633125, 2929728762525422, 255), (2, 239448994375, 3137347336247696, 273), (2, 244750448125, 3206553527488454, 279), (2, 250051901875, 3275759718729212, 285), (2, 271257716875, 3552584483692244, 309), (2, 276559170625, 3621790674933002, 315), (2, 292463531875, 3829409248655276, 333), (2, 297764985625, 3898615439896034, 339)] (sk_cons nearH148 (sk_cons nearH149 (sk_cons nearH150 (sk_cons nearH151 (sk_cons nearH152 (sk_cons nearH153 (sk_cons nearH154 (sk_cons nearH155 (sk_cons nearH156 (sk_cons nearH157 sk_nil)))))))))) 3 883575625 11534365206793 43 339 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 345478069375, 4521471161062856, 393), (2, 350779523125, 4590677352303614, 399), (2, 371985338125, 4867502117266646, 423), (2, 382588245625, 5005914499748162, 435), (2, 398492606875, 5213533073470436, 453), (2, 403794060625, 5282739264711194, 459), (2, 430301329375, 5628770220914984, 489)] (sk_cons nearH158 (sk_cons nearH159 (sk_cons nearH160 (sk_cons nearH161 (sk_cons nearH162 (sk_cons nearH163 (sk_cons nearH164 sk_nil))))))) 3 883575625 11534365206793 339 495 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 883575625 11534365206793 495 NB (by decide +kernel) rfl (by decide))))

private theorem nearH166 : Good false 2 3412883125 44771813408608 153 NB :=
  (good_split (chkN_sound [] sk_nil 2 3412883125 44771813408608 153 2153 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3412883125 44771813408608 2153 3961 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3412883125 44771813408608 3961 5073 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3412883125 44771813408608 5073 6185 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3412883125 44771813408608 6185 NB (by decide +kernel) rfl (by decide))))))

private theorem nearH167 : Good false 2 3548494375 46539121832632 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 3548494375 46539121832632 159 2051 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3548494375 46539121832632 2051 3123 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3548494375 46539121832632 3123 NB (by decide +kernel) rfl (by decide))))

private theorem nearH168 : Good false 2 3684105625 48306430256656 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 3684105625 48306430256656 165 1781 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3684105625 48306430256656 1781 NB (by decide +kernel) rfl (by decide)))

private theorem nearH169 : Good false 2 4090939375 53608355528728 183 NB :=
  (chkN_sound [] sk_nil 2 4090939375 53608355528728 183 NB (by decide +kernel) rfl (by decide))

private theorem nearH170 : Good false 2 4226550625 55375663952752 189 NB :=
  (chkN_sound [] sk_nil 2 4226550625 55375663952752 189 NB (by decide +kernel) rfl (by decide))

private theorem nearH171 : Good false 2 4362161875 57142972376776 195 NB :=
  (chkN_sound [] sk_nil 2 4362161875 57142972376776 195 NB (by decide +kernel) rfl (by decide))

private theorem nearH172 : Good false 2 4768995625 62444897648848 213 NB :=
  (chkN_sound [] sk_nil 2 4768995625 62444897648848 213 NB (by decide +kernel) rfl (by decide))

private theorem nearH173 : Good false 2 5040218125 65979514496896 225 NB :=
  (chkN_sound [] sk_nil 2 5040218125 65979514496896 225 NB (by decide +kernel) rfl (by decide))

private theorem nearH174 : Good false 2 1164652016875 15245097017035028 229 NB :=
  (chkN_sound [] sk_nil 2 1164652016875 15245097017035028 229 NB (by decide +kernel) rfl (by decide))

private theorem nearH175 : Good false 2 1227033191875 16059826200510092 235 NB :=
  (chkN_sound [] sk_nil 2 1227033191875 16059826200510092 235 NB (by decide +kernel) rfl (by decide))

private theorem nearH176 : Good false 2 6125108125 80117981889088 273 NB :=
  (chkN_sound [] sk_nil 2 6125108125 80117981889088 273 NB (by decide +kernel) rfl (by decide))

private theorem nearH177 : Good false 2 6260719375 81885290313112 279 NB :=
  (chkN_sound [] sk_nil 2 6260719375 81885290313112 279 NB (by decide +kernel) rfl (by decide))

private theorem nearH178 : Good false 2 6396330625 83652598737136 285 NB :=
  (chkN_sound [] sk_nil 2 6396330625 83652598737136 285 NB (by decide +kernel) rfl (by decide))

private theorem nearH179 : Good false 2 6938775625 90721832433232 309 NB :=
  (chkN_sound [] sk_nil 2 6938775625 90721832433232 309 NB (by decide +kernel) rfl (by decide))

private theorem nearH180 : Good false 2 7074386875 92489140857256 315 NB :=
  (chkN_sound [] sk_nil 2 7074386875 92489140857256 315 NB (by decide +kernel) rfl (by decide))

private theorem nearH181 : Good false 2 7481220625 97791066129328 333 NB :=
  (chkN_sound [] sk_nil 2 7481220625 97791066129328 333 NB (by decide +kernel) rfl (by decide))

private theorem nearH182 : Good false 2 7616831875 99558374553352 339 NB :=
  (chkN_sound [] sk_nil 2 7616831875 99558374553352 339 NB (by decide +kernel) rfl (by decide))

private theorem nearH183 : Good false 2 8159276875 106627608249448 363 NB :=
  (chkN_sound [] sk_nil 2 8159276875 106627608249448 363 NB (by decide +kernel) rfl (by decide))

private theorem nearH184 : Good false 2 8294888125 108394916673472 369 NB :=
  (chkN_sound [] sk_nil 2 8294888125 108394916673472 369 NB (by decide +kernel) rfl (by decide))

private theorem nearH185 : Good false 2 8430499375 110162225097496 375 NB :=
  (chkN_sound [] sk_nil 2 8430499375 110162225097496 375 NB (by decide +kernel) rfl (by decide))

private theorem nearH186 : Good false 3 22601875 294551404004 45 NB :=
  (good_split (chkN_sound [(2, 3412883125, 44771813408608, 153), (2, 3548494375, 46539121832632, 159), (2, 3684105625, 48306430256656, 165), (2, 4090939375, 53608355528728, 183), (2, 4226550625, 55375663952752, 189), (2, 4362161875, 57142972376776, 195), (2, 4768995625, 62444897648848, 213), (2, 5040218125, 65979514496896, 225), (2, 1164652016875, 15245097017035028, 229), (2, 1227033191875, 16059826200510092, 235)] (sk_cons nearH166 (sk_cons nearH167 (sk_cons nearH168 (sk_cons nearH169 (sk_cons nearH170 (sk_cons nearH171 (sk_cons nearH172 (sk_cons nearH173 (sk_cons nearH174 (sk_cons nearH175 sk_nil)))))))))) 3 22601875 294551404004 45 235 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 6125108125, 80117981889088, 273), (2, 6260719375, 81885290313112, 279), (2, 6396330625, 83652598737136, 285), (2, 6938775625, 90721832433232, 309), (2, 7074386875, 92489140857256, 315), (2, 7481220625, 97791066129328, 333), (2, 7616831875, 99558374553352, 339), (2, 8159276875, 106627608249448, 363), (2, 8294888125, 108394916673472, 369), (2, 8430499375, 110162225097496, 375)] (sk_cons nearH176 (sk_cons nearH177 (sk_cons nearH178 (sk_cons nearH179 (sk_cons nearH180 (sk_cons nearH181 (sk_cons nearH182 (sk_cons nearH183 (sk_cons nearH184 (sk_cons nearH185 sk_nil)))))))))) 3 22601875 294551404004 235 375 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 22601875 294551404004 375 NB (by decide +kernel) rfl (by decide))))

private theorem nearH187 : Good false 2 175326949375 2296590519618824 153 NB :=
  (chkN_sound [] sk_nil 2 175326949375 2296590519618824 153 NB (by decide +kernel) rfl (by decide))

private theorem nearH188 : Good false 2 182293583125 2387245408551146 159 NB :=
  (chkN_sound [] sk_nil 2 182293583125 2387245408551146 159 NB (by decide +kernel) rfl (by decide))

private theorem nearH189 : Good false 2 189260216875 2477900297483468 165 NB :=
  (chkN_sound [] sk_nil 2 189260216875 2477900297483468 165 NB (by decide +kernel) rfl (by decide))

private theorem nearH190 : Good false 2 210160118125 2749864964280434 183 NB :=
  (chkN_sound [] sk_nil 2 210160118125 2749864964280434 183 NB (by decide +kernel) rfl (by decide))

private theorem nearH191 : Good false 2 224093385625 2931174742145078 195 NB :=
  (chkN_sound [] sk_nil 2 224093385625 2931174742145078 195 NB (by decide +kernel) rfl (by decide))

private theorem nearH192 : Good false 2 244993286875 3203139408942044 213 NB :=
  (chkN_sound [] sk_nil 2 244993286875 3203139408942044 213 NB (by decide +kernel) rfl (by decide))

private theorem nearH193 : Good false 2 258926554375 3384449186806688 225 NB :=
  (chkN_sound [] sk_nil 2 258926554375 3384449186806688 225 NB (by decide +kernel) rfl (by decide))

private theorem nearH194 : Good false 2 384325961875 5016237187588484 333 NB :=
  (chkN_sound [] sk_nil 2 384325961875 5016237187588484 333 NB (by decide +kernel) rfl (by decide))

private theorem nearH195 : Good false 2 391292595625 5106892076520806 339 NB :=
  (chkN_sound [] sk_nil 2 391292595625 5106892076520806 339 NB (by decide +kernel) rfl (by decide))

private theorem nearH196 : Good false 3 1161105625 15109148155387 49 NB :=
  (good_split (chkN_sound [(2, 175326949375, 2296590519618824, 153), (2, 182293583125, 2387245408551146, 159), (2, 189260216875, 2477900297483468, 165), (2, 210160118125, 2749864964280434, 183), (2, 224093385625, 2931174742145078, 195), (2, 244993286875, 3203139408942044, 213), (2, 258926554375, 3384449186806688, 225)] (sk_cons nearH187 (sk_cons nearH188 (sk_cons nearH189 (sk_cons nearH190 (sk_cons nearH191 (sk_cons nearH192 (sk_cons nearH193 sk_nil))))))) 3 1161105625 15109148155387 49 241 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 384325961875, 5016237187588484, 333), (2, 391292595625, 5106892076520806, 339)] (sk_cons nearH194 (sk_cons nearH195 sk_nil)) 3 1161105625 15109148155387 241 347 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1161105625 15109148155387 347 NB (by decide +kernel) rfl (by decide))))

private theorem nearH197 : Good false 2 152077504375 1993256128295432 105 NB :=
  (chkN_sound [] sk_nil 2 152077504375 1993256128295432 105 NB (by decide +kernel) rfl (by decide))

private theorem nearH198 : Good false 2 187513039375 2453238311748224 129 NB :=
  (chkN_sound [] sk_nil 2 187513039375 2453238311748224 129 NB (by decide +kernel) rfl (by decide))

private theorem nearH199 : Good false 2 276101876875 3603193770380204 189 NB :=
  (chkN_sound [] sk_nil 2 276101876875 3603193770380204 189 NB (by decide +kernel) rfl (by decide))

private theorem nearH200 : Good false 2 284960760625 3718189316243402 195 NB :=
  (chkN_sound [] sk_nil 2 284960760625 3718189316243402 195 NB (by decide +kernel) rfl (by decide))

private theorem nearH201 : Good false 2 329255179375 4293167045559392 225 NB :=
  (chkN_sound [] sk_nil 2 329255179375 4293167045559392 225 NB (by decide +kernel) rfl (by decide))

private theorem nearH202 : Good false 2 355831830625 4638153683148986 243 NB :=
  (chkN_sound [] sk_nil 2 355831830625 4638153683148986 243 NB (by decide +kernel) rfl (by decide))

private theorem nearH203 : Good false 3 1476480625 19165924310533 55 NB :=
  (good_split (chkN_sound [(2, 152077504375, 1993256128295432, 105), (2, 187513039375, 2453238311748224, 129)] (sk_cons nearH197 (sk_cons nearH198 sk_nil)) 3 1476480625 19165924310533 55 145 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 276101876875, 3603193770380204, 189), (2, 284960760625, 3718189316243402, 195), (2, 329255179375, 4293167045559392, 225), (2, 355831830625, 4638153683148986, 243)] (sk_cons nearH199 (sk_cons nearH200 (sk_cons nearH201 (sk_cons nearH202 sk_nil)))) 3 1476480625 19165924310533 145 269 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1476480625 19165924310533 269 NB (by decide +kernel) rfl (by decide))))

private theorem nearH204 : Good false 2 177480960625 2323059979878638 99 NB :=
  (chkN_sound [] sk_nil 2 177480960625 2323059979878638 99 NB (by decide +kernel) rfl (by decide))

private theorem nearH205 : Good false 2 276284794375 3603113438179112 153 NB :=
  (chkN_sound [] sk_nil 2 276284794375 3603113438179112 153 NB (by decide +kernel) rfl (by decide))

private theorem nearH206 : Good false 2 287262998125 3745341600212498 159 NB :=
  (chkN_sound [] sk_nil 2 287262998125 3745341600212498 159 NB (by decide +kernel) rfl (by decide))

private theorem nearH207 : Good false 2 298241201875 3887569762245884 165 NB :=
  (chkN_sound [] sk_nil 2 298241201875 3887569762245884 165 NB (by decide +kernel) rfl (by decide))

private theorem nearH208 : Good false 2 331175813125 4314254248346042 183 NB :=
  (chkN_sound [] sk_nil 2 331175813125 4314254248346042 183 NB (by decide +kernel) rfl (by decide))

private theorem nearH209 : Good false 2 342154016875 4456482410379428 189 NB :=
  (chkN_sound [] sk_nil 2 342154016875 4456482410379428 189 NB (by decide +kernel) rfl (by decide))

private theorem nearH210 : Good false 2 353132220625 4598710572412814 195 NB :=
  (chkN_sound [] sk_nil 2 353132220625 4598710572412814 195 NB (by decide +kernel) rfl (by decide))

private theorem nearH211 : Good false 2 386066831875 5025395058512972 213 NB :=
  (chkN_sound [] sk_nil 2 386066831875 5025395058512972 213 NB (by decide +kernel) rfl (by decide))

private theorem nearH212 : Good false 2 408023239375 5309851382579744 225 NB :=
  (chkN_sound [] sk_nil 2 408023239375 5309851382579744 225 NB (by decide +kernel) rfl (by decide))

private theorem nearH213 : Good false 3 1829700625 23704693672231 61 NB :=
  (chkN_sound [(2, 177480960625, 2323059979878638, 99), (2, 276284794375, 3603113438179112, 153), (2, 287262998125, 3745341600212498, 159), (2, 298241201875, 3887569762245884, 165), (2, 331175813125, 4314254248346042, 183), (2, 342154016875, 4456482410379428, 189), (2, 353132220625, 4598710572412814, 195), (2, 386066831875, 5025395058512972, 213), (2, 408023239375, 5309851382579744, 225)] (sk_cons nearH204 (sk_cons nearH205 (sk_cons nearH206 (sk_cons nearH207 (sk_cons nearH208 (sk_cons nearH209 (sk_cons nearH210 (sk_cons nearH211 (sk_cons nearH212 sk_nil))))))))) 3 1829700625 23704693672231 61 NB (by decide +kernel) rfl (by decide))

private theorem nearH214 : Good false 2 3110123125 40674871152916 99 NB :=
  (chkN_sound [] sk_nil 2 3110123125 40674871152916 99 NB (by decide +kernel) rfl (by decide))

private theorem nearH215 : Good false 2 327075938125 4276257117229526 103 NB :=
  (chkN_sound [] sk_nil 2 327075938125 4276257117229526 103 NB (by decide +kernel) rfl (by decide))

private theorem nearH216 : Good false 2 3302501875 43165169386768 105 NB :=
  (chkN_sound [] sk_nil 2 3302501875 43165169386768 105 NB (by decide +kernel) rfl (by decide))

private theorem nearH217 : Good false 2 367090718125 4796729448104594 109 NB :=
  (chkN_sound [] sk_nil 2 367090718125 4796729448104594 109 NB (by decide +kernel) rfl (by decide))

private theorem nearH218 : Good false 2 409414043125 5347085357785886 115 NB :=
  (chkN_sound [] sk_nil 2 409414043125 5347085357785886 115 NB (by decide +kernel) rfl (by decide))

private theorem nearH219 : Good false 2 4072016875 53126362322176 129 NB :=
  (chkN_sound [] sk_nil 2 4072016875 53126362322176 129 NB (by decide +kernel) rfl (by decide))

private theorem nearH220 : Good false 2 550235288125 7177454559667106 133 NB :=
  (chkN_sound [] sk_nil 2 550235288125 7177454559667106 133 NB (by decide +kernel) rfl (by decide))

private theorem nearH221 : Good false 2 601792793125 7847344784573294 139 NB :=
  (chkN_sound [] sk_nil 2 601792793125 7847344784573294 139 NB (by decide +kernel) rfl (by decide))

private theorem nearH222 : Good false 2 711833438125 9276775970804342 151 NB :=
  (chkN_sound [] sk_nil 2 711833438125 9276775970804342 151 NB (by decide +kernel) rfl (by decide))

private theorem nearH223 : Good false 2 4841531875 63087555257584 153 NB :=
  (chkN_sound [] sk_nil 2 4841531875 63087555257584 153 NB (by decide +kernel) rfl (by decide))

private theorem nearH224 : Good false 3 32063125 415049705642 63 NB :=
  (good_split (chkN_sound [(2, 3110123125, 40674871152916, 99), (2, 327075938125, 4276257117229526, 103), (2, 3302501875, 43165169386768, 105), (2, 367090718125, 4796729448104594, 109), (2, 409414043125, 5347085357785886, 115), (2, 4072016875, 53126362322176, 129), (2, 550235288125, 7177454559667106, 133), (2, 601792793125, 7847344784573294, 139), (2, 711833438125, 9276775970804342, 151), (2, 4841531875, 63087555257584, 153)] (sk_cons nearH214 (sk_cons nearH215 (sk_cons nearH216 (sk_cons nearH217 (sk_cons nearH218 (sk_cons nearH219 (sk_cons nearH220 (sk_cons nearH221 (sk_cons nearH222 (sk_cons nearH223 sk_nil)))))))))) 3 32063125 415049705642 63 153 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 32063125 415049705642 153 NB (by decide +kernel) rfl (by decide)))

private theorem nearH225 : Good false 2 391418745625 5103919785080402 103 NB :=
  (chkN_sound [] sk_nil 2 391418745625 5103919785080402 103 NB (by decide +kernel) rfl (by decide))

private theorem nearH226 : Good false 2 3952174375 51519718300336 105 NB :=
  (chkN_sound [] sk_nil 2 3952174375 51519718300336 105 NB (by decide +kernel) rfl (by decide))

private theorem nearH227 : Good false 2 439305285625 5725128696124838 109 NB :=
  (chkN_sound [] sk_nil 2 439305285625 5725128696124838 109 NB (by decide +kernel) rfl (by decide))

private theorem nearH228 : Good false 2 4642845625 60436592621548 123 NB :=
  (chkN_sound [] sk_nil 2 4642845625 60436592621548 123 NB (by decide +kernel) rfl (by decide))

private theorem nearH229 : Good false 2 4873069375 63408884061952 129 NB :=
  (chkN_sound [] sk_nil 2 4873069375 63408884061952 129 NB (by decide +kernel) rfl (by decide))

private theorem nearH230 : Good false 2 658478295625 8566639313151062 133 NB :=
  (chkN_sound [] sk_nil 2 658478295625 8566639313151062 133 NB (by decide +kernel) rfl (by decide))

private theorem nearH231 : Good false 3 38370625 495381906734 75 NB :=
  (good_split (chkN_sound [(2, 391418745625, 5103919785080402, 103), (2, 3952174375, 51519718300336, 105), (2, 439305285625, 5725128696124838, 109), (2, 4642845625, 60436592621548, 123), (2, 4873069375, 63408884061952, 129), (2, 658478295625, 8566639313151062, 133)] (sk_cons nearH225 (sk_cons nearH226 (sk_cons nearH227 (sk_cons nearH228 (sk_cons nearH229 (sk_cons nearH230 sk_nil)))))) 3 38370625 495381906734 75 139 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 38370625 495381906734 139 NB (by decide +kernel) rfl (by decide)))

private theorem nearH232 : Good false 3 3621030625 46679703184543 85 NB :=
  (chkN_sound [] sk_nil 3 3621030625 46679703184543 85 NB (by decide +kernel) rfl (by decide))

private theorem nearH233 : Good false 3 50985625 656046308918 99 NB :=
  (chkN_sound [] sk_nil 3 50985625 656046308918 99 NB (by decide +kernel) rfl (by decide))

private theorem nearH234 : Good false 4 525625 6694350091 31 NB :=
  (good_split (chkN_sound [(3, 19448125, 254385303458, 39), (3, 883575625, 11534365206793, 43), (3, 22601875, 294551404004, 45), (3, 1161105625, 15109148155387, 49), (3, 1476480625, 19165924310533, 55), (3, 1829700625, 23704693672231, 61), (3, 32063125, 415049705642, 63), (3, 38370625, 495381906734, 75), (3, 3621030625, 46679703184543, 85), (3, 50985625, 656046308918, 99)] (sk_cons nearH147 (sk_cons nearH165 (sk_cons nearH186 (sk_cons nearH196 (sk_cons nearH203 (sk_cons nearH213 (sk_cons nearH224 (sk_cons nearH231 (sk_cons nearH232 (sk_cons nearH233 sk_nil)))))))))) 4 525625 6694350091 31 99 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 525625 6694350091 99 NB (by decide +kernel) rfl (by decide)))

private theorem nearH235 : Good false 3 29617391875 382852172078948 69 NB :=
  (chkN_sound [] sk_nil 3 29617391875 382852172078948 69 NB (by decide +kernel) rfl (by decide))

private theorem nearH236 : Good false 3 32269695625 416633246085914 75 NB :=
  (chkN_sound [] sk_nil 3 32269695625 416633246085914 75 NB (by decide +kernel) rfl (by decide))

private theorem nearH237 : Good false 3 53488125625 686881838141642 123 NB :=
  (chkN_sound [] sk_nil 3 53488125625 686881838141642 123 NB (by decide +kernel) rfl (by decide))

private theorem nearH238 : Good false 4 442050625 5630179001161 31 NB :=
  (good_split (chkN_sound [(3, 29617391875, 382852172078948, 69), (3, 32269695625, 416633246085914, 75), (3, 53488125625, 686881838141642, 123)] (sk_cons nearH235 (sk_cons nearH236 (sk_cons nearH237 sk_nil))) 4 442050625 5630179001161 31 127 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 442050625 5630179001161 127 NB (by decide +kernel) rfl (by decide)))

private theorem nearH239 : Good false 2 112549375 1476661417088 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 112549375 1476661417088 159 2159 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 112549375 1476661417088 2159 4159 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 112549375 1476661417088 4159 6159 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 112549375 1476661417088 6159 7631 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 112549375 1476661417088 7631 8755 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 112549375 1476661417088 8755 9855 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 112549375 1476661417088 9855 10943 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 112549375 1476661417088 10943 12039 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 112549375 1476661417088 12039 13127 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 112549375 1476661417088 13127 NB (by decide +kernel) rfl (by decide)))))))))))

private theorem nearH240 : Good false 2 116850625 1532737167104 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 116850625 1532737167104 165 2165 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 116850625 1532737167104 2165 3481 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 116850625 1532737167104 3481 4581 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 116850625 1532737167104 4581 NB (by decide +kernel) rfl (by decide)))))

private theorem nearH241 : Good false 2 19992926875 262219553033152 169 NB :=
  (good_split (chkN_sound [] sk_nil 2 19992926875 262219553033152 169 2121 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 19992926875 262219553033152 2121 NB (by decide +kernel) rfl (by decide)))

private theorem nearH242 : Good false 2 21455351875 281341383788608 175 NB :=
  (good_split (chkN_sound [] sk_nil 2 21455351875 281341383788608 175 1839 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 21455351875 281341383788608 1839 NB (by decide +kernel) rfl (by decide)))

private theorem nearH243 : Good false 2 22969391875 301136123544256 181 NB :=
  (good_split (chkN_sound [] sk_nil 2 22969391875 301136123544256 181 1719 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 22969391875 301136123544256 1719 NB (by decide +kernel) rfl (by decide)))

private theorem nearH244 : Good false 2 129754375 1700964417152 183 NB :=
  (good_split (chkN_sound [] sk_nil 2 129754375 1700964417152 183 1655 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 129754375 1700964417152 1655 NB (by decide +kernel) rfl (by decide)))

private theorem nearH245 : Good false 2 134055625 1757040167168 189 NB :=
  (good_split (chkN_sound [] sk_nil 2 134055625 1757040167168 189 1509 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 134055625 1757040167168 1509 NB (by decide +kernel) rfl (by decide)))

private theorem nearH246 : Good false 2 138356875 1813115917184 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 138356875 1813115917184 195 1391 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 138356875 1813115917184 1391 NB (by decide +kernel) rfl (by decide)))

private theorem nearH247 : Good false 2 27821201875 364557796812352 199 NB :=
  (chkN_sound [] sk_nil 2 27821201875 364557796812352 199 NB (by decide +kernel) rfl (by decide))

private theorem nearH248 : Good false 2 151260625 1981343167232 213 NB :=
  (chkN_sound [] sk_nil 2 151260625 1981343167232 213 NB (by decide +kernel) rfl (by decide))

private theorem nearH249 : Good false 2 159863125 2093494667264 225 NB :=
  (chkN_sound [] sk_nil 2 159863125 2093494667264 225 NB (by decide +kernel) rfl (by decide))

private theorem nearH250 : Good false 2 36939851875 483718765596352 229 NB :=
  (chkN_sound [] sk_nil 2 36939851875 483718765596352 229 NB (by decide +kernel) rfl (by decide))

private theorem nearH251 : Good false 2 38918426875 509569686353728 235 NB :=
  (chkN_sound [] sk_nil 2 38918426875 509569686353728 235 NB (by decide +kernel) rfl (by decide))

private theorem nearH252 : Good false 2 172766875 2261721917312 243 NB :=
  (chkN_sound [] sk_nil 2 172766875 2261721917312 243 NB (by decide +kernel) rfl (by decide))

private theorem nearH253 : Good false 2 181369375 2373873417344 255 NB :=
  (chkN_sound [] sk_nil 2 181369375 2373873417344 255 NB (by decide +kernel) rfl (by decide))

private theorem nearH254 : Good false 2 47348876875 619702459385152 259 NB :=
  (chkN_sound [] sk_nil 2 47348876875 619702459385152 259 NB (by decide +kernel) rfl (by decide))

private theorem nearH255 : Good false 2 49585526875 648917925143488 265 NB :=
  (chkN_sound [] sk_nil 2 49585526875 648917925143488 265 NB (by decide +kernel) rfl (by decide))

private theorem nearH256 : Good false 2 194273125 2542100667392 273 NB :=
  (chkN_sound [] sk_nil 2 194273125 2542100667392 273 NB (by decide +kernel) rfl (by decide))

private theorem nearH257 : Good false 2 198574375 2598176417408 279 NB :=
  (chkN_sound [] sk_nil 2 198574375 2598176417408 279 NB (by decide +kernel) rfl (by decide))

private theorem nearH258 : Good false 2 56605166875 740601776419648 283 NB :=
  (chkN_sound [] sk_nil 2 56605166875 740601776419648 283 NB (by decide +kernel) rfl (by decide))

private theorem nearH259 : Good false 2 202875625 2654252167424 285 NB :=
  (chkN_sound [] sk_nil 2 202875625 2654252167424 285 NB (by decide +kernel) rfl (by decide))

private theorem nearH260 : Good false 2 69336866875 906866375217088 313 NB :=
  (chkN_sound [] sk_nil 2 69336866875 906866375217088 313 NB (by decide +kernel) rfl (by decide))

private theorem nearH261 : Good false 2 224381875 2934630917504 315 NB :=
  (chkN_sound [] sk_nil 2 224381875 2934630917504 315 NB (by decide +kernel) rfl (by decide))

private theorem nearH262 : Good false 2 72038051875 942138021977152 319 NB :=
  (chkN_sound [] sk_nil 2 72038051875 942138021977152 319 NB (by decide +kernel) rfl (by decide))

private theorem nearH263 : Good false 2 237285625 3102858167552 333 NB :=
  (chkN_sound [] sk_nil 2 237285625 3102858167552 333 NB (by decide +kernel) rfl (by decide))

private theorem nearH264 : Good false 2 241586875 3158933917568 339 NB :=
  (chkN_sound [] sk_nil 2 241586875 3158933917568 339 NB (by decide +kernel) rfl (by decide))

private theorem nearH265 : Good false 2 86318201875 1128589890780352 349 NB :=
  (chkN_sound [] sk_nil 2 86318201875 1128589890780352 349 NB (by decide +kernel) rfl (by decide))

private theorem nearH266 : Good false 2 89329076875 1167898991541568 355 NB :=
  (chkN_sound [] sk_nil 2 89329076875 1167898991541568 355 NB (by decide +kernel) rfl (by decide))

private theorem nearH267 : Good false 2 263093125 3439312667648 369 NB :=
  (chkN_sound [] sk_nil 2 263093125 3439312667648 369 NB (by decide +kernel) rfl (by decide))

private theorem nearH268 : Good false 2 267394375 3495388417664 375 NB :=
  (chkN_sound [] sk_nil 2 267394375 3495388417664 375 NB (by decide +kernel) rfl (by decide))

private theorem nearH269 : Good false 3 716875 9345958336 39 NB :=
  (good_split (chkN_sound [(2, 112549375, 1476661417088, 159), (2, 116850625, 1532737167104, 165), (2, 19992926875, 262219553033152, 169), (2, 21455351875, 281341383788608, 175), (2, 22969391875, 301136123544256, 181), (2, 129754375, 1700964417152, 183), (2, 134055625, 1757040167168, 189), (2, 138356875, 1813115917184, 195), (2, 27821201875, 364557796812352, 199), (2, 151260625, 1981343167232, 213)] (sk_cons nearH239 (sk_cons nearH240 (sk_cons nearH241 (sk_cons nearH242 (sk_cons nearH243 (sk_cons nearH244 (sk_cons nearH245 (sk_cons nearH246 (sk_cons nearH247 (sk_cons nearH248 sk_nil)))))))))) 3 716875 9345958336 39 213 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 159863125, 2093494667264, 225), (2, 36939851875, 483718765596352, 229), (2, 38918426875, 509569686353728, 235), (2, 172766875, 2261721917312, 243), (2, 181369375, 2373873417344, 255), (2, 47348876875, 619702459385152, 259), (2, 49585526875, 648917925143488, 265), (2, 194273125, 2542100667392, 273), (2, 198574375, 2598176417408, 279), (2, 56605166875, 740601776419648, 283)] (sk_cons nearH249 (sk_cons nearH250 (sk_cons nearH251 (sk_cons nearH252 (sk_cons nearH253 (sk_cons nearH254 (sk_cons nearH255 (sk_cons nearH256 (sk_cons nearH257 (sk_cons nearH258 sk_nil)))))))))) 3 716875 9345958336 213 283 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 202875625, 2654252167424, 285), (2, 69336866875, 906866375217088, 313), (2, 224381875, 2934630917504, 315), (2, 72038051875, 942138021977152, 319), (2, 237285625, 3102858167552, 333), (2, 241586875, 3158933917568, 339), (2, 86318201875, 1128589890780352, 349), (2, 89329076875, 1167898991541568, 355), (2, 263093125, 3439312667648, 369), (2, 267394375, 3495388417664, 375)] (sk_cons nearH259 (sk_cons nearH260 (sk_cons nearH261 (sk_cons nearH262 (sk_cons nearH263 (sk_cons nearH264 (sk_cons nearH265 (sk_cons nearH266 (sk_cons nearH267 (sk_cons nearH268 sk_nil)))))))))) 3 716875 9345958336 283 375 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 716875 9345958336 375 451 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 716875 9345958336 451 NB (by decide +kernel) rfl (by decide))))))

private theorem nearH270 : Good false 2 3940894375 51699382052032 123 NB :=
  (good_split (chkN_sound [] sk_nil 2 3940894375 51699382052032 123 2123 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3940894375 51699382052032 2123 4059 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3940894375 51699382052032 4059 5183 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3940894375 51699382052032 5183 NB (by decide +kernel) rfl (by decide)))))

private theorem nearH271 : Good false 2 4136310625 54241974611968 129 NB :=
  (good_split (chkN_sound [] sk_nil 2 4136310625 54241974611968 129 1875 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4136310625 54241974611968 1875 2951 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4136310625 54241974611968 2951 NB (by decide +kernel) rfl (by decide))))

private theorem nearH272 : Good false 2 4917975625 64412344851712 153 NB :=
  (chkN_sound [] sk_nil 2 4917975625 64412344851712 153 NB (by decide +kernel) rfl (by decide))

private theorem nearH273 : Good false 2 5113391875 66954937411648 159 NB :=
  (chkN_sound [] sk_nil 2 5113391875 66954937411648 159 NB (by decide +kernel) rfl (by decide))

private theorem nearH274 : Good false 2 5895056875 77125307651392 183 NB :=
  (chkN_sound [] sk_nil 2 5895056875 77125307651392 183 NB (by decide +kernel) rfl (by decide))

private theorem nearH275 : Good false 2 6090473125 79667900211328 189 NB :=
  (chkN_sound [] sk_nil 2 6090473125 79667900211328 189 NB (by decide +kernel) rfl (by decide))

private theorem nearH276 : Good false 2 6285889375 82210492771264 195 NB :=
  (chkN_sound [] sk_nil 2 6285889375 82210492771264 195 NB (by decide +kernel) rfl (by decide))

private theorem nearH277 : Good false 2 1422662869375 18599488341358496 211 NB :=
  (chkN_sound [] sk_nil 2 1422662869375 18599488341358496 211 NB (by decide +kernel) rfl (by decide))

private theorem nearH278 : Good false 2 6872138125 89838270451072 213 NB :=
  (chkN_sound [] sk_nil 2 6872138125 89838270451072 213 NB (by decide +kernel) rfl (by decide))

private theorem nearH279 : Good false 2 7262970625 94923455570944 225 NB :=
  (chkN_sound [] sk_nil 2 7262970625 94923455570944 225 NB (by decide +kernel) rfl (by decide))

private theorem nearH280 : Good false 2 9217133125 120349381170304 285 NB :=
  (chkN_sound [] sk_nil 2 9217133125 120349381170304 285 NB (by decide +kernel) rfl (by decide))

private theorem nearH281 : Good false 2 10194214375 133062343969984 315 NB :=
  (chkN_sound [] sk_nil 2 10194214375 133062343969984 315 NB (by decide +kernel) rfl (by decide))

private theorem nearH282 : Good false 2 10780463125 140690121649792 333 NB :=
  (chkN_sound [] sk_nil 2 10780463125 140690121649792 333 NB (by decide +kernel) rfl (by decide))

private theorem nearH283 : Good false 2 10975879375 143232714209728 339 NB :=
  (chkN_sound [] sk_nil 2 10975879375 143232714209728 339 NB (by decide +kernel) rfl (by decide))

private theorem nearH284 : Good false 3 32569375 423765426656 43 NB :=
  (good_split (chkN_sound [(2, 3940894375, 51699382052032, 123), (2, 4136310625, 54241974611968, 129), (2, 4917975625, 64412344851712, 153), (2, 5113391875, 66954937411648, 159), (2, 5895056875, 77125307651392, 183), (2, 6090473125, 79667900211328, 189), (2, 6285889375, 82210492771264, 195), (2, 1422662869375, 18599488341358496, 211), (2, 6872138125, 89838270451072, 213), (2, 7262970625, 94923455570944, 225)] (sk_cons nearH270 (sk_cons nearH271 (sk_cons nearH272 (sk_cons nearH273 (sk_cons nearH274 (sk_cons nearH275 (sk_cons nearH276 (sk_cons nearH277 (sk_cons nearH278 (sk_cons nearH279 sk_nil)))))))))) 3 32569375 423765426656 43 225 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 9217133125, 120349381170304, 285), (2, 10194214375, 133062343969984, 315), (2, 10780463125, 140690121649792, 333), (2, 10975879375, 143232714209728, 339)] (sk_cons nearH280 (sk_cons nearH281 (sk_cons nearH282 (sk_cons nearH283 sk_nil)))) 3 32569375 423765426656 225 NB (by decide +kernel) rfl (by decide)))

private theorem nearH285 : Good false 2 8498708125 111495315378304 103 NB :=
  (good_split (chkN_sound [] sk_nil 2 8498708125 111495315378304 103 2103 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8498708125 111495315378304 2103 4103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8498708125 111495315378304 4103 NB (by decide +kernel) rfl (by decide))))

private theorem nearH286 : Good false 2 85811875 1125450140672 105 NB :=
  (good_split (chkN_sound [] sk_nil 2 85811875 1125450140672 105 2049 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 85811875 1125450140672 2049 3113 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 85811875 1125450140672 3113 NB (by decide +kernel) rfl (by decide))))

private theorem nearH287 : Good false 2 9538448125 125065646882176 109 NB :=
  (good_split (chkN_sound [] sk_nil 2 9538448125 125065646882176 109 1725 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9538448125 125065646882176 1725 NB (by decide +kernel) rfl (by decide)))

private theorem nearH288 : Good false 2 10638173125 139415136175744 115 NB :=
  (good_split (chkN_sound [] sk_nil 2 10638173125 139415136175744 115 1503 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10638173125 139415136175744 1503 NB (by decide +kernel) rfl (by decide)))

private theorem nearH289 : Good false 2 105806875 1385169403904 129 NB :=
  (chkN_sound [] sk_nil 2 105806875 1385169403904 129 NB (by decide +kernel) rfl (by decide))

private theorem nearH290 : Good false 2 125801875 1644888667136 153 NB :=
  (chkN_sound [] sk_nil 2 125801875 1644888667136 153 NB (by decide +kernel) rfl (by decide))

private theorem nearH291 : Good false 2 2868408551875 37506751388035072 153 NB :=
  (chkN_sound [] sk_nil 2 2868408551875 37506751388035072 153 NB (by decide +kernel) rfl (by decide))

private theorem nearH292 : Good false 2 130800625 1709818482944 159 NB :=
  (chkN_sound [] sk_nil 2 130800625 1709818482944 159 NB (by decide +kernel) rfl (by decide))

private theorem nearH293 : Good false 2 135799375 1774748298752 165 NB :=
  (chkN_sound [] sk_nil 2 135799375 1774748298752 165 NB (by decide +kernel) rfl (by decide))

private theorem nearH294 : Good false 2 23235023125 303622640354176 169 NB :=
  (chkN_sound [] sk_nil 2 23235023125 303622640354176 169 NB (by decide +kernel) rfl (by decide))

private theorem nearH295 : Good false 2 155794375 2034467561984 189 NB :=
  (chkN_sound [] sk_nil 2 155794375 2034467561984 189 NB (by decide +kernel) rfl (by decide))

private theorem nearH296 : Good false 2 160793125 2099397377792 195 NB :=
  (chkN_sound [] sk_nil 2 160793125 2099397377792 195 NB (by decide +kernel) rfl (by decide))

private theorem nearH297 : Good false 2 175789375 2294186825216 213 NB :=
  (chkN_sound [] sk_nil 2 175789375 2294186825216 213 NB (by decide +kernel) rfl (by decide))

private theorem nearH298 : Good false 2 230775625 3008414799104 279 NB :=
  (chkN_sound [] sk_nil 2 230775625 3008414799104 279 NB (by decide +kernel) rfl (by decide))

private theorem nearH299 : Good false 2 65784383125 857538899012224 283 NB :=
  (chkN_sound [] sk_nil 2 65784383125 857538899012224 283 NB (by decide +kernel) rfl (by decide))

private theorem nearH300 : Good false 2 235774375 3073344614912 285 NB :=
  (chkN_sound [] sk_nil 2 235774375 3073344614912 285 NB (by decide +kernel) rfl (by decide))

private theorem nearH301 : Good false 3 833125 10821635968 45 NB :=
  (good_split (chkN_sound [(2, 8498708125, 111495315378304, 103), (2, 85811875, 1125450140672, 105), (2, 9538448125, 125065646882176, 109), (2, 10638173125, 139415136175744, 115), (2, 105806875, 1385169403904, 129), (2, 125801875, 1644888667136, 153), (2, 2868408551875, 37506751388035072, 153), (2, 130800625, 1709818482944, 159), (2, 135799375, 1774748298752, 165), (2, 23235023125, 303622640354176, 169)] (sk_cons nearH285 (sk_cons nearH286 (sk_cons nearH287 (sk_cons nearH288 (sk_cons nearH289 (sk_cons nearH290 (sk_cons nearH291 (sk_cons nearH292 (sk_cons nearH293 (sk_cons nearH294 sk_nil)))))))))) 3 833125 10821635968 45 169 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 155794375, 2034467561984, 189), (2, 160793125, 2099397377792, 195), (2, 175789375, 2294186825216, 213)] (sk_cons nearH295 (sk_cons nearH296 (sk_cons nearH297 sk_nil))) 3 833125 10821635968 169 223 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 230775625, 3008414799104, 279), (2, 65784383125, 857538899012224, 283), (2, 235774375, 3073344614912, 285)] (sk_cons nearH298 (sk_cons nearH299 (sk_cons nearH300 sk_nil))) 3 833125 10821635968 223 NB (by decide +kernel) rfl (by decide))))

private theorem nearH302 : Good false 2 4151539375 54399872118592 99 NB :=
  (chkN_sound [] sk_nil 2 4151539375 54399872118592 99 NB (by decide +kernel) rfl (by decide))

private theorem nearH303 : Good false 2 4408335625 57730476534016 105 NB :=
  (chkN_sound [] sk_nil 2 4408335625 57730476534016 105 NB (by decide +kernel) rfl (by decide))

private theorem nearH304 : Good false 2 546505219375 7151362780651232 115 NB :=
  (chkN_sound [] sk_nil 2 546505219375 7151362780651232 115 NB (by decide +kernel) rfl (by decide))

private theorem nearH305 : Good false 2 5178724375 67722289780288 123 NB :=
  (chkN_sound [] sk_nil 2 5178724375 67722289780288 123 NB (by decide +kernel) rfl (by decide))

private theorem nearH306 : Good false 2 5435520625 71052894195712 129 NB :=
  (chkN_sound [] sk_nil 2 5435520625 71052894195712 129 NB (by decide +kernel) rfl (by decide))

private theorem nearH307 : Good false 2 734480074375 9599357025987872 133 NB :=
  (chkN_sound [] sk_nil 2 734480074375 9599357025987872 133 NB (by decide +kernel) rfl (by decide))

private theorem nearH308 : Good false 2 803301469375 10495289613736928 139 NB :=
  (chkN_sound [] sk_nil 2 803301469375 10495289613736928 139 NB (by decide +kernel) rfl (by decide))

private theorem nearH309 : Good false 2 6462705625 84375311857408 153 NB :=
  (chkN_sound [] sk_nil 2 6462705625 84375311857408 153 NB (by decide +kernel) rfl (by decide))

private theorem nearH310 : Good false 2 6719501875 87705916272832 159 NB :=
  (chkN_sound [] sk_nil 2 6719501875 87705916272832 159 NB (by decide +kernel) rfl (by decide))

private theorem nearH311 : Good false 2 6976298125 91036520688256 165 NB :=
  (chkN_sound [] sk_nil 2 6976298125 91036520688256 165 NB (by decide +kernel) rfl (by decide))

private theorem nearH312 : Good false 2 1869519499375 24363926399562464 211 NB :=
  (chkN_sound [] sk_nil 2 1869519499375 24363926399562464 211 NB (by decide +kernel) rfl (by decide))

private theorem nearH313 : Good false 2 9030668125 117681356011648 213 NB :=
  (chkN_sound [] sk_nil 2 9030668125 117681356011648 213 NB (by decide +kernel) rfl (by decide))

private theorem nearH314 : Good false 2 9544260625 124342564842496 225 NB :=
  (chkN_sound [] sk_nil 2 9544260625 124342564842496 225 NB (by decide +kernel) rfl (by decide))

private theorem nearH315 : Good false 2 2444743099375 31841133312189344 241 NB :=
  (chkN_sound [] sk_nil 2 2444743099375 31841133312189344 241 NB (by decide +kernel) rfl (by decide))

private theorem nearH316 : Good false 2 10314649375 134334378088768 243 NB :=
  (chkN_sound [] sk_nil 2 10314649375 134334378088768 243 NB (by decide +kernel) rfl (by decide))

private theorem nearH317 : Good false 3 42799375 555100735904 49 NB :=
  (good_split (chkN_sound [(2, 4151539375, 54399872118592, 99), (2, 4408335625, 57730476534016, 105), (2, 546505219375, 7151362780651232, 115), (2, 5178724375, 67722289780288, 123), (2, 5435520625, 71052894195712, 129), (2, 734480074375, 9599357025987872, 133), (2, 803301469375, 10495289613736928, 139), (2, 6462705625, 84375311857408, 153), (2, 6719501875, 87705916272832, 159), (2, 6976298125, 91036520688256, 165)] (sk_cons nearH302 (sk_cons nearH303 (sk_cons nearH304 (sk_cons nearH305 (sk_cons nearH306 (sk_cons nearH307 (sk_cons nearH308 (sk_cons nearH309 (sk_cons nearH310 (sk_cons nearH311 sk_nil)))))))))) 3 42799375 555100735904 49 165 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1869519499375, 24363926399562464, 211), (2, 9030668125, 117681356011648, 213), (2, 9544260625, 124342564842496, 225), (2, 2444743099375, 31841133312189344, 241), (2, 10314649375, 134334378088768, 243)] (sk_cons nearH312 (sk_cons nearH313 (sk_cons nearH314 (sk_cons nearH315 (sk_cons nearH316 sk_nil))))) 3 42799375 555100735904 165 247 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 42799375 555100735904 247 NB (by decide +kernel) rfl (by decide))))

private theorem nearH318 : Good false 2 3972979375 52106669078464 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 3972979375 52106669078464 75 2015 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3972979375 52106669078464 2015 3099 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3972979375 52106669078464 3099 NB (by decide +kernel) rfl (by decide))))

private theorem nearH319 : Good false 2 5279164375 69006129320128 99 NB :=
  (chkN_sound [] sk_nil 2 5279164375 69006129320128 99 NB (by decide +kernel) rfl (by decide))

private theorem nearH320 : Good false 2 555183049375 7254797452911008 103 NB :=
  (chkN_sound [] sk_nil 2 555183049375 7254797452911008 103 NB (by decide +kernel) rfl (by decide))

private theorem nearH321 : Good false 2 5605710625 73230994380544 105 NB :=
  (chkN_sound [] sk_nil 2 5605710625 73230994380544 105 NB (by decide +kernel) rfl (by decide))

private theorem nearH322 : Good false 2 694944844375 9071489428889888 115 NB :=
  (chkN_sound [] sk_nil 2 694944844375 9071489428889888 115 NB (by decide +kernel) rfl (by decide))

private theorem nearH323 : Good false 2 6585349375 85905589561792 123 NB :=
  (chkN_sound [] sk_nil 2 6585349375 85905589561792 123 NB (by decide +kernel) rfl (by decide))

private theorem nearH324 : Good false 2 6911895625 90130454622208 129 NB :=
  (chkN_sound [] sk_nil 2 6911895625 90130454622208 129 NB (by decide +kernel) rfl (by decide))

private theorem nearH325 : Good false 2 933976699375 12176765248295648 133 NB :=
  (chkN_sound [] sk_nil 2 933976699375 12176765248295648 133 NB (by decide +kernel) rfl (by decide))

private theorem nearH326 : Good false 2 1021491094375 13313253949547552 139 NB :=
  (chkN_sound [] sk_nil 2 1021491094375 13313253949547552 139 NB (by decide +kernel) rfl (by decide))

private theorem nearH327 : Good false 3 54424375 704144176736 55 NB :=
  (good_split (chkN_sound [(2, 3972979375, 52106669078464, 75), (2, 5279164375, 69006129320128, 99), (2, 555183049375, 7254797452911008, 103), (2, 5605710625, 73230994380544, 105), (2, 694944844375, 9071489428889888, 115), (2, 6585349375, 85905589561792, 123), (2, 6911895625, 90130454622208, 129), (2, 933976699375, 12176765248295648, 133), (2, 1021491094375, 13313253949547552, 139)] (sk_cons nearH318 (sk_cons nearH319 (sk_cons nearH320 (sk_cons nearH321 (sk_cons nearH322 (sk_cons nearH323 (sk_cons nearH324 (sk_cons nearH325 (sk_cons nearH326 sk_nil))))))))) 3 54424375 704144176736 55 141 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 54424375 704144176736 141 NB (by decide +kernel) rfl (by decide)))

private theorem nearH328 : Good false 2 4518773125 59220910942336 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 4518773125 59220910942336 69 1509 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4518773125 59220910942336 1509 NB (by decide +kernel) rfl (by decide)))

private theorem nearH329 : Good false 2 4923439375 64446285437248 75 NB :=
  (chkN_sound [] sk_nil 2 4923439375 64446285437248 75 NB (by decide +kernel) rfl (by decide))

private theorem nearH330 : Good false 2 688000069375 8972838903513056 103 NB :=
  (chkN_sound [] sk_nil 2 688000069375 8972838903513056 103 NB (by decide +kernel) rfl (by decide))

private theorem nearH331 : Good false 2 6946770625 90573157911808 105 NB :=
  (chkN_sound [] sk_nil 2 6946770625 90573157911808 105 NB (by decide +kernel) rfl (by decide))

private theorem nearH332 : Good false 2 772170649375 10064942172949664 109 NB :=
  (chkN_sound [] sk_nil 2 772170649375 10064942172949664 109 NB (by decide +kernel) rfl (by decide))

private theorem nearH333 : Good false 2 861197224375 11219749936325216 115 NB :=
  (chkN_sound [] sk_nil 2 861197224375 11219749936325216 115 NB (by decide +kernel) rfl (by decide))

private theorem nearH334 : Good false 2 8160769375 106249281396544 123 NB :=
  (chkN_sound [] sk_nil 2 8160769375 106249281396544 123 NB (by decide +kernel) rfl (by decide))

private theorem nearH335 : Good false 2 8565435625 111474655891456 129 NB :=
  (chkN_sound [] sk_nil 2 8565435625 111474655891456 129 NB (by decide +kernel) rfl (by decide))

private theorem nearH336 : Good false 2 1265863474375 16466025929216864 139 NB :=
  (chkN_sound [] sk_nil 2 1265863474375 16466025929216864 139 NB (by decide +kernel) rfl (by decide))

private theorem nearH337 : Good false 2 10184100625 132376153871104 153 NB :=
  (chkN_sound [] sk_nil 2 10184100625 132376153871104 153 NB (by decide +kernel) rfl (by decide))

private theorem nearH338 : Good false 3 67444375 870895749152 61 NB :=
  (good_split (chkN_sound [(2, 4518773125, 59220910942336, 69), (2, 4923439375, 64446285437248, 75), (2, 688000069375, 8972838903513056, 103), (2, 6946770625, 90573157911808, 105), (2, 772170649375, 10064942172949664, 109), (2, 861197224375, 11219749936325216, 115), (2, 8160769375, 106249281396544, 123), (2, 8565435625, 111474655891456, 129), (2, 1265863474375, 16466025929216864, 139), (2, 10184100625, 132376153871104, 153)] (sk_cons nearH328 (sk_cons nearH329 (sk_cons nearH330 (sk_cons nearH331 (sk_cons nearH332 (sk_cons nearH333 (sk_cons nearH334 (sk_cons nearH335 (sk_cons nearH336 (sk_cons nearH337 sk_nil)))))))))) 3 67444375 870895749152 61 153 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 67444375 870895749152 153 NB (by decide +kernel) rfl (by decide)))

private theorem nearH339 : Good false 2 125918125 1638985956608 99 NB :=
  (chkN_sound [] sk_nil 2 125918125 1638985956608 99 NB (by decide +kernel) rfl (by decide))

private theorem nearH340 : Good false 2 13242173125 172310941948288 103 NB :=
  (chkN_sound [] sk_nil 2 13242173125 172310941948288 103 NB (by decide +kernel) rfl (by decide))

private theorem nearH341 : Good false 2 133706875 1739332035584 105 NB :=
  (chkN_sound [] sk_nil 2 133706875 1739332035584 105 NB (by decide +kernel) rfl (by decide))

private theorem nearH342 : Good false 2 14862233125 193283272454272 109 NB :=
  (chkN_sound [] sk_nil 2 14862233125 193283272454272 109 NB (by decide +kernel) rfl (by decide))

private theorem nearH343 : Good false 2 16575758125 215459755907968 115 NB :=
  (chkN_sound [] sk_nil 2 16575758125 215459755907968 115 NB (by decide +kernel) rfl (by decide))

private theorem nearH344 : Good false 2 2299707623125 29875101530120704 123 NB :=
  (chkN_sound [] sk_nil 2 2299707623125 29875101530120704 123 NB (by decide +kernel) rfl (by decide))

private theorem nearH345 : Good false 2 164861875 2140716351488 129 NB :=
  (chkN_sound [] sk_nil 2 164861875 2140716351488 129 NB (by decide +kernel) rfl (by decide))

private theorem nearH346 : Good false 2 22277123125 289214123955328 133 NB :=
  (chkN_sound [] sk_nil 2 22277123125 289214123955328 133 NB (by decide +kernel) rfl (by decide))

private theorem nearH347 : Good false 2 24364508125 316207219199872 139 NB :=
  (chkN_sound [] sk_nil 2 24364508125 316207219199872 139 NB (by decide +kernel) rfl (by decide))

private theorem nearH348 : Good false 2 196016875 2542100667392 153 NB :=
  (chkN_sound [] sk_nil 2 196016875 2542100667392 153 NB (by decide +kernel) rfl (by decide))

private theorem nearH349 : Good false 2 4469380766875 57964979417872384 153 NB :=
  (chkN_sound [] sk_nil 2 4469380766875 57964979417872384 153 NB (by decide +kernel) rfl (by decide))

private theorem nearH350 : Good false 3 1298125 16724346496 69 NB :=
  (good_split (chkN_sound [(2, 125918125, 1638985956608, 99), (2, 13242173125, 172310941948288, 103), (2, 133706875, 1739332035584, 105), (2, 14862233125, 193283272454272, 109), (2, 16575758125, 215459755907968, 115), (2, 2299707623125, 29875101530120704, 123), (2, 164861875, 2140716351488, 129), (2, 22277123125, 289214123955328, 133), (2, 24364508125, 316207219199872, 139), (2, 196016875, 2542100667392, 153), (2, 4469380766875, 57964979417872384, 153)] (sk_cons nearH339 (sk_cons nearH340 (sk_cons nearH341 (sk_cons nearH342 (sk_cons nearH343 (sk_cons nearH344 (sk_cons nearH345 (sk_cons nearH346 (sk_cons nearH347 (sk_cons nearH348 (sk_cons nearH349 sk_nil))))))))))) 3 1298125 16724346496 69 153 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1298125 16724346496 153 NB (by decide +kernel) rfl (by decide)))

private theorem nearH351 : Good false 2 18060154375 234470910841024 115 NB :=
  (chkN_sound [] sk_nil 2 18060154375 234470910841024 115 NB (by decide +kernel) rfl (by decide))

private theorem nearH352 : Good false 2 171139375 2220402943616 123 NB :=
  (chkN_sound [] sk_nil 2 171139375 2220402943616 123 NB (by decide +kernel) rfl (by decide))

private theorem nearH353 : Good false 2 2505651589375 32511139900425472 123 NB :=
  (chkN_sound [] sk_nil 2 2505651589375 32511139900425472 123 NB (by decide +kernel) rfl (by decide))

private theorem nearH354 : Good false 2 179625625 2329603088384 129 NB :=
  (chkN_sound [] sk_nil 2 179625625 2329603088384 129 NB (by decide +kernel) rfl (by decide))

private theorem nearH355 : Good false 2 24272089375 314733017245504 133 NB :=
  (chkN_sound [] sk_nil 2 24272089375 314733017245504 133 NB (by decide +kernel) rfl (by decide))

private theorem nearH356 : Good false 3 1414375 18200024128 75 NB :=
  (chkN_sound [(2, 18060154375, 234470910841024, 115), (2, 171139375, 2220402943616, 123), (2, 2505651589375, 32511139900425472, 123), (2, 179625625, 2329603088384, 129), (2, 24272089375, 314733017245504, 133)] (sk_cons nearH351 (sk_cons nearH352 (sk_cons nearH353 (sk_cons nearH354 (sk_cons nearH355 sk_nil))))) 3 1414375 18200024128 75 NB (by decide +kernel) rfl (by decide))

private theorem nearH357 : Good false 3 133474375 1714983354656 85 NB :=
  (chkN_sound [] sk_nil 3 133474375 1714983354656 85 NB (by decide +kernel) rfl (by decide))

private theorem nearH358 : Good false 3 197644375 2533984440416 103 NB :=
  (chkN_sound [] sk_nil 3 197644375 2533984440416 103 NB (by decide +kernel) rfl (by decide))

private theorem nearH359 : Good false 4 19375 245946272 33 NB :=
  (good_split (chkN_sound [(3, 716875, 9345958336, 39), (3, 32569375, 423765426656, 43), (3, 833125, 10821635968, 45), (3, 42799375, 555100735904, 49), (3, 54424375, 704144176736, 55), (3, 67444375, 870895749152, 61), (3, 1298125, 16724346496, 69), (3, 1414375, 18200024128, 75), (3, 133474375, 1714983354656, 85), (3, 197644375, 2533984440416, 103)] (sk_cons nearH269 (sk_cons nearH284 (sk_cons nearH301 (sk_cons nearH317 (sk_cons nearH327 (sk_cons nearH338 (sk_cons nearH350 (sk_cons nearH356 (sk_cons nearH357 (sk_cons nearH358 sk_nil)))))))))) 4 19375 245946272 33 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 19375 245946272 103 NB (by decide +kernel) rfl (by decide)))

private theorem nearH360 : Good false 2 101680406875 1332532966555648 129 NB :=
  (chkN_sound [] sk_nil 2 101680406875 1332532966555648 129 NB (by decide +kernel) rfl (by decide))

private theorem nearH361 : Good false 2 130503199375 1707307863399424 165 NB :=
  (chkN_sound [] sk_nil 2 130503199375 1707307863399424 165 NB (by decide +kernel) rfl (by decide))

private theorem nearH362 : Good false 2 144914595625 1894695311821312 183 NB :=
  (chkN_sound [] sk_nil 2 144914595625 1894695311821312 183 NB (by decide +kernel) rfl (by decide))

private theorem nearH363 : Good false 2 149718394375 1957157794628608 189 NB :=
  (chkN_sound [] sk_nil 2 149718394375 1957157794628608 189 NB (by decide +kernel) rfl (by decide))

private theorem nearH364 : Good false 2 216971576875 2831632553930752 273 NB :=
  (chkN_sound [] sk_nil 2 216971576875 2831632553930752 273 NB (by decide +kernel) rfl (by decide))

private theorem nearH365 : Good false 2 221775375625 2894095036738048 279 NB :=
  (chkN_sound [] sk_nil 2 221775375625 2894095036738048 279 NB (by decide +kernel) rfl (by decide))

private theorem nearH366 : Good false 2 226579174375 2956557519545344 285 NB :=
  (chkN_sound [] sk_nil 2 226579174375 2956557519545344 285 NB (by decide +kernel) rfl (by decide))

private theorem nearH367 : Good false 3 800633125 10410413801216 45 NB :=
  (good_split (chkN_sound [(2, 101680406875, 1332532966555648, 129), (2, 130503199375, 1707307863399424, 165), (2, 144914595625, 1894695311821312, 183), (2, 149718394375, 1957157794628608, 189)] (sk_cons nearH360 (sk_cons nearH361 (sk_cons nearH362 (sk_cons nearH363 sk_nil)))) 3 800633125 10410413801216 45 189 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 216971576875, 2831632553930752, 273), (2, 221775375625, 2894095036738048, 279), (2, 226579174375, 2956557519545344, 285)] (sk_cons nearH364 (sk_cons nearH365 (sk_cons nearH366 sk_nil))) 3 800633125 10410413801216 189 285 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 800633125 10410413801216 285 NB (by decide +kernel) rfl (by decide))))

private theorem nearH368 : Good false 3 1247498125 16088821329152 69 NB :=
  (chkN_sound [] sk_nil 3 1247498125 16088821329152 69 NB (by decide +kernel) rfl (by decide))

private theorem nearH369 : Good false 3 1359214375 17508423211136 75 NB :=
  (chkN_sound [] sk_nil 3 1359214375 17508423211136 75 NB (by decide +kernel) rfl (by decide))

private theorem nearH370 : Good false 4 18619375 236600313664 33 NB :=
  (chkN_sound [(3, 800633125, 10410413801216, 45), (3, 1247498125, 16088821329152, 69), (3, 1359214375, 17508423211136, 75)] (sk_cons nearH367 (sk_cons nearH368 (sk_cons nearH369 sk_nil))) 4 18619375 236600313664 33 NB (by decide +kernel) rfl (by decide))

private theorem nearHLo4 : Good false 5 625 7685821 25 33 :=
  chkN_sound [(4, 525625, 6694350091, 31), (4, 442050625, 5630179001161, 31), (4, 19375, 245946272, 33), (4, 18619375, 236600313664, 33)] (sk_cons nearH234 (sk_cons nearH238 (sk_cons nearH359 (sk_cons nearH370 sk_nil))))
    5 625 7685821 25 33 (by decide +kernel) rfl (by decide)

private theorem nearH372 : Good false 2 193022640625 2531911582601284 399 NB :=
  (chkN_sound [] sk_nil 2 193022640625 2531911582601284 399 NB (by decide +kernel) rfl (by decide))

private theorem nearH373 : Good false 2 204691515625 2684589667984276 423 NB :=
  (chkN_sound [] sk_nil 2 204691515625 2684589667984276 423 NB (by decide +kernel) rfl (by decide))

private theorem nearH374 : Good false 2 210525953125 2760928710675772 435 NB :=
  (chkN_sound [] sk_nil 2 210525953125 2760928710675772 435 NB (by decide +kernel) rfl (by decide))

private theorem nearH375 : Good false 2 265953109375 3486149616244984 549 NB :=
  (chkN_sound [] sk_nil 2 265953109375 3486149616244984 549 NB (by decide +kernel) rfl (by decide))

private theorem nearH376 : Good false 2 277621984375 3638827701627976 573 NB :=
  (chkN_sound [] sk_nil 2 277621984375 3638827701627976 573 NB (by decide +kernel) rfl (by decide))

private theorem nearH377 : Good false 2 280539203125 3676997222973724 579 NB :=
  (chkN_sound [] sk_nil 2 280539203125 3676997222973724 579 NB (by decide +kernel) rfl (by decide))

private theorem nearH378 : Good false 2 283456421875 3715166744319472 585 NB :=
  (chkN_sound [] sk_nil 2 283456421875 3715166744319472 585 NB (by decide +kernel) rfl (by decide))

private theorem nearH379 : Good false 3 486203125 6361586890958 39 NB :=
  (good_split (chkN_sound [(2, 193022640625, 2531911582601284, 399), (2, 204691515625, 2684589667984276, 423), (2, 210525953125, 2760928710675772, 435)] (sk_cons nearH372 (sk_cons nearH373 (sk_cons nearH374 sk_nil))) 3 486203125 6361586890958 39 437 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 265953109375, 3486149616244984, 549), (2, 277621984375, 3638827701627976, 573), (2, 280539203125, 3676997222973724, 579), (2, 283456421875, 3715166744319472, 585)] (sk_cons nearH375 (sk_cons nearH376 (sk_cons nearH377 (sk_cons nearH378 sk_nil)))) 3 486203125 6361586890958 437 597 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 486203125 6361586890958 597 NB (by decide +kernel) rfl (by decide))))

private theorem nearH380 : Good false 2 88712359375 1163835580682632 159 NB :=
  (chkN_sound [] sk_nil 2 88712359375 1163835580682632 159 NB (by decide +kernel) rfl (by decide))

private theorem nearH381 : Good false 2 92102640625 1208031868556656 165 NB :=
  (chkN_sound [] sk_nil 2 92102640625 1208031868556656 165 NB (by decide +kernel) rfl (by decide))

private theorem nearH382 : Good false 2 102273484375 1340620732178728 183 NB :=
  (chkN_sound [] sk_nil 2 102273484375 1340620732178728 183 NB (by decide +kernel) rfl (by decide))

private theorem nearH383 : Good false 2 105663765625 1384817020052752 189 NB :=
  (chkN_sound [] sk_nil 2 105663765625 1384817020052752 189 NB (by decide +kernel) rfl (by decide))

private theorem nearH384 : Good false 2 109054046875 1429013307926776 195 NB :=
  (chkN_sound [] sk_nil 2 109054046875 1429013307926776 195 NB (by decide +kernel) rfl (by decide))

private theorem nearH385 : Good false 2 119224890625 1561602171548848 213 NB :=
  (chkN_sound [] sk_nil 2 119224890625 1561602171548848 213 NB (by decide +kernel) rfl (by decide))

private theorem nearH386 : Good false 2 126005453125 1649994747296896 225 NB :=
  (chkN_sound [] sk_nil 2 126005453125 1649994747296896 225 NB (by decide +kernel) rfl (by decide))

private theorem nearH387 : Good false 2 159908265625 2091957626037136 285 NB :=
  (chkN_sound [] sk_nil 2 159908265625 2091957626037136 285 NB (by decide +kernel) rfl (by decide))

private theorem nearH388 : Good false 2 176859671875 2312939065407256 315 NB :=
  (chkN_sound [] sk_nil 2 176859671875 2312939065407256 315 NB (by decide +kernel) rfl (by decide))

private theorem nearH389 : Good false 2 224323609375 2931687095643592 399 NB :=
  (chkN_sound [] sk_nil 2 224323609375 2931687095643592 399 NB (by decide +kernel) rfl (by decide))

private theorem nearH390 : Good false 2 244665296875 3196864822887736 435 NB :=
  (chkN_sound [] sk_nil 2 244665296875 3196864822887736 435 NB (by decide +kernel) rfl (by decide))

private theorem nearH391 : Good false 3 565046875 7366047979004 45 NB :=
  (good_split (chkN_sound [(2, 88712359375, 1163835580682632, 159), (2, 92102640625, 1208031868556656, 165), (2, 102273484375, 1340620732178728, 183), (2, 105663765625, 1384817020052752, 189), (2, 109054046875, 1429013307926776, 195), (2, 119224890625, 1561602171548848, 213), (2, 126005453125, 1649994747296896, 225)] (sk_cons nearH380 (sk_cons nearH381 (sk_cons nearH382 (sk_cons nearH383 (sk_cons nearH384 (sk_cons nearH385 (sk_cons nearH386 sk_nil))))))) 3 565046875 7366047979004 45 267 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 159908265625, 2091957626037136, 285), (2, 176859671875, 2312939065407256, 315)] (sk_cons nearH387 (sk_cons nearH388 sk_nil)) 3 565046875 7366047979004 267 321 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 224323609375, 2931687095643592, 399), (2, 244665296875, 3196864822887736, 435)] (sk_cons nearH389 (sk_cons nearH390 sk_nil)) 3 565046875 7366047979004 321 441 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 565046875 7366047979004 441 NB (by decide +kernel) rfl (by decide)))))

private theorem nearH392 : Good false 2 101800421875 1328567199122176 129 NB :=
  (chkN_sound [] sk_nil 2 101800421875 1328567199122176 129 NB (by decide +kernel) rfl (by decide))

private theorem nearH393 : Good false 2 121038296875 1577673548957584 153 NB :=
  (chkN_sound [] sk_nil 2 121038296875 1577673548957584 153 NB (by decide +kernel) rfl (by decide))

private theorem nearH394 : Good false 2 125847765625 1639950136416436 159 NB :=
  (chkN_sound [] sk_nil 2 125847765625 1639950136416436 159 NB (by decide +kernel) rfl (by decide))

private theorem nearH395 : Good false 2 130657234375 1702226723875288 165 NB :=
  (chkN_sound [] sk_nil 2 130657234375 1702226723875288 165 NB (by decide +kernel) rfl (by decide))

private theorem nearH396 : Good false 2 145085640625 1889056486251844 183 NB :=
  (chkN_sound [] sk_nil 2 145085640625 1889056486251844 183 NB (by decide +kernel) rfl (by decide))

private theorem nearH397 : Good false 2 154704578125 2013609661169548 195 NB :=
  (chkN_sound [] sk_nil 2 154704578125 2013609661169548 195 NB (by decide +kernel) rfl (by decide))

private theorem nearH398 : Good false 3 801578125 10379431243142 63 NB :=
  (good_split (chkN_sound [(2, 101800421875, 1328567199122176, 129), (2, 121038296875, 1577673548957584, 153), (2, 125847765625, 1639950136416436, 159), (2, 130657234375, 1702226723875288, 165), (2, 145085640625, 1889056486251844, 183), (2, 154704578125, 2013609661169548, 195)] (sk_cons nearH392 (sk_cons nearH393 (sk_cons nearH394 (sk_cons nearH395 (sk_cons nearH396 (sk_cons nearH397 sk_nil)))))) 3 801578125 10379431243142 63 205 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 801578125 10379431243142 205 NB (by decide +kernel) rfl (by decide)))

private theorem nearH399 : Good false 3 959265625 12388353419234 75 NB :=
  (chkN_sound [] sk_nil 3 959265625 12388353419234 75 NB (by decide +kernel) rfl (by decide))

private theorem nearH400 : Good false 3 1274640625 16406197771418 99 NB :=
  (chkN_sound [] sk_nil 3 1274640625 16406197771418 99 NB (by decide +kernel) rfl (by decide))

private theorem nearH401 : Good false 4 13140625 167410181341 31 NB :=
  (good_split (chkN_sound [(3, 486203125, 6361586890958, 39), (3, 565046875, 7366047979004, 45), (3, 801578125, 10379431243142, 63), (3, 959265625, 12388353419234, 75), (3, 1274640625, 16406197771418, 99)] (sk_cons nearH379 (sk_cons nearH391 (sk_cons nearH398 (sk_cons nearH399 (sk_cons nearH400 sk_nil))))) 4 13140625 167410181341 31 125 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 13140625 167410181341 125 NB (by decide +kernel) rfl (by decide)))

private theorem nearH402 : Good false 2 2921265625 38330204367104 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 2921265625 38330204367104 165 2165 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2921265625 38330204367104 2165 4165 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2921265625 38330204367104 4165 6165 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2921265625 38330204367104 6165 NB (by decide +kernel) rfl (by decide)))))

private theorem nearH403 : Good false 2 3243859375 42537178017152 183 NB :=
  (good_split (chkN_sound [] sk_nil 2 3243859375 42537178017152 183 1863 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3243859375 42537178017152 1863 2939 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3243859375 42537178017152 2939 NB (by decide +kernel) rfl (by decide))))

private theorem nearH404 : Good false 2 3351390625 43939502567168 189 NB :=
  (good_split (chkN_sound [] sk_nil 2 3351390625 43939502567168 189 1745 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3351390625 43939502567168 1745 NB (by decide +kernel) rfl (by decide)))

private theorem nearH405 : Good false 2 3458921875 45341827117184 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 3458921875 45341827117184 195 1655 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3458921875 45341827117184 1655 NB (by decide +kernel) rfl (by decide)))

private theorem nearH406 : Good false 2 3781515625 49548800767232 213 NB :=
  (chkN_sound [] sk_nil 2 3781515625 49548800767232 213 NB (by decide +kernel) rfl (by decide))

private theorem nearH407 : Good false 2 3996578125 52353449867264 225 NB :=
  (chkN_sound [] sk_nil 2 3996578125 52353449867264 225 NB (by decide +kernel) rfl (by decide))

private theorem nearH408 : Good false 2 1023715421875 13406456418911296 241 NB :=
  (chkN_sound [] sk_nil 2 1023715421875 13406456418911296 241 NB (by decide +kernel) rfl (by decide))

private theorem nearH409 : Good false 2 4319171875 56560423517312 243 NB :=
  (chkN_sound [] sk_nil 2 4319171875 56560423517312 243 NB (by decide +kernel) rfl (by decide))

private theorem nearH410 : Good false 2 1129096046875 14783539127027008 253 NB :=
  (chkN_sound [] sk_nil 2 1129096046875 14783539127027008 253 NB (by decide +kernel) rfl (by decide))

private theorem nearH411 : Good false 2 4534234375 59365072617344 255 NB :=
  (chkN_sound [] sk_nil 2 4534234375 59365072617344 255 NB (by decide +kernel) rfl (by decide))

private theorem nearH412 : Good false 2 5071890625 66376695367424 285 NB :=
  (chkN_sound [] sk_nil 2 5071890625 66376695367424 285 NB (by decide +kernel) rfl (by decide))

private theorem nearH413 : Good false 2 5502015625 71985993567488 309 NB :=
  (chkN_sound [] sk_nil 2 5502015625 71985993567488 309 NB (by decide +kernel) rfl (by decide))

private theorem nearH414 : Good false 2 5609546875 73388318117504 315 NB :=
  (chkN_sound [] sk_nil 2 5609546875 73388318117504 315 NB (by decide +kernel) rfl (by decide))

private theorem nearH415 : Good false 2 5932140625 77595291767552 333 NB :=
  (chkN_sound [] sk_nil 2 5932140625 77595291767552 333 NB (by decide +kernel) rfl (by decide))

private theorem nearH416 : Good false 2 6039671875 78997616317568 339 NB :=
  (chkN_sound [] sk_nil 2 6039671875 78997616317568 339 NB (by decide +kernel) rfl (by decide))

private theorem nearH417 : Good false 3 17921875 233720758336 39 NB :=
  (good_split (chkN_sound [(2, 2921265625, 38330204367104, 165), (2, 3243859375, 42537178017152, 183), (2, 3351390625, 43939502567168, 189), (2, 3458921875, 45341827117184, 195), (2, 3781515625, 49548800767232, 213), (2, 3996578125, 52353449867264, 225), (2, 1023715421875, 13406456418911296, 241), (2, 4319171875, 56560423517312, 243), (2, 1129096046875, 14783539127027008, 253), (2, 4534234375, 59365072617344, 255)] (sk_cons nearH402 (sk_cons nearH403 (sk_cons nearH404 (sk_cons nearH405 (sk_cons nearH406 (sk_cons nearH407 (sk_cons nearH408 (sk_cons nearH409 (sk_cons nearH410 (sk_cons nearH411 sk_nil)))))))))) 3 17921875 233720758336 39 255 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 5071890625, 66376695367424, 285), (2, 5502015625, 71985993567488, 309), (2, 5609546875, 73388318117504, 315), (2, 5932140625, 77595291767552, 333), (2, 6039671875, 78997616317568, 339)] (sk_cons nearH412 (sk_cons nearH413 (sk_cons nearH414 (sk_cons nearH415 (sk_cons nearH416 sk_nil))))) 3 17921875 233720758336 255 365 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 17921875 233720758336 365 NB (by decide +kernel) rfl (by decide))))

private theorem nearH418 : Good false 2 103407765625 1356466077011968 129 NB :=
  (chkN_sound [] sk_nil 2 103407765625 1356466077011968 129 NB (by decide +kernel) rfl (by decide))

private theorem nearH419 : Good false 2 122949390625 1610803466451712 153 NB :=
  (chkN_sound [] sk_nil 2 122949390625 1610803466451712 153 NB (by decide +kernel) rfl (by decide))

private theorem nearH420 : Good false 2 127834796875 1674387813811648 159 NB :=
  (chkN_sound [] sk_nil 2 127834796875 1674387813811648 159 NB (by decide +kernel) rfl (by decide))

private theorem nearH421 : Good false 2 157147234375 2055893897971264 195 NB :=
  (chkN_sound [] sk_nil 2 157147234375 2055893897971264 195 NB (by decide +kernel) rfl (by decide))

private theorem nearH422 : Good false 2 171803453125 2246646940051072 213 NB :=
  (chkN_sound [] sk_nil 2 171803453125 2246646940051072 213 NB (by decide +kernel) rfl (by decide))

private theorem nearH423 : Good false 2 181574265625 2373815634770944 225 NB :=
  (chkN_sound [] sk_nil 2 181574265625 2373815634770944 225 NB (by decide +kernel) rfl (by decide))

private theorem nearH424 : Good false 2 196230484375 2564568676850752 243 NB :=
  (chkN_sound [] sk_nil 2 196230484375 2564568676850752 243 NB (by decide +kernel) rfl (by decide))

private theorem nearH425 : Good false 2 206001296875 2691737371570624 255 NB :=
  (chkN_sound [] sk_nil 2 206001296875 2691737371570624 255 NB (by decide +kernel) rfl (by decide))

private theorem nearH426 : Good false 2 220657515625 2882490413650432 273 NB :=
  (chkN_sound [] sk_nil 2 220657515625 2882490413650432 273 NB (by decide +kernel) rfl (by decide))

private theorem nearH427 : Good false 2 225542921875 2946074761010368 279 NB :=
  (chkN_sound [] sk_nil 2 225542921875 2946074761010368 279 NB (by decide +kernel) rfl (by decide))

private theorem nearH428 : Good false 3 814234375 10597391226656 43 NB :=
  (good_split (chkN_sound [(2, 103407765625, 1356466077011968, 129), (2, 122949390625, 1610803466451712, 153), (2, 127834796875, 1674387813811648, 159), (2, 157147234375, 2055893897971264, 195), (2, 171803453125, 2246646940051072, 213), (2, 181574265625, 2373815634770944, 225), (2, 196230484375, 2564568676850752, 243), (2, 206001296875, 2691737371570624, 255), (2, 220657515625, 2882490413650432, 273), (2, 225542921875, 2946074761010368, 279)] (sk_cons nearH418 (sk_cons nearH419 (sk_cons nearH420 (sk_cons nearH421 (sk_cons nearH422 (sk_cons nearH423 (sk_cons nearH424 (sk_cons nearH425 (sk_cons nearH426 (sk_cons nearH427 sk_nil)))))))))) 3 814234375 10597391226656 43 279 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 814234375 10597391226656 279 NB (by decide +kernel) rfl (by decide)))

private theorem nearH429 : Good false 2 2145296875 28144899740672 105 NB :=
  (good_split (chkN_sound [] sk_nil 2 2145296875 28144899740672 105 2105 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2145296875 28144899740672 2105 4105 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2145296875 28144899740672 4105 5553 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2145296875 28144899740672 5553 6605 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2145296875 28144899740672 6605 7669 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2145296875 28144899740672 7669 NB (by decide +kernel) rfl (by decide)))))))

private theorem nearH430 : Good false 2 2520203125 33016132388096 123 NB :=
  (chkN_sound [] sk_nil 2 2520203125 33016132388096 123 NB (by decide +kernel) rfl (by decide))

private theorem nearH431 : Good false 2 2645171875 34639876603904 129 NB :=
  (chkN_sound [] sk_nil 2 2645171875 34639876603904 129 NB (by decide +kernel) rfl (by decide))

private theorem nearH432 : Good false 2 357431453125 4679901453994624 133 NB :=
  (chkN_sound [] sk_nil 2 357431453125 4679901453994624 133 NB (by decide +kernel) rfl (by decide))

private theorem nearH433 : Good false 2 390923078125 5116688648046976 139 NB :=
  (chkN_sound [] sk_nil 2 390923078125 5116688648046976 139 NB (by decide +kernel) rfl (by decide))

private theorem nearH434 : Good false 2 3145046875 41134853467136 153 NB :=
  (chkN_sound [] sk_nil 2 3145046875 41134853467136 153 NB (by decide +kernel) rfl (by decide))

private theorem nearH435 : Good false 2 3270015625 42758597682944 159 NB :=
  (chkN_sound [] sk_nil 2 3270015625 42758597682944 159 NB (by decide +kernel) rfl (by decide))

private theorem nearH436 : Good false 2 3394984375 44382341898752 165 NB :=
  (chkN_sound [] sk_nil 2 3394984375 44382341898752 165 NB (by decide +kernel) rfl (by decide))

private theorem nearH437 : Good false 2 580875578125 7592898577154176 169 NB :=
  (chkN_sound [] sk_nil 2 580875578125 7592898577154176 169 NB (by decide +kernel) rfl (by decide))

private theorem nearH438 : Good false 2 4019828125 52501062977792 195 NB :=
  (chkN_sound [] sk_nil 2 4019828125 52501062977792 195 NB (by decide +kernel) rfl (by decide))

private theorem nearH439 : Good false 2 808318703125 10556231771003776 199 NB :=
  (chkN_sound [] sk_nil 2 808318703125 10556231771003776 199 NB (by decide +kernel) rfl (by decide))

private theorem nearH440 : Good false 2 909793328125 11877959562671488 211 NB :=
  (chkN_sound [] sk_nil 2 909793328125 11877959562671488 211 NB (by decide +kernel) rfl (by decide))

private theorem nearH441 : Good false 2 4394734375 57372295625216 213 NB :=
  (chkN_sound [] sk_nil 2 4394734375 57372295625216 213 NB (by decide +kernel) rfl (by decide))

private theorem nearH442 : Good false 2 4644671875 60619784056832 225 NB :=
  (chkN_sound [] sk_nil 2 4644671875 60619784056832 225 NB (by decide +kernel) rfl (by decide))

private theorem nearH443 : Good false 2 1130738078125 14755234313083264 235 NB :=
  (chkN_sound [] sk_nil 2 1130738078125 14755234313083264 235 NB (by decide +kernel) rfl (by decide))

private theorem nearH444 : Good false 2 1189723328125 15523265327160448 241 NB :=
  (chkN_sound [] sk_nil 2 1189723328125 15523265327160448 241 NB (by decide +kernel) rfl (by decide))

private theorem nearH445 : Good false 3 20828125 270624035968 45 NB :=
  (good_split (chkN_sound [(2, 2145296875, 28144899740672, 105), (2, 2520203125, 33016132388096, 123), (2, 2645171875, 34639876603904, 129), (2, 357431453125, 4679901453994624, 133), (2, 390923078125, 5116688648046976, 139), (2, 3145046875, 41134853467136, 153), (2, 3270015625, 42758597682944, 159), (2, 3394984375, 44382341898752, 165), (2, 580875578125, 7592898577154176, 169)] (sk_cons nearH429 (sk_cons nearH430 (sk_cons nearH431 (sk_cons nearH432 (sk_cons nearH433 (sk_cons nearH434 (sk_cons nearH435 (sk_cons nearH436 (sk_cons nearH437 sk_nil))))))))) 3 20828125 270624035968 45 175 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 4019828125, 52501062977792, 195), (2, 808318703125, 10556231771003776, 199), (2, 909793328125, 11877959562671488, 211), (2, 4394734375, 57372295625216, 213), (2, 4644671875, 60619784056832, 225), (2, 1130738078125, 14755234313083264, 235), (2, 1189723328125, 15523265327160448, 241)] (sk_cons nearH438 (sk_cons nearH439 (sk_cons nearH440 (sk_cons nearH441 (sk_cons nearH442 (sk_cons nearH443 (sk_cons nearH444 sk_nil))))))) 3 20828125 270624035968 175 241 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 20828125 270624035968 241 NB (by decide +kernel) rfl (by decide))))

private theorem nearH446 : Good false 2 103788484375 1360414727718592 99 NB :=
  (chkN_sound [] sk_nil 2 103788484375 1360414727718592 99 NB (by decide +kernel) rfl (by decide))

private theorem nearH447 : Good false 2 110208390625 1443705425334016 105 NB :=
  (chkN_sound [] sk_nil 2 110208390625 1443705425334016 105 NB (by decide +kernel) rfl (by decide))

private theorem nearH448 : Good false 2 161567640625 2110031006257408 153 NB :=
  (chkN_sound [] sk_nil 2 161567640625 2110031006257408 153 NB (by decide +kernel) rfl (by decide))

private theorem nearH449 : Good false 2 167987546875 2193321703872832 159 NB :=
  (chkN_sound [] sk_nil 2 167987546875 2193321703872832 159 NB (by decide +kernel) rfl (by decide))

private theorem nearH450 : Good false 2 174407453125 2276612401488256 165 NB :=
  (chkN_sound [] sk_nil 2 174407453125 2276612401488256 165 NB (by decide +kernel) rfl (by decide))

private theorem nearH451 : Good false 2 206506984375 2693065889565376 195 NB :=
  (chkN_sound [] sk_nil 2 206506984375 2693065889565376 195 NB (by decide +kernel) rfl (by decide))

private theorem nearH452 : Good false 3 1069984375 13881782935904 49 NB :=
  (good_split (chkN_sound [(2, 103788484375, 1360414727718592, 99), (2, 110208390625, 1443705425334016, 105), (2, 161567640625, 2110031006257408, 153), (2, 167987546875, 2193321703872832, 159), (2, 174407453125, 2276612401488256, 165), (2, 206506984375, 2693065889565376, 195)] (sk_cons nearH446 (sk_cons nearH447 (sk_cons nearH448 (sk_cons nearH449 (sk_cons nearH450 (sk_cons nearH451 sk_nil)))))) 3 1069984375 13881782935904 49 205 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1069984375 13881782935904 205 NB (by decide +kernel) rfl (by decide)))

private theorem nearH453 : Good false 2 99324484375 1303067034278464 75 NB :=
  (chkN_sound [] sk_nil 2 99324484375 1303067034278464 75 NB (by decide +kernel) rfl (by decide))

private theorem nearH454 : Good false 2 172797390625 2253953789022208 129 NB :=
  (chkN_sound [] sk_nil 2 172797390625 2253953789022208 129 NB (by decide +kernel) rfl (by decide))

private theorem nearH455 : Good false 2 205452015625 2676570124463872 153 NB :=
  (chkN_sound [] sk_nil 2 205452015625 2676570124463872 153 NB (by decide +kernel) rfl (by decide))

private theorem nearH456 : Good false 2 213615671875 2782224208324288 159 NB :=
  (chkN_sound [] sk_nil 2 213615671875 2782224208324288 159 NB (by decide +kernel) rfl (by decide))

private theorem nearH457 : Good false 2 221779328125 2887878292184704 165 NB :=
  (chkN_sound [] sk_nil 2 221779328125 2887878292184704 165 NB (by decide +kernel) rfl (by decide))

private theorem nearH458 : Good false 2 254433953125 3310494627626368 189 NB :=
  (chkN_sound [] sk_nil 2 254433953125 3310494627626368 189 NB (by decide +kernel) rfl (by decide))

private theorem nearH459 : Good false 3 1360609375 17609013976736 55 NB :=
  (good_split (chkN_sound [(2, 99324484375, 1303067034278464, 75), (2, 172797390625, 2253953789022208, 129), (2, 205452015625, 2676570124463872, 153), (2, 213615671875, 2782224208324288, 159), (2, 221779328125, 2887878292184704, 165), (2, 254433953125, 3310494627626368, 189)] (sk_cons nearH453 (sk_cons nearH454 (sk_cons nearH455 (sk_cons nearH456 (sk_cons nearH457 (sk_cons nearH458 sk_nil)))))) 3 1360609375 17609013976736 55 193 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1360609375 17609013976736 193 NB (by decide +kernel) rfl (by decide)))

private theorem nearH460 : Good false 2 112969328125 1480977735742336 69 NB :=
  (chkN_sound [] sk_nil 2 112969328125 1480977735742336 69 NB (by decide +kernel) rfl (by decide))

private theorem nearH461 : Good false 2 123085984375 1611652241837248 75 NB :=
  (chkN_sound [] sk_nil 2 123085984375 1611652241837248 75 NB (by decide +kernel) rfl (by decide))

private theorem nearH462 : Good false 3 1686109375 21779084349152 61 NB :=
  (chkN_sound [(2, 112969328125, 1480977735742336, 69), (2, 123085984375, 1611652241837248, 75)] (sk_cons nearH460 (sk_cons nearH461 sk_nil)) 3 1686109375 21779084349152 61 NB (by decide +kernel) rfl (by decide))

private theorem nearH463 : Good false 2 257061203125 3350497780579456 91 NB :=
  (chkN_sound [] sk_nil 2 257061203125 3350497780579456 91 NB (by decide +kernel) rfl (by decide))

private theorem nearH464 : Good false 2 3147953125 40987240356608 99 NB :=
  (chkN_sound [] sk_nil 2 3147953125 40987240356608 99 NB (by decide +kernel) rfl (by decide))

private theorem nearH465 : Good false 2 331054328125 4309097320348288 103 NB :=
  (chkN_sound [] sk_nil 2 331054328125 4309097320348288 103 NB (by decide +kernel) rfl (by decide))

private theorem nearH466 : Good false 2 3342671875 43496663235584 105 NB :=
  (chkN_sound [] sk_nil 2 3342671875 43496663235584 105 NB (by decide +kernel) rfl (by decide))

private theorem nearH467 : Good false 2 371555828125 4833566702054272 109 NB :=
  (chkN_sound [] sk_nil 2 371555828125 4833566702054272 109 NB (by decide +kernel) rfl (by decide))

private theorem nearH468 : Good false 2 414393953125 5388149158307968 115 NB :=
  (chkN_sound [] sk_nil 2 414393953125 5388149158307968 115 NB (by decide +kernel) rfl (by decide))

private theorem nearH469 : Good false 2 3926828125 51024931872512 123 NB :=
  (chkN_sound [] sk_nil 2 3926828125 51024931872512 123 NB (by decide +kernel) rfl (by decide))

private theorem nearH470 : Good false 2 4121546875 53534354751488 129 NB :=
  (chkN_sound [] sk_nil 2 4121546875 53534354751488 129 NB (by decide +kernel) rfl (by decide))

private theorem nearH471 : Good false 2 609112703125 7907609728799872 139 NB :=
  (chkN_sound [] sk_nil 2 609112703125 7907609728799872 139 NB (by decide +kernel) rfl (by decide))

private theorem nearH472 : Good false 2 4900421875 63572046267392 153 NB :=
  (chkN_sound [] sk_nil 2 4900421875 63572046267392 153 NB (by decide +kernel) rfl (by decide))

private theorem nearH473 : Good false 3 32453125 418237146496 69 NB :=
  (good_split (chkN_sound [(2, 257061203125, 3350497780579456, 91), (2, 3147953125, 40987240356608, 99), (2, 331054328125, 4309097320348288, 103), (2, 3342671875, 43496663235584, 105), (2, 371555828125, 4833566702054272, 109), (2, 414393953125, 5388149158307968, 115), (2, 3926828125, 51024931872512, 123), (2, 4121546875, 53534354751488, 129), (2, 609112703125, 7907609728799872, 139), (2, 4900421875, 63572046267392, 153)] (sk_cons nearH463 (sk_cons nearH464 (sk_cons nearH465 (sk_cons nearH466 (sk_cons nearH467 (sk_cons nearH468 (sk_cons nearH469 (sk_cons nearH470 (sk_cons nearH471 (sk_cons nearH472 sk_nil)))))))))) 3 32453125 418237146496 69 153 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 32453125 418237146496 153 NB (by decide +kernel) rfl (by decide)))

private theorem nearH474 : Good false 3 2441734375 31447743088736 73 NB :=
  (chkN_sound [] sk_nil 3 2441734375 31447743088736 73 NB (by decide +kernel) rfl (by decide))

private theorem nearH475 : Good false 2 4278484375 55527131743616 123 NB :=
  (chkN_sound [] sk_nil 2 4278484375 55527131743616 123 NB (by decide +kernel) rfl (by decide))

private theorem nearH476 : Good false 2 606802234375 7870743354445504 133 NB :=
  (chkN_sound [] sk_nil 2 606802234375 7870743354445504 133 NB (by decide +kernel) rfl (by decide))

private theorem nearH477 : Good false 3 35359375 455140424128 75 NB :=
  (good_split (chkN_sound [(2, 4278484375, 55527131743616, 123), (2, 606802234375, 7870743354445504, 133)] (sk_cons nearH475 (sk_cons nearH476 sk_nil)) 3 35359375 455140424128 75 151 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 35359375 455140424128 151 NB (by decide +kernel) rfl (by decide)))

private theorem nearH478 : Good false 4 484375 6150546272 33 NB :=
  (chkN_sound [(3, 17921875, 233720758336, 39), (3, 814234375, 10597391226656, 43), (3, 20828125, 270624035968, 45), (3, 1069984375, 13881782935904, 49), (3, 1360609375, 17609013976736, 55), (3, 1686109375, 21779084349152, 61), (3, 32453125, 418237146496, 69), (3, 2441734375, 31447743088736, 73), (3, 35359375, 455140424128, 75)] (sk_cons nearH417 (sk_cons nearH428 (sk_cons nearH445 (sk_cons nearH452 (sk_cons nearH459 (sk_cons nearH462 (sk_cons nearH473 (sk_cons nearH474 (sk_cons nearH477 sk_nil))))))))) 4 484375 6150546272 33 NB (by decide +kernel) rfl (by decide))

private theorem nearH479 : Good false 3 31187453125 402344134929152 69 NB :=
  (chkN_sound [] sk_nil 3 31187453125 402344134929152 69 NB (by decide +kernel) rfl (by decide))

private theorem nearH480 : Good false 4 465484375 5916825513664 33 NB :=
  (chkN_sound [(3, 31187453125, 402344134929152, 69)] (sk_cons nearH479 sk_nil) 4 465484375 5916825513664 33 NB (by decide +kernel) rfl (by decide))

private theorem nearHLo6 : Good false 5 15625 192204571 25 33 :=
  chkN_sound [(4, 13140625, 167410181341, 31), (4, 484375, 6150546272, 33), (4, 465484375, 5916825513664, 33)] (sk_cons nearH401 (sk_cons nearH478 (sk_cons nearH480 sk_nil)))
    5 15625 192204571 25 33 (by decide +kernel) rfl (by decide)

private theorem nearH482 : Good false 3 20039453125 259488969680642 63 NB :=
  (chkN_sound [] sk_nil 3 20039453125 259488969680642 63 NB (by decide +kernel) rfl (by decide))

private theorem nearH483 : Good false 3 23981640625 309712641231734 75 NB :=
  (chkN_sound [] sk_nil 3 23981640625 309712641231734 75 NB (by decide +kernel) rfl (by decide))

private theorem nearH484 : Good false 4 328515625 4185305962591 31 NB :=
  (chkN_sound [(3, 20039453125, 259488969680642, 63), (3, 23981640625, 309712641231734, 75)] (sk_cons nearH482 (sk_cons nearH483 sk_nil)) 4 328515625 4185305962591 31 NB (by decide +kernel) rfl (by decide))

private theorem nearHLo8 : Good false 5 390625 4805173321 25 33 :=
  chkN_sound [(4, 328515625, 4185305962591, 31)] (sk_cons nearH484 sk_nil)
    5 390625 4805173321 25 33 (by decide +kernel) rfl (by decide)

private theorem nearH486 : Good false 3 13017578125 169142184035968 45 NB :=
  (chkN_sound [] sk_nil 3 13017578125 169142184035968 45 NB (by decide +kernel) rfl (by decide))

private theorem nearH487 : Good false 3 20283203125 261401557146496 69 NB :=
  (chkN_sound [] sk_nil 3 20283203125 261401557146496 69 NB (by decide +kernel) rfl (by decide))

private theorem nearH488 : Good false 4 302734375 3844140546272 33 NB :=
  (chkN_sound [(3, 13017578125, 169142184035968, 45), (3, 20283203125, 261401557146496, 69)] (sk_cons nearH486 (sk_cons nearH487 sk_nil)) 4 302734375 3844140546272 33 NB (by decide +kernel) rfl (by decide))

private theorem nearHLo10 : Good false 5 9765625 120129392071 25 33 :=
  chkN_sound [(4, 302734375, 3844140546272, 33)] (sk_cons nearH488 sk_nil)
    5 9765625 120129392071 25 33 (by decide +kernel) rfl (by decide)

private theorem nearHLo12 : Good false 5 244140625 3003234860821 25 33 :=
  chkN_sound [] sk_nil
    5 244140625 3003234860821 25 33 (by decide +kernel) rfl (by decide)

private theorem nearHLo14 : Good false 5 6103515625 75080871579571 25 33 :=
  chkN_sound [] sk_nil
    5 6103515625 75080871579571 25 33 (by decide +kernel) rfl (by decide)

private theorem nearHLo16 : Good false 5 152587890625 1877021789548321 25 33 :=
  chkN_sound [] sk_nil
    5 152587890625 1877021789548321 25 33 (by decide +kernel) rfl (by decide)
private lemma checkedH {a : ℕ} (ha : 2 ≤ a)
    (h : 3^8*5^a*(11*13*17*19*21) < 10^21) :
    Good false 5 (5^a) (sigmaPE 3 8 * sigmaPE 5 a) 25 33 := by
  have ha' : a ≤ 16 := by
    by_contra! hn
    have h0 : 3^8*5^17*(11*13*17*19*21) ≤ 3^8*5^a*(11*13*17*19*21) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 5) hn))
    omega
  interval_cases a
  · exact nearHLo2
  · exact good_of_okB (by decide +kernel)
  · exact nearHLo4
  · exact good_of_okB (by decide +kernel)
  · exact nearHLo6
  · exact good_of_okB (by decide +kernel)
  · exact nearHLo8
  · exact good_of_okB (by decide +kernel)
  · exact nearHLo10
  · exact good_of_okB (by decide +kernel)
  · exact nearHLo12
  · exact good_of_okB (by decide +kernel)
  · exact nearHLo14
  · exact good_of_okB (by decide +kernel)
  · exact nearHLo16

private lemma mem_prop_mul {m k : ℕ} (hm : 0 < m) (hk : 2 ≤ k) : m ∈ (m * k).properDivisors := by
  rw [Nat.mem_properDivisors]
  exact ⟨dvd_mul_right m k, by nlinarith⟩

private lemma def_sig {d : ℕ} (hd0 : 0 < d) (h : d.Deficient) : ∑ x ∈ d.divisors, x < 2 * d := by
  have := propsum hd0
  unfold Nat.Deficient at h
  omega

set_option maxHeartbeats 1500000 in
private lemma exclude { e a p b r c x i y j z k t : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hp11 : 11 ≤ p) (hpr : p + 2 ≤ r) (hrx : r + 2 ≤ x) (hxy : x + 2 ≤ y) (hyz : y + 2 ≤ z)
    (he : e = 8) (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hn : 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k < 10^21) (wh : p = 17 ∨ p = 19 ∨ p = 29 ∨ p = 31)
    (hdef : ∀ d ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors, d.Deficient)
    (hgap : (∑ d ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).divisors, d) = 2 * (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) + t)
    (hD : t ∈ Ds (decide (p < 23))) : False := by
  have h5 : Nat.Prime 5 := by decide
  have h3 : Nat.Prime 3 := by decide
  have s0 := sum_divisors_prime_pow_eq_sigmaPE h3 e
  have s1 := congrArg (· * sigmaPE 5 a) s0
  rw [← sig_mul_pow h5 (not_dvd_pow h5 h3 (by omega))] at s1
  have s2 := congrArg (· * sigmaPE p b) s1
  rw [← sig_mul_pow hp (no_prod hp (not_dvd_pow hp h3 (by omega)) (not_dvd_pow hp h5 (by omega)))] at s2
  have s3 := congrArg (· * sigmaPE r c) s2
  rw [← sig_mul_pow hr (no_prod hr (no_prod hr (not_dvd_pow hr h3 (by omega)) (not_dvd_pow hr h5 (by omega))) (not_dvd_pow hr hp (by omega)))] at s3
  have s4 := congrArg (· * sigmaPE x i) s3
  rw [← sig_mul_pow hx (no_prod hx (no_prod hx (no_prod hx (not_dvd_pow hx h3 (by omega)) (not_dvd_pow hx h5 (by omega))) (not_dvd_pow hx hp (by omega))) (not_dvd_pow hx hr (by omega)))] at s4
  have s5 := congrArg (· * sigmaPE y j) s4
  rw [← sig_mul_pow hy (no_prod hy (no_prod hy (no_prod hy (no_prod hy (not_dvd_pow hy h3 (by omega)) (not_dvd_pow hy h5 (by omega))) (not_dvd_pow hy hp (by omega))) (not_dvd_pow hy hr (by omega))) (not_dvd_pow hy hx (by omega)))] at s5
  have s6 := congrArg (· * sigmaPE z k) s5
  rw [← sig_mul_pow hz (no_prod hz (no_prod hz (no_prod hz (no_prod hz (no_prod hz (not_dvd_pow hz h3 (by omega)) (not_dvd_pow hz h5 (by omega))) (not_dvd_pow hz hp (by omega))) (not_dvd_pow hz hr (by omega))) (not_dvd_pow hz hx (by omega))) (not_dvd_pow hz hy (by omega)))] at s6
  have hx17 : 17 ≤ x := by
    by_contra! h
    have hh : x = 15 ∨ x = 16 := by omega
    rcases hh with rfl|rfl
    · exact (by decide : ¬ Nat.Prime 15) hx
    · exact (by decide : ¬ Nat.Prime 16) hx
  have p0 := hp.pos; have r0 := hr.pos; have x0 := hx.pos; have y0 := hy.pos; have z0 := hz.pos
  have lb0 : 11 ≤ p ^ b := le_trans (hp11) (pow_ge_self hp.pos hb)
  have lb1 : 13 ≤ r ^ c := le_trans (by omega) (pow_ge_self hr.pos hc)
  have lb2 : 17 ≤ x ^ i := le_trans (hx17) (pow_ge_self hx.pos hi)
  have lb3 : 19 ≤ y ^ j := le_trans (by omega) (pow_ge_self hy.pos hj)
  have lb4 : 21 ≤ z ^ k := le_trans (by omega) (pow_ge_self hz.pos hk)
  have hlow : 3^e*5^a*(11*13*17*19*21) < 10^21 := by
    have hh := Nat.mul_le_mul_left (3^e*5^a) (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul lb0 lb1) lb2) lb3) lb4)
    exact lt_of_le_of_lt hh (by simpa only [mul_assoc] using hn)
  let low := decide (p < 23)
  have hg : Good low 5 (5^a) (sigmaPE 3 8 * sigmaPE 5 a) (if low then 11 else 25) (if low then 23 else 33) := by
    rw [he] at hlow
    cases low
    · exact checkedH ha hlow
    · exact checkedL ha hlow
  have hplo : (if low then 11 else 25) ≤ p := by
    unfold low
    rcases wh with rfl|rfl|rfl|rfl <;> decide
  have heq : 6561 * 5^a = 3^e * 5^a := by rw [he]; rfl
  rw [← he] at hg
  have m0 : 3 ^ e * 5 ^ a ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors := by
    rw [show 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k = 3 ^ e * 5 ^ a * (p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) by ring]
    refine mem_prop_mul (by positivity) ?_
    exact le_trans (by omega : 2 ≤ p ^ b) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < r ^ c)) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < x ^ i)) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < y ^ j)) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < z ^ k)) le_rfl))))
  have hd0 := def_sig (by positivity) (hdef _ m0)
  rw [s1] at hd0
  have m1 : 3 ^ e * 5 ^ a * p ^ b ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors := by
    rw [show 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k = 3 ^ e * 5 ^ a * p ^ b * (r ^ c * x ^ i * y ^ j * z ^ k) by ring]
    refine mem_prop_mul (by positivity) ?_
    exact le_trans (by omega : 2 ≤ r ^ c) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < x ^ i)) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < y ^ j)) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < z ^ k)) le_rfl)))
  have hd1 := def_sig (by positivity) (hdef _ m1)
  rw [s2] at hd1
  have m2 : 3 ^ e * 5 ^ a * p ^ b * r ^ c ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors := by
    rw [show 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k = 3 ^ e * 5 ^ a * p ^ b * r ^ c * (x ^ i * y ^ j * z ^ k) by ring]
    refine mem_prop_mul (by positivity) ?_
    exact le_trans (by omega : 2 ≤ x ^ i) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < y ^ j)) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < z ^ k)) le_rfl))
  have hd2 := def_sig (by positivity) (hdef _ m2)
  rw [s3] at hd2
  have m3 : 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors := by
    rw [show 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k = 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * (y ^ j * z ^ k) by ring]
    refine mem_prop_mul (by positivity) ?_
    exact le_trans (by omega : 2 ≤ y ^ j) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < z ^ k)) le_rfl)
  have hd3 := def_sig (by positivity) (hdef _ m3)
  rw [s4] at hd3
  have m4 : 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors := by
    rw [show 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k = 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * (z ^ k) by ring]
    refine mem_prop_mul (by positivity) ?_
    omega
  have hd4 := def_sig (by positivity) (hdef _ m4)
  rw [s5] at hd4
  rw [s6] at hgap
  refine hg (by positivity) (by rw [heq]; exact hd0) t hD [(p,b),(r,c),(x,i),(y,j),(z,k)] rfl ?_
    ⟨hplo,hp,hb,fun _ => ?_,hpr,hr,hc,fun _ => ?_,hrx,hx,hi,fun _ => ?_,hxy,hy,hj,
      fun _ => ?_,hyz,hz,hk,fun h => absurd rfl h,?_,?_⟩
  · intro w hw
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw
    subst hw
    change p < (if low then 23 else 33)
    unfold low
    rcases wh with rfl|rfl|rfl|rfl <;> decide
  · rw [← heq] at hd1
    simpa only [mul_assoc] using hd1
  · rw [← heq] at hd2
    simpa only [mul_assoc] using hd2
  · rw [← heq] at hd3
    simpa only [mul_assoc] using hd3
  · rw [← heq] at hd4
    simpa only [mul_assoc] using hd4
  · rw [← heq] at hgap
    simpa only [mul_assoc] using hgap
  · rw [← heq] at hn
    simpa only [NB, mul_assoc] using hn

set_option maxHeartbeats 3100000 in
private lemma close { e a p b r c x i y j z k : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hp1 : 11 ≤ p) (hpr : p + 2 ≤ r) (hrx : r + 2 ≤ x) (hxy : x + 2 ≤ y) (hyz : y + 2 ≤ z)
    (he : e = 8) (hne : p ≠ 23) (h33 : 2 ≤ a → p < 33) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hn : (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) < 10^21)
    (hdef : ∀ d ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors, d.Deficient)
    (hw : (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).Weird) : False := by
  have h79 : p ≤ 79 := by
    by_contra! hl
    exact ratio hp hr hx hy hz (by omega) hpr hrx hxy hyz (by decide : 2 ≤ 80) (by decide : 2 ≤ 80)
      (by decide : 2 ≤ 80) (by decide : 2 ≤ 80) (by decide : 2 ≤ 80)
      hl (by omega) (by omega) (by omega) (by omega) hw (by decide)
  have x17 : 17 ≤ x := prime_gap hx (a := 15) (by omega) (by decide)
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  let A := 3 ^ e * 5 ^ a * p ^ b
  let B := A * r ^ c
  let C := B * x ^ i
  let D := C * y ^ j
  let N := D * z ^ k
  change N.Weird at hw
  change D * z ^ k < 10^21 at hn
  obtain ⟨cA,mA,dA⟩ := initial hp hp1 h79 (by omega : 7 ≤ e) ha hb
  change 120000 ≤ A at mA
  have lr := pow_ge_self hr.pos hc
  have lx := pow_ge_self hx.pos hi
  have ly := pow_ge_self hy.pos hj
  have lz := pow_ge_self hz.pos hk
  have lb : A * r ≤ B := Nat.mul_le_mul_left _ lr
  have lc : B * x ≤ C := Nat.mul_le_mul_left _ lx
  have ld : C * y ≤ D := Nat.mul_le_mul_left _ ly
  have ln : D * z ≤ N := Nat.mul_le_mul_left _ lz
  have mB : 1560000 ≤ B := le_trans (Nat.mul_le_mul mA (by omega : 13 ≤ r)) lb
  have mC : 26500000 ≤ C := le_trans (by decide : 26500000 ≤ 1560000 * 17) ((Nat.mul_le_mul mB (by omega : 17 ≤ x)).trans lc)
  have mD : 503500000 ≤ D := le_trans (Nat.mul_le_mul mC (by omega : 19 ≤ y)) ld
  have dB : 405 ∣ B := dvd_mul_of_dvd_left dA _
  have dC : 405 ∣ C := dvd_mul_of_dvd_left dB _
  have dD : 405 ∣ D := dvd_mul_of_dvd_left dC _
  have dN : 405 ∣ N := dvd_mul_of_dvd_left dD _
  have nr : ¬ r ∣ A := (no_prod hr (no_prod hr (not_dvd_pow hr h3 (by omega)) (not_dvd_pow hr h5 (by omega))) (not_dvd_pow hr hp (by omega)))
  have nx : ¬ x ∣ B := (no_prod hx (no_prod hx (no_prod hx (not_dvd_pow hx h3 (by omega)) (not_dvd_pow hx h5 (by omega))) (not_dvd_pow hx hp (by omega))) (not_dvd_pow hx hr (by omega)))
  have ny : ¬ y ∣ C := (no_prod hy (no_prod hy (no_prod hy (no_prod hy (not_dvd_pow hy h3 (by omega)) (not_dvd_pow hy h5 (by omega))) (not_dvd_pow hy hp (by omega))) (not_dvd_pow hy hr (by omega))) (not_dvd_pow hy hx (by omega)))
  have nz : ¬ z ∣ D := (no_prod hz (no_prod hz (no_prod hz (no_prod hz (no_prod hz (not_dvd_pow hz h3 (by omega)) (not_dvd_pow hz h5 (by omega))) (not_dvd_pow hz hp (by omega))) (not_dvd_pow hz hr (by omega))) (not_dvd_pow hz hx (by omega))) (not_dvd_pow hz hy (by omega)))
  have hn' : D * z < 10 ^ 21 := lt_of_le_of_lt ln hn
  have hnr : r < 10000 := by
    by_contra! hl
    have h1 : 120000 * 10000 ≤ B := (Nat.mul_le_mul mA hl).trans lb
    have h2 := (Nat.mul_le_mul h1 (by omega : 10000 ≤ x)).trans lc
    have h3' := (Nat.mul_le_mul h2 (by omega : 10000 ≤ y)).trans ld
    have := Nat.mul_le_mul h3' (by omega : 10000 ≤ z)
    omega
  have hnx : x < 100000 := by
    by_contra! hl
    have h1 := (Nat.mul_le_mul mB hl).trans lc
    have h2 := (Nat.mul_le_mul h1 (by omega : 100000 ≤ y)).trans ld
    have := Nat.mul_le_mul h2 (by omega : 100000 ≤ z)
    omega
  have hny : y < 6400000 := by
    by_contra! hl
    have h1 := (Nat.mul_le_mul mC hl).trans ld
    have := Nat.mul_le_mul h1 (by omega : 6400000 ≤ z)
    omega
  have cB : Cov B := advance cA (by omega) dA hr (by omega) nr (by omega)
  have cC : Cov C := advance cB (by omega) dB hx (by omega) nx (by omega)
  have cD : Cov D := advance cC (by omega) dC hy (by omega) ny (by omega)
  have hD : D.Deficient := by
    have hd : D < N := lt_of_lt_of_le (show D < D * z by simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < z) (by omega : 0 < D)) ln
    exact hdef D (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _,hd⟩)
  have hN : 80000 < N := lt_of_lt_of_le (by omega : 80000 < D) (Nat.le_mul_of_pos_right D (pow_pos hz.pos k))
  by_cases ha1 : a = 1
  · have h6 : 6 ∣ ∑ d ∈ D.divisors, d := by
      have h := sig_all (e := e) (a := a) (b := b) (c := c) (i := i) (j := j) (k := 0)
        hp hr hx hy hz (by omega) hpr hrx hxy hyz
      simp only [pow_zero, mul_one, sigmaPE] at h
      unfold D C B A
      rw [h]
      have hd : 6 ∣ sigmaPE 5 a := by rw [ha1]; decide
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _) _
    have hlast := last_prime (by omega : 10000 ≤ D) dD hz nz (by omega) h6 hD hw.1
    have cN : Cov N := cov_qlift hz (by omega) nz dD (by omega) cD (by omega) hlast k
    have h6s : 6 ∣ ∑ d ∈ N.divisors, d := by
      unfold N
      rw [sig_mul_pow hz nz]
      exact dvd_mul_of_dvd_left h6 _
    have hs := propsum (by omega : 0 < N)
    have ha' := hw.1
    unfold Nat.Abundant at ha'
    have hab : 2 * N < ∑ d ∈ N.divisors, d := by omega
    let t := (∑ d ∈ N.divisors, d) - 2 * N
    have ht : ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
      by_cases hi' : 108 ≤ t
      · exact cN t hi' (by unfold t; omega)
      · have hd : 6 ∣ t := Nat.dvd_sub h6s (Nat.mul_dvd_mul_left 2 ((by decide : 3 ∣ 405).trans dN))
        exact small_six dN (by omega) (by omega) hd
    obtain ⟨T,hT,heq⟩ := ht
    exact hw.2 (pseudoperfect_of_complement (by omega) hab hT heq)

  have hdA : A ∣ N := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_right A (r ^ c)) (x ^ i)) (y ^ j)) (z ^ k)
  have hd3 : 3 ^ 5 ∣ A := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega : 5 ≤ e)) _) _
  have hd5 : 25 ∣ A := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 5 (by omega : 2 ≤ a)) _) _
  have hdp : p ∣ A := dvd_mul_of_dvd_right (dvd_pow_self p (by omega : b ≠ 0)) _
  have hp17 : 17 ≤ p := by
    have hp15 : 15 ≤ p := by
      by_contra! h15
      exact five_once hdef hN (hd3.trans hdA) hp (hdp.trans hdA) hp1 h15 (hd5.trans hdA)
    exact prime_gap hp hp15 (by decide)
  have ha2 : 2 ≤ a := by omega
  have hp33 := h33 ha2
  have wh : p = 17 ∨ p = 19 ∨ p = 29 ∨ p = 31 := by
    have hh : ∀ j ∈ Finset.Ico 17 33, Nat.Prime j → j ≠ 23 → j = 17 ∨ j = 19 ∨ j = 29 ∨ j = 31 := by decide
    exact hh p (Finset.mem_Ico.mpr ⟨hp17,hp33⟩) hp hne
  have hr29 : 29 ≤ r := by
    by_contra! hr'
    have hp' : p = 17 ∨ p = 19 := by omega
    have hdM : 3^8 * 5^2 * p * r ∣ N := by
      have h0 : 3^8 * 5^2 * p ∣ A := Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he.ge)
        (pow_dvd_pow 5 ha2)) (dvd_pow_self p (by omega : b ≠ 0))
      have h1 : 3^8 * 5^2 * p * r ∣ B := Nat.mul_dvd_mul h0 (dvd_pow_self r (by omega : c ≠ 0))
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _) _
    have hn' : 503500000 ≤ N := mD.trans (Nat.le_mul_of_pos_right _ (pow_pos hz.pos k))
    have hlt : 3^8 * 5^2 * p * r < N := by rcases hp' with rfl|rfl <;> omega
    have hsig := sig_all (e:=8) (a:=2) (b:=1) (c:=1) (i:=0) (j:=0) (k:=0) hp hr hx hy hz (by omega) hpr hrx hxy hyz
    simp only [pow_zero, pow_one, mul_one] at hsig
    have hdf := def_sig (by have := hp.pos; have := hr.pos; positivity) (hdef _ (Nat.mem_properDivisors.mpr ⟨hdM,hlt⟩))
    rw [hsig] at hdf
    change 9841 * 31 * (1+p^1) * (1+r^1) * 1 * 1 * 1 < 2 * (3^8 * 5^2 * p * r) at hdf
    rw [pow_one, pow_one] at hdf
    rcases hp' with rfl|rfl <;> omega
  have largeD : 82724204475 ≤ D := by
    have h0 : 6561 ≤ 3^e := by rw [he]; decide
    have h1 : 25 ≤ 5^a := Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 2 ≤ a)
    have h2 : 17 ≤ p^b := hp17.trans (pow_ge_self hp.pos hb)
    have h3' := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2) (by omega : 29 ≤ r)).trans lb
    have h4' := (Nat.mul_le_mul h3' (by omega : 31 ≤ x)).trans lc
    exact (Nat.mul_le_mul h4' (by omega : 33 ≤ y)).trans ld
  have hbound : z < 16000000000 := by
    by_contra! hz'
    have := Nat.mul_le_mul largeD hz'
    omega
  have cN : Cov N := advance cD (by omega) dD hz (by omega) nz (by omega)
  have hs := propsum (by omega : 0 < N)
  have ha' := hw.1
  unfold Nat.Abundant at ha'
  have hab : 2 * N < ∑ d ∈ N.divisors, d := by omega
  let t := (∑ d ∈ N.divisors, d) - 2 * N
  have ht : ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
    by_cases hi' : 108 ≤ t
    · exact cN t hi' (by unfold t; omega)
    have hd : 2025 * p ∣ N := by
      have hd' : 2025 ∣ 3 ^ e * 5 ^ a := Nat.mul_dvd_mul (pow_dvd_pow 3 (by omega : 4 ≤ e))
        (pow_dvd_pow 5 (by omega : 2 ≤ a))
      exact (Nat.mul_dvd_mul hd' (dvd_pow_self p (by omega : b ≠ 0))).trans hdA
    by_cases hx' : t ∈ Ds (decide (p < 23))
    · have hg : (∑ d ∈ N.divisors, d) = 2 * N + t := by unfold t; omega
      exact False.elim (exclude hp hr hx hy hz hp1 hpr hrx hxy hyz he ha2 hb hc hi hj hk hn wh hdef hg hx')
    exact small_gap wh hd (by omega) (by omega) hx'
  obtain ⟨T,hT,heq⟩ := ht
  exact hw.2 (pseudoperfect_of_complement (by omega) hab hT heq)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H1.lean
-- Use the sorted support argument of OddWeirdCover.sorted_support for the first two primes.
private lemma support {n : ℕ} (hn : n ≠ 0) (ho : Odd n) (hcard : n.primeFactors.card = 7)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) :
    ∃ u q r s t, n.primeFactors.sort = [3,5,u,q,r,s,t] := by
  have info (p : ℕ) (hp : p ∈ n.primeFactors.sort) :
      p.Prime ∧ Odd p := by
    have hm : p ∈ n.primeFactors := by simpa using hp
    have hd := Nat.dvd_of_mem_primeFactors hm
    exact ⟨Nat.prime_of_mem_primeFactors hm, ho.of_dvd_nat hd⟩
  have hlen : n.primeFactors.sort.length = 7 := by simpa using hcard
  have hmem {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors.sort := by
    simpa using (Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩ : p ∈ n.primeFactors)
  have m3 := hmem (by decide) h3
  have m5 := hmem (by decide) h5
  have ord : n.primeFactors.sort.Pairwise (· < ·) := n.primeFactors.sortedLT_sort.pairwise
  generalize n.primeFactors.sort = L at info hlen m3 m5 ord ⊢
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨q, _ | ⟨r, _ | ⟨s, _ | ⟨t, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  obtain ⟨ha,ord⟩ := List.pairwise_cons.mp ord
  obtain ⟨hb,_⟩ := List.pairwise_cons.mp ord
  have hab := ha b (by simp)
  have a3 : a = 3 := by
    obtain ⟨hp, k,hk⟩ := info a (by simp)
    have := hp.two_le
    rcases List.mem_cons.mp m3 with h | h
    · exact h.symm
    · have := ha 3 h
      omega
  subst a
  have b5 : b = 5 := by
    obtain ⟨hp, k,hk⟩ := info b (by simp)
    rcases List.mem_cons.mp ((List.mem_cons.mp m5).resolve_left (by decide)) with h | h
    · exact h.symm
    · have := hb 5 h
      omega
  exact ⟨c,q,r,s,t, by rw [b5]⟩

end FiveValuations

open FiveValuations

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R3.H1 := by
  intro hclose n hn ho ha hdef h3 hc h5 h7 he
  have hn0 : n ≠ 0 := by rintro rfl; exact Nat.not_odd_zero ho
  obtain ⟨u,q,r,s,t,hsort⟩ := support hn0 ho hc h3 h5
  have hi (p : ℕ) (hp : p ∈ [3,5,u,q,r,s,t]) : p.Prime ∧ Odd p ∧ 0 < n.factorization p := by
    rw [← hsort] at hp
    have hm : p ∈ n.primeFactors := by simpa using hp
    have hp' := Nat.prime_of_mem_primeFactors hm
    have hd' := Nat.dvd_of_mem_primeFactors hm
    exact ⟨hp', ho.of_dvd_nat hd', hp'.factorization_pos_of_dvd hn0 hd'⟩
  have horder := n.primeFactors.sortedLT_sort.pairwise
  rw [hsort] at horder
  have tail : [5,u,q,r,s,t].Pairwise (· < ·) := (List.pairwise_cons.mp horder).2
  obtain ⟨hlu,htu⟩ := List.pairwise_cons.mp tail
  obtain ⟨hl0,ht0⟩ := List.pairwise_cons.mp htu
  have h5u := hlu u (by simp)
  obtain ⟨pu,ou,eu⟩ := hi u (by simp)
  have ⟨_,hu⟩ := ou
  obtain ⟨hl1,ht1⟩ := List.pairwise_cons.mp ht0
  obtain ⟨hl2,ht2⟩ := List.pairwise_cons.mp ht1
  obtain ⟨hl3,_⟩ := List.pairwise_cons.mp ht2
  have huq := hl0 q (by simp)
  have hqr := hl1 r (by simp)
  have hrs := hl2 s (by simp)
  have hst := hl3 t (by simp)
  obtain ⟨pq,oq,eq⟩ := hi q (by simp)
  obtain ⟨pr,orr,er⟩ := hi r (by simp)
  obtain ⟨ps,os,es⟩ := hi s (by simp)
  obtain ⟨pt,ot,et⟩ := hi t (by simp)
  have ⟨_,hq⟩ := oq
  have ⟨_,hr⟩ := orr
  have ⟨_,hs⟩ := os
  have ⟨_,ht⟩ := ot
  have hprod : 3 ^ n.factorization 3 * 5 ^ n.factorization 5 * u ^ n.factorization u *
      q ^ n.factorization q * r ^ n.factorization r * s ^ n.factorization s * t ^ n.factorization t = n := by
    have h := (Nat.prod_primeFactors_pow_factorization hn0).symm
    have h' : (n.primeFactors.sort.map (fun p => p ^ n.factorization p)).prod = n := by
      rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
      exact h
    rw [hsort] at h'
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil] at h'
    simpa only [mul_one, mul_assoc] using h'
  have hne : u ≠ 7 := by
    intro hu7
    have hm : 7 ∈ n.primeFactors.sort := by rw [hsort,hu7]; simp
    exact h7 (Nat.dvd_of_mem_primeFactors (by simpa using hm : 7 ∈ n.primeFactors))
  have h11 : 11 ≤ u := prime_gap pu (a := 8) (by omega) (by decide)
  by_contra hw
  by_cases h23 : u = 23
  · let xs := [(3,n.factorization 3),(5,n.factorization 5),(u,n.factorization u)]
    let ys := [(q,n.factorization q),(r,n.factorization r),
        (s,n.factorization s),(t,n.factorization t)]
    have hN : ((xs ++ ys).map fun pe => pe.1 ^ pe.2).prod = n := by
      simpa [xs,ys,mul_assoc] using hprod
    apply hclose.1 xs ys
    · refine ⟨List.Forall₂.cons ⟨Nat.prime_three, rfl, by change 8 ≤ n.factorization 3; omega, fun _ => he.symm⟩
        (List.Forall₂.cons ⟨(by decide : Nat.Prime 5), rfl, (hi 5 (by simp)).2.2, by simp⟩
          (List.Forall₂.cons ⟨pu, h23.symm, eu, by simp⟩ List.Forall₂.nil)), ?_, rfl⟩
      exact ⟨by change 25 ≤ q; omega, by change 2 < q; omega, pq, oq, eq,
        by change q + 2 ≤ r; omega, by change 2 < r; omega, pr, orr, er,
        by change r + 2 ≤ s; omega, by change 2 < s; omega, ps, os, es,
        by change s + 2 ≤ t; omega, by change 2 < t; omega, pt, ot, et, trivial⟩
    · constructor
      · intro x hx
        simp only [xs, ys, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact Nat.prime_three
        · exact (by decide : Nat.Prime 5)
        · exact pu
        · exact pq
        · exact pr
        · exact ps
        · exact pt
      · simpa [xs,ys,List.pairwise_cons] using horder
    · rw [hN]; exact hn
    · rw [hN]; exact ⟨ha,hw⟩
    · rw [hN]; exact hdef
  by_cases h25 : 33 ≤ u ∧ 2 ≤ n.factorization 5
  · let xs := [(3,n.factorization 3),(5,n.factorization 5)]
    let ys := [(u,n.factorization u),(q,n.factorization q),(r,n.factorization r),
        (s,n.factorization s),(t,n.factorization t)]
    have hN : ((xs ++ ys).map fun pe => pe.1 ^ pe.2).prod = n := by
      simpa [xs,ys,mul_assoc] using hprod
    apply hclose.2 xs ys
    · refine ⟨List.Forall₂.cons ⟨Nat.prime_three, rfl, by change 8 ≤ n.factorization 3; omega, fun _ => he.symm⟩
        (List.Forall₂.cons ⟨(by decide : Nat.Prime 5), rfl, h25.2, by simp⟩ List.Forall₂.nil), ?_, rfl⟩
      exact ⟨h25.1, by change 2 < u; omega, pu, ou, eu,
        by change u + 2 ≤ q; omega, by change 2 < q; omega, pq, oq, eq,
        by change q + 2 ≤ r; omega, by change 2 < r; omega, pr, orr, er,
        by change r + 2 ≤ s; omega, by change 2 < s; omega, ps, os, es,
        by change s + 2 ≤ t; omega, by change 2 < t; omega, pt, ot, et, trivial⟩
    · constructor
      · intro x hx
        simp only [xs, ys, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact Nat.prime_three
        · exact (by decide : Nat.Prime 5)
        · exact pu
        · exact pq
        · exact pr
        · exact ps
        · exact pt
      · simpa [xs,ys,List.pairwise_cons] using horder
    · rw [hN]; exact hn
    · rw [hN]; exact ⟨ha,hw⟩
    · rw [hN]; exact hdef
  exact close pu pq pr ps pt h11 (by omega) (by omega) (by omega) (by omega)
    he h23 (by omega) (hi 5 (by simp)).2.2 eu eq er es et (by rw [hprod]; exact hn)
    (by rw [hprod]; exact hdef) (by rw [hprod]; exact ⟨ha,hw⟩)
