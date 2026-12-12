import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1

/-
The sums of proper divisors of 315p cover an interval with margin 3
for the primes from 175 to 307. When p=313,317 and q≤338, begin at
315pq with margin 630. There are only five exceptional pairs. The ratio
bound at 313,317,331,6000 bounds the two free primes in this case.

Uses the interval and complement argument of S105 by @adammcarter, PR #242664.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)
namespace High315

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

private lemma approximate (j : ℕ) (h : j ≤ 5) :
    ∃ U ⊆ (315 : ℕ).properDivisors, (∑ d ∈ U, d) ≤ j ∧ j ≤ (∑ d ∈ U, d) + 1 := by
  have cert : ∀ i : Fin 6, (subsetSumIvs baseL.tail).any
      (fun iv => Nat.ble iv.1 iv.2 && Nat.ble iv.1 i.val && Nat.ble i.val (iv.2 + 1)) = true := by decide +kernel
  obtain ⟨iv,hiv,hl⟩ := List.any_eq_true.mp (cert ⟨j,by omega⟩)
  change (Nat.ble iv.1 iv.2 && Nat.ble iv.1 j && Nat.ble j (iv.2 + 1)) = true at hl
  simp only [Bool.and_eq_true, Nat.ble_eq] at hl
  have hv := validIvs_subsetSumIvs baseL.tail (by decide) iv hiv
  obtain ⟨U,hU,hs⟩ := hv (min j iv.2) (by omega) (by omega)
  have hsubl : ∀ d ∈ baseL.tail, 315 % d = 0 ∧ d < 315 := by decide
  refine ⟨U, ?_, by omega, by omega⟩
  intro d hd
  have hd' := hsubl d (List.mem_toFinset.mp (hU hd))
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hd'.1,hd'.2⟩

private lemma low_q {M q k t : ℕ} (hp : q.Prime) (hnd : ¬ q ∣ M) (hd : 315 ∣ M)
    (hM : 0 < M) (hcov : Cov 3 M) (hbig : 2*q + 6 ≤ ∑ d ∈ M.properDivisors, d)
    (ht : 3 ≤ t) (ht' : t < 3*q + (3 + 2*q)) :
    ∃ U ⊆ (M * q ^ (k + 1)).properDivisors, ∑ d ∈ U, d = t := by
  let j := (t - 3) / q
  have hj : j ≤ 5 := by
    apply Nat.le_of_lt_succ
    exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
  obtain ⟨U,hU,hlo,hhi⟩ := approximate j hj
  have hsub := hU.trans (prop_mono hd hM.ne')
  have hl : q * (∑ d ∈ U, d) ≤ t - 3 :=
    (Nat.mul_le_mul_left _ hlo).trans (Nat.mul_div_le _ _)
  have hh : t - 3 < q * (j + 1) := by
    rw [Nat.mul_succ]
    have hh := Nat.mod_add_div (t - 3) q
    have hm := Nat.mod_lt (t - 3) hp.pos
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

private lemma cov_qlift {M q : ℕ} (hq : q.Prime) (hq9 : 9 ≤ q) (hnd : ¬ q ∣ M) (hd : 315 ∣ M)
    (hM : 0 < M) (hcov : Cov 3 M) (hlarge : 1485 ≤ M) (hbig : 2 * q + 6 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov 3 (M * q ^ e)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov_qlift hq hq9 hnd hd hM hcov hlarge hbig k
    refine cov_lift hq hnd hM (3 + 2 * q) ih ?_ ?_ ?_
    · intro c hc
      have hlo : 3 < q * (3 / q + 1) := by
        rw [Nat.mul_succ]
        have := Nat.mod_add_div 3 q
        have := Nat.mod_lt 3 hq.pos
        omega
      have hhi := Nat.mul_div_le 3 q
      obtain ⟨T,hT,hs⟩ := hcov (c + q * (3 / q + 1)) (by omega) (by rw [Nat.mul_succ]; omega)
      refine ⟨T,hT.trans Nat.properDivisors_subset_divisors,by rw [Nat.mul_succ] at hs; omega,?_⟩
      rw [hs,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
    · intro t ht hlt
      exact low_q hq hnd hd hM hcov hbig ht hlt
    · have h1 := propsum_mono (d := M) (N := M * q ^ k) ⟨q ^ k, rfl⟩
        (Nat.mul_ne_zero hM.ne' (pow_pos hq.pos _).ne')
      have h2 := propsum hM
      have h3 := three_le_prop ((by decide : 3 ∣ 315).trans hd) hM
      have aux := Nat.mul_le_mul_right ((∑ d ∈ M.properDivisors, d) - 6) hq9
      rw [Nat.mul_sub, Nat.mul_sub] at aux
      have hx := Nat.mul_le_mul_left q (show 6 ≤ ∑ d ∈ M.properDivisors, d by omega)
      have hy := Nat.mul_le_mul_left q h1
      omega

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private lemma not315 {p : ℕ} (hp : p.Prime) (hl : 7 < p) : ¬ p ∣ 315 := by
  rw [show 315 = 3 ^ 2 * 5 ^ 1 * 7 ^ 1 by decide]
  exact no_prod hp (no_prod hp (not_dvd_pow hp (by decide) (by omega))
    (not_dvd_pow hp (by decide) (by omega))) (not_dvd_pow hp (by decide) (by omega))

private lemma sig315p {p : ℕ} (hp : p.Prime) (hl : 7 < p) :
    ∑ d ∈ (315*p).divisors, d = 624 * (1+p) := by
  rw [show 315*p = 315*p^1 by ring, sig_mul_pow hp (not315 hp hl), sigma315,
    sigmaPE_succ_eq p 0]
  change 624 * (1 + p * 1) = _
  rw [mul_one]

private lemma root_test {p : ℕ} (hp : p.Prime) (hl : 175 ≤ p)
    (l : List ℕ) (h : rootChk 3 (315*p) (624*(1+p)) l = true) : Cov 3 (315 * p) :=
  root_ok (by omega) (sig315p hp (by omega)) l h

private lemma primes {p : ℕ} (hp : p.Prime) (hl : 175 ≤ p) (hu : p ≤ 307) :
    p ∈ ([179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307] : List ℕ) := by
  have h : ∀ p ∈ Finset.Icc 175 307, Nat.Prime p → p ∈ ([179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307] : List ℕ) := by decide +kernel
  exact h p (Finset.mem_Icc.mpr ⟨hl,hu⟩) hp

private lemma start {p a : ℕ} (hp : p.Prime) (hl : 175 ≤ p) (hu : p ≤ 307) (ha : 1 ≤ a) :
    Cov 3 (315 * p ^ a) := by
  have hcov : Cov 3 315 := root_ok (by decide) sigma315 baseL.tail (by decide +kernel)
  have hpi : ∑ d ∈ (315 : ℕ).properDivisors, d = 309 := by
    have := propsum (by decide : 0 < 315)
    rw [sigma315] at this
    exact Nat.add_right_cancel (show (∑ d ∈ (315 : ℕ).properDivisors, d) + 315 = 309 + 315 from this)
  have hr : Res p 315 := by
    intro c hc
    by_cases he : 3 ≤ c
    · obtain ⟨R,hR,hs⟩ := hcov c he (by rw [hpi]; omega)
      exact ⟨R, fun d hd => (Nat.mem_properDivisors.mp (hR hd)).1, by omega,
        by rw [hs, Nat.mod_eq_of_lt hc]⟩
    · obtain ⟨R,hR,hs⟩ := hcov (c+p+p-315) (by omega) (by rw [hpi]; omega)
      have hn : 315 ∉ R := fun h => (Nat.lt_irrefl 315) (Nat.mem_properDivisors.mp (hR h)).2
      have hsum : ∑ d ∈ insert 315 R, d = c+p+p := by rw [Finset.sum_insert hn, hs]; omega
      refine ⟨insert 315 R, ?_, by omega, ?_⟩
      · intro d hd
        rcases Finset.mem_insert.mp hd with rfl | hd
        · exact dvd_refl _
        exact (Nat.mem_properDivisors.mp (hR hd)).1
      rw [hsum,Nat.add_mod_right,Nat.add_mod_right,Nat.mod_eq_of_lt hc]
  refine repeat_prime (m := 315) (w := 1) hp (by omega) (by decide) (not315 hp (by omega))
    (dvd_refl 315) hr (by decide) (dvd_mul_right 315 _) (by rw [pow_one]; omega) ?_ a ha
  rw [pow_one]
  have h := primes hp hl hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact root_test hp hl [18795, 11277, 8055, 6265, 3759, 2685, 1611, 1253, 895, 537, 315, 179, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_test hp hl [19005, 11403, 8145, 6335, 3801, 2715, 1629, 1267, 905, 543, 315, 181, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_test hp hl [20055, 12033, 8595, 6685, 4011, 2865, 1719, 1337, 955, 573, 315, 191, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_test hp hl [20265, 12159, 8685, 6755, 4053, 2895, 1737, 1351, 965, 579, 315, 193, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_test hp hl [20685, 12411, 8865, 6895, 4137, 2955, 1773, 1379, 985, 591, 315, 197, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_test hp hl [20895, 12537, 8955, 6965, 4179, 2985, 1791, 1393, 995, 597, 315, 199, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_test hp hl [22155, 13293, 9495, 7385, 4431, 3165, 1899, 1477, 1055, 633, 315, 211, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_test hp hl [23415, 14049, 10035, 7805, 4683, 3345, 2007, 1561, 1115, 669, 315, 223, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_test hp hl [23835, 14301, 10215, 7945, 4767, 3405, 2043, 1589, 1135, 681, 315, 227, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_test hp hl [24045, 14427, 10305, 8015, 4809, 3435, 2061, 1603, 1145, 687, 315, 229, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_test hp hl [24465, 14679, 10485, 8155, 4893, 3495, 2097, 1631, 1165, 699, 315, 233, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_test hp hl [25095, 15057, 10755, 8365, 5019, 3585, 2151, 1673, 1195, 717, 315, 239, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_test hp hl [25305, 15183, 10845, 8435, 5061, 3615, 2169, 1687, 1205, 723, 315, 241, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_test hp hl [26355, 15813, 11295, 8785, 5271, 3765, 2259, 1757, 1255, 753, 315, 251, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_test hp hl [26985, 16191, 11565, 8995, 5397, 3855, 2313, 1799, 1285, 771, 315, 257, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_test hp hl [27615, 16569, 11835, 9205, 5523, 3945, 2367, 1841, 1315, 789, 315, 263, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_test hp hl [28245, 16947, 12105, 9415, 5649, 4035, 2421, 1883, 1345, 807, 315, 269, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_test hp hl [28455, 17073, 12195, 9485, 5691, 4065, 2439, 1897, 1355, 813, 315, 271, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_test hp hl [29085, 17451, 12465, 9695, 5817, 4155, 2493, 1939, 1385, 831, 315, 277, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_test hp hl [29505, 17703, 12645, 9835, 5901, 4215, 2529, 1967, 1405, 843, 315, 281, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_test hp hl [29715, 17829, 12735, 9905, 5943, 4245, 2547, 1981, 1415, 849, 315, 283, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_test hp hl [30765, 18459, 13185, 10255, 6153, 4395, 2637, 2051, 1465, 879, 315, 293, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_test hp hl [32235, 19341, 13815, 10745, 6447, 4605, 2763, 2149, 1535, 921, 315, 307, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)

private def Tail (M q k : ℕ) : Prop :=
  2 * M * (q - k) < (∑ d ∈ M.divisors, d) * q

private lemma peel {M p a q k : ℕ} (hp : p.Prime) (hn : ¬ p ∣ M) (hq : 9 ≤ q) (hl : q ≤ p)
    (hk : k ≤ 3) (h : Tail (M * p ^ a) q k) : Tail M q (k+1) := by
  unfold Tail at *
  rw [sig_mul_pow hp hn] at h
  have h0 : (q - (k+1)) * q ≤ (q-k) * (q-1) := by
    rw [Nat.sub_mul, Nat.mul_sub, Nat.sub_mul, Nat.mul_one, Nat.add_mul, Nat.one_mul]
    omega
  have h1 := sigmaPE_mul_sub_lt_of_le (by omega : 2 ≤ q) hl a
  exact Nat.lt_of_mul_lt_mul_right (calc
    2 * M * (q - (k+1)) * (p ^ a * q) = 2 * (M * p ^ a) * ((q - (k+1)) * q) := by ring
    _ ≤ 2 * (M * p ^ a) * ((q-k) * (q-1)) := Nat.mul_le_mul_left _ h0
    _ = 2 * (M * p ^ a) * (q-k) * (q-1) := by ring
    _ < ((∑ d ∈ M.divisors, d) * sigmaPE p a * q) * (q-1) := Nat.mul_lt_mul_of_pos_right h (by omega)
    _ = ((∑ d ∈ M.divisors, d) * q) * (sigmaPE p a * (q-1)) := by ring
    _ ≤ ((∑ d ∈ M.divisors, d) * q) * (p ^ a * q) := Nat.mul_le_mul_left _ h1.le)

private lemma close_tail {N : ℕ} (hp : 0 < N) (ha : N.Abundant) {q : ℕ} (hq : 9 ≤ q) : Tail N q 0 := by
  have hs := propsum hp
  unfold Nat.Abundant at ha
  exact Nat.mul_lt_mul_of_pos_right (by omega : 2 * N < ∑ d ∈ N.divisors, d) (by omega)

private lemma next_prime {M q k : ℕ} (hm : 30000 ≤ M) (hd : 315 ∣ M) (hq : 9 ≤ q)
    (ht : Tail M q k)
    (hspecial : 2 * q + 6 ≤ ∑ d ∈ M.properDivisors, d ∨
      (∑ d ∈ M.divisors, d) + 6*k ≤ 2 * M) : 2 * q + 6 ≤ ∑ d ∈ M.properDivisors, d := by
  rcases hspecial with h|h
  · exact h
  have ht' : 2 * M * q < (∑ d ∈ M.divisors, d) * q + 2 * M * k := by
    unfold Tail at ht
    rw [Nat.mul_sub] at ht
    omega
  have hle := Nat.mul_le_mul_right q h
  rw [Nat.add_mul, mul_right_comm 6 k q] at hle
  have : 6 * q < 2*M := Nat.lt_of_mul_lt_mul_right (by omega : 6*q*k < 2*M*k)
  have := large_prop hd (by omega : 0 < M)
  omega

private lemma gap_six {M : ℕ} (hm : 0 < M) (hd : 315 ∣ M) (hf : M.Deficient)
    (hs : 6 ∣ ∑ d ∈ M.divisors, d) : (∑ d ∈ M.divisors, d) + 6 ≤ 2*M := by
  have ht := propsum hm
  have hd' : 6 ∣ 2 * M := Nat.mul_dvd_mul_left 2 ((by decide : 3 ∣ 315).trans hd)
  unfold Nat.Deficient at hf
  omega

set_option maxHeartbeats 1600000 in
private lemma close {r x y z c i j k : ℕ} (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hl : 175 ≤ r) (hu : r ≤ 307) (hrx : r+2 ≤ x) (hxy : x+2 ≤ y) (hyz : y+2 ≤ z)
    (hc : 1 ≤ c) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hn : (315 * r ^ c * x ^ i * y ^ j * z ^ k) < 10^21)
    (hdef : ∀ d ∈ (315 * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors, d.Deficient)
    (hw : (315 * r ^ c * x ^ i * y ^ j * z ^ k).Weird) : False := by
  let A : ℕ := 315
  let B := A * r ^ c
  let C := B * x ^ i
  let D := C * y ^ j
  let N := D * z ^ k
  change N.Weird at hw
  change N < 10^21 at hn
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
  change (∀ d ∈ N.properDivisors, d.Deficient) at hdef
  have dd : D ∣ N := dvd_mul_right _ _
  have dc : C ∣ N := (dvd_mul_right C _).trans dd
  have db : B ∣ N := (dvd_mul_right B _).trans dc
  have dB : 315 ∣ B := dvd_mul_of_dvd_left dA _
  have dC : 315 ∣ C := dvd_mul_of_dvd_left dB _
  have dD : 315 ∣ D := dvd_mul_of_dvd_left dC _
  have dN : 315 ∣ N := dvd_mul_of_dvd_left dD _
  have nr := not315 hr (by omega)
  have nx : ¬ x ∣ B := no_prod hx (not315 hx (by omega)) (not_dvd_pow hx hr (by omega))
  have ny : ¬ y ∣ C := no_prod hy (no_prod hy (not315 hy (by omega)) (not_dvd_pow hy hr (by omega))) (not_dvd_pow hy hx (by omega))
  have nz : ¬ z ∣ D := no_prod hz (no_prod hz (no_prod hz (not315 hz (by omega)) (not_dvd_pow hz hr (by omega))) (not_dvd_pow hz hx (by omega))) (not_dvd_pow hz hy (by omega))
  have cB : Cov 3 B := start hr hl hu hc
  have mB : 30000 ≤ B := by change 315*r ≤ B at lb; omega
  have sB : ∑ d ∈ B.divisors, d = 624 * sigmaPE r c := by
    change (∑ d ∈ (315*r^c).divisors, d) = _
    rw [sig_mul_pow hr nr, sigma315]
  have sC : ∑ d ∈ C.divisors, d = 624 * sigmaPE r c * sigmaPE x i := by
    unfold C; rw [sig_mul_pow hx nx, sB]
  have fC : C.Deficient := hdef C (Nat.mem_properDivisors.mpr ⟨dc, by omega⟩)
  have tC : 6 ∣ ∑ d ∈ C.divisors, d := by rw [sC]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 6 ∣ 624) _) _
  have fD : D.Deficient := hdef D (Nat.mem_properDivisors.mpr ⟨dd, by omega⟩)
  have tD : 6 ∣ ∑ d ∈ D.divisors, d := by unfold D; rw [sig_mul_pow hy ny]; exact dvd_mul_of_dvd_left tC _
  have mB' (hnc : c ≠ 1) : 3000000 ≤ B := by
    have hpow := (Nat.pow_le_pow_left hl 2).trans (Nat.pow_le_pow_right hr.pos (by omega : 2 ≤ c))
    exact le_trans (by decide : 3000000 ≤ 315 * 175 ^ 2) (Nat.mul_le_mul_left 315 hpow)
  have eB : 2 * x + 6 ≤ ∑ d ∈ B.properDivisors, d ∨ (∑ d ∈ B.divisors, d) + 6*3 ≤ 2 * B := by
    by_cases h : c = 1
    · right
      change (∑ d ∈ (315*r^c).divisors, d) + 6*3 ≤ 2*(315*r^c)
      rw [h, pow_one, sig315p hr (by omega)]
      omega
    left
    have hm := mB' h
    have hsum := large_prop dB (by omega)
    have hnx : x < 100000 := by
      by_contra! ha
      have h1 := (Nat.mul_le_mul hm ha).trans lc
      have h2 := (Nat.mul_le_mul h1 (by omega : 100000 ≤ y)).trans ld
      have := (Nat.mul_le_mul h2 (by omega : 100000 ≤ z)).trans ln
      omega
    omega
  have eC : 2 * y + 6 ≤ ∑ d ∈ C.properDivisors, d ∨ (∑ d ∈ C.divisors, d) + 6*2 ≤ 2 * C := by
    by_cases h : c = 1 ∧ i = 1
    · right
      have h6 := gap_six (by omega) dC fC tC
      have h6' : 6 ∣ 2 * C := Nat.mul_dvd_mul_left 2 ((by decide : 3 ∣ 315).trans dC)
      have hne : (∑ d ∈ C.divisors, d) + 6 ≠ 2 * C := by
        rw [sC]
        change 624 * sigmaPE r c * sigmaPE x i + 6 ≠ 2 * (315 * r^c * x^i)
        rw [h.1,h.2,pow_one,pow_one,sigmaPE_succ_eq r 0,sigmaPE_succ_eq x 0]
        simp only [sigmaPE, mul_one]
        have hpr := primes hr hl hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      omega
    left
    have hm : 100000000 ≤ C := by
      by_cases h' : c = 1
      · have hpow := (Nat.pow_le_pow_left (by omega : 109 ≤ x) 2).trans (Nat.pow_le_pow_right hx.pos (by omega : 2 ≤ i))
        exact le_trans (by decide : 100000000 ≤ 30000 * 109 ^ 2) (Nat.mul_le_mul mB hpow)
      · exact le_trans (by decide : 100000000 ≤ 3000000 * 109) ((Nat.mul_le_mul (mB' h') (by omega : 109 ≤ x)).trans lc)
    have hsum := large_prop dC (by omega)
    have hny : y < 10000000 := by
      by_contra! ha
      have h1 := (Nat.mul_le_mul hm ha).trans ld
      have := (Nat.mul_le_mul h1 (by omega : 10000000 ≤ z)).trans ln
      omega
    omega
  have tailB : Tail B x 3 := by
    have h0 := close_tail (by omega : 0 < N) hw.1 (by omega : 9 ≤ x)
    have h1 := peel hz nz (by omega : 9 ≤ x) (by omega) (by decide) h0
    have h2 := peel hy ny (by omega : 9 ≤ x) (by omega) (by decide) h1
    have h3 := peel hx nx (by omega : 9 ≤ x) (by omega) (by decide) h2
    exact h3
  have qB := next_prime (by omega : 30000 ≤ B) dB (by omega : 9 ≤ x) tailB eB
  have cC : Cov 3 C := cov_qlift hx (by omega) nx dB (by omega) cB (by omega) qB i
  have tailC : Tail C y 2 := by
    have h0 := close_tail (by omega : 0 < N) hw.1 (by omega : 9 ≤ y)
    have h1 := peel hz nz (by omega : 9 ≤ y) (by omega) (by decide) h0
    have h2 := peel hy ny (by omega : 9 ≤ y) (by omega) (by decide) h1
    exact h2
  have qC := next_prime (by omega : 30000 ≤ C) dC (by omega : 9 ≤ y) tailC eC
  have cD : Cov 3 D := cov_qlift hy (by omega) ny dC (by omega) cC (by omega) qC j
  have tailD : Tail D z 1 := by
    have h0 := close_tail (by omega : 0 < N) hw.1 (by omega : 9 ≤ z)
    have h1 := peel hz nz (by omega : 9 ≤ z) (by omega) (by decide) h0
    exact h1
  have qD := next_prime (by omega : 30000 ≤ D) dD (by omega : 9 ≤ z) 
    tailD (Or.inr (gap_six (by omega) dD fD tD))
  have cN : Cov 3 N := cov_qlift hz (by omega) nz dD (by omega) cD (by omega) qD k
  have h6s : 6 ∣ ∑ d ∈ N.divisors, d := by
    unfold N; rw [sig_mul_pow hz nz]; exact dvd_mul_of_dvd_left tD _
  have h6n : 6 ∣ 2*N := Nat.mul_dvd_mul_left 2 ((by decide : 3 ∣ 315).trans dN)
  have hs := propsum (by omega : 0 < N)
  have ha' := hw.1
  unfold Nat.Abundant at ha'
  have hab : 2 * N < ∑ d ∈ N.divisors, d := by omega
  let t := (∑ d ∈ N.divisors, d) - 2 * N
  have ht : ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
    exact cN t (by unfold t; omega) (by unfold t; omega)
  obtain ⟨T,hT,heq⟩ := ht
  exact hw.2 (pseudoperfect_of_complement (by omega) hab hT heq)

private lemma prime_gap {p : ℕ} (hp : p.Prime) {a b : ℕ} (ha : a ≤ p)
    (h : ∀ n ∈ Finset.Ico a b, ¬ Nat.Prime n) : b ≤ p := by
  by_contra! hb
  exact h p (Finset.mem_Ico.mpr ⟨ha,hb⟩) hp

private lemma pair_res {a b : ℕ} (ha : a ∈ ([313,317,331,337] : List ℕ))
    (hb : b ∈ ([313,317,331,337] : List ℕ)) (hne : a ≠ b) : Res a (315*b) := by
  intro c hc
  have hcases : ((3+b ≤ c+a ∧ c+a ≤ 306+b) ∨ (3+b ≤ c+2*a ∧ c+2*a ≤ 306+b) ∨
      (3 ≤ c ∧ c ≤ 306) ∨ (3+7*b ≤ c+6*a ∧ c+6*a ≤ 306+7*b) ∨
      (3+7*b ≤ c+7*a ∧ c+7*a ≤ 306+7*b) ∨ (3+7*b ≤ c+8*a ∧ c+8*a ≤ 306+7*b)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;> omega
  have hcov : Cov 3 315 := root_ok (by decide) sigma315 baseL.tail (by decide +kernel)
  have hpi : ∑ d ∈ (315 : ℕ).properDivisors, d = 309 := by
    have := propsum (by decide : 0 < 315)
    rw [sigma315] at this
    exact Nat.add_right_cancel (show (∑ d ∈ (315 : ℕ).properDivisors, d) + 315 = 309 + 315 from this)
  have hbnd : 313 ≤ b ∧ b ≤ 337 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; omega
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
  · exact solve 7 6 (by decide) (by decide) (by decide) h
  · exact solve 7 7 (by decide) (by decide) (by decide) h
  exact solve 7 8 (by decide) (by decide) (by decide) h

private def Pair (p q : ℕ) :=
  (p = 313 ∧ q = 317) ∨ (p = 313 ∧ q = 331) ∨ (p = 313 ∧ q = 337) ∨
    (p = 317 ∧ q = 331) ∨ (p = 317 ∧ q = 337)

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

set_option maxHeartbeats 2000000 in
private lemma root_pair_cases {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : Pair p q) :
    Cov 630 (315*p*q) := by
  have hpq := h
  rcases hpq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact root_pair hp hq h [10418205, 6250923, 4464945, 3472735, 2083641, 1488315, 892989, 694547, 496105, 297663, 99855, 99221, 98595, 33285, 32865, 19971, 19719, 14265, 14085, 11095, 10955, 6657, 6573, 4755, 4695, 2853, 2817, 2219, 2191, 1585, 1565, 951, 939, 317, 315, 313, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [10878315, 6526989, 4662135, 3626105, 2175663, 1554045, 932427, 725221, 518015, 310809, 104265, 103603, 98595, 34755, 32865, 20853, 19719, 14895, 14085, 11585, 10955, 6951, 6573, 4965, 4695, 2979, 2817, 2317, 2191, 1655, 1565, 993, 939, 331, 315, 313, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [11075505, 6645303, 4746645, 3691835, 2215101, 1582215, 949329, 738367, 527405, 316443, 106155, 105481, 98595, 35385, 32865, 21231, 19719, 15165, 14085, 11795, 10955, 7077, 6573, 5055, 4695, 3033, 2817, 2359, 2191, 1685, 1565, 1011, 939, 337, 315, 313, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [11017335, 6610401, 4721715, 3672445, 2203467, 1573905, 944343, 734489, 524635, 314781, 104927, 104265, 99855, 34755, 33285, 20853, 19971, 14895, 14265, 11585, 11095, 6951, 6657, 4965, 4755, 2979, 2853, 2317, 2219, 1655, 1585, 993, 951, 331, 317, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [11217045, 6730227, 4807305, 3739015, 2243409, 1602435, 961461, 747803, 534145, 320487, 106829, 106155, 99855, 35385, 33285, 21231, 19971, 15165, 14265, 11795, 11095, 7077, 6657, 5055, 4755, 3033, 2853, 2359, 2219, 1685, 1585, 1011, 951, 337, 317, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)

private lemma start_pair {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (h : Pair p q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) : Cov 630 (315*p^a*q^b) := by
  have hc := root_pair_cases hp hq h
  unfold Pair at h
  have hl : 313 ≤ p := by omega
  have hpr : p < q := by omega
  have hu : q ≤ 337 := by omega
  have hp' : p ∈ ([313,317,331,337] : List ℕ) := by simp; omega
  have hq' : q ∈ ([313,317,331,337] : List ℕ) := by simp; omega
  have hnp : ¬ p ∣ 315 * q := no_prod hp (not315 hp (by omega)) (by
    intro hd; have := (Nat.dvd_prime hq).mp hd; omega)
  have hnq : ¬ q ∣ 315 * p^a := no_prod hq (not315 hq (by omega)) (not_dvd_pow hq hp (by omega))
  rw [mul_right_comm] at hc
  have hmin : 30000000 ≤ 315*q*p := le_trans (by decide : 30000000 ≤ 315*313*313)
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 313 ≤ q)) hl)
  have hq0 := hq.pos
  have hp0 := repeat_prime (u := 630) (m := 315*q) (w := 1) hp (by omega) (by positivity) hnp
    (dvd_refl _) (pair_res hp' hq' (by omega)) (dvd_mul_of_dvd_left (by decide) _)
    (dvd_mul_of_dvd_left (dvd_mul_right 315 q) _) (by rw [pow_one]; omega)
    (by rw [pow_one]; exact hc) a ha
  rw [mul_right_comm] at hp0
  have hmin' : 30000000 ≤ 315*p^a*q := by
    rw [mul_right_comm]; exact hmin.trans (Nat.mul_le_mul_left _ (pow_ge_self hp.pos ha))
  exact repeat_prime (u := 630) (m := 315*p^a) (w := 1) hq (by omega) (by positivity) hnq
    (Nat.mul_dvd_mul_left 315 (dvd_pow_self p (by omega : a ≠ 0))) (pair_res hq' hp' (by omega))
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

set_option maxHeartbeats 2000000 in
private lemma close_pair {r x y z c i j k : ℕ} (hr : r.Prime) (hx : x.Prime) (hy : y.Prime)
    (hz : z.Prime) (hpair : Pair r x) (hxy : x+2 ≤ y) (hyz : y+2 ≤ z)
    (hc : 1 ≤ c) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hw : (315 * r ^ c * x ^ i * y ^ j * z ^ k).Weird) : False := by
  have hl : 313 ≤ r := by unfold Pair at hpair; omega
  have hrx : r < x := by unfold Pair at hpair; omega
  have h317 : 317 ≤ x := by unfold Pair at hpair; omega
  have h331 : 331 ≤ y := prime_gap hy (a := 319) (by omega) (by decide +kernel)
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
    le_trans (by decide : 30000000 ≤ 315*313*317)
      (Nat.mul_le_mul ((Nat.mul_le_mul_left _ hl).trans lb) (h317.trans lx))
  have hsig : (∑ d ∈ N.divisors, d) = 624 * sigmaPE r c * sigmaPE x i * sigmaPE y j * sigmaPE z k := by
    change (∑ d ∈ (315 * r ^ c * x ^ i * y ^ j * z ^ k).divisors, d) = _
    rw [sig_mul_pow hz nz, sig_mul_pow hy ny, sig_mul_pow hx nx, sig_mul_pow hr nr, sigma315]
  have hz6 : z < 6000 := by
    by_contra! hbad
    have h1 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 313) hl c).le
    have h2 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 317) h317 i).le
    have h3 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 331) h331 j).le
    have h4 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 6000) hbad k).le
    have hall := Nat.mul_le_mul_left 624 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4)
    let d : ℕ := (313-1)*(317-1)*(331-1)*(6000-1)
    have he : (∑ d ∈ N.divisors, d)*d ≤ 2*N*d := by
      rw [hsig]
      calc
        _ = 624 * (sigmaPE r c * (313-1) * (sigmaPE x i * (317-1)) * (sigmaPE y j * (331-1)) * (sigmaPE z k * (6000-1))) := by unfold d; ring
        _ ≤ 624 * (r^c * 313 * (x^i * 317) * (y^j * 331) * (z^k * 6000)) := hall
        _ = (624 * 313 * 317 * 331 * 6000) * (r^c * x^i * y^j * z^k) := by ring
        _ ≤ (630 * d) * (r^c * x^i * y^j * z^k) := Nat.mul_le_mul_right _ (by decide : 624 * 313 * 317 * 331 * 6000 ≤ 630 * ((313-1)*(317-1)*(331-1)*(6000-1)))
        _ = _ := by unfold N D C B A; ring
    have hle := Nat.le_of_mul_le_mul_right he (by decide : 0 < (313-1)*(317-1)*(331-1)*(6000-1))
    have hs := propsum (by omega : 0 < N)
    have ha := hw.1
    unfold Nat.Abundant at ha
    omega
  have cC : Cov 630 C := start_pair hr hx hpair hc hi
  have cD : Cov 630 D := high_lift hy (by omega) (by omega) ny dC hmin cC
  have cN : Cov 630 N := high_lift hz (by omega) hz6 nz dD (by omega) cD
  refine hw.2 (gap315 dN (by omega) ?_ ?_ hw.1 cN)
  · rw [hsig]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 624 _) _) _) _
  · have h13 : Nat.Prime 13 := by decide
    exact no_prod h13 (no_prod h13 (no_prod h13 (no_prod h13 (by decide : ¬ 13 ∣ 315)
      (not_dvd_pow h13 hr (by omega))) (not_dvd_pow h13 hx (by omega))) (not_dvd_pow h13 hy (by omega))) (not_dvd_pow h13 hz (by omega))

end High315

open High315 in
set_option maxHeartbeats 2200000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1.H1 := by
  intro covers xs ys ⟨hxs,hys,hlen⟩ hsorted
  obtain ⟨c311,c319,c317,c313⟩ := covers
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3, a⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5, b⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7, c⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨_,rfl,_,ha⟩
  rcases h5 with ⟨_,rfl,_,hb⟩
  rcases h7 with ⟨_,rfl,_,hc⟩
  have hea : a = 2 := (ha rfl).symm
  have heb : b = 1 := (hb rfl).symm
  have hec : c = 1 := (hc rfl).symm
  subst a b c
  rcases ys with _ | ⟨⟨r,e⟩, _ | ⟨⟨x,i⟩, _ | ⟨⟨y,j⟩, _ | ⟨⟨z,k⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hl,hr2,hr,hor,he,hrx,hx2,hx,hox,hi,hxy,hy2,hy,hoy,hj,hyz,hz2,hz,hoz,hk,_⟩
  intro n hn hw hdef
  have hys' (lo : ℕ) (hlo : lo ≤ x) :
      ([(x,i),(y,j),(z,k)].foldr (fun u rest cut => cut ≤ u.1 ∧ 2 < u.1 ∧ u.1.Prime ∧
        Odd u.1 ∧ 0 < u.2 ∧ rest (u.1+2)) (fun _ : ℕ => True) lo) :=
    ⟨hlo,hx2,hx,hox,hi,hxy,hy2,hy,hoy,hj,hyz,hz2,hz,hoz,hk,trivial⟩
  have hprefix : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (u : ℕ × ℕ) =>
      u.1.Prime ∧ s.1 = u.1 ∧ s.2.1 ≤ u.2 ∧ (s.2.2 = true → s.2.1 = u.2))
      [(3,2,true),(5,1,true),(7,1,true)] [(3,2),(5,1),(7,1)] :=
    .cons ⟨by decide,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨by decide,rfl,le_rfl,fun _ => rfl⟩
      (.cons ⟨by decide,rfl,le_rfl,fun _ => rfl⟩ .nil))
  by_cases hhi : 319 ≤ r
  · exact c319 [(3,2),(5,1),(7,1)] [(r,e),(x,i),(y,j),(z,k)]
      ⟨hprefix,⟨hhi,hr2,hr,hor,he,hys' _ hrx⟩,rfl⟩ hsorted hn hw hdef
  have hfull : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (u : ℕ × ℕ) =>
      u.1.Prime ∧ s.1 = u.1 ∧ s.2.1 ≤ u.2 ∧ (s.2.2 = true → s.2.1 = u.2))
      [(3,2,true),(5,1,true),(7,1,true),(r,1,false)] [(3,2),(5,1),(7,1),(r,e)] :=
    .cons ⟨by decide,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨by decide,rfl,le_rfl,fun _ => rfl⟩
      (.cons ⟨by decide,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨hr,rfl,he,by simp⟩ .nil)))
  by_cases h311 : r = 311
  · subst r
    exact c311 [(3,2),(5,1),(7,1),(311,e)] [(x,i),(y,j),(z,k)]
      ⟨hfull,hys' _ hrx,rfl⟩ hsorted hn hw hdef
  have hne : n = 315 * r^e * x^i * y^j * z^k := by
    dsimp only [n]; simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil]; ring
  by_cases hlo : r ≤ 307
  · rw [hne] at hn hw hdef
    exact High315.close hr hx hy hz hl hlo hrx hxy hyz he hi hj hk hn hdef hw
  have hR : r = 313 ∨ r = 317 := by
    have ht : ∀ p ∈ Finset.Icc 308 318, Nat.Prime p → p = 311 ∨ p = 313 ∨ p = 317 := by decide +kernel
    have := ht r (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) hr
    omega
  by_cases hq : 339 ≤ x
  · rcases hR with rfl|rfl
    · exact c313 [(3,2),(5,1),(7,1),(313,e)] [(x,i),(y,j),(z,k)]
        ⟨hfull,hys' _ hq,rfl⟩ hsorted hn hw hdef
    exact c317 [(3,2),(5,1),(7,1),(317,e)] [(x,i),(y,j),(z,k)]
      ⟨hfull,hys' _ hq,rfl⟩ hsorted hn hw hdef
  have hpq : Pair r x := by
    have ht : ∀ p ∈ Finset.Icc 315 338, Nat.Prime p → p = 317 ∨ p = 331 ∨ p = 337 := by decide +kernel
    have := ht x (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) hx
    unfold Pair
    omega
  rw [hne] at hw
  exact close_pair hr hx hy hz hpq hxy hyz he hi hj hk hw
