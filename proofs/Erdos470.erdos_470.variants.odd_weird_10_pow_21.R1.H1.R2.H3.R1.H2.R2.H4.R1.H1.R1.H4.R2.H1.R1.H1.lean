import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1

/-
First reduce the powers of 3,5,7 to the seed 315 by deficiency. Above
174 the supplied hypothesis applies. Below 175 the fourth prime lies
in [107,174]. For those primes p, the sums of subsets of the proper
divisors of 315p cover an interval with margin 3 at both ends. Lift
this interval iteratively, using the deficiency and the size bound to
control the next prime. The final excess is divisible by six.

Uses the interval and complement argument of S105 by @adammcarter, PR #242664.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)
namespace SquareSeven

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
  ∀ t, 3 ≤ t → t + 3 ≤ ∑ d ∈ N.properDivisors, d → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t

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
    (hX : ∀ t, 3 ≤ t → t + 3 ≤ ∑ d ∈ X, d → ∃ T ⊆ X, ∑ d ∈ T, d = t)
    (hres : ∀ c, c < p → ∃ R ⊆ A, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 3 ≤ t → t < 3 * p + W → ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ A, d + 6 * p ≤ p * ∑ d ∈ X, d) :
    ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d ∧
    ∀ t, 3 ≤ t → t + 3 ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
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
  have half : ∀ t, 3 ≤ t → 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    by_cases hl : t < 3 * p + W
    · exact hlow t ht1 hl
    · obtain ⟨R, hR, hRW, hRc⟩ := hres (t % p) (Nat.mod_lt _ hp)
      have hrt : ∑ d ∈ R, d ≤ t := by omega
      have hdiv : p ∣ t - ∑ d ∈ R, d := (Nat.modEq_iff_dvd' hrt).mp hRc
      obtain ⟨x, hx⟩ := hdiv
      have hx1 : 3 ≤ x := by
        have h0 : p * 3 = 3 * p := Nat.mul_comm p 3
        have : p * 3 ≤ p * x := by rw [← hx]; omega
        exact Nat.le_of_mul_le_mul_left this hp
      have hx2 : x + 3 ≤ ∑ d ∈ X, d := by
        have h1 : 2 * (p * x) ≤ 2 * t := by omega
        have h2 : p * (2 * x + 6) ≤ p * (2 * ∑ d ∈ X, d) := by nlinarith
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
    (hlow : ∀ t, 3 ≤ t → t < 3 * p + W →
      ∃ T ⊆ (m * p ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ m.divisors, d + 6 * p ≤ p * ∑ d ∈ (m * p ^ k).properDivisors, d) :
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
    (subsetSumIvs l).any (fun iv => Nat.ble iv.1 3 && Nat.ble (s - m - 3) iv.2)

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
    (∀ d ∈ R, d ∣ n) ∧ ∑ d ∈ R, d ≤ 240 ∧ (∑ d ∈ R, d) % p = c

private lemma repeat_prime {m p n w : ℕ} (hp : p.Prime) (hlo : 5 ≤ p)
    (hm : 0 < m) (hnd : ¬ p ∣ m) (hd : n ∣ m) (hres : Res p n)
    (h3 : 3 ∣ m) (h6 : 315 ∣ m * p ^ w) (hl : 3150 ≤ m * p ^ w) (hs : 315 * p ≤ m * p ^ w) (hc : Cov (m * p ^ w)) :
    ∀ k, w ≤ k → Cov (m * p ^ k)
  | 0, hk => by have hw : w = 0 := by omega
                subst w
                exact hc
  | k + 1, hk => by
    by_cases he : k + 1 = w
    · rw [he]; exact hc
    have ih := repeat_prime hp hlo hm hnd hd hres h3 h6 hl hs hc k (by omega)
    have hM : 0 < m * p ^ k := Nat.mul_pos hm (pow_pos hp.pos _)
    have hprop := large_prop (h6.trans (Nat.mul_dvd_mul_left m (pow_dvd_pow p (by omega : w ≤ k)))) hM
    have hh := hl.trans (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp.pos (by omega : w ≤ k)))
    have hbig := hs.trans (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp.pos (by omega : w ≤ k)))
    refine cov_lift hp hnd hm 240 ih ?_ ?_ ?_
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
      have haux := Nat.mul_le_mul_left (p - 5) (show 6 ≤ ∑ d ∈ (m*p^k).properDivisors, d by omega)
      rw [Nat.sub_mul, Nat.sub_mul] at haux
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
    (hM : 0 < M) (hcov : Cov M) (hbig : 2*q + 6 ≤ ∑ d ∈ M.properDivisors, d)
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
    (hM : 0 < M) (hcov : Cov M) (hlarge : 1485 ≤ M) (hbig : 2 * q + 6 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov (M * q ^ e)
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

private lemma root_test {p : ℕ} (hp : p.Prime) (hl : 107 ≤ p)
    (l : List ℕ) (h : rootChk (315*p) (624*(1+p)) l = true) : Cov (315 * p) :=
  root_ok (by omega) (sig315p hp (by omega)) l h

private lemma primes {p : ℕ} (hp : p.Prime) (hl : 107 ≤ p) (hu : p ≤ 174) :
    p ∈ ([107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173] : List ℕ) := by
  have h : ∀ p ∈ Finset.Icc 107 174, Nat.Prime p → p ∈ ([107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173] : List ℕ) := by decide +kernel
  exact h p (Finset.mem_Icc.mpr ⟨hl,hu⟩) hp

private lemma start {p a : ℕ} (hp : p.Prime) (hl : 107 ≤ p) (hu : p ≤ 174) (ha : 1 ≤ a) :
    Cov (315 * p ^ a) := by
  have hcov : Cov 315 := root_ok (by decide) sigma315 baseL.tail (by decide +kernel)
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
    · obtain ⟨R,hR,hs⟩ := hcov (c+p) (by omega) (by rw [hpi]; omega)
      exact ⟨R, fun d hd => (Nat.mem_properDivisors.mp (hR hd)).1, by omega,
        by rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt hc]⟩
  refine repeat_prime (m := 315) (w := 1) hp (by omega) (by decide) (not315 hp (by omega))
    (dvd_refl 315) hr (by decide) (dvd_mul_right 315 _) (by rw [pow_one]; omega)
    (by rw [pow_one]) ?_ a ha
  rw [pow_one]
  have h := primes hp hl hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact root_test hp hl [11235, 6741, 4815, 3745, 2247, 1605, 963, 749, 535, 321, 315, 107, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_test hp hl [11445, 6867, 4905, 3815, 2289, 1635, 981, 763, 545, 327, 315, 109, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_test hp hl [11865, 7119, 5085, 3955, 2373, 1695, 1017, 791, 565, 339, 315, 113, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_test hp hl [13335, 8001, 5715, 4445, 2667, 1905, 1143, 889, 635, 381, 315, 127, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_test hp hl [13755, 8253, 5895, 4585, 2751, 1965, 1179, 917, 655, 393, 315, 131, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_test hp hl [14385, 8631, 6165, 4795, 2877, 2055, 1233, 959, 685, 411, 315, 137, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_test hp hl [14595, 8757, 6255, 4865, 2919, 2085, 1251, 973, 695, 417, 315, 139, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_test hp hl [15645, 9387, 6705, 5215, 3129, 2235, 1341, 1043, 745, 447, 315, 149, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_test hp hl [15855, 9513, 6795, 5285, 3171, 2265, 1359, 1057, 755, 453, 315, 151, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_test hp hl [16485, 9891, 7065, 5495, 3297, 2355, 1413, 1099, 785, 471, 315, 157, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_test hp hl [17115, 10269, 7335, 5705, 3423, 2445, 1467, 1141, 815, 489, 315, 163, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_test hp hl [17535, 10521, 7515, 5845, 3507, 2505, 1503, 1169, 835, 501, 315, 167, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_test hp hl [18165, 10899, 7785, 6055, 3633, 2595, 1557, 1211, 865, 519, 315, 173, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)

private lemma prime_gap {p : ℕ} (hp : p.Prime) {a b : ℕ} (ha : a ≤ p)
    (h : ∀ n ∈ Finset.Ico a b, ¬ Nat.Prime n) : b ≤ p := by
  by_contra! hb
  exact h p (Finset.mem_Ico.mpr ⟨ha,hb⟩) hp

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

private lemma gap_two {p x : ℕ} (hp : p.Prime) (hl : 107 ≤ p) (hu : p ≤ 174) :
    624 * (1+p) * (1+x) + 6 ≠ 2 * (315 * p * x) := by
  have h := primes hp hl hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma gap_one {p : ℕ} (hp : p.Prime) (hl : 7 < p) (hd : (315*p).Deficient) : 107 ≤ p := by
  have h := propsum (by omega : 0 < 315*p)
  rw [sig315p hp hl] at h
  unfold Nat.Deficient at hd
  have h105 : 105 ≤ p := by omega
  exact prime_gap hp (a := 105) h105 (by decide)

private lemma gap_six {M : ℕ} (hm : 0 < M) (hd : 315 ∣ M) (hf : M.Deficient)
    (hs : 6 ∣ ∑ d ∈ M.divisors, d) : (∑ d ∈ M.divisors, d) + 6 ≤ 2*M := by
  have ht := propsum hm
  have hd' : 6 ∣ 2 * M := Nat.mul_dvd_mul_left 2 ((by decide : 3 ∣ 315).trans hd)
  unfold Nat.Deficient at hf
  omega

set_option maxHeartbeats 1600000 in
private lemma close {r x y z c i j k : ℕ} (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hr7 : 7 < r) (hu : r ≤ 174) (hrx : r+2 ≤ x) (hxy : x+2 ≤ y) (hyz : y+2 ≤ z)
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
  have nr := not315 hr hr7
  have nx : ¬ x ∣ B := no_prod hx (not315 hx (by omega)) (not_dvd_pow hx hr (by omega))
  have ny : ¬ y ∣ C := no_prod hy (no_prod hy (not315 hy (by omega)) (not_dvd_pow hy hr (by omega))) (not_dvd_pow hy hx (by omega))
  have nz : ¬ z ∣ D := no_prod hz (no_prod hz (no_prod hz (not315 hz (by omega)) (not_dvd_pow hz hr (by omega))) (not_dvd_pow hz hx (by omega))) (not_dvd_pow hz hy (by omega))
  have hrv : 315 * r ∣ B := Nat.mul_dvd_mul_left 315 (dvd_pow_self r (by omega : c ≠ 0))
  have hl : 107 ≤ r := gap_one hr hr7 (hdef (315*r) (Nat.mem_properDivisors.mpr ⟨hrv.trans db, by change 315*r ≤ B at lb; omega⟩))
  have cB : Cov B := start hr hl hu hc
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
    exact le_trans (by decide : 3000000 ≤ 315 * 107 ^ 2) (Nat.mul_le_mul_left 315 hpow)
  have eB : 2 * x + 6 ≤ ∑ d ∈ B.properDivisors, d ∨ (∑ d ∈ B.divisors, d) + 6*3 ≤ 2 * B := by
    by_cases h : c = 1
    · right
      change (∑ d ∈ (315*r^c).divisors, d) + 6*3 ≤ 2*(315*r^c)
      rw [h, pow_one, sig315p hr hr7]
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
        exact gap_two hr hl hu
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
  have cC : Cov C := cov_qlift hx (by omega) nx dB (by omega) cB (by omega) qB i
  have tailC : Tail C y 2 := by
    have h0 := close_tail (by omega : 0 < N) hw.1 (by omega : 9 ≤ y)
    have h1 := peel hz nz (by omega : 9 ≤ y) (by omega) (by decide) h0
    have h2 := peel hy ny (by omega : 9 ≤ y) (by omega) (by decide) h1
    exact h2
  have qC := next_prime (by omega : 30000 ≤ C) dC (by omega : 9 ≤ y) tailC eC
  have cD : Cov D := cov_qlift hy (by omega) ny dC (by omega) cC (by omega) qC j
  have tailD : Tail D z 1 := by
    have h0 := close_tail (by omega : 0 < N) hw.1 (by omega : 9 ≤ z)
    have h1 := peel hz nz (by omega : 9 ≤ z) (by omega) (by decide) h0
    exact h1
  have qD := next_prime (by omega : 30000 ≤ D) dD (by omega : 9 ≤ z) 
    tailD (Or.inr (gap_six (by omega) dD fD tD))
  have cN : Cov N := cov_qlift hz (by omega) nz dD (by omega) cD (by omega) qD k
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

private lemma excess {n : ℕ} (hn : 2205 < n) (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    {m s : ℕ} (hm : 0 < m) (hl : m ≤ 2205) (he : ∑ d ∈ m.divisors, d = s) (hb : 2*m ≤ s) : ¬ m ∣ n := by
  intro h
  have hd := hdef m (Nat.mem_properDivisors.mpr ⟨h,by omega⟩)
  unfold Nat.Deficient at hd
  have hs := propsum hm
  omega

private lemma sigma945 : ∑ d ∈ (945 : ℕ).divisors, d = 1920 := by
  rw [show 945 = 3 ^ 3 * 5 ^ 1 * 7 ^ 1 by decide, sig_mul_pow (by decide) (by decide),
    sig_mul_pow (by decide) (by decide), sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma sigma1575 : ∑ d ∈ (1575 : ℕ).divisors, d = 3224 := by
  rw [show 1575 = 3 ^ 2 * 5 ^ 2 * 7 ^ 1 by decide, sig_mul_pow (by decide) (by decide),
    sig_mul_pow (by decide) (by decide), sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma sigma2205 : ∑ d ∈ (2205 : ℕ).divisors, d = 4446 := by
  rw [show 2205 = 3 ^ 2 * 5 ^ 1 * 7 ^ 2 by decide, sig_mul_pow (by decide) (by decide),
    sig_mul_pow (by decide) (by decide), sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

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

end SquareSeven

open SquareSeven in
set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1.H1 := by
  intro cover n hn ho ha hdef h3 hc h5 he _ _ h7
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
  have hmem : 7 ∈ n.primeFactors.sort := by
    simpa using (Nat.mem_primeFactors.mpr ⟨by decide,h7,hn0⟩ : 7 ∈ n.primeFactors)
  rw [hsort] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have heq : u = 7 := by omega
  subst heq
  have e5 := (hi 5 (by simp)).2.2
  have hbig : 2205 < n := by
    have hl := Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) he)
        (pow_ge_self (by decide : 1 ≤ 5) e5)) (pow_ge_self (by decide : 1 ≤ 7) eu))
      ((by omega : 9 ≤ q).trans (pow_ge_self pq.pos eq))
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hl
      (show 1 ≤ r ^ n.factorization r from pow_pos pr.pos _))
      (show 1 ≤ s ^ n.factorization s from pow_pos ps.pos _))
      (show 1 ≤ t ^ n.factorization t from pow_pos pt.pos _)
    rw [hprod] at h
    omega
  have dvd3 (e a b : ℕ) (h1 : e ≤ n.factorization 3) (h2 : a ≤ n.factorization 5)
      (h3 : b ≤ n.factorization 7) : 3 ^ e * 5 ^ a * 7 ^ b ∣ n := by
    conv_rhs => rw [← hprod]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 h1) (pow_dvd_pow 5 h2)) (pow_dvd_pow 7 h3)) _) _) _) _
  have h3e : n.factorization 3 = 2 := by
    by_contra! h
    exact excess hbig hdef (by decide) (by decide) sigma945 (by decide) (dvd3 3 1 1 (by omega) e5 eu)
  have h5a : n.factorization 5 = 1 := by
    by_contra! h
    exact excess hbig hdef (by decide) (by decide) sigma1575 (by decide) (dvd3 2 2 1 he (by omega) eu)
  have h7b : n.factorization 7 = 1 := by
    by_contra! h
    exact excess hbig hdef (by decide) (by decide) sigma2205 (by decide) (dvd3 2 1 2 he e5 (by omega))
  rw [h3e,h5a,h7b] at hprod
  by_contra hnot
  have hw : n.Weird := ⟨ha,hnot⟩
  by_cases hcut : 175 ≤ q
  · refine cover [(3,2),(5,1),(7,1)] [(q,n.factorization q),(r,n.factorization r),
      (s,n.factorization s),(t,n.factorization t)] ?_ ?_ ?_ ?_ ?_
    · refine ⟨?_, ?_, rfl⟩
      · exact .cons ⟨by decide, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by decide, rfl, le_rfl, fun _ => rfl⟩
          (.cons ⟨by decide, rfl, le_rfl, fun _ => rfl⟩ .nil))
      · exact ⟨hcut,by omega,pq,oq,eq,by omega,by omega,pr,orr,er,by omega,by omega,ps,os,es,
          by omega,by omega,pt,ot,et,trivial⟩
    · constructor
      · intro x hx
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact (by decide : Nat.Prime 3)
        · exact (by decide : Nat.Prime 5)
        · exact (by decide : Nat.Prime 7)
        · exact pq
        · exact pr
        · exact ps
        · exact pt
      · simp only [List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons,
          List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        all_goals grind
    all_goals
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, ← mul_assoc, hprod]
      assumption
  exact close pq pr ps pt huq (by omega) (by omega) (by omega) (by omega) eq er es et
    (by change 315 * _ * _ * _ * _ = n at hprod; rw [hprod]; exact hn)
    (by change 315 * _ * _ * _ * _ = n at hprod; rw [hprod]; exact hdef)
    (by change 315 * _ * _ * _ * _ = n at hprod; rw [hprod]; exact hw)
