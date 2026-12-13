import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-
Deficiency of 3675·p forces the first prime after 7 to be at least 29.
Use all three supplied closures and work at v₇ = 2,3,4. Abundancy gives
p < 120, q < 3000. To lift through r, a small prefix must have a deficit
of at least ten by the unique quotient test. The last lift uses size,
divisibility, or a small box at v₇ = 4. This leaves only excesses 2,14,17
for the scaled inverse certificates. At v₇ = 4, p=37, a=1 their range
stops at q=105.

Uses the interval and near-perfect search of S105 by @adammcarter, PR #242664.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)
namespace Eleven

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
  ∀ t, 23 ≤ t → t + 23 ≤ ∑ d ∈ N.properDivisors, d → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t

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
    (hX : ∀ t, 23 ≤ t → t + 23 ≤ ∑ d ∈ X, d → ∃ T ⊆ X, ∑ d ∈ T, d = t)
    (hres : ∀ c, c < p → ∃ R ⊆ A, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 23 ≤ t → t < 23 * p + W → ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ A, d + 46 * p ≤ p * ∑ d ∈ X, d) :
    ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d ∧
    ∀ t, 23 ≤ t → t + 23 ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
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
  have half : ∀ t, 23 ≤ t → 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    by_cases hl : t < 23 * p + W
    · exact hlow t ht1 hl
    · obtain ⟨R, hR, hRW, hRc⟩ := hres (t % p) (Nat.mod_lt _ hp)
      have hrt : ∑ d ∈ R, d ≤ t := by omega
      have hdiv : p ∣ t - ∑ d ∈ R, d := (Nat.modEq_iff_dvd' hrt).mp hRc
      obtain ⟨x, hx⟩ := hdiv
      have hx1 : 23 ≤ x := by
        have h0 : p * 23 = 23 * p := Nat.mul_comm p 23
        have : p * 23 ≤ p * x := by rw [← hx]; omega
        exact Nat.le_of_mul_le_mul_left this hp
      have hx2 : x + 23 ≤ ∑ d ∈ X, d := by
        have h1 : 2 * (p * x) ≤ 2 * t := by omega
        have h2 : p * (2 * x + 46) ≤ p * (2 * ∑ d ∈ X, d) := by nlinarith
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
    (hlow : ∀ t, 23 ≤ t → t < 23 * p + W →
      ∃ T ⊆ (m * p ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ m.divisors, d + 46 * p ≤ p * ∑ d ∈ (m * p ^ k).properDivisors, d) :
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
    (subsetSumIvs l).any (fun iv => Nat.ble iv.1 23 && Nat.ble (s - m - 23) iv.2)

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

private def hit (ivs : List (ℕ × ℕ)) (t : ℕ) : Bool :=
  ivs.any (fun iv => Nat.ble iv.1 t && Nat.ble t iv.2)

private lemma hit_ok {l : List ℕ} (hl : nodupBool l = true) {t : ℕ}
    (h : hit (subsetSumIvs l) t = true) : ∃ R ⊆ l.toFinset, ∑ d ∈ R, d = t := by
  obtain ⟨iv,hiv,hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc
  exact validIvs_subsetSumIvs l (nodup_of_nodupBool hl) iv hiv t hc.1 hc.2

private def baseL : List ℕ := [525, 175, 105, 75, 35, 25, 21, 15, 7, 5, 3, 1]

private lemma approximate (j : ℕ) (h : j ≤ 25) :
    ∃ U ⊆ (525 : ℕ).properDivisors, (∑ d ∈ U, d) ≤ j ∧ j ≤ (∑ d ∈ U, d) + 1 := by
  have cert : ∀ i : Fin 26, (subsetSumIvs baseL.tail).any
      (fun iv => Nat.ble iv.1 iv.2 && Nat.ble iv.1 i.val && Nat.ble i.val (iv.2 + 1)) = true := by decide +kernel
  obtain ⟨iv,hiv,hl⟩ := List.any_eq_true.mp (cert ⟨j,by omega⟩)
  change (Nat.ble iv.1 iv.2 && Nat.ble iv.1 j && Nat.ble j (iv.2 + 1)) = true at hl
  simp only [Bool.and_eq_true, Nat.ble_eq] at hl
  have hv := validIvs_subsetSumIvs baseL.tail (by decide) iv hiv
  obtain ⟨U,hU,hs⟩ := hv (min j iv.2) (by omega) (by omega)
  have hsubl : ∀ d ∈ baseL.tail, 525 % d = 0 ∧ d < 525 := by decide
  refine ⟨U, ?_, by omega, by omega⟩
  intro d hd
  have hd' := hsubl d (List.mem_toFinset.mp (hU hd))
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hd'.1,hd'.2⟩

private lemma low_q {M q k t : ℕ} (hp : q.Prime) (hnd : ¬ q ∣ M) (hd : 525 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hbig : 2*q + 46 ≤ ∑ d ∈ M.properDivisors, d)
    (ht : 23 ≤ t) (ht' : t < 23*q + (23 + 2*q)) :
    ∃ U ⊆ (M * q ^ (k + 1)).properDivisors, ∑ d ∈ U, d = t := by
  let j := (t - 23) / q
  have hj : j ≤ 25 := by
    apply Nat.le_of_lt_succ
    exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
  obtain ⟨U,hU,hlo,hhi⟩ := approximate j hj
  have hsub := hU.trans (prop_mono hd hM.ne')
  have hl : q * (∑ d ∈ U, d) ≤ t - 23 :=
    (Nat.mul_le_mul_left _ hlo).trans (Nat.mul_div_le _ _)
  have hh : t - 23 < q * (j + 1) := by
    rw [Nat.mul_succ]
    have hh := Nat.mod_add_div (t - 23) q
    have hm := Nat.mod_lt (t - 23) hp.pos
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

private lemma cov_qlift {M q : ℕ} (hq : q.Prime) (hq9 : 9 ≤ q) (hnd : ¬ q ∣ M) (hd : 525 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hlarge : 525 ≤ M) (hbig : 2 * q + 46 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov (M * q ^ e)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov_qlift hq hq9 hnd hd hM hcov hlarge hbig k
    refine cov_lift hq hnd hM (23 + 2 * q) ih ?_ ?_ ?_
    · intro c hc
      have hlo : 23 < q * (23 / q + 1) := by
        rw [Nat.mul_succ]
        have := Nat.mod_add_div 23 q
        have := Nat.mod_lt 23 hq.pos
        omega
      have hhi := Nat.mul_div_le 23 q
      obtain ⟨T,hT,hs⟩ := hcov (c + q * (23 / q + 1)) (by omega) (by rw [Nat.mul_succ]; omega)
      refine ⟨T,hT.trans Nat.properDivisors_subset_divisors,by rw [Nat.mul_succ] at hs; omega,?_⟩
      rw [hs,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
    · intro t ht hlt
      exact low_q hq hnd hd hM hcov hbig ht hlt
    · have h1 := propsum_mono (d := M) (N := M * q ^ k) ⟨q ^ k, rfl⟩
        (Nat.mul_ne_zero hM.ne' (pow_pos hq.pos _).ne')
      have h2 := propsum hM
      have h3 := three_le_prop ((by decide : 3 ∣ 525).trans hd) hM
      have aux := Nat.mul_le_mul_right ((∑ d ∈ M.properDivisors, d) - 46) hq9
      rw [Nat.mul_sub, Nat.mul_sub] at aux
      have hx := Nat.mul_le_mul_left q (show 46 ≤ ∑ d ∈ M.properDivisors, d by omega)
      have hy := Nat.mul_le_mul_left q h1
      omega

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private lemma seed525 : ∑ d ∈ (525 : ℕ).divisors, d = 992 := by
  rw [show (525 : ℕ) = 3^1 * 5^2 * 7^1 by decide,
    sig_mul_pow (by decide) (by decide), sig_mul_pow (by decide) (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

/- ### Near-perfect search: semantics -/

private def NB : ℕ := 10 ^ 21

private def Ds : List ℕ := [2,14,17]

private def Sol (D : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | u, s, _, [] => s = 2 * (3 * u) + D ∧ 3 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (3 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  0 < u → s < 2 * (3 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (3 * (u * T)) + D ∧ 3 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
        _ = 2 * (3 * (u * q ^ e * T)) + D := hW
        _ = 2 * (3 * (u * (q ^ e * T))) + D := by ring
    · calc 3 * (u * (q ^ e * T)) = 3 * (u * q ^ e * T) := by ring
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

private lemma Ds_pos {D : ℕ} (hD : D ∈ Ds) : 0 < D := by
  simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false] at hD
  omega

/- abundance and size consequences at a loop position q ≤ lo -/
private lemma sol_cond {D u s lo q : ℕ} {ys : List (ℕ × ℕ)} (hD : 0 < D) (hq : 2 ≤ q) (hql : q ≤ lo)
    (h : Sol D u s lo ys) :
    2 * (3 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 3 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (3 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (3 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (3 * u) * (q - 1) ^ ys.length)
          = 2 * (3 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 3 * u * q ^ ys.length ≤ 3 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 3 * (u * T) := by ring
      _ < NB := hsz

/- the node filters are implied by a solution -/
private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ys) : Nat.gcd s (2 * (3 * u)) ∣ D := by
  obtain ⟨W,T,hW,-,-,-,-,-⟩ := sol_total D ys u s lo h
  let g := Nat.gcd s (2 * (3 * u))
  have hs : g ∣ s * W := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  rw [hW] at hs
  have hu : g ∣ 2 * (3 * (u * T)) := by
    rw [show 2 * (3 * (u * T)) = 2 * (3 * u) * T by ring]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right s (2 * (3 * u))) T
  exact (Nat.dvd_add_right hu).mp hs

/- ### Near-perfect search: checker -/

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0)

-- At a deficient prefix m, the remaining product T satisfies s | 2mT+D.
-- A negative inverse x of m modulo s pins down 2T·gcd(m,s) modulo s. We check
-- the inverse identity explicitly before discarding a branch.
private def negInv : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, 0, _ => 0
  | _ + 1, 1, b => b - 1
  | f + 1, a + 2, b => b - (b * negInv f (b % (a + 2)) (a + 2) + 1) / (a + 2)

private def resB (m s D : ℕ) : Bool :=
  let d := Nat.gcd m s
  let x := negInv 64 ((m/d) % (s/d)) (s/d)
  if Nat.beq ((m*x+d) % s) 0 then Nat.blt (m * ((D*x) % s)) (2*d*NB) else true

private lemma resB_of {m s W T D : ℕ} (he : s * W = 2 * (m * T) + D)
    (hb : m * T < NB) (hm : 0 < m) : resB m s D = true := by
  unfold resB
  let d := Nat.gcd m s
  let x := negInv 64 ((m/d) % (s/d)) (s/d)
  change (if Nat.beq ((m*x+d) % s) 0 then Nat.blt (m * ((D*x) % s)) (2*d*NB) else true) = true
  split
  · rename_i h
    obtain ⟨a,ha⟩ := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h)
    have hl : D*x + s * (2*T*a) = 2*d*T + s * (x*W) := by
      calc D*x + s * (2*T*a) = D*x + 2*T*(s*a) := by ring
           _ = 2*d*T + x*(s*W) := by rw [he,← ha]; ring
           _ = _ := by ring
    have hh := congrArg (fun t => t % s) hl
    simp only [Nat.add_mul_mod_self_left] at hh
    rw [Nat.blt_eq,hh]
    have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hm
    exact lt_of_le_of_lt (Nat.mul_le_mul_left m (Nat.mod_le _ _))
      (by rw [mul_left_comm]; exact Nat.mul_lt_mul_of_pos_left hb (by positivity))
  · rfl

private def okB (u s : ℕ) : Bool :=
  Nat.blt s (2 * (3*u)) && Ds.any (fun D => Nat.beq (D % Nat.gcd s (2 * (3*u))) 0 && resB (3*u) s D)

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
  let m := 3 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  Ds.all (lastD u s lo)

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (3 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (3 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (3 * u * pe * q ^ (k - 1)) NB then
      (if okB (u * pe) (s * se) then next (u * pe) (s * se) (q + 2) else true) &&
        eLoop k u s next q f (pe * q) (se + pe * q)
    else true

private def qLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if Nat.blt q hi && condB k u s q then
      (if wheelB q then eLoop k u s next q 80 q (1 + q) else true) && qLoop k u s hi next f (q + 2)
    else true

private def skipB (sk : List (ℕ × ℕ × ℕ × ℕ)) (k u s lo : ℕ) : Bool :=
  sk.any fun x => Nat.beq x.1 k && Nat.beq x.2.1 u && Nat.beq x.2.2.1 s && Nat.beq x.2.2.2 lo

private def chkN (sk : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | 1, u, s, lo, _ => leafB u s lo
  | k + 2, u, s, lo, hi => qLoop (k + 2) u s hi
      (fun u' s' lo' => skipB sk (k + 1) u' s' lo' || chkN sk (k + 1) u' s' lo' NB) 1000000000 lo

/- ### Near-perfect search: soundness -/

private lemma beqF {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases h' : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h') h

private lemma okB_of {D u s : ℕ} (hD : D ∈ Ds) (hd : Nat.gcd s (2 * (3 * u)) ∣ D)
    (hlt : s < 2 * (3 * u)) {lo : ℕ} {ys : List (ℕ × ℕ)}
    (hsol : Sol D u s lo ys) : okB u s = true := by
  obtain ⟨W,T,hW,hb,_⟩ := sol_total D ys _ _ _ hsol
  rw [← mul_assoc 3] at hW
  rw [← mul_assoc] at hb
  simp only [okB, Bool.and_eq_true, Nat.blt_eq]
  refine ⟨hlt,List.any_eq_true.mpr ⟨D,hD,?_⟩⟩
  simp only [Bool.and_eq_true,Nat.beq_eq]
  exact ⟨Nat.mod_eq_zero_of_dvd hd,resB_of hW hb (by omega)⟩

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

private lemma leaf_sound {u s lo hi : ℕ} (h : leafB u s lo = true) : Good 1 u s lo hi := by
  intro _ hdef D hD ys hlen _ hsol
  rcases ys with _ | ⟨⟨q, e⟩, _ | ⟨y, ys⟩⟩
  · simp at hlen
  · obtain ⟨hlo, hq, he, _, heq, hsz⟩ := hsol
    have hD' : lastD u s lo D = true := List.all_eq_true.mp h D hD
    have hD0 := Ds_pos hD
    have heq' : s * sigmaPE q e = 2 * (3 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 3 * u * q ^ e < NB := by
      calc 3 * u * q ^ e = 3 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (3 * u) - s) - 1) / (2 * (3 * u) - s)) = true then
        (s - D + (2 * (3 * u) - s) - 1) / (2 * (3 * u) - s) else lo) ≤ q := by
      split_ifs <;> omega
    have hE := lastQ_sound _ _ hD' q hq0 hw2
    exact lastE_sound (by have := hq.two_le; omega) hsz' 80 1 q (1 + q) (pow_one q).symm
      (by simp [sigmaPE]) he hE heq'
  · simp at hlen

private lemma eLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hk : 1 ≤ k')
    (hq : q.Prime) (hu : 0 < u)
    (hnext : ∀ u' s', next u' s' (q + 2) = true → Good k' u' s' (q + 2) NB) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → eLoop (k' + 1) u s next q f pe se = true →
      ∀ D ∈ Ds, ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (3 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (3 * u * q ^ j * q ^ k') NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hpos : 0 < u * q ^ j := Nat.mul_pos hu (pow_pos hq.pos _)
        have hok := okB_of hD (sol_filter hsol) hdef hsol
        have h1 := h.1
        rw [if_pos hok] at h1
        refine hnext _ _ h1 hpos hdef D hD ys hlen ?_ hsol
        intro x hx
        have hx1 := hhd x hx
        have : T ≤ 3 * (u * q ^ j * T) := by
          have hp : 0 < 3 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 3 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 3 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 3 * u * q ^ j * q ^ k' ≤ 3 * (u * q ^ e * T) := by
        calc 3 * u * q ^ j * q ^ k' ≤ 3 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 3 * (u * q ^ e * T) := by ring
      omega

private lemma qLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hk : 1 ≤ k') (hu : 0 < u)
    (hnext : ∀ q u' s', q % 2 = 1 → 11 ≤ q → next u' s' (q + 2) = true → Good k' u' s' (q + 2) NB) :
    ∀ (f q : ℕ), q % 2 = 1 → 11 ≤ q → qLoop (k' + 1) u s hi next f q = true →
      ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k' + 1 → (∀ x ∈ ys.head?, x.1 < hi) →
        Sol D u s q ys → False
  | 0, _, _, _, h => by simp [qLoop] at h
  | f + 1, q, hodd, h11, h => by
    intro D hD ys hlen hhd hsol
    simp only [qLoop] at h
    rcases ys with _ | ⟨⟨q1, e1⟩, ys⟩
    · simp at hlen
    have hlen' : ys.length = k' := by simpa using hlen
    have hhd' : q1 < hi := hhd (q1, e1) (by simp)
    by_cases hb : (Nat.blt q hi && condB (k' + 1) u s q) = true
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
      simp only [condB, Bool.and_eq_true, Nat.blt_eq]
      exact ⟨hqh, c1, c2⟩

private lemma chkN_sound (sk : List (ℕ × ℕ × ℕ × ℕ))
    (hsk : ∀ x ∈ sk, Good x.1 x.2.1 x.2.2.1 x.2.2.2 NB) :
    ∀ (k u s lo hi : ℕ), chkN sk k u s lo hi = true → lo % 2 = 1 → 11 ≤ lo → Good k u s lo hi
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

private lemma good_split {k u s lo h hi : ℕ} (h1 : Good k u s lo h) (h2 : Good k u s h hi) :
    Good k u s lo hi := by
  intro hu hdef D hD ys hlen hhd hsol
  rcases ys with _ | ⟨⟨q, e⟩, ys⟩
  · exact h1 hu hdef D hD [] hlen (by simp) hsol
  · by_cases hq : q < h
    · exact h1 hu hdef D hD _ hlen (by simpa using hq) hsol
    · exact h2 hu hdef D hD _ hlen hhd (sol_lo hsol (by omega))

private lemma sk_nil : ∀ x ∈ ([] : List (ℕ × ℕ × ℕ × ℕ)), Good x.1 x.2.1 x.2.2.1 x.2.2.2 NB := by simp

private lemma sk_cons {x : ℕ × ℕ × ℕ × ℕ} {l : List (ℕ × ℕ × ℕ × ℕ)}
    (h : Good x.1 x.2.1 x.2.2.1 x.2.2.2 NB) (t : ∀ y ∈ l, Good y.1 y.2.1 y.2.2.1 y.2.2.2 NB) :
    ∀ y ∈ x :: l, Good y.1 y.2.1 y.2.2.1 y.2.2.2 NB := List.forall_mem_cons.2 ⟨h, t⟩

private lemma good_of_okB {k u s lo hi : ℕ} (h : okB u s = false) : Good k u s lo hi := by
  intro _ hdef D hD ys _ _ hsol
  rw [okB_of hD (sol_filter hsol) hdef hsol] at h
  cases h

/- ### Coverage of proper divisors -/

private lemma small_cases {N : ℕ} (hN : 525 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 23)
    (ht0 : 0 < t) (hD : t ∉ Ds) : ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
  let L := [21,15,7,5,3,1]
  have hchk : ∀ i ∈ Finset.Ico 1 23, i ∉ Ds → hit (subsetSumIvs L) i = true := by
    unfold L; decide +kernel
  obtain ⟨T,hT,h⟩ := hit_ok (l := L) (by unfold L; decide) (hchk t (Finset.mem_Ico.mpr ⟨ht0,ht⟩) hD)
  refine ⟨T,?_,h⟩
  apply Finset.Subset.trans _ (prop_mono hN hN0)
  intro d hd
  have hs : ∀ i ∈ L, i ∣ 525 ∧ i < 525 := by unfold L; decide +kernel
  exact Nat.mem_properDivisors.mpr (hs d (List.mem_toFinset.mp (hT hd)))

private lemma sig_step {u s q e : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 3 * u)
    (hs : ∑ d ∈ (3 * u).divisors, d = s) :
    ∑ d ∈ (3 * (u * q ^ e)).divisors, d = s * sigmaPE q e := by
  rw [show 3 * (u * q ^ e) = 3 * u * q ^ e by ring, sig_mul_pow hq hnd, hs]

private lemma nd_step {q u p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (h : ¬ q ∣ 3 * u) : ¬ q ∣ 3 * (u * p ^ k) := by
  rw [show 3 * (u * p ^ k) = 3 * u * p ^ k by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · exact h h1
  · exact not_dvd_pow hq hp hne h1

private lemma mem_prop_mul {m k : ℕ} (hm : 0 < m) (hk : 2 ≤ k) : m ∈ (m * k).properDivisors := by
  rw [Nat.mem_properDivisors]
  exact ⟨dvd_mul_right m k, by nlinarith⟩

private lemma def_sig {d : ℕ} (hd0 : 0 < d) (h : d.Deficient) : ∑ x ∈ d.divisors, x < 2 * d := by
  have := propsum hd0
  unfold Nat.Deficient at h
  omega

private lemma large_prop {M : ℕ} (hd : 525 ∣ M) (hp : 0 < M) :
    8 * M ≤ 9 * ∑ d ∈ M.properDivisors, d := by
  obtain ⟨a,rfl⟩ := hd
  have ha : 0 < a := by omega
  have hsum := seed525
  have h := propsum (by decide : 0 < 525)
  rw [hsum] at h
  have hs : ∑ d ∈ (525 : ℕ).properDivisors, d = 467 := Nat.add_right_cancel
    (show (∑ d ∈ (525 : ℕ).properDivisors, d) + 525 = 467 + 525 from h)
  have hsub : (525 : ℕ).properDivisors.image (· * a) ⊆ (525*a).properDivisors := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    have hh := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul hh.1 (dvd_refl a), Nat.mul_lt_mul_of_pos_right hh.2 ha⟩
  have hle := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) hsub
  rw [Finset.sum_image (fun d _ e _ h => Nat.eq_of_mul_eq_mul_right ha h), ← Finset.sum_mul, hs] at hle
  omega

private lemma seed_sum (k : ℕ) : ∑ d ∈ (3*(25*7^k) : ℕ).divisors, d = 124*sigmaPE 7 k := by
  rw [show (3*(25*7^k) : ℕ) = 3^1 * 5^2 * 7^k by ring, sig_mul_pow (by decide) (by decide),
    sig_mul_pow (by decide) (by decide), sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma nd_zero {k : ℕ} (q : ℕ) (hq : q.Prime) (hlo : 29 ≤ q) : ¬ q ∣ 3*(25*7^k) := by
  rw [show (3*(25*7^k) : ℕ) = 3^1 * 5^2 * 7^k by ring]
  exact no_prod hq (no_prod hq (not_dvd_pow hq (by decide) (by omega))
    (not_dvd_pow hq (by decide) (by omega))) (not_dvd_pow hq (by decide) (by omega))

private lemma cov72 : Cov 3675 :=
  root_ok (by decide) (seed_sum 2) [1225, 735, 525, 245, 175, 147, 105, 75, 49, 35, 25, 21, 15, 7, 5, 3, 1] (by decide +kernel)

private lemma cov73 : Cov 25725 :=
  root_ok (by decide) (seed_sum 3) [8575, 5145, 3675, 1715, 1225, 1029, 735, 525, 343, 245, 175, 147, 105, 75, 49, 35, 25, 21, 15, 7, 5, 3, 1] (by decide +kernel)

private lemma cov74 : Cov 180075 :=
  root_ok (by decide) (seed_sum 4) [60025, 36015, 25725, 12005, 8575, 7203, 5145, 3675, 2401, 1715, 1225, 1029, 735, 525, 343, 245, 175, 147, 105, 75, 49, 35, 25, 21, 15, 7, 5, 3, 1] (by decide +kernel)

private lemma starting {k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 4) : Cov (3*(25*7^k)) := by
  interval_cases k
  · exact cov72
  · exact cov73
  · exact cov74

private def Tail (M q k : ℕ) : Prop :=
  2 * M * (q - k) < (∑ d ∈ M.divisors, d) * q

private lemma peel {M p a q k : ℕ} (hp : p.Prime) (hn : ¬ p ∣ M) (hq : 9 ≤ q) (hl : q ≤ p)
    (hk : k ≤ 4) (h : Tail (M * p ^ a) q k) : Tail M q (k+1) := by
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

private lemma early_bound {M q k b : ℕ} (hm : 0 < M)
    (hj : (∑ d ∈ M.divisors, d)*b + M ≤ 2*M*b) (ht : Tail M q k) : q < 2*b*k := by
  have hb : 0 < b := by
    by_contra! h
    have : b = 0 := by omega
    subst b
    simp at hj
    omega
  unfold Tail at ht
  rw [Nat.mul_sub] at ht
  have h := Nat.mul_lt_mul_of_pos_right ht hb
  rw [Nat.sub_mul] at h
  have h' := Nat.mul_le_mul_right q hj
  rw [Nat.add_mul] at h'
  apply Nat.lt_of_mul_lt_mul_left (a := M)
  ring_nf at h h' ⊢
  omega

private lemma unique_small {m s q b : ℕ} (hg : s+10 ≤ 2*m) (hq : 2 ≤ q) (hb : 1 ≤ b)
    (hd : s*sigmaPE q b < 2*(m*q^b)) (h : 2*(m*q^b) < s*sigmaPE q b + 10) :
    q = s / (2*m-s) + 1 := by
  let d := 2*m-s
  have h0 : d+s = 2*m := by unfold d; omega
  have h10 : 10 ≤ d := by unfold d; omega
  cases b with
  | zero => omega
  | succ a =>
    have hlo : s < d*q := by
      by_contra! hle
      have hh := Nat.mul_le_mul_right (q^a) hle
      rw [mul_assoc, ← pow_succ'] at hh
      have hi := Nat.mul_le_mul_left s (sigmaPE_ge_pow q a)
      have he := congrArg (· * q^(a+1)) h0
      simp only [Nat.add_mul,mul_assoc 2] at he
      rw [show sigmaPE q (a+1) = sigmaPE q a + q^(a+1) by rfl, Nat.mul_add] at hd
      omega
    have hhi : d*(q-1) ≤ s := by
      by_contra! hh
      have h1 := sigmaPE_mul_sub_add_one (by omega : 1 ≤ q) a
      have hm := Nat.mul_le_mul_right (sigmaPE q a) hh.le
      rw [mul_assoc d, mul_comm (q-1)] at hm
      have h2 : d * q^(a+1) = d*((q-1)*sigmaPE q a) + d := by
        rw [mul_comm (q-1), ← h1, Nat.mul_add, mul_one]
      have he := congrArg (· * q^(a+1)) h0
      simp only [Nat.add_mul,mul_assoc 2] at he
      rw [mul_comm (q-1)] at h2
      rw [show sigmaPE q (a+1) = sigmaPE q a + q^(a+1) by rfl,Nat.mul_add] at h
      omega
    have hl : q-1 ≤ s/d := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by rw [mul_comm]; exact hhi)
    have hu : s/d < q := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr (by rw [mul_comm]; exact hlo)
    change q = s / d + 1
    omega

private lemma first_ratio {k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 4) :
    124*sigmaPE 7 k *15 + 3*(25*7^k) ≤ 2*(3*(25*7^k))*15 := by
  interval_cases k <;> decide

private lemma next_ratio {p a k : ℕ} (hp : 29 ≤ p) (hk : 2 ≤ k) (hk' : k ≤ 4) :
    124*sigmaPE 7 k*sigmaPE p a *500 + 3*(25*7^k*p^a) ≤ 2*(3*(25*7^k*p^a))*500 := by
  have h := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 29) hp a
  interval_cases k <;> simp [sigmaPE] <;> omega

private lemma two_gap {p q a b k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 4)
    (hp : 29 ≤ p) (hp' : p < 120) (hq : 31 ≤ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hm : 3*(25*7^k*p^a*q^b) < 2000000000)
    (hd : 124*sigmaPE 7 k*sigmaPE p a*sigmaPE q b < 2*(3*(25*7^k*p^a*q^b))) :
    124*sigmaPE 7 k*sigmaPE p a*sigmaPE q b + 10 ≤ 2*(3*(25*7^k*p^a*q^b)) := by
  have hv := Nat.mul_le_mul_left 25 (Nat.pow_le_pow_right (by decide : 0 < 7) hk)
  have hsum : a+b ≤ 3 := by
    by_contra! h
    have hpow : 29^4 ≤ p^a*q^b := by
      refine le_trans (Nat.pow_le_pow_right (by decide : 0 < 29) (by omega : 4 ≤ a+b)) ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hp _) (Nat.pow_le_pow_left (by omega) _)
    have hm' := Nat.mul_le_mul hv hpow
    rw [← mul_assoc (25*7^k)] at hm'
    omega
  have hgap : 124*sigmaPE 7 k*sigmaPE p a + 10 ≤ 2*(3*(25*7^k*p^a)) := by
    have := next_ratio (a := a) hp hk hk'
    have := Nat.mul_le_mul hv (le_trans hp (pow_ge_self (by omega) ha))
    omega
  have check : ∀ u ∈ Finset.Icc 2 4, ∀ i ∈ Finset.Icc 1 2, ∀ j ∈ Finset.Icc 1 (3-i),
      ∀ x ∈ Finset.Icc 29 119,
      let s := 124*sigmaPE 7 u*sigmaPE x i
      let m := 3*(25*7^u*x^i)
      let t := s / (2*m-s) + 1
      s*sigmaPE t j < 2*(m*t^j) → s*sigmaPE t j + 10 ≤ 2*(m*t^j) := by decide +kernel
  rw [← mul_assoc 3] at hd ⊢
  by_contra! hh
  have hu := unique_small hgap (by omega : 2 ≤ q) hb hd hh
  have h := check k (Finset.mem_Icc.mpr (by omega)) a (Finset.mem_Icc.mpr (by omega))
    b (Finset.mem_Icc.mpr (by omega)) p (Finset.mem_Icc.mpr (by omega))
  dsimp only at h
  rw [← hu] at h
  exact hh.not_ge (h hd)

private lemma fourth_gap {p q r a b c : ℕ} (hp : 29 ≤ p) (hpq : p+2 ≤ q) (hqr : q+2 ≤ r)
    (hpp : p.Prime) (hqp : q.Prime) (hrp : r.Prime)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hm : 3*(60025*p^a*q^b*r^c) < 50000000000)
    (hd : 347324*sigmaPE p a*sigmaPE q b*sigmaPE r c < 2*(3*(60025*p^a*q^b*r^c))) :
    347324*sigmaPE p a*sigmaPE q b*sigmaPE r c + 6 ≤ 2*(3*(60025*p^a*q^b*r^c)) := by
  have hsum : a+b+c ≤ 3 := by
    by_contra! h
    have hpow : 29^4 ≤ p^a*q^b*r^c := by
      refine le_trans (Nat.pow_le_pow_right (by decide : 0 < 29) (by omega : 4 ≤ a+b+c)) ?_
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hp _) (Nat.pow_le_pow_left (by omega) _))
        (Nat.pow_le_pow_left (by omega) _)
    simp only [mul_assoc] at hm hpow
    omega
  obtain ⟨rfl,rfl,rfl⟩ : a = 1 ∧ b = 1 ∧ c = 1 := by omega
  simp only [pow_one] at hm
  have h1 : p < 66 := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 60025 h)
      (by omega : 66 ≤ q)) (by omega : 66 ≤ r)
    omega
  have h2 : q < 100 := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 60025 hp) h) (by omega : 100 ≤ r)
    omega
  have h3 : r < 310 := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 60025 hp) (by omega : 31 ≤ q)) h
    omega
  have check : ∀ x ∈ (Finset.Icc 29 65).filter Nat.Prime, ∀ y ∈ (Finset.Icc 31 99).filter Nat.Prime,
      ∀ z ∈ (Finset.Icc 33 309).filter Nat.Prime,
      let s := 347324*sigmaPE x 1*sigmaPE y 1*sigmaPE z 1
      let m := 3*(60025*x^1*y^1*z^1)
      s < 2*m → s + 6 ≤ 2*m := by decide +kernel
  exact check p (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),hpp⟩)
    q (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),hqp⟩)
    r (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),hrp⟩) hd

private lemma final_gap {k p q r a b c : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 4)
    (hp : 29 ≤ p) (hpq : p+2 ≤ q) (hqr : q+2 ≤ r)
    (hpp : p.Prime) (hqp : q.Prime) (hrp : r.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hm : 3*(25*7^k*p^a*q^b*r^c) < 50000000000)
    (hd : 124*sigmaPE 7 k*sigmaPE p a*sigmaPE q b*sigmaPE r c < 2*(3*(25*7^k*p^a*q^b*r^c))) :
    124*sigmaPE 7 k*sigmaPE p a*sigmaPE q b*sigmaPE r c + 6 ≤ 2*(3*(25*7^k*p^a*q^b*r^c)) := by
  interval_cases k
  · have h6 : 6 ∣ 124*sigmaPE 7 2*sigmaPE p a*sigmaPE q b*sigmaPE r c :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _
    have h6' : 6 ∣ 2*(3*(25*7^2*p^a*q^b*r^c)) := by rw [← mul_assoc 2]; exact dvd_mul_right 6 _
    omega
  · have h10 : 10 ∣ 124*sigmaPE 7 3*sigmaPE p a*sigmaPE q b*sigmaPE r c :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _
    have h10' : 10 ∣ 2*(3*(25*7^3*p^a*q^b*r^c)) := by
      simp only [← mul_assoc]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _
    omega
  · exact fourth_gap hp hpq hqr hpp hqp hrp ha hb hc hm hd

private lemma middle {M q r a b : ℕ} (hd : 525 ∣ M) (hm : 2000 ≤ M)
    (hg : M < 2000000000 → (∑ d ∈ M.divisors, d) + 10 ≤ 2*M)
    (ht : Tail M q 2) (he : q ≤ q^a) (hf : q ≤ r^b) (hn : M*q^a*r^b < NB) :
    2*q + 46 ≤ ∑ d ∈ M.properDivisors, d := by
  have hs := large_prop hd (by omega)
  by_cases hlarge : 2000000000 ≤ M
  · have hb : q < 1000000 := by
      by_contra! hν
      have h := Nat.mul_le_mul (Nat.mul_le_mul hlarge (le_trans hν he)) (le_trans hν hf)
      unfold NB at hn
      omega
    omega
  have hgap := hg (by omega)
  have h := Nat.mul_le_mul_right q hgap
  rw [Nat.add_mul] at h
  unfold Tail at ht
  rw [Nat.mul_sub] at ht
  omega

private lemma last_bound {M q e : ℕ} (hd : 525 ∣ M) (hm : 2000 ≤ M) (he : q ≤ q^e)
    (hg : M < 50000000000 → (∑ d ∈ M.divisors, d) + 6 ≤ 2*M)
    (ht : Tail M q 1) (hn : M*q^e < NB) :
    2*q + 46 ≤ ∑ d ∈ M.properDivisors, d := by
  have hp : 0 < M := by omega
  have hs := large_prop hd hp
  by_cases hlarge : 50000000000 ≤ M
  · have h := Nat.mul_le_mul hlarge he
    unfold NB at hn
    omega
  have hgap := hg (by omega)
  have h := Nat.mul_le_mul_right q hgap
  rw [Nat.add_mul] at h
  unfold Tail at ht
  rw [Nat.mul_sub] at ht
  omega

private theorem near0 : Good 4 1225 7068 29 NB :=
  (chkN_sound [] sk_nil 4 1225 7068 29 NB (by decide +kernel) rfl (by decide))

private theorem near1 : Good 4 8575 49600 29 NB :=
  (chkN_sound [] sk_nil 4 8575 49600 29 NB (by decide +kernel) rfl (by decide))

private theorem near2 : Good 3 1740725 10419720 31 NB :=
  (good_split (chkN_sound [] sk_nil 3 1740725 10419720 31 871 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1740725 10419720 871 NB (by decide +kernel) rfl (by decide)))

private theorem near3 : Good 2 42454542025 254721169768 843 NB :=
  (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 843 1683 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 1683 2523 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 2523 3363 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 3363 4203 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 4203 5043 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 5043 5883 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 5883 6723 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 6723 7563 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 7563 8403 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 8403 9243 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 9243 10083 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 10083 10923 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 10923 11763 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 11763 12603 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 12603 13443 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 13443 14283 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 14283 15123 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 15123 15963 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 15963 16803 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 16803 17643 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 17643 18483 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 18483 19323 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 19323 20163 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 20163 21003 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 21003 21843 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 21843 22683 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 22683 23523 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 23523 24363 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 24363 25203 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 25203 26043 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 26043 26883 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 26883 27723 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 27723 28563 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 28563 29403 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 29403 30243 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 30243 31083 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 31083 31923 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 31923 32763 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 32763 33603 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 33603 34443 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 34443 35283 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 35283 36123 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 36123 36963 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 36963 37803 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 37803 38643 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 38643 39483 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 39483 40323 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 40323 41163 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 41163 42003 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 42003 42843 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 42843 43683 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 43683 44523 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 44523 45363 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 45363 46203 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 46203 47043 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 47043 47883 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 47883 48723 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 48723 49563 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 49563 50403 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 50403 51243 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 51243 52083 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 52083 52923 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 52923 53763 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 53763 54603 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 54603 55443 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 55443 56283 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 56283 57123 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 57123 57963 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 57963 58803 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 58803 59643 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 59643 60483 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 60483 61323 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 61323 62163 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 62163 63003 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 63003 63843 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 63843 64683 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 64683 65523 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 65523 66363 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 66363 67203 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 67203 68043 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 68043 68883 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 68883 69723 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 69723 70563 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 70563 71403 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 71403 72243 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 72243 73083 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 73083 73923 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 73923 74763 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 74763 75603 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 75603 76443 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 76443 77283 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 77283 78123 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 78123 78963 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 78963 79803 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 79803 80643 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 80643 81483 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 81483 82323 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42454542025 254721169768 82323 83163 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 42454542025 254721169768 83163 NB (by decide +kernel) rfl (by decide))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem near4 : Good 2 52146898825 312804856936 1035 NB :=
  (good_split (chkN_sound [] sk_nil 2 52146898825 312804856936 1035 1875 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 52146898825 312804856936 1875 2715 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 52146898825 312804856936 2715 3555 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 52146898825 312804856936 3555 4395 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 52146898825 312804856936 4395 5235 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 52146898825 312804856936 5235 6075 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 52146898825 312804856936 6075 6915 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 52146898825 312804856936 6915 7755 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 52146898825 312804856936 7755 NB (by decide +kernel) rfl (by decide))))))))))

private theorem near5 : Good 2 61233483325 367258313656 1215 NB :=
  (good_split (chkN_sound [] sk_nil 2 61233483325 367258313656 1215 2055 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 61233483325 367258313656 2055 2895 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 61233483325 367258313656 2895 3735 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 61233483325 367258313656 3735 4575 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 61233483325 367258313656 4575 NB (by decide +kernel) rfl (by decide))))))

private theorem near6 : Good 2 65171003275 390854811568 1293 NB :=
  (good_split (chkN_sound [] sk_nil 2 65171003275 390854811568 1293 2133 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 65171003275 390854811568 2133 2973 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 65171003275 390854811568 2973 3813 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 65171003275 390854811568 3813 NB (by decide +kernel) rfl (by decide)))))

private theorem near7 : Good 2 68502750925 410821079032 1359 NB :=
  (good_split (chkN_sound [] sk_nil 2 68502750925 410821079032 1359 2199 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 68502750925 410821079032 2199 3039 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 68502750925 410821079032 3039 3879 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 68502750925 410821079032 3879 NB (by decide +kernel) rfl (by decide)))))

private theorem near8 : Good 2 72743157025 436232692168 1443 NB :=
  (good_split (chkN_sound [] sk_nil 2 72743157025 436232692168 1443 2283 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 72743157025 436232692168 2283 3123 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 72743157025 436232692168 3123 NB (by decide +kernel) rfl (by decide))))

private theorem near9 : Good 2 73046043175 438047807392 1449 NB :=
  (good_split (chkN_sound [] sk_nil 2 73046043175 438047807392 1449 2289 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 73046043175 438047807392 2289 3129 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 73046043175 438047807392 3129 NB (by decide +kernel) rfl (by decide))))

private theorem near10 : Good 2 83949944575 503391955456 1665 NB :=
  (good_split (chkN_sound [] sk_nil 2 83949944575 503391955456 1665 2505 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 83949944575 503391955456 2505 NB (by decide +kernel) rfl (by decide)))

private theorem near11 : Good 2 86675919925 519727992472 1719 NB :=
  (good_split (chkN_sound [] sk_nil 2 86675919925 519727992472 1719 2559 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 86675919925 519727992472 2559 NB (by decide +kernel) rfl (by decide)))

private theorem near12 : Good 2 86978806075 521543107696 1725 NB :=
  (good_split (chkN_sound [] sk_nil 2 86978806075 521543107696 1725 2565 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 86978806075 521543107696 2565 NB (by decide +kernel) rfl (by decide)))

private theorem near13 : Good 2 96065390575 575996564416 1905 NB :=
  (good_split (chkN_sound [] sk_nil 2 96065390575 575996564416 1905 2745 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 96065390575 575996564416 2745 NB (by decide +kernel) rfl (by decide)))

private theorem near14 : Good 3 50481025 302519204 31 NB :=
  (good_split (chkN_sound [(2, 42454542025, 254721169768, 843)] (sk_cons near3 sk_nil) 3 50481025 302519204 31 871 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 52146898825, 312804856936, 1035), (2, 61233483325, 367258313656, 1215), (2, 65171003275, 390854811568, 1293), (2, 68502750925, 410821079032, 1359), (2, 72743157025, 436232692168, 1443), (2, 73046043175, 438047807392, 1449), (2, 83949944575, 503391955456, 1665)] (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 (sk_cons near10 sk_nil))))))) 3 50481025 302519204 871 1711 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 86675919925, 519727992472, 1719), (2, 86978806075, 521543107696, 1725), (2, 96065390575, 575996564416, 1905)] (sk_cons near11 (sk_cons near12 (sk_cons near13 sk_nil))) 3 50481025 302519204 1711 NB (by decide +kernel) rfl (by decide))))

private theorem near15 : Good 3 1463949725 8773404240 31 NB :=
  (good_split (chkN_sound [] sk_nil 3 1463949725 8773404240 31 871 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 1463949725 8773404240 871 1711 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 1463949725 8773404240 1711 2551 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1463949725 8773404240 2551 NB (by decide +kernel) rfl (by decide)))))

private theorem near16 : Good 3 42454542025 254429070284 31 NB :=
  (good_split (chkN_sound [] sk_nil 3 42454542025 254429070284 31 871 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 42454542025 254429070284 871 1711 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 42454542025 254429070284 1711 NB (by decide +kernel) rfl (by decide))))

private theorem near17 : Good 3 1231181718725 7378443385560 31 NB :=
  (chkN_sound [] sk_nil 3 1231181718725 7378443385560 31 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 3 35704269843025 213974858528564 31 NB :=
  (chkN_sound [] sk_nil 3 35704269843025 213974858528564 31 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 3 1035423825447725 6205270897675680 31 NB :=
  (chkN_sound [] sk_nil 3 1035423825447725 6205270897675680 31 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 3 1860775 11114368 33 NB :=
  (chkN_sound [] sk_nil 3 1860775 11114368 33 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 3 57684025 344892732 33 NB :=
  (chkN_sound [] sk_nil 3 57684025 344892732 33 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 3 1788204775 10692022016 33 NB :=
  (chkN_sound [] sk_nil 3 1788204775 10692022016 33 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 3 55434348025 331453029820 33 NB :=
  (chkN_sound [] sk_nil 3 55434348025 331453029820 33 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 3 1718464788775 10275044271744 33 NB :=
  (chkN_sound [] sk_nil 3 1718464788775 10275044271744 33 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 3 53272408452025 318526372771388 33 NB :=
  (chkN_sound [] sk_nil 3 53272408452025 318526372771388 33 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 3 1651444662012775 9874317556260352 33 NB :=
  (chkN_sound [] sk_nil 3 1651444662012775 9874317556260352 33 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 3 82174225 488684868 39 NB :=
  (chkN_sound [] sk_nil 3 82174225 488684868 39 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 3 3040446325 18081687440 39 NB :=
  (chkN_sound [] sk_nil 3 3040446325 18081687440 39 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 3 112496514025 669022782604 39 NB :=
  (chkN_sound [] sk_nil 3 112496514025 669022782604 39 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 3 4162371018925 24753843303672 39 NB :=
  (chkN_sound [] sk_nil 3 4162371018925 24753843303672 39 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 3 154007727700225 915892202583188 39 NB :=
  (chkN_sound [] sk_nil 3 154007727700225 915892202583188 39 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 3 5698285924908325 33888011495925280 39 NB :=
  (chkN_sound [] sk_nil 3 5698285924908325 33888011495925280 39 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 3 2461025 14587608 43 NB :=
  (chkN_sound [] sk_nil 3 2461025 14587608 43 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 2 10392908575 62237682208 105 NB :=
  (good_split (chkN_sound [] sk_nil 2 10392908575 62237682208 105 945 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10392908575 62237682208 945 NB (by decide +kernel) rfl (by decide)))

private theorem near35 : Good 2 12209145025 73009588744 123 NB :=
  (chkN_sound [] sk_nil 2 12209145025 73009588744 123 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 3 100902025 598439252 43 NB :=
  (chkN_sound [(2, 10392908575, 62237682208, 105), (2, 12209145025, 73009588744, 123)] (sk_cons near34 (sk_cons near35 sk_nil)) 3 100902025 598439252 43 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 3 4136983025 24536356656 43 NB :=
  (chkN_sound [] sk_nil 3 4136983025 24536356656 43 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 3 169616304025 1005990970220 43 NB :=
  (chkN_sound [] sk_nil 3 169616304025 1005990970220 43 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 3 6954268465025 41245630126344 43 NB :=
  (chkN_sound [] sk_nil 3 6954268465025 41245630126344 43 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 3 285125007066025 1691070835527428 43 NB :=
  (chkN_sound [] sk_nil 3 285125007066025 1691070835527428 43 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 3 11690125289707025 69333904256971872 43 NB :=
  (chkN_sound [] sk_nil 3 11690125289707025 69333904256971872 43 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 2 265850725 1589354624 105 NB :=
  (chkN_sound [] sk_nil 2 265850725 1589354624 105 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 389742325 2322902912 153 NB :=
  (chkN_sound [] sk_nil 2 389742325 2322902912 153 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 405228775 2414596448 159 NB :=
  (chkN_sound [] sk_nil 2 405228775 2414596448 159 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 2 420715225 2506289984 165 NB :=
  (chkN_sound [] sk_nil 2 420715225 2506289984 165 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 2 467174575 2781370592 183 NB :=
  (chkN_sound [] sk_nil 2 467174575 2781370592 183 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 2 498147475 2964757664 195 NB :=
  (chkN_sound [] sk_nil 2 498147475 2964757664 195 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 2 544606825 3239838272 213 NB :=
  (chkN_sound [] sk_nil 2 544606825 3239838272 213 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 2 575579725 3423225344 225 NB :=
  (chkN_sound [] sk_nil 2 575579725 3423225344 225 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 3 2581075 15282256 45 NB :=
  (good_split (chkN_sound [(2, 265850725, 1589354624, 105), (2, 389742325, 2322902912, 153), (2, 405228775, 2414596448, 159), (2, 420715225, 2506289984, 165), (2, 467174575, 2781370592, 183), (2, 498147475, 2964757664, 195), (2, 544606825, 3239838272, 213), (2, 575579725, 3423225344, 225)] (sk_cons near42 (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 (sk_cons near47 (sk_cons near48 (sk_cons near49 sk_nil)))))))) 3 2581075 15282256 45 225 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2581075 15282256 225 NB (by decide +kernel) rfl (by decide)))

private theorem near51 : Good 3 110986225 657484332 45 NB :=
  (chkN_sound [] sk_nil 3 110986225 657484332 45 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 3 4772407675 28272173600 45 NB :=
  (chkN_sound [] sk_nil 3 4772407675 28272173600 45 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 3 205213530025 1215703812124 45 NB :=
  (chkN_sound [] sk_nil 3 205213530025 1215703812124 45 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 3 8824181791075 52275264268656 45 NB :=
  (chkN_sound [] sk_nil 3 8824181791075 52275264268656 45 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 3 379439817016225 2247836363899532 45 NB :=
  (chkN_sound [] sk_nil 3 379439817016225 2247836363899532 45 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 3 16315912131697675 96656963648027200 45 NB :=
  (chkN_sound [] sk_nil 3 16315912131697675 96656963648027200 45 NB (by decide +kernel) rfl (by decide))

private theorem nearLo : Good 3 2220925 13198312 39 105 :=
  chkN_sound [] sk_nil
    3 2220925 13198312 39 105 (by decide +kernel) rfl (by decide)

private lemma force_cut {k p q r t a b c d : ℕ} (hk : 2 ≤ k) (hp : p.Prime) (hp0 : 19 ≤ p)
    (ha : 1 ≤ a) (hq : 2 ≤ q) (hb : 1 ≤ b) (hr : 2 ≤ r) (hc : 1 ≤ c) (ht : 2 ≤ t) (hd : 1 ≤ d)
    (hdef : ∀ x ∈ (3*(25*7^k*p^a*q^b*r^c*t^d)).properDivisors, x.Deficient) : 29 ≤ p := by
  have hsub : 3675*p ∣ 3*(25*7^k*p^a) := by
    rw [← mul_assoc 3, ← mul_assoc 3]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 75 (pow_dvd_pow 7 hk))
      (dvd_pow_self p (by omega : a ≠ 0))
  have hm : 3675*p ∈ (3*(25*7^k*p^a*q^b*r^c*t^d)).properDivisors := by
    rw [show 3*(25*7^k*p^a*q^b*r^c*t^d) = (3*(25*7^k*p^a))*(q^b*r^c*t^d) by ring]
    have hu : 2 ≤ q^b*r^c*t^d := le_trans (by decide : 2 ≤ 2*2*2)
      (Nat.mul_le_mul (Nat.mul_le_mul (le_trans hq (pow_ge_self (by omega) hb))
        (le_trans hr (pow_ge_self (by omega) hc))) (le_trans ht (pow_ge_self (by omega) hd)))
    exact Nat.mem_properDivisors.mpr
      ⟨dvd_mul_of_dvd_left hsub _, lt_of_le_of_lt (Nat.le_of_dvd (by positivity) hsub)
        (by nlinarith [show 0 < 3*(25*7^k*p^a) by positivity])⟩
  have h := def_sig (Nat.mul_pos (by decide : 0 < 3675) hp.pos) (hdef _ hm)
  have hnd : ¬ p ∣ 3675 := by
    rw [show 3675 = 3^1*5^2*7^2 by decide]
    exact no_prod hp (no_prod hp (not_dvd_pow hp (by decide) (by omega))
      (not_dvd_pow hp (by decide) (by omega))) (not_dvd_pow hp (by decide) (by omega))
  have hS : ∑ d ∈ (3675 : ℕ).divisors, d = 7068 := seed_sum 2
  rw [show 3675*p = 3675*p^1 by simp, sig_mul_pow hp hnd, hS] at h
  change 7068 * sigmaPE p 1 < 2*(3675*p^1) at h
  simp [sigmaPE] at h
  by_contra! hh
  interval_cases p <;> first | omega | exact absurd hp (by decide)

private lemma search_root {k p q r t a b c d : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 4)
    (hp : p.Prime) (hp29 : 29 ≤ p) (hp45 : k = 4 → p < 45)
    (hcut : k = 4 → p = 37 → a = 1 → q < 105)
    (hpq : p+2 ≤ q) (hqr : q+2 ≤ r) (hrt : r+2 ≤ t)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hn : 3 * (25*7^k*p^a*q^b*r^c*t^d) < NB) :
    Good 4 (25*7^k) (124*sigmaPE 7 k) 29 NB ∨ ∃ hi, Good 3 (25*7^k*p^a)
      (124*sigmaPE 7 k*sigmaPE p a) (p+2) hi ∧ (hi = NB ∨ q < hi) := by
  interval_cases k
  · exact Or.inl near0
  · exact Or.inl near1
  right
  have hm : a ≤ 7 := by
    by_contra! h
    have hpow := le_trans (Nat.pow_le_pow_left hp29 8)
      (Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 8 ≤ a))
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left (25*7^4) hpow)
      (le_trans (by omega : 31 ≤ q) (pow_ge_self (by omega) hb))
    have h2 := Nat.mul_le_mul h1 (le_trans (by omega : 33 ≤ r) (pow_ge_self (by omega) hc))
    have h3 := Nat.mul_le_mul h2 (le_trans (by omega : 35 ≤ t) (pow_ge_self (by omega) hd))
    unfold NB at hn
    omega
  have hps : p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 := by
    have := hp45 rfl
    interval_cases p <;> first | exact absurd hp (by decide) | decide
  rcases hps with rfl | rfl | rfl | rfl | rfl <;> interval_cases a
  · exact ⟨NB, near2, Or.inl rfl⟩
  · exact ⟨NB, near14, Or.inl rfl⟩
  · exact ⟨NB, near15, Or.inl rfl⟩
  · exact ⟨NB, near16, Or.inl rfl⟩
  · exact ⟨NB, near17, Or.inl rfl⟩
  · exact ⟨NB, near18, Or.inl rfl⟩
  · exact ⟨NB, near19, Or.inl rfl⟩
  · exact ⟨NB, near20, Or.inl rfl⟩
  · exact ⟨NB, near21, Or.inl rfl⟩
  · exact ⟨NB, near22, Or.inl rfl⟩
  · exact ⟨NB, near23, Or.inl rfl⟩
  · exact ⟨NB, near24, Or.inl rfl⟩
  · exact ⟨NB, near25, Or.inl rfl⟩
  · exact ⟨NB, near26, Or.inl rfl⟩
  · exact ⟨105, nearLo, Or.inr (hcut rfl rfl rfl)⟩
  · exact ⟨NB, near27, Or.inl rfl⟩
  · exact ⟨NB, near28, Or.inl rfl⟩
  · exact ⟨NB, near29, Or.inl rfl⟩
  · exact ⟨NB, near30, Or.inl rfl⟩
  · exact ⟨NB, near31, Or.inl rfl⟩
  · exact ⟨NB, near32, Or.inl rfl⟩
  · exact ⟨NB, near33, Or.inl rfl⟩
  · exact ⟨NB, near36, Or.inl rfl⟩
  · exact ⟨NB, near37, Or.inl rfl⟩
  · exact ⟨NB, near38, Or.inl rfl⟩
  · exact ⟨NB, near39, Or.inl rfl⟩
  · exact ⟨NB, near40, Or.inl rfl⟩
  · exact ⟨NB, near41, Or.inl rfl⟩
  · exact ⟨NB, near50, Or.inl rfl⟩
  · exact ⟨NB, near51, Or.inl rfl⟩
  · exact ⟨NB, near52, Or.inl rfl⟩
  · exact ⟨NB, near53, Or.inl rfl⟩
  · exact ⟨NB, near54, Or.inl rfl⟩
  · exact ⟨NB, near55, Or.inl rfl⟩
  · exact ⟨NB, near56, Or.inl rfl⟩

private lemma core_gen {u0 S0 q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hu0 : 1225 ≤ u0) (hS0 : ∑ d ∈ (3 * u0).divisors, d = S0)
    (hcov0 : Cov (3 * u0)) (h525 : 525 ∣ 3 * u0)
    (hfst : S0*15 + 3*u0 ≤ 2*(3*u0)*15)
    (hsnd : S0*sigmaPE q1 e1 *500 + 3*(u0*q1^e1) ≤ 2*(3*(u0*q1^e1))*500)
    (htwo : q1 < 120 → 3*(u0*q1^e1*q2^e2) < 2000000000 →
      S0*sigmaPE q1 e1*sigmaPE q2 e2 < 2*(3*(u0*q1^e1*q2^e2)) →
      S0*sigmaPE q1 e1*sigmaPE q2 e2 + 10 ≤ 2*(3*(u0*q1^e1*q2^e2)))
    (hgap : 3*(u0*q1^e1*q2^e2*q3^e3) < 50000000000 →
      S0*sigmaPE q1 e1*sigmaPE q2 e2*sigmaPE q3 e3 < 2*(3*(u0*q1^e1*q2^e2*q3^e3)) →
      S0*sigmaPE q1 e1*sigmaPE q2 e2*sigmaPE q3 e3 + 6 ≤ 2*(3*(u0*q1^e1*q2^e2*q3^e3)))
    (nd0 : ∀ q, q.Prime → 29 ≤ q → ¬ q ∣ 3 * u0)
    (hroot : Good 4 u0 S0 29 NB ∨ ∃ hi, Good 3 (u0*q1^e1) (S0*sigmaPE q1 e1) (q1+2) hi ∧
      (hi = NB ∨ q2 < hi))
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : 29 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have g1 := pow_ge_self hq1.one_lt.le he1
  have g2 := pow_ge_self hq2.one_lt.le he2
  have g3 := pow_ge_self hq3.one_lt.le he3
  have g4 := pow_ge_self hq4.one_lt.le he4
  have nd2 : ¬ q2 ∣ 3 * (u0 * q1 ^ e1) := nd_step hq2 hq1 (by omega) (nd0 q2 hq2 (by omega))
  have nd3 : ¬ q3 ∣ 3 * (u0 * q1 ^ e1 * q2 ^ e2) :=
    nd_step hq3 hq2 (by omega) (nd_step hq3 hq1 (by omega) (nd0 q3 hq3 (by omega)))
  have nd4 : ¬ q4 ∣ 3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
    nd_step hq4 hq3 (by omega) (nd_step hq4 hq2 (by omega)
      (nd_step hq4 hq1 (by omega) (nd0 q4 hq4 (by omega))))
  have hS1 := sig_step (e := e1) hq1 (nd0 q1 hq1 hlo) hS0
  have hS2 := sig_step (e := e2) hq2 nd2 hS1
  have hS3 := sig_step (e := e3) hq3 nd3 hS2
  have hS4 := sig_step (e := e4) hq4 nd4 hS3
  have hb1 : 1225 * 29 ≤ u0 * q1 ^ e1 := Nat.mul_le_mul hu0 (le_trans hlo g1)
  have hb2 : 1225 * 29 * 31 ≤ u0 * q1 ^ e1 * q2 ^ e2 :=
    Nat.mul_le_mul hb1 (le_trans (by omega) g2)
  have hb3 : 1225 * 29 * 31 * 33 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    Nat.mul_le_mul hb2 (le_trans (by omega) g3)
  have hb4 : 1225 * 29 * 31 * 33 * 35 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
    Nat.mul_le_mul hb3 (le_trans (by omega) g4)
  have hp1 : 2 ≤ q1 ^ e1 := le_trans hq1.two_le g1
  have hp2 : 2 ≤ q2 ^ e2 := le_trans hq2.two_le g2
  have hp3 : 2 ≤ q3 ^ e3 := le_trans hq3.two_le g3
  have hp4 : 2 ≤ q4 ^ e4 := le_trans hq4.two_le g4
  have hdvd1 : 3 * u0 ∣ 3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
    ⟨q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by ring⟩
  have m0 : 3 * u0 ∈ (3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      3 * u0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))) by ring]
    exact mem_prop_mul (by omega) (le_trans hp1 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m1 : 3 * (u0 * q1 ^ e1) ∈
      (3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      3 * (u0 * q1 ^ e1) * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)) by ring]
    exact mem_prop_mul (by omega) (le_trans hp2 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m2 : 3 * (u0 * q1 ^ e1 * q2 ^ e2) ∈
      (3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      3 * (u0 * q1 ^ e1 * q2 ^ e2) * (q3 ^ e3 * q4 ^ e4) by ring]
    exact mem_prop_mul (by omega) (le_trans hp3 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m3 : 3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ∈
      (3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 by ring]
    exact mem_prop_mul (by omega) hp4
  have hd0 := def_sig (by omega) (hdef _ m0)
  have hd1 := def_sig (by omega) (hdef _ m1)
  have hd2 := def_sig (by omega) (hdef _ m2)
  have hd3 := def_sig (by omega) (hdef _ m3)
  rw [hS0] at hd0
  rw [hS1] at hd1
  rw [hS2] at hd2
  rw [hS3] at hd3
  have hP0 := propsum (N := 3 * u0) (by omega)
  have hP1 := propsum (N := 3 * (u0 * q1 ^ e1)) (by omega)
  have hP2 := propsum (N := 3 * (u0 * q1 ^ e1 * q2 ^ e2)) (by omega)
  have hP3 := propsum (N := 3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by omega)
  have hP4 := propsum (N := 3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by omega)
  rw [hS0] at hP0
  rw [hS1] at hP1
  rw [hS2] at hP2
  rw [hS3] at hP3
  rw [hS4] at hP4
  have hAb0 := hW.1
  unfold Nat.Abundant at hAb0
  have hAb : 2 * (3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) <
      S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
  have finish : ∀ T ⊆ (3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      ∑ d ∈ T, d = S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
        2 * (3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) → False := by
    intro T hT hs
    exact hW.2 (pseudoperfect_of_complement (by omega) (by rw [hS4]; exact hAb) hT (by rw [hS4]; exact hs))
  have hq1N : q1 < NB := by
    have : q1 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by
      calc q1 ≤ u0 * q1 ^ e1 := le_trans g1 (Nat.le_mul_of_pos_left _ (by omega))
        _ ≤ u0 * q1 ^ e1 * q2 ^ e2 := Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := Nat.le_mul_of_pos_right _ (by omega)
    omega
  by_cases hDs : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) ∈ Ds
  · rcases hroot with hroot | ⟨hi, hroot, hhi⟩
    · refine hroot (by omega) hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl ?_
        ⟨hlo, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
          fun _ => hd3, by omega, hq4, he4, fun h => absurd rfl h, by omega, hn⟩
      intro x hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      subst hx
      exact hq1N
    · refine hroot (by omega) hd1 _ hDs [(q2, e2), (q3, e3), (q4, e4)] rfl ?_
        ⟨h12, hq2, he2, fun _ => hd2, h23, hq3, he3, fun _ => hd3, h34, hq4, he4,
          fun h => absurd rfl h, by omega, hn⟩
      intro x hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      subst hx
      have : q2 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by
        calc q2 ≤ u0 * q1 ^ e1 * q2 ^ e2 := le_trans g2 (Nat.le_mul_of_pos_left _ (by omega))
          _ ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := Nat.le_mul_of_pos_right _ (by omega)
          _ ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := Nat.le_mul_of_pos_right _ (by omega)
      omega
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 23
  · obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h525 hdvd1) (by omega) _ hsm (by omega) hDs
    exact finish T hT hs
  have ham := hW.1
  rw [← mul_assoc 3] at ham
  have hw (q : ℕ) (hq : 9 ≤ q) (hl : q ≤ q4) : Tail (3*(u0*q1^e1*q2^e2*q3^e3)) q 1 :=
    peel hq4 nd4 hq hl (by decide : 0 ≤ 4) (close_tail (by
      exact Nat.mul_pos (by omega) (by omega)) ham hq)
  have hy (q : ℕ) (hq : 9 ≤ q) (hl : q ≤ q3) : Tail (3*(u0*q1^e1*q2^e2)) q 2 := by
    have h := hw q hq (by omega)
    rw [← mul_assoc 3] at h
    exact peel hq3 nd3 hq hl (by decide : 1 ≤ 4) h
  have hz (q : ℕ) (hq : 9 ≤ q) (hl : q ≤ q2) : Tail (3*(u0*q1^e1)) q 3 := by
    have h := hy q hq (by omega)
    rw [← mul_assoc 3] at h
    exact peel hq2 nd2 hq hl (by decide : 2 ≤ 4) h
  have hv : Tail (3*u0) q1 4 := by
    have h := hz q1 (by omega) (by omega)
    rw [← mul_assoc 3] at h
    exact peel hq1 (nd0 q1 hq1 hlo) (by omega) le_rfl (by decide : 3 ≤ 4) h
  have h1 := early_bound (b := 15) (by omega) (by rw [hS0]; exact hfst) hv
  have h2 := early_bound (b := 500) (by omega) (by rw [hS1]; exact hsnd) (hz q2 (by omega) le_rfl)
  have hL1 : 525 ∣ 3 * u0 := h525
  have hL2 : 525 ∣ 3 * (u0*q1^e1) := by rw [← mul_assoc]; exact dvd_mul_of_dvd_left hL1 _
  have hL3 : 525 ∣ 3 * (u0*q1^e1*q2^e2) := by rw [← mul_assoc]; exact dvd_mul_of_dvd_left hL2 _
  have hL4 : 525 ∣ 3 * (u0*q1^e1*q2^e2*q3^e3) := by rw [← mul_assoc]; exact dvd_mul_of_dvd_left hL3 _
  have low {M q : ℕ} (hd : 525 ∣ M) (hm : 0 < M) (hq : 18*q + 414 ≤ 8*M) :
      2*q + 46 ≤ ∑ d ∈ M.properDivisors, d := by
    have := large_prop hd hm
    omega
  have b3 := middle hL3 (by omega) (by
    intro hm
    rw [hS2]
    exact htwo h1 hm hd2) (hy q3 (by omega) le_rfl) g3 (le_trans (by omega : q3 ≤ q4) g4)
      (by rw [mul_assoc 3, mul_assoc 3]; exact hn)
  have b4 := last_bound hL4 (by omega) g4 (by
    intro hm
    rw [hS3]
    exact hgap hm hd3) (hw q4 (by omega) le_rfl) (by rw [mul_assoc]; exact hn)
  have cov1 := cov_qlift hq1 (by omega) (nd0 q1 hq1 hlo) hL1 (by omega) hcov0
    (by omega) (low hL1 (by omega) (by omega)) e1
  rw [mul_assoc] at cov1
  have cov2 := cov_qlift hq2 (by omega) nd2 hL2 (by omega) cov1
    (by omega) (low hL2 (by omega) (by omega)) e2
  rw [mul_assoc] at cov2
  have cov3 := cov_qlift hq3 (by omega) nd3 hL3 (by omega) cov2
    (by omega) b3 e3
  rw [mul_assoc] at cov3
  have cov4 := cov_qlift hq4 (by omega) nd4 hL4 (by omega) cov3
    (by omega) b4 e4
  rw [mul_assoc] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
  exact finish T hT hs


end Eleven

open Eleven

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h45 h105 h5 xs ys ⟨hxs,hys,hlen⟩ hsupp
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', ex⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', a⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7', b⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨_, rfl, _, he⟩
  rcases h5 with ⟨_, rfl, _, ha⟩
  rcases h7 with ⟨_, rfl, hb, _⟩
  have ex' : ex = 1 := (he rfl).symm
  have a' : a = 2 := (ha rfl).symm
  subst ex a
  change 2 ≤ b at hb
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨q1,e1⟩, _ | ⟨⟨q2,e2⟩, _ | ⟨⟨q3,e3⟩, _ | ⟨⟨q4,e4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hlo, u1, hq1, o1, he1, h12, u2, hq2, o2, he2, h23, u3, hq3, o3, he3,
    h34, u4, hq4, o4, he4, _⟩
  have hn_eq : n = 3 * (25*7^b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hp29 := force_cut hb hq1 hlo he1 hq2.two_le he2 hq3.two_le he3 hq4.two_le he4
    (by rw [← hn_eq]; exact hdef)
  by_cases hbig : 5 ≤ b
  · apply h5 [(3,1),(5,2),(7,b)] [(q1,e1),(q2,e2),(q3,e3),(q4,e4)] _ hsupp hn hW hdef
    exact ⟨.cons ⟨Nat.prime_three,rfl,le_rfl,fun _ => rfl⟩
      (.cons ⟨(by decide : Nat.Prime 5),rfl,le_rfl,fun _ => rfl⟩
        (.cons ⟨(by decide : Nat.Prime 7),rfl,hbig,by simp⟩ .nil)),
      ⟨hp29,u1,hq1,o1,he1,h12,u2,hq2,o2,he2,h23,u3,hq3,o3,he3,h34,u4,hq4,o4,he4,trivial⟩,rfl⟩
  by_cases hwide : b = 4 ∧ 45 ≤ q1
  · apply h45 [(3,1),(5,2),(7,b)] [(q1,e1),(q2,e2),(q3,e3),(q4,e4)] _ hsupp hn hW hdef
    exact ⟨.cons ⟨Nat.prime_three,rfl,le_rfl,fun _ => rfl⟩
      (.cons ⟨(by decide : Nat.Prime 5),rfl,le_rfl,fun _ => rfl⟩
        (.cons ⟨(by decide : Nat.Prime 7),rfl,hwide.1.ge,fun _ => hwide.1.symm⟩ .nil)),
      ⟨hwide.2,u1,hq1,o1,he1,h12,u2,hq2,o2,he2,h23,u3,hq3,o3,he3,h34,u4,hq4,o4,he4,trivial⟩,rfl⟩
  by_cases hcut : b = 4 ∧ q1 = 37 ∧ e1 = 1 ∧ 105 ≤ q2
  · rcases hcut with ⟨hb4,hp37,ha1,hq105⟩
    apply h105 [(3,1),(5,2),(7,b),(q1,e1)] [(q2,e2),(q3,e3),(q4,e4)] _ hsupp hn hW hdef
    exact ⟨.cons ⟨Nat.prime_three,rfl,le_rfl,fun _ => rfl⟩
      (.cons ⟨(by decide : Nat.Prime 5),rfl,le_rfl,fun _ => rfl⟩
        (.cons ⟨(by decide : Nat.Prime 7),rfl,hb4.ge,fun _ => hb4.symm⟩
          (.cons ⟨hq1,hp37.symm,ha1.ge,fun _ => ha1.symm⟩ .nil))),
      ⟨hq105,u2,hq2,o2,he2,h23,u3,hq3,o3,he3,h34,u4,hq4,o4,he4,trivial⟩,rfl⟩
  rw [hn_eq] at hn hW hdef
  have hb4 : b ≤ 4 := by omega
  have hu0 : 1225 ≤ 25*7^b := Nat.mul_le_mul_left 25 (Nat.pow_le_pow_right (by decide : 0 < 7) hb)
  have h525 : 525 ∣ 3*(25*7^b) := by
    rw [← mul_assoc]
    exact Nat.mul_dvd_mul_left 75 (dvd_pow_self 7 (by omega : b ≠ 0))
  have hroot := search_root hb hb4 hq1 hp29 (by omega) (by omega) h12 h23 h34 he1 he2 he3 he4 hn
  exact core_gen hu0 (seed_sum b) (starting hb hb4) h525 (first_ratio hb hb4) (next_ratio hp29 hb hb4)
    (fun hh => two_gap hb hb4 hp29 hh (by omega) he1 he2)
    (final_gap hb hb4 hp29 h12 h23 hq1 hq2 hq3 he1 he2 he3) nd_zero hroot
    hq1 hq2 hq3 hq4 hp29 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
