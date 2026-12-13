import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H1.R1.H3.R1
-- Credit: @para1lel
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3, 1, true), (5, 1, false)] 21 7 (10 ^ 21)

-- Abundance bounds the first three primes after 5 to six possible triples
-- and the next prime below 61. Lift the sum interval from 37 by fresh
-- layers. At small excess only 2,10,14,22 need checking, by congruence
-- modulo four. Use gcd and two modular inverses to rule these out.
-- The sigmaPE, merged interval, lifting and complement lemmas are adapted
-- from @adammcarter and @bdolan02 (PRs 235310 and 235023).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H3.R2.H4.R1.H3.lean (via LTS Wiki)

namespace OddTwentyOneSevenPrimes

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

private lemma coprime_prod_prime_pow {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (hl : ∀ x ∈ l, x.1.Prime ∧ p < x.1) :
    Nat.Coprime p (l.map fun (q, e) => q ^ e).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd := hl hd (List.mem_cons_self ..)
    have hcop_hd : Nat.Coprime p (hd.1 ^ hd.2) :=
      ((Nat.coprime_primes hp hhd.1).mpr (by omega)).pow_right hd.2
    exact hcop_hd.mul_right (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

private lemma sum_divisors_eq_prod_sigmaPE : ∀ (l : List (ℕ × ℕ)),
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod.divisors, d =
      (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hprimes, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : p.Prime := hprimes (p, e) (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have htl_primes : ∀ x ∈ tl, x.1.Prime := fun x hx => hprimes x (List.mem_cons_of_mem _ hx)
    have hcop : Nat.Coprime (p ^ e) (tl.map fun (q, k) => q ^ k).prod :=
      (coprime_prod_prime_pow hp fun x hx => ⟨htl_primes x hx, hpw'.1 x hx⟩).pow_left e
    rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp e,
      sum_divisors_eq_prod_sigmaPE tl htl_primes hpw'.2]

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

private lemma cover_mul_prime_pow_sym {A : Finset ℕ} {L p : ℕ}
    (hL : 0 < L) (hp : 2 ≤ p)
    (hndvd : ∀ d ∈ A, ¬ p ∣ d)
    (hstep : 2 * L + p * L ≤ (∑ d ∈ A, d) + 1)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (a : ℕ) :
    ∃ B : Finset ℕ,
      (∀ d ∈ B, ∃ x ∈ A, ∃ j ≤ a, d = x * p ^ j) ∧
      ∑ d ∈ B, d = (∑ d ∈ A, d) * sigmaPE p a ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) * sigmaPE p a - L → ∃ T ⊆ B, ∑ d ∈ T, d = t := by
  set S := ∑ d ∈ A, d
  have h2L : 2 * L ≤ S := by nlinarith
  induction a with
  | zero =>
    refine ⟨A, ?_, ?_, ?_⟩
    · intro d hd; exact ⟨d, hd, 0, le_rfl, by simp⟩
    · simp [sigmaPE, S]
    · simpa [sigmaPE, S] using hcov
  | succ k ih =>
    obtain ⟨Bk, hBk_el, hBk_sum, hBk_cov⟩ := ih
    set Sk := S * sigmaPE p k
    have hSk_ge : S ≤ Sk := Nat.le_mul_of_pos_right S (sigmaPE_pos p k)
    have h2L_k : 2 * L ≤ Sk := le_trans h2L hSk_ge
    let img := Bk.image (· * p)
    have hdisj : Disjoint A img := by
      rw [Finset.disjoint_left]
      intro d hd himg
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg
      exact hndvd (y * p) hd (dvd_mul_left p y)
    have hinj : ∀ x ∈ Bk, ∀ y ∈ Bk, x * p = y * p → x = y := fun x _ y _ h =>
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) h
    have himg_sum : ∑ d ∈ img, d = p * Sk := by
      rw [Finset.sum_image hinj, ← Finset.sum_mul, hBk_sum]; ring
    refine ⟨A ∪ img, ?_, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with hdA | hdI
      · exact ⟨d, hdA, 0, Nat.zero_le _, by simp⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hdI
        obtain ⟨x, hx, j, hj, rfl⟩ := hBk_el y hy
        exact ⟨x, hx, j + 1, Nat.succ_le_succ hj, by rw [mul_assoc, pow_succ]⟩
    · rw [Finset.sum_union hdisj, himg_sum]
      rw [sigmaPE_succ_eq]; dsimp only [Sk, S]; ring
    · intro t ht1 ht2
      have htot : S * sigmaPE p (k + 1) = S + p * Sk := by
        rw [sigmaPE_succ_eq]; dsimp only [Sk]; ring
      rw [htot] at ht2
      by_cases hlow : t ≤ S - L
      · obtain ⟨T, hT, hs⟩ := hcov t ht1 hlow
        exact ⟨T, Finset.Subset.trans hT Finset.subset_union_left, hs⟩
      · by_cases hmid : t ≤ p * (Sk - L) + (S - L)
        · have hpL : p * L + L ≤ t := by omega
          set q := min (Sk - L) ((t - L) / p)
          have hq_lo : L ≤ q := by
            apply le_min (by omega)
            rw [Nat.le_div_iff_mul_le (by omega : 0 < p)]
            have : L * p = p * L := Nat.mul_comm L p
            omega
          have hq_hi : q ≤ Sk - L := min_le_left _ _
          have hpq_le : p * q ≤ t - L := by
            have hdiv : q ≤ (t - L) / p := min_le_right _ _
            have h1 := Nat.mul_le_mul_left p hdiv
            exact le_trans h1 (Nat.mul_div_le (t - L) p)
          set r := t - p * q
          have hr_lo : L ≤ r := by omega
          have hr_hi : r ≤ S - L := by
            by_cases hcmp : (t - L) / p ≤ Sk - L
            · have hq_eq : q = (t - L) / p := min_eq_right hcmp
              have hmod : t - L = p * ((t - L) / p) + (t - L) % p := (Nat.div_add_mod (t - L) p).symm
              have hrem : (t - L) % p < p := Nat.mod_lt _ (by omega)
              have hr_lt : r ≤ L + p - 1 := by dsimp only [r]; rw [hq_eq]; omega
              have hp_le : p ≤ p * L := Nat.le_mul_of_pos_right p hL
              omega
            · have hq_eq : q = Sk - L := min_eq_left (by omega)
              dsimp only [r]; rw [hq_eq]; omega
          obtain ⟨T1, hT1, hs1⟩ := hcov r hr_lo hr_hi
          obtain ⟨T2, hT2, hs2⟩ := hBk_cov q hq_lo hq_hi
          let T2' := T2.image (· * p)
          have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
          have hdisjT : Disjoint T1 T2' := Disjoint.mono hT1 hT2'_sub hdisj
          have hT2'_sum : ∑ d ∈ T2', d = p * q := by
            rw [Finset.sum_image (fun x hx y hy h => hinj x (hT2 hx) y (hT2 hy) h),
              ← Finset.sum_mul, hs2]; ring
          refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, hT2'_sum]; omega
        · have hpSk_add : p * (Sk - L) + p * L = p * Sk := by
            rw [← mul_add, Nat.sub_add_cancel (by omega : L ≤ Sk)]
          have ht_ge : p * Sk + L ≤ t := by omega
          have hr_lo : L ≤ t - p * Sk := by omega
          have hr_hi : t - p * Sk ≤ S - L := by omega
          obtain ⟨T1, hT1, hs1⟩ := hcov (t - p * Sk) hr_lo hr_hi
          have hdisjT : Disjoint T1 img := Finset.disjoint_of_subset_left hT1 hdisj
          refine ⟨T1 ∪ img, Finset.union_subset_union hT1 Finset.Subset.rfl, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, himg_sum]; omega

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

private def Cover (m : ℕ) (mass : ℕ := 810) : Prop :=
  ∃ A ⊆ m.properDivisors, mass*m ≤ 1000 * (∑ d ∈ A, d) ∧
    ∀ t, 37 ≤ t → t ≤ (∑ d ∈ A, d) - 37 → ∃ T ⊆ A, ∑ d ∈ T, d = t

private def grow : List ℕ → ℕ → Bool
  | [], _ => true
  | d :: ds, S => decide (d + 73 ≤ S) && grow ds (S+d)


private lemma grow_valid (ds : List ℕ) (ys : List ℕ) (hnd : (ds ++ ys).Nodup)
    (hg : grow ds ys.sum = true)
    (hy : ∀ t, 37 ≤ t → t ≤ ys.sum - 37 → ∃ T ⊆ ys.toFinset, ∑ d ∈ T, d = t) :
    ∀ t, 37 ≤ t → t ≤ (ds ++ ys).sum - 37 →
      ∃ T ⊆ (ds ++ ys).toFinset, ∑ d ∈ T, d = t := by
  induction ds generalizing ys with
  | nil => simpa using hy
  | cons d ds ih =>
    simp only [grow, Bool.and_eq_true, decide_eq_true_eq] at hg
    have hmove : (d :: ds ++ ys).Perm (ds ++ d :: ys) := by
      rw [List.cons_append]
      exact (List.perm_middle).symm
    have hnd' := hmove.nodup_iff.mp hnd
    have hdn : d ∉ ys.toFinset := by
      have hh := (List.nodup_append.mp hnd').2.1
      simpa using (List.nodup_cons.mp hh).1
    have hnext : grow ds (d :: ys).sum = true := by
      rw [List.sum_cons, add_comm]; exact hg.2
    have hsets : (d :: ds ++ ys).toFinset = (ds ++ d :: ys).toFinset := by
      ext x
      rw [List.mem_toFinset, List.mem_toFinset]
      exact hmove.mem_iff
    rw [hmove.sum_eq, hsets]
    apply ih _ hnd' hnext
    intro t ht ht'
    rw [List.sum_cons] at ht'
    rw [List.toFinset_cons]
    by_cases hle : t ≤ ys.sum - 37
    · obtain ⟨T,hT,hs⟩ := hy t ht hle
      exact ⟨T,hT.trans (Finset.subset_insert _ _),hs⟩
    · obtain ⟨T,hT,hs⟩ := hy (t-d) (by omega) (by omega)
      refine ⟨insert d T, Finset.insert_subset_insert d hT, ?_⟩
      rw [Finset.sum_insert (fun h => hdn (hT h)),hs]; omega

private lemma grow_scaled {w : ℕ} (hw : 0 < w) (ds : List ℕ) {S T : ℕ}
    (hg : grow ds S = true) (h : w*S ≤ T) : grow (ds.map (w * ·)) T = true := by
  induction ds generalizing S T with
  | nil => rfl
  | cons d ds ih =>
    simp only [grow, List.map_cons, Bool.and_eq_true, decide_eq_true_eq] at hg ⊢
    have hc := (Nat.mul_le_mul_left w hg.1).trans h
    rw [mul_add] at hc
    refine ⟨by omega, ih hg.2 ?_⟩
    rw [mul_add]; omega

private def Layer (Z p : ℕ) (ds : List ℕ) (mass : ℕ := 810) : Prop :=
  1 ≤ p ∧ ds.Nodup ∧
  (∀ d ∈ ds, (Z % d ≠ 0 ∨ d = Z) ∧ (Z*p) % d = 0 ∧ d < Z*p) ∧
  grow ds (mass*Z/1000) = true ∧ mass*(Z*p) ≤ 1000*(ds.sum+(mass*Z/1000))

private lemma extend {Z m p mass : ℕ} {ds : List ℕ} (h0 : 0 < m) (hd : Z ∣ m)
    (hc : Cover m mass) (hl : Layer Z p ds mass) : Cover (m*p) mass := by
  obtain ⟨w,hw⟩ := hd
  have hw' : 0 < w := Nat.pos_of_ne_zero fun h => by simp [h] at hw; omega
  obtain ⟨hp,hnd,htests,hg,hs⟩ := hl
  obtain ⟨A,hA,hsize,hiv⟩ := hc
  let extra := ds.map (w * ·)
  have hs0 : w * (mass*Z/1000) ≤ A.toList.sum := by
    rw [Finset.sum_toList]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 1000)
    rw [hw] at hsize
    have h := Nat.mul_le_mul_left w (Nat.div_mul_le_self (mass*Z) 1000)
    rw [← mul_assoc] at h
    rw [mul_comm 1000]
    exact h.trans (show w*(mass*Z) ≤ 1000*(∑ d ∈ A, d) by rwa [mul_left_comm,mul_comm w Z])
  have hnew : ∀ d ∈ extra, d ∉ m.properDivisors ∧ d ∈ (m*p).properDivisors := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
    obtain ⟨hxm,hxd,hlt⟩ := htests x hx
    rw [hw, mul_comm Z w, mul_assoc]
    refine ⟨?_, ?_⟩
    · intro hv
      obtain ⟨hdv,hlt'⟩ := Nat.mem_properDivisors.mp hv
      rcases hxm with hne|rfl
      · exact hne (Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_left hw' hdv))
      · exact lt_irrefl _ hlt'
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul dvd_rfl (Nat.dvd_of_mod_eq_zero hxd),
      Nat.mul_lt_mul_of_pos_left hlt hw'⟩
  have hnodup : (extra ++ A.toList).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hnd.map (fun _ _ h => Nat.eq_of_mul_eq_mul_left hw' h), Finset.nodup_toList _, ?_⟩
    intro d hd x hx hdx
    subst x
    exact (hnew d hd).1 (hA (Finset.mem_toList.mp hx))
  have hsub : (extra ++ A.toList).toFinset ⊆ (m*p).properDivisors := by
    intro d hd
    rcases List.mem_append.mp (List.mem_toFinset.mp hd) with h|h
    · exact (hnew d h).2
    · obtain ⟨hdv,hlt⟩ := Nat.mem_properDivisors.mp (hA (Finset.mem_toList.mp h))
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hdv _, hlt.trans_le (Nat.le_mul_of_pos_right _ hp)⟩
  have hsum : (∑ d ∈ (extra ++ A.toList).toFinset, d) = (extra ++ A.toList).sum := by
    rw [List.sum_toFinset _ hnodup]; simp
  refine ⟨_, hsub, ?_, ?_⟩
  · rw [hsum, List.sum_append]
    have hmul : extra.sum = w * ds.sum := by
      unfold extra
      simpa using (List.sum_map_mul_left ds id w)
    rw [hmul, hw]
    have h1 := Nat.mul_le_mul_left w hs
    rw [mul_left_comm w 1000, mul_add, mul_left_comm w mass, ← mul_assoc w Z, mul_comm w Z] at h1
    omega
  · rw [hsum]
    apply grow_valid _ _ hnodup (grow_scaled hw' ds hg hs0)
    simpa using hiv

private lemma iterate_layer {Z m p mass : ℕ} {ds : List ℕ} (h0 : 0 < m) (hd : Z ∣ m)
    (hc : Cover m mass) (hl : Layer Z p ds mass) (e : ℕ) : Cover (m*p^e) mass := by
  induction e with
  | zero => simpa using hc
  | succ e ih =>
    rw [pow_succ, ← mul_assoc]
    exact extend (Nat.mul_pos h0 (pow_pos hl.1 _)) (dvd_mul_of_dvd_left hd _) ih hl

private def cube (base : List ℕ) (v w z : ℕ) : List ℕ :=
  let h := base ++ base.map (· * v)
  let i := h ++ h.map (· * w)
  i ++ i.dropLast.map (· * z)

private def seed (v w z : ℕ) : List ℕ :=
  (cube [1,3,5,15,25,75] v w z).insertionSort (· ≥ ·)

private def ds5 (v w z : ℕ) : List ℕ :=
  (75*v*w*z :: cube [125,375] v w z).insertionSort (· ≤ ·)

private def ds (v w z : ℕ) : List ℕ :=
  (75*v*w*z :: ((cube [1,3,5,15,25,75] w z 1).take 23).map (· * v^2)).insertionSort (· ≤ ·)

private def Initial (v w z : ℕ) : Prop :=
  (seed v w z).Nodup ∧ (∀ d ∈ (seed v w z), (75*v*w*z) % d = 0 ∧ d < 75*v*w*z) ∧
  (∃ L ∈ subsetSumIvs (seed v w z), L.1 ≤ 37 ∧ (seed v w z).sum-37 ≤ L.2) ∧
  810*(75*v*w*z) ≤ 1000*(seed v w z).sum ∧ Layer (75*v*w*z) v (ds v w z) 810 ∧
  Layer (75*v*w*z) w (ds w v z) 810 ∧ Layer (75*v*w*z) z (ds z v w) 810 ∧
  Layer (75*v*w*z) 5 (ds5 v w z) 810

set_option maxHeartbeats 8000000 in
private lemma initial_ok {v w z : ℕ} (hz : (v,w,z) ∈ [(23, 29, 31), (23, 29, 37), (23, 29, 41), (23, 31, 37), (23, 31, 41), (29, 31, 37)]) : Initial v w z := by
  simp only [List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at hz
  rcases hz with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> unfold Initial Layer <;> decide +kernel

private lemma core_cover {v w a b c z e : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e)
    (hzz : (v,w,z) ∈ [(23, 29, 31), (23, 29, 37), (23, 29, 41), (23, 31, 37), (23, 31, 41), (29, 31, 37)]) :
    Cover (3*5^a*v^b*w^c*z^e) := by
  have hvpos : 0 < v := by simp at hzz; omega
  have hwpos : 0 < w := by simp at hzz; omega
  have hzpos : 0 < z := by simp at hzz; omega
  obtain ⟨hn,hc1,⟨L,hL,h1,h2⟩,hm,l5,l11,lz,l3⟩ := initial_ok hzz
  have init : Cover (75*v*w*z) 810 := by
    refine ⟨(seed v w z).toFinset,?_,?_,?_⟩
    · intro d hd
      obtain ⟨hdv,hlt⟩ := hc1 d (List.mem_toFinset.mp hd)
      exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hdv,hlt⟩
    · rw [List.sum_toFinset _ hn]; simpa using hm
    · rw [List.sum_toFinset _ hn]; simp only [List.map_id_fun',id_eq]
      exact fun t ht ht' => validIvs_subsetSumIvs (seed v w z) hn _ hL t (by omega) (by omega)
  have base : Cover (75*v^b*w^c*z^e) := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hb
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hc
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le he
    have c7 := iterate_layer (by positivity) dvd_rfl init l5 b
    have c13 := iterate_layer (by positivity) (dvd_mul_right _ _) c7 l11 c
    have cz := iterate_layer (by positivity) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) c13 lz e
    obtain ⟨A,hA,hB,hiv⟩ := cz
    have hh : Cover (75*v*w*z*v^b*w^c*z^e) := ⟨A,hA,by omega,hiv⟩
    convert hh using 1
    ring
  have hdiv : 75*v*w*z ∣ 75*v^b*w^c*z^e := by
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul dvd_rfl (dvd_pow_self v (by omega : b ≠ 0)))
      (dvd_pow_self w (by omega : c ≠ 0))) (dvd_pow_self z (by omega))
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ha
  convert iterate_layer (by positivity) hdiv base l3 a using 1
  ring

private lemma lift_cover {m p : ℕ} (a : ℕ) (hc : Cover m) (hp : p.Prime)
    (hcop : ¬p ∣ m) (hsize : 1000 * (74 + p * 37) ≤ 810*m) : Cover (m * p^a) := by
  obtain ⟨A,hsub,hs,hiv⟩ := hc
  have hd : ∀ d ∈ A, ¬p ∣ d := fun d h hpd =>
    hcop (hpd.trans (Nat.mem_properDivisors.mp (hsub h)).1)
  obtain ⟨B,hB,hS,hV⟩ := cover_mul_prime_pow_sym (by decide) hp.two_le hd
    (by omega) hiv a
  refine ⟨B, ?_, ?_, ?_⟩
  · intro d h
    obtain ⟨x,hx,j,hj,rfl⟩ := hB d h
    obtain ⟨hx1,hx2⟩ := Nat.mem_properDivisors.mp (hsub hx)
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul hx1 (Nat.pow_dvd_pow p hj),
      (Nat.mul_lt_mul_of_pos_right hx2 (pow_pos hp.pos j)).trans_le
        (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp.pos hj))⟩
  · rw [hS, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul hs (sigmaPE_ge_pow p a)
  · rw [hS]; exact hV

private def smallPrimes := 9699690
private def candidates (u : ℕ) := (List.range u).filter fun p => decide (23 ≤ p ∧ p.gcd smallPrimes = 1)

private def below (m S t : ℕ) : Bool :=
  decide (2*m*(t-1)^3 ≥ S*t^3 ∨ 10^21 ≤ m*t^3)

private def exps := (List.range 9).map (· + 1)

private def euclid (t : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel+1, a, b, u, v =>
    if b = 0 then u else euclid t fuel b (a % b) v ((u + t - (a/b*v) % t) % t)

private def checkTwo (q m S d : ℕ) : Bool :=
  let g := Nat.gcd (2*m) S
  decide (10^21 ≤ m*q^2 ∨ 2*m ≤ S ∨ d % g ≠ 0) ||
  let w := euclid S 128 S (2*m) 0 (S-1)
  decide (0 < g ∧ (2*m*w+g) % S = 0 ∧ g*10^21 ≤ m*((w*d)%S))

private def checkOne (p m S d : ℕ) : Bool :=
  let g := Nat.gcd (2*m) S
  decide (10^21 ≤ m*p^3 ∨ 2*m ≤ S ∨ d % g ≠ 0) ||
  let w := euclid S 128 S (2*m) 0 (S-1)
  decide (0 < g ∧ (2*m*w+g) % S = 0 ∧ g*10^21 ≤ m*((w*d)%S)) ||
  (below m S 65 && (candidates 65).all fun q =>
    decide (q ≤ p ∨ 2*m*q ≤ S*(q+1)) || below m S q ||
      exps.all fun j => checkTwo q (m*q^j) (S*sigmaPE q j) d)

private def checkGap (p m S d : ℕ) : Bool :=
  exps.all fun i => checkOne p (m*p^i) (S*sigmaPE p i) d

private def checkCore (v w z a b c e : ℕ) : Bool :=
  let m := 3*5^a*v^b*w^c*z^e
  decide (10^21 ≤ m*37^4) ||
  let S := 4*sigmaPE 5 a*sigmaPE v b*sigmaPE w c*sigmaPE z e
  [2,10,14,22].all fun d => decide (d % Nat.gcd (2*m) S ≠ 0) ||
    (candidates 61).all fun p =>
      decide (p ≤ z ∨ 10^21 ≤ m*p^4 ∨ 2*m*p ≤ S*(p+1) ∨ 2*m*(p-1)^4 ≥ S*p^4) ||
      checkGap p m S d

set_option maxHeartbeats 6000000 in
private lemma core_ok : ([(23, 29, 31), (23, 29, 37), (23, 29, 41), (23, 31, 37), (23, 31, 41), (29, 31, 37)] : List (ℕ × ℕ × ℕ)).all (fun vwz =>
    ((List.range 13).map (· + 2)).all fun a =>
      ((List.range 7).map (· + 1)).all fun b =>
        ((List.range 6).map (· + 1)).all fun c =>
          ((List.range 6).map (· + 1)).all (checkCore vwz.1 vwz.2.1 vwz.2.2 a b c)) = true := by
  decide +kernel


private lemma coprime_small {p : ℕ} (hp : p.Prime) (hl : 23 ≤ p) : p.Coprime smallPrimes := by
  have hsmall (k : ℕ) (hk : 0 < k) (hk' : k ≤ 19) : p.Coprime k :=
    hp.coprime_iff_not_dvd.mpr (fun h => (show k < p by omega).not_ge (Nat.le_of_dvd hk h))
  change p.Coprime (2*3*5*7*11*13*17*19)
  repeat' first | apply Nat.Coprime.mul_right | exact hsmall _ (by decide) (by decide)

private lemma candidate_mem {p u : ℕ} (hh : p < u) (hp : p.Prime) (hl : 23 ≤ p) :
    p ∈ candidates u := List.mem_filter.mpr ⟨List.mem_range.mpr hh, decide_eq_true ⟨hl,coprime_small hp hl⟩⟩

private lemma gcd_eq {m S x y d : ℕ} (he : 2*m*x+d = S*y) : d % Nat.gcd (2*m) S = 0 := by
  have hmod := congrArg (· % Nat.gcd (2*m) S) he
  rw [Nat.mul_mod _ y, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _), zero_mul,
    Nat.zero_mod, Nat.add_mod, Nat.mul_mod _ x, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _),
    zero_mul, Nat.zero_mod, zero_add, Nat.mod_mod] at hmod
  exact hmod

private lemma inverse {m S x y d w g : ℕ} (he : 2*m*x+d = S*y) (hmod : (2*m*w+g) % S = 0) :
    g*x % S = w*d % S := by
  have hh : (2*m*w+g)*x + w*d = S*(w*y) + g*x := by linear_combination w * he
  have h := congrArg (· % S) hh
  rw [Nat.add_mod, Nat.mul_mod, hmod, zero_mul, Nat.zero_mod, zero_add,
    Nat.mod_mod, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] at h
  exact h.symm

private lemma ratio {m S x y t k d : ℕ} (hd : 0 < d)
    (he : 2*m*x+d = S*y) (h : y*(t-1)^k ≤ x*t^k) (ht : 2 ≤ t) :
    2*m*(t-1)^k < S*t^k := by
  apply Nat.lt_of_mul_lt_mul_right (a := x)
  calc
    2*m*(t-1)^k*x = 2*m*x*(t-1)^k := by ring
    _ < S*y*(t-1)^k := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
    _ ≤ S*t^k*x := by rw [mul_assoc, mul_assoc, mul_comm (t^k)]; exact Nat.mul_le_mul_left _ h

private lemma ratio2 {t r s : ℕ} (ht : 2 ≤ t) (htr : t ≤ r) (hrs : r ≤ s) (k l : ℕ) :
    sigmaPE r k * sigmaPE s l * (t-1)^2 ≤ r^k*s^l*t^2 := by
  have h := Nat.mul_le_mul (sigmaPE_mul_sub_lt_of_le ht htr k).le
    (sigmaPE_mul_sub_lt_of_le ht (htr.trans hrs) l).le
  convert h using 1 <;> ring

private lemma ratio3 {t q r s : ℕ} (ht : 2 ≤ t) (htq : t ≤ q) (hqr : q ≤ r) (hrs : r ≤ s)
    (j k l : ℕ) : sigmaPE q j * sigmaPE r k * sigmaPE s l * (t-1)^3 ≤ q^j*r^k*s^l*t^3 := by
  have h := Nat.mul_le_mul (sigmaPE_mul_sub_lt_of_le ht htq j).le
    (ratio2 ht (htq.trans hqr) hrs k l)
  convert h using 1 <;> ring

private lemma ratio4 {t p q r s : ℕ} (ht : 2 ≤ t) (htp : t ≤ p) (hpq : p ≤ q)
    (hqr : q ≤ r) (hrs : r ≤ s) (i j k l : ℕ) :
    sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l * (t-1)^4 ≤ p^i*q^j*r^k*s^l*t^4 := by
  have h := Nat.mul_le_mul (sigmaPE_mul_sub_lt_of_le ht htp i).le
    (ratio3 ht (htp.trans hpq) hqr hrs j k l)
  convert h using 1 <;> ring

private lemma exp_mem {i : ℕ} (hi : 1 ≤ i) (hi' : i < 10) : i ∈ exps := by
  exact List.mem_map.mpr ⟨i-1,List.mem_range.mpr (by omega),by omega⟩

private lemma two_false {q r s k l m S d : ℕ}
    (hqr : q < r) (hrs : r < s) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hdef : S < 2*m) (hsize : m*(r^k*s^l) < 10^21)
    (he : 2*m*(r^k*s^l)+d = S*(sigmaPE r k*sigmaPE s l))
    (hck : checkTwo q m S d = true) : False := by
  have hq2 : q^2 ≤ r^k*s^l := by
    rw [sq]
    exact Nat.mul_le_mul (hqr.le.trans (Nat.le_self_pow (by omega) _))
      ((by omega : q ≤ s).trans (Nat.le_self_pow (by omega) _))
  have hg := gcd_eq he
  simp only [checkTwo, Bool.or_eq_true, decide_eq_true_eq] at hck
  rcases hck with h|⟨hg0,hmod,h⟩
  · have := (Nat.mul_le_mul_left m hq2).trans_lt hsize
    omega
  rw [← inverse he hmod] at h
  have hlt := Nat.mul_lt_mul_of_pos_left hsize hg0
  rw [mul_left_comm] at hlt
  exact hlt.not_ge (h.trans (Nat.mul_le_mul_left _ (Nat.mod_le _ _)))

private lemma one_false {p q r s j k l m S d : ℕ} (hq : q.Prime)
    (hp : 23 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hj : 1 ≤ j) (hj' : j < 10) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hdef : S < 2*m) (hdef1 : S*(q+1) < 2*m*q)
    (hdef2 : S*sigmaPE q j < 2*(m*q^j))
    (hd : 0 < d)
    (hsize : m*(q^j*r^k*s^l) < 10^21)
    (he : 2*m*(q^j*r^k*s^l)+d = S*(sigmaPE q j * sigmaPE r k * sigmaPE s l))
    (hck : checkOne p m S d = true) : False := by
  let x := q^j*r^k*s^l
  let g := Nat.gcd (2*m) S
  let w := euclid S 128 S (2*m) 0 (S-1)
  have hbound {t : ℕ} (ht : 2 ≤ t) (htq : t ≤ q) : below m S t = false := by
    have h1 := ratio hd he (ratio3 ht htq hqr.le hrs.le j k l) ht
    have h2 : t^3 ≤ x := by
      rw [show t^3 = t*t*t by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul (htq.trans (Nat.le_self_pow (by omega) _))
        ((by omega : t ≤ r).trans (Nat.le_self_pow (by omega) _)))
        ((by omega : t ≤ s).trans (Nat.le_self_pow (by omega) _))
    have h3 := (Nat.mul_le_mul_left m h2).trans_lt hsize
    simp [below,h1.not_ge]; exact h3
  have hx : p^3 ≤ x := by
    rw [show p^3 = p*p*p by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (hpq.le.trans (Nat.le_self_pow (by omega) _))
      ((by omega : p ≤ r).trans (Nat.le_self_pow (by omega) _)))
      ((by omega : p ≤ s).trans (Nat.le_self_pow (by omega) _))
  have hsmall := (Nat.mul_le_mul_left m hx).trans_lt hsize
  simp only [checkOne, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hck
  rcases hck with (h|h|h)|⟨hg,hmod,hbad⟩|⟨hmax,hsieve⟩
  · exact hsmall.not_ge h
  · exact hdef.not_ge h
  · exact h (gcd_eq he)
  · have hr0 : g*x % S = w*d % S := inverse he hmod
    have hlt : m*(g*x) < g*10^21 := by rw [mul_left_comm]; exact Nat.mul_lt_mul_of_pos_left hsize hg
    have h0 : w*d % S ≤ g*x := hr0 ▸ Nat.mod_le (g*x) S
    exact hlt.not_ge (hbad.trans (Nat.mul_le_mul_left m h0))
  have hq' : q < 65 := by
    by_contra! hh
    rw [hbound (by decide : 2 ≤ 65) hh] at hmax
    contradiction
  have hckq := List.all_eq_true.mp hsieve q (candidate_mem hq' hq (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, hbound hq.two_le le_rfl] at hckq
  rcases hckq with ((h|h)|h)|h
  · omega
  · exact hdef1.not_ge h
  · exact Bool.false_ne_true h
  refine two_false hqr hrs hk hl hdef2
    ?_ ?_ (List.all_eq_true.mp h j (exp_mem hj hj'))
  · simpa only [mul_assoc] using hsize
  · simpa only [mul_assoc] using he

private lemma gap_certificate {v w z a b c e p q r s i j k l m S d : ℕ}
    (hz : (v,w,z) ∈ [(23, 29, 31), (23, 29, 37), (23, 29, 41), (23, 31, 37), (23, 31, 41), (29, 31, 37)]) (hzp : z < p)
    (ha : 2 ≤ a) (ha' : a < 15) (hb : 1 ≤ b) (hb' : b < 8)
    (hc : 1 ≤ c) (hc' : c < 7) (he : 1 ≤ e) (he' : e < 7)
    (hm : m = 3*5^a*v^b*w^c*z^e) (hS0 : S = 4*sigmaPE 5 a*sigmaPE v b*sigmaPE w c*sigmaPE z e)
    (hp0 : 37 ≤ p) (hp1 : p < 61) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hsize : m*(p^i*q^j*r^k*s^l) < 10^21) (hp : p.Prime)
    (dp : S*(p+1) < 2*m*p) (hr4 : 2*m*(p-1)^4 < S*p^4)
    (hd : d ∈ ([2,10,14,22] : List ℕ)) (hg : d % Nat.gcd (2*m) S = 0) :
    checkGap p m S d = true := by
  have ca := List.all_eq_true.mp (List.all_eq_true.mp core_ok (v,w,z) hz) a
    (List.mem_map.mpr ⟨a-2,List.mem_range.mpr (by omega),by omega⟩)
  have cb := List.all_eq_true.mp ca b (List.mem_map.mpr ⟨b-1,List.mem_range.mpr (by omega),by omega⟩)
  have cc := List.all_eq_true.mp cb c (List.mem_map.mpr ⟨c-1,List.mem_range.mpr (by omega),by omega⟩)
  have ce := List.all_eq_true.mp cc e (List.mem_map.mpr ⟨e-1,List.mem_range.mpr (by omega),by omega⟩)
  have hx : p^4 ≤ p^i*q^j*r^k*s^l := by
    rw [show p^4 = p*p*p*p by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_self_pow (by omega) p)
      (hpq.le.trans (Nat.le_self_pow (by omega) _)))
      ((by omega : p ≤ r).trans (Nat.le_self_pow (by omega) _)))
      ((by omega : p ≤ s).trans (Nat.le_self_pow (by omega) _))
  have hmp := (Nat.mul_le_mul_left m hx).trans_lt hsize
  have hml := (Nat.mul_le_mul_left m (Nat.pow_le_pow_left hp0 4)).trans_lt hmp
  simp only [checkCore, ← hm, ← hS0, Bool.or_eq_true, decide_eq_true_eq] at ce
  have ht := List.all_eq_true.mp (ce.resolve_left hml.not_ge) d hd
  simp only [Bool.or_eq_true, decide_eq_true_eq] at ht
  have hh := List.all_eq_true.mp (ht.resolve_left (not_not_intro hg)) p (candidate_mem hp1 hp (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hh
  exact hh.resolve_left (by omega)

private lemma not_dvd_extend {p m q : ℕ} (e : ℕ) (hp : p.Prime)
    (h : ¬p ∣ m) (hq : 0 < q) (hlt : q < p) : ¬p ∣ m*q^e := by
  intro hd
  exact (hp.dvd_mul.mp hd).elim h fun h' =>
    hlt.not_ge (Nat.le_of_dvd hq (hp.dvd_of_dvd_pow h'))

private lemma deficiency_bound {m : ℕ} (h0 : 0 < m) (hd : m.Deficient) :
    ∑ d ∈ m.divisors, d < 2 * m := by
  rw [← Nat.insert_self_properDivisors h0.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  have h : ∑ d ∈ m.properDivisors, d < m := hd
  omega


private def DivisorSum (m S : ℕ) : Prop := (∑ d ∈ m.divisors, d) = S

private lemma core_sum {v w z : ℕ} (hv : v.Prime) (hv0 : 23 ≤ v) (hvw : v < w) (hw : w.Prime) (hw0 : 29 ≤ w) (hwz : w < z) (hz : z.Prime) (hz0 : 31 ≤ z) (a b c e : ℕ) :
    DivisorSum (3*5^a*v^b*w^c*z^e)
      (4*sigmaPE 5 a * sigmaPE v b * sigmaPE w c * sigmaPE z e) := by
  let L : List (ℕ × ℕ) := [(3,1),(5,a),(v,b),(w,c),(z,e)]
  have hpr : ∀ x ∈ L, x.1.Prime := by
    intro x hx
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> first | assumption | decide
  have hsig := sum_divisors_eq_prod_sigmaPE L hpr (by simp [L]; omega)
  simpa only [DivisorSum, L, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, mul_assoc, pow_one, show sigmaPE 3 1 = 4 by decide] using hsig

private lemma DivisorSum.extend {p m S : ℕ} (h : DivisorSum m S) (hp : p.Prime)
    (hc : ¬p ∣ m) (e : ℕ) : DivisorSum (m*p^e) (S*sigmaPE p e) := by
  unfold DivisorSum at *
  rw [sum_divisors_mul_coprime ((hp.coprime_iff_not_dvd.mpr hc).symm.pow_right e),
    sum_divisors_prime_pow_eq_sigmaPE hp, h]

private lemma DivisorSum.one {p m S : ℕ} (h : DivisorSum m S) (hp : p.Prime)
    (hc : ¬p ∣ m) : DivisorSum (m*p) (S*(p+1)) := by
  simpa [sigmaPE,add_comm] using h.extend hp hc 1

private lemma core_coprime {p v w z : ℕ} (hv0 : 23 ≤ v) (hvw : v < w) (hw : 29 ≤ w) (hwz : w < z) (hp : p.Prime) (hz : 31 ≤ z) (hp0 : z < p) (a b c e : ℕ) :
    ¬p ∣ 3*5^a*v^b*w^c*z^e := by
  apply not_dvd_extend e hp _ (by omega : 0 < z) hp0
  apply not_dvd_extend c hp _ (by omega : 0 < w) (by omega)
  apply not_dvd_extend b hp _ (by omega : 0 < v) (by omega)
  apply not_dvd_extend a hp _ (by decide) (by omega)
  exact fun h => (show 3 < p by omega).not_ge (Nat.le_of_dvd (by decide) h)

private lemma divisors_deficient {n P t : ℕ} (hn : n = P*t) (hP : 0 < P) (ht : 1 < t)
    (h : ∀ d ∈ n.properDivisors, d.Deficient) :
    ∀ ⦃M A : ℕ⦄, M ∣ P → DivisorSum M A → A < 2*M := by
  intro M A hd hs
  rw [← show (∑ d ∈ M.divisors, d) = A from hs]
  apply deficiency_bound (Nat.pos_of_dvd_of_pos hd hP)
  apply h
  rw [hn]
  exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hd _,
    (Nat.le_of_dvd hP hd).trans_lt (by simpa using Nat.mul_lt_mul_of_pos_left ht hP)⟩

private lemma aux_bounds {v w z a b c e p q r s i j k l : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e)
    (hv : 23 ≤ v) (hw : 29 ≤ w) (hz : 31 ≤ z)
    (hp : 37 ≤ p) (hq : 41 ≤ q) (hr : 43 ≤ r) (hrs : r < s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hsize : 3*5^a*v^b*w^c*z^e*p^i*q^j*r^k*s^l < 10^21) :
    a < 15 ∧ b < 8 ∧ c < 7 ∧ e < 7 ∧ i < 10 ∧ j < 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · by_contra! h
    suffices 3*5^15*23^1*29^1*31^1*37^1*37^1*37^1*37^1 ≤
        3*5^a*v^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! h
    suffices 3*5^2*23^8*29^1*31^1*37^1*37^1*37^1*37^1 ≤
        3*5^a*v^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! h
    suffices 3*5^2*23^1*29^7*31^1*37^1*37^1*37^1*37^1 ≤
        3*5^a*v^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! h
    suffices 3*5^2*23^1*29^1*31^7*37^1*37^1*37^1*37^1 ≤
        3*5^a*v^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! h
    suffices 3*5^2*23^1*29^1*31^1*37^10*37^1*37^1*37^1 ≤
        3*5^a*v^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! h
    suffices 3*5^2*23^1*29^1*31^1*37^1*37^10*37^1*37^1 ≤
        3*5^a*v^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega

private lemma cap {n v w z a b c e p q r s i j k l H W Z U V X Y B C : ℕ}
    (hv : v.Prime) (hv0 : 23 ≤ v) (hvw : v+2 ≤ w)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hwpr : w.Prime) (hz : z.Prime)
    (hw0 : 29 ≤ w) (hwz : w+2 ≤ z) (hzp : z+2 ≤ p) (hpq : p+2 ≤ q) (hqr : q+2 ≤ r) (hrs : r+2 ≤ s)
    (hn : n = 3*5^a*v^b*w^c*z^e*p^i*q^j*r^k*s^l) (hw : n.Weird)
    (ha : sigmaPE 5 a * C ≤ 5^a * B) (hC : 0 < C)
    (hv' : H ≤ v) (hw' : W ≤ w) (hz' : Z ≤ z) (hp0 : U ≤ p) (hq0 : V ≤ q) (hr0 : X ≤ r) (hs0 : Y ≤ s)
    (h0val : 2 ≤ H) (h1val : 2 ≤ W) (h2val : 2 ≤ Z) (h3val : 2 ≤ U) (h4val : 2 ≤ V) (h5 : 2 ≤ X) (h6 : 2 ≤ Y)
    (hmax : 4*B*H*W*Z*U*V*X*Y ≤ 2*(3*C*(H-1)*(W-1)*(Z-1)*(U-1)*(V-1)*(X-1)*(Y-1))) : False := by
  have hz0 : 31 ≤ z := by omega
  have h0 := core_sum hv hv0 (by omega) hwpr hw0 (by omega) hz hz0 a b c e
  have cp {u : ℕ} (hu : u.Prime) (hu0 : z < u) := core_coprime hv0 (by omega) hw0 (by omega) hu hz0 hu0 a b c e
  have cq {u : ℕ} (hu : u.Prime) (hu0 : p < u) :=
    not_dvd_extend i hu (cp hu (by omega)) hp.pos hu0
  have cr {u : ℕ} (hu : u.Prime) (hu0 : q < u) :=
    not_dvd_extend j hu (cq hu (by omega)) hq.pos hu0
  have cs := not_dvd_extend k hs (cr hs (by omega)) hr.pos (by omega)
  have h1sum := h0.extend hp (cp hp (by omega)) i
  have h2sum := h1sum.extend hq (cq hq (by omega)) j
  have h3sum := h2sum.extend hr (cr hr (by omega)) k
  have h4sum := h3sum.extend hs cs l
  rw [← hn] at h4sum
  have hnp : 0 < n := by
    rw [hn]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (Nat.mul_pos (by decide) (pow_pos (by decide) _)) (pow_pos hv.pos _)) (pow_pos hwpr.pos _)) (pow_pos hz.pos _))
      (pow_pos hp.pos _)) (pow_pos hq.pos _)) (pow_pos hr.pos _)) (pow_pos hs.pos _)
  unfold DivisorSum at h4sum
  rw [← Nat.insert_self_properDivisors hnp.ne', Finset.sum_insert Nat.self_notMem_properDivisors] at h4sum
  have hab : n < ∑ d ∈ n.properDivisors, d := hw.1
  have ub := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (le_rfl : (4*3:ℕ) ≤ 4*3) ha)
      (sigmaPE_mul_sub_lt_of_le h0val hv' b).le)
      (sigmaPE_mul_sub_lt_of_le h1val hw' c).le)
      (sigmaPE_mul_sub_lt_of_le h2val hz' e).le)
      (sigmaPE_mul_sub_lt_of_le h3val hp0 i).le)
      (sigmaPE_mul_sub_lt_of_le h4val hq0 j).le)
      (sigmaPE_mul_sub_lt_of_le h5 hr0 k).le)
      (sigmaPE_mul_sub_lt_of_le h6 hs0 l).le
  let D := 3*C*(H-1)*(W-1)*(Z-1)*(U-1)*(V-1)*(X-1)*(Y-1)
  have hu : (n + ∑ d ∈ n.properDivisors, d)*D ≤ n*(4*B*H*W*Z*U*V*X*Y) := by
    rw [h4sum,hn]
    dsimp only [D]
    norm_num at ub
    convert ub using 1 <;> ring
  have hd : 0 < D := by dsimp [D]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by positivity) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
  have hu' := hu.trans (Nat.mul_le_mul_left n hmax)
  change _ ≤ n*(2*D) at hu'
  rw [← mul_assoc n 2 D] at hu'
  exact (Nat.mul_lt_mul_of_pos_right (show n*2 < n + ∑ d ∈ n.properDivisors, d by omega) hd).not_ge hu'

private lemma last_margin {a b c e i j k v w z p q r : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e)
    (hv : 23 ≤ v) (hw : 29 ≤ w) (hz : 31 ≤ z)
    (hp : 37 ≤ p) (hq : 41 ≤ q) (hr : 43 ≤ r)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    220000000000 ≤ 3*5^a*v^b*w^c*z^e*p^i*q^j*r^k ∨
    4*sigmaPE 5 a*sigmaPE v b*sigmaPE w c*sigmaPE z e*sigmaPE p i*sigmaPE q j*sigmaPE r k+100 ≤
        2*(3*5^a*v^b*w^c*z^e*p^i*q^j*r^k) := by
  by_cases h : 220000000000 ≤ 3*5^a*v^b*w^c*z^e*p^i*q^j*r^k
  · exact Or.inl h
  right
  have ha1 : a = 2 := by
    by_contra! hn
    suffices 3*5^3*23^1*29^1*31^1*37^1*41^1*43^1 ≤
        3*5^a*v^b*w^c*z^e*p^i*q^j*r^k by omega
    gcongr <;> omega
  have hb1 : b = 1 := by
    by_contra! hn
    suffices 3*5^2*23^2*29^1*31^1*37^1*41^1*43^1 ≤
        3*5^a*v^b*w^c*z^e*p^i*q^j*r^k by omega
    gcongr <;> omega
  have hc1 : c = 1 := by
    by_contra! hn
    suffices 3*5^2*23^1*29^2*31^1*37^1*41^1*43^1 ≤
        3*5^a*v^b*w^c*z^e*p^i*q^j*r^k by omega
    gcongr <;> omega
  have he1 : e = 1 := by
    by_contra! hn
    suffices 3*5^2*23^1*29^1*31^2*37^1*41^1*43^1 ≤
        3*5^a*v^b*w^c*z^e*p^i*q^j*r^k by omega
    gcongr <;> omega
  have hi1 : i = 1 := by
    by_contra! hn
    suffices 3*5^2*23^1*29^1*31^1*37^2*41^1*43^1 ≤
        3*5^a*v^b*w^c*z^e*p^i*q^j*r^k by omega
    gcongr <;> omega
  have hj1 : j = 1 := by
    by_contra! hn
    suffices 3*5^2*23^1*29^1*31^1*37^1*41^2*43^1 ≤
        3*5^a*v^b*w^c*z^e*p^i*q^j*r^k by omega
    gcongr <;> omega
  have hk1 : k = 1 := by
    by_contra! hn
    suffices 3*5^2*23^1*29^1*31^1*37^1*41^1*43^2 ≤
        3*5^a*v^b*w^c*z^e*p^i*q^j*r^k by omega
    gcongr <;> omega
  subst a b c e i j k
  simp only [pow_one,show sigmaPE 5 2 = 31 by decide,show ∀ x, sigmaPE x 1 = x+1 by intro x; simp [sigmaPE,add_comm]]
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (show (v+1)*23 ≤ v*24 by omega) (show (w+1)*29 ≤ w*30 by omega))
    (show (z+1)*31 ≤ z*32 by omega)) (show (p+1)*37 ≤ p*38 by omega))
    (show (q+1)*41 ≤ q*42 by omega)) (show (r+1)*43 ≤ r*44 by omega)
  have hmin := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul hv hw) hz) hp) hq) hr
  generalize v+1 = v1, w+1 = w1, z+1 = z1, p+1 = p1, q+1 = q1, r+1 = r1 at hprod ⊢
  ring_nf at hprod hmin ⊢
  omega

private lemma last_lift {P T s l : ℕ} (hs : s.Prime) (hP : 72105 ≤ P)
    (hlarge : 220000000000 ≤ P ∨ T+100 ≤ 2*P)
    (hsize : P*s^l < 10^21) (hl : 1 ≤ l) (hab : 2*(P*s^l) < T*sigmaPE s l) :
    1000*(74+s*37) ≤ 810*P := by
  rcases hlarge with h|h
  · have h1 := (Nat.mul_le_mul h (Nat.le_self_pow (by omega : l ≠ 0) s)).trans_lt hsize
    omega
  · have h1 := ratio (t := s) (d := T*sigmaPE s l - 2*P*s^l) (m := P) (x := s^l)
      (S := T) (y := sigmaPE s l) (k := 1)
    have h2 : 2*P*s^l < T*sigmaPE s l := by rwa [mul_assoc]
    have h3 : 2*P*(s-1)^1 < T*s^1 := h1 (by omega) (by omega)
      (by simpa using (sigmaPE_mul_sub_lt_of_le hs.two_le le_rfl l).le) hs.two_le
    rw [pow_one, pow_one, Nat.mul_sub_left_distrib, mul_one] at h3
    have h4 := Nat.mul_le_mul_right s h
    rw [add_mul] at h4
    omega

private def tinySeed75 : List ℕ := [25,15,5,3,1]


private lemma tinyMany {n d : ℕ} (hcore : 75 ∣ n) (hn : 75 ≤ n) (hd : 0 < d) (hd' : d < 37)
    (hmod : d % 4 = 2) (hrep : d ∉ ([2,10,14,22] : List ℕ)) : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = d := by
  have hsub : tinySeed75.toFinset ⊆ n.properDivisors := by
    have ck : tinySeed75.all (fun x => decide (75 % x = 0 ∧ x < 75)) = true := by decide +kernel
    intro x hx
    obtain ⟨hxv,hlt⟩ := of_decide_eq_true (List.all_eq_true.mp ck x (List.mem_toFinset.mp hx))
    exact Nat.mem_properDivisors.mpr ⟨(Nat.dvd_of_mod_eq_zero hxv).trans hcore,hlt.trans_le hn⟩
  have hiv := validIvs_subsetSumIvs tinySeed75 (nodup_of_nodupBool (by decide +kernel : nodupBool tinySeed75 = true))
  simp only [List.mem_cons,List.not_mem_nil] at hrep
  obtain ⟨T,hT,ht⟩ : ∃ T ⊆ tinySeed75.toFinset, ∑ x ∈ T, x = d := by
    rcases (show d=6 ∨ d=18 ∨ d=26 ∨ d=30 ∨ d=34 by omega) with h|h|h|h|h
    · exact hiv (3,6) (by decide +kernel) _ (by omega) (by omega)
    · exact hiv (18,21) (by decide +kernel) _ (by omega) (by omega)
    · exact hiv (23,26) (by decide +kernel) _ (by omega) (by omega)
    · exact hiv (28,31) (by decide +kernel) _ (by omega) (by omega)
    · exact hiv (33,34) (by decide +kernel) _ (by omega) (by omega)
  exact ⟨T,hT.trans hsub,ht⟩

private lemma cover_finish {n P S s l : ℕ} (hc : Cover P) (hs : s.Prime) (hcop : ¬s ∣ P)
    (hP : 72105 ≤ P) (hbig : 220000000000 ≤ P ∨ S+100 ≤ 2*P)
    (hd : S < 2*P) (hs0 : 23 ≤ s) (hl : 1 ≤ l)
    (hn : n = P*s^l) (hsize : n < 10^21) (hσ : DivisorSum n (S*sigmaPE s l))
    (hw : n.Weird) (hlo : 37 ≤ S*sigmaPE s l - 2*n) : False := by
  subst n
  have hab : 2*(P*s^l) < S*sigmaPE s l := by omega
  obtain ⟨A,hA,hB,hiv⟩ := lift_cover l hc hs hcop (last_lift hs hP hbig hsize hl hab)
  have hs1 := sigmaPE_mul_sub_lt_of_le (by decide) hs0 l
  have hsig : S*sigmaPE s l*22 ≤ 46*(P*s^l) := by
    have h := Nat.mul_le_mul hd.le hs1.le
    convert h using 1 <;> ring
  have hnp : 72105 ≤ P*s^l := hP.trans (Nat.le_mul_of_pos_right _ (pow_pos hs.pos _))
  obtain ⟨T,hT,ht⟩ := hiv _ hlo (by omega)
  unfold DivisorSum at hσ
  exact hw.2 (pseudoperfect_of_complement (by omega) (by rw [hσ]; exact hab)
    (hT.trans hA) (by rw [hσ]; exact ht))

set_option maxHeartbeats 1800000 in
private lemma main_step {n v w z a b c e p q r s i j k l : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) 
    (hzz : (v,w,z) ∈ [(23, 29, 31), (23, 29, 37), (23, 29, 41), (23, 31, 37), (23, 31, 41), (29, 31, 37)]) (hz : z.Prime) (hz0 : 31 ≤ z) (hzp2 : z+2 ≤ p)
    (hv : v.Prime) (hv0 : 23 ≤ v) (hvw : v < w) (hodd : Odd n)
    (hqb : 41 ≤ q) (hrb : 43 ≤ r) (hp1 : p < 61)
    (hwpr : w.Prime) (hw0 : 29 ≤ w) (hwz : w < z) (hpfix : 37 ≤ p) (hpq : p < q) (hqr2 : q+2 ≤ r) (hrs : r < s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hn : n = 3*5^a*v^b*w^c*z^e*p^i*q^j*r^k*s^l)
    (hsize : n < 10^21) (hw : n.Weird) (hdef : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have hzp : z < p := by omega
  have hqr : q < r := by omega
  let m := 3*5^a*v^b*w^c*z^e
  let S := 4*sigmaPE 5 a*sigmaPE v b*sigmaPE w c*sigmaPE z e
  let P := m*p^i*q^j*r^k
  let T := S*sigmaPE p i*sigmaPE q j*sigmaPE r k
  have hsize' : m*p^i*q^j*r^k*s^l < 10^21 := hn ▸ hsize
  have hq0 : 23 ≤ q := by omega
  have hp0 : 23 ≤ p := by omega
  obtain ⟨ha',hb',hc',he',hi',hj'⟩ := aux_bounds ha hb hc he hv0 hw0 hz0 hpfix hqb hrb hrs hi hj hk hl hsize'
  have hd0 : 75 ∣ m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (Nat.mul_dvd_mul (dvd_refl 3) (Nat.pow_dvd_pow 5 ha)) _) _) _
  have hm : 1550775 ≤ m := by
    change 3*5^2*23^1*29^1*31^1 ≤ 3*5^a*v^b*w^c*z^e
    gcongr <;> omega
  have hPi := Nat.le_self_pow (by omega : i ≠ 0) p
  have hQj := Nat.le_self_pow (by omega : j ≠ 0) q
  have hRk := Nat.le_self_pow (by omega : k ≠ 0) r
  have hSl := Nat.le_self_pow (by omega : l ≠ 0) s
  have hm1 : 57378675 ≤ m*p^i := (by decide : 57378675 ≤ 1550775*37).trans (Nat.mul_le_mul hm ((by omega : 37 ≤ p).trans hPi))
  have hP : 72105 ≤ P := (show 72105 ≤ m by omega).trans ((Nat.le_mul_of_pos_right m (show 0 < p^i by omega)).trans
    ((Nat.le_mul_of_pos_right _ (show 0 < q^j by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))))
  have cp {u : ℕ} (hu : u.Prime) (hu0 : z < u) : ¬u ∣ m := core_coprime hv0 hvw hw0 hwz hu (by omega : 31 ≤ z) hu0 a b c e
  have cq {u : ℕ} (hu : u.Prime) (hu0 : p < u) : ¬u ∣ m*p^i :=
    not_dvd_extend i hu (cp hu (by omega)) hp.pos hu0
  have cr {u : ℕ} (hu : u.Prime) (hu0 : q < u) : ¬u ∣ m*p^i*q^j :=
    not_dvd_extend j hu (cq hu (by omega)) hq.pos hu0
  have cs : ¬s ∣ P := not_dvd_extend k hs (cr hs (by omega)) hr.pos hrs
  have h0 : DivisorSum m S := core_sum hv hv0 hvw hwpr hw0 hwz hz (by omega : 31 ≤ z) a b c e
  have h1 := h0.extend hp (cp hp (by omega)) i
  have h2 := h1.extend hq (cq hq hpq) j
  have h3 : DivisorSum P T := h2.extend hr (cr hr hqr) k
  have h4 : DivisorSum n (T*sigmaPE s l) := by rw [hn]; exact h3.extend hs cs l
  have hn' : n = P*s^l := hn
  have hnp : 0 < n := by rw [hn']; exact Nat.mul_pos (by omega) (pow_pos hs.pos _)
  have hab : 2*n < T*sigmaPE s l := by
    unfold DivisorSum at h4
    rw [← Nat.insert_self_properDivisors hnp.ne', Finset.sum_insert Nat.self_notMem_properDivisors] at h4
    have h : n < ∑ d ∈ n.properDivisors, d := hw.1
    omega
  have hpre := divisors_deficient hn' (by omega) (by omega) hdef
  have dd2 : m*p^i*q^j ∣ P := dvd_mul_right _ _
  have dd1 : m*p^i ∣ P := (dvd_mul_right _ _).trans dd2
  have dd0 : m ∣ P := (dvd_mul_right _ _).trans dd1
  have d0 := hpre dd0 h0
  have d1 := hpre dd1 h1
  have d2 := hpre dd2 h2
  have d3 := hpre dvd_rfl h3
  have hsize4 : m*(p^i*q^j*r^k*s^l) < 10^21 := by simpa only [mul_assoc] using hsize'
  have hab4 : 2*m*(p^i*q^j*r^k*s^l) < S*(sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by
    rw [hn'] at hab
    simpa only [P,T,mul_assoc] using hab
  have dp := hpre ((Nat.mul_dvd_mul dvd_rfl (dvd_pow_self p (by omega : i ≠ 0))).trans dd1)
    (h0.one hp (cp hp (by omega)))
  rw [← mul_assoc] at dp
  have dq := hpre ((Nat.mul_dvd_mul dvd_rfl (dvd_pow_self q (by omega : j ≠ 0))).trans dd2)
    (h1.one hq (cq hq hpq))
  rw [← mul_assoc] at dq
  have hr4 := ratio (Nat.sub_pos_of_lt hab4) (Nat.add_sub_of_le hab4.le)
    (ratio4 hp.two_le le_rfl hpq.le hqr.le hrs.le i j k l) hp.two_le
  have hgap {d : ℕ} := gap_certificate (d := d) hzz hzp ha ha' hb hb' hc hc' he he' rfl rfl hpfix hp1 hpq hqr hrs hi hj hk hl hsize4 hp dp hr4
  have hadd : 37 ≤ T*sigmaPE s l - 2*n := by
    let d := T*sigmaPE s l - 2*n
    by_contra! h
    change d < 37 at h
    have hpos : 0 < d := Nat.sub_pos_of_lt hab
    by_cases hd : d ∈ ([2,10,14,22] : List ℕ)
    · have heq : 2*m*(p^i*q^j*r^k*s^l)+d = S*(sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l) := by
        have hh : 2*n + d = T*sigmaPE s l := Nat.add_sub_of_le hab.le
        rw [hn'] at hh
        simpa only [P,T,m,S,mul_assoc] using hh
      refine one_false hq (by omega) hpq hqr hrs hj hj' hk hl d1 dq d2 hpos ?_ ?_
        (List.all_eq_true.mp (hgap hd (gcd_eq heq)) i (exp_mem hi hi'))
      · simpa only [mul_assoc] using hsize4
      · simpa only [mul_assoc] using heq
    · have hmn : m ∣ n := by rw [hn']; exact dvd_mul_of_dvd_left dd0 _
      have hnd := hd0.trans hmn
      have hmod : d % 4 = 2 := by
        have hd4 : 4 ∣ T*sigmaPE s l := by simp only [T,S,mul_assoc]; exact dvd_mul_right _ _
        obtain ⟨t,ht⟩ := hd4
        obtain ⟨u,hu⟩ := hodd
        unfold d
        omega
      obtain ⟨D,hD,hD'⟩ := tinyMany hnd (Nat.le_of_dvd hnp hnd) hpos h hmod hd
      unfold DivisorSum at h4
      exact hw.2 (pseudoperfect_of_complement hnp (by rw [h4]; exact hab) hD (by rw [h4]; exact hD'))
  have c1 : Cover (m*p^i) := lift_cover i (core_cover ha hb hc he hzz) hp (cp hp (by omega)) (by omega)
  have hq30 : q < 30000 := by
    by_contra! hh
    suffices 57378675*30000^1*30000^1*30000^1 ≤ m*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  have c4 : Cover (m*p^i*q^j) := lift_cover j c1 hq (cq hq hpq) (by omega)
  have hm2 : 2352525675 ≤ m*p^i*q^j := Nat.mul_le_mul hm1 (hqb.trans hQj)
  have hr1 : r < 1000000 := by
    by_contra! hh
    suffices 2352525675*1000000^1*1000000^1 ≤ m*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  have c5 : Cover P := lift_cover k c4 hr (cr hr hqr) (by omega)
  exact cover_finish c5 hs cs hP (last_margin ha hb hc he hv0 hw0 hz0 hpfix hqb hrb hi hj hk) d3 (by omega) hl hn' hsize h4 hw hadd

private lemma next_bound {b c x y : ℕ} (h : b ≤ x) (hxy : x+2 ≤ y) (hy : y.Prime)
    (hcheck : ∀ t : Fin c, b+2 ≤ t.val → ¬Nat.Prime t.val) : c ≤ y := by
  by_contra! hn
  exact hcheck ⟨y,hn⟩ (show b+2 ≤ y by omega) hy

private lemma triple_mem {v w z : ℕ} (hv : v.Prime) (hwpr : w.Prime) (hz : z.Prime)
    (hv23 : 23 ≤ v) (hw29 : 29 ≤ w) (hz31 : 31 ≤ z) (hvlt : v < 31) (hwlt : w < 37)
    (hzlt : z < 43) (hvw : v+2 ≤ w) (hwz : w+2 ≤ z) (hex : ¬(29 ≤ v ∧ 41 ≤ z)) :
    (v,w,z) ∈ [(23, 29, 31), (23, 29, 37), (23, 29, 41), (23, 31, 37), (23, 31, 41), (29, 31, 37)] := by
  have hvs : v=23 ∨ v=29 := by interval_cases v <;> revert hv <;> decide
  have hws : w=29 ∨ w=31 := by interval_cases w <;> revert hwpr <;> decide
  have hzs : z=31 ∨ z=37 ∨ z=41 := by interval_cases z <;> revert hz <;> decide
  rcases hvs with rfl|rfl <;> rcases hws with rfl|rfl <;> rcases hzs with rfl|rfl|rfl <;>
    first | decide | omega

end OddTwentyOneSevenPrimes

open OddTwentyOneSevenPrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro xs ys ⟨hxs,hys,hlen⟩ hgood n hnmax hw hdef
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨u,m⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨t,a⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs2 with rfl
  rcases h3 with ⟨_,rfl,_,heq⟩
  rcases h5 with ⟨_,rfl,ha,_⟩
  have hm : 1 = m := heq rfl
  subst m
  rcases ys with _ | ⟨⟨v,b⟩, _ | ⟨⟨w,c⟩, _ | ⟨⟨z,e⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  obtain ⟨hv21,_,hv,ov,hb,hvw,_,hwpr,ow,hc,hwz,_,hz,oz,he,hzp,_,hp,op,hi,hpq,_,hq,oq,hj,hqr,_,hr,orr,hk,hrs,_,hs,os,hl,_⟩ := hys
  change 21 ≤ v at hv21
  change v+2 ≤ w at hvw
  change v.Prime at hv
  change w+2 ≤ z at hwz
  change z+2 ≤ p at hzp
  change p+2 ≤ q at hpq
  change q+2 ≤ r at hqr
  change r+2 ≤ s at hrs
  change w.Prime at hwpr
  change z.Prime at hz
  change p.Prime at hp
  change q.Prime at hq
  change r.Prime at hr
  change s.Prime at hs
  have hn : n = 3*5^a*v^b*w^c*z^e*p^i*q^j*r^k*s^l := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  have hv23 : 23 ≤ v := by
    by_contra! h
    interval_cases v <;> revert hv <;> decide
  have hw29 : 29 ≤ w := next_bound hv23 hvw hwpr (by decide)
  have hz31 : 31 ≤ z := next_bound hw29 hwz hz (by decide)
  have hp37 : 37 ≤ p := next_bound hz31 hzp hp (by decide)
  have hq41 : 41 ≤ q := next_bound hp37 hpq hq (by decide)
  have hr43 : 43 ≤ r := next_bound hq41 hqr hr (by decide)
  have hs47 : 47 ≤ s := next_bound hr43 hrs hs (by decide)
  change 1 ≤ a at ha
  have ha2 : 2 ≤ a := by
    by_contra! h
    have ha1 : a = 1 := by omega
    subst a
    exact cap hv hv23 hvw hp hq hr hs hwpr hz hw29 hwz hzp hpq hqr hrs hn hw
      (by decide : sigmaPE 5 1 * 5 ≤ 5^1 * 6) (by decide) hv23 hw29 hz31 hp37 hq41 hr43 hs47
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ub {H W Z U V X Y : ℕ} := cap (H := H) (W := W) (Z := Z) (U := U) (V := V) (X := X) (Y := Y) hv hv23 hvw hp hq hr hs hwpr hz hw29 hwz hzp hpq hqr hrs hn hw
    (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 5) le_rfl a).le (by decide)
  have hvlt : v < 31 := by
    by_contra! hv31
    have hw37 : 37 ≤ w := next_bound hv31 hvw hwpr (by decide)
    have hz41 : 41 ≤ z := next_bound hw37 hwz hz (by decide)
    have hp43 : 43 ≤ p := next_bound hz41 hzp hp (by decide)
    have hq47 : 47 ≤ q := next_bound hp43 hpq hq (by decide)
    have hr53 : 53 ≤ r := next_bound hq47 hqr hr (by decide)
    have hs59 : 59 ≤ s := next_bound hr53 hrs hs (by decide)
    exact ub hv31 hw37 hz41 hp43 hq47 hr53 hs59
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hwlt : w < 37 := by
    by_contra! hw37
    have hz41 : 41 ≤ z := next_bound hw37 hwz hz (by decide)
    have hp43 : 43 ≤ p := next_bound hz41 hzp hp (by decide)
    have hq47 : 47 ≤ q := next_bound hp43 hpq hq (by decide)
    have hr53 : 53 ≤ r := next_bound hq47 hqr hr (by decide)
    have hs59 : 59 ≤ s := next_bound hr53 hrs hs (by decide)
    exact ub hv23 hw37 hz41 hp43 hq47 hr53 hs59
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hzlt : z < 43 := by
    by_contra! hz43
    have hp47 : 47 ≤ p := next_bound hz43 hzp hp (by decide)
    have hq53 : 53 ≤ q := next_bound hp47 hpq hq (by decide)
    have hr59 : 59 ≤ r := next_bound hq53 hqr hr (by decide)
    have hs61 : 61 ≤ s := next_bound hr59 hrs hs (by decide)
    exact ub hv23 hw29 hz43 hp47 hq53 hr59 hs61
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hplt : p < 61 := by
    by_contra! hp61
    exact ub (V := 61) (X := 61) (Y := 61) hv23 hw29 hz31 hp61 (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hex : ¬(29 ≤ v ∧ 41 ≤ z) := by
    rintro ⟨hv29,hz41⟩
    have hw31 : 31 ≤ w := by omega
    have hp43 : 43 ≤ p := next_bound hz41 hzp hp (by decide)
    have hq47 : 47 ≤ q := next_bound hp43 hpq hq (by decide)
    have hr53 : 53 ≤ r := next_bound hq47 hqr hr (by decide)
    have hs59 : 59 ≤ s := next_bound hr53 hrs hs (by decide)
    exact ub hv29 hw31 hz41 hp43 hq47 hr53 hs59
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have htr := triple_mem hv hwpr hz hv23 hw29 hz31 hvlt hwlt hzlt hvw hwz hex
  have hodd : Odd n := by
    rw [hn]
    exact ((((((((show Odd 3 by decide).mul ((show Odd 5 by decide).pow)).mul
      (ov.pow)).mul (ow.pow)).mul (oz.pow)).mul (op.pow)).mul (oq.pow)).mul (orr.pow)).mul (os.pow)
  exact main_step ha2 hb hc he hp hq hr hs htr hz hz31 hzp hv hv23 (by omega) hodd hq41 hr43 hplt
    hwpr hw29 (by omega) hp37 (by omega) hqr (by omega) hi hj hk hl hn hnmax hw hdef

