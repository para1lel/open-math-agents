import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H1.R1
-- Credit: @para1lel
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   (closes [(3, 2, false), (7, 1, false), (11, 1, false), (17, 1, false)] 19 4 (10 ^ 21) ∧     closes [(3, 2, false), (7, 1, false), (11, 1, false)] 21 5 (10 ^ 21) ∧     closes [(3, 2, false), (7, 1, false), (11, 1, false), (19, 1, false), (23, 1, false)] 25 3 (10 ^ 21) ∧     closes [(3, 2, true), (7, 1, false), (11, 1, false), (19, 1, false)] 29 4 (10 ^ 21) ∧     closes [(3, 3, false), (7, 1, false), (11, 1, false), (19, 1, false)] 45 4 (10 ^ 21)) →   ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →     3 ∣ n → n.primeFactors.card = 8 → 2 ≤ n.factorization 3 →     n.factorization 3 < 22 → ¬ 5 ∣ n → 7 ∣ n → 11 ∣ n → n.Pseudoperfect

-- Outside the five given branches the fourth prime is 13, or is 19
-- followed by a prime in [29,45). Build a central interval of subset sums
-- with disjoint layers. For 13 the gcd of twice the core and its divisor
-- sum bounds both the excess and the deficits of later prefixes.
-- For 19 check the remaining small gaps by modular inverses, a final
-- geometric sum, and the small-prefix deficits by a remainder bound.
-- The sigmaPE, merged interval, lifting and complement lemmas are adapted
-- from @adammcarter and @bdolan02 (PRs 235310 and 262023).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H3.R2.H4.R1.H3.lean (via LTS Wiki)

namespace OddElevenClosure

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

private def Cover (m : ℕ) : Prop :=
  ∃ A ⊆ m.properDivisors, 420*m ≤ 1000 * (∑ d ∈ A, d) ∧
    ∀ t, 7 ≤ t → t ≤ (∑ d ∈ A, d) - 7 → ∃ T ⊆ A, ∑ d ∈ T, d = t

private def grow : List ℕ → ℕ → Bool
  | [], _ => true
  | d :: ds, S => decide (d + 13 ≤ S) && grow ds (S+d)


private lemma grow_valid (ds : List ℕ) (ys : List ℕ) (hnd : (ds ++ ys).Nodup)
    (hg : grow ds ys.sum = true)
    (hy : ∀ t, 7 ≤ t → t ≤ ys.sum - 7 → ∃ T ⊆ ys.toFinset, ∑ d ∈ T, d = t) :
    ∀ t, 7 ≤ t → t ≤ (ds ++ ys).sum - 7 →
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
    by_cases hle : t ≤ ys.sum - 7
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

private def Layer (Z p : ℕ) (ds : List ℕ) : Prop :=
  1 ≤ p ∧ ds.Nodup ∧
  (∀ d ∈ ds, Z % d ≠ 0 ∧ (Z*p) % d = 0 ∧ d < Z*p) ∧
  grow ds (420*Z/1000) = true ∧ 420*(Z*p) ≤ 1000*(ds.sum+(420*Z/1000))

private lemma extend {Z m p : ℕ} {ds : List ℕ} (h0 : 0 < m) (hd : Z ∣ m)
    (hc : Cover m) (hl : Layer Z p ds) : Cover (m*p) := by
  obtain ⟨w,hw⟩ := hd
  have hw' : 0 < w := Nat.pos_of_ne_zero fun h => by simp [h] at hw; omega
  obtain ⟨hp,hnd,htests,hg,hs⟩ := hl
  obtain ⟨A,hA,hsize,hiv⟩ := hc
  let extra := ds.map (w * ·)
  have hs0 : w * (420*Z/1000) ≤ A.toList.sum := by
    rw [Finset.sum_toList]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 1000)
    rw [hw] at hsize
    have h := Nat.mul_le_mul_left w (Nat.div_mul_le_self (420*Z) 1000)
    rw [← mul_assoc] at h
    rw [mul_comm 1000]
    exact h.trans (show w*(420*Z) ≤ 1000*(∑ d ∈ A, d) by rwa [mul_left_comm,mul_comm w Z])
  have hnew : ∀ d ∈ extra, ¬d ∣ m ∧ d ∈ (m*p).properDivisors := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
    obtain ⟨hxm,hxd,hlt⟩ := htests x hx
    rw [hw, mul_comm Z w, mul_assoc]
    refine ⟨fun hv => hxm (Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_left hw' hv)), ?_⟩
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul dvd_rfl (Nat.dvd_of_mod_eq_zero hxd),
      Nat.mul_lt_mul_of_pos_left hlt hw'⟩
  have hnodup : (extra ++ A.toList).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hnd.map (fun _ _ h => Nat.eq_of_mul_eq_mul_left hw' h), Finset.nodup_toList _, ?_⟩
    intro d hd x hx hdx
    subst x
    exact (hnew d hd).1 (Nat.mem_properDivisors.mp (hA (Finset.mem_toList.mp hx))).1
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
    rw [mul_left_comm w 1000, mul_add, mul_left_comm w 420, ← mul_assoc w Z, mul_comm w Z] at h1
    omega
  · rw [hsum]
    apply grow_valid _ _ hnodup (grow_scaled hw' ds hg hs0)
    simpa using hiv

private lemma iterate_layer {Z m p : ℕ} {ds : List ℕ} (h0 : 0 < m) (hd : Z ∣ m)
    (hc : Cover m) (hl : Layer Z p ds) (e : ℕ) : Cover (m*p^e) := by
  induction e with
  | zero => simpa using hc
  | succ e ih =>
    rw [pow_succ, ← mul_assoc]
    exact extend (Nat.mul_pos h0 (pow_pos hl.1 _)) (dvd_mul_of_dvd_left hd _) ih hl

private def initial13 : List ℕ :=
  [3003,1287,1001,819,693,429,273,231,143,117,99,91,77,63,39,33,21,13,11,9,7,3,1]

private lemma initial13_cover : Cover 9009 := by
  have hn := nodup_of_nodupBool (by decide +kernel : nodupBool initial13 = true)
  have hsum : (∑ d ∈ initial13.toFinset, d) = 8463 := by
    rw [List.sum_toFinset _ hn]; simp only [List.map_id_fun']; decide +kernel
  have hsub : initial13.toFinset ⊆ (9009 : ℕ).properDivisors := by
    have ck : initial13.all (fun d => decide (9009 % d = 0 ∧ d < 9009)) = true := by decide +kernel
    intro d hd
    obtain ⟨hdv,hlt⟩ := of_decide_eq_true (List.all_eq_true.mp ck d (List.mem_toFinset.mp hd))
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hdv,hlt⟩
  have hmid : (7,8456) ∈ subsetSumIvs initial13 := by decide +kernel
  refine ⟨_, hsub, by omega, ?_⟩
  rw [hsum]
  exact fun t ht ht' => validIvs_subsetSumIvs initial13 hn _ hmid t ht ht'

private lemma core_cover13 {a b c e : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e) :
    Cover (3^a*7^b*11^c*13^e) := by
  have l7 : Layer 9009 7 [49,147,441,539,637,1617,1911,4851,5733,7007,21021] := by
    unfold Layer; decide +kernel
  have l11 : Layer 9009 11 [121,363,847,1089,1573,2541,4719,7623,11011,14157,33033] := by
    unfold Layer; decide +kernel
  have lz : Layer 9009 13 [169,507,1183,1521,1859,3549,5577,10647,13013,16731,39039] := by
    unfold Layer; decide +kernel
  have l3 : Layer 9009 3 [27,189,297,351,2079,2457,3861] := by unfold Layer; decide +kernel
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le he
  have c3 := iterate_layer (by decide) dvd_rfl initial13_cover l3 a
  have c7 := iterate_layer (by positivity) (by simp) c3 l7 b
  have c11 := iterate_layer (by positivity) (by simp [mul_assoc]) c7 l11 c
  have cz := iterate_layer (by positivity) (by simp [mul_assoc]) c11 lz e
  convert cz using 1
  ring

private def initial19 : List ℕ :=
  [13167,5643,4389,3591,2079,1881,1463,1197,693,627,513,399,297,231,209,189,171,133,99,77,63,57,33,27,21,19,11,9,7,3,1]

private lemma initial19_cover : Cover 39501 := by
  have hn := nodup_of_nodupBool (by decide +kernel : nodupBool initial19 = true)
  have hsum : (∑ d ∈ initial19.toFinset, d) = 37299 := by
    rw [List.sum_toFinset _ hn]; simp only [List.map_id_fun']; decide +kernel
  have hsub : initial19.toFinset ⊆ (39501 : ℕ).properDivisors := by
    have ck : initial19.all (fun d => decide (39501 % d = 0 ∧ d < 39501)) = true := by decide +kernel
    intro d hd
    obtain ⟨hdv,hlt⟩ := of_decide_eq_true (List.all_eq_true.mp ck d (List.mem_toFinset.mp hd))
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hdv,hlt⟩
  have hmid : (7,37292) ∈ subsetSumIvs initial19 := by decide +kernel
  refine ⟨_, hsub, by omega, ?_⟩
  rw [hsum]
  exact fun t ht ht' => validIvs_subsetSumIvs initial19 hn _ hmid t ht ht'

private lemma core_cover19 {a b c e : ℕ} (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e) :
    Cover (3^a*7^b*11^c*19^e) := by
  have l7 : Layer 39501 7 [49,147,441,539,931,1323,1617,2793,4851,8379,10241,14553,25137,30723,92169] := by
    unfold Layer; decide +kernel
  have l11 : Layer 39501 11 [121,363,847,1089,2299,2541,3267,6897,7623,16093,20691,22869,48279,62073,144837] := by
    unfold Layer; decide +kernel
  have lz : Layer 39501 19 [361,1083,2527,3249,3971,7581,9747,11913,22743,27797,35739,68229,83391,107217,250173] := by
    unfold Layer; decide +kernel
  have l3 : Layer 39501 3 [81,567,891,1539,6237,10773,16929] := by unfold Layer; decide +kernel
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le he
  have c3 := iterate_layer (by decide) dvd_rfl initial19_cover l3 a
  have c7 := iterate_layer (by positivity) (by simp) c3 l7 b
  have c11 := iterate_layer (by positivity) (by simp [mul_assoc]) c7 l11 c
  have cz := iterate_layer (by positivity) (by simp [mul_assoc]) c11 lz e
  convert cz using 1
  ring

private lemma lift_cover {m p : ℕ} (a : ℕ) (hc : Cover m) (hp : p.Prime)
    (hcop : ¬p ∣ m) (hsize : 1000 * (14 + p * 7) ≤ 420*m) : Cover (m * p^a) := by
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

private def smallPrimes := 223092870
private def candidates (u : ℕ) := (List.range u).filter fun p => decide (29 ≤ p ∧ p.gcd smallPrimes = 1)

private def below (m S t : ℕ) : Bool :=
  decide (2*m*(t-1)^3 ≥ S*t^3 ∨ 10^21 ≤ m*t^3)

private def belowTwo (m S t : ℕ) : Bool :=
  decide (2*m*(t-1)^2 ≥ S*t^2 ∨ 10^21 ≤ m*t^2)

private def exps := (List.range 9).map (· + 1)

private def checkLast (r m S d : ℕ) : Bool :=
  decide (10^21 ≤ m*r ∨ 2*m ≤ S) ||
  let D := 2*m-S
  let s := S / D + 1
  decide (d < S ∧ (S-d) % D ≠ 0) &&
    (decide (10^21 ≤ m*s^2) || exps.all fun l => decide (2*m*s^l+d ≠ S*sigmaPE s l))

private def euclid (t : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel+1, a, b, u, v =>
    if b = 0 then u else euclid t fuel b (a % b) v ((u + t - (a/b*v) % t) % t)

-- At a large two-prime prefix, the first modular representative may be
-- the only one below the size bound. If x < q^3 then both exponents are
-- one, so (y-x-1)^2-4*x is a square, in particular modulo 7.
private def excluded (q x y : ℕ) : Bool :=
  decide (x % 3 = 0) || (decide (x < q^3) && (List.range 3).all fun u =>
    decide ((y-x-1)^2 % 3 ≠ (u^2+4*x) % 3))

private def checkTwo (q m S d : ℕ) : Bool :=
  let g := Nat.gcd (2*m) S
  decide (10^21 ≤ m*q^2 ∨ 2*m ≤ S ∨ d % g ≠ 0) ||
  let w := euclid S 128 S (2*m) 0 (S-1)
  decide (0 < g ∧ (2*m*w+g) % S = 0 ∧ g*10^21 ≤ m*((w*d)%S)) ||
  (decide (0 < g ∧ (2*m*w+g) % S = 0 ∧ g*10^21 ≤ m*S) &&
    let x := ((w*d)%S)/g
    excluded q x ((2*m*x+d)/S)) ||
  (belowTwo m S (if q = 283 then 32000 else 5000) && (candidates (if q = 283 then 32000 else 5000)).all fun r =>
    decide (r ≤ q ∨ 2*m*r ≤ S*(r+1)) || belowTwo m S r ||
      exps.all fun k => checkLast r (m*r^k) (S*sigmaPE r k) d)

private def checkOne (p m S d : ℕ) : Bool :=
  let g := Nat.gcd (2*m) S
  decide (10^21 ≤ m*p^3 ∨ 2*m ≤ S ∨ d % g ≠ 0) ||
  let w := euclid S 128 S (2*m) 0 (S-1)
  decide (0 < g ∧ (2*m*w+g) % S = 0 ∧ g*10^21 ≤ m*((w*d)%S)) ||
  (below m S 3500 && (candidates 3500).all fun q =>
    decide (q ≤ p ∨ 2*m*q ≤ S*(q+1)) || below m S q ||
      exps.all fun j => checkTwo q (m*q^j) (S*sigmaPE q j) d)

private def checkGap (p m S d : ℕ) : Bool :=
  decide (d % Nat.gcd (2*m) S ≠ 0 ∨ 2*m*(p-1)^4 ≥ S*p^4 ∨ 2*m*p ≤ S*(p+1)) ||
    exps.all fun i => checkOne p (m*p^i) (S*sigmaPE p i) d

set_option maxHeartbeats 5000000 in
private lemma core19_ok : ((List.range 11).map (· + 1)).all (fun e =>
    let m := 2079*19^e
    let S := 3840*sigmaPE 19 e
    (candidates 45).all fun p => [2,5,6].all fun d => checkGap p m S d) = true := by
  decide +kernel

private lemma prefix19_ok : ((List.range 11).map (· + 1)).all (fun e =>
    (candidates 45).all fun p => exps.all fun i =>
      let M := 2079*19^e*p^i
      let A := 3840*sigmaPE 19 e*sigmaPE p i
      decide (p < 37 ∨ 2*M ≤ A ∨ 100000000 ≤ M) ||
        (decide (A + 120 ≤ 2*M ∧ 2*M*44 ≤ A*45) && (List.range 320).all fun q =>
          let B := A*(q+1)
          let D := 2*M*q-B
          decide (q < 37 ∨ 2*M*q ≤ B ∨ (160000000 ≤ M*q ∧ B%D+38 ≤ D)))) = true := by
  decide +kernel

private lemma core13_ok : ((List.range 20).map (· + 2)).all (fun a =>
    ((List.range 15).map (· + 1)).all fun b => ((List.range 13).map (· + 1)).all fun c =>
    ((List.range 11).map (· + 1)).all fun e =>
      let m := 3^a*7^b*11^c*13^e
      let S := sigmaPE 3 a*sigmaPE 7 b*sigmaPE 11 c*sigmaPE 13 e
      let g := Nat.gcd (2*m) S
      decide (10^21 ≤ m*37^4 ∨ 2*m ≤ S) ||
        decide (2*m*(m/20-1)^4 ≥ S*(m/20)^4 ∧ 7 ≤ g ∧ (42 ≤ g ∨ 2600000 ≤ m) ∧
        (120 ≤ g ∨ 120000 ≤ m ∨ (m = 27027 ∧ S = 53760)))) = true := by
  decide +kernel


private lemma coprime_small {p : ℕ} (hp : p.Prime) (hl : 29 ≤ p) : p.Coprime smallPrimes := by
  have hsmall (k : ℕ) (hk : 0 < k) (hk' : k ≤ 23) : p.Coprime k :=
    hp.coprime_iff_not_dvd.mpr (fun h => (show k < p by omega).not_ge (Nat.le_of_dvd hk h))
  change p.Coprime (2*3*5*7*11*13*17*19*23)
  repeat' first | apply Nat.Coprime.mul_right | exact hsmall _ (by decide) (by decide)

private lemma candidate_mem {p u : ℕ} (hh : p < u) (hp : p.Prime) (hl : 29 ≤ p) :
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

private lemma last_false {r s l m S d : ℕ} (hs : s.Prime) (hrs : r < s)
    (hl : 1 ≤ l) (hl' : l < 10) (hd : 0 < d) (hlow : S < 2*m)
    (hsize : m*s^l < 10^21) (he : 2*m*s^l+d = S*sigmaPE s l)
    (hck : checkLast r m S d = true) : False := by
  have hsmall := (Nat.mul_le_mul_left m (hrs.le.trans (Nat.le_self_pow (by omega : l ≠ 0) _))).trans_lt hsize
  have hratio := ratio (k := 1) hd he
    (show sigmaPE s l*(s-1)^1 ≤ s^l*s^1 by simpa using (sigmaPE_mul_sub_lt_of_le hs.two_le le_rfl l).le)
    hs.two_le
  simp only [checkLast, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hck
  rcases hck with (h|h)|⟨⟨hSd,hmod⟩,hh⟩
  · exact hsmall.not_ge h
  · exact hlow.not_ge h
  let D := 2*m-S
  have hD : 0 < D := Nat.sub_pos_of_lt hlow
  by_cases hl1 : l = 1
  · subst l
    simp only [pow_one, show sigmaPE s 1 = s+1 by simp [sigmaPE,add_comm],mul_add,mul_one] at he
    have hdiv : S-d = (2*m-S)*s := by rw [Nat.mul_sub_right_distrib]; omega
    exact hmod (by rw [hdiv,Nat.mul_mod_right])
  have upper : D*s < 2*m := by
    rw [pow_one, pow_one, Nat.mul_sub_left_distrib, mul_one] at hratio
    dsimp only [D]
    rw [Nat.mul_sub_right_distrib]
    omega
  have lower : S < D*s := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ l)
    rw [add_comm] at hu
    subst l
    have h1 : sigmaPE s (u+2) = sigmaPE s u + s^(u+1) + s^(u+2) := rfl
    rw [h1,mul_add,mul_add] at he
    have h2 := Nat.le_mul_of_pos_right S (sigmaPE_pos s u)
    apply Nat.lt_of_mul_lt_mul_right (a := s^(u+1))
    rw [mul_assoc D, ← pow_succ']
    dsimp only [D]
    rw [Nat.sub_mul]
    change S * s^(u+1) < 2*m * s^(u+2) - S * s^(u+2)
    omega
  have hs1 : s = S / D + 1 := by
    have ht := (Nat.div_lt_iff_lt_mul hD).mpr (by rw [mul_comm]; exact lower : S < s*D)
    have ht' : s-1 ≤ S / D := by
      apply (Nat.le_div_iff_mul_le hD).mpr
      rw [mul_comm, Nat.mul_sub_left_distrib, mul_one]
      dsimp only [D] at *
      omega
    omega
  dsimp only [D] at hs1
  rw [← hs1] at hh
  rcases hh with h|h
  · exact hsize.not_ge (h.trans (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hs.pos (by omega))))
  · exact (of_decide_eq_true (List.all_eq_true.mp h l (exp_mem hl hl'))) he

private lemma not_excluded {q r s k l : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hq : 29 ≤ q) (hqr : q < r) (hrs : r < s) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    excluded q (r^k*s^l) (sigmaPE r k*sigmaPE s l) ≠ true := by
  intro h
  simp only [excluded,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with h|⟨h,hns⟩
  · rcases Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h) with h|h
    · exact (show r ≠ 3 by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp
        (Nat.prime_three.dvd_of_dvd_pow h)).symm
    · exact (show s ≠ 3 by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hs).mp
        (Nat.prime_three.dvd_of_dvd_pow h)).symm
  have hk' : k = 1 := by
    by_contra! hu
    rw [show q^3 = q^2*q^1 by ring] at h
    exact h.not_ge (by gcongr <;> omega)
  have hl' : l = 1 := by
    by_contra! hu
    rw [show q^3 = q^1*q^2 by ring] at h
    exact h.not_ge (by gcongr <;> omega)
  subst k; subst l
  have he : sigmaPE r 1*sigmaPE s 1 - r^1*s^1 - 1 = s+r := by
    have hh : sigmaPE r 1*sigmaPE s 1 = r^1*s^1 + (s+r+1) := by simp [sigmaPE]; ring
    omega
  have hsquare : (s+r)^2 = (s-r)^2 + 4*(r^1*s^1) := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hrs.le
    rw [hd,Nat.add_sub_cancel_left]; ring
  have htest := of_decide_eq_true (List.all_eq_true.mp hns ((s-r)%3)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
  apply htest
  rw [he, hsquare, Nat.add_mod, Nat.add_mod (((s-r)%3)^2), ← Nat.pow_mod (s-r) 2 3]

private lemma two_false {q r s k l m S d : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hq : 29 ≤ q) (hqr : q < r) (hrs : r < s)
    (hk : 1 ≤ k) (hk' : k < 10) (hl : 1 ≤ l) (hl' : l < 10)
    (hdef : S < 2*m) (hdef1 : S*(r+1) < 2*m*r)
    (hdef2 : S*sigmaPE r k < 2*(m*r^k)) (hd : 0 < d)
    (hsize : m*(r^k*s^l) < 10^21)
    (he : 2*m*(r^k*s^l)+d = S*(sigmaPE r k * sigmaPE s l))
    (hck : checkTwo q m S d = true) : False := by
  let x := r^k*s^l
  let g := Nat.gcd (2*m) S
  let w := euclid S 128 S (2*m) 0 (S-1)
  have hbound {t : ℕ} (ht : 2 ≤ t) (htr : t ≤ r) : belowTwo m S t = false := by
    have h1 := ratio hd he (ratio2 ht htr hrs.le k l) ht
    have h2 : t^2 ≤ x := by
      rw [sq]
      exact Nat.mul_le_mul (htr.trans (Nat.le_self_pow (by omega) _))
        ((by omega : t ≤ s).trans (Nat.le_self_pow (by omega) _))
    have h3 := (Nat.mul_le_mul_left m h2).trans_lt hsize
    simp [belowTwo,h1.not_ge]; exact h3
  have hx : q^2 ≤ x := by
    rw [sq]
    exact Nat.mul_le_mul (hqr.le.trans (Nat.le_self_pow (by omega) _))
      ((by omega : q ≤ s).trans (Nat.le_self_pow (by omega) _))
  have hsmall := (Nat.mul_le_mul_left m hx).trans_lt hsize
  simp only [checkTwo, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hck
  rcases hck with (h|h|h)|(⟨hg,hmod,hbad⟩|⟨⟨hg,hmod,hbad⟩,hex⟩)|⟨hmax,hsieve⟩
  · exact hsmall.not_ge h
  · exact hdef.not_ge h
  · exact h (gcd_eq he)
  · have hr0 : g*x % S = w*d % S := inverse he hmod
    have hlt : m*(g*x) < g*10^21 := by rw [mul_left_comm]; exact Nat.mul_lt_mul_of_pos_left hsize hg
    have h0 : w*d % S ≤ g*x := hr0 ▸ Nat.mod_le (g*x) S
    exact hlt.not_ge (hbad.trans (Nat.mul_le_mul_left m h0))
  · have hr0 : g*x % S = w*d % S := inverse he hmod
    have hlt : m*(g*x) < g*10^21 := by rw [mul_left_comm]; exact Nat.mul_lt_mul_of_pos_left hsize hg
    have hxS := Nat.lt_of_mul_lt_mul_left (hlt.trans_le hbad)
    have hS := Nat.zero_lt_of_lt hxS
    have hdv : w*d % S / g = x := by rw [← hr0,Nat.mod_eq_of_lt hxS,Nat.mul_div_cancel_left _ hg]
    change excluded q (w*d % S / g) ((2*m*(w*d % S / g)+d)/S) = true at hex
    rw [hdv, show 2*m*x+d = S*(sigmaPE r k*sigmaPE s l) from he,Nat.mul_div_cancel_left _ hS] at hex
    exact not_excluded hr hs hq hqr hrs hk hl hex
  have hr' : r < (if q = 283 then 32000 else 5000) := by
    by_contra! hh
    rw [hbound (by split <;> decide) hh] at hmax
    contradiction
  have hckr := List.all_eq_true.mp hsieve r (candidate_mem hr' hr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, hbound hr.two_le le_rfl] at hckr
  rcases hckr with ((h|h)|h)|h
  · omega
  · exact hdef1.not_ge h
  · exact Bool.false_ne_true h
  refine last_false hs hrs hl hl' hd hdef2 ?_ ?_ (List.all_eq_true.mp h k (exp_mem hk hk'))
  · simpa only [mul_assoc] using hsize
  · simpa only [mul_assoc] using he

private lemma one_false {p q r s j k l m S d : ℕ} (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp : 29 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hj : 1 ≤ j) (hj' : j < 10) (hk : 1 ≤ k) (hk' : k < 10) (hl : 1 ≤ l) (hl' : l < 10)
    (hdef : S < 2*m) (hdef1 : S*(q+1) < 2*m*q)
    (hdef2 : S*sigmaPE q j < 2*(m*q^j))
    (hdef3 : S*sigmaPE q j*(r+1) < 2*(m*q^j)*r)
    (hdef4 : S*sigmaPE q j*sigmaPE r k < 2*(m*q^j*r^k)) (hd : 0 < d)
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
  have hq' : q < 3500 := by
    by_contra! hh
    rw [hbound (by decide) hh] at hmax
    contradiction
  have hckq := List.all_eq_true.mp hsieve q (candidate_mem hq' hq (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, hbound hq.two_le le_rfl] at hckq
  rcases hckq with ((h|h)|h)|h
  · omega
  · exact hdef1.not_ge h
  · exact Bool.false_ne_true h
  refine two_false hr hs (by omega) hqr hrs hk hk' hl hl' hdef2 hdef3 hdef4 hd
    ?_ ?_ (List.all_eq_true.mp h j (exp_mem hj hj'))
  · simpa only [mul_assoc] using hsize
  · simpa only [mul_assoc] using he

private lemma gap_false {e p q r s i j k l m S d : ℕ}
    (he0 : 1 ≤ e) (he' : e < 12)
    (hm : m = 2079*19^e) (hS0 : S = 3840*sigmaPE 19 e)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp0 : 37 ≤ p) (hp1 : p < 45) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hi : 1 ≤ i) (hi' : i < 10) (hj : 1 ≤ j) (hj' : j < 10) (hk : 1 ≤ k) (hk' : k < 10) (hl : 1 ≤ l) (hl' : l < 10)
    (hdef1 : S*(p+1) < 2*m*p)
    (hdef2 : S*sigmaPE p i < 2*(m*p^i))
    (hdef3 : S*sigmaPE p i*(q+1) < 2*(m*p^i)*q)
    (hdef4 : S*sigmaPE p i*sigmaPE q j < 2*(m*p^i*q^j))
    (hdef5 : S*sigmaPE p i*sigmaPE q j*(r+1) < 2*(m*p^i*q^j)*r)
    (hdef6 : S*sigmaPE p i*sigmaPE q j*sigmaPE r k < 2*(m*p^i*q^j*r^k))
    (hd : 0 < d) (hd' : d ∈ ([2,5,6] : List ℕ))
    (hsize : m*(p^i*q^j*r^k*s^l) < 10^21)
    (he : 2*m*(p^i*q^j*r^k*s^l)+d = S*(sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l)) : False := by
  have ce := List.all_eq_true.mp core19_ok e (List.mem_map.mpr ⟨e-1,List.mem_range.mpr (by omega),by omega⟩)
  have cp := List.all_eq_true.mp ce p (candidate_mem hp1 hp (by omega))
  have hf := List.all_eq_true.mp cp d hd'
  rw [← hm,← hS0] at hf
  have hpt : 29 ≤ p := by omega
  have hr4 := ratio hd he (ratio4 hp.two_le le_rfl hpq.le hqr.le hrs.le i j k l) hp.two_le
  simp only [checkGap, Bool.or_eq_true, decide_eq_true_eq] at hf
  rcases hf with (h|h|h)|h
  · exact h (gcd_eq he)
  · exact hr4.not_ge h
  · exact hdef1.not_ge h
  refine one_false hq hr hs hpt hpq hqr hrs hj hj' hk hk' hl hl' hdef2 hdef3 hdef4 hdef5 hdef6 hd
    ?_ ?_ (List.all_eq_true.mp h i (exp_mem hi hi'))
  · simpa only [mul_assoc] using hsize
  · simpa only [mul_assoc] using he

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

private lemma core_sum {z : ℕ} (hz : z.Prime) (hz0 : 11 < z) (a b c e : ℕ) :
    DivisorSum (3^a*7^b*11^c*z^e) (sigmaPE 3 a*sigmaPE 7 b*sigmaPE 11 c*sigmaPE z e) := by
  let L : List (ℕ × ℕ) := [(3,a),(7,b),(11,c),(z,e)]
  have hpr : ∀ x ∈ L, x.1.Prime := by
    intro x hx
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> dsimp only <;> first | exact hz | decide
  have hsig := sum_divisors_eq_prod_sigmaPE L hpr (by simp [L]; omega)
  simpa only [DivisorSum,L,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one,mul_assoc] using hsig

private lemma DivisorSum.extend {p m S : ℕ} (h : DivisorSum m S) (hp : p.Prime)
    (hc : ¬p ∣ m) (e : ℕ) : DivisorSum (m*p^e) (S*sigmaPE p e) := by
  unfold DivisorSum at *
  rw [sum_divisors_mul_coprime ((hp.coprime_iff_not_dvd.mpr hc).symm.pow_right e),
    sum_divisors_prime_pow_eq_sigmaPE hp, h]

private lemma DivisorSum.one {p m S : ℕ} (h : DivisorSum m S) (hp : p.Prime)
    (hc : ¬p ∣ m) : DivisorSum (m*p) (S*(p+1)) := by
  simpa [sigmaPE,add_comm] using h.extend hp hc 1

private lemma core_coprime {z p : ℕ} (hz : 11 < z) (hp : p.Prime) (hp0 : z < p) (a b c e : ℕ) :
    ¬p ∣ 3^a*7^b*11^c*z^e := by
  apply not_dvd_extend e hp _ (by omega) hp0
  apply not_dvd_extend c hp _ (by decide) (by omega)
  apply not_dvd_extend b hp _ (by decide) (by omega)
  exact fun h => (show 3 < p by omega).not_ge (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h))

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

private lemma aux_bounds {z a b c e p q r s i j k l : ℕ}
    (hz : 13 ≤ z) (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e)
    (hp : 37 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hsize : 3^a*7^b*11^c*z^e*p^i*q^j*r^k*s^l < 10^21) :
    a < 25 ∧ b < 16 ∧ c < 14 ∧ e < 12 ∧ i < 10 ∧ j < 10 ∧ k < 10 ∧ l < 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · by_contra! h
    suffices 3^25*7^1*11^1*13^1*37^1*37^1*37^1*37^1 ≤
        3^a*7^b*11^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! h
    suffices 3^2*7^16*11^1*13^1*37^1*37^1*37^1*37^1 ≤
        3^a*7^b*11^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! h
    suffices 3^2*7^1*11^14*13^1*37^1*37^1*37^1*37^1 ≤
        3^a*7^b*11^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! h
    suffices 3^2*7^1*11^1*13^12*37^1*37^1*37^1*37^1 ≤
        3^a*7^b*11^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! h
    suffices 3^2*7^1*11^1*13^1*37^10*37^1*37^1*37^1 ≤
        3^a*7^b*11^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! h
    suffices 3^2*7^1*11^1*13^1*37^1*37^10*37^1*37^1 ≤
        3^a*7^b*11^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega

  · by_contra! h
    suffices 3^2*7^1*11^1*13^1*37^1*37^1*37^10*37^1 ≤
        3^a*7^b*11^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! h
    suffices 3^2*7^1*11^1*13^1*37^1*37^1*37^1*37^10 ≤
        3^a*7^b*11^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega

private lemma next_deficit {m S r d : ℕ} (hdef : S < 2*m) (hd : S*(r+1) < 2*m*r)
    (hck : S % (2*m-S) + d ≤ 2*m-S) : S*(r+1)+d ≤ 2*m*r := by
  have hdiv : S / (2*m-S) < r := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    rw [mul_comm r, Nat.mul_sub_right_distrib]
    rw [mul_add, mul_one] at hd
    omega
  have h1 := Nat.mul_le_mul_left (2*m-S) (show S / (2*m-S) + 1 ≤ r by omega)
  rw [mul_add, mul_one, Nat.mul_sub_right_distrib (2*m) S r] at h1
  have h2 := Nat.mod_add_div S (2*m-S)
  rw [mul_add, mul_one]
  omega

private def Margins (M A q j r k : ℕ) : Prop :=
  (4400000 ≤ M ∨ A+120 ≤ 2*M) ∧
  (160000000 ≤ M*q^j ∨ A*sigmaPE q j+120 ≤ 2*(M*q^j)) ∧
  (130000000000 ≤ M*q^j*r^k ∨ A*sigmaPE q j*sigmaPE r k+38 ≤ 2*(M*q^j*r^k))

private lemma gcd_margin {m S u v D : ℕ} (h : S*v < 2*m*u) (hl : D ≤ Nat.gcd (2*m) S) :
    S*v+D ≤ 2*m*u := by
  have hd := Nat.dvd_sub (dvd_mul_of_dvd_left (Nat.gcd_dvd_left (2*m) S) u)
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_right (2*m) S) v)
  have := hl.trans (Nat.le_of_dvd (Nat.sub_pos_of_lt h) hd)
  omega

private lemma bounds13 {a b c e p q r s i j k l m S : ℕ}
    (ha : 2 ≤ a) (ha' : a < 22) (hb : 1 ≤ b) (hb' : b < 16)
    (hc : 1 ≤ c) (hc' : c < 14) (he : 1 ≤ e) (he' : e < 12)
    (hm : m = 3^a*7^b*11^c*13^e) (hS : S = sigmaPE 3 a*sigmaPE 7 b*sigmaPE 11 c*sigmaPE 13 e)
    (hp0 : 37 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (d0 : S < 2*m) (dp : S*(p+1) < 2*m*p)
    (d1 : S*sigmaPE p i < 2*(m*p^i))
    (d2 : S*sigmaPE p i*sigmaPE q j < 2*(m*p^i*q^j))
    (d3 : S*sigmaPE p i*sigmaPE q j*sigmaPE r k < 2*(m*p^i*q^j*r^k))
    (hsize : m*(p^i*q^j*r^k*s^l) < 10^21)
    (hab : 2*m*(p^i*q^j*r^k*s^l) < S*(sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l)) :
    p < m/20 ∧ 7 ≤ Nat.gcd (2*m) S ∧ Margins (m*p^i) (S*sigmaPE p i) q j r k := by
  have ca := List.all_eq_true.mp core13_ok a (List.mem_map.mpr ⟨a-2,List.mem_range.mpr (by omega),by omega⟩)
  have cb := List.all_eq_true.mp ca b (List.mem_map.mpr ⟨b-1,List.mem_range.mpr (by omega),by omega⟩)
  have cc := List.all_eq_true.mp cb c (List.mem_map.mpr ⟨c-1,List.mem_range.mpr (by omega),by omega⟩)
  have ce := List.all_eq_true.mp cc e (List.mem_map.mpr ⟨e-1,List.mem_range.mpr (by omega),by omega⟩)
  have hpow : m*37^4 < 10^21 := by
    refine lt_of_le_of_lt ?_ hsize
    rw [show 37^4 = 37^1*37^1*37^1*37^1 by decide]
    gcongr <;> omega
  simp only [← hm,← hS,Bool.or_eq_true,decide_eq_true_eq] at ce
  obtain ⟨hbound,hg,hg',hg''⟩ := ce.resolve_left (by omega)
  have hmin : 9009 ≤ m := by
    rw [hm]
    change 3^2*7^1*11^1*13^1 ≤ _
    gcongr <;> omega
  have hp : p < m/20 := by
    by_contra! h
    exact hbound.not_gt (ratio (Nat.sub_pos_of_lt hab) (Nat.add_sub_of_le hab.le)
      (ratio4 (by omega) h hpq.le hqr.le hrs.le i j k l) (by omega))
  simp only [← mul_assoc 2] at d1 d2 d3
  have hbig : 120 ≤ Nat.gcd (2*m) S ∨ 4400000 ≤ m*p^i := by
    rcases hg'' with h|h|⟨h1,h2⟩
    · exact .inl h
    · right
      suffices 120000*37^1 ≤ m*p^i by omega
      gcongr; omega
    · right
      rw [h1,h2] at dp
      suffices 27027*183^1 ≤ m*p^i by omega
      gcongr <;> omega
  refine ⟨hp,hg,?_,?_,?_⟩
  · rcases hbig with h|h
    · right
      rw [← mul_assoc]
      exact gcd_margin (by simpa only [mul_assoc] using d1) h
    · exact .inl h
  · rcases hbig with h|h
    · right
      rw [← mul_assoc 2]
      simpa only [mul_assoc] using gcd_margin (m := m) (S := S) (u := p^i*q^j)
        (v := sigmaPE p i*sigmaPE q j) (by simpa only [mul_assoc] using d2) h
    · left
      suffices 4400000*37^1 ≤ m*p^i*q^j by omega
      gcongr <;> omega
  · rcases hg' with h|h
    · right
      simpa only [mul_assoc] using gcd_margin (m := m) (S := S) (D := 38) (u := p^i*q^j*r^k)
        (v := sigmaPE p i*sigmaPE q j*sigmaPE r k) (by simpa only [mul_assoc] using d3) (by omega)
    · left
      suffices 2600000*37^1*37^1*37^1 ≤ m*p^i*q^j*r^k by omega
      gcongr <;> omega

private lemma bounds19 {e p q r i j k M A : ℕ} (hp : p.Prime) (he : 1 ≤ e) (he' : e < 12)
    (hp0 : 37 ≤ p) (hp1 : p < 45) (hpq : p < q) (hqr : q < r)
    (hi : 1 ≤ i) (hi' : i < 10) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hM : M = 2079*19^e*p^i) (hA : A = 3840*sigmaPE 19 e*sigmaPE p i)
    (d1 : A < 2*M) (dq : A*(q+1) < 2*M*q) (d2 : A*sigmaPE q j < 2*(M*q^j))
    (d3 : A*sigmaPE q j*sigmaPE r k < 2*(M*q^j*r^k)) : Margins M A q j r k := by
  have ce := List.all_eq_true.mp prefix19_ok e (List.mem_map.mpr ⟨e-1,List.mem_range.mpr (by omega),by omega⟩)
  have cp := List.all_eq_true.mp ce p (candidate_mem hp1 hp (by omega))
  have ci := List.all_eq_true.mp cp i (exp_mem hi hi')
  simp only [← hM,← hA,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ci
  have hmin : 1461537 ≤ M := by
    rw [hM]
    change 2079*19^1*37^1 ≤ _
    gcongr <;> omega
  by_cases h : 100000000 ≤ M
  · refine ⟨.inl (by omega),.inl ?_,.inl ?_⟩
    · suffices 100000000*37^1 ≤ M*q^j by omega
      gcongr <;> omega
    · suffices 100000000*37^1*37^1 ≤ M*q^j*r^k by omega
      gcongr <;> omega
  obtain ⟨⟨hd,h44⟩,hl⟩ := ci.resolve_left (by omega)
  have hq0 : 45 ≤ q := by
    by_contra! hu
    rw [mul_add,mul_one] at dq
    have h := Nat.mul_le_mul_right (2*M-A) (show q ≤ 44 by omega)
    rw [mul_comm q,mul_comm 44,Nat.sub_mul,Nat.sub_mul] at h
    omega
  refine ⟨.inr hd,?_,?_⟩
  · left
    by_contra! hh
    have hq : q < 320 := by
      by_contra! hq
      suffices 1461537*320^1 ≤ M*q^j by omega
      gcongr; omega
    have hj' : j = 1 := by
      by_contra! hj'
      suffices 1461537*37^2 ≤ M*q^j by omega
      gcongr <;> omega
    subst j
    have := of_decide_eq_true (List.all_eq_true.mp hl q (List.mem_range.mpr hq))
    simp only [pow_one,show sigmaPE q 1 = q+1 by simp [sigmaPE,add_comm],← mul_assoc 2 _ q] at d2 hh
    omega
  · by_cases hh : 130000000000 ≤ M*q^j*r^k
    · exact .inl hh
    have hq : q < 320 := by
      by_contra! hq
      suffices 1461537*320^1*320^1 ≤ M*q^j*r^k by omega
      gcongr <;> omega
    have hj' : j = 1 := by
      by_contra! hj'
      suffices 1461537*45^2*45^1 ≤ M*q^j*r^k by omega
      gcongr <;> omega
    have hk' : k = 1 := by
      by_contra! hk'
      suffices 1461537*45^1*45^2 ≤ M*q^j*r^k by omega
      gcongr <;> omega
    subst j k
    right
    have hv := of_decide_eq_true (List.all_eq_true.mp hl q (List.mem_range.mpr hq))
    simp only [pow_one,show sigmaPE q 1 = q+1 by simp [sigmaPE,add_comm],
      show sigmaPE r 1 = r+1 by simp [sigmaPE,add_comm],← mul_assoc 2 _ r] at d2 d3 ⊢
    have hv' := ((hv.resolve_left (by omega)).resolve_left dq.not_ge).2
    rw [mul_assoc 2 M q] at hv'
    exact next_deficit d2 d3 hv' 

private lemma lift_margins {M A q r s j k l : ℕ} (hM : 333333 ≤ M)
    (hc : Margins M A q j r k) (hq : 37 ≤ q) (hqr : q < r) (hrs : r < s)
    (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hsize : M*q^j*r^k*s^l < 10^21)
    (hab : 2*M*(q^j*r^k*s^l) < A*(sigmaPE q j*sigmaPE r k*sigmaPE s l)) :
    1000*(14+q*7) ≤ 420*M ∧ 1000*(14+r*7) ≤ 420*(M*q^j) := by
  have hQ : 12000000 ≤ M*q^j := by
    suffices 333333*37^1 ≤ M*q^j by omega
    gcongr; omega
  obtain ⟨h1,h2,_⟩ := hc
  constructor
  · rcases h1 with h|h
    · have hu : q < 62000 := by
        by_contra! hu
        suffices 4400000*62000^1*62000^1*62000^1 ≤ M*q^j*r^k*s^l by omega
        gcongr <;> omega
      omega
    have hq3 := ratio (Nat.sub_pos_of_lt hab) (Nat.add_sub_of_le hab.le)
      (ratio3 (by omega : 2 ≤ q) le_rfl hqr.le hrs.le j k l) (by omega)
    have h3 : 120*q < 6*M := by
      apply Nat.lt_of_mul_lt_mul_right (a := q^2)
      have h4 := Nat.mul_le_mul_right (q^3) h
      have h5 : q^3 ≤ (q-1)^3 + 3*q^2 := by
        have : (q-1)^3 + 3*q^2 = q^3+(3*q-1) := by
          rcases q with _|q
          · omega
          simp only [Nat.add_sub_cancel]
          rw [show 3*(q+1)-1 = 3*q+2 by omega]
          ring
        omega
      have h6 := Nat.mul_le_mul_left (2*M) h5
      ring_nf at hq3 h4 h6 ⊢
      omega
    omega
  · rcases h2 with h|h
    · have hu : r < 2600000 := by
        by_contra! hu
        suffices 160000000*2600000^1*2600000^1 ≤ M*q^j*r^k*s^l by omega
        gcongr <;> omega
      omega
    have hab' : 2*(M*q^j)*(r^k*s^l) < A*sigmaPE q j*(sigmaPE r k*sigmaPE s l) := by
      simpa only [mul_assoc] using hab
    have h2 := ratio (Nat.sub_pos_of_lt hab') (Nat.add_sub_of_le hab'.le)
      (ratio2 (by omega : 2 ≤ r) le_rfl hrs.le k l) (by omega)
    have h3 : 120*r < 4*(M*q^j) := by
      apply Nat.lt_of_mul_lt_mul_right (a := r)
      have h4 := Nat.mul_le_mul_right (r^2) h
      have h5 : (r-1)^2 + 2*r = r^2+1 := by nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ r)]
      have h6 := congrArg (2*(M*q^j) * ·) h5
      ring_nf at h2 h4 h6 ⊢
      omega
    omega

private lemma last_lift {P T s l : ℕ} (hs : s.Prime) (hP : 9009 ≤ P)
    (hlarge : 130000000000 ≤ P ∨ T+38 ≤ 2*P)
    (hsize : P*s^l < 10^21) (hl : 1 ≤ l) (hab : 2*(P*s^l) < T*sigmaPE s l) :
    1000*(14+s*7) ≤ 420*P := by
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


private lemma tiny {n d : ℕ} (hcore : 9 ∣ n) (hn : 9 ≤ n) (hd : 0 < d) (hd' : d < 7)
    (hrep : d ∉ ([2,5,6] : List ℕ)) : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = d := by
  have hsub : ([3,1] : List ℕ).toFinset ⊆ n.properDivisors := by
    have ck : ([3,1] : List ℕ).all (fun x => decide (9 % x = 0 ∧ x < 9)) = true := by decide +kernel
    intro x hx
    obtain ⟨hxv,hlt⟩ := of_decide_eq_true (List.all_eq_true.mp ck x (List.mem_toFinset.mp hx))
    exact Nat.mem_properDivisors.mpr ⟨(Nat.dvd_of_mod_eq_zero hxv).trans hcore,hlt.trans_le hn⟩
  have hiv := validIvs_subsetSumIvs ([3,1] : List ℕ) (nodup_of_nodupBool (by decide +kernel : nodupBool ([3,1] : List ℕ) = true))
  simp only [List.mem_cons,List.not_mem_nil] at hrep
  obtain ⟨T,hT,ht⟩ : ∃ T ⊆ ([3,1] : List ℕ).toFinset, ∑ x ∈ T, x = d := by
    rcases (show d ≤ 1 ∨ (3 ≤ d ∧ d ≤ 4) by omega) with h|h
    · exact hiv (0,1) (by decide +kernel) _ (Nat.zero_le d) h
    · exact hiv (3,4) (by decide +kernel) _ h.1 h.2
  exact ⟨T,hT.trans hsub,ht⟩

private lemma cover_finish {n P S s l : ℕ} (hc : Cover P) (hs : s.Prime) (hcop : ¬s ∣ P)
    (hP : 9009 ≤ P) (hbig : 130000000000 ≤ P ∨ S+38 ≤ 2*P)
    (hd : S < 2*P) (hs0 : 23 ≤ s) (hl : 1 ≤ l)
    (hn : n = P*s^l) (hsize : n < 10^21) (hσ : DivisorSum n (S*sigmaPE s l))
    (hw : n.Weird) (hlo : 7 ≤ S*sigmaPE s l - 2*n) : False := by
  subst n
  have hab : 2*(P*s^l) < S*sigmaPE s l := by omega
  obtain ⟨A,hA,hB,hiv⟩ := lift_cover l hc hs hcop (last_lift hs hP hbig hsize hl hab)
  have hs1 := sigmaPE_mul_sub_lt_of_le (by decide) hs0 l
  have hsig : S*sigmaPE s l*22 ≤ 46*(P*s^l) := by
    have h := Nat.mul_le_mul hd.le hs1.le
    convert h using 1 <;> ring
  have hnp : 9009 ≤ P*s^l := hP.trans (Nat.le_mul_of_pos_right _ (pow_pos hs.pos _))
  obtain ⟨T,hT,ht⟩ := hiv _ hlo (by omega)
  unfold DivisorSum at hσ
  exact hw.2 (pseudoperfect_of_complement (by omega) (by rw [hσ]; exact hab)
    (hT.trans hA) (by rw [hσ]; exact ht))

set_option maxHeartbeats 4000000 in
private lemma main_step {n z a b c e p q r s i j k l : ℕ}
    (hz : z.Prime) (hz0 : 13 ≤ z) (hcase : z = 13 ∨ z = 19 ∧ 3 ≤ a ∧ p < 45)
    (ha : 2 ≤ a) (ha' : a < 22) (hb : 1 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hzp : z < p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hn : n = 3^a*7^b*11^c*z^e*p^i*q^j*r^k*s^l)
    (hsize : n < 10^21) (hw : n.Weird) (hdef : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  let m := 3^a*7^b*11^c*z^e
  let S := sigmaPE 3 a*sigmaPE 7 b*sigmaPE 11 c*sigmaPE z e
  let P := m*p^i*q^j*r^k
  let T := S*sigmaPE p i*sigmaPE q j*sigmaPE r k
  have hsize' : m*p^i*q^j*r^k*s^l < 10^21 := hn ▸ hsize
  have hm : 9009 ≤ m := by
    change 3^2*7^1*11^1*13^1 ≤ 3^a*7^b*11^c*z^e
    gcongr <;> omega
  have hPi := Nat.le_self_pow (by omega : i ≠ 0) p
  have hQj := Nat.le_self_pow (by omega : j ≠ 0) q
  have hRk := Nat.le_self_pow (by omega : k ≠ 0) r
  have hSl := Nat.le_self_pow (by omega : l ≠ 0) s
  have hP : 9009 ≤ P := hm.trans ((Nat.le_mul_of_pos_right m (show 0 < p^i by omega)).trans
    ((Nat.le_mul_of_pos_right _ (show 0 < q^j by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))))
  have cp {u : ℕ} (hu : u.Prime) (hu0 : z < u) : ¬u ∣ m := core_coprime (by omega) hu hu0 a b c e
  have cq {u : ℕ} (hu : u.Prime) (hu0 : p < u) : ¬u ∣ m*p^i :=
    not_dvd_extend i hu (cp hu (by omega)) hp.pos hu0
  have cr {u : ℕ} (hu : u.Prime) (hu0 : q < u) : ¬u ∣ m*p^i*q^j :=
    not_dvd_extend j hu (cq hu (by omega)) hq.pos hu0
  have cs : ¬s ∣ P := not_dvd_extend k hs (cr hs (by omega)) hr.pos hrs
  have h0 : DivisorSum m S := core_sum hz (by omega) a b c e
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
  have few {x y w : ℕ} (hx : x ≤ a) (hy : y ≤ b) (hw : w ≤ c) :
      sigmaPE 3 x*sigmaPE 7 y*sigmaPE 11 w*sigmaPE z 1*(p+1) < 2*(3^x*7^y*11^w*z^1*p) := by
    have hdv : 3^x*7^y*11^w*z^1 ∣ m := Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (Nat.pow_dvd_pow 3 hx) (Nat.pow_dvd_pow 7 hy))
      (Nat.pow_dvd_pow 11 hw)) (Nat.pow_dvd_pow z he)
    exact hpre ((Nat.mul_dvd_mul hdv (dvd_pow_self p (by omega : i ≠ 0))).trans dd1)
      ((core_sum hz (by omega) x y w 1).one hp (core_coprime (by omega) hp hzp x y w 1))
  have hp0 : 37 ≤ p := by
    have hp33 : 33 ≤ p := by
      rcases hcase with hz'|⟨hz',ha3,_⟩
      · have hv := few ha hb hc
        rw [hz'] at hv
        norm_num [sigmaPE] at hv
        omega
      · have hv := few ha3 hb hc
        rw [hz'] at hv
        norm_num [sigmaPE] at hv
        omega
    by_contra! h
    interval_cases p <;> revert hp <;> decide
  obtain ⟨_,hb',hc',he',hi',hj',hk',hl'⟩ := aux_bounds hz0 ha hb hc he hp0 hpq hqr hrs hi hj hk hl hsize'
  have hm1 : 333333 ≤ m*p^i := by
    change 9009*37^1 ≤ _
    gcongr; omega
  have dp := hpre ((Nat.mul_dvd_mul dvd_rfl (dvd_pow_self p (by omega : i ≠ 0))).trans dd1)
    (h0.one hp (cp hp (by omega)))
  have dq := hpre ((Nat.mul_dvd_mul dvd_rfl (dvd_pow_self q (by omega : j ≠ 0))).trans dd2)
    (h1.one hq (cq hq hpq))
  rw [← mul_assoc] at dp dq
  have hdata : Cover m ∧ 1000*(14+p*7) ≤ 420*m ∧ Margins (m*p^i) (S*sigmaPE p i) q j r k ∧
      ∀ d, 0 < d → d ∈ ([2,5,6] : List ℕ) → 2*m*(p^i*q^j*r^k*s^l)+d =
        S*(sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) → False := by
    rcases hcase with rfl|⟨rfl,ha3,hp1⟩
    · obtain ⟨hbound,hg,hmargin⟩ := bounds13 ha ha' hb hb' hc hc' he he' rfl rfl hp0 hpq hqr hrs
        hi hj hk hl d0 dp d1 d2 d3 hsize4 hab4
      refine ⟨core_cover13 ha hb hc he,by omega,hmargin,?_⟩
      intro d hd hd' hh
      have : 7 ≤ d := hg.trans (Nat.le_of_dvd hd (Nat.dvd_of_mod_eq_zero (gcd_eq hh)))
      exact this.not_gt (of_decide_eq_true (List.all_eq_true.mp
        (by decide : ([2,5,6] : List ℕ).all (fun t => decide (t < 7)) = true) d hd'))
    · have ha3' : a = 3 := by
        by_contra! h
        have hv := few (by omega : 4 ≤ a) hb hc
        norm_num [sigmaPE] at hv
        omega
      have hb1 : b = 1 := by
        by_contra! h
        have hv := few ha3 (by omega : 2 ≤ b) hc
        norm_num [sigmaPE] at hv
        omega
      have hc1 : c = 1 := by
        by_contra! h
        have hv := few ha3 hb (by omega : 2 ≤ c)
        norm_num [sigmaPE] at hv
        omega
      have hm19 : m = 2079*19^e := by dsimp only [m]; rw [ha3',hb1,hc1]; rfl
      have hS19 : S = 3840*sigmaPE 19 e := by dsimp only [S]; rw [ha3',hb1,hc1]; rfl
      refine ⟨core_cover19 ha3 hb hc he,by omega,?_,?_⟩
      · exact bounds19 hp he he' hp0 hp1 hpq hqr hi hi' hj hk
          (congrArg (· * p^i) hm19) (congrArg (· * sigmaPE p i) hS19) d1 dq d2 d3
      intro d hd hd' hh
      have dr := hpre (Nat.mul_dvd_mul dvd_rfl (dvd_pow_self r (by omega : k ≠ 0))) (h2.one hr (cr hr hqr))
      rw [← mul_assoc] at dr
      exact gap_false he he' hm19 hS19 hp hq hr hs hp0 hp1 hpq hqr hrs hi hi' hj hj' hk hk' hl hl'
        dp d1 dq d2 dr d3 hd hd' hsize4 hh
  obtain ⟨hcov,hpm,hmargin,hgap⟩ := hdata
  have hadd : 7 ≤ T*sigmaPE s l - 2*n := by
    let d := T*sigmaPE s l - 2*n
    by_contra! h
    change d < 7 at h
    have hpos : 0 < d := Nat.sub_pos_of_lt hab
    by_cases hd : d ∈ ([2,5,6] : List ℕ)
    · apply hgap d hpos hd
      have hh : 2*n + d = T*sigmaPE s l := Nat.add_sub_of_le hab.le
      rw [hn'] at hh
      simpa only [P,T,m,S,mul_assoc] using hh
    · have hd0 : 9 ∣ m := by
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 ha) _) _) _
      have hnd : 9 ∣ n := by
        rw [hn']
        exact dvd_mul_of_dvd_left (hd0.trans dd0) _
      obtain ⟨D,hD,hD'⟩ := tiny hnd (Nat.le_of_dvd hnp hnd) hpos h hd
      unfold DivisorSum at h4
      exact hw.2 (pseudoperfect_of_complement hnp (by rw [h4]; exact hab) hD (by rw [h4]; exact hD'))
  have c1 : Cover (m*p^i) := lift_cover i hcov hp (cp hp hzp) hpm
  obtain ⟨c2,c3⟩ := lift_margins hm1 hmargin (by omega) hqr hrs hj hk hl hsize'
    (by simpa only [mul_assoc] using hab4)
  have c4 := lift_cover j c1 hq (cq hq hpq) c2
  have c5 := lift_cover k c4 hr (cr hr hqr) c3
  exact cover_finish c5 hs cs hP hmargin.2.2 d3 (by omega) hl hn' hsize h4 hw hadd

-- Sorted product and strict ordering adapted from the following proofs.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H1.lean#L290-L293 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Erdos470.erdos_470.parts.i.R3.H2.R1.lean#L247-L271 (via LTS Wiki)
private def Good (p e : ℕ) : Prop := p.Prime ∧ Odd p ∧ 0 < e

private lemma jump {u v : ℕ} (hu : Odd u) (hv : Odd v) (hlt : u < v) : u+2 ≤ v := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  omega

set_option maxHeartbeats 2000000 in
private lemma decompose {n : ℕ} (ho : Odd n) (h3 : 3 ∣ n) (hc : n.primeFactors.card = 8)
    (h5 : ¬5 ∣ n) (h7 : 7 ∣ n) (h11 : 11 ∣ n) (hlo : 2 ≤ n.factorization 3)
    (hhi : n.factorization 3 < 22) :
    ∃ a b c z e p q r s i j k l : ℕ,
      2 ≤ a ∧ a < 22 ∧ 1 ≤ b ∧ 1 ≤ c ∧ Good z e ∧ Good p i ∧ Good q j ∧ Good r k ∧ Good s l ∧
      13 ≤ z ∧ z+2 ≤ p ∧ p+2 ≤ q ∧ q+2 ≤ r ∧ r+2 ≤ s ∧
      n = 3^a*7^b*11^c*z^e*p^i*q^j*r^k*s^l := by
  have hn : n ≠ 0 := by rintro rfl; exact h5 (dvd_zero _)
  let L := n.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 8 := (Finset.length_sort _).trans hc
  have hord : L.Pairwise (· < ·) := by
    have hle : L.Pairwise (· ≤ ·) := Finset.pairwise_sort n.primeFactors (· ≤ ·)
    have hnd : L.Nodup := Finset.sort_nodup _ _
    exact (List.pairwise_and_iff.mpr ⟨hle,hnd⟩).imp fun {_ _} ⟨h₁,h₂⟩ => lt_of_le_of_ne h₁ h₂
  have hprod : (L.map fun x => x^n.factorization x).prod = n := by
    rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
    exact (Nat.prod_primeFactors_pow_factorization hn).symm
  have hmem (u : ℕ) (h : u ∈ L) : Good u (n.factorization u) ∧ u ≠ 5 := by
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp ((Finset.mem_sort _).mp h)
    exact ⟨⟨hp,ho.of_dvd_nat hd,hp.factorization_pos_of_dvd hn hd⟩,fun he => h5 (he ▸ hd)⟩
  have h3m : 3 ∈ L := (Finset.mem_sort _).mpr (Nat.mem_primeFactors.mpr ⟨by decide,h3,hn⟩)
  have h7m : 7 ∈ L := (Finset.mem_sort _).mpr (Nat.mem_primeFactors.mpr ⟨by decide,h7,hn⟩)
  have h11m : 11 ∈ L := (Finset.mem_sort _).mpr (Nat.mem_primeFactors.mpr ⟨by decide,h11,hn⟩)
  rcases hL : L with _ | ⟨u,_ | ⟨v,_ | ⟨w,_ | ⟨z,_ | ⟨p,_ | ⟨q,_ | ⟨r,_ | ⟨s,_ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [hL] at hlen
  rw [hL] at hord hprod h3m h7m h11m hmem
  simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true] at hord
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h3m h7m h11m
  have hu := (hmem u (by simp)).1
  obtain ⟨hv,hv5⟩ := hmem v (by simp)
  have hw := (hmem w (by simp)).1
  have hu3 : u = 3 := by
    have := hu.1.two_le
    obtain ⟨i,hi⟩ := hu.2.1
    omega
  subst u
  have hv7 : v = 7 := by
    obtain ⟨i,hi⟩ := hv.2.1
    omega
  subst v
  have hw11 : w = 11 := by
    have hw0 : w = 9 ∨ w = 11 := by
      obtain ⟨i,hi⟩ := hw.2.1
      omega
    exact hw0.resolve_left fun he => (by decide : ¬Nat.Prime 9) (he ▸ hw.1)
  subst w
  have hz := (hmem z (by simp)).1
  have hp := (hmem p (by simp)).1
  have hq := (hmem q (by simp)).1
  have hr := (hmem r (by simp)).1
  have hs := (hmem s (by simp)).1
  refine ⟨_,_,_,z,_,p,q,r,s,_,_,_,_,hlo,hhi,hv.2.2,hw.2.2,hz,hp,hq,hr,hs,
    jump hw.2.1 hz.2.1 (by omega),jump hz.2.1 hp.2.1 (by omega),
    jump hp.2.1 hq.2.1 (by omega),jump hq.2.1 hr.2.1 (by omega),jump hr.2.1 hs.2.1 (by omega),?_⟩
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at hprod
  exact hprod.symm.trans (by ring)

end OddElevenClosure

open OddElevenClosure

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1.H1 := by
  intro ⟨c17,c21,c23,c29,c45⟩ n hnmax ho hab hdef h3 hncard hlo hhi h5 h7 h11
  by_contra hnot
  have hw : n.Weird := ⟨hab,hnot⟩
  obtain ⟨a,b,c,z,e,p,q,r,s,i,j,k,l,ha,ha',hb,hc,⟨hz,hzo,he⟩,⟨hp,hpo,hi⟩,⟨hq,hqo,hj⟩,
    ⟨hr,hro,hk⟩,⟨hs,hso,hl⟩,hz0,hzp,hpq,hqr,hrs,hn⟩ := decompose ho h3 hncard h5 h7 h11 hlo hhi
  let L := [(3,a),(7,b),(11,c),(z,e),(p,i),(q,j),(r,k),(s,l)]
  have hpr : ∀ x ∈ L, x.1.Prime := by
    intro x hx
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> first | assumption | decide
  have hpw : L.Pairwise (fun x y => x.1 < y.1) := by
    simp [L]; omega
  have hprod : (L.map fun (p,e) => p^e).prod = n := by
    simp only [L,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    rw [hn]; ring
  have hgood := And.intro hpr hpw
  have hsize := hprod.trans_lt hnmax
  let m : ℕ := (L.map fun x => x.1^x.2).prod
  have hm : m = n := by simpa only [L,List.map_cons,List.map_nil,m] using hprod
  have hweird : m.Weird := by rw [hm]; exact hw
  have hdef' : ∀ d ∈ m.properDivisors, d.Deficient := by rw [hm]; exact hdef
  have hmain (h : z = 13 ∨ z = 19 ∧ 3 ≤ a ∧ p < 45) : False :=
    main_step hz hz0 h ha ha' hb hc he hp hq hr hs (by omega) (by omega) (by omega) (by omega)
      hi hj hk hl hn hnmax hw hdef
  by_cases hz21 : 21 ≤ z
  · refine c21 [(3,a),(7,b),(11,c)] [(z,e),(p,i),(q,j),(r,k),(s,l)] ?_ hgood hsize hweird hdef'
    exact ⟨.cons ⟨by dsimp; decide,rfl,ha,by simp⟩ (.cons ⟨by dsimp; decide,rfl,hb,by simp⟩
      (.cons ⟨by dsimp; decide,rfl,hc,by simp⟩ .nil)),
      ⟨hz21,by dsimp; omega,hz,hzo,he,hzp,by dsimp; omega,hp,hpo,hi,hpq,by dsimp; omega,hq,hqo,hj,
        hqr,by dsimp; omega,hr,hro,hk,hrs,by dsimp; omega,hs,hso,hl,trivial⟩,rfl⟩
  have hz' : z = 13 ∨ z = 17 ∨ z = 19 := by
    interval_cases z <;> first | decide | (exfalso; revert hz; decide)
  rcases hz' with h|h|h
  · exact hmain (.inl h)
  · refine c17 [(3,a),(7,b),(11,c),(z,e)] [(p,i),(q,j),(r,k),(s,l)] ?_ hgood hsize hweird hdef'
    exact ⟨.cons ⟨by dsimp; decide,rfl,ha,by simp⟩ (.cons ⟨by dsimp; decide,rfl,hb,by simp⟩
      (.cons ⟨by dsimp; decide,rfl,hc,by simp⟩ (.cons ⟨hz,h.symm,he,by simp⟩ .nil))),
      ⟨by dsimp; omega,by dsimp; omega,hp,hpo,hi,hpq,by dsimp; omega,hq,hqo,hj,
        hqr,by dsimp; omega,hr,hro,hk,hrs,by dsimp; omega,hs,hso,hl,trivial⟩,rfl⟩
  by_cases hp29 : 29 ≤ p
  · by_cases h2 : a = 2
    · refine c29 [(3,a),(7,b),(11,c),(z,e)] [(p,i),(q,j),(r,k),(s,l)] ?_ hgood hsize hweird hdef'
      exact ⟨.cons ⟨by dsimp; decide,rfl,ha,fun _ => h2.symm⟩ (.cons ⟨by dsimp; decide,rfl,hb,by simp⟩
        (.cons ⟨by dsimp; decide,rfl,hc,by simp⟩ (.cons ⟨hz,h.symm,he,by simp⟩ .nil))),
        ⟨hp29,by dsimp; omega,hp,hpo,hi,hpq,by dsimp; omega,hq,hqo,hj,
          hqr,by dsimp; omega,hr,hro,hk,hrs,by dsimp; omega,hs,hso,hl,trivial⟩,rfl⟩
    by_cases hp45 : 45 ≤ p
    · refine c45 [(3,a),(7,b),(11,c),(z,e)] [(p,i),(q,j),(r,k),(s,l)] ?_ hgood hsize hweird hdef'
      exact ⟨.cons ⟨by dsimp; decide,rfl,show 3 ≤ a by omega,by simp⟩ (.cons ⟨by dsimp; decide,rfl,hb,by simp⟩
        (.cons ⟨by dsimp; decide,rfl,hc,by simp⟩ (.cons ⟨hz,h.symm,he,by simp⟩ .nil))),
        ⟨hp45,by dsimp; omega,hp,hpo,hi,hpq,by dsimp; omega,hq,hqo,hj,
          hqr,by dsimp; omega,hr,hro,hk,hrs,by dsimp; omega,hs,hso,hl,trivial⟩,rfl⟩
    exact hmain (.inr ⟨h,by omega,by omega⟩)
  have hp23 : p = 23 := by
    have : 21 ≤ p := by omega
    interval_cases p <;> first | rfl | (exfalso; revert hp; decide)
  refine c23 [(3,a),(7,b),(11,c),(z,e),(p,i)] [(q,j),(r,k),(s,l)] ?_ hgood hsize hweird hdef'
  exact ⟨.cons ⟨by dsimp; decide,rfl,ha,by simp⟩ (.cons ⟨by dsimp; decide,rfl,hb,by simp⟩
    (.cons ⟨by dsimp; decide,rfl,hc,by simp⟩ (.cons ⟨hz,h.symm,he,by simp⟩
      (.cons ⟨hp,hp23.symm,hi,by simp⟩ .nil)))),
    ⟨by dsimp; omega,by dsimp; omega,hq,hqo,hj,hqr,by dsimp; omega,hr,hro,hk,
      hrs,by dsimp; omega,hs,hso,hl,trivial⟩,rfl⟩

