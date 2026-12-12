import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @para1lel
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   (closes [(3, 2, false), (7, 1, false), (13, 1, false), (23, 1, false)] 25 4 (10 ^ 21) ∧     closes [(3, 3, false), (7, 1, false), (13, 1, false)] 31 5 (10 ^ 21) ∧     closes [(3, 3, false), (7, 1, false), (13, 2, true), (29, 1, false)] 33 4 (10 ^ 21) ∧     closes [(3, 3, false), (7, 1, false), (13, 4, true), (29, 1, false)] 45 4 (10 ^ 21) ∧     closes [(3, 3, false), (7, 1, true), (13, 2, true), (29, 1, false), (31, 1, false)] 75 3 (10 ^ 21)) →   closes [(3, 2, false), (7, 1, false), (13, 1, false)] 21 5 (10 ^ 21)

-- Split off 23 and the high 3-adic cutoff-31 case. In the remaining
-- cases the next prime z is 29, or 3 occurs twice and z ≤ 53 by abundance.
-- The core 819*z covers a central interval starting at 37. Lift by disjoint
-- layers, then through the next four powers, using prefix deficits to bound
-- each prime. When the exponent of 3 is two 13 divides the excess. Otherwise
-- check gaps by modular inversion and a last-prime quotient test.
-- The sigmaPE, merged interval, lifting and complement lemmas are adapted
-- from @adammcarter and @bdolan02 (PRs 235310 and 235023).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H3.R2.H4.R1.H3.lean (via LTS Wiki)

namespace OddThirteenCutoffTwentyOne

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

private def Cover (m : ℕ) (mass : ℕ := 408) : Prop :=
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

private def Layer (Z p : ℕ) (ds : List ℕ) (mass : ℕ := 408) : Prop :=
  1 ≤ p ∧ ds.Nodup ∧
  (∀ d ∈ ds, Z % d ≠ 0 ∧ (Z*p) % d = 0 ∧ d < Z*p) ∧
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

private def seed (z : ℕ) : List ℕ :=
  ([273,117,91,63,39,21,13,9,7,3,1] ++
  [273,117,91,63,39,21,13,9,7,3,1].map (· * z) ++ [819]).insertionSort (· ≥ ·)

private def ds7 (z : ℕ) : List ℕ := [49,147,441,637,1911,5733] ++ [49,147,441,637,1911].map (· * z)
private def ds13 (z : ℕ) : List ℕ := [169,507,1183,1521,3549,10647] ++ [169,507,1183,1521,3549].map (· * z)
private def dsz (z : ℕ) : List ℕ := [1,3,7,9,13,21,39,63,91,117,273].map (· * z^2)

private def Initial (z : ℕ) : Prop :=
  (seed z).Nodup ∧ (∀ d ∈ seed z, (819*z) % d = 0 ∧ d < 819*z) ∧
  (∃ L ∈ subsetSumIvs (seed z), L.1 ≤ 37 ∧ (seed z).sum-37 ≤ L.2) ∧
  620*(819*z) ≤ 1000*(seed z).sum ∧ Layer (819*z) 7 (ds7 z) 620 ∧
  Layer (819*z) 13 (ds13 z) 620 ∧ Layer (819*z) z (dsz z) 620

private lemma initial_ok {z : ℕ} (hz : z ∈ ([29,31,37,41,43,47,53] : List ℕ)) : Initial z := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Initial Layer <;> decide +kernel

private lemma core_cover {a b c z e : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e)
    (hz : z = 29 ∨ (a = 2 ∧ z ∈ ([31,37,41,43,47,53] : List ℕ))) :
    Cover (3^a*7^b*13^c*z^e) := by
  have hzz : z ∈ ([29,31,37,41,43,47,53] : List ℕ) := by
    rw [List.mem_cons]; exact hz.imp_right And.right
  have hzpos : 0 < z := by simp at hzz; omega
  obtain ⟨hn,hc1,⟨L,hL,h1,h2⟩,hm,l7,l13,lz⟩ := initial_ok hzz
  have init : Cover (819*z) 620 := by
    refine ⟨(seed z).toFinset,?_,?_,?_⟩
    · intro d hd
      obtain ⟨hdv,hlt⟩ := hc1 d (List.mem_toFinset.mp hd)
      exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hdv,hlt⟩
    · rw [List.sum_toFinset _ hn]; simpa using hm
    · rw [List.sum_toFinset _ hn]; simp only [List.map_id_fun',id_eq]
      exact fun t ht ht' => validIvs_subsetSumIvs (seed z) hn _ hL t (by omega) (by omega)
  have base : Cover (9*7^b*13^c*z^e) := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hb
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hc
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le he
    have c7 := iterate_layer (by positivity) dvd_rfl init l7 b
    have c13 := iterate_layer (by positivity) (dvd_mul_right _ _) c7 l13 c
    have cz := iterate_layer (by positivity) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) c13 lz e
    obtain ⟨A,hA,hB,hiv⟩ := cz
    have hh : Cover (819*z*7^b*13^c*z^e) := ⟨A,hA,by omega,hiv⟩
    convert hh using 1
    ring
  rcases hz with rfl|⟨rfl,_⟩
  · have l3 : Layer (819*29) 3 [27,189,351,783,2457,5481,10179] := by unfold Layer; decide +kernel
    have hdiv : 819*29 ∣ 9*7^b*13^c*29^e := by
      exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul dvd_rfl (Nat.pow_dvd_pow 7 hb))
        (Nat.pow_dvd_pow 13 hc)) (Nat.pow_dvd_pow 29 he)
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ha
    convert iterate_layer (by positivity) hdiv base l3 a using 1
    ring
  · exact base

private lemma lift_cover {m p : ℕ} (a : ℕ) (hc : Cover m) (hp : p.Prime)
    (hcop : ¬p ∣ m) (hsize : 1000 * (74 + p * 37) ≤ 408*m) : Cover (m * p^a) := by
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

private def smallPrimes := 6469693230
private def candidates (u : ℕ) := (List.range u).filter fun p => decide (31 ≤ p ∧ p.gcd smallPrimes = 1)

private def window (m S p u : ℕ) :=
  let lo := max p (S/(2*m-S))+1
  (List.range' lo (u-lo)).filter fun t => decide (t.gcd smallPrimes = 1)

private def below (m S t : ℕ) : Bool :=
  decide (2*m*(t-1)^3 ≥ S*t^3 ∨ 10^21 ≤ m*t^3)

private def belowTwo (m S t : ℕ) : Bool :=
  decide (2*m*(t-1)^2 ≥ S*t^2 ∨ 10^21 ≤ m*t^2)

private def exps := (List.range 8).map (· + 1)

private def checkPowers (m p u : ℕ) (f : ℕ → Bool) : Bool :=
  if 10^21 ≤ m*p^2*u then f 1 else exps.all f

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

private def checkTwo (q m S d : ℕ) : Bool :=
  let g := Nat.gcd (2*m) S
  decide (10^21 ≤ m*q^2 ∨ 2*m ≤ S ∨ d % g ≠ 0) ||
  let w := euclid S 128 S (2*m) 0 (S-1)
  decide (0 < g ∧ (2*m*w+g) % S = 0 ∧ g*10^21 ≤ m*((w*d)%S)) ||
  (belowTwo m S (min 8500 (4*m/(2*m-S)+1)) && (window m S q (min 8500 (4*m/(2*m-S)+1))).all fun r =>
    belowTwo m S r ||
      checkPowers m r r fun k => checkLast r (m*r^k) (S*sigmaPE r k) d)

private def checkOne (p m S d : ℕ) : Bool :=
  let g := Nat.gcd (2*m) S
  decide (10^21 ≤ m*p^3 ∨ 2*m ≤ S ∨ d % g ≠ 0) ||
  let w := euclid S 128 S (2*m) 0 (S-1)
  decide (0 < g ∧ (2*m*w+g) % S = 0 ∧ g*10^21 ≤ m*((w*d)%S)) ||
  (below m S (min 3900 (6*m/(2*m-S)+1)) && (window m S p (min 3900 (6*m/(2*m-S)+1))).all fun q =>
    below m S q ||
      checkPowers m q (q^2) fun j => checkTwo q (m*q^j) (S*sigmaPE q j) d)

private def checkGap (p m S d : ℕ) : Bool :=
  decide (d % Nat.gcd (2*m) S ≠ 0 ∨ 2*m*(p-1)^4 ≥ S*p^4 ∨ 2*m*p ≤ S*(p+1)) ||
    checkPowers m p (p^3) fun i => checkOne p (m*p^i) (S*sigmaPE p i) d

private def quick (m g p : ℕ) : Bool :=
  decide ((560 ≤ g ∨ 6000000 ≤ m*p) ∧ (380 ≤ g ∨ 250000000 ≤ m*p*p) ∧
    (184 ≤ g ∨ 305000000000 ≤ m*p*p*p))

private def repeats (M A q : ℕ) : Bool :=
  decide (305000000000 ≤ M*q*q*q) ||
  (decide (305000000000 ≤ M*q*q*q*q ∧ 305000000000 ≤ M*q*q*320) &&
    (List.range 320).all fun r =>
      let T := 2*(M*q^2*r)
      let U := A*sigmaPE q 2*sigmaPE r 1
      let V := 2*(M*q*r^2)
      let W := A*sigmaPE q 1*sigmaPE r 2
      decide (r ≤ q ∨ ((T ≤ U ∨ U+184 ≤ T) ∧ (V ≤ W ∨ W+184 ≤ V))))

private def detail (g M A p : ℕ) : Bool :=
  let D := 2*M-A
  decide (2*M ≤ A ∨ 10^21 ≤ M*p^3) ||
  (decide (560 ≤ g ∨ 6000000 ≤ M ∨ A+560 ≤ 2*M) &&
    decide (380 ≤ g ∨ 250000000 ≤ M*p ∨ (250000000 ≤ M*p*p ∧ A%D+380 ≤ D)) &&
    (decide (184 ≤ g ∨ 305000000000 ≤ M*p*p) ||
      (decide (305000000000 ≤ M*660*660) &&
        (candidates 660).all fun q =>
          let B := A*(q+1)
          let R := 2*M*q-B
          decide (q ≤ p ∨ 2*M*q ≤ B ∨ 305000000000 ≤ M*q*q) ||
            (decide (B%R+184 ≤ R) && repeats M A q))))

private def checkLift (m S : ℕ) : Bool :=
  let g := Nat.gcd (2*m) S
  quick m g 270 && (quick m g 31 || (candidates 270).all fun p =>
    decide (2*m*p ≤ S*(p+1) ∨ 2*m*(p-1)^4 ≥ S*p^4) ||
      exps.all fun i => detail g (m*p^i) (S*sigmaPE p i) p)

private def gaps (a : ℕ) : List ℕ :=
  if a = 2 then [2,5,6,15,18,27,36] else [2,5,6,15,18]

private def checkCore (z a b c e : ℕ) : Bool :=
  let m := 3^a * 7^b * 13^c * z^e
  decide (10^21 ≤ m*31^4) ||
  let S := sigmaPE 3 a * sigmaPE 7 b * sigmaPE 13 c * sigmaPE z e
  let t := min 210 (m/100+1)
  decide (2*m ≤ S) ||
    (decide (10^21 ≤ m*t^4 ∨ 2*m*(t-1)^4 ≥ S*t^4) && checkLift m S &&
      (gaps a).all fun d => decide (d % Nat.gcd (2*m) S ≠ 0) ||
        (window m S 30 t).all fun p => decide (10^21 ≤ m*p^4) || checkGap p m S d)

private def coreCases (z a : ℕ) :=
  ((List.range 15).map (· + 1)).all fun b =>
    ((List.range 13).map (· + 1)).all fun c =>
      ((List.range 11).map (· + 1)).all (checkCore z a b c)

set_option maxHeartbeats 5000000 in
private lemma core_ok : ((List.range 25).map (· + 2)).all (coreCases 29) = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
private lemma other_ok : [31,37,41,43,47,53].all (fun z => coreCases z 2) = true := by
  decide +kernel


private lemma coprime_small {p : ℕ} (hp : p.Prime) (hl : 31 ≤ p) : p.Coprime smallPrimes := by
  have hsmall (k : ℕ) (hk : 0 < k) (hk' : k ≤ 29) : p.Coprime k :=
    hp.coprime_iff_not_dvd.mpr (fun h => (show k < p by omega).not_ge (Nat.le_of_dvd hk h))
  change p.Coprime (2*3*5*7*11*13*17*19*23*29)
  repeat' first | apply Nat.Coprime.mul_right | exact hsmall _ (by decide) (by decide)

private lemma candidate_mem {p u : ℕ} (hh : p < u) (hp : p.Prime) (hl : 31 ≤ p) :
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

private lemma exp_mem {i : ℕ} (hi : 1 ≤ i) (hi' : i < 9) : i ∈ exps := by
  exact List.mem_map.mpr ⟨i-1,List.mem_range.mpr (by omega),by omega⟩

private lemma window_mem {m S p u t : ℕ} (ht : t.Prime) (ht0 : 31 ≤ t) (hpt : p < t)
    (hu : t < u) (hd : S < 2*m) (hd' : S*(t+1) < 2*m*t) : t ∈ window m S p u := by
  have hlt : S/(2*m-S) < t := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    rw [mul_comm t, Nat.mul_sub_right_distrib]
    rw [mul_add,mul_one] at hd'
    omega
  simp only [window, List.mem_filter, List.mem_range'_1,decide_eq_true_eq]
  exact ⟨⟨by omega,by omega⟩,coprime_small ht ht0⟩

private lemma power_mem {m p i u : ℕ} {f : ℕ → Bool} (hp : p.Prime) (hi : 1 ≤ i) (hi' : i < 9)
    (h : checkPowers m p u f = true) (hs : m*p^i*u < 10^21) : f i = true := by
  unfold checkPowers at h
  split at h
  · rename_i ht
    have hi1 : i = 1 := by
      by_contra! hu
      exact hs.not_ge (ht.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right hp.pos (show 2 ≤ i by omega)))))
    rwa [hi1]
  exact List.all_eq_true.mp h i (exp_mem hi hi')

private lemma last_false {r s l m S d : ℕ} (hs : s.Prime) (hrs : r < s)
    (hl : 1 ≤ l) (hl' : l < 9) (hd : 0 < d) (hlow : S < 2*m)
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

private lemma two_false {q r s k l m S d : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hq : 31 ≤ q) (hqr : q < r) (hrs : r < s)
    (hk : 1 ≤ k) (hk' : k < 9) (hl : 1 ≤ l) (hl' : l < 9)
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
  rcases hck with (h|h|h)|⟨hg,hmod,hbad⟩|⟨hmax,hsieve⟩
  · exact hsmall.not_ge h
  · exact hdef.not_ge h
  · exact h (gcd_eq he)
  · have hr0 : g*x % S = w*d % S := inverse he hmod
    have hlt : m*(g*x) < g*10^21 := by rw [mul_left_comm]; exact Nat.mul_lt_mul_of_pos_left hsize hg
    have h0 : w*d % S ≤ g*x := hr0 ▸ Nat.mod_le (g*x) S
    exact hlt.not_ge (hbad.trans (Nat.mul_le_mul_left m h0))
  have ht : 2 ≤ min 8500 (4*m/(2*m-S)+1) := by
    apply le_min (by decide)
    have hh := (Nat.le_div_iff_mul_le (show 0 < 2*m-S by omega)).mpr (show 1*(2*m-S) ≤ 4*m by omega)
    omega
  have hr' : r < (min 8500 (4*m/(2*m-S)+1)) := by
    by_contra! hh
    rw [hbound ht hh] at hmax
    contradiction
  have hckr := List.all_eq_true.mp hsieve r (window_mem hr (by omega) hqr hr' hdef hdef1)
  simp only [Bool.or_eq_true, hbound hr.two_le le_rfl] at hckr
  have h := hckr.resolve_left Bool.false_ne_true
  have hu : m*r^k*r < 10^21 := by
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left m (Nat.mul_le_mul_left _ (hrs.le.trans (Nat.le_self_pow (by omega) _)))).trans_lt hsize
  have hcheck := power_mem hr hk hk' h hu
  refine last_false hs hrs hl hl' hd hdef2 ?_ ?_ hcheck
  · simpa only [mul_assoc] using hsize
  · simpa only [mul_assoc] using he

private lemma one_false {p q r s j k l m S d : ℕ} (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp : 31 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hj : 1 ≤ j) (hj' : j < 9) (hk : 1 ≤ k) (hk' : k < 9) (hl : 1 ≤ l) (hl' : l < 9)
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
  have ht : 2 ≤ min 3900 (6*m/(2*m-S)+1) := by
    apply le_min (by decide)
    have hh := (Nat.le_div_iff_mul_le (show 0 < 2*m-S by omega)).mpr (show 1*(2*m-S) ≤ 6*m by omega)
    omega
  have hq' : q < (min 3900 (6*m/(2*m-S)+1)) := by
    by_contra! hh
    rw [hbound ht hh] at hmax
    contradiction
  have hckq := List.all_eq_true.mp hsieve q (window_mem hq (by omega) hpq hq' hdef hdef1)
  simp only [Bool.or_eq_true, hbound hq.two_le le_rfl] at hckq
  have h := hckq.resolve_left Bool.false_ne_true
  have hu : m*q^j*q^2 < 10^21 := by
    rw [mul_assoc,sq]
    have hh : q*q ≤ r^k*s^l := Nat.mul_le_mul (hqr.le.trans (Nat.le_self_pow (by omega) _))
      ((by omega : q ≤ s).trans (Nat.le_self_pow (by omega) _))
    exact (Nat.mul_le_mul_left m (Nat.mul_le_mul_left _ hh)).trans_lt (by simpa only [mul_assoc] using hsize)
  have hcheck := power_mem hq hj hj' h hu
  refine two_false hr hs (by omega) hqr hrs hk hk' hl hl' hdef2 hdef3 hdef4 hd
    ?_ ?_ hcheck
  · simpa only [mul_assoc] using hsize
  · simpa only [mul_assoc] using he

private lemma first_bound {z a b c e p q r s i j k l m S : ℕ}
    (hz : z = 29 ∨ (a = 2 ∧ z ∈ ([31,37,41,43,47,53] : List ℕ)))
    (hz0 : 29 ≤ z) (ha : 2 ≤ a) (ha' : a < 27) (hb : 1 ≤ b) (hb' : b < 16)
    (hc : 1 ≤ c) (hc' : c < 14) (he0 : 1 ≤ e) (he' : e < 12)
    (hm : m = 3^a*7^b*13^c*z^e) (hS0 : S = sigmaPE 3 a*sigmaPE 7 b*sigmaPE 13 c*sigmaPE z e)
    (hp0 : 31 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hdef : S < 2*m) (hsize : m*(p^i*q^j*r^k*s^l) < 10^21)
    (hab : 2*m*(p^i*q^j*r^k*s^l) < S*(sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l)) :
    p < 210 ∧ p ≤ m/100 ∧ checkLift m S = true ∧ (gaps a : List ℕ).all (fun d =>
      decide (d % Nat.gcd (2*m) S ≠ 0) || (window m S 30 (min 210 (m/100+1))).all fun p =>
        decide (10^21 ≤ m*p^4) || checkGap p m S d) = true := by
  have ca : coreCases z a = true := by
    rcases hz with rfl|⟨rfl,hz⟩
    · exact List.all_eq_true.mp core_ok a (List.mem_map.mpr ⟨a-2,List.mem_range.mpr (by omega),by omega⟩)
    · exact List.all_eq_true.mp other_ok z hz
  unfold coreCases at ca
  have cb := List.all_eq_true.mp ca b (List.mem_map.mpr ⟨b-1,List.mem_range.mpr (by omega),by omega⟩)
  have cc := List.all_eq_true.mp cb c (List.mem_map.mpr ⟨c-1,List.mem_range.mpr (by omega),by omega⟩)
  have ce := List.all_eq_true.mp cc e (List.mem_map.mpr ⟨e-1,List.mem_range.mpr (by omega),by omega⟩)
  have hx : p^4 ≤ p^i*q^j*r^k*s^l := by
    rw [show p^4 = p*p*p*p by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_self_pow (by omega) p)
      (hpq.le.trans (Nat.le_self_pow (by omega) _)))
      ((by omega : p ≤ r).trans (Nat.le_self_pow (by omega) _)))
      ((by omega : p ≤ s).trans (Nat.le_self_pow (by omega) _))
  have hpow := (Nat.mul_le_mul_left m ((Nat.pow_le_pow_left hp0 4).trans hx)).trans_lt hsize
  simp only [checkCore, ← hm, ← hS0, Bool.or_eq_true, decide_eq_true_eq] at ce
  rcases ce with h|(h|h)
  · exact False.elim (hpow.not_ge h)
  · exact False.elim (hdef.not_ge h)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  let t := min 210 (m/100+1)
  have hm0 : 23751 ≤ m := by
    rw [hm]
    change 3^2*7^1*13^1*29^1 ≤ _
    gcongr <;> omega
  have ht : 2 ≤ t := by unfold t; omega
  suffices hp : p < t by
    unfold t at hp
    exact ⟨by omega,by omega,h.1.2,h.2⟩
  by_contra! hu
  rcases h.1.1 with hb|hb
  · exact ((Nat.mul_le_mul_left m ((Nat.pow_le_pow_left hu 4).trans hx)).trans_lt hsize).not_ge hb
  · exact hb.not_gt (ratio (Nat.sub_pos_of_lt hab) (Nat.add_sub_of_le hab.le)
      (ratio4 ht hu hpq.le hqr.le hrs.le i j k l) ht)

private lemma gap_false {z a b c e p q r s i j k l m S d : ℕ}
    (hz : z = 29 ∨ (a = 2 ∧ z ∈ ([31,37,41,43,47,53] : List ℕ)))
    (hz0 : 29 ≤ z) (ha : 2 ≤ a) (ha' : a < 27) (hb : 1 ≤ b) (hb' : b < 16)
    (hc : 1 ≤ c) (hc' : c < 14) (he0 : 1 ≤ e) (he' : e < 12)
    (hm : m = 3^a*7^b*13^c*z^e) (hS0 : S = sigmaPE 3 a*sigmaPE 7 b*sigmaPE 13 c*sigmaPE z e)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp0 : 31 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hi : 1 ≤ i) (hi' : i < 9) (hj : 1 ≤ j) (hj' : j < 9) (hk : 1 ≤ k) (hk' : k < 9) (hl : 1 ≤ l) (hl' : l < 9)
    (hdef : S < 2*m) (hdef1 : S*(p+1) < 2*m*p)
    (hdef2 : S*sigmaPE p i < 2*(m*p^i))
    (hdef3 : S*sigmaPE p i*(q+1) < 2*(m*p^i)*q)
    (hdef4 : S*sigmaPE p i*sigmaPE q j < 2*(m*p^i*q^j))
    (hdef5 : S*sigmaPE p i*sigmaPE q j*(r+1) < 2*(m*p^i*q^j)*r)
    (hdef6 : S*sigmaPE p i*sigmaPE q j*sigmaPE r k < 2*(m*p^i*q^j*r^k))
    (hd : 0 < d) (hd' : d ∈ (gaps a : List ℕ))
    (hsize : m*(p^i*q^j*r^k*s^l) < 10^21)
    (he : 2*m*(p^i*q^j*r^k*s^l)+d = S*(sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l)) : False := by
  obtain ⟨hpp,h40,_,h⟩ := first_bound hz hz0 ha ha' hb hb' hc hc' he0 he' hm hS0 hp0 hpq hqr hrs hi hj hk hl
    hdef hsize (by omega)
  have hpt : 31 ≤ p := by omega
  have hr4 := ratio hd he (ratio4 hp.two_le le_rfl hpq.le hqr.le hrs.le i j k l) hp.two_le
  have htest := List.all_eq_true.mp h d hd'
  simp only [Bool.or_eq_true, decide_eq_true_eq] at htest
  have hlist := htest.resolve_left (by exact fun h => h (gcd_eq he))
  have hh := List.all_eq_true.mp hlist p (window_mem hp hpt (by omega) (by omega) hdef hdef1)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at hh
  have hmp : m*p^4 < 10^21 := by
    apply lt_of_le_of_lt _ hsize
    rw [show p^4 = p*p*p*p by ring]
    gcongr <;> exact le_trans (by omega : p ≤ _) (Nat.le_self_pow (by omega) _)
  have hf := hh.resolve_left hmp.not_ge
  simp only [checkGap, Bool.or_eq_true, decide_eq_true_eq] at hf
  rcases hf with (h|h|h)|h
  · exact h (gcd_eq he)
  · exact hr4.not_ge h
  · exact hdef1.not_ge h
  have hu : m*p^i*p^3 < 10^21 := by
    have hh : p^3 ≤ q^j*r^k*s^l := by
      rw [show p^3 = p*p*p by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul (hpq.le.trans (Nat.le_self_pow (by omega) _))
        ((by omega : p ≤ r).trans (Nat.le_self_pow (by omega) _)))
        ((by omega : p ≤ s).trans (Nat.le_self_pow (by omega) _))
    exact (Nat.mul_le_mul_left _ hh).trans_lt (by simpa only [mul_assoc] using hsize)
  have hcheck := power_mem hp hi hi' h hu
  refine one_false hq hr hs hpt hpq hqr hrs hj hj' hk hk' hl hl' hdef2 hdef3 hdef4 hdef5 hdef6 hd
    ?_ ?_ hcheck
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

private lemma core_sum {z : ℕ} (hz : z.Prime) (hz0 : 29 ≤ z) (a b c e : ℕ) :
    DivisorSum (3^a*7^b*13^c*z^e)
      (sigmaPE 3 a * sigmaPE 7 b * sigmaPE 13 c * sigmaPE z e) := by
  let L : List (ℕ × ℕ) := [(3,a),(7,b),(13,c),(z,e)]
  have hpr : ∀ x ∈ L, x.1.Prime := by
    intro x hx
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> dsimp only <;> first | exact hz | decide
  have hsig := sum_divisors_eq_prod_sigmaPE L hpr (by simp [L]; omega)
  simpa only [DivisorSum, L, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, mul_assoc] using hsig

private lemma DivisorSum.extend {p m S : ℕ} (h : DivisorSum m S) (hp : p.Prime)
    (hc : ¬p ∣ m) (e : ℕ) : DivisorSum (m*p^e) (S*sigmaPE p e) := by
  unfold DivisorSum at *
  rw [sum_divisors_mul_coprime ((hp.coprime_iff_not_dvd.mpr hc).symm.pow_right e),
    sum_divisors_prime_pow_eq_sigmaPE hp, h]

private lemma DivisorSum.one {p m S : ℕ} (h : DivisorSum m S) (hp : p.Prime)
    (hc : ¬p ∣ m) : DivisorSum (m*p) (S*(p+1)) := by
  simpa [sigmaPE,add_comm] using h.extend hp hc 1

private lemma core_coprime {p z : ℕ} (hp : p.Prime) (hz : 29 ≤ z) (hp0 : z < p) (a b c e : ℕ) :
    ¬p ∣ 3^a*7^b*13^c*z^e := by
  apply not_dvd_extend e hp _ (by omega : 0 < z) hp0
  apply not_dvd_extend c hp _ (by decide) (by omega)
  apply not_dvd_extend b hp _ (by decide) (by omega)
  exact fun h => (show 3 < p by omega).not_ge (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h))

private lemma core_dvd {z a b c e : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e) :
    819*z ∣ 3^a*7^b*13^c*z^e := by
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.pow_dvd_pow 3 ha)
    (Nat.pow_dvd_pow 7 hb)) (Nat.pow_dvd_pow 13 hc)) (dvd_pow_self z (by omega))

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
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e)
    (hz : 29 ≤ z) (hp : 31 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hsize : 3^a*7^b*13^c*z^e*p^i*q^j*r^k*s^l < 10^21) :
    a < 27 ∧ b < 16 ∧ c < 14 ∧ e < 12 ∧ i < 9 ∧ j < 9 ∧ k < 9 ∧ l < 9 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · by_contra! h
    suffices 3^27*7^1*13^1*29^1*31^1*31^1*31^1*31^1 ≤
        3^a*7^b*13^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! h
    suffices 3^2*7^16*13^1*29^1*31^1*31^1*31^1*31^1 ≤
        3^a*7^b*13^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! h
    suffices 3^2*7^1*13^14*29^1*31^1*31^1*31^1*31^1 ≤
        3^a*7^b*13^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! h
    suffices 3^2*7^1*13^1*29^12*31^1*31^1*31^1*31^1 ≤
        3^a*7^b*13^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! h
    suffices 3^2*7^1*13^1*29^1*31^9*31^1*31^1*31^1 ≤
        3^a*7^b*13^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! h
    suffices 3^2*7^1*13^1*29^1*31^1*31^9*31^1*31^1 ≤
        3^a*7^b*13^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega

  · by_contra! h
    suffices 3^2*7^1*13^1*29^1*31^1*31^1*31^9*31^1 ≤
        3^a*7^b*13^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! h
    suffices 3^2*7^1*13^1*29^1*31^1*31^1*31^1*31^9 ≤
        3^a*7^b*13^c*z^e*p^i*q^j*r^k*s^l by omega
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
  (6000000 ≤ M ∨ A+560 ≤ 2*M) ∧
  (250000000 ≤ M*q^j ∨ A*sigmaPE q j+380 ≤ 2*(M*q^j)) ∧
  (305000000000 ≤ M*q^j*r^k ∨ A*sigmaPE q j*sigmaPE r k+184 ≤ 2*(M*q^j*r^k))

private lemma gcd_margin {m S u v D : ℕ} (h : S*v < 2*m*u) (hl : D ≤ Nat.gcd (2*m) S) :
    S*v+D ≤ 2*m*u := by
  have hd := Nat.dvd_sub (dvd_mul_of_dvd_left (Nat.gcd_dvd_left (2*m) S) u)
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_right (2*m) S) v)
  have := hl.trans (Nat.le_of_dvd (Nat.sub_pos_of_lt h) hd)
  omega

private lemma detail_ok {m S p i : ℕ} (hp : p.Prime) (hp0 : 31 ≤ p)
    (hi : 1 ≤ i) (hi' : i < 9) (dp : S*(p+1) < 2*m*p)
    (hratio : 2*m*(p-1)^4 < S*p^4) (h : checkLift m S = true) :
    detail (Nat.gcd (2*m) S) (m*p^i) (S*sigmaPE p i) p = true := by
  have fast {u : ℕ} (hu : u ≤ p) (hq : quick m (Nat.gcd (2*m) S) u = true) :
      detail (Nat.gcd (2*m) S) (m*p^i) (S*sigmaPE p i) p = true := by
    have h1 := Nat.mul_le_mul_left m (hu.trans (Nat.le_self_pow (by omega : i ≠ 0) p))
    have h2 := Nat.mul_le_mul h1 hu
    have h3 := Nat.mul_le_mul h2 hu
    simp only [quick,decide_eq_true_eq] at hq
    simp only [detail,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    exact .inr ⟨⟨by omega,by omega⟩,.inl (by omega)⟩
  simp only [checkLift,Bool.and_eq_true,Bool.or_eq_true] at h
  by_cases hu : 270 ≤ p
  · exact fast hu h.1
  rcases h.2 with h|h
  · exact fast hp0 h
  have hh := List.all_eq_true.mp h p (candidate_mem (by omega) hp hp0)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at hh
  exact List.all_eq_true.mp (hh.resolve_left (by omega)) i (exp_mem hi hi')

private lemma margins_of_detail {M A g p q r j k : ℕ}
    (hpq : p < q) (hqr : q < r) (hp : 31 ≤ p) (hq : q.Prime)
    (hj : 1 ≤ j) (hk : 1 ≤ k) (d1 : A < 2*M) (dq : A*(q+1) < 2*M*q)
    (d2 : A*sigmaPE q j < 2*(M*q^j)) (d3 : A*sigmaPE q j*sigmaPE r k < 2*(M*q^j*r^k))
    (hm1 : g ≤ 2*M-A) (hm2 : g ≤ 2*(M*q^j)-A*sigmaPE q j)
    (hm3 : g ≤ 2*(M*q^j*r^k)-A*sigmaPE q j*sigmaPE r k)
    (hsize : M*p^3 < 10^21) (h : detail g M A p = true) : Margins M A q j r k := by
  simp only [detail,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h.resolve_left (by omega)
  have hq1 := Nat.le_self_pow (by omega : j ≠ 0) q
  have hr1 := Nat.le_self_pow (by omega : k ≠ 0) r
  have hQ : M*p ≤ M*q^j := Nat.mul_le_mul_left _ (hpq.le.trans hq1)
  have hR : M*p*p ≤ M*q^j*r^k := Nat.mul_le_mul hQ ((by omega : p ≤ r).trans hr1)
  refine ⟨by omega,?_,?_⟩
  · rcases h2 with h2|h2|⟨hb,hd⟩
    · omega
    · omega
    by_cases h : j = 1
    · subst j
      simp only [pow_one,show sigmaPE q 1 = q+1 by simp [sigmaPE,add_comm],← mul_assoc 2 _ q] at d2 ⊢
      exact .inr (next_deficit d1 d2 hd)
    left
    apply hb.trans
    rw [mul_assoc,← sq]
    gcongr <;> omega
  · rcases h3 with h3|⟨hmax,h3⟩
    · omega
    by_cases h : 305000000000 ≤ M*q^j*r^k
    · exact .inl h
    right
    have hq0 : q < 660 := by
      by_contra! hh
      apply h; apply hmax.trans
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    have hv := List.all_eq_true.mp h3 q (candidate_mem hq0 hq (by omega))
    have hq2 : M*q*q ≤ M*q^j*r^k := Nat.mul_le_mul (Nat.mul_le_mul_left _ hq1) (by omega)
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨hres,hrpt⟩ := hv.resolve_left (by omega)
    by_cases h11 : j = 1 ∧ k = 1
    · obtain ⟨rfl,rfl⟩ := h11
      simp only [pow_one,show sigmaPE q 1 = q+1 by simp [sigmaPE,add_comm],
        show sigmaPE r 1 = r+1 by simp [sigmaPE,add_comm],← mul_assoc 2 _ r] at d2 d3 h ⊢
      rw [mul_assoc 2 M q] at hres
      exact next_deficit d2 d3 hres
    have hmin : M*q*q*q ≤ M*q^j*r^k := by
      by_cases hj2 : 2 ≤ j
      · rw [mul_assoc M, ← sq]; gcongr <;> omega
      · rw [mul_assoc (M*q), ← sq]; gcongr <;> omega
    simp only [repeats,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hrpt
    obtain ⟨⟨h4,hr0⟩,hrpt⟩ := hrpt.resolve_left (by omega)
    have he : j + k < 4 := by
      by_contra! hh
      apply h; apply h4.trans
      rw [show M*q*q*q*q = M*q^4 by ring, mul_assoc]
      apply Nat.mul_le_mul_left
      exact (Nat.pow_le_pow_right hq.pos hh).trans (by rw [pow_add]; gcongr)
    have hr1 : r < 320 := by
      by_contra! hh
      apply h; apply hr0.trans
      by_cases hj2 : 2 ≤ j
      · rw [mul_assoc M, ← sq]; gcongr <;> omega
      · rw [mul_assoc (M*q)]
        refine Nat.mul_le_mul (Nat.mul_le_mul_left M hq1) ?_
        exact (Nat.mul_le_mul hqr.le hh).trans ((sq r).symm.le.trans
          (Nat.pow_le_pow_right (by omega) (by omega)))
    have ht := (of_decide_eq_true (List.all_eq_true.mp hrpt r (List.mem_range.mpr hr1))).resolve_left hqr.not_ge
    rcases (show (j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 1) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp only [pow_one] at d3 ⊢; exact ht.2.resolve_left d3.not_ge
    · simp only [pow_one] at d3 ⊢; exact ht.1.resolve_left d3.not_ge

private lemma lift_margins {M A q r s j k l : ℕ} (hM : 736281 ≤ M)
    (hc : Margins M A q j r k) (hq : 31 ≤ q) (hqr : q < r) (hrs : r < s)
    (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hsize : M*q^j*r^k*s^l < 10^21)
    (hab : 2*M*(q^j*r^k*s^l) < A*(sigmaPE q j*sigmaPE r k*sigmaPE s l)) :
    1000*(74+q*37) ≤ 408*M ∧ 1000*(74+r*37) ≤ 408*(M*q^j) := by
  have hQ : 6000000 ≤ M*q^j := by
    suffices 736281*31^1 ≤ M*q^j by omega
    gcongr; omega
  obtain ⟨h1,h2,_⟩ := hc
  constructor
  · rcases h1 with h|h
    · have hu : q < 56000 := by
        by_contra! hu
        suffices 6000000*56000^1*56000^1*56000^1 ≤ M*q^j*r^k*s^l by omega
        gcongr <;> omega
      omega
    have hq3 := ratio (Nat.sub_pos_of_lt hab) (Nat.add_sub_of_le hab.le)
      (ratio3 (by omega : 2 ≤ q) le_rfl hqr.le hrs.le j k l) (by omega)
    have h3 : 560*q < 6*M := by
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
    · have hu : r < 2100000 := by
        by_contra! hu
        suffices 250000000*2100000^1*2100000^1 ≤ M*q^j*r^k*s^l by omega
        gcongr <;> omega
      omega
    have hab' : 2*(M*q^j)*(r^k*s^l) < A*sigmaPE q j*(sigmaPE r k*sigmaPE s l) := by
      simpa only [mul_assoc] using hab
    have h2 := ratio (Nat.sub_pos_of_lt hab') (Nat.add_sub_of_le hab'.le)
      (ratio2 (by omega : 2 ≤ r) le_rfl hrs.le k l) (by omega)
    have h3 : 380*r < 4*(M*q^j) := by
      apply Nat.lt_of_mul_lt_mul_right (a := r)
      have h4 := Nat.mul_le_mul_right (r^2) h
      have h5 : (r-1)^2 + 2*r = r^2+1 := by nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ r)]
      have h6 := congrArg (2*(M*q^j) * ·) h5
      ring_nf at h2 h4 h6 ⊢
      omega
    omega

private lemma last_lift {P T s l : ℕ} (hs : s.Prime) (hP : 23751 ≤ P)
    (hlarge : 305000000000 ≤ P ∨ T+184 ≤ 2*P)
    (hsize : P*s^l < 10^21) (hl : 1 ≤ l) (hab : 2*(P*s^l) < T*sigmaPE s l) :
    1000*(74+s*37) ≤ 408*P := by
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

private def tinySeed819 : List ℕ := [273,117,91,63,39,21,13,9,7,3,1]


private lemma tinyTwo {n d : ℕ} (hcore : 819 ∣ n) (hn : 819 ≤ n) (hd : 0 < d) (hd' : d < 37)
    (hrep : d ∉ ([2,5,6,15,18,27,36] : List ℕ)) : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = d := by
  have hsub : tinySeed819.toFinset ⊆ n.properDivisors := by
    have ck : tinySeed819.all (fun x => decide (819 % x = 0 ∧ x < 819)) = true := by decide +kernel
    intro x hx
    obtain ⟨hxv,hlt⟩ := of_decide_eq_true (List.all_eq_true.mp ck x (List.mem_toFinset.mp hx))
    exact Nat.mem_properDivisors.mpr ⟨(Nat.dvd_of_mod_eq_zero hxv).trans hcore,hlt.trans_le hn⟩
  have hiv := validIvs_subsetSumIvs tinySeed819 (nodup_of_nodupBool (by decide +kernel : nodupBool tinySeed819 = true))
  simp only [List.mem_cons,List.not_mem_nil] at hrep
  obtain ⟨T,hT,ht⟩ : ∃ T ⊆ tinySeed819.toFinset, ∑ x ∈ T, x = d := by
    rcases (show d ≤ 1 ∨ (3 ≤ d ∧ d ≤ 4) ∨ (7 ≤ d ∧ d ≤ 14) ∨ (16 ≤ d ∧ d ≤ 17) ∨ (19 ≤ d ∧ d ≤ 26) ∨ (28 ≤ d ∧ d ≤ 35) by omega) with h|h|h|h|h|h
    · exact hiv (0,1) (by decide +kernel) _ (Nat.zero_le d) h
    · exact hiv (3,4) (by decide +kernel) _ h.1 (by omega)
    · exact hiv (7,14) (by decide +kernel) _ h.1 (by omega)
    · exact hiv (16,17) (by decide +kernel) _ h.1 (by omega)
    · exact hiv (19,26) (by decide +kernel) _ h.1 (by omega)
    · exact hiv (28,35) (by decide +kernel) _ h.1 (by omega)
  exact ⟨T,hT.trans hsub,ht⟩

private def tinySeed2457 : List ℕ := [819,351,273,189,117,91,63,39,27,21,13,9,7,3,1]


private lemma tinyMany {n d : ℕ} (hcore : 2457 ∣ n) (hn : 2457 ≤ n) (hd : 0 < d) (hd' : d < 37)
    (hrep : d ∉ ([2,5,6,15,18] : List ℕ)) : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = d := by
  have hsub : tinySeed2457.toFinset ⊆ n.properDivisors := by
    have ck : tinySeed2457.all (fun x => decide (2457 % x = 0 ∧ x < 2457)) = true := by decide +kernel
    intro x hx
    obtain ⟨hxv,hlt⟩ := of_decide_eq_true (List.all_eq_true.mp ck x (List.mem_toFinset.mp hx))
    exact Nat.mem_properDivisors.mpr ⟨(Nat.dvd_of_mod_eq_zero hxv).trans hcore,hlt.trans_le hn⟩
  have hiv := validIvs_subsetSumIvs tinySeed2457 (nodup_of_nodupBool (by decide +kernel : nodupBool tinySeed2457 = true))
  simp only [List.mem_cons,List.not_mem_nil] at hrep
  obtain ⟨T,hT,ht⟩ : ∃ T ⊆ tinySeed2457.toFinset, ∑ x ∈ T, x = d := by
    rcases (show d ≤ 1 ∨ (3 ≤ d ∧ d ≤ 4) ∨ (7 ≤ d ∧ d ≤ 14) ∨ (16 ≤ d ∧ d ≤ 17) ∨ (19 ≤ d ∧ d ≤ 36) by omega) with h|h|h|h|h
    · exact hiv (0,1) (by decide +kernel) _ (Nat.zero_le d) h
    · exact hiv (3,4) (by decide +kernel) _ h.1 (by omega)
    · exact hiv (7,14) (by decide +kernel) _ h.1 (by omega)
    · exact hiv (16,17) (by decide +kernel) _ h.1 (by omega)
    · exact hiv (19,2004) (by decide +kernel) _ h.1 (by omega)
  exact ⟨T,hT.trans hsub,ht⟩

private lemma cover_finish {n P S s l : ℕ} (hc : Cover P) (hs : s.Prime) (hcop : ¬s ∣ P)
    (hP : 23751 ≤ P) (hbig : 305000000000 ≤ P ∨ S+184 ≤ 2*P)
    (hd : S < 2*P) (hs0 : 31 ≤ s) (hl : 1 ≤ l)
    (hn : n = P*s^l) (hsize : n < 10^21) (hσ : DivisorSum n (S*sigmaPE s l))
    (hw : n.Weird) (hlo : 37 ≤ S*sigmaPE s l - 2*n) : False := by
  subst n
  have hab : 2*(P*s^l) < S*sigmaPE s l := by omega
  obtain ⟨A,hA,hB,hiv⟩ := lift_cover l hc hs hcop (last_lift hs hP hbig hsize hl hab)
  have hs1 := sigmaPE_mul_sub_lt_of_le (by decide) hs0 l
  have hsig : S*sigmaPE s l*30 ≤ 62*(P*s^l) := by
    have h := Nat.mul_le_mul hd.le hs1.le
    convert h using 1 <;> ring
  have hnp : 23751 ≤ P*s^l := hP.trans (Nat.le_mul_of_pos_right _ (pow_pos hs.pos _))
  obtain ⟨T,hT,ht⟩ := hiv _ hlo (by omega)
  unfold DivisorSum at hσ
  exact hw.2 (pseudoperfect_of_complement (by omega) (by rw [hσ]; exact hab)
    (hT.trans hA) (by rw [hσ]; exact ht))

set_option maxHeartbeats 1800000 in
private lemma main_step {n z a b c e p q r s i j k l : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) 
    (hz : z.Prime) (hz0 : 29 ≤ z) (hzp : z < p) (hza : z = 29 ∨ a = 2)
    (hpfix : 31 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hn : n = 3^a*7^b*13^c*z^e*p^i*q^j*r^k*s^l)
    (hsize : n < 10^21) (hw : n.Weird) (hdef : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  let m := 3^a*7^b*13^c*z^e
  let S := sigmaPE 3 a*sigmaPE 7 b*sigmaPE 13 c*sigmaPE z e
  let P := m*p^i*q^j*r^k
  let T := S*sigmaPE p i*sigmaPE q j*sigmaPE r k
  have hsize' : m*p^i*q^j*r^k*s^l < 10^21 := hn ▸ hsize
  have hq0 : 31 ≤ q := by omega
  have hp0 : 31 ≤ p := by omega
  obtain ⟨ha',hb',hc',he',hi',hj',hk',hl'⟩ := aux_bounds ha hb hc he hz0 hp0 hpq hqr hrs hi hj hk hl hsize'
  have hd0 : 819*z ∣ m := core_dvd ha hb hc he
  have hm : 23751 ≤ m := (show 23751 ≤ 819*z by omega).trans (Nat.le_of_dvd (by dsimp only [m]; positivity) hd0)
  have hPi := Nat.le_self_pow (by omega : i ≠ 0) p
  have hQj := Nat.le_self_pow (by omega : j ≠ 0) q
  have hRk := Nat.le_self_pow (by omega : k ≠ 0) r
  have hSl := Nat.le_self_pow (by omega : l ≠ 0) s
  have hm1 : 736281 ≤ m*p^i := (by decide : 736281 ≤ 23751*31).trans (Nat.mul_le_mul hm ((by omega : 31 ≤ p).trans hPi))
  have hP : 23751 ≤ P := hm.trans ((Nat.le_mul_of_pos_right m (show 0 < p^i by omega)).trans
    ((Nat.le_mul_of_pos_right _ (show 0 < q^j by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))))
  have cp {u : ℕ} (hu : u.Prime) (hu0 : z < u) : ¬u ∣ m := core_coprime hu hz0 hu0 a b c e
  have cq {u : ℕ} (hu : u.Prime) (hu0 : p < u) : ¬u ∣ m*p^i :=
    not_dvd_extend i hu (cp hu (by omega)) hp.pos hu0
  have cr {u : ℕ} (hu : u.Prime) (hu0 : q < u) : ¬u ∣ m*p^i*q^j :=
    not_dvd_extend j hu (cq hu (by omega)) hq.pos hu0
  have cs : ¬s ∣ P := not_dvd_extend k hs (cr hs (by omega)) hr.pos hrs
  have h0 : DivisorSum m S := core_sum hz hz0 a b c e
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
  have hzz : z = 29 ∨ (a = 2 ∧ z ∈ ([31,37,41,43,47,53] : List ℕ)) := by
    by_cases h29 : z = 29
    · exact .inl h29
    have h := hza.resolve_left h29
    right
    refine ⟨h,?_⟩
    have h56 : z < 56 := by
      by_contra! hu
      have hr4 := ratio (Nat.sub_pos_of_lt hab4) (Nat.add_sub_of_le hab4.le)
        (ratio4 (by decide : 2 ≤ 56) (by omega) hpq.le hqr.le hrs.le i j k l) (by decide)
      have hb0 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 7) le_rfl b).le
      have hc0 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 13) le_rfl c).le
      have hz1 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 56) hu e).le
      have hs' := Nat.mul_le_mul (Nat.mul_le_mul hb0 hc0) hz1
      dsimp only [m,S] at hr4
      rw [h, show sigmaPE 3 2 = 13 by decide] at hr4
      norm_num at hs' hr4
      ring_nf at hs' hr4
      omega
    have h30 : 30 ≤ z := by omega
    interval_cases z <;> revert hz <;> decide
  obtain ⟨_,hp40,hlift,_⟩ := first_bound hzz hz0 ha ha' hb hb' hc hc' he he' rfl rfl hp0 hpq hqr hrs hi hj hk hl
    d0 hsize4 hab4
  have dp := hpre ((Nat.mul_dvd_mul dvd_rfl (dvd_pow_self p (by omega : i ≠ 0))).trans dd1)
    (h0.one hp (cp hp (by omega)))
  rw [← mul_assoc] at dp
  have dq := hpre ((Nat.mul_dvd_mul dvd_rfl (dvd_pow_self q (by omega : j ≠ 0))).trans dd2)
    (h1.one hq (cq hq hpq))
  rw [← mul_assoc] at dq
  have hadd : 37 ≤ T*sigmaPE s l - 2*n := by
    let d := T*sigmaPE s l - 2*n
    by_contra! h
    change d < 37 at h
    have hpos : 0 < d := Nat.sub_pos_of_lt hab
    by_cases hd : d ∈ gaps a
    · have dr := hpre (Nat.mul_dvd_mul dvd_rfl (dvd_pow_self r (by omega : k ≠ 0))) (h2.one hr (cr hr hqr))
      rw [← mul_assoc] at dr
      refine gap_false hzz hz0 ha ha' hb hb' hc hc' he he' rfl rfl hp hq hr hs hpfix hpq hqr hrs
        hi hi' hj hj' hk hk' hl hl' d0 dp d1 dq d2 dr d3 hpos hd hsize4 ?_
      have hh : 2*n + d = T*sigmaPE s l := Nat.add_sub_of_le hab.le
      rw [hn'] at hh
      simpa only [P,T,m,S,mul_assoc] using hh
    · have hmn : m ∣ n := by rw [hn']; exact dvd_mul_of_dvd_left dd0 _
      have hshow : ∃ D ⊆ n.properDivisors, ∑ x ∈ D, x = d := by
        by_cases h2 : a = 2
        · have hnd : 819 ∣ n := (dvd_mul_right 819 z).trans (hd0.trans hmn)
          exact tinyTwo hnd (Nat.le_of_dvd hnp hnd) hpos h (by simpa only [gaps,h2,if_true] using hd)
        · have hnd : 2457 ∣ n := by
            apply dvd_trans _ hmn
            exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (Nat.mul_dvd_mul
              (Nat.pow_dvd_pow 3 (by omega : 3 ≤ a)) (Nat.pow_dvd_pow 7 hb)) (Nat.pow_dvd_pow 13 hc)) _
          exact tinyMany hnd (Nat.le_of_dvd hnp hnd) hpos h (by simpa only [gaps,h2,if_false] using hd)
      obtain ⟨D,hD,hD'⟩ := hshow
      unfold DivisorSum at h4
      exact hw.2 (pseudoperfect_of_complement hnp (by rw [h4]; exact hab) hD (by rw [h4]; exact hD'))
  have c1 : Cover (m*p^i) := lift_cover i (core_cover ha hb hc he hzz) hp (cp hp (by omega)) (by omega)
  have hr4 := ratio (Nat.sub_pos_of_lt hab4) (Nat.add_sub_of_le hab4.le)
    (ratio4 hp.two_le le_rfl hpq.le hqr.le hrs.le i j k l) hp.two_le
  have hcert := detail_ok hp hp0 hi hi' dp hr4 hlift
  have hsmall : m*p^i*p^3 < 10^21 := by
    rw [show m*p^i*p^3 = m*p^i*p*p*p by ring]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (hpq.le.trans hQj))
      (show p ≤ r^k by omega)) (show p ≤ s^l by omega)).trans_lt hsize'
  let g := Nat.gcd (2*m) S
  have dv {u v : ℕ} (h : S*v < 2*(m*u)) : g ≤ 2*(m*u)-S*v := by
    rw [← mul_assoc 2 m u] at h ⊢
    have := gcd_margin (D := g) h le_rfl
    omega
  have hg1 := dv d1
  have hg2 : g ≤ 2*(m*p^i*q^j)-S*sigmaPE p i*sigmaPE q j := by
    rw [mul_assoc m,mul_assoc S]
    exact dv (by simpa only [mul_assoc] using d2)
  have hg3 : g ≤ 2*(m*p^i*q^j*r^k)-S*sigmaPE p i*sigmaPE q j*sigmaPE r k := by
    simp only [mul_assoc]
    apply dv
    simpa only [P,T,mul_assoc] using d3
  have hmarg := margins_of_detail hpq hqr hp0 hq hj hk d1 dq d2 d3 hg1 hg2 hg3 hsmall hcert
  obtain ⟨c2,c3⟩ := lift_margins hm1 hmarg hq0 hqr hrs hj hk hl hsize' (by simpa only [mul_assoc] using hab4)
  have c4 := lift_cover j c1 hq (cq hq hpq) c2
  have c5 := lift_cover k c4 hr (cr hr hqr) c3
  exact cover_finish c5 hs cs hP hmarg.2.2 d3 (by omega) hl hn' hsize h4 hw hadd

end OddThirteenCutoffTwentyOne

open OddThirteenCutoffTwentyOne

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro ⟨h23,h31,_⟩ xs ys ⟨hxs,hys,hlen⟩ hgood n hnmax hw hdef
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨u,a⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨v,b⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨w,c⟩, xs3, h13, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨h3, rfl, ha, _⟩
  rcases h7 with ⟨h7, rfl, hb, _⟩
  rcases h13 with ⟨h13, rfl, hc, _⟩
  change 2 ≤ a at ha
  rcases ys with _ | ⟨⟨z,e⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  obtain ⟨hz0,_,hz,hzo,he,hrest⟩ := hys
  change 21 ≤ z at hz0
  change Nat.Prime z at hz
  by_cases hz23 : z = 23
  · subst z
    exact h23 [(3,a),(7,b),(13,c),(23,e)] [(p,i),(q,j),(r,k),(s,l)]
      ⟨.cons ⟨h3,rfl,ha,by simp⟩ (.cons ⟨h7,rfl,hb,by simp⟩
        (.cons ⟨h13,rfl,hc,by simp⟩ (.cons ⟨hz,rfl,he,by simp⟩ .nil))),hrest,rfl⟩ hgood hnmax hw hdef
  have hz29 : 29 ≤ z := by
    by_contra! hu
    interval_cases z <;> contradiction
  by_cases h : 3 ≤ a ∧ 31 ≤ z
  · exact h31 [(3,a),(7,b),(13,c)] [(z,e),(p,i),(q,j),(r,k),(s,l)]
      ⟨.cons ⟨h3,rfl,h.1,by simp⟩ (.cons ⟨h7,rfl,hb,by simp⟩ (.cons ⟨h13,rfl,hc,by simp⟩ .nil)),
        ⟨h.2,by change 2 < z; omega,hz,hzo,he,hrest⟩,rfl⟩ hgood hnmax hw hdef
  have hza : z = 29 ∨ a = 2 := by
    by_contra! hh
    have heq : z = 30 := by omega
    subst z
    exact (by decide : ¬ Nat.Prime 30) hz
  obtain ⟨hp0,_,hp,_,hi,hpq,_,hq,_,hj,hqr,_,hr,_,hk,hrs,_,hs,_,hl,_⟩ := hrest
  change z+2 ≤ p at hp0
  change p+2 ≤ q at hpq
  change q+2 ≤ r at hqr
  change r+2 ≤ s at hrs
  have hn : n = 3^a*7^b*13^c*z^e*p^i*q^j*r^k*s^l := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  exact main_step ha hb hc he hp hq hr hs hz hz29 (by omega) hza (by omega) (by omega) (by omega) (by omega)
    hi hj hk hl hn hnmax hw hdef

