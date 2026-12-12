import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H4.R1
-- Credit: @para1lel
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   (closes [(3, 6, true), (5, 1, false), (17, 1, false)] 19 5 (10 ^ 21) ∧     closes [(3, 6, true), (5, 1, false)] 25 6 (10 ^ 21) ∧     closes [(3, 6, true), (5, 2, false), (23, 1, false), (43, 1, false)] 45 4 (10 ^ 21) ∧     closes [(3, 6, true), (5, 2, false), (23, 1, false)] 61 5 (10 ^ 21)) →   ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →     3 ∣ n → n.primeFactors.card = 8 → 5 ∣ n → ¬ 7 ∣ n → n.factorization 3 = 6 → n.Pseudoperfect

-- For v₅ = 1, lift a complete interval of multiples of three from 3645.
-- For v₅ ≥ 2, after applying the hypotheses for 17 and the cutoff 25,
-- deficiency forces the first two primes z ∈ {19,23} and p ≥ 37.
-- Lift ordinary intervals in this last case, excluding the four small gaps
-- by a modular inverse certificate.
-- The sigmaPE, merged interval, lifting and complement lemmas are adapted
-- from @adammcarter and @bdolan02 (PRs 235310 and 235023).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H3.R2.H4.R1.H3.lean (via LTS Wiki)

namespace OddSixEightFactors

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

private lemma cover_mul_prime_pow_sym {A : Finset ℕ} {c S L p : ℕ}
    (hsum : ∑ d ∈ A, d = c * S)
    (hL : 0 < L) (hp : 2 ≤ p)
    (hndvd : ∀ d ∈ A, ¬ p ∣ d)
    (hstep : 2 * L + p * L ≤ S + 1)
    (hcov : ∀ t, L ≤ t → t ≤ S - L → ∃ T ⊆ A, ∑ d ∈ T, d = c * t)
    (a : ℕ) :
    ∃ B : Finset ℕ,
      (∀ d ∈ B, ∃ x ∈ A, ∃ j ≤ a, d = x * p ^ j) ∧
      ∑ d ∈ B, d = c * (S * sigmaPE p a) ∧
      ∀ t, L ≤ t → t ≤ S * sigmaPE p a - L → ∃ T ⊆ B, ∑ d ∈ T, d = c * t := by
  have h2L : 2 * L ≤ S := by nlinarith
  induction a with
  | zero =>
    refine ⟨A, ?_, ?_, ?_⟩
    · intro d hd; exact ⟨d, hd, 0, le_rfl, by simp⟩
    · simp [sigmaPE, hsum]
    · simpa [sigmaPE] using hcov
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
    have himg_sum : ∑ d ∈ img, d = c * (p * Sk) := by
      rw [Finset.sum_image hinj, ← Finset.sum_mul, hBk_sum]; ring
    refine ⟨A ∪ img, ?_, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with hdA | hdI
      · exact ⟨d, hdA, 0, Nat.zero_le _, by simp⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hdI
        obtain ⟨x, hx, j, hj, rfl⟩ := hBk_el y hy
        exact ⟨x, hx, j + 1, Nat.succ_le_succ hj, by rw [mul_assoc, pow_succ]⟩
    · rw [Finset.sum_union hdisj, himg_sum, hsum]
      rw [sigmaPE_succ_eq]; dsimp only [Sk]; ring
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
          have hT2'_sum : ∑ d ∈ T2', d = c * (p * q) := by
            rw [Finset.sum_image (fun x hx y hy h => hinj x (hT2 hx) y (hT2 hy) h),
              ← Finset.sum_mul, hs2]; ring
          refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, hT2'_sum, ← mul_add, Nat.sub_add_cancel (by omega : p * q ≤ t)]
        · have hpSk_add : p * (Sk - L) + p * L = p * Sk := by
            rw [← mul_add, Nat.sub_add_cancel (by omega : L ≤ Sk)]
          have ht_ge : p * Sk + L ≤ t := by omega
          have hr_lo : L ≤ t - p * Sk := by omega
          have hr_hi : t - p * Sk ≤ S - L := by omega
          obtain ⟨T1, hT1, hs1⟩ := hcov (t - p * Sk) hr_lo hr_hi
          have hdisjT : Disjoint T1 img := Finset.disjoint_of_subset_left hT1 hdisj
          refine ⟨T1 ∪ img, Finset.union_subset_union hT1 Finset.Subset.rfl, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, himg_sum, ← mul_add, Nat.sub_add_cancel (by omega : p * Sk ≤ t)]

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

private def gaps : List ℕ := [2,7,11,22]

private def base (a : ℕ) : List ℕ :=
  (((List.range 7).flatMap fun i =>
    (List.range (a + 1)).map fun j => 3 ^ i * 5 ^ j).insertionSort (· ≥ ·)).tail

private def checkBase (a : ℕ) : Bool :=
  let L := base a
  let m := 729 * 5 ^ a
  let I := subsetSumIvs L
  nodupBool L && L.all (fun d => decide (m % d = 0 ∧ d < m)) &&
    decide (m ≤ 2 * L.sum) &&
    I.any (fun j => decide (j.1 ≤ 23 ∧ L.sum - 23 ≤ j.2)) &&
    (List.range 23).all (fun t => decide (t ∈ gaps) || I.any fun j => decide (j.1 ≤ t ∧ t ≤ j.2))

set_option maxHeartbeats 3000000 in
private lemma base_ok : ((List.range 11).map (· + 2)).all checkBase = true := by
  decide +kernel

-- Write n = m * x with m = 3^6 * 5^a * z^b * p^i * q^j.
-- We need 2*m*x + d = S*y, where S = sigma(m), y = sigma(x).
-- Prune prefixes by the size bound and gcd(2*m,S) | d.
private def survives (m S lo d : ℕ) : Bool :=
  decide (m*lo < 10^21 ∧ d % Nat.gcd (2*m) S = 0)

private def candidates : List ℕ :=
  (List.range 2973).filter fun t => decide (37 ≤ t ∧ t.gcd 200560490130 = 1)

-- A bounded Euclidean algorithm produces a proposed inverse of -m
-- modulo t. The certificate checks the inverse before using it.
private def euclid (t : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel+1, a, b, u, v =>
    if b = 0 then u else euclid t fuel b (a % b) v ((u + t - (a/b*v) % t) % t)

private def admissible (x y r : ℕ) : Bool :=
  x % r == 0 && (x % (r*r) == 0 || y % (r+1) == 0)

private def checkResidues (m S w d : ℕ) (valid : ℕ → ℕ → Bool) : Bool :=
  let x₀ := (w * d) % S
  let K := (10^21 / m) / S
  decide (0 < S ∧ (m*w+1) % S = 0) &&
    (List.range (K+1)).all fun k =>
      let x := x₀ + S*k
      !(valid x ((m*x+d)/S))

private def tailPossible (q m x y : ℕ) : Bool :=
  decide (m*x < 10^21 ∧ q^3 ≤ x ∧ x ≤ y) &&
    (decide (3000^3 ≤ x) || (List.range 3000).any (fun r => admissible x y r &&
      decide (q < r ∧ r^3 ≤ x)))

private def exps := (List.range 5).map (· + 1)

private def checkTwo (m S q d : ℕ) : Bool :=
  !survives m S (q^3) d ||
    (if S = 2 * (S/2) then
      checkResidues m (S/2) (euclid (S/2) 128 (S/2) m 0 (S/2 - 1)) (d/2) (tailPossible q m)
    else
      let w := euclid S 128 S (2*m) 0 (S - 1)
      decide ((2*m*w+1) % S = 0 ∧ 10^21 ≤ m*((w*d) % S)))

private def checkOne (m S p d : ℕ) : Bool :=
  !survives m S (p^4) d || candidates.all fun q => decide (q ≤ p ∨ 10^21 ≤ m*q^4) ||
    exps.all fun j => checkTwo (m*q^j) (S*sigmaPE q j) q d

private def checkFirst (m S z d : ℕ) : Bool :=
  !survives m S (37^5) d || candidates.all fun p => decide (p ≤ z ∨ 1237 ≤ p ∨ 10^21 ≤ m*p^5) ||
    exps.all fun i => checkOne (m*p^i) (S*sigmaPE p i) p d

private def checkGap (a d : ℕ) : Bool :=
  let m := 729 * 5^a
  let S := 1093 * sigmaPE 5 a
  !survives m S (19*37^5) d || [19,23].all fun z =>
    ((List.range 6).map (· + 1)).all fun b => checkFirst (m*z^b) (S*sigmaPE z b) z d

set_option maxHeartbeats 24000000 in
private lemma gaps_ok : ((List.range 11).map (· + 2)).all (fun a =>
    gaps.all (checkGap a)) = true := by
  decide +kernel


-- Cover all multiples c*t with L ≤ t ≤ S-L. The bound m ≤ w*S
-- determines how large a new prime can be introduced at the next step.
private def Cover (c w L m : ℕ) : Prop :=
  ∃ A ⊆ m.properDivisors, ∃ S, (∑ d ∈ A, d) = c * S ∧ m ≤ w * S ∧
    ∀ t, L ≤ t → t ≤ S - L → ∃ T ⊆ A, ∑ d ∈ T, d = c * t

private lemma scaled_base : Cover 3 4 1 3645 := by
  have hn : (base 1).Nodup := nodup_of_nodupBool (by decide +kernel)
  have hsum : (∑ d ∈ (base 1).toFinset, d) = 3*971 := by
    rw [List.sum_toFinset _ hn]; decide +kernel
  have hd : (base 1).all (fun d => decide (3645 % d = 0 ∧ d < 3645)) = true := by decide +kernel
  refine ⟨_, ?_, 971, hsum, by decide, ?_⟩
  · intro d hd'
    obtain ⟨hdv,hlt⟩ := of_decide_eq_true (List.all_eq_true.mp hd d (List.mem_toFinset.mp hd'))
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hdv,hlt⟩
  · have hv : (List.range 971).all (fun t => (subsetSumIvs (base 1)).any
        fun j => decide (j.1 ≤ 3*t ∧ 3*t ≤ j.2)) = true := by decide +kernel
    intro t _ ht
    obtain ⟨j,hj,hcond⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp hv t (List.mem_range.mpr (by omega)))
    obtain ⟨h1,h2⟩ := of_decide_eq_true hcond
    exact validIvs_subsetSumIvs (base 1) hn j hj _ h1 h2

private lemma base_cover {a : ℕ} (ha : 2 ≤ a) (ha' : a < 13) :
    Cover 1 2 23 (729 * 5 ^ a) ∧
    ∀ t < 23, t ∉ gaps → ∃ T ⊆ (729 * 5 ^ a).properDivisors, ∑ d ∈ T, d = t := by
  have ck := List.all_eq_true.mp base_ok a
    (List.mem_map.mpr ⟨a-2, List.mem_range.mpr (by omega), by omega⟩)
  simp only [checkBase, Bool.and_eq_true, decide_eq_true_eq] at ck
  obtain ⟨⟨⟨⟨hn,hd⟩,hs⟩,hi⟩,hl⟩ := ck
  have hnodup := nodup_of_nodupBool hn
  have hsum : (∑ d ∈ (base a).toFinset, d) = (base a).sum := by
    rw [List.sum_toFinset _ hnodup]; simp
  have hsub : (base a).toFinset ⊆ (729 * 5 ^ a).properDivisors := by
    intro d hd'
    obtain ⟨hdv,hlt⟩ := of_decide_eq_true (List.all_eq_true.mp hd d (List.mem_toFinset.mp hd'))
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hdv,hlt⟩
  have hv := validIvs_subsetSumIvs (base a) hnodup
  constructor
  · refine ⟨_, hsub, (base a).sum, by simpa only [one_mul] using hsum, hs, ?_⟩
    obtain ⟨j,hj,hcond⟩ := List.any_eq_true.mp hi
    obtain ⟨h1,h2⟩ := of_decide_eq_true hcond
    intro t ht ht'
    rw [one_mul]
    exact hv j hj t (h1.trans ht) (ht'.trans h2)
  · intro t ht hgap
    have hx := List.all_eq_true.mp hl t (List.mem_range.mpr ht)
    simp only [hgap, decide_false, Bool.false_or] at hx
    obtain ⟨j,hj,hcond⟩ := List.any_eq_true.mp hx
    obtain ⟨h1,h2⟩ := of_decide_eq_true hcond
    obtain ⟨T,hT,hv⟩ := hv j hj t h1 h2
    exact ⟨T,hT.trans hsub,hv⟩

private lemma lift_cover {m p c w L : ℕ} (a : ℕ) (hc : Cover c w L m) (hp : p.Prime)
    (hcop : ¬p ∣ m) (hsize : w * (2*L + p*L) ≤ m) (hw : 0 < w := by decide)
    (hL : 0 < L := by decide) : Cover c w L (m * p^a) := by
  obtain ⟨A,hsub,S,hsum,hs,hiv⟩ := hc
  have hd : ∀ d ∈ A, ¬p ∣ d := fun d h hpd =>
    hcop (hpd.trans (Nat.mem_properDivisors.mp (hsub h)).1)
  have hstep := Nat.le_of_mul_le_mul_left (hsize.trans hs) hw
  obtain ⟨B,hB,hS,hV⟩ := cover_mul_prime_pow_sym hsum hL hp.two_le hd
    (by omega) hiv a
  refine ⟨B, ?_, _, hS, ?_, hV⟩
  · intro d h
    obtain ⟨x,hx,j,hj,rfl⟩ := hB d h
    obtain ⟨hx1,hx2⟩ := Nat.mem_properDivisors.mp (hsub hx)
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul hx1 (Nat.pow_dvd_pow p hj),
      (Nat.mul_lt_mul_of_pos_right hx2 (pow_pos hp.pos j)).trans_le
        (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp.pos hj))⟩
  · rw [← mul_assoc]
    exact Nat.mul_le_mul hs (sigmaPE_ge_pow p a)

private lemma is_admissible {x y p e : ℕ} (he : 0 < e)
    (hx : p^e ∣ x) (hy : sigmaPE p e ∣ y) : admissible x y p = true := by
  have h1 := Nat.dvd_trans (dvd_pow_self p he.ne') hx
  simp only [admissible, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  refine ⟨Nat.mod_eq_zero_of_dvd h1, ?_⟩
  rcases (show e = 1 ∨ 2 ≤ e by omega) with rfl | h
  · right
    apply Nat.mod_eq_zero_of_dvd
    simpa [sigmaPE, add_comm] using hy
  · left
    rw [← pow_two]
    exact Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow p h).trans hx)

private lemma residue_obstruction {x y m S d w : ℕ} {valid : ℕ → ℕ → Bool} (hm : 0 < m) (hb : m*x < 10^21)
    (heq : m*x + d = S*y) (hpair : valid x y = true)
    (ok : checkResidues m S w d valid = true) : False := by
  simp only [checkResidues, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨hS,hmod⟩,hall⟩ := ok
  have hr : x % S = (w*d) % S := by
    have he : (m*w+1)*x + w*d = S*(w*y) + x := by
      linear_combination w * heq
    have he' := congrArg (· % S) he
    rw [Nat.add_mod, Nat.mul_mod, hmod, zero_mul, Nat.zero_mod, zero_add,
      Nat.mod_mod, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] at he'
    exact he'.symm
  let k := x / S
  have hk : k ≤ 10^21 / m / S := Nat.div_le_div_right
    ((Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; exact hb.le))
  have hj := List.all_eq_true.mp hall k (List.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hx : (w*d) % S + S*k = x := by rw [← hr]; exact Nat.mod_add_div x S
  have hy : (m*x+d)/S = y := by rw [heq, Nat.mul_div_cancel_left _ hS]
  simp only [hx, hy, hpair, Bool.not_true, Bool.false_eq_true] at hj
private lemma tail_upper (z p q r s t i j k l h a b : ℕ)
    (hz : 19 ≤ z) (hp : 37 ≤ p) (hq : 37 ≤ q) (hr : 37 ≤ r) (hs : 37 ≤ s) (ht : 37 ≤ t) :
    3 * (1093 * sigmaPE 5 a * sigmaPE z b *
      (sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l * sigmaPE t h)) ≤
    7 * (729 * 5^a * z^b * (p^i*q^j*r^k*s^l*t^h)) := by
  have h1 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 5) (le_refl 5) a).le
  have h2 := (sigmaPE_mul_sub_lt_of_le (by decide) hz b).le
  have h3 := (sigmaPE_mul_sub_lt_of_le (by decide) hp i).le
  have h4 := (sigmaPE_mul_sub_lt_of_le (by decide) hq j).le
  have h5 := (sigmaPE_mul_sub_lt_of_le (by decide) hr k).le
  have h6 := (sigmaPE_mul_sub_lt_of_le (by decide) hs l).le
  have h7 := (sigmaPE_mul_sub_lt_of_le (by decide) ht h).le
  have h8 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3 h4) h5) h6) h7)
  norm_num at h8
  linarith only [h8, Nat.zero_le (5^a*z^b*(p^i*q^j*r^k*s^l*t^h))]

private lemma end_bounds {a b z p q r s t i j k l h : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hz : 19 ≤ z) (hp : 37 ≤ p) (hq : p < q) (hr : q < r) (hs : r < s) (ht : s < t)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hh : 1 ≤ h)
    (hn : 729 * 5^a * z^b * (p^i*q^j*r^k*s^l*t^h) < 10^21) :
    a < 13 ∧ b < 7 ∧ s ≤ 239000 ∧ t ≤ 1541000000 ∧
    i < 6 ∧ j < 6 ∧ p < 1237 ∧ q < 2973 := by
  have h1 : p ≤ p^i := Nat.le_self_pow (by omega) _
  have h2 : q ≤ q^j := Nat.le_self_pow (by omega) _
  have h3 : r ≤ r^k := Nat.le_self_pow (by omega) _
  have h4 : s ≤ s^l := Nat.le_self_pow (by omega) _
  have h5 : t ≤ t^h := Nat.le_self_pow (by omega) _
  have hx := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5
  have hsmall := lt_of_le_of_lt (Nat.mul_le_mul_left _ hx) hn
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · by_contra! h'
    suffices 729 * 5^13 * 19^1 * (37*37*37*37*37) ≤
        729 * 5^a * z^b * (p*q*r*s*t) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 729 * 5^2 * 19^7 * (37*37*37*37*37) ≤
        729 * 5^a * z^b * (p*q*r*s*t) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 729 * 5^2 * 19^1 * (37*37*37*239000*239000) ≤
        729 * 5^a * z^b * (p*q*r*s*t) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 729 * 5^2 * 19^1 * (37*37*37*37*1541000000) ≤
        729 * 5^a * z^b * (p*q*r*s*t) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 729 * 5^2 * 19^1 * (37^6*37^1*37^1*37^1*37^1) ≤
        729 * 5^a * z^b * (p^i*q^j*r^k*s^l*t^h) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 729 * 5^2 * 19^1 * (37^1*37^6*37^1*37^1*37^1) ≤
        729 * 5^a * z^b * (p^i*q^j*r^k*s^l*t^h) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 729 * 5^2 * 19^1 * (1237*1237*1237*1237*1237) ≤
        729 * 5^a * z^b * (p*q*r*s*t) by omega
    gcongr <;> omega

  · by_contra! h'
    suffices 729 * 5^2 * 19^1 * (37*2973*2973*2973*2973) ≤
        729 * 5^a * z^b * (p*q*r*s*t) by omega
    gcongr <;> omega

private lemma not_dvd_extend {p m q : ℕ} (e : ℕ) (hp : p.Prime)
    (h : ¬p ∣ m) (hq : 0 < q) (hlt : q < p) : ¬p ∣ m*q^e := by
  intro hd
  exact (hp.dvd_mul.mp hd).elim h fun h' =>
    hlt.not_ge (Nat.le_of_dvd hq (hp.dvd_of_dvd_pow h'))

private lemma cover_end {a b z p q r s t : ℕ} (i j k l h : ℕ)
    (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hz : z.Prime) (hz0 : 19 ≤ z) (hz1 : z ≤ 23) (hp1 : p < 1237) (hp0 : 37 ≤ p) (hzp : z < p)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hsmax : s ≤ 239000) (htmax : t ≤ 1541000000)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hc : Cover 1 2 23 (729 * 5^a)) :
    Cover 1 2 23 (729 * 5^a * z^b * (p^i*q^j*r^k*s^l*t^h)) := by
  have hcop {u : ℕ} (hu : u.Prime) (hu0 : z ≤ u) : ¬u ∣ 729 * 5^a := by
    apply not_dvd_extend a hu _ (by decide) (by omega)
    change ¬u ∣ 3^6
    exact fun hd => show False from (show 3 < u by omega).not_ge
      (Nat.le_of_dvd (by decide) (hu.dvd_of_dvd_pow hd))
  have hm : 18225 ≤ 729 * 5^a := Nat.mul_le_mul_left 729 (Nat.pow_le_pow_right (by decide : 0 < 5) ha)
  have c0 := lift_cover b hc hz (hcop hz le_rfl) (by omega)
  have hm0 : 346275 ≤ 729 * 5^a * z^b :=
    Nat.mul_le_mul hm (hz0.trans (Nat.le_self_pow (by omega : b ≠ 0) z))
  have cop1 {u : ℕ} (hu : u.Prime) (hu0 : z < u) : ¬u ∣ 729 * 5^a * z^b :=
    not_dvd_extend b hu (hcop hu (by omega)) (by omega) hu0
  have c1 := lift_cover i c0 hp (cop1 hp (by omega)) (by omega)
  have hm1 : 12812175 ≤ 729 * 5^a * z^b * p^i :=
    Nat.mul_le_mul hm0 ((by omega : 37 ≤ p).trans (Nat.le_self_pow (by omega) _))
  have cop2 {u : ℕ} (hu : u.Prime) (hu0 : p < u) : ¬u ∣ 729 * 5^a * z^b * p^i :=
    not_dvd_extend i hu (cop1 hu (by omega)) (by omega) hu0
  have c2 := lift_cover j c1 hq (cop2 hq (by omega)) (by omega)
  have hm2 : 474050475 ≤ 729 * 5^a * z^b * p^i * q^j :=
    Nat.mul_le_mul hm1 ((by omega : 37 ≤ q).trans (Nat.le_self_pow (by omega) _))
  have cop3 {u : ℕ} (hu : u.Prime) (hu0 : q < u) : ¬u ∣ 729 * 5^a * z^b * p^i * q^j :=
    not_dvd_extend j hu (cop2 hu (by omega)) (by omega) hu0
  have c3 := lift_cover k c2 hr (cop3 hr (by omega)) (by omega)
  have hm3 : 17539867575 ≤ 729 * 5^a * z^b * p^i * q^j * r^k :=
    Nat.mul_le_mul hm2 ((by omega : 37 ≤ r).trans (Nat.le_self_pow (by omega) _))
  have cop4 {u : ℕ} (hu : u.Prime) (hu0 : r < u) : ¬u ∣ 729 * 5^a * z^b * p^i * q^j * r^k :=
    not_dvd_extend k hu (cop3 hu (by omega)) (by omega) hu0
  have c4 := lift_cover l c3 hs (cop4 hs (by omega)) (by omega)
  have hm4 : 648975100275 ≤ 729 * 5^a * z^b * p^i * q^j * r^k * s^l :=
    Nat.mul_le_mul hm3 ((by omega : 37 ≤ s).trans (Nat.le_self_pow (by omega) _))
  have cop5 {u : ℕ} (hu : u.Prime) (hu0 : s < u) : ¬u ∣ 729 * 5^a * z^b * p^i * q^j * r^k * s^l :=
    not_dvd_extend l hu (cop4 hu (by omega)) (by omega) hu0
  have c5 := lift_cover h c4 ht (cop5 ht (by omega)) (by omega)
  simpa only [mul_assoc] using c5
private lemma odd_obstruction {x y m S d w : ℕ}
    (hb : m*x < 10^21) (heq : 2*m*x + d = S*y)
    (hmod : (2*m*w+1) % S = 0) (hbound : 10^21 ≤ m*((w*d) % S)) : False := by
  have hr : x % S = (w*d) % S := by
    have he : (2*m*w+1)*x + w*d = S*(w*y) + x := by
      linear_combination w * heq
    have he' := congrArg (· % S) he
    rw [Nat.add_mod, Nat.mul_mod, hmod, zero_mul, Nat.zero_mod, zero_add,
      Nat.mod_mod, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] at he'
    exact he'.symm
  rw [← hr] at hbound
  exact hb.not_ge (hbound.trans (Nat.mul_le_mul_left _ (Nat.mod_le _ _)))

private lemma necessary {m S d x y lo : ℕ} (hx : lo ≤ x)
    (hsize : m*x < 10^21) (he : 2*m*x + d = S*y) : survives m S lo d = true := by
  apply decide_eq_true
  refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_left m hx) hsize, ?_⟩
  have hmod := congrArg (· % Nat.gcd (2*m) S) he
  rw [Nat.mul_mod _ y, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _), zero_mul,
    Nat.zero_mod, Nat.add_mod, Nat.mul_mod _ x, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _),
    zero_mul, Nat.zero_mod, zero_add, Nat.mod_mod] at hmod
  exact hmod

private lemma candidate_mem {p : ℕ} (hh : p < 2973) (hp : p.Prime) (hl : 37 ≤ p) :
    p ∈ candidates := by
  have hsmall (k : ℕ) (hk : 0 < k) (hk' : k ≤ 31) : p.Coprime k :=
    hp.coprime_iff_not_dvd.mpr (fun h => (show k < p by omega).not_ge (Nat.le_of_dvd hk h))
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hh,decide_eq_true ⟨hl,?_⟩⟩
  change p.Coprime (2*3*5*7*11*13*17*19*23*29*31)
  repeat' first | apply Nat.Coprime.mul_right | exact hsmall _ (by decide) (by decide)

private lemma no_two {m S q r d x y : ℕ} (hm : 0 < m)
    (hqr : q < r) (hxy : x ≤ y) (hr : r^3 ≤ x) (hsize : m*x < 10^21)
    (he : 2*m*x + d = S*y) (hadm : admissible x y r = true)
    (hck : checkTwo m S q d = true) : False := by
  have hx := (Nat.pow_le_pow_left hqr.le 3).trans hr
  have hsur := necessary hx hsize he
  simp only [checkTwo, hsur, Bool.not_true, Bool.false_or] at hck
  split at hck
  case isFalse =>
    simp only [decide_eq_true_eq] at hck
    exact odd_obstruction hsize he hck.1 hck.2
  rename_i heven
  have hpossible : tailPossible q m x y = true := by
    simp only [tailPossible, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨hsize,hx,hxy⟩,?_⟩
    simp only [Bool.or_eq_true]
    by_cases hr1 : r < 3000
    · exact .inr (List.any_eq_true.mpr ⟨r,List.mem_range.mpr hr1,by simp [hadm,hqr,hr]⟩)
    · exact .inl (decide_eq_true ((Nat.pow_le_pow_left (by omega : 3000 ≤ r) 3).trans hr))
  have hhalf : m*x + d/2 = S/2*y := by
    rw [heven, mul_assoc 2, mul_assoc 2] at he
    omega
  exact residue_obstruction hm hsize hhalf hpossible hck

private lemma no_gap {a b z p q r i j d x y : ℕ}
    (ha : 2 ≤ a) (ha' : a < 13) (hb : 1 ≤ b) (hb' : b < 7)
    (hz : z.Prime) (hp : p.Prime) (hq : q.Prime) (hxy : x ≤ y)
    (hz0 : 19 ≤ z) (hp0 : 37 ≤ p) (hzp : z < p) (hpq : p < q) (hqr : q < r)
    (hz1 : z ∈ [19,23]) (hp1 : p < 1237) (hq1 : q < 2973)
    (hi : 1 ≤ i) (hi' : i < 6) (hj : 1 ≤ j) (hj' : j < 6)
    (hr : r^3 ≤ x) (hadm : admissible x y r = true)
    (hsize : 729 * 5^a * z^b * (p^i*q^j*x) < 10^21)
    (he : 2 * (729 * 5^a * z^b * (p^i*q^j*x)) + d =
      1093 * sigmaPE 5 a * sigmaPE z b * (sigmaPE p i * sigmaPE q j * y))
    (hd : d ∈ gaps) : False := by
  have hxp : 37^5 ≤ p^i*q^j*x := by
    rw [show 37^5 = 37^1*37^1*37^3 by decide]
    apply Nat.mul_le_mul _ ((Nat.pow_le_pow_left (by omega : 37 ≤ r) 3).trans hr)
    gcongr <;> omega
  have hxz : 19*37^5 ≤ z^b*(p^i*q^j*x) := by
    rw [show 19*37^5 = 19^1*37^5 by decide]
    exact Nat.mul_le_mul (by gcongr; omega) hxp
  have hc := List.all_eq_true.mp gaps_ok a
    (List.mem_map.mpr ⟨a-2, List.mem_range.mpr (by omega), by omega⟩)
  have h := List.all_eq_true.mp hc d hd
  rw [← mul_assoc 2] at he
  have hs := necessary hxp hsize he
  have hsize' := hsize
  have he' := he
  rw [mul_assoc _ (z^b)] at hsize'
  rw [← mul_assoc 2 _ (z^b), mul_assoc _ (z^b), mul_assoc _ (sigmaPE z b)] at he'
  have hsu := necessary hxz hsize' he'
  simp only [checkGap, hsu, Bool.not_true, Bool.false_or] at h
  have hz' := List.all_eq_true.mp h z hz1
  have h0 := List.all_eq_true.mp hz' b
    (List.mem_map.mpr ⟨b-1, List.mem_range.mpr (by omega), by omega⟩)
  simp only [checkFirst, hs, Bool.not_true, Bool.false_or] at h0
  have h' := List.all_eq_true.mp h0 p (candidate_mem (by omega) hp (by omega))
  have hxp' : p^5 ≤ p^i*q^j*x := by
    rw [show p^5 = p^1*p^1*p^3 by ring]
    apply Nat.mul_le_mul _ ((Nat.pow_le_pow_left (by omega : p ≤ r) 3).trans hr)
    gcongr <;> omega
  have hmp := lt_of_le_of_lt (Nat.mul_le_mul_left _ hxp') hsize
  simp only [hzp.not_ge, hp1.not_ge, hmp.not_ge, or_self, decide_false, Bool.false_or] at h'
  have hp' := List.all_eq_true.mp h' i
    (List.mem_map.mpr ⟨i-1, List.mem_range.mpr (by omega), by omega⟩)
  have hxq : p^4 ≤ q^j*x := by
    rw [show p^4 = p^1*p^3 by ring]
    apply Nat.mul_le_mul _ ((Nat.pow_le_pow_left (by omega : p ≤ r) 3).trans hr)
    gcongr
    omega
  rw [mul_assoc (p^i), ← mul_assoc _ (p^i)] at hsize
  rw [mul_assoc (p^i), ← mul_assoc _ (p^i), mul_assoc 2 _ (p^i),
    mul_assoc (sigmaPE p i), ← mul_assoc _ (sigmaPE p i)] at he
  have hs' := necessary hxq hsize he
  simp only [checkOne, hs', Bool.not_true, Bool.false_or] at hp'
  have h'' := List.all_eq_true.mp hp' q (candidate_mem hq1 hq (by omega))
  have hxq' : q^4 ≤ q^j*x := by
    rw [show q^4 = q^1*q^3 by ring]
    apply Nat.mul_le_mul _ ((Nat.pow_le_pow_left (by omega : q ≤ r) 3).trans hr)
    gcongr; omega
  have hmq := lt_of_le_of_lt (Nat.mul_le_mul_left _ hxq') hsize
  simp only [hpq.not_ge, hmq.not_ge, or_self, decide_false, Bool.false_or] at h''
  have hq' := List.all_eq_true.mp h'' j
    (List.mem_map.mpr ⟨j-1, List.mem_range.mpr (by omega), by omega⟩)
  rw [← mul_assoc _ (q^j)] at hsize
  rw [← mul_assoc _ (q^j), mul_assoc 2 _ (q^j), ← mul_assoc _ (sigmaPE q j)] at he
  exact no_two (by have := hz.pos; have := hp.pos; have := hq.pos; positivity) hqr hxy hr hsize he hadm hq'


private lemma proper_mono {m n : ℕ} (h : m ∣ n) (hn : 0 < n) :
    m.properDivisors ⊆ n.properDivisors := by
  intro d hd
  obtain ⟨hdm,hdlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdm.trans h, hdlt.trans_le (Nat.le_of_dvd hn h)⟩

set_option maxHeartbeats 1000000 in
private lemma excludes_six {n a b z p q r s t i j k l h : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hz : z.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hz0 : 19 ≤ z) (hz1 : z ∈ [19,23]) (hp0 : 37 ≤ p) (hzp : z < p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hh : 1 ≤ h)
    (hn : n = 729 * 5^a * z^b * (p^i*q^j*r^k*s^l*t^h))
    (hsig : ∑ d ∈ n.divisors, d = 1093 * sigmaPE 5 a * sigmaPE z b *
      (sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l * sigmaPE t h))
    (hnmax : n < 10^21) (hw : n.Weird) : False := by
  have hnpos : 0 < n := by
    rw [hn]
    have := hz.pos
    have := hp.pos
    have := hq.pos
    have := hr.pos
    have := hs.pos
    have := ht.pos
    positivity
  have hnmin : 18225 ≤ n := by
    rw [hn]
    have hprefix : 18225 ≤ 729 * 5^a :=
      Nat.mul_le_mul_left 729 (Nat.pow_le_pow_right (by decide : 0 < 5) ha)
    apply le_trans hprefix
    exact Nat.le_of_dvd (by rw [← hn]; exact hnpos) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hAb : 2*n < ∑ d ∈ n.divisors, d := by
    have hAb' : n < ∑ d ∈ n.properDivisors, d := hw.1
    rw [← Nat.insert_self_properDivisors hnpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    omega
  let d := (∑ z ∈ n.divisors, z) - 2*n
  have hd : 2*n + d = ∑ z ∈ n.divisors, z := Nat.add_sub_of_le hAb.le
  apply hw.2
  suffices ∃ T ⊆ n.properDivisors, ∑ z ∈ T, z = d by
    obtain ⟨T,hT,hS⟩ := this
    exact pseudoperfect_of_complement hnpos hAb hT hS
  have hbound := hnmax
  rw [hn] at hbound
  obtain ⟨ha',hb',hsmax,htmax,hi',hj',hp1,hq1⟩ :=
    end_bounds ha hb hz0 hp0 hpq hqr hrs hst hi hj hk hl hh hbound
  obtain ⟨hc,hsmall⟩ := base_cover ha ha'
  by_cases hlow : d < 23
  · have hdm : 729 * 5^a ∣ n := by rw [hn]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    suffices d ∉ gaps by
      obtain ⟨T,hT,hS⟩ := hsmall d hlow this
      exact ⟨T, hT.trans (proper_mono hdm hnpos), hS⟩
    intro hgap
    rw [hsig, hn] at hd
    rw [mul_assoc _ (s^l), mul_assoc _ (r^k)] at hbound hd
    rw [mul_assoc _ (sigmaPE s l), mul_assoc _ (sigmaPE r k)] at hd
    refine no_gap (x := r^k*(s^l*t^h)) (y := sigmaPE r k * (sigmaPE s l * sigmaPE t h))
      ha ha' hb hb' hz hp hq ?_ hz0 hp0 hzp hpq hqr hz1 hp1 hq1 hi hi' hj hj' ?_ ?_ hbound hd hgap
    · exact Nat.mul_le_mul (sigmaPE_ge_pow r k) (Nat.mul_le_mul (sigmaPE_ge_pow s l) (sigmaPE_ge_pow t h))
    · rw [show r^3 = r^1*(r^1*r^1) by ring]
      gcongr <;> omega
    · exact is_admissible hk (dvd_mul_right _ _) (dvd_mul_right _ _)
  · have hcov := cover_end i j k l h ha hb hz hz0 (by simp at hz1; omega) hp1 hp0 hzp hp hq hr hs ht hpq hqr hrs hst hsmax htmax hi hj hk hl hc
    rw [← hn] at hcov
    obtain ⟨A,hA,S,_,hsize,hinterval⟩ := hcov
    have hub : 3 * (∑ z ∈ n.divisors, z) ≤ 7*n := by
      rw [hsig, hn]
      exact tail_upper z p q r s t i j k l h a b hz0 (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨T,hT,hS⟩ := hinterval d (by omega) (by omega)
    exact ⟨T,hT.trans hA,by simpa only [one_mul] using hS⟩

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
    (h5 : 5 ∣ n) (h7 : ¬ 7 ∣ n) (h6 : n.factorization 3 = 6) :
    ∃ a z p q r s t b i j k l h : ℕ,
      1 ≤ a ∧ Good z b ∧ Good p i ∧ Good q j ∧ Good r k ∧ Good s l ∧ Good t h ∧
      11 ≤ z ∧ z+2 ≤ p ∧ p+2 ≤ q ∧ q+2 ≤ r ∧ r+2 ≤ s ∧ s+2 ≤ t ∧
      n = 729 * 5^a * z^b * (p^i*q^j*r^k*s^l*t^h) := by
  have hn : n ≠ 0 := by rintro rfl; exact h7 (dvd_zero _)
  let L := n.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 8 := (Finset.length_sort _).trans hc
  have hord : L.Pairwise (· < ·) := by
    have hle : L.Pairwise (· ≤ ·) := Finset.pairwise_sort n.primeFactors (· ≤ ·)
    have hnd : L.Nodup := Finset.sort_nodup _ _
    exact (List.pairwise_and_iff.mpr ⟨hle,hnd⟩).imp fun {_ _} ⟨h₁,h₂⟩ => lt_of_le_of_ne h₁ h₂
  have hprod : (L.map fun x => x^n.factorization x).prod = n := by
    rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
    exact (Nat.prod_primeFactors_pow_factorization hn).symm
  have hmem (u : ℕ) (h : u ∈ L) : Good u (n.factorization u) ∧ u ≠ 7 := by
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp ((Finset.mem_sort _).mp h)
    exact ⟨⟨hp,ho.of_dvd_nat hd,hp.factorization_pos_of_dvd hn hd⟩,fun he => h7 (he ▸ hd)⟩
  have h3m : 3 ∈ L := (Finset.mem_sort _).mpr (Nat.mem_primeFactors.mpr ⟨by decide,h3,hn⟩)
  have h5m : 5 ∈ L := (Finset.mem_sort _).mpr (Nat.mem_primeFactors.mpr ⟨by decide,h5,hn⟩)
  rcases hL : L with _ | ⟨u,_ | ⟨v,_ | ⟨z,_ | ⟨p,_ | ⟨q,_ | ⟨r,_ | ⟨s,_ | ⟨t,_ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [hL] at hlen
  rw [hL] at hord hprod h3m h5m hmem
  simp only [List.pairwise_cons, List.forall_mem_cons,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hord
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h3m h5m
  have hu := (hmem u (by simp)).1
  have hv := (hmem v (by simp)).1
  have hu3 : u = 3 := by
    have := hu.1.two_le
    obtain ⟨w,hw⟩ := hu.2.1
    omega
  subst u
  have hv5 : v = 5 := by
    obtain ⟨w,hw⟩ := hv.2.1
    omega
  subst v
  obtain ⟨hz,hz7⟩ := hmem z (by simp)
  have hz11 : 11 ≤ z := by
    by_contra! h
    have hz6 : 6 ≤ z := by omega
    have hh := hz.1
    interval_cases z <;> contradiction
  have hp := (hmem p (by simp)).1
  have hq := (hmem q (by simp)).1
  have hr := (hmem r (by simp)).1
  have hs := (hmem s (by simp)).1
  have ht := (hmem t (by simp)).1
  refine ⟨_,z,p,q,r,s,t,_,_,_,_,_,_,hv.2.2,hz,hp,hq,hr,hs,ht,hz11,
    jump hz.2.1 hp.2.1 (by omega),jump hp.2.1 hq.2.1 (by omega),jump hq.2.1 hr.2.1 (by omega),
    jump hr.2.1 hs.2.1 (by omega),jump hs.2.1 ht.2.1 (by omega),?_⟩
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, h6, mul_one] at hprod
  exact hprod.symm.trans (by ring)

private lemma deficiency_bound {m : ℕ} (h0 : 0 < m) (hd : m.Deficient) :
    ∑ d ∈ m.divisors, d < 2 * m := by
  rw [← Nat.insert_self_properDivisors h0.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  have h : ∑ d ∈ m.properDivisors, d < m := hd
  omega


private lemma amgm4 (a b c d : ℕ) : 256*(a*b*c*d) ≤ (a+b+c+d)^4 := by
  have pair (u v : ℕ) : 4*(u*v) ≤ (u+v)^2 := by
    zify
    nlinarith [sq_nonneg ((u : ℤ) - v)]
  calc
    _ = 4^2 * (4*(a*b) * (4*(c*d))) := by ring
    _ ≤ 4^2 * ((a+b)^2 * (c+d)^2) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (pair a b) (pair c d))
    _ = (4*((a+b)*(c+d)))^2 := by ring
    _ ≤ ((a+b+(c+d))^2)^2 := Nat.pow_le_pow_left (pair _ _) _
    _ = _ := by ring

-- Any too short prefix would already be abundant, by AM–GM on the
-- four triple products obtained from p*q*r*s by omitting one factor.
private lemma prefix_lower {z p q r s : ℕ} (hz : z.Prime) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (hz0 : 11 ≤ z) (hz23 : z ≤ 23)
    (hzp : z+2 ≤ p) (hpq : p+2 ≤ q) (hqr : q+2 ≤ r) (hrs : r+2 ≤ s)
    (hd : Nat.Deficient (3645*z*(p*q*r*s))) : 64000000000 ≤ 3645*z*(p*q*r*s) := by
  let l : List (ℕ × ℕ) := [(3,6), (5,1), (z,1), (p,1), (q,1), (r,1), (s,1)]
  have hpr : ∀ x ∈ l, x.1.Prime := by
    intro x hx
    simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact hz | exact hp | exact hq | exact hr | exact hs | decide
  have hsig := sum_divisors_eq_prod_sigmaPE l hpr (by simp [l]; omega)
  simp only [l, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    pow_one, sigmaPE, ← mul_assoc] at hsig
  have := hz.pos
  have := hp.pos
  have := hq.pos
  have := hr.pos
  have := hs.pos
  have hb := deficiency_bound (by positivity) hd
  rw [show 3645*z*(p*q*r*s) = 3^6*5*z*p*q*r*s by ring, hsig] at hb
  let x := p*q*r*s
  let y := (p+1)*(q+1)*(r+1)*(s+1)
  have h1 : 6558 * ((z+1)*y) < 7290 * (z*x) := by
    dsimp only [x,y]
    convert hb using 1 <;> first | rfl | ring
  have h2 : 24*(z*y) ≤ 23*((z+1)*y) := by
    rw [← mul_assoc 24 z y, ← mul_assoc 23 (z+1) y]
    exact Nat.mul_le_mul_right y (by omega)
  have h3 : 157392*y < 167670*x := by
    apply Nat.lt_of_mul_lt_mul_left (a := z)
    rw [mul_left_comm, mul_left_comm z 167670]
    omega
  have hpos : 0 < x := by dsimp only [x]; positivity
  let t := p*q*r + p*q*s + p*r*s + q*r*s
  have ht : 256*x^3 ≤ t^4 := by
    change 256*x^3 ≤ (p*q*r + p*q*s + p*r*s + q*r*s)^4
    convert amgm4 (p*q*r) (p*q*s) (p*r*s) (q*r*s) using 1
    dsimp only [x]; ring
  have hsum : x+t ≤ (p+1)*(q+1)*(r+1)*(s+1) := by
    dsimp only [x,t]
    ring_nf
    omega
  have ht' : 157392*t ≤ 10278*x := by
    change x+t ≤ y at hsum
    omega
  have h : 157392^4*256 ≤ 10278^4*x := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hpos 3)
    calc
      _ = 157392^4*(256*x^3) := by rw [mul_assoc]
      _ ≤ 157392^4*t^4 := Nat.mul_le_mul_left _ ht
      _ = (157392*t)^4 := by rw [mul_pow]
      _ ≤ (10278*x)^4 := Nat.pow_le_pow_left ht' 4
      _ = _ := by ring
  apply le_trans _ (Nat.mul_le_mul_right x (Nat.mul_le_mul_left 3645 hz0))
  omega


private lemma six_bounds {b z p q r s t i j k l h : ℕ}
    (hb : 1 ≤ b)
    (hz : 11 ≤ z) (hq : p < q) (hr : q < r) (hs : r < s) (ht : s < t)
    (hp0 : 13 ≤ p) (hq0 : 17 ≤ q) (hr0 : 19 ≤ r) (hs0 : 21 ≤ s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hh : 1 ≤ h)
    (hm : 64000000000 ≤ 3645 * z^b * p^i * q^j * r^k * s^l)
    (hn : 3645 * z^b * (p^i*q^j*r^k*s^l*t^h) < 10^21) :
    p ≤ 2100 ∧ q ≤ 7000 ∧ r ≤ 50000 ∧ s ≤ 2500000 ∧ t ≤ 15700000000 := by
  have h1 : p ≤ p^i := Nat.le_self_pow (by omega) _
  have h2 : q ≤ q^j := Nat.le_self_pow (by omega) _
  have h3 : r ≤ r^k := Nat.le_self_pow (by omega) _
  have h4 : s ≤ s^l := Nat.le_self_pow (by omega) _
  have h5 : t ≤ t^h := Nat.le_self_pow (by omega) _
  have hx := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5
  have hsmall := lt_of_le_of_lt (Nat.mul_le_mul_left _ hx) hn
  refine ⟨?_,?_,?_,?_,?_⟩
  · by_contra! h'
    suffices 3645 * 11^1 * (2100*2100*2100*2100*2100) ≤ 3645 * z^b * (p*q*r*s*t) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 3645 * 11^1 * (13*7000*7000*7000*7000) ≤ 3645 * z^b * (p*q*r*s*t) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 3645 * 11^1 * (13*17*50000*50000*50000) ≤ 3645 * z^b * (p*q*r*s*t) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 3645 * 11^1 * (13*17*19*2500000*2500000) ≤ 3645 * z^b * (p*q*r*s*t) by omega
    gcongr <;> omega
  · have hle := Nat.mul_le_mul hm h5
    simp only [mul_assoc] at hle hn
    omega

private lemma six_cover {b z p q r s t : ℕ} (i j k l h : ℕ)
    (hb : 1 ≤ b)
    (hz : z.Prime) (hz0 : 11 ≤ z) (hz1 : z < 60) (hzp : z < p)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hp0 : 13 ≤ p) (hq0 : 17 ≤ q) (hr0 : 19 ≤ r) (hs0 : 21 ≤ s)
    (hpmax : p ≤ 2100) (hqmax : q ≤ 7000) (hrmax : r ≤ 50000)
    (hsmax : s ≤ 2500000) (htmax : t ≤ 15700000000)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hm4 : 64000000000 ≤ 3645 * z^b * p^i * q^j * r^k * s^l)
    : Cover 3 4 1 (3645 * z^b * (p^i*q^j*r^k*s^l*t^h)) := by
  have hcop {u : ℕ} (hu : u.Prime) (hu0 : z ≤ u) : ¬u ∣ 3645 := by
    change ¬u ∣ 729 * 5^1
    apply not_dvd_extend 1 hu _ (by decide) (by omega)
    change ¬u ∣ 3^6
    exact fun hd => show False from (show 3 < u by omega).not_ge
      (Nat.le_of_dvd (by decide) (hu.dvd_of_dvd_pow hd))
  have c0 := lift_cover b scaled_base hz (hcop hz le_rfl) (by omega)
  have hm0 : 40095 ≤ 3645 * z^b :=
    Nat.mul_le_mul_left 3645 (hz0.trans (Nat.le_self_pow (by omega : b ≠ 0) z))
  have cop1 {u : ℕ} (hu : u.Prime) (hu0 : z < u) : ¬u ∣ 3645 * z^b :=
    not_dvd_extend b hu (hcop hu (by omega)) (by omega) hu0
  have c1 := lift_cover i c0 hp (cop1 hp (by omega)) (by omega)
  have hm1 : 521235 ≤ 3645 * z^b * p^i :=
    Nat.mul_le_mul hm0 (hp0.trans (Nat.le_self_pow (by omega) _))
  have cop2 {u : ℕ} (hu : u.Prime) (hu0 : p < u) : ¬u ∣ 3645 * z^b * p^i :=
    not_dvd_extend i hu (cop1 hu (by omega)) (by omega) hu0
  have c2 := lift_cover j c1 hq (cop2 hq (by omega)) (by omega)
  have hm2 : 8860995 ≤ 3645 * z^b * p^i * q^j :=
    Nat.mul_le_mul hm1 (hq0.trans (Nat.le_self_pow (by omega) _))
  have cop3 {u : ℕ} (hu : u.Prime) (hu0 : q < u) : ¬u ∣ 3645 * z^b * p^i * q^j :=
    not_dvd_extend j hu (cop2 hu (by omega)) (by omega) hu0
  have c3 := lift_cover k c2 hr (cop3 hr (by omega)) (by omega)
  have hm3 : 168358905 ≤ 3645 * z^b * p^i * q^j * r^k :=
    Nat.mul_le_mul hm2 (hr0.trans (Nat.le_self_pow (by omega) _))
  have cop4 {u : ℕ} (hu : u.Prime) (hu0 : r < u) : ¬u ∣ 3645 * z^b * p^i * q^j * r^k :=
    not_dvd_extend k hu (cop3 hu (by omega)) (by omega) hu0
  have c4 := lift_cover l c3 hs (cop4 hs (by omega)) (by omega)
  have cop5 {u : ℕ} (hu : u.Prime) (hu0 : s < u) : ¬u ∣ 3645 * z^b * p^i * q^j * r^k * s^l :=
    not_dvd_extend l hu (cop4 hu (by omega)) (by omega) hu0
  have c5 := lift_cover h c4 ht (cop5 ht (by omega)) (by omega)
  simpa only [mul_assoc] using c5
set_option maxHeartbeats 1000000 in
private lemma excludes_one {n b z p q r s t i j k l h : ℕ}
    (hb : 1 ≤ b)
    (hz : z.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hz0 : 11 ≤ z) (hz23 : z ≤ 23) (hzp : z+2 ≤ p) (hpq : p+2 ≤ q) (hqr : q+2 ≤ r) (hrs : r+2 ≤ s) (hst : s+2 ≤ t)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hh : 1 ≤ h)
    (hn : n = 3645 * z^b * (p^i*q^j*r^k*s^l*t^h))
    (hsig : ∑ d ∈ n.divisors, d = 6558 * sigmaPE z b *
      (sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l * sigmaPE t h))
    (hnmax : n < 10^21) (hw : n.Weird) (hdef : ∀ m ∈ n.properDivisors, m.Deficient) : False := by
  have hnpos : 0 < n := by
    rw [hn]
    have := hz.pos
    have := hp.pos
    have := hq.pos
    have := hr.pos
    have := hs.pos
    have := ht.pos
    positivity
  have hAb : 2*n < ∑ d ∈ n.divisors, d := by
    have hAb' : n < ∑ d ∈ n.properDivisors, d := hw.1
    rw [← Nat.insert_self_properDivisors hnpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    omega
  let d := (∑ z ∈ n.divisors, z) - 2*n
  have hd : 2*n + d = ∑ z ∈ n.divisors, z := Nat.add_sub_of_le hAb.le
  apply hw.2
  suffices ∃ T ⊆ n.properDivisors, ∑ z ∈ T, z = d by
    obtain ⟨T,hT,hS⟩ := this
    exact pseudoperfect_of_complement hnpos hAb hT hS
  have hbound := hnmax
  rw [hn] at hbound

  have hz1 : z < 60 := by omega
  have hp0 : 13 ≤ p := by omega
  have hq0 : 17 ≤ q := by
    by_contra! hc
    have hq1 : 15 ≤ q := by omega
    interval_cases q <;> revert hq <;> decide
  have hr0 : 19 ≤ r := by omega
  have hs0 : 21 ≤ s := by omega
  have hm : 64000000000 ≤ 3645 * z^b * p^i * q^j * r^k * s^l := by
    have hpre : 3645*z*(p*q*r*s) ∣ 3645 * z^b * p^i * q^j * r^k * s^l := by
      rw [← mul_assoc _ _ s, ← mul_assoc _ _ r, ← mul_assoc _ _ q]
      exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
        (Nat.mul_dvd_mul dvd_rfl (dvd_pow_self _ (by omega : b ≠ 0))) (dvd_pow_self _ (by omega : i ≠ 0)))
        (dvd_pow_self _ (by omega : j ≠ 0))) (dvd_pow_self _ (by omega : k ≠ 0))) (dvd_pow_self _ (by omega : l ≠ 0))
    have hmn : 3645 * z^b * p^i * q^j * r^k * s^l < n := by
      have hpos : 0 < 3645 * z^b * p^i * q^j * r^k * s^l := by positivity
      have hgt : 1 < t^h := (show 1 < t by omega).trans_le (Nat.le_self_pow (by omega : h ≠ 0) t)
      have hlt := Nat.mul_lt_mul_of_pos_left hgt hpos
      rw [mul_one] at hlt
      rw [hn]
      simpa only [mul_assoc] using hlt
    have hpos : 0 < 3645 * z^b * p^i * q^j * r^k * s^l := by positivity
    have hle := Nat.le_of_dvd hpos hpre
    apply le_trans _ hle
    refine prefix_lower hz hp hq hr hs hz0 hz23 hzp hpq hqr hrs (hdef _ (Nat.mem_properDivisors.mpr
      ⟨hpre.trans ?_, hle.trans_lt hmn⟩))
    rw [hn]
    simpa only [mul_assoc] using dvd_mul_right (3645 * z^b * p^i * q^j * r^k * s^l) (t^h)
  obtain ⟨hpm,hqm,hrm,hsm,htm⟩ := six_bounds hb hz0 (by omega) (by omega) (by omega)
    (by omega) hp0 hq0 hr0 hs0 hi hj hk hl hh hm hbound
  have hcover := six_cover i j k l h hb hz hz0 hz1 (by omega) hp hq hr hs ht
    (by omega) (by omega) (by omega) (by omega) hp0 hq0 hr0 hs0 hpm hqm hrm hsm htm hi hj hk hm
  rw [← hn] at hcover
  obtain ⟨A,hA,S,_,hsize,hinterval⟩ := hcover
  have hub : 3*(∑ z ∈ n.divisors, z) ≤ 8*n := by
    rw [hsig,hn]
    have h1 := (sigmaPE_mul_sub_lt_of_le (by decide) hz0 b).le
    have h2 := (sigmaPE_mul_sub_lt_of_le (by decide) hp0 i).le
    have h3 := (sigmaPE_mul_sub_lt_of_le (by decide) hq0 j).le
    have h4 := (sigmaPE_mul_sub_lt_of_le (by decide) hr0 k).le
    have h5 := (sigmaPE_mul_sub_lt_of_le (by decide) hs0 l).le
    have h6 := (sigmaPE_mul_sub_lt_of_le (by decide) (by omega : 23 ≤ t) h).le
    have h7 := Nat.mul_le_mul h1 (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul h2 h3) h4) h5) h6)
    norm_num at h7
    linarith only [h7, Nat.zero_le (z^b*(p^i*q^j*r^k*s^l*t^h))]
  have hd3 : 3 ∣ d := by
    have he := hd
    rw [hsig,hn] at he
    simp only [mul_assoc] at he
    omega
  obtain ⟨u,hu⟩ := hd3
  rw [hu] at hd ⊢
  obtain ⟨T,hT,hS⟩ := hinterval u (by omega) (by omega)
  exact ⟨T,hT.trans hA,hS⟩

private lemma prefix_deficiency {n a z b p q r s t i j k l h : ℕ}
    (ha : 2 ≤ a) (hz : z.Prime) (hp : p.Prime) (hz0 : 11 ≤ z) (hz1 : z ≤ 23)
    (hzp : z+2 ≤ p) (hpq : p+2 ≤ q) (hqr : q+2 ≤ r) (hrs : r+2 ≤ s) (hst : s+2 ≤ t)
    (hb : 0 < b) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hh : 0 < h)
    (hn : n = 729 * 5^a * z^b * (p^i*q^j*r^k*s^l*t^h))
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) : 17 ≤ z ∧ 37 ≤ p := by
  let L : List (ℕ × ℕ) := [(3,6),(5,2),(z,1),(p,1)]
  have hpr : ∀ x ∈ L, x.1.Prime := by
    intro x hx
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> first | exact hz | exact hp | decide
  have hsig := sum_divisors_eq_prod_sigmaPE L hpr (by simp [L]; omega)
  simp only [L, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    pow_one, sigmaPE, ← mul_assoc] at hsig
  have hdiv : 3^6*5^2*z*p ∣ 729 * 5^a * z^b * p^i :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul dvd_rfl (Nat.pow_dvd_pow 5 ha))
      (dvd_pow_self _ hb.ne')) (dvd_pow_self _ hi.ne')
  have := hz.pos
  have := hp.pos
  have hpos : 0 < 729 * 5^a * z^b * p^i := by positivity
  have hlt : 729 * 5^a * z^b * p^i < n := by
    rw [hn, ← mul_assoc _ _ (t^h), ← mul_assoc _ _ (s^l), ← mul_assoc _ _ (r^k),
      ← mul_assoc _ _ (q^j), mul_assoc _ (q^j), mul_assoc _ (q^j * r^k), mul_assoc _ (q^j * r^k * s^l)]
    have hmore : 1 < q^j*r^k*s^l*t^h := by
      have hq : 1 < q^j := (show 1 < q by omega).trans_le (Nat.le_self_pow hj.ne' _)
      have hr : 1 ≤ r^k := (show 1 ≤ r by omega).trans (Nat.le_self_pow hk.ne' _)
      have hs : 1 ≤ s^l := (show 1 ≤ s by omega).trans (Nat.le_self_pow hl.ne' _)
      have ht : 1 ≤ t^h := (show 1 ≤ t by omega).trans (Nat.le_self_pow hh.ne' _)
      exact lt_of_lt_of_le hq ((Nat.le_mul_of_pos_right _ hr).trans
        ((Nat.le_mul_of_pos_right _ hs).trans (Nat.le_mul_of_pos_right _ ht)))
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hmore hpos
  have hbd := deficiency_bound (by positivity : 0 < 3^6*5^2*z*p) (hdef _
    (Nat.mem_properDivisors.mpr ⟨hdiv.trans (by
      rw [hn]
      simpa only [mul_assoc] using dvd_mul_right (729 * 5^a * z^b * p^i) (q^j*r^k*s^l*t^h)),
      (Nat.le_of_dvd hpos hdiv).trans_lt hlt⟩))
  rw [hsig] at hbd
  have hzlist : z = 11 ∨ z = 13 ∨ z = 17 ∨ z = 19 ∨ z = 23 := by
    interval_cases z <;> revert hz <;> decide
  have hp' : p < 37 → p ≤ 31 := by
    intro h
    by_contra! hc
    interval_cases p <;> revert hp <;> decide
  rcases hzlist with rfl|rfl|rfl|rfl|rfl <;> norm_num at hbd <;> omega

end OddSixEightFactors

open OddSixEightFactors

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro hcases n hnmax ho hab hdef h3 hcard h5 h7 h6
  by_contra hnot
  have hw : n.Weird := ⟨hab,hnot⟩
  obtain ⟨a,z,p,q,r,s,t,b,i,j,k,l,h,ha,⟨hz,hzo,hb⟩,⟨hp,hpo,hi⟩,⟨hq,hqo,hj⟩,
    ⟨hr,hro,hk⟩,⟨hs,hso,hl⟩,⟨ht,hto,hh⟩,hz0,hzp,hpq,hqr,hrs,hst,hn⟩ := decompose ho h3 hcard h5 h7 h6
  let L : List (ℕ × ℕ) := [(3,6),(5,a),(z,b),(p,i),(q,j),(r,k),(s,l),(t,h)]
  have hgood : (∀ x ∈ L, x.1.Prime) ∧ L.Pairwise (fun x y => x.1 < y.1) := by
    constructor
    · intro x hx
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        first | exact hz | exact hp | exact hq | exact hr | exact hs | exact ht | exact (by decide : Nat.Prime 5) | decide
    · simp [L]; omega
  let M : ℕ := (L.map fun (p,e) => p^e).prod
  have hprod : M = n := by
    rw [hn]
    simp only [M, L, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  have htail : p + 2 ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < j ∧
      q + 2 ≤ r ∧ 2 < r ∧ r.Prime ∧ Odd r ∧ 0 < k ∧
      r + 2 ≤ s ∧ 2 < s ∧ s.Prime ∧ Odd s ∧ 0 < l ∧
      s + 2 ≤ t ∧ 2 < t ∧ t.Prime ∧ Odd t ∧ 0 < h ∧ True :=
    ⟨hpq,by omega,hq,hqo,hj,hqr,by omega,hr,hro,hk,hrs,by omega,hs,hso,hl,hst,by omega,ht,hto,hh,trivial⟩
  rcases hcases with ⟨h17,h25,_⟩
  by_cases hz25 : 25 ≤ z
  · have H := h25 [(3,6),(5,a)] [(z,b),(p,i),(q,j),(r,k),(s,l),(t,h)]
      ⟨.cons (by decide) (.cons ⟨by exact (by decide : Nat.Prime 5),rfl,ha,by simp⟩ .nil),
        ⟨hz25,by exact (by omega : 2 < z),hz,hzo,hb,hzp,by exact (by omega : 2 < p),hp,hpo,hi,htail⟩, rfl⟩ hgood
    dsimp only at H
    change (M < 10^21 → M.Weird → (∀ d ∈ M.properDivisors, d.Deficient) → False) at H
    rw [hprod] at H
    exact H hnmax hw hdef
  by_cases hz17 : z = 17
  · subst z
    have H := h17 [(3,6),(5,a),(17,b)] [(p,i),(q,j),(r,k),(s,l),(t,h)]
      ⟨.cons (by decide) (.cons ⟨(by decide : Nat.Prime 5),rfl,ha,by simp⟩
        (.cons ⟨hz,rfl,hb,by simp⟩ .nil)),⟨hzp,by exact (by omega : 2 < p),hp,hpo,hi,htail⟩,rfl⟩ hgood
    dsimp only at H
    change (M < 10^21 → M.Weird → (∀ d ∈ M.properDivisors, d.Deficient) → False) at H
    rw [hprod] at H
    exact H hnmax hw hdef
  have hz23 : z ≤ 23 := by
    by_contra! h
    have he : z = 24 := by omega
    subst z
    revert hz; decide
  have hsig : ∑ d ∈ n.divisors, d = 1093 * sigmaPE 5 a * sigmaPE z b *
      (sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l * sigmaPE t h) := by
    have hsig' := sum_divisors_eq_prod_sigmaPE L hgood.1 hgood.2
    unfold M at hprod
    rw [hprod] at hsig'
    rw [hsig']
    simp only [L, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      show sigmaPE 3 6 = 1093 by decide]
    ring
  by_cases ha2 : 2 ≤ a
  · obtain ⟨hzmin,hp0⟩ := prefix_deficiency ha2 hz hp hz0 hz23 hzp hpq hqr hrs hst hb hi hj hk hl hh hn hdef
    have hzmem : z ∈ [19,23] := by
      interval_cases z <;> first | contradiction | revert hz; decide
    exact excludes_six ha2 hb hz hp hq hr hs ht (by simp at hzmem; omega) hzmem hp0
      (by omega) (by omega) (by omega) (by omega) (by omega) hi hj hk hl hh hn hsig hnmax hw
  · have ha1 : a = 1 := by omega
    subst a
    exact excludes_one hb hz hp hq hr hs ht hz0 hz23 hzp hpq hqr hrs hst hi hj hk hl hh hn hsig hnmax hw hdef

