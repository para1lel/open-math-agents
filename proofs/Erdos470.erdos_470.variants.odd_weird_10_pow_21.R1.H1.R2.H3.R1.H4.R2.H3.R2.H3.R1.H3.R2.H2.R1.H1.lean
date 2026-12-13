import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H3.R2.H2.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H3.R2.H2.R1
-- Credit: @para1lel
-- H1 := ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →     3 ∣ n → n.primeFactors.card = 9 → n.factorization 3 = 1 →     5 ∣ n → 7 ∣ n → ¬ 11 ∣ n → n.factorization 5 = 1 → n.Pseudoperfect

-- The sum of divisors is a multiple of 24, so the excess is 6 modulo 12.
-- We grow an interval of subset sums from 18. The seven small proper
-- divisors of 105 guarantee that no two consecutive sums are missed,
-- reducing the required overlap for lifting by a prime p to just 2*p.
-- The sigmaPE, merged interval, lifting and complement lemmas are adapted
-- from @adammcarter and @bdolan02 (PRs 235310 and 235023).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H3.R2.H4.R1.H3.lean (via LTS Wiki)

namespace OddExactFiveSeven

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

private def tiny : List ℕ := [7,5,3,1]

private lemma lower_edge {A : Finset ℕ} (h : tiny.toFinset ⊆ A) {x : ℕ} (hx : x < 17) :
    ∃ T ⊆ A, x ≤ ∑ d ∈ T, d ∧ ∑ d ∈ T, d ≤ x+1 := by
  have hv := validIvs_subsetSumIvs tiny (by decide)
  suffices ∃ T ⊆ tiny.toFinset, x ≤ ∑ d ∈ T, d ∧ ∑ d ∈ T, d ≤ x+1 by
    obtain ⟨T,hT,hv⟩ := this
    exact ⟨T,hT.trans h,hv⟩
  by_cases h₁ : x ≤ 1
  · obtain ⟨T,hT,he⟩ := hv (0,1) (by decide) x (by omega) (by omega)
    exact ⟨T,hT,by omega,by omega⟩
  by_cases h₂ : x ≤ 13
  · obtain ⟨T,hT,he⟩ := hv (3,13) (by decide) (max 3 x) (by omega) (by omega)
    exact ⟨T,hT,by omega,by omega⟩
  obtain ⟨T,hT,he⟩ := hv (15,16) (by decide) (max 15 x) (by omega) (by omega)
  exact ⟨T,hT,by omega,by omega⟩

private lemma dense {A : Finset ℕ} {S : ℕ} (ht : tiny.toFinset ⊆ A)
    (hs : ∑ d ∈ A, d = S) (hS : 36 ≤ S)
    (hc : ∀ t, 18 ≤ t → t ≤ S-18 → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    {x : ℕ} (hx : x < S) : ∃ T ⊆ A, x ≤ ∑ d ∈ T, d ∧ ∑ d ∈ T, d ≤ x+1 := by
  by_cases h : x < 17
  · exact lower_edge ht h
  by_cases h' : x ≤ S-18
  · obtain ⟨T,hT,he⟩ := hc (max x 18) (by omega) (by omega)
    exact ⟨T,hT,by omega,by omega⟩
  obtain ⟨T,hT,h1,h2⟩ := lower_edge ht (show S - x - 1 < 17 by omega)
  have he := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  refine ⟨A \ T, Finset.sdiff_subset, ?_, ?_⟩ <;> omega

private lemma cover_mul_prime_pow_sym {A : Finset ℕ} {p : ℕ}
    (hsmall : tiny.toFinset ⊆ A) (hp : 2 ≤ p)
    (hndvd : ∀ d ∈ A, ¬ p ∣ d)
    (hstep : 36 + 2*p ≤ (∑ d ∈ A, d))
    (hcov : ∀ t, 18 ≤ t → t ≤ (∑ d ∈ A, d) - 18 → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (a : ℕ) :
    ∃ B : Finset ℕ, tiny.toFinset ⊆ B ∧
      (∀ d ∈ B, ∃ x ∈ A, ∃ j ≤ a, d = x * p ^ j) ∧
      ∑ d ∈ B, d = (∑ d ∈ A, d) * sigmaPE p a ∧
      ∀ t, 18 ≤ t → t ≤ (∑ d ∈ A, d) * sigmaPE p a - 18 → ∃ T ⊆ B, ∑ d ∈ T, d = t := by
  set S := ∑ d ∈ A, d
  have h2L : 36 ≤ S := by omega
  induction a with
  | zero =>
    refine ⟨A, hsmall, ?_, ?_, ?_⟩
    · intro d hd; exact ⟨d, hd, 0, le_rfl, by simp⟩
    · simp [sigmaPE, S]
    · simpa [sigmaPE, S] using hcov
  | succ k ih =>
    obtain ⟨Bk, hBtiny, hBk_el, hBk_sum, hBk_cov⟩ := ih
    set Sk := S * sigmaPE p k
    have hSk_ge : S ≤ Sk := Nat.le_mul_of_pos_right S (sigmaPE_pos p k)
    have h2L_k : 36 ≤ Sk := le_trans h2L hSk_ge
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
    refine ⟨A ∪ img, hsmall.trans Finset.subset_union_left, ?_, ?_, ?_⟩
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
      let q := min Sk ((t - 18) / p)
      obtain ⟨T2,hT2,h1,h2,h3⟩ : ∃ T ⊆ Bk, q ≤ (∑ d ∈ T, d)+1 ∧ (∑ d ∈ T, d) ≤ q ∧ (q = Sk → (∑ d ∈ T, d) = Sk) := by
        by_cases h : q = 0
        · exact ⟨∅,Finset.empty_subset _,by simp [h],by simp,by omega⟩
        by_cases h' : q = Sk
        · exact ⟨Bk,Finset.Subset.rfl,by rw [h',hBk_sum]; omega,by rw [h',hBk_sum],fun _ => hBk_sum⟩
        have hq : q ≤ Sk := min_le_left _ _
        obtain ⟨T,hT,hlo,hhi⟩ := dense hBtiny hBk_sum h2L_k hBk_cov (show q-1 < Sk by omega)
        have he := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)
        exact ⟨T,hT,by omega,hhi.trans he.le,fun hq => (h' hq).elim⟩
      let y := ∑ d ∈ T2, d
      change q ≤ y+1 at h1
      change y ≤ q at h2
      have hpq : p*y ≤ t-18 := (Nat.mul_le_mul_left p (h2.trans (min_le_right _ _))).trans (Nat.mul_div_le _ _)
      have hu : t - p*y ≤ S-18 := by
        by_cases h : Sk ≤ (t-18)/p
        · have hq : q = Sk := min_eq_left h
          have : y = Sk := h3 hq
          rw [this]; omega
        have hq : q = (t-18)/p := min_eq_right (by omega)
        have h3 := Nat.mul_le_mul_left p h1
        rw [mul_add,mul_one,hq] at h3
        have h4 := Nat.div_add_mod (t-18) p
        have h5 := Nat.mod_lt (t-18) (by omega : 0 < p)
        omega
      obtain ⟨T1,hT1,hs1⟩ := hcov (t-p*y) (by omega) hu
      let T2' := T2.image (· * p)
      have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
      have hdisjT : Disjoint T1 T2' := Disjoint.mono hT1 hT2'_sub hdisj
      have hT2'_sum : ∑ d ∈ T2', d = p*y := by
        rw [Finset.sum_image (fun x hx y hy h => hinj x (hT2 hx) y (hT2 hy) h),← Finset.sum_mul]
        exact mul_comm _ _
      refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
      rw [Finset.sum_union hdisjT,hs1,hT2'_sum]; omega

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

private def Cover (m : ℕ) (mass : ℕ := 800) : Prop :=
  ∃ A ⊆ m.properDivisors, tiny.toFinset ⊆ A ∧ mass*m ≤ 1000 * (∑ d ∈ A, d) ∧
    ∀ t, 18 ≤ t → t ≤ (∑ d ∈ A, d) - 18 → ∃ T ⊆ A, ∑ d ∈ T, d = t

private def grow : List ℕ → ℕ → Bool
  | [], _ => true
  | d :: ds, S => decide (d + 35 ≤ S) && grow ds (S+d)


private lemma grow_valid (ds : List ℕ) (ys : List ℕ) (hnd : (ds ++ ys).Nodup)
    (hg : grow ds ys.sum = true)
    (hy : ∀ t, 18 ≤ t → t ≤ ys.sum - 18 → ∃ T ⊆ ys.toFinset, ∑ d ∈ T, d = t) :
    ∀ t, 18 ≤ t → t ≤ (ds ++ ys).sum - 18 →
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
    by_cases hle : t ≤ ys.sum - 18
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

private def Layer (Z p : ℕ) (ds : List ℕ) (mass : ℕ := 800) : Prop :=
  1 ≤ p ∧ ds.Nodup ∧
  (∀ d ∈ ds, (Z % d ≠ 0 ∨ d = Z) ∧ (Z*p) % d = 0 ∧ d < Z*p) ∧
  grow ds (mass*Z/1000) = true ∧ mass*(Z*p) ≤ 1000*(ds.sum+(mass*Z/1000))

private lemma extend {Z m p mass : ℕ} {ds : List ℕ} (h0 : 0 < m) (hd : Z ∣ m)
    (hc : Cover m mass) (hl : Layer Z p ds mass) : Cover (m*p) mass := by
  obtain ⟨w,hw⟩ := hd
  have hw' : 0 < w := Nat.pos_of_ne_zero fun h => by simp [h] at hw; omega
  obtain ⟨hp,hnd,htests,hg,hs⟩ := hl
  obtain ⟨A,hA,hsm,hsize,hiv⟩ := hc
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
  refine ⟨_, hsub, ?_, ?_, ?_⟩
  · intro d hd
    exact List.mem_toFinset.mpr (List.mem_append_right _ (Finset.mem_toList.mpr (hsm hd)))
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

private def seed : List ℕ := [42875, 25725, 18375, 8575, 6125, 5145, 3675, 2625, 1715, 1225, 1029, 875, 735, 525, 375, 343, 245, 175, 147, 125, 105, 75, 49, 35, 25, 21, 15, 7, 5, 3, 1]
private def ds5 : List ℕ := [625, 1875, 4375, 13125, 30625, 91875, 128625, 214375]
private def ds7 : List ℕ := [2401, 7203, 12005, 36015, 60025, 128625, 180075, 300125]

private lemma lift_cover {m p : ℕ} (a : ℕ) (hc : Cover m) (hp : p.Prime)
    (hcop : ¬p ∣ m) (hsize : 1000 * (36 + 2*p) ≤ 800*m) : Cover (m * p^a) := by
  obtain ⟨A,hsub,hsm,hs,hiv⟩ := hc
  have hd : ∀ d ∈ A, ¬p ∣ d := fun d h hpd =>
    hcop (hpd.trans (Nat.mem_properDivisors.mp (hsub h)).1)
  obtain ⟨B,hsmB,hB,hS,hV⟩ := cover_mul_prime_pow_sym hsm hp.two_le hd
    (by omega) hiv a
  refine ⟨B, ?_, hsmB, ?_, ?_⟩
  · intro d h
    obtain ⟨x,hx,j,hj,rfl⟩ := hB d h
    obtain ⟨hx1,hx2⟩ := Nat.mem_properDivisors.mp (hsub hx)
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul hx1 (Nat.pow_dvd_pow p hj),
      (Nat.mul_lt_mul_of_pos_right hx2 (pow_pos hp.pos j)).trans_le
        (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp.pos hj))⟩
  · rw [hS, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul hs (sigmaPE_ge_pow p a)
  · rw [hS]; exact hV


private def Initial (m : ℕ) (ds : List ℕ) : Prop :=
  ds.Nodup ∧ (∀ d ∈ ds, m % d = 0 ∧ d < m) ∧
  (∀ x ∈ tiny, x ∈ ds) ∧ 800*m ≤ 1000*ds.sum ∧
  ∃ I ∈ subsetSumIvs ds, I.1 ≤ 18 ∧ ds.sum-18 ≤ I.2

private lemma start {m : ℕ} {ds : List ℕ} (h : Initial m ds) : Cover m := by
  obtain ⟨hn,hc,ht,hm,⟨I,hI,h1,h2⟩⟩ := h
  refine ⟨ds.toFinset,?_,?_,?_,?_⟩
  · intro d hd
    obtain ⟨hdv,hlt⟩ := hc d (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hdv,hlt⟩
  · exact fun x hx => List.mem_toFinset.mpr (ht x (List.mem_toFinset.mp hx))
  · rw [List.sum_toFinset _ hn]; simpa using hm
  · rw [List.sum_toFinset _ hn]; simp only [List.map_id_fun',id_eq]
    exact fun t ht ht' => validIvs_subsetSumIvs ds hn _ hI t (by omega) (by omega)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private lemma plain_base {w : ℕ} (hw : w ∈ [13, 17, 19, 23, 29, 31, 41, 43, 47, 61, 67]) :
    Cover (105*w) ∧ (∃ ds, Layer (105*w) w ds) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨start (ds := [455, 273, 195, 105, 91, 65, 39, 35, 21, 15, 13, 7, 5, 3, 1]) ?_,
      ⟨[169, 507, 845, 1183, 1365, 2535, 3549, 5915],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [595, 357, 255, 119, 105, 85, 51, 35, 21, 17, 15, 7, 5, 3, 1]) ?_,
      ⟨[289, 867, 1445, 1785, 2023, 4335, 6069, 10115],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [665, 399, 285, 133, 105, 95, 57, 35, 21, 19, 15, 7, 5, 3, 1]) ?_,
      ⟨[361, 1083, 1805, 1995, 2527, 5415, 7581, 12635],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [805, 483, 345, 161, 115, 105, 69, 35, 23, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[529, 1587, 2415, 2645, 3703, 7935, 11109, 18515],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [1015, 609, 435, 203, 145, 105, 87, 35, 29, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[841, 2523, 3045, 4205, 5887, 12615, 17661, 29435],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [1085, 651, 465, 217, 155, 105, 93, 35, 31, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[961, 2883, 3255, 4805, 6727, 14415, 20181, 33635],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [1435, 861, 615, 287, 205, 123, 105, 41, 35, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[1681, 4305, 5043, 8405, 11767, 25215, 35301, 58835],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [1505, 903, 645, 301, 215, 129, 105, 43, 35, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[1849, 4515, 5547, 9245, 12943, 27735, 38829, 64715],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [1645, 987, 705, 329, 235, 141, 105, 47, 35, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[2209, 4935, 6627, 11045, 15463, 33135, 46389, 77315],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [2135, 1281, 915, 427, 305, 183, 105, 61, 35, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[3721, 6405, 11163, 18605, 26047, 55815, 78141, 130235],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [2345, 1407, 1005, 469, 335, 201, 105, 67, 35, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[4489, 7035, 13467, 22445, 31423, 67335, 94269, 157115],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private lemma square_base {w : ℕ} (hw : w ∈ [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83]) :
    Cover (735*w) ∧ (∃ ds, Layer (735*w) 7 ds) ∧ (∃ ds, Layer (735*w) w ds) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨start (ds := [4165, 2499, 1785, 833, 735, 595, 357, 255, 245, 147, 119, 105, 85, 51, 49, 35, 21, 17, 15, 7, 5, 3, 1]) ?_,
      ⟨[343, 1029, 1715, 5145, 5831, 12495, 17493, 29155],?_⟩,
      ⟨[289, 867, 1445, 2023, 4335, 6069, 10115, 12495, 14161, 30345, 42483, 70805],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [4655, 2793, 1995, 931, 735, 665, 399, 285, 245, 147, 133, 105, 95, 57, 49, 35, 21, 19, 15, 7, 5, 3, 1]) ?_,
      ⟨[343, 1029, 1715, 5145, 6517, 13965, 19551, 32585],?_⟩,
      ⟨[361, 1083, 1805, 2527, 5415, 7581, 12635, 13965, 17689, 37905, 53067, 88445],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [5635, 3381, 2415, 1127, 805, 735, 483, 345, 245, 161, 147, 115, 105, 69, 49, 35, 23, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[343, 1029, 1715, 5145, 7889, 16905, 23667, 39445],?_⟩,
      ⟨[529, 1587, 2645, 3703, 7935, 11109, 16905, 18515, 25921, 55545, 77763, 129605],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [7105, 4263, 3045, 1421, 1015, 735, 609, 435, 245, 203, 147, 145, 105, 87, 49, 35, 29, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[343, 1029, 1715, 5145, 9947, 21315, 29841, 49735],?_⟩,
      ⟨[841, 2523, 4205, 5887, 12615, 17661, 21315, 29435, 41209, 88305, 123627, 206045],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [7595, 4557, 3255, 1519, 1085, 735, 651, 465, 245, 217, 155, 147, 105, 93, 49, 35, 31, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[343, 1029, 1715, 5145, 10633, 22785, 31899, 53165],?_⟩,
      ⟨[961, 2883, 4805, 6727, 14415, 20181, 22785, 33635, 47089, 100905, 141267, 235445],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [9065, 5439, 3885, 1813, 1295, 777, 735, 555, 259, 245, 185, 147, 111, 105, 49, 37, 35, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[343, 1029, 1715, 5145, 12691, 27195, 38073, 63455],?_⟩,
      ⟨[1369, 4107, 6845, 9583, 20535, 27195, 28749, 47915, 67081, 143745, 201243, 335405],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [10045, 6027, 4305, 2009, 1435, 861, 735, 615, 287, 245, 205, 147, 123, 105, 49, 41, 35, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[343, 1029, 1715, 5145, 14063, 30135, 42189, 70315],?_⟩,
      ⟨[1681, 5043, 8405, 11767, 25215, 30135, 35301, 58835, 82369, 176505, 247107, 411845],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [10535, 6321, 4515, 2107, 1505, 903, 735, 645, 301, 245, 215, 147, 129, 105, 49, 43, 35, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[343, 1029, 1715, 5145, 14749, 31605, 44247, 73745],?_⟩,
      ⟨[1849, 5547, 9245, 12943, 27735, 31605, 38829, 64715, 90601, 194145, 271803, 453005],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [11515, 6909, 4935, 2303, 1645, 987, 735, 705, 329, 245, 235, 147, 141, 105, 49, 47, 35, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[343, 1029, 1715, 5145, 16121, 34545, 48363, 80605],?_⟩,
      ⟨[2209, 6627, 11045, 15463, 33135, 34545, 46389, 77315, 108241, 231945, 324723, 541205],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [12985, 7791, 5565, 2597, 1855, 1113, 795, 735, 371, 265, 245, 159, 147, 105, 53, 49, 35, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[343, 1029, 1715, 5145, 18179, 38955, 54537, 90895],?_⟩,
      ⟨[2809, 8427, 14045, 19663, 38955, 42135, 58989, 98315, 137641, 294945, 412923, 688205],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [14455, 8673, 6195, 2891, 2065, 1239, 885, 735, 413, 295, 245, 177, 147, 105, 59, 49, 35, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[343, 1029, 1715, 5145, 20237, 43365, 60711, 101185],?_⟩,
      ⟨[3481, 10443, 17405, 24367, 43365, 52215, 73101, 121835, 170569, 365505, 511707, 852845],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [14945, 8967, 6405, 2989, 2135, 1281, 915, 735, 427, 305, 245, 183, 147, 105, 61, 49, 35, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[343, 1029, 1715, 5145, 20923, 44835, 62769, 104615],?_⟩,
      ⟨[3721, 11163, 18605, 26047, 44835, 55815, 78141, 130235, 182329, 390705, 546987, 911645],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [16415, 9849, 7035, 3283, 2345, 1407, 1005, 735, 469, 335, 245, 201, 147, 105, 67, 49, 35, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[343, 1029, 1715, 5145, 22981, 49245, 68943, 114905],?_⟩,
      ⟨[4489, 13467, 22445, 31423, 49245, 67335, 94269, 157115, 219961, 471345, 659883, 1099805],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [17395, 10437, 7455, 3479, 2485, 1491, 1065, 735, 497, 355, 245, 213, 147, 105, 71, 49, 35, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[343, 1029, 1715, 5145, 24353, 52185, 73059, 121765],?_⟩,
      ⟨[5041, 15123, 25205, 35287, 52185, 75615, 105861, 176435, 247009, 529305, 741027, 1235045],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [17885, 10731, 7665, 3577, 2555, 1533, 1095, 735, 511, 365, 245, 219, 147, 105, 73, 49, 35, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[343, 1029, 1715, 5145, 25039, 53655, 75117, 125195],?_⟩,
      ⟨[5329, 15987, 26645, 37303, 53655, 79935, 111909, 186515, 261121, 559545, 783363, 1305605],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [19355, 11613, 8295, 3871, 2765, 1659, 1185, 735, 553, 395, 245, 237, 147, 105, 79, 49, 35, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[343, 1029, 1715, 5145, 27097, 58065, 81291, 135485],?_⟩,
      ⟨[6241, 18723, 31205, 43687, 58065, 93615, 131061, 218435, 305809, 655305, 917427, 1529045],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [20335, 12201, 8715, 4067, 2905, 1743, 1245, 735, 581, 415, 249, 245, 147, 105, 83, 49, 35, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[343, 1029, 1715, 5145, 28469, 61005, 85407, 142345],?_⟩,
      ⟨[6889, 20667, 34445, 48223, 61005, 103335, 144669, 241115, 337561, 723345, 1012683, 1687805],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private lemma pair_base {w z : ℕ} (hw : (w,z) ∈ [(37, 41), (37, 43), (37, 47), (37, 53), (37, 59), (37, 61), (37, 67), (37, 71), (37, 73), (37, 79), (53, 59), (53, 61), (53, 67), (59, 61), (59, 67)]) :
    Cover (105*w*z) ∧ (∃ ds, Layer (105*w*z) w ds) ∧ (∃ ds, Layer (105*w*z) z ds) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hw
  rcases hw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨start (ds := [53095, 31857, 22755, 10619, 7585, 4551, 4305, 3885, 1517, 1435, 1295, 861, 777, 615, 555, 287, 259, 205, 185, 123, 111, 105, 41, 37, 35, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[1369, 4107, 6845, 9583, 20535, 28749, 47915, 56129, 143745, 159285, 168387, 280645, 392903, 841935, 1178709, 1964515],?_⟩,
      ⟨[1681, 5043, 8405, 11767, 25215, 35301, 58835, 62197, 159285, 176505, 186591, 310985, 435379, 932955, 1306137, 2176895],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [55685, 33411, 23865, 11137, 7955, 4773, 4515, 3885, 1591, 1505, 1295, 903, 777, 645, 555, 301, 259, 215, 185, 129, 111, 105, 43, 37, 35, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[1369, 4107, 6845, 9583, 20535, 28749, 47915, 58867, 143745, 167055, 176601, 294335, 412069, 883005, 1236207, 2060345],?_⟩,
      ⟨[1849, 5547, 9245, 12943, 27735, 38829, 64715, 68413, 167055, 194145, 205239, 342065, 478891, 1026195, 1436673, 2394455],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [60865, 36519, 26085, 12173, 8695, 5217, 4935, 3885, 1739, 1645, 1295, 987, 777, 705, 555, 329, 259, 235, 185, 141, 111, 105, 47, 37, 35, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[1369, 4107, 6845, 9583, 20535, 28749, 47915, 64343, 143745, 182595, 193029, 321715, 450401, 965145, 1351203, 2252005],?_⟩,
      ⟨[2209, 6627, 11045, 15463, 33135, 46389, 77315, 81733, 182595, 231945, 245199, 408665, 572131, 1225995, 1716393, 2860655],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [68635, 41181, 29415, 13727, 9805, 5883, 5565, 3885, 1961, 1855, 1295, 1113, 795, 777, 555, 371, 265, 259, 185, 159, 111, 105, 53, 37, 35, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[1369, 4107, 6845, 9583, 20535, 28749, 47915, 72557, 143745, 205905, 217671, 362785, 507899, 1088355, 1523697, 2539495],?_⟩,
      ⟨[2809, 8427, 14045, 19663, 42135, 58989, 98315, 103933, 205905, 294945, 311799, 519665, 727531, 1558995, 2182593, 3637655],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [76405, 45843, 32745, 15281, 10915, 6549, 6195, 3885, 2183, 2065, 1295, 1239, 885, 777, 555, 413, 295, 259, 185, 177, 111, 105, 59, 37, 35, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[1369, 4107, 6845, 9583, 20535, 28749, 47915, 80771, 143745, 229215, 242313, 403855, 565397, 1211565, 1696191, 2826985],?_⟩,
      ⟨[3481, 10443, 17405, 24367, 52215, 73101, 121835, 128797, 229215, 365505, 386391, 643985, 901579, 1931955, 2704737, 4507895],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [78995, 47397, 33855, 15799, 11285, 6771, 6405, 3885, 2257, 2135, 1295, 1281, 915, 777, 555, 427, 305, 259, 185, 183, 111, 105, 61, 37, 35, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[1369, 4107, 6845, 9583, 20535, 28749, 47915, 83509, 143745, 236985, 250527, 417545, 584563, 1252635, 1753689, 2922815],?_⟩,
      ⟨[3721, 11163, 18605, 26047, 55815, 78141, 130235, 137677, 236985, 390705, 413031, 688385, 963739, 2065155, 2891217, 4818695],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [86765, 52059, 37185, 17353, 12395, 7437, 7035, 3885, 2479, 2345, 1407, 1295, 1005, 777, 555, 469, 335, 259, 201, 185, 111, 105, 67, 37, 35, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[1369, 4107, 6845, 9583, 20535, 28749, 47915, 91723, 143745, 260295, 275169, 458615, 642061, 1375845, 1926183, 3210305],?_⟩,
      ⟨[4489, 13467, 22445, 31423, 67335, 94269, 157115, 166093, 260295, 471345, 498279, 830465, 1162651, 2491395, 3487953, 5813255],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [91945, 55167, 39405, 18389, 13135, 7881, 7455, 3885, 2627, 2485, 1491, 1295, 1065, 777, 555, 497, 355, 259, 213, 185, 111, 105, 71, 37, 35, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[1369, 4107, 6845, 9583, 20535, 28749, 47915, 97199, 143745, 275835, 291597, 485995, 680393, 1457985, 2041179, 3401965],?_⟩,
      ⟨[5041, 15123, 25205, 35287, 75615, 105861, 176435, 186517, 275835, 529305, 559551, 932585, 1305619, 2797755, 3916857, 6528095],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [94535, 56721, 40515, 18907, 13505, 8103, 7665, 3885, 2701, 2555, 1533, 1295, 1095, 777, 555, 511, 365, 259, 219, 185, 111, 105, 73, 37, 35, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[1369, 4107, 6845, 9583, 20535, 28749, 47915, 99937, 143745, 283605, 299811, 499685, 699559, 1499055, 2098677, 3497795],?_⟩,
      ⟨[5329, 15987, 26645, 37303, 79935, 111909, 186515, 197173, 283605, 559545, 591519, 985865, 1380211, 2957595, 4140633, 6901055],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [102305, 61383, 43845, 20461, 14615, 8769, 8295, 3885, 2923, 2765, 1659, 1295, 1185, 777, 555, 553, 395, 259, 237, 185, 111, 105, 79, 37, 35, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[1369, 4107, 6845, 9583, 20535, 28749, 47915, 108151, 143745, 306915, 324453, 540755, 757057, 1622265, 2271171, 3785285],?_⟩,
      ⟨[6241, 18723, 31205, 43687, 93615, 131061, 218435, 230917, 306915, 655305, 692751, 1154585, 1616419, 3463755, 4849257, 8082095],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [109445, 65667, 46905, 21889, 15635, 9381, 6195, 5565, 3127, 2065, 1855, 1239, 1113, 885, 795, 413, 371, 295, 265, 177, 159, 105, 59, 53, 35, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[2809, 8427, 14045, 19663, 42135, 58989, 98315, 165731, 294945, 328335, 497193, 828655, 1160117, 2485965, 3480351, 5800585],?_⟩,
      ⟨[3481, 10443, 17405, 24367, 52215, 73101, 121835, 184493, 328335, 365505, 553479, 922465, 1291451, 2767395, 3874353, 6457255],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [113155, 67893, 48495, 22631, 16165, 9699, 6405, 5565, 3233, 2135, 1855, 1281, 1113, 915, 795, 427, 371, 305, 265, 183, 159, 105, 61, 53, 35, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[2809, 8427, 14045, 19663, 42135, 58989, 98315, 171349, 294945, 339465, 514047, 856745, 1199443, 2570235, 3598329, 5997215],?_⟩,
      ⟨[3721, 11163, 18605, 26047, 55815, 78141, 130235, 197213, 339465, 390705, 591639, 986065, 1380491, 2958195, 4141473, 6902455],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [124285, 74571, 53265, 24857, 17755, 10653, 7035, 5565, 3551, 2345, 1855, 1407, 1113, 1005, 795, 469, 371, 335, 265, 201, 159, 105, 67, 53, 35, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[2809, 8427, 14045, 19663, 42135, 58989, 98315, 188203, 294945, 372855, 564609, 941015, 1317421, 2823045, 3952263, 6587105],?_⟩,
      ⟨[4489, 13467, 22445, 31423, 67335, 94269, 157115, 237917, 372855, 471345, 713751, 1189585, 1665419, 3568755, 4996257, 8327095],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [125965, 75579, 53985, 25193, 17995, 10797, 6405, 6195, 3599, 2135, 2065, 1281, 1239, 915, 885, 427, 413, 305, 295, 183, 177, 105, 61, 59, 35, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[3481, 10443, 17405, 24367, 52215, 73101, 121835, 212341, 365505, 377895, 637023, 1061705, 1486387, 3185115, 4459161, 7431935],?_⟩,
      ⟨[3721, 11163, 18605, 26047, 55815, 78141, 130235, 219539, 377895, 390705, 658617, 1097695, 1536773, 3293085, 4610319, 7683865],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
  · refine ⟨start (ds := [138355, 83013, 59295, 27671, 19765, 11859, 7035, 6195, 3953, 2345, 2065, 1407, 1239, 1005, 885, 469, 413, 335, 295, 201, 177, 105, 67, 59, 35, 21, 15, 7, 5, 3, 1]) ?_,
      ⟨[3481, 10443, 17405, 24367, 52215, 73101, 121835, 233227, 365505, 415065, 699681, 1166135, 1632589, 3498405, 4897767, 8162945],?_⟩,
      ⟨[4489, 13467, 22445, 31423, 67335, 94269, 157115, 264851, 415065, 471345, 794553, 1324255, 1853957, 3972765, 5561871, 9269785],?_⟩⟩ <;> (first | unfold Initial | unfold Layer) <;> decide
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

private lemma core_sum (a b : ℕ) : DivisorSum (3*5^a*7^b) (4*sigmaPE 5 a*sigmaPE 7 b) := by
  let L : List (ℕ × ℕ) := [(3,1),(5,a),(7,b)]
  have hpr : ∀ x ∈ L, x.1.Prime := by
    intro x hx
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl <;> dsimp only <;> decide
  have hsig := sum_divisors_eq_prod_sigmaPE L hpr (by simp [L])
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

private lemma core_coprime {p : ℕ} (hp : p.Prime) (hp0 : 7 < p) (a b : ℕ) :
    ¬p ∣ 3*5^a*7^b := by
  apply not_dvd_extend b hp _ (by decide) hp0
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

set_option maxHeartbeats 1000000 in
private lemma cap {n w z b c e p q r s i j k l B C : ℕ}
    (hn : n = 3*5^1*7^b*w^c*z^e*p^i*q^j*r^k*s^l) (hab : 2*n < 24*sigmaPE 7 b*sigmaPE w c*sigmaPE z e*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l)
    (hb : sigmaPE 7 b * C ≤ 7^b * B) (hC : 0 < C)
    {W Z U V X Y : ℕ}
    (hw' : W ≤ w) (hz' : Z ≤ z) (hp0 : U ≤ p) (hq0 : V ≤ q) (hr0 : X ≤ r) (hs0 : Y ≤ s)
    (h1val : 2 ≤ W) (h2val : 2 ≤ Z) (h3val : 2 ≤ U) (h4val : 2 ≤ V) (h5 : 2 ≤ X) (h6 : 2 ≤ Y)
    (hmax : 24*B*W*Z*U*V*X*Y ≤ 2*(15*C*(W-1)*(Z-1)*(U-1)*(V-1)*(X-1)*(Y-1))) : False := by
  have ub := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul hb
      (sigmaPE_mul_sub_lt_of_le h1val hw' c).le)
      (sigmaPE_mul_sub_lt_of_le h2val hz' e).le)
      (sigmaPE_mul_sub_lt_of_le h3val hp0 i).le)
      (sigmaPE_mul_sub_lt_of_le h4val hq0 j).le)
      (sigmaPE_mul_sub_lt_of_le h5 hr0 k).le)
      (sigmaPE_mul_sub_lt_of_le h6 hs0 l).le
  let D := 15*C*(W-1)*(Z-1)*(U-1)*(V-1)*(X-1)*(Y-1)
  have hu : 24*sigmaPE 7 b*sigmaPE w c*sigmaPE z e*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l*D ≤ n*(24*B*W*Z*U*V*X*Y) := by
    rw [hn]
    dsimp only [D]
    convert Nat.mul_le_mul_left (24*15) ub using 1 <;> ring
  have hd : 0 < D := by dsimp [D]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (by positivity) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
  have hu' := hu.trans (Nat.mul_le_mul_left n hmax)
  change _ ≤ n*(2*D) at hu'
  rw [← mul_assoc n 2 D,mul_comm n 2] at hu'
  exact (Nat.mul_lt_mul_of_pos_right hab hd).not_ge hu'

private lemma initial_limits {b w z p q r c e i j k : ℕ} (hb : 1 ≤ b)
    (hw : w.Prime) (hz : z.Prime) (hw0 : 13 ≤ w) (hwz : w < z) (hc : 1 ≤ c) (he : 1 ≤ e)
    (hd : ∀ ⦃M A : ℕ⦄, M ∣ 3*5^1*7^b*w^c*z^e*p^i*q^j*r^k → DivisorSum M A → A < 2*M) :
    27 ≤ z ∧ (2 ≤ b → 17 ≤ w) := by
  constructor
  · have hv : 3*5^1*7^1*w*z ∣ 3*5^1*7^b*w^c*z^e*p^i*q^j*r^k := by
      iterate 3 apply dvd_mul_of_dvd_left
      exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul dvd_rfl (Nat.pow_dvd_pow 7 hb))
        (dvd_pow_self w (by omega))) (dvd_pow_self z (by omega))
    have h := hd hv (((core_sum 1 1).one hw (core_coprime hw (by omega) 1 1)).one hz
      (by simpa using not_dvd_extend 1 hz (core_coprime hz (by omega) 1 1) hw.pos hwz))
    change 192*(w+1)*(z+1) < 2*(105*w*z) at h
    by_contra! hlt
    have hz1 : z ≤ 23 := by by_contra! h'; interval_cases z <;> revert hz <;> decide
    have hw1 : w ≤ 19 := by
      by_contra! h'
      have hw23 : w < 23 := by omega
      interval_cases w <;> revert hw <;> decide
    nlinarith [Nat.mul_le_mul_right z hw1]
  intro hb2
  have hv : 3*5^1*7^2*w ∣ 3*5^1*7^b*w^c*z^e*p^i*q^j*r^k := by
    iterate 4 apply dvd_mul_of_dvd_left
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul dvd_rfl (Nat.pow_dvd_pow 7 hb2)) (dvd_pow_self w (by omega))
  have h := hd hv ((core_sum 1 2).one hw (core_coprime hw (by omega) 1 2))
  change 1368*(w+1) < 2*(735*w) at h
  by_contra! hlt
  interval_cases w <;> first | omega | revert hw; decide

set_option maxHeartbeats 1500000 in
private lemma aux_bounds {b w z p q r s c e i j k l : ℕ}
    (hb : 1 ≤ b) (hw0 : 13 ≤ w) (hz0 : 27 ≤ z)
    (hzp : z < p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hc : 1 ≤ c) (he : 1 ≤ e) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hsize : 3*5^1*7^b*w^c*z^e*p^i*q^j*r^k*s^l < 10^21) :
    p < 13000 ∧ q < 110000 ∧ r < 7000000 := by
  refine ⟨?_,?_,?_⟩
  · by_contra! hh
    suffices 3*5^1*7^1*13^1*27^1*13000^1*13000^1*13000^1*13000^1 ≤
        3*5^1*7^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3*5^1*7^1*13^1*27^1*27^1*110000^1*110000^1*110000^1 ≤
        3*5^1*7^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3*5^1*7^1*13^1*27^1*27^1*27^1*7000000^1*7000000^1 ≤
        3*5^1*7^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega

set_option maxHeartbeats 1000000 in
private lemma fifth {n b w z p q r s c e i j k l : ℕ} (hb : 1 ≤ b)
    (hn : n = 3*5^1*7^b*w^c*z^e*p^i*q^j*r^k*s^l) (hab : 2*n < 24*sigmaPE 7 b*sigmaPE w c*sigmaPE z e*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l)
    (hw : w.Prime) (hz : z.Prime) (hw0 : 13 ≤ w) (h17 : 2 ≤ b → 17 ≤ w)
    (hwz : w < z) (hzp : z+2 ≤ p) (hpq : p+2 ≤ q) (hqr : q+2 ≤ r) (hrs : r+2 ≤ s)
    (hc : 1 ≤ c) (he : 1 ≤ e) : Cover (3*5^1*7^b*w^c*z^e) := by
  have cz := not_dvd_extend c hz (core_coprime hz (by omega) 1 b) hw.pos hwz
  by_cases hb2 : 2 ≤ b
  · specialize h17 hb2
    have hcap {W Z U V X Y : ℕ} := cap (W := W) (Z := Z) (U := U) (V := V) (X := X) (Y := Y) hn hab (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 7) le_rfl b).le (by decide)
    have hw1 : w < 88 := by
      by_contra! h
      exact hcap (by omega : 88 ≤ w) (by omega : 88 ≤ z) (by omega : 88 ≤ p) (by omega : 88 ≤ q) (by omega : 88 ≤ r) (by omega : 88 ≤ s) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hz1 : z < 598 := by
      by_contra! h
      exact hcap (by omega : 17 ≤ w) (by omega : 598 ≤ z) (by omega : 598 ≤ p) (by omega : 598 ≤ q) (by omega : 598 ≤ r) (by omega : 598 ≤ s) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hmem : w ∈ [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83] := by
      interval_cases w <;> revert hw <;> decide
    obtain ⟨h0,⟨_,l7⟩,⟨_,lw⟩⟩ := square_base hmem
    have h1 : Cover (3*5^1*7^b*w^c) := by
      obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hb2
      obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hc
      have h7 := iterate_layer (by positivity) dvd_rfl h0 l7 b
      convert iterate_layer (by positivity) (dvd_mul_right _ _) h7 lw c using 1
      ring
    have hlow : 3*5^1*7^2*17^1 ≤ 3*5^1*7^b*w^c := by gcongr <;> omega
    exact lift_cover e h1 hz cz (by omega)
  have hb1 : b = 1 := by omega
  subst b
  have hcap {W Z U V X Y : ℕ} := cap (W := W) (Z := Z) (U := U) (V := V) (X := X) (Y := Y) hn hab (by decide : sigmaPE 7 1 * 7 ≤ 7^1 * 8) (by decide)
  have hw1 : w < 68 := by
    by_contra! h
    exact hcap (by omega : 68 ≤ w) (by omega : 68 ≤ z) (by omega : 68 ≤ p) (by omega : 68 ≤ q) (by omega : 68 ≤ r) (by omega : 68 ≤ s) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hz1 : z < 523 := by
    by_contra! h
    exact hcap (by omega : 13 ≤ w) (by omega : 523 ≤ z) (by omega : 523 ≤ p) (by omega : 523 ≤ q) (by omega : 523 ≤ r) (by omega : 523 ≤ s) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h : w = 37 ∨ w = 53 ∨ w = 59
  · have hz81 : z < 81 := by
      by_contra! hh
      exact hcap (by omega : 37 ≤ w) (by omega : 81 ≤ z) (by omega : 81 ≤ p) (by omega : 81 ≤ q) (by omega : 81 ≤ r) (by omega : 81 ≤ s) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hz70 : 53 ≤ w → z < 70 := by
      intro h53
      by_contra! hh
      exact hcap (by omega : 53 ≤ w) (by omega : 70 ≤ z) (by omega : 72 ≤ p) (by omega : 74 ≤ q) (by omega : 76 ≤ r) (by omega : 78 ≤ s) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hzpos := hz.pos
    have hmem : (w,z) ∈ [(37, 41), (37, 43), (37, 47), (37, 53), (37, 59), (37, 61), (37, 67), (37, 71), (37, 73), (37, 79), (53, 59), (53, 61), (53, 67), (59, 61), (59, 67)] := by
      have hz38 : 38 ≤ z := by omega
      have hzs : z = 41 ∨ z = 43 ∨ z = 47 ∨ z = 53 ∨ z = 59 ∨ z = 61 ∨ z = 67 ∨ z = 71 ∨ z = 73 ∨ z = 79 := by
        interval_cases z <;> revert hz <;> decide
      rcases h with rfl|rfl|rfl <;> simp <;> omega
    obtain ⟨h0,⟨_,lw⟩,⟨_,lz⟩⟩ := pair_base hmem
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hc
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le he
    have hw' := iterate_layer (by positivity) dvd_rfl h0 lw c
    convert iterate_layer (by positivity) (dvd_mul_right _ _) hw' lz e using 1
    ring
  have hmem : w ∈ [13, 17, 19, 23, 29, 31, 41, 43, 47, 61, 67] := by
    interval_cases w <;> revert hw h <;> decide
  obtain ⟨h0,⟨_,lw⟩⟩ := plain_base hmem
  have h1 : Cover (3*5^1*7^1*w^c) := by
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hc
    convert iterate_layer (by positivity) dvd_rfl h0 lw c using 1
    ring
  have hlow : 3*5^1*7^1*13^1 ≤ 3*5^1*7^1*w^c := by gcongr; omega
  exact lift_cover e h1 hz cz (by omega)

-- Sorted product and strict ordering adapted from the following proofs.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H1.lean#L290-L293 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Erdos470.erdos_470.parts.i.R3.H2.R1.lean#L247-L271 (via LTS Wiki)
private def Good (p e : ℕ) : Prop := p.Prime ∧ Odd p ∧ 0 < e

set_option maxHeartbeats 2000000 in
private lemma decompose {n : ℕ} (ho : Odd n) (h3 : 3 ∣ n) (hc : n.primeFactors.card = 9)
    (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h11 : ¬11 ∣ n) (h3e : n.factorization 3 = 1)
    (ha : n.factorization 5 = 1) :
    ∃ b t c z e p q r s i j k l : ℕ,
      1 ≤ b ∧ Good t c ∧ Good z e ∧ Good p i ∧ Good q j ∧ Good r k ∧ Good s l ∧
      13 ≤ t ∧ t < z ∧ z < p ∧ p < q ∧ q < r ∧ r < s ∧
      n = 3*5^1*7^b*t^c*z^e*p^i*q^j*r^k*s^l := by
  have hn : n ≠ 0 := by rintro rfl; exact h11 (dvd_zero _)
  let L := n.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 9 := (Finset.length_sort _).trans hc
  have hord : L.Pairwise (· < ·) := by
    have hle : L.Pairwise (· ≤ ·) := Finset.pairwise_sort n.primeFactors (· ≤ ·)
    have hnd : L.Nodup := Finset.sort_nodup _ _
    exact (List.pairwise_and_iff.mpr ⟨hle,hnd⟩).imp fun {_ _} ⟨h₁,h₂⟩ => lt_of_le_of_ne h₁ h₂
  have hprod : (L.map fun x => x^n.factorization x).prod = n := by
    rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
    exact (Nat.prod_primeFactors_pow_factorization hn).symm
  have hmem (u : ℕ) (h : u ∈ L) : Good u (n.factorization u) ∧ u ≠ 11 := by
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp ((Finset.mem_sort _).mp h)
    exact ⟨⟨hp,ho.of_dvd_nat hd,hp.factorization_pos_of_dvd hn hd⟩,fun he => h11 (he ▸ hd)⟩
  have h3m : 3 ∈ L := (Finset.mem_sort _).mpr (Nat.mem_primeFactors.mpr ⟨by decide,h3,hn⟩)
  have h5m : 5 ∈ L := (Finset.mem_sort _).mpr (Nat.mem_primeFactors.mpr ⟨by decide,h5,hn⟩)
  have h7m : 7 ∈ L := (Finset.mem_sort _).mpr (Nat.mem_primeFactors.mpr ⟨by decide,h7,hn⟩)
  rcases hL : L with _ | ⟨u,_ | ⟨v,_ | ⟨w,_ | ⟨t,_ | ⟨z,_ | ⟨p,_ | ⟨q,_ | ⟨r,_ | ⟨s,_ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [hL] at hlen
  rw [hL] at hord hprod h3m h5m h7m hmem
  simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true] at hord
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h3m h5m h7m
  have hu := (hmem u (by simp)).1
  have hv := (hmem v (by simp)).1
  have hw := (hmem w (by simp)).1
  have ht := (hmem t (by simp)).1
  have hu3 : u = 3 := by
    have := hu.1.two_le
    obtain ⟨i,hi⟩ := hu.2.1
    omega
  subst u
  have hv5 : v = 5 := by
    obtain ⟨i,hi⟩ := hv.2.1
    omega
  subst v
  have hw7 : w = 7 := by
    obtain ⟨i,hi⟩ := hw.2.1
    omega
  subst w
  have hz := (hmem z (by simp)).1
  have hp := (hmem p (by simp)).1
  have hq := (hmem q (by simp)).1
  have hr := (hmem r (by simp)).1
  have hs := (hmem s (by simp)).1
  have ht13 : 13 ≤ t := by
    have ht7 : 7 < t := by omega
    have hx := ht.1
    have hx11 := (hmem t (by simp)).2
    by_contra! hh
    interval_cases t <;> contradiction
  refine ⟨_,t,_,z,_,p,q,r,s,_,_,_,_,hw.2.2,ht,hz,hp,hq,hr,hs,by omega,by omega,
    by omega,by omega,by omega,by omega,?_⟩
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,h3e,ha,pow_one] at hprod
  exact hprod.symm.trans (by ring)

private lemma last_bound {P S s l : ℕ} (hs : 2 ≤ s) (hP : 270 ≤ P)
    (hP3 : 3 ∣ P) (hS6 : 6 ∣ S) (hd : S < 2*P)
    (ha : 2*(P*s^l) < S*sigmaPE s l) : 1000*(36+2*s) ≤ 800*P := by
  have h6 : S+6 ≤ 2*P := by
    obtain ⟨x,hx⟩ := hP3
    obtain ⟨y,hy⟩ := hS6
    omega
  have hu := Nat.mul_le_mul_left S (sigmaPE_mul_sub_lt_of_le hs le_rfl l).le
  rw [← mul_assoc] at hu
  have ht := (Nat.mul_lt_mul_of_pos_right ha (by omega : 0 < s-1)).trans_le hu
  have hh : 2*P*(s-1) < S*s := by
    apply Nat.lt_of_mul_lt_mul_right (show 2*P*(s-1)*s^l < S*s*s^l from ?_)
    convert ht using 1 <;> first | rfl | ring
  have hn := Nat.mul_le_mul_right s h6
  rw [Nat.mul_sub_left_distrib,mul_one,mul_assoc] at hh
  rw [add_mul, mul_assoc 2 P s] at hn
  omega

set_option maxHeartbeats 1800000 in
private lemma main_step {n b w z p q r s c e i j k l : ℕ}
    (hb : 1 ≤ b) (hw : Good w c) (hz : Good z e) (hp : Good p i)
    (hq : Good q j) (hr : Good r k) (hs : Good s l)
    (hw0 : 13 ≤ w) (hwz : w < z) (hzp : z < p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hn : n = 3*5^1*7^b*w^c*z^e*p^i*q^j*r^k*s^l) (hsize : n < 10^21)
    (ho : Odd n) (hab : n.Abundant) (hd : ∀ d ∈ n.properDivisors, d.Deficient) : n.Pseudoperfect := by
  obtain ⟨hw,_,hc⟩ := hw
  obtain ⟨hz,⟨zz,hzz⟩,he⟩ := hz
  obtain ⟨hp,⟨pp,hpp⟩,hi⟩ := hp
  obtain ⟨hq,⟨qq,hqq⟩,hj⟩ := hq
  obtain ⟨hr,⟨rr,hrr⟩,hk⟩ := hr
  obtain ⟨hs,⟨ss,hss⟩,hl⟩ := hs
  let P := 3*5^1*7^b*w^c*z^e*p^i*q^j*r^k
  let S := 24*sigmaPE 7 b*sigmaPE w c*sigmaPE z e*sigmaPE p i*sigmaPE q j*sigmaPE r k
  have hn' : n = P*s^l := hn
  have hwpos := hw.pos
  have hzpos := hz.pos
  have hppos := hp.pos
  have hqpos := hq.pos
  have hrpos := hr.pos
  have hspos := hs.pos
  have hnpos : 0 < n := by rw [hn]; positivity
  have hP : 0 < P := by dsimp only [P]; positivity
  have hd' := divisors_deficient hn' hP (hs.one_lt.trans_le (Nat.le_self_pow (by omega : l ≠ 0) s)) hd
  obtain ⟨hz0,h17⟩ := initial_limits hb hw hz hw0 hwz hc he hd'
  rw [hn] at hsize
  obtain ⟨hp1,hq1,hr1⟩ := aux_bounds hb hw0 hz0 hzp hpq hqr hrs hc he hi hj hk hl hsize
  have cw {v : ℕ} (hv : v.Prime) (hv0 : 7 < v) := core_coprime hv hv0 1 b
  have cz {v : ℕ} (hv : v.Prime) (hv0 : w < v) := not_dvd_extend c hv (cw hv (by omega)) hw.pos hv0
  have cp {v : ℕ} (hv : v.Prime) (hv0 : z < v) := not_dvd_extend e hv (cz hv (by omega)) hz.pos hv0
  have cq {v : ℕ} (hv : v.Prime) (hv0 : p < v) := not_dvd_extend i hv (cp hv (by omega)) hp.pos hv0
  have cr {v : ℕ} (hv : v.Prime) (hv0 : q < v) := not_dvd_extend j hv (cq hv (by omega)) hq.pos hv0
  have cs := not_dvd_extend k hs (cr hs (by omega)) hr.pos hrs
  have s0 := core_sum 1 b
  have s1 := s0.extend hw (cw hw (by omega)) c
  have s2 := s1.extend hz (cz hz (by omega)) e
  have s3 := s2.extend hp (cp hp (by omega)) i
  have s4 := s3.extend hq (cq hq (by omega)) j
  have hS : DivisorSum P S := s4.extend hr (cr hr (by omega)) k
  have hdef : S < 2*P := hd' dvd_rfl hS
  have h4 := hS.extend hs cs l
  rw [← hn'] at h4
  have hab' : 2*n < S*sigmaPE s l := by
    unfold DivisorSum at h4
    rw [← Nat.insert_self_properDivisors hnpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors] at h4
    have ha' : n < ∑ d ∈ n.properDivisors, d := hab
    omega
  have hP3 : 3 ∣ P := by
    dsimp only [P]
    iterate 7 apply dvd_mul_of_dvd_left
    exact dvd_refl _
  have hS6 : 6 ∣ S := by
    dsimp only [S]
    iterate 6 apply dvd_mul_of_dvd_left
    decide
  have c2 := fifth hb hn hab' hw hz hw0 h17 hwz (by omega) (by omega) (by omega) (by omega) hc he
  have hm2 : 3*5^1*7^1*13^1*27^1 ≤ 3*5^1*7^b*w^c*z^e := by gcongr <;> omega
  have c3 := lift_cover i c2 hp (cp hp (by omega)) (by omega)
  have hm3 := Nat.mul_le_mul hm2 ((by omega : 27 ≤ p).trans (Nat.le_self_pow (by omega : i ≠ 0) p))
  have c4 := lift_cover j c3 hq (cq hq (by omega)) (by omega)
  have hm4 := Nat.mul_le_mul hm3 ((by omega : 27 ≤ q).trans (Nat.le_self_pow (by omega : j ≠ 0) q))
  have c5 := lift_cover k c4 hr (cr hr (by omega)) (by omega)
  have hm5 := Nat.mul_le_mul hm4 ((by omega : 27 ≤ r).trans (Nat.le_self_pow (by omega : k ≠ 0) r))
  have hs1 := last_bound (l := l) hs.two_le (by dsimp only [P]; omega) hP3 hS6 hdef (by rwa [←hn'])
  obtain ⟨A,hA,hsm,hB,hiv⟩ := lift_cover l c5 hs cs hs1
  rw [← hn] at hA hB
  have hu : S*sigmaPE s l*22 ≤ 46*n := by
    rw [hn']
    have h := Nat.mul_le_mul hdef.le (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 23) (by omega : 23 ≤ s) l).le
    convert h using 1 <;> ring
  have hn0 : 105 ≤ n := by
    apply Nat.le_of_dvd hnpos
    rw [hn]
    iterate 6 apply dvd_mul_of_dvd_left
    exact Nat.mul_dvd_mul (dvd_refl (3*5^1)) (Nat.pow_dvd_pow 7 hb)
  let d := S*sigmaPE s l - 2*n
  have hpos : 0 < d := Nat.sub_pos_of_lt hab'
  obtain ⟨T,hT,ht⟩ : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = d := by
    by_cases h : 18 ≤ d
    · obtain ⟨T,hT,ht⟩ := hiv d h (by unfold d; omega)
      exact ⟨T,hT.trans hA,ht⟩
    have h6 : d = 6 := by
      have hd12 : 12 ∣ S*sigmaPE s l := by
        dsimp only [S]
        iterate 7 apply dvd_mul_of_dvd_left
        decide
      have hn3 : 3 ∣ n := by rw [hn']; exact dvd_mul_of_dvd_left hP3 _
      obtain ⟨t,ht⟩ := hd12
      obtain ⟨u,hu'⟩ := ho
      obtain ⟨v,hv⟩ := hn3
      unfold d at h hpos ⊢
      omega
    refine ⟨{1,5},Finset.Subset.trans ?_ (hsm.trans hA),?_⟩
    · decide
    · rw [h6]; decide
  unfold DivisorSum at h4
  exact pseudoperfect_of_complement hnpos (by rw [h4]; exact hab') hT (by rw [h4]; exact ht)

end OddExactFiveSeven

open OddExactFiveSeven

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1.H1 := by
  intro n hsize ho hab hdef h3 hc h3e h5 h7 h11 ha
  obtain ⟨b,w,c,z,e,p,q,r,s,i,j,k,l,hb,hw,hz,hp,hq,hr,hs,hw0,hwz,hzp,hpq,hqr,hrs,hn⟩ :=
    decompose ho h3 hc h5 h7 h11 h3e ha
  exact main_step hb hw hz hp hq hr hs hw0 hwz hzp hpq hqr hrs hn hsize ho hab hdef

