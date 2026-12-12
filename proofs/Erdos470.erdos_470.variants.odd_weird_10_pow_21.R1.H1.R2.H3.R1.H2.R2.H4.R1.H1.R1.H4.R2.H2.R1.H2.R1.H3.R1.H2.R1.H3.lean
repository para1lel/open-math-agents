import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1

/-
At exponent 12, abundancy bounds the first free prime by 79.
Certify an interval at 405 times this prime and lift it through all powers
using the size bound. Search the remaining small excesses after the prefix
3^e·5^a, using divisibility filters and deficiency of the proper divisors.

Uses the checked interval and near-perfect search of S105 by @adammcarter, PR #242664.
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

/- ### Near-perfect search: semantics -/

private def NB : ℕ := 10 ^ 21

private def Ds : List ℕ := [2, 7, 11, 22, 26, 34, 38, 67, 71, 79, 83, 103, 107]

private def Sol (D : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | u, s, _, [] => s = 2 * (531441 * u) + D ∧ 531441 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (531441 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  0 < u → s < 2 * (531441 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (531441 * (u * T)) + D ∧ 531441 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
        _ = 2 * (531441 * (u * q ^ e * T)) + D := hW
        _ = 2 * (531441 * (u * (q ^ e * T))) + D := by ring
    · calc 531441 * (u * (q ^ e * T)) = 531441 * (u * q ^ e * T) := by ring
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
    2 * (531441 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 531441 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (531441 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (531441 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (531441 * u) * (q - 1) ^ ys.length)
          = 2 * (531441 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 531441 * u * q ^ ys.length ≤ 531441 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 531441 * (u * T) := by ring
      _ < NB := hsz

/- the node filters are implied by a solution -/
private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ys) : Nat.gcd s (2 * (531441 * u)) ∣ D := by
  obtain ⟨W,T,hW,-,-,-,-,-⟩ := sol_total D ys u s lo h
  let g := Nat.gcd s (2 * (531441 * u))
  have hs : g ∣ s * W := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  rw [hW] at hs
  have hu : g ∣ 2 * (531441 * (u * T)) := by
    rw [show 2 * (531441 * (u * T)) = 2 * (531441 * u) * T by ring]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right s (2 * (531441 * u))) T
  exact (Nat.dvd_add_right hu).mp hs

/- ### Near-perfect search: checker -/

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0)

private def okB (u s : ℕ) : Bool :=
  (Ds.any fun D => Nat.beq (D % Nat.gcd s (2 * (531441 * u))) 0) && Nat.blt s (2 * (531441 * u))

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
  let m := 531441 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  Ds.all (lastD u s lo)

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (531441 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (531441 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (531441 * u * pe * q ^ (k - 1)) NB then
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

private lemma okB_of {D u s : ℕ} (hD : D ∈ Ds) (hd : Nat.gcd s (2 * (531441 * u)) ∣ D)
    (hlt : s < 2 * (531441 * u)) : okB u s = true := by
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

private lemma leaf_sound {u s lo hi : ℕ} (h : leafB u s lo = true) : Good 1 u s lo hi := by
  intro _ hdef D hD ys hlen _ hsol
  rcases ys with _ | ⟨⟨q, e⟩, _ | ⟨y, ys⟩⟩
  · simp at hlen
  · obtain ⟨hlo, hq, he, _, heq, hsz⟩ := hsol
    have hD' : lastD u s lo D = true := List.all_eq_true.mp h D hD
    have hD0 := Ds_pos hD
    have heq' : s * sigmaPE q e = 2 * (531441 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 531441 * u * q ^ e < NB := by
      calc 531441 * u * q ^ e = 531441 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (531441 * u) - s) - 1) / (2 * (531441 * u) - s)) = true then
        (s - D + (2 * (531441 * u) - s) - 1) / (2 * (531441 * u) - s) else lo) ≤ q := by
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
        s * sigmaPE q e < 2 * (531441 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (531441 * u * q ^ j * q ^ k') NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hpos : 0 < u * q ^ j := Nat.mul_pos hu (pow_pos hq.pos _)
        have hok := okB_of hD (sol_filter hsol) hdef
        have h1 := h.1
        rw [if_pos hok] at h1
        refine hnext _ _ h1 hpos hdef D hD ys hlen ?_ hsol
        intro x hx
        have hx1 := hhd x hx
        have : T ≤ 531441 * (u * q ^ j * T) := by
          have hp : 0 < 531441 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 531441 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 531441 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 531441 * u * q ^ j * q ^ k' ≤ 531441 * (u * q ^ e * T) := by
        calc 531441 * u * q ^ j * q ^ k' ≤ 531441 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 531441 * (u * q ^ e * T) := by ring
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
  rw [okB_of hD (sol_filter hsol) hdef] at h
  cases h

/- ### Coverage of proper divisors -/

private theorem near0 : Good 2 379146325 402968848984492 543 NB :=
  (chkN_sound [] sk_nil 2 379146325 402968848984492 543 NB (by decide +kernel) rfl (by decide))

private theorem near1 : Good 2 383351275 407429758751848 549 NB :=
  (chkN_sound [] sk_nil 2 383351275 407429758751848 549 NB (by decide +kernel) rfl (by decide))

private theorem near2 : Good 2 400171075 425273397821272 573 NB :=
  (chkN_sound [] sk_nil 2 400171075 425273397821272 573 NB (by decide +kernel) rfl (by decide))

private theorem near3 : Good 2 408580975 434195217355984 585 NB :=
  (chkN_sound [] sk_nil 2 408580975 434195217355984 585 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 2 421195825 447577946658052 603 NB :=
  (chkN_sound [] sk_nil 2 421195825 447577946658052 603 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 425400775 452038856425408 609 NB :=
  (chkN_sound [] sk_nil 2 425400775 452038856425408 609 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 429605725 456499766192764 615 NB :=
  (chkN_sound [] sk_nil 2 429605725 456499766192764 615 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 442220575 469882495494832 633 NB :=
  (chkN_sound [] sk_nil 2 442220575 469882495494832 633 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 450630475 478804315029544 645 NB :=
  (chkN_sound [] sk_nil 2 450630475 478804315029544 645 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 463245325 492187044331612 663 NB :=
  (chkN_sound [] sk_nil 2 463245325 492187044331612 663 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 467450275 496647954098968 669 NB :=
  (chkN_sound [] sk_nil 2 467450275 496647954098968 669 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 471655225 501108863866324 675 NB :=
  (chkN_sound [] sk_nil 2 471655225 501108863866324 675 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 484270075 514491593168392 693 NB :=
  (chkN_sound [] sk_nil 2 484270075 514491593168392 693 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 488475025 518952502935748 699 NB :=
  (chkN_sound [] sk_nil 2 488475025 518952502935748 699 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 2 492679975 523413412703104 705 NB :=
  (chkN_sound [] sk_nil 2 492679975 523413412703104 705 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 509499775 541257051772528 729 NB :=
  (chkN_sound [] sk_nil 2 509499775 541257051772528 729 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 513704725 545717961539884 735 NB :=
  (chkN_sound [] sk_nil 2 513704725 545717961539884 735 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 526319575 559100690841952 753 NB :=
  (chkN_sound [] sk_nil 2 526319575 559100690841952 753 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 530524525 563561600609308 759 NB :=
  (chkN_sound [] sk_nil 2 530524525 563561600609308 759 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 547344325 581405239678732 783 NB :=
  (chkN_sound [] sk_nil 2 547344325 581405239678732 783 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 2 551549275 585866149446088 789 NB :=
  (chkN_sound [] sk_nil 2 551549275 585866149446088 789 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 2 555754225 590327059213444 795 NB :=
  (chkN_sound [] sk_nil 2 555754225 590327059213444 795 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 2 568369075 603709788515512 813 NB :=
  (chkN_sound [] sk_nil 2 568369075 603709788515512 813 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 2 572574025 608170698282868 819 NB :=
  (chkN_sound [] sk_nil 2 572574025 608170698282868 819 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 2 576778975 612631608050224 825 NB :=
  (chkN_sound [] sk_nil 2 576778975 612631608050224 825 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 2 589393825 626014337352292 843 NB :=
  (chkN_sound [] sk_nil 2 589393825 626014337352292 843 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 2 597803725 634936156887004 855 NB :=
  (chkN_sound [] sk_nil 2 597803725 634936156887004 855 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 2 610418575 648318886189072 873 NB :=
  (chkN_sound [] sk_nil 2 610418575 648318886189072 873 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 2 614623525 652779795956428 879 NB :=
  (chkN_sound [] sk_nil 2 614623525 652779795956428 879 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 2 618828475 657240705723784 885 NB :=
  (chkN_sound [] sk_nil 2 618828475 657240705723784 885 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 2 631443325 670623435025852 903 NB :=
  (chkN_sound [] sk_nil 2 631443325 670623435025852 903 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 2 635648275 675084344793208 909 NB :=
  (chkN_sound [] sk_nil 2 635648275 675084344793208 909 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 2 639853225 679545254560564 915 NB :=
  (chkN_sound [] sk_nil 2 639853225 679545254560564 915 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 2 656673025 697388893629988 939 NB :=
  (chkN_sound [] sk_nil 2 656673025 697388893629988 939 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 2 660877975 701849803397344 945 NB :=
  (chkN_sound [] sk_nil 2 660877975 701849803397344 945 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 2 677697775 719693442466768 969 NB :=
  (chkN_sound [] sk_nil 2 677697775 719693442466768 969 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 2 694517575 737537081536192 993 NB :=
  (chkN_sound [] sk_nil 2 694517575 737537081536192 993 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 2 698722525 741997991303548 999 NB :=
  (chkN_sound [] sk_nil 2 698722525 741997991303548 999 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 702927475 746458901070904 1005 NB :=
  (chkN_sound [] sk_nil 2 702927475 746458901070904 1005 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 2 715542325 759841630372972 1023 NB :=
  (chkN_sound [] sk_nil 2 715542325 759841630372972 1023 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 2 719747275 764302540140328 1029 NB :=
  (chkN_sound [] sk_nil 2 719747275 764302540140328 1029 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 2 723952225 768763449907684 1035 NB :=
  (chkN_sound [] sk_nil 2 723952225 768763449907684 1035 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 2 736567075 782146179209752 1053 NB :=
  (chkN_sound [] sk_nil 2 736567075 782146179209752 1053 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 744976975 791067998744464 1065 NB :=
  (chkN_sound [] sk_nil 2 744976975 791067998744464 1065 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 757591825 804450728046532 1083 NB :=
  (chkN_sound [] sk_nil 2 757591825 804450728046532 1083 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 2 761796775 808911637813888 1089 NB :=
  (chkN_sound [] sk_nil 2 761796775 808911637813888 1089 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 2 766001725 813372547581244 1095 NB :=
  (chkN_sound [] sk_nil 2 766001725 813372547581244 1095 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 2 778616575 826755276883312 1113 NB :=
  (chkN_sound [] sk_nil 2 778616575 826755276883312 1113 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 2 787026475 835677096418024 1125 NB :=
  (chkN_sound [] sk_nil 2 787026475 835677096418024 1125 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 2 820666075 871364374556872 1173 NB :=
  (chkN_sound [] sk_nil 2 820666075 871364374556872 1173 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 2 845895775 898129833161008 1209 NB :=
  (chkN_sound [] sk_nil 2 845895775 898129833161008 1209 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 850100725 902590742928364 1215 NB :=
  (chkN_sound [] sk_nil 2 850100725 902590742928364 1215 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 2 862715575 915973472230432 1233 NB :=
  (chkN_sound [] sk_nil 2 862715575 915973472230432 1233 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 2 866920525 920434381997788 1239 NB :=
  (chkN_sound [] sk_nil 2 866920525 920434381997788 1239 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 2 929994775 987348028508128 1329 NB :=
  (chkN_sound [] sk_nil 2 929994775 987348028508128 1329 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 3 700825 743484961226 99 NB :=
  (good_split (chkN_sound [(2, 379146325, 402968848984492, 543), (2, 383351275, 407429758751848, 549), (2, 400171075, 425273397821272, 573), (2, 408580975, 434195217355984, 585), (2, 421195825, 447577946658052, 603), (2, 425400775, 452038856425408, 609), (2, 429605725, 456499766192764, 615), (2, 442220575, 469882495494832, 633), (2, 450630475, 478804315029544, 645), (2, 463245325, 492187044331612, 663)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 sk_nil)))))))))) 3 700825 743484961226 99 663 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 467450275, 496647954098968, 669), (2, 471655225, 501108863866324, 675), (2, 484270075, 514491593168392, 693), (2, 488475025, 518952502935748, 699), (2, 492679975, 523413412703104, 705), (2, 509499775, 541257051772528, 729), (2, 513704725, 545717961539884, 735), (2, 526319575, 559100690841952, 753), (2, 530524525, 563561600609308, 759), (2, 547344325, 581405239678732, 783)] (sk_cons near10 (sk_cons near11 (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 sk_nil)))))))))) 3 700825 743484961226 663 783 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 551549275, 585866149446088, 789), (2, 555754225, 590327059213444, 795), (2, 568369075, 603709788515512, 813), (2, 572574025, 608170698282868, 819), (2, 576778975, 612631608050224, 825), (2, 589393825, 626014337352292, 843), (2, 597803725, 634936156887004, 855), (2, 610418575, 648318886189072, 873), (2, 614623525, 652779795956428, 879), (2, 618828475, 657240705723784, 885)] (sk_cons near20 (sk_cons near21 (sk_cons near22 (sk_cons near23 (sk_cons near24 (sk_cons near25 (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 sk_nil)))))))))) 3 700825 743484961226 783 885 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 631443325, 670623435025852, 903), (2, 635648275, 675084344793208, 909), (2, 639853225, 679545254560564, 915), (2, 656673025, 697388893629988, 939), (2, 660877975, 701849803397344, 945), (2, 677697775, 719693442466768, 969), (2, 694517575, 737537081536192, 993), (2, 698722525, 741997991303548, 999), (2, 702927475, 746458901070904, 1005), (2, 715542325, 759841630372972, 1023)] (sk_cons near30 (sk_cons near31 (sk_cons near32 (sk_cons near33 (sk_cons near34 (sk_cons near35 (sk_cons near36 (sk_cons near37 (sk_cons near38 (sk_cons near39 sk_nil)))))))))) 3 700825 743484961226 885 1023 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 719747275, 764302540140328, 1029), (2, 723952225, 768763449907684, 1035), (2, 736567075, 782146179209752, 1053), (2, 744976975, 791067998744464, 1065), (2, 757591825, 804450728046532, 1083), (2, 761796775, 808911637813888, 1089), (2, 766001725, 813372547581244, 1095), (2, 778616575, 826755276883312, 1113), (2, 787026475, 835677096418024, 1125), (2, 820666075, 871364374556872, 1173)] (sk_cons near40 (sk_cons near41 (sk_cons near42 (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 (sk_cons near47 (sk_cons near48 (sk_cons near49 sk_nil)))))))))) 3 700825 743484961226 1023 1173 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 845895775, 898129833161008, 1209), (2, 850100725, 902590742928364, 1215), (2, 862715575, 915973472230432, 1233), (2, 866920525, 920434381997788, 1239)] (sk_cons near50 (sk_cons near51 (sk_cons near52 (sk_cons near53 sk_nil)))) 3 700825 743484961226 1173 1261 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 929994775, 987348028508128, 1329)] (sk_cons near54 sk_nil) 3 700825 743484961226 1261 1347 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 700825 743484961226 1347 NB (by decide +kernel) rfl (by decide)))))))))

private theorem near56 : Good 2 313297675 332959877329456 423 NB :=
  (good_split (chkN_sound [] sk_nil 2 313297675 332959877329456 423 2143 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 313297675 332959877329456 2143 NB (by decide +kernel) rfl (by decide)))

private theorem near57 : Good 2 322227775 342427930713232 435 NB :=
  (good_split (chkN_sound [] sk_nil 2 322227775 342427930713232 435 2155 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 322227775 342427930713232 2155 NB (by decide +kernel) rfl (by decide)))

private theorem near58 : Good 2 335622925 356630010788896 453 NB :=
  (good_split (chkN_sound [] sk_nil 2 335622925 356630010788896 453 2173 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 335622925 356630010788896 2173 NB (by decide +kernel) rfl (by decide)))

private theorem near59 : Good 2 340087975 361364037480784 459 NB :=
  (good_split (chkN_sound [] sk_nil 2 340087975 361364037480784 459 2179 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 340087975 361364037480784 2179 NB (by decide +kernel) rfl (by decide)))

private theorem near60 : Good 2 344553025 366098064172672 465 NB :=
  (good_split (chkN_sound [] sk_nil 2 344553025 366098064172672 465 2185 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 344553025 366098064172672 2185 NB (by decide +kernel) rfl (by decide)))

private theorem near61 : Good 2 357948175 380300144248336 483 NB :=
  (good_split (chkN_sound [] sk_nil 2 357948175 380300144248336 483 2203 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 357948175 380300144248336 2203 NB (by decide +kernel) rfl (by decide)))

private theorem near62 : Good 2 362413225 385034170940224 489 NB :=
  (good_split (chkN_sound [] sk_nil 2 362413225 385034170940224 489 2209 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 362413225 385034170940224 2209 NB (by decide +kernel) rfl (by decide)))

private theorem near63 : Good 2 366878275 389768197632112 495 NB :=
  (good_split (chkN_sound [] sk_nil 2 366878275 389768197632112 495 2191 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 366878275 389768197632112 2191 NB (by decide +kernel) rfl (by decide)))

private theorem near64 : Good 2 384738475 408704304399664 519 NB :=
  (good_split (chkN_sound [] sk_nil 2 384738475 408704304399664 519 2019 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 384738475 408704304399664 2019 NB (by decide +kernel) rfl (by decide)))

private theorem near65 : Good 2 389203525 413438331091552 525 NB :=
  (good_split (chkN_sound [] sk_nil 2 389203525 413438331091552 525 1993 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 389203525 413438331091552 1993 NB (by decide +kernel) rfl (by decide)))

private theorem near66 : Good 2 402598675 427640411167216 543 NB :=
  (good_split (chkN_sound [] sk_nil 2 402598675 427640411167216 543 1915 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 402598675 427640411167216 1915 NB (by decide +kernel) rfl (by decide)))

private theorem near67 : Good 2 407063725 432374437859104 549 NB :=
  (good_split (chkN_sound [] sk_nil 2 407063725 432374437859104 549 1885 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 407063725 432374437859104 1885 NB (by decide +kernel) rfl (by decide)))

private theorem near68 : Good 2 424923925 451310544626656 573 NB :=
  (good_split (chkN_sound [] sk_nil 2 424923925 451310544626656 573 1833 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 424923925 451310544626656 1833 NB (by decide +kernel) rfl (by decide)))

private theorem near69 : Good 2 433854025 460778598010432 585 NB :=
  (good_split (chkN_sound [] sk_nil 2 433854025 460778598010432 585 1813 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 433854025 460778598010432 1813 NB (by decide +kernel) rfl (by decide)))

private theorem near70 : Good 2 447249175 474980678086096 603 NB :=
  (good_split (chkN_sound [] sk_nil 2 447249175 474980678086096 603 1779 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 447249175 474980678086096 1779 NB (by decide +kernel) rfl (by decide)))

private theorem near71 : Good 2 451714225 479714704777984 609 NB :=
  (good_split (chkN_sound [] sk_nil 2 451714225 479714704777984 609 1765 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 451714225 479714704777984 1765 NB (by decide +kernel) rfl (by decide)))

private theorem near72 : Good 2 456179275 484448731469872 615 NB :=
  (good_split (chkN_sound [] sk_nil 2 456179275 484448731469872 615 1749 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 456179275 484448731469872 1749 NB (by decide +kernel) rfl (by decide)))

private theorem near73 : Good 2 469574425 498650811545536 633 NB :=
  (good_split (chkN_sound [] sk_nil 2 469574425 498650811545536 633 1749 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 469574425 498650811545536 1749 NB (by decide +kernel) rfl (by decide)))

private theorem near74 : Good 2 478504525 508118864929312 645 NB :=
  (good_split (chkN_sound [] sk_nil 2 478504525 508118864929312 645 1743 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 478504525 508118864929312 1743 NB (by decide +kernel) rfl (by decide)))

private theorem near75 : Good 2 491899675 522320945004976 663 NB :=
  (good_split (chkN_sound [] sk_nil 2 491899675 522320945004976 663 1719 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 491899675 522320945004976 1719 NB (by decide +kernel) rfl (by decide)))

private theorem near76 : Good 2 496364725 527054971696864 669 NB :=
  (good_split (chkN_sound [] sk_nil 2 496364725 527054971696864 669 1725 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 496364725 527054971696864 1725 NB (by decide +kernel) rfl (by decide)))

private theorem near77 : Good 2 500829775 531788998388752 675 NB :=
  (good_split (chkN_sound [] sk_nil 2 500829775 531788998388752 675 1699 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 500829775 531788998388752 1699 NB (by decide +kernel) rfl (by decide)))

private theorem near78 : Good 2 514224925 545991078464416 693 NB :=
  (good_split (chkN_sound [] sk_nil 2 514224925 545991078464416 693 1705 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 514224925 545991078464416 1705 NB (by decide +kernel) rfl (by decide)))

private theorem near79 : Good 2 518689975 550725105156304 699 NB :=
  (good_split (chkN_sound [] sk_nil 2 518689975 550725105156304 699 1699 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 518689975 550725105156304 1699 NB (by decide +kernel) rfl (by decide)))

private theorem near80 : Good 2 523155025 555459131848192 705 NB :=
  (good_split (chkN_sound [] sk_nil 2 523155025 555459131848192 705 1717 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 523155025 555459131848192 1717 NB (by decide +kernel) rfl (by decide)))

private theorem near81 : Good 2 541015225 574395238615744 729 NB :=
  (good_split (chkN_sound [] sk_nil 2 541015225 574395238615744 729 1693 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 541015225 574395238615744 1693 NB (by decide +kernel) rfl (by decide)))

private theorem near82 : Good 2 545480275 579129265307632 735 NB :=
  (good_split (chkN_sound [] sk_nil 2 545480275 579129265307632 735 1687 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 545480275 579129265307632 1687 NB (by decide +kernel) rfl (by decide)))

private theorem near83 : Good 2 558875425 593331345383296 753 NB :=
  (good_split (chkN_sound [] sk_nil 2 558875425 593331345383296 753 1695 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 558875425 593331345383296 1695 NB (by decide +kernel) rfl (by decide)))

private theorem near84 : Good 2 563340475 598065372075184 759 NB :=
  (good_split (chkN_sound [] sk_nil 2 563340475 598065372075184 759 1687 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 563340475 598065372075184 1687 NB (by decide +kernel) rfl (by decide)))

private theorem near85 : Good 2 581200675 617001478842736 783 NB :=
  (chkN_sound [] sk_nil 2 581200675 617001478842736 783 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 585665725 621735505534624 789 NB :=
  (chkN_sound [] sk_nil 2 585665725 621735505534624 789 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 590130775 626469532226512 795 NB :=
  (chkN_sound [] sk_nil 2 590130775 626469532226512 795 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 2 603525925 640671612302176 813 NB :=
  (chkN_sound [] sk_nil 2 603525925 640671612302176 813 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 607990975 645405638994064 819 NB :=
  (chkN_sound [] sk_nil 2 607990975 645405638994064 819 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 2 625851175 664341745761616 843 NB :=
  (chkN_sound [] sk_nil 2 625851175 664341745761616 843 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 2 634781275 673809799145392 855 NB :=
  (chkN_sound [] sk_nil 2 634781275 673809799145392 855 NB (by decide +kernel) rfl (by decide))

private theorem near92 : Good 2 648176425 688011879221056 873 NB :=
  (chkN_sound [] sk_nil 2 648176425 688011879221056 873 NB (by decide +kernel) rfl (by decide))

private theorem near93 : Good 2 652641475 692745905912944 879 NB :=
  (chkN_sound [] sk_nil 2 652641475 692745905912944 879 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 2 657106525 697479932604832 885 NB :=
  (chkN_sound [] sk_nil 2 657106525 697479932604832 885 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 2 670501675 711682012680496 903 NB :=
  (chkN_sound [] sk_nil 2 670501675 711682012680496 903 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 2 674966725 716416039372384 909 NB :=
  (chkN_sound [] sk_nil 2 674966725 716416039372384 909 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 2 679431775 721150066064272 915 NB :=
  (chkN_sound [] sk_nil 2 679431775 721150066064272 915 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 2 697291975 740086172831824 939 NB :=
  (chkN_sound [] sk_nil 2 697291975 740086172831824 939 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 2 746407525 792160466442592 1005 NB :=
  (chkN_sound [] sk_nil 2 746407525 792160466442592 1005 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 2 759802675 806362546518256 1023 NB :=
  (chkN_sound [] sk_nil 2 759802675 806362546518256 1023 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 2 764267725 811096573210144 1029 NB :=
  (chkN_sound [] sk_nil 2 764267725 811096573210144 1029 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 2 768732775 815830599902032 1035 NB :=
  (chkN_sound [] sk_nil 2 768732775 815830599902032 1035 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 2 782127925 830032679977696 1053 NB :=
  (chkN_sound [] sk_nil 2 782127925 830032679977696 1053 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 2 791058025 839500733361472 1065 NB :=
  (chkN_sound [] sk_nil 2 791058025 839500733361472 1065 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 2 804453175 853702813437136 1083 NB :=
  (chkN_sound [] sk_nil 2 804453175 853702813437136 1083 NB (by decide +kernel) rfl (by decide))

private theorem near106 : Good 2 808918225 858436840129024 1089 NB :=
  (chkN_sound [] sk_nil 2 808918225 858436840129024 1089 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 2 813383275 863170866820912 1095 NB :=
  (chkN_sound [] sk_nil 2 813383275 863170866820912 1095 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 2 826778425 877372946896576 1113 NB :=
  (chkN_sound [] sk_nil 2 826778425 877372946896576 1113 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 3 744175 789004448648 105 NB :=
  (good_split (chkN_sound [(2, 313297675, 332959877329456, 423), (2, 322227775, 342427930713232, 435), (2, 335622925, 356630010788896, 453), (2, 340087975, 361364037480784, 459), (2, 344553025, 366098064172672, 465), (2, 357948175, 380300144248336, 483), (2, 362413225, 385034170940224, 489), (2, 366878275, 389768197632112, 495), (2, 384738475, 408704304399664, 519), (2, 389203525, 413438331091552, 525)] (sk_cons near56 (sk_cons near57 (sk_cons near58 (sk_cons near59 (sk_cons near60 (sk_cons near61 (sk_cons near62 (sk_cons near63 (sk_cons near64 (sk_cons near65 sk_nil)))))))))) 3 744175 789004448648 105 525 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 402598675, 427640411167216, 543), (2, 407063725, 432374437859104, 549), (2, 424923925, 451310544626656, 573), (2, 433854025, 460778598010432, 585), (2, 447249175, 474980678086096, 603), (2, 451714225, 479714704777984, 609), (2, 456179275, 484448731469872, 615), (2, 469574425, 498650811545536, 633), (2, 478504525, 508118864929312, 645), (2, 491899675, 522320945004976, 663)] (sk_cons near66 (sk_cons near67 (sk_cons near68 (sk_cons near69 (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 (sk_cons near74 (sk_cons near75 sk_nil)))))))))) 3 744175 789004448648 525 663 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 496364725, 527054971696864, 669), (2, 500829775, 531788998388752, 675), (2, 514224925, 545991078464416, 693), (2, 518689975, 550725105156304, 699), (2, 523155025, 555459131848192, 705), (2, 541015225, 574395238615744, 729), (2, 545480275, 579129265307632, 735), (2, 558875425, 593331345383296, 753), (2, 563340475, 598065372075184, 759), (2, 581200675, 617001478842736, 783)] (sk_cons near76 (sk_cons near77 (sk_cons near78 (sk_cons near79 (sk_cons near80 (sk_cons near81 (sk_cons near82 (sk_cons near83 (sk_cons near84 (sk_cons near85 sk_nil)))))))))) 3 744175 789004448648 663 783 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 585665725, 621735505534624, 789), (2, 590130775, 626469532226512, 795), (2, 603525925, 640671612302176, 813), (2, 607990975, 645405638994064, 819), (2, 625851175, 664341745761616, 843), (2, 634781275, 673809799145392, 855), (2, 648176425, 688011879221056, 873), (2, 652641475, 692745905912944, 879), (2, 657106525, 697479932604832, 885), (2, 670501675, 711682012680496, 903)] (sk_cons near86 (sk_cons near87 (sk_cons near88 (sk_cons near89 (sk_cons near90 (sk_cons near91 (sk_cons near92 (sk_cons near93 (sk_cons near94 (sk_cons near95 sk_nil)))))))))) 3 744175 789004448648 783 903 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 674966725, 716416039372384, 909), (2, 679431775, 721150066064272, 915), (2, 697291975, 740086172831824, 939)] (sk_cons near96 (sk_cons near97 (sk_cons near98 sk_nil))) 3 744175 789004448648 903 979 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 746407525, 792160466442592, 1005), (2, 759802675, 806362546518256, 1023), (2, 764267725, 811096573210144, 1029), (2, 768732775, 815830599902032, 1035), (2, 782127925, 830032679977696, 1053), (2, 791058025, 839500733361472, 1065), (2, 804453175, 853702813437136, 1083), (2, 808918225, 858436840129024, 1089), (2, 813383275, 863170866820912, 1095), (2, 826778425, 877372946896576, 1113)] (sk_cons near99 (sk_cons near100 (sk_cons near101 (sk_cons near102 (sk_cons near103 (sk_cons near104 (sk_cons near105 (sk_cons near106 (sk_cons near107 (sk_cons near108 sk_nil)))))))))) 3 744175 789004448648 979 1113 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 744175 789004448648 1113 NB (by decide +kernel) rfl (by decide))))))))

private theorem near110 : Good 2 236914975 251753111768608 273 NB :=
  (good_split (chkN_sound [] sk_nil 2 236914975 251753111768608 273 1993 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 236914975 251753111768608 1993 NB (by decide +kernel) rfl (by decide)))

private theorem near111 : Good 2 242160325 257306489234092 279 NB :=
  (good_split (chkN_sound [] sk_nil 2 242160325 257306489234092 279 1999 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 242160325 257306489234092 1999 NB (by decide +kernel) rfl (by decide)))

private theorem near112 : Good 2 247405675 262859866699576 285 NB :=
  (good_split (chkN_sound [] sk_nil 2 247405675 262859866699576 285 2005 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 247405675 262859866699576 2005 NB (by decide +kernel) rfl (by decide)))

private theorem near113 : Good 2 273632425 290626754026996 315 NB :=
  (good_split (chkN_sound [] sk_nil 2 273632425 290626754026996 315 1711 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 273632425 290626754026996 1711 2591 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 273632425 290626754026996 2591 NB (by decide +kernel) rfl (by decide))))

private theorem near114 : Good 2 289368475 307286886423448 333 NB :=
  (good_split (chkN_sound [] sk_nil 2 289368475 307286886423448 333 1593 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 289368475 307286886423448 1593 NB (by decide +kernel) rfl (by decide)))

private theorem near115 : Good 2 294613825 312840263888932 339 NB :=
  (good_split (chkN_sound [] sk_nil 2 294613825 312840263888932 339 1555 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 294613825 312840263888932 1555 NB (by decide +kernel) rfl (by decide)))

private theorem near116 : Good 2 315595225 335053773750868 363 NB :=
  (good_split (chkN_sound [] sk_nil 2 315595225 335053773750868 363 1495 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 315595225 335053773750868 1495 NB (by decide +kernel) rfl (by decide)))

private theorem near117 : Good 2 320840575 340607151216352 369 NB :=
  (good_split (chkN_sound [] sk_nil 2 320840575 340607151216352 369 1501 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 320840575 340607151216352 1501 NB (by decide +kernel) rfl (by decide)))

private theorem near118 : Good 2 341821975 362820661078288 393 NB :=
  (good_split (chkN_sound [] sk_nil 2 341821975 362820661078288 393 1449 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 341821975 362820661078288 1449 NB (by decide +kernel) rfl (by decide)))

private theorem near119 : Good 2 347067325 368374038543772 399 NB :=
  (chkN_sound [] sk_nil 2 347067325 368374038543772 399 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 2 368048725 390587548405708 423 NB :=
  (chkN_sound [] sk_nil 2 368048725 390587548405708 423 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 2 378539425 401694303336676 435 NB :=
  (chkN_sound [] sk_nil 2 378539425 401694303336676 435 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 2 394275475 418354435733128 453 NB :=
  (chkN_sound [] sk_nil 2 394275475 418354435733128 453 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 399520825 423907813198612 459 NB :=
  (chkN_sound [] sk_nil 2 399520825 423907813198612 459 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 404766175 429461190664096 465 NB :=
  (chkN_sound [] sk_nil 2 404766175 429461190664096 465 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 2 420502225 446121323060548 483 NB :=
  (chkN_sound [] sk_nil 2 420502225 446121323060548 483 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 2 425747575 451674700526032 489 NB :=
  (chkN_sound [] sk_nil 2 425747575 451674700526032 489 NB (by decide +kernel) rfl (by decide))

private theorem near127 : Good 2 430992925 457228077991516 495 NB :=
  (chkN_sound [] sk_nil 2 430992925 457228077991516 495 NB (by decide +kernel) rfl (by decide))

private theorem near128 : Good 2 451974325 479441587853452 519 NB :=
  (chkN_sound [] sk_nil 2 451974325 479441587853452 519 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 2 457219675 484994965318936 525 NB :=
  (chkN_sound [] sk_nil 2 457219675 484994965318936 525 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 2 499182475 529421985042808 573 NB :=
  (chkN_sound [] sk_nil 2 499182475 529421985042808 573 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 509673175 540528739973776 585 NB :=
  (chkN_sound [] sk_nil 2 509673175 540528739973776 585 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 2 525409225 557188872370228 603 NB :=
  (chkN_sound [] sk_nil 2 525409225 557188872370228 603 NB (by decide +kernel) rfl (by decide))

private theorem near133 : Good 2 530654575 562742249835712 609 NB :=
  (chkN_sound [] sk_nil 2 530654575 562742249835712 609 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 2 535899925 568295627301196 615 NB :=
  (chkN_sound [] sk_nil 2 535899925 568295627301196 615 NB (by decide +kernel) rfl (by decide))

private theorem near135 : Good 2 551635975 584955759697648 633 NB :=
  (chkN_sound [] sk_nil 2 551635975 584955759697648 633 NB (by decide +kernel) rfl (by decide))

private theorem near136 : Good 2 609334825 646042911817972 699 NB :=
  (chkN_sound [] sk_nil 2 609334825 646042911817972 699 NB (by decide +kernel) rfl (by decide))

private theorem near137 : Good 2 614580175 651596289283456 705 NB :=
  (chkN_sound [] sk_nil 2 614580175 651596289283456 705 NB (by decide +kernel) rfl (by decide))

private theorem near138 : Good 2 640806925 679363176610876 735 NB :=
  (chkN_sound [] sk_nil 2 640806925 679363176610876 735 NB (by decide +kernel) rfl (by decide))

private theorem near139 : Good 3 874225 925562910914 123 NB :=
  (good_split (chkN_sound [(2, 236914975, 251753111768608, 273), (2, 242160325, 257306489234092, 279), (2, 247405675, 262859866699576, 285), (2, 273632425, 290626754026996, 315), (2, 289368475, 307286886423448, 333), (2, 294613825, 312840263888932, 339), (2, 315595225, 335053773750868, 363), (2, 320840575, 340607151216352, 369), (2, 341821975, 362820661078288, 393), (2, 347067325, 368374038543772, 399)] (sk_cons near110 (sk_cons near111 (sk_cons near112 (sk_cons near113 (sk_cons near114 (sk_cons near115 (sk_cons near116 (sk_cons near117 (sk_cons near118 (sk_cons near119 sk_nil)))))))))) 3 874225 925562910914 123 399 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 368048725, 390587548405708, 423), (2, 378539425, 401694303336676, 435), (2, 394275475, 418354435733128, 453), (2, 399520825, 423907813198612, 459), (2, 404766175, 429461190664096, 465), (2, 420502225, 446121323060548, 483), (2, 425747575, 451674700526032, 489), (2, 430992925, 457228077991516, 495), (2, 451974325, 479441587853452, 519), (2, 457219675, 484994965318936, 525)] (sk_cons near120 (sk_cons near121 (sk_cons near122 (sk_cons near123 (sk_cons near124 (sk_cons near125 (sk_cons near126 (sk_cons near127 (sk_cons near128 (sk_cons near129 sk_nil)))))))))) 3 874225 925562910914 399 525 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 499182475, 529421985042808, 573), (2, 509673175, 540528739973776, 585), (2, 525409225, 557188872370228, 603), (2, 530654575, 562742249835712, 609), (2, 535899925, 568295627301196, 615), (2, 551635975, 584955759697648, 633)] (sk_cons near130 (sk_cons near131 (sk_cons near132 (sk_cons near133 (sk_cons near134 (sk_cons near135 sk_nil)))))) 3 874225 925562910914 525 633 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 609334825, 646042911817972, 699), (2, 614580175, 651596289283456, 705), (2, 640806925, 679363176610876, 735)] (sk_cons near136 (sk_cons near137 (sk_cons near138 sk_nil))) 3 874225 925562910914 633 743 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 874225 925562910914 743 NB (by decide +kernel) rfl (by decide))))))

private theorem near140 : Good 2 221135575 235001940397312 243 NB :=
  (good_split (chkN_sound [] sk_nil 2 221135575 235001940397312 243 1963 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 221135575 235001940397312 1963 NB (by decide +kernel) rfl (by decide)))

private theorem near141 : Good 2 226641025 240828434787328 249 NB :=
  (good_split (chkN_sound [] sk_nil 2 226641025 240828434787328 249 1969 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 226641025 240828434787328 1969 NB (by decide +kernel) rfl (by decide)))

private theorem near142 : Good 2 248662825 264134412347392 273 NB :=
  (good_split (chkN_sound [] sk_nil 2 248662825 264134412347392 273 1809 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 248662825 264134412347392 1809 2709 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 248662825 264134412347392 2709 NB (by decide +kernel) rfl (by decide))))

private theorem near143 : Good 2 254168275 269960906737408 279 NB :=
  (good_split (chkN_sound [] sk_nil 2 254168275 269960906737408 279 1711 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 254168275 269960906737408 1711 2589 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 254168275 269960906737408 2589 NB (by decide +kernel) rfl (by decide))))

private theorem near144 : Good 2 259673725 275787401127424 285 NB :=
  (good_split (chkN_sound [] sk_nil 2 259673725 275787401127424 285 1653 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 259673725 275787401127424 1653 2533 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 259673725 275787401127424 2533 NB (by decide +kernel) rfl (by decide))))

private theorem near145 : Good 2 287200975 304919873077504 315 NB :=
  (good_split (chkN_sound [] sk_nil 2 287200975 304919873077504 315 1473 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 287200975 304919873077504 1473 NB (by decide +kernel) rfl (by decide)))

private theorem near146 : Good 2 303717325 322399356247552 333 NB :=
  (good_split (chkN_sound [] sk_nil 2 303717325 322399356247552 333 1429 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 303717325 322399356247552 1429 NB (by decide +kernel) rfl (by decide)))

private theorem near147 : Good 2 309222775 328225850637568 339 NB :=
  (good_split (chkN_sound [] sk_nil 2 309222775 328225850637568 339 1413 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 309222775 328225850637568 1413 NB (by decide +kernel) rfl (by decide)))

private theorem near148 : Good 2 331244575 351531828197632 363 NB :=
  (chkN_sound [] sk_nil 2 331244575 351531828197632 363 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 336750025 357358322587648 369 NB :=
  (chkN_sound [] sk_nil 2 336750025 357358322587648 369 NB (by decide +kernel) rfl (by decide))

private theorem near150 : Good 2 342255475 363184816977664 375 NB :=
  (chkN_sound [] sk_nil 2 342255475 363184816977664 375 NB (by decide +kernel) rfl (by decide))

private theorem near151 : Good 2 358771825 380664300147712 393 NB :=
  (chkN_sound [] sk_nil 2 358771825 380664300147712 393 NB (by decide +kernel) rfl (by decide))

private theorem near152 : Good 2 364277275 386490794537728 399 NB :=
  (chkN_sound [] sk_nil 2 364277275 386490794537728 399 NB (by decide +kernel) rfl (by decide))

private theorem near153 : Good 2 386299075 409796772097792 423 NB :=
  (chkN_sound [] sk_nil 2 386299075 409796772097792 423 NB (by decide +kernel) rfl (by decide))

private theorem near154 : Good 2 397309975 421449760877824 435 NB :=
  (chkN_sound [] sk_nil 2 397309975 421449760877824 435 NB (by decide +kernel) rfl (by decide))

private theorem near155 : Good 2 413826325 438929244047872 453 NB :=
  (chkN_sound [] sk_nil 2 413826325 438929244047872 453 NB (by decide +kernel) rfl (by decide))

private theorem near156 : Good 2 419331775 444755738437888 459 NB :=
  (chkN_sound [] sk_nil 2 419331775 444755738437888 459 NB (by decide +kernel) rfl (by decide))

private theorem near157 : Good 2 424837225 450582232827904 465 NB :=
  (chkN_sound [] sk_nil 2 424837225 450582232827904 465 NB (by decide +kernel) rfl (by decide))

private theorem near158 : Good 2 452364475 479714704777984 495 NB :=
  (chkN_sound [] sk_nil 2 452364475 479714704777984 495 NB (by decide +kernel) rfl (by decide))

private theorem near159 : Good 2 496408075 526326659898112 543 NB :=
  (chkN_sound [] sk_nil 2 496408075 526326659898112 543 NB (by decide +kernel) rfl (by decide))

private theorem near160 : Good 2 501913525 532153154288128 549 NB :=
  (chkN_sound [] sk_nil 2 501913525 532153154288128 549 NB (by decide +kernel) rfl (by decide))

private theorem near161 : Good 2 534946225 567112120628224 585 NB :=
  (chkN_sound [] sk_nil 2 534946225 567112120628224 585 NB (by decide +kernel) rfl (by decide))

private theorem near162 : Good 3 917575 971082398336 129 NB :=
  (good_split (chkN_sound [(2, 221135575, 235001940397312, 243), (2, 226641025, 240828434787328, 249), (2, 248662825, 264134412347392, 273), (2, 254168275, 269960906737408, 279), (2, 259673725, 275787401127424, 285), (2, 287200975, 304919873077504, 315), (2, 303717325, 322399356247552, 333), (2, 309222775, 328225850637568, 339), (2, 331244575, 351531828197632, 363), (2, 336750025, 357358322587648, 369)] (sk_cons near140 (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 (sk_cons near145 (sk_cons near146 (sk_cons near147 (sk_cons near148 (sk_cons near149 sk_nil)))))))))) 3 917575 971082398336 129 369 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 342255475, 363184816977664, 375), (2, 358771825, 380664300147712, 393), (2, 364277275, 386490794537728, 399), (2, 386299075, 409796772097792, 423), (2, 397309975, 421449760877824, 435), (2, 413826325, 438929244047872, 453), (2, 419331775, 444755738437888, 459), (2, 424837225, 450582232827904, 465), (2, 452364475, 479714704777984, 495)] (sk_cons near150 (sk_cons near151 (sk_cons near152 (sk_cons near153 (sk_cons near154 (sk_cons near155 (sk_cons near156 (sk_cons near157 (sk_cons near158 sk_nil))))))))) 3 917575 971082398336 369 505 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 496408075, 526326659898112, 543), (2, 501913525, 532153154288128, 549), (2, 534946225, 567112120628224, 585)] (sk_cons near159 (sk_cons near160 (sk_cons near161 sk_nil))) 3 917575 971082398336 505 589 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 917575 971082398336 589 NB (by decide +kernel) rfl (by decide)))))

private theorem near163 : Good 3 160402225 169567677228187 151 NB :=
  (chkN_sound [] sk_nil 3 160402225 169567677228187 151 NB (by decide +kernel) rfl (by decide))

private theorem near164 : Good 2 197466475 209875183340368 183 NB :=
  (good_split (chkN_sound [] sk_nil 2 197466475 209875183340368 183 1903 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 197466475 209875183340368 1903 NB (by decide +kernel) rfl (by decide)))

private theorem near165 : Good 2 204012325 216794145428512 189 NB :=
  (good_split (chkN_sound [] sk_nil 2 204012325 216794145428512 189 1909 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 204012325 216794145428512 1909 NB (by decide +kernel) rfl (by decide)))

private theorem near166 : Good 2 210558175 223713107516656 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 210558175 223713107516656 195 1915 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 210558175 223713107516656 1915 NB (by decide +kernel) rfl (by decide)))

private theorem near167 : Good 2 230195725 244469993781088 213 NB :=
  (good_split (chkN_sound [] sk_nil 2 230195725 244469993781088 213 1585 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 230195725 244469993781088 1585 NB (by decide +kernel) rfl (by decide)))

private theorem near168 : Good 2 243287425 258307917957376 225 NB :=
  (good_split (chkN_sound [] sk_nil 2 243287425 258307917957376 225 1453 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 243287425 258307917957376 1453 NB (by decide +kernel) rfl (by decide)))

private theorem near169 : Good 2 262924975 279064804221808 243 NB :=
  (good_split (chkN_sound [] sk_nil 2 262924975 279064804221808 243 1363 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 262924975 279064804221808 1363 NB (by decide +kernel) rfl (by decide)))

private theorem near170 : Good 2 269470825 285983766309952 249 NB :=
  (chkN_sound [] sk_nil 2 269470825 285983766309952 249 NB (by decide +kernel) rfl (by decide))

private theorem near171 : Good 2 276016675 292902728398096 255 NB :=
  (chkN_sound [] sk_nil 2 276016675 292902728398096 255 NB (by decide +kernel) rfl (by decide))

private theorem near172 : Good 2 295654225 313659614662528 273 NB :=
  (chkN_sound [] sk_nil 2 295654225 313659614662528 273 NB (by decide +kernel) rfl (by decide))

private theorem near173 : Good 2 302200075 320578576750672 279 NB :=
  (chkN_sound [] sk_nil 2 302200075 320578576750672 279 NB (by decide +kernel) rfl (by decide))

private theorem near174 : Good 2 308745925 327497538838816 285 NB :=
  (chkN_sound [] sk_nil 2 308745925 327497538838816 285 NB (by decide +kernel) rfl (by decide))

private theorem near175 : Good 2 341475175 362092349279536 315 NB :=
  (chkN_sound [] sk_nil 2 341475175 362092349279536 315 NB (by decide +kernel) rfl (by decide))

private theorem near176 : Good 2 393841975 417444045984688 363 NB :=
  (chkN_sound [] sk_nil 2 393841975 417444045984688 363 NB (by decide +kernel) rfl (by decide))

private theorem near177 : Good 2 400387825 424363008072832 369 NB :=
  (chkN_sound [] sk_nil 2 400387825 424363008072832 369 NB (by decide +kernel) rfl (by decide))

private theorem near178 : Good 2 459300475 486633666866128 423 NB :=
  (chkN_sound [] sk_nil 2 459300475 486633666866128 423 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 2 472392175 500471591042416 435 NB :=
  (chkN_sound [] sk_nil 2 472392175 500471591042416 435 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 2 492029725 521228477306848 453 NB :=
  (chkN_sound [] sk_nil 2 492029725 521228477306848 453 NB (by decide +kernel) rfl (by decide))

private theorem near181 : Good 2 498575575 528147439394992 459 NB :=
  (chkN_sound [] sk_nil 2 498575575 528147439394992 459 NB (by decide +kernel) rfl (by decide))

private theorem near182 : Good 2 505121425 535066401483136 465 NB :=
  (chkN_sound [] sk_nil 2 505121425 535066401483136 465 NB (by decide +kernel) rfl (by decide))

private theorem near183 : Good 2 524758975 555823287747568 483 NB :=
  (chkN_sound [] sk_nil 2 524758975 555823287747568 483 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 2 531304825 562742249835712 489 NB :=
  (chkN_sound [] sk_nil 2 531304825 562742249835712 489 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 3 1090975 1153160348024 153 NB :=
  (good_split (chkN_sound [(2, 197466475, 209875183340368, 183), (2, 204012325, 216794145428512, 189), (2, 210558175, 223713107516656, 195), (2, 230195725, 244469993781088, 213), (2, 243287425, 258307917957376, 225), (2, 262924975, 279064804221808, 243), (2, 269470825, 285983766309952, 249), (2, 276016675, 292902728398096, 255), (2, 295654225, 313659614662528, 273), (2, 302200075, 320578576750672, 279)] (sk_cons near164 (sk_cons near165 (sk_cons near166 (sk_cons near167 (sk_cons near168 (sk_cons near169 (sk_cons near170 (sk_cons near171 (sk_cons near172 (sk_cons near173 sk_nil)))))))))) 3 1090975 1153160348024 153 279 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 308745925, 327497538838816, 285), (2, 341475175, 362092349279536, 315), (2, 393841975, 417444045984688, 363), (2, 400387825, 424363008072832, 369)] (sk_cons near174 (sk_cons near175 (sk_cons near176 (sk_cons near177 sk_nil)))) 3 1090975 1153160348024 279 373 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 459300475, 486633666866128, 423), (2, 472392175, 500471591042416, 435), (2, 492029725, 521228477306848, 453), (2, 498575575, 528147439394992, 459), (2, 505121425, 535066401483136, 465), (2, 524758975, 555823287747568, 483), (2, 531304825, 562742249835712, 489)] (sk_cons near178 (sk_cons near179 (sk_cons near180 (sk_cons near181 (sk_cons near182 (sk_cons near183 (sk_cons near184 sk_nil))))))) 3 1090975 1153160348024 373 489 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1090975 1153160348024 489 NB (by decide +kernel) rfl (by decide)))))

private theorem near186 : Good 2 205312825 218159730051172 183 NB :=
  (good_split (chkN_sound [] sk_nil 2 205312825 218159730051172 183 1903 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 205312825 218159730051172 1903 NB (by decide +kernel) rfl (by decide)))

private theorem near187 : Good 2 212118775 225351809063848 189 NB :=
  (good_split (chkN_sound [] sk_nil 2 212118775 225351809063848 189 1909 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 212118775 225351809063848 1909 2913 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 212118775 225351809063848 2913 NB (by decide +kernel) rfl (by decide))))

private theorem near188 : Good 2 218924725 232543888076524 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 218924725 232543888076524 195 1747 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 218924725 232543888076524 1747 2627 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 218924725 232543888076524 2627 NB (by decide +kernel) rfl (by decide))))

private theorem near189 : Good 2 239342575 254120125114552 213 NB :=
  (good_split (chkN_sound [] sk_nil 2 239342575 254120125114552 213 1449 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 239342575 254120125114552 1449 NB (by decide +kernel) rfl (by decide)))

private theorem near190 : Good 2 252954475 268504283139904 225 NB :=
  (good_split (chkN_sound [] sk_nil 2 252954475 268504283139904 225 1365 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 252954475 268504283139904 1365 NB (by decide +kernel) rfl (by decide)))

private theorem near191 : Good 2 273372325 290080520177932 243 NB :=
  (chkN_sound [] sk_nil 2 273372325 290080520177932 243 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 2 280178275 297272599190608 249 NB :=
  (chkN_sound [] sk_nil 2 280178275 297272599190608 249 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 2 286984225 304464678203284 255 NB :=
  (chkN_sound [] sk_nil 2 286984225 304464678203284 255 NB (by decide +kernel) rfl (by decide))

private theorem near194 : Good 2 307402075 326040915241312 273 NB :=
  (chkN_sound [] sk_nil 2 307402075 326040915241312 273 NB (by decide +kernel) rfl (by decide))

private theorem near195 : Good 2 314208025 333232994253988 279 NB :=
  (chkN_sound [] sk_nil 2 314208025 333232994253988 279 NB (by decide +kernel) rfl (by decide))

private theorem near196 : Good 2 321013975 340425073266664 285 NB :=
  (chkN_sound [] sk_nil 2 321013975 340425073266664 285 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 2 409491325 433922100431452 363 NB :=
  (chkN_sound [] sk_nil 2 409491325 433922100431452 363 NB (by decide +kernel) rfl (by decide))

private theorem near198 : Good 2 416297275 441114179444128 369 NB :=
  (chkN_sound [] sk_nil 2 416297275 441114179444128 369 NB (by decide +kernel) rfl (by decide))

private theorem near199 : Good 2 423103225 448306258456804 375 NB :=
  (chkN_sound [] sk_nil 2 423103225 448306258456804 375 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 2 443521075 469882495494832 393 NB :=
  (chkN_sound [] sk_nil 2 443521075 469882495494832 393 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 2 450327025 477074574507508 399 NB :=
  (chkN_sound [] sk_nil 2 450327025 477074574507508 399 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 2 477550825 505842890558212 423 NB :=
  (chkN_sound [] sk_nil 2 477550825 505842890558212 423 NB (by decide +kernel) rfl (by decide))

private theorem near203 : Good 2 491162725 520227048583564 435 NB :=
  (chkN_sound [] sk_nil 2 491162725 520227048583564 435 NB (by decide +kernel) rfl (by decide))

private theorem near204 : Good 2 511580575 541803285621592 453 NB :=
  (chkN_sound [] sk_nil 2 511580575 541803285621592 453 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 2 518386525 548995364634268 459 NB :=
  (chkN_sound [] sk_nil 2 518386525 548995364634268 459 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 3 1134325 1198679835446 159 NB :=
  (good_split (chkN_sound [(2, 205312825, 218159730051172, 183), (2, 212118775, 225351809063848, 189), (2, 218924725, 232543888076524, 195), (2, 239342575, 254120125114552, 213), (2, 252954475, 268504283139904, 225), (2, 273372325, 290080520177932, 243), (2, 280178275, 297272599190608, 249), (2, 286984225, 304464678203284, 255), (2, 307402075, 326040915241312, 273), (2, 314208025, 333232994253988, 279)] (sk_cons near186 (sk_cons near187 (sk_cons near188 (sk_cons near189 (sk_cons near190 (sk_cons near191 (sk_cons near192 (sk_cons near193 (sk_cons near194 (sk_cons near195 sk_nil)))))))))) 3 1134325 1198679835446 159 279 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 321013975, 340425073266664, 285), (2, 409491325, 433922100431452, 363), (2, 416297275, 441114179444128, 369), (2, 423103225, 448306258456804, 375), (2, 443521075, 469882495494832, 393), (2, 450327025, 477074574507508, 399), (2, 477550825, 505842890558212, 423), (2, 491162725, 520227048583564, 435), (2, 511580575, 541803285621592, 453), (2, 518386525, 548995364634268, 459)] (sk_cons near196 (sk_cons near197 (sk_cons near198 (sk_cons near199 (sk_cons near200 (sk_cons near201 (sk_cons near202 (sk_cons near203 (sk_cons near204 (sk_cons near205 sk_nil)))))))))) 3 1134325 1198679835446 279 459 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1134325 1198679835446 459 NB (by decide +kernel) rfl (by decide))))

private theorem near207 : Good 2 213159175 226444276761976 183 NB :=
  (good_split (chkN_sound [] sk_nil 2 213159175 226444276761976 183 1903 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 213159175 226444276761976 1903 2795 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 213159175 226444276761976 2795 NB (by decide +kernel) rfl (by decide))))

private theorem near208 : Good 2 220225225 233909472699184 189 NB :=
  (good_split (chkN_sound [] sk_nil 2 220225225 233909472699184 189 1665 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 220225225 233909472699184 1665 2569 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 220225225 233909472699184 2569 NB (by decide +kernel) rfl (by decide))))

private theorem near209 : Good 2 227291275 241374668636392 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 227291275 241374668636392 195 1555 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 227291275 241374668636392 1555 NB (by decide +kernel) rfl (by decide)))

private theorem near210 : Good 2 248489425 263770256448016 213 NB :=
  (good_split (chkN_sound [] sk_nil 2 248489425 263770256448016 213 1381 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 248489425 263770256448016 1381 NB (by decide +kernel) rfl (by decide)))

private theorem near211 : Good 2 262621525 278700648322432 225 NB :=
  (chkN_sound [] sk_nil 2 262621525 278700648322432 225 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 2 283819675 301096236134056 243 NB :=
  (chkN_sound [] sk_nil 2 283819675 301096236134056 243 NB (by decide +kernel) rfl (by decide))

private theorem near213 : Good 2 290885725 308561432071264 249 NB :=
  (chkN_sound [] sk_nil 2 290885725 308561432071264 249 NB (by decide +kernel) rfl (by decide))

private theorem near214 : Good 2 297951775 316026628008472 255 NB :=
  (chkN_sound [] sk_nil 2 297951775 316026628008472 255 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 2 319149925 338422215820096 273 NB :=
  (chkN_sound [] sk_nil 2 319149925 338422215820096 273 NB (by decide +kernel) rfl (by decide))

private theorem near216 : Good 2 326215975 345887411757304 279 NB :=
  (chkN_sound [] sk_nil 2 326215975 345887411757304 279 NB (by decide +kernel) rfl (by decide))

private theorem near217 : Good 2 333282025 353352607694512 285 NB :=
  (chkN_sound [] sk_nil 2 333282025 353352607694512 285 NB (by decide +kernel) rfl (by decide))

private theorem near218 : Good 2 396876475 420539371129384 339 NB :=
  (chkN_sound [] sk_nil 2 396876475 420539371129384 339 NB (by decide +kernel) rfl (by decide))

private theorem near219 : Good 2 425140675 450400154878216 363 NB :=
  (chkN_sound [] sk_nil 2 425140675 450400154878216 363 NB (by decide +kernel) rfl (by decide))

private theorem near220 : Good 2 432206725 457865350815424 369 NB :=
  (chkN_sound [] sk_nil 2 432206725 457865350815424 369 NB (by decide +kernel) rfl (by decide))

private theorem near221 : Good 2 439272775 465330546752632 375 NB :=
  (chkN_sound [] sk_nil 2 439272775 465330546752632 375 NB (by decide +kernel) rfl (by decide))

private theorem near222 : Good 2 460470925 487726134564256 393 NB :=
  (chkN_sound [] sk_nil 2 460470925 487726134564256 393 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 2 467536975 495191330501464 399 NB :=
  (chkN_sound [] sk_nil 2 467536975 495191330501464 399 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 2 495801175 525052114250296 423 NB :=
  (chkN_sound [] sk_nil 2 495801175 525052114250296 423 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 2 538197475 569843289873544 459 NB :=
  (chkN_sound [] sk_nil 2 538197475 569843289873544 459 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 2 545263525 577308485810752 465 NB :=
  (chkN_sound [] sk_nil 2 545263525 577308485810752 465 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 3 1177675 1244199322868 165 NB :=
  (good_split (chkN_sound [(2, 213159175, 226444276761976, 183), (2, 220225225, 233909472699184, 189), (2, 227291275, 241374668636392, 195), (2, 248489425, 263770256448016, 213), (2, 262621525, 278700648322432, 225), (2, 283819675, 301096236134056, 243), (2, 290885725, 308561432071264, 249), (2, 297951775, 316026628008472, 255), (2, 319149925, 338422215820096, 273), (2, 326215975, 345887411757304, 279)] (sk_cons near207 (sk_cons near208 (sk_cons near209 (sk_cons near210 (sk_cons near211 (sk_cons near212 (sk_cons near213 (sk_cons near214 (sk_cons near215 (sk_cons near216 sk_nil)))))))))) 3 1177675 1244199322868 165 279 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 333282025, 353352607694512, 285), (2, 396876475, 420539371129384, 339), (2, 425140675, 450400154878216, 363), (2, 432206725, 457865350815424, 369), (2, 439272775, 465330546752632, 375), (2, 460470925, 487726134564256, 393), (2, 467536975, 495191330501464, 399), (2, 495801175, 525052114250296, 423), (2, 538197475, 569843289873544, 459), (2, 545263525, 577308485810752, 465)] (sk_cons near217 (sk_cons near218 (sk_cons near219 (sk_cons near220 (sk_cons near221 (sk_cons near222 (sk_cons near223 (sk_cons near224 (sk_cons near225 (sk_cons near226 sk_nil)))))))))) 3 1177675 1244199322868 279 465 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1177675 1244199322868 465 NB (by decide +kernel) rfl (by decide))))

private theorem near228 : Good 3 201498025 212856709766509 169 NB :=
  (chkN_sound [] sk_nil 3 201498025 212856709766509 169 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 3 216237025 228378854977411 175 NB :=
  (chkN_sound [] sk_nil 3 216237025 228378854977411 175 NB (by decide +kernel) rfl (by decide))

private theorem near230 : Good 2 244544575 259582463605192 189 NB :=
  (good_split (chkN_sound [] sk_nil 2 244544575 259582463605192 189 1357 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 244544575 259582463605192 1357 NB (by decide +kernel) rfl (by decide)))

private theorem near231 : Good 2 252390925 267867010315996 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 252390925 267867010315996 195 1305 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 252390925 267867010315996 1305 NB (by decide +kernel) rfl (by decide)))

private theorem near232 : Good 2 275929975 292720650448408 213 NB :=
  (chkN_sound [] sk_nil 2 275929975 292720650448408 213 NB (by decide +kernel) rfl (by decide))

private theorem near233 : Good 2 291622675 309289743870016 225 NB :=
  (chkN_sound [] sk_nil 2 291622675 309289743870016 225 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 2 315161725 334143384002428 243 NB :=
  (chkN_sound [] sk_nil 2 315161725 334143384002428 243 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 2 323008075 342427930713232 249 NB :=
  (chkN_sound [] sk_nil 2 323008075 342427930713232 249 NB (by decide +kernel) rfl (by decide))

private theorem near236 : Good 2 362239825 383850664267252 279 NB :=
  (chkN_sound [] sk_nil 2 362239825 383850664267252 279 NB (by decide +kernel) rfl (by decide))

private theorem near237 : Good 2 370086175 392135210978056 285 NB :=
  (chkN_sound [] sk_nil 2 370086175 392135210978056 285 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 2 409317925 433557944532076 315 NB :=
  (chkN_sound [] sk_nil 2 409317925 433557944532076 315 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 2 432856975 458411584664488 333 NB :=
  (chkN_sound [] sk_nil 2 432856975 458411584664488 333 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 3 1307725 1380757785134 183 NB :=
  (good_split (chkN_sound [(2, 244544575, 259582463605192, 189), (2, 252390925, 267867010315996, 195), (2, 275929975, 292720650448408, 213), (2, 291622675, 309289743870016, 225), (2, 315161725, 334143384002428, 243), (2, 323008075, 342427930713232, 249), (2, 362239825, 383850664267252, 279), (2, 370086175, 392135210978056, 285), (2, 409317925, 433557944532076, 315), (2, 432856975, 458411584664488, 333)] (sk_cons near230 (sk_cons near231 (sk_cons near232 (sk_cons near233 (sk_cons near234 (sk_cons near235 (sk_cons near236 (sk_cons near237 (sk_cons near238 (sk_cons near239 sk_nil)))))))))) 3 1307725 1380757785134 183 333 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1307725 1380757785134 333 NB (by decide +kernel) rfl (by decide)))

private theorem near241 : Good 2 260757475 276697790875864 195 NB :=
  (chkN_sound [] sk_nil 2 260757475 276697790875864 195 NB (by decide +kernel) rfl (by decide))

private theorem near242 : Good 2 285076825 302370781781872 213 NB :=
  (chkN_sound [] sk_nil 2 285076825 302370781781872 213 NB (by decide +kernel) rfl (by decide))

private theorem near243 : Good 2 301289725 319486109052544 225 NB :=
  (chkN_sound [] sk_nil 2 301289725 319486109052544 225 NB (by decide +kernel) rfl (by decide))

private theorem near244 : Good 2 341821975 362274427229224 255 NB :=
  (chkN_sound [] sk_nil 2 341821975 362274427229224 255 NB (by decide +kernel) rfl (by decide))

private theorem near245 : Good 2 366141325 387947418135232 273 NB :=
  (chkN_sound [] sk_nil 2 366141325 387947418135232 273 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 2 374247775 396505081770568 279 NB :=
  (chkN_sound [] sk_nil 2 374247775 396505081770568 279 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 2 382354225 405062745405904 285 NB :=
  (chkN_sound [] sk_nil 2 382354225 405062745405904 285 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 2 422886475 447851063582584 315 NB :=
  (chkN_sound [] sk_nil 2 422886475 447851063582584 315 NB (by decide +kernel) rfl (by decide))

private theorem near249 : Good 3 1351075 1426277272556 189 NB :=
  (good_split (chkN_sound [(2, 260757475, 276697790875864, 195), (2, 285076825, 302370781781872, 213), (2, 301289725, 319486109052544, 225), (2, 341821975, 362274427229224, 255), (2, 366141325, 387947418135232, 273), (2, 374247775, 396505081770568, 279), (2, 382354225, 405062745405904, 285), (2, 422886475, 447851063582584, 315)] (sk_cons near241 (sk_cons near242 (sk_cons near243 (sk_cons near244 (sk_cons near245 (sk_cons near246 (sk_cons near247 (sk_cons near248 sk_nil)))))))) 3 1351075 1426277272556 189 315 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1351075 1426277272556 315 NB (by decide +kernel) rfl (by decide)))

private theorem near250 : Good 2 294223675 312020913115336 213 NB :=
  (chkN_sound [] sk_nil 2 294223675 312020913115336 213 NB (by decide +kernel) rfl (by decide))

private theorem near251 : Good 2 310956775 329682474235072 225 NB :=
  (chkN_sound [] sk_nil 2 310956775 329682474235072 225 NB (by decide +kernel) rfl (by decide))

private theorem near252 : Good 2 352789525 373836377034412 255 NB :=
  (chkN_sound [] sk_nil 2 352789525 373836377034412 255 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 2 377889175 400328718714016 273 NB :=
  (chkN_sound [] sk_nil 2 377889175 400328718714016 273 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 2 386255725 409159499273884 279 NB :=
  (chkN_sound [] sk_nil 2 386255725 409159499273884 279 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 2 394622275 417990279833752 285 NB :=
  (chkN_sound [] sk_nil 2 394622275 417990279833752 285 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 2 436455025 462144182633092 315 NB :=
  (chkN_sound [] sk_nil 2 436455025 462144182633092 315 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 2 461554675 488636524312696 333 NB :=
  (chkN_sound [] sk_nil 2 461554675 488636524312696 333 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 2 469921225 497467304872564 339 NB :=
  (chkN_sound [] sk_nil 2 469921225 497467304872564 339 NB (by decide +kernel) rfl (by decide))

private theorem near259 : Good 3 1394425 1471796759978 195 NB :=
  (good_split (chkN_sound [(2, 294223675, 312020913115336, 213), (2, 310956775, 329682474235072, 225), (2, 352789525, 373836377034412, 255), (2, 377889175, 400328718714016, 273), (2, 386255725, 409159499273884, 279), (2, 394622275, 417990279833752, 285), (2, 436455025, 462144182633092, 315), (2, 461554675, 488636524312696, 333), (2, 469921225, 497467304872564, 339)] (sk_cons near250 (sk_cons near251 (sk_cons near252 (sk_cons near253 (sk_cons near254 (sk_cons near255 (sk_cons near256 (sk_cons near257 (sk_cons near258 sk_nil))))))))) 3 1394425 1471796759978 195 361 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1394425 1471796759978 361 NB (by decide +kernel) rfl (by decide)))

private theorem near260 : Good 2 376545325 398872095116512 249 NB :=
  (chkN_sound [] sk_nil 2 376545325 398872095116512 249 NB (by decide +kernel) rfl (by decide))

private theorem near261 : Good 2 385692175 408522226449976 255 NB :=
  (chkN_sound [] sk_nil 2 385692175 408522226449976 255 NB (by decide +kernel) rfl (by decide))

private theorem near262 : Good 2 413132725 437472620450368 273 NB :=
  (chkN_sound [] sk_nil 2 413132725 437472620450368 273 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 2 422279575 447122751783832 279 NB :=
  (chkN_sound [] sk_nil 2 422279575 447122751783832 279 NB (by decide +kernel) rfl (by decide))

private theorem near264 : Good 2 431426425 456772883117296 285 NB :=
  (chkN_sound [] sk_nil 2 431426425 456772883117296 285 NB (by decide +kernel) rfl (by decide))

private theorem near265 : Good 2 477160675 505023539784616 315 NB :=
  (chkN_sound [] sk_nil 2 477160675 505023539784616 315 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 2 513748075 543624065118472 339 NB :=
  (chkN_sound [] sk_nil 2 513748075 543624065118472 339 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 3 1524475 1608355222244 213 NB :=
  (good_split (chkN_sound [(2, 376545325, 398872095116512, 249), (2, 385692175, 408522226449976, 255), (2, 413132725, 437472620450368, 273), (2, 422279575, 447122751783832, 279), (2, 431426425, 456772883117296, 285), (2, 477160675, 505023539784616, 315), (2, 513748075, 543624065118472, 339)] (sk_cons near260 (sk_cons near261 (sk_cons near262 (sk_cons near263 (sk_cons near264 (sk_cons near265 (sk_cons near266 sk_nil))))))) 3 1524475 1608355222244 213 341 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1524475 1608355222244 341 NB (by decide +kernel) rfl (by decide)))

private theorem near268 : Good 2 436628425 462235221607936 273 NB :=
  (chkN_sound [] sk_nil 2 436628425 462235221607936 273 NB (by decide +kernel) rfl (by decide))

private theorem near269 : Good 2 446295475 472431586790464 279 NB :=
  (chkN_sound [] sk_nil 2 446295475 472431586790464 279 NB (by decide +kernel) rfl (by decide))

private theorem near270 : Good 2 455962525 482627951972992 285 NB :=
  (chkN_sound [] sk_nil 2 455962525 482627951972992 285 NB (by decide +kernel) rfl (by decide))

private theorem near271 : Good 2 504297775 533609777885632 315 NB :=
  (chkN_sound [] sk_nil 2 504297775 533609777885632 315 NB (by decide +kernel) rfl (by decide))

private theorem near272 : Good 3 1611175 1699394197088 225 NB :=
  (good_split (chkN_sound [(2, 436628425, 462235221607936, 273), (2, 446295475, 472431586790464, 279), (2, 455962525, 482627951972992, 285), (2, 504297775, 533609777885632, 315)] (sk_cons near268 (sk_cons near269 (sk_cons near270 (sk_cons near271 sk_nil)))) 3 1611175 1699394197088 225 317 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1611175 1699394197088 317 NB (by decide +kernel) rfl (by decide)))

private theorem near273 : Good 2 492766675 521410555256536 285 NB :=
  (chkN_sound [] sk_nil 2 492766675 521410555256536 285 NB (by decide +kernel) rfl (by decide))

private theorem near274 : Good 2 545003425 576489135037156 315 NB :=
  (chkN_sound [] sk_nil 2 545003425 576489135037156 315 NB (by decide +kernel) rfl (by decide))

private theorem near275 : Good 2 576345475 609536282905528 333 NB :=
  (chkN_sound [] sk_nil 2 576345475 609536282905528 333 NB (by decide +kernel) rfl (by decide))

private theorem near276 : Good 2 586792825 620551998861652 339 NB :=
  (chkN_sound [] sk_nil 2 586792825 620551998861652 339 NB (by decide +kernel) rfl (by decide))

private theorem near277 : Good 3 1741225 1835952659354 243 NB :=
  (good_split (chkN_sound [(2, 492766675, 521410555256536, 285), (2, 545003425, 576489135037156, 315), (2, 576345475, 609536282905528, 333), (2, 586792825, 620551998861652, 339)] (sk_cons near273 (sk_cons near274 (sk_cons near275 (sk_cons near276 sk_nil)))) 3 1741225 1835952659354 243 375 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1741225 1835952659354 375 NB (by decide +kernel) rfl (by decide)))

private theorem near278 : Good 2 601401775 635937585610288 339 NB :=
  (chkN_sound [] sk_nil 2 601401775 635937585610288 339 NB (by decide +kernel) rfl (by decide))

private theorem near279 : Good 2 644231575 681092917132912 363 NB :=
  (chkN_sound [] sk_nil 2 644231575 681092917132912 363 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 3 1784575 1881472146776 249 NB :=
  (chkN_sound [(2, 601401775, 635937585610288, 339), (2, 644231575, 681092917132912, 363)] (sk_cons near278 (sk_cons near279 sk_nil)) 3 1784575 1881472146776 249 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 3 1827925 1926991634198 255 NB :=
  (chkN_sound [] sk_nil 3 1827925 1926991634198 255 NB (by decide +kernel) rfl (by decide))

private theorem near282 : Good 4 7225 7586581237 19 NB :=
  (good_split (chkN_sound [(3, 700825, 743484961226, 99), (3, 744175, 789004448648, 105), (3, 874225, 925562910914, 123), (3, 917575, 971082398336, 129), (3, 160402225, 169567677228187, 151), (3, 1090975, 1153160348024, 153), (3, 1134325, 1198679835446, 159), (3, 1177675, 1244199322868, 165), (3, 201498025, 212856709766509, 169), (3, 216237025, 228378854977411, 175)] (sk_cons near55 (sk_cons near109 (sk_cons near139 (sk_cons near162 (sk_cons near163 (sk_cons near185 (sk_cons near206 (sk_cons near227 (sk_cons near228 (sk_cons near229 sk_nil)))))))))) 4 7225 7586581237 19 175 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 1307725, 1380757785134, 183), (3, 1351075, 1426277272556, 189), (3, 1394425, 1471796759978, 195), (3, 1524475, 1608355222244, 213), (3, 1611175, 1699394197088, 225), (3, 1741225, 1835952659354, 243), (3, 1784575, 1881472146776, 249), (3, 1827925, 1926991634198, 255)] (sk_cons near240 (sk_cons near249 (sk_cons near259 (sk_cons near267 (sk_cons near272 (sk_cons near277 (sk_cons near280 (sk_cons near281 sk_nil)))))))) 4 7225 7586581237 175 NB (by decide +kernel) rfl (by decide)))

private theorem near283 : Good 4 3258025 3399406193951 21 NB :=
  (chkN_sound [] sk_nil 4 3258025 3399406193951 21 NB (by decide +kernel) rfl (by decide))

private theorem near284 : Good 2 323443825 343775129614588 663 NB :=
  (good_split (chkN_sound [] sk_nil 2 323443825 343775129614588 663 2383 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 323443825 343775129614588 2383 NB (by decide +kernel) rfl (by decide)))

private theorem near285 : Good 2 326379775 346890916287832 669 NB :=
  (good_split (chkN_sound [] sk_nil 2 326379775 346890916287832 669 2389 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 326379775 346890916287832 2389 NB (by decide +kernel) rfl (by decide)))

private theorem near286 : Good 2 329315725 350006702961076 675 NB :=
  (chkN_sound [] sk_nil 2 329315725 350006702961076 675 NB (by decide +kernel) rfl (by decide))

private theorem near287 : Good 2 338123575 359354062980808 693 NB :=
  (chkN_sound [] sk_nil 2 338123575 359354062980808 693 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 2 341059525 362469849654052 699 NB :=
  (chkN_sound [] sk_nil 2 341059525 362469849654052 699 NB (by decide +kernel) rfl (by decide))

private theorem near289 : Good 2 343995475 365585636327296 705 NB :=
  (chkN_sound [] sk_nil 2 343995475 365585636327296 705 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 2 355739275 378048783020272 729 NB :=
  (chkN_sound [] sk_nil 2 355739275 378048783020272 729 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 2 358675225 381164569693516 735 NB :=
  (chkN_sound [] sk_nil 2 358675225 381164569693516 735 NB (by decide +kernel) rfl (by decide))

private theorem near292 : Good 2 367483075 390511929713248 753 NB :=
  (chkN_sound [] sk_nil 2 367483075 390511929713248 753 NB (by decide +kernel) rfl (by decide))

private theorem near293 : Good 2 370419025 393627716386492 759 NB :=
  (chkN_sound [] sk_nil 2 370419025 393627716386492 759 NB (by decide +kernel) rfl (by decide))

private theorem near294 : Good 2 385098775 409206649752712 789 NB :=
  (chkN_sound [] sk_nil 2 385098775 409206649752712 789 NB (by decide +kernel) rfl (by decide))

private theorem near295 : Good 2 388034725 412322436425956 795 NB :=
  (chkN_sound [] sk_nil 2 388034725 412322436425956 795 NB (by decide +kernel) rfl (by decide))

private theorem near296 : Good 2 396842575 421669796445688 813 NB :=
  (chkN_sound [] sk_nil 2 396842575 421669796445688 813 NB (by decide +kernel) rfl (by decide))

private theorem near297 : Good 2 399778525 424785583118932 819 NB :=
  (chkN_sound [] sk_nil 2 399778525 424785583118932 819 NB (by decide +kernel) rfl (by decide))

private theorem near298 : Good 2 402714475 427901369792176 825 NB :=
  (chkN_sound [] sk_nil 2 402714475 427901369792176 825 NB (by decide +kernel) rfl (by decide))

private theorem near299 : Good 2 411522325 437248729811908 843 NB :=
  (chkN_sound [] sk_nil 2 411522325 437248729811908 843 NB (by decide +kernel) rfl (by decide))

private theorem near300 : Good 2 417394225 443480303158396 855 NB :=
  (chkN_sound [] sk_nil 2 417394225 443480303158396 855 NB (by decide +kernel) rfl (by decide))

private theorem near301 : Good 2 426202075 452827663178128 873 NB :=
  (chkN_sound [] sk_nil 2 426202075 452827663178128 873 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 2 429138025 455943449851372 879 NB :=
  (chkN_sound [] sk_nil 2 429138025 455943449851372 879 NB (by decide +kernel) rfl (by decide))

private theorem near303 : Good 2 432073975 459059236524616 885 NB :=
  (chkN_sound [] sk_nil 2 432073975 459059236524616 885 NB (by decide +kernel) rfl (by decide))

private theorem near304 : Good 2 440881825 468406596544348 903 NB :=
  (chkN_sound [] sk_nil 2 440881825 468406596544348 903 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 2 443817775 471522383217592 909 NB :=
  (chkN_sound [] sk_nil 2 443817775 471522383217592 909 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 2 446753725 474638169890836 915 NB :=
  (chkN_sound [] sk_nil 2 446753725 474638169890836 915 NB (by decide +kernel) rfl (by decide))

private theorem near307 : Good 2 458497525 487101316583812 939 NB :=
  (chkN_sound [] sk_nil 2 458497525 487101316583812 939 NB (by decide +kernel) rfl (by decide))

private theorem near308 : Good 2 461433475 490217103257056 945 NB :=
  (chkN_sound [] sk_nil 2 461433475 490217103257056 945 NB (by decide +kernel) rfl (by decide))

private theorem near309 : Good 2 473177275 502680249950032 969 NB :=
  (chkN_sound [] sk_nil 2 473177275 502680249950032 969 NB (by decide +kernel) rfl (by decide))

private theorem near310 : Good 2 484921075 515143396643008 993 NB :=
  (chkN_sound [] sk_nil 2 484921075 515143396643008 993 NB (by decide +kernel) rfl (by decide))

private theorem near311 : Good 2 487857025 518259183316252 999 NB :=
  (chkN_sound [] sk_nil 2 487857025 518259183316252 999 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 2 490792975 521374969989496 1005 NB :=
  (chkN_sound [] sk_nil 2 490792975 521374969989496 1005 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 2 499600825 530722330009228 1023 NB :=
  (chkN_sound [] sk_nil 2 499600825 530722330009228 1023 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 2 505472725 536953903355716 1035 NB :=
  (chkN_sound [] sk_nil 2 505472725 536953903355716 1035 NB (by decide +kernel) rfl (by decide))

private theorem near315 : Good 2 514280575 546301263375448 1053 NB :=
  (chkN_sound [] sk_nil 2 514280575 546301263375448 1053 NB (by decide +kernel) rfl (by decide))

private theorem near316 : Good 2 520152475 552532836721936 1065 NB :=
  (chkN_sound [] sk_nil 2 520152475 552532836721936 1065 NB (by decide +kernel) rfl (by decide))

private theorem near317 : Good 2 528960325 561880196741668 1083 NB :=
  (chkN_sound [] sk_nil 2 528960325 561880196741668 1083 NB (by decide +kernel) rfl (by decide))

private theorem near318 : Good 2 531896275 564995983414912 1089 NB :=
  (chkN_sound [] sk_nil 2 531896275 564995983414912 1089 NB (by decide +kernel) rfl (by decide))

private theorem near319 : Good 2 534832225 568111770088156 1095 NB :=
  (chkN_sound [] sk_nil 2 534832225 568111770088156 1095 NB (by decide +kernel) rfl (by decide))

private theorem near320 : Good 2 543640075 577459130107888 1113 NB :=
  (chkN_sound [] sk_nil 2 543640075 577459130107888 1113 NB (by decide +kernel) rfl (by decide))

private theorem near321 : Good 2 546576025 580574916781132 1119 NB :=
  (chkN_sound [] sk_nil 2 546576025 580574916781132 1119 NB (by decide +kernel) rfl (by decide))

private theorem near322 : Good 2 549511975 583690703454376 1125 NB :=
  (chkN_sound [] sk_nil 2 549511975 583690703454376 1125 NB (by decide +kernel) rfl (by decide))

private theorem near323 : Good 2 564191725 599269636820596 1155 NB :=
  (chkN_sound [] sk_nil 2 564191725 599269636820596 1155 NB (by decide +kernel) rfl (by decide))

private theorem near324 : Good 2 572999575 608616996840328 1173 NB :=
  (chkN_sound [] sk_nil 2 572999575 608616996840328 1173 NB (by decide +kernel) rfl (by decide))

private theorem near325 : Good 2 575935525 611732783513572 1179 NB :=
  (chkN_sound [] sk_nil 2 575935525 611732783513572 1179 NB (by decide +kernel) rfl (by decide))

private theorem near326 : Good 2 587679325 624195930206548 1203 NB :=
  (chkN_sound [] sk_nil 2 587679325 624195930206548 1203 NB (by decide +kernel) rfl (by decide))

private theorem near327 : Good 2 590615275 627311716879792 1209 NB :=
  (chkN_sound [] sk_nil 2 590615275 627311716879792 1209 NB (by decide +kernel) rfl (by decide))

private theorem near328 : Good 2 593551225 630427503553036 1215 NB :=
  (chkN_sound [] sk_nil 2 593551225 630427503553036 1215 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 2 602359075 639774863572768 1233 NB :=
  (chkN_sound [] sk_nil 2 602359075 639774863572768 1233 NB (by decide +kernel) rfl (by decide))

private theorem near330 : Good 2 605295025 642890650246012 1239 NB :=
  (chkN_sound [] sk_nil 2 605295025 642890650246012 1239 NB (by decide +kernel) rfl (by decide))

private theorem near331 : Good 2 608230975 646006436919256 1245 NB :=
  (chkN_sound [] sk_nil 2 608230975 646006436919256 1245 NB (by decide +kernel) rfl (by decide))

private theorem near332 : Good 2 622910725 661585370285476 1275 NB :=
  (chkN_sound [] sk_nil 2 622910725 661585370285476 1275 NB (by decide +kernel) rfl (by decide))

private theorem near333 : Good 2 631718575 670932730305208 1293 NB :=
  (chkN_sound [] sk_nil 2 631718575 670932730305208 1293 NB (by decide +kernel) rfl (by decide))

private theorem near334 : Good 2 646398325 686511663671428 1323 NB :=
  (chkN_sound [] sk_nil 2 646398325 686511663671428 1323 NB (by decide +kernel) rfl (by decide))

private theorem near335 : Good 2 649334275 689627450344672 1329 NB :=
  (chkN_sound [] sk_nil 2 649334275 689627450344672 1329 NB (by decide +kernel) rfl (by decide))

private theorem near336 : Good 2 664014025 705206383710892 1359 NB :=
  (chkN_sound [] sk_nil 2 664014025 705206383710892 1359 NB (by decide +kernel) rfl (by decide))

private theorem near337 : Good 2 666949975 708322170384136 1365 NB :=
  (chkN_sound [] sk_nil 2 666949975 708322170384136 1365 NB (by decide +kernel) rfl (by decide))

private theorem near338 : Good 2 675757825 717669530403868 1383 NB :=
  (chkN_sound [] sk_nil 2 675757825 717669530403868 1383 NB (by decide +kernel) rfl (by decide))

private theorem near339 : Good 2 678693775 720785317077112 1389 NB :=
  (chkN_sound [] sk_nil 2 678693775 720785317077112 1389 NB (by decide +kernel) rfl (by decide))

private theorem near340 : Good 2 690437575 733248463770088 1413 NB :=
  (chkN_sound [] sk_nil 2 690437575 733248463770088 1413 NB (by decide +kernel) rfl (by decide))

private theorem near341 : Good 2 693373525 736364250443332 1419 NB :=
  (chkN_sound [] sk_nil 2 693373525 736364250443332 1419 NB (by decide +kernel) rfl (by decide))

private theorem near342 : Good 2 696309475 739480037116576 1425 NB :=
  (chkN_sound [] sk_nil 2 696309475 739480037116576 1425 NB (by decide +kernel) rfl (by decide))

private theorem near343 : Good 2 705117325 748827397136308 1443 NB :=
  (chkN_sound [] sk_nil 2 705117325 748827397136308 1443 NB (by decide +kernel) rfl (by decide))

private theorem near344 : Good 3 489325 519297778874 39 NB :=
  (good_split (chkN_sound [(2, 323443825, 343775129614588, 663), (2, 326379775, 346890916287832, 669), (2, 329315725, 350006702961076, 675), (2, 338123575, 359354062980808, 693), (2, 341059525, 362469849654052, 699), (2, 343995475, 365585636327296, 705), (2, 355739275, 378048783020272, 729), (2, 358675225, 381164569693516, 735), (2, 367483075, 390511929713248, 753), (2, 370419025, 393627716386492, 759)] (sk_cons near284 (sk_cons near285 (sk_cons near286 (sk_cons near287 (sk_cons near288 (sk_cons near289 (sk_cons near290 (sk_cons near291 (sk_cons near292 (sk_cons near293 sk_nil)))))))))) 3 489325 519297778874 39 759 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 385098775, 409206649752712, 789), (2, 388034725, 412322436425956, 795), (2, 396842575, 421669796445688, 813), (2, 399778525, 424785583118932, 819), (2, 402714475, 427901369792176, 825), (2, 411522325, 437248729811908, 843), (2, 417394225, 443480303158396, 855), (2, 426202075, 452827663178128, 873), (2, 429138025, 455943449851372, 879), (2, 432073975, 459059236524616, 885)] (sk_cons near294 (sk_cons near295 (sk_cons near296 (sk_cons near297 (sk_cons near298 (sk_cons near299 (sk_cons near300 (sk_cons near301 (sk_cons near302 (sk_cons near303 sk_nil)))))))))) 3 489325 519297778874 759 885 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 440881825, 468406596544348, 903), (2, 443817775, 471522383217592, 909), (2, 446753725, 474638169890836, 915), (2, 458497525, 487101316583812, 939), (2, 461433475, 490217103257056, 945), (2, 473177275, 502680249950032, 969), (2, 484921075, 515143396643008, 993), (2, 487857025, 518259183316252, 999), (2, 490792975, 521374969989496, 1005), (2, 499600825, 530722330009228, 1023)] (sk_cons near304 (sk_cons near305 (sk_cons near306 (sk_cons near307 (sk_cons near308 (sk_cons near309 (sk_cons near310 (sk_cons near311 (sk_cons near312 (sk_cons near313 sk_nil)))))))))) 3 489325 519297778874 885 1023 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 505472725, 536953903355716, 1035), (2, 514280575, 546301263375448, 1053), (2, 520152475, 552532836721936, 1065), (2, 528960325, 561880196741668, 1083), (2, 531896275, 564995983414912, 1089), (2, 534832225, 568111770088156, 1095), (2, 543640075, 577459130107888, 1113), (2, 546576025, 580574916781132, 1119), (2, 549511975, 583690703454376, 1125), (2, 564191725, 599269636820596, 1155)] (sk_cons near314 (sk_cons near315 (sk_cons near316 (sk_cons near317 (sk_cons near318 (sk_cons near319 (sk_cons near320 (sk_cons near321 (sk_cons near322 (sk_cons near323 sk_nil)))))))))) 3 489325 519297778874 1023 1155 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 572999575, 608616996840328, 1173), (2, 575935525, 611732783513572, 1179), (2, 587679325, 624195930206548, 1203), (2, 590615275, 627311716879792, 1209), (2, 593551225, 630427503553036, 1215), (2, 602359075, 639774863572768, 1233), (2, 605295025, 642890650246012, 1239), (2, 608230975, 646006436919256, 1245), (2, 622910725, 661585370285476, 1275), (2, 631718575, 670932730305208, 1293)] (sk_cons near324 (sk_cons near325 (sk_cons near326 (sk_cons near327 (sk_cons near328 (sk_cons near329 (sk_cons near330 (sk_cons near331 (sk_cons near332 (sk_cons near333 sk_nil)))))))))) 3 489325 519297778874 1155 1293 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 646398325, 686511663671428, 1323), (2, 649334275, 689627450344672, 1329), (2, 664014025, 705206383710892, 1359), (2, 666949975, 708322170384136, 1365), (2, 675757825, 717669530403868, 1383), (2, 678693775, 720785317077112, 1389), (2, 690437575, 733248463770088, 1413), (2, 693373525, 736364250443332, 1419), (2, 696309475, 739480037116576, 1425), (2, 705117325, 748827397136308, 1443)] (sk_cons near334 (sk_cons near335 (sk_cons near336 (sk_cons near337 (sk_cons near338 (sk_cons near339 (sk_cons near340 (sk_cons near341 (sk_cons near342 (sk_cons near343 sk_nil)))))))))) 3 489325 519297778874 1293 1443 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 489325 519297778874 1443 NB (by decide +kernel) rfl (by decide))))))))

private theorem near345 : Good 3 22231225 23546054552629 43 NB :=
  (chkN_sound [] sk_nil 3 22231225 23546054552629 43 NB (by decide +kernel) rfl (by decide))

private theorem near346 : Good 2 109754275 116650680012328 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 109754275 116650680012328 195 1915 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 109754275 116650680012328 1915 3635 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 109754275 116650680012328 3635 NB (by decide +kernel) rfl (by decide))))

private theorem near347 : Good 2 119990425 127473938982544 213 NB :=
  (good_split (chkN_sound [] sk_nil 2 119990425 127473938982544 213 1933 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 119990425 127473938982544 1933 2897 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 119990425 127473938982544 2897 3825 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 119990425 127473938982544 3825 NB (by decide +kernel) rfl (by decide)))))

private theorem near348 : Good 2 126814525 134689444962688 225 NB :=
  (good_split (chkN_sound [] sk_nil 2 126814525 134689444962688 225 1659 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 126814525 134689444962688 1659 2559 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 126814525 134689444962688 2559 NB (by decide +kernel) rfl (by decide))))

private theorem near349 : Good 2 137050675 145512703932904 243 NB :=
  (good_split (chkN_sound [] sk_nil 2 137050675 145512703932904 243 1471 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 137050675 145512703932904 1471 NB (by decide +kernel) rfl (by decide)))

private theorem near350 : Good 2 140462725 149120456922976 249 NB :=
  (good_split (chkN_sound [] sk_nil 2 140462725 149120456922976 249 1441 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 140462725 149120456922976 1441 NB (by decide +kernel) rfl (by decide)))

private theorem near351 : Good 2 143874775 152728209913048 255 NB :=
  (good_split (chkN_sound [] sk_nil 2 143874775 152728209913048 255 1411 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 143874775 152728209913048 1411 NB (by decide +kernel) rfl (by decide)))

private theorem near352 : Good 2 154110925 163551468883264 273 NB :=
  (chkN_sound [] sk_nil 2 154110925 163551468883264 273 NB (by decide +kernel) rfl (by decide))

private theorem near353 : Good 2 157522975 167159221873336 279 NB :=
  (chkN_sound [] sk_nil 2 157522975 167159221873336 279 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 2 160935025 170766974863408 285 NB :=
  (chkN_sound [] sk_nil 2 160935025 170766974863408 285 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 2 174583225 185197986823696 309 NB :=
  (chkN_sound [] sk_nil 2 174583225 185197986823696 309 NB (by decide +kernel) rfl (by decide))

private theorem near356 : Good 2 177995275 188805739813768 315 NB :=
  (chkN_sound [] sk_nil 2 177995275 188805739813768 315 NB (by decide +kernel) rfl (by decide))

private theorem near357 : Good 2 188231425 199628998783984 333 NB :=
  (chkN_sound [] sk_nil 2 188231425 199628998783984 333 NB (by decide +kernel) rfl (by decide))

private theorem near358 : Good 2 191643475 203236751774056 339 NB :=
  (chkN_sound [] sk_nil 2 191643475 203236751774056 339 NB (by decide +kernel) rfl (by decide))

private theorem near359 : Good 2 222351925 235706528684704 393 NB :=
  (chkN_sound [] sk_nil 2 222351925 235706528684704 393 NB (by decide +kernel) rfl (by decide))

private theorem near360 : Good 2 225763975 239314281674776 399 NB :=
  (chkN_sound [] sk_nil 2 225763975 239314281674776 399 NB (by decide +kernel) rfl (by decide))

private theorem near361 : Good 2 259884475 275391811575496 459 NB :=
  (chkN_sound [] sk_nil 2 259884475 275391811575496 459 NB (by decide +kernel) rfl (by decide))

private theorem near362 : Good 2 263296525 278999564565568 465 NB :=
  (chkN_sound [] sk_nil 2 263296525 278999564565568 465 NB (by decide +kernel) rfl (by decide))

private theorem near363 : Good 2 273532675 289822823535784 483 NB :=
  (chkN_sound [] sk_nil 2 273532675 289822823535784 483 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 2 276944725 293430576525856 489 NB :=
  (chkN_sound [] sk_nil 2 276944725 293430576525856 489 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 2 280356775 297038329515928 495 NB :=
  (chkN_sound [] sk_nil 2 280356775 297038329515928 495 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 2 294004975 311469341476216 519 NB :=
  (chkN_sound [] sk_nil 2 294004975 311469341476216 519 NB (by decide +kernel) rfl (by decide))

private theorem near367 : Good 3 568675 601292165012 45 NB :=
  (good_split (chkN_sound [(2, 109754275, 116650680012328, 195), (2, 119990425, 127473938982544, 213), (2, 126814525, 134689444962688, 225), (2, 137050675, 145512703932904, 243), (2, 140462725, 149120456922976, 249), (2, 143874775, 152728209913048, 255), (2, 154110925, 163551468883264, 273), (2, 157522975, 167159221873336, 279), (2, 160935025, 170766974863408, 285), (2, 174583225, 185197986823696, 309)] (sk_cons near346 (sk_cons near347 (sk_cons near348 (sk_cons near349 (sk_cons near350 (sk_cons near351 (sk_cons near352 (sk_cons near353 (sk_cons near354 (sk_cons near355 sk_nil)))))))))) 3 568675 601292165012 45 309 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 177995275, 188805739813768, 315), (2, 188231425, 199628998783984, 333), (2, 191643475, 203236751774056, 339), (2, 222351925, 235706528684704, 393), (2, 225763975, 239314281674776, 399)] (sk_cons near356 (sk_cons near357 (sk_cons near358 (sk_cons near359 (sk_cons near360 sk_nil))))) 3 568675 601292165012 309 413 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 259884475, 275391811575496, 459), (2, 263296525, 278999564565568, 465), (2, 273532675, 289822823535784, 483), (2, 276944725, 293430576525856, 489), (2, 280356775, 297038329515928, 495), (2, 294004975, 311469341476216, 519)] (sk_cons near361 (sk_cons near362 (sk_cons near363 (sk_cons near364 (sk_cons near365 (sk_cons near366 sk_nil)))))) 3 568675 601292165012 413 531 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 568675 601292165012 531 NB (by decide +kernel) rfl (by decide)))))

private theorem near368 : Good 2 5287738525 5613526995241802 183 NB :=
  (chkN_sound [] sk_nil 2 5287738525 5613526995241802 183 NB (by decide +kernel) rfl (by decide))

private theorem near369 : Good 2 5638306825 5983649654268734 195 NB :=
  (chkN_sound [] sk_nil 2 5638306825 5983649654268734 195 NB (by decide +kernel) rfl (by decide))

private theorem near370 : Good 2 6164159275 6538833642809132 213 NB :=
  (chkN_sound [] sk_nil 2 6164159275 6538833642809132 213 NB (by decide +kernel) rfl (by decide))

private theorem near371 : Good 2 6514727575 6908956301836064 225 NB :=
  (chkN_sound [] sk_nil 2 6514727575 6908956301836064 225 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 2 7040580025 7464140290376462 243 NB :=
  (chkN_sound [] sk_nil 2 7040580025 7464140290376462 243 NB (by decide +kernel) rfl (by decide))

private theorem near373 : Good 2 7215864175 7649201619889928 249 NB :=
  (chkN_sound [] sk_nil 2 7215864175 7649201619889928 249 NB (by decide +kernel) rfl (by decide))

private theorem near374 : Good 2 7391148325 7834262949403394 255 NB :=
  (chkN_sound [] sk_nil 2 7391148325 7834262949403394 255 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 2 7917000775 8389446937943792 273 NB :=
  (chkN_sound [] sk_nil 2 7917000775 8389446937943792 273 NB (by decide +kernel) rfl (by decide))

private theorem near376 : Good 2 8092284925 8574508267457258 279 NB :=
  (chkN_sound [] sk_nil 2 8092284925 8574508267457258 279 NB (by decide +kernel) rfl (by decide))

private theorem near377 : Good 2 8267569075 8759569596970724 285 NB :=
  (chkN_sound [] sk_nil 2 8267569075 8759569596970724 285 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 3 29214025 30843554918911 49 NB :=
  (good_split (chkN_sound [(2, 5287738525, 5613526995241802, 183), (2, 5638306825, 5983649654268734, 195), (2, 6164159275, 6538833642809132, 213), (2, 6514727575, 6908956301836064, 225), (2, 7040580025, 7464140290376462, 243), (2, 7215864175, 7649201619889928, 249), (2, 7391148325, 7834262949403394, 255), (2, 7917000775, 8389446937943792, 273), (2, 8092284925, 8574508267457258, 279), (2, 8267569075, 8759569596970724, 285)] (sk_cons near368 (sk_cons near369 (sk_cons near370 (sk_cons near371 (sk_cons near372 (sk_cons near373 (sk_cons near374 (sk_cons near375 (sk_cons near376 (sk_cons near377 sk_nil)))))))))) 3 29214025 30843554918911 49 285 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 29214025 30843554918911 285 NB (by decide +kernel) rfl (by decide)))

private theorem near379 : Good 2 5609502775 5946998163665048 153 NB :=
  (chkN_sound [] sk_nil 2 5609502775 5946998163665048 153 NB (by decide +kernel) rfl (by decide))

private theorem near380 : Good 2 5832396925 6181748091178142 159 NB :=
  (chkN_sound [] sk_nil 2 5832396925 6181748091178142 159 NB (by decide +kernel) rfl (by decide))

private theorem near381 : Good 2 6055291075 6416498018691236 165 NB :=
  (chkN_sound [] sk_nil 2 6055291075 6416498018691236 165 NB (by decide +kernel) rfl (by decide))

private theorem near382 : Good 2 6723973525 7120747801230518 183 NB :=
  (chkN_sound [] sk_nil 2 6723973525 7120747801230518 183 NB (by decide +kernel) rfl (by decide))

private theorem near383 : Good 2 7169761825 7590247656256706 195 NB :=
  (chkN_sound [] sk_nil 2 7169761825 7590247656256706 195 NB (by decide +kernel) rfl (by decide))

private theorem near384 : Good 2 10513174075 11111496568953116 285 NB :=
  (chkN_sound [] sk_nil 2 10513174075 11111496568953116 285 NB (by decide +kernel) rfl (by decide))

private theorem near385 : Good 2 11627644825 12285246206518586 315 NB :=
  (chkN_sound [] sk_nil 2 11627644825 12285246206518586 315 NB (by decide +kernel) rfl (by decide))

private theorem near386 : Good 3 37149025 39124987918849 55 NB :=
  (good_split (chkN_sound [(2, 5609502775, 5946998163665048, 153), (2, 5832396925, 6181748091178142, 159), (2, 6055291075, 6416498018691236, 165), (2, 6723973525, 7120747801230518, 183), (2, 7169761825, 7590247656256706, 195)] (sk_cons near379 (sk_cons near380 (sk_cons near381 (sk_cons near382 (sk_cons near383 sk_nil))))) 3 37149025 39124987918849 55 197 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 10513174075, 11111496568953116, 285), (2, 11627644825, 12285246206518586, 315)] (sk_cons near384 (sk_cons near385 sk_nil)) 3 37149025 39124987918849 197 319 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 37149025 39124987918849 319 NB (by decide +kernel) rfl (by decide))))

private theorem near387 : Good 2 5570383225 5903623133398046 123 NB :=
  (chkN_sound [] sk_nil 2 5570383225 5903623133398046 123 NB (by decide +kernel) rfl (by decide))

private theorem near388 : Good 2 5846600575 6193965254712704 129 NB :=
  (chkN_sound [] sk_nil 2 5846600575 6193965254712704 129 NB (by decide +kernel) rfl (by decide))

private theorem near389 : Good 2 7227687325 7645675861285994 159 NB :=
  (chkN_sound [] sk_nil 2 7227687325 7645675861285994 159 NB (by decide +kernel) rfl (by decide))

private theorem near390 : Good 2 7503904675 7936017982600652 165 NB :=
  (chkN_sound [] sk_nil 2 7503904675 7936017982600652 165 NB (by decide +kernel) rfl (by decide))

private theorem near391 : Good 2 8332556725 8807044346544626 183 NB :=
  (chkN_sound [] sk_nil 2 8332556725 8807044346544626 183 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 2 8608774075 9097386467859284 189 NB :=
  (chkN_sound [] sk_nil 2 8608774075 9097386467859284 189 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 2 8884991425 9387728589173942 195 NB :=
  (chkN_sound [] sk_nil 2 8884991425 9387728589173942 195 NB (by decide +kernel) rfl (by decide))

private theorem near394 : Good 3 46036225 48390353552443 61 NB :=
  (good_split (chkN_sound [(2, 5570383225, 5903623133398046, 123), (2, 5846600575, 6193965254712704, 129), (2, 7227687325, 7645675861285994, 159), (2, 7503904675, 7936017982600652, 165), (2, 8332556725, 8807044346544626, 183), (2, 8608774075, 9097386467859284, 189), (2, 8884991425, 9387728589173942, 195)] (sk_cons near387 (sk_cons near388 (sk_cons near389 (sk_cons near390 (sk_cons near391 (sk_cons near392 (sk_cons near393 sk_nil))))))) 3 46036225 48390353552443 61 207 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 46036225 48390353552443 207 NB (by decide +kernel) rfl (by decide)))

private theorem near395 : Good 2 78252325 83032981695748 99 NB :=
  (chkN_sound [] sk_nil 2 78252325 83032981695748 99 NB (by decide +kernel) rfl (by decide))

private theorem near396 : Good 2 83092675 88116633636304 105 NB :=
  (chkN_sound [] sk_nil 2 83092675 88116633636304 105 NB (by decide +kernel) rfl (by decide))

private theorem near397 : Good 2 102454075 108451241398528 129 NB :=
  (chkN_sound [] sk_nil 2 102454075 108451241398528 129 NB (by decide +kernel) rfl (by decide))

private theorem near398 : Good 2 13844207725 14651932168005818 133 NB :=
  (chkN_sound [] sk_nil 2 13844207725 14651932168005818 133 NB (by decide +kernel) rfl (by decide))

private theorem near399 : Good 2 15141421525 16019434540015382 139 NB :=
  (chkN_sound [] sk_nil 2 15141421525 16019434540015382 139 NB (by decide +kernel) rfl (by decide))

private theorem near400 : Good 2 16496719525 17447940735311618 145 NB :=
  (chkN_sound [] sk_nil 2 16496719525 17447940735311618 145 NB (by decide +kernel) rfl (by decide))

private theorem near401 : Good 2 17910101725 18937450753894526 151 NB :=
  (chkN_sound [] sk_nil 2 17910101725 18937450753894526 151 NB (by decide +kernel) rfl (by decide))

private theorem near402 : Good 2 121815475 128785849160752 153 NB :=
  (chkN_sound [] sk_nil 2 121815475 128785849160752 153 NB (by decide +kernel) rfl (by decide))

private theorem near403 : Good 2 126655825 133869501101308 159 NB :=
  (chkN_sound [] sk_nil 2 126655825 133869501101308 159 NB (by decide +kernel) rfl (by decide))

private theorem near404 : Good 2 131496175 138953153041864 165 NB :=
  (chkN_sound [] sk_nil 2 131496175 138953153041864 165 NB (by decide +kernel) rfl (by decide))

private theorem near405 : Good 2 31308190525 33049668540877982 199 NB :=
  (chkN_sound [] sk_nil 2 31308190525 33049668540877982 199 NB (by decide +kernel) rfl (by decide))

private theorem near406 : Good 2 35238554725 37187761220490566 211 NB :=
  (chkN_sound [] sk_nil 2 35238554725 37187761220490566 211 NB (by decide +kernel) rfl (by decide))

private theorem near407 : Good 2 170218975 179622368566312 213 NB :=
  (chkN_sound [] sk_nil 2 170218975 179622368566312 213 NB (by decide +kernel) rfl (by decide))

private theorem near408 : Good 2 179899675 189789672447424 225 NB :=
  (chkN_sound [] sk_nil 2 179899675 189789672447424 225 NB (by decide +kernel) rfl (by decide))

private theorem near409 : Good 3 806725 847275323426 63 NB :=
  (good_split (chkN_sound [(2, 78252325, 83032981695748, 99), (2, 83092675, 88116633636304, 105), (2, 102454075, 108451241398528, 129), (2, 13844207725, 14651932168005818, 133), (2, 15141421525, 16019434540015382, 139), (2, 16496719525, 17447940735311618, 145), (2, 17910101725, 18937450753894526, 151), (2, 121815475, 128785849160752, 153), (2, 126655825, 133869501101308, 159), (2, 131496175, 138953153041864, 165)] (sk_cons near395 (sk_cons near396 (sk_cons near397 (sk_cons near398 (sk_cons near399 (sk_cons near400 (sk_cons near401 (sk_cons near402 (sk_cons near403 (sk_cons near404 sk_nil)))))))))) 3 806725 847275323426 63 165 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 31308190525, 33049668540877982, 199), (2, 35238554725, 37187761220490566, 211), (2, 170218975, 179622368566312, 213), (2, 179899675, 189789672447424, 225)] (sk_cons near405 (sk_cons near406 (sk_cons near407 (sk_cons near408 sk_nil)))) 3 806725 847275323426 165 235 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 806725 847275323426 235 NB (by decide +kernel) rfl (by decide))))

private theorem near410 : Good 2 85949275 91068431537272 99 NB :=
  (chkN_sound [] sk_nil 2 85949275 91068431537272 99 NB (by decide +kernel) rfl (by decide))

private theorem near411 : Good 2 91265725 96644049794656 105 NB :=
  (chkN_sound [] sk_nil 2 91265725 96644049794656 105 NB (by decide +kernel) rfl (by decide))

private theorem near412 : Good 2 10144672675 10739570033431148 109 NB :=
  (chkN_sound [] sk_nil 2 10144672675 10739570033431148 109 NB (by decide +kernel) rfl (by decide))

private theorem near413 : Good 2 11314291675 11971781668313012 115 NB :=
  (chkN_sound [] sk_nil 2 11314291675 11971781668313012 115 NB (by decide +kernel) rfl (by decide))

private theorem near414 : Good 2 107215075 113370904566808 123 NB :=
  (chkN_sound [] sk_nil 2 107215075 113370904566808 123 NB (by decide +kernel) rfl (by decide))

private theorem near415 : Good 2 112531525 118946522824192 129 NB :=
  (chkN_sound [] sk_nil 2 112531525 118946522824192 129 NB (by decide +kernel) rfl (by decide))

private theorem near416 : Good 2 15205933075 16069861087490252 133 NB :=
  (chkN_sound [] sk_nil 2 15205933075 16069861087490252 133 NB (by decide +kernel) rfl (by decide))

private theorem near417 : Good 2 16630741675 17569702398726548 139 NB :=
  (chkN_sound [] sk_nil 2 16630741675 17569702398726548 139 NB (by decide +kernel) rfl (by decide))

private theorem near418 : Good 2 18119347675 19136451129051452 145 NB :=
  (chkN_sound [] sk_nil 2 18119347675 19136451129051452 145 NB (by decide +kernel) rfl (by decide))

private theorem near419 : Good 2 19671751075 20770107278464964 151 NB :=
  (chkN_sound [] sk_nil 2 19671751075 20770107278464964 151 NB (by decide +kernel) rfl (by decide))

private theorem near420 : Good 2 160379575 169127087140648 183 NB :=
  (chkN_sound [] sk_nil 2 160379575 169127087140648 183 NB (by decide +kernel) rfl (by decide))

private theorem near421 : Good 3 886075 929269709564 69 NB :=
  (good_split (chkN_sound [(2, 85949275, 91068431537272, 99), (2, 91265725, 96644049794656, 105), (2, 10144672675, 10739570033431148, 109), (2, 11314291675, 11971781668313012, 115), (2, 107215075, 113370904566808, 123), (2, 112531525, 118946522824192, 129), (2, 15205933075, 16069861087490252, 133), (2, 16630741675, 17569702398726548, 139), (2, 18119347675, 19136451129051452, 145), (2, 19671751075, 20770107278464964, 151)] (sk_cons near410 (sk_cons near411 (sk_cons near412 (sk_cons near413 (sk_cons near414 (sk_cons near415 (sk_cons near416 (sk_cons near417 (sk_cons near418 (sk_cons near419 sk_nil)))))))))) 3 886075 929269709564 69 151 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 160379575, 169127087140648, 183)] (sk_cons near420 sk_nil) 3 886075 929269709564 151 185 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 886075 929269709564 185 NB (by decide +kernel) rfl (by decide))))

private theorem near422 : Good 2 6866724175 7266779802942296 105 NB :=
  (chkN_sound [] sk_nil 2 6866724175 7266779802942296 105 NB (by decide +kernel) rfl (by decide))

private theorem near423 : Good 2 8466737575 8943728988236672 129 NB :=
  (chkN_sound [] sk_nil 2 8466737575 8943728988236672 129 NB (by decide +kernel) rfl (by decide))

private theorem near424 : Good 2 10066750975 10620678173531048 153 NB :=
  (chkN_sound [] sk_nil 2 10066750975 10620678173531048 153 NB (by decide +kernel) rfl (by decide))

private theorem near425 : Good 2 10466754325 11039915469854642 159 NB :=
  (chkN_sound [] sk_nil 2 10466754325 11039915469854642 159 NB (by decide +kernel) rfl (by decide))

private theorem near426 : Good 2 10866757675 11459152766178236 165 NB :=
  (chkN_sound [] sk_nil 2 10866757675 11459152766178236 165 NB (by decide +kernel) rfl (by decide))

private theorem near427 : Good 2 12066767725 12716864655149018 183 NB :=
  (chkN_sound [] sk_nil 2 12066767725 12716864655149018 183 NB (by decide +kernel) rfl (by decide))

private theorem near428 : Good 2 12466771075 13136101951472612 189 NB :=
  (chkN_sound [] sk_nil 2 12466771075 13136101951472612 189 NB (by decide +kernel) rfl (by decide))

private theorem near429 : Good 3 66667225 69872882720599 73 NB :=
  (good_split (chkN_sound [(2, 6866724175, 7266779802942296, 105), (2, 8466737575, 8943728988236672, 129), (2, 10066750975, 10620678173531048, 153), (2, 10466754325, 11039915469854642, 159), (2, 10866757675, 11459152766178236, 165), (2, 12066767725, 12716864655149018, 183), (2, 12466771075, 13136101951472612, 189)] (sk_cons near422 (sk_cons near423 (sk_cons near424 (sk_cons near425 (sk_cons near426 (sk_cons near427 (sk_cons near428 sk_nil))))))) 3 66667225 69872882720599 73 191 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 66667225 69872882720599 191 NB (by decide +kernel) rfl (by decide)))

private theorem near430 : Good 2 93646225 99103881378796 99 NB :=
  (chkN_sound [] sk_nil 2 93646225 99103881378796 99 NB (by decide +kernel) rfl (by decide))

private theorem near431 : Good 2 99438775 105171465953008 105 NB :=
  (chkN_sound [] sk_nil 2 99438775 105171465953008 105 NB (by decide +kernel) rfl (by decide))

private theorem near432 : Good 2 11053150825 11687179154028014 109 NB :=
  (chkN_sound [] sk_nil 2 11053150825 11687179154028014 109 NB (by decide +kernel) rfl (by decide))

private theorem near433 : Good 2 12327511825 13028115344928866 115 NB :=
  (chkN_sound [] sk_nil 2 12327511825 13028115344928866 115 NB (by decide +kernel) rfl (by decide))

private theorem near434 : Good 2 116816425 123374219675644 123 NB :=
  (chkN_sound [] sk_nil 2 116816425 123374219675644 123 NB (by decide +kernel) rfl (by decide))

private theorem near435 : Good 2 122608975 129441804249856 129 NB :=
  (chkN_sound [] sk_nil 2 122608975 129441804249856 129 NB (by decide +kernel) rfl (by decide))

private theorem near436 : Good 2 16567658425 17487790006974686 133 NB :=
  (chkN_sound [] sk_nil 2 16567658425 17487790006974686 133 NB (by decide +kernel) rfl (by decide))

private theorem near437 : Good 2 174741925 184050065417764 183 NB :=
  (chkN_sound [] sk_nil 2 174741925 184050065417764 183 NB (by decide +kernel) rfl (by decide))

private theorem near438 : Good 2 35219669425 37086088181679446 193 NB :=
  (chkN_sound [] sk_nil 2 35219669425 37086088181679446 193 NB (by decide +kernel) rfl (by decide))

private theorem near439 : Good 2 186327025 196185234566188 195 NB :=
  (chkN_sound [] sk_nil 2 186327025 196185234566188 195 NB (by decide +kernel) rfl (by decide))

private theorem near440 : Good 2 37467178825 39446378581047914 199 NB :=
  (chkN_sound [] sk_nil 2 37467178825 39446378581047914 199 NB (by decide +kernel) rfl (by decide))

private theorem near441 : Good 3 965425 1011264095702 75 NB :=
  (good_split (chkN_sound [(2, 93646225, 99103881378796, 99), (2, 99438775, 105171465953008, 105), (2, 11053150825, 11687179154028014, 109), (2, 12327511825, 13028115344928866, 115), (2, 116816425, 123374219675644, 123), (2, 122608975, 129441804249856, 129), (2, 16567658425, 17487790006974686, 133)] (sk_cons near430 (sk_cons near431 (sk_cons near432 (sk_cons near433 (sk_cons near434 (sk_cons near435 (sk_cons near436 sk_nil))))))) 3 965425 1011264095702 75 133 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 174741925, 184050065417764, 183), (2, 35219669425, 37086088181679446, 193), (2, 186327025, 196185234566188, 195), (2, 37467178825, 39446378581047914, 199)] (sk_cons near437 (sk_cons near438 (sk_cons near439 (sk_cons near440 sk_nil)))) 3 965425 1011264095702 133 199 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 965425 1011264095702 199 NB (by decide +kernel) rfl (by decide))))

private theorem near442 : Good 3 91107025 95291142423379 85 NB :=
  (chkN_sound [] sk_nil 3 91107025 95291142423379 85 NB (by decide +kernel) rfl (by decide))

private theorem near443 : Good 3 104755225 109476171225253 91 NB :=
  (chkN_sound [] sk_nil 3 104755225 109476171225253 91 NB (by decide +kernel) rfl (by decide))

private theorem near444 : Good 2 22014559825 23159505684912422 133 NB :=
  (chkN_sound [] sk_nil 2 22014559825 23159505684912422 133 NB (by decide +kernel) rfl (by decide))

private theorem near445 : Good 2 24077342425 25321041692282378 139 NB :=
  (chkN_sound [] sk_nil 2 24077342425 25321041692282378 139 NB (by decide +kernel) rfl (by decide))

private theorem near446 : Good 2 26232488425 27579003097750622 145 NB :=
  (chkN_sound [] sk_nil 2 26232488425 27579003097750622 145 NB (by decide +kernel) rfl (by decide))

private theorem near447 : Good 2 28479997825 29933389901317154 151 NB :=
  (chkN_sound [] sk_nil 2 28479997825 29933389901317154 151 NB (by decide +kernel) rfl (by decide))

private theorem near448 : Good 2 193706575 203564729318608 153 NB :=
  (chkN_sound [] sk_nil 2 193706575 203564729318608 153 NB (by decide +kernel) rfl (by decide))

private theorem near449 : Good 2 209100475 219635629001656 165 NB :=
  (chkN_sound [] sk_nil 2 209100475 219635629001656 165 NB (by decide +kernel) rfl (by decide))

private theorem near450 : Good 3 1282825 1339241640254 99 NB :=
  (chkN_sound [(2, 22014559825, 23159505684912422, 133), (2, 24077342425, 25321041692282378, 139), (2, 26232488425, 27579003097750622, 145), (2, 28479997825, 29933389901317154, 151), (2, 193706575, 203564729318608, 153), (2, 209100475, 219635629001656, 165)] (sk_cons near444 (sk_cons near445 (sk_cons near446 (sk_cons near447 (sk_cons near448 (sk_cons near449 sk_nil)))))) 3 1282825 1339241640254 99 NB (by decide +kernel) rfl (by decide))

private theorem near451 : Good 3 1362175 1421236026392 105 NB :=
  (chkN_sound [] sk_nil 3 1362175 1421236026392 105 NB (by decide +kernel) rfl (by decide))

private theorem near452 : Good 4 13225 13665731023 25 NB :=
  (good_split (chkN_sound [(3, 489325, 519297778874, 39), (3, 22231225, 23546054552629, 43), (3, 568675, 601292165012, 45), (3, 29214025, 30843554918911, 49), (3, 37149025, 39124987918849, 55), (3, 46036225, 48390353552443, 61), (3, 806725, 847275323426, 63), (3, 886075, 929269709564, 69), (3, 66667225, 69872882720599, 73), (3, 965425, 1011264095702, 75)] (sk_cons near344 (sk_cons near345 (sk_cons near367 (sk_cons near378 (sk_cons near386 (sk_cons near394 (sk_cons near409 (sk_cons near421 (sk_cons near429 (sk_cons near441 sk_nil)))))))))) 4 13225 13665731023 25 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 91107025, 95291142423379, 85), (3, 104755225, 109476171225253, 91), (3, 1282825, 1339241640254, 99), (3, 1362175, 1421236026392, 105)] (sk_cons near442 (sk_cons near443 (sk_cons near450 (sk_cons near451 sk_nil)))) 4 13225 13665731023 75 NB (by decide +kernel) rfl (by decide)))

private theorem near453 : Good 3 678614425 708516950297198 99 NB :=
  (chkN_sound [] sk_nil 3 678614425 708516950297198 99 NB (by decide +kernel) rfl (by decide))

private theorem near454 : Good 3 720590575 751895539090904 105 NB :=
  (chkN_sound [] sk_nil 3 720590575 751895539090904 105 NB (by decide +kernel) rfl (by decide))

private theorem near455 : Good 4 6996025 7229764798951 25 NB :=
  (chkN_sound [(3, 678614425, 708516950297198, 99), (3, 720590575, 751895539090904, 105)] (sk_cons near453 (sk_cons near454 sk_nil)) 4 6996025 7229764798951 25 NB (by decide +kernel) rfl (by decide))

private theorem near456 : Good 2 75458725 80155912855564 99 NB :=
  (good_split (chkN_sound [] sk_nil 2 75458725 80155912855564 99 1749 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 75458725 80155912855564 1749 2653 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 75458725 80155912855564 2653 NB (by decide +kernel) rfl (by decide))))

private theorem near457 : Good 2 80126275 85063417724272 105 NB :=
  (good_split (chkN_sound [] sk_nil 2 80126275 85063417724272 105 1357 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 80126275 85063417724272 1357 NB (by decide +kernel) rfl (by decide)))

private theorem near458 : Good 2 94128925 99785932330396 123 NB :=
  (chkN_sound [] sk_nil 2 94128925 99785932330396 123 NB (by decide +kernel) rfl (by decide))

private theorem near459 : Good 2 98796475 104693437199104 129 NB :=
  (chkN_sound [] sk_nil 2 98796475 104693437199104 129 NB (by decide +kernel) rfl (by decide))

private theorem near460 : Good 2 15907788325 16843374626883974 145 NB :=
  (chkN_sound [] sk_nil 2 15907788325 16843374626883974 145 NB (by decide +kernel) rfl (by decide))

private theorem near461 : Good 2 17270712925 18281273553415418 151 NB :=
  (chkN_sound [] sk_nil 2 17270712925 18281273553415418 151 NB (by decide +kernel) rfl (by decide))

private theorem near462 : Good 2 117466675 124323456673936 153 NB :=
  (chkN_sound [] sk_nil 2 117466675 124323456673936 153 NB (by decide +kernel) rfl (by decide))

private theorem near463 : Good 2 122134225 129230961542644 159 NB :=
  (chkN_sound [] sk_nil 2 122134225 129230961542644 159 NB (by decide +kernel) rfl (by decide))

private theorem near464 : Good 2 126801775 134138466411352 165 NB :=
  (chkN_sound [] sk_nil 2 126801775 134138466411352 165 NB (by decide +kernel) rfl (by decide))

private theorem near465 : Good 2 23282517325 24621769843786154 175 NB :=
  (chkN_sound [] sk_nil 2 23282517325 24621769843786154 175 NB (by decide +kernel) rfl (by decide))

private theorem near466 : Good 2 164142175 173398505361016 213 NB :=
  (chkN_sound [] sk_nil 2 164142175 173398505361016 213 NB (by decide +kernel) rfl (by decide))

private theorem near467 : Good 2 173477275 183213515098432 225 NB :=
  (chkN_sound [] sk_nil 2 173477275 183213515098432 225 NB (by decide +kernel) rfl (by decide))

private theorem near468 : Good 2 187479925 197936029704556 243 NB :=
  (chkN_sound [] sk_nil 2 187479925 197936029704556 243 NB (by decide +kernel) rfl (by decide))

private theorem near469 : Good 2 196815025 207751039441972 255 NB :=
  (chkN_sound [] sk_nil 2 196815025 207751039441972 255 NB (by decide +kernel) rfl (by decide))

private theorem near470 : Good 3 777925 817917478118 39 NB :=
  (good_split (chkN_sound [(2, 75458725, 80155912855564, 99), (2, 80126275, 85063417724272, 105), (2, 94128925, 99785932330396, 123), (2, 98796475, 104693437199104, 129), (2, 15907788325, 16843374626883974, 145), (2, 17270712925, 18281273553415418, 151), (2, 117466675, 124323456673936, 153), (2, 122134225, 129230961542644, 159), (2, 126801775, 134138466411352, 165), (2, 23282517325, 24621769843786154, 175)] (sk_cons near456 (sk_cons near457 (sk_cons near458 (sk_cons near459 (sk_cons near460 (sk_cons near461 (sk_cons near462 (sk_cons near463 (sk_cons near464 (sk_cons near465 sk_nil)))))))))) 3 777925 817917478118 39 175 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 164142175, 173398505361016, 213), (2, 173477275, 183213515098432, 225), (2, 187479925, 197936029704556, 243), (2, 196815025, 207751039441972, 255)] (sk_cons near466 (sk_cons near467 (sk_cons near468 (sk_cons near469 sk_nil)))) 3 777925 817917478118 175 273 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 777925 817917478118 273 NB (by decide +kernel) rfl (by decide))))

private theorem near471 : Good 2 3428273425 3634437838161494 99 NB :=
  (chkN_sound [] sk_nil 2 3428273425 3634437838161494 99 NB (by decide +kernel) rfl (by decide))

private theorem near472 : Good 2 4488564175 4747020849843584 129 NB :=
  (chkN_sound [] sk_nil 2 4488564175 4747020849843584 129 NB (by decide +kernel) rfl (by decide))

private theorem near473 : Good 2 5336796775 5637087259189256 153 NB :=
  (chkN_sound [] sk_nil 2 5336796775 5637087259189256 153 NB (by decide +kernel) rfl (by decide))

private theorem near474 : Good 2 5548854925 5859603861525674 159 NB :=
  (chkN_sound [] sk_nil 2 5548854925 5859603861525674 159 NB (by decide +kernel) rfl (by decide))

private theorem near475 : Good 2 6609145675 6972186873207764 189 NB :=
  (chkN_sound [] sk_nil 2 6609145675 6972186873207764 189 NB (by decide +kernel) rfl (by decide))

private theorem near476 : Good 2 6821203825 7194703475544182 195 NB :=
  (chkN_sound [] sk_nil 2 6821203825 7194703475544182 195 NB (by decide +kernel) rfl (by decide))

private theorem near477 : Good 2 7457378275 7862253282553436 213 NB :=
  (chkN_sound [] sk_nil 2 7457378275 7862253282553436 213 NB (by decide +kernel) rfl (by decide))

private theorem near478 : Good 3 35343025 37086100389403 43 NB :=
  (good_split (chkN_sound [(2, 3428273425, 3634437838161494, 99), (2, 4488564175, 4747020849843584, 129), (2, 5336796775, 5637087259189256, 153), (2, 5548854925, 5859603861525674, 159), (2, 6609145675, 6972186873207764, 189), (2, 6821203825, 7194703475544182, 195), (2, 7457378275, 7862253282553436, 213)] (sk_cons near471 (sk_cons near472 (sk_cons near473 (sk_cons near474 (sk_cons near475 (sk_cons near476 (sk_cons near477 sk_nil))))))) 3 35343025 37086100389403 43 225 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 35343025 37086100389403 225 NB (by decide +kernel) rfl (by decide)))

private theorem near479 : Good 2 65997475 70082613388216 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 65997475 70082613388216 75 1449 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 65997475 70082613388216 1449 NB (by decide +kernel) rfl (by decide)))

private theorem near480 : Good 2 7161178075 7586916430445924 91 NB :=
  (chkN_sound [] sk_nil 2 7161178075 7586916430445924 91 NB (by decide +kernel) rfl (by decide))

private theorem near481 : Good 2 87695275 92812109622232 99 NB :=
  (chkN_sound [] sk_nil 2 87695275 92812109622232 99 NB (by decide +kernel) rfl (by decide))

private theorem near482 : Good 2 9222469075 9757583320794452 103 NB :=
  (chkN_sound [] sk_nil 2 9222469075 9757583320794452 103 NB (by decide +kernel) rfl (by decide))

private theorem near483 : Good 2 93119725 98494483680736 105 NB :=
  (chkN_sound [] sk_nil 2 93119725 98494483680736 105 NB (by decide +kernel) rfl (by decide))

private theorem near484 : Good 2 11544133675 12201004165951172 115 NB :=
  (chkN_sound [] sk_nil 2 11544133675 12201004165951172 115 NB (by decide +kernel) rfl (by decide))

private theorem near485 : Good 2 109393075 115541605856248 123 NB :=
  (chkN_sound [] sk_nil 2 109393075 115541605856248 123 NB (by decide +kernel) rfl (by decide))

private theorem near486 : Good 2 114817525 121223979914752 129 NB :=
  (chkN_sound [] sk_nil 2 114817525 121223979914752 129 NB (by decide +kernel) rfl (by decide))

private theorem near487 : Good 2 15514831075 16377549098951612 133 NB :=
  (chkN_sound [] sk_nil 2 15514831075 16377549098951612 133 NB (by decide +kernel) rfl (by decide))

private theorem near488 : Good 2 163637575 172365346441288 183 NB :=
  (chkN_sound [] sk_nil 2 163637575 172365346441288 183 NB (by decide +kernel) rfl (by decide))

private theorem near489 : Good 3 904075 947062343084 45 NB :=
  (good_split (chkN_sound [(2, 65997475, 70082613388216, 75), (2, 7161178075, 7586916430445924, 91), (2, 87695275, 92812109622232, 99), (2, 9222469075, 9757583320794452, 103), (2, 93119725, 98494483680736, 105), (2, 11544133675, 12201004165951172, 115), (2, 109393075, 115541605856248, 123), (2, 114817525, 121223979914752, 129), (2, 15514831075, 16377549098951612, 133)] (sk_cons near479 (sk_cons near480 (sk_cons near481 (sk_cons near482 (sk_cons near483 (sk_cons near484 (sk_cons near485 (sk_cons near486 (sk_cons near487 sk_nil))))))))) 3 904075 947062343084 45 135 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 163637575, 172365346441288, 183)] (sk_cons near488 sk_nil) 3 904075 947062343084 135 185 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 904075 947062343084 185 NB (by decide +kernel) rfl (by decide))))

private theorem near490 : Good 2 3390428425 3594919509481898 75 NB :=
  (chkN_sound [] sk_nil 2 3390428425 3594919509481898 75 NB (by decide +kernel) rfl (by decide))

private theorem near491 : Good 3 46444225 48579993371377 49 NB :=
  (chkN_sound [(2, 3390428425, 3594919509481898, 75)] (sk_cons near490 sk_nil) 3 46444225 48579993371377 49 NB (by decide +kernel) rfl (by decide))

private theorem near492 : Good 2 3602612725 3820664733442466 63 NB :=
  (chkN_sound [] sk_nil 2 3602612725 3820664733442466 63 NB (by decide +kernel) rfl (by decide))

private theorem near493 : Good 3 59059225 61623624732943 55 NB :=
  (chkN_sound [(2, 3602612725, 3820664733442466, 63)] (sk_cons near492 sk_nil) 3 59059225 61623624732943 55 NB (by decide +kernel) rfl (by decide))

private theorem near494 : Good 3 73188025 76216994474101 61 NB :=
  (chkN_sound [] sk_nil 3 73188025 76216994474101 61 NB (by decide +kernel) rfl (by decide))

private theorem near495 : Good 2 13083037525 13749321952028546 103 NB :=
  (chkN_sound [] sk_nil 2 13083037525 13749321952028546 103 NB (by decide +kernel) rfl (by decide))

private theorem near496 : Good 2 132100075 138787681550128 105 NB :=
  (chkN_sound [] sk_nil 2 132100075 138787681550128 105 NB (by decide +kernel) rfl (by decide))

private theorem near497 : Good 2 16376561725 17192324052022106 115 NB :=
  (chkN_sound [] sk_nil 2 16376561725 17192324052022106 115 NB (by decide +kernel) rfl (by decide))

private theorem near498 : Good 2 162880675 170815608061696 129 NB :=
  (chkN_sound [] sk_nil 2 162880675 170815608061696 129 NB (by decide +kernel) rfl (by decide))

private theorem near499 : Good 2 22009411525 23077455548522726 133 NB :=
  (chkN_sound [] sk_nil 2 22009411525 23077455548522726 133 NB (by decide +kernel) rfl (by decide))

private theorem near500 : Good 2 24071711725 25231333606425674 139 NB :=
  (chkN_sound [] sk_nil 2 24071711725 25231333606425674 139 NB (by decide +kernel) rfl (by decide))

private theorem near501 : Good 3 1282525 1334496937982 63 NB :=
  (good_split (chkN_sound [(2, 13083037525, 13749321952028546, 103), (2, 132100075, 138787681550128, 105), (2, 16376561725, 17192324052022106, 115), (2, 162880675, 170815608061696, 129), (2, 22009411525, 23077455548522726, 133), (2, 24071711725, 25231333606425674, 139)] (sk_cons near495 (sk_cons near496 (sk_cons near497 (sk_cons near498 (sk_cons near499 (sk_cons near500 sk_nil)))))) 3 1282525 1334496937982 63 139 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1282525 1334496937982 139 NB (by decide +kernel) rfl (by decide)))

private theorem near502 : Good 4 21025 21524144161 31 NB :=
  (good_split (chkN_sound [(3, 777925, 817917478118, 39), (3, 35343025, 37086100389403, 43), (3, 904075, 947062343084, 45), (3, 46444225, 48579993371377, 49), (3, 59059225, 61623624732943, 55), (3, 73188025, 76216994474101, 61), (3, 1282525, 1334496937982, 63)] (sk_cons near470 (sk_cons near478 (sk_cons near489 (sk_cons near491 (sk_cons near493 (sk_cons near494 (sk_cons near501 sk_nil))))))) 4 21025 21524144161 31 107 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 21025 21524144161 107 NB (by decide +kernel) rfl (by decide)))

private theorem near503 : Good 4 17682025 18102546599131 31 NB :=
  (chkN_sound [] sk_nil 4 17682025 18102546599131 31 NB (by decide +kernel) rfl (by decide))

private theorem near504 : Good 2 94850425 100315559721508 63 NB :=
  (chkN_sound [] sk_nil 2 94850425 100315559721508 63 NB (by decide +kernel) rfl (by decide))

private theorem near505 : Good 2 104179975 110023517113912 69 NB :=
  (chkN_sound [] sk_nil 2 104179975 110023517113912 69 NB (by decide +kernel) rfl (by decide))

private theorem near506 : Good 2 7838376925 8272797691226942 73 NB :=
  (chkN_sound [] sk_nil 2 7838376925 8272797691226942 73 NB (by decide +kernel) rfl (by decide))

private theorem near507 : Good 2 10711878325 11282264482872182 85 NB :=
  (chkN_sound [] sk_nil 2 10711878325 11282264482872182 85 NB (by decide +kernel) rfl (by decide))

private theorem near508 : Good 3 1554925 1617992898734 43 NB :=
  (good_split (chkN_sound [(2, 94850425, 100315559721508, 63), (2, 104179975, 110023517113912, 69), (2, 7838376925, 8272797691226942, 73), (2, 10711878325, 11282264482872182, 85)] (sk_cons near504 (sk_cons near505 (sk_cons near506 (sk_cons near507 sk_nil)))) 3 1554925 1617992898734 43 97 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1554925 1617992898734 97 NB (by decide +kernel) rfl (by decide)))

private theorem near509 : Good 2 2426275 2561743835024 63 NB :=
  (chkN_sound [] sk_nil 2 2426275 2561743835024 63 NB (by decide +kernel) rfl (by decide))

private theorem near510 : Good 2 9028169275 9534810553959328 63 NB :=
  (chkN_sound [] sk_nil 2 9028169275 9534810553959328 63 NB (by decide +kernel) rfl (by decide))

private theorem near511 : Good 2 2664925 2809654528736 69 NB :=
  (chkN_sound [] sk_nil 2 2664925 2809654528736 69 NB (by decide +kernel) rfl (by decide))

private theorem near512 : Good 3 39775 41318448952 45 NB :=
  (good_split (chkN_sound [(2, 2426275, 2561743835024, 63), (2, 9028169275, 9534810553959328, 63), (2, 2664925, 2809654528736, 69)] (sk_cons near509 (sk_cons near510 (sk_cons near511 sk_nil))) 3 39775 41318448952 45 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 39775 41318448952 75 NB (by decide +kernel) rfl (by decide)))

private theorem near513 : Good 3 2598325 2688516348854 55 NB :=
  (chkN_sound [] sk_nil 3 2598325 2688516348854 55 NB (by decide +kernel) rfl (by decide))

private theorem near514 : Good 3 209957425 216700239862712 63 NB :=
  (chkN_sound [] sk_nil 3 209957425 216700239862712 63 NB (by decide +kernel) rfl (by decide))

private theorem near515 : Good 3 61975 63855784744 69 NB :=
  (chkN_sound [] sk_nil 3 61975 63855784744 69 NB (by decide +kernel) rfl (by decide))

private theorem near516 : Good 4 925 939055658 39 NB :=
  (chkN_sound [(3, 1554925, 1617992898734, 43), (3, 39775, 41318448952, 45), (3, 2598325, 2688516348854, 55), (3, 209957425, 216700239862712, 63), (3, 61975, 63855784744, 69)] (sk_cons near508 (sk_cons near512 (sk_cons near513 (sk_cons near514 (sk_cons near515 sk_nil))))) 4 925 939055658 39 NB (by decide +kernel) rfl (by decide))

private theorem near517 : Good 2 110231575 116154858624904 63 NB :=
  (chkN_sound [] sk_nil 2 110231575 116154858624904 63 NB (by decide +kernel) rfl (by decide))

private theorem near518 : Good 2 121074025 127395651395056 69 NB :=
  (chkN_sound [] sk_nil 2 121074025 127395651395056 69 NB (by decide +kernel) rfl (by decide))

private theorem near519 : Good 2 9109465075 9579028905631196 73 NB :=
  (chkN_sound [] sk_nil 2 9109465075 9579028905631196 73 NB (by decide +kernel) rfl (by decide))

private theorem near520 : Good 2 131916475 138636444165208 75 NB :=
  (chkN_sound [] sk_nil 2 131916475 138636444165208 75 NB (by decide +kernel) rfl (by decide))

private theorem near521 : Good 2 12448939675 13063674664378316 85 NB :=
  (chkN_sound [] sk_nil 2 12448939675 13063674664378316 85 NB (by decide +kernel) rfl (by decide))

private theorem near522 : Good 2 14313841075 15008331813614612 91 NB :=
  (chkN_sound [] sk_nil 2 14313841075 15008331813614612 91 NB (by decide +kernel) rfl (by decide))

private theorem near523 : Good 2 175286275 183599615245816 99 NB :=
  (chkN_sound [] sk_nil 2 175286275 183599615245816 99 NB (by decide +kernel) rfl (by decide))

private theorem near524 : Good 3 1807075 1873465461692 45 NB :=
  (good_split (chkN_sound [(2, 110231575, 116154858624904, 63), (2, 121074025, 127395651395056, 69), (2, 9109465075, 9579028905631196, 73), (2, 131916475, 138636444165208, 75), (2, 12448939675, 13063674664378316, 85), (2, 14313841075, 15008331813614612, 91), (2, 175286275, 183599615245816, 99)] (sk_cons near517 (sk_cons near518 (sk_cons near519 (sk_cons near520 (sk_cons near521 (sk_cons near522 (sk_cons near523 sk_nil))))))) 3 1807075 1873465461692 45 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1807075 1873465461692 103 NB (by decide +kernel) rfl (by decide)))

private theorem near525 : Good 3 2563525 2639883150566 63 NB :=
  (chkN_sound [] sk_nil 3 2563525 2639883150566 63 NB (by decide +kernel) rfl (by decide))

private theorem near526 : Good 4 42025 42578760493 43 NB :=
  (chkN_sound [(3, 1807075, 1873465461692, 45), (3, 2563525, 2639883150566, 63)] (sk_cons near524 (sk_cons near525 sk_nil)) 4 42025 42578760493 43 NB (by decide +kernel) rfl (by decide))

private theorem near527 : Good 3 2374675 2454098402228 49 NB :=
  (chkN_sound [] sk_nil 3 2374675 2454098402228 49 NB (by decide +kernel) rfl (by decide))

private theorem near528 : Good 3 3019675 3113018930252 55 NB :=
  (chkN_sound [] sk_nil 3 3019675 3113018930252 55 NB (by decide +kernel) rfl (by decide))

private theorem near529 : Good 4 1075 1087327604 45 NB :=
  (chkN_sound [(3, 2374675, 2454098402228, 49), (3, 3019675, 3113018930252, 55)] (sk_cons near527 (sk_cons near528 sk_nil)) 4 1075 1087327604 45 NB (by decide +kernel) rfl (by decide))

private theorem near530 : Good 4 70225 70750430233 55 NB :=
  (chkN_sound [] sk_nil 4 70225 70750430233 55 NB (by decide +kernel) rfl (by decide))

private theorem near531 : Good 5 25 24711991 11 NB :=
  (good_split (chkN_sound [(4, 7225, 7586581237, 19), (4, 3258025, 3399406193951, 21), (4, 13225, 13665731023, 25), (4, 6996025, 7229764798951, 25), (4, 21025, 21524144161, 31), (4, 17682025, 18102546599131, 31), (4, 925, 939055658, 39), (4, 42025, 42578760493, 43), (4, 1075, 1087327604, 45), (4, 70225, 70750430233, 55)] (sk_cons near282 (sk_cons near283 (sk_cons near452 (sk_cons near455 (sk_cons near502 (sk_cons near503 (sk_cons near516 (sk_cons near526 (sk_cons near529 (sk_cons near530 sk_nil)))))))))) 5 25 24711991 11 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 5 25 24711991 55 NB (by decide +kernel) rfl (by decide)))

private theorem near532 : Good 2 5586570625 5934152376503428 279 NB :=
  (chkN_sound [] sk_nil 2 5586570625 5934152376503428 279 NB (by decide +kernel) rfl (by decide))

private theorem near533 : Good 2 5707579375 6062227607650984 285 NB :=
  (chkN_sound [] sk_nil 2 5707579375 6062227607650984 285 NB (by decide +kernel) rfl (by decide))

private theorem near534 : Good 2 6191614375 6574528532241208 309 NB :=
  (chkN_sound [] sk_nil 2 6191614375 6574528532241208 309 NB (by decide +kernel) rfl (by decide))

private theorem near535 : Good 2 6312623125 6702603763388764 315 NB :=
  (chkN_sound [] sk_nil 2 6312623125 6702603763388764 315 NB (by decide +kernel) rfl (by decide))

private theorem near536 : Good 2 6675649375 7086829456831432 333 NB :=
  (chkN_sound [] sk_nil 2 6675649375 7086829456831432 333 NB (by decide +kernel) rfl (by decide))

private theorem near537 : Good 2 6796658125 7214904687978988 339 NB :=
  (chkN_sound [] sk_nil 2 6796658125 7214904687978988 339 NB (by decide +kernel) rfl (by decide))

private theorem near538 : Good 2 7280693125 7727205612569212 363 NB :=
  (chkN_sound [] sk_nil 2 7280693125 7727205612569212 363 NB (by decide +kernel) rfl (by decide))

private theorem near539 : Good 3 20168125 21345871857926 63 NB :=
  (good_split (chkN_sound [(2, 5586570625, 5934152376503428, 279), (2, 5707579375, 6062227607650984, 285), (2, 6191614375, 6574528532241208, 309), (2, 6312623125, 6702603763388764, 315), (2, 6675649375, 7086829456831432, 333), (2, 6796658125, 7214904687978988, 339), (2, 7280693125, 7727205612569212, 363)] (sk_cons near532 (sk_cons near533 (sk_cons near534 (sk_cons near535 (sk_cons near536 (sk_cons near537 (sk_cons near538 sk_nil))))))) 3 20168125 21345871857926 63 369 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 20168125 21345871857926 369 NB (by decide +kernel) rfl (by decide)))

private theorem near540 : Good 2 4939868125 5244198711934336 225 NB :=
  (chkN_sound [] sk_nil 2 4939868125 5244198711934336 225 NB (by decide +kernel) rfl (by decide))

private theorem near541 : Good 2 5338601875 5665607537000488 243 NB :=
  (chkN_sound [] sk_nil 2 5338601875 5665607537000488 243 NB (by decide +kernel) rfl (by decide))

private theorem near542 : Good 2 5471513125 5806077145355872 249 NB :=
  (chkN_sound [] sk_nil 2 5471513125 5806077145355872 249 NB (by decide +kernel) rfl (by decide))

private theorem near543 : Good 2 5604424375 5946546753711256 255 NB :=
  (chkN_sound [] sk_nil 2 5604424375 5946546753711256 255 NB (by decide +kernel) rfl (by decide))

private theorem near544 : Good 2 6003158125 6367955578777408 273 NB :=
  (chkN_sound [] sk_nil 2 6003158125 6367955578777408 273 NB (by decide +kernel) rfl (by decide))

private theorem near545 : Good 2 6136069375 6508425187132792 279 NB :=
  (chkN_sound [] sk_nil 2 6136069375 6508425187132792 279 NB (by decide +kernel) rfl (by decide))

private theorem near546 : Good 2 6268980625 6648894795488176 285 NB :=
  (chkN_sound [] sk_nil 2 6268980625 6648894795488176 285 NB (by decide +kernel) rfl (by decide))

private theorem near547 : Good 2 6800625625 7210773228909712 309 NB :=
  (chkN_sound [] sk_nil 2 6800625625 7210773228909712 309 NB (by decide +kernel) rfl (by decide))

private theorem near548 : Good 2 6933536875 7351242837265096 315 NB :=
  (chkN_sound [] sk_nil 2 6933536875 7351242837265096 315 NB (by decide +kernel) rfl (by decide))

private theorem near549 : Good 2 7332270625 7772651662331248 333 NB :=
  (chkN_sound [] sk_nil 2 7332270625 7772651662331248 333 NB (by decide +kernel) rfl (by decide))

private theorem near550 : Good 3 22151875 23411601392564 69 NB :=
  (good_split (chkN_sound [(2, 4939868125, 5244198711934336, 225), (2, 5338601875, 5665607537000488, 243), (2, 5471513125, 5806077145355872, 249), (2, 5604424375, 5946546753711256, 255), (2, 6003158125, 6367955578777408, 273), (2, 6136069375, 6508425187132792, 279), (2, 6268980625, 6648894795488176, 285), (2, 6800625625, 7210773228909712, 309), (2, 6933536875, 7351242837265096, 315), (2, 7332270625, 7772651662331248, 333)] (sk_cons near540 (sk_cons near541 (sk_cons near542 (sk_cons near543 (sk_cons near544 (sk_cons near545 (sk_cons near546 (sk_cons near547 (sk_cons near548 (sk_cons near549 sk_nil)))))))))) 3 22151875 23411601392564 69 333 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 22151875 23411601392564 333 NB (by decide +kernel) rfl (by decide)))

private theorem near551 : Good 2 3934106875 4178282272061128 165 NB :=
  (chkN_sound [] sk_nil 2 3934106875 4178282272061128 165 NB (by decide +kernel) rfl (by decide))

private theorem near552 : Good 2 4513361875 4789738214313976 189 NB :=
  (chkN_sound [] sk_nil 2 4513361875 4789738214313976 189 NB (by decide +kernel) rfl (by decide))

private theorem near553 : Good 2 4658175625 4942602199877188 195 NB :=
  (chkN_sound [] sk_nil 2 4658175625 4942602199877188 195 NB (by decide +kernel) rfl (by decide))

private theorem near554 : Good 2 5961499375 6318378069946096 249 NB :=
  (chkN_sound [] sk_nil 2 5961499375 6318378069946096 249 NB (by decide +kernel) rfl (by decide))

private theorem near555 : Good 2 6106313125 6471242055509308 255 NB :=
  (chkN_sound [] sk_nil 2 6106313125 6471242055509308 255 NB (by decide +kernel) rfl (by decide))

private theorem near556 : Good 2 6540754375 6929834012198944 273 NB :=
  (chkN_sound [] sk_nil 2 6540754375 6929834012198944 273 NB (by decide +kernel) rfl (by decide))

private theorem near557 : Good 2 6685568125 7082697997762156 279 NB :=
  (chkN_sound [] sk_nil 2 6685568125 7082697997762156 279 NB (by decide +kernel) rfl (by decide))

private theorem near558 : Good 2 6830381875 7235561983325368 285 NB :=
  (chkN_sound [] sk_nil 2 6830381875 7235561983325368 285 NB (by decide +kernel) rfl (by decide))

private theorem near559 : Good 2 7409636875 7847017925578216 309 NB :=
  (chkN_sound [] sk_nil 2 7409636875 7847017925578216 309 NB (by decide +kernel) rfl (by decide))

private theorem near560 : Good 2 7554450625 7999881911141428 315 NB :=
  (chkN_sound [] sk_nil 2 7554450625 7999881911141428 315 NB (by decide +kernel) rfl (by decide))

private theorem near561 : Good 2 7988891875 8458473867831064 333 NB :=
  (chkN_sound [] sk_nil 2 7988891875 8458473867831064 333 NB (by decide +kernel) rfl (by decide))

private theorem near562 : Good 2 8133705625 8611337853394276 339 NB :=
  (chkN_sound [] sk_nil 2 8133705625 8611337853394276 339 NB (by decide +kernel) rfl (by decide))

private theorem near563 : Good 2 8712960625 9222793795647124 363 NB :=
  (chkN_sound [] sk_nil 2 8712960625 9222793795647124 363 NB (by decide +kernel) rfl (by decide))

private theorem near564 : Good 3 24135625 25477330927202 75 NB :=
  (good_split (chkN_sound [(2, 3934106875, 4178282272061128, 165), (2, 4513361875, 4789738214313976, 189), (2, 4658175625, 4942602199877188, 195)] (sk_cons near551 (sk_cons near552 (sk_cons near553 sk_nil))) 3 24135625 25477330927202 75 209 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 5961499375, 6318378069946096, 249), (2, 6106313125, 6471242055509308, 255), (2, 6540754375, 6929834012198944, 273), (2, 6685568125, 7082697997762156, 279), (2, 6830381875, 7235561983325368, 285), (2, 7409636875, 7847017925578216, 309), (2, 7554450625, 7999881911141428, 315), (2, 7988891875, 8458473867831064, 333), (2, 8133705625, 8611337853394276, 339), (2, 8712960625, 9222793795647124, 363)] (sk_cons near554 (sk_cons near555 (sk_cons near556 (sk_cons near557 (sk_cons near558 (sk_cons near559 (sk_cons near560 (sk_cons near561 (sk_cons near562 (sk_cons near563 sk_nil)))))))))) 3 24135625 25477330927202 209 363 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 24135625 25477330927202 363 NB (by decide +kernel) rfl (by decide))))

private theorem near565 : Good 2 4072969375 4318751880416512 129 NB :=
  (chkN_sound [] sk_nil 2 4072969375 4318751880416512 129 NB (by decide +kernel) rfl (by decide))

private theorem near566 : Good 2 4842664375 5128517857994608 153 NB :=
  (chkN_sound [] sk_nil 2 4842664375 5128517857994608 153 NB (by decide +kernel) rfl (by decide))

private theorem near567 : Good 2 5035088125 5330959352389132 159 NB :=
  (chkN_sound [] sk_nil 2 5035088125 5330959352389132 159 NB (by decide +kernel) rfl (by decide))

private theorem near568 : Good 2 5227511875 5533400846783656 165 NB :=
  (chkN_sound [] sk_nil 2 5227511875 5533400846783656 165 NB (by decide +kernel) rfl (by decide))

private theorem near569 : Good 2 5804783125 6140725329967228 183 NB :=
  (chkN_sound [] sk_nil 2 5804783125 6140725329967228 183 NB (by decide +kernel) rfl (by decide))

private theorem near570 : Good 2 5997206875 6343166824361752 189 NB :=
  (chkN_sound [] sk_nil 2 5997206875 6343166824361752 189 NB (by decide +kernel) rfl (by decide))

private theorem near571 : Good 2 6766901875 7152932801939848 213 NB :=
  (chkN_sound [] sk_nil 2 6766901875 7152932801939848 213 NB (by decide +kernel) rfl (by decide))

private theorem near572 : Good 2 7151749375 7557815790728896 225 NB :=
  (chkN_sound [] sk_nil 2 7151749375 7557815790728896 225 NB (by decide +kernel) rfl (by decide))

private theorem near573 : Good 2 7921444375 8367581768306992 249 NB :=
  (chkN_sound [] sk_nil 2 7921444375 8367581768306992 249 NB (by decide +kernel) rfl (by decide))

private theorem near574 : Good 2 8113868125 8570023262701516 255 NB :=
  (chkN_sound [] sk_nil 2 8113868125 8570023262701516 255 NB (by decide +kernel) rfl (by decide))

private theorem near575 : Good 3 32070625 33740249065754 99 NB :=
  (good_split (chkN_sound [(2, 4072969375, 4318751880416512, 129), (2, 4842664375, 5128517857994608, 153), (2, 5035088125, 5330959352389132, 159), (2, 5227511875, 5533400846783656, 165), (2, 5804783125, 6140725329967228, 183), (2, 5997206875, 6343166824361752, 189), (2, 6766901875, 7152932801939848, 213), (2, 7151749375, 7557815790728896, 225), (2, 7921444375, 8367581768306992, 249), (2, 8113868125, 8570023262701516, 255)] (sk_cons near565 (sk_cons near566 (sk_cons near567 (sk_cons near568 (sk_cons near569 (sk_cons near570 (sk_cons near571 (sk_cons near572 (sk_cons near573 (sk_cons near574 sk_nil)))))))))) 3 32070625 33740249065754 99 255 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 32070625 33740249065754 255 NB (by decide +kernel) rfl (by decide)))

private theorem near576 : Good 2 5142210625 5442508747259584 153 NB :=
  (chkN_sound [] sk_nil 2 5142210625 5442508747259584 153 NB (by decide +kernel) rfl (by decide))

private theorem near577 : Good 2 5346536875 5657344618861936 159 NB :=
  (chkN_sound [] sk_nil 2 5346536875 5657344618861936 159 NB (by decide +kernel) rfl (by decide))

private theorem near578 : Good 2 5550863125 5872180490464288 165 NB :=
  (chkN_sound [] sk_nil 2 5550863125 5872180490464288 165 NB (by decide +kernel) rfl (by decide))

private theorem near579 : Good 2 8615756875 9094718564499568 255 NB :=
  (chkN_sound [] sk_nil 2 8615756875 9094718564499568 255 NB (by decide +kernel) rfl (by decide))

private theorem near580 : Good 3 34054375 35805978600392 105 NB :=
  (good_split (chkN_sound [(2, 5142210625, 5442508747259584, 153), (2, 5346536875, 5657344618861936, 159), (2, 5550863125, 5872180490464288, 165)] (sk_cons near576 (sk_cons near577 (sk_cons near578 sk_nil))) 3 34054375 35805978600392 105 175 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 8615756875, 9094718564499568, 255)] (sk_cons near579 sk_nil) 3 34054375 35805978600392 175 275 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 34054375 35805978600392 275 NB (by decide +kernel) rfl (by decide))))

private theorem near581 : Good 2 7241018125 7644576431183692 183 NB :=
  (chkN_sound [] sk_nil 2 7241018125 7644576431183692 183 NB (by decide +kernel) rfl (by decide))

private theorem near582 : Good 2 7721085625 8148614437635364 195 NB :=
  (chkN_sound [] sk_nil 2 7721085625 8148614437635364 195 NB (by decide +kernel) rfl (by decide))

private theorem near583 : Good 3 40005625 42003167204306 123 NB :=
  (good_split (chkN_sound [(2, 7241018125, 7644576431183692, 183), (2, 7721085625, 8148614437635364, 195)] (sk_cons near581 (sk_cons near582 sk_nil)) 3 40005625 42003167204306 123 199 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 40005625 42003167204306 199 NB (by decide +kernel) rfl (by decide)))

private theorem near584 : Good 3 41989375 44068896738944 129 NB :=
  (chkN_sound [] sk_nil 3 41989375 44068896738944 129 NB (by decide +kernel) rfl (by decide))

private theorem near585 : Good 4 330625 344288255773 25 NB :=
  (good_split (chkN_sound [(3, 20168125, 21345871857926, 63), (3, 22151875, 23411601392564, 69), (3, 24135625, 25477330927202, 75), (3, 32070625, 33740249065754, 99), (3, 34054375, 35805978600392, 105), (3, 40005625, 42003167204306, 123), (3, 41989375, 44068896738944, 129)] (sk_cons near539 (sk_cons near550 (sk_cons near564 (sk_cons near575 (sk_cons near580 (sk_cons near583 (sk_cons near584 sk_nil))))))) 4 330625 344288255773 25 165 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 330625 344288255773 165 NB (by decide +kernel) rfl (by decide)))

private theorem near586 : Good 3 19448125 20606243561618 39 NB :=
  (chkN_sound [] sk_nil 3 19448125 20606243561618 39 NB (by decide +kernel) rfl (by decide))

private theorem near587 : Good 2 3684105625 3913017198437776 165 NB :=
  (chkN_sound [] sk_nil 2 3684105625 3913017198437776 165 NB (by decide +kernel) rfl (by decide))

private theorem near588 : Good 2 4090939375 4342494695827288 183 NB :=
  (chkN_sound [] sk_nil 2 4090939375 4342494695827288 183 NB (by decide +kernel) rfl (by decide))

private theorem near589 : Good 2 4226550625 4485653861623792 189 NB :=
  (chkN_sound [] sk_nil 2 4226550625 4485653861623792 189 NB (by decide +kernel) rfl (by decide))

private theorem near590 : Good 2 4362161875 4628813027420296 195 NB :=
  (chkN_sound [] sk_nil 2 4362161875 4628813027420296 195 NB (by decide +kernel) rfl (by decide))

private theorem near591 : Good 2 4768995625 5058290524809808 213 NB :=
  (chkN_sound [] sk_nil 2 4768995625 5058290524809808 213 NB (by decide +kernel) rfl (by decide))

private theorem near592 : Good 2 5040218125 5344608856402816 225 NB :=
  (chkN_sound [] sk_nil 2 5040218125 5344608856402816 225 NB (by decide +kernel) rfl (by decide))

private theorem near593 : Good 2 5447051875 5774086353792328 243 NB :=
  (chkN_sound [] sk_nil 2 5447051875 5774086353792328 243 NB (by decide +kernel) rfl (by decide))

private theorem near594 : Good 2 5582663125 5917245519588832 249 NB :=
  (chkN_sound [] sk_nil 2 5582663125 5917245519588832 249 NB (by decide +kernel) rfl (by decide))

private theorem near595 : Good 2 5718274375 6060404685385336 255 NB :=
  (chkN_sound [] sk_nil 2 5718274375 6060404685385336 255 NB (by decide +kernel) rfl (by decide))

private theorem near596 : Good 2 6125108125 6489882182774848 273 NB :=
  (chkN_sound [] sk_nil 2 6125108125 6489882182774848 273 NB (by decide +kernel) rfl (by decide))

private theorem near597 : Good 2 7074386875 7491996343350376 315 NB :=
  (chkN_sound [] sk_nil 2 7074386875 7491996343350376 315 NB (by decide +kernel) rfl (by decide))

private theorem near598 : Good 2 7481220625 7921473840739888 333 NB :=
  (chkN_sound [] sk_nil 2 7481220625 7921473840739888 333 NB (by decide +kernel) rfl (by decide))

private theorem near599 : Good 2 7616831875 8064633006536392 339 NB :=
  (chkN_sound [] sk_nil 2 7616831875 8064633006536392 339 NB (by decide +kernel) rfl (by decide))

private theorem near600 : Good 2 8159276875 8637269669722408 363 NB :=
  (chkN_sound [] sk_nil 2 8159276875 8637269669722408 363 NB (by decide +kernel) rfl (by decide))

private theorem near601 : Good 2 8430499375 8923588001315416 375 NB :=
  (chkN_sound [] sk_nil 2 8430499375 8923588001315416 375 NB (by decide +kernel) rfl (by decide))

private theorem near602 : Good 3 22601875 23859860966084 45 NB :=
  (good_split (chkN_sound [(2, 3684105625, 3913017198437776, 165), (2, 4090939375, 4342494695827288, 183), (2, 4226550625, 4485653861623792, 189), (2, 4362161875, 4628813027420296, 195), (2, 4768995625, 5058290524809808, 213), (2, 5040218125, 5344608856402816, 225), (2, 5447051875, 5774086353792328, 243), (2, 5582663125, 5917245519588832, 249), (2, 5718274375, 6060404685385336, 255), (2, 6125108125, 6489882182774848, 273)] (sk_cons near587 (sk_cons near588 (sk_cons near589 (sk_cons near590 (sk_cons near591 (sk_cons near592 (sk_cons near593 (sk_cons near594 (sk_cons near595 (sk_cons near596 sk_nil)))))))))) 3 22601875 23859860966084 45 273 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 7074386875, 7491996343350376, 315), (2, 7481220625, 7921473840739888, 333), (2, 7616831875, 8064633006536392, 339), (2, 8159276875, 8637269669722408, 363), (2, 8430499375, 8923588001315416, 375)] (sk_cons near597 (sk_cons near598 (sk_cons near599 (sk_cons near600 (sk_cons near601 sk_nil))))) 3 22601875 23859860966084 273 377 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 22601875 23859860966084 377 NB (by decide +kernel) rfl (by decide))))

private theorem near603 : Good 2 4072016875 4303451286973696 129 NB :=
  (chkN_sound [] sk_nil 2 4072016875 4303451286973696 129 NB (by decide +kernel) rfl (by decide))

private theorem near604 : Good 2 4841531875 5110348403281264 153 NB :=
  (chkN_sound [] sk_nil 2 4841531875 5110348403281264 153 NB (by decide +kernel) rfl (by decide))

private theorem near605 : Good 2 5033910625 5312072682358156 159 NB :=
  (chkN_sound [] sk_nil 2 5033910625 5312072682358156 159 NB (by decide +kernel) rfl (by decide))

private theorem near606 : Good 2 5226289375 5513796961435048 165 NB :=
  (chkN_sound [] sk_nil 2 5226289375 5513796961435048 165 NB (by decide +kernel) rfl (by decide))

private theorem near607 : Good 2 5995804375 6320694077742616 189 NB :=
  (chkN_sound [] sk_nil 2 5995804375 6320694077742616 189 NB (by decide +kernel) rfl (by decide))

private theorem near608 : Good 2 6188183125 6522418356819508 195 NB :=
  (chkN_sound [] sk_nil 2 6188183125 6522418356819508 195 NB (by decide +kernel) rfl (by decide))

private theorem near609 : Good 3 32063125 33620713179482 63 NB :=
  (good_split (chkN_sound [(2, 4072016875, 4303451286973696, 129), (2, 4841531875, 5110348403281264, 153), (2, 5033910625, 5312072682358156, 159), (2, 5226289375, 5513796961435048, 165), (2, 5995804375, 6320694077742616, 189), (2, 6188183125, 6522418356819508, 195)] (sk_cons near603 (sk_cons near604 (sk_cons near605 (sk_cons near606 (sk_cons near607 (sk_cons near608 sk_nil)))))) 3 32063125 33620713179482 63 209 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 32063125 33620713179482 209 NB (by decide +kernel) rfl (by decide)))

private theorem near610 : Good 3 38370625 40127947988414 75 NB :=
  (chkN_sound [] sk_nil 3 38370625 40127947988414 75 NB (by decide +kernel) rfl (by decide))

private theorem near611 : Good 4 525625 542269567411 31 NB :=
  (chkN_sound [(3, 19448125, 20606243561618, 39), (3, 22601875, 23859860966084, 45), (3, 32063125, 33620713179482, 63), (3, 38370625, 40127947988414, 75)] (sk_cons near586 (sk_cons near602 (sk_cons near609 (sk_cons near610 sk_nil)))) 4 525625 542269567411 31 NB (by decide +kernel) rfl (by decide))

private theorem near612 : Good 2 112549375 119615576862848 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 112549375 119615576862848 159 1879 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 112549375 119615576862848 1879 3599 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 112549375 119615576862848 3599 NB (by decide +kernel) rfl (by decide))))

private theorem near613 : Good 2 116850625 124157940541184 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 116850625 124157940541184 165 1885 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 116850625 124157940541184 1885 3345 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 116850625 124157940541184 3345 NB (by decide +kernel) rfl (by decide))))

private theorem near614 : Good 2 129754375 137785031576192 183 NB :=
  (good_split (chkN_sound [] sk_nil 2 129754375 137785031576192 183 1507 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 129754375 137785031576192 1507 NB (by decide +kernel) rfl (by decide)))

private theorem near615 : Good 2 134055625 142327395254528 189 NB :=
  (good_split (chkN_sound [] sk_nil 2 134055625 142327395254528 189 1455 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 134055625 142327395254528 1455 NB (by decide +kernel) rfl (by decide)))

private theorem near616 : Good 2 138356875 146869758932864 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 138356875 146869758932864 195 1375 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 138356875 146869758932864 1375 NB (by decide +kernel) rfl (by decide)))

private theorem near617 : Good 2 151260625 160496849967872 213 NB :=
  (chkN_sound [] sk_nil 2 151260625 160496849967872 213 NB (by decide +kernel) rfl (by decide))

private theorem near618 : Good 2 159863125 169581577324544 225 NB :=
  (chkN_sound [] sk_nil 2 159863125 169581577324544 225 NB (by decide +kernel) rfl (by decide))

private theorem near619 : Good 2 172766875 183208668359552 243 NB :=
  (chkN_sound [] sk_nil 2 172766875 183208668359552 243 NB (by decide +kernel) rfl (by decide))

private theorem near620 : Good 2 181369375 192293395716224 255 NB :=
  (chkN_sound [] sk_nil 2 181369375 192293395716224 255 NB (by decide +kernel) rfl (by decide))

private theorem near621 : Good 2 198574375 210462850429568 279 NB :=
  (chkN_sound [] sk_nil 2 198574375 210462850429568 279 NB (by decide +kernel) rfl (by decide))

private theorem near622 : Good 2 224381875 237717032499584 315 NB :=
  (chkN_sound [] sk_nil 2 224381875 237717032499584 315 NB (by decide +kernel) rfl (by decide))

private theorem near623 : Good 2 237285625 251344123534592 333 NB :=
  (chkN_sound [] sk_nil 2 237285625 251344123534592 333 NB (by decide +kernel) rfl (by decide))

private theorem near624 : Good 2 241586875 255886487212928 339 NB :=
  (chkN_sound [] sk_nil 2 241586875 255886487212928 339 NB (by decide +kernel) rfl (by decide))

private theorem near625 : Good 2 258791875 274055941926272 363 NB :=
  (chkN_sound [] sk_nil 2 258791875 274055941926272 363 NB (by decide +kernel) rfl (by decide))

private theorem near626 : Good 2 263093125 278598305604608 369 NB :=
  (chkN_sound [] sk_nil 2 263093125 278598305604608 369 NB (by decide +kernel) rfl (by decide))

private theorem near627 : Good 3 716875 757060613056 39 NB :=
  (good_split (chkN_sound [(2, 112549375, 119615576862848, 159), (2, 116850625, 124157940541184, 165), (2, 129754375, 137785031576192, 183), (2, 134055625, 142327395254528, 189), (2, 138356875, 146869758932864, 195), (2, 151260625, 160496849967872, 213), (2, 159863125, 169581577324544, 225), (2, 172766875, 183208668359552, 243), (2, 181369375, 192293395716224, 255), (2, 198574375, 210462850429568, 279)] (sk_cons near612 (sk_cons near613 (sk_cons near614 (sk_cons near615 (sk_cons near616 (sk_cons near617 (sk_cons near618 (sk_cons near619 (sk_cons near620 (sk_cons near621 sk_nil)))))))))) 3 716875 757060613056 39 279 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 224381875, 237717032499584, 315), (2, 237285625, 251344123534592, 333), (2, 241586875, 255886487212928, 339), (2, 258791875, 274055941926272, 363), (2, 263093125, 278598305604608, 369)] (sk_cons near622 (sk_cons near623 (sk_cons near624 (sk_cons near625 (sk_cons near626 sk_nil))))) 3 716875 757060613056 279 375 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 716875 757060613056 375 NB (by decide +kernel) rfl (by decide))))

private theorem near628 : Good 2 4917975625 5217661745181952 153 NB :=
  (chkN_sound [] sk_nil 2 4917975625 5217661745181952 153 NB (by decide +kernel) rfl (by decide))

private theorem near629 : Good 2 5113391875 5423622077228608 159 NB :=
  (chkN_sound [] sk_nil 2 5113391875 5423622077228608 159 NB (by decide +kernel) rfl (by decide))

private theorem near630 : Good 2 5895056875 6247463405415232 183 NB :=
  (chkN_sound [] sk_nil 2 5895056875 6247463405415232 183 NB (by decide +kernel) rfl (by decide))

private theorem near631 : Good 2 6090473125 6453423737461888 189 NB :=
  (chkN_sound [] sk_nil 2 6090473125 6453423737461888 189 NB (by decide +kernel) rfl (by decide))

private theorem near632 : Good 2 6285889375 6659384069508544 195 NB :=
  (chkN_sound [] sk_nil 2 6285889375 6659384069508544 195 NB (by decide +kernel) rfl (by decide))

private theorem near633 : Good 2 6872138125 7277265065648512 213 NB :=
  (chkN_sound [] sk_nil 2 6872138125 7277265065648512 213 NB (by decide +kernel) rfl (by decide))

private theorem near634 : Good 2 7262970625 7689185729741824 225 NB :=
  (chkN_sound [] sk_nil 2 7262970625 7689185729741824 225 NB (by decide +kernel) rfl (by decide))

private theorem near635 : Good 2 7849219375 8307066725881792 243 NB :=
  (chkN_sound [] sk_nil 2 7849219375 8307066725881792 243 NB (by decide +kernel) rfl (by decide))

private theorem near636 : Good 2 8826300625 9336868386115072 273 NB :=
  (chkN_sound [] sk_nil 2 8826300625 9336868386115072 273 NB (by decide +kernel) rfl (by decide))

private theorem near637 : Good 2 9021716875 9542828718161728 279 NB :=
  (chkN_sound [] sk_nil 2 9021716875 9542828718161728 279 NB (by decide +kernel) rfl (by decide))

private theorem near638 : Good 3 32569375 34326722007776 43 NB :=
  (good_split (chkN_sound [(2, 4917975625, 5217661745181952, 153), (2, 5113391875, 5423622077228608, 159), (2, 5895056875, 6247463405415232, 183), (2, 6090473125, 6453423737461888, 189), (2, 6285889375, 6659384069508544, 195), (2, 6872138125, 7277265065648512, 213), (2, 7262970625, 7689185729741824, 225), (2, 7849219375, 8307066725881792, 243), (2, 8826300625, 9336868386115072, 273), (2, 9021716875, 9542828718161728, 279)] (sk_cons near628 (sk_cons near629 (sk_cons near630 (sk_cons near631 (sk_cons near632 (sk_cons near633 (sk_cons near634 (sk_cons near635 (sk_cons near636 (sk_cons near637 sk_nil)))))))))) 3 32569375 34326722007776 43 279 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 32569375 34326722007776 279 NB (by decide +kernel) rfl (by decide)))

private theorem near639 : Good 2 85811875 91166035930112 105 NB :=
  (good_split (chkN_sound [] sk_nil 2 85811875 91166035930112 105 1825 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 85811875 91166035930112 1825 2889 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 85811875 91166035930112 2889 3795 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 85811875 91166035930112 3795 NB (by decide +kernel) rfl (by decide)))))

private theorem near640 : Good 2 105806875 112204351913984 129 NB :=
  (chkN_sound [] sk_nil 2 105806875 112204351913984 129 NB (by decide +kernel) rfl (by decide))

private theorem near641 : Good 2 125801875 133242667897856 153 NB :=
  (chkN_sound [] sk_nil 2 125801875 133242667897856 153 NB (by decide +kernel) rfl (by decide))

private theorem near642 : Good 2 130800625 138502246893824 159 NB :=
  (chkN_sound [] sk_nil 2 130800625 138502246893824 159 NB (by decide +kernel) rfl (by decide))

private theorem near643 : Good 2 135799375 143761825889792 165 NB :=
  (chkN_sound [] sk_nil 2 135799375 143761825889792 165 NB (by decide +kernel) rfl (by decide))

private theorem near644 : Good 2 23235023125 24594667981645696 169 NB :=
  (chkN_sound [] sk_nil 2 23235023125 24594667981645696 169 NB (by decide +kernel) rfl (by decide))

private theorem near645 : Good 2 26694158125 28244815804847488 181 NB :=
  (chkN_sound [] sk_nil 2 26694158125 28244815804847488 181 NB (by decide +kernel) rfl (by decide))

private theorem near646 : Good 2 185786875 196357615849472 225 NB :=
  (chkN_sound [] sk_nil 2 185786875 196357615849472 225 NB (by decide +kernel) rfl (by decide))

private theorem near647 : Good 3 833125 876596499328 45 NB :=
  (good_split (chkN_sound [(2, 85811875, 91166035930112, 105), (2, 105806875, 112204351913984, 129), (2, 125801875, 133242667897856, 153), (2, 130800625, 138502246893824, 159), (2, 135799375, 143761825889792, 165), (2, 23235023125, 24594667981645696, 169), (2, 26694158125, 28244815804847488, 181)] (sk_cons near639 (sk_cons near640 (sk_cons near641 (sk_cons near642 (sk_cons near643 (sk_cons near644 (sk_cons near645 sk_nil))))))) 3 833125 876596499328 45 181 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 185786875, 196357615849472, 225)] (sk_cons near646 sk_nil) 3 833125 876596499328 181 225 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 833125 876596499328 225 NB (by decide +kernel) rfl (by decide))))

private theorem near648 : Good 2 5178724375 5485780738090048 123 NB :=
  (chkN_sound [] sk_nil 2 5178724375 5485780738090048 123 NB (by decide +kernel) rfl (by decide))

private theorem near649 : Good 2 5435520625 5755573233405952 129 NB :=
  (chkN_sound [] sk_nil 2 5435520625 5755573233405952 129 NB (by decide +kernel) rfl (by decide))

private theorem near650 : Good 2 6462705625 6834743214669568 153 NB :=
  (chkN_sound [] sk_nil 2 6462705625 6834743214669568 153 NB (by decide +kernel) rfl (by decide))

private theorem near651 : Good 2 6719501875 7104535709985472 159 NB :=
  (chkN_sound [] sk_nil 2 6719501875 7104535709985472 159 NB (by decide +kernel) rfl (by decide))

private theorem near652 : Good 2 6976298125 7374328205301376 165 NB :=
  (chkN_sound [] sk_nil 2 6976298125 7374328205301376 165 NB (by decide +kernel) rfl (by decide))

private theorem near653 : Good 2 8260279375 8723290681880896 195 NB :=
  (chkN_sound [] sk_nil 2 8260279375 8723290681880896 195 NB (by decide +kernel) rfl (by decide))

private theorem near654 : Good 2 9030668125 9532668167828608 213 NB :=
  (chkN_sound [] sk_nil 2 9030668125 9532668167828608 213 NB (by decide +kernel) rfl (by decide))

private theorem near655 : Good 2 9544260625 10072253158460416 225 NB :=
  (chkN_sound [] sk_nil 2 9544260625 10072253158460416 225 NB (by decide +kernel) rfl (by decide))

private theorem near656 : Good 3 42799375 44965415885984 49 NB :=
  (good_split (chkN_sound [(2, 5178724375, 5485780738090048, 123), (2, 5435520625, 5755573233405952, 129), (2, 6462705625, 6834743214669568, 153), (2, 6719501875, 7104535709985472, 159), (2, 6976298125, 7374328205301376, 165), (2, 8260279375, 8723290681880896, 195), (2, 9030668125, 9532668167828608, 213), (2, 9544260625, 10072253158460416, 225)] (sk_cons near648 (sk_cons near649 (sk_cons near650 (sk_cons near651 (sk_cons near652 (sk_cons near653 (sk_cons near654 (sk_cons near655 sk_nil)))))))) 3 42799375 44965415885984 49 233 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 42799375 44965415885984 233 NB (by decide +kernel) rfl (by decide)))

private theorem near657 : Good 2 5605710625 5932008201543424 105 NB :=
  (chkN_sound [] sk_nil 2 5605710625 5932008201543424 105 NB (by decide +kernel) rfl (by decide))

private theorem near658 : Good 2 6585349375 6958701928733632 123 NB :=
  (chkN_sound [] sk_nil 2 6585349375 6958701928733632 123 NB (by decide +kernel) rfl (by decide))

private theorem near659 : Good 3 54424375 57038540399456 55 NB :=
  (good_split (chkN_sound [(2, 5605710625, 5932008201543424, 105), (2, 6585349375, 6958701928733632, 123)] (sk_cons near657 (sk_cons near658 sk_nil)) 3 54424375 57038540399456 55 143 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 54424375 57038540399456 143 NB (by decide +kernel) rfl (by decide)))

private theorem near660 : Good 2 6542104375 6913517363722816 99 NB :=
  (chkN_sound [] sk_nil 2 6542104375 6913517363722816 99 NB (by decide +kernel) rfl (by decide))

private theorem near661 : Good 2 6946770625 7336793937011968 105 NB :=
  (chkN_sound [] sk_nil 2 6946770625 7336793937011968 105 NB (by decide +kernel) rfl (by decide))

private theorem near662 : Good 2 8565435625 9029900230168576 129 NB :=
  (chkN_sound [] sk_nil 2 8565435625 9029900230168576 129 NB (by decide +kernel) rfl (by decide))

private theorem near663 : Good 2 10184100625 10723006523325184 153 NB :=
  (chkN_sound [] sk_nil 2 10184100625 10723006523325184 153 NB (by decide +kernel) rfl (by decide))

private theorem near664 : Good 2 10588766875 11146283096614336 159 NB :=
  (chkN_sound [] sk_nil 2 10588766875 11146283096614336 159 NB (by decide +kernel) rfl (by decide))

private theorem near665 : Good 2 10993433125 11569559669903488 165 NB :=
  (chkN_sound [] sk_nil 2 10993433125 11569559669903488 165 NB (by decide +kernel) rfl (by decide))

private theorem near666 : Good 3 67444375 70546095548192 61 NB :=
  (chkN_sound [(2, 6542104375, 6913517363722816, 99), (2, 6946770625, 7336793937011968, 105), (2, 8565435625, 9029900230168576, 129), (2, 10184100625, 10723006523325184, 153), (2, 10588766875, 11146283096614336, 159), (2, 10993433125, 11569559669903488, 165)] (sk_cons near660 (sk_cons near661 (sk_cons near662 (sk_cons near663 (sk_cons near664 (sk_cons near665 sk_nil)))))) 3 67444375 70546095548192 61 NB (by decide +kernel) rfl (by decide))

private theorem near667 : Good 2 125918125 132764524352768 99 NB :=
  (chkN_sound [] sk_nil 2 125918125 132764524352768 99 NB (by decide +kernel) rfl (by decide))

private theorem near668 : Good 2 133706875 140892964619264 105 NB :=
  (chkN_sound [] sk_nil 2 133706875 140892964619264 105 NB (by decide +kernel) rfl (by decide))

private theorem near669 : Good 2 14862233125 15656730693315712 109 NB :=
  (chkN_sound [] sk_nil 2 14862233125 15656730693315712 109 NB (by decide +kernel) rfl (by decide))

private theorem near670 : Good 2 16575758125 17453115992211328 115 NB :=
  (chkN_sound [] sk_nil 2 16575758125 17453115992211328 115 NB (by decide +kernel) rfl (by decide))

private theorem near671 : Good 2 157073125 165278285418752 123 NB :=
  (chkN_sound [] sk_nil 2 157073125 165278285418752 123 NB (by decide +kernel) rfl (by decide))

private theorem near672 : Good 2 164861875 173406725685248 129 NB :=
  (chkN_sound [] sk_nil 2 164861875 173406725685248 129 NB (by decide +kernel) rfl (by decide))

private theorem near673 : Good 2 22277123125 23427519588085888 133 NB :=
  (chkN_sound [] sk_nil 2 22277123125 23427519588085888 133 NB (by decide +kernel) rfl (by decide))

private theorem near674 : Good 2 24364508125 25614070019773312 139 NB :=
  (chkN_sound [] sk_nil 2 24364508125 25614070019773312 139 NB (by decide +kernel) rfl (by decide))

private theorem near675 : Good 2 26545358125 27898161734658688 145 NB :=
  (chkN_sound [] sk_nil 2 26545358125 27898161734658688 145 NB (by decide +kernel) rfl (by decide))

private theorem near676 : Good 2 196016875 205920486751232 153 NB :=
  (chkN_sound [] sk_nil 2 196016875 205920486751232 153 NB (by decide +kernel) rfl (by decide))

private theorem near677 : Good 3 1298125 1354740044416 69 NB :=
  (good_split (chkN_sound [(2, 125918125, 132764524352768, 99), (2, 133706875, 140892964619264, 105), (2, 14862233125, 15656730693315712, 109), (2, 16575758125, 17453115992211328, 115), (2, 157073125, 165278285418752, 123), (2, 164861875, 173406725685248, 129), (2, 22277123125, 23427519588085888, 133), (2, 24364508125, 25614070019773312, 139), (2, 26545358125, 27898161734658688, 145), (2, 196016875, 205920486751232, 153)] (sk_cons near667 (sk_cons near668 (sk_cons near669 (sk_cons near670 (sk_cons near671 (sk_cons near672 (sk_cons near673 (sk_cons near674 (sk_cons near675 (sk_cons near676 sk_nil)))))))))) 3 1298125 1354740044416 69 153 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1298125 1354740044416 153 NB (by decide +kernel) rfl (by decide)))

private theorem near678 : Good 2 18060154375 18993096815053504 115 NB :=
  (chkN_sound [] sk_nil 2 18060154375 18993096815053504 115 NB (by decide +kernel) rfl (by decide))

private theorem near679 : Good 2 171139375 179861663543936 123 NB :=
  (chkN_sound [] sk_nil 2 171139375 179861663543936 123 NB (by decide +kernel) rfl (by decide))

private theorem near680 : Good 2 179625625 188707319128064 129 NB :=
  (chkN_sound [] sk_nil 2 179625625 188707319128064 129 NB (by decide +kernel) rfl (by decide))

private theorem near681 : Good 2 28922554375 30359764240657984 145 NB :=
  (chkN_sound [] sk_nil 2 28922554375 30359764240657984 145 NB (by decide +kernel) rfl (by decide))

private theorem near682 : Good 3 1414375 1474275930688 75 NB :=
  (chkN_sound [(2, 18060154375, 18993096815053504, 115), (2, 171139375, 179861663543936, 123), (2, 179625625, 188707319128064, 129), (2, 28922554375, 30359764240657984, 145)] (sk_cons near678 (sk_cons near679 (sk_cons near680 (sk_cons near681 sk_nil)))) 3 1414375 1474275930688 75 NB (by decide +kernel) rfl (by decide))

private theorem near683 : Good 4 19375 19922647712 33 NB :=
  (chkN_sound [(3, 716875, 757060613056, 39), (3, 32569375, 34326722007776, 43), (3, 833125, 876596499328, 45), (3, 42799375, 44965415885984, 49), (3, 54424375, 57038540399456, 55), (3, 67444375, 70546095548192, 61), (3, 1298125, 1354740044416, 69), (3, 1414375, 1474275930688, 75)] (sk_cons near627 (sk_cons near638 (sk_cons near647 (sk_cons near656 (sk_cons near659 (sk_cons near666 (sk_cons near677 (sk_cons near682 sk_nil)))))))) 4 19375 19922647712 33 NB (by decide +kernel) rfl (by decide))

private theorem near684 : Good 2 4703648125 4973083850876548 123 NB :=
  (chkN_sound [] sk_nil 2 4703648125 4973083850876548 123 NB (by decide +kernel) rfl (by decide))

private theorem near685 : Good 2 4936886875 5217661745181952 129 NB :=
  (chkN_sound [] sk_nil 2 4936886875 5217661745181952 129 NB (by decide +kernel) rfl (by decide))

private theorem near686 : Good 2 5869841875 6195973322403568 153 NB :=
  (chkN_sound [] sk_nil 2 5869841875 6195973322403568 153 NB (by decide +kernel) rfl (by decide))

private theorem near687 : Good 2 6103080625 6440551216708972 159 NB :=
  (chkN_sound [] sk_nil 2 6103080625 6440551216708972 159 NB (by decide +kernel) rfl (by decide))

private theorem near688 : Good 2 7036035625 7418862793930588 183 NB :=
  (chkN_sound [] sk_nil 2 7036035625 7418862793930588 183 NB (by decide +kernel) rfl (by decide))

private theorem near689 : Good 2 7269274375 7663440688235992 189 NB :=
  (chkN_sound [] sk_nil 2 7269274375 7663440688235992 189 NB (by decide +kernel) rfl (by decide))

private theorem near690 : Good 2 7502513125 7908018582541396 195 NB :=
  (chkN_sound [] sk_nil 2 7502513125 7908018582541396 195 NB (by decide +kernel) rfl (by decide))

private theorem near691 : Good 3 38873125 40762982384234 43 NB :=
  (chkN_sound [(2, 4703648125, 4973083850876548, 123), (2, 4936886875, 5217661745181952, 129), (2, 5869841875, 6195973322403568, 153), (2, 6103080625, 6440551216708972, 159), (2, 7036035625, 7418862793930588, 183), (2, 7269274375, 7663440688235992, 189), (2, 7502513125, 7908018582541396, 195)] (sk_cons near684 (sk_cons near685 (sk_cons near686 (sk_cons near687 (sk_cons near688 (sk_cons near689 (sk_cons near690 sk_nil))))))) 3 38873125 40762982384234 43 NB (by decide +kernel) rfl (by decide))

private theorem near692 : Good 2 66623125 70785167320736 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 66623125 70785167320736 69 1789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 66623125 70785167320736 1789 3063 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 66623125 70785167320736 3063 3963 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 66623125 70785167320736 3963 4845 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 66623125 70785167320736 4845 NB (by decide +kernel) rfl (by decide))))))

private theorem near693 : Good 2 96454375 102013917609296 99 NB :=
  (chkN_sound [] sk_nil 2 96454375 102013917609296 99 NB (by decide +kernel) rfl (by decide))

private theorem near694 : Good 2 10143619375 10724993807434456 103 NB :=
  (chkN_sound [] sk_nil 2 10143619375 10724993807434456 103 NB (by decide +kernel) rfl (by decide))

private theorem near695 : Good 2 102420625 108259667667008 105 NB :=
  (chkN_sound [] sk_nil 2 102420625 108259667667008 105 NB (by decide +kernel) rfl (by decide))

private theorem near696 : Good 2 12697174375 13410666332250616 115 NB :=
  (chkN_sound [] sk_nil 2 12697174375 13410666332250616 115 NB (by decide +kernel) rfl (by decide))

private theorem near697 : Good 2 31860769375 33540718768256392 181 NB :=
  (chkN_sound [] sk_nil 2 31860769375 33540718768256392 181 NB (by decide +kernel) rfl (by decide))

private theorem near698 : Good 2 179981875 189454418417264 183 NB :=
  (chkN_sound [] sk_nil 2 179981875 189454418417264 183 NB (by decide +kernel) rfl (by decide))

private theorem near699 : Good 2 185948125 195700168474976 189 NB :=
  (chkN_sound [] sk_nil 2 185948125 195700168474976 189 NB (by decide +kernel) rfl (by decide))

private theorem near700 : Good 3 994375 1040958342952 45 NB :=
  (good_split (chkN_sound [(2, 66623125, 70785167320736, 69), (2, 96454375, 102013917609296, 99), (2, 10143619375, 10724993807434456, 103), (2, 102420625, 108259667667008, 105), (2, 12697174375, 13410666332250616, 115)] (sk_cons near692 (sk_cons near693 (sk_cons near694 (sk_cons near695 (sk_cons near696 sk_nil))))) 3 994375 1040958342952 45 115 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 31860769375, 33540718768256392, 181), (2, 179981875, 189454418417264, 183), (2, 185948125, 195700168474976, 189)] (sk_cons near697 (sk_cons near698 (sk_cons near699 sk_nil))) 3 994375 1040958342952 115 193 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 994375 1040958342952 193 NB (by decide +kernel) rfl (by decide))))

private theorem near701 : Good 2 3962445625 4199462536909948 63 NB :=
  (chkN_sound [] sk_nil 2 3962445625 4199462536909948 63 NB (by decide +kernel) rfl (by decide))

private theorem near702 : Good 3 64958125 67733266724354 55 NB :=
  (chkN_sound [(2, 3962445625, 4199462536909948, 63)] (sk_cons near701 sk_nil) 3 64958125 67733266724354 55 NB (by decide +kernel) rfl (by decide))

private theorem near703 : Good 3 80498125 83773488463478 61 NB :=
  (chkN_sound [] sk_nil 3 80498125 83773488463478 61 NB (by decide +kernel) rfl (by decide))

private theorem near704 : Good 3 1410625 1466804937796 63 NB :=
  (chkN_sound [] sk_nil 3 1410625 1466804937796 63 NB (by decide +kernel) rfl (by decide))

private theorem near705 : Good 3 1549375 1608753802744 69 NB :=
  (chkN_sound [] sk_nil 3 1549375 1608753802744 69 NB (by decide +kernel) rfl (by decide))

private theorem near706 : Good 4 23125 23658144158 39 NB :=
  (chkN_sound [(3, 38873125, 40762982384234, 43), (3, 994375, 1040958342952, 45), (3, 64958125, 67733266724354, 55), (3, 80498125, 83773488463478, 61), (3, 1410625, 1466804937796, 63), (3, 1549375, 1608753802744, 69)] (sk_cons near691 (sk_cons near700 (sk_cons near702 (sk_cons near703 (sk_cons near704 (sk_cons near705 sk_nil)))))) 4 23125 23658144158 39 NB (by decide +kernel) rfl (by decide))

private theorem near707 : Good 2 3026850625 3209548507727056 69 NB :=
  (chkN_sound [] sk_nil 2 3026850625 3209548507727056 69 NB (by decide +kernel) rfl (by decide))

private theorem near708 : Good 2 4382156875 4625525790547816 99 NB :=
  (chkN_sound [] sk_nil 2 4382156875 4625525790547816 99 NB (by decide +kernel) rfl (by decide))

private theorem near709 : Good 2 4653218125 4908721247111968 105 NB :=
  (chkN_sound [] sk_nil 2 4653218125 4908721247111968 105 NB (by decide +kernel) rfl (by decide))

private theorem near710 : Good 2 5737463125 6041503073368576 129 NB :=
  (chkN_sound [] sk_nil 2 5737463125 6041503073368576 129 NB (by decide +kernel) rfl (by decide))

private theorem near711 : Good 2 6821708125 7174284899625184 153 NB :=
  (chkN_sound [] sk_nil 2 6821708125 7174284899625184 153 NB (by decide +kernel) rfl (by decide))

private theorem near712 : Good 3 45176875 47199242760692 45 NB :=
  (good_split (chkN_sound [(2, 3026850625, 3209548507727056, 69), (2, 4382156875, 4625525790547816, 99), (2, 4653218125, 4908721247111968, 105), (2, 5737463125, 6041503073368576, 129), (2, 6821708125, 7174284899625184, 153)] (sk_cons near707 (sk_cons near708 (sk_cons near709 (sk_cons near710 (sk_cons near711 sk_nil))))) 3 45176875 47199242760692 45 165 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 45176875 47199242760692 165 NB (by decide +kernel) rfl (by decide)))

private theorem near713 : Good 4 1050625 1072710062743 43 NB :=
  (chkN_sound [(3, 45176875, 47199242760692, 45)] (sk_cons near712 sk_nil) 4 1050625 1072710062743 43 NB (by decide +kernel) rfl (by decide))

private theorem near714 : Good 3 59366875 61827446843228 49 NB :=
  (chkN_sound [] sk_nil 3 59366875 61827446843228 49 NB (by decide +kernel) rfl (by decide))

private theorem near715 : Good 3 75491875 78427993049252 55 NB :=
  (chkN_sound [] sk_nil 3 75491875 78427993049252 55 NB (by decide +kernel) rfl (by decide))

private theorem near716 : Good 3 1639375 1698405717448 63 NB :=
  (chkN_sound [] sk_nil 3 1639375 1698405717448 63 NB (by decide +kernel) rfl (by decide))

private theorem near717 : Good 4 26875 27393640604 45 NB :=
  (chkN_sound [(3, 59366875, 61827446843228, 49), (3, 75491875, 78427993049252, 55), (3, 1639375, 1698405717448, 63)] (sk_cons near714 (sk_cons near715 (sk_cons near716 sk_nil))) 4 26875 27393640604 45 NB (by decide +kernel) rfl (by decide))

private theorem near718 : Good 4 1380625 1405169246437 49 NB :=
  (chkN_sound [] sk_nil 4 1380625 1405169246437 49 NB (by decide +kernel) rfl (by decide))

private theorem near719 : Good 4 1755625 1782454387483 55 NB :=
  (chkN_sound [] sk_nil 4 1755625 1782454387483 55 NB (by decide +kernel) rfl (by decide))

private theorem near720 : Good 4 38125 38600129942 63 NB :=
  (chkN_sound [] sk_nil 4 38125 38600129942 63 NB (by decide +kernel) rfl (by decide))

private theorem near721 : Good 4 41875 42335626388 69 NB :=
  (chkN_sound [] sk_nil 4 41875 42335626388 69 NB (by decide +kernel) rfl (by decide))

private theorem near722 : Good 5 625 622582741 11 NB :=
  (good_split (chkN_sound [(4, 330625, 344288255773, 25), (4, 525625, 542269567411, 31), (4, 19375, 19922647712, 33), (4, 23125, 23658144158, 39), (4, 1050625, 1072710062743, 43), (4, 26875, 27393640604, 45), (4, 1380625, 1405169246437, 49), (4, 1755625, 1782454387483, 55), (4, 38125, 38600129942, 63), (4, 41875, 42335626388, 69)] (sk_cons near585 (sk_cons near611 (sk_cons near683 (sk_cons near706 (sk_cons near713 (sk_cons near717 (sk_cons near718 (sk_cons near719 (sk_cons near720 (sk_cons near721 sk_nil)))))))))) 5 625 622582741 11 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 5 625 622582741 69 NB (by decide +kernel) rfl (by decide)))

private theorem near723 : Good 2 3351390625 3559278305654528 189 NB :=
  (chkN_sound [] sk_nil 2 3351390625 3559278305654528 189 NB (by decide +kernel) rfl (by decide))

private theorem near724 : Good 2 3458921875 3672872294132864 195 NB :=
  (chkN_sound [] sk_nil 2 3458921875 3672872294132864 195 NB (by decide +kernel) rfl (by decide))

private theorem near725 : Good 2 3781515625 4013654259567872 213 NB :=
  (chkN_sound [] sk_nil 2 3781515625 4013654259567872 213 NB (by decide +kernel) rfl (by decide))

private theorem near726 : Good 2 3996578125 4240842236524544 225 NB :=
  (chkN_sound [] sk_nil 2 3996578125 4240842236524544 225 NB (by decide +kernel) rfl (by decide))

private theorem near727 : Good 2 4319171875 4581624201959552 243 NB :=
  (chkN_sound [] sk_nil 2 4319171875 4581624201959552 243 NB (by decide +kernel) rfl (by decide))

private theorem near728 : Good 2 4534234375 4808812178916224 255 NB :=
  (chkN_sound [] sk_nil 2 4534234375 4808812178916224 255 NB (by decide +kernel) rfl (by decide))

private theorem near729 : Good 2 4856828125 5149594144351232 273 NB :=
  (chkN_sound [] sk_nil 2 4856828125 5149594144351232 273 NB (by decide +kernel) rfl (by decide))

private theorem near730 : Good 2 4964359375 5263188132829568 279 NB :=
  (chkN_sound [] sk_nil 2 4964359375 5263188132829568 279 NB (by decide +kernel) rfl (by decide))

private theorem near731 : Good 2 5071890625 5376782121307904 285 NB :=
  (chkN_sound [] sk_nil 2 5071890625 5376782121307904 285 NB (by decide +kernel) rfl (by decide))

private theorem near732 : Good 2 5502015625 5831158075221248 309 NB :=
  (chkN_sound [] sk_nil 2 5502015625 5831158075221248 309 NB (by decide +kernel) rfl (by decide))

private theorem near733 : Good 2 6577328125 6967097960004608 369 NB :=
  (chkN_sound [] sk_nil 2 6577328125 6967097960004608 369 NB (by decide +kernel) rfl (by decide))

private theorem near734 : Good 2 6684859375 7080691948482944 375 NB :=
  (chkN_sound [] sk_nil 2 6684859375 7080691948482944 375 NB (by decide +kernel) rfl (by decide))

private theorem near735 : Good 3 17921875 18932331413056 39 NB :=
  (good_split (chkN_sound [(2, 3351390625, 3559278305654528, 189), (2, 3458921875, 3672872294132864, 195), (2, 3781515625, 4013654259567872, 213), (2, 3996578125, 4240842236524544, 225), (2, 4319171875, 4581624201959552, 243), (2, 4534234375, 4808812178916224, 255), (2, 4856828125, 5149594144351232, 273), (2, 4964359375, 5263188132829568, 279), (2, 5071890625, 5376782121307904, 285), (2, 5502015625, 5831158075221248, 309)] (sk_cons near723 (sk_cons near724 (sk_cons near725 (sk_cons near726 (sk_cons near727 (sk_cons near728 (sk_cons near729 (sk_cons near730 (sk_cons near731 (sk_cons near732 sk_nil)))))))))) 3 17921875 18932331413056 39 309 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 6577328125, 6967097960004608, 369), (2, 6684859375, 7080691948482944, 375)] (sk_cons near733 (sk_cons near734 sk_nil)) 3 17921875 18932331413056 309 377 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 17921875 18932331413056 377 NB (by decide +kernel) rfl (by decide))))

private theorem near736 : Good 2 2520203125 2674440921718016 123 NB :=
  (chkN_sound [] sk_nil 2 2520203125 2674440921718016 123 NB (by decide +kernel) rfl (by decide))

private theorem near737 : Good 2 2645171875 2805970803113984 129 NB :=
  (chkN_sound [] sk_nil 2 2645171875 2805970803113984 129 NB (by decide +kernel) rfl (by decide))

private theorem near738 : Good 2 3270015625 3463620210093824 159 NB :=
  (chkN_sound [] sk_nil 2 3270015625 3463620210093824 159 NB (by decide +kernel) rfl (by decide))

private theorem near739 : Good 2 4019828125 4252799498469632 195 NB :=
  (chkN_sound [] sk_nil 2 4019828125 4252799498469632 195 NB (by decide +kernel) rfl (by decide))

private theorem near740 : Good 2 4394734375 4647389142657536 213 NB :=
  (chkN_sound [] sk_nil 2 4394734375 4647389142657536 213 NB (by decide +kernel) rfl (by decide))

private theorem near741 : Good 2 4644671875 4910448905449472 225 NB :=
  (chkN_sound [] sk_nil 2 4644671875 4910448905449472 225 NB (by decide +kernel) rfl (by decide))

private theorem near742 : Good 2 5019578125 5305038549637376 243 NB :=
  (chkN_sound [] sk_nil 2 5019578125 5305038549637376 243 NB (by decide +kernel) rfl (by decide))

private theorem near743 : Good 2 5269515625 5568098312429312 255 NB :=
  (chkN_sound [] sk_nil 2 5269515625 5568098312429312 255 NB (by decide +kernel) rfl (by decide))

private theorem near744 : Good 2 5644421875 5962687956617216 273 NB :=
  (chkN_sound [] sk_nil 2 5644421875 5962687956617216 273 NB (by decide +kernel) rfl (by decide))

private theorem near745 : Good 2 5769390625 6094217838013184 279 NB :=
  (chkN_sound [] sk_nil 2 5769390625 6094217838013184 279 NB (by decide +kernel) rfl (by decide))

private theorem near746 : Good 2 5894359375 6225747719409152 285 NB :=
  (chkN_sound [] sk_nil 2 5894359375 6225747719409152 285 NB (by decide +kernel) rfl (by decide))

private theorem near747 : Good 3 20828125 21921646899328 45 NB :=
  (good_split (chkN_sound [(2, 2520203125, 2674440921718016, 123), (2, 2645171875, 2805970803113984, 129), (2, 3270015625, 3463620210093824, 159)] (sk_cons near736 (sk_cons near737 (sk_cons near738 sk_nil))) 3 20828125 21921646899328 45 163 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 4019828125, 4252799498469632, 195), (2, 4394734375, 4647389142657536, 213), (2, 4644671875, 4910448905449472, 225), (2, 5019578125, 5305038549637376, 243), (2, 5269515625, 5568098312429312, 255), (2, 5644421875, 5962687956617216, 273), (2, 5769390625, 6094217838013184, 279), (2, 5894359375, 6225747719409152, 285)] (sk_cons near739 (sk_cons near740 (sk_cons near741 (sk_cons near742 (sk_cons near743 (sk_cons near744 (sk_cons near745 (sk_cons near746 sk_nil)))))))) 3 20828125 21921646899328 163 303 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 20828125 21921646899328 303 NB (by decide +kernel) rfl (by decide))))

private theorem near748 : Good 3 32453125 33878908844416 69 NB :=
  (chkN_sound [] sk_nil 3 32453125 33878908844416 69 NB (by decide +kernel) rfl (by decide))

private theorem near749 : Good 4 484375 498219247712 33 NB :=
  (chkN_sound [(3, 17921875, 18932331413056, 39), (3, 20828125, 21921646899328, 45), (3, 32453125, 33878908844416, 69)] (sk_cons near735 (sk_cons near747 (sk_cons near748 sk_nil))) 4 484375 498219247712 33 NB (by decide +kernel) rfl (by decide))

private theorem near750 : Good 2 1665578125 1770172987120736 69 NB :=
  (chkN_sound [] sk_nil 2 1665578125 1770172987120736 69 NB (by decide +kernel) rfl (by decide))

private theorem near751 : Good 2 3157140625 3332090328697856 129 NB :=
  (chkN_sound [] sk_nil 2 3157140625 3332090328697856 129 NB (by decide +kernel) rfl (by decide))

private theorem near752 : Good 2 3902921875 4113048999486416 159 NB :=
  (chkN_sound [] sk_nil 2 3902921875 4113048999486416 159 NB (by decide +kernel) rfl (by decide))

private theorem near753 : Good 2 4052078125 4269240733644128 165 NB :=
  (chkN_sound [] sk_nil 2 4052078125 4269240733644128 165 NB (by decide +kernel) rfl (by decide))

private theorem near754 : Good 3 24859375 26031955692952 45 NB :=
  (good_split (chkN_sound [(2, 1665578125, 1770172987120736, 69), (2, 3157140625, 3332090328697856, 129), (2, 3902921875, 4113048999486416, 159), (2, 4052078125, 4269240733644128, 165)] (sk_cons near750 (sk_cons near751 (sk_cons near752 (sk_cons near753 sk_nil)))) 3 24859375 26031955692952 45 171 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 24859375 26031955692952 171 NB (by decide +kernel) rfl (by decide)))

private theorem near755 : Good 4 578125 591635356658 39 NB :=
  (chkN_sound [(3, 24859375, 26031955692952, 45)] (sk_cons near754 sk_nil) 4 578125 591635356658 39 NB (by decide +kernel) rfl (by decide))

private theorem near756 : Good 4 26265625 26825992618993 43 NB :=
  (chkN_sound [] sk_nil 4 26265625 26825992618993 43 NB (by decide +kernel) rfl (by decide))

private theorem near757 : Good 4 671875 685051465604 45 NB :=
  (chkN_sound [] sk_nil 4 671875 685051465604 45 NB (by decide +kernel) rfl (by decide))

private theorem near758 : Good 4 54390625 55131073629631 61 NB :=
  (chkN_sound [] sk_nil 4 54390625 55131073629631 61 NB (by decide +kernel) rfl (by decide))

private theorem near759 : Good 4 953125 965299792442 63 NB :=
  (chkN_sound [] sk_nil 4 953125 965299792442 63 NB (by decide +kernel) rfl (by decide))

private theorem near760 : Good 4 1046875 1058715901388 69 NB :=
  (chkN_sound [] sk_nil 4 1046875 1058715901388 69 NB (by decide +kernel) rfl (by decide))

private theorem near761 : Good 5 15625 15569351491 11 NB :=
  (good_split (chkN_sound [(4, 484375, 498219247712, 33), (4, 578125, 591635356658, 39), (4, 26265625, 26825992618993, 43), (4, 671875, 685051465604, 45), (4, 54390625, 55131073629631, 61), (4, 953125, 965299792442, 63), (4, 1046875, 1058715901388, 69)] (sk_cons near749 (sk_cons near755 (sk_cons near756 (sk_cons near757 (sk_cons near758 (sk_cons near759 (sk_cons near760 sk_nil))))))) 5 15625 15569351491 11 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 5 15625 15569351491 69 NB (by decide +kernel) rfl (by decide)))

private theorem near762 : Good 4 14453125 14791065669158 39 NB :=
  (chkN_sound [] sk_nil 4 14453125 14791065669158 39 NB (by decide +kernel) rfl (by decide))

private theorem near763 : Good 5 390625 389238570241 11 NB :=
  (chkN_sound [(4, 14453125, 14791065669158, 39)] (sk_cons near762 sk_nil) 5 390625 389238570241 11 NB (by decide +kernel) rfl (by decide))

private theorem near764 : Good 5 9765625 9730969038991 11 NB :=
  (chkN_sound [] sk_nil 5 9765625 9730969038991 11 NB (by decide +kernel) rfl (by decide))

private theorem near765 : Good 5 244140625 243274230757741 11 NB :=
  (chkN_sound [] sk_nil 5 244140625 243274230757741 11 NB (by decide +kernel) rfl (by decide))
private lemma checked {a : ℕ} (ha : 1 ≤ a)
    (h : 3^12*5^a*(11*13*17*19*21) < 10^21) :
    Good 5 (5^a) (sigmaPE 3 12 * sigmaPE 5 a) 11 NB := by
  have ha' : a ≤ 13 := by
    by_contra! hn
    have h0 : 3^12*5^14*(11*13*17*19*21) ≤ 3^12*5^a*(11*13*17*19*21) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 5) hn))
    omega
  interval_cases a
  · exact good_of_okB (by decide +kernel)
  · exact near531
  · exact good_of_okB (by decide +kernel)
  · exact near722
  · exact good_of_okB (by decide +kernel)
  · exact near761
  · exact good_of_okB (by decide +kernel)
  · exact near763
  · exact good_of_okB (by decide +kernel)
  · exact near764
  · exact good_of_okB (by decide +kernel)
  · exact near765
  · exact good_of_okB (by decide +kernel)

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

private lemma small_five {n t : ℕ} (hd : 405 ∣ n) (hb : 405 < n) (ht : t < 108) (hD : t ∉ Ds) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = t := by
  have chk : ∀ j : Fin 108, j.val ∉ Ds → hit (subsetSumIvs baseL) j.val = true := by decide +kernel
  obtain ⟨T,hT,h⟩ := hit_ok (l := baseL) (by decide) (t := t) (chk ⟨t,ht⟩ hD)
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
    (hM : 0 < M) (hcov : Cov M) (hbig : 2*q + 432 ≤ ∑ d ∈ M.properDivisors, d)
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
    (hM : 0 < M) (hcov : Cov M) (hbig : 2 * q + 432 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov (M * q ^ e)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov_qlift hq hq9 hnd hd hM hcov hbig k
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
      have aux : 2 * q * q + 432 * q + 4 * (∑ d ∈ M.properDivisors, d) ≤
          q * (∑ d ∈ M.properDivisors, d) + 4 * (2 * q + 432) := by
        obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (show 4 ≤ q by omega)
        nlinarith [Nat.mul_le_mul_left x hbig]
      nlinarith [Nat.mul_le_mul_left q h1]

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
    (he : 12 ≤ e) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Cov (3 ^ e * 5 ^ a * p ^ b) ∧ 29229255 ≤ 3 ^ e * 5 ^ a * p ^ b ∧ 405 ∣ 3 ^ e * 5 ^ a * p ^ b := by
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have n3p : ¬ 3 ∣ p := fun h => (by omega : 3 ≠ p) ((Nat.prime_dvd_prime_iff_eq h3 hp).mp h)
  have n5p : ¬ 5 ∣ p := fun h => (by omega : 5 ≠ p) ((Nat.prime_dvd_prime_iff_eq h5 hp).mp h)
  have hp0 := hp.pos
  have he0 : 531441 ≤ 3 ^ e := Nat.pow_le_pow_right (by decide : 0 < 3) he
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

private lemma two_proper {M : ℕ} (h15 : 15 ∣ M) (hM : 0 < M) :
    8 * M ≤ 15 * (∑ d ∈ M.properDivisors, d) := by
  obtain ⟨j,rfl⟩ := h15
  have h3 : 5 * j ∈ (15 * j).properDivisors := by
    rw [Nat.mem_properDivisors]; exact ⟨⟨3, by ring⟩, by omega⟩
  have h5 : 3 * j ∈ (15 * j).properDivisors := by
    rw [Nat.mem_properDivisors]; exact ⟨⟨5, by ring⟩, by omega⟩
  have hs : ({5 * j, 3 * j} : Finset ℕ) ⊆ (15 * j).properDivisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl|rfl
    · exact h3
    · exact h5
  have ht := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) hs
  rw [Finset.sum_insert (by simp only [Finset.mem_singleton]; omega), Finset.sum_singleton] at ht
  omega

private lemma advance {M q a : ℕ} (hM : Cov M) (hm : 29229255 ≤ M) (hd : 405 ∣ M)
    (hq : q.Prime) (h9 : 9 ≤ q) (hnd : ¬ q ∣ M) (hq1 : M * q < 10^21)
    (hbound : M * q * q < 10^21 ∨ 90000000000 ≤ M) : Cov (M * q ^ a) := by
  have pos : 0 < M := by omega
  have hs := two_proper ((by decide : 15 ∣ 405).trans hd) pos
  apply cov_qlift hq h9 hnd hd pos hM _ a
  rcases hbound with hi|hi
  · have hq2 : q < 6000000 := by
      by_contra! hq2
      have := Nat.mul_le_mul (Nat.mul_le_mul hm hq2) hq2
      omega
    omega
  · have := Nat.mul_le_mul_right q hi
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
    (he : e = 12) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hn : 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k < 10^21) (hp79 : p ≤ 79)
    (hdef : ∀ d ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors, d.Deficient)
    (hgap : (∑ d ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).divisors, d) = 2 * (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) + t)
    (hD : t ∈ Ds) : False := by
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
  have hg := checked ha (by rw [he] at hlow; exact hlow)
  have heq : 531441 * 5^a = 3^e * 5^a := by rw [he]; rfl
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
    ⟨hp11,hp,hb,fun _ => ?_,hpr,hr,hc,fun _ => ?_,hrx,hx,hi,fun _ => ?_,hxy,hy,hj,
      fun _ => ?_,hyz,hz,hk,fun h => absurd rfl h,?_,?_⟩
  · intro w hw
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw
    subst hw
    exact lt_of_le_of_lt hp79 (by decide)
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

private lemma close { e a p b r c x i y j z k : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hp1 : 7 ≤ p) (hpr : p + 2 ≤ r) (hrx : r + 2 ≤ x) (hxy : x + 2 ≤ y) (hyz : y + 2 ≤ z)
    (he : e = 12) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hn : (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) < 10^21)
    (hp11 : 11 ≤ p) (hdef : ∀ d ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors, d.Deficient)
    (hw : (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).Weird) : False := by
  have h79 : p ≤ 79 := by
    by_contra! hl
    exact ratio hp hr hx hy hz hp1 hpr hrx hxy hyz (by decide : 2 ≤ 80) (by decide : 2 ≤ 80)
      (by decide : 2 ≤ 80) (by decide : 2 ≤ 80) (by decide : 2 ≤ 80)
      hl (by omega) (by omega) (by omega) (by omega) hw (by decide)
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  let A := 3 ^ e * 5 ^ a * p ^ b
  let B := A * r ^ c
  let C := B * x ^ i
  let D := C * y ^ j
  let N := D * z ^ k
  change N.Weird at hw
  change D * z ^ k < 10^21 at hn
  obtain ⟨cA,mA,dA⟩ := initial hp hp11 h79 (by omega : 12 ≤ e) ha hb
  change 29229255 ≤ A at mA
  have lr := pow_ge_self hr.pos hc
  have lx := pow_ge_self hx.pos hi
  have ly := pow_ge_self hy.pos hj
  have lz := pow_ge_self hz.pos hk
  have lb : A * r ≤ B := Nat.mul_le_mul_left _ lr
  have lc : B * x ≤ C := Nat.mul_le_mul_left _ lx
  have ld : C * y ≤ D := Nat.mul_le_mul_left _ ly
  have ln : D * z ≤ N := Nat.mul_le_mul_left _ lz
  have nb : B < 10^21 := by
    exact lt_of_le_of_lt ((Nat.le_mul_of_pos_right B (pow_pos hx.pos i)).trans
      ((Nat.le_mul_of_pos_right C (pow_pos hy.pos j)).trans (Nat.le_mul_of_pos_right D (pow_pos hz.pos k)))) hn
  have nd' : D < 10^21 := lt_of_le_of_lt (Nat.le_mul_of_pos_right D (pow_pos hz.pos k)) hn
  have nc : C < 10^21 := lt_of_le_of_lt (Nat.le_mul_of_pos_right C (pow_pos hy.pos j)) nd'
  have mB : 379980315 ≤ B := le_trans (Nat.mul_le_mul mA (by omega : 13 ≤ r)) lb
  have mC : 5699704725 ≤ C := le_trans (Nat.mul_le_mul mB (by omega : 15 ≤ x)) lc
  have mD : 96894980325 ≤ D := le_trans (Nat.mul_le_mul mC (by omega : 17 ≤ y)) ld
  have dB : 405 ∣ B := dvd_mul_of_dvd_left dA _
  have dC : 405 ∣ C := dvd_mul_of_dvd_left dB _
  have dD : 405 ∣ D := dvd_mul_of_dvd_left dC _
  have dN : 405 ∣ N := dvd_mul_of_dvd_left dD _
  have nr : ¬ r ∣ A := (no_prod hr (no_prod hr (not_dvd_pow hr h3 (by omega)) (not_dvd_pow hr h5 (by omega))) (not_dvd_pow hr hp (by omega)))
  have nx : ¬ x ∣ B := (no_prod hx (no_prod hx (no_prod hx (not_dvd_pow hx h3 (by omega)) (not_dvd_pow hx h5 (by omega))) (not_dvd_pow hx hp (by omega))) (not_dvd_pow hx hr (by omega)))
  have ny : ¬ y ∣ C := (no_prod hy (no_prod hy (no_prod hy (no_prod hy (not_dvd_pow hy h3 (by omega)) (not_dvd_pow hy h5 (by omega))) (not_dvd_pow hy hp (by omega))) (not_dvd_pow hy hr (by omega))) (not_dvd_pow hy hx (by omega)))
  have nz : ¬ z ∣ D := (no_prod hz (no_prod hz (no_prod hz (no_prod hz (no_prod hz (not_dvd_pow hz h3 (by omega)) (not_dvd_pow hz h5 (by omega))) (not_dvd_pow hz hp (by omega))) (not_dvd_pow hz hr (by omega))) (not_dvd_pow hz hx (by omega))) (not_dvd_pow hz hy (by omega)))
  have cB : Cov B := advance cA mA dA hr (by omega) nr (lt_of_le_of_lt lb nb)
    (Or.inl (lt_of_le_of_lt ((Nat.mul_le_mul lb (by omega : r ≤ x)).trans lc) nc))
  have cC : Cov C := advance cB (by omega) dB hx (by omega) nx (lt_of_le_of_lt lc nc)
    (Or.inl (lt_of_le_of_lt ((Nat.mul_le_mul lc (by omega : x ≤ y)).trans ld) nd'))
  have cD : Cov D := advance cC (by omega) dC hy (by omega) ny (lt_of_le_of_lt ld nd')
    (Or.inl (lt_of_le_of_lt ((Nat.mul_le_mul ld (by omega : y ≤ z)).trans ln) hn))
  have cN : Cov N := advance cD (by omega) dD hz (by omega) nz (lt_of_le_of_lt ln hn) (Or.inr (by omega))
  have hN : 405 < N := lt_of_lt_of_le (by omega : 405 < D) (Nat.le_mul_of_pos_right D (pow_pos hz.pos k))
  have hs := propsum (by omega : 0 < N)
  have ha' := hw.1
  unfold Nat.Abundant at ha'
  have hab : 2 * N < ∑ d ∈ N.divisors, d := by omega
  let t := (∑ d ∈ N.divisors, d) - 2 * N
  have ht : ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
    by_cases hi' : 108 ≤ t
    · exact cN t hi' (by unfold t; omega)
    · apply small_five dN hN (by omega)
      intro hD
      exact exclude hp hr hx hy hz hp11 hpr hrx hxy hyz he ha hb hc hi hj hk hn h79 hdef
        (t := t) (by change (∑ d ∈ N.divisors, d) = 2*N+t; unfold t; omega) hD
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

private lemma finish {n : ℕ} (hn : n < 10^21) (ho : Odd n) (ha : n.Abundant)
    (h3 : 3 ∣ n) (hc : n.primeFactors.card = 7) (h5 : 5 ∣ n)
    (h7 : ¬ 7 ∣ n) (hdef : ∀ d ∈ n.properDivisors, d.Deficient) (he : n.factorization 3 = 12) : n.Pseudoperfect := by
  have hn0 : n ≠ 0 := by obtain ⟨j,hj⟩ := ho; omega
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
  have hu11 : 11 ≤ u := by
    have hne : u ≠ 7 := by
      intro hu7
      have hm : 7 ∈ n.primeFactors.sort := by rw [hsort,hu7]; simp
      exact h7 (Nat.dvd_of_mem_primeFactors (by simpa using hm : 7 ∈ n.primeFactors))
    by_contra! h
    have h9 : u = 9 := by omega
    rw [h9] at pu
    exact (by decide : ¬ Nat.Prime 9) pu
  by_contra hw
  exact close pu pq pr ps pt (by omega) (by omega) (by omega) (by omega) (by omega)
    he (hi 5 (by simp)).2.2 eu eq er es et (by rw [hprod]; exact hn) hu11
    (by rw [hprod]; exact hdef) (by rw [hprod]; exact ⟨ha, hw⟩)

end FiveValuations

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro n hn ho ha hd h3 hc h5 h7 he
  exact FiveValuations.finish hn ho ha h3 hc h5 h7 hd he
