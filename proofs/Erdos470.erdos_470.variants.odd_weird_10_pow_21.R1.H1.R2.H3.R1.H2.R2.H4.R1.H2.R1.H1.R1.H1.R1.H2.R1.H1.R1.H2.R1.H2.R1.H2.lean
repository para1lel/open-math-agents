import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-
Apply the final premise when a≥2. At a=1, the size bound restricts the exponent of 11 to [1,10]. The proper divisors
of 505197 = 3^8·7^1·11 cover [46,439493]. Lift this interval using explicit
residue representatives modulo 11, then certify the four remaining lifts
under σ(m) ≥ 12006·(m/6561). Prune exceptional excesses 2,5,6,26 by divisibility
by gcd(σ(m),2m) at partial products, and check exact last-prime windows.

Adapted from S105 by @adammcarter, PR #242664, with a different initial
interval, exceptional excesses and divisibility filter.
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

/- ### Near-perfect search: semantics -/

private def NB : ℕ := 10 ^ 21

private def Ds : List ℕ := [2, 5, 6, 26]

private def Sol (D : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | u, s, _, [] => s = 2 * (6561 * u) + D ∧ 6561 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (6561 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  0 < u → s < 2 * (6561 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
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

private lemma Ds_pos {D : ℕ} (hD : D ∈ Ds) : 0 < D := by
  simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl <;> decide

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
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0) &&
    !(Nat.beq (q % 11) 0) && !(Nat.beq (q % 13) 0)

private def okB (u s : ℕ) : Bool :=
  (Ds.any fun D => Nat.beq (D % Nat.gcd s (2 * (6561 * u))) 0) && Nat.blt s (2 * (6561 * u))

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

private def leafB (u s lo : ℕ) : Bool :=
  Ds.all (lastD u s lo)

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (6561 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (6561 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (6561 * u * pe * q ^ (k - 1)) NB then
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

private lemma okB_of {D u s : ℕ} (hD : D ∈ Ds) (hd : Nat.gcd s (2 * (6561 * u)) ∣ D)
    (hlt : s < 2 * (6561 * u)) : okB u s = true := by
  simp only [okB, Bool.and_eq_true, Nat.blt_eq]
  exact ⟨List.any_eq_true.mpr ⟨D,hD,by simp only [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hd⟩, hlt⟩

private lemma wheelB_of {q : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) : wheelB q = true := by
  have hne : ∀ p, p.Prime → p ≤ 13 → q % p ≠ 0 := by
    intro p hp hp13 h0
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  have h3 := hne 3 (by norm_num) (by norm_num)
  have h5 := hne 5 (by norm_num) (by norm_num)
  have h7 := hne 7 (by norm_num) (by norm_num)
  have h11 := hne 11 (by norm_num) (by norm_num)
  have h13 := hne 13 (by norm_num) (by norm_num)
  simp only [wheelB, beqF h3, beqF h5, beqF h7, beqF h11, beqF h13]; rfl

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
    (hnext : ∀ u' s', next u' s' (q + 2) = true → Good k' u' s' (q + 2) NB) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → eLoop (k' + 1) u s next q f pe se = true →
      ∀ D ∈ Ds, ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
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
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → next u' s' (q + 2) = true → Good k' u' s' (q + 2) NB) :
    ∀ (f q : ℕ), q % 2 = 1 → 17 ≤ q → qLoop (k' + 1) u s hi next f q = true →
      ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k' + 1 → (∀ x ∈ ys.head?, x.1 < hi) →
        Sol D u s q ys → False
  | 0, _, _, _, h => by simp [qLoop] at h
  | f + 1, q, hodd, h17, h => by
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
        rw [if_pos (wheelB_of hq h17)] at h1
        have hne : ys ≠ [] := by
          intro h0; rw [h0] at hlen'; simp at hlen'; omega
        exact eLoop_sound hk hq hu (hnext q · · hodd h17) 80 1 q (1 + q) (pow_one q).symm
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
    ∀ (k u s lo hi : ℕ), chkN sk k u s lo hi = true → lo % 2 = 1 → 17 ≤ lo → Good k u s lo hi
  | 0, _, _, _, _, h, _, _ => by simp [chkN] at h
  | 1, u, s, lo, hi, h, _, _ => leaf_sound h
  | k + 2, u, s, lo, hi, h, hodd, h17 => by
    intro hu hdef D hD ys hlen hhd hsol
    refine qLoop_sound (k' := k + 1) (by omega) hu ?_ 1000000000 lo hodd h17 h D hD ys hlen hhd hsol
    intro q u' s' hq hq17 hn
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

private def Cov (N : ℕ) : Prop :=
  ∀ t, 46 ≤ t → t + 46 ≤ ∑ d ∈ N.properDivisors, d → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t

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
    (hX : ∀ t, 46 ≤ t → t + 46 ≤ ∑ d ∈ X, d → ∃ T ⊆ X, ∑ d ∈ T, d = t)
    (hres : ∀ c, c < p → ∃ R ⊆ A, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 46 ≤ t → t < 46 * p + W → ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ A, d + 92 * p ≤ p * ∑ d ∈ X, d) :
    ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d ∧
    ∀ t, 46 ≤ t → t + 46 ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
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
  have half : ∀ t, 46 ≤ t → 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    by_cases hl : t < 46 * p + W
    · exact hlow t ht1 hl
    · obtain ⟨R, hR, hRW, hRc⟩ := hres (t % p) (Nat.mod_lt _ hp)
      have hrt : ∑ d ∈ R, d ≤ t := by omega
      have hdiv : p ∣ t - ∑ d ∈ R, d := (Nat.modEq_iff_dvd' hrt).mp hRc
      obtain ⟨x, hx⟩ := hdiv
      have hx1 : 46 ≤ x := by
        have h0 : p * 46 = 46 * p := Nat.mul_comm p 46
        have : p * 46 ≤ p * x := by rw [← hx]; omega
        exact Nat.le_of_mul_le_mul_left this hp
      have hx2 : x + 46 ≤ ∑ d ∈ X, d := by
        have h1 : 2 * (p * x) ≤ 2 * t := by omega
        have h2 : p * (2 * x + 92) ≤ p * (2 * ∑ d ∈ X, d) := by nlinarith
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
    (hlow : ∀ t, 46 ≤ t → t < 46 * p + W →
      ∃ T ⊆ (m * p ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ m.divisors, d + 92 * p ≤ p * ∑ d ∈ (m * p ^ k).properDivisors, d) :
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

private lemma cov_qlift {M q : ℕ} (hq : q.Prime) (hq17 : 17 ≤ q) (hnd : ¬ q ∣ M) (h3 : 3 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hbig : 50 * q + 46 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov (M * q ^ e)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov_qlift hq hq17 hnd h3 hM hcov hbig k
    refine cov_lift hq hnd hM (4 * q) ih ?_ ?_ ?_
    · intro c hc
      obtain ⟨T, hT, hs⟩ := hcov (c + q * 3) (by omega) (by omega)
      refine ⟨T, hT.trans (Nat.properDivisors_subset_divisors), by omega, ?_⟩
      rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    · intro t ht1 ht2
      obtain ⟨T, hT, hs⟩ := hcov t ht1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨q ^ (k + 1), rfl⟩
        (Nat.mul_ne_zero hM.ne' (pow_pos hq.pos _).ne')), hs⟩
    · have h1 := propsum_mono (d := M) (N := M * q ^ k) ⟨q ^ k, rfl⟩
        (Nat.mul_ne_zero hM.ne' (pow_pos hq.pos _).ne')
      have h2 := propsum hM
      have h3' := three_le_prop h3 hM
      nlinarith

private def baseL : List ℕ := [168399, 72171, 56133, 45927, 24057, 18711, 15309, 8019, 6561, 6237, 5103, 2673, 2187, 2079, 1701, 891, 729, 693, 567, 297, 243, 231, 189, 99, 81, 77, 63, 33, 27, 21, 11, 9, 7, 3, 1]

private def baseChk : Bool :=
  nodupBool baseL && baseL.all (fun d => Nat.beq (505197 % d) 0 && Nat.blt d 505197) &&
    (subsetSumIvs baseL).any (fun iv => Nat.ble iv.1 46 && Nat.ble 439493 iv.2)

private theorem baseChk_ok : baseChk = true := by decide +kernel

private lemma base_facts :
    ∀ t, 46 ≤ t → t ≤ 439493 → ∃ T ⊆ (505197 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok
  simp only [baseChk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL (nodup_of_nodupBool h1)
  have hsub : baseL.toFinset ⊆ (505197 : ℕ).properDivisors := by
    intro d hd
    rw [List.mem_toFinset] at hd
    have := List.all_eq_true.mp h2 d hd
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at this
    rw [Nat.mem_properDivisors]
    exact ⟨Nat.dvd_of_mod_eq_zero this.1, this.2⟩
  intro t ht1 ht2
  obtain ⟨iv, hiv, hc⟩ := List.any_eq_true.mp h3
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨T, hT, hs⟩ := hV iv hiv t (by omega) (by omega)
  exact ⟨T, hT.trans hsub, hs⟩

private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 505197 % d = 0 ∧ d < 505197) {N : ℕ}
    (hN : 505197 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (505197 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 505197 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 46)
    (ht0 : 0 < t) (hD : t ∉ Ds) : ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
  interval_cases t <;> simp [Ds] at hD
  · exact ⟨{1}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{9, 11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 9, 11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{11, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{11, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 11, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{9, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 9, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{11, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 11, 33}, small_sub (by decide) hN hN0, by decide⟩

private lemma sig45927 : ∑ d ∈ Nat.divisors 45927, d = 78728 := by
  rw [show (45927 : ℕ) = 3 ^ 8 * 7 ^ 1 by decide, sig_mul_pow (by decide) (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma base_sum : ∑ d ∈ (505197 : ℕ).properDivisors, d = 439539 := by
  have h := propsum (N := 45927 * 11 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig45927,
    show sigmaPE 11 1 = 12 by rfl, show 45927 * 11 ^ 1 = 505197 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 78728 * 12 = 439539 + 505197))

private lemma cov_base : Cov 505197 := by
  intro t h1 h2
  rw [base_sum] at h2
  exact base_facts t h1 (by omega)

private lemma sub45927 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 45927) : R ⊆ Nat.divisors 45927 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by decide⟩

private lemma res11 : ∀ c, c < 11 →
    ∃ R ⊆ Nat.divisors 45927, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 11 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub45927 (by decide), by decide⟩
  · exact ⟨{1}, sub45927 (by decide), by decide⟩
  · exact ⟨{189}, sub45927 (by decide), by decide⟩
  · exact ⟨{3}, sub45927 (by decide), by decide⟩
  · exact ⟨{81}, sub45927 (by decide), by decide⟩
  · exact ⟨{27}, sub45927 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub45927 (by decide), by decide⟩
  · exact ⟨{7}, sub45927 (by decide), by decide⟩
  · exact ⟨{63}, sub45927 (by decide), by decide⟩
  · exact ⟨{9}, sub45927 (by decide), by decide⟩
  · exact ⟨{21}, sub45927 (by decide), by decide⟩

private lemma cov11 : ∀ k, Cov (45927 * 11 ^ (k + 1))
  | 0 => by
    rw [show 45927 * 11 ^ (0 + 1) = 505197 by decide]
    exact cov_base
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov11 k) res11 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨11^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 505197) (N := 45927 * 11 ^ (k+1)) ⟨11 ^ k, by ring⟩ (by positivity)
      rw [base_sum] at h
      rw [sig45927]
      omega

/- ### Lift checker: every coverage lift step has room -/

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private def okL (x : ℕ) : Bool := Nat.blt (708588 * x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : 708588 * x * x ≤ 708588 * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
  omega

private lemma okL_false {x y : ℕ} (h : x ≤ y) (hx : okL x = false) : okL y = false := by
  cases hy : okL y
  · rfl
  · rw [okL_mono h hy] at hx
    cases hx

private def CSol : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, _, [] => False
  | u, s, lo, [(q, e)] => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      2 * (6561 * (u * q ^ e)) < s * sigmaPE q e ∧ 6561 * (u * q ^ e) < NB
  | u, s, lo, (q, e) :: y :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      s * sigmaPE q e < 2 * (6561 * (u * q ^ e)) ∧
      CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) (y :: ys)

private def NoFail : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => True
  | u, s, (q, e) :: ys => 6561 * u + 50 * q + 46 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

private def LG (k u s lo : ℕ) : Prop :=
  ∀ ys : List (ℕ × ℕ), ys.length = k → CSol u s lo ys → NoFail u s ys

private lemma csol_head {u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : CSol u s lo ((q, e) :: ys)) :
    lo ≤ q ∧ q.Prime ∧ 1 ≤ e := by
  rcases ys with _ | ⟨y, ys⟩
  · obtain ⟨h1, h2, h3, -⟩ := h
    exact ⟨h1, h2, h3⟩
  · obtain ⟨h1, h2, h3, -⟩ := h
    exact ⟨h1, h2, h3⟩

private lemma csol_with {u s lo lo' q e : ℕ} {ys : List (ℕ × ℕ)} (h : CSol u s lo ((q, e) :: ys))
    (hl : lo' ≤ q) : CSol u s lo' ((q, e) :: ys) := by
  rcases ys with _ | ⟨y, ys⟩
  · obtain ⟨-, h2⟩ := h
    exact ⟨hl, h2⟩
  · obtain ⟨-, h2⟩ := h
    exact ⟨hl, h2⟩

private lemma csol_total : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), CSol u s lo ys →
    ∃ W T, 2 * (6561 * (u * T)) < s * W ∧ 6561 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
      (∀ b, 2 ≤ b → b ≤ lo → W * (b - 1) ^ ys.length ≤ T * b ^ ys.length) ∧ 0 < T
  | [], _, _, _, h => h.elim
  | [(q, e)], u, s, lo, h => by
    obtain ⟨hlo, hq, he, hab, hsz⟩ := h
    refine ⟨sigmaPE q e, q ^ e, hab, hsz, ?_, ?_, pow_pos hq.pos e⟩
    · show lo ^ 1 ≤ q ^ e
      rw [pow_one]
      exact le_trans hlo (pow_ge_self hq.one_lt.le he)
    · intro b hb hblo
      have hA : sigmaPE q e * (b - 1) < q ^ e * b := sigmaPE_mul_sub_lt_of_le hb (by omega) e
      simpa using hA.le
  | (q, e) :: y :: ys, u, s, lo, h => by
    obtain ⟨hlo, hq, he, _, hrest⟩ := h
    obtain ⟨W, T, hab, hsz, hpow, hrat, hT⟩ := csol_total (y :: ys) _ _ _ hrest
    refine ⟨sigmaPE q e * W, q ^ e * T, ?_, ?_, ?_, ?_, Nat.mul_pos (pow_pos hq.pos e) hT⟩
    · calc 2 * (6561 * (u * (q ^ e * T))) = 2 * (6561 * (u * q ^ e * T)) := by ring
        _ < s * sigmaPE q e * W := hab
        _ = s * (sigmaPE q e * W) := by ring
    · calc 6561 * (u * (q ^ e * T)) = 6561 * (u * q ^ e * T) := by ring
        _ < NB := hsz
    · have h1 : lo ^ (y :: ys).length ≤ (q + 2) ^ (y :: ys).length := Nat.pow_le_pow_left (by omega) _
      have h2 : lo ≤ q ^ e := le_trans hlo (pow_ge_self hq.one_lt.le he)
      calc lo ^ ((q, e) :: y :: ys).length = lo * lo ^ (y :: ys).length := by
            simp only [List.length_cons, pow_succ]; ring
        _ ≤ q ^ e * T := Nat.mul_le_mul h2 (le_trans h1 hpow)
    · intro b hb hblo
      have hA : sigmaPE q e * (b - 1) < q ^ e * b := sigmaPE_mul_sub_lt_of_le hb (by omega) e
      have hB := hrat b hb (by omega)
      calc sigmaPE q e * W * (b - 1) ^ ((q, e) :: y :: ys).length
          = (sigmaPE q e * (b - 1)) * (W * (b - 1) ^ (y :: ys).length) := by
            simp only [List.length_cons, pow_succ]; ring
        _ ≤ (q ^ e * b) * (T * b ^ (y :: ys).length) := Nat.mul_le_mul hA.le hB
        _ = q ^ e * T * b ^ ((q, e) :: y :: ys).length := by
            simp only [List.length_cons, pow_succ]; ring

private lemma invBound {u s q e : ℕ} (h : 12006 * u ≤ s) : 12006 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 12006 * (u * q ^ e) = (12006 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 12006 * u ≤ s → okL u = false →
    CSol u s lo ys → NoFail u s ys
  | [], _, _, _, _, _, _ => trivial
  | (q, e) :: ys, u, s, lo, hinv, hok, hc => by
    obtain ⟨-, hq, he⟩ := csol_head hc
    obtain ⟨W, T, -, hsz, hpow, -, -⟩ := csol_total _ _ _ _ (csol_with hc le_rfl)
    have hqT : q ≤ T := le_trans (Nat.le_self_pow (by simp) q) hpow
    have hNB : NB ≤ 708588 * u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have huq : 108 * u ≤ q := by omega
      have h1 : 708588 * u * u ≤ 6561 * (u * T) := by
        calc 708588 * u * u = 6561 * u * (108 * u) := by ring
          _ ≤ 6561 * u * T := Nat.mul_le_mul_left _ (huq.trans hqT)
          _ = 6561 * (u * T) := by ring
      exact absurd (lt_of_le_of_lt (hNB.trans h1) hsz) (lt_irrefl _)
    · rcases ys with _ | ⟨y, ys⟩
      · trivial
      · obtain ⟨-, -, -, -, hrest⟩ := hc
        have hu : u ≤ u * q ^ e := Nat.le_mul_of_pos_right _ (pow_pos hq.pos e)
        exact deep (y :: ys) _ _ _ (invBound hinv) (okL_false hu hok) hrest

private lemma condB_of_csol {u s lo t : ℕ} {ys : List (ℕ × ℕ)} (hc : CSol u s lo ys)
    (ht2 : 2 ≤ t) (htlo : t ≤ lo) : condB ys.length u s t = true := by
  obtain ⟨W, T, hab, hsz, hpow, hrat, hT⟩ := csol_total ys u s lo hc
  simp only [condB, Bool.and_eq_true, Nat.blt_eq]
  have htT : t ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left htlo _) hpow
  constructor
  · have hr := hrat t ht2 htlo
    have hpos : 0 < (t - 1) ^ ys.length := pow_pos (by omega) _
    have e1 : 2 * (6561 * u) * (t - 1) ^ ys.length * T < s * t ^ ys.length * T := by
      calc 2 * (6561 * u) * (t - 1) ^ ys.length * T
          = 2 * (6561 * (u * T)) * (t - 1) ^ ys.length := by ring
        _ < s * W * (t - 1) ^ ys.length := Nat.mul_lt_mul_of_pos_right hab hpos
        _ = s * (W * (t - 1) ^ ys.length) := by ring
        _ ≤ s * (T * t ^ ys.length) := Nat.mul_le_mul_left _ hr
        _ = s * t ^ ys.length * T := by ring
    exact Nat.lt_of_mul_lt_mul_right e1
  · calc 6561 * u * t ^ ys.length ≤ 6561 * u * T := Nat.mul_le_mul_left _ htT
      _ = 6561 * (u * T) := by ring
      _ < NB := hsz

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 6561 * u - 46) / 50 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    6561 * u + 50 * q + 46 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 6561 * u - 46) / 50 < q := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      omega
    omega
  have h2 : 2 ≤ thr u s lo := le_trans hlo2 (le_max_left _ _)
  have hcb := condB_of_csol (csol_with hc le_rfl) h2 hthr
  rw [hlen] at hcb
  simp [nodeOK, hcb] at h

private def leLoop (u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if okL (u * pe) then
      (if Nat.blt (s * se) (2 * (6561 * (u * pe))) then next (u * pe) (s * se) (q + 2) else true) &&
        leLoop u s next q f (pe * q) (se + pe * q)
    else true

private lemma leLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (hq : q.Prime) (hinv : 12006 * u ≤ s)
    (hnext : ∀ u' s', 12006 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (6561 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 12006 * (u * q ^ e) ≤ s * sigmaPE q e := invBound hinv
    subst hpe hse
    by_cases hb : okL (u * q ^ j) = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have h1 := h.1
        rw [if_pos (Nat.blt_eq.mpr hdef)] at h1
        exact hnext _ _ hinv' h1 ys hlen hc
      · exact leLoop_sound hq hinv hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ]) h.2 e ys hlt hlen hdef hc
    · have hb' : okL (u * q ^ j) = false := by simpa using hb
      exact deep ys _ _ _ hinv'
        (okL_false (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq1 hj)) hb') hc

private def LGh (k u s lo hi : ℕ) : Prop :=
  12006 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 12006 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 12006 * u' ≤ s' → next u' s' (q + 2) = true →
      LG k' u' s' (q + 2)) :
    ∀ (f q : ℕ), q % 2 = 1 → 17 ≤ q → lqLoop (k' + 1) u s hi next f q = true →
      ∀ (q1 e1 : ℕ) (ys : List (ℕ × ℕ)), ys.length = k' → (hi = 0 ∨ q1 < hi) →
        CSol u s q ((q1, e1) :: ys) → NoFail (u * q1 ^ e1) (s * sigmaPE q1 e1) ys
  | 0, _, _, _, h => by simp [lqLoop] at h
  | f + 1, q, hodd, h17, h => by
    intro q1 e1 ys hlen hhi hc
    simp only [lqLoop] at h
    obtain ⟨hlo, hq1, he1⟩ := csol_head hc
    have hh : (Nat.beq hi 0 || Nat.blt q hi) = true := by
      rcases hhi with rfl | hlt
      · rfl
      · simp [Nat.blt_eq.mpr (lt_of_le_of_lt hlo hlt)]
    by_cases hb : ((Nat.beq hi 0 || Nat.blt q hi) && condB (k' + 1) u s q && okL (u * q)) = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
      · have h1 := h.1
        rw [if_pos (wheelB_of hq1 h17)] at h1
        rcases ys with _ | ⟨y, ys⟩
        · trivial
        · obtain ⟨-, -, -, hdef, hrest⟩ := hc
          exact leLoop_sound hq1 hinv (hnext q · · hodd h17) 80 1 q (1 + q) (pow_one q).symm
            (by simp [sigmaPE]) h1 e1 (y :: ys) he1 hlen hdef hrest
      · have hodd1 : q1 % 2 = 1 := by
          rcases hq1.eq_two_or_odd with h2 | h2
          · omega
          · exact h2
        exact lqLoop_sound hinv hnext f (q + 2) (by omega) (by omega) h.2 q1 e1 ys hlen hhi
          (csol_with hc (by omega))
    · by_cases hc1 : condB (k' + 1) u s q = true
      · have hok : okL (u * q) = false := by
          cases h2 : okL (u * q)
          · rfl
          · rw [hh, hc1, h2] at hb
            exact absurd rfl hb
        rcases ys with _ | ⟨y, ys⟩
        · trivial
        · obtain ⟨-, -, -, -, hrest⟩ := hc
          have hle : u * q ≤ u * q1 ^ e1 :=
            Nat.mul_le_mul_left _ (le_trans hlo (pow_ge_self hq1.one_lt.le he1))
          exact deep _ _ _ _ (invBound hinv) (okL_false hle hok) hrest
      · exfalso
        apply hc1
        have := condB_of_csol hc (by omega) le_rfl
        have hl : ((q1, e1) :: ys).length = k' + 1 := by simp [hlen]
        rwa [hl] at this

private def lchk (sk : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | 1, u, s, lo, _ => nodeOK 1 u s lo
  | k + 2, u, s, lo, hi => nodeOK (k + 2) u s lo &&
      lqLoop (k + 2) u s hi
        (fun u' s' lo' => skipB sk (k + 1) u' s' lo' || lchk sk (k + 1) u' s' lo' 0) 1000000 lo

private lemma lchk_sound (sk : List (ℕ × ℕ × ℕ × ℕ))
    (hsk : ∀ x ∈ sk, LGh x.1 x.2.1 x.2.2.1 x.2.2.2 0) :
    ∀ (k u s lo hi : ℕ), lchk sk k u s lo hi = true → lo % 2 = 1 → 17 ≤ lo → LGh k u s lo hi
  | 0, _, _, _, _, _, _, _ => by
    intro _ ys hlen _ hc
    rcases ys with _ | ⟨y, ys⟩
    · exact False.elim hc
    · simp at hlen
  | 1, u, s, lo, hi, h, _, h17 => by
    intro _ ys hlen _ hc
    rcases ys with _ | ⟨⟨q, e⟩, ys⟩
    · exact False.elim hc
    · have h' : nodeOK 1 u s lo = true := h
      refine ⟨nodeOK_sound h' (by omega) hlen hc, ?_⟩
      have : ys = [] := by simpa using hlen
      subst this
      trivial
  | k + 2, u, s, lo, hi, h, hodd, h17 => by
    intro hinv ys hlen hhd hc
    change (nodeOK (k + 2) u s lo && lqLoop (k + 2) u s hi
      (fun u' s' lo' => skipB sk (k + 1) u' s' lo' || lchk sk (k + 1) u' s' lo' 0) 1000000 lo) = true at h
    rw [Bool.and_eq_true] at h
    rcases ys with _ | ⟨⟨q, e⟩, ys⟩
    · exact False.elim hc
    · refine ⟨nodeOK_sound h.1 (by omega) hlen hc, ?_⟩
      have hl : ys.length = k + 1 := by simp at hlen; omega
      refine lqLoop_sound (k' := k + 1) hinv ?_ 1000000 lo hodd h17 h.2 q e ys hl
        (hhd (q, e) (by simp)) hc
      intro q' u' s' hqo hq17 hinv' hn ys' hlen' hc'
      rcases Bool.or_eq_true_iff.mp hn with hskp | hc2
      · obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp hskp
        simp only [Bool.and_eq_true, Nat.beq_eq] at hxe
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hxe
        have := hsk x hx
        rw [h1, h2, h3, h4] at this
        exact this hinv' ys' hlen' (fun _ _ => Or.inl rfl) hc'
      · exact lchk_sound sk hsk (k + 1) u' s' (q' + 2) 0 hc2 (by omega) (by omega) hinv' ys' hlen'
          (fun _ _ => Or.inl rfl) hc'

private lemma lsk_nil : ∀ x ∈ ([] : List (ℕ × ℕ × ℕ × ℕ)), LGh x.1 x.2.1 x.2.2.1 x.2.2.2 0 := by
  simp

/- ### Assembly of the cases -/

private lemma not_dvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

private lemma sig_step {u s q e : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 6561 * u)
    (hs : ∑ d ∈ (6561 * u).divisors, d = s) :
    ∑ d ∈ (6561 * (u * q ^ e)).divisors, d = s * sigmaPE q e := by
  rw [show 6561 * (u * q ^ e) = 6561 * u * q ^ e by ring, sig_mul_pow hq hnd, hs]

private lemma nd_step {q u p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (h : ¬ q ∣ 6561 * u) : ¬ q ∣ 6561 * (u * p ^ k) := by
  rw [show 6561 * (u * p ^ k) = 6561 * u * p ^ k by ring]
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

private lemma core_gen {u0 S0 q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hu0 : 77 ≤ u0) (hS0 : ∑ d ∈ (6561 * u0).divisors, d = S0)
    (hcov0 : Cov (6561 * u0)) (h505197 : 505197 ∣ 6561 * u0)
    (nd0 : ∀ q, q.Prime → 17 ≤ q → ¬ q ∣ 6561 * u0)
    (hroot : Good 4 u0 S0 17 NB) (hlift : LG 4 u0 S0 17)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have g1 := pow_ge_self hq1.one_lt.le he1
  have g2 := pow_ge_self hq2.one_lt.le he2
  have g3 := pow_ge_self hq3.one_lt.le he3
  have g4 := pow_ge_self hq4.one_lt.le he4
  have nd2 : ¬ q2 ∣ 6561 * (u0 * q1 ^ e1) := nd_step hq2 hq1 (by omega) (nd0 q2 hq2 (by omega))
  have nd3 : ¬ q3 ∣ 6561 * (u0 * q1 ^ e1 * q2 ^ e2) :=
    nd_step hq3 hq2 (by omega) (nd_step hq3 hq1 (by omega) (nd0 q3 hq3 (by omega)))
  have nd4 : ¬ q4 ∣ 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
    nd_step hq4 hq3 (by omega) (nd_step hq4 hq2 (by omega)
      (nd_step hq4 hq1 (by omega) (nd0 q4 hq4 (by omega))))
  have hS1 := sig_step (e := e1) hq1 (nd0 q1 hq1 hlo) hS0
  have hS2 := sig_step (e := e2) hq2 nd2 hS1
  have hS3 := sig_step (e := e3) hq3 nd3 hS2
  have hS4 := sig_step (e := e4) hq4 nd4 hS3
  have hb1 : 77 * 17 ≤ u0 * q1 ^ e1 := Nat.mul_le_mul hu0 (le_trans hlo g1)
  have hb2 : 77 * 17 * 19 ≤ u0 * q1 ^ e1 * q2 ^ e2 :=
    Nat.mul_le_mul hb1 (le_trans (by omega) g2)
  have hb3 : 77 * 17 * 19 * 21 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    Nat.mul_le_mul hb2 (le_trans (by omega) g3)
  have hb4 : 77 * 17 * 19 * 21 * 23 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
    Nat.mul_le_mul hb3 (le_trans (by omega) g4)
  have hp1 : 2 ≤ q1 ^ e1 := le_trans hq1.two_le g1
  have hp2 : 2 ≤ q2 ^ e2 := le_trans hq2.two_le g2
  have hp3 : 2 ≤ q3 ^ e3 := le_trans hq3.two_le g3
  have hp4 : 2 ≤ q4 ^ e4 := le_trans hq4.two_le g4
  have hdvd1 : 6561 * u0 ∣ 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
    ⟨q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by ring⟩
  have m0 : 6561 * u0 ∈ (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      6561 * u0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))) by ring]
    exact mem_prop_mul (by omega) (le_trans hp1 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m1 : 6561 * (u0 * q1 ^ e1) ∈
      (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      6561 * (u0 * q1 ^ e1) * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)) by ring]
    exact mem_prop_mul (by omega) (le_trans hp2 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m2 : 6561 * (u0 * q1 ^ e1 * q2 ^ e2) ∈
      (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      6561 * (u0 * q1 ^ e1 * q2 ^ e2) * (q3 ^ e3 * q4 ^ e4) by ring]
    exact mem_prop_mul (by omega) (le_trans hp3 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m3 : 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ∈
      (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 by ring]
    exact mem_prop_mul (by omega) hp4
  have hd0 := def_sig (by omega) (hdef _ m0)
  have hd1 := def_sig (by omega) (hdef _ m1)
  have hd2 := def_sig (by omega) (hdef _ m2)
  have hd3 := def_sig (by omega) (hdef _ m3)
  rw [hS0] at hd0
  rw [hS1] at hd1
  rw [hS2] at hd2
  rw [hS3] at hd3
  have hP0 := propsum (N := 6561 * u0) (by omega)
  have hP1 := propsum (N := 6561 * (u0 * q1 ^ e1)) (by omega)
  have hP2 := propsum (N := 6561 * (u0 * q1 ^ e1 * q2 ^ e2)) (by omega)
  have hP3 := propsum (N := 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by omega)
  have hP4 := propsum (N := 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by omega)
  rw [hS0] at hP0
  rw [hS1] at hP1
  rw [hS2] at hP2
  rw [hS3] at hP3
  rw [hS4] at hP4
  have hAb0 := hW.1
  unfold Nat.Abundant at hAb0
  have hAb : 2 * (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) <
      S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
  have finish : ∀ T ⊆ (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      ∑ d ∈ T, d = S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
        2 * (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) → False := by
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
      2 * (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) ∈ Ds
  · refine hroot (by omega) hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl ?_
      ⟨hlo, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun _ => hd3, by omega, hq4, he4, fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 46
  · obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h505197 hdvd1) (by omega) _ hsm (by omega) hDs
    exact finish T hT hs
  have hcs : CSol u0 S0 17 [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨hlo, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have h3 : ∀ u, 3 ∣ 6561 * u := fun u => ⟨2187 * u, by ring⟩
  have L1 : 50 * q1 + 46 ≤ ∑ d ∈ (6561 * u0).properDivisors, d := by omega
  have cov1 := cov_qlift hq1 (by omega) (nd0 q1 hq1 hlo) (h3 u0) (by omega) hcov0 L1 e1
  rw [show 6561 * u0 * q1 ^ e1 = 6561 * (u0 * q1 ^ e1) by ring] at cov1
  have L2 : 50 * q2 + 46 ≤ ∑ d ∈ (6561 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (h3 _) (by omega) cov1 L2 e2
  rw [show 6561 * (u0 * q1 ^ e1) * q2 ^ e2 = 6561 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 50 * q3 + 46 ≤ ∑ d ∈ (6561 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (h3 _) (by omega) cov2 L3 e3
  rw [show 6561 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 50 * q4 + 46 ≤ ∑ d ∈ (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (h3 _) (by omega) cov3 L4 e4
  rw [show 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
  exact finish T hT hs



/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
set_option maxHeartbeats 3000000 in
private theorem near0 : Good 2 3360203 44085160704 153 NB :=
  (good_split (chkN_sound [] sk_nil 2 3360203 44085160704 153 1873 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3360203 44085160704 1873 3593 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3360203 44085160704 3593 5313 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3360203 44085160704 5313 6549 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3360203 44085160704 6549 7549 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3360203 44085160704 7549 8501 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3360203 44085160704 8501 9471 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3360203 44085160704 9471 10455 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3360203 44085160704 10455 11445 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3360203 44085160704 11445 NB (by decide +kernel) rfl (by decide)))))))))))

private theorem near1 : Good 2 76615988603 1005229834372608 153 NB :=
  (chkN_sound [] sk_nil 2 76615988603 1005229834372608 153 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near2 : Good 2 3493721 45825364416 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 3493721 45825364416 159 1879 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3493721 45825364416 1879 2859 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3493721 45825364416 2859 3571 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3493721 45825364416 3571 4515 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3493721 45825364416 4515 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near3 : Good 2 3627239 47565568128 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 3627239 47565568128 165 1669 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3627239 47565568128 1669 2359 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3627239 47565568128 2359 3045 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3627239 47565568128 3045 NB (by decide +kernel) rfl (by decide)))))

private theorem near4 : Good 2 96372112991 1263817145160960 165 NB :=
  (chkN_sound [] sk_nil 2 96372112991 1263817145160960 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near5 : Good 2 620613917 8137482591264 169 NB :=
  (good_split (chkN_sound [] sk_nil 2 620613917 8137482591264 169 1625 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 620613917 8137482591264 1625 2595 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 620613917 8137482591264 2595 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near6 : Good 2 666010037 8730892057056 175 NB :=
  (good_split (chkN_sound [] sk_nil 2 666010037 8730892057056 175 1503 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 666010037 8730892057056 1503 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near7 : Good 2 4294829 56266586688 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 4294829 56266586688 195 1135 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4294829 56266586688 1135 NB (by decide +kernel) rfl (by decide)))

private theorem near8 : Good 2 159978085421 2095930354128000 195 NB :=
  (chkN_sound [] sk_nil 2 159978085421 2095930354128000 195 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 863616677 11313354365664 199 NB :=
  (chkN_sound [] sk_nil 2 863616677 11313354365664 199 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near10 : Good 2 4428347 58006790400 201 NB :=
  (good_split (chkN_sound [] sk_nil 2 4428347 58006790400 201 1105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4428347 58006790400 1105 NB (by decide +kernel) rfl (by decide)))

private theorem near11 : Good 2 175366969547 2297184913420800 201 NB :=
  (chkN_sound [] sk_nil 2 175366969547 2297184913420800 201 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 4695383 61487197824 213 NB :=
  (chkN_sound [] sk_nil 2 4695383 61487197824 213 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 209043146543 2737533021520128 213 NB :=
  (chkN_sound [] sk_nil 2 209043146543 2737533021520128 213 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 2 1146674837 15011287253664 229 NB :=
  (chkN_sound [] sk_nil 2 1146674837 15011287253664 229 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 5095937 66707808960 231 NB :=
  (chkN_sound [] sk_nil 2 5095937 66707808960 231 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 1271113613 16636637520672 241 NB :=
  (chkN_sound [] sk_nil 2 1271113613 16636637520672 241 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 1469788397 19231281255264 259 NB :=
  (chkN_sound [] sk_nil 2 1469788397 19231281255264 259 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 1610249333 21065455967712 271 NB :=
  (chkN_sound [] sk_nil 2 1610249333 21065455967712 271 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 6164081 80629438656 279 NB :=
  (chkN_sound [] sk_nil 2 6164081 80629438656 279 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 2 472963771049 6186696828074880 279 NB :=
  (chkN_sound [] sk_nil 2 472963771049 6186696828074880 279 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 2 6297599 82369642368 285 NB :=
  (chkN_sound [] sk_nil 2 6297599 82369642368 285 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 2 6431117 84109846080 291 NB :=
  (chkN_sound [] sk_nil 2 6431117 84109846080 291 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 2 1910397797 24984394727136 295 NB :=
  (chkN_sound [] sk_nil 2 1910397797 24984394727136 295 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 2 2152332413 28142864464416 313 NB :=
  (chkN_sound [] sk_nil 2 2152332413 28142864464416 313 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 2 6965189 91070660928 315 NB :=
  (chkN_sound [] sk_nil 2 6965189 91070660928 315 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 2 682372601141 8922192651116160 315 NB :=
  (chkN_sound [] sk_nil 2 682372601141 8922192651116160 315 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 2 2321633237 30352923178656 325 NB :=
  (chkN_sound [] sk_nil 2 2321633237 30352923178656 325 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 2 7365743 96291272064 333 NB :=
  (chkN_sound [] sk_nil 2 7365743 96291272064 333 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 2 806998168823 10549864349875968 333 NB :=
  (chkN_sound [] sk_nil 2 806998168823 10549864349875968 333 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 2 7499261 98031475776 339 NB :=
  (chkN_sound [] sk_nil 2 7499261 98031475776 339 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 2 851683572509 11133434703880320 339 NB :=
  (chkN_sound [] sk_nil 2 851683572509 11133434703880320 339 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 2 3906758933 51040464906912 421 NB :=
  (chkN_sound [] sk_nil 2 3906758933 51040464906912 421 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 2 9368513 122394327744 423 NB :=
  (chkN_sound [] sk_nil 2 9368513 122394327744 423 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 2 4249633157 55514528650464 439 NB :=
  (chkN_sound [] sk_nil 2 4249633157 55514528650464 439 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near35 : Good 3 22253 290033952 19 NB :=
  (good_split (chkN_sound [(2, 3360203, 44085160704, 153), (2, 76615988603, 1005229834372608, 153), (2, 3493721, 45825364416, 159), (2, 3627239, 47565568128, 165), (2, 96372112991, 1263817145160960, 165), (2, 620613917, 8137482591264, 169), (2, 666010037, 8730892057056, 175), (2, 4294829, 56266586688, 195), (2, 159978085421, 2095930354128000, 195), (2, 863616677, 11313354365664, 199)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 sk_nil)))))))))) 3 22253 290033952 19 199 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 4428347, 58006790400, 201), (2, 175366969547, 2297184913420800, 201), (2, 4695383, 61487197824, 213), (2, 209043146543, 2737533021520128, 213), (2, 1146674837, 15011287253664, 229), (2, 5095937, 66707808960, 231), (2, 1271113613, 16636637520672, 241), (2, 1469788397, 19231281255264, 259), (2, 1610249333, 21065455967712, 271), (2, 6164081, 80629438656, 279), (2, 472963771049, 6186696828074880, 279)] (sk_cons near10 (sk_cons near11 (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 (sk_cons near20 sk_nil))))))))))) 3 22253 290033952 199 279 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 6297599, 82369642368, 285), (2, 6431117, 84109846080, 291), (2, 1910397797, 24984394727136, 295), (2, 2152332413, 28142864464416, 313), (2, 6965189, 91070660928, 315), (2, 682372601141, 8922192651116160, 315), (2, 2321633237, 30352923178656, 325), (2, 7365743, 96291272064, 333), (2, 806998168823, 10549864349875968, 333), (2, 7499261, 98031475776, 339), (2, 851683572509, 11133434703880320, 339)] (sk_cons near21 (sk_cons near22 (sk_cons near23 (sk_cons near24 (sk_cons near25 (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 (sk_cons near31 sk_nil))))))))))) 3 22253 290033952 279 339 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 3906758933, 51040464906912, 421), (2, 9368513, 122394327744, 423), (2, 4249633157, 55514528650464, 439)] (sk_cons near32 (sk_cons near33 (sk_cons near34 sk_nil))) 3 22253 290033952 339 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near36 : Good 2 1009685369 13246217145408 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 1009685369 13246217145408 159 1879 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1009685369 13246217145408 1879 3599 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1009685369 13246217145408 3599 5019 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1009685369 13246217145408 5019 5983 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1009685369 13246217145408 5983 6933 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1009685369 13246217145408 6933 7909 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1009685369 13246217145408 7909 8853 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1009685369 13246217145408 8853 NB (by decide +kernel) rfl (by decide)))))))))

set_option maxHeartbeats 3000000 in
private theorem near37 : Good 2 1048272071 13749238049664 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 1048272071 13749238049664 165 1885 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1048272071 13749238049664 1885 3003 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1048272071 13749238049664 3003 3975 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1048272071 13749238049664 3975 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near38 : Good 2 1241205581 16264342570944 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 1241205581 16264342570944 195 1389 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1241205581 16264342570944 1389 NB (by decide +kernel) rfl (by decide)))

private theorem near39 : Good 2 249585219653 3270222735385632 199 NB :=
  (chkN_sound [] sk_nil 2 249585219653 3270222735385632 199 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 2 1279792283 16767363475200 201 NB :=
  (chkN_sound [] sk_nil 2 1279792283 16767363475200 201 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 2 1356965687 17773405283712 213 NB :=
  (chkN_sound [] sk_nil 2 1356965687 17773405283712 213 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 2 331389027893 4339142156929632 229 NB :=
  (chkN_sound [] sk_nil 2 331389027893 4339142156929632 229 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 1472725793 19282467996480 231 NB :=
  (chkN_sound [] sk_nil 2 1472725793 19282467996480 231 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 367351834157 4808963681504736 241 NB :=
  (chkN_sound [] sk_nil 2 367351834157 4808963681504736 241 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 2 405166802117 5302930209484128 253 NB :=
  (chkN_sound [] sk_nil 2 405166802117 5302930209484128 253 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 2 1781419409 23306635230528 279 NB :=
  (chkN_sound [] sk_nil 2 1781419409 23306635230528 279 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 2 1820006111 23809656134784 285 NB :=
  (chkN_sound [] sk_nil 2 1820006111 23809656134784 285 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 2 1858592813 24312677039040 291 NB :=
  (chkN_sound [] sk_nil 2 1858592813 24312677039040 291 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 2 552104963333 7221954959220768 295 NB :=
  (chkN_sound [] sk_nil 2 552104963333 7221954959220768 295 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 2 622024067357 8134937900445408 313 NB :=
  (chkN_sound [] sk_nil 2 622024067357 8134937900445408 313 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 2012939621 26324760656064 315 NB :=
  (chkN_sound [] sk_nil 2 2012939621 26324760656064 315 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 2 670952005493 8773774448850528 325 NB :=
  (chkN_sound [] sk_nil 2 670952005493 8773774448850528 325 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 2 2128699727 27833823368832 333 NB :=
  (chkN_sound [] sk_nil 2 2128699727 27833823368832 333 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 2 2167286429 28336844273088 339 NB :=
  (chkN_sound [] sk_nil 2 2167286429 28336844273088 339 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 2 2321633237 30348927890112 363 NB :=
  (chkN_sound [] sk_nil 2 2321633237 30348927890112 363 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near56 : Good 3 6431117 83836817376 19 NB :=
  (good_split (chkN_sound [(2, 1009685369, 13246217145408, 159), (2, 1048272071, 13749238049664, 165), (2, 1241205581, 16264342570944, 195), (2, 249585219653, 3270222735385632, 199), (2, 1279792283, 16767363475200, 201), (2, 1356965687, 17773405283712, 213), (2, 331389027893, 4339142156929632, 229), (2, 1472725793, 19282467996480, 231), (2, 367351834157, 4808963681504736, 241), (2, 405166802117, 5302930209484128, 253)] (sk_cons near36 (sk_cons near37 (sk_cons near38 (sk_cons near39 (sk_cons near40 (sk_cons near41 (sk_cons near42 (sk_cons near43 (sk_cons near44 (sk_cons near45 sk_nil)))))))))) 3 6431117 83836817376 19 253 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1781419409, 23306635230528, 279), (2, 1820006111, 23809656134784, 285), (2, 1858592813, 24312677039040, 291), (2, 552104963333, 7221954959220768, 295), (2, 622024067357, 8134937900445408, 313), (2, 2012939621, 26324760656064, 315), (2, 670952005493, 8773774448850528, 325), (2, 2128699727, 27833823368832, 333), (2, 2167286429, 28336844273088, 339), (2, 2321633237, 30348927890112, 363)] (sk_cons near46 (sk_cons near47 (sk_cons near48 (sk_cons near49 (sk_cons near50 (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 (sk_cons near55 sk_nil)))))))))) 3 6431117 83836817376 253 363 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 6431117 83836817376 363 NB (by decide +kernel) rfl (by decide))))

private theorem near57 : Good 2 358708412909 4700398302020928 195 NB :=
  (chkN_sound [] sk_nil 2 358708412909 4700398302020928 195 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 2 369859969787 4845771445382400 201 NB :=
  (chkN_sound [] sk_nil 2 369859969787 4845771445382400 201 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 392163083543 5136517732105344 213 NB :=
  (chkN_sound [] sk_nil 2 392163083543 5136517732105344 213 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 2 425617754177 5572637162189760 231 NB :=
  (chkN_sound [] sk_nil 2 425617754177 5572637162189760 231 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 2 514830209201 6735622309081536 279 NB :=
  (chkN_sound [] sk_nil 2 514830209201 6735622309081536 279 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 2 525981766079 6880995452443008 285 NB :=
  (chkN_sound [] sk_nil 2 525981766079 6880995452443008 285 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 537133322957 7026368595804480 291 NB :=
  (chkN_sound [] sk_nil 2 537133322957 7026368595804480 291 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 581739550469 7607861169250368 315 NB :=
  (chkN_sound [] sk_nil 2 581739550469 7607861169250368 315 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 2 615194221103 8043980599334784 333 NB :=
  (chkN_sound [] sk_nil 2 615194221103 8043980599334784 333 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near66 : Good 3 1858592813 24228857226912 19 NB :=
  (good_split (chkN_sound [(2, 358708412909, 4700398302020928, 195), (2, 369859969787, 4845771445382400, 201), (2, 392163083543, 5136517732105344, 213), (2, 425617754177, 5572637162189760, 231), (2, 514830209201, 6735622309081536, 279), (2, 525981766079, 6880995452443008, 285), (2, 537133322957, 7026368595804480, 291), (2, 581739550469, 7607861169250368, 315), (2, 615194221103, 8043980599334784, 333)] (sk_cons near57 (sk_cons near58 (sk_cons near59 (sk_cons near60 (sk_cons near61 (sk_cons near62 (sk_cons near63 (sk_cons near64 (sk_cons near65 sk_nil))))))))) 3 1858592813 24228857226912 19 353 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1858592813 24228857226912 353 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near67 : Good 2 98021 1284840960 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 98021 1284840960 69 1237 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 98021 1284840960 1237 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near68 : Good 2 440016269 5768935910400 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 440016269 5768935910400 69 1533 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 440016269 5768935910400 1533 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near69 : Good 2 29481090023 386518724891520 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 29481090023 386518724891520 69 1513 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 29481090023 386518724891520 1513 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near70 : Good 2 7374983 96608703360 73 NB :=
  (good_split (chkN_sound [] sk_nil 2 7374983 96608703360 73 1071 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7374983 96608703360 1071 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near71 : Good 2 106799 1398209280 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 106799 1398209280 75 841 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 106799 1398209280 841 NB (by decide +kernel) rfl (by decide)))

private theorem near72 : Good 2 569131871 7452455462400 75 NB :=
  (chkN_sound [] sk_nil 2 569131871 7452455462400 75 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 41546626583 544029267649920 75 NB :=
  (chkN_sound [] sk_nil 2 41546626583 544029267649920 75 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 115577 1511577600 81 NB :=
  (chkN_sound [] sk_nil 2 115577 1511577600 81 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 2 721316057 9435267379200 81 NB :=
  (chkN_sound [] sk_nil 2 721316057 9435267379200 81 NB (by decide +kernel) rfl (by decide))

private theorem near76 : Good 2 11588423 151365601920 91 NB :=
  (chkN_sound [] sk_nil 2 11588423 151365601920 91 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 2 91791898583 1198968633333120 91 NB :=
  (chkN_sound [] sk_nil 2 91791898583 1198968633333120 91 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 1598659601 20849189836800 105 NB :=
  (chkN_sound [] sk_nil 2 1598659601 20849189836800 105 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 191769456263 2500077569358720 109 NB :=
  (chkN_sound [] sk_nil 2 191769456263 2500077569358720 109 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 2 206514389543 2691839704744320 111 NB :=
  (chkN_sound [] sk_nil 2 206514389543 2691839704744320 111 NB (by decide +kernel) rfl (by decide))

private theorem near81 : Good 2 18681047 243420677760 115 NB :=
  (chkN_sound [] sk_nil 2 18681047 243420677760 115 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 2 185801 2418524160 129 NB :=
  (chkN_sound [] sk_nil 2 185801 2418524160 129 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 2 2996784329 39010794700800 129 NB :=
  (chkN_sound [] sk_nil 2 2996784329 39010794700800 129 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 2 380591609783 4954370945896320 129 NB :=
  (chkN_sound [] sk_nil 2 380591609783 4954370945896320 129 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 2 25106543 326746392960 133 NB :=
  (chkN_sound [] sk_nil 2 25106543 326746392960 133 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 430853384423 5607297343689600 133 NB :=
  (chkN_sound [] sk_nil 2 430853384423 5607297343689600 133 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 546139422983 7104530374581120 141 NB :=
  (chkN_sound [] sk_nil 2 546139422983 7104530374581120 141 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near88 : Good 3 1463 18894720 21 NB :=
  (good_split (chkN_sound [(2, 98021, 1284840960, 69), (2, 440016269, 5768935910400, 69), (2, 29481090023, 386518724891520, 69), (2, 7374983, 96608703360, 73), (2, 106799, 1398209280, 75), (2, 569131871, 7452455462400, 75), (2, 41546626583, 544029267649920, 75), (2, 115577, 1511577600, 81), (2, 721316057, 9435267379200, 81), (2, 11588423, 151365601920, 91), (2, 91791898583, 1198968633333120, 91)] (sk_cons near67 (sk_cons near68 (sk_cons near69 (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 (sk_cons near74 (sk_cons near75 (sk_cons near76 (sk_cons near77 sk_nil))))))))))) 3 1463 18894720 21 91 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1598659601, 20849189836800, 105), (2, 191769456263, 2500077569358720, 109), (2, 206514389543, 2691839704744320, 111), (2, 18681047, 243420677760, 115), (2, 185801, 2418524160, 129), (2, 2996784329, 39010794700800, 129), (2, 380591609783, 4954370945896320, 129), (2, 25106543, 326746392960, 133), (2, 430853384423, 5607297343689600, 133), (2, 546139422983, 7104530374581120, 141)] (sk_cons near78 (sk_cons near79 (sk_cons near80 (sk_cons near81 (sk_cons near82 (sk_cons near83 (sk_cons near84 (sk_cons near85 (sk_cons near86 (sk_cons near87 sk_nil)))))))))) 3 1463 18894720 91 141 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1463 18894720 141 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near89 : Good 2 41723297 547191091200 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 41723297 547191091200 81 1801 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 41723297 547191091200 1801 2765 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 41723297 547191091200 2765 NB (by decide +kernel) rfl (by decide))))

private theorem near90 : Good 2 4183420703 54794347895040 91 NB :=
  (chkN_sound [] sk_nil 2 4183420703 54794347895040 91 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 2 54398729 711348418560 105 NB :=
  (chkN_sound [] sk_nil 2 54398729 711348418560 105 NB (by decide +kernel) rfl (by decide))

private theorem near92 : Good 2 577116115961 7547406720921600 105 NB :=
  (chkN_sound [] sk_nil 2 577116115961 7547406720921600 105 NB (by decide +kernel) rfl (by decide))

private theorem near93 : Good 2 6743857967 88118285349120 115 NB :=
  (chkN_sound [] sk_nil 2 6743857967 88118285349120 115 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 2 67074161 875505745920 129 NB :=
  (chkN_sound [] sk_nil 2 67074161 875505745920 129 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 2 1081839142769 14121907681689600 129 NB :=
  (chkN_sound [] sk_nil 2 1081839142769 14121907681689600 129 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 2 9063462023 118282194251520 133 NB :=
  (chkN_sound [] sk_nil 2 9063462023 118282194251520 133 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 2 82918451 1080702405120 159 NB :=
  (chkN_sound [] sk_nil 2 82918451 1080702405120 159 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 2 2043856898699 26639314286208000 159 NB :=
  (chkN_sound [] sk_nil 2 2043856898699 26639314286208000 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near99 : Good 3 528143 6839888640 21 NB :=
  (good_split (chkN_sound [(2, 41723297, 547191091200, 81), (2, 4183420703, 54794347895040, 91), (2, 54398729, 711348418560, 105), (2, 577116115961, 7547406720921600, 105), (2, 6743857967, 88118285349120, 115), (2, 67074161, 875505745920, 129), (2, 1081839142769, 14121907681689600, 129), (2, 9063462023, 118282194251520, 133), (2, 82918451, 1080702405120, 159), (2, 2043856898699, 26639314286208000, 159)] (sk_cons near89 (sk_cons near90 (sk_cons near91 (sk_cons near92 (sk_cons near93 (sk_cons near94 (sk_cons near95 (sk_cons near96 (sk_cons near97 (sk_cons near98 sk_nil)))))))))) 3 528143 6839888640 21 159 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 528143 6839888640 159 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near100 : Good 2 792742643 10396706311680 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 792742643 10396706311680 81 1801 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 792742643 10396706311680 1801 2769 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 792742643 10396706311680 2769 NB (by decide +kernel) rfl (by decide))))

private theorem near101 : Good 2 79484993357 1041100178285856 91 NB :=
  (chkN_sound [] sk_nil 2 79484993357 1041100178285856 91 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 2 1033575851 13515718205184 105 NB :=
  (chkN_sound [] sk_nil 2 1033575851 13515718205184 105 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 2 1274409059 16634730098688 129 NB :=
  (chkN_sound [] sk_nil 2 1274409059 16634730098688 129 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 2 172205778437 2247378028098528 133 NB :=
  (chkN_sound [] sk_nil 2 172205778437 2247378028098528 133 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 2 1575450569 20533494965568 159 NB :=
  (chkN_sound [] sk_nil 2 1575450569 20533494965568 159 NB (by decide +kernel) rfl (by decide))

private theorem near106 : Good 2 1635658871 21313247938944 165 NB :=
  (chkN_sound [] sk_nil 2 1635658871 21313247938944 165 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 2 279858222413 3646254862335072 169 NB :=
  (chkN_sound [] sk_nil 2 279858222413 3646254862335072 169 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near108 : Good 3 10034717 129958828896 21 NB :=
  (good_split (chkN_sound [(2, 792742643, 10396706311680, 81), (2, 79484993357, 1041100178285856, 91), (2, 1033575851, 13515718205184, 105), (2, 1274409059, 16634730098688, 129), (2, 172205778437, 2247378028098528, 133), (2, 1575450569, 20533494965568, 159), (2, 1635658871, 21313247938944, 165), (2, 279858222413, 3646254862335072, 169)] (sk_cons near100 (sk_cons near101 (sk_cons near102 (sk_cons near103 (sk_cons near104 (sk_cons near105 (sk_cons near106 (sk_cons near107 sk_nil)))))))) 3 10034717 129958828896 21 189 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 10034717 129958828896 189 NB (by decide +kernel) rfl (by decide)))

private theorem near109 : Good 2 460061670299 6005139984150528 129 NB :=
  (chkN_sound [] sk_nil 2 460061670299 6005139984150528 129 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 2 568737655409 7412594667935808 159 NB :=
  (chkN_sound [] sk_nil 2 568737655409 7412594667935808 159 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 2 699148837541 9101540288478144 195 NB :=
  (chkN_sound [] sk_nil 2 699148837541 9101540288478144 195 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near112 : Good 3 3622532837 46915156126176 21 NB :=
  (good_split (chkN_sound [(2, 460061670299, 6005139984150528, 129), (2, 568737655409, 7412594667935808, 159), (2, 699148837541, 9101540288478144, 195)] (sk_cons near109 (sk_cons near110 (sk_cons near111 sk_nil))) 3 3622532837 46915156126176 21 195 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3622532837 46915156126176 195 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near113 : Good 2 47598995213 623818795378272 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 47598995213 623818795378272 49 1337 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 47598995213 623818795378272 1337 NB (by decide +kernel) rfl (by decide)))

private theorem near114 : Good 2 108622243037 1413196943185248 73 NB :=
  (chkN_sound [] sk_nil 2 108622243037 1413196943185248 73 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 2 1572986261 20453075258304 75 NB :=
  (chkN_sound [] sk_nil 2 1572986261 20453075258304 75 NB (by decide +kernel) rfl (by decide))

private theorem near116 : Good 2 1702272803 22111432711680 81 NB :=
  (chkN_sound [] sk_nil 2 1702272803 22111432711680 81 NB (by decide +kernel) rfl (by decide))

private theorem near117 : Good 2 148442497973 1927287753731808 85 NB :=
  (chkN_sound [] sk_nil 2 148442497973 1927287753731808 85 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 2 170679783197 2214183593165856 91 NB :=
  (chkN_sound [] sk_nil 2 170679783197 2214183593165856 91 NB (by decide +kernel) rfl (by decide))

private theorem near119 : Good 2 219808669157 2847676140355488 103 NB :=
  (chkN_sound [] sk_nil 2 219808669157 2847676140355488 103 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 2 2219418971 28744862525184 105 NB :=
  (chkN_sound [] sk_nil 2 2219418971 28744862525184 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near121 : Good 3 21547757 276392908896 25 NB :=
  (good_split (chkN_sound [(2, 47598995213, 623818795378272, 49), (2, 108622243037, 1413196943185248, 73), (2, 1572986261, 20453075258304, 75), (2, 1702272803, 22111432711680, 81), (2, 148442497973, 1927287753731808, 85), (2, 170679783197, 2214183593165856, 91), (2, 219808669157, 2847676140355488, 103), (2, 2219418971, 28744862525184, 105)] (sk_cons near113 (sk_cons near114 (sk_cons near115 (sk_cons near116 (sk_cons near117 (sk_cons near118 (sk_cons near119 (sk_cons near120 sk_nil)))))))) 3 21547757 276392908896 25 125 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 21547757 276392908896 125 NB (by decide +kernel) rfl (by decide)))

private theorem near122 : Good 3 11398763453 146211871479648 25 NB :=
  (chkN_sound [] sk_nil 3 11398763453 146211871479648 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near123 : Good 2 2007467 26331681792 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 2007467 26331681792 33 1753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2007467 26331681792 1753 2921 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2007467 26331681792 2921 3585 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2007467 26331681792 3585 4297 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2007467 26331681792 4297 NB (by decide +kernel) rfl (by decide))))))

private theorem near124 : Good 2 182987805077 2383350462523680 43 NB :=
  (chkN_sound [] sk_nil 2 182987805077 2383350462523680 43 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 2 221391296357 2880193091876256 45 NB :=
  (chkN_sound [] sk_nil 2 221391296357 2880193091876256 45 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 2 5115803 65829204480 81 NB :=
  (chkN_sound [] sk_nil 2 5115803 65829204480 81 NB (by decide +kernel) rfl (by decide))

private theorem near127 : Good 2 2522290395317 32461566477633696 81 NB :=
  (chkN_sound [] sk_nil 2 2522290395317 32461566477633696 81 NB (by decide +kernel) rfl (by decide))

private theorem near128 : Good 2 446110973 5737838035488 85 NB :=
  (chkN_sound [] sk_nil 2 446110973 5737838035488 85 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 2 3073258492997 39528035347141536 85 NB :=
  (chkN_sound [] sk_nil 2 3073258492997 39528035347141536 85 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 2 512940197 6591971963616 91 NB :=
  (chkN_sound [] sk_nil 2 512940197 6591971963616 91 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 4062999300437 52215083981657376 91 NB :=
  (chkN_sound [] sk_nil 2 4062999300437 52215083981657376 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near132 : Good 3 64757 822865056 31 NB :=
  (good_split (chkN_sound [(2, 2007467, 26331681792, 33), (2, 182987805077, 2383350462523680, 43), (2, 221391296357, 2880193091876256, 45)] (sk_cons near123 (sk_cons near124 (sk_cons near125 sk_nil))) 3 64757 822865056 31 45 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 5115803, 65829204480, 81), (2, 2522290395317, 32461566477633696, 81), (2, 446110973, 5737838035488, 85), (2, 3073258492997, 39528035347141536, 85), (2, 512940197, 6591971963616, 91), (2, 4062999300437, 52215083981657376, 91)] (sk_cons near126 (sk_cons near127 (sk_cons near128 (sk_cons near129 (sk_cons near130 (sk_cons near131 sk_nil)))))) 3 64757 822865056 45 93 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 64757 822865056 93 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near133 : Good 2 1688279747 22145851333632 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 1688279747 22145851333632 33 1753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1688279747 22145851333632 1753 3189 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1688279747 22145851333632 3189 4141 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1688279747 22145851333632 4141 5109 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1688279747 22145851333632 5109 NB (by decide +kernel) rfl (by decide))))))

private theorem near134 : Good 2 12361529846897 159702038661070464 63 NB :=
  (chkN_sound [] sk_nil 2 12361529846897 159702038661070464 63 NB (by decide +kernel) rfl (by decide))

private theorem near135 : Good 2 3648862679 47059934083968 69 NB :=
  (chkN_sound [] sk_nil 2 3648862679 47059934083968 69 NB (by decide +kernel) rfl (by decide))

private theorem near136 : Good 2 16379744566031 211299104037016320 69 NB :=
  (chkN_sound [] sk_nil 2 16379744566031 211299104037016320 69 NB (by decide +kernel) rfl (by decide))

private theorem near137 : Good 2 274536071117 3538491808401888 73 NB :=
  (chkN_sound [] sk_nil 2 274536071117 3538491808401888 73 NB (by decide +kernel) rfl (by decide))

private theorem near138 : Good 2 3975626501 51212281209024 75 NB :=
  (chkN_sound [] sk_nil 2 3975626501 51212281209024 75 NB (by decide +kernel) rfl (by decide))

private theorem near139 : Good 2 21186113623829 272961458844097920 75 NB :=
  (chkN_sound [] sk_nil 2 21186113623829 272961458844097920 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near140 : Good 3 54460637 692057854176 31 NB :=
  (good_split (chkN_sound [(2, 1688279747, 22145851333632, 33), (2, 12361529846897, 159702038661070464, 63), (2, 3648862679, 47059934083968, 69), (2, 16379744566031, 211299104037016320, 69), (2, 274536071117, 3538491808401888, 73), (2, 3975626501, 51212281209024, 75), (2, 21186113623829, 272961458844097920, 75)] (sk_cons near133 (sk_cons near134 (sk_cons near135 (sk_cons near136 (sk_cons near137 (sk_cons near138 (sk_cons near139 sk_nil))))))) 3 54460637 692057854176 31 79 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 54460637 692057854176 79 NB (by decide +kernel) rfl (by decide)))

private theorem near141 : Good 2 6745091507 87562818370560 43 NB :=
  (chkN_sound [] sk_nil 2 6745091507 87562818370560 43 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 2 8160677987 105816508541952 45 NB :=
  (chkN_sound [] sk_nil 2 8160677987 105816508541952 45 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 2 5272883 68232612864 49 NB :=
  (chkN_sound [] sk_nil 2 5272883 68232612864 49 NB (by decide +kernel) rfl (by decide))

private theorem near144 : Good 2 8309147 107049925632 61 NB :=
  (chkN_sound [] sk_nil 2 8309147 107049925632 61 NB (by decide +kernel) rfl (by decide))

private theorem near145 : Good 2 33050022467 425557616040960 63 NB :=
  (chkN_sound [] sk_nil 2 33050022467 425557616040960 63 NB (by decide +kernel) rfl (by decide))

private theorem near146 : Good 2 159929 2055745536 69 NB :=
  (chkN_sound [] sk_nil 2 159929 2055745536 69 NB (by decide +kernel) rfl (by decide))

private theorem near147 : Good 2 717921281 9230297456640 69 NB :=
  (chkN_sound [] sk_nil 2 717921281 9230297456640 69 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 2 48100725827 618429959826432 69 NB :=
  (chkN_sound [] sk_nil 2 48100725827 618429959826432 69 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 12032867 154573925376 73 NB :=
  (chkN_sound [] sk_nil 2 12032867 154573925376 73 NB (by decide +kernel) rfl (by decide))

private theorem near150 : Good 2 174251 2237134848 75 NB :=
  (chkN_sound [] sk_nil 2 174251 2237134848 75 NB (by decide +kernel) rfl (by decide))

private theorem near151 : Good 2 67786601267 870446828239872 75 NB :=
  (chkN_sound [] sk_nil 2 67786601267 870446828239872 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near152 : Good 3 2387 30231552 33 NB :=
  (good_split (chkN_sound [(2, 6745091507, 87562818370560, 43), (2, 8160677987, 105816508541952, 45), (2, 5272883, 68232612864, 49), (2, 8309147, 107049925632, 61), (2, 33050022467, 425557616040960, 63), (2, 159929, 2055745536, 69), (2, 717921281, 9230297456640, 69), (2, 48100725827, 618429959826432, 69), (2, 12032867, 154573925376, 73), (2, 174251, 2237134848, 75), (2, 67786601267, 870446828239872, 75)] (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 (sk_cons near145 (sk_cons near146 (sk_cons near147 (sk_cons near148 (sk_cons near149 (sk_cons near150 (sk_cons near151 sk_nil))))))))))) 3 2387 30231552 33 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2387 30231552 75 NB (by decide +kernel) rfl (by decide)))

private theorem near153 : Good 3 2293907 29082753024 33 NB :=
  (chkN_sound [] sk_nil 3 2293907 29082753024 33 NB (by decide +kernel) rfl (by decide))

private theorem near154 : Good 3 2849 35899968 39 NB :=
  (chkN_sound [] sk_nil 3 2849 35899968 39 NB (by decide +kernel) rfl (by decide))

private theorem near155 : Good 3 129437 1627780128 43 NB :=
  (chkN_sound [] sk_nil 3 129437 1627780128 43 NB (by decide +kernel) rfl (by decide))

private theorem near156 : Good 3 263247677 3306765891936 45 NB :=
  (chkN_sound [] sk_nil 3 263247677 3306765891936 45 NB (by decide +kernel) rfl (by decide))

private theorem near157 : Good 3 170093 2132269152 49 NB :=
  (chkN_sound [] sk_nil 3 170093 2132269152 49 NB (by decide +kernel) rfl (by decide))

private theorem near158 : Good 3 829999580333 10404893485495392 49 NB :=
  (chkN_sound [] sk_nil 3 829999580333 10404893485495392 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near159 : Good 4 77 944736 17 NB :=
  (good_split (chkN_sound [(3, 22253, 290033952, 19), (3, 6431117, 83836817376, 19), (3, 1858592813, 24228857226912, 19), (3, 1463, 18894720, 21), (3, 528143, 6839888640, 21), (3, 10034717, 129958828896, 21), (3, 3622532837, 46915156126176, 21), (3, 21547757, 276392908896, 25), (3, 11398763453, 146211871479648, 25), (3, 64757, 822865056, 31), (3, 54460637, 692057854176, 31)] (sk_cons near35 (sk_cons near56 (sk_cons near66 (sk_cons near88 (sk_cons near99 (sk_cons near108 (sk_cons near112 (sk_cons near121 (sk_cons near122 (sk_cons near132 (sk_cons near140 sk_nil))))))))))) 4 77 944736 17 31 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 2387, 30231552, 33), (3, 2293907, 29082753024, 33), (3, 2849, 35899968, 39), (3, 129437, 1627780128, 43), (3, 263247677, 3306765891936, 45), (3, 170093, 2132269152, 49), (3, 829999580333, 10404893485495392, 49)] (sk_cons near152 (sk_cons near153 (sk_cons near154 (sk_cons near155 (sk_cons near156 (sk_cons near157 (sk_cons near158 sk_nil))))))) 4 77 944736 31 53 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 77 944736 53 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near160 : Good 2 3037891703 39863059941120 133 NB :=
  (good_split (chkN_sound [] sk_nil 2 3037891703 39863059941120 133 1853 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3037891703 39863059941120 1853 3573 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3037891703 39863059941120 3573 5293 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3037891703 39863059941120 5293 7013 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3037891703 39863059941120 7013 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near161 : Good 2 27792611 364214622720 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 27792611 364214622720 159 1221 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 27792611 364214622720 1221 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near162 : Good 2 28854749 378045557760 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 28854749 378045557760 165 1141 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 28854749 378045557760 1141 NB (by decide +kernel) rfl (by decide)))

private theorem near163 : Good 2 4936994447 64675757402880 169 NB :=
  (chkN_sound [] sk_nil 2 4936994447 64675757402880 169 NB (by decide +kernel) rfl (by decide))

private theorem near164 : Good 2 5298121367 69392106251520 175 NB :=
  (chkN_sound [] sk_nil 2 5298121367 69392106251520 175 NB (by decide +kernel) rfl (by decide))

private theorem near165 : Good 2 34165439 447200232960 195 NB :=
  (chkN_sound [] sk_nil 2 34165439 447200232960 195 NB (by decide +kernel) rfl (by decide))

private theorem near166 : Good 2 35227577 461031168000 201 NB :=
  (chkN_sound [] sk_nil 2 35227577 461031168000 201 NB (by decide +kernel) rfl (by decide))

private theorem near167 : Good 2 37351853 488693038080 213 NB :=
  (chkN_sound [] sk_nil 2 37351853 488693038080 213 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 2 9121818167 119307950810880 229 NB :=
  (chkN_sound [] sk_nil 2 9121818167 119307950810880 229 NB (by decide +kernel) rfl (by decide))

private theorem near169 : Good 2 40538267 530185843200 231 NB :=
  (chkN_sound [] sk_nil 2 40538267 530185843200 231 NB (by decide +kernel) rfl (by decide))

private theorem near170 : Good 2 47973233 627002388480 273 NB :=
  (chkN_sound [] sk_nil 2 47973233 627002388480 273 NB (by decide +kernel) rfl (by decide))

private theorem near171 : Good 2 49035371 640833323520 279 NB :=
  (chkN_sound [] sk_nil 2 49035371 640833323520 279 NB (by decide +kernel) rfl (by decide))

private theorem near172 : Good 2 13977913103 182667464229120 283 NB :=
  (chkN_sound [] sk_nil 2 13977913103 182667464229120 283 NB (by decide +kernel) rfl (by decide))

private theorem near173 : Good 2 50097509 654664258560 285 NB :=
  (chkN_sound [] sk_nil 2 50097509 654664258560 285 NB (by decide +kernel) rfl (by decide))

private theorem near174 : Good 2 51159647 668495193600 291 NB :=
  (chkN_sound [] sk_nil 2 51159647 668495193600 291 NB (by decide +kernel) rfl (by decide))

private theorem near175 : Good 2 15197247527 198573039525120 295 NB :=
  (chkN_sound [] sk_nil 2 15197247527 198573039525120 295 NB (by decide +kernel) rfl (by decide))

private theorem near176 : Good 2 55408199 723818933760 315 NB :=
  (chkN_sound [] sk_nil 2 55408199 723818933760 315 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near177 : Good 3 177023 2305155840 21 NB :=
  (good_split (chkN_sound [(2, 3037891703, 39863059941120, 133), (2, 27792611, 364214622720, 159), (2, 28854749, 378045557760, 165), (2, 4936994447, 64675757402880, 169), (2, 5298121367, 69392106251520, 175), (2, 34165439, 447200232960, 195), (2, 35227577, 461031168000, 201), (2, 37351853, 488693038080, 213), (2, 9121818167, 119307950810880, 229), (2, 40538267, 530185843200, 231)] (sk_cons near160 (sk_cons near161 (sk_cons near162 (sk_cons near163 (sk_cons near164 (sk_cons near165 (sk_cons near166 (sk_cons near167 (sk_cons near168 (sk_cons near169 sk_nil)))))))))) 3 177023 2305155840 21 231 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 47973233, 627002388480, 273), (2, 49035371, 640833323520, 279), (2, 13977913103, 182667464229120, 283), (2, 50097509, 654664258560, 285), (2, 51159647, 668495193600, 291), (2, 15197247527, 198573039525120, 295), (2, 55408199, 723818933760, 315)] (sk_cons near170 (sk_cons near171 (sk_cons near172 (sk_cons near173 (sk_cons near174 (sk_cons near175 (sk_cons near176 sk_nil))))))) 3 177023 2305155840 231 325 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 177023 2305155840 325 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near178 : Good 2 13484018933 176906879784960 213 NB :=
  (good_split (chkN_sound [] sk_nil 2 13484018933 176906879784960 213 1933 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 13484018933 176906879784960 1933 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near179 : Good 2 14634314387 191927275238400 231 NB :=
  (good_split (chkN_sound [] sk_nil 2 14634314387 191927275238400 231 1891 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 14634314387 191927275238400 1891 2879 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 14634314387 191927275238400 2879 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near180 : Good 2 17318337113 226974864629760 273 NB :=
  (good_split (chkN_sound [] sk_nil 2 17318337113 226974864629760 273 1489 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 17318337113 226974864629760 1489 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near181 : Good 2 17701768931 231981663114240 279 NB :=
  (good_split (chkN_sound [] sk_nil 2 17701768931 231981663114240 279 1455 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 17701768931 231981663114240 1455 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near182 : Good 2 18085200749 236988461598720 285 NB :=
  (good_split (chkN_sound [] sk_nil 2 18085200749 236988461598720 285 1449 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 18085200749 236988461598720 1449 NB (by decide +kernel) rfl (by decide)))

private theorem near183 : Good 2 18468632567 241995260083200 291 NB :=
  (chkN_sound [] sk_nil 2 18468632567 241995260083200 291 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 2 20002359839 262022454021120 315 NB :=
  (chkN_sound [] sk_nil 2 20002359839 262022454021120 315 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 2 21152655293 277042849474560 333 NB :=
  (chkN_sound [] sk_nil 2 21152655293 277042849474560 333 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 2 21536087111 282049647959040 339 NB :=
  (chkN_sound [] sk_nil 2 21536087111 282049647959040 339 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 2 23069814383 302076841896960 363 NB :=
  (chkN_sound [] sk_nil 2 23069814383 302076841896960 363 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 2 23453246201 307083640381440 369 NB :=
  (chkN_sound [] sk_nil 2 23453246201 307083640381440 369 NB (by decide +kernel) rfl (by decide))

private theorem near189 : Good 2 26904132563 352144826741760 423 NB :=
  (chkN_sound [] sk_nil 2 26904132563 352144826741760 423 NB (by decide +kernel) rfl (by decide))

private theorem near190 : Good 2 29204723471 382185617648640 459 NB :=
  (chkN_sound [] sk_nil 2 29204723471 382185617648640 459 NB (by decide +kernel) rfl (by decide))

private theorem near191 : Good 2 29588155289 387192416133120 465 NB :=
  (chkN_sound [] sk_nil 2 29588155289 387192416133120 465 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 2 31121882561 407219610071040 489 NB :=
  (chkN_sound [] sk_nil 2 31121882561 407219610071040 489 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 2 31888746197 417233207040000 501 NB :=
  (chkN_sound [] sk_nil 2 31888746197 417233207040000 501 NB (by decide +kernel) rfl (by decide))

private theorem near194 : Good 2 33422473469 437260400977920 525 NB :=
  (chkN_sound [] sk_nil 2 33422473469 437260400977920 525 NB (by decide +kernel) rfl (by decide))

private theorem near195 : Good 2 33805905287 442267199462400 531 NB :=
  (chkN_sound [] sk_nil 2 33805905287 442267199462400 531 NB (by decide +kernel) rfl (by decide))

private theorem near196 : Good 2 34572768923 452280796431360 543 NB :=
  (chkN_sound [] sk_nil 2 34572768923 452280796431360 543 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 2 34956200741 457287594915840 549 NB :=
  (chkN_sound [] sk_nil 2 34956200741 457287594915840 549 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near198 : Good 3 63905303 834466414080 21 NB :=
  (good_split (chkN_sound [(2, 13484018933, 176906879784960, 213), (2, 14634314387, 191927275238400, 231), (2, 17318337113, 226974864629760, 273), (2, 17701768931, 231981663114240, 279), (2, 18085200749, 236988461598720, 285), (2, 18468632567, 241995260083200, 291), (2, 20002359839, 262022454021120, 315), (2, 21152655293, 277042849474560, 333), (2, 21536087111, 282049647959040, 339), (2, 23069814383, 302076841896960, 363)] (sk_cons near178 (sk_cons near179 (sk_cons near180 (sk_cons near181 (sk_cons near182 (sk_cons near183 (sk_cons near184 (sk_cons near185 (sk_cons near186 (sk_cons near187 sk_nil)))))))))) 3 63905303 834466414080 21 363 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 23453246201, 307083640381440, 369), (2, 26904132563, 352144826741760, 423), (2, 29204723471, 382185617648640, 459), (2, 29588155289, 387192416133120, 465), (2, 31121882561, 407219610071040, 489), (2, 31888746197, 417233207040000, 501), (2, 33422473469, 437260400977920, 525), (2, 33805905287, 442267199462400, 531), (2, 34572768923, 452280796431360, 543), (2, 34956200741, 457287594915840, 549)] (sk_cons near188 (sk_cons near189 (sk_cons near190 (sk_cons near191 (sk_cons near192 (sk_cons near193 (sk_cons near194 (sk_cons near195 (sk_cons near196 (sk_cons near197 sk_nil)))))))))) 3 63905303 834466414080 363 549 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 63905303 834466414080 549 NB (by decide +kernel) rfl (by decide))))

private theorem near199 : Good 2 329048405147 4312553778084864 273 NB :=
  (chkN_sound [] sk_nil 2 329048405147 4312553778084864 273 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 2 336333609689 4407683640836736 279 NB :=
  (chkN_sound [] sk_nil 2 336333609689 4407683640836736 279 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 2 438326473277 5739501719362944 363 NB :=
  (chkN_sound [] sk_nil 2 438326473277 5739501719362944 363 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 2 445611677819 5834631582114816 369 NB :=
  (chkN_sound [] sk_nil 2 445611677819 5834631582114816 369 NB (by decide +kernel) rfl (by decide))

private theorem near203 : Good 2 482037700529 6310280895874176 399 NB :=
  (chkN_sound [] sk_nil 2 482037700529 6310280895874176 399 NB (by decide +kernel) rfl (by decide))

private theorem near204 : Good 2 496608109613 6500540621377920 411 NB :=
  (chkN_sound [] sk_nil 2 496608109613 6500540621377920 411 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 2 511178518697 6690800346881664 423 NB :=
  (chkN_sound [] sk_nil 2 511178518697 6690800346881664 423 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 2 562174950491 7356709386144768 465 NB :=
  (chkN_sound [] sk_nil 2 562174950491 7356709386144768 465 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near207 : Good 3 1214200757 15854977125312 21 NB :=
  (good_split (chkN_sound [(2, 329048405147, 4312553778084864, 273), (2, 336333609689, 4407683640836736, 279)] (sk_cons near199 (sk_cons near200 sk_nil)) 3 1214200757 15854977125312 21 289 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 438326473277, 5739501719362944, 363), (2, 445611677819, 5834631582114816, 369), (2, 482037700529, 6310280895874176, 399), (2, 496608109613, 6500540621377920, 411), (2, 511178518697, 6690800346881664, 423), (2, 562174950491, 7356709386144768, 465)] (sk_cons near201 (sk_cons near202 (sk_cons near203 (sk_cons near204 (sk_cons near205 (sk_cons near206 sk_nil)))))) 3 1214200757 15854977125312 289 469 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1214200757 15854977125312 469 NB (by decide +kernel) rfl (by decide))))

private theorem near208 : Good 2 205975009163 2697594790824960 81 NB :=
  (chkN_sound [] sk_nil 2 205975009163 2697594790824960 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near209 : Good 3 2607278597 33719934885312 25 NB :=
  (good_split (chkN_sound [(2, 205975009163, 2697594790824960, 81)] (sk_cons near208 sk_nil) 3 2607278597 33719934885312 25 135 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2607278597 33719934885312 135 NB (by decide +kernel) rfl (by decide)))

private theorem near210 : Good 2 17308833773 226579184629824 49 NB :=
  (chkN_sound [] sk_nil 2 17308833773 226579184629824 49 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 2 53979427733 700016240329536 85 NB :=
  (chkN_sound [] sk_nil 2 53979427733 700016240329536 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near212 : Good 3 7835597 100389536832 31 NB :=
  (good_split (chkN_sound [(2, 17308833773, 226579184629824, 49), (2, 53979427733, 700016240329536, 85)] (sk_cons near210 (sk_cons near211 sk_nil)) 3 7835597 100389536832 31 95 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7835597 100389536832 95 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near213 : Good 2 10686599 140153475072 39 NB :=
  (good_split (chkN_sound [] sk_nil 2 10686599 140153475072 39 1759 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 10686599 140153475072 1759 2559 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 10686599 140153475072 2559 3523 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10686599 140153475072 3523 NB (by decide +kernel) rfl (by decide)))))

private theorem near214 : Good 2 485518187 6354853619712 43 NB :=
  (chkN_sound [] sk_nil 2 485518187 6354853619712 43 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 2 1005406787 13060090927104 61 NB :=
  (chkN_sound [] sk_nil 2 1005406787 13060090927104 61 NB (by decide +kernel) rfl (by decide))

private theorem near216 : Good 2 19351409 250800955392 69 NB :=
  (chkN_sound [] sk_nil 2 19351409 250800955392 69 NB (by decide +kernel) rfl (by decide))

private theorem near217 : Good 2 5820187825067 75448455098824704 69 NB :=
  (chkN_sound [] sk_nil 2 5820187825067 75448455098824704 69 NB (by decide +kernel) rfl (by decide))

private theorem near218 : Good 2 1455976907 18858018895872 73 NB :=
  (chkN_sound [] sk_nil 2 1455976907 18858018895872 73 NB (by decide +kernel) rfl (by decide))

private theorem near219 : Good 2 21084371 272930451456 75 NB :=
  (chkN_sound [] sk_nil 2 21084371 272930451456 75 NB (by decide +kernel) rfl (by decide))

private theorem near220 : Good 2 112358613059 1454719306260480 75 NB :=
  (chkN_sound [] sk_nil 2 112358613059 1454719306260480 75 NB (by decide +kernel) rfl (by decide))

private theorem near221 : Good 2 8202178753307 106194513045264384 75 NB :=
  (chkN_sound [] sk_nil 2 8202178753307 106194513045264384 75 NB (by decide +kernel) rfl (by decide))

private theorem near222 : Good 2 22817333 295059947520 81 NB :=
  (chkN_sound [] sk_nil 2 22817333 295059947520 81 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 2 142402975253 1841764192419840 81 NB :=
  (chkN_sound [] sk_nil 2 142402975253 1841764192419840 81 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 2 11249835044987 145499374889416704 81 NB :=
  (chkN_sound [] sk_nil 2 11249835044987 145499374889416704 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near225 : Good 3 288827 3688249344 33 NB :=
  (good_split (chkN_sound [(2, 10686599, 140153475072, 39), (2, 485518187, 6354853619712, 43), (2, 1005406787, 13060090927104, 61), (2, 19351409, 250800955392, 69), (2, 5820187825067, 75448455098824704, 69), (2, 1455976907, 18858018895872, 73), (2, 21084371, 272930451456, 75), (2, 112358613059, 1454719306260480, 75), (2, 8202178753307, 106194513045264384, 75), (2, 22817333, 295059947520, 81), (2, 142402975253, 1841764192419840, 81), (2, 11249835044987, 145499374889416704, 81)] (sk_cons near213 (sk_cons near214 (sk_cons near215 (sk_cons near216 (sk_cons near217 (sk_cons near218 (sk_cons near219 (sk_cons near220 (sk_cons near221 (sk_cons near222 (sk_cons near223 (sk_cons near224 sk_nil)))))))))))) 3 288827 3688249344 33 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 288827 3688249344 81 NB (by decide +kernel) rfl (by decide)))

private theorem near226 : Good 2 1399193807627 18141414177828864 73 NB :=
  (chkN_sound [] sk_nil 2 1399193807627 18141414177828864 73 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 2 20262080531 262559094300672 75 NB :=
  (chkN_sound [] sk_nil 2 20262080531 262559094300672 75 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 2 21927457013 283847669514240 81 NB :=
  (chkN_sound [] sk_nil 2 21927457013 283847669514240 81 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 2 2198574518987 28423796005982208 91 NB :=
  (chkN_sound [] sk_nil 2 2198574518987 28423796005982208 91 NB (by decide +kernel) rfl (by decide))

private theorem near230 : Good 2 2831417582147 36556031737565184 103 NB :=
  (chkN_sound [] sk_nil 2 2831417582147 36556031737565184 103 NB (by decide +kernel) rfl (by decide))

private theorem near231 : Good 2 28588962941 369001970368512 105 NB :=
  (chkN_sound [] sk_nil 2 28588962941 369001970368512 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near232 : Good 3 277562747 3548095868928 33 NB :=
  (good_split (chkN_sound [(2, 1399193807627, 18141414177828864, 73), (2, 20262080531, 262559094300672, 75), (2, 21927457013, 283847669514240, 81), (2, 2198574518987, 28423796005982208, 91), (2, 2831417582147, 36556031737565184, 103), (2, 28588962941, 369001970368512, 105)] (sk_cons near226 (sk_cons near227 (sk_cons near228 (sk_cons near229 (sk_cons near230 (sk_cons near231 sk_nil)))))) 3 277562747 3548095868928 33 109 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 277562747 3548095868928 109 NB (by decide +kernel) rfl (by decide)))

private theorem near233 : Good 2 9789697221689 126105984241251456 75 NB :=
  (chkN_sound [] sk_nil 2 9789697221689 126105984241251456 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near234 : Good 3 344729 4379796096 39 NB :=
  (good_split (chkN_sound [(2, 9789697221689, 126105984241251456, 75)] (sk_cons near233 sk_nil) 3 344729 4379796096 39 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 344729 4379796096 75 NB (by decide +kernel) rfl (by decide)))

private theorem near235 : Good 3 471934001 6000320651520 39 NB :=
  (chkN_sound [] sk_nil 3 471934001 6000320651520 39 NB (by decide +kernel) rfl (by decide))

private theorem near236 : Good 3 15661877 198589175616 43 NB :=
  (chkN_sound [] sk_nil 3 15661877 198589175616 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near237 : Good 4 9317 115257792 17 NB :=
  (good_split (chkN_sound [(3, 177023, 2305155840, 21), (3, 63905303, 834466414080, 21), (3, 1214200757, 15854977125312, 21), (3, 2607278597, 33719934885312, 25), (3, 7835597, 100389536832, 31), (3, 288827, 3688249344, 33), (3, 277562747, 3548095868928, 33), (3, 344729, 4379796096, 39), (3, 471934001, 6000320651520, 39), (3, 15661877, 198589175616, 43)] (sk_cons near177 (sk_cons near198 (sk_cons near207 (sk_cons near209 (sk_cons near212 (sk_cons near225 (sk_cons near232 (sk_cons near234 (sk_cons near235 (sk_cons near236 sk_nil)))))))))) 4 9317 115257792 17 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 9317 115257792 43 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near238 : Good 2 266773661 3499443854400 139 NB :=
  (good_split (chkN_sound [] sk_nil 2 266773661 3499443854400 139 1859 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 266773661 3499443854400 1859 3321 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 266773661 3499443854400 3321 4285 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 266773661 3499443854400 4285 5273 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 266773661 3499443854400 5273 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near239 : Good 2 37622875213 493497658336800 141 NB :=
  (good_split (chkN_sound [] sk_nil 2 37622875213 493497658336800 141 1861 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 37622875213 493497658336800 1861 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near240 : Good 2 290140697 3803743320000 151 NB :=
  (good_split (chkN_sound [] sk_nil 2 290140697 3803743320000 151 1523 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 290140697 3803743320000 1523 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near241 : Good 2 305718721 4006609630400 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 305718721 4006609630400 159 1249 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 305718721 4006609630400 1249 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near242 : Good 2 47997839197 629063070261600 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 47997839197 629063070261600 159 1399 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 47997839197 629063070261600 1399 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near243 : Good 2 317402239 4158759363200 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 317402239 4158759363200 165 1141 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 317402239 4158759363200 1141 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near244 : Good 2 54306938917 711477508861600 169 NB :=
  (good_split (chkN_sound [] sk_nil 2 54306938917 711477508861600 169 1165 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 54306938917 711477508861600 1165 NB (by decide +kernel) rfl (by decide)))

private theorem near245 : Good 2 336874769 4412342251200 175 NB :=
  (chkN_sound [] sk_nil 2 336874769 4412342251200 175 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 2 58279335037 763360567746400 175 NB :=
  (chkN_sound [] sk_nil 2 58279335037 763360567746400 175 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 2 63793955533 835378107938400 183 NB :=
  (chkN_sound [] sk_nil 2 63793955533 835378107938400 183 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 2 371925323 4868791449600 193 NB :=
  (chkN_sound [] sk_nil 2 371925323 4868791449600 193 NB (by decide +kernel) rfl (by decide))

private theorem near249 : Good 2 375819829 4919508027200 195 NB :=
  (chkN_sound [] sk_nil 2 375819829 4919508027200 195 NB (by decide +kernel) rfl (by decide))

private theorem near250 : Good 2 387503347 5071657760000 201 NB :=
  (chkN_sound [] sk_nil 2 387503347 5071657760000 201 NB (by decide +kernel) rfl (by decide))

private theorem near251 : Good 2 77113166053 1009285252528800 201 NB :=
  (chkN_sound [] sk_nil 2 77113166053 1009285252528800 201 NB (by decide +kernel) rfl (by decide))

private theorem near252 : Good 2 410870383 5375957225600 213 NB :=
  (chkN_sound [] sk_nil 2 410870383 5375957225600 213 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 2 100339999837 1312468953421600 229 NB :=
  (chkN_sound [] sk_nil 2 100339999837 1312468953421600 229 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 2 445920937 5832406424000 231 NB :=
  (chkN_sound [] sk_nil 2 445920937 5832406424000 231 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 2 102115894573 1335646429384800 231 NB :=
  (chkN_sound [] sk_nil 2 102115894573 1335646429384800 231 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 2 465393467 6085989312000 241 NB :=
  (chkN_sound [] sk_nil 2 465393467 6085989312000 241 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 2 113098401493 1478971477682400 243 NB :=
  (chkN_sound [] sk_nil 2 113098401493 1478971477682400 243 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 2 128614113397 1681432055461600 259 NB :=
  (chkN_sound [] sk_nil 2 128614113397 1681432055461600 259 NB (by decide +kernel) rfl (by decide))

private theorem near259 : Good 2 140905174333 1841797873832800 271 NB :=
  (chkN_sound [] sk_nil 2 140905174333 1841797873832800 271 NB (by decide +kernel) rfl (by decide))

private theorem near260 : Good 2 527705563 6897454553600 273 NB :=
  (chkN_sound [] sk_nil 2 527705563 6897454553600 273 NB (by decide +kernel) rfl (by decide))

private theorem near261 : Good 2 143008207573 1869235542314400 273 NB :=
  (chkN_sound [] sk_nil 2 143008207573 1869235542314400 273 NB (by decide +kernel) rfl (by decide))

private theorem near262 : Good 2 539389081 7049604286400 279 NB :=
  (chkN_sound [] sk_nil 2 539389081 7049604286400 279 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 2 547178093 7151037441600 283 NB :=
  (chkN_sound [] sk_nil 2 547178093 7151037441600 283 NB (by decide +kernel) rfl (by decide))

private theorem near264 : Good 2 153757044133 2009466879378400 283 NB :=
  (chkN_sound [] sk_nil 2 153757044133 2009466879378400 283 NB (by decide +kernel) rfl (by decide))

private theorem near265 : Good 2 551072599 7201754019200 285 NB :=
  (chkN_sound [] sk_nil 2 551072599 7201754019200 285 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 2 155953545517 2038121745722400 285 NB :=
  (chkN_sound [] sk_nil 2 155953545517 2038121745722400 285 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 2 562756117 7353903752000 291 NB :=
  (chkN_sound [] sk_nil 2 562756117 7353903752000 291 NB (by decide +kernel) rfl (by decide))

private theorem near268 : Good 2 617279201 8063935838400 319 NB :=
  (chkN_sound [] sk_nil 2 617279201 8063935838400 319 NB (by decide +kernel) rfl (by decide))

private theorem near269 : Good 2 203154958237 2653820997786400 325 NB :=
  (chkN_sound [] sk_nil 2 203154958237 2653820997786400 325 NB (by decide +kernel) rfl (by decide))

private theorem near270 : Good 2 644540743 8418951881600 333 NB :=
  (chkN_sound [] sk_nil 2 644540743 8418951881600 333 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near271 : Good 3 1947253 25358288800 21 NB :=
  (good_split (chkN_sound [(2, 266773661, 3499443854400, 139), (2, 37622875213, 493497658336800, 141), (2, 290140697, 3803743320000, 151), (2, 305718721, 4006609630400, 159), (2, 47997839197, 629063070261600, 159), (2, 317402239, 4158759363200, 165), (2, 54306938917, 711477508861600, 169), (2, 336874769, 4412342251200, 175), (2, 58279335037, 763360567746400, 175), (2, 63793955533, 835378107938400, 183)] (sk_cons near238 (sk_cons near239 (sk_cons near240 (sk_cons near241 (sk_cons near242 (sk_cons near243 (sk_cons near244 (sk_cons near245 (sk_cons near246 (sk_cons near247 sk_nil)))))))))) 3 1947253 25358288800 21 183 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 371925323, 4868791449600, 193), (2, 375819829, 4919508027200, 195), (2, 387503347, 5071657760000, 201), (2, 77113166053, 1009285252528800, 201), (2, 410870383, 5375957225600, 213), (2, 100339999837, 1312468953421600, 229), (2, 445920937, 5832406424000, 231), (2, 102115894573, 1335646429384800, 231), (2, 465393467, 6085989312000, 241), (2, 113098401493, 1478971477682400, 243)] (sk_cons near248 (sk_cons near249 (sk_cons near250 (sk_cons near251 (sk_cons near252 (sk_cons near253 (sk_cons near254 (sk_cons near255 (sk_cons near256 (sk_cons near257 sk_nil)))))))))) 3 1947253 25358288800 183 243 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 128614113397, 1681432055461600, 259), (2, 140905174333, 1841797873832800, 271), (2, 527705563, 6897454553600, 273), (2, 143008207573, 1869235542314400, 273), (2, 539389081, 7049604286400, 279), (2, 547178093, 7151037441600, 283), (2, 153757044133, 2009466879378400, 283), (2, 551072599, 7201754019200, 285), (2, 155953545517, 2038121745722400, 285), (2, 562756117, 7353903752000, 291)] (sk_cons near258 (sk_cons near259 (sk_cons near260 (sk_cons near261 (sk_cons near262 (sk_cons near263 (sk_cons near264 (sk_cons near265 (sk_cons near266 (sk_cons near267 sk_nil)))))))))) 3 1947253 25358288800 243 291 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 617279201, 8063935838400, 319), (2, 203154958237, 2653820997786400, 325), (2, 644540743, 8418951881600, 333)] (sk_cons near268 (sk_cons near269 (sk_cons near270 sk_nil))) 3 1947253 25358288800 291 337 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1947253 25358288800 337 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near272 : Good 2 7806537277 102411985147680 213 NB :=
  (good_split (chkN_sound [] sk_nil 2 7806537277 102411985147680 213 1933 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7806537277 102411985147680 1933 3653 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7806537277 102411985147680 3653 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near273 : Good 2 8472497803 111107342377200 231 NB :=
  (good_split (chkN_sound [] sk_nil 2 8472497803 111107342377200 231 1795 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8472497803 111107342377200 1795 2793 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8472497803 111107342377200 2793 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near274 : Good 2 10026405697 131396509246080 273 NB :=
  (good_split (chkN_sound [] sk_nil 2 10026405697 131396509246080 273 1465 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10026405697 131396509246080 1465 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near275 : Good 2 10248392539 134294961655920 279 NB :=
  (good_split (chkN_sound [] sk_nil 2 10248392539 134294961655920 279 1425 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10248392539 134294961655920 1425 NB (by decide +kernel) rfl (by decide)))

private theorem near276 : Good 2 10470379381 137193414065760 285 NB :=
  (chkN_sound [] sk_nil 2 10470379381 137193414065760 285 NB (by decide +kernel) rfl (by decide))

private theorem near277 : Good 2 10692366223 140091866475600 291 NB :=
  (chkN_sound [] sk_nil 2 10692366223 140091866475600 291 NB (by decide +kernel) rfl (by decide))

private theorem near278 : Good 2 11580313591 151685676114960 315 NB :=
  (chkN_sound [] sk_nil 2 11580313591 151685676114960 315 NB (by decide +kernel) rfl (by decide))

private theorem near279 : Good 2 12246274117 160381033344480 333 NB :=
  (chkN_sound [] sk_nil 2 12246274117 160381033344480 333 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 2 12468260959 163279485754320 339 NB :=
  (chkN_sound [] sk_nil 2 12468260959 163279485754320 339 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 2 13356208327 174873295393680 363 NB :=
  (chkN_sound [] sk_nil 2 13356208327 174873295393680 363 NB (by decide +kernel) rfl (by decide))

private theorem near282 : Good 2 15132103063 198060914672400 411 NB :=
  (chkN_sound [] sk_nil 2 15132103063 198060914672400 411 NB (by decide +kernel) rfl (by decide))

private theorem near283 : Good 2 15576076747 203857819492080 423 NB :=
  (chkN_sound [] sk_nil 2 15576076747 203857819492080 423 NB (by decide +kernel) rfl (by decide))

private theorem near284 : Good 2 16907997799 221248533951120 459 NB :=
  (chkN_sound [] sk_nil 2 16907997799 221248533951120 459 NB (by decide +kernel) rfl (by decide))

private theorem near285 : Good 2 17129984641 224146986360960 465 NB :=
  (chkN_sound [] sk_nil 2 17129984641 224146986360960 465 NB (by decide +kernel) rfl (by decide))

private theorem near286 : Good 2 18017932009 235740796000320 489 NB :=
  (chkN_sound [] sk_nil 2 18017932009 235740796000320 489 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near287 : Good 3 36997807 483075401640 21 NB :=
  (good_split (chkN_sound [(2, 7806537277, 102411985147680, 213), (2, 8472497803, 111107342377200, 231), (2, 10026405697, 131396509246080, 273), (2, 10248392539, 134294961655920, 279), (2, 10470379381, 137193414065760, 285), (2, 10692366223, 140091866475600, 291), (2, 11580313591, 151685676114960, 315), (2, 12246274117, 160381033344480, 333), (2, 12468260959, 163279485754320, 339), (2, 13356208327, 174873295393680, 363)] (sk_cons near272 (sk_cons near273 (sk_cons near274 (sk_cons near275 (sk_cons near276 (sk_cons near277 (sk_cons near278 (sk_cons near279 (sk_cons near280 (sk_cons near281 sk_nil)))))))))) 3 36997807 483075401640 21 363 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 15132103063, 198060914672400, 411), (2, 15576076747, 203857819492080, 423), (2, 16907997799, 221248533951120, 459), (2, 17129984641, 224146986360960, 465), (2, 18017932009, 235740796000320, 489)] (sk_cons near282 (sk_cons near283 (sk_cons near284 (sk_cons near285 (sk_cons near286 sk_nil))))) 3 36997807 483075401640 363 499 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 36997807 483075401640 499 NB (by decide +kernel) rfl (by decide))))

private theorem near288 : Good 2 160977458257 2111331125488000 231 NB :=
  (chkN_sound [] sk_nil 2 160977458257 2111331125488000 231 NB (by decide +kernel) rfl (by decide))

private theorem near289 : Good 2 168007041587 2203128130944000 241 NB :=
  (chkN_sound [] sk_nil 2 168007041587 2203128130944000 241 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 2 190501708243 2496878548403200 273 NB :=
  (chkN_sound [] sk_nil 2 190501708243 2496878548403200 273 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 2 194719458241 2551956751676800 279 NB :=
  (chkN_sound [] sk_nil 2 194719458241 2551956751676800 279 NB (by decide +kernel) rfl (by decide))

private theorem near292 : Good 2 203154958237 2662113158224000 291 NB :=
  (chkN_sound [] sk_nil 2 203154958237 2662113158224000 291 NB (by decide +kernel) rfl (by decide))

private theorem near293 : Good 2 218620041563 2864066570227200 313 NB :=
  (chkN_sound [] sk_nil 2 218620041563 2864066570227200 313 NB (by decide +kernel) rfl (by decide))

private theorem near294 : Good 2 220025958229 2882425971318400 315 NB :=
  (chkN_sound [] sk_nil 2 220025958229 2882425971318400 315 NB (by decide +kernel) rfl (by decide))

private theorem near295 : Good 2 222837791561 2919144773500800 319 NB :=
  (chkN_sound [] sk_nil 2 222837791561 2919144773500800 319 NB (by decide +kernel) rfl (by decide))

private theorem near296 : Good 2 232679208223 3047660581139200 333 NB :=
  (chkN_sound [] sk_nil 2 232679208223 3047660581139200 333 NB (by decide +kernel) rfl (by decide))

private theorem near297 : Good 2 236896958221 3102738784412800 339 NB :=
  (chkN_sound [] sk_nil 2 236896958221 3102738784412800 339 NB (by decide +kernel) rfl (by decide))

private theorem near298 : Good 2 243926541551 3194535789868800 349 NB :=
  (chkN_sound [] sk_nil 2 243926541551 3194535789868800 349 NB (by decide +kernel) rfl (by decide))

private theorem near299 : Good 2 248144291549 3249613993142400 355 NB :=
  (chkN_sound [] sk_nil 2 248144291549 3249613993142400 355 NB (by decide +kernel) rfl (by decide))

private theorem near300 : Good 2 253767958213 3323051597507200 363 NB :=
  (chkN_sound [] sk_nil 2 253767958213 3323051597507200 363 NB (by decide +kernel) rfl (by decide))

private theorem near301 : Good 2 257985708211 3378129800780800 369 NB :=
  (chkN_sound [] sk_nil 2 257985708211 3378129800780800 369 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 2 279074458201 3653520817148800 399 NB :=
  (chkN_sound [] sk_nil 2 279074458201 3653520817148800 399 NB (by decide +kernel) rfl (by decide))

private theorem near303 : Good 2 281886291533 3690239619331200 403 NB :=
  (chkN_sound [] sk_nil 2 281886291533 3690239619331200 403 NB (by decide +kernel) rfl (by decide))

private theorem near304 : Good 2 287509958197 3763677223696000 411 NB :=
  (chkN_sound [] sk_nil 2 287509958197 3763677223696000 411 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 2 295945458193 3873833630243200 423 NB :=
  (chkN_sound [] sk_nil 2 295945458193 3873833630243200 423 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 2 307192791521 4020708838972800 439 NB :=
  (chkN_sound [] sk_nil 2 307192791521 4020708838972800 439 NB (by decide +kernel) rfl (by decide))

private theorem near307 : Good 2 311410541519 4075787042246400 445 NB :=
  (chkN_sound [] sk_nil 2 311410541519 4075787042246400 445 NB (by decide +kernel) rfl (by decide))

private theorem near308 : Good 2 321251958181 4204302849884800 459 NB :=
  (chkN_sound [] sk_nil 2 321251958181 4204302849884800 459 NB (by decide +kernel) rfl (by decide))

private theorem near309 : Good 2 325469708179 4259381053158400 465 NB :=
  (chkN_sound [] sk_nil 2 325469708179 4259381053158400 465 NB (by decide +kernel) rfl (by decide))

private theorem near310 : Good 2 342340708171 4479693866252800 489 NB :=
  (chkN_sound [] sk_nil 2 342340708171 4479693866252800 489 NB (by decide +kernel) rfl (by decide))

private theorem near311 : Good 2 345152541503 4516412668435200 493 NB :=
  (chkN_sound [] sk_nil 2 345152541503 4516412668435200 493 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 2 395765541479 5177351107718400 565 NB :=
  (chkN_sound [] sk_nil 2 395765541479 5177351107718400 565 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 2 405606958141 5305866915356800 579 NB :=
  (chkN_sound [] sk_nil 2 405606958141 5305866915356800 579 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 2 414042458137 5416023321904000 591 NB :=
  (chkN_sound [] sk_nil 2 414042458137 5416023321904000 591 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near315 : Good 3 702958333 9179700545600 21 NB :=
  (good_split (chkN_sound [(2, 160977458257, 2111331125488000, 231), (2, 168007041587, 2203128130944000, 241), (2, 190501708243, 2496878548403200, 273), (2, 194719458241, 2551956751676800, 279)] (sk_cons near288 (sk_cons near289 (sk_cons near290 (sk_cons near291 sk_nil)))) 3 702958333 9179700545600 21 279 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 203154958237, 2662113158224000, 291), (2, 218620041563, 2864066570227200, 313), (2, 220025958229, 2882425971318400, 315), (2, 222837791561, 2919144773500800, 319), (2, 232679208223, 3047660581139200, 333), (2, 236896958221, 3102738784412800, 339), (2, 243926541551, 3194535789868800, 349), (2, 248144291549, 3249613993142400, 355), (2, 253767958213, 3323051597507200, 363), (2, 257985708211, 3378129800780800, 369)] (sk_cons near292 (sk_cons near293 (sk_cons near294 (sk_cons near295 (sk_cons near296 (sk_cons near297 (sk_cons near298 (sk_cons near299 (sk_cons near300 (sk_cons near301 sk_nil)))))))))) 3 702958333 9179700545600 279 369 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 279074458201, 3653520817148800, 399), (2, 281886291533, 3690239619331200, 403), (2, 287509958197, 3763677223696000, 411), (2, 295945458193, 3873833630243200, 423), (2, 307192791521, 4020708838972800, 439), (2, 311410541519, 4075787042246400, 445), (2, 321251958181, 4204302849884800, 459), (2, 325469708179, 4259381053158400, 465), (2, 342340708171, 4479693866252800, 489), (2, 345152541503, 4516412668435200, 493)] (sk_cons near302 (sk_cons near303 (sk_cons near304 (sk_cons near305 (sk_cons near306 (sk_cons near307 (sk_cons near308 (sk_cons near309 (sk_cons near310 (sk_cons near311 sk_nil)))))))))) 3 702958333 9179700545600 369 493 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 395765541479, 5177351107718400, 565), (2, 405606958141, 5305866915356800, 579), (2, 414042458137, 5416023321904000, 591)] (sk_cons near312 (sk_cons near313 (sk_cons near314 sk_nil))) 3 702958333 9179700545600 493 591 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 702958333 9179700545600 591 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near316 : Good 2 143789261 1886656686720 63 NB :=
  (good_split (chkN_sound [] sk_nil 2 143789261 1886656686720 63 1783 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 143789261 1886656686720 1783 3503 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 143789261 1886656686720 3503 5223 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 143789261 1886656686720 5223 6943 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 143789261 1886656686720 6943 8663 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 143789261 1886656686720 8663 10383 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 143789261 1886656686720 10383 12103 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 143789261 1886656686720 12103 13451 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 143789261 1886656686720 13451 14415 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 143789261 1886656686720 14415 15367 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 143789261 1886656686720 15367 16329 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 143789261 1886656686720 16329 17293 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 143789261 1886656686720 17293 18249 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 143789261 1886656686720 18249 19239 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 143789261 1886656686720 19239 20203 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 143789261 1886656686720 20203 21179 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 143789261 1886656686720 21179 22119 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 143789261 1886656686720 22119 23083 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 143789261 1886656686720 23083 24045 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 143789261 1886656686720 24045 24997 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 143789261 1886656686720 24997 NB (by decide +kernel) rfl (by decide))))))))))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near317 : Good 2 157932467 2069236366080 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 157932467 2069236366080 69 1155 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 157932467 2069236366080 1155 NB (by decide +kernel) rfl (by decide)))

private theorem near318 : Good 2 11882650241 155588316761280 73 NB :=
  (chkN_sound [] sk_nil 2 11882650241 155588316761280 73 NB (by decide +kernel) rfl (by decide))

private theorem near319 : Good 2 172075673 2251816045440 75 NB :=
  (chkN_sound [] sk_nil 2 172075673 2251816045440 75 NB (by decide +kernel) rfl (by decide))

private theorem near320 : Good 2 186218879 2434395724800 81 NB :=
  (chkN_sound [] sk_nil 2 186218879 2434395724800 81 NB (by decide +kernel) rfl (by decide))

private theorem near321 : Good 2 18671389121 243774301892160 91 NB :=
  (chkN_sound [] sk_nil 2 18671389121 243774301892160 91 NB (by decide +kernel) rfl (by decide))

private theorem near322 : Good 2 24045807401 313519739407680 103 NB :=
  (chkN_sound [] sk_nil 2 24045807401 313519739407680 103 NB (by decide +kernel) rfl (by decide))

private theorem near323 : Good 2 242791703 3164714442240 105 NB :=
  (chkN_sound [] sk_nil 2 242791703 3164714442240 105 NB (by decide +kernel) rfl (by decide))

private theorem near324 : Good 2 2575777177127 33577620232166400 105 NB :=
  (chkN_sound [] sk_nil 2 2575777177127 33577620232166400 105 NB (by decide +kernel) rfl (by decide))

private theorem near325 : Good 2 30099099569 392029001532480 115 NB :=
  (chkN_sound [] sk_nil 2 30099099569 392029001532480 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near326 : Good 3 2357201 30429946560 25 NB :=
  (good_split (chkN_sound [(2, 143789261, 1886656686720, 63), (2, 157932467, 2069236366080, 69), (2, 11882650241, 155588316761280, 73), (2, 172075673, 2251816045440, 75), (2, 186218879, 2434395724800, 81), (2, 18671389121, 243774301892160, 91), (2, 24045807401, 313519739407680, 103), (2, 242791703, 3164714442240, 105), (2, 2575777177127, 33577620232166400, 105), (2, 30099099569, 392029001532480, 115)] (sk_cons near316 (sk_cons near317 (sk_cons near318 (sk_cons near319 (sk_cons near320 (sk_cons near321 (sk_cons near322 (sk_cons near323 (sk_cons near324 (sk_cons near325 sk_nil)))))))))) 3 2357201 30429946560 25 115 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2357201 30429946560 115 NB (by decide +kernel) rfl (by decide)))

private theorem near327 : Good 2 91028031017 1193462504083200 75 NB :=
  (chkN_sound [] sk_nil 2 91028031017 1193462504083200 75 NB (by decide +kernel) rfl (by decide))

private theorem near328 : Good 2 98509786991 1290229734144000 81 NB :=
  (chkN_sound [] sk_nil 2 98509786991 1290229734144000 81 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 3 1246959329 16127871676800 25 NB :=
  (chkN_sound [(2, 91028031017, 1193462504083200, 75), (2, 98509786991, 1290229734144000, 81)] (sk_cons near327 (sk_cons near328 sk_nil)) 3 1246959329 16127871676800 25 NB (by decide +kernel) rfl (by decide))

private theorem near330 : Good 3 28680064567 370942316480840 25 NB :=
  (chkN_sound [] sk_nil 3 28680064567 370942316480840 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near331 : Good 2 4996138763 65538497403600 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 4996138763 65538497403600 43 1763 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4996138763 65538497403600 1763 3321 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4996138763 65538497403600 3321 4273 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4996138763 65538497403600 4273 5237 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4996138763 65538497403600 5237 NB (by decide +kernel) rfl (by decide))))))

private theorem near332 : Good 2 674615450663 8777670234964800 63 NB :=
  (chkN_sound [] sk_nil 2 674615450663 8777670234964800 63 NB (by decide +kernel) rfl (by decide))

private theorem near333 : Good 2 199132241 2586545457600 69 NB :=
  (chkN_sound [] sk_nil 2 199132241 2586545457600 69 NB (by decide +kernel) rfl (by decide))

private theorem near334 : Good 2 893904629849 11613589104624000 69 NB :=
  (chkN_sound [] sk_nil 2 893904629849 11613589104624000 69 NB (by decide +kernel) rfl (by decide))

private theorem near335 : Good 2 14982472043 194485395951600 73 NB :=
  (chkN_sound [] sk_nil 2 14982472043 194485395951600 73 NB (by decide +kernel) rfl (by decide))

private theorem near336 : Good 2 216964979 2814770056800 75 NB :=
  (chkN_sound [] sk_nil 2 216964979 2814770056800 75 NB (by decide +kernel) rfl (by decide))

private theorem near337 : Good 2 1156206373091 15002724402744000 75 NB :=
  (chkN_sound [] sk_nil 2 1156206373091 15002724402744000 75 NB (by decide +kernel) rfl (by decide))

private theorem near338 : Good 2 234797717 3042994656000 81 NB :=
  (chkN_sound [] sk_nil 2 234797717 3042994656000 81 NB (by decide +kernel) rfl (by decide))

private theorem near339 : Good 2 1465372551797 18994372642752000 81 NB :=
  (chkN_sound [] sk_nil 2 1465372551797 18994372642752000 81 NB (by decide +kernel) rfl (by decide))

private theorem near340 : Good 2 20474955347 265235021703600 85 NB :=
  (chkN_sound [] sk_nil 2 20474955347 265235021703600 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near341 : Good 3 2972123 38037433200 31 NB :=
  (good_split (chkN_sound [(2, 4996138763, 65538497403600, 43), (2, 674615450663, 8777670234964800, 63), (2, 199132241, 2586545457600, 69), (2, 893904629849, 11613589104624000, 69), (2, 14982472043, 194485395951600, 73), (2, 216964979, 2814770056800, 75), (2, 1156206373091, 15002724402744000, 75), (2, 234797717, 3042994656000, 81), (2, 1465372551797, 18994372642752000, 81), (2, 20474955347, 265235021703600, 85)] (sk_cons near331 (sk_cons near332 (sk_cons near333 (sk_cons near334 (sk_cons near335 (sk_cons near336 (sk_cons near337 (sk_cons near338 (sk_cons near339 (sk_cons near340 sk_nil)))))))))) 3 2972123 38037433200 31 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2972123 38037433200 85 NB (by decide +kernel) rfl (by decide)))

private theorem near342 : Good 2 159368207383 2090541132415320 45 NB :=
  (chkN_sound [] sk_nil 2 159368207383 2090541132415320 45 NB (by decide +kernel) rfl (by decide))

private theorem near343 : Good 2 4051003649 53008966907520 49 NB :=
  (chkN_sound [] sk_nil 2 4051003649 53008966907520 49 NB (by decide +kernel) rfl (by decide))

private theorem near344 : Good 2 190397171503 2492525798130680 49 NB :=
  (chkN_sound [] sk_nil 2 190397171503 2492525798130680 49 NB (by decide +kernel) rfl (by decide))

private theorem near345 : Good 2 320718820807 4177769204398920 63 NB :=
  (chkN_sound [] sk_nil 2 320718820807 4177769204398920 63 NB (by decide +kernel) rfl (by decide))

private theorem near346 : Good 2 434491689247 5646559329128120 73 NB :=
  (chkN_sound [] sk_nil 2 434491689247 5646559329128120 73 NB (by decide +kernel) rfl (by decide))

private theorem near347 : Good 2 6291984391 81722157315760 75 NB :=
  (chkN_sound [] sk_nil 2 6291984391 81722157315760 75 NB (by decide +kernel) rfl (by decide))

private theorem near348 : Good 2 459314860543 5966821837527720 75 NB :=
  (chkN_sound [] sk_nil 2 459314860543 5966821837527720 75 NB (by decide +kernel) rfl (by decide))

private theorem near349 : Good 2 6809133793 88348278179200 81 NB :=
  (chkN_sound [] sk_nil 2 6809133793 88348278179200 81 NB (by decide +kernel) rfl (by decide))

private theorem near350 : Good 2 593773705063 7700656796794520 85 NB :=
  (chkN_sound [] sk_nil 2 593773705063 7700656796794520 85 NB (by decide +kernel) rfl (by decide))

private theorem near351 : Good 2 682723402207 8846975706169640 91 NB :=
  (chkN_sound [] sk_nil 2 682723402207 8846975706169640 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near352 : Good 3 86191567 1104353477240 31 NB :=
  (good_split (chkN_sound [(2, 159368207383, 2090541132415320, 45), (2, 4051003649, 53008966907520, 49), (2, 190397171503, 2492525798130680, 49), (2, 320718820807, 4177769204398920, 63), (2, 434491689247, 5646559329128120, 73), (2, 6291984391, 81722157315760, 75), (2, 459314860543, 5966821837527720, 75), (2, 6809133793, 88348278179200, 81), (2, 593773705063, 7700656796794520, 85), (2, 682723402207, 8846975706169640, 91)] (sk_cons near342 (sk_cons near343 (sk_cons near344 (sk_cons near345 (sk_cons near346 (sk_cons near347 (sk_cons near348 (sk_cons near349 (sk_cons near350 (sk_cons near351 sk_nil)))))))))) 3 86191567 1104353477240 31 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 86191567 1104353477240 91 NB (by decide +kernel) rfl (by decide)))

private theorem near353 : Good 3 2499555443 32027518754400 31 NB :=
  (chkN_sound [] sk_nil 3 2499555443 32027518754400 31 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 3 72487107847 928799311792040 31 NB :=
  (chkN_sound [] sk_nil 3 72487107847 928799311792040 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near355 : Good 2 117552589 1541783959040 39 NB :=
  (good_split (chkN_sound [] sk_nil 2 117552589 1541783959040 39 1759 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 117552589 1541783959040 1759 2695 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 117552589 1541783959040 2695 3435 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 117552589 1541783959040 3435 NB (by decide +kernel) rfl (by decide)))))

private theorem near356 : Good 2 5340700057 69907730563840 43 NB :=
  (chkN_sound [] sk_nil 2 5340700057 69907730563840 43 NB (by decide +kernel) rfl (by decide))

private theorem near357 : Good 2 7018207273 91573852514560 49 NB :=
  (chkN_sound [] sk_nil 2 7018207273 91573852514560 49 NB (by decide +kernel) rfl (by decide))

private theorem near358 : Good 2 329855741831 4304011641446400 49 NB :=
  (chkN_sound [] sk_nil 2 329855741831 4304011641446400 49 NB (by decide +kernel) rfl (by decide))

private theorem near359 : Good 2 187448723 2434395724800 61 NB :=
  (chkN_sound [] sk_nil 2 187448723 2434395724800 61 NB (by decide +kernel) rfl (by decide))

private theorem near360 : Good 2 11059474657 143669921025280 61 NB :=
  (chkN_sound [] sk_nil 2 11059474657 143669921025280 61 NB (by decide +kernel) rfl (by decide))

private theorem near361 : Good 2 652509004763 8476565913753600 61 NB :=
  (chkN_sound [] sk_nil 2 652509004763 8476565913753600 61 NB (by decide +kernel) rfl (by decide))

private theorem near362 : Good 2 11821977937 153488650448640 63 NB :=
  (chkN_sound [] sk_nil 2 11821977937 153488650448640 63 NB (by decide +kernel) rfl (by decide))

private theorem near363 : Good 2 212865499 2758981821440 69 NB :=
  (chkN_sound [] sk_nil 2 212865499 2758981821440 69 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 2 29893305673 385730002594560 99 NB :=
  (chkN_sound [] sk_nil 2 29893305673 385730002594560 99 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 2 320886797 4138472732160 103 NB :=
  (chkN_sound [] sk_nil 2 320886797 4138472732160 103 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 2 32409566497 418026319210240 103 NB :=
  (chkN_sound [] sk_nil 2 32409566497 418026319210240 103 NB (by decide +kernel) rfl (by decide))

private theorem near367 : Good 2 327240991 4219619256320 105 NB :=
  (chkN_sound [] sk_nil 2 327240991 4219619256320 105 NB (by decide +kernel) rfl (by decide))

private theorem near368 : Good 2 33705822073 434661356663040 105 NB :=
  (chkN_sound [] sk_nil 2 33705822073 434661356663040 105 NB (by decide +kernel) rfl (by decide))

private theorem near369 : Good 2 3471699673519 44770160309555200 105 NB :=
  (chkN_sound [] sk_nil 2 3471699673519 44770160309555200 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near370 : Good 3 3177097 40573262080 33 NB :=
  (good_split (chkN_sound [(2, 117552589, 1541783959040, 39), (2, 5340700057, 69907730563840, 43), (2, 7018207273, 91573852514560, 49), (2, 329855741831, 4304011641446400, 49), (2, 187448723, 2434395724800, 61), (2, 11059474657, 143669921025280, 61), (2, 652509004763, 8476565913753600, 61), (2, 11821977937, 153488650448640, 63), (2, 212865499, 2758981821440, 69)] (sk_cons near355 (sk_cons near356 (sk_cons near357 (sk_cons near358 (sk_cons near359 (sk_cons near360 (sk_cons near361 (sk_cons near362 (sk_cons near363 sk_nil))))))))) 3 3177097 40573262080 33 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 29893305673, 385730002594560, 99), (2, 320886797, 4138472732160, 103), (2, 32409566497, 418026319210240, 103), (2, 327240991, 4219619256320, 105), (2, 33705822073, 434661356663040, 105), (2, 3471699673519, 44770160309555200, 105)] (sk_cons near364 (sk_cons near365 (sk_cons near366 (sk_cons near367 (sk_cons near368 (sk_cons near369 sk_nil)))))) 3 3177097 40573262080 69 NB (by decide +kernel) rfl (by decide)))

private theorem near371 : Good 2 165561701767 2169324264059160 43 NB :=
  (chkN_sound [] sk_nil 2 165561701767 2169324264059160 43 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 2 780139345447 10086161740788120 91 NB :=
  (chkN_sound [] sk_nil 2 780139345447 10086161740788120 91 NB (by decide +kernel) rfl (by decide))

private theorem near373 : Good 2 1004696561407 12971879217992760 103 NB :=
  (chkN_sound [] sk_nil 2 1004696561407 12971879217992760 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near374 : Good 3 98490007 1259039038920 33 NB :=
  (good_split (chkN_sound [(2, 165561701767, 2169324264059160, 43), (2, 780139345447, 10086161740788120, 91), (2, 1004696561407, 12971879217992760, 103)] (sk_cons near371 (sk_cons near372 (sk_cons near373 sk_nil))) 3 98490007 1259039038920 33 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 98490007 1259039038920 105 NB (by decide +kernel) rfl (by decide)))

private theorem near375 : Good 2 16270450666393 210887076287546880 75 NB :=
  (chkN_sound [] sk_nil 2 16270450666393 210887076287546880 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near376 : Good 3 3053190217 39031478120960 33 NB :=
  (good_split (chkN_sound [(2, 16270450666393, 210887076287546880, 75)] (sk_cons near375 sk_nil) 3 3053190217 39031478120960 33 79 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3053190217 39031478120960 79 NB (by decide +kernel) rfl (by decide)))

private theorem near377 : Good 2 223729121 2890844923200 61 NB :=
  (chkN_sound [] sk_nil 2 223729121 2890844923200 61 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 2 13200018139 170608031217520 61 NB :=
  (chkN_sound [] sk_nil 2 13200018139 170608031217520 61 NB (by decide +kernel) rfl (by decide))

private theorem near379 : Good 2 231313159 2987206420640 63 NB :=
  (chkN_sound [] sk_nil 2 231313159 2987206420640 63 NB (by decide +kernel) rfl (by decide))

private theorem near380 : Good 2 14110102699 182267772407760 63 NB :=
  (chkN_sound [] sk_nil 2 14110102699 182267772407760 63 NB (by decide +kernel) rfl (by decide))

private theorem near381 : Good 2 860716264639 11118382297622080 63 NB :=
  (chkN_sound [] sk_nil 2 860716264639 11118382297622080 63 NB (by decide +kernel) rfl (by decide))

private theorem near382 : Good 2 254065273 3276290912960 69 NB :=
  (chkN_sound [] sk_nil 2 254065273 3276290912960 69 NB (by decide +kernel) rfl (by decide))

private theorem near383 : Good 2 1140499010497 14710546199190400 69 NB :=
  (chkN_sound [] sk_nil 2 1140499010497 14710546199190400 69 NB (by decide +kernel) rfl (by decide))

private theorem near384 : Good 2 19115567779 246348168205360 73 NB :=
  (chkN_sound [] sk_nil 2 19115567779 246348168205360 73 NB (by decide +kernel) rfl (by decide))

private theorem near385 : Good 2 20207669251 260320585334160 75 NB :=
  (chkN_sound [] sk_nil 2 20207669251 260320585334160 75 NB (by decide +kernel) rfl (by decide))

private theorem near386 : Good 2 299569501 3854459897600 81 NB :=
  (chkN_sound [] sk_nil 2 299569501 3854459897600 81 NB (by decide +kernel) rfl (by decide))

private theorem near387 : Good 2 1869613255741 24059538680819200 81 NB :=
  (chkN_sound [] sk_nil 2 1869613255741 24059538680819200 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near388 : Good 3 3792019 48180748720 39 NB :=
  (good_split (chkN_sound [(2, 223729121, 2890844923200, 61), (2, 13200018139, 170608031217520, 61), (2, 231313159, 2987206420640, 63), (2, 14110102699, 182267772407760, 63), (2, 860716264639, 11118382297622080, 63), (2, 254065273, 3276290912960, 69), (2, 1140499010497, 14710546199190400, 69), (2, 19115567779, 246348168205360, 73), (2, 20207669251, 260320585334160, 75), (2, 299569501, 3854459897600, 81), (2, 1869613255741, 24059538680819200, 81)] (sk_cons near377 (sk_cons near378 (sk_cons near379 (sk_cons near380 (sk_cons near381 (sk_cons near382 (sk_cons near383 (sk_cons near384 (sk_cons near385 (sk_cons near386 (sk_cons near387 sk_nil))))))))))) 3 3792019 48180748720 39 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3792019 48180748720 81 NB (by decide +kernel) rfl (by decide)))

private theorem near389 : Good 3 5191274011 66007625746400 39 NB :=
  (chkN_sound [] sk_nil 3 5191274011 66007625746400 39 NB (by decide +kernel) rfl (by decide))

private theorem near390 : Good 2 13610171113 174769326409600 81 NB :=
  (chkN_sound [] sk_nil 2 13610171113 174769326409600 81 NB (by decide +kernel) rfl (by decide))

private theorem near391 : Good 3 172280647 2184616580120 43 NB :=
  (chkN_sound [(2, 13610171113, 174769326409600, 81)] (sk_cons near390 sk_nil) 3 172280647 2184616580120 43 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 3 4816889 60859893120 49 NB :=
  (chkN_sound [] sk_nil 3 4816889 60859893120 49 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 3 10640507801 134500363795200 49 NB :=
  (chkN_sound [] sk_nil 3 10640507801 134500363795200 49 NB (by decide +kernel) rfl (by decide))

private theorem near394 : Good 3 6046733 76074866400 61 NB :=
  (chkN_sound [] sk_nil 3 6046733 76074866400 61 NB (by decide +kernel) rfl (by decide))

private theorem near395 : Good 3 356757247 4489685032040 61 NB :=
  (chkN_sound [] sk_nil 3 356757247 4489685032040 61 NB (by decide +kernel) rfl (by decide))

private theorem near396 : Good 3 21048677573 264892684804800 61 NB :=
  (chkN_sound [] sk_nil 3 21048677573 264892684804800 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near397 : Good 4 102487 1267914440 17 NB :=
  (good_split (chkN_sound [(3, 1947253, 25358288800, 21), (3, 36997807, 483075401640, 21), (3, 702958333, 9179700545600, 21), (3, 2357201, 30429946560, 25), (3, 1246959329, 16127871676800, 25), (3, 28680064567, 370942316480840, 25), (3, 2972123, 38037433200, 31), (3, 86191567, 1104353477240, 31), (3, 2499555443, 32027518754400, 31), (3, 72487107847, 928799311792040, 31)] (sk_cons near271 (sk_cons near287 (sk_cons near315 (sk_cons near326 (sk_cons near329 (sk_cons near330 (sk_cons near341 (sk_cons near352 (sk_cons near353 (sk_cons near354 sk_nil)))))))))) 4 102487 1267914440 17 31 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 3177097, 40573262080, 33), (3, 98490007, 1259039038920, 33), (3, 3053190217, 39031478120960, 33), (3, 3792019, 48180748720, 39), (3, 5191274011, 66007625746400, 39), (3, 172280647, 2184616580120, 43), (3, 4816889, 60859893120, 49), (3, 10640507801, 134500363795200, 49), (3, 6046733, 76074866400, 61), (3, 356757247, 4489685032040, 61), (3, 21048677573, 264892684804800, 61)] (sk_cons near370 (sk_cons near374 (sk_cons near376 (sk_cons near388 (sk_cons near389 (sk_cons near391 (sk_cons near392 (sk_cons near393 (sk_cons near394 (sk_cons near395 (sk_cons near396 sk_nil))))))))))) 4 102487 1267914440 31 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 102487 1267914440 61 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near398 : Good 2 32279612981 423435313853760 139 NB :=
  (good_split (chkN_sound [] sk_nil 2 32279612981 423435313853760 139 1859 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 32279612981 423435313853760 1859 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near399 : Good 2 35107024337 460255775928000 151 NB :=
  (good_split (chkN_sound [] sk_nil 2 35107024337 460255775928000 151 1535 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 35107024337 460255775928000 1535 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near400 : Good 2 36991965241 484802750644160 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 36991965241 484802750644160 159 1267 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 36991965241 484802750644160 1267 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near401 : Good 2 38405670919 503212981681280 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 38405670919 503212981681280 165 1215 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 38405670919 503212981681280 1215 NB (by decide +kernel) rfl (by decide)))

private theorem near402 : Good 2 40761847049 533896700076480 175 NB :=
  (chkN_sound [] sk_nil 2 40761847049 533896700076480 175 NB (by decide +kernel) rfl (by decide))

private theorem near403 : Good 2 45002964083 589127393187840 193 NB :=
  (chkN_sound [] sk_nil 2 45002964083 589127393187840 193 NB (by decide +kernel) rfl (by decide))

private theorem near404 : Good 2 45474199309 595264136866880 195 NB :=
  (chkN_sound [] sk_nil 2 45474199309 595264136866880 195 NB (by decide +kernel) rfl (by decide))

private theorem near405 : Good 2 46887904987 613674367904000 201 NB :=
  (chkN_sound [] sk_nil 2 46887904987 613674367904000 201 NB (by decide +kernel) rfl (by decide))

private theorem near406 : Good 2 49715316343 650494829978240 213 NB :=
  (chkN_sound [] sk_nil 2 49715316343 650494829978240 213 NB (by decide +kernel) rfl (by decide))

private theorem near407 : Good 2 60553726541 791639934596160 259 NB :=
  (chkN_sound [] sk_nil 2 60553726541 791639934596160 259 NB (by decide +kernel) rfl (by decide))

private theorem near408 : Good 2 66679784479 871417602423680 285 NB :=
  (chkN_sound [] sk_nil 2 66679784479 871417602423680 285 NB (by decide +kernel) rfl (by decide))

private theorem near409 : Good 2 68093490157 889827833460800 291 NB :=
  (chkN_sound [] sk_nil 2 68093490157 889827833460800 291 NB (by decide +kernel) rfl (by decide))

private theorem near410 : Good 2 73277077643 957332013930240 313 NB :=
  (chkN_sound [] sk_nil 2 73277077643 957332013930240 313 NB (by decide +kernel) rfl (by decide))

private theorem near411 : Good 2 73748312869 963468757609280 315 NB :=
  (chkN_sound [] sk_nil 2 73748312869 963468757609280 315 NB (by decide +kernel) rfl (by decide))

private theorem near412 : Good 2 74690783321 975742244967360 319 NB :=
  (chkN_sound [] sk_nil 2 74690783321 975742244967360 319 NB (by decide +kernel) rfl (by decide))

private theorem near413 : Good 2 77989429903 1018699450720640 333 NB :=
  (chkN_sound [] sk_nil 2 77989429903 1018699450720640 333 NB (by decide +kernel) rfl (by decide))

private theorem near414 : Good 2 79403135581 1037109681757760 339 NB :=
  (chkN_sound [] sk_nil 2 79403135581 1037109681757760 339 NB (by decide +kernel) rfl (by decide))

private theorem near415 : Good 2 83173017389 1086203631190080 355 NB :=
  (chkN_sound [] sk_nil 2 83173017389 1086203631190080 355 NB (by decide +kernel) rfl (by decide))

private theorem near416 : Good 2 85057958293 1110750605906240 363 NB :=
  (chkN_sound [] sk_nil 2 85057958293 1110750605906240 363 NB (by decide +kernel) rfl (by decide))

private theorem near417 : Good 2 86471663971 1129160836943360 369 NB :=
  (chkN_sound [] sk_nil 2 86471663971 1129160836943360 369 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near418 : Good 3 235617613 3068371839520 21 NB :=
  (good_split (chkN_sound [(2, 32279612981, 423435313853760, 139), (2, 35107024337, 460255775928000, 151), (2, 36991965241, 484802750644160, 159), (2, 38405670919, 503212981681280, 165), (2, 40761847049, 533896700076480, 175), (2, 45002964083, 589127393187840, 193), (2, 45474199309, 595264136866880, 195), (2, 46887904987, 613674367904000, 201), (2, 49715316343, 650494829978240, 213), (2, 60553726541, 791639934596160, 259)] (sk_cons near398 (sk_cons near399 (sk_cons near400 (sk_cons near401 (sk_cons near402 (sk_cons near403 (sk_cons near404 (sk_cons near405 (sk_cons near406 (sk_cons near407 sk_nil)))))))))) 3 235617613 3068371839520 21 259 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 66679784479, 871417602423680, 285), (2, 68093490157, 889827833460800, 291), (2, 73277077643, 957332013930240, 313), (2, 73748312869, 963468757609280, 315), (2, 74690783321, 975742244967360, 319), (2, 77989429903, 1018699450720640, 333), (2, 79403135581, 1037109681757760, 339), (2, 83173017389, 1086203631190080, 355), (2, 85057958293, 1110750605906240, 363), (2, 86471663971, 1129160836943360, 369)] (sk_cons near408 (sk_cons near409 (sk_cons near410 (sk_cons near411 (sk_cons near412 (sk_cons near413 (sk_cons near414 (sk_cons near415 (sk_cons near416 (sk_cons near417 sk_nil)))))))))) 3 235617613 3068371839520 259 369 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 235617613 3068371839520 369 NB (by decide +kernel) rfl (by decide))))

private theorem near419 : Good 3 4476734647 58452483542856 21 NB :=
  (chkN_sound [] sk_nil 3 4476734647 58452483542856 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near420 : Good 2 17398500581 228286864860288 63 NB :=
  (good_split (chkN_sound [] sk_nil 2 17398500581 228286864860288 63 1783 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 17398500581 228286864860288 1783 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near421 : Good 2 19109828507 250379142104832 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 19109828507 250379142104832 69 1305 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 19109828507 250379142104832 1305 NB (by decide +kernel) rfl (by decide)))

private theorem near422 : Good 2 20821156433 272471419349376 75 NB :=
  (chkN_sound [] sk_nil 2 20821156433 272471419349376 75 NB (by decide +kernel) rfl (by decide))

private theorem near423 : Good 2 29377796063 382932805572096 105 NB :=
  (chkN_sound [] sk_nil 2 29377796063 382932805572096 105 NB (by decide +kernel) rfl (by decide))

private theorem near424 : Good 2 3641991047849 47435801290243392 115 NB :=
  (chkN_sound [] sk_nil 2 3641991047849 47435801290243392 115 NB (by decide +kernel) rfl (by decide))

private theorem near425 : Good 2 36223107767 471301914550272 129 NB :=
  (chkN_sound [] sk_nil 2 36223107767 471301914550272 129 NB (by decide +kernel) rfl (by decide))

private theorem near426 : Good 2 4894683089681 63673625064983232 133 NB :=
  (chkN_sound [] sk_nil 2 4894683089681 63673625064983232 133 NB (by decide +kernel) rfl (by decide))

private theorem near427 : Good 2 43068419471 559671023528448 153 NB :=
  (chkN_sound [] sk_nil 2 43068419471 559671023528448 153 NB (by decide +kernel) rfl (by decide))

private theorem near428 : Good 2 44779747397 581763300772992 159 NB :=
  (chkN_sound [] sk_nil 2 44779747397 581763300772992 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near429 : Good 3 285221321 3682046207424 25 NB :=
  (good_split (chkN_sound [(2, 17398500581, 228286864860288, 63), (2, 19109828507, 250379142104832, 69), (2, 20821156433, 272471419349376, 75), (2, 29377796063, 382932805572096, 105), (2, 3641991047849, 47435801290243392, 115), (2, 36223107767, 471301914550272, 129), (2, 4894683089681, 63673625064983232, 133), (2, 43068419471, 559671023528448, 153), (2, 44779747397, 581763300772992, 159)] (sk_cons near420 (sk_cons near421 (sk_cons near422 (sk_cons near423 (sk_cons near424 (sk_cons near425 (sk_cons near426 (sk_cons near427 (sk_cons near428 sk_nil))))))))) 3 285221321 3682046207424 25 167 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 285221321 3682046207424 167 NB (by decide +kernel) rfl (by decide)))

private theorem near430 : Good 2 24095001161 312973927631040 69 NB :=
  (chkN_sound [] sk_nil 2 24095001161 312973927631040 69 NB (by decide +kernel) rfl (by decide))

private theorem near431 : Good 2 1812879117203 23532877823198640 73 NB :=
  (chkN_sound [] sk_nil 2 1812879117203 23532877823198640 73 NB (by decide +kernel) rfl (by decide))

private theorem near432 : Good 2 26252762459 340589274186720 75 NB :=
  (chkN_sound [] sk_nil 2 26252762459 340589274186720 75 NB (by decide +kernel) rfl (by decide))

private theorem near433 : Good 2 28410523757 368204620742400 81 NB :=
  (chkN_sound [] sk_nil 2 28410523757 368204620742400 81 NB (by decide +kernel) rfl (by decide))

private theorem near434 : Good 2 2848604540243 36871090209592080 91 NB :=
  (chkN_sound [] sk_nil 2 2848604540243 36871090209592080 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near435 : Good 3 359626883 4602557759280 31 NB :=
  (good_split (chkN_sound [(2, 24095001161, 312973927631040, 69), (2, 1812879117203, 23532877823198640, 73), (2, 26252762459, 340589274186720, 75), (2, 28410523757, 368204620742400, 81), (2, 2848604540243, 36871090209592080, 91)] (sk_cons near430 (sk_cons near431 (sk_cons near432 (sk_cons near433 (sk_cons near434 sk_nil))))) 3 359626883 4602557759280 31 95 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 359626883 4602557759280 95 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near436 : Good 3 10429179607 133627593611096 31 NB :=
  (good_split (chkN_sound [] sk_nil 3 10429179607 133627593611096 31 79 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 10429179607 133627593611096 79 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near437 : Good 2 14223863269 186557007842816 39 NB :=
  (good_split (chkN_sound [] sk_nil 2 14223863269 186557007842816 39 1759 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 14223863269 186557007842816 1759 2713 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 14223863269 186557007842816 2713 NB (by decide +kernel) rfl (by decide))))

private theorem near438 : Good 2 22681295483 294563696593920 61 NB :=
  (chkN_sound [] sk_nil 2 22681295483 294563696593920 61 NB (by decide +kernel) rfl (by decide))

private theorem near439 : Good 2 1338196433497 17384167493984512 61 NB :=
  (chkN_sound [] sk_nil 2 1338196433497 17384167493984512 61 NB (by decide +kernel) rfl (by decide))

private theorem near440 : Good 2 25756725379 333838856139776 69 NB :=
  (chkN_sound [] sk_nil 2 25756725379 333838856139776 69 NB (by decide +kernel) rfl (by decide))

private theorem near441 : Good 2 1937905263217 25101736344745216 73 NB :=
  (chkN_sound [] sk_nil 2 1937905263217 25101736344745216 73 NB (by decide +kernel) rfl (by decide))

private theorem near442 : Good 2 28063297801 363295225799168 75 NB :=
  (chkN_sound [] sk_nil 2 28063297801 363295225799168 75 NB (by decide +kernel) rfl (by decide))

private theorem near443 : Good 2 2048620739473 26525460878282496 75 NB :=
  (chkN_sound [] sk_nil 2 2048620739473 26525460878282496 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near444 : Good 3 384428737 4909394943232 33 NB :=
  (good_split (chkN_sound [(2, 14223863269, 186557007842816, 39), (2, 22681295483, 294563696593920, 61), (2, 1338196433497, 17384167493984512, 61), (2, 25756725379, 333838856139776, 69), (2, 1937905263217, 25101736344745216, 73), (2, 28063297801, 363295225799168, 75), (2, 2048620739473, 26525460878282496, 75)] (sk_cons near437 (sk_cons near438 (sk_cons near439 (sk_cons near440 (sk_cons near441 (sk_cons near442 (sk_cons near443 sk_nil))))))) 3 384428737 4909394943232 33 79 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 384428737 4909394943232 79 NB (by decide +kernel) rfl (by decide)))

private theorem near445 : Good 2 36247909621 466392519607040 81 NB :=
  (chkN_sound [] sk_nil 2 36247909621 466392519607040 81 NB (by decide +kernel) rfl (by decide))

private theorem near446 : Good 3 458834299 5829906495088 39 NB :=
  (chkN_sound [(2, 36247909621, 466392519607040, 81)] (sk_cons near445 sk_nil) 3 458834299 5829906495088 39 NB (by decide +kernel) rfl (by decide))

private theorem near447 : Good 3 20845958287 264340233974648 43 NB :=
  (chkN_sound [] sk_nil 3 20845958287 264340233974648 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near448 : Good 4 12400927 153418591976 17 NB :=
  (good_split (chkN_sound [(3, 235617613, 3068371839520, 21), (3, 4476734647, 58452483542856, 21), (3, 285221321, 3682046207424, 25), (3, 359626883, 4602557759280, 31), (3, 10429179607, 133627593611096, 31), (3, 384428737, 4909394943232, 33), (3, 458834299, 5829906495088, 39), (3, 20845958287, 264340233974648, 43)] (sk_cons near418 (sk_cons near419 (sk_cons near429 (sk_cons near435 (sk_cons near436 (sk_cons near444 (sk_cons near446 (sk_cons near447 sk_nil)))))))) 4 12400927 153418591976 17 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 12400927 153418591976 49 NB (by decide +kernel) rfl (by decide)))

private theorem near449 : Good 2 515766954857 6750418361856000 201 NB :=
  (chkN_sound [] sk_nil 2 515766954857 6750418361856000 201 NB (by decide +kernel) rfl (by decide))

private theorem near450 : Good 2 546868479773 7155443463567360 213 NB :=
  (chkN_sound [] sk_nil 2 546868479773 7155443463567360 213 NB (by decide +kernel) rfl (by decide))

private theorem near451 : Good 2 593520767147 7762981116134400 231 NB :=
  (chkN_sound [] sk_nil 2 593520767147 7762981116134400 231 NB (by decide +kernel) rfl (by decide))

private theorem near452 : Good 2 702376104353 9180568972124160 273 NB :=
  (chkN_sound [] sk_nil 2 702376104353 9180568972124160 273 NB (by decide +kernel) rfl (by decide))

private theorem near453 : Good 2 717926866811 9383081522979840 279 NB :=
  (chkN_sound [] sk_nil 2 717926866811 9383081522979840 279 NB (by decide +kernel) rfl (by decide))

private theorem near454 : Good 2 733477629269 9585594073835520 285 NB :=
  (chkN_sound [] sk_nil 2 733477629269 9585594073835520 285 NB (by decide +kernel) rfl (by decide))

private theorem near455 : Good 2 749028391727 9788106624691200 291 NB :=
  (chkN_sound [] sk_nil 2 749028391727 9788106624691200 291 NB (by decide +kernel) rfl (by decide))

private theorem near456 : Good 2 811231441559 10598156828113920 315 NB :=
  (chkN_sound [] sk_nil 2 811231441559 10598156828113920 315 NB (by decide +kernel) rfl (by decide))

private theorem near457 : Good 2 857883728933 11205694480680960 333 NB :=
  (chkN_sound [] sk_nil 2 857883728933 11205694480680960 333 NB (by decide +kernel) rfl (by decide))

private theorem near458 : Good 2 873434491391 11408207031536640 339 NB :=
  (chkN_sound [] sk_nil 2 873434491391 11408207031536640 339 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near459 : Good 3 2591793743 33752091809280 21 NB :=
  (good_split (chkN_sound [(2, 515766954857, 6750418361856000, 201), (2, 546868479773, 7155443463567360, 213), (2, 593520767147, 7762981116134400, 231), (2, 702376104353, 9180568972124160, 273), (2, 717926866811, 9383081522979840, 279), (2, 733477629269, 9585594073835520, 285), (2, 749028391727, 9788106624691200, 291), (2, 811231441559, 10598156828113920, 315), (2, 857883728933, 11205694480680960, 333), (2, 873434491391, 11408207031536640, 339)] (sk_cons near449 (sk_cons near450 (sk_cons near451 (sk_cons near452 (sk_cons near453 (sk_cons near454 (sk_cons near455 (sk_cons near456 (sk_cons near457 (sk_cons near458 sk_nil)))))))))) 3 2591793743 33752091809280 21 339 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2591793743 33752091809280 339 NB (by decide +kernel) rfl (by decide)))

private theorem near460 : Good 2 156462495959 2052127182004224 39 NB :=
  (chkN_sound [] sk_nil 2 156462495959 2052127182004224 39 NB (by decide +kernel) rfl (by decide))

private theorem near461 : Good 3 4228716107 54003346894848 33 NB :=
  (chkN_sound [(2, 156462495959, 2052127182004224, 39)] (sk_cons near460 sk_nil) 3 4228716107 54003346894848 33 NB (by decide +kernel) rfl (by decide))

private theorem near462 : Good 4 136410197 1687604590464 17 NB :=
  (chkN_sound [(3, 2591793743, 33752091809280, 21), (3, 4228716107, 54003346894848, 33)] (sk_cons near459 (sk_cons near461 sk_nil)) 4 136410197 1687604590464 17 NB (by decide +kernel) rfl (by decide))

private theorem near463 : Good 4 16505633837 204200156390880 17 NB :=
  (chkN_sound [] sk_nil 4 16505633837 204200156390880 17 NB (by decide +kernel) rfl (by decide))

private theorem near464 : Good 4 181561972207 2246201720378408 17 NB :=
  (chkN_sound [] sk_nil 4 181561972207 2246201720378408 17 NB (by decide +kernel) rfl (by decide))


private def Seed (b : ℕ) : Prop :=
  let u := 7 * 11 ^ b
  let s := 78728 * sigmaPE 11 b
  Good 4 u s 17 NB ∧ LG 4 u s 17

private lemma seed_of_checks {b u s : ℕ} (hu : 7 * 11 ^ b = u)
    (hs : 78728 * sigmaPE 11 b = s) (hinv : 12006 * u ≤ s)
    (hg : Good 4 u s 17 NB) (hl : lchk [] 4 u s 17 0 = true) : Seed b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact lchk_sound [] lsk_nil 4 u s 17 0 hl rfl (by decide) hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma seeds {b : ℕ} (hb : 1 ≤ b) (h : 6561 * (7 * 11 ^ b) * 17 ^ 4 < NB) : Seed b := by
  have hb10 : b ≤ 10 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 * 11 ^ 11) * 17 ^ 4))
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hbig)))) h)
  interval_cases b
  · exact seed_of_checks (u := 77) (s := 944736) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near159 (by decide +kernel)
  · exact seed_of_checks (u := 847) (s := 10470824) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 9317) (s := 115257792) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near237 (by decide +kernel)
  · exact seed_of_checks (u := 102487) (s := 1267914440) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near397 (by decide +kernel)
  · exact seed_of_checks (u := 1127357) (s := 13947137568) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 12400927) (s := 153418591976) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near448 (by decide +kernel)
  · exact seed_of_checks (u := 136410197) (s := 1687604590464) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near462 (by decide +kernel)
  · exact seed_of_checks (u := 1500512167) (s := 18563650573832) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 16505633837) (s := 204200156390880) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near463 (by decide +kernel)
  · exact seed_of_checks (u := 181561972207) (s := 2246201720378408) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near464 (by decide +kernel)

private lemma nd_zero {q b : ℕ} (hq : q.Prime) (hlo : 17 ≤ q) : ¬ q ∣ 6561 * (7 * 11 ^ b) := by
  rw [show 6561 * (7 * 11 ^ b) = 3 ^ 8 * 7 ^ 1 * 11 ^ b by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h | h
  · rcases hq.dvd_mul.mp h with h1 | h1
    · exact not_dvd_pow hq (by decide) (by omega) h1
    · exact not_dvd_pow hq (by decide) (by omega) h1
  · exact not_dvd_pow hq (by decide) (by omega) h

private lemma core {b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ} (hb : 1 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 6561 * ((7 * 11 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (6561 * ((7 * 11 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (6561 * ((7 * 11 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 77 ≤ 7 * 11 ^ b := by
    have h := pow_ge_self (q := 11) (by decide) hb
    omega
  have hbase : 505197 ∣ 6561 * (7 * 11 ^ b) := by
    rw [show 6561 * (7 * 11 ^ b) = 45927 * 11 ^ b by ring]
    exact Nat.mul_dvd_mul_left 45927 (Nat.pow_dvd_pow 11 hb)
  have hcov : Cov (6561 * (7 * 11 ^ b)) := by
    obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    rw [← mul_assoc]
    exact cov11 j
  have hsig : ∑ d ∈ (6561 * (7 * 11 ^ b)).divisors, d = 78728 * sigmaPE 11 b := by
    rw [show 6561 * (7 * 11 ^ b) = 45927 * 11 ^ b by ring, sig_mul_pow (by decide) (by decide), sig45927]
  have small : 6561 * (7 * 11 ^ b) * 17 ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 6561 * (7 * 11 ^ b) * 17 ^ 4 =
      6561 * (7 * 11 ^ b * 17 * 17 * 17 * 17) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (hlo.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  obtain ⟨hg,hl⟩ := seeds hb small
  exact core_gen hu0 hsig hcov hbase (fun q hq h => nd_zero hq h) hg hl
    hq1 hq2 hq3 hq4 hlo h12 h23 h34 he1 he2 he3 he4 hn hW hdef

end Eleven

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro _ _ high xs ys ⟨hxs, hys, hlen⟩ hsorted
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7', a⟩, xs2, h7, hxs2, rfl⟩
  by_cases hhigh : 2 ≤ a
  · exact high ((p3', e3) :: (p7', a) :: xs2) ys
      ⟨.cons h3 (.cons ⟨h7.1, h7.2.1, hhigh, fun h => by contradiction⟩ hxs2), hys, hlen⟩ hsorted
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p11', b⟩, xs3, h11, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨_, rfl, hamin, _⟩
  change 1 ≤ a at hamin
  rcases h11 with ⟨_, rfl, hb, _⟩
  have ha : a = 1 := by omega
  have he3 : e3 = 8 := (he3_eq rfl).symm
  subst e3 a
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨h17, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hfirst : 17 ≤ q1 := by
    by_contra! ht
    change 15 ≤ q1 at h17
    interval_cases q1 <;> revert hq1 <;> decide
  have hn_eq : n = 6561 * (7 * 11 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  exact Eleven.core hb hq1 hq2 hq3 hq4 hfirst h12 h23 h34 he1 he2 he3 he4 hn hW hdef

