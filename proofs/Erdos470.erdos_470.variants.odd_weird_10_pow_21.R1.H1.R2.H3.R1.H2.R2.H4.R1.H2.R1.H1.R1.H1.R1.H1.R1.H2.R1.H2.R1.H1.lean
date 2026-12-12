import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-
The size bound restricts the exponent of 11 to [2,11]. The proper divisors
of 56133 = 3^6·7^1·11 cover [46,48749]. Lift this interval using explicit
residue representatives modulo 11, then certify the four remaining lifts
under σ(m) ≥ 1341·(m/729). Prune exceptional excesses 2,5,6,26 by divisibility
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
  | u, s, _, [] => s = 2 * (729 * u) + D ∧ 729 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (729 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  0 < u → s < 2 * (729 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (729 * (u * T)) + D ∧ 729 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
        _ = 2 * (729 * (u * q ^ e * T)) + D := hW
        _ = 2 * (729 * (u * (q ^ e * T))) + D := by ring
    · calc 729 * (u * (q ^ e * T)) = 729 * (u * q ^ e * T) := by ring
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
    2 * (729 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 729 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (729 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (729 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (729 * u) * (q - 1) ^ ys.length)
          = 2 * (729 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 729 * u * q ^ ys.length ≤ 729 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 729 * (u * T) := by ring
      _ < NB := hsz

/- the node filters are implied by a solution -/
private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ys) : Nat.gcd s (2 * (729 * u)) ∣ D := by
  obtain ⟨W,T,hW,-,-,-,-,-⟩ := sol_total D ys u s lo h
  let g := Nat.gcd s (2 * (729 * u))
  have hs : g ∣ s * W := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  rw [hW] at hs
  have hu : g ∣ 2 * (729 * (u * T)) := by
    rw [show 2 * (729 * (u * T)) = 2 * (729 * u) * T by ring]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right s (2 * (729 * u))) T
  exact (Nat.dvd_add_right hu).mp hs

/- ### Near-perfect search: checker -/

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0) &&
    !(Nat.beq (q % 11) 0) && !(Nat.beq (q % 13) 0)

private def okB (u s : ℕ) : Bool :=
  (Ds.any fun D => Nat.beq (D % Nat.gcd s (2 * (729 * u))) 0) && Nat.blt s (2 * (729 * u))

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
  let m := 729 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  Ds.all (lastD u s lo)

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (729 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (729 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (729 * u * pe * q ^ (k - 1)) NB then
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

private lemma okB_of {D u s : ℕ} (hD : D ∈ Ds) (hd : Nat.gcd s (2 * (729 * u)) ∣ D)
    (hlt : s < 2 * (729 * u)) : okB u s = true := by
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
    have heq' : s * sigmaPE q e = 2 * (729 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 729 * u * q ^ e < NB := by
      calc 729 * u * q ^ e = 729 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (729 * u) - s) - 1) / (2 * (729 * u) - s)) = true then
        (s - D + (2 * (729 * u) - s) - 1) / (2 * (729 * u) - s) else lo) ≤ q := by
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
        s * sigmaPE q e < 2 * (729 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (729 * u * q ^ j * q ^ k') NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hpos : 0 < u * q ^ j := Nat.mul_pos hu (pow_pos hq.pos _)
        have hok := okB_of hD (sol_filter hsol) hdef
        have h1 := h.1
        rw [if_pos hok] at h1
        refine hnext _ _ h1 hpos hdef D hD ys hlen ?_ hsol
        intro x hx
        have hx1 := hhd x hx
        have : T ≤ 729 * (u * q ^ j * T) := by
          have hp : 0 < 729 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 729 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 729 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 729 * u * q ^ j * q ^ k' ≤ 729 * (u * q ^ e * T) := by
        calc 729 * u * q ^ j * q ^ k' ≤ 729 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 729 * (u * q ^ e * T) := by ring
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

private def baseL : List ℕ := [18711, 8019, 6237, 5103, 2673, 2079, 1701, 891, 729, 693, 567, 297, 243, 231, 189, 99, 81, 77, 63, 33, 27, 21, 11, 9, 7, 3, 1]

private def baseChk : Bool :=
  nodupBool baseL && baseL.all (fun d => Nat.beq (56133 % d) 0 && Nat.blt d 56133) &&
    (subsetSumIvs baseL).any (fun iv => Nat.ble iv.1 46 && Nat.ble 48749 iv.2)

private theorem baseChk_ok : baseChk = true := by decide +kernel

private lemma base_facts :
    ∀ t, 46 ≤ t → t ≤ 48749 → ∃ T ⊆ (56133 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok
  simp only [baseChk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL (nodup_of_nodupBool h1)
  have hsub : baseL.toFinset ⊆ (56133 : ℕ).properDivisors := by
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

private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 56133 % d = 0 ∧ d < 56133) {N : ℕ}
    (hN : 56133 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (56133 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 56133 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 46)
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

private lemma sig5103 : ∑ d ∈ Nat.divisors 5103, d = 8744 := by
  rw [show (5103 : ℕ) = 3 ^ 6 * 7 ^ 1 by decide, sig_mul_pow (by decide) (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma base_sum : ∑ d ∈ (56133 : ℕ).properDivisors, d = 48795 := by
  have h := propsum (N := 5103 * 11 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig5103,
    show sigmaPE 11 1 = 12 by rfl, show 5103 * 11 ^ 1 = 56133 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 8744 * 12 = 48795 + 56133))

private lemma cov_base : Cov 56133 := by
  intro t h1 h2
  rw [base_sum] at h2
  exact base_facts t h1 (by omega)

private lemma sub5103 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 5103) : R ⊆ Nat.divisors 5103 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by decide⟩

private lemma res11 : ∀ c, c < 11 →
    ∃ R ⊆ Nat.divisors 5103, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 11 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub5103 (by decide), by decide⟩
  · exact ⟨{1}, sub5103 (by decide), by decide⟩
  · exact ⟨{189}, sub5103 (by decide), by decide⟩
  · exact ⟨{3}, sub5103 (by decide), by decide⟩
  · exact ⟨{81}, sub5103 (by decide), by decide⟩
  · exact ⟨{27}, sub5103 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub5103 (by decide), by decide⟩
  · exact ⟨{7}, sub5103 (by decide), by decide⟩
  · exact ⟨{63}, sub5103 (by decide), by decide⟩
  · exact ⟨{9}, sub5103 (by decide), by decide⟩
  · exact ⟨{21}, sub5103 (by decide), by decide⟩

private lemma cov11 : ∀ k, Cov (5103 * 11 ^ (k + 1))
  | 0 => by
    rw [show 5103 * 11 ^ (0 + 1) = 56133 by decide]
    exact cov_base
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov11 k) res11 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨11^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 56133) (N := 5103 * 11 ^ (k+1)) ⟨11 ^ k, by ring⟩ (by positivity)
      rw [base_sum] at h
      rw [sig5103]
      omega

/- ### Lift checker: every coverage lift step has room -/

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private def okL (x : ℕ) : Bool := Nat.blt (8748 * x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : 8748 * x * x ≤ 8748 * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
  omega

private lemma okL_false {x y : ℕ} (h : x ≤ y) (hx : okL x = false) : okL y = false := by
  cases hy : okL y
  · rfl
  · rw [okL_mono h hy] at hx
    cases hx

private def CSol : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, _, [] => False
  | u, s, lo, [(q, e)] => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      2 * (729 * (u * q ^ e)) < s * sigmaPE q e ∧ 729 * (u * q ^ e) < NB
  | u, s, lo, (q, e) :: y :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      s * sigmaPE q e < 2 * (729 * (u * q ^ e)) ∧
      CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) (y :: ys)

private def NoFail : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => True
  | u, s, (q, e) :: ys => 729 * u + 50 * q + 46 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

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
    ∃ W T, 2 * (729 * (u * T)) < s * W ∧ 729 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
    · calc 2 * (729 * (u * (q ^ e * T))) = 2 * (729 * (u * q ^ e * T)) := by ring
        _ < s * sigmaPE q e * W := hab
        _ = s * (sigmaPE q e * W) := by ring
    · calc 729 * (u * (q ^ e * T)) = 729 * (u * q ^ e * T) := by ring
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

private lemma invBound {u s q e : ℕ} (h : 1341 * u ≤ s) : 1341 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 1341 * (u * q ^ e) = (1341 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 1341 * u ≤ s → okL u = false →
    CSol u s lo ys → NoFail u s ys
  | [], _, _, _, _, _, _ => trivial
  | (q, e) :: ys, u, s, lo, hinv, hok, hc => by
    obtain ⟨-, hq, he⟩ := csol_head hc
    obtain ⟨W, T, -, hsz, hpow, -, -⟩ := csol_total _ _ _ _ (csol_with hc le_rfl)
    have hqT : q ≤ T := le_trans (Nat.le_self_pow (by simp) q) hpow
    have hNB : NB ≤ 8748 * u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have huq : 12 * u ≤ q := by omega
      have h1 : 8748 * u * u ≤ 729 * (u * T) := by
        calc 8748 * u * u = 729 * u * (12 * u) := by ring
          _ ≤ 729 * u * T := Nat.mul_le_mul_left _ (huq.trans hqT)
          _ = 729 * (u * T) := by ring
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
    have e1 : 2 * (729 * u) * (t - 1) ^ ys.length * T < s * t ^ ys.length * T := by
      calc 2 * (729 * u) * (t - 1) ^ ys.length * T
          = 2 * (729 * (u * T)) * (t - 1) ^ ys.length := by ring
        _ < s * W * (t - 1) ^ ys.length := Nat.mul_lt_mul_of_pos_right hab hpos
        _ = s * (W * (t - 1) ^ ys.length) := by ring
        _ ≤ s * (T * t ^ ys.length) := Nat.mul_le_mul_left _ hr
        _ = s * t ^ ys.length * T := by ring
    exact Nat.lt_of_mul_lt_mul_right e1
  · calc 729 * u * t ^ ys.length ≤ 729 * u * T := Nat.mul_le_mul_left _ htT
      _ = 729 * (u * T) := by ring
      _ < NB := hsz

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 729 * u - 46) / 50 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    729 * u + 50 * q + 46 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 729 * u - 46) / 50 < q := by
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
      (if Nat.blt (s * se) (2 * (729 * (u * pe))) then next (u * pe) (s * se) (q + 2) else true) &&
        leLoop u s next q f (pe * q) (se + pe * q)
    else true

private lemma leLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (hq : q.Prime) (hinv : 1341 * u ≤ s)
    (hnext : ∀ u' s', 1341 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (729 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 1341 * (u * q ^ e) ≤ s * sigmaPE q e := invBound hinv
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
  1341 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 1341 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 1341 * u' ≤ s' → next u' s' (q + 2) = true →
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

private lemma sig_step {u s q e : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 729 * u)
    (hs : ∑ d ∈ (729 * u).divisors, d = s) :
    ∑ d ∈ (729 * (u * q ^ e)).divisors, d = s * sigmaPE q e := by
  rw [show 729 * (u * q ^ e) = 729 * u * q ^ e by ring, sig_mul_pow hq hnd, hs]

private lemma nd_step {q u p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (h : ¬ q ∣ 729 * u) : ¬ q ∣ 729 * (u * p ^ k) := by
  rw [show 729 * (u * p ^ k) = 729 * u * p ^ k by ring]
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
    (hu0 : 91 ≤ u0) (hS0 : ∑ d ∈ (729 * u0).divisors, d = S0)
    (hcov0 : Cov (729 * u0)) (h56133 : 56133 ∣ 729 * u0)
    (nd0 : ∀ q, q.Prime → 17 ≤ q → ¬ q ∣ 729 * u0)
    (hroot : Good 4 u0 S0 17 NB) (hlift : LG 4 u0 S0 17)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have g1 := pow_ge_self hq1.one_lt.le he1
  have g2 := pow_ge_self hq2.one_lt.le he2
  have g3 := pow_ge_self hq3.one_lt.le he3
  have g4 := pow_ge_self hq4.one_lt.le he4
  have nd2 : ¬ q2 ∣ 729 * (u0 * q1 ^ e1) := nd_step hq2 hq1 (by omega) (nd0 q2 hq2 (by omega))
  have nd3 : ¬ q3 ∣ 729 * (u0 * q1 ^ e1 * q2 ^ e2) :=
    nd_step hq3 hq2 (by omega) (nd_step hq3 hq1 (by omega) (nd0 q3 hq3 (by omega)))
  have nd4 : ¬ q4 ∣ 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
    nd_step hq4 hq3 (by omega) (nd_step hq4 hq2 (by omega)
      (nd_step hq4 hq1 (by omega) (nd0 q4 hq4 (by omega))))
  have hS1 := sig_step (e := e1) hq1 (nd0 q1 hq1 hlo) hS0
  have hS2 := sig_step (e := e2) hq2 nd2 hS1
  have hS3 := sig_step (e := e3) hq3 nd3 hS2
  have hS4 := sig_step (e := e4) hq4 nd4 hS3
  have hb1 : 91 * 17 ≤ u0 * q1 ^ e1 := Nat.mul_le_mul hu0 (le_trans hlo g1)
  have hb2 : 91 * 17 * 19 ≤ u0 * q1 ^ e1 * q2 ^ e2 :=
    Nat.mul_le_mul hb1 (le_trans (by omega) g2)
  have hb3 : 91 * 17 * 19 * 21 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    Nat.mul_le_mul hb2 (le_trans (by omega) g3)
  have hb4 : 91 * 17 * 19 * 21 * 23 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
    Nat.mul_le_mul hb3 (le_trans (by omega) g4)
  have hp1 : 2 ≤ q1 ^ e1 := le_trans hq1.two_le g1
  have hp2 : 2 ≤ q2 ^ e2 := le_trans hq2.two_le g2
  have hp3 : 2 ≤ q3 ^ e3 := le_trans hq3.two_le g3
  have hp4 : 2 ≤ q4 ^ e4 := le_trans hq4.two_le g4
  have hdvd1 : 729 * u0 ∣ 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
    ⟨q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by ring⟩
  have m0 : 729 * u0 ∈ (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      729 * u0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))) by ring]
    exact mem_prop_mul (by omega) (le_trans hp1 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m1 : 729 * (u0 * q1 ^ e1) ∈
      (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      729 * (u0 * q1 ^ e1) * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)) by ring]
    exact mem_prop_mul (by omega) (le_trans hp2 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m2 : 729 * (u0 * q1 ^ e1 * q2 ^ e2) ∈
      (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      729 * (u0 * q1 ^ e1 * q2 ^ e2) * (q3 ^ e3 * q4 ^ e4) by ring]
    exact mem_prop_mul (by omega) (le_trans hp3 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m3 : 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ∈
      (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 by ring]
    exact mem_prop_mul (by omega) hp4
  have hd0 := def_sig (by omega) (hdef _ m0)
  have hd1 := def_sig (by omega) (hdef _ m1)
  have hd2 := def_sig (by omega) (hdef _ m2)
  have hd3 := def_sig (by omega) (hdef _ m3)
  rw [hS0] at hd0
  rw [hS1] at hd1
  rw [hS2] at hd2
  rw [hS3] at hd3
  have hP0 := propsum (N := 729 * u0) (by omega)
  have hP1 := propsum (N := 729 * (u0 * q1 ^ e1)) (by omega)
  have hP2 := propsum (N := 729 * (u0 * q1 ^ e1 * q2 ^ e2)) (by omega)
  have hP3 := propsum (N := 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by omega)
  have hP4 := propsum (N := 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by omega)
  rw [hS0] at hP0
  rw [hS1] at hP1
  rw [hS2] at hP2
  rw [hS3] at hP3
  rw [hS4] at hP4
  have hAb0 := hW.1
  unfold Nat.Abundant at hAb0
  have hAb : 2 * (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) <
      S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
  have finish : ∀ T ⊆ (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      ∑ d ∈ T, d = S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
        2 * (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) → False := by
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
      2 * (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) ∈ Ds
  · refine hroot (by omega) hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl ?_
      ⟨hlo, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun _ => hd3, by omega, hq4, he4, fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 46
  · obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h56133 hdvd1) (by omega) _ hsm (by omega) hDs
    exact finish T hT hs
  have hcs : CSol u0 S0 17 [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨hlo, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have h3 : ∀ u, 3 ∣ 729 * u := fun u => ⟨243 * u, by ring⟩
  have L1 : 50 * q1 + 46 ≤ ∑ d ∈ (729 * u0).properDivisors, d := by omega
  have cov1 := cov_qlift hq1 (by omega) (nd0 q1 hq1 hlo) (h3 u0) (by omega) hcov0 L1 e1
  rw [show 729 * u0 * q1 ^ e1 = 729 * (u0 * q1 ^ e1) by ring] at cov1
  have L2 : 50 * q2 + 46 ≤ ∑ d ∈ (729 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (h3 _) (by omega) cov1 L2 e2
  rw [show 729 * (u0 * q1 ^ e1) * q2 ^ e2 = 729 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 50 * q3 + 46 ≤ ∑ d ∈ (729 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (h3 _) (by omega) cov2 L3 e3
  rw [show 729 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 50 * q4 + 46 ≤ ∑ d ∈ (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (h3 _) (by omega) cov3 L4 e4
  rw [show 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
  exact finish T hT hs



/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
set_option maxHeartbeats 3000000 in
private theorem near0 : Good 2 22481921 32771112960 129 NB :=
  (good_split (chkN_sound [] sk_nil 2 22481921 32771112960 129 1849 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 22481921 32771112960 1849 3569 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 22481921 32771112960 3569 4899 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 22481921 32771112960 4899 5841 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 22481921 32771112960 5841 6783 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 22481921 32771112960 6783 7747 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 22481921 32771112960 7747 NB (by decide +kernel) rfl (by decide))))))))

set_option maxHeartbeats 3000000 in
private theorem near1 : Good 2 362610903809 528598052044800 129 NB :=
  (good_split (chkN_sound [] sk_nil 2 362610903809 528598052044800 129 1849 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 362610903809 528598052044800 1849 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near2 : Good 2 3037891703 4427428565760 133 NB :=
  (good_split (chkN_sound [] sk_nil 2 3037891703 4427428565760 133 1853 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3037891703 4427428565760 1853 3069 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3037891703 4427428565760 3069 4021 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3037891703 4427428565760 4021 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near3 : Good 2 27792611 40451842560 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 27792611 40451842560 159 1099 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 27792611 40451842560 1099 NB (by decide +kernel) rfl (by decide)))

private theorem near4 : Good 2 685060068539 997137919104000 159 NB :=
  (chkN_sound [] sk_nil 2 685060068539 997137919104000 159 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 28854749 41987988480 165 NB :=
  (chkN_sound [] sk_nil 2 28854749 41987988480 165 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 766641826181 1115620853913600 165 NB :=
  (chkN_sound [] sk_nil 2 766641826181 1115620853913600 165 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 4936994447 7183274346240 169 NB :=
  (chkN_sound [] sk_nil 2 4936994447 7183274346240 169 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 5298121367 7707100104960 175 NB :=
  (chkN_sound [] sk_nil 2 5298121367 7707100104960 175 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 34165439 49668718080 195 NB :=
  (chkN_sound [] sk_nil 2 34165439 49668718080 195 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 35227577 51204864000 201 NB :=
  (chkN_sound [] sk_nil 2 35227577 51204864000 201 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 1662941847413 2416527532308480 213 NB :=
  (chkN_sound [] sk_nil 2 1662941847413 2416527532308480 213 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 9121818167 13251050730240 229 NB :=
  (chkN_sound [] sk_nil 2 9121818167 13251050730240 229 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 40538267 58885593600 231 NB :=
  (chkN_sound [] sk_nil 2 40538267 58885593600 231 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 2 2125867259747 3088078299571200 231 NB :=
  (chkN_sound [] sk_nil 2 2125867259747 3088078299571200 231 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 11152626023 16194306312960 253 NB :=
  (chkN_sound [] sk_nil 2 11152626023 16194306312960 253 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 11692192127 16976204586240 259 NB :=
  (chkN_sound [] sk_nil 2 11692192127 16976204586240 259 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 12809561303 18595302385920 271 NB :=
  (chkN_sound [] sk_nil 2 12809561303 18595302385920 271 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 47973233 69638615040 273 NB :=
  (chkN_sound [] sk_nil 2 47973233 69638615040 273 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 3523202204753 5114399165767680 273 NB :=
  (chkN_sound [] sk_nil 2 3523202204753 5114399165767680 273 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 2 4012259398301 5823416532019200 285 NB :=
  (chkN_sound [] sk_nil 2 4012259398301 5823416532019200 285 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 2 51159647 74247052800 291 NB :=
  (chkN_sound [] sk_nil 2 51159647 74247052800 291 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 2 4272904877087 6201262343961600 291 NB :=
  (chkN_sound [] sk_nil 2 4272904877087 6201262343961600 291 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 2 15197247527 22054702997760 295 NB :=
  (chkN_sound [] sk_nil 2 15197247527 22054702997760 295 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 2 55408199 80391636480 315 NB :=
  (chkN_sound [] sk_nil 2 55408199 80391636480 315 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 2 18468632567 26793713160960 325 NB :=
  (chkN_sound [] sk_nil 2 18468632567 26793713160960 325 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 2 58594613 85000074240 333 NB :=
  (chkN_sound [] sk_nil 2 58594613 85000074240 333 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 2 6419684394893 9312778133882880 333 NB :=
  (chkN_sound [] sk_nil 2 6419684394893 9312778133882880 333 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 2 59656751 86536220160 339 NB :=
  (chkN_sound [] sk_nil 2 59656751 86536220160 339 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 2 6775157554319 9827918523571200 339 NB :=
  (chkN_sound [] sk_nil 2 6775157554319 9827918523571200 339 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near30 : Good 3 177023 256024320 21 NB :=
  (good_split (chkN_sound [(2, 22481921, 32771112960, 129), (2, 362610903809, 528598052044800, 129), (2, 3037891703, 4427428565760, 133), (2, 27792611, 40451842560, 159), (2, 685060068539, 997137919104000, 159), (2, 28854749, 41987988480, 165), (2, 766641826181, 1115620853913600, 165), (2, 4936994447, 7183274346240, 169), (2, 5298121367, 7707100104960, 175), (2, 34165439, 49668718080, 195)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 sk_nil)))))))))) 3 177023 256024320 21 195 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 35227577, 51204864000, 201), (2, 1662941847413, 2416527532308480, 213), (2, 9121818167, 13251050730240, 229), (2, 40538267, 58885593600, 231), (2, 2125867259747, 3088078299571200, 231), (2, 11152626023, 16194306312960, 253), (2, 11692192127, 16976204586240, 259), (2, 12809561303, 18595302385920, 271), (2, 47973233, 69638615040, 273), (2, 3523202204753, 5114399165767680, 273)] (sk_cons near10 (sk_cons near11 (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 sk_nil)))))))))) 3 177023 256024320 195 273 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 4012259398301, 5823416532019200, 285), (2, 51159647, 74247052800, 291), (2, 4272904877087, 6201262343961600, 291), (2, 15197247527, 22054702997760, 295), (2, 55408199, 80391636480, 315), (2, 18468632567, 26793713160960, 325), (2, 58594613, 85000074240, 333), (2, 6419684394893, 9312778133882880, 333), (2, 59656751, 86536220160, 339), (2, 6775157554319, 9827918523571200, 339)] (sk_cons near20 (sk_cons near21 (sk_cons near22 (sk_cons near23 (sk_cons near24 (sk_cons near25 (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 sk_nil)))))))))) 3 177023 256024320 273 339 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 177023 256024320 339 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near31 : Good 2 12333723479 17980075944960 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 12333723479 17980075944960 195 1915 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 12333723479 17980075944960 1915 3635 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 12333723479 17980075944960 3635 5355 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 12333723479 17980075944960 5355 7075 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 12333723479 17980075944960 7075 8103 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 12333723479 17980075944960 8103 9043 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 12333723479 17980075944960 9043 10031 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 12333723479 17980075944960 10031 NB (by decide +kernel) rfl (by decide)))))))))

set_option maxHeartbeats 3000000 in
private theorem near32 : Good 2 12717155297 18536160768000 201 NB :=
  (good_split (chkN_sound [] sk_nil 2 12717155297 18536160768000 201 1921 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 12717155297 18536160768000 1921 3533 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 12717155297 18536160768000 3533 4509 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 12717155297 18536160768000 4509 5473 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 12717155297 18536160768000 5473 6429 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 12717155297 18536160768000 6429 NB (by decide +kernel) rfl (by decide)))))))

set_option maxHeartbeats 3000000 in
private theorem near33 : Good 2 13484018933 19648330414080 213 NB :=
  (good_split (chkN_sound [] sk_nil 2 13484018933 19648330414080 213 1849 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 13484018933 19648330414080 1849 2813 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 13484018933 19648330414080 2813 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near34 : Good 2 14634314387 21316584883200 231 NB :=
  (good_split (chkN_sound [] sk_nil 2 14634314387 21316584883200 231 1555 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 14634314387 21316584883200 1555 NB (by decide +kernel) rfl (by decide)))

private theorem near35 : Good 2 17318337113 25209178644480 273 NB :=
  (chkN_sound [] sk_nil 2 17318337113 25209178644480 273 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 2 17701768931 25765263467520 279 NB :=
  (chkN_sound [] sk_nil 2 17701768931 25765263467520 279 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 2 5046026630183 7344304938693120 283 NB :=
  (chkN_sound [] sk_nil 2 5046026630183 7344304938693120 283 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 18085200749 26321348290560 285 NB :=
  (chkN_sound [] sk_nil 2 18085200749 26321348290560 285 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 2 18468632567 26877433113600 291 NB :=
  (chkN_sound [] sk_nil 2 18468632567 26877433113600 291 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 2 5486206357247 7983802485189120 295 NB :=
  (chkN_sound [] sk_nil 2 5486206357247 7983802485189120 295 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 2 20002359839 29101772405760 315 NB :=
  (chkN_sound [] sk_nil 2 20002359839 29101772405760 315 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 2 21152655293 30770026874880 333 NB :=
  (chkN_sound [] sk_nil 2 21152655293 30770026874880 333 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 23069814383 33550450990080 363 NB :=
  (chkN_sound [] sk_nil 2 23069814383 33550450990080 363 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 23453246201 34106535813120 369 NB :=
  (chkN_sound [] sk_nil 2 23453246201 34106535813120 369 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 2 26137268927 37999129574400 411 NB :=
  (chkN_sound [] sk_nil 2 26137268927 37999129574400 411 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 2 26904132563 39111299220480 423 NB :=
  (chkN_sound [] sk_nil 2 26904132563 39111299220480 423 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 2 29204723471 42447808158720 459 NB :=
  (chkN_sound [] sk_nil 2 29204723471 42447808158720 459 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near48 : Good 3 63905303 92680803840 21 NB :=
  (good_split (chkN_sound [(2, 12333723479, 17980075944960, 195), (2, 12717155297, 18536160768000, 201), (2, 13484018933, 19648330414080, 213), (2, 14634314387, 21316584883200, 231), (2, 17318337113, 25209178644480, 273), (2, 17701768931, 25765263467520, 279), (2, 5046026630183, 7344304938693120, 283), (2, 18085200749, 26321348290560, 285), (2, 18468632567, 26877433113600, 291), (2, 5486206357247, 7983802485189120, 295)] (sk_cons near31 (sk_cons near32 (sk_cons near33 (sk_cons near34 (sk_cons near35 (sk_cons near36 (sk_cons near37 (sk_cons near38 (sk_cons near39 (sk_cons near40 sk_nil)))))))))) 3 63905303 92680803840 21 295 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 20002359839, 29101772405760, 315), (2, 21152655293, 30770026874880, 333), (2, 23069814383, 33550450990080, 363), (2, 23453246201, 34106535813120, 369), (2, 26137268927, 37999129574400, 411), (2, 26904132563, 39111299220480, 423), (2, 29204723471, 42447808158720, 459)] (sk_cons near41 (sk_cons near42 (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 (sk_cons near47 sk_nil))))))) 3 63905303 92680803840 295 461 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 63905303 92680803840 461 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near49 : Good 2 234340746101 341623926390144 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 234340746101 341623926390144 195 1915 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 234340746101 341623926390144 1915 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near50 : Good 2 241625950643 352189614835200 201 NB :=
  (good_split (chkN_sound [] sk_nil 2 241625950643 352189614835200 201 1921 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 241625950643 352189614835200 1921 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near51 : Good 2 256196359727 373320991725312 213 NB :=
  (good_split (chkN_sound [] sk_nil 2 256196359727 373320991725312 213 1851 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 256196359727 373320991725312 1851 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near52 : Good 2 278051973353 405018057060480 231 NB :=
  (good_split (chkN_sound [] sk_nil 2 278051973353 405018057060480 231 1555 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 278051973353 405018057060480 1555 NB (by decide +kernel) rfl (by decide)))

private theorem near53 : Good 2 329048405147 478977876175872 273 NB :=
  (chkN_sound [] sk_nil 2 329048405147 478977876175872 273 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 2 336333609689 489543564620928 279 NB :=
  (chkN_sound [] sk_nil 2 336333609689 489543564620928 279 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 2 343618814231 500109253065984 285 NB :=
  (chkN_sound [] sk_nil 2 343618814231 500109253065984 285 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 350904018773 510674941511040 291 NB :=
  (chkN_sound [] sk_nil 2 350904018773 510674941511040 291 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 2 380044836941 552937695291264 315 NB :=
  (chkN_sound [] sk_nil 2 380044836941 552937695291264 315 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 2 401900450567 584634760626432 333 NB :=
  (chkN_sound [] sk_nil 2 401900450567 584634760626432 333 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 445611677819 648028891296768 369 NB :=
  (chkN_sound [] sk_nil 2 445611677819 648028891296768 369 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 2 482037700529 700857333522048 399 NB :=
  (chkN_sound [] sk_nil 2 482037700529 700857333522048 399 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 2 496608109613 721988710412160 411 NB :=
  (chkN_sound [] sk_nil 2 496608109613 721988710412160 411 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 2 511178518697 743120087302272 423 NB :=
  (chkN_sound [] sk_nil 2 511178518697 743120087302272 423 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near63 : Good 3 1214200757 1760948074176 21 NB :=
  (good_split (chkN_sound [(2, 234340746101, 341623926390144, 195), (2, 241625950643, 352189614835200, 201), (2, 256196359727, 373320991725312, 213), (2, 278051973353, 405018057060480, 231), (2, 329048405147, 478977876175872, 273), (2, 336333609689, 489543564620928, 279), (2, 343618814231, 500109253065984, 285), (2, 350904018773, 510674941511040, 291), (2, 380044836941, 552937695291264, 315), (2, 401900450567, 584634760626432, 333)] (sk_cons near49 (sk_cons near50 (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 (sk_cons near58 sk_nil)))))))))) 3 1214200757 1760948074176 21 333 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 445611677819, 648028891296768, 369), (2, 482037700529, 700857333522048, 399), (2, 496608109613, 721988710412160, 411), (2, 511178518697, 743120087302272, 423)] (sk_cons near59 (sk_cons near60 (sk_cons near61 (sk_cons near62 sk_nil)))) 3 1214200757 1760948074176 333 447 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1214200757 1760948074176 447 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near64 : Good 2 174687665999 254669285683968 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 174687665999 254669285683968 69 1789 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 174687665999 254669285683968 1789 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near65 : Good 2 190331337581 277140105009024 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 190331337581 277140105009024 75 1351 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 190331337581 277140105009024 1351 NB (by decide +kernel) rfl (by decide)))

private theorem near66 : Good 2 205975009163 299610924334080 81 NB :=
  (chkN_sound [] sk_nil 2 205975009163 299610924334080 81 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 44743508003117 64764646431365568 133 NB :=
  (chkN_sound [] sk_nil 2 44743508003117 64764646431365568 133 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 393699068147 569260756234752 153 NB :=
  (chkN_sound [] sk_nil 2 393699068147 569260756234752 153 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 409342739729 591731575559808 159 NB :=
  (chkN_sound [] sk_nil 2 409342739729 591731575559808 159 NB (by decide +kernel) rfl (by decide))

private theorem near70 : Good 2 424986411311 614202394884864 165 NB :=
  (chkN_sound [] sk_nil 2 424986411311 614202394884864 165 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 2 503204769221 726556491510144 195 NB :=
  (chkN_sound [] sk_nil 2 503204769221 726556491510144 195 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near72 : Good 3 2607278597 3745136554176 25 NB :=
  (good_split (chkN_sound [(2, 174687665999, 254669285683968, 69), (2, 190331337581, 277140105009024, 75), (2, 205975009163, 299610924334080, 81), (2, 44743508003117, 64764646431365568, 133), (2, 393699068147, 569260756234752, 153), (2, 409342739729, 591731575559808, 159), (2, 424986411311, 614202394884864, 165), (2, 503204769221, 726556491510144, 195)] (sk_cons near64 (sk_cons near65 (sk_cons near66 (sk_cons near67 (sk_cons near68 (sk_cons near69 (sk_cons near70 (sk_cons near71 sk_nil)))))))) 3 2607278597 3745136554176 25 197 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2607278597 3745136554176 197 NB (by decide +kernel) rfl (by decide)))

private theorem near73 : Good 2 17308833773 25165232069952 49 NB :=
  (chkN_sound [] sk_nil 2 17308833773 25165232069952 49 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 3863254909283 5567793658152960 81 NB :=
  (chkN_sound [] sk_nil 2 3863254909283 5567793658152960 81 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 2 53979427733 77747967755328 85 NB :=
  (chkN_sound [] sk_nil 2 53979427733 77747967755328 85 NB (by decide +kernel) rfl (by decide))

private theorem near76 : Good 2 62065763837 89321521538496 91 NB :=
  (chkN_sound [] sk_nil 2 62065763837 89321521538496 91 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 2 79930924997 114876998678208 103 NB :=
  (chkN_sound [] sk_nil 2 79930924997 114876998678208 103 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 807066491 1159585350144 105 NB :=
  (chkN_sound [] sk_nil 2 807066491 1159585350144 105 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 100052738093 143643635249088 115 NB :=
  (chkN_sound [] sk_nil 2 100052738093 143643635249088 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near80 : Good 3 7835597 11149859136 31 NB :=
  (good_split (chkN_sound [(2, 17308833773, 25165232069952, 49), (2, 3863254909283, 5567793658152960, 81), (2, 53979427733, 77747967755328, 85), (2, 62065763837, 89321521538496, 91), (2, 79930924997, 114876998678208, 103), (2, 807066491, 1159585350144, 105), (2, 100052738093, 143643635249088, 115)] (sk_cons near73 (sk_cons near74 (sk_cons near75 (sk_cons near76 (sk_cons near77 (sk_cons near78 (sk_cons near79 sk_nil))))))) 3 7835597 11149859136 31 123 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7835597 11149859136 123 NB (by decide +kernel) rfl (by decide)))

private theorem near81 : Good 2 67221907922477 96615512616226368 103 NB :=
  (chkN_sound [] sk_nil 2 67221907922477 96615512616226368 103 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 2 678742918931 975251219265024 105 NB :=
  (chkN_sound [] sk_nil 2 678742918931 975251219265024 105 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 2 84144352736213 120809244786454848 115 NB :=
  (chkN_sound [] sk_nil 2 84144352736213 120809244786454848 115 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 3 6589737077 9377415569856 31 NB :=
  (chkN_sound [(2, 67221907922477, 96615512616226368, 103), (2, 678742918931, 975251219265024, 105), (2, 84144352736213, 120809244786454848, 115)] (sk_cons near81 (sk_cons near82 (sk_cons near83 sk_nil))) 3 6589737077 9377415569856 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near85 : Good 2 10686599 15566278656 39 NB :=
  (good_split (chkN_sound [] sk_nil 2 10686599 15566278656 39 1339 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 10686599 15566278656 1339 2061 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10686599 15566278656 2061 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near86 : Good 2 14629954031 21325801758720 39 NB :=
  (good_split (chkN_sound [] sk_nil 2 14629954031 21325801758720 39 1759 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 14629954031 21325801758720 1759 3479 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 14629954031 21325801758720 3479 4935 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 14629954031 21325801758720 4935 5911 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 14629954031 21325801758720 5911 6887 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 14629954031 21325801758720 6887 7887 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 14629954031 21325801758720 7887 8863 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 14629954031 21325801758720 8863 NB (by decide +kernel) rfl (by decide)))))))))

private theorem near87 : Good 2 485518187 705807845376 43 NB :=
  (chkN_sound [] sk_nil 2 485518187 705807845376 43 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 2 816156072347 1186480192911360 43 NB :=
  (chkN_sound [] sk_nil 2 816156072347 1186480192911360 43 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 19351409 27855446016 69 NB :=
  (chkN_sound [] sk_nil 2 19351409 27855446016 69 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 2 86868475001 125070952611840 69 NB :=
  (chkN_sound [] sk_nil 2 86868475001 125070952611840 69 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 2 5820187825067 8379754234632192 69 NB :=
  (chkN_sound [] sk_nil 2 5820187825067 8379754234632192 69 NB (by decide +kernel) rfl (by decide))

private theorem near92 : Good 2 1455976907 2094483757056 73 NB :=
  (chkN_sound [] sk_nil 2 1455976907 2094483757056 73 NB (by decide +kernel) rfl (by decide))

private theorem near93 : Good 2 21084371 30313279488 75 NB :=
  (chkN_sound [] sk_nil 2 21084371 30313279488 75 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 2 112358613059 161569779671040 75 NB :=
  (chkN_sound [] sk_nil 2 112358613059 161569779671040 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near95 : Good 3 288827 409638912 33 NB :=
  (good_split (chkN_sound [(2, 10686599, 15566278656, 39), (2, 14629954031, 21325801758720, 39), (2, 485518187, 705807845376, 43), (2, 816156072347, 1186480192911360, 43), (2, 19351409, 27855446016, 69), (2, 86868475001, 125070952611840, 69), (2, 5820187825067, 8379754234632192, 69), (2, 1455976907, 2094483757056, 73), (2, 21084371, 30313279488, 75), (2, 112358613059, 161569779671040, 75)] (sk_cons near85 (sk_cons near86 (sk_cons near87 (sk_cons near88 (sk_cons near89 (sk_cons near90 (sk_cons near91 (sk_cons near92 (sk_cons near93 (sk_cons near94 sk_nil)))))))))) 3 288827 409638912 33 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 288827 409638912 75 NB (by decide +kernel) rfl (by decide)))

private theorem near96 : Good 2 466582977707 678987147251712 43 NB :=
  (chkN_sound [] sk_nil 2 466582977707 678987147251712 43 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 2 1912129764083 2747868472307712 85 NB :=
  (chkN_sound [] sk_nil 2 1912129764083 2747868472307712 85 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 2 2198574518987 3156915865718784 91 NB :=
  (chkN_sound [] sk_nil 2 2198574518987 3156915865718784 91 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 2 2831417582147 4060130341343232 103 NB :=
  (chkN_sound [] sk_nil 2 2831417582147 4060130341343232 103 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 2 28588962941 40983553867776 105 NB :=
  (chkN_sound [] sk_nil 2 28588962941 40983553867776 105 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 3 277562747 394072633344 33 NB :=
  (chkN_sound [(2, 466582977707, 678987147251712, 43), (2, 1912129764083, 2747868472307712, 85), (2, 2198574518987, 3156915865718784, 91), (2, 2831417582147, 4060130341343232, 103), (2, 28588962941, 40983553867776, 105)] (sk_cons near96 (sk_cons near97 (sk_cons near98 (sk_cons near99 (sk_cons near100 sk_nil))))) 3 277562747 394072633344 33 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 2 1737778889 2487199461504 73 NB :=
  (chkN_sound [] sk_nil 2 1737778889 2487199461504 73 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 2 9789697221689 14006080761679488 75 NB :=
  (chkN_sound [] sk_nil 2 9789697221689 14006080761679488 75 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 2 27233591 38915696640 81 NB :=
  (chkN_sound [] sk_nil 2 27233591 38915696640 81 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 2 13427222473049 19190030982169728 81 NB :=
  (chkN_sound [] sk_nil 2 13427222473049 19190030982169728 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near106 : Good 3 344729 486446208 39 NB :=
  (good_split (chkN_sound [(2, 1737778889, 2487199461504, 73), (2, 9789697221689, 14006080761679488, 75), (2, 27233591, 38915696640, 81), (2, 13427222473049, 19190030982169728, 81)] (sk_cons near102 (sk_cons near103 (sk_cons near104 (sk_cons near105 sk_nil)))) 3 344729 486446208 39 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 344729 486446208 81 NB (by decide +kernel) rfl (by decide)))

private theorem near107 : Good 3 471934001 666431304960 39 NB :=
  (chkN_sound [] sk_nil 3 471934001 666431304960 39 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 3 15661877 22056495168 43 NB :=
  (chkN_sound [] sk_nil 3 15661877 22056495168 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near109 : Good 4 9317 12801216 17 NB :=
  (good_split (chkN_sound [(3, 177023, 256024320, 21), (3, 63905303, 92680803840, 21), (3, 1214200757, 1760948074176, 21), (3, 2607278597, 3745136554176, 25), (3, 7835597, 11149859136, 31), (3, 6589737077, 9377415569856, 31), (3, 288827, 409638912, 33), (3, 277562747, 394072633344, 33), (3, 344729, 486446208, 39), (3, 471934001, 666431304960, 39)] (sk_cons near30 (sk_cons near48 (sk_cons near63 (sk_cons near72 (sk_cons near80 (sk_cons near84 (sk_cons near95 (sk_cons near101 (sk_cons near106 (sk_cons near107 sk_nil)))))))))) 4 9317 12801216 17 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 15661877, 22056495168, 43)] (sk_cons near108 sk_nil) 4 9317 12801216 39 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near110 : Good 2 247301131 360504627200 129 NB :=
  (good_split (chkN_sound [] sk_nil 2 247301131 360504627200 129 1849 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 247301131 360504627200 1849 3569 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 247301131 360504627200 3569 5289 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 247301131 360504627200 5289 6397 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 247301131 360504627200 6397 7143 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 247301131 360504627200 7143 7879 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 247301131 360504627200 7879 8615 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 247301131 360504627200 8615 9327 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 247301131 360504627200 9327 10065 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 247301131 360504627200 10065 10801 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 247301131 360504627200 10801 11535 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 247301131 360504627200 11535 NB (by decide +kernel) rfl (by decide)))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near111 : Good 2 31407243637 45786904096800 129 NB :=
  (good_split (chkN_sound [] sk_nil 2 31407243637 45786904096800 129 1849 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 31407243637 45786904096800 1849 3569 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 31407243637 45786904096800 3569 5289 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 31407243637 45786904096800 5289 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near112 : Good 2 33416808733 48704738423200 133 NB :=
  (good_split (chkN_sound [] sk_nil 2 33416808733 48704738423200 133 1853 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 33416808733 48704738423200 1853 3175 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 33416808733 48704738423200 3175 3909 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 33416808733 48704738423200 3909 4653 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 33416808733 48704738423200 4653 5389 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 33416808733 48704738423200 5389 NB (by decide +kernel) rfl (by decide)))))))

set_option maxHeartbeats 3000000 in
private theorem near113 : Good 2 266773661 388669051200 139 NB :=
  (good_split (chkN_sound [] sk_nil 2 266773661 388669051200 139 1559 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 266773661 388669051200 1559 2463 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 266773661 388669051200 2463 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near114 : Good 2 37622875213 54810785546400 141 NB :=
  (good_split (chkN_sound [] sk_nil 2 37622875213 54810785546400 141 1593 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 37622875213 54810785546400 1593 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near115 : Good 2 290140697 422466360000 151 NB :=
  (good_split (chkN_sound [] sk_nil 2 290140697 422466360000 151 1211 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 290140697 422466360000 1211 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near116 : Good 2 305718721 444997899200 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 305718721 444997899200 159 945 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 305718721 444997899200 945 NB (by decide +kernel) rfl (by decide)))

private theorem near117 : Good 2 47997839197 69867486616800 159 NB :=
  (chkN_sound [] sk_nil 2 47997839197 69867486616800 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near118 : Good 2 317402239 461896553600 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 317402239 461896553600 165 903 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 317402239 461896553600 903 NB (by decide +kernel) rfl (by decide)))

private theorem near119 : Good 2 8433060087991 12272591429152000 165 NB :=
  (chkN_sound [] sk_nil 2 8433060087991 12272591429152000 165 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 2 54306938917 79020924416800 169 NB :=
  (chkN_sound [] sk_nil 2 54306938917 79020924416800 169 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 2 336874769 490060977600 175 NB :=
  (chkN_sound [] sk_nil 2 336874769 490060977600 175 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 2 58279335037 84783365567200 175 NB :=
  (chkN_sound [] sk_nil 2 58279335037 84783365567200 175 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 63793955533 92782061983200 183 NB :=
  (chkN_sound [] sk_nil 2 63793955533 92782061983200 183 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 371925323 540756940800 193 NB :=
  (chkN_sound [] sk_nil 2 371925323 540756940800 193 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 2 375819829 546389825600 195 NB :=
  (chkN_sound [] sk_nil 2 375819829 546389825600 195 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 2 387503347 563288480000 201 NB :=
  (chkN_sound [] sk_nil 2 387503347 563288480000 201 NB (by decide +kernel) rfl (by decide))

private theorem near127 : Good 2 410870383 597085788800 213 NB :=
  (chkN_sound [] sk_nil 2 410870383 597085788800 213 NB (by decide +kernel) rfl (by decide))

private theorem near128 : Good 2 86693650813 125987917879200 213 NB :=
  (chkN_sound [] sk_nil 2 86693650813 125987917879200 213 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 2 96834944437 140689747207200 225 NB :=
  (chkN_sound [] sk_nil 2 96834944437 140689747207200 225 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 2 445920937 647781752000 231 NB :=
  (chkN_sound [] sk_nil 2 445920937 647781752000 231 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 465393467 675946176000 241 NB :=
  (chkN_sound [] sk_nil 2 465393467 675946176000 241 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 2 113098401493 164263370095200 243 NB :=
  (chkN_sound [] sk_nil 2 113098401493 164263370095200 243 NB (by decide +kernel) rfl (by decide))

private theorem near133 : Good 2 122678886253 178148431127200 253 NB :=
  (chkN_sound [] sk_nil 2 122678886253 178148431127200 253 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 2 500444021 726642139200 259 NB :=
  (chkN_sound [] sk_nil 2 500444021 726642139200 259 NB (by decide +kernel) rfl (by decide))

private theorem near135 : Good 2 128614113397 186749846216800 259 NB :=
  (chkN_sound [] sk_nil 2 128614113397 186749846216800 259 NB (by decide +kernel) rfl (by decide))

private theorem near136 : Good 2 140905174333 204561027954400 271 NB :=
  (chkN_sound [] sk_nil 2 140905174333 204561027954400 271 NB (by decide +kernel) rfl (by decide))

private theorem near137 : Good 2 527705563 766072332800 273 NB :=
  (chkN_sound [] sk_nil 2 527705563 766072332800 273 NB (by decide +kernel) rfl (by decide))

private theorem near138 : Good 2 539389081 782970987200 279 NB :=
  (chkN_sound [] sk_nil 2 539389081 782970987200 279 NB (by decide +kernel) rfl (by decide))

private theorem near139 : Good 2 547178093 794236756800 283 NB :=
  (chkN_sound [] sk_nil 2 547178093 794236756800 283 NB (by decide +kernel) rfl (by decide))

private theorem near140 : Good 2 153757044133 223183345103200 283 NB :=
  (chkN_sound [] sk_nil 2 153757044133 223183345103200 283 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 2 183526647997 266314344016800 309 NB :=
  (chkN_sound [] sk_nil 2 183526647997 266314344016800 309 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 2 605595683 878730028800 313 NB :=
  (chkN_sound [] sk_nil 2 605595683 878730028800 313 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 2 609490189 884362913600 315 NB :=
  (chkN_sound [] sk_nil 2 609490189 884362913600 315 NB (by decide +kernel) rfl (by decide))

private theorem near144 : Good 2 190770429157 276808408399200 315 NB :=
  (chkN_sound [] sk_nil 2 190770429157 276808408399200 315 NB (by decide +kernel) rfl (by decide))

private theorem near145 : Good 2 617279201 895628683200 319 NB :=
  (chkN_sound [] sk_nil 2 617279201 895628683200 319 NB (by decide +kernel) rfl (by decide))

private theorem near146 : Good 2 203154958237 294749146487200 325 NB :=
  (chkN_sound [] sk_nil 2 203154958237 294749146487200 325 NB (by decide +kernel) rfl (by decide))

private theorem near147 : Good 2 644540743 935058876800 333 NB :=
  (chkN_sound [] sk_nil 2 644540743 935058876800 333 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 2 656224261 951957531200 339 NB :=
  (chkN_sound [] sk_nil 2 656224261 951957531200 339 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 221147575957 320812504456800 339 NB :=
  (chkN_sound [] sk_nil 2 221147575957 320812504456800 339 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near150 : Good 3 1947253 2816442400 21 NB :=
  (good_split (chkN_sound [(2, 247301131, 360504627200, 129), (2, 31407243637, 45786904096800, 129), (2, 33416808733, 48704738423200, 133), (2, 266773661, 388669051200, 139), (2, 37622875213, 54810785546400, 141), (2, 290140697, 422466360000, 151), (2, 305718721, 444997899200, 159), (2, 47997839197, 69867486616800, 159), (2, 317402239, 461896553600, 165), (2, 8433060087991, 12272591429152000, 165)] (sk_cons near110 (sk_cons near111 (sk_cons near112 (sk_cons near113 (sk_cons near114 (sk_cons near115 (sk_cons near116 (sk_cons near117 (sk_cons near118 (sk_cons near119 sk_nil)))))))))) 3 1947253 2816442400 21 165 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 54306938917, 79020924416800, 169), (2, 336874769, 490060977600, 175), (2, 58279335037, 84783365567200, 175), (2, 63793955533, 92782061983200, 183), (2, 371925323, 540756940800, 193), (2, 375819829, 546389825600, 195), (2, 387503347, 563288480000, 201), (2, 410870383, 597085788800, 213), (2, 86693650813, 125987917879200, 213), (2, 96834944437, 140689747207200, 225)] (sk_cons near120 (sk_cons near121 (sk_cons near122 (sk_cons near123 (sk_cons near124 (sk_cons near125 (sk_cons near126 (sk_cons near127 (sk_cons near128 (sk_cons near129 sk_nil)))))))))) 3 1947253 2816442400 165 225 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 445920937, 647781752000, 231), (2, 465393467, 675946176000, 241), (2, 113098401493, 164263370095200, 243), (2, 122678886253, 178148431127200, 253), (2, 500444021, 726642139200, 259), (2, 128614113397, 186749846216800, 259), (2, 140905174333, 204561027954400, 271), (2, 527705563, 766072332800, 273), (2, 539389081, 782970987200, 279), (2, 547178093, 794236756800, 283), (2, 153757044133, 223183345103200, 283)] (sk_cons near130 (sk_cons near131 (sk_cons near132 (sk_cons near133 (sk_cons near134 (sk_cons near135 (sk_cons near136 (sk_cons near137 (sk_cons near138 (sk_cons near139 (sk_cons near140 sk_nil))))))))))) 3 1947253 2816442400 225 283 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 183526647997, 266314344016800, 309), (2, 605595683, 878730028800, 313), (2, 609490189, 884362913600, 315), (2, 190770429157, 276808408399200, 315), (2, 617279201, 895628683200, 319), (2, 203154958237, 294749146487200, 325), (2, 644540743, 935058876800, 333), (2, 656224261, 951957531200, 339), (2, 221147575957, 320812504456800, 339)] (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 (sk_cons near145 (sk_cons near146 (sk_cons near147 (sk_cons near148 (sk_cons near149 sk_nil))))))))) 3 1947253 2816442400 283 341 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1947253 2816442400 341 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near151 : Good 2 7140576751 10408726177680 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 7140576751 10408726177680 195 1915 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7140576751 10408726177680 1915 3635 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7140576751 10408726177680 3635 5067 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7140576751 10408726177680 5067 6019 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7140576751 10408726177680 6019 6969 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7140576751 10408726177680 6969 7945 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7140576751 10408726177680 7945 8883 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7140576751 10408726177680 8883 NB (by decide +kernel) rfl (by decide)))))))))

set_option maxHeartbeats 3000000 in
private theorem near152 : Good 2 7362563593 10730645544000 201 NB :=
  (good_split (chkN_sound [] sk_nil 2 7362563593 10730645544000 201 1921 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7362563593 10730645544000 1921 3219 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7362563593 10730645544000 3219 4171 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7362563593 10730645544000 4171 5123 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7362563593 10730645544000 5123 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near153 : Good 2 7806537277 11374484276640 213 NB :=
  (good_split (chkN_sound [] sk_nil 2 7806537277 11374484276640 213 1743 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7806537277 11374484276640 1743 2709 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7806537277 11374484276640 2709 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near154 : Good 2 8472497803 12340242375600 231 NB :=
  (good_split (chkN_sound [] sk_nil 2 8472497803 12340242375600 231 1519 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8472497803 12340242375600 1519 NB (by decide +kernel) rfl (by decide)))

private theorem near155 : Good 2 2443668154543 3557584570430040 259 NB :=
  (chkN_sound [] sk_nil 2 2443668154543 3557584570430040 259 NB (by decide +kernel) rfl (by decide))

private theorem near156 : Good 2 2677198312327 3896887582531320 271 NB :=
  (chkN_sound [] sk_nil 2 2677198312327 3896887582531320 271 NB (by decide +kernel) rfl (by decide))

private theorem near157 : Good 2 10026405697 14593677939840 273 NB :=
  (chkN_sound [] sk_nil 2 10026405697 14593677939840 273 NB (by decide +kernel) rfl (by decide))

private theorem near158 : Good 2 10248392539 14915597306160 279 NB :=
  (chkN_sound [] sk_nil 2 10248392539 14915597306160 279 NB (by decide +kernel) rfl (by decide))

private theorem near159 : Good 2 2921383838527 4251642724215960 283 NB :=
  (chkN_sound [] sk_nil 2 2921383838527 4251642724215960 283 NB (by decide +kernel) rfl (by decide))

private theorem near160 : Good 2 10470379381 15237516672480 285 NB :=
  (chkN_sound [] sk_nil 2 10470379381 15237516672480 285 NB (by decide +kernel) rfl (by decide))

private theorem near161 : Good 2 10692366223 15559436038800 291 NB :=
  (chkN_sound [] sk_nil 2 10692366223 15559436038800 291 NB (by decide +kernel) rfl (by decide))

private theorem near162 : Good 2 11580313591 16847113504080 315 NB :=
  (chkN_sound [] sk_nil 2 11580313591 16847113504080 315 NB (by decide +kernel) rfl (by decide))

private theorem near163 : Good 2 12246274117 17812871603040 333 NB :=
  (chkN_sound [] sk_nil 2 12246274117 17812871603040 333 NB (by decide +kernel) rfl (by decide))

private theorem near164 : Good 2 12468260959 18134790969360 339 NB :=
  (chkN_sound [] sk_nil 2 12468260959 18134790969360 339 NB (by decide +kernel) rfl (by decide))

private theorem near165 : Good 2 13578195169 19744387800960 369 NB :=
  (chkN_sound [] sk_nil 2 13578195169 19744387800960 369 NB (by decide +kernel) rfl (by decide))

private theorem near166 : Good 2 5427171311023 7890941160463560 385 NB :=
  (chkN_sound [] sk_nil 2 5427171311023 7890941160463560 385 NB (by decide +kernel) rfl (by decide))

private theorem near167 : Good 2 16907997799 24573178295760 459 NB :=
  (chkN_sound [] sk_nil 2 16907997799 24573178295760 459 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 2 17129984641 24895097662080 465 NB :=
  (chkN_sound [] sk_nil 2 17129984641 24895097662080 465 NB (by decide +kernel) rfl (by decide))

private theorem near169 : Good 2 18017932009 26182775127360 489 NB :=
  (chkN_sound [] sk_nil 2 18017932009 26182775127360 489 NB (by decide +kernel) rfl (by decide))

private theorem near170 : Good 2 18461905693 26826613860000 501 NB :=
  (chkN_sound [] sk_nil 2 18461905693 26826613860000 501 NB (by decide +kernel) rfl (by decide))

private theorem near171 : Good 2 19349853061 28114291325280 525 NB :=
  (chkN_sound [] sk_nil 2 19349853061 28114291325280 525 NB (by decide +kernel) rfl (by decide))

private theorem near172 : Good 2 19571839903 28436210691600 531 NB :=
  (chkN_sound [] sk_nil 2 19571839903 28436210691600 531 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near173 : Good 3 36997807 53653227720 21 NB :=
  (good_split (chkN_sound [(2, 7140576751, 10408726177680, 195), (2, 7362563593, 10730645544000, 201), (2, 7806537277, 11374484276640, 213), (2, 8472497803, 12340242375600, 231), (2, 2443668154543, 3557584570430040, 259), (2, 2677198312327, 3896887582531320, 271), (2, 10026405697, 14593677939840, 273), (2, 10248392539, 14915597306160, 279), (2, 2921383838527, 4251642724215960, 283), (2, 10470379381, 15237516672480, 285)] (sk_cons near151 (sk_cons near152 (sk_cons near153 (sk_cons near154 (sk_cons near155 (sk_cons near156 (sk_cons near157 (sk_cons near158 (sk_cons near159 (sk_cons near160 sk_nil)))))))))) 3 36997807 53653227720 21 285 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 10692366223, 15559436038800, 291), (2, 11580313591, 16847113504080, 315), (2, 12246274117, 17812871603040, 333), (2, 12468260959, 18134790969360, 339), (2, 13578195169, 19744387800960, 369), (2, 5427171311023, 7890941160463560, 385)] (sk_cons near161 (sk_cons near162 (sk_cons near163 (sk_cons near164 (sk_cons near165 (sk_cons near166 sk_nil)))))) 3 36997807 53653227720 285 391 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 16907997799, 24573178295760, 459), (2, 17129984641, 24895097662080, 465), (2, 18017932009, 26182775127360, 489), (2, 18461905693, 26826613860000, 501), (2, 19349853061, 28114291325280, 525), (2, 19571839903, 28436210691600, 531)] (sk_cons near167 (sk_cons near168 (sk_cons near169 (sk_cons near170 (sk_cons near171 (sk_cons near172 sk_nil)))))) 3 36997807 53653227720 391 537 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 36997807 53653227720 537 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near174 : Good 2 134265041603 195754012569600 193 NB :=
  (good_split (chkN_sound [] sk_nil 2 134265041603 195754012569600 193 1913 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 134265041603 195754012569600 1913 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near175 : Good 2 135670958269 197793116867200 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 135670958269 197793116867200 195 1915 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 135670958269 197793116867200 1915 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near176 : Good 2 139888708267 203910429760000 201 NB :=
  (good_split (chkN_sound [] sk_nil 2 139888708267 203910429760000 201 1921 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 139888708267 203910429760000 1921 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near177 : Good 2 148324208263 216145055545600 213 NB :=
  (good_split (chkN_sound [] sk_nil 2 148324208263 216145055545600 213 1933 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 148324208263 216145055545600 1933 2681 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 148324208263 216145055545600 2681 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near178 : Good 2 160977458257 234496994224000 231 NB :=
  (good_split (chkN_sound [] sk_nil 2 160977458257 234496994224000 231 1501 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 160977458257 234496994224000 1501 2249 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 160977458257 234496994224000 2249 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near179 : Good 2 168007041587 244692515712000 241 NB :=
  (good_split (chkN_sound [] sk_nil 2 168007041587 244692515712000 241 1503 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 168007041587 244692515712000 1503 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near180 : Good 2 180660291581 263044454390400 259 NB :=
  (good_split (chkN_sound [] sk_nil 2 180660291581 263044454390400 259 1439 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 180660291581 263044454390400 1439 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near181 : Good 2 190501708243 277318184473600 273 NB :=
  (good_split (chkN_sound [] sk_nil 2 190501708243 277318184473600 273 1237 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 190501708243 277318184473600 1237 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near182 : Good 2 194719458241 283435497366400 279 NB :=
  (good_split (chkN_sound [] sk_nil 2 194719458241 283435497366400 279 1195 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 194719458241 283435497366400 1195 NB (by decide +kernel) rfl (by decide)))

private theorem near183 : Good 2 197531291573 287513705961600 283 NB :=
  (chkN_sound [] sk_nil 2 197531291573 287513705961600 283 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 2 198937208239 289552810259200 285 NB :=
  (chkN_sound [] sk_nil 2 198937208239 289552810259200 285 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 2 203154958237 295670123152000 291 NB :=
  (chkN_sound [] sk_nil 2 203154958237 295670123152000 291 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 2 218620041563 318100270425600 313 NB :=
  (chkN_sound [] sk_nil 2 218620041563 318100270425600 313 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 2 220025958229 320139374723200 315 NB :=
  (chkN_sound [] sk_nil 2 220025958229 320139374723200 315 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 2 222837791561 324217583318400 319 NB :=
  (chkN_sound [] sk_nil 2 222837791561 324217583318400 319 NB (by decide +kernel) rfl (by decide))

private theorem near189 : Good 2 232679208223 338491313401600 333 NB :=
  (chkN_sound [] sk_nil 2 232679208223 338491313401600 333 NB (by decide +kernel) rfl (by decide))

private theorem near190 : Good 2 236896958221 344608626294400 339 NB :=
  (chkN_sound [] sk_nil 2 236896958221 344608626294400 339 NB (by decide +kernel) rfl (by decide))

private theorem near191 : Good 2 253767958213 369077877865600 363 NB :=
  (chkN_sound [] sk_nil 2 253767958213 369077877865600 363 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 2 257985708211 375195190758400 369 NB :=
  (chkN_sound [] sk_nil 2 257985708211 375195190758400 369 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 2 279074458201 405781755222400 399 NB :=
  (chkN_sound [] sk_nil 2 279074458201 405781755222400 399 NB (by decide +kernel) rfl (by decide))

private theorem near194 : Good 2 281886291533 409859963817600 403 NB :=
  (chkN_sound [] sk_nil 2 281886291533 409859963817600 403 NB (by decide +kernel) rfl (by decide))

private theorem near195 : Good 2 287509958197 418016381008000 411 NB :=
  (chkN_sound [] sk_nil 2 287509958197 418016381008000 411 NB (by decide +kernel) rfl (by decide))

private theorem near196 : Good 2 295945458193 430251006793600 423 NB :=
  (chkN_sound [] sk_nil 2 295945458193 430251006793600 423 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 2 307192791521 446563841174400 439 NB :=
  (chkN_sound [] sk_nil 2 307192791521 446563841174400 439 NB (by decide +kernel) rfl (by decide))

private theorem near198 : Good 2 311410541519 452681154067200 445 NB :=
  (chkN_sound [] sk_nil 2 311410541519 452681154067200 445 NB (by decide +kernel) rfl (by decide))

private theorem near199 : Good 2 321251958181 466954884150400 459 NB :=
  (chkN_sound [] sk_nil 2 321251958181 466954884150400 459 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 2 325469708179 473072197043200 465 NB :=
  (chkN_sound [] sk_nil 2 325469708179 473072197043200 465 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 2 336717041507 489385031424000 481 NB :=
  (chkN_sound [] sk_nil 2 336717041507 489385031424000 481 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 2 342340708171 497541448614400 489 NB :=
  (chkN_sound [] sk_nil 2 342340708171 497541448614400 489 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near203 : Good 3 702958333 1019552148800 21 NB :=
  (good_split (chkN_sound [(2, 134265041603, 195754012569600, 193), (2, 135670958269, 197793116867200, 195), (2, 139888708267, 203910429760000, 201), (2, 148324208263, 216145055545600, 213), (2, 160977458257, 234496994224000, 231), (2, 168007041587, 244692515712000, 241), (2, 180660291581, 263044454390400, 259), (2, 190501708243, 277318184473600, 273), (2, 194719458241, 283435497366400, 279), (2, 197531291573, 287513705961600, 283)] (sk_cons near174 (sk_cons near175 (sk_cons near176 (sk_cons near177 (sk_cons near178 (sk_cons near179 (sk_cons near180 (sk_cons near181 (sk_cons near182 (sk_cons near183 sk_nil)))))))))) 3 702958333 1019552148800 21 283 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 198937208239, 289552810259200, 285), (2, 203154958237, 295670123152000, 291), (2, 218620041563, 318100270425600, 313), (2, 220025958229, 320139374723200, 315), (2, 222837791561, 324217583318400, 319), (2, 232679208223, 338491313401600, 333), (2, 236896958221, 344608626294400, 339), (2, 253767958213, 369077877865600, 363), (2, 257985708211, 375195190758400, 369)] (sk_cons near184 (sk_cons near185 (sk_cons near186 (sk_cons near187 (sk_cons near188 (sk_cons near189 (sk_cons near190 (sk_cons near191 (sk_cons near192 sk_nil))))))))) 3 702958333 1019552148800 283 371 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 279074458201, 405781755222400, 399), (2, 281886291533, 409859963817600, 403), (2, 287509958197, 418016381008000, 411), (2, 295945458193, 430251006793600, 423), (2, 307192791521, 446563841174400, 439), (2, 311410541519, 452681154067200, 445), (2, 321251958181, 466954884150400, 459), (2, 325469708179, 473072197043200, 465), (2, 336717041507, 489385031424000, 481), (2, 342340708171, 497541448614400, 489)] (sk_cons near193 (sk_cons near194 (sk_cons near195 (sk_cons near196 (sk_cons near197 (sk_cons near198 (sk_cons near199 (sk_cons near200 (sk_cons near201 (sk_cons near202 sk_nil)))))))))) 3 702958333 1019552148800 371 489 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 702958333 1019552148800 489 NB (by decide +kernel) rfl (by decide)))))

private theorem near204 : Good 2 2657885457073 3874326329864000 201 NB :=
  (chkN_sound [] sk_nil 2 2657885457073 3874326329864000 201 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 2 2818159956997 4106785909655840 213 NB :=
  (chkN_sound [] sk_nil 2 2818159956997 4106785909655840 213 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 2 3058571706883 4455475279343600 231 NB :=
  (chkN_sound [] sk_nil 2 3058571706883 4455475279343600 231 NB (by decide +kernel) rfl (by decide))

private theorem near207 : Good 2 3779806956541 5501543388406880 285 NB :=
  (chkN_sound [] sk_nil 2 3779806956541 5501543388406880 285 NB (by decide +kernel) rfl (by decide))

private theorem near208 : Good 2 3859944206503 5617773178302800 291 NB :=
  (chkN_sound [] sk_nil 2 3859944206503 5617773178302800 291 NB (by decide +kernel) rfl (by decide))

private theorem near209 : Good 2 4153780789697 6043949074587840 313 NB :=
  (chkN_sound [] sk_nil 2 4153780789697 6043949074587840 313 NB (by decide +kernel) rfl (by decide))

private theorem near210 : Good 2 4180493206351 6082692337886480 315 NB :=
  (chkN_sound [] sk_nil 2 4180493206351 6082692337886480 315 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 2 4233918039659 6160178864483760 319 NB :=
  (chkN_sound [] sk_nil 2 4233918039659 6160178864483760 319 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 2 4420904956237 6431381707574240 333 NB :=
  (chkN_sound [] sk_nil 2 4420904956237 6431381707574240 333 NB (by decide +kernel) rfl (by decide))

private theorem near213 : Good 2 4501042206199 6547611497470160 339 NB :=
  (chkN_sound [] sk_nil 2 4501042206199 6547611497470160 339 NB (by decide +kernel) rfl (by decide))

private theorem near214 : Good 2 4634604289469 6741327813963360 349 NB :=
  (chkN_sound [] sk_nil 2 4634604289469 6741327813963360 349 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 2 4714741539431 6857557603859280 355 NB :=
  (chkN_sound [] sk_nil 2 4714741539431 6857557603859280 355 NB (by decide +kernel) rfl (by decide))

private theorem near216 : Good 2 4821591206047 7012530657053840 363 NB :=
  (chkN_sound [] sk_nil 2 4821591206047 7012530657053840 363 NB (by decide +kernel) rfl (by decide))

private theorem near217 : Good 2 5916800288861 8601004452298080 445 NB :=
  (chkN_sound [] sk_nil 2 5916800288861 8601004452298080 445 NB (by decide +kernel) rfl (by decide))

private theorem near218 : Good 2 6183924455401 8988437085284480 465 NB :=
  (chkN_sound [] sk_nil 2 6183924455401 8988437085284480 465 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near219 : Good 3 13356208327 19371631649320 21 NB :=
  (good_split (chkN_sound [(2, 2657885457073, 3874326329864000, 201), (2, 2818159956997, 4106785909655840, 213), (2, 3058571706883, 4455475279343600, 231)] (sk_cons near204 (sk_cons near205 (sk_cons near206 sk_nil))) 3 13356208327 19371631649320 21 247 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 3779806956541, 5501543388406880, 285), (2, 3859944206503, 5617773178302800, 291), (2, 4153780789697, 6043949074587840, 313), (2, 4180493206351, 6082692337886480, 315), (2, 4233918039659, 6160178864483760, 319), (2, 4420904956237, 6431381707574240, 333), (2, 4501042206199, 6547611497470160, 339), (2, 4634604289469, 6741327813963360, 349), (2, 4714741539431, 6857557603859280, 355), (2, 4821591206047, 7012530657053840, 363)] (sk_cons near207 (sk_cons near208 (sk_cons near209 (sk_cons near210 (sk_cons near211 (sk_cons near212 (sk_cons near213 (sk_cons near214 (sk_cons near215 (sk_cons near216 sk_nil)))))))))) 3 13356208327 19371631649320 247 363 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 5916800288861, 8601004452298080, 445), (2, 6183924455401, 8988437085284480, 465)] (sk_cons near217 (sk_cons near218 sk_nil)) 3 13356208327 19371631649320 363 467 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 13356208327 19371631649320 467 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near220 : Good 2 143789261 209543314560 63 NB :=
  (good_split (chkN_sound [] sk_nil 2 143789261 209543314560 63 1783 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 143789261 209543314560 1783 2867 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 143789261 209543314560 2867 3843 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 143789261 209543314560 3843 NB (by decide +kernel) rfl (by decide)))))

private theorem near221 : Good 2 535039840181 779920216792320 63 NB :=
  (chkN_sound [] sk_nil 2 535039840181 779920216792320 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near222 : Good 2 157932467 229821699840 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 157932467 229821699840 69 1033 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 157932467 229821699840 1033 NB (by decide +kernel) rfl (by decide)))

private theorem near223 : Good 2 708958844363 1031899432281600 69 NB :=
  (chkN_sound [] sk_nil 2 708958844363 1031899432281600 69 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 2 11882650241 17280563989440 73 NB :=
  (chkN_sound [] sk_nil 2 11882650241 17280563989440 73 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 2 172075673 250100085120 75 NB :=
  (chkN_sound [] sk_nil 2 172075673 250100085120 75 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 2 916991261417 1333033453689600 75 NB :=
  (chkN_sound [] sk_nil 2 916991261417 1333033453689600 75 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 2 1162192023839 1687702412236800 81 NB :=
  (chkN_sound [] sk_nil 2 1162192023839 1687702412236800 81 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 2 16238757689 23566863426240 85 NB :=
  (chkN_sound [] sk_nil 2 16238757689 23566863426240 85 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 2 18671389121 27075024079680 91 NB :=
  (chkN_sound [] sk_nil 2 18671389121 27075024079680 91 NB (by decide +kernel) rfl (by decide))

private theorem near230 : Good 2 299364527 432605552640 129 NB :=
  (chkN_sound [] sk_nil 2 299364527 432605552640 129 NB (by decide +kernel) rfl (by decide))

private theorem near231 : Good 2 40451926361 58445686107840 133 NB :=
  (chkN_sound [] sk_nil 2 40451926361 58445686107840 133 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near232 : Good 3 2357201 3379730880 25 NB :=
  (good_split (chkN_sound [(2, 143789261, 209543314560, 63), (2, 535039840181, 779920216792320, 63), (2, 157932467, 229821699840, 69), (2, 708958844363, 1031899432281600, 69), (2, 11882650241, 17280563989440, 73), (2, 172075673, 250100085120, 75), (2, 916991261417, 1333033453689600, 75), (2, 1162192023839, 1687702412236800, 81), (2, 16238757689, 23566863426240, 85), (2, 18671389121, 27075024079680, 91)] (sk_cons near220 (sk_cons near221 (sk_cons near222 (sk_cons near223 (sk_cons near224 (sk_cons near225 (sk_cons near226 (sk_cons near227 (sk_cons near228 (sk_cons near229 sk_nil)))))))))) 3 2357201 3379730880 25 91 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 299364527, 432605552640, 129), (2, 40451926361, 58445686107840, 133)] (sk_cons near230 (sk_cons near231 sk_nil)) 3 2357201 3379730880 91 143 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2357201 3379730880 143 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near233 : Good 2 83546275043 121805500915200 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 83546275043 121805500915200 69 1789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 83546275043 121805500915200 1789 3509 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 83546275043 121805500915200 3509 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near234 : Good 2 91028031017 132553045113600 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 91028031017 132553045113600 75 1375 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 91028031017 132553045113600 1375 NB (by decide +kernel) rfl (by decide)))

private theorem near235 : Good 2 98509786991 143300589312000 81 NB :=
  (chkN_sound [] sk_nil 2 98509786991 143300589312000 81 NB (by decide +kernel) rfl (by decide))

private theorem near236 : Good 2 128436810887 186290766105600 105 NB :=
  (chkN_sound [] sk_nil 2 128436810887 186290766105600 105 NB (by decide +kernel) rfl (by decide))

private theorem near237 : Good 2 15922423672001 23076768651331200 115 NB :=
  (chkN_sound [] sk_nil 2 15922423672001 23076768651331200 115 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 2 158363834783 229280942899200 129 NB :=
  (chkN_sound [] sk_nil 2 158363834783 229280942899200 129 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 2 188290858679 272271119692800 153 NB :=
  (chkN_sound [] sk_nil 2 188290858679 272271119692800 153 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 2 195772614653 283018663891200 159 NB :=
  (chkN_sound [] sk_nil 2 195772614653 283018663891200 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near241 : Good 3 1246959329 1791257366400 25 NB :=
  (good_split (chkN_sound [(2, 83546275043, 121805500915200, 69), (2, 91028031017, 132553045113600, 75), (2, 98509786991, 143300589312000, 81), (2, 128436810887, 186290766105600, 105), (2, 15922423672001, 23076768651331200, 115), (2, 158363834783, 229280942899200, 129), (2, 188290858679, 272271119692800, 153), (2, 195772614653, 283018663891200, 159)] (sk_cons near233 (sk_cons near234 (sk_cons near235 (sk_cons near236 (sk_cons near237 (sk_cons near238 (sk_cons near239 (sk_cons near240 sk_nil)))))))) 3 1246959329 1791257366400 25 163 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1246959329 1791257366400 163 NB (by decide +kernel) rfl (by decide)))

private theorem near242 : Good 2 2265725100793 3295924819945600 81 NB :=
  (chkN_sound [] sk_nil 2 2265725100793 3295924819945600 81 NB (by decide +kernel) rfl (by decide))

private theorem near243 : Good 2 2896686521267 4202304145430640 103 NB :=
  (chkN_sound [] sk_nil 2 2896686521267 4202304145430640 103 NB (by decide +kernel) rfl (by decide))

private theorem near244 : Good 2 2954046650401 4284702265929280 105 NB :=
  (chkN_sound [] sk_nil 2 2954046650401 4284702265929280 105 NB (by decide +kernel) rfl (by decide))

private theorem near245 : Good 2 3240847296071 4696692868422480 115 NB :=
  (chkN_sound [] sk_nil 2 3240847296071 4696692868422480 115 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 2 3642368200009 5273479711912960 129 NB :=
  (chkN_sound [] sk_nil 2 3642368200009 5273479711912960 129 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 2 4273329620483 6179859037398000 151 NB :=
  (chkN_sound [] sk_nil 2 4273329620483 6179859037398000 151 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 2 4330689749617 6262257157896640 153 NB :=
  (chkN_sound [] sk_nil 2 4330689749617 6262257157896640 153 NB (by decide +kernel) rfl (by decide))

private theorem near249 : Good 2 4502770137019 6509451519392560 159 NB :=
  (chkN_sound [] sk_nil 2 4502770137019 6509451519392560 159 NB (by decide +kernel) rfl (by decide))

private theorem near250 : Good 2 4674850524421 6756645880888480 165 NB :=
  (chkN_sound [] sk_nil 2 4674850524421 6756645880888480 165 NB (by decide +kernel) rfl (by decide))

private theorem near251 : Good 2 4961651170091 7168636483381680 175 NB :=
  (chkN_sound [] sk_nil 2 4961651170091 7168636483381680 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near252 : Good 3 28680064567 41199060249320 25 NB :=
  (good_split (chkN_sound [(2, 2265725100793, 3295924819945600, 81), (2, 2896686521267, 4202304145430640, 103), (2, 2954046650401, 4284702265929280, 105), (2, 3240847296071, 4696692868422480, 115), (2, 3642368200009, 5273479711912960, 129), (2, 4273329620483, 6179859037398000, 151), (2, 4330689749617, 6262257157896640, 153), (2, 4502770137019, 6509451519392560, 159), (2, 4674850524421, 6756645880888480, 165), (2, 4961651170091, 7168636483381680, 175)] (sk_cons near242 (sk_cons near243 (sk_cons near244 (sk_cons near245 (sk_cons near246 (sk_cons near247 (sk_cons near248 (sk_cons near249 (sk_cons near250 (sk_cons near251 sk_nil)))))))))) 3 28680064567 41199060249320 25 175 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 28680064567 41199060249320 175 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near253 : Good 2 4996138763 7279095382800 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 4996138763 7279095382800 43 1581 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4996138763 7279095382800 1581 2541 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4996138763 7279095382800 2541 NB (by decide +kernel) rfl (by decide))))

private theorem near254 : Good 2 10345960163 14959533807600 61 NB :=
  (chkN_sound [] sk_nil 2 10345960163 14959533807600 61 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 2 181299503 261929143200 63 NB :=
  (chkN_sound [] sk_nil 2 181299503 261929143200 63 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 2 674615450663 974900270990400 63 NB :=
  (chkN_sound [] sk_nil 2 674615450663 974900270990400 63 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 2 41151542490443 59468920755078000 63 NB :=
  (chkN_sound [] sk_nil 2 41151542490443 59468920755078000 63 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 2 199132241 287277124800 69 NB :=
  (chkN_sound [] sk_nil 2 199132241 287277124800 69 NB (by decide +kernel) rfl (by decide))

private theorem near259 : Good 2 893904629849 1289874290352000 69 NB :=
  (chkN_sound [] sk_nil 2 893904629849 1289874290352000 69 NB (by decide +kernel) rfl (by decide))

private theorem near260 : Good 2 14982472043 21600704986800 73 NB :=
  (chkN_sound [] sk_nil 2 14982472043 21600704986800 73 NB (by decide +kernel) rfl (by decide))

private theorem near261 : Good 2 216964979 312625106400 75 NB :=
  (chkN_sound [] sk_nil 2 216964979 312625106400 75 NB (by decide +kernel) rfl (by decide))

private theorem near262 : Good 2 1156206373091 1666291817112000 75 NB :=
  (chkN_sound [] sk_nil 2 1156206373091 1666291817112000 75 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 2 84403065235643 121639306873839600 75 NB :=
  (chkN_sound [] sk_nil 2 84403065235643 121639306873839600 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near264 : Good 3 2972123 4224663600 31 NB :=
  (good_split (chkN_sound [(2, 4996138763, 7279095382800, 43), (2, 10345960163, 14959533807600, 61), (2, 181299503, 261929143200, 63), (2, 674615450663, 974900270990400, 63), (2, 41151542490443, 59468920755078000, 63), (2, 199132241, 287277124800, 69), (2, 893904629849, 1289874290352000, 69), (2, 14982472043, 21600704986800, 73), (2, 216964979, 312625106400, 75), (2, 1156206373091, 1666291817112000, 75), (2, 84403065235643, 121639306873839600, 75)] (sk_cons near253 (sk_cons near254 (sk_cons near255 (sk_cons near256 (sk_cons near257 (sk_cons near258 (sk_cons near259 (sk_cons near260 (sk_cons near261 (sk_cons near262 (sk_cons near263 sk_nil))))))))))) 3 2972123 4224663600 31 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2972123 4224663600 75 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near265 : Good 2 159368207383 232187933922360 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 159368207383 232187933922360 45 1573 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 159368207383 232187933922360 1573 2537 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 159368207383 232187933922360 2537 NB (by decide +kernel) rfl (by decide))))

private theorem near266 : Good 2 4051003649 5887491192960 49 NB :=
  (chkN_sound [] sk_nil 2 4051003649 5887491192960 49 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 2 190397171503 276834742135640 49 NB :=
  (chkN_sound [] sk_nil 2 190397171503 276834742135640 49 NB (by decide +kernel) rfl (by decide))

private theorem near268 : Good 2 5257685587 7604676124240 63 NB :=
  (chkN_sound [] sk_nil 2 5257685587 7604676124240 63 NB (by decide +kernel) rfl (by decide))

private theorem near269 : Good 2 320718820807 464007899645160 63 NB :=
  (chkN_sound [] sk_nil 2 320718820807 464007899645160 63 NB (by decide +kernel) rfl (by decide))

private theorem near270 : Good 2 19563848069227 28304604534421280 63 NB :=
  (chkN_sound [] sk_nil 2 19563848069227 28304604534421280 63 NB (by decide +kernel) rfl (by decide))

private theorem near271 : Good 2 434491689247 627140468116760 73 NB :=
  (chkN_sound [] sk_nil 2 434491689247 627140468116760 73 NB (by decide +kernel) rfl (by decide))

private theorem near272 : Good 2 6291984391 9076548922480 75 NB :=
  (chkN_sound [] sk_nil 2 6291984391 9076548922480 75 NB (by decide +kernel) rfl (by decide))

private theorem near273 : Good 2 459314860543 662710727407560 75 NB :=
  (chkN_sound [] sk_nil 2 459314860543 662710727407560 75 NB (by decide +kernel) rfl (by decide))

private theorem near274 : Good 2 33529984819639 48378005756818400 75 NB :=
  (chkN_sound [] sk_nil 2 33529984819639 48378005756818400 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near275 : Good 3 86191567 122656066520 31 NB :=
  (good_split (chkN_sound [(2, 159368207383, 232187933922360, 45), (2, 4051003649, 5887491192960, 49), (2, 190397171503, 276834742135640, 49), (2, 5257685587, 7604676124240, 63), (2, 320718820807, 464007899645160, 63), (2, 19563848069227, 28304604534421280, 63), (2, 434491689247, 627140468116760, 73), (2, 6291984391, 9076548922480, 75), (2, 459314860543, 662710727407560, 75), (2, 33529984819639, 48378005756818400, 75)] (sk_cons near265 (sk_cons near266 (sk_cons near267 (sk_cons near268 (sk_cons near269 (sk_cons near270 (sk_cons near271 (sk_cons near272 (sk_cons near273 (sk_cons near274 sk_nil)))))))))) 3 86191567 122656066520 31 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 86191567 122656066520 75 NB (by decide +kernel) rfl (by decide)))

private theorem near276 : Good 2 12600258988163 18187793598885600 73 NB :=
  (chkN_sound [] sk_nil 2 12600258988163 18187793598885600 73 NB (by decide +kernel) rfl (by decide))

private theorem near277 : Good 2 182467547339 263230339588800 75 NB :=
  (chkN_sound [] sk_nil 2 182467547339 263230339588800 75 NB (by decide +kernel) rfl (by decide))

private theorem near278 : Good 2 197464879997 284573340096000 81 NB :=
  (chkN_sound [] sk_nil 2 197464879997 284573340096000 81 NB (by decide +kernel) rfl (by decide))

private theorem near279 : Good 2 19798978664003 28496462843863200 91 NB :=
  (chkN_sound [] sk_nil 2 19798978664003 28496462843863200 91 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 2 25497965074043 36649489037613600 103 NB :=
  (chkN_sound [] sk_nil 2 25497965074043 36649489037613600 103 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 2 257454210629 369945342124800 105 NB :=
  (chkN_sound [] sk_nil 2 257454210629 369945342124800 105 NB (by decide +kernel) rfl (by decide))

private theorem near282 : Good 2 31916823451667 45826979255709600 115 NB :=
  (chkN_sound [] sk_nil 2 31916823451667 45826979255709600 115 NB (by decide +kernel) rfl (by decide))

private theorem near283 : Good 3 2499555443 3557166751200 31 NB :=
  (chkN_sound [(2, 12600258988163, 18187793598885600, 73), (2, 182467547339, 263230339588800, 75), (2, 197464879997, 284573340096000, 81), (2, 19798978664003, 28496462843863200, 91), (2, 25497965074043, 36649489037613600, 103), (2, 257454210629, 369945342124800, 105), (2, 31916823451667, 45826979255709600, 115)] (sk_cons near276 (sk_cons near277 (sk_cons near278 (sk_cons near279 (sk_cons near280 (sk_cons near281 (sk_cons near282 sk_nil))))))) 3 2499555443 3557166751200 31 NB (by decide +kernel) rfl (by decide))

private theorem near284 : Good 2 4856636225749 7014742409270560 69 NB :=
  (chkN_sound [] sk_nil 2 4856636225749 7014742409270560 69 NB (by decide +kernel) rfl (by decide))

private theorem near285 : Good 2 5291558872831 7633690268912080 75 NB :=
  (chkN_sound [] sk_nil 2 5291558872831 7633690268912080 75 NB (by decide +kernel) rfl (by decide))

private theorem near286 : Good 2 5726481519913 8252638128553600 81 NB :=
  (chkN_sound [] sk_nil 2 5726481519913 8252638128553600 81 NB (by decide +kernel) rfl (by decide))

private theorem near287 : Good 2 7321197892547 10522113613905840 103 NB :=
  (chkN_sound [] sk_nil 2 7321197892547 10522113613905840 103 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 2 7466172108241 10728429567119680 105 NB :=
  (chkN_sound [] sk_nil 2 7466172108241 10728429567119680 105 NB (by decide +kernel) rfl (by decide))

private theorem near289 : Good 2 8191043186711 11760009333188880 115 NB :=
  (chkN_sound [] sk_nil 2 8191043186711 11760009333188880 115 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 3 72487107847 103157976606920 31 NB :=
  (chkN_sound [(2, 4856636225749, 7014742409270560, 69), (2, 5291558872831, 7633690268912080, 75), (2, 5726481519913, 8252638128553600, 81), (2, 7321197892547, 10522113613905840, 103), (2, 7466172108241, 10728429567119680, 105), (2, 8191043186711, 11760009333188880, 115)] (sk_cons near284 (sk_cons near285 (sk_cons near286 (sk_cons near287 (sk_cons near288 (sk_cons near289 sk_nil)))))) 3 72487107847 103157976606920 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near291 : Good 2 117552589 171239697920 39 NB :=
  (good_split (chkN_sound [] sk_nil 2 117552589 171239697920 39 1293 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 117552589 171239697920 1293 1771 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 117552589 171239697920 1771 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near292 : Good 2 160929494341 234598386150400 39 NB :=
  (good_split (chkN_sound [] sk_nil 2 160929494341 234598386150400 39 1759 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 160929494341 234598386150400 1759 NB (by decide +kernel) rfl (by decide)))

private theorem near293 : Good 2 5340700057 7764368408320 43 NB :=
  (chkN_sound [] sk_nil 2 5340700057 7764368408320 43 NB (by decide +kernel) rfl (by decide))

private theorem near294 : Good 2 149323559 216302776320 49 NB :=
  (chkN_sound [] sk_nil 2 149323559 216302776320 49 NB (by decide +kernel) rfl (by decide))

private theorem near295 : Good 2 7018207273 10170736794880 49 NB :=
  (chkN_sound [] sk_nil 2 7018207273 10170736794880 49 NB (by decide +kernel) rfl (by decide))

private theorem near296 : Good 2 329855741831 478029135667200 49 NB :=
  (chkN_sound [] sk_nil 2 329855741831 478029135667200 49 NB (by decide +kernel) rfl (by decide))

private theorem near297 : Good 2 212865499 306428933120 69 NB :=
  (chkN_sound [] sk_nil 2 212865499 306428933120 69 NB (by decide +kernel) rfl (by decide))

private theorem near298 : Good 2 64022066075737 92183020456797440 69 NB :=
  (chkN_sound [] sk_nil 2 64022066075737 92183020456797440 69 NB (by decide +kernel) rfl (by decide))

private theorem near299 : Good 2 16015745977 23040751985920 73 NB :=
  (chkN_sound [] sk_nil 2 16015745977 23040751985920 73 NB (by decide +kernel) rfl (by decide))

private theorem near300 : Good 2 231928081 333466780160 75 NB :=
  (chkN_sound [] sk_nil 2 231928081 333466780160 75 NB (by decide +kernel) rfl (by decide))

private theorem near301 : Good 2 16930749913 24347581259520 75 NB :=
  (chkN_sound [] sk_nil 2 16930749913 24347581259520 75 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 2 1235944743649 1777377938252800 75 NB :=
  (chkN_sound [] sk_nil 2 1235944743649 1777377938252800 75 NB (by decide +kernel) rfl (by decide))

private theorem near303 : Good 2 90223966286377 129748593998762240 75 NB :=
  (chkN_sound [] sk_nil 2 90223966286377 129748593998762240 75 NB (by decide +kernel) rfl (by decide))

private theorem near304 : Good 2 250990663 360504627200 81 NB :=
  (chkN_sound [] sk_nil 2 250990663 360504627200 81 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 2 1566432727783 2250269882982400 81 NB :=
  (chkN_sound [] sk_nil 2 1566432727783 2250269882982400 81 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 2 123748185494857 177771325261917440 81 NB :=
  (chkN_sound [] sk_nil 2 123748185494857 177771325261917440 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near307 : Good 3 3177097 4506307840 33 NB :=
  (good_split (chkN_sound [(2, 117552589, 171239697920, 39), (2, 160929494341, 234598386150400, 39), (2, 5340700057, 7764368408320, 43), (2, 149323559, 216302776320, 49), (2, 7018207273, 10170736794880, 49), (2, 329855741831, 478029135667200, 49)] (sk_cons near291 (sk_cons near292 (sk_cons near293 (sk_cons near294 (sk_cons near295 (sk_cons near296 sk_nil)))))) 3 3177097 4506307840 33 53 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 212865499, 306428933120, 69), (2, 64022066075737, 92183020456797440, 69), (2, 16015745977, 23040751985920, 73), (2, 231928081, 333466780160, 75), (2, 16930749913, 24347581259520, 75), (2, 1235944743649, 1777377938252800, 75), (2, 90223966286377, 129748593998762240, 75), (2, 250990663, 360504627200, 81), (2, 1566432727783, 2250269882982400, 81), (2, 123748185494857, 177771325261917440, 81)] (sk_cons near297 (sk_cons near298 (sk_cons near299 (sk_cons near300 (sk_cons near301 (sk_cons near302 (sk_cons near303 (sk_cons near304 (sk_cons near305 (sk_cons near306 sk_nil)))))))))) 3 3177097 4506307840 53 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3177097 4506307840 81 NB (by decide +kernel) rfl (by decide))))

private theorem near308 : Good 2 165561701767 240938057170680 43 NB :=
  (chkN_sound [] sk_nil 2 165561701767 240938057170680 43 NB (by decide +kernel) rfl (by decide))

private theorem near309 : Good 2 38314287053119 55154259146407200 75 NB :=
  (chkN_sound [] sk_nil 2 38314287053119 55154259146407200 75 NB (by decide +kernel) rfl (by decide))

private theorem near310 : Good 2 7780710553 11186909212800 81 NB :=
  (chkN_sound [] sk_nil 2 7780710553 11186909212800 81 NB (by decide +kernel) rfl (by decide))

private theorem near311 : Good 2 48559414561273 69828687306297600 81 NB :=
  (chkN_sound [] sk_nil 2 48559414561273 69828687306297600 81 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 2 678497658223 975078974260680 85 NB :=
  (chkN_sound [] sk_nil 2 678497658223 975078974260680 85 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 2 780139345447 1120229121296760 91 NB :=
  (chkN_sound [] sk_nil 2 780139345447 1120229121296760 91 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 2 10144470721 14542981976640 105 NB :=
  (chkN_sound [] sk_nil 2 10144470721 14542981976640 105 NB (by decide +kernel) rfl (by decide))

private theorem near315 : Good 2 107622689879089 154301038772150400 105 NB :=
  (chkN_sound [] sk_nil 2 107622689879089 154301038772150400 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near316 : Good 3 98490007 139836365160 33 NB :=
  (good_split (chkN_sound [(2, 165561701767, 240938057170680, 43), (2, 38314287053119, 55154259146407200, 75), (2, 7780710553, 11186909212800, 81), (2, 48559414561273, 69828687306297600, 81), (2, 678497658223, 975078974260680, 85), (2, 780139345447, 1120229121296760, 91), (2, 10144470721, 14542981976640, 105), (2, 107622689879089, 154301038772150400, 105)] (sk_cons near308 (sk_cons near309 (sk_cons near310 (sk_cons near311 (sk_cons near312 (sk_cons near313 (sk_cons near314 (sk_cons near315 sk_nil)))))))) 3 98490007 139836365160 33 111 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 98490007 139836365160 111 NB (by decide +kernel) rfl (by decide)))

private theorem near317 : Good 2 6744497189353 9784248796674560 49 NB :=
  (chkN_sound [] sk_nil 2 6744497189353 9784248796674560 49 NB (by decide +kernel) rfl (by decide))

private theorem near318 : Good 2 180138222803 260104088524800 61 NB :=
  (chkN_sound [] sk_nil 2 180138222803 260104088524800 61 NB (by decide +kernel) rfl (by decide))

private theorem near319 : Good 2 10628155145377 15350476291105280 61 NB :=
  (chkN_sound [] sk_nil 2 10628155145377 15350476291105280 61 NB (by decide +kernel) rfl (by decide))

private theorem near320 : Good 2 11360920797457 16399562781488640 63 NB :=
  (chkN_sound [] sk_nil 2 11360920797457 16399562781488640 63 NB (by decide +kernel) rfl (by decide))

private theorem near321 : Good 2 204563744539 294784633661440 69 NB :=
  (chkN_sound [] sk_nil 2 204563744539 294784633661440 69 NB (by decide +kernel) rfl (by decide))

private theorem near322 : Good 2 15391131883897 22165203410455040 73 NB :=
  (chkN_sound [] sk_nil 2 15391131883897 22165203410455040 73 NB (by decide +kernel) rfl (by decide))

private theorem near323 : Good 2 222882885841 320795042513920 75 NB :=
  (chkN_sound [] sk_nil 2 222882885841 320795042513920 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near324 : Good 3 3053190217 4335068142080 33 NB :=
  (good_split (chkN_sound [(2, 6744497189353, 9784248796674560, 49), (2, 180138222803, 260104088524800, 61), (2, 10628155145377, 15350476291105280, 61), (2, 11360920797457, 16399562781488640, 63), (2, 204563744539, 294784633661440, 69), (2, 15391131883897, 22165203410455040, 73), (2, 222882885841, 320795042513920, 75)] (sk_cons near317 (sk_cons near318 (sk_cons near319 (sk_cons near320 (sk_cons near321 (sk_cons near322 (sk_cons near323 sk_nil))))))) 3 3053190217 4335068142080 33 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3053190217 4335068142080 75 NB (by decide +kernel) rfl (by decide)))

private theorem near325 : Good 2 178224893 256859546880 49 NB :=
  (chkN_sound [] sk_nil 2 178224893 256859546880 49 NB (by decide +kernel) rfl (by decide))

private theorem near326 : Good 2 393698788637 567659598604800 49 NB :=
  (chkN_sound [] sk_nil 2 393698788637 567659598604800 49 NB (by decide +kernel) rfl (by decide))

private theorem near327 : Good 2 223729121 321074433600 61 NB :=
  (chkN_sound [] sk_nil 2 223729121 321074433600 61 NB (by decide +kernel) rfl (by decide))

private theorem near328 : Good 2 13200018139 18948742822960 61 NB :=
  (chkN_sound [] sk_nil 2 13200018139 18948742822960 61 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 2 778801070201 1117981177795200 61 NB :=
  (chkN_sound [] sk_nil 2 778801070201 1117981177795200 61 NB (by decide +kernel) rfl (by decide))

private theorem near330 : Good 2 231313159 331776914720 63 NB :=
  (chkN_sound [] sk_nil 2 231313159 331776914720 63 NB (by decide +kernel) rfl (by decide))

private theorem near331 : Good 2 14110102699 20243743038480 63 NB :=
  (chkN_sound [] sk_nil 2 14110102699 20243743038480 63 NB (by decide +kernel) rfl (by decide))

private theorem near332 : Good 2 860716264639 1234873676587840 63 NB :=
  (chkN_sound [] sk_nil 2 860716264639 1234873676587840 63 NB (by decide +kernel) rfl (by decide))

private theorem near333 : Good 2 254065273 363884358080 69 NB :=
  (chkN_sound [] sk_nil 2 254065273 363884358080 69 NB (by decide +kernel) rfl (by decide))

private theorem near334 : Good 2 1140499010497 1633840767779200 69 NB :=
  (chkN_sound [] sk_nil 2 1140499010497 1633840767779200 69 NB (by decide +kernel) rfl (by decide))

private theorem near335 : Good 2 76413433703299 109467336792446960 69 NB :=
  (chkN_sound [] sk_nil 2 76413433703299 109467336792446960 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near336 : Good 3 3792019 5351240560 39 NB :=
  (good_split (chkN_sound [(2, 178224893, 256859546880, 49), (2, 393698788637, 567659598604800, 49), (2, 223729121, 321074433600, 61), (2, 13200018139, 18948742822960, 61), (2, 778801070201, 1117981177795200, 61), (2, 231313159, 331776914720, 63), (2, 14110102699, 20243743038480, 63), (2, 860716264639, 1234873676587840, 63), (2, 254065273, 363884358080, 69), (2, 1140499010497, 1633840767779200, 69), (2, 76413433703299, 109467336792446960, 69)] (sk_cons near325 (sk_cons near326 (sk_cons near327 (sk_cons near328 (sk_cons near329 (sk_cons near330 (sk_cons near331 (sk_cons near332 (sk_cons near333 (sk_cons near334 (sk_cons near335 sk_nil))))))))))) 3 3792019 5351240560 39 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3792019 5351240560 69 NB (by decide +kernel) rfl (by decide)))

private theorem near337 : Good 2 347815358737 498521570569600 69 NB :=
  (chkN_sound [] sk_nil 2 347815358737 498521570569600 69 NB (by decide +kernel) rfl (by decide))

private theorem near338 : Good 2 26169212289451 37484423387093600 73 NB :=
  (chkN_sound [] sk_nil 2 26169212289451 37484423387093600 73 NB (by decide +kernel) rfl (by decide))

private theorem near339 : Good 2 27664299204619 39610471261581600 75 NB :=
  (chkN_sound [] sk_nil 2 27664299204619 39610471261581600 75 NB (by decide +kernel) rfl (by decide))

private theorem near340 : Good 2 410110646869 586495965376000 81 NB :=
  (chkN_sound [] sk_nil 2 410110646869 586495965376000 81 NB (by decide +kernel) rfl (by decide))

private theorem near341 : Good 2 35762686661779 51120454582085600 85 NB :=
  (chkN_sound [] sk_nil 2 35762686661779 51120454582085600 85 NB (by decide +kernel) rfl (by decide))

private theorem near342 : Good 3 5191274011 7331199567200 39 NB :=
  (chkN_sound [(2, 347815358737, 498521570569600, 69), (2, 26169212289451, 37484423387093600, 73), (2, 27664299204619, 39610471261581600, 75), (2, 410110646869, 586495965376000, 81), (2, 35762686661779, 51120454582085600, 85)] (sk_cons near337 (sk_cons near338 (sk_cons near339 (sk_cons near340 (sk_cons near341 sk_nil))))) 3 5191274011 7331199567200 39 NB (by decide +kernel) rfl (by decide))

private theorem near343 : Good 2 10509119467 15043463791120 63 NB :=
  (chkN_sound [] sk_nil 2 10509119467 15043463791120 63 NB (by decide +kernel) rfl (by decide))

private theorem near344 : Good 2 39104433536707 55991772230548640 63 NB :=
  (chkN_sound [] sk_nil 2 39104433536707 55991772230548640 63 NB (by decide +kernel) rfl (by decide))

private theorem near345 : Good 2 11542803349 16499282867680 69 NB :=
  (chkN_sound [] sk_nil 2 11542803349 16499282867680 69 NB (by decide +kernel) rfl (by decide))

private theorem near346 : Good 2 868466741527 1240600489741880 73 NB :=
  (chkN_sound [] sk_nil 2 868466741527 1240600489741880 73 NB (by decide +kernel) rfl (by decide))

private theorem near347 : Good 2 12576487231 17955101944240 75 NB :=
  (chkN_sound [] sk_nil 2 12576487231 17955101944240 75 NB (by decide +kernel) rfl (by decide))

private theorem near348 : Good 2 918083567863 1310965078442280 75 NB :=
  (chkN_sound [] sk_nil 2 918083567863 1310965078442280 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near349 : Good 3 172280647 242636512760 43 NB :=
  (good_split (chkN_sound [(2, 10509119467, 15043463791120, 63), (2, 39104433536707, 55991772230548640, 63), (2, 11542803349, 16499282867680, 69), (2, 868466741527, 1240600489741880, 73), (2, 12576487231, 17955101944240, 75), (2, 918083567863, 1310965078442280, 75)] (sk_cons near343 (sk_cons near344 (sk_cons near345 (sk_cons near346 (sk_cons near347 (sk_cons near348 sk_nil)))))) 3 172280647 242636512760 43 77 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 172280647 242636512760 77 NB (by decide +kernel) rfl (by decide)))

private theorem near350 : Good 3 189498463 266576273160 45 NB :=
  (chkN_sound [] sk_nil 3 189498463 266576273160 45 NB (by decide +kernel) rfl (by decide))

private theorem near351 : Good 3 4816889 6759461760 49 NB :=
  (chkN_sound [] sk_nil 3 4816889 6759461760 49 NB (by decide +kernel) rfl (by decide))

private theorem near352 : Good 3 10640507801 14938410489600 49 NB :=
  (chkN_sound [] sk_nil 3 10640507801 14938410489600 49 NB (by decide +kernel) rfl (by decide))

private theorem near353 : Good 3 6046733 8449327200 61 NB :=
  (chkN_sound [] sk_nil 3 6046733 8449327200 61 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 3 356757247 498651126920 61 NB :=
  (chkN_sound [] sk_nil 3 356757247 498651126920 61 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 3 21048677573 29420557310400 61 NB :=
  (chkN_sound [] sk_nil 3 21048677573 29420557310400 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near356 : Good 4 102487 140822120 17 NB :=
  (good_split (chkN_sound [(3, 1947253, 2816442400, 21), (3, 36997807, 53653227720, 21), (3, 702958333, 1019552148800, 21), (3, 13356208327, 19371631649320, 21), (3, 2357201, 3379730880, 25), (3, 1246959329, 1791257366400, 25), (3, 28680064567, 41199060249320, 25), (3, 2972123, 4224663600, 31), (3, 86191567, 122656066520, 31), (3, 2499555443, 3557166751200, 31), (3, 72487107847, 103157976606920, 31)] (sk_cons near150 (sk_cons near173 (sk_cons near203 (sk_cons near219 (sk_cons near232 (sk_cons near241 (sk_cons near252 (sk_cons near264 (sk_cons near275 (sk_cons near283 (sk_cons near290 sk_nil))))))))))) 4 102487 140822120 17 31 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 3177097, 4506307840, 33), (3, 98490007, 139836365160, 33), (3, 3053190217, 4335068142080, 33), (3, 3792019, 5351240560, 39), (3, 5191274011, 7331199567200, 39), (3, 172280647, 242636512760, 43), (3, 189498463, 266576273160, 45), (3, 4816889, 6759461760, 49), (3, 10640507801, 14938410489600, 49), (3, 6046733, 8449327200, 61), (3, 356757247, 498651126920, 61), (3, 21048677573, 29420557310400, 61)] (sk_cons near307 (sk_cons near316 (sk_cons near324 (sk_cons near336 (sk_cons near342 (sk_cons near349 (sk_cons near350 (sk_cons near351 (sk_cons near352 (sk_cons near353 (sk_cons near354 (sk_cons near355 sk_nil)))))))))))) 4 102487 140822120 31 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 102487 140822120 61 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near357 : Good 2 29923436851 43621328506880 129 NB :=
  (good_split (chkN_sound [] sk_nil 2 29923436851 43621328506880 129 1849 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 29923436851 43621328506880 1849 3569 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 29923436851 43621328506880 3569 5289 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 29923436851 43621328506880 5289 6549 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 29923436851 43621328506880 6549 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near358 : Good 2 32279612981 47029244796480 139 NB :=
  (good_split (chkN_sound [] sk_nil 2 32279612981 47029244796480 139 1643 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 32279612981 47029244796480 1643 2619 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 32279612981 47029244796480 2619 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near359 : Good 2 35107024337 51118744344000 151 NB :=
  (good_split (chkN_sound [] sk_nil 2 35107024337 51118744344000 151 1391 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 35107024337 51118744344000 1391 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near360 : Good 2 36991965241 53845077375680 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 36991965241 53845077375680 159 1159 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 36991965241 53845077375680 1159 NB (by decide +kernel) rfl (by decide)))

private theorem near361 : Good 2 5807738542837 8454017939610720 159 NB :=
  (chkN_sound [] sk_nil 2 5807738542837 8454017939610720 159 NB (by decide +kernel) rfl (by decide))

private theorem near362 : Good 2 38405670919 55889827149440 165 NB :=
  (chkN_sound [] sk_nil 2 38405670919 55889827149440 165 NB (by decide +kernel) rfl (by decide))

private theorem near363 : Good 2 6571139608957 9561590733730720 169 NB :=
  (chkN_sound [] sk_nil 2 6571139608957 9561590733730720 169 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 2 40761847049 59297743439040 175 NB :=
  (chkN_sound [] sk_nil 2 40761847049 59297743439040 175 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 2 7051799539477 10258850406582880 175 NB :=
  (chkN_sound [] sk_nil 2 7051799539477 10258850406582880 175 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 2 7719068619493 11226698632829280 183 NB :=
  (chkN_sound [] sk_nil 2 7719068619493 11226698632829280 183 NB (by decide +kernel) rfl (by decide))

private theorem near367 : Good 2 45474199309 66113576018240 195 NB :=
  (chkN_sound [] sk_nil 2 45474199309 66113576018240 195 NB (by decide +kernel) rfl (by decide))

private theorem near368 : Good 2 46887904987 68158325792000 201 NB :=
  (chkN_sound [] sk_nil 2 46887904987 68158325792000 201 NB (by decide +kernel) rfl (by decide))

private theorem near369 : Good 2 49715316343 72247825339520 213 NB :=
  (chkN_sound [] sk_nil 2 49715316343 72247825339520 213 NB (by decide +kernel) rfl (by decide))

private theorem near370 : Good 2 53956433377 78382074660800 231 NB :=
  (chkN_sound [] sk_nil 2 53956433377 78382074660800 231 NB (by decide +kernel) rfl (by decide))

private theorem near371 : Good 2 12356023243333 17949835888952160 231 NB :=
  (chkN_sound [] sk_nil 2 12356023243333 17949835888952160 231 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 2 56312609507 81789990950400 241 NB :=
  (chkN_sound [] sk_nil 2 56312609507 81789990950400 241 NB (by decide +kernel) rfl (by decide))

private theorem near373 : Good 2 13684906580653 19875990175834080 243 NB :=
  (chkN_sound [] sk_nil 2 13684906580653 19875990175834080 243 NB (by decide +kernel) rfl (by decide))

private theorem near374 : Good 2 14844145236613 21556092906606880 253 NB :=
  (chkN_sound [] sk_nil 2 14844145236613 21556092906606880 253 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 2 60553726541 87924240271680 259 NB :=
  (chkN_sound [] sk_nil 2 60553726541 87924240271680 259 NB (by decide +kernel) rfl (by decide))

private theorem near376 : Good 2 15562307721037 22596870541450720 259 NB :=
  (chkN_sound [] sk_nil 2 15562307721037 22596870541450720 259 NB (by decide +kernel) rfl (by decide))

private theorem near377 : Good 2 68093490157 98829572398400 291 NB :=
  (chkN_sound [] sk_nil 2 68093490157 98829572398400 291 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 2 73277077643 106326988235520 313 NB :=
  (chkN_sound [] sk_nil 2 73277077643 106326988235520 313 NB (by decide +kernel) rfl (by decide))

private theorem near379 : Good 2 73748312869 107008571493440 315 NB :=
  (chkN_sound [] sk_nil 2 73748312869 107008571493440 315 NB (by decide +kernel) rfl (by decide))

private theorem near380 : Good 2 74690783321 108371738009280 319 NB :=
  (chkN_sound [] sk_nil 2 74690783321 108371738009280 319 NB (by decide +kernel) rfl (by decide))

private theorem near381 : Good 2 77989429903 113142820814720 333 NB :=
  (chkN_sound [] sk_nil 2 77989429903 113142820814720 333 NB (by decide +kernel) rfl (by decide))

private theorem near382 : Good 2 79403135581 115187570588480 339 NB :=
  (chkN_sound [] sk_nil 2 79403135581 115187570588480 339 NB (by decide +kernel) rfl (by decide))

private theorem near383 : Good 2 81759311711 118595486878080 349 NB :=
  (chkN_sound [] sk_nil 2 81759311711 118595486878080 349 NB (by decide +kernel) rfl (by decide))

private theorem near384 : Good 2 83173017389 120640236651840 355 NB :=
  (chkN_sound [] sk_nil 2 83173017389 120640236651840 355 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near385 : Good 3 235617613 340791628960 21 NB :=
  (good_split (chkN_sound [(2, 29923436851, 43621328506880, 129), (2, 32279612981, 47029244796480, 139), (2, 35107024337, 51118744344000, 151), (2, 36991965241, 53845077375680, 159), (2, 5807738542837, 8454017939610720, 159), (2, 38405670919, 55889827149440, 165), (2, 6571139608957, 9561590733730720, 169), (2, 40761847049, 59297743439040, 175), (2, 7051799539477, 10258850406582880, 175), (2, 7719068619493, 11226698632829280, 183)] (sk_cons near357 (sk_cons near358 (sk_cons near359 (sk_cons near360 (sk_cons near361 (sk_cons near362 (sk_cons near363 (sk_cons near364 (sk_cons near365 (sk_cons near366 sk_nil)))))))))) 3 235617613 340791628960 21 183 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 45474199309, 66113576018240, 195), (2, 46887904987, 68158325792000, 201), (2, 49715316343, 72247825339520, 213), (2, 53956433377, 78382074660800, 231), (2, 12356023243333, 17949835888952160, 231), (2, 56312609507, 81789990950400, 241), (2, 13684906580653, 19875990175834080, 243), (2, 14844145236613, 21556092906606880, 253), (2, 60553726541, 87924240271680, 259), (2, 15562307721037, 22596870541450720, 259)] (sk_cons near367 (sk_cons near368 (sk_cons near369 (sk_cons near370 (sk_cons near371 (sk_cons near372 (sk_cons near373 (sk_cons near374 (sk_cons near375 (sk_cons near376 sk_nil)))))))))) 3 235617613 340791628960 183 259 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 68093490157, 98829572398400, 291), (2, 73277077643, 106326988235520, 313), (2, 73748312869, 107008571493440, 315), (2, 74690783321, 108371738009280, 319), (2, 77989429903, 113142820814720, 333), (2, 79403135581, 115187570588480, 339), (2, 81759311711, 118595486878080, 349), (2, 83173017389, 120640236651840, 355)] (sk_cons near377 (sk_cons near378 (sk_cons near379 (sk_cons near380 (sk_cons near381 (sk_cons near382 (sk_cons near383 (sk_cons near384 sk_nil)))))))) 3 235617613 340791628960 259 355 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 235617613 340791628960 355 NB (by decide +kernel) rfl (by decide)))))

private theorem near386 : Good 2 864009786871 1259463623147472 195 NB :=
  (chkN_sound [] sk_nil 2 864009786871 1259463623147472 195 NB (by decide +kernel) rfl (by decide))

private theorem near387 : Good 2 890870194753 1298416106337600 201 NB :=
  (chkN_sound [] sk_nil 2 890870194753 1298416106337600 201 NB (by decide +kernel) rfl (by decide))

private theorem near388 : Good 2 944591010517 1376321072717856 213 NB :=
  (chkN_sound [] sk_nil 2 944591010517 1376321072717856 213 NB (by decide +kernel) rfl (by decide))

private theorem near389 : Good 2 1025172234163 1493178522288240 231 NB :=
  (chkN_sound [] sk_nil 2 1025172234163 1493178522288240 231 NB (by decide +kernel) rfl (by decide))

private theorem near390 : Good 2 1213195089337 1765845904619136 273 NB :=
  (chkN_sound [] sk_nil 2 1213195089337 1765845904619136 273 NB (by decide +kernel) rfl (by decide))

private theorem near391 : Good 2 1240055497219 1804798387809264 279 NB :=
  (chkN_sound [] sk_nil 2 1240055497219 1804798387809264 279 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 2 1266915905101 1843750870999392 285 NB :=
  (chkN_sound [] sk_nil 2 1266915905101 1843750870999392 285 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 2 1293776312983 1882703354189520 291 NB :=
  (chkN_sound [] sk_nil 2 1293776312983 1882703354189520 291 NB (by decide +kernel) rfl (by decide))

private theorem near394 : Good 2 1401217944511 2038513286950032 315 NB :=
  (chkN_sound [] sk_nil 2 1401217944511 2038513286950032 315 NB (by decide +kernel) rfl (by decide))

private theorem near395 : Good 2 1508659576039 2194323219710544 339 NB :=
  (chkN_sound [] sk_nil 2 1508659576039 2194323219710544 339 NB (by decide +kernel) rfl (by decide))

private theorem near396 : Good 2 1777263654859 2583848051611824 399 NB :=
  (chkN_sound [] sk_nil 2 1777263654859 2583848051611824 399 NB (by decide +kernel) rfl (by decide))

private theorem near397 : Good 2 1830984470623 2661753017992080 411 NB :=
  (chkN_sound [] sk_nil 2 1830984470623 2661753017992080 411 NB (by decide +kernel) rfl (by decide))

private theorem near398 : Good 2 1884705286387 2739657984372336 423 NB :=
  (chkN_sound [] sk_nil 2 1884705286387 2739657984372336 423 NB (by decide +kernel) rfl (by decide))

private theorem near399 : Good 2 2045867733679 2973372883513104 459 NB :=
  (chkN_sound [] sk_nil 2 2045867733679 2973372883513104 459 NB (by decide +kernel) rfl (by decide))

private theorem near400 : Good 2 2072728141561 3012325366703232 465 NB :=
  (chkN_sound [] sk_nil 2 2072728141561 3012325366703232 465 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near401 : Good 3 4476734647 6492080531688 21 NB :=
  (good_split (chkN_sound [(2, 864009786871, 1259463623147472, 195), (2, 890870194753, 1298416106337600, 201), (2, 944591010517, 1376321072717856, 213), (2, 1025172234163, 1493178522288240, 231), (2, 1213195089337, 1765845904619136, 273), (2, 1240055497219, 1804798387809264, 279), (2, 1266915905101, 1843750870999392, 285), (2, 1293776312983, 1882703354189520, 291), (2, 1401217944511, 2038513286950032, 315), (2, 1508659576039, 2194323219710544, 339)] (sk_cons near386 (sk_cons near387 (sk_cons near388 (sk_cons near389 (sk_cons near390 (sk_cons near391 (sk_cons near392 (sk_cons near393 (sk_cons near394 (sk_cons near395 sk_nil)))))))))) 3 4476734647 6492080531688 21 339 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1777263654859, 2583848051611824, 399), (2, 1830984470623, 2661753017992080, 411), (2, 1884705286387, 2739657984372336, 423), (2, 2045867733679, 2973372883513104, 459), (2, 2072728141561, 3012325366703232, 465)] (sk_cons near396 (sk_cons near397 (sk_cons near398 (sk_cons near399 (sk_cons near400 sk_nil))))) 3 4476734647 6492080531688 339 495 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4476734647 6492080531688 495 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near402 : Good 2 17398500581 25354897194624 63 NB :=
  (good_split (chkN_sound [] sk_nil 2 17398500581 25354897194624 63 1783 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 17398500581 25354897194624 1783 2903 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 17398500581 25354897194624 2903 3867 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 17398500581 25354897194624 3867 NB (by decide +kernel) rfl (by decide)))))

private theorem near403 : Good 2 19109828507 27808596923136 69 NB :=
  (chkN_sound [] sk_nil 2 19109828507 27808596923136 69 NB (by decide +kernel) rfl (by decide))

private theorem near404 : Good 2 1437800679161 2090961118646976 73 NB :=
  (chkN_sound [] sk_nil 2 1437800679161 2090961118646976 73 NB (by decide +kernel) rfl (by decide))

private theorem near405 : Good 2 20821156433 30262296651648 75 NB :=
  (chkN_sound [] sk_nil 2 20821156433 30262296651648 75 NB (by decide +kernel) rfl (by decide))

private theorem near406 : Good 2 2259238083641 3276098087518272 91 NB :=
  (chkN_sound [] sk_nil 2 2259238083641 3276098087518272 91 NB (by decide +kernel) rfl (by decide))

private theorem near407 : Good 2 2909542695521 4213411383809856 103 NB :=
  (chkN_sound [] sk_nil 2 2909542695521 4213411383809856 103 NB (by decide +kernel) rfl (by decide))

private theorem near408 : Good 2 29377796063 42530795294208 105 NB :=
  (chkN_sound [] sk_nil 2 29377796063 42530795294208 105 NB (by decide +kernel) rfl (by decide))

private theorem near409 : Good 2 36223107767 52345594208256 129 NB :=
  (chkN_sound [] sk_nil 2 36223107767 52345594208256 129 NB (by decide +kernel) rfl (by decide))

private theorem near410 : Good 2 4894683089681 7071971567526336 133 NB :=
  (chkN_sound [] sk_nil 2 4894683089681 7071971567526336 133 NB (by decide +kernel) rfl (by decide))

private theorem near411 : Good 2 43068419471 62160393122304 153 NB :=
  (chkN_sound [] sk_nil 2 43068419471 62160393122304 153 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near412 : Good 3 285221321 408949954752 25 NB :=
  (good_split (chkN_sound [(2, 17398500581, 25354897194624, 63), (2, 19109828507, 27808596923136, 69), (2, 1437800679161, 2090961118646976, 73), (2, 20821156433, 30262296651648, 75), (2, 2259238083641, 3276098087518272, 91), (2, 2909542695521, 4213411383809856, 103), (2, 29377796063, 42530795294208, 105), (2, 36223107767, 52345594208256, 129), (2, 4894683089681, 7071971567526336, 133), (2, 43068419471, 62160393122304, 153)] (sk_cons near402 (sk_cons near403 (sk_cons near404 (sk_cons near405 (sk_cons near406 (sk_cons near407 (sk_cons near408 (sk_cons near409 (sk_cons near410 (sk_cons near411 sk_nil)))))))))) 3 285221321 408949954752 25 153 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 285221321 408949954752 153 NB (by decide +kernel) rfl (by decide)))

private theorem near413 : Good 2 23688486373013 34245469210932480 159 NB :=
  (chkN_sound [] sk_nil 2 23688486373013 34245469210932480 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near414 : Good 3 150882078809 216743476018560 25 NB :=
  (good_split (chkN_sound [(2, 23688486373013, 34245469210932480, 159)] (sk_cons near413 sk_nil) 3 150882078809 216743476018560 25 165 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 150882078809 216743476018560 165 NB (by decide +kernel) rfl (by decide)))

private theorem near415 : Good 2 604532790323 880775965047120 43 NB :=
  (chkN_sound [] sk_nil 2 604532790323 880775965047120 43 NB (by decide +kernel) rfl (by decide))

private theorem near416 : Good 2 1812879117203 2613701398308720 73 NB :=
  (chkN_sound [] sk_nil 2 1812879117203 2613701398308720 73 NB (by decide +kernel) rfl (by decide))

private theorem near417 : Good 2 26252762459 37827870814560 75 NB :=
  (chkN_sound [] sk_nil 2 26252762459 37827870814560 75 NB (by decide +kernel) rfl (by decide))

private theorem near418 : Good 2 28410523757 40894995475200 81 NB :=
  (chkN_sound [] sk_nil 2 28410523757 40894995475200 81 NB (by decide +kernel) rfl (by decide))

private theorem near419 : Good 2 2477469596987 3564510043107120 85 NB :=
  (chkN_sound [] sk_nil 2 2477469596987 3564510043107120 85 NB (by decide +kernel) rfl (by decide))

private theorem near420 : Good 2 2848604540243 4095122609397840 91 NB :=
  (chkN_sound [] sk_nil 2 2848604540243 4095122609397840 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near421 : Good 3 359626883 511187443440 31 NB :=
  (good_split (chkN_sound [(2, 604532790323, 880775965047120, 43), (2, 1812879117203, 2613701398308720, 73), (2, 26252762459, 37827870814560, 75), (2, 28410523757, 40894995475200, 81), (2, 2477469596987, 3564510043107120, 85), (2, 2848604540243, 4095122609397840, 91)] (sk_cons near415 (sk_cons near416 (sk_cons near417 (sk_cons near418 (sk_cons near419 (sk_cons near420 sk_nil)))))) 3 359626883 511187443440 31 101 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 359626883 511187443440 101 NB (by decide +kernel) rfl (by decide)))

private theorem near422 : Good 2 636179956027 920171477354896 63 NB :=
  (chkN_sound [] sk_nil 2 636179956027 920171477354896 63 NB (by decide +kernel) rfl (by decide))

private theorem near423 : Good 2 38806977317647 56145301594089864 63 NB :=
  (chkN_sound [] sk_nil 2 38806977317647 56145301594089864 63 NB (by decide +kernel) rfl (by decide))

private theorem near424 : Good 2 52573494398887 75884463930896504 73 NB :=
  (chkN_sound [] sk_nil 2 52573494398887 75884463930896504 73 NB (by decide +kernel) rfl (by decide))

private theorem near425 : Good 2 761330111311 1098269182649392 75 NB :=
  (chkN_sound [] sk_nil 2 761330111311 1098269182649392 75 NB (by decide +kernel) rfl (by decide))

private theorem near426 : Good 2 823905188953 1187318035296640 81 NB :=
  (chkN_sound [] sk_nil 2 823905188953 1187318035296640 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near427 : Good 3 10429179607 14841475441208 31 NB :=
  (good_split (chkN_sound [(2, 636179956027, 920171477354896, 63), (2, 38806977317647, 56145301594089864, 63), (2, 52573494398887, 75884463930896504, 73), (2, 761330111311, 1098269182649392, 75), (2, 823905188953, 1187318035296640, 81)] (sk_cons near422 (sk_cons near423 (sk_cons near424 (sk_cons near425 (sk_cons near426 sk_nil))))) 3 10429179607 14841475441208 31 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 10429179607 14841475441208 81 NB (by decide +kernel) rfl (by decide)))

private theorem near428 : Good 3 302446208603 430419827376480 31 NB :=
  (chkN_sound [] sk_nil 3 302446208603 430419827376480 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near429 : Good 2 14223863269 20720131040768 39 NB :=
  (good_split (chkN_sound [] sk_nil 2 14223863269 20720131040768 39 1423 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 14223863269 20720131040768 1423 2175 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 14223863269 20720131040768 2175 NB (by decide +kernel) rfl (by decide))))

private theorem near430 : Good 2 646224706897 939494362716928 43 NB :=
  (chkN_sound [] sk_nil 2 646224706897 939494362716928 43 NB (by decide +kernel) rfl (by decide))

private theorem near431 : Good 2 1338196433497 1930789053035776 61 NB :=
  (chkN_sound [] sk_nil 2 1338196433497 1930789053035776 61 NB (by decide +kernel) rfl (by decide))

private theorem near432 : Good 2 1430459330377 2062743571769088 63 NB :=
  (chkN_sound [] sk_nil 2 1430459330377 2062743571769088 63 NB (by decide +kernel) rfl (by decide))

private theorem near433 : Good 2 25756725379 37078129230848 69 NB :=
  (chkN_sound [] sk_nil 2 25756725379 37078129230848 69 NB (by decide +kernel) rfl (by decide))

private theorem near434 : Good 2 115621940226331 166480800246507520 69 NB :=
  (chkN_sound [] sk_nil 2 115621940226331 166480800246507520 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near435 : Good 3 384428737 545266606336 33 NB :=
  (good_split (chkN_sound [(2, 14223863269, 20720131040768, 39), (2, 646224706897, 939494362716928, 43), (2, 1338196433497, 1930789053035776, 61), (2, 1430459330377, 2062743571769088, 63), (2, 25756725379, 37078129230848, 69), (2, 115621940226331, 166480800246507520, 69)] (sk_cons near429 (sk_cons near430 (sk_cons near431 (sk_cons near432 (sk_cons near433 (sk_cons near434 sk_nil)))))) 3 384428737 545266606336 33 71 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 384428737 545266606336 71 NB (by decide +kernel) rfl (by decide)))

private theorem near436 : Good 3 11917290847 16920304377864 33 NB :=
  (chkN_sound [] sk_nil 3 11917290847 16920304377864 33 NB (by decide +kernel) rfl (by decide))

private theorem near437 : Good 3 369436016257 524546475295232 33 NB :=
  (chkN_sound [] sk_nil 3 369436016257 524546475295232 33 NB (by decide +kernel) rfl (by decide))

private theorem near438 : Good 2 104146668021319 149420634984118336 63 NB :=
  (chkN_sound [] sk_nil 2 104146668021319 149420634984118336 63 NB (by decide +kernel) rfl (by decide))

private theorem near439 : Good 2 30741898033 44030278461632 69 NB :=
  (chkN_sound [] sk_nil 2 30741898033 44030278461632 69 NB (by decide +kernel) rfl (by decide))

private theorem near440 : Good 2 138000380270137 197695950292727680 69 NB :=
  (chkN_sound [] sk_nil 2 138000380270137 197695950292727680 69 NB (by decide +kernel) rfl (by decide))

private theorem near441 : Good 2 2312983701259 3310688437857712 73 NB :=
  (chkN_sound [] sk_nil 2 2312983701259 3310688437857712 73 NB (by decide +kernel) rfl (by decide))

private theorem near442 : Good 2 2445127979371 3498464625414672 75 NB :=
  (chkN_sound [] sk_nil 2 2445127979371 3498464625414672 75 NB (by decide +kernel) rfl (by decide))

private theorem near443 : Good 2 36247909621 51800327601920 81 NB :=
  (chkN_sound [] sk_nil 2 36247909621 51800327601920 81 NB (by decide +kernel) rfl (by decide))

private theorem near444 : Good 2 3634426482379 5187155305237264 91 NB :=
  (chkN_sound [] sk_nil 2 3634426482379 5187155305237264 91 NB (by decide +kernel) rfl (by decide))

private theorem near445 : Good 3 458834299 647504095024 39 NB :=
  (chkN_sound [(2, 104146668021319, 149420634984118336, 63), (2, 30741898033, 44030278461632, 69), (2, 138000380270137, 197695950292727680, 69), (2, 2312983701259, 3310688437857712, 73), (2, 2445127979371, 3498464625414672, 75), (2, 36247909621, 51800327601920, 81), (2, 3634426482379, 5187155305237264, 91)] (sk_cons near438 (sk_cons near439 (sk_cons near440 (sk_cons near441 (sk_cons near442 (sk_cons near443 (sk_cons near444 sk_nil))))))) 3 458834299 647504095024 39 NB (by decide +kernel) rfl (by decide))

private theorem near446 : Good 3 20845958287 29359198834904 43 NB :=
  (chkN_sound [] sk_nil 3 20845958287 29359198834904 43 NB (by decide +kernel) rfl (by decide))

private theorem near447 : Good 3 1287501443921 1807558800003840 49 NB :=
  (chkN_sound [] sk_nil 3 1287501443921 1807558800003840 49 NB (by decide +kernel) rfl (by decide))

private theorem near448 : Good 3 731654693 1022374886880 61 NB :=
  (chkN_sound [] sk_nil 3 731654693 1022374886880 61 NB (by decide +kernel) rfl (by decide))

private theorem near449 : Good 3 43167626887 60337157907368 61 NB :=
  (chkN_sound [] sk_nil 3 43167626887 60337157907368 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near450 : Good 4 12400927 17039581448 17 NB :=
  (good_split (chkN_sound [(3, 235617613, 340791628960, 21), (3, 4476734647, 6492080531688, 21), (3, 285221321, 408949954752, 25), (3, 150882078809, 216743476018560, 25), (3, 359626883, 511187443440, 31), (3, 10429179607, 14841475441208, 31), (3, 302446208603, 430419827376480, 31), (3, 384428737, 545266606336, 33), (3, 11917290847, 16920304377864, 33), (3, 369436016257, 524546475295232, 33)] (sk_cons near385 (sk_cons near401 (sk_cons near412 (sk_cons near414 (sk_cons near421 (sk_cons near427 (sk_cons near428 (sk_cons near435 (sk_cons near436 (sk_cons near437 sk_nil)))))))))) 4 12400927 17039581448 17 33 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 458834299, 647504095024, 39), (3, 20845958287, 29359198834904, 43), (3, 1287501443921, 1807558800003840, 49), (3, 731654693, 1022374886880, 61), (3, 43167626887, 60337157907368, 61)] (sk_cons near445 (sk_cons near446 (sk_cons near447 (sk_cons near448 (sk_cons near449 sk_nil))))) 4 12400927 17039581448 33 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 12400927 17039581448 63 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near451 : Good 2 329157805361 479834635960320 129 NB :=
  (good_split (chkN_sound [] sk_nil 2 329157805361 479834635960320 129 1849 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 329157805361 479834635960320 1849 NB (by decide +kernel) rfl (by decide)))

private theorem near452 : Good 2 406911617651 592295878763520 159 NB :=
  (chkN_sound [] sk_nil 2 406911617651 592295878763520 159 NB (by decide +kernel) rfl (by decide))

private theorem near453 : Good 2 422462380109 614788127324160 165 NB :=
  (chkN_sound [] sk_nil 2 422462380109 614788127324160 165 NB (by decide +kernel) rfl (by decide))

private theorem near454 : Good 2 717926866811 1042140849976320 279 NB :=
  (chkN_sound [] sk_nil 2 717926866811 1042140849976320 279 NB (by decide +kernel) rfl (by decide))

private theorem near455 : Good 2 733477629269 1064633098536960 285 NB :=
  (chkN_sound [] sk_nil 2 733477629269 1064633098536960 285 NB (by decide +kernel) rfl (by decide))

private theorem near456 : Good 2 749028391727 1087125347097600 291 NB :=
  (chkN_sound [] sk_nil 2 749028391727 1087125347097600 291 NB (by decide +kernel) rfl (by decide))

private theorem near457 : Good 2 811231441559 1177094341340160 315 NB :=
  (chkN_sound [] sk_nil 2 811231441559 1177094341340160 315 NB (by decide +kernel) rfl (by decide))

private theorem near458 : Good 2 873434491391 1267063335582720 339 NB :=
  (chkN_sound [] sk_nil 2 873434491391 1267063335582720 339 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near459 : Good 3 2591793743 3748708093440 21 NB :=
  (good_split (chkN_sound [(2, 329157805361, 479834635960320, 129), (2, 406911617651, 592295878763520, 159), (2, 422462380109, 614788127324160, 165)] (sk_cons near451 (sk_cons near452 (sk_cons near453 sk_nil))) 3 2591793743 3748708093440 21 201 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 717926866811, 1042140849976320, 279), (2, 733477629269, 1064633098536960, 285), (2, 749028391727, 1087125347097600, 291), (2, 811231441559, 1177094341340160, 315), (2, 873434491391, 1267063335582720, 339)] (sk_cons near454 (sk_cons near455 (sk_cons near456 (sk_cons near457 (sk_cons near458 sk_nil))))) 3 2591793743 3748708093440 201 343 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2591793743 3748708093440 343 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near460 : Good 2 156462495959 227921452081152 39 NB :=
  (good_split (chkN_sound [] sk_nil 2 156462495959 227921452081152 39 1491 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 156462495959 227921452081152 1491 NB (by decide +kernel) rfl (by decide)))

private theorem near461 : Good 2 334068572453 479834635960320 81 NB :=
  (chkN_sound [] sk_nil 2 334068572453 479834635960320 81 NB (by decide +kernel) rfl (by decide))

private theorem near462 : Good 2 33495660283547 48049440858476544 91 NB :=
  (chkN_sound [] sk_nil 2 33495660283547 48049440858476544 91 NB (by decide +kernel) rfl (by decide))

private theorem near463 : Good 2 43137133007507 61796703178739712 103 NB :=
  (chkN_sound [] sk_nil 2 43137133007507 61796703178739712 103 NB (by decide +kernel) rfl (by decide))

private theorem near464 : Good 2 435557759021 623785026748416 105 NB :=
  (chkN_sound [] sk_nil 2 435557759021 623785026748416 105 NB (by decide +kernel) rfl (by decide))

private theorem near465 : Good 3 4228716107 5997932949504 33 NB :=
  (chkN_sound [(2, 156462495959, 227921452081152, 39), (2, 334068572453, 479834635960320, 81), (2, 33495660283547, 48049440858476544, 91), (2, 43137133007507, 61796703178739712, 103), (2, 435557759021, 623785026748416, 105)] (sk_cons near460 (sk_cons near461 (sk_cons near462 (sk_cons near463 (sk_cons near464 sk_nil))))) 3 4228716107 5997932949504 33 NB (by decide +kernel) rfl (by decide))

private theorem near466 : Good 4 136410197 187435404672 17 NB :=
  (chkN_sound [(3, 2591793743, 3748708093440, 21), (3, 4228716107, 5997932949504, 33)] (sk_cons near459 (sk_cons near465 sk_nil)) 4 136410197 187435404672 17 NB (by decide +kernel) rfl (by decide))

private theorem near467 : Good 4 16505633837 22679684070240 17 NB :=
  (chkN_sound [] sk_nil 4 16505633837 22679684070240 17 NB (by decide +kernel) rfl (by decide))

private theorem near468 : Good 4 181561972207 249476524781384 17 NB :=
  (chkN_sound [] sk_nil 4 181561972207 249476524781384 17 NB (by decide +kernel) rfl (by decide))


private def Seed (b : ℕ) : Prop :=
  let u := 7 * 11 ^ b
  let s := 8744 * sigmaPE 11 b
  Good 4 u s 17 NB ∧ LG 4 u s 17

private lemma seed_of_checks {b u s : ℕ} (hu : 7 * 11 ^ b = u)
    (hs : 8744 * sigmaPE 11 b = s) (hinv : 1341 * u ≤ s)
    (hg : Good 4 u s 17 NB) (hl : lchk [] 4 u s 17 0 = true) : Seed b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact lchk_sound [] lsk_nil 4 u s 17 0 hl rfl (by decide) hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma seeds {b : ℕ} (hb : 2 ≤ b) (h : 729 * (7 * 11 ^ b) * 17 ^ 4 < NB) : Seed b := by
  have hb11 : b ≤ 11 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 * 11 ^ 12) * 17 ^ 4))
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hbig)))) h)
  interval_cases b
  · exact seed_of_checks (u := 847) (s := 1162952) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 9317) (s := 12801216) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near109 (by decide +kernel)
  · exact seed_of_checks (u := 102487) (s := 140822120) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near356 (by decide +kernel)
  · exact seed_of_checks (u := 1127357) (s := 1549052064) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 12400927) (s := 17039581448) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near450 (by decide +kernel)
  · exact seed_of_checks (u := 136410197) (s := 187435404672) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near466 (by decide +kernel)
  · exact seed_of_checks (u := 1500512167) (s := 2061789460136) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 16505633837) (s := 22679684070240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near467 (by decide +kernel)
  · exact seed_of_checks (u := 181561972207) (s := 249476524781384) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near468 (by decide +kernel)
  · exact seed_of_checks (u := 1997181694277) (s := 2744241772603968) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private lemma nd_zero {q b : ℕ} (hq : q.Prime) (hlo : 17 ≤ q) : ¬ q ∣ 729 * (7 * 11 ^ b) := by
  rw [show 729 * (7 * 11 ^ b) = 3 ^ 6 * 7 ^ 1 * 11 ^ b by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h | h
  · rcases hq.dvd_mul.mp h with h1 | h1
    · exact not_dvd_pow hq (by decide) (by omega) h1
    · exact not_dvd_pow hq (by decide) (by omega) h1
  · exact not_dvd_pow hq (by decide) (by omega) h

private lemma core {b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ} (hbl : 2 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 729 * ((7 * 11 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (729 * ((7 * 11 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (729 * ((7 * 11 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hb : 1 ≤ b := (by decide : 1 ≤ 2).trans hbl
  have hu0 : 91 ≤ 7 * 11 ^ b := by
    have h : 121 ≤ 11 ^ b := Nat.pow_le_pow_right (by decide : 0 < 11) hbl
    omega
  have hbase : 56133 ∣ 729 * (7 * 11 ^ b) := by
    rw [show 729 * (7 * 11 ^ b) = 5103 * 11 ^ b by ring]
    exact Nat.mul_dvd_mul_left 5103 (Nat.pow_dvd_pow 11 hb)
  have hcov : Cov (729 * (7 * 11 ^ b)) := by
    obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    rw [← mul_assoc]
    exact cov11 j
  have hsig : ∑ d ∈ (729 * (7 * 11 ^ b)).divisors, d = 8744 * sigmaPE 11 b := by
    rw [show 729 * (7 * 11 ^ b) = 5103 * 11 ^ b by ring, sig_mul_pow (by decide) (by decide), sig5103]
  have small : 729 * (7 * 11 ^ b) * 17 ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 729 * (7 * 11 ^ b) * 17 ^ 4 =
      729 * (7 * 11 ^ b * 17 * 17 * 17 * 17) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (hlo.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  obtain ⟨hg,hl⟩ := seeds hbl small
  exact core_gen hu0 hsig hcov hbase (fun q hq h => nd_zero hq h) hg hl
    hq1 hq2 hq3 hq4 hlo h12 h23 h34 he1 he2 he3 he4 hn hW hdef

end Eleven

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro xs ys ⟨hxs, hys, hlen⟩ _
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7', a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p11', b⟩, xs3, h11, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨_, rfl, _, hae⟩
  rcases h11 with ⟨_, rfl, hb, _⟩
  have ha : a = 1 := (hae rfl).symm
  have he3 : e3 = 6 := (he3_eq rfl).symm
  subst e3 a
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨h17, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hfirst : 17 ≤ q1 := by
    by_contra! ht
    change 15 ≤ q1 at h17
    interval_cases q1 <;> revert hq1 <;> decide
  have hn_eq : n = 729 * (7 * 11 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  exact Eleven.core hb hq1 hq2 hq3 hq4 hfirst h12 h23 h34 he1 he2 he3 he4 hn hW hdef

