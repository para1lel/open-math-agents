import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-
The size bound leaves 63 pairs (a,b) with a≥2, b≥1.
The proper divisors of 505197 = 3^8·7·11 cover [46,439493]. Lift via residues
modulo 11 and 7, then certify the four remaining lifts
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
private theorem near0 : Good 2 98344577947 1290437038154940 165 NB :=
  (chkN_sound [] sk_nil 2 98344577947 1290437038154940 165 NB (by decide +kernel) rfl (by decide))

private theorem near1 : Good 2 116444807017 1526492593914990 195 NB :=
  (chkN_sound [] sk_nil 2 116444807017 1526492593914990 195 NB (by decide +kernel) rfl (by decide))

private theorem near2 : Good 2 120064852831 1573703705067000 201 NB :=
  (chkN_sound [] sk_nil 2 120064852831 1573703705067000 201 NB (by decide +kernel) rfl (by decide))

private theorem near3 : Good 2 127304944459 1668125927371020 213 NB :=
  (chkN_sound [] sk_nil 2 127304944459 1668125927371020 213 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 2 138165081901 1809759260827050 231 NB :=
  (chkN_sound [] sk_nil 2 138165081901 1809759260827050 231 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 167125448413 2187448150043130 279 NB :=
  (chkN_sound [] sk_nil 2 167125448413 2187448150043130 279 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 170745494227 2234659261195140 285 NB :=
  (chkN_sound [] sk_nil 2 170745494227 2234659261195140 285 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 199705860739 2612348150411220 333 NB :=
  (chkN_sound [] sk_nil 2 199705860739 2612348150411220 333 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 246766456321 3226092595387350 411 NB :=
  (chkN_sound [] sk_nil 2 246766456321 3226092595387350 411 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near9 : Good 3 603340969 7868518525335 31 NB :=
  (good_split (chkN_sound [(2, 98344577947, 1290437038154940, 165), (2, 116444807017, 1526492593914990, 195), (2, 120064852831, 1573703705067000, 201), (2, 127304944459, 1668125927371020, 213), (2, 138165081901, 1809759260827050, 231), (2, 167125448413, 2187448150043130, 279), (2, 170745494227, 2234659261195140, 285), (2, 199705860739, 2612348150411220, 333)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 sk_nil)))))))) 3 603340969 7868518525335 31 333 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 246766456321, 3226092595387350, 411)] (sk_cons near8 sk_nil) 3 603340969 7868518525335 333 423 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 603340969 7868518525335 423 NB (by decide +kernel) rfl (by decide))))

private theorem near10 : Good 2 2824439233 37002815016960 129 NB :=
  (chkN_sound [] sk_nil 2 2824439233 37002815016960 129 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 3358191529 43940842832640 153 NB :=
  (chkN_sound [] sk_nil 2 3358191529 43940842832640 153 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 3491629603 45675349786560 159 NB :=
  (chkN_sound [] sk_nil 2 3491629603 45675349786560 159 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 3625067677 47409856740480 165 NB :=
  (chkN_sound [] sk_nil 2 3625067677 47409856740480 165 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 2 620242407631 8110843601022240 169 NB :=
  (chkN_sound [] sk_nil 2 620242407631 8110843601022240 169 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 665611352791 8702310472308960 175 NB :=
  (chkN_sound [] sk_nil 2 665611352791 8702310472308960 175 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 4292258047 56082391510080 195 NB :=
  (chkN_sound [] sk_nil 2 4292258047 56082391510080 195 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 4425696121 57816898464000 201 NB :=
  (chkN_sound [] sk_nil 2 4425696121 57816898464000 201 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 4692572269 61285912371840 213 NB :=
  (chkN_sound [] sk_nil 2 4692572269 61285912371840 213 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near19 : Good 3 22239679 289084492320 33 NB :=
  (good_split (chkN_sound [(2, 2824439233, 37002815016960, 129), (2, 3358191529, 43940842832640, 153), (2, 3491629603, 45675349786560, 159), (2, 3625067677, 47409856740480, 165), (2, 620242407631, 8110843601022240, 169), (2, 665611352791, 8702310472308960, 175), (2, 4292258047, 56082391510080, 195), (2, 4425696121, 57816898464000, 201), (2, 4692572269, 61285912371840, 213)] (sk_cons near10 (sk_cons near11 (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 sk_nil))))))))) 3 22239679 289084492320 33 221 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 22239679 289084492320 221 NB (by decide +kernel) rfl (by decide)))

private theorem near20 : Good 2 133808974453 1755230698463190 73 NB :=
  (chkN_sound [] sk_nil 2 133808974453 1755230698463190 73 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 2 2096986507 27463026770400 81 NB :=
  (chkN_sound [] sk_nil 2 2096986507 27463026770400 81 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 2 182862532237 2393746070874990 85 NB :=
  (chkN_sound [] sk_nil 2 182862532237 2393746070874990 85 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 2 2734045699 35701934801520 105 NB :=
  (chkN_sound [] sk_nil 2 2734045699 35701934801520 105 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 2 338942034277 4422577173538290 115 NB :=
  (chkN_sound [] sk_nil 2 338942034277 4422577173538290 115 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 2 3371104891 43940842832640 129 NB :=
  (chkN_sound [] sk_nil 2 3371104891 43940842832640 129 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 2 4008164083 52179750863760 153 NB :=
  (chkN_sound [] sk_nil 2 4008164083 52179750863760 153 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 2 4167428881 54239477871540 159 NB :=
  (chkN_sound [] sk_nil 2 4167428881 54239477871540 159 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 2 4326693679 56299204879320 165 NB :=
  (chkN_sound [] sk_nil 2 4326693679 56299204879320 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near29 : Good 3 26544133 343287834630 39 NB :=
  (good_split (chkN_sound [(2, 133808974453, 1755230698463190, 73), (2, 2096986507, 27463026770400, 81), (2, 182862532237, 2393746070874990, 85), (2, 2734045699, 35701934801520, 105), (2, 338942034277, 4422577173538290, 115), (2, 3371104891, 43940842832640, 129), (2, 4008164083, 52179750863760, 153), (2, 4167428881, 54239477871540, 159), (2, 4326693679, 56299204879320, 165)] (sk_cons near20 (sk_cons near21 (sk_cons near22 (sk_cons near23 (sk_cons near24 (sk_cons near25 (sk_cons near26 (sk_cons near27 (sk_cons near28 sk_nil))))))))) 3 26544133 343287834630 39 165 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 26544133 343287834630 165 NB (by decide +kernel) rfl (by decide)))

private theorem near30 : Good 2 73563836269 965054374268010 63 NB :=
  (chkN_sound [] sk_nil 2 73563836269 965054374268010 63 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 2 80799623443 1058446733068140 69 NB :=
  (chkN_sound [] sk_nil 2 80799623443 1058446733068140 69 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 2 88035410617 1151839091868270 75 NB :=
  (chkN_sound [] sk_nil 2 88035410617 1151839091868270 75 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 3 1205964529 15565393133355 43 NB :=
  (chkN_sound [(2, 73563836269, 965054374268010, 63), (2, 80799623443, 1058446733068140, 69), (2, 88035410617, 1151839091868270, 75)] (sk_cons near30 (sk_cons near31 (sk_cons near32 sk_nil))) 3 1205964529 15565393133355 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near34 : Good 3 1584756481 20389490598945 49 NB :=
  (good_split (chkN_sound [] sk_nil 3 1584756481 20389490598945 49 151 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1584756481 20389490598945 151 NB (by decide +kernel) rfl (by decide)))

private theorem near35 : Good 3 2497300729 31989005853285 61 NB :=
  (chkN_sound [] sk_nil 3 2497300729 31989005853285 61 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 3 43761949 560101203870 63 NB :=
  (chkN_sound [] sk_nil 3 43761949 560101203870 63 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 3 48066403 614304546180 69 NB :=
  (chkN_sound [] sk_nil 3 48066403 614304546180 69 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 3 52370857 668507888490 75 NB :=
  (chkN_sound [] sk_nil 3 52370857 668507888490 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near39 : Good 4 717409 9033890385 17 NB :=
  (good_split (chkN_sound [(3, 603340969, 7868518525335, 31), (3, 22239679, 289084492320, 33), (3, 26544133, 343287834630, 39), (3, 1205964529, 15565393133355, 43), (3, 1584756481, 20389490598945, 49), (3, 2497300729, 31989005853285, 61), (3, 43761949, 560101203870, 63), (3, 48066403, 614304546180, 69), (3, 52370857, 668507888490, 75)] (sk_cons near9 (sk_cons near19 (sk_cons near29 (sk_cons near33 (sk_cons near34 (sk_cons near35 (sk_cons near36 (sk_cons near37 (sk_cons near38 sk_nil))))))))) 4 717409 9033890385 17 97 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 717409 9033890385 97 NB (by decide +kernel) rfl (by decide)))

private theorem near40 : Good 2 422487181963 5526751357343424 159 NB :=
  (chkN_sound [] sk_nil 2 422487181963 5526751357343424 159 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 2 438633188917 5736627991166592 165 NB :=
  (chkN_sound [] sk_nil 2 438633188917 5736627991166592 165 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 2 519363223687 6786011160282432 195 NB :=
  (chkN_sound [] sk_nil 2 519363223687 6786011160282432 195 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 535509230641 6995887794105600 201 NB :=
  (chkN_sound [] sk_nil 2 535509230641 6995887794105600 201 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 567801244549 7415641061751936 213 NB :=
  (chkN_sound [] sk_nil 2 567801244549 7415641061751936 213 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near45 : Good 3 2691001159 34979438970528 33 NB :=
  (good_split (chkN_sound [(2, 422487181963, 5526751357343424, 159), (2, 438633188917, 5736627991166592, 165), (2, 519363223687, 6786011160282432, 195), (2, 535509230641, 6995887794105600, 201), (2, 567801244549, 7415641061751936, 213)] (sk_cons near40 (sk_cons near41 (sk_cons near42 (sk_cons near43 (sk_cons near44 sk_nil))))) 3 2691001159 34979438970528 33 253 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2691001159 34979438970528 253 NB (by decide +kernel) rfl (by decide)))

private theorem near46 : Good 2 253735367347 3323046702200160 81 NB :=
  (chkN_sound [] sk_nil 2 253735367347 3323046702200160 81 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 3 3211840093 41538083777502 39 NB :=
  (chkN_sound [(2, 253735367347, 3323046702200160, 81)] (sk_cons near46 sk_nil) 3 3211840093 41538083777502 39 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 4 86806489 1093107467829 17 NB :=
  (chkN_sound [(3, 2691001159, 34979438970528, 33), (3, 3211840093, 41538083777502, 39)] (sk_cons near45 (sk_cons near47 sk_nil)) 4 86806489 1093107467829 17 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 4 1270933805449 16004187257696157 17 NB :=
  (chkN_sound [] sk_nil 4 1270933805449 16004187257696157 17 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 3 1055840093 13819645444800 25 NB :=
  (chkN_sound [] sk_nil 3 1055840093 13819645444800 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near51 : Good 2 25134069653 329598598180800 91 NB :=
  (good_split (chkN_sound [] sk_nil 2 25134069653 329598598180800 91 1703 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 25134069653 329598598180800 1703 NB (by decide +kernel) rfl (by decide)))

private theorem near52 : Good 2 32368721693 423898933598400 103 NB :=
  (chkN_sound [] sk_nil 2 32368721693 423898933598400 103 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 2 326828579 4278898291200 105 NB :=
  (chkN_sound [] sk_nil 2 326828579 4278898291200 105 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 2 6499709758619 84946005460992000 129 NB :=
  (chkN_sound [] sk_nil 2 6499709758619 84946005460992000 129 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 2 517214159 6747493459200 165 NB :=
  (chkN_sound [] sk_nil 2 517214159 6747493459200 165 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 88494390677 1154356243809600 169 NB :=
  (chkN_sound [] sk_nil 2 88494390677 1154356243809600 169 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 2 612406949 7981791043200 195 NB :=
  (chkN_sound [] sk_nil 2 612406949 7981791043200 195 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 2 123144566237 1604874861969600 199 NB :=
  (chkN_sound [] sk_nil 2 123144566237 1604874861969600 199 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 631445507 8228650560000 201 NB :=
  (chkN_sound [] sk_nil 2 631445507 8228650560000 201 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near60 : Good 3 3173093 41143252800 31 NB :=
  (good_split (chkN_sound [(2, 25134069653, 329598598180800, 91), (2, 32368721693, 423898933598400, 103), (2, 326828579, 4278898291200, 105), (2, 6499709758619, 84946005460992000, 129)] (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 sk_nil)))) 3 3173093 41143252800 31 129 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 517214159, 6747493459200, 165), (2, 88494390677, 1154356243809600, 169), (2, 612406949, 7981791043200, 195), (2, 123144566237, 1604874861969600, 199), (2, 631445507, 8228650560000, 201)] (sk_cons near55 (sk_cons near56 (sk_cons near57 (sk_cons near58 (sk_cons near59 sk_nil))))) 3 3173093 41143252800 129 205 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3173093 41143252800 205 NB (by decide +kernel) rfl (by decide))))

private theorem near61 : Good 2 274862834939 3598700841715200 105 NB :=
  (chkN_sound [] sk_nil 2 274862834939 3598700841715200 105 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 2 515034244109 6712961185507200 195 NB :=
  (chkN_sound [] sk_nil 2 515034244109 6712961185507200 195 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 531045671387 6920578541760000 201 NB :=
  (chkN_sound [] sk_nil 2 531045671387 6920578541760000 201 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 563068525943 7335813254265600 213 NB :=
  (chkN_sound [] sk_nil 2 563068525943 7335813254265600 213 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near65 : Good 3 2668571213 34602892708800 31 NB :=
  (good_split (chkN_sound [(2, 274862834939, 3598700841715200, 105), (2, 515034244109, 6712961185507200, 195), (2, 531045671387, 6920578541760000, 201), (2, 563068525943, 7335813254265600, 213)] (sk_cons near61 (sk_cons near62 (sk_cons near63 (sk_cons near64 sk_nil)))) 3 2668571213 34602892708800 31 221 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2668571213 34602892708800 221 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near66 : Good 2 7836521 102787276800 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 7836521 102787276800 69 1789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7836521 102787276800 1789 2909 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7836521 102787276800 2909 3849 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7836521 102787276800 3849 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near67 : Good 2 35178142769 461514872832000 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 35178142769 461514872832000 69 1789 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 35178142769 461514872832000 1789 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near68 : Good 2 589610483 7728696268800 73 NB :=
  (good_split (chkN_sound [] sk_nil 2 589610483 7728696268800 73 1413 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 589610483 7728696268800 1413 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near69 : Good 2 8538299 111856742400 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 8538299 111856742400 75 1089 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8538299 111856742400 1089 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near70 : Good 2 45500595371 596196436992000 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 45500595371 596196436992000 75 1315 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 45500595371 596196436992000 1315 NB (by decide +kernel) rfl (by decide)))

private theorem near71 : Good 2 9240077 120926208000 81 NB :=
  (chkN_sound [] sk_nil 2 9240077 120926208000 81 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 57667320557 754821390336000 81 NB :=
  (chkN_sound [] sk_nil 2 57667320557 754821390336000 81 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 805758107 10540230604800 85 NB :=
  (chkN_sound [] sk_nil 2 805758107 10540230604800 85 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 1193139563 15573784012800 103 NB :=
  (chkN_sound [] sk_nil 2 1193139563 15573784012800 103 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 2 12047189 157204070400 105 NB :=
  (chkN_sound [] sk_nil 2 12047189 157204070400 105 NB (by decide +kernel) rfl (by decide))

private theorem near76 : Good 2 127808628101 1667935186944000 105 NB :=
  (chkN_sound [] sk_nil 2 127808628101 1667935186944000 105 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 2 17661413 229759795200 153 NB :=
  (chkN_sound [] sk_nil 2 17661413 229759795200 153 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 18363191 238829260800 159 NB :=
  (chkN_sound [] sk_nil 2 18363191 238829260800 159 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 452634294959 5887141278720000 159 NB :=
  (chkN_sound [] sk_nil 2 452634294959 5887141278720000 159 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 2 19064969 247898726400 165 NB :=
  (chkN_sound [] sk_nil 2 19064969 247898726400 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near81 : Good 3 116963 1511577600 33 NB :=
  (good_split (chkN_sound [(2, 7836521, 102787276800, 69), (2, 35178142769, 461514872832000, 69), (2, 589610483, 7728696268800, 73), (2, 8538299, 111856742400, 75), (2, 45500595371, 596196436992000, 75), (2, 9240077, 120926208000, 81), (2, 57667320557, 754821390336000, 81), (2, 805758107, 10540230604800, 85), (2, 1193139563, 15573784012800, 103), (2, 12047189, 157204070400, 105), (2, 127808628101, 1667935186944000, 105)] (sk_cons near66 (sk_cons near67 (sk_cons near68 (sk_cons near69 (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 (sk_cons near74 (sk_cons near75 (sk_cons near76 sk_nil))))))))))) 3 116963 1511577600 33 105 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 17661413, 229759795200, 153), (2, 18363191, 238829260800, 159), (2, 452634294959, 5887141278720000, 159), (2, 19064969, 247898726400, 165)] (sk_cons near77 (sk_cons near78 (sk_cons near79 (sk_cons near80 sk_nil)))) 3 116963 1511577600 105 165 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 116963 1511577600 165 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near82 : Good 2 8205305339 107606186188800 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 8205305339 107606186188800 75 1743 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8205305339 107606186188800 1743 2709 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8205305339 107606186188800 2709 NB (by decide +kernel) rfl (by decide))))

private theorem near83 : Good 2 8879713997 116331012096000 81 NB :=
  (chkN_sound [] sk_nil 2 8879713997 116331012096000 81 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 2 11577348629 151230315724800 105 NB :=
  (chkN_sound [] sk_nil 2 11577348629 151230315724800 105 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 2 1435254025667 18733655360409600 115 NB :=
  (chkN_sound [] sk_nil 2 1435254025667 18733655360409600 115 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 14274983261 186129619353600 129 NB :=
  (chkN_sound [] sk_nil 2 14274983261 186129619353600 129 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 1928921163323 25146402402201600 133 NB :=
  (chkN_sound [] sk_nil 2 1928921163323 25146402402201600 133 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 2 16972617893 221028922982400 153 NB :=
  (chkN_sound [] sk_nil 2 16972617893 221028922982400 153 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 17647026551 229753748889600 159 NB :=
  (chkN_sound [] sk_nil 2 17647026551 229753748889600 159 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 2 18321435209 238478574796800 165 NB :=
  (chkN_sound [] sk_nil 2 18321435209 238478574796800 165 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 2 3134763843827 40798740079718400 169 NB :=
  (chkN_sound [] sk_nil 2 3134763843827 40798740079718400 169 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near92 : Good 3 112401443 1454137651200 33 NB :=
  (good_split (chkN_sound [(2, 8205305339, 107606186188800, 75), (2, 8879713997, 116331012096000, 81), (2, 11577348629, 151230315724800, 105), (2, 1435254025667, 18733655360409600, 115), (2, 14274983261, 186129619353600, 129), (2, 1928921163323, 25146402402201600, 133), (2, 16972617893, 221028922982400, 153), (2, 17647026551, 229753748889600, 159), (2, 18321435209, 238478574796800, 165), (2, 3134763843827, 40798740079718400, 169)] (sk_cons near82 (sk_cons near83 (sk_cons near84 (sk_cons near85 (sk_cons near86 (sk_cons near87 (sk_cons near88 (sk_cons near89 (sk_cons near90 (sk_cons near91 sk_nil)))))))))) 3 112401443 1454137651200 33 169 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 112401443 1454137651200 169 NB (by decide +kernel) rfl (by decide)))

private theorem near93 : Good 2 485951081 6356089334400 61 NB :=
  (chkN_sound [] sk_nil 2 485951081 6356089334400 61 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 2 1932893249441 25267483452432000 63 NB :=
  (chkN_sound [] sk_nil 2 1932893249441 25267483452432000 63 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 2 9353267 122059891200 69 NB :=
  (chkN_sound [] sk_nil 2 9353267 122059891200 69 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 2 41986815563 548048911488000 69 NB :=
  (chkN_sound [] sk_nil 2 41986815563 548048911488000 69 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 2 2813116642721 36719278864694400 69 NB :=
  (chkN_sound [] sk_nil 2 2813116642721 36719278864694400 69 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 2 703728641 9177826819200 73 NB :=
  (chkN_sound [] sk_nil 2 703728641 9177826819200 73 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 2 11028479 143599872000 81 NB :=
  (chkN_sound [] sk_nil 2 11028479 143599872000 81 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 2 68828737439 896350401024000 81 NB :=
  (chkN_sound [] sk_nil 2 68828737439 896350401024000 81 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 2 5437470257681 70811683475894400 81 NB :=
  (chkN_sound [] sk_nil 2 5437470257681 70811683475894400 81 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 2 961711289 12516523843200 85 NB :=
  (chkN_sound [] sk_nil 2 961711289 12516523843200 85 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 2 6625229069921 86226483535670400 85 NB :=
  (chkN_sound [] sk_nil 2 6625229069921 86226483535670400 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near104 : Good 3 139601 1794998400 39 NB :=
  (good_split (chkN_sound [(2, 485951081, 6356089334400, 61), (2, 1932893249441, 25267483452432000, 63), (2, 9353267, 122059891200, 69), (2, 41986815563, 548048911488000, 69), (2, 2813116642721, 36719278864694400, 69), (2, 703728641, 9177826819200, 73), (2, 11028479, 143599872000, 81), (2, 68828737439, 896350401024000, 81), (2, 5437470257681, 70811683475894400, 81), (2, 961711289, 12516523843200, 85), (2, 6625229069921, 86226483535670400, 85)] (sk_cons near93 (sk_cons near94 (sk_cons near95 (sk_cons near96 (sk_cons near97 (sk_cons near98 (sk_cons near99 (sk_cons near100 (sk_cons near101 (sk_cons near102 (sk_cons near103 sk_nil))))))))))) 3 139601 1794998400 39 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 139601 1794998400 85 NB (by decide +kernel) rfl (by decide)))

private theorem near105 : Good 2 12804622523 167222050944000 69 NB :=
  (chkN_sound [] sk_nil 2 12804622523 167222050944000 69 NB (by decide +kernel) rfl (by decide))

private theorem near106 : Good 2 15097987751 196731824640000 81 NB :=
  (chkN_sound [] sk_nil 2 15097987751 196731824640000 81 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 2 1316582754641 17147637665184000 85 NB :=
  (chkN_sound [] sk_nil 2 1316582754641 17147637665184000 85 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 2 1513812164249 19700233089888000 91 NB :=
  (chkN_sound [] sk_nil 2 1513812164249 19700233089888000 91 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 2 1949551557569 25336599865824000 103 NB :=
  (chkN_sound [] sk_nil 2 1949551557569 25336599865824000 103 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 2 19684718207 255751372032000 105 NB :=
  (chkN_sound [] sk_nil 2 19684718207 255751372032000 105 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 2 2440331716361 31681201210464000 115 NB :=
  (chkN_sound [] sk_nil 2 2440331716361 31681201210464000 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near112 : Good 3 191113769 2459147808000 39 NB :=
  (good_split (chkN_sound [(2, 12804622523, 167222050944000, 69), (2, 15097987751, 196731824640000, 81), (2, 1316582754641, 17147637665184000, 85), (2, 1513812164249, 19700233089888000, 91), (2, 1949551557569, 25336599865824000, 103), (2, 19684718207, 255751372032000, 105), (2, 2440331716361, 31681201210464000, 115)] (sk_cons near105 (sk_cons near106 (sk_cons near107 (sk_cons near108 (sk_cons near109 (sk_cons near110 (sk_cons near111 sk_nil))))))) 3 191113769 2459147808000 39 119 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 191113769 2459147808000 119 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near113 : Good 2 14010390317 183694987444800 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 14010390317 183694987444800 49 1533 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 14010390317 183694987444800 1533 NB (by decide +kernel) rfl (by decide)))

private theorem near114 : Good 2 424941671 5534452435200 69 NB :=
  (chkN_sound [] sk_nil 2 424941671 5534452435200 69 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 2 31972103933 416141989723200 73 NB :=
  (chkN_sound [] sk_nil 2 31972103933 416141989723200 73 NB (by decide +kernel) rfl (by decide))

private theorem near116 : Good 2 462996149 6022786473600 75 NB :=
  (chkN_sound [] sk_nil 2 462996149 6022786473600 75 NB (by decide +kernel) rfl (by decide))

private theorem near117 : Good 2 501050627 6511120512000 81 NB :=
  (chkN_sound [] sk_nil 2 501050627 6511120512000 81 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 2 3127056963107 40642414235904000 81 NB :=
  (chkN_sound [] sk_nil 2 3127056963107 40642414235904000 81 NB (by decide +kernel) rfl (by decide))

private theorem near119 : Good 2 43692883157 567525541627200 85 NB :=
  (chkN_sound [] sk_nil 2 43692883157 567525541627200 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near120 : Good 3 6342413 81389006400 43 NB :=
  (good_split (chkN_sound [(2, 14010390317, 183694987444800, 49), (2, 424941671, 5534452435200, 69), (2, 31972103933, 416141989723200, 73), (2, 462996149, 6022786473600, 75), (2, 501050627, 6511120512000, 81), (2, 3127056963107, 40642414235904000, 81), (2, 43692883157, 567525541627200, 85)] (sk_cons near113 (sk_cons near114 (sk_cons near115 (sk_cons near116 (sk_cons near117 (sk_cons near118 (sk_cons near119 sk_nil))))))) 3 6342413 81389006400 43 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 6342413 81389006400 85 NB (by decide +kernel) rfl (by decide)))

private theorem near121 : Good 3 10661596253 136816903704000 43 NB :=
  (chkN_sound [] sk_nil 3 10661596253 136816903704000 43 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 3 12899136173 165338294596800 45 NB :=
  (chkN_sound [] sk_nil 3 12899136173 165338294596800 45 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 57416763173 743415639844800 85 NB :=
  (chkN_sound [] sk_nil 2 57416763173 743415639844800 85 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 66018025997 854080408833600 91 NB :=
  (chkN_sound [] sk_nil 2 66018025997 854080408833600 91 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 2 85020815957 1098438453652800 103 NB :=
  (chkN_sound [] sk_nil 2 85020815957 1098438453652800 103 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 2 858459371 11087799590400 105 NB :=
  (chkN_sound [] sk_nil 2 858459371 11087799590400 105 NB (by decide +kernel) rfl (by decide))

private theorem near127 : Good 2 9107395466939 117641553654144000 105 NB :=
  (chkN_sound [] sk_nil 2 9107395466939 117641553654144000 105 NB (by decide +kernel) rfl (by decide))

private theorem near128 : Good 2 106423958333 1373501174260800 115 NB :=
  (chkN_sound [] sk_nil 2 106423958333 1373501174260800 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near129 : Good 3 8334557 106613457600 49 NB :=
  (good_split (chkN_sound [(2, 57416763173, 743415639844800, 85), (2, 66018025997, 854080408833600, 91), (2, 85020815957, 1098438453652800, 103), (2, 858459371, 11087799590400, 105), (2, 9107395466939, 117641553654144000, 105), (2, 106423958333, 1373501174260800, 115)] (sk_cons near123 (sk_cons near124 (sk_cons near125 (sk_cons near126 (sk_cons near127 (sk_cons near128 sk_nil)))))) 3 8334557 106613457600 49 115 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 8334557 106613457600 115 NB (by decide +kernel) rfl (by decide)))

private theorem near130 : Good 3 13133813 167265508800 61 NB :=
  (chkN_sound [] sk_nil 3 13133813 167265508800 61 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 3 230153 2928681600 63 NB :=
  (chkN_sound [] sk_nil 3 230153 2928681600 63 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 3 1134778799 14422339776000 69 NB :=
  (chkN_sound [] sk_nil 3 1134778799 14422339776000 69 NB (by decide +kernel) rfl (by decide))

private theorem near133 : Good 3 19019693 241521758400 73 NB :=
  (chkN_sound [] sk_nil 3 19019693 241521758400 73 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 3 275429 3495523200 75 NB :=
  (chkN_sound [] sk_nil 3 275429 3495523200 75 NB (by decide +kernel) rfl (by decide))

private theorem near135 : Good 3 1467761141 18631138656000 75 NB :=
  (chkN_sound [] sk_nil 3 1467761141 18631138656000 75 NB (by decide +kernel) rfl (by decide))

private theorem near136 : Good 3 107146563293 1360073169124800 75 NB :=
  (chkN_sound [] sk_nil 3 107146563293 1360073169124800 75 NB (by decide +kernel) rfl (by decide))

private theorem near137 : Good 3 298067 3778944000 81 NB :=
  (chkN_sound [] sk_nil 3 298067 3778944000 81 NB (by decide +kernel) rfl (by decide))

private theorem near138 : Good 3 146958655613 1863465354628800 81 NB :=
  (chkN_sound [] sk_nil 3 146958655613 1863465354628800 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near139 : Good 4 3773 47236800 17 NB :=
  (good_split (chkN_sound [(3, 1055840093, 13819645444800, 25), (3, 3173093, 41143252800, 31), (3, 2668571213, 34602892708800, 31), (3, 116963, 1511577600, 33), (3, 112401443, 1454137651200, 33), (3, 139601, 1794998400, 39), (3, 191113769, 2459147808000, 39), (3, 6342413, 81389006400, 43), (3, 10661596253, 136816903704000, 43), (3, 12899136173, 165338294596800, 45)] (sk_cons near50 (sk_cons near60 (sk_cons near65 (sk_cons near81 (sk_cons near92 (sk_cons near104 (sk_cons near112 (sk_cons near120 (sk_cons near121 (sk_cons near122 sk_nil)))))))))) 4 3773 47236800 17 45 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 8334557, 106613457600, 49), (3, 13133813, 167265508800, 61), (3, 230153, 2928681600, 63), (3, 1134778799, 14422339776000, 69), (3, 19019693, 241521758400, 73), (3, 275429, 3495523200, 75), (3, 1467761141, 18631138656000, 75), (3, 107146563293, 1360073169124800, 75), (3, 298067, 3778944000, 81), (3, 146958655613, 1863465354628800, 81)] (sk_cons near129 (sk_cons near130 (sk_cons near131 (sk_cons near132 (sk_cons near133 (sk_cons near134 (sk_cons near135 (sk_cons near136 (sk_cons near137 (sk_cons near138 sk_nil)))))))))) 4 3773 47236800 45 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 3773 47236800 81 NB (by decide +kernel) rfl (by decide))))

private theorem near140 : Good 2 104048892563 1365297700915200 273 NB :=
  (chkN_sound [] sk_nil 2 104048892563 1365297700915200 273 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 2 106352558081 1395414561964800 279 NB :=
  (chkN_sound [] sk_nil 2 106352558081 1395414561964800 279 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 2 108656223599 1425531423014400 285 NB :=
  (chkN_sound [] sk_nil 2 108656223599 1425531423014400 285 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 2 127085547743 1666466311411200 333 NB :=
  (chkN_sound [] sk_nil 2 127085547743 1666466311411200 333 NB (by decide +kernel) rfl (by decide))

private theorem near144 : Good 2 129389213261 1696583172460800 339 NB :=
  (chkN_sound [] sk_nil 2 129389213261 1696583172460800 339 NB (by decide +kernel) rfl (by decide))

private theorem near145 : Good 2 138603875333 1817050616659200 363 NB :=
  (chkN_sound [] sk_nil 2 138603875333 1817050616659200 363 NB (by decide +kernel) rfl (by decide))

private theorem near146 : Good 2 140907540851 1847167477708800 369 NB :=
  (chkN_sound [] sk_nil 2 140907540851 1847167477708800 369 NB (by decide +kernel) rfl (by decide))

private theorem near147 : Good 2 145514871887 1907401199808000 381 NB :=
  (chkN_sound [] sk_nil 2 145514871887 1907401199808000 381 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 2 152425868441 1997751782956800 399 NB :=
  (chkN_sound [] sk_nil 2 152425868441 1997751782956800 399 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 157033199477 2057985505056000 411 NB :=
  (chkN_sound [] sk_nil 2 157033199477 2057985505056000 411 NB (by decide +kernel) rfl (by decide))

private theorem near150 : Good 2 186980851211 2449504698700800 489 NB :=
  (chkN_sound [] sk_nil 2 186980851211 2449504698700800 489 NB (by decide +kernel) rfl (by decide))

private theorem near151 : Good 2 189284516729 2479621559750400 495 NB :=
  (chkN_sound [] sk_nil 2 189284516729 2479621559750400 495 NB (by decide +kernel) rfl (by decide))

private theorem near152 : Good 2 191588182247 2509738420800000 501 NB :=
  (chkN_sound [] sk_nil 2 191588182247 2509738420800000 501 NB (by decide +kernel) rfl (by decide))

private theorem near153 : Good 2 200802844319 2630205864998400 525 NB :=
  (chkN_sound [] sk_nil 2 200802844319 2630205864998400 525 NB (by decide +kernel) rfl (by decide))

private theorem near154 : Good 2 203106509837 2660322726048000 531 NB :=
  (chkN_sound [] sk_nil 2 203106509837 2660322726048000 531 NB (by decide +kernel) rfl (by decide))

private theorem near155 : Good 2 207713840873 2720556448147200 543 NB :=
  (chkN_sound [] sk_nil 2 207713840873 2720556448147200 543 NB (by decide +kernel) rfl (by decide))

private theorem near156 : Good 2 210017506391 2750673309196800 549 NB :=
  (chkN_sound [] sk_nil 2 210017506391 2750673309196800 549 NB (by decide +kernel) rfl (by decide))

private theorem near157 : Good 2 221535833981 2901257614444800 579 NB :=
  (chkN_sound [] sk_nil 2 221535833981 2901257614444800 579 NB (by decide +kernel) rfl (by decide))

private theorem near158 : Good 2 226143165017 2961491336544000 591 NB :=
  (chkN_sound [] sk_nil 2 226143165017 2961491336544000 591 NB (by decide +kernel) rfl (by decide))

private theorem near159 : Good 2 233054161571 3051841919692800 609 NB :=
  (chkN_sound [] sk_nil 2 233054161571 3051841919692800 609 NB (by decide +kernel) rfl (by decide))

private theorem near160 : Good 2 265305478823 3473477974387200 693 NB :=
  (chkN_sound [] sk_nil 2 265305478823 3473477974387200 693 NB (by decide +kernel) rfl (by decide))

private theorem near161 : Good 2 272216475377 3563828557536000 711 NB :=
  (chkN_sound [] sk_nil 2 272216475377 3563828557536000 711 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near162 : Good 3 383944253 5019476841600 31 NB :=
  (good_split (chkN_sound [(2, 104048892563, 1365297700915200, 273), (2, 106352558081, 1395414561964800, 279), (2, 108656223599, 1425531423014400, 285), (2, 127085547743, 1666466311411200, 333), (2, 129389213261, 1696583172460800, 339), (2, 138603875333, 1817050616659200, 363), (2, 140907540851, 1847167477708800, 369), (2, 145514871887, 1907401199808000, 381), (2, 152425868441, 1997751782956800, 399), (2, 157033199477, 2057985505056000, 411)] (sk_cons near140 (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 (sk_cons near145 (sk_cons near146 (sk_cons near147 (sk_cons near148 (sk_cons near149 sk_nil)))))))))) 3 383944253 5019476841600 31 411 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 186980851211, 2449504698700800, 489), (2, 189284516729, 2479621559750400, 495), (2, 191588182247, 2509738420800000, 501), (2, 200802844319, 2630205864998400, 525), (2, 203106509837, 2660322726048000, 531), (2, 207713840873, 2720556448147200, 543), (2, 210017506391, 2750673309196800, 549), (2, 221535833981, 2901257614444800, 579), (2, 226143165017, 2961491336544000, 591), (2, 233054161571, 3051841919692800, 609)] (sk_cons near150 (sk_cons near151 (sk_cons near152 (sk_cons near153 (sk_cons near154 (sk_cons near155 (sk_cons near156 (sk_cons near157 (sk_cons near158 (sk_cons near159 sk_nil)))))))))) 3 383944253 5019476841600 411 609 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 265305478823, 3473477974387200, 693), (2, 272216475377, 3563828557536000, 711)] (sk_cons near160 (sk_cons near161 sk_nil)) 3 383944253 5019476841600 609 711 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 383944253 5019476841600 711 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near163 : Good 2 2137030973 28030695014400 153 NB :=
  (good_split (chkN_sound [] sk_nil 2 2137030973 28030695014400 153 1873 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2137030973 28030695014400 1873 3111 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2137030973 28030695014400 3111 4059 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2137030973 28030695014400 4059 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near164 : Good 2 2221946111 29137169817600 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 2221946111 29137169817600 159 1713 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2221946111 29137169817600 1713 2679 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2221946111 29137169817600 2679 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near165 : Good 2 2306861249 30243644620800 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 2306861249 30243644620800 165 1539 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2306861249 30243644620800 1539 NB (by decide +kernel) rfl (by decide)))

private theorem near166 : Good 2 2731436939 35776018636800 195 NB :=
  (chkN_sound [] sk_nil 2 2731436939 35776018636800 195 NB (by decide +kernel) rfl (by decide))

private theorem near167 : Good 2 2816352077 36882493440000 201 NB :=
  (chkN_sound [] sk_nil 2 2816352077 36882493440000 201 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 2 2986182353 39095443046400 213 NB :=
  (chkN_sound [] sk_nil 2 2986182353 39095443046400 213 NB (by decide +kernel) rfl (by decide))

private theorem near169 : Good 2 3240927767 42414867456000 231 NB :=
  (chkN_sound [] sk_nil 2 3240927767 42414867456000 231 NB (by decide +kernel) rfl (by decide))

private theorem near170 : Good 2 808406266283 10578083531059200 241 NB :=
  (chkN_sound [] sk_nil 2 808406266283 10578083531059200 241 NB (by decide +kernel) rfl (by decide))

private theorem near171 : Good 2 891623101523 11664642187801600 253 NB :=
  (chkN_sound [] sk_nil 2 891623101523 11664642187801600 253 NB (by decide +kernel) rfl (by decide))

private theorem near172 : Good 2 4005164009 52373140684800 285 NB :=
  (chkN_sound [] sk_nil 2 4005164009 52373140684800 285 NB (by decide +kernel) rfl (by decide))

private theorem near173 : Good 2 4090079147 53479615488000 291 NB :=
  (chkN_sound [] sk_nil 2 4090079147 53479615488000 291 NB (by decide +kernel) rfl (by decide))

private theorem near174 : Good 2 1214979947027 15885843162009600 295 NB :=
  (chkN_sound [] sk_nil 2 1214979947027 15885843162009600 295 NB (by decide +kernel) rfl (by decide))

private theorem near175 : Good 2 5788381907 75609111552000 411 NB :=
  (chkN_sound [] sk_nil 2 5788381907 75609111552000 411 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near176 : Good 3 14152523 184412467200 33 NB :=
  (good_split (chkN_sound [(2, 2137030973, 28030695014400, 153), (2, 2221946111, 29137169817600, 159), (2, 2306861249, 30243644620800, 165), (2, 2731436939, 35776018636800, 195), (2, 2816352077, 36882493440000, 201), (2, 2986182353, 39095443046400, 213), (2, 3240927767, 42414867456000, 231), (2, 808406266283, 10578083531059200, 241), (2, 891623101523, 11664642187801600, 253)] (sk_cons near163 (sk_cons near164 (sk_cons near165 (sk_cons near166 (sk_cons near167 (sk_cons near168 (sk_cons near169 (sk_cons near170 (sk_cons near171 sk_nil))))))))) 3 14152523 184412467200 33 255 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 4005164009, 52373140684800, 285), (2, 4090079147, 53479615488000, 291), (2, 1214979947027, 15885843162009600, 295)] (sk_cons near172 (sk_cons near173 (sk_cons near174 sk_nil))) 3 14152523 184412467200 255 301 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 5788381907, 75609111552000, 411)] (sk_cons near175 sk_nil) 3 14152523 184412467200 301 NB (by decide +kernel) rfl (by decide))))

private theorem near177 : Good 2 133799322041 1754327326252800 91 NB :=
  (chkN_sound [] sk_nil 2 133799322041 1754327326252800 91 NB (by decide +kernel) rfl (by decide))

private theorem near178 : Good 2 172312445921 2256251958854400 103 NB :=
  (chkN_sound [] sk_nil 2 172312445921 2256251958854400 103 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 2 1739847263 22774939699200 105 NB :=
  (chkN_sound [] sk_nil 2 1739847263 22774939699200 105 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 2 289878824081 3786990694406400 133 NB :=
  (chkN_sound [] sk_nil 2 289878824081 3786990694406400 133 NB (by decide +kernel) rfl (by decide))

private theorem near181 : Good 2 2550649871 33286450329600 153 NB :=
  (chkN_sound [] sk_nil 2 2550649871 33286450329600 153 NB (by decide +kernel) rfl (by decide))

private theorem near182 : Good 2 2652000197 34600389158400 159 NB :=
  (chkN_sound [] sk_nil 2 2652000197 34600389158400 159 NB (by decide +kernel) rfl (by decide))

private theorem near183 : Good 2 2753350523 35914327987200 165 NB :=
  (chkN_sound [] sk_nil 2 2753350523 35914327987200 165 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 2 471093206969 6144196953273600 169 NB :=
  (chkN_sound [] sk_nil 2 471093206969 6144196953273600 169 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 2 505552317809 6592250093894400 175 NB :=
  (chkN_sound [] sk_nil 2 505552317809 6592250093894400 175 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 2 3260102153 42484022131200 195 NB :=
  (chkN_sound [] sk_nil 2 3260102153 42484022131200 195 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near187 : Good 3 16891721 218989804800 39 NB :=
  (good_split (chkN_sound [(2, 133799322041, 1754327326252800, 91), (2, 172312445921, 2256251958854400, 103), (2, 1739847263, 22774939699200, 105), (2, 289878824081, 3786990694406400, 133), (2, 2550649871, 33286450329600, 153), (2, 2652000197, 34600389158400, 159), (2, 2753350523, 35914327987200, 165), (2, 471093206969, 6144196953273600, 169), (2, 505552317809, 6592250093894400, 175), (2, 3260102153, 42484022131200, 195)] (sk_cons near177 (sk_cons near178 (sk_cons near179 (sk_cons near180 (sk_cons near181 (sk_cons near182 (sk_cons near183 (sk_cons near184 (sk_cons near185 (sk_cons near186 sk_nil)))))))))) 3 16891721 218989804800 39 195 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 16891721 218989804800 195 NB (by decide +kernel) rfl (by decide)))

private theorem near188 : Good 2 56022534029 734779949779200 75 NB :=
  (chkN_sound [] sk_nil 2 56022534029 734779949779200 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near189 : Good 2 60627125867 794356702464000 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 60627125867 794356702464000 81 1285 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 60627125867 794356702464000 1285 NB (by decide +kernel) rfl (by decide)))

private theorem near190 : Good 3 767431973 9929458780800 43 NB :=
  (chkN_sound [(2, 56022534029, 734779949779200, 75), (2, 60627125867, 794356702464000, 81)] (sk_cons near188 (sk_cons near189 sk_nil)) 3 767431973 9929458780800 43 NB (by decide +kernel) rfl (by decide))

private theorem near191 : Good 2 67568253599 884465244249600 69 NB :=
  (chkN_sound [] sk_nil 2 67568253599 884465244249600 69 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 2 103873583891 1352711550028800 105 NB :=
  (chkN_sound [] sk_nil 2 103873583891 1352711550028800 105 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 2 128077137419 1664875753881600 129 NB :=
  (chkN_sound [] sk_nil 2 128077137419 1664875753881600 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near194 : Good 3 1008481397 13006841827200 49 NB :=
  (good_split (chkN_sound [(2, 67568253599, 884465244249600, 69), (2, 103873583891, 1352711550028800, 105), (2, 128077137419, 1664875753881600, 129)] (sk_cons near191 (sk_cons near192 (sk_cons near193 sk_nil))) 3 1008481397 13006841827200 49 145 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1008481397 13006841827200 145 NB (by decide +kernel) rfl (by decide)))

private theorem near195 : Good 3 1589191373 20406392073600 61 NB :=
  (chkN_sound [] sk_nil 3 1589191373 20406392073600 61 NB (by decide +kernel) rfl (by decide))

private theorem near196 : Good 3 30587711 391876492800 69 NB :=
  (chkN_sound [] sk_nil 3 30587711 391876492800 69 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 3 33326909 426453830400 75 NB :=
  (chkN_sound [] sk_nil 3 33326909 426453830400 75 NB (by decide +kernel) rfl (by decide))

private theorem near198 : Good 3 36066107 461031168000 81 NB :=
  (chkN_sound [] sk_nil 3 36066107 461031168000 81 NB (by decide +kernel) rfl (by decide))

private theorem near199 : Good 4 456533 5762889600 17 NB :=
  (chkN_sound [(3, 383944253, 5019476841600, 31), (3, 14152523, 184412467200, 33), (3, 16891721, 218989804800, 39), (3, 767431973, 9929458780800, 43), (3, 1008481397, 13006841827200, 49), (3, 1589191373, 20406392073600, 61), (3, 30587711, 391876492800, 69), (3, 33326909, 426453830400, 75), (3, 36066107, 461031168000, 81)] (sk_cons near162 (sk_cons near176 (sk_cons near187 (sk_cons near190 (sk_cons near194 (sk_cons near195 (sk_cons near196 (sk_cons near197 (sk_cons near198 sk_nil))))))))) 4 456533 5762889600 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near200 : Good 2 30728779697 403196791920000 213 NB :=
  (good_split (chkN_sound [] sk_nil 2 30728779697 403196791920000 213 1933 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 30728779697 403196791920000 1933 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near201 : Good 2 33350192183 437430481800000 231 NB :=
  (good_split (chkN_sound [] sk_nil 2 33350192183 437430481800000 231 1951 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 33350192183 437430481800000 1951 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near202 : Good 2 39466821317 517309091520000 273 NB :=
  (good_split (chkN_sound [] sk_nil 2 39466821317 517309091520000 273 1533 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 39466821317 517309091520000 1533 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near203 : Good 2 40340625479 528720321480000 279 NB :=
  (good_split (chkN_sound [] sk_nil 2 40340625479 528720321480000 279 1483 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 40340625479 528720321480000 1483 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near204 : Good 2 41214429641 540131551440000 285 NB :=
  (good_split (chkN_sound [] sk_nil 2 41214429641 540131551440000 285 1465 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 41214429641 540131551440000 1465 NB (by decide +kernel) rfl (by decide)))

private theorem near205 : Good 2 45583450451 597187701240000 315 NB :=
  (chkN_sound [] sk_nil 2 45583450451 597187701240000 315 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 2 48204862937 631421391120000 333 NB :=
  (chkN_sound [] sk_nil 2 48204862937 631421391120000 333 NB (by decide +kernel) rfl (by decide))

private theorem near207 : Good 2 49078667099 642832621080000 339 NB :=
  (chkN_sound [] sk_nil 2 49078667099 642832621080000 339 NB (by decide +kernel) rfl (by decide))

private theorem near208 : Good 2 52573883747 688477540920000 363 NB :=
  (chkN_sound [] sk_nil 2 52573883747 688477540920000 363 NB (by decide +kernel) rfl (by decide))

private theorem near209 : Good 2 53447687909 699888770880000 369 NB :=
  (chkN_sound [] sk_nil 2 53447687909 699888770880000 369 NB (by decide +kernel) rfl (by decide))

private theorem near210 : Good 2 55195296233 722711230800000 381 NB :=
  (chkN_sound [] sk_nil 2 55195296233 722711230800000 381 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 2 61311925367 802589840520000 423 NB :=
  (chkN_sound [] sk_nil 2 61311925367 802589840520000 423 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 2 66554750339 871057220280000 459 NB :=
  (chkN_sound [] sk_nil 2 66554750339 871057220280000 459 NB (by decide +kernel) rfl (by decide))

private theorem near213 : Good 2 77040400283 1007991979800000 531 NB :=
  (chkN_sound [] sk_nil 2 77040400283 1007991979800000 531 NB (by decide +kernel) rfl (by decide))

private theorem near214 : Good 2 78788008607 1030814439720000 543 NB :=
  (chkN_sound [] sk_nil 2 78788008607 1030814439720000 543 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 2 79661812769 1042225669680000 549 NB :=
  (chkN_sound [] sk_nil 2 79661812769 1042225669680000 549 NB (by decide +kernel) rfl (by decide))

private theorem near216 : Good 2 84030833579 1099281819480000 579 NB :=
  (chkN_sound [] sk_nil 2 84030833579 1099281819480000 579 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near217 : Good 3 145634027 1901871660000 31 NB :=
  (good_split (chkN_sound [(2, 30728779697, 403196791920000, 213), (2, 33350192183, 437430481800000, 231), (2, 39466821317, 517309091520000, 273), (2, 40340625479, 528720321480000, 279), (2, 41214429641, 540131551440000, 285), (2, 45583450451, 597187701240000, 315), (2, 48204862937, 631421391120000, 333), (2, 49078667099, 642832621080000, 339), (2, 52573883747, 688477540920000, 363), (2, 53447687909, 699888770880000, 369)] (sk_cons near200 (sk_cons near201 (sk_cons near202 (sk_cons near203 (sk_cons near204 (sk_cons near205 (sk_cons near206 (sk_cons near207 (sk_cons near208 (sk_cons near209 sk_nil)))))))))) 3 145634027 1901871660000 31 369 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 55195296233, 722711230800000, 381), (2, 61311925367, 802589840520000, 423), (2, 66554750339, 871057220280000, 459)] (sk_cons near210 (sk_cons near211 (sk_cons near212 sk_nil))) 3 145634027 1901871660000 369 471 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 77040400283, 1007991979800000, 531), (2, 78788008607, 1030814439720000, 543), (2, 79661812769, 1042225669680000, 549), (2, 84030833579, 1099281819480000, 579)] (sk_cons near213 (sk_cons near214 (sk_cons near215 (sk_cons near216 sk_nil)))) 3 145634027 1901871660000 471 587 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 145634027 1901871660000 587 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near218 : Good 2 23195985197 304299465600000 151 NB :=
  (good_split (chkN_sound [] sk_nil 2 23195985197 304299465600000 151 1871 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 23195985197 304299465600000 1871 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near219 : Good 2 23507340703 308356791808000 153 NB :=
  (good_split (chkN_sound [] sk_nil 2 23507340703 308356791808000 153 1873 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 23507340703 308356791808000 1873 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near220 : Good 2 24441407221 320528770432000 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 24441407221 320528770432000 159 1753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 24441407221 320528770432000 1753 2491 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 24441407221 320528770432000 2491 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near221 : Good 2 25375473739 332700749056000 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 25375473739 332700749056000 165 1503 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 25375473739 332700749056000 1503 2239 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 25375473739 332700749056000 2239 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near222 : Good 2 26932251269 352987380096000 175 NB :=
  (good_split (chkN_sound [] sk_nil 2 26932251269 352987380096000 175 1427 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 26932251269 352987380096000 1427 NB (by decide +kernel) rfl (by decide)))

private theorem near223 : Good 2 29734450823 389503315968000 193 NB :=
  (chkN_sound [] sk_nil 2 29734450823 389503315968000 193 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 2 30045806329 393560642176000 195 NB :=
  (chkN_sound [] sk_nil 2 30045806329 393560642176000 195 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 2 30979872847 405732620800000 201 NB :=
  (chkN_sound [] sk_nil 2 30979872847 405732620800000 201 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 2 32848005883 430076578048000 213 NB :=
  (chkN_sound [] sk_nil 2 32848005883 430076578048000 213 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 2 35650205437 466592513920000 231 NB :=
  (chkN_sound [] sk_nil 2 35650205437 466592513920000 231 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 2 42188671063 551796364288000 273 NB :=
  (chkN_sound [] sk_nil 2 42188671063 551796364288000 273 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 2 43122737581 563968342912000 279 NB :=
  (chkN_sound [] sk_nil 2 43122737581 563968342912000 279 NB (by decide +kernel) rfl (by decide))

private theorem near230 : Good 2 43745448593 572082995328000 283 NB :=
  (chkN_sound [] sk_nil 2 43745448593 572082995328000 283 NB (by decide +kernel) rfl (by decide))

private theorem near231 : Good 2 44056804099 576140321536000 285 NB :=
  (chkN_sound [] sk_nil 2 44056804099 576140321536000 285 NB (by decide +kernel) rfl (by decide))

private theorem near232 : Good 2 44990870617 588312300160000 291 NB :=
  (chkN_sound [] sk_nil 2 44990870617 588312300160000 291 NB (by decide +kernel) rfl (by decide))

private theorem near233 : Good 2 48415781183 632942888448000 313 NB :=
  (chkN_sound [] sk_nil 2 48415781183 632942888448000 313 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 2 48727136689 637000214656000 315 NB :=
  (chkN_sound [] sk_nil 2 48727136689 637000214656000 315 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 2 49349847701 645114867072000 319 NB :=
  (chkN_sound [] sk_nil 2 49349847701 645114867072000 319 NB (by decide +kernel) rfl (by decide))

private theorem near236 : Good 2 51529336243 673516150528000 333 NB :=
  (chkN_sound [] sk_nil 2 51529336243 673516150528000 333 NB (by decide +kernel) rfl (by decide))

private theorem near237 : Good 2 52463402761 685688129152000 339 NB :=
  (chkN_sound [] sk_nil 2 52463402761 685688129152000 339 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near238 : Good 3 155677753 2028663104000 33 NB :=
  (good_split (chkN_sound [(2, 23195985197, 304299465600000, 151), (2, 23507340703, 308356791808000, 153), (2, 24441407221, 320528770432000, 159), (2, 25375473739, 332700749056000, 165), (2, 26932251269, 352987380096000, 175), (2, 29734450823, 389503315968000, 193), (2, 30045806329, 393560642176000, 195), (2, 30979872847, 405732620800000, 201), (2, 32848005883, 430076578048000, 213), (2, 35650205437, 466592513920000, 231)] (sk_cons near218 (sk_cons near219 (sk_cons near220 (sk_cons near221 (sk_cons near222 (sk_cons near223 (sk_cons near224 (sk_cons near225 (sk_cons near226 (sk_cons near227 sk_nil)))))))))) 3 155677753 2028663104000 33 231 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 42188671063, 551796364288000, 273), (2, 43122737581, 563968342912000, 279), (2, 43745448593, 572082995328000, 283), (2, 44056804099, 576140321536000, 285), (2, 44990870617, 588312300160000, 291), (2, 48415781183, 632942888448000, 313), (2, 48727136689, 637000214656000, 315), (2, 49349847701, 645114867072000, 319), (2, 51529336243, 673516150528000, 333), (2, 52463402761, 685688129152000, 339)] (sk_cons near228 (sk_cons near229 (sk_cons near230 (sk_cons near231 (sk_cons near232 (sk_cons near233 (sk_cons near234 (sk_cons near235 (sk_cons near236 (sk_cons near237 sk_nil)))))))))) 3 155677753 2028663104000 231 339 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 155677753 2028663104000 339 415 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 155677753 2028663104000 415 NB (by decide +kernel) rfl (by decide)))))

private theorem near239 : Good 3 4826010343 62951951946000 33 NB :=
  (chkN_sound [] sk_nil 3 4826010343 62951951946000 33 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 2 18766702031 245721818472000 103 NB :=
  (chkN_sound [] sk_nil 2 18766702031 245721818472000 103 NB (by decide +kernel) rfl (by decide))

private theorem near241 : Good 2 19138319893 250539893344000 105 NB :=
  (chkN_sound [] sk_nil 2 19138319893 250539893344000 105 NB (by decide +kernel) rfl (by decide))

private theorem near242 : Good 2 2372594239939 31035629287988000 115 NB :=
  (chkN_sound [] sk_nil 2 2372594239939 31035629287988000 115 NB (by decide +kernel) rfl (by decide))

private theorem near243 : Good 2 23597734237 308356791808000 129 NB :=
  (chkN_sound [] sk_nil 2 23597734237 308356791808000 129 NB (by decide +kernel) rfl (by decide))

private theorem near244 : Good 2 2996912248099 39163721597052000 129 NB :=
  (chkN_sound [] sk_nil 2 2996912248099 39163721597052000 129 NB (by decide +kernel) rfl (by decide))

private theorem near245 : Good 2 3188667064891 41659484380748000 133 NB :=
  (chkN_sound [] sk_nil 2 3188667064891 41659484380748000 133 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 2 25455823547 332447166168000 139 NB :=
  (chkN_sound [] sk_nil 2 25455823547 332447166168000 139 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 2 32144945063 419172513864000 175 NB :=
  (chkN_sound [] sk_nil 2 32144945063 419172513864000 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near248 : Good 3 185808931 2409037436000 39 NB :=
  (good_split (chkN_sound [(2, 18766702031, 245721818472000, 103), (2, 19138319893, 250539893344000, 105), (2, 2372594239939, 31035629287988000, 115), (2, 23597734237, 308356791808000, 129), (2, 2996912248099, 39163721597052000, 129), (2, 3188667064891, 41659484380748000, 133), (2, 25455823547, 332447166168000, 139)] (sk_cons near240 (sk_cons near241 (sk_cons near242 (sk_cons near243 (sk_cons near244 (sk_cons near245 (sk_cons near246 sk_nil))))))) 3 185808931 2409037436000 39 147 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 32144945063, 419172513864000, 175)] (sk_cons near247 sk_nil) 3 185808931 2409037436000 147 187 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 185808931 2409037436000 187 NB (by decide +kernel) rfl (by decide))))

private theorem near249 : Good 2 869500425409 11360006216624000 105 NB :=
  (chkN_sound [] sk_nil 2 869500425409 11360006216624000 105 NB (by decide +kernel) rfl (by decide))

private theorem near250 : Good 2 953917942439 12452314506684000 115 NB :=
  (chkN_sound [] sk_nil 2 953917942439 12452314506684000 115 NB (by decide +kernel) rfl (by decide))

private theorem near251 : Good 2 1072102466281 13981546112768000 129 NB :=
  (chkN_sound [] sk_nil 2 1072102466281 13981546112768000 129 NB (by decide +kernel) rfl (by decide))

private theorem near252 : Good 2 1257821003747 16384624350900000 151 NB :=
  (chkN_sound [] sk_nil 2 1257821003747 16384624350900000 151 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 2 1274704507153 16603086008912000 153 NB :=
  (chkN_sound [] sk_nil 2 1274704507153 16603086008912000 153 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 2 1325355017371 17258470982948000 159 NB :=
  (chkN_sound [] sk_nil 2 1325355017371 17258470982948000 159 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 2 1460423044619 19006164247044000 175 NB :=
  (chkN_sound [] sk_nil 2 1460423044619 19006164247044000 175 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 2 1612374575273 20972319169152000 193 NB :=
  (chkN_sound [] sk_nil 2 1612374575273 20972319169152000 193 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 2 1629258078679 21190780827164000 195 NB :=
  (chkN_sound [] sk_nil 2 1629258078679 21190780827164000 195 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 2 1679908588897 21846165801200000 201 NB :=
  (chkN_sound [] sk_nil 2 1679908588897 21846165801200000 201 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near259 : Good 3 8441751703 109230829006000 43 NB :=
  (good_split (chkN_sound [(2, 869500425409, 11360006216624000, 105), (2, 953917942439, 12452314506684000, 115), (2, 1072102466281, 13981546112768000, 129), (2, 1257821003747, 16384624350900000, 151), (2, 1274704507153, 16603086008912000, 153), (2, 1325355017371, 17258470982948000, 159), (2, 1460423044619, 19006164247044000, 175), (2, 1612374575273, 20972319169152000, 193), (2, 1629258078679, 21190780827164000, 195), (2, 1679908588897, 21846165801200000, 201)] (sk_cons near249 (sk_cons near250 (sk_cons near251 (sk_cons near252 (sk_cons near253 (sk_cons near254 (sk_cons near255 (sk_cons near256 (sk_cons near257 (sk_cons near258 sk_nil)))))))))) 3 8441751703 109230829006000 43 201 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 8441751703 109230829006000 201 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near260 : Good 3 9285424687 120008101746000 45 NB :=
  (good_split (chkN_sound [] sk_nil 3 9285424687 120008101746000 45 123 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 9285424687 120008101746000 123 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near261 : Good 2 14397681221 188665668672000 63 NB :=
  (good_split (chkN_sound [] sk_nil 2 14397681221 188665668672000 63 1323 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 14397681221 188665668672000 1323 NB (by decide +kernel) rfl (by decide)))

private theorem near262 : Good 2 15813846587 206923636608000 69 NB :=
  (chkN_sound [] sk_nil 2 15813846587 206923636608000 69 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 2 18646177319 243439572480000 81 NB :=
  (chkN_sound [] sk_nil 2 18646177319 243439572480000 81 NB (by decide +kernel) rfl (by decide))

private theorem near264 : Good 2 1869574310681 24377430189216000 91 NB :=
  (chkN_sound [] sk_nil 2 1869574310681 24377430189216000 91 NB (by decide +kernel) rfl (by decide))

private theorem near265 : Good 2 2407717149761 31351973940768000 103 NB :=
  (chkN_sound [] sk_nil 2 2407717149761 31351973940768000 103 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 2 24310838783 316471444224000 105 NB :=
  (chkN_sound [] sk_nil 2 24310838783 316471444224000 105 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 2 3013835926409 39202900153248000 115 NB :=
  (chkN_sound [] sk_nil 2 3013835926409 39202900153248000 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near268 : Good 3 236027561 3042994656000 49 NB :=
  (good_split (chkN_sound [(2, 14397681221, 188665668672000, 63), (2, 15813846587, 206923636608000, 69), (2, 18646177319, 243439572480000, 81), (2, 1869574310681, 24377430189216000, 91), (2, 2407717149761, 31351973940768000, 103), (2, 24310838783, 316471444224000, 105), (2, 3013835926409, 39202900153248000, 115)] (sk_cons near261 (sk_cons near262 (sk_cons near263 (sk_cons near264 (sk_cons near265 (sk_cons near266 (sk_cons near267 sk_nil))))))) 3 236027561 3042994656000 49 121 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 236027561 3042994656000 121 NB (by decide +kernel) rfl (by decide)))

private theorem near269 : Good 2 876370333993 11446731564320000 81 NB :=
  (chkN_sound [] sk_nil 2 876370333993 11446731564320000 81 NB (by decide +kernel) rfl (by decide))

private theorem near270 : Good 2 1120422832067 14594582744508000 103 NB :=
  (chkN_sound [] sk_nil 2 1120422832067 14594582744508000 103 NB (by decide +kernel) rfl (by decide))

private theorem near271 : Good 2 1142609422801 14880751033616000 105 NB :=
  (chkN_sound [] sk_nil 2 1142609422801 14880751033616000 105 NB (by decide +kernel) rfl (by decide))

private theorem near272 : Good 2 1408848511609 18314770502912000 129 NB :=
  (chkN_sound [] sk_nil 2 1408848511609 18314770502912000 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near273 : Good 3 11093295367 143084144554000 49 NB :=
  (good_split (chkN_sound [(2, 876370333993, 11446731564320000, 81), (2, 1120422832067, 14594582744508000, 103), (2, 1142609422801, 14880751033616000, 105), (2, 1408848511609, 18314770502912000, 129)] (sk_cons near269 (sk_cons near270 (sk_cons near271 (sk_cons near272 sk_nil)))) 3 11093295367 143084144554000 49 129 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 11093295367 143084144554000 129 NB (by decide +kernel) rfl (by decide)))

private theorem near274 : Good 2 2041141238213 26523502170360000 85 NB :=
  (chkN_sound [] sk_nil 2 2041141238213 26523502170360000 85 NB (by decide +kernel) rfl (by decide))

private theorem near275 : Good 2 2346912432557 30472187736520000 91 NB :=
  (chkN_sound [] sk_nil 2 2346912432557 30472187736520000 91 NB (by decide +kernel) rfl (by decide))

private theorem near276 : Good 2 3022453443317 39189967425960000 103 NB :=
  (chkN_sound [] sk_nil 2 3022453443317 39189967425960000 103 NB (by decide +kernel) rfl (by decide))

private theorem near277 : Good 2 30517861451 395589305280000 105 NB :=
  (chkN_sound [] sk_nil 2 30517861451 395589305280000 105 NB (by decide +kernel) rfl (by decide))

private theorem near278 : Good 2 3783325950173 49003625191560000 115 NB :=
  (chkN_sound [] sk_nil 2 3783325950173 49003625191560000 115 NB (by decide +kernel) rfl (by decide))

private theorem near279 : Good 2 37628819459 486879144960000 129 NB :=
  (chkN_sound [] sk_nil 2 37628819459 486879144960000 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near280 : Good 3 296289917 3803743320000 61 NB :=
  (good_split (chkN_sound [(2, 2041141238213, 26523502170360000, 85), (2, 2346912432557, 30472187736520000, 91), (2, 3022453443317, 39189967425960000, 103), (2, 30517861451, 395589305280000, 105), (2, 3783325950173, 49003625191560000, 115), (2, 37628819459, 486879144960000, 129)] (sk_cons near274 (sk_cons near275 (sk_cons near276 (sk_cons near277 (sk_cons near278 (sk_cons near279 sk_nil)))))) 3 296289917 3803743320000 61 133 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 296289917 3803743320000 133 NB (by decide +kernel) rfl (by decide)))

private theorem near281 : Good 2 1765591615403 22897393663404000 103 NB :=
  (chkN_sound [] sk_nil 2 1765591615403 22897393663404000 103 NB (by decide +kernel) rfl (by decide))

private theorem near282 : Good 2 1800553825609 23346362166608000 105 NB :=
  (chkN_sound [] sk_nil 2 1800553825609 23346362166608000 105 NB (by decide +kernel) rfl (by decide))

private theorem near283 : Good 2 1975364876639 25591204682628000 115 NB :=
  (chkN_sound [] sk_nil 2 1975364876639 25591204682628000 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near284 : Good 3 17481105103 224484251602000 61 NB :=
  (good_split (chkN_sound [(2, 1765591615403, 22897393663404000, 103), (2, 1800553825609, 23346362166608000, 105), (2, 1975364876639, 25591204682628000, 115)] (sk_cons near281 (sk_cons near282 (sk_cons near283 sk_nil))) 3 17481105103 224484251602000 61 137 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 17481105103 224484251602000 137 NB (by decide +kernel) rfl (by decide)))

private theorem near285 : Good 2 24200357797 314442781120000 81 NB :=
  (chkN_sound [] sk_nil 2 24200357797 314442781120000 81 NB (by decide +kernel) rfl (by decide))

private theorem near286 : Good 2 2426468786203 31487513994404000 91 NB :=
  (chkN_sound [] sk_nil 2 2426468786203 31487513994404000 91 NB (by decide +kernel) rfl (by decide))

private theorem near287 : Good 2 2882293246987 37367594001348000 99 NB :=
  (chkN_sound [] sk_nil 2 2882293246987 37367594001348000 99 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 2 30939697943 400914545928000 103 NB :=
  (chkN_sound [] sk_nil 2 30939697943 400914545928000 103 NB (by decide +kernel) rfl (by decide))

private theorem near289 : Good 2 3124909492243 40496299673492000 103 NB :=
  (chkN_sound [] sk_nil 2 3124909492243 40496299673492000 103 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 2 31552365229 408775615456000 105 NB :=
  (chkN_sound [] sk_nil 2 31552365229 408775615456000 105 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 2 3249893618587 42107818926732000 105 NB :=
  (chkN_sound [] sk_nil 2 3249893618587 42107818926732000 105 NB (by decide +kernel) rfl (by decide))

private theorem near292 : Good 2 34615701659 448080963096000 115 NB :=
  (chkN_sound [] sk_nil 2 34615701659 448080963096000 115 NB (by decide +kernel) rfl (by decide))

private theorem near293 : Good 2 3911574287467 50637079364612000 115 NB :=
  (chkN_sound [] sk_nil 2 3911574287467 50637079364612000 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near294 : Good 3 306333643 3930534764000 63 NB :=
  (good_split (chkN_sound [(2, 24200357797, 314442781120000, 81), (2, 2426468786203, 31487513994404000, 91), (2, 2882293246987, 37367594001348000, 99), (2, 30939697943, 400914545928000, 103), (2, 3124909492243, 40496299673492000, 103), (2, 31552365229, 408775615456000, 105), (2, 3249893618587, 42107818926732000, 105), (2, 34615701659, 448080963096000, 115), (2, 3911574287467, 50637079364612000, 115)] (sk_cons near285 (sk_cons near286 (sk_cons near287 (sk_cons near288 (sk_cons near289 (sk_cons near290 (sk_cons near291 (sk_cons near292 (sk_cons near293 sk_nil))))))))) 3 306333643 3930534764000 63 121 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 306333643 3930534764000 121 NB (by decide +kernel) rfl (by decide)))

private theorem near295 : Good 3 18686352223 239826016326000 63 NB :=
  (chkN_sound [] sk_nil 3 18686352223 239826016326000 63 NB (by decide +kernel) rfl (by decide))

private theorem near296 : Good 2 33982946921 439712727792000 103 NB :=
  (chkN_sound [] sk_nil 2 33982946921 439712727792000 103 NB (by decide +kernel) rfl (by decide))

private theorem near297 : Good 2 3432277639021 44415296416088000 103 NB :=
  (chkN_sound [] sk_nil 2 3432277639021 44415296416088000 103 NB (by decide +kernel) rfl (by decide))

private theorem near298 : Good 2 34655876563 448334545984000 105 NB :=
  (chkN_sound [] sk_nil 2 34655876563 448334545984000 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near299 : Good 3 336464821 4310909096000 69 NB :=
  (good_split (chkN_sound [(2, 33982946921, 439712727792000, 103), (2, 3432277639021, 44415296416088000, 103), (2, 34655876563, 448334545984000, 105)] (sk_cons near296 (sk_cons near297 (sk_cons near298 sk_nil))) 3 336464821 4310909096000 69 107 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 336464821 4310909096000 107 NB (by decide +kernel) rfl (by decide)))

private theorem near300 : Good 3 366595999 4691283428000 75 NB :=
  (chkN_sound [] sk_nil 3 366595999 4691283428000 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near301 : Good 4 5021863 63395722000 17 NB :=
  (good_split (chkN_sound [(3, 145634027, 1901871660000, 31), (3, 155677753, 2028663104000, 33), (3, 4826010343, 62951951946000, 33), (3, 185808931, 2409037436000, 39), (3, 8441751703, 109230829006000, 43), (3, 9285424687, 120008101746000, 45), (3, 236027561, 3042994656000, 49), (3, 11093295367, 143084144554000, 49), (3, 296289917, 3803743320000, 61), (3, 17481105103, 224484251602000, 61)] (sk_cons near217 (sk_cons near238 (sk_cons near239 (sk_cons near248 (sk_cons near259 (sk_cons near260 (sk_cons near268 (sk_cons near273 (sk_cons near280 (sk_cons near284 sk_nil)))))))))) 4 5021863 63395722000 17 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 306333643, 3930534764000, 63), (3, 18686352223, 239826016326000, 63), (3, 336464821, 4310909096000, 69), (3, 366595999, 4691283428000, 75)] (sk_cons near294 (sk_cons near295 (sk_cons near299 (sk_cons near300 sk_nil)))) 4 5021863 63395722000 61 NB (by decide +kernel) rfl (by decide)))

private theorem near302 : Good 3 22482880651 291495324754400 39 NB :=
  (chkN_sound [] sk_nil 3 22482880651 291495324754400 39 NB (by decide +kernel) rfl (by decide))

private theorem near303 : Good 3 28559334881 368204620742400 49 NB :=
  (chkN_sound [] sk_nil 3 28559334881 368204620742400 49 NB (by decide +kernel) rfl (by decide))

private theorem near304 : Good 3 35851079957 460255775928000 61 NB :=
  (chkN_sound [] sk_nil 3 35851079957 460255775928000 61 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 3 37066370803 475597635125600 63 NB :=
  (chkN_sound [] sk_nil 3 37066370803 475597635125600 63 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 3 44358115879 567648790311200 75 NB :=
  (chkN_sound [] sk_nil 3 44358115879 567648790311200 75 NB (by decide +kernel) rfl (by decide))

private theorem near307 : Good 4 607645423 7670929598800 17 NB :=
  (chkN_sound [(3, 22482880651, 291495324754400, 39), (3, 28559334881, 368204620742400, 49), (3, 35851079957, 460255775928000, 61), (3, 37066370803, 475597635125600, 63), (3, 44358115879, 567648790311200, 75)] (sk_cons near302 (sk_cons near303 (sk_cons near304 (sk_cons near305 (sk_cons near306 sk_nil))))) 4 607645423 7670929598800 17 NB (by decide +kernel) rfl (by decide))

private theorem near308 : Good 4 6684099653 84380229523200 17 NB :=
  (chkN_sound [] sk_nil 4 6684099653 84380229523200 17 NB (by decide +kernel) rfl (by decide))

private theorem near309 : Good 4 808776058013 10210007819544000 17 NB :=
  (chkN_sound [] sk_nil 4 808776058013 10210007819544000 17 NB (by decide +kernel) rfl (by decide))

private theorem near310 : Good 2 226581051851 2968352282522796 103 NB :=
  (chkN_sound [] sk_nil 2 226581051851 2968352282522796 103 NB (by decide +kernel) rfl (by decide))

private theorem near311 : Good 2 2287800053 29962985284128 105 NB :=
  (chkN_sound [] sk_nil 2 2287800053 29962985284128 105 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 2 283620571619 3711664802071356 115 NB :=
  (chkN_sound [] sk_nil 2 283620571619 3711664802071356 115 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 2 381174142811 4982210620369476 133 NB :=
  (chkN_sound [] sk_nil 2 381174142811 4982210620369476 133 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 2 3353959301 43792055415264 153 NB :=
  (chkN_sound [] sk_nil 2 3353959301 43792055415264 153 NB (by decide +kernel) rfl (by decide))

private theorem near315 : Good 2 3487229207 45520689181656 159 NB :=
  (chkN_sound [] sk_nil 2 3487229207 45520689181656 159 NB (by decide +kernel) rfl (by decide))

private theorem near316 : Good 2 3620499113 47249322948048 165 NB :=
  (chkN_sound [] sk_nil 2 3620499113 47249322948048 165 NB (by decide +kernel) rfl (by decide))

private theorem near317 : Good 2 619460734739 8083379597276724 169 NB :=
  (chkN_sound [] sk_nil 2 619460734739 8083379597276724 169 NB (by decide +kernel) rfl (by decide))

private theorem near318 : Good 2 664772502779 8672843711616396 175 NB :=
  (chkN_sound [] sk_nil 2 664772502779 8672843711616396 175 NB (by decide +kernel) rfl (by decide))

private theorem near319 : Good 2 4286848643 55892491780008 195 NB :=
  (chkN_sound [] sk_nil 2 4286848643 55892491780008 195 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near320 : Good 3 22211651 288105627732 31 NB :=
  (good_split (chkN_sound [(2, 226581051851, 2968352282522796, 103), (2, 2287800053, 29962985284128, 105), (2, 283620571619, 3711664802071356, 115), (2, 381174142811, 4982210620369476, 133), (2, 3353959301, 43792055415264, 153), (2, 3487229207, 45520689181656, 159), (2, 3620499113, 47249322948048, 165), (2, 619460734739, 8083379597276724, 169), (2, 664772502779, 8672843711616396, 175), (2, 4286848643, 55892491780008, 195)] (sk_cons near310 (sk_cons near311 (sk_cons near312 (sk_cons near313 (sk_cons near314 (sk_cons near315 (sk_cons near316 (sk_cons near317 (sk_cons near318 (sk_cons near319 sk_nil)))))))))) 3 22211651 288105627732 31 195 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 22211651 288105627732 195 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near321 : Good 2 54855647 719767905792 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 54855647 719767905792 69 1789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 719767905792 1789 3509 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 719767905792 3509 5229 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 719767905792 5229 6949 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 719767905792 6949 8669 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 719767905792 8669 10389 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 719767905792 10389 12109 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 719767905792 12109 13829 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 719767905792 13829 15321 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 719767905792 15321 16299 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 719767905792 16299 17263 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 719767905792 17263 18227 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 719767905792 18227 19215 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 719767905792 19215 20179 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 719767905792 20179 21167 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 719767905792 21167 22125 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 719767905792 22125 23089 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 719767905792 23089 24053 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 719767905792 24053 25011 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 719767905792 25011 25999 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 719767905792 25999 26949 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 719767905792 26949 27949 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 719767905792 27949 28929 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 719767905792 28929 29881 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 54855647 719767905792 29881 NB (by decide +kernel) rfl (by decide))))))))))))))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near322 : Good 2 4127273381 54120195622272 73 NB :=
  (good_split (chkN_sound [] sk_nil 2 4127273381 54120195622272 73 1625 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4127273381 54120195622272 1625 2583 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4127273381 54120195622272 2583 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near323 : Good 2 59768093 783276838656 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 59768093 783276838656 75 1183 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 59768093 783276838656 1183 NB (by decide +kernel) rfl (by decide)))

private theorem near324 : Good 2 64680539 846785771520 81 NB :=
  (chkN_sound [] sk_nil 2 64680539 846785771520 81 NB (by decide +kernel) rfl (by decide))

private theorem near325 : Good 2 5640306749 73807964810112 85 NB :=
  (chkN_sound [] sk_nil 2 5640306749 73807964810112 85 NB (by decide +kernel) rfl (by decide))

private theorem near326 : Good 2 6485247461 84795010195584 91 NB :=
  (chkN_sound [] sk_nil 2 6485247461 84795010195584 91 NB (by decide +kernel) rfl (by decide))

private theorem near327 : Good 2 8351976941 109055422549632 103 NB :=
  (chkN_sound [] sk_nil 2 8351976941 109055422549632 103 NB (by decide +kernel) rfl (by decide))

private theorem near328 : Good 2 84330323 1100821502976 105 NB :=
  (chkN_sound [] sk_nil 2 84330323 1100821502976 105 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 2 894660396707 11679716146575360 105 NB :=
  (chkN_sound [] sk_nil 2 894660396707 11679716146575360 105 NB (by decide +kernel) rfl (by decide))

private theorem near330 : Good 2 10454503829 136364263681152 115 NB :=
  (chkN_sound [] sk_nil 2 10454503829 136364263681152 115 NB (by decide +kernel) rfl (by decide))

private theorem near331 : Good 2 3168440064713 41224706804236800 159 NB :=
  (chkN_sound [] sk_nil 2 3168440064713 41224706804236800 159 NB (by decide +kernel) rfl (by decide))

private theorem near332 : Good 2 133454783 1735910831616 165 NB :=
  (chkN_sound [] sk_nil 2 133454783 1735910831616 165 NB (by decide +kernel) rfl (by decide))

private theorem near333 : Good 2 22833867749 296978354894208 169 NB :=
  (chkN_sound [] sk_nil 2 22833867749 296978354894208 169 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near334 : Good 3 818741 10584822144 33 NB :=
  (good_split (chkN_sound [(2, 54855647, 719767905792, 69), (2, 4127273381, 54120195622272, 73), (2, 59768093, 783276838656, 75), (2, 64680539, 846785771520, 81), (2, 5640306749, 73807964810112, 85), (2, 6485247461, 84795010195584, 91), (2, 8351976941, 109055422549632, 103), (2, 84330323, 1100821502976, 105), (2, 894660396707, 11679716146575360, 105), (2, 10454503829, 136364263681152, 115)] (sk_cons near321 (sk_cons near322 (sk_cons near323 (sk_cons near324 (sk_cons near325 (sk_cons near326 (sk_cons near327 (sk_cons near328 (sk_cons near329 (sk_cons near330 sk_nil)))))))))) 3 818741 10584822144 33 115 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 3168440064713, 41224706804236800, 159), (2, 133454783, 1735910831616, 165), (2, 22833867749, 296978354894208, 169)] (sk_cons near331 (sk_cons near332 (sk_cons near333 sk_nil))) 3 818741 10584822144 115 171 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 818741 10584822144 171 NB (by decide +kernel) rfl (by decide))))

private theorem near335 : Good 2 57437137373 753512318787072 75 NB :=
  (chkN_sound [] sk_nil 2 57437137373 753512318787072 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near336 : Good 2 62157997979 814607912202240 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 62157997979 814607912202240 81 1335 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 62157997979 814607912202240 1335 NB (by decide +kernel) rfl (by decide)))

private theorem near337 : Good 2 128250046463 1669946220014592 165 NB :=
  (chkN_sound [] sk_nil 2 128250046463 1669946220014592 165 NB (by decide +kernel) rfl (by decide))

private theorem near338 : Good 2 156575210099 2036519780505600 201 NB :=
  (chkN_sound [] sk_nil 2 156575210099 2036519780505600 201 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near339 : Good 3 786810101 10182598902528 33 NB :=
  (good_split (chkN_sound [(2, 57437137373, 753512318787072, 75), (2, 62157997979, 814607912202240, 81), (2, 128250046463, 1669946220014592, 165), (2, 156575210099, 2036519780505600, 201)] (sk_cons near335 (sk_cons near336 (sk_cons near337 (sk_cons near338 sk_nil)))) 3 786810101 10182598902528 33 215 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 786810101 10182598902528 215 NB (by decide +kernel) rfl (by decide)))

private theorem near340 : Good 2 3401657567 44508515564136 61 NB :=
  (chkN_sound [] sk_nil 2 3401657567 44508515564136 61 NB (by decide +kernel) rfl (by decide))

private theorem near341 : Good 2 65472869 854724388128 69 NB :=
  (chkN_sound [] sk_nil 2 65472869 854724388128 69 NB (by decide +kernel) rfl (by decide))

private theorem near342 : Good 2 293907708941 3837712502694720 69 NB :=
  (chkN_sound [] sk_nil 2 293907708941 3837712502694720 69 NB (by decide +kernel) rfl (by decide))

private theorem near343 : Good 2 4926100487 64267732301448 73 NB :=
  (chkN_sound [] sk_nil 2 4926100487 64267732301448 73 NB (by decide +kernel) rfl (by decide))

private theorem near344 : Good 2 77199353 1005558103680 81 NB :=
  (chkN_sound [] sk_nil 2 77199353 1005558103680 81 NB (by decide +kernel) rfl (by decide))

private theorem near345 : Good 2 481801162073 6276693683170560 81 NB :=
  (chkN_sound [] sk_nil 2 481801162073 6276693683170560 81 NB (by decide +kernel) rfl (by decide))

private theorem near346 : Good 2 6731979023 87646958212008 85 NB :=
  (chkN_sound [] sk_nil 2 6731979023 87646958212008 85 NB (by decide +kernel) rfl (by decide))

private theorem near347 : Good 2 7740456647 100694074607256 91 NB :=
  (chkN_sound [] sk_nil 2 7740456647 100694074607256 91 NB (by decide +kernel) rfl (by decide))

private theorem near348 : Good 2 9968488607 129503314277688 103 NB :=
  (chkN_sound [] sk_nil 2 9968488607 129503314277688 103 NB (by decide +kernel) rfl (by decide))

private theorem near349 : Good 2 100652321 1307225534784 105 NB :=
  (chkN_sound [] sk_nil 2 100652321 1307225534784 105 NB (by decide +kernel) rfl (by decide))

private theorem near350 : Good 2 1067820473489 13869662924058240 105 NB :=
  (chkN_sound [] sk_nil 2 1067820473489 13869662924058240 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near351 : Good 3 977207 12569476296 39 NB :=
  (good_split (chkN_sound [(2, 3401657567, 44508515564136, 61), (2, 65472869, 854724388128, 69), (2, 293907708941, 3837712502694720, 69), (2, 4926100487, 64267732301448, 73), (2, 77199353, 1005558103680, 81), (2, 481801162073, 6276693683170560, 81), (2, 6731979023, 87646958212008, 85), (2, 7740456647, 100694074607256, 91), (2, 9968488607, 129503314277688, 103), (2, 100652321, 1307225534784, 105), (2, 1067820473489, 13869662924058240, 105)] (sk_cons near340 (sk_cons near341 (sk_cons near342 (sk_cons near343 (sk_cons near344 (sk_cons near345 (sk_cons near346 (sk_cons near347 (sk_cons near348 (sk_cons near349 (sk_cons near350 sk_nil))))))))))) 3 977207 12569476296 39 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 977207 12569476296 105 NB (by decide +kernel) rfl (by decide)))

private theorem near352 : Good 2 81605579363 1067651316582240 63 NB :=
  (chkN_sound [] sk_nil 2 81605579363 1067651316582240 63 NB (by decide +kernel) rfl (by decide))

private theorem near353 : Good 3 1337796383 17220182525520 39 NB :=
  (chkN_sound [(2, 81605579363, 1067651316582240, 63)] (sk_cons near352 sk_nil) 3 1337796383 17220182525520 39 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 2 98072732219 1286324149582212 49 NB :=
  (chkN_sound [] sk_nil 2 98072732219 1286324149582212 49 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 2 223804727531 2914034283036708 73 NB :=
  (chkN_sound [] sk_nil 2 223804727531 2914034283036708 73 NB (by decide +kernel) rfl (by decide))

private theorem near356 : Good 2 3240973043 42174562281384 75 NB :=
  (chkN_sound [] sk_nil 2 3240973043 42174562281384 75 NB (by decide +kernel) rfl (by decide))

private theorem near357 : Good 2 3507354389 45594121385280 81 NB :=
  (chkN_sound [] sk_nil 2 3507354389 45594121385280 81 NB (by decide +kernel) rfl (by decide))

private theorem near358 : Good 2 305850182099 3974097605244468 85 NB :=
  (chkN_sound [] sk_nil 2 305850182099 3974097605244468 85 NB (by decide +kernel) rfl (by decide))

private theorem near359 : Good 2 351667773611 4565681330218476 91 NB :=
  (chkN_sound [] sk_nil 2 351667773611 4565681330218476 91 NB (by decide +kernel) rfl (by decide))

private theorem near360 : Good 2 4572879773 59272357800864 105 NB :=
  (chkN_sound [] sk_nil 2 4572879773 59272357800864 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near361 : Good 3 44396891 569926517316 43 NB :=
  (good_split (chkN_sound [(2, 98072732219, 1286324149582212, 49), (2, 223804727531, 2914034283036708, 73), (2, 3240973043, 42174562281384, 75), (2, 3507354389, 45594121385280, 81), (2, 305850182099, 3974097605244468, 85), (2, 351667773611, 4565681330218476, 91), (2, 4572879773, 59272357800864, 105)] (sk_cons near354 (sk_cons near355 (sk_cons near356 (sk_cons near357 (sk_cons near358 (sk_cons near359 (sk_cons near360 sk_nil))))))) 3 44396891 569926517316 43 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 44396891 569926517316 105 NB (by decide +kernel) rfl (by decide)))

private theorem near362 : Good 3 90293953211 1157781407914092 45 NB :=
  (chkN_sound [] sk_nil 3 90293953211 1157781407914092 45 NB (by decide +kernel) rfl (by decide))

private theorem near363 : Good 3 58341899 746560736844 49 NB :=
  (chkN_sound [] sk_nil 3 58341899 746560736844 49 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 3 91936691 1171276725372 61 NB :=
  (chkN_sound [] sk_nil 3 91936691 1171276725372 61 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 3 1611071 20508092904 63 NB :=
  (chkN_sound [] sk_nil 3 1611071 20508092904 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near366 : Good 4 26411 330775692 17 NB :=
  (good_split (chkN_sound [(3, 22211651, 288105627732, 31), (3, 818741, 10584822144, 33), (3, 786810101, 10182598902528, 33), (3, 977207, 12569476296, 39), (3, 1337796383, 17220182525520, 39), (3, 44396891, 569926517316, 43), (3, 90293953211, 1157781407914092, 45), (3, 58341899, 746560736844, 49)] (sk_cons near320 (sk_cons near334 (sk_cons near339 (sk_cons near351 (sk_cons near353 (sk_cons near361 (sk_cons near362 (sk_cons near363 sk_nil)))))))) 4 26411 330775692 17 53 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 91936691, 1171276725372, 61), (3, 1611071, 20508092904, 63)] (sk_cons near364 (sk_cons near365 sk_nil)) 4 26411 330775692 53 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near367 : Good 2 14959216811 196284941838336 153 NB :=
  (good_split (chkN_sound [] sk_nil 2 14959216811 196284941838336 153 1873 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 14959216811 196284941838336 1873 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near368 : Good 2 15553622777 204033031647744 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 15553622777 204033031647744 159 1879 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 15553622777 204033031647744 1879 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near369 : Good 2 16148028743 211781121457152 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 16148028743 211781121457152 165 1875 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 16148028743 211781121457152 1875 2859 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 16148028743 211781121457152 2859 NB (by decide +kernel) rfl (by decide))))

private theorem near370 : Good 2 19120058573 250521570504192 195 NB :=
  (chkN_sound [] sk_nil 2 19120058573 250521570504192 195 NB (by decide +kernel) rfl (by decide))

private theorem near371 : Good 2 19714464539 258269660313600 201 NB :=
  (chkN_sound [] sk_nil 2 19714464539 258269660313600 201 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 2 20903276471 273765839932416 213 NB :=
  (chkN_sound [] sk_nil 2 20903276471 273765839932416 213 NB (by decide +kernel) rfl (by decide))

private theorem near373 : Good 2 22686494369 297010109360640 231 NB :=
  (chkN_sound [] sk_nil 2 22686494369 297010109360640 231 NB (by decide +kernel) rfl (by decide))

private theorem near374 : Good 2 28036148063 366742917645312 285 NB :=
  (chkN_sound [] sk_nil 2 28036148063 366742917645312 285 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 2 28630554029 374491007454720 291 NB :=
  (chkN_sound [] sk_nil 2 28630554029 374491007454720 291 NB (by decide +kernel) rfl (by decide))

private theorem near376 : Good 2 31008177893 405483366692352 315 NB :=
  (chkN_sound [] sk_nil 2 31008177893 405483366692352 315 NB (by decide +kernel) rfl (by decide))

private theorem near377 : Good 2 40518673349 529452803642880 411 NB :=
  (chkN_sound [] sk_nil 2 40518673349 529452803642880 411 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near378 : Good 3 99067661 1291348301568 33 NB :=
  (good_split (chkN_sound [(2, 14959216811, 196284941838336, 153), (2, 15553622777, 204033031647744, 159), (2, 16148028743, 211781121457152, 165), (2, 19120058573, 250521570504192, 195), (2, 19714464539, 258269660313600, 201), (2, 20903276471, 273765839932416, 213), (2, 22686494369, 297010109360640, 231), (2, 28036148063, 366742917645312, 285), (2, 28630554029, 374491007454720, 291), (2, 31008177893, 405483366692352, 315)] (sk_cons near367 (sk_cons near368 (sk_cons near369 (sk_cons near370 (sk_cons near371 (sk_cons near372 (sk_cons near373 (sk_cons near374 (sk_cons near375 (sk_cons near376 sk_nil)))))))))) 3 99067661 1291348301568 33 315 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 40518673349, 529452803642880, 411)] (sk_cons near377 sk_nil) 3 99067661 1291348301568 315 417 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 99067661 1291348301568 417 NB (by decide +kernel) rfl (by decide))))

private theorem near379 : Good 2 12178930841 159481515243648 105 NB :=
  (chkN_sound [] sk_nil 2 12178930841 159481515243648 105 NB (by decide +kernel) rfl (by decide))

private theorem near380 : Good 2 17854549097 233088368433024 153 NB :=
  (chkN_sound [] sk_nil 2 17854549097 233088368433024 153 NB (by decide +kernel) rfl (by decide))

private theorem near381 : Good 2 18564001379 242289225081696 159 NB :=
  (chkN_sound [] sk_nil 2 18564001379 242289225081696 159 NB (by decide +kernel) rfl (by decide))

private theorem near382 : Good 2 19273453661 251490081730368 165 NB :=
  (chkN_sound [] sk_nil 2 19273453661 251490081730368 165 NB (by decide +kernel) rfl (by decide))

private theorem near383 : Good 2 3297652448783 43024739165298384 169 NB :=
  (chkN_sound [] sk_nil 2 3297652448783 43024739165298384 169 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near384 : Good 3 118242047 1533476108112 39 NB :=
  (good_split (chkN_sound [(2, 12178930841, 159481515243648, 105), (2, 17854549097, 233088368433024, 153), (2, 18564001379, 242289225081696, 159), (2, 19273453661, 251490081730368, 165), (2, 3297652448783, 43024739165298384, 169)] (sk_cons near379 (sk_cons near380 (sk_cons near381 (sk_cons near382 (sk_cons near383 sk_nil))))) 3 118242047 1533476108112 39 185 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 118242047 1533476108112 185 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near385 : Good 3 5372023811 69531035112552 43 NB :=
  (good_split (chkN_sound [] sk_nil 3 5372023811 69531035112552 43 111 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5372023811 69531035112552 111 NB (by decide +kernel) rfl (by decide)))

private theorem near386 : Good 2 557690212541 7286432791597440 81 NB :=
  (chkN_sound [] sk_nil 2 557690212541 7286432791597440 81 NB (by decide +kernel) rfl (by decide))

private theorem near387 : Good 2 896539961933 11658292466555904 129 NB :=
  (chkN_sound [] sk_nil 2 896539961933 11658292466555904 129 NB (by decide +kernel) rfl (by decide))

private theorem near388 : Good 2 1108321055303 14390704763404944 159 NB :=
  (chkN_sound [] sk_nil 2 1108321055303 14390704763404944 159 NB (by decide +kernel) rfl (by decide))

private theorem near389 : Good 2 1150677273977 14937187222774752 165 NB :=
  (chkN_sound [] sk_nil 2 1150677273977 14937187222774752 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near390 : Good 3 7059369779 91080409894968 49 NB :=
  (good_split (chkN_sound [(2, 557690212541, 7286432791597440, 81), (2, 896539961933, 11658292466555904, 129), (2, 1108321055303, 14390704763404944, 159), (2, 1150677273977, 14937187222774752, 165)] (sk_cons near386 (sk_cons near387 (sk_cons near388 (sk_cons near389 sk_nil)))) 3 7059369779 91080409894968 49 177 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7059369779 91080409894968 177 NB (by decide +kernel) rfl (by decide)))

private theorem near391 : Good 3 11124339611 142895760495384 61 NB :=
  (chkN_sound [] sk_nil 3 11124339611 142895760495384 61 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 3 214113977 2744115140832 69 NB :=
  (chkN_sound [] sk_nil 3 214113977 2744115140832 69 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 3 233288363 2986242947376 75 NB :=
  (chkN_sound [] sk_nil 3 233288363 2986242947376 75 NB (by decide +kernel) rfl (by decide))

private theorem near394 : Good 4 3195731 40354634424 17 NB :=
  (chkN_sound [(3, 99067661, 1291348301568, 33), (3, 118242047, 1533476108112, 39), (3, 5372023811, 69531035112552, 43), (3, 7059369779, 91080409894968, 49), (3, 11124339611, 142895760495384, 61), (3, 214113977, 2744115140832, 69), (3, 233288363, 2986242947376, 75)] (sk_cons near378 (sk_cons near384 (sk_cons near385 (sk_cons near390 (sk_cons near391 (sk_cons near392 (sk_cons near393 sk_nil))))))) 4 3195731 40354634424 17 NB (by decide +kernel) rfl (by decide))

private theorem near395 : Good 2 282384378353 3702364051163700 279 NB :=
  (chkN_sound [] sk_nil 2 282384378353 3702364051163700 279 NB (by decide +kernel) rfl (by decide))

private theorem near396 : Good 2 288501007487 3782271188958600 285 NB :=
  (chkN_sound [] sk_nil 2 288501007487 3782271188958600 285 NB (by decide +kernel) rfl (by decide))

private theorem near397 : Good 2 404716961033 5300506807061700 399 NB :=
  (chkN_sound [] sk_nil 2 404716961033 5300506807061700 399 NB (by decide +kernel) rfl (by decide))

private theorem near398 : Good 2 416950219301 5460321082651500 411 NB :=
  (chkN_sound [] sk_nil 2 416950219301 5460321082651500 411 NB (by decide +kernel) rfl (by decide))

private theorem near399 : Good 2 429183477569 5620135358241300 423 NB :=
  (chkN_sound [] sk_nil 2 429183477569 5620135358241300 423 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near400 : Good 3 1019438189 13317856299150 31 NB :=
  (good_split (chkN_sound [(2, 282384378353, 3702364051163700, 279), (2, 288501007487, 3782271188958600, 285)] (sk_cons near395 (sk_cons near396 sk_nil)) 3 1019438189 13317856299150 31 325 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 404716961033, 5300506807061700, 399), (2, 416950219301, 5460321082651500, 411), (2, 429183477569, 5620135358241300, 423)] (sk_cons near397 (sk_cons near398 (sk_cons near399 sk_nil))) 3 1019438189 13317856299150 325 433 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1019438189 13317856299150 433 NB (by decide +kernel) rfl (by decide))))

private theorem near401 : Good 2 188525758883 2471794129122240 175 NB :=
  (chkN_sound [] sk_nil 2 188525758883 2471794129122240 175 NB (by decide +kernel) rfl (by decide))

private theorem near402 : Good 2 208141155761 2727496970065920 193 NB :=
  (chkN_sound [] sk_nil 2 208141155761 2727496970065920 193 NB (by decide +kernel) rfl (by decide))

private theorem near403 : Good 2 210320644303 2755908396837440 195 NB :=
  (chkN_sound [] sk_nil 2 210320644303 2755908396837440 195 NB (by decide +kernel) rfl (by decide))

private theorem near404 : Good 2 216859109929 2841142677152000 201 NB :=
  (chkN_sound [] sk_nil 2 216859109929 2841142677152000 201 NB (by decide +kernel) rfl (by decide))

private theorem near405 : Good 2 229936041181 3011611237781120 213 NB :=
  (chkN_sound [] sk_nil 2 229936041181 3011611237781120 213 NB (by decide +kernel) rfl (by decide))

private theorem near406 : Good 2 249551438059 3267314078724800 231 NB :=
  (chkN_sound [] sk_nil 2 249551438059 3267314078724800 231 NB (by decide +kernel) rfl (by decide))

private theorem near407 : Good 2 280064277647 3665074053526080 259 NB :=
  (chkN_sound [] sk_nil 2 280064277647 3665074053526080 259 NB (by decide +kernel) rfl (by decide))

private theorem near408 : Good 2 295320697441 3863954040926720 273 NB :=
  (chkN_sound [] sk_nil 2 295320697441 3863954040926720 273 NB (by decide +kernel) rfl (by decide))

private theorem near409 : Good 2 301859163067 3949188321241280 279 NB :=
  (chkN_sound [] sk_nil 2 301859163067 3949188321241280 279 NB (by decide +kernel) rfl (by decide))

private theorem near410 : Good 2 306218140151 4006011174784320 283 NB :=
  (chkN_sound [] sk_nil 2 306218140151 4006011174784320 283 NB (by decide +kernel) rfl (by decide))

private theorem near411 : Good 2 308397628693 4034422601555840 285 NB :=
  (chkN_sound [] sk_nil 2 308397628693 4034422601555840 285 NB (by decide +kernel) rfl (by decide))

private theorem near412 : Good 2 314936094319 4119656881870400 291 NB :=
  (chkN_sound [] sk_nil 2 314936094319 4119656881870400 291 NB (by decide +kernel) rfl (by decide))

private theorem near413 : Good 2 360705353701 4716296844072320 333 NB :=
  (chkN_sound [] sk_nil 2 360705353701 4716296844072320 333 NB (by decide +kernel) rfl (by decide))

private theorem near414 : Good 2 367243819327 4801531124386880 339 NB :=
  (chkN_sound [] sk_nil 2 367243819327 4801531124386880 339 NB (by decide +kernel) rfl (by decide))

private theorem near415 : Good 2 378141262037 4943588258244480 349 NB :=
  (chkN_sound [] sk_nil 2 378141262037 4943588258244480 349 NB (by decide +kernel) rfl (by decide))

private theorem near416 : Good 2 384679727663 5028822538559040 355 NB :=
  (chkN_sound [] sk_nil 2 384679727663 5028822538559040 355 NB (by decide +kernel) rfl (by decide))

private theorem near417 : Good 2 436987452671 5710696781075520 403 NB :=
  (chkN_sound [] sk_nil 2 436987452671 5710696781075520 403 NB (by decide +kernel) rfl (by decide))

private theorem near418 : Good 2 445705406839 5824342488161600 411 NB :=
  (chkN_sound [] sk_nil 2 445705406839 5824342488161600 411 NB (by decide +kernel) rfl (by decide))

private theorem near419 : Good 2 458782338091 5994811048790720 423 NB :=
  (chkN_sound [] sk_nil 2 458782338091 5994811048790720 423 NB (by decide +kernel) rfl (by decide))

private theorem near420 : Good 2 476218246427 6222102462962880 439 NB :=
  (chkN_sound [] sk_nil 2 476218246427 6222102462962880 439 NB (by decide +kernel) rfl (by decide))

private theorem near421 : Good 2 482756712053 6307336743277440 445 NB :=
  (chkN_sound [] sk_nil 2 482756712053 6307336743277440 445 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near422 : Good 3 1089744271 14205713385760 33 NB :=
  (good_split (chkN_sound [(2, 188525758883, 2471794129122240, 175), (2, 208141155761, 2727496970065920, 193), (2, 210320644303, 2755908396837440, 195), (2, 216859109929, 2841142677152000, 201)] (sk_cons near401 (sk_cons near402 (sk_cons near403 (sk_cons near404 sk_nil)))) 3 1089744271 14205713385760 33 205 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 229936041181, 3011611237781120, 213), (2, 249551438059, 3267314078724800, 231), (2, 280064277647, 3665074053526080, 259), (2, 295320697441, 3863954040926720, 273), (2, 301859163067, 3949188321241280, 279), (2, 306218140151, 4006011174784320, 283), (2, 308397628693, 4034422601555840, 285), (2, 314936094319, 4119656881870400, 291)] (sk_cons near405 (sk_cons near406 (sk_cons near407 (sk_cons near408 (sk_cons near409 (sk_cons near410 (sk_cons near411 (sk_cons near412 sk_nil)))))))) 3 1089744271 14205713385760 205 293 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 360705353701, 4716296844072320, 333), (2, 367243819327, 4801531124386880, 339), (2, 378141262037, 4943588258244480, 349), (2, 384679727663, 5028822538559040, 355)] (sk_cons near413 (sk_cons near414 (sk_cons near415 (sk_cons near416 sk_nil)))) 3 1089744271 14205713385760 293 355 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 436987452671, 5710696781075520, 403), (2, 445705406839, 5824342488161600, 411), (2, 458782338091, 5994811048790720, 423), (2, 476218246427, 6222102462962880, 439), (2, 482756712053, 6307336743277440, 445)] (sk_cons near417 (sk_cons near418 (sk_cons near419 (sk_cons near420 (sk_cons near421 sk_nil))))) 3 1089744271 14205713385760 355 453 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1089744271 14205713385760 453 NB (by decide +kernel) rfl (by decide))))))

private theorem near423 : Good 2 131366914217 1720667033850180 103 NB :=
  (chkN_sound [] sk_nil 2 131366914217 1720667033850180 103 NB (by decide +kernel) rfl (by decide))

private theorem near424 : Good 2 133968239251 1754405603141360 105 NB :=
  (chkN_sound [] sk_nil 2 133968239251 1754405603141360 105 NB (by decide +kernel) rfl (by decide))

private theorem near425 : Good 2 146974864421 1923098449597260 115 NB :=
  (chkN_sound [] sk_nil 2 146974864421 1923098449597260 115 NB (by decide +kernel) rfl (by decide))

private theorem near426 : Good 2 193798715033 2530392696838500 151 NB :=
  (chkN_sound [] sk_nil 2 193798715033 2530392696838500 151 NB (by decide +kernel) rfl (by decide))

private theorem near427 : Good 2 196400040067 2564131266129680 153 NB :=
  (chkN_sound [] sk_nil 2 196400040067 2564131266129680 153 NB (by decide +kernel) rfl (by decide))

private theorem near428 : Good 2 204204015169 2665346974003220 159 NB :=
  (chkN_sound [] sk_nil 2 204204015169 2665346974003220 159 NB (by decide +kernel) rfl (by decide))

private theorem near429 : Good 2 212007990271 2766562681876760 165 NB :=
  (chkN_sound [] sk_nil 2 212007990271 2766562681876760 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near430 : Good 3 1300662517 16869284645590 39 NB :=
  (good_split (chkN_sound [(2, 131366914217, 1720667033850180, 103), (2, 133968239251, 1754405603141360, 105), (2, 146974864421, 1923098449597260, 115), (2, 193798715033, 2530392696838500, 151), (2, 196400040067, 2564131266129680, 153), (2, 204204015169, 2665346974003220, 159), (2, 212007990271, 2766562681876760, 165)] (sk_cons near423 (sk_cons near424 (sk_cons near425 (sk_cons near426 (sk_cons near427 (sk_cons near428 (sk_cons near429 sk_nil))))))) 3 1300662517 16869284645590 39 189 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1300662517 16869284645590 189 NB (by decide +kernel) rfl (by decide)))

private theorem near431 : Good 2 100783768547 1321131344875680 63 NB :=
  (chkN_sound [] sk_nil 2 100783768547 1321131344875680 63 NB (by decide +kernel) rfl (by decide))

private theorem near432 : Good 2 110696926109 1448982765347520 69 NB :=
  (chkN_sound [] sk_nil 2 110696926109 1448982765347520 69 NB (by decide +kernel) rfl (by decide))

private theorem near433 : Good 2 170175871481 2216091288178560 105 NB :=
  (chkN_sound [] sk_nil 2 170175871481 2216091288178560 105 NB (by decide +kernel) rfl (by decide))

private theorem near434 : Good 2 249481131977 3238902651953280 153 NB :=
  (chkN_sound [] sk_nil 2 249481131977 3238902651953280 153 NB (by decide +kernel) rfl (by decide))

private theorem near435 : Good 2 259394289539 3366754072425120 159 NB :=
  (chkN_sound [] sk_nil 2 259394289539 3366754072425120 159 NB (by decide +kernel) rfl (by decide))

private theorem near436 : Good 2 269307447101 3494605492896960 165 NB :=
  (chkN_sound [] sk_nil 2 269307447101 3494605492896960 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near437 : Good 3 1652192927 21308570078640 49 NB :=
  (good_split (chkN_sound [(2, 100783768547, 1321131344875680, 63), (2, 110696926109, 1448982765347520, 69), (2, 170175871481, 2216091288178560, 105), (2, 249481131977, 3238902651953280, 153), (2, 259394289539, 3366754072425120, 159), (2, 269307447101, 3494605492896960, 165)] (sk_cons near431 (sk_cons near432 (sk_cons near433 (sk_cons near434 (sk_cons near435 (sk_cons near436 sk_nil)))))) 3 1652192927 21308570078640 49 173 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1652192927 21308570078640 173 NB (by decide +kernel) rfl (by decide)))

private theorem near438 : Good 3 77653067569 1001946722239385 49 NB :=
  (chkN_sound [] sk_nil 3 77653067569 1001946722239385 49 NB (by decide +kernel) rfl (by decide))

private theorem near439 : Good 3 2074029419 26635712598300 61 NB :=
  (chkN_sound [] sk_nil 3 2074029419 26635712598300 61 NB (by decide +kernel) rfl (by decide))

private theorem near440 : Good 3 2144335501 27523569684910 63 NB :=
  (chkN_sound [] sk_nil 3 2144335501 27523569684910 63 NB (by decide +kernel) rfl (by decide))

private theorem near441 : Good 3 130804465561 1679381679322815 63 NB :=
  (chkN_sound [] sk_nil 3 130804465561 1679381679322815 63 NB (by decide +kernel) rfl (by decide))

private theorem near442 : Good 3 2355253747 30187140944740 69 NB :=
  (chkN_sound [] sk_nil 3 2355253747 30187140944740 69 NB (by decide +kernel) rfl (by decide))

private theorem near443 : Good 3 177206479681 2269806641918465 73 NB :=
  (chkN_sound [] sk_nil 3 177206479681 2269806641918465 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near444 : Good 4 35153041 443928543305 17 NB :=
  (good_split (chkN_sound [(3, 1019438189, 13317856299150, 31), (3, 1089744271, 14205713385760, 33), (3, 1300662517, 16869284645590, 39), (3, 1652192927, 21308570078640, 49), (3, 77653067569, 1001946722239385, 49), (3, 2074029419, 26635712598300, 61), (3, 2144335501, 27523569684910, 63), (3, 130804465561, 1679381679322815, 63), (3, 2355253747, 30187140944740, 69), (3, 177206479681, 2269806641918465, 73)] (sk_cons near400 (sk_cons near422 (sk_cons near430 (sk_cons near437 (sk_cons near438 (sk_cons near439 (sk_cons near440 (sk_cons near441 (sk_cons near442 (sk_cons near443 sk_nil)))))))))) 4 35153041 443928543305 17 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 35153041 443928543305 73 NB (by decide +kernel) rfl (by decide)))

private theorem near445 : Good 4 4253517961 53715684515597 17 NB :=
  (chkN_sound [] sk_nil 4 4253517961 53715684515597 17 NB (by decide +kernel) rfl (by decide))

private theorem near446 : Good 4 46788697571 590872557236208 17 NB :=
  (chkN_sound [] sk_nil 4 46788697571 590872557236208 17 NB (by decide +kernel) rfl (by decide))

private theorem near447 : Good 3 7628209897 99445065358080 33 NB :=
  (chkN_sound [] sk_nil 3 7628209897 99445065358080 33 NB (by decide +kernel) rfl (by decide))

private theorem near448 : Good 2 1757195060467 22909656931867680 195 NB :=
  (chkN_sound [] sk_nil 2 1757195060467 22909656931867680 195 NB (by decide +kernel) rfl (by decide))

private theorem near449 : Good 2 1811822886181 23618203022544000 201 NB :=
  (chkN_sound [] sk_nil 2 1811822886181 23618203022544000 201 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near450 : Good 3 9104637619 118091015112720 39 NB :=
  (good_split (chkN_sound [(2, 1757195060467, 22909656931867680, 195), (2, 1811822886181, 23618203022544000, 201)] (sk_cons near448 (sk_cons near449 sk_nil)) 3 9104637619 118091015112720 39 217 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 9104637619 118091015112720 217 NB (by decide +kernel) rfl (by decide)))

private theorem near451 : Good 3 15010348507 192674814131280 63 NB :=
  (chkN_sound [] sk_nil 3 15010348507 192674814131280 63 NB (by decide +kernel) rfl (by decide))

private theorem near452 : Good 4 246071287 3107658292440 17 NB :=
  (chkN_sound [(3, 7628209897, 99445065358080, 33), (3, 9104637619, 118091015112720, 39), (3, 15010348507, 192674814131280, 63)] (sk_cons near447 (sk_cons near450 (sk_cons near451 sk_nil))) 4 246071287 3107658292440 17 NB (by decide +kernel) rfl (by decide))

private theorem near453 : Good 4 29774625727 376028968933176 17 NB :=
  (chkN_sound [] sk_nil 4 29774625727 376028968933176 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near454 : Good 2 2687926703 35270683129344 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 2687926703 35270683129344 69 1789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2687926703 35270683129344 1789 3509 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2687926703 35270683129344 3509 5229 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2687926703 35270683129344 5229 6949 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2687926703 35270683129344 6949 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near455 : Good 2 2928636557 38382802228992 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 2928636557 38382802228992 75 1363 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2928636557 38382802228992 1363 NB (by decide +kernel) rfl (by decide)))

private theorem near456 : Good 2 3169346411 41494921328640 81 NB :=
  (chkN_sound [] sk_nil 2 3169346411 41494921328640 81 NB (by decide +kernel) rfl (by decide))

private theorem near457 : Good 2 276375030701 3616801080307584 85 NB :=
  (chkN_sound [] sk_nil 2 276375030701 3616801080307584 85 NB (by decide +kernel) rfl (by decide))

private theorem near458 : Good 2 409246870109 5344027180612224 103 NB :=
  (chkN_sound [] sk_nil 2 409246870109 5344027180612224 103 NB (by decide +kernel) rfl (by decide))

private theorem near459 : Good 2 4132185827 53943397727232 105 NB :=
  (chkN_sound [] sk_nil 2 4132185827 53943397727232 105 NB (by decide +kernel) rfl (by decide))

private theorem near460 : Good 2 512270687621 6682238393460864 115 NB :=
  (chkN_sound [] sk_nil 2 512270687621 6682238393460864 115 NB (by decide +kernel) rfl (by decide))

private theorem near461 : Good 2 5095025243 66391874125824 129 NB :=
  (chkN_sound [] sk_nil 2 5095025243 66391874125824 129 NB (by decide +kernel) rfl (by decide))

private theorem near462 : Good 2 688470300749 8969645931702144 133 NB :=
  (chkN_sound [] sk_nil 2 688470300749 8969645931702144 133 NB (by decide +kernel) rfl (by decide))

private theorem near463 : Good 2 6057864659 78840350524416 153 NB :=
  (chkN_sound [] sk_nil 2 6057864659 78840350524416 153 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near464 : Good 3 40118309 518686516608 33 NB :=
  (good_split (chkN_sound [(2, 2687926703, 35270683129344, 69), (2, 2928636557, 38382802228992, 75), (2, 3169346411, 41494921328640, 81), (2, 276375030701, 3616801080307584, 85), (2, 409246870109, 5344027180612224, 103), (2, 4132185827, 53943397727232, 105), (2, 512270687621, 6682238393460864, 115), (2, 5095025243, 66391874125824, 129), (2, 688470300749, 8969645931702144, 133), (2, 6057864659, 78840350524416, 153)] (sk_cons near454 (sk_cons near455 (sk_cons near456 (sk_cons near457 (sk_cons near458 (sk_cons near459 (sk_cons near460 (sk_cons near461 (sk_cons near462 (sk_cons near463 sk_nil)))))))))) 3 40118309 518686516608 33 153 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 40118309 518686516608 153 NB (by decide +kernel) rfl (by decide)))

private theorem near465 : Good 2 166681220783 2181044384429352 61 NB :=
  (chkN_sound [] sk_nil 2 166681220783 2181044384429352 61 NB (by decide +kernel) rfl (by decide))

private theorem near466 : Good 2 241378923863 3149302439307336 73 NB :=
  (chkN_sound [] sk_nil 2 241378923863 3149302439307336 73 NB (by decide +kernel) rfl (by decide))

private theorem near467 : Good 2 3782768297 49275219077760 81 NB :=
  (chkN_sound [] sk_nil 2 3782768297 49275219077760 81 NB (by decide +kernel) rfl (by decide))

private theorem near468 : Good 2 379282375703 4934297250399192 91 NB :=
  (chkN_sound [] sk_nil 2 379282375703 4934297250399192 91 NB (by decide +kernel) rfl (by decide))

private theorem near469 : Good 2 488455941743 6346032276977016 103 NB :=
  (chkN_sound [] sk_nil 2 488455941743 6346032276977016 103 NB (by decide +kernel) rfl (by decide))

private theorem near470 : Good 2 4931963729 64057784801088 105 NB :=
  (chkN_sound [] sk_nil 2 4931963729 64057784801088 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near471 : Good 3 47883143 615940238472 39 NB :=
  (good_split (chkN_sound [(2, 166681220783, 2181044384429352, 61), (2, 241378923863, 3149302439307336, 73), (2, 3782768297, 49275219077760, 81), (2, 379282375703, 4934297250399192, 91), (2, 488455941743, 6346032276977016, 103), (2, 4931963729, 64057784801088, 105)] (sk_cons near465 (sk_cons near466 (sk_cons near467 (sk_cons near468 (sk_cons near469 (sk_cons near470 sk_nil)))))) 3 47883143 615940238472 39 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 47883143 615940238472 105 NB (by decide +kernel) rfl (by decide)))

private theorem near472 : Good 3 2175447659 27928027128612 43 NB :=
  (chkN_sound [] sk_nil 3 2175447659 27928027128612 43 NB (by decide +kernel) rfl (by decide))

private theorem near473 : Good 3 2858753051 36583608374508 49 NB :=
  (chkN_sound [] sk_nil 3 2858753051 36583608374508 49 NB (by decide +kernel) rfl (by decide))

private theorem near474 : Good 3 78942479 1004955125928 63 NB :=
  (chkN_sound [] sk_nil 3 78942479 1004955125928 63 NB (by decide +kernel) rfl (by decide))

private theorem near475 : Good 3 293744964359 3740442978704016 63 NB :=
  (chkN_sound [] sk_nil 3 293744964359 3740442978704016 63 NB (by decide +kernel) rfl (by decide))

private theorem near476 : Good 3 86707313 1102208847792 69 NB :=
  (chkN_sound [] sk_nil 3 86707313 1102208847792 69 NB (by decide +kernel) rfl (by decide))

private theorem near477 : Good 3 6523754699 82876379981772 73 NB :=
  (chkN_sound [] sk_nil 3 6523754699 82876379981772 73 NB (by decide +kernel) rfl (by decide))

private theorem near478 : Good 3 94472147 1199462569656 75 NB :=
  (chkN_sound [] sk_nil 3 94472147 1199462569656 75 NB (by decide +kernel) rfl (by decide))

private theorem near479 : Good 4 1294139 16208953644 17 NB :=
  (chkN_sound [(3, 40118309, 518686516608, 33), (3, 47883143, 615940238472, 39), (3, 2175447659, 27928027128612, 43), (3, 2858753051, 36583608374508, 49), (3, 78942479, 1004955125928, 63), (3, 293744964359, 3740442978704016, 63), (3, 86707313, 1102208847792, 69), (3, 6523754699, 82876379981772, 73), (3, 94472147, 1199462569656, 75)] (sk_cons near464 (sk_cons near471 (sk_cons near472 (sk_cons near473 (sk_cons near474 (sk_cons near475 (sk_cons near476 (sk_cons near477 (sk_cons near478 sk_nil))))))))) 4 1294139 16208953644 17 NB (by decide +kernel) rfl (by decide))

private theorem near480 : Good 2 1373771255087 17971450427433984 285 NB :=
  (chkN_sound [] sk_nil 2 1373771255087 17971450427433984 285 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near481 : Good 3 4854315389 63279755026176 33 NB :=
  (good_split (chkN_sound [(2, 1373771255087, 17971450427433984, 285)] (sk_cons near480 sk_nil) 3 4854315389 63279755026176 33 301 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4854315389 63279755026176 301 NB (by decide +kernel) rfl (by decide)))

private theorem near482 : Good 2 909636067571 11872864036786272 159 NB :=
  (chkN_sound [] sk_nil 2 909636067571 11872864036786272 159 NB (by decide +kernel) rfl (by decide))

private theorem near483 : Good 2 944399229389 12323732291347776 165 NB :=
  (chkN_sound [] sk_nil 2 944399229389 12323732291347776 165 NB (by decide +kernel) rfl (by decide))

private theorem near484 : Good 2 1152978200297 15028941818716800 201 NB :=
  (chkN_sound [] sk_nil 2 1152978200297 15028941818716800 201 NB (by decide +kernel) rfl (by decide))

private theorem near485 : Good 2 1222504523933 15930678327839808 213 NB :=
  (chkN_sound [] sk_nil 2 1222504523933 15930678327839808 213 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near486 : Good 3 5793860303 75144709093584 39 NB :=
  (good_split (chkN_sound [(2, 909636067571, 11872864036786272, 159), (2, 944399229389, 12323732291347776, 165), (2, 1152978200297, 15028941818716800, 201), (2, 1222504523933, 15930678327839808, 213)] (sk_cons near482 (sk_cons near483 (sk_cons near484 (sk_cons near485 sk_nil)))) 3 5793860303 75144709093584 39 233 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5793860303 75144709093584 233 NB (by decide +kernel) rfl (by decide)))

private theorem near487 : Good 4 156590819 1977492344568 17 NB :=
  (chkN_sound [(3, 4854315389, 63279755026176, 33), (3, 5793860303, 75144709093584, 39)] (sk_cons near481 (sk_cons near486 sk_nil)) 4 156590819 1977492344568 17 NB (by decide +kernel) rfl (by decide))

private theorem near488 : Good 3 115407433603 1479256124474180 69 NB :=
  (chkN_sound [] sk_nil 3 115407433603 1479256124474180 69 NB (by decide +kernel) rfl (by decide))

private theorem near489 : Good 3 125742427657 1609778723692490 75 NB :=
  (chkN_sound [] sk_nil 3 125742427657 1609778723692490 75 NB (by decide +kernel) rfl (by decide))

private theorem near490 : Good 4 1722499009 21753766536385 17 NB :=
  (chkN_sound [(3, 115407433603, 1479256124474180, 69), (3, 125742427657, 1609778723692490, 75)] (sk_cons near488 (sk_cons near489 sk_nil)) 4 1722499009 21753766536385 17 NB (by decide +kernel) rfl (by decide))

private theorem near491 : Good 4 208422380089 2632221959856229 17 NB :=
  (chkN_sound [] sk_nil 4 208422380089 2632221959856229 17 NB (by decide +kernel) rfl (by decide))

private theorem near492 : Good 2 1241831195759 16207479288998400 165 NB :=
  (chkN_sound [] sk_nil 2 1241831195759 16207479288998400 165 NB (by decide +kernel) rfl (by decide))

private theorem near493 : Good 2 1516100662307 19765218645120000 201 NB :=
  (chkN_sound [] sk_nil 2 1516100662307 19765218645120000 201 NB (by decide +kernel) rfl (by decide))

private theorem near494 : Good 2 1607523817823 20951131763827200 213 NB :=
  (chkN_sound [] sk_nil 2 1607523817823 20951131763827200 213 NB (by decide +kernel) rfl (by decide))

private theorem near495 : Good 2 1744658551097 22730001441888000 231 NB :=
  (chkN_sound [] sk_nil 2 1744658551097 22730001441888000 231 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near496 : Good 3 7618596293 98826093225600 31 NB :=
  (good_split (chkN_sound [(2, 1241831195759, 16207479288998400, 165), (2, 1516100662307, 19765218645120000, 201), (2, 1607523817823, 20951131763827200, 213), (2, 1744658551097, 22730001441888000, 231)] (sk_cons near492 (sk_cons near493 (sk_cons near494 (sk_cons near495 sk_nil)))) 3 7618596293 98826093225600 31 231 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7618596293 98826093225600 231 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near497 : Good 2 18815486921 246895038873600 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 18815486921 246895038873600 69 1789 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 18815486921 246895038873600 1789 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near498 : Good 2 20500455899 268679895244800 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 20500455899 268679895244800 75 1363 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 20500455899 268679895244800 1363 NB (by decide +kernel) rfl (by decide)))

private theorem near499 : Good 2 22185424877 290464751616000 81 NB :=
  (chkN_sound [] sk_nil 2 22185424877 290464751616000 81 NB (by decide +kernel) rfl (by decide))

private theorem near500 : Good 2 4819292105243 62787586871193600 133 NB :=
  (chkN_sound [] sk_nil 2 4819292105243 62787586871193600 133 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near501 : Good 3 280828163 3630809395200 33 NB :=
  (good_split (chkN_sound [(2, 18815486921, 246895038873600, 69), (2, 20500455899, 268679895244800, 75), (2, 22185424877, 290464751616000, 81), (2, 4819292105243, 62787586871193600, 133)] (sk_cons near497 (sk_cons near498 (sk_cons near499 (sk_cons near500 sk_nil)))) 3 280828163 3630809395200 33 141 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 280828163 3630809395200 141 NB (by decide +kernel) rfl (by decide)))

private theorem near502 : Good 2 1689652467041 22045140019718400 73 NB :=
  (chkN_sound [] sk_nil 2 1689652467041 22045140019718400 73 NB (by decide +kernel) rfl (by decide))

private theorem near503 : Good 2 26479378079 344926892544000 81 NB :=
  (chkN_sound [] sk_nil 2 26479378079 344926892544000 81 NB (by decide +kernel) rfl (by decide))

private theorem near504 : Good 2 2309068804889 30064690271366400 85 NB :=
  (chkN_sound [] sk_nil 2 2309068804889 30064690271366400 85 NB (by decide +kernel) rfl (by decide))

private theorem near505 : Good 2 2654976629921 34540116702124800 91 NB :=
  (chkN_sound [] sk_nil 2 2654976629921 34540116702124800 91 NB (by decide +kernel) rfl (by decide))

private theorem near506 : Good 2 3419191592201 44422272173510400 103 NB :=
  (chkN_sound [] sk_nil 2 3419191592201 44422272173510400 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near507 : Good 3 335182001 4311586156800 39 NB :=
  (good_split (chkN_sound [(2, 1689652467041, 22045140019718400, 73), (2, 26479378079, 344926892544000, 81), (2, 2309068804889, 30064690271366400, 85), (2, 2654976629921, 34540116702124800, 91), (2, 3419191592201, 44422272173510400, 103)] (sk_cons near502 (sk_cons near503 (sk_cons near504 (sk_cons near505 (sk_cons near506 sk_nil))))) 3 335182001 4311586156800 39 107 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 335182001 4311586156800 107 NB (by decide +kernel) rfl (by decide)))

private theorem near508 : Good 3 15228133613 195496393372800 43 NB :=
  (chkN_sound [] sk_nil 3 15228133613 195496393372800 43 NB (by decide +kernel) rfl (by decide))

private theorem near509 : Good 3 552597353 7034693203200 63 NB :=
  (chkN_sound [] sk_nil 3 552597353 7034693203200 63 NB (by decide +kernel) rfl (by decide))

private theorem near510 : Good 4 9058973 113462793600 17 NB :=
  (chkN_sound [(3, 7618596293, 98826093225600, 31), (3, 280828163, 3630809395200, 33), (3, 335182001, 4311586156800, 39), (3, 15228133613, 195496393372800, 43), (3, 552597353, 7034693203200, 63)] (sk_cons near496 (sk_cons near501 (sk_cons near507 (sk_cons near508 (sk_cons near509 sk_nil))))) 4 9058973 113462793600 17 NB (by decide +kernel) rfl (by decide))

private theorem near511 : Good 4 1096135733 13842460819200 17 NB :=
  (chkN_sound [] sk_nil 4 1096135733 13842460819200 17 NB (by decide +kernel) rfl (by decide))

private theorem near512 : Good 4 12057493063 152276524244000 17 NB :=
  (chkN_sound [] sk_nil 4 12057493063 152276524244000 17 NB (by decide +kernel) rfl (by decide))

private theorem near513 : Good 4 1458956660623 18425572896317600 17 NB :=
  (chkN_sound [] sk_nil 4 1458956660623 18425572896317600 17 NB (by decide +kernel) rfl (by decide))

private theorem near514 : Good 4 3107227739 38917744936044 17 NB :=
  (chkN_sound [] sk_nil 4 3107227739 38917744936044 17 NB (by decide +kernel) rfl (by decide))

private theorem near515 : Good 4 375974556419 4747964882197368 17 NB :=
  (chkN_sound [] sk_nil 4 375974556419 4747964882197368 17 NB (by decide +kernel) rfl (by decide))

private theorem near516 : Good 4 152254159211 1906969502810892 17 NB :=
  (chkN_sound [] sk_nil 4 152254159211 1906969502810892 17 NB (by decide +kernel) rfl (by decide))

private theorem near517 : Good 4 1065779114477 13348786519794336 17 NB :=
  (chkN_sound [] sk_nil 4 1065779114477 13348786519794336 17 NB (by decide +kernel) rfl (by decide))


/- Increase the exponent of 7 using representatives made from divisors of 9. -/

private lemma twice_pow {p : ℕ} (h : 2 ≤ p) (e : ℕ) : sigmaPE p e ≤ 2 * p ^ e := by
  have := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 2) h e
  simpa [Nat.mul_comm] using this.le

private lemma sig_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (i j : ℕ) :
    ∑ d ∈ (p ^ i * q ^ j).divisors, d ≤ 4 * (p ^ i * q ^ j) := by
  rw [sig_mul_pow hq (not_dvd_pow hq hp hne.symm), sum_divisors_prime_pow_eq_sigmaPE hp]
  exact (Nat.mul_le_mul (twice_pow hp.two_le i) (twice_pow hq.two_le j)).trans_eq (by ring)

private lemma low_lift {m p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hp7 : p ≤ 7)
    (hnd : ¬ p ∣ m) (hm : 0 < m) (hk : 7 ≤ p ^ k) (hb : 505197 ∣ m * p ^ k)
    (hs : ∑ d ∈ m.divisors, d ≤ 4 * m) (hc : Cov (m * p ^ k))
    (hr : ∀ c, c < p → ∃ R ⊆ m.divisors, ∑ d ∈ R, d ≤ 13 ∧ (∑ d ∈ R, d) % p = c) :
    Cov (m * p ^ (k + 1)) := by
  refine cov_lift hp hnd hm 13 hc hr ?_ ?_
  · intro t ht hu
    obtain ⟨T,hT,hs⟩ := base_facts t ht (by omega)
    exact ⟨T, hT.trans (prop_mono (hb.trans ⟨p, by rw [pow_succ, mul_assoc]⟩) (by positivity)), hs⟩
  · have h3 := three_le_prop ((by decide : 3 ∣ 505197).trans hb) (by positivity)
    have hsize := Nat.le_of_dvd (by positivity) hb
    have hbound := Nat.mul_le_mul_left m hk
    rw [Nat.mul_comm m 7] at hbound
    refine le_trans ?_ (Nat.mul_le_mul_right _ hp3)
    omega

private lemma subset_of_dvd {n m : ℕ} (hm : 0 < m) (hn : n ∣ m) {R : Finset ℕ}
    (h : ∀ d ∈ R, d ∣ n) : R ⊆ m.divisors :=
  fun d hd => Nat.mem_divisors.mpr ⟨(h d hd).trans hn, hm.ne'⟩

private lemma residues7 {m : ℕ} (hm : 0 < m) (hd : 9 ∣ m) :
    ∀ c, c < 7 → ∃ R ⊆ m.divisors, ∑ d ∈ R, d ≤ 13 ∧ (∑ d ∈ R, d) % 7 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, Finset.empty_subset _, by decide⟩
  · exact ⟨{1}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{9}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{3}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{1,3}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{3,9}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{1,3,9}, subset_of_dvd hm hd (by decide), by decide⟩

private lemma covM0 {b : ℕ} (hb : 1 ≤ b) : Cov (6561 * (7 * 11 ^ b)) := by
  obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b-1, by omega⟩
  rw [← mul_assoc]
  exact cov11 j

private lemma base_dvd {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 505197 ∣ 6561 * (7 ^ a * 11 ^ b) := by
  exact Nat.mul_dvd_mul_left 6561 (Nat.mul_dvd_mul (Nat.pow_dvd_pow 7 ha) (Nat.pow_dvd_pow 11 hb))

private lemma cov7 {b : ℕ} (hb : 1 ≤ b) : ∀ k, Cov (6561 * 11 ^ b * 7 ^ (k + 1))
  | 0 => by simpa [mul_assoc, mul_left_comm, mul_comm] using covM0 hb
  | k + 1 => by
    have hn : ¬ 7 ∣ 6561 * 11 ^ b := by
      intro h
      rcases (by decide : Nat.Prime 7).dvd_mul.mp h with h | h
      · exact (by decide : ¬ 7 ∣ 6561) h
      · exact not_dvd_pow (by decide) (by decide) (by decide) h
    refine low_lift (by decide) (by decide) (by decide) hn (by positivity)
      (pow_ge_self (by decide) (Nat.succ_pos k)) ?_ ?_ (cov7 hb k) ?_
    · rw [show 6561 * 11 ^ b * 7 ^ (k + 1) = 6561 * (7 ^ (k + 1) * 11 ^ b) by ring]
      exact base_dvd (Nat.succ_pos k) hb
    · exact sig_pair (by decide : Nat.Prime 3) (by decide : Nat.Prime 11) (by decide) 8 b
    · exact residues7 (by positivity) (dvd_mul_of_dvd_left (by decide : 9 ∣ 6561) _)

private def Seed (a b : ℕ) : Prop :=
  let u := 7 ^ a * 11 ^ b
  let s := sigmaPE 3 8 * sigmaPE 7 a * sigmaPE 11 b
  Good 4 u s 17 NB ∧ LG 4 u s 17

private lemma seed_of_checks {a b u s : ℕ} (hu : 7 ^ a * 11 ^ b = u)
    (hs : sigmaPE 3 8 * sigmaPE 7 a * sigmaPE 11 b = s) (hinv : 12006 * u ≤ s)
    (hg : Good 4 u s 17 NB) (hl : lchk [] 4 u s 17 0 = true) : Seed a b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact lchk_sound [] lsk_nil 4 u s 17 0 hl rfl le_rfl hinv ys hlen (fun _ _ => Or.inl rfl) hc

private def size (a b : ℕ) := 6561 * (7 ^ a * 11 ^ b) * 17 ^ 4

private lemma size_mono {a b i j : ℕ} (ha : i ≤ a) (hb : j ≤ b) :
    size i j ≤ size a b :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hb)))

private theorem seed_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 b < NB) : Seed 2 b := by
  have hmax : b ≤ 10 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 11))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 539) (s := 6731244) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 5929) (s := 74604621) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 65219) (s := 821211768) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 717409) (s := 9033890385) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near39 (by decide +kernel)
  · exact seed_of_checks (u := 7891499) (s := 99373355172) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 86806489) (s := 1093107467829) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near48 (by decide +kernel)
  · exact seed_of_checks (u := 954871379) (s := 12024182707056) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 10503585169) (s := 132266010338553) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 115539436859) (s := 1454926114285020) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1270933805449) (s := 16004187257696157) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near49 (by decide +kernel)

private theorem seed_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 b < NB) : Seed 3 b := by
  have hmax : b ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 10))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 3773) (s := 47236800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near139 (by decide +kernel)
  · exact seed_of_checks (u := 41503) (s := 523541200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 456533) (s := 5762889600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near199 (by decide +kernel)
  · exact seed_of_checks (u := 5021863) (s := 63395722000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near301 (by decide +kernel)
  · exact seed_of_checks (u := 55240493) (s := 697356878400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 607645423) (s := 7670929598800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near307 (by decide +kernel)
  · exact seed_of_checks (u := 6684099653) (s := 84380229523200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near308 (by decide +kernel)
  · exact seed_of_checks (u := 73525096183) (s := 928182528691600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 808776058013) (s := 10210007819544000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near309 (by decide +kernel)

private theorem seed_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 4 b < NB) : Seed 4 b := by
  have hmax : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 4 9))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 26411) (s := 330775692) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near366 (by decide +kernel)
  · exact seed_of_checks (u := 290521) (s := 3666097253) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 3195731) (s := 40354634424) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near394 (by decide +kernel)
  · exact seed_of_checks (u := 35153041) (s := 443928543305) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near444 (by decide +kernel)
  · exact seed_of_checks (u := 386683451) (s := 4883241540996) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 4253517961) (s := 53715684515597) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near445 (by decide +kernel)
  · exact seed_of_checks (u := 46788697571) (s := 590872557236208) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near446 (by decide +kernel)
  · exact seed_of_checks (u := 514675673281) (s := 6499598157162929) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 5 b < NB) : Seed 5 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 5 8))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 184877) (s := 2315547936) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2033647) (s := 25663989624) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 22370117) (s := 282496848192) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 246071287) (s := 3107658292440) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near452 (by decide +kernel)
  · exact seed_of_checks (u := 2706784157) (s := 34184434179168) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 29774625727) (s := 376028968933176) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near453 (by decide +kernel)
  · exact seed_of_checks (u := 327520882997) (s := 4136318851227264) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_6 {b : ℕ} (hb : 1 ≤ b)
    (h : size 6 b < NB) : Seed 6 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 6 7))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1294139) (s := 16208953644) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near479 (by decide +kernel)
  · exact seed_of_checks (u := 14235529) (s := 179649236221) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 156590819) (s := 1977492344568) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near487 (by decide +kernel)
  · exact seed_of_checks (u := 1722499009) (s := 21753766536385) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near490 (by decide +kernel)
  · exact seed_of_checks (u := 18947489099) (s := 239292782646372) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 208422380089) (s := 2632221959856229) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near491 (by decide +kernel)

private theorem seed_7 {b : ℕ} (hb : 1 ≤ b)
    (h : size 7 b < NB) : Seed 7 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 7 7))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 9058973) (s := 113462793600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near510 (by decide +kernel)
  · exact seed_of_checks (u := 99648703) (s := 1257545962400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1096135733) (s := 13842460819200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near511 (by decide +kernel)
  · exact seed_of_checks (u := 12057493063) (s := 152276524244000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near512 (by decide +kernel)
  · exact seed_of_checks (u := 132632423693) (s := 1675051221916800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1458956660623) (s := 18425572896317600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near513 (by decide +kernel)

private theorem seed_8 {b : ℕ} (hb : 1 ≤ b)
    (h : size 8 b < NB) : Seed 8 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 8 6))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 63412811) (s := 794239673292) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 697540921) (s := 8802823045653) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 7672950131) (s := 96897240141624) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 84402451441) (s := 1065935828197305) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 928426965851) (s := 11725360296809796) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_9 {b : ℕ} (hb : 1 ≤ b)
    (h : size 9 b < NB) : Seed 9 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 9 5))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 443889677) (s := 5559677831136) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 4882786447) (s := 61619762628424) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 53710650917) (s := 678280695398592) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 590817160087) (s := 7461550955870440) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_10 {b : ℕ} (hb : 1 ≤ b)
    (h : size 10 b < NB) : Seed 10 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 10 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 3107227739) (s := 38917744936044) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near514 (by decide +kernel)
  · exact seed_of_checks (u := 34179505129) (s := 431338339707821) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 375974556419) (s := 4747964882197368) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near515 (by decide +kernel)

private theorem seed_11 {b : ℕ} (hb : 1 ≤ b)
    (h : size 11 b < NB) : Seed 11 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 11 3))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 21750594173) (s := 272424214670400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 239256535903) (s := 3019368379263600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_12 {b : ℕ} (hb : 1 ≤ b)
    (h : size 12 b < NB) : Seed 12 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 12 3))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 152254159211) (s := 1906969502810892) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near516 (by decide +kernel)
  · exact seed_of_checks (u := 1674795751321) (s := 21135578656154053) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_13 {b : ℕ} (hb : 1 ≤ b)
    (h : size 13 b < NB) : Seed 13 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 13 2))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1065779114477) (s := 13348786519794336) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near517 (by decide +kernel)

private theorem seed_all {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b)
    (h : size a b < NB) : Seed a b := by
  have hmax : a ≤ 13 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 14 1))
      (lt_of_le_of_lt (size_mono hbig hb) h)
  interval_cases a
  · exact seed_2 hb h
  · exact seed_3 hb h
  · exact seed_4 hb h
  · exact seed_5 hb h
  · exact seed_6 hb h
  · exact seed_7 hb h
  · exact seed_8 hb h
  · exact seed_9 hb h
  · exact seed_10 hb h
  · exact seed_11 hb h
  · exact seed_12 hb h
  · exact seed_13 hb h

private lemma nd_zero {q a b : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) :
    ¬ q ∣ 6561 * (7 ^ a * 11 ^ b) := by
  rw [show 6561 * (7 ^ a * 11 ^ b) = 3 ^ 8 * 7 ^ a * 11 ^ b by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · rcases hq.dvd_mul.mp h1 with h2 | h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
  · exact not_dvd_pow hq (by norm_num) (by omega) h1

private lemma sigmaBase (a b : ℕ) :
    ∑ d ∈ (6561 * (7 ^ a * 11 ^ b)).divisors, d =
      sigmaPE 3 8 * sigmaPE 7 a * sigmaPE 11 b := by
  have hn : ¬ 11 ∣ 3 ^ 8 * 7 ^ a := by
    intro hd
    rcases (by decide : Nat.Prime 11).dvd_mul.mp hd with h | h
    · exact not_dvd_pow (by decide) (by decide) (by decide) h
    · exact not_dvd_pow (by decide) (by decide) (by decide) h
  have h7 : ¬ 7 ∣ 3 ^ 8 := not_dvd_pow (by decide) (by decide) (by decide)
  rw [show 6561 * (7 ^ a * 11 ^ b) = 3 ^ 8 * 7 ^ a * 11 ^ b by ring,
    sig_mul_pow (by decide) hn, sig_mul_pow (by decide) h7,
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]

private lemma core {a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ} (ha0 : 2 ≤ a) (hb : 1 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h17 : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 6561 * (7 ^ a * 11 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (6561 * (7 ^ a * 11 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (6561 * (7 ^ a * 11 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have ha : 1 ≤ a := by omega
  have hu0 : 77 ≤ 7 ^ a * 11 ^ b :=
    Nat.mul_le_mul (pow_ge_self (q := 7) (by decide) ha) (pow_ge_self (q := 11) (by decide) hb)
  have h505197 := base_dvd ha hb
  have hcov : Cov (6561 * (7 ^ a * 11 ^ b)) := by
    obtain ⟨j,rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
    rw [show 6561 * (7 ^ (j+1) * 11 ^ b) = 6561 * 11 ^ b * 7 ^ (j+1) by ring]
    exact cov7 hb j
  have small : 6561 * (7 ^ a * 11 ^ b) * 17 ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 6561 * (7 ^ a * 11 ^ b) * 17 ^ 4 =
      6561 * (7 ^ a * 11 ^ b * 17 * 17 * 17 * 17) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (h17.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  obtain ⟨hg, hl⟩ := seed_all ha0 hb small
  exact core_gen hu0 (sigmaBase a b) hcov h505197 (fun q hq h => nd_zero hq h) hg hl
    hq1 hq2 hq3 hq4 h17 h12 h23 h34 he1 he2 he3 he4 hn hW hdef


end Eleven

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by

  intro xs ys ⟨hxs, hys, hlen⟩ _
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7', a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p11', b⟩, xs3, h11, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨_, rfl, _, hh⟩
  rcases h7 with ⟨_, rfl, ha, _⟩
  rcases h11 with ⟨_, rfl, hb, _⟩
  have he : e3 = 8 := (hh rfl).symm
  subst e3
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨h17, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hfirst : 17 ≤ q1 := by
    by_contra! ht
    change 15 ≤ q1 at h17
    interval_cases q1 <;> revert hq1 <;> decide
  have hn_eq : n = 6561 * (7 ^ a * 11 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  exact Eleven.core ha hb hq1 hq2 hq3 hq4 hfirst h12 h23 h34 he1 he2 he3 he4 hn hW hdef

