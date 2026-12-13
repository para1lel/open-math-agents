import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1.R1.H2.R1.H3.R1.H2.R1
-- Credit: @para1lel
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (31, 1, false), (83, 1, false), (97, 1, false)] 99 2 (10 ^ 21)

/-
After removing all repeated prime factors, the fixed part is M and the
remaining primes are p and q. Deficiency of M*p forces p ≥ 832, bounding
the repeated factor k by 67924. Divisors of M supply an interval of subset
sums. We extend it with the p and q blocks, then scale by k and fill in
residues using disjoint small divisors. It suffices to represent the excess
σ(n) - 2n, which is at most 2n/q. Only the possible excess 30 lies below
the interval, and a finite set of modular obstructions rules that out.
-/

namespace OMA.Interval8397
open Finset

/-- All sums in the interval from 31 to `n - 31` occur in `A`. -/
def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, 31 ≤ z → z + 31 ≤ n → ∃ T ⊆ A, ∑ x ∈ T, x = z

theorem Covers.mono {A B : Finset ℕ} {n : ℕ} (h : Covers A n) (ab : A ⊆ B) : Covers B n := by
  intro z lo hi
  obtain ⟨T, ht, e⟩ := h z lo hi
  exact ⟨T, ht.trans ab, e⟩

theorem Covers.adjoin {A : Finset ℕ} {n d : ℕ} (h : Covers A n) (hd : d ∉ A)
    (gap : d + 61 ≤ n) : Covers (insert d A) (n + d) := by
  intro z lo hi
  by_cases hz : z + 31 ≤ n
  · exact h.mono (subset_insert d A) z lo hz
  obtain ⟨T, ht, e⟩ := h (z-d) (by omega) (by omega)
  exact ⟨insert d T, insert_subset_insert d ht, by
    rw [sum_insert (fun hmem => hd (ht hmem)), e]; omega⟩

/-- Build an interval with a scaled copy of a second interval. The small
    unscaled summands fill in the gaps between consecutive multiples. -/
theorem Covers.scale {A B : Finset ℕ} {n m p : ℕ} (ha : Covers A n) (hb : Covers B m)
    (hm : 62 ≤ m) (hp : 0 < p) (hw : 31 * p + 62 ≤ n)
    (dis : Disjoint A (B.image (· * p))) :
    Covers (A ∪ B.image (· * p)) (n + (m-31) * p) := by
  intro z lo hi
  by_cases hz : z + 31 ≤ n
  · exact ha.mono subset_union_left z lo hz
  let y := min ((z-31)/p) (m-31)
  have yl : 31 ≤ y := le_min ((Nat.le_div_iff_mul_le hp).mpr (by omega)) (by omega)
  have yu : y ≤ m - 31 := min_le_right _ _
  have ylo : y * p ≤ z - 31 := (Nat.le_div_iff_mul_le hp).mp (min_le_left _ _)
  have yhi : z - y * p + 31 ≤ n := by
    unfold y
    rcases le_total ((z-31)/p) (m-31) with h | h
    · rw [min_eq_left h]
      have := Nat.lt_div_mul_add (a := z-31) hp
      omega
    · rw [min_eq_right h]
      omega
  obtain ⟨T, ht, et⟩ := ha (z - y*p) (by omega) yhi
  obtain ⟨U, hu, eu⟩ := hb y yl (by omega)
  refine ⟨T ∪ U.image (· * p), union_subset_union ht (image_mono _ hu), ?_⟩
  rw [sum_union (dis.mono ht (image_mono _ hu)), sum_image, et]
  · rw [← sum_mul, eu]
    omega
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hp e

private def possible : List ℕ → ℕ → Bool
  | [], z => z == 0
  | d :: L, z => possible L z || (decide (d ≤ z) && possible L (z-d))

private theorem possible_sound {L : List ℕ} (hn : L.Nodup) {z : ℕ} (h : possible L z = true) :
    ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = z := by
  induction L generalizing z with
  | nil =>
    simp only [possible, beq_iff_eq] at h
    exact ⟨∅, empty_subset _, by simp [h]⟩
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp hn
    simp only [possible, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h with h | ⟨le, h⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      exact ⟨T, ht.trans (subset_insert ..), et⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      refine ⟨insert d T, insert_subset_insert d ht, ?_⟩
      rw [sum_insert (fun hx => hd (List.mem_toFinset.mp (ht hx))), et]
      omega

private def growth : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d :: L => decide (d + 61 ≤ n) && growth (n+d) L

private theorem extend_list {L : List ℕ} {A : Finset ℕ} {n : ℕ} (base : Covers A n)
    (nodup : L.Nodup) (dis : ∀ d ∈ L, d ∉ A) (ok : growth n L = true) :
    Covers (A ∪ L.toFinset) (n + L.sum) := by
  induction L generalizing A n with
  | nil => simpa using base
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp nodup
    simp only [growth, Bool.and_eq_true, decide_eq_true_eq] at ok
    have step := base.adjoin (dis d (by simp)) ok.1
    have hdis : ∀ a ∈ L, a ∉ insert d A := by
      intro a ha ha'
      rcases mem_insert.mp ha' with rfl | h
      · exact hd ha
      · exact dis a (List.mem_cons_of_mem _ ha) h
    simpa [add_assoc] using ih step hn hdis ok.2

private def seed : List ℕ := [1, 3, 5, 13, 15, 19, 23, 31]

private theorem seed_cover : Covers seed.toFinset 110 := by
  have cert : (List.range 49).all (fun i => possible seed (i+31)) = true := by decide +kernel
  intro z hz hz'
  apply possible_sound (by decide : seed.Nodup)
  have := List.all_eq_true.mp cert (z-31) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel hz] using this

/-- Bounded merge for the closed kernel calculation. Only the resulting
    divisor certificate matters, so no sorting theorem is needed. -/
private def mergeDivs : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | n+1, x :: xs, y :: ys =>
      if x ≤ y then x :: mergeDivs n xs (y :: ys)
      else y :: mergeDivs n (x :: xs) ys

private def withPrime (ds : List ℕ) (p : ℕ) : List ℕ :=
  mergeDivs (2 * ds.length) ds (ds.map (· * p))

/-- Start with 1 and merge each successive prime multiple into the list.
    Omit the eight seed divisors and the product itself. The certificate
    below checks membership and the interval bounds directly. -/
private def extra : List ℕ :=
  (([3, 5, 13, 19, 23, 31, 83, 97].foldl withPrime [1]).drop 8).dropLast

abbrev M : ℕ := 21268044915

set_option maxRecDepth 4096 in
private theorem prefix_cover : Covers M.properDivisors 21216977805 := by
  have hchain : (seed ++ extra).IsChain (· < ·) := by decide +kernel
  have hn : (seed ++ extra).Nodup := (List.isChain_iff_pairwise.mp hchain).imp LT.lt.ne
  obtain ⟨_, hne, dis⟩ := List.nodup_append.mp hn
  have hdis : ∀ d ∈ extra, d ∉ seed.toFinset := fun d hd h =>
    dis d (List.mem_toFinset.mp h) d hd rfl
  have divs : (seed ++ extra).all (fun d => decide (d ∣ M ∧ d < M)) = true := by decide +kernel
  have h := extend_list seed_cover hne hdis (by decide +kernel)
  rw [show 110 + extra.sum = 21216977805 from by decide +kernel] at h
  apply h.mono
  intro d hd
  rw [← List.toFinset_append] at hd
  exact Nat.mem_properDivisors.mpr (of_decide_eq_true (List.all_eq_true.mp divs d (List.mem_toFinset.mp hd)))


private theorem scaled_disjoint {A : Finset ℕ} {a p : ℕ}
    (ha : ∀ x ∈ A, x ∣ a) (hp : p.Prime) (hc : a.Coprime p) :
    Disjoint A (M.properDivisors.image (· * p)) := by
  refine Finset.disjoint_left.mpr ?_
  intro d hd hm
  obtain ⟨x, _, rfl⟩ := mem_image.mp hm
  exact hp.coprime_iff_not_dvd.mp hc.symm ((dvd_mul_left _ _).trans (ha _ hd))

private theorem extend_scaled {A : Finset ℕ} {a p : ℕ} (ha : ∀ x ∈ A, x ∣ a) (hm : M ∣ a) :
    ∀ x ∈ A ∪ M.properDivisors.image (· * p), x ∣ a*p := by
  intro x hx
  rcases mem_union.mp hx with h | h
  · exact (ha x h).trans (dvd_mul_right _ _)
  obtain ⟨d, hd, rfl⟩ := mem_image.mp h
  exact mul_dvd_mul_right (((Nat.mem_properDivisors.mp hd).1).trans hm) _


private theorem coprime_M {p : ℕ} (hp : p.Prime) (hl : 99 ≤ p) : M.Coprime p := by
  rw [show M = 3*5*13*19*23*31*83*97 from by decide]
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide) d; omega)).symm

private theorem blocks {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hl : 832 ≤ p) (hlt : p < q) (hu : q ≤ 57000000) :
    Covers (M*p*q).properDivisors (2*M*p + 31) := by
  have cp := coprime_M hp (by omega)
  have cq := Nat.coprime_mul_iff_left.mpr
    ⟨coprime_M hq (by omega), (Nat.coprime_primes hp hq).mpr hlt.ne⟩
  have base : ∀ d ∈ M.properDivisors, d ∣ M := fun _ h => (Nat.mem_properDivisors.mp h).1
  have h1 := prefix_cover.scale prefix_cover (by decide) hp.pos (by omega)
    (scaled_disjoint base hp cp)
  have left := extend_scaled (p := p) base (dvd_refl M)
  have h2 := h1.scale prefix_cover (by decide) hq.pos (by omega)
    (scaled_disjoint left hq cq)
  have hltp : M < M*p := lt_mul_of_one_lt_right (by decide) hp.one_lt
  have hltq : M*p < M*p*q := lt_mul_of_one_lt_right (Nat.mul_pos (by decide) hp.pos) hq.one_lt
  have small : ∀ d ∈ M.properDivisors ∪ M.properDivisors.image (· * p), d < M*p := by
    intro d hd
    rcases mem_union.mp hd with h | h
    · exact (Nat.mem_properDivisors.mp h).2.trans hltp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h
    exact Nat.mul_lt_mul_of_pos_right (Nat.mem_properDivisors.mp ha).2 hp.pos
  have h3 := h2.adjoin (d := M*p) (by
    intro hm
    rcases mem_union.mp hm with h | h
    · exact (lt_irrefl _ (small _ h))
    obtain ⟨d, _, e⟩ := mem_image.mp h
    exact hq.coprime_iff_not_dvd.mp cq.symm ⟨d, by rw [mul_comm q d, e]⟩)
    (by unfold M; omega)
  intro z lo hi
  refine (h3.mono ?_) z lo (by unfold M at *; omega)
  intro d h
  rcases mem_insert.mp h with rfl | h
  · exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, hltq⟩
  refine Nat.mem_properDivisors.mpr ⟨extend_scaled left (dvd_mul_right _ _) d h, ?_⟩
  rcases mem_union.mp h with h | h
  · exact (small _ h).trans hltq
  obtain ⟨a, ha, rfl⟩ := mem_image.mp h
  exact Nat.mul_lt_mul_of_pos_right ((Nat.mem_properDivisors.mp ha).2.trans hltp) hq.pos

/-- For large multipliers the residual summands are all below the multiplier. -/
private theorem residue_small {L : List ℕ} {a b k z : ℕ}
    (chain : (seed ++ L).IsChain (· < ·))
    (divs : (seed ++ L).all (fun d => decide (d ∣ M ∧ d < a)) = true)
    (hg : growth 110 L = true) (hs : b + 100 ≤ 110 + L.sum)
    (lo : a ≤ k) (hi : k ≤ b) (zl : 70 ≤ z) (zu : z < 70 + k) :
    ∃ T ⊆ M.divisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ x ∈ T, x = z := by
  have hn : (seed ++ L).Nodup := (List.isChain_iff_pairwise.mp chain).imp LT.lt.ne
  obtain ⟨_, hne, dis⟩ := List.nodup_append.mp hn
  have hdis : ∀ d ∈ L, d ∉ seed.toFinset := fun d hd h =>
    dis d (List.mem_toFinset.mp h) d hd rfl
  have h := extend_list seed_cover hne hdis hg
  obtain ⟨T, ht, et⟩ := h z (by omega) (by omega)
  rw [← List.toFinset_append] at ht
  have ht' : ∀ d ∈ T, d ∣ M ∧ d < a := fun d hd =>
    of_decide_eq_true (List.all_eq_true.mp divs d (List.mem_toFinset.mp (ht hd)))
  refine ⟨T, fun d hd => Nat.mem_divisors.mpr ⟨(ht' d hd).1, by decide⟩, ?_, et⟩
  intro d hd hk
  exact (not_lt_of_ge (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (ht' d hd).1 (by decide)) hk))
    ((ht' d hd).2.trans_le lo)

set_option maxRecDepth 4096 in
private theorem residue {k z : ℕ} (hk : k = 1 ∨ k = 31 ∨ 83 ≤ k) (hu : k ≤ 67924)
    (zl : 70 ≤ z) (zu : z < 70 + k) (hne : k ≠ 1) :
    ∃ T ⊆ M.divisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ x ∈ T, x = z := by
  rcases hk with rfl | rfl | hl
  · contradiction
  · let L : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 57]
    have cert : (List.range 31).all (fun i => possible L (i+70)) = true := by decide +kernel
    have h := List.all_eq_true.mp cert (z-70) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel zl] at h
    obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
    have d : ∀ x ∈ L.toFinset, x ∣ M ∧ ¬31 ∣ x := by decide +kernel
    exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
      fun x h => (d x (ht h)).2, e⟩
  by_cases h0 : k ≤ 240
  · exact residue_small (L := extra.take 4) (a := 83) (b := 240)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) zl zu
  by_cases h1 : k ≤ 1073
  · exact residue_small (L := extra.take 11) (a := 241) (b := 1073)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) zl zu
  by_cases h2 : k ≤ 7934
  · exact residue_small (L := extra.take 26) (a := 1074) (b := 7934)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) zl zu
  exact residue_small (L := extra.take 62) (a := 7935) (b := 67924)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by omega) (by omega) zl zu

private theorem lift_blocks {k p q : ℕ} (kp : 0 < k) (hu : k ≤ 67924)
    (hk : k = 1 ∨ k = 31 ∨ 83 ≤ k) (hp : p.Prime) (hq : q.Prime)
    (hl : 832 ≤ p) (hlt : p < q) (hmax : q ≤ 57000000)
    (z : ℕ) (lo : 31 ≤ z) (hi : z ≤ 2*M*p*k) :
    ∃ T ⊆ (M*p*q*k).properDivisors, ∑ x ∈ T, x = z := by
  have block := blocks hp hq hl hlt hmax
  by_cases hone : k = 1
  · subst k
    rw [mul_one] at hi ⊢
    exact block z lo (by omega)
  have mlt : M < M*p*q*k := by
    have h : M < M*p := lt_mul_of_one_lt_right (by decide) hp.one_lt
    exact h.trans_le ((Nat.le_mul_of_pos_right _ hq.pos).trans (Nat.le_mul_of_pos_right _ kp))
  have md : M ∣ M*p*q*k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
  have sub : M.divisors ⊆ (M*p*q*k).properDivisors := by
    intro d hd
    have hd' := (Nat.mem_divisors.mp hd).1
    exact Nat.mem_properDivisors.mpr ⟨hd'.trans md,
      (Nat.le_of_dvd (by decide) hd').trans_lt mlt⟩
  by_cases small : z + 31 ≤ 21216977805
  · exact (prefix_cover.mono (Nat.properDivisors_subset_divisors.trans sub)) z lo small
  let y := (z-70)/k
  have yli : 31 ≤ y := (Nat.le_div_iff_mul_le kp).mpr (by omega)
  have yhi : y ≤ 2*M*p := Nat.le_of_mul_le_mul_right
    ((Nat.div_mul_le_self (z-70) k).trans (by omega)) kp
  have rlo : 70 ≤ z - y*k := by have := Nat.div_mul_le_self (z-70) k; unfold y; omega
  have rhi : z - y*k < 70+k := by have := Nat.lt_div_mul_add (a := z-70) kp; unfold y; omega
  obtain ⟨T, ht, hnd, et⟩ := residue hk hu rlo rhi hone
  obtain ⟨U, hu, eu⟩ := block y yli (by omega)
  have dis : Disjoint T (U.image (· * k)) := by
    refine disjoint_left.mpr ?_
    intro d hd hm
    obtain ⟨x, _, rfl⟩ := mem_image.mp hm
    exact hnd _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * k), union_subset (ht.trans sub) ?_, ?_⟩
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    obtain ⟨dvd, lt⟩ := Nat.mem_properDivisors.mp (hu hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dvd k, Nat.mul_lt_mul_of_pos_right lt kp⟩
  rw [sum_union dis, sum_image, et]
  · rw [← sum_mul, eu]; omega
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right kp e


private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | a+1 => geom p a + p^(a+1)

private def factor (a b c : ℕ) := 31^a * 83^b * 97^c

private def coeff (a b c : ℕ) :=
  5376 * geom 31 (a+1) * geom 83 (b+1) * geom 97 (c+1)

/-- When a prefix exponent grows, either a common divisor excludes 30
    or a least residue for the tail product exceeds the size cap. -/
private def rulesOut (s n r : ℕ) : Prop :=
  Nat.gcd s n ≠ 1 ∨
    (r < s ∧ s ∣ n*r+1 ∧ 10^21 ≤ 15*n*r)

private instance (s n r : ℕ) : Decidable (rulesOut s n r) := by
  unfold rulesOut; infer_instance

private theorem ruled {s n r t y : ℕ} (h : rulesOut s n r) (he : n*t+1 = s*y)
    (hl : 15*n*t < 10^21) : False := by
  have g1 : Nat.gcd s n = 1 := by
    have hdiv : Nat.gcd s n ∣ n*t + 1 := by rw [he]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _
    exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) _)).mpr hdiv)
  rcases h with h | ⟨rs, hd, hs⟩
  · exact h g1
  have lt : t < r := lt_of_not_ge (fun h => (not_le_of_gt hl) (hs.trans (Nat.mul_le_mul_left _ h)))
  have hmod : n*t+1 ≡ n*r+1 [MOD s] := by
    rw [he]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans (Nat.modEq_zero_iff_dvd.mpr hd).symm
  exact lt.ne ((Nat.ModEq.cancel_left_of_coprime g1
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hmod)).eq_of_lt_of_lt (lt.trans rs) rs)

private def witness : ℕ → ℕ → ℕ
  | 0, 1 => 21470184683
  | 0, 2 => 77833156811
  | 1, 0 => 11123797397
  | 1, 1 => 4133806522805
  | 3, 0 => 28725938802389
  | _, _ => 0

private theorem larger {a b c t y : ℕ} (hm : factor a b c ≤ 67924)
    (he : 1417869661 * factor a b c * t + 1 = coeff a b c * y)
    (hl : M * factor a b c * t < 10^21) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have ha : a < 4 := by
    by_contra! h
    have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 31) h)
      (Nat.pow_le_pow_right (by decide : 0 < 83) (Nat.zero_le b)))
      (Nat.pow_le_pow_right (by decide : 0 < 97) (Nat.zero_le c))
    exact absurd (low.trans hm) (by decide)
  have hb : b < 3 := by
    by_contra! h
    have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 31) (Nat.zero_le a))
      (Nat.pow_le_pow_right (by decide : 0 < 83) h))
      (Nat.pow_le_pow_right (by decide : 0 < 97) (Nat.zero_le c))
    exact absurd (low.trans hm) (by decide)
  have hc : c < 3 := by
    by_contra! h
    have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 31) (Nat.zero_le a))
      (Nat.pow_le_pow_right (by decide : 0 < 83) (Nat.zero_le b)))
      (Nat.pow_le_pow_right (by decide : 0 < 97) h)
    exact absurd (low.trans hm) (by decide)
  have tab : ∀ a ∈ range 4, ∀ b ∈ range 3, ∀ c ∈ range 3, factor a b c ≤ 67924 →
      (a = 0 ∧ b = 0 ∧ c = 0) ∨ rulesOut (coeff a b c) (1417869661 * factor a b c) (witness a c) :=
    by decide +kernel
  refine (tab a (mem_range.mpr ha) b (mem_range.mpr hb) c (mem_range.mpr hc) hm).resolve_right ?_
  intro bad
  exact ruled bad he (by rw [← mul_assoc]; exact hl)

/-- Check that the prescribed product and sum of divisors are incompatible
    modulo m, with the only two possible tail shapes p*q and p²*q. -/
private def impossible (m t y : ℕ) (square : Bool) : Bool :=
  (List.range m).all fun x => (List.range m).all fun z =>
    let u := if square then x^2 else x
    let v := if square then 1+x+x^2 else 1+x
    decide (u*z % m = t % m → v*(1+z) % m ≠ y % m)

private def modulus (j : ℕ) (square : Bool) : ℕ :=
  if j % 2 = 1 then 2 else if j % 3 ≠ 0 then 3 else if j % 4 = 0 then 4 else
    if j = 6 ∨ (j = 18 ∧ square = true) then 11 else 5

private def tailProduct (j : ℕ) := 841800971 + 1416167424*j
private def tailSum (j : ℕ) := tailProduct j + 1011847 + 1702237*j

set_option maxRecDepth 4096 in
private theorem table : ∀ j ∈ range 33, ∀ square : Bool, 0 < modulus j square ∧
    impossible (modulus j square) (tailProduct j) (tailSum j) square = true := by decide +kernel

private theorem obstruct {j : ℕ} (hj : j < 33) (p q : ℕ) (sq : Bool)
    (ht : tailProduct j = (if sq then p^2 else p)*q)
    (hy : tailSum j = (if sq then 1+p+p^2 else 1+p)*(1+q)) : False := by
  obtain ⟨hm, h⟩ := table j (mem_range.mpr hj) sq
  let m := modulus j sq
  have check := List.all_eq_true.mp (List.all_eq_true.mp h (p%m)
    (List.mem_range.mpr (Nat.mod_lt _ hm))) (q%m) (List.mem_range.mpr (Nat.mod_lt _ hm))
  have hp : p%m ≡ p [MOD m] := Nat.mod_mod ..
  have hq : q%m ≡ q [MOD m] := Nat.mod_mod ..
  have sp := (Nat.ModEq.refl (n := m) 1).add hp
  have sq' := (Nat.ModEq.refl (n := m) 1).add hq
  rw [ht, hy] at check
  apply of_decide_eq_true check
  · exact Nat.ModEq.mul (by split <;> [exact hp.pow 2; exact hp]) hq
  · exact Nat.ModEq.mul (by split <;> [exact sp.add (hp.pow 2); exact sp]) sq'

private theorem residueClass {t y : ℕ} (hsmall : t ≤ 47018896377)
    (he : 1417869661 * t + 1 = 1416167424 * y) :
    ∃ r < 33, tailProduct r = t ∧ tailSum r = y := by
  have hmod : 1417869661 * t + 1 ≡ 1417869661 * 841800971 + 1 [MOD 1416167424] := by
    rw [he]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans (by decide)
  have rem := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1416167424 1417869661 = 1)
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hmod)
  generalize hr : t / 1416167424 = r
  have tr : tailProduct r = t := by
    change t % 1416167424 = 841800971 at rem
    unfold tailProduct
    rw [← hr, ← rem, Nat.mod_add_div]
  refine ⟨r, ?_, tr, ?_⟩
  · unfold tailProduct at tr; linarith only [tr, hsmall]
  · unfold tailSum tailProduct
    unfold tailProduct at tr
    linarith only [he, tr]

private theorem noThirty {p q i j : ℕ} (hp : 832 ≤ p) (hq : 832 ≤ q)
    (hsmall : p^(i+1)*q^(j+1) ≤ 47018896377)
    (he : 1417869661 * (p^(i+1)*q^(j+1)) + 1 = 1416167424 * (geom p (i+1)*geom q (j+1))) : False := by
  let t := p^(i+1)*q^(j+1)
  obtain ⟨r, hr, tr, yr⟩ := residueClass hsmall he
  have sum : i+j < 2 := by
    by_contra! hh
    have low := Nat.mul_le_mul (Nat.pow_le_pow_left hp (i+1)) (Nat.pow_le_pow_left hq (j+1))
    rw [← pow_add] at low
    have high := (Nat.pow_le_pow_right (by decide : 0 < 832) (by omega : 4 ≤ i+1+(j+1))).trans low
    exact absurd (high.trans hsmall) (by decide)
  rcases (by omega : (i=0 ∧ j=0) ∨ (i=1 ∧ j=0) ∨ (i=0 ∧ j=1)) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact obstruct hr p q false (by simpa [t] using tr) (by simpa [geom] using yr)
  · exact obstruct hr p q true (by simpa [t] using tr) (by simpa [geom] using yr)
  · exact obstruct hr q p true (by simpa [t, mul_comm] using tr) (by simpa [geom, mul_comm] using yr)

private def core (d e f a b c : ℕ) : ℕ :=
  3*5*13^(d+1)*19^(e+1)*23^(f+1)*31^(a+1)*83^(b+1)*97^(c+1)

private theorem core_pos (d e f a b c : ℕ) : 0 < core d e f a b c := by
  unfold core; positivity

private theorem core0 : core 0 0 0 0 0 0 = M := by decide

private theorem core_split (a b c : ℕ) : core 0 0 0 a b c = M * factor a b c := by
  unfold core M factor; ring

private theorem core_dvd {d e f a b c d' e' f' a' b' c' : ℕ}
    (hd : d ≤ d') (he : e ≤ e') (hf : f ≤ f') (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    core d e f a b c ∣ core d' e' f' a' b' c' := by
  unfold core
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
    (dvd_refl _) (pow_dvd_pow _ (Nat.succ_le_succ hd))) (pow_dvd_pow _ (Nat.succ_le_succ he)))
    (pow_dvd_pow _ (Nat.succ_le_succ hf))) (pow_dvd_pow _ (Nat.succ_le_succ ha)))
    (pow_dvd_pow _ (Nat.succ_le_succ hb))) (pow_dvd_pow _ (Nat.succ_le_succ hc))

private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem core_sum (d e f a b c : ℕ) :
    ∑ x ∈ (core d e f a b c).divisors, x =
    24 * geom 13 (d+1) * geom 19 (e+1) * geom 23 (f+1) * geom 31 (a+1) * geom 83 (b+1) * geom 97 (c+1) := by
  unfold core
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)*31^(a+1)*83^(b+1)) (97^(c+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)*31^(a+1)) (83^(b+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)) (31^(a+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)) (23^(f+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)) (19^(e+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5) (13^(d+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime 3 5)]
  rw [geom_eq (by decide : Nat.Prime 13), geom_eq (by decide : Nat.Prime 19),
    geom_eq (by decide : Nat.Prime 23), geom_eq (by decide : Nat.Prime 31),
    geom_eq (by decide : Nat.Prime 83), geom_eq (by decide : Nat.Prime 97)]
  have e3 : ∑ x ∈ Nat.divisors 3, x = 4 := by decide
  have e5 : ∑ x ∈ Nat.divisors 5, x = 6 := by decide
  rw [e3,e5]

private theorem calc_sum (a b c : ℕ) :
    ∑ x ∈ (core 0 0 0 a b c).divisors, x = 30 * coeff a b c := by
  rw [core_sum]
  unfold coeff
  simp only [← mul_assoc]
  rfl

private theorem core_coprime {p : ℕ} (hp : p.Prime) (hl : 99 ≤ p) (a b c : ℕ) :
    (core 0 0 0 a b c).Coprime p := by
  have hh := coprime_M hp hl
  rw [← core0] at hh
  unfold core at hh ⊢
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _)] at hh ⊢
  exact hh

private theorem sigma_lt {n d : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : ∑ x ∈ d.divisors, x < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd,lt⟩)
  unfold Nat.Deficient at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega

private theorem freeze {d e f a b c p q i j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : ∀ x ∈ (core d e f a b c*p^(i+1)*q^(j+1)).properDivisors, x.Deficient) :
    d = 0 ∧ e = 0 ∧ f = 0 := by
  let X := core d e f a b c
  have low : X < X*p^(i+1)*q^(j+1) := by
    have h₁ := one_lt_pow₀ hp.one_lt (by omega : i+1 ≠ 0)
    have h₂ := pow_pos hq.pos (j+1)
    exact (lt_mul_of_one_lt_right (core_pos ..) h₁).trans_le (Nat.le_mul_of_pos_right _ h₂)
  have sub : ∀ n : ℕ, n ∣ X → ∑ x ∈ n.divisors, x < 2*n := by
    intro n hn
    exact sigma_lt hd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _)
      ((Nat.le_of_dvd (core_pos ..) hn).trans_lt low)
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    have t := sub (core 1 0 0 0 0 0) (core_dvd (by omega) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    rw [core_sum] at t
    exact absurd t (by decide)
  · by_contra h
    have t := sub (core 0 1 0 0 0 0) (core_dvd (Nat.zero_le _) (by omega) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    rw [core_sum] at t
    exact absurd t (by decide)
  · by_contra h
    have t := sub (core 0 0 1 0 0 0) (core_dvd (Nat.zero_le _) (Nat.zero_le _) (by omega)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    rw [core_sum] at t
    exact absurd t (by decide)

private theorem min_prime {a b c p q i j : ℕ} (hp : p.Prime) (hq : q.Prime) (hl : 99 ≤ p)
    (hd : ∀ x ∈ (core 0 0 0 a b c*p^(i+1)*q^(j+1)).properDivisors, x.Deficient) : 832 ≤ p := by
  have dvd : M*p ∣ core 0 0 0 a b c*p^(i+1) := by
    rw [core_split]
    exact mul_dvd_mul (dvd_mul_right ..) (dvd_pow_self _ (Nat.succ_ne_zero _))
  have lt := lt_mul_of_one_lt_right (Nat.mul_pos (core_pos 0 0 0 a b c) (pow_pos hp.pos (i+1)))
    (one_lt_pow₀ hq.one_lt (Nat.succ_ne_zero j))
  have hpos := Nat.mul_pos (core_pos 0 0 0 a b c) (pow_pos hp.pos (i+1))
  have t := sigma_lt hd (dvd_mul_of_dvd_left dvd _) ((Nat.le_of_dvd hpos dvd).trans_lt lt)
  have s : ∑ x ∈ M.divisors, x = 42485022720 := by rw [← core0, calc_sum]; decide
  rw [(coprime_M hp hl).sum_divisors_mul, s, hp.divisors, sum_pair hp.ne_one.symm] at t
  unfold M at t
  omega

private theorem kth {a b c p q i j : ℕ} (hp : 832 ≤ p) (hq : 832 ≤ q) :
    let k := factor a b c * p^i * q^j
    k = 1 ∨ k = 31 ∨ 83 ≤ k := by
  let k := factor a b c * p^i * q^j
  change k = 1 ∨ k = 31 ∨ 83 ≤ k
  by_cases hi : 83 ≤ k
  · exact Or.inr (Or.inr hi)
  have pp : 0 < p := by omega
  have qp : 0 < q := by omega
  have low : 0 < k := by unfold k factor; positivity
  have rule {x e : ℕ} (h : 83 ≤ x) (dvd : x^e ∣ k) : e = 0 := by
    by_contra ne
    exact hi (h.trans (Nat.le_of_dvd low ((dvd_pow_self x ne).trans dvd)))
  have i0 : i = 0 := rule (by omega : 83 ≤ p) (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  have j0 : j = 0 := rule (by omega : 83 ≤ q) (dvd_mul_left ..)
  have dvd : factor a b c ∣ k := dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have b0 : b = 0 := rule (le_refl 83) ((dvd_mul_of_dvd_left (dvd_mul_left ..) _).trans dvd)
  have c0 : c = 0 := rule (by decide : 83 ≤ 97) ((dvd_mul_left ..).trans dvd)
  have aa : a < 2 := by
    by_contra! h
    have d : 31^a ∣ factor a b c := dvd_mul_of_dvd_left (dvd_mul_right ..) _
    exact hi (le_trans (by decide : 83 ≤ 31^2) (Nat.le_of_dvd low ((pow_dvd_pow _ h).trans (d.trans dvd))))
  unfold k factor
  interval_cases a <;> simp [b0, c0, i0, j0]

private theorem bounds {p q k : ℕ} (hp : 832 ≤ p) (hq : 832 ≤ q) (hk : 0 < k)
    (hs : M*p*q*k < 10^21) : k ≤ 67924 ∧ q ≤ 57000000 := by
  have high := (Nat.le_mul_of_pos_right (M*p*q) hk).trans_lt hs
  have low := Nat.mul_le_mul_right k (Nat.mul_le_mul (Nat.mul_le_mul_left M hp) hq)
  have ql := Nat.mul_le_mul_right q (Nat.mul_le_mul_left M hp)
  constructor
  · have ht := low.trans_lt hs; unfold M at ht; omega
  · have ht := ql.trans_lt high; unfold M at ht; omega

private theorem upper {u q j z : ℕ} (hu : 0 < u) (hq : q.Prime) (hc : u.Coprime q)
    (hd : ∀ x ∈ (u*q^(j+1)).properDivisors, x.Deficient)
    (hz : ∑ i ∈ (u*q^(j+1)).divisors, i = 2*(u*q^(j+1)) + z) : z ≤ 2*u*q^j := by
  have lt := lt_mul_of_one_lt_right hu (one_lt_pow₀ hq.one_lt (Nat.succ_ne_zero j))
  have s1 := sigma_lt hd (dvd_mul_right ..) lt
  have sublt : u*q^j < u*q^(j+1) := by
    rw [pow_succ, ← mul_assoc]
    exact lt_mul_of_one_lt_right (Nat.mul_pos hu (pow_pos hq.pos _)) hq.one_lt
  have s2 := sigma_lt hd (mul_dvd_mul_left u (pow_dvd_pow q (Nat.le_succ j))) sublt
  rw [(hc.pow_right j).sum_divisors_mul, geom_eq hq] at s2
  rw [(hc.pow_right (j+1)).sum_divisors_mul, geom_eq hq, geom, mul_add] at hz
  have t := Nat.mul_le_mul_right (q^(j+1)) s1.le
  rw [mul_assoc 2 u] at t
  rw [mul_assoc 2 u]
  omega

private theorem lower {a b c p q i j z : ℕ}
    (hp : 832 ≤ p) (hq : 832 ≤ q) (hfac : factor a b c ≤ 67924)
    (hs : M * factor a b c * (p^(i+1)*q^(j+1)) < 10^21)
    (hz : 0 < z)
    (he : 30 * coeff a b c * (geom p (i+1)*geom q (j+1)) =
      2*(M * factor a b c * (p^(i+1)*q^(j+1))) + z) : 31 ≤ z := by
  let t := p^(i+1)*q^(j+1)
  let y := geom p (i+1)*geom q (j+1)
  have he' : 30 * (coeff a b c * y) = 30 * (1417869661 * factor a b c * t) + z := by
    simpa only [← mul_assoc, t, y, show 2*M = 30*1417869661 by decide] using he
  have hd : 30 ∣ z := (Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr
    (show 30 ∣ 30 * (1417869661 * factor a b c * t) + z from he' ▸ dvd_mul_right _ _)
  by_contra! hz'
  have z30 : z = 30 := le_antisymm (by omega) (Nat.le_of_dvd hz hd)
  have claim : 1417869661 * factor a b c * t + 1 = coeff a b c * y := by
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 30) (by rw [z30] at he'; rw [mul_add, mul_one, ← he'])
  obtain ⟨rfl, rfl, rfl⟩ := larger hfac claim hs
  have bound : M * t < 10^21 := by simpa only [show factor 0 0 0 = 1 by decide, mul_one] using hs
  have hsmall : t ≤ 47018896377 := by unfold M at bound; omega
  exact noThirty hp hq hsmall claim

private theorem not_weird {a b c p q i j : ℕ} (hp : p.Prime) (hq : q.Prime) (hp₀ : 99 ≤ p)
    (hlt : p < q) (hs : core 0 0 0 a b c*p^(i+1)*q^(j+1) < 10^21)
    (hw : (core 0 0 0 a b c*p^(i+1)*q^(j+1)).Weird)
    (hd : ∀ d ∈ (core 0 0 0 a b c*p^(i+1)*q^(j+1)).properDivisors, d.Deficient) : False := by
  have hl := min_prime hp hq hp₀ hd
  have ql : 832 ≤ q := hl.trans hlt.le
  let k := factor a b c * p^i * q^j
  let n := core 0 0 0 a b c*p^(i+1)*q^(j+1)
  have nk : n = M*p*q*k := by unfold n k; rw [core_split, pow_succ, pow_succ q]; ring
  have kp : 0 < k := by
    have hp' := hp.pos
    have hq' := hq.pos
    unfold k factor
    positivity
  obtain ⟨ku, qu⟩ := bounds hl ql kp (nk ▸ (show n < 10^21 from hs))
  have hfac : factor a b c ≤ 67924 := by
    have d : factor a b c ∣ k := dvd_mul_of_dvd_left (dvd_mul_right ..) _
    exact (Nat.le_of_dvd kp d).trans ku
  have cp := (core_coprime hp hp₀ a b c).pow_right (i+1)
  have cq := Nat.coprime_mul_iff_left.mpr ⟨core_coprime hq (hp₀.trans hlt.le) a b c,
    ((Nat.coprime_primes hp hq).mpr hlt.ne).pow_left (i+1)⟩
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_lt hw.1
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
    omega
  have hi : z+1 ≤ 2*M*p*k := by
    have u := upper (Nat.mul_pos (core_pos ..) (pow_pos hp.pos _)) hq cq hd excess
    rw [core_split] at u
    unfold k
    convert u using 1
    ring
  have lo : 31 ≤ z+1 := by
    unfold n at excess
    rw [(cq.pow_right (j+1)).sum_divisors_mul, cp.sum_divisors_mul, calc_sum,
      geom_eq hp, geom_eq hq, mul_assoc (30 * _), core_split, mul_assoc (M * _)] at excess
    rw [core_split, mul_assoc (M * _)] at hs
    exact lower hl ql hfac hs (Nat.succ_pos _) excess
  obtain ⟨T, hT, he⟩ := lift_blocks kp ku (kth hl ql) hp hq hl hlt qu (z+1) lo hi
  rw [← nk] at hT
  apply hw.2
  refine ⟨Nat.mul_pos (Nat.mul_pos (core_pos ..) (pow_pos hp.pos _)) (pow_pos hq.pos _),
    n.properDivisors \ T, sdiff_subset, ?_⟩
  have hh := sum_sdiff (f := fun x => x) hT
  change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
  change ∑ x ∈ n.properDivisors \ T, x = n
  omega

private def Fits (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private theorem fixed_slot {p : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,1,true) :: L) xs) :
    ∃ ys, xs = (p,1) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  exact ⟨ys, by rw [show p = q from hf.2.1, show 1 = i from hf.2.2.2 rfl], hr⟩

private theorem free_slot {p : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,1,false) :: L) xs) :
    ∃ e ys, xs = (p,e+1) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hi : 1 ≤ i := hf.2.2.1
  exact ⟨i-1, ys, by rw [show p = q from hf.2.1, Nat.sub_add_cancel hi], hr⟩

end OMA.Interval8397

open OMA.Interval8397

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro xs ys hfit _
  obtain ⟨hx,hy,hlen⟩ := hfit
  obtain ⟨⟨p,i⟩,⟨q,j⟩,rfl⟩ := List.length_eq_two.mp hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨hp₀, _, hp, _, hi, hlt, _, hq, _, hj, _⟩ := hy
  obtain ⟨_, rfl, h₁⟩ := fixed_slot hx
  obtain ⟨_, rfl, h₂⟩ := fixed_slot h₁
  obtain ⟨d, _, rfl, h₃⟩ := free_slot h₂
  obtain ⟨e, _, rfl, h₄⟩ := free_slot h₃
  obtain ⟨f, _, rfl, h₅⟩ := free_slot h₄
  obtain ⟨a, _, rfl, h₆⟩ := free_slot h₅
  obtain ⟨b, _, rfl, h₇⟩ := free_slot h₆
  obtain ⟨c, _, rfl, h₈⟩ := free_slot h₇
  obtain rfl := List.forall₂_nil_left_iff.mp h₈
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, pow_one, mul_one, ← mul_assoc]
  intro hs hw hd
  obtain ⟨rfl, rfl, rfl⟩ := freeze hp hq (d := d) (e := e) (f := f) (a := a) (b := b)
    (c := c) (i := i) (j := j) hd
  exact not_weird hp hq hp₀ (by omega) (a := a) (b := b) (c := c) (i := i) (j := j) hs hw hd

