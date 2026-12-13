import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1.R1.H4.R1.H1.R1.H4: hypothesis H4 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1.R1.H4.R1.H1.R1
-- Credit: @para1lel
-- H4 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3, 1, true), (5, 1, true), (13, 2, false), (19, 1, false), (23, 1, false), (31, 1, false), (71, 1, false)] 173 3 (10 ^ 21) ∧     closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, false), (23, 1, false), (31, 1, false), (71, 1, false)] 193 3 (10 ^ 21)

/-
Write M = 187558215 and n = M*p*q*r*k. A subset-sum interval for M works
for either exponent condition on 13. It extends through the three tail primes and then the factor k. It contains
the excess σ(n)-2n as soon as the latter exceeds 30. For smaller excesses we
first constrain the product of the three tail prime powers by a congruence.
When this leaves any possibilities, abundance bounds the least prime p and
we repeat the test after adjoining its full power. The remaining products
have no compatible pair of geometric sums, witnessed by small moduli.
-/

namespace OMA.Tail71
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
private def extra (P : List ℕ) : List ℕ := ((P.foldl withPrime [1]).drop 8).dropLast

private theorem cover_checked {P : List ℕ} {M n : ℕ}
    (chain : (seed ++ extra P).IsChain (· < ·))
    (divs : (seed ++ extra P).all (fun d => decide (d ∣ M ∧ d < M)) = true)
    (grow : growth 110 (extra P) = true) (hs : n ≤ 110 + (extra P).sum) :
    Covers M.properDivisors n := by
  have hn : (seed ++ extra P).Nodup := (List.isChain_iff_pairwise.mp chain).imp LT.lt.ne
  obtain ⟨_, hne, dis⟩ := List.nodup_append.mp hn
  have hdis : ∀ d ∈ extra P, d ∉ seed.toFinset := fun d hd h =>
    dis d (List.mem_toFinset.mp h) d hd rfl
  have h := extend_list seed_cover hne hdis grow
  intro z hz hz'
  refine (h.mono ?_) z hz (hz'.trans hs)
  intro d hd
  rw [← List.toFinset_append] at hd
  exact Nat.mem_properDivisors.mpr (of_decide_eq_true (List.all_eq_true.mp divs d (List.mem_toFinset.mp hd)))

private abbrev B : ℕ := 2641665
private abbrev M : ℕ := B*71

private theorem small_cover : Covers B.properDivisors 2000000 := by
  exact cover_checked (P := [3,5,13,19,23,31]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prefix_cover : Covers M.properDivisors 150000000 := by
  apply cover_checked (P := [3,5,13,19,23,31,71])
  all_goals decide +kernel

private theorem scaled_disjoint {A : Finset ℕ} {a p M : ℕ}
    (ha : ∀ x ∈ A, x ∣ a) (hp : p.Prime) (hc : a.Coprime p) :
    Disjoint A (M.properDivisors.image (· * p)) := by
  refine Finset.disjoint_left.mpr ?_
  intro d hd hm
  obtain ⟨x, _, rfl⟩ := mem_image.mp hm
  exact hp.coprime_iff_not_dvd.mp hc.symm ((dvd_mul_left _ _).trans (ha _ hd))

private theorem coprime_B {p : ℕ} (hp : p.Prime) (hl : 71 ≤ p) : B.Coprime p := by
  rw [show B = 3*5*13*19*23*31 from by decide]
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide) d; omega)).symm

private theorem coprime_base {p : ℕ} (hp : p.Prime) (hl : 173 ≤ p) : M.Coprime p := by
  exact (coprime_B hp (by omega)).mul_left (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide : 0 < 71) d; omega)).symm

private theorem extend_prime {a v p : ℕ} (h : Covers a.properDivisors v) (hp : p.Prime)
    (hc : a.Coprime p) (hsize : 31*p + 62 ≤ v) : Covers (a*p).properDivisors (v*p) := by
  have dvd : ∀ d ∈ a.properDivisors, d ∣ a := fun _ x => (Nat.mem_properDivisors.mp x).1
  have h' := h.scale h (by omega) hp.pos hsize (scaled_disjoint dvd hp hc)
  intro z lo hi
  refine (h'.mono ?_) z lo ?_
  · intro d hd
    rcases mem_union.mp hd with h | h
    · obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp h
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dv _, lt.trans_le (Nat.le_mul_of_pos_right _ hp.pos)⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hx
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dv p, Nat.mul_lt_mul_of_pos_right lt hp.pos⟩
  · rw [Nat.sub_mul]; omega

private theorem blocks {r p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hl : 173 ≤ p) (hpq : p < q) (hqr : q < r) (ph : p ≤ 50000) (rh : r ≤ 179000000) :
    Covers (M*p*q*r).properDivisors (2*M*p*q+31) := by
  have h1 := extend_prime prefix_cover hp (coprime_base hp hl) (by omega)
  have h2 := extend_prime h1 hq ((coprime_base hq (by omega)).mul_left
    ((Nat.coprime_primes hp hq).mpr hpq.ne)) (by omega)
  have pl := Nat.mul_le_mul (show 173 ≤ p from hl) (by omega : 173 ≤ q)
  rw [mul_assoc 150000000] at h2
  have h3 := extend_prime h2 hr (((coprime_base hr (by omega)).mul_left
    ((Nat.coprime_primes hp hr).mpr (lt_trans hpq hqr).ne)).mul_left
    ((Nat.coprime_primes hq hr).mpr hqr.ne)) (by omega)
  have bound := Nat.mul_le_mul_left (p*q) (by omega : 173 ≤ r)
  intro z lo hi
  rw [mul_assoc (2*M)] at hi
  refine h3 z lo ?_
  rw [mul_assoc 150000000]
  change z+31 ≤ 2*187558215*(p*q)+31 at hi
  omega

private theorem residue {k z : ℕ} (hk : k.Coprime 15) (hne : k ≠ 1) (hu : k ≤ 1030000)
    (zl : 70 ≤ z) (zu : z < 70 + k) :
    ∃ T ⊆ B.divisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ x ∈ T, x = z := by
  by_cases hd : k ∣ B
  · have div := hk.dvd_of_dvd_mul_left (show k ∣ 15 * 176111 from hd)
    have lim := Nat.le_of_dvd (by decide : 0 < 176111) div
    have tab : ∀ i ∈ range 247, i ∣ 176111 → i ≠ 1 → i = 13 ∨ i = 19 ∨ i = 23 ∨ i = 31 := by decide +kernel
    have cases : k = 13 ∨ k = 19 ∨ k = 23 ∨ k = 31 ∨ 247 ≤ k := by
      by_cases h : k < 247
      · have := tab k (mem_range.mpr h) div hne; omega
      · omega
    rcases cases with rfl | rfl | rfl | rfl | big
    · let L : List ℕ := [1, 3, 5, 15, 19, 23, 31, 57]
      have cert : (List.range 13).all (fun i => possible L (i+70)) = true := by decide +kernel
      have h := List.all_eq_true.mp cert (z-70) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel zl] at h
      obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
      have d : ∀ x ∈ L.toFinset, x ∣ B ∧ ¬13 ∣ x := by decide +kernel
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
    · let L : List ℕ := [1, 3, 5, 13, 15, 23, 31, 39]
      have cert : (List.range 19).all (fun i => possible L (i+70)) = true := by decide +kernel
      have h := List.all_eq_true.mp cert (z-70) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel zl] at h
      obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
      have d : ∀ x ∈ L.toFinset, x ∣ B ∧ ¬19 ∣ x := by decide +kernel
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
    · let L : List ℕ := [1, 3, 5, 13, 15, 19, 31, 39]
      have cert : (List.range 23).all (fun i => possible L (i+70)) = true := by decide +kernel
      have h := List.all_eq_true.mp cert (z-70) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel zl] at h
      obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
      have d : ∀ x ∈ L.toFinset, x ∣ B ∧ ¬23 ∣ x := by decide +kernel
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
    · let L : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 57]
      have cert : (List.range 31).all (fun i => possible L (i+70)) = true := by decide +kernel
      have h := List.all_eq_true.mp cert (z-70) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel zl] at h
      obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
      have d : ∀ x ∈ L.toFinset, x ∣ B ∧ ¬31 ∣ x := by decide +kernel
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
    rcases (by omega : k < 890 ∨ (890 ≤ k ∧ k < 4890) ∨ (4890 ≤ k ∧ k < 26690) ∨
      (26690 ≤ k ∧ k < 140000) ∨ 140000 ≤ k) with h | h | h | h | h
    · let L : List ℕ := [39, 57, 65, 69, 93, 95, 115, 155, 195]
      have cov := extend_list (L := L) seed_cover (by decide) (by decide) (by decide)
      have d : ∀ x ∈ seed.toFinset ∪ L.toFinset, x ∣ B ∧ 0 < x ∧ x < 247 := by decide +kernel
      obtain ⟨T, ht, e⟩ := cov z (by omega) (le_trans (by omega : z + 31 ≤ 990) (by decide))
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h dv => by have := (d x (ht h)).2; have := Nat.le_of_dvd this.1 dv; omega, e⟩
    · let L : List ℕ := [39, 57, 65, 69, 93, 95, 115, 155, 195, 247, 285, 299, 345, 403, 437, 465, 589, 713, 741]
      have cov := extend_list (L := L) seed_cover (by decide) (by decide) (by decide)
      have d : ∀ x ∈ seed.toFinset ∪ L.toFinset, x ∣ B ∧ 0 < x ∧ x < 890 := by decide +kernel
      obtain ⟨T, ht, e⟩ := cov z (by omega) (le_trans (by omega : z + 31 ≤ 4990) (by decide))
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h dv => by have := (d x (ht h)).2; have := Nat.le_of_dvd this.1 dv; omega, e⟩
    · let L : List ℕ := [39, 57, 65, 69, 93, 95, 115, 155, 195, 247, 285, 299, 345, 403, 437, 465, 589, 713, 741, 897, 1209, 1235, 1311, 1495, 1767, 2015, 2139, 2185, 2945, 3565, 3705]
      have cov := extend_list (L := L) seed_cover (by decide) (by decide) (by decide)
      have d : ∀ x ∈ seed.toFinset ∪ L.toFinset, x ∣ B ∧ 0 < x ∧ x < 4890 := by decide +kernel
      obtain ⟨T, ht, e⟩ := cov z (by omega) (le_trans (by omega : z + 31 ≤ 26790) (by decide))
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h dv => by have := (d x (ht h)).2; have := Nat.le_of_dvd this.1 dv; omega, e⟩
    · let L : List ℕ := [39, 57, 65, 69, 93, 95, 115, 155, 195, 247, 285, 299, 345, 403, 437, 465, 589, 713, 741, 897, 1209, 1235, 1311, 1495, 1767, 2015, 2139, 2185, 2945, 3565, 3705, 4485, 5681, 6045, 6555, 7657, 8835, 9269, 10695, 13547, 17043, 22971]
      have cov := extend_list (L := L) seed_cover (by decide) (by decide) (by decide)
      have d : ∀ x ∈ seed.toFinset ∪ L.toFinset, x ∣ B ∧ 0 < x ∧ x < 26690 := by decide +kernel
      obtain ⟨T, ht, e⟩ := cov z (by omega) (le_trans (by omega : z + 31 ≤ 140100) (by decide))
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h dv => by have := (d x (ht h)).2; have := Nat.le_of_dvd this.1 dv; omega, e⟩
    · let L : List ℕ := [39, 57, 65, 69, 93, 95, 115, 155, 195, 247, 285, 299, 345, 403, 437, 465, 589, 713, 741, 897, 1209, 1235, 1311, 1495, 1767, 2015, 2139, 2185, 2945, 3565, 3705, 4485, 5681, 6045, 6555, 7657, 8835, 9269, 10695, 13547, 17043, 22971, 27807, 28405]
      have cov := extend_list (L := L) seed_cover (by decide) (by decide) (by decide)
      have d : ∀ x ∈ seed.toFinset ∪ L.toFinset, x ∣ B ∧ 0 < x ∧ x < 140000 := by decide +kernel
      obtain ⟨T, ht, e⟩ := cov z (by omega) (le_trans (by omega : z + 31 ≤ 176212) (by decide))
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h dv => by have := (d x (ht h)).2; have := Nat.le_of_dvd this.1 dv; omega, e⟩
  obtain ⟨T, ht, e⟩ := small_cover z (by omega) (by omega)
  exact ⟨T, ht.trans Nat.properDivisors_subset_divisors,
    fun x h d => hd (d.trans (Nat.mem_properDivisors.mp (ht h)).1), e⟩

private theorem lift_blocks {k r p q : ℕ} (kp : 0 < k)
    (ku : k ≤ 1030000) (ck : k.Coprime 15) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hl : 173 ≤ p) (hpq : p < q) (hqr : q < r) (ph : p ≤ 50000) (rh : r ≤ 179000000)
    (z : ℕ) (lo : 31 ≤ z) (hi : z ≤ 2*M*p*q*k) :
    ∃ T ⊆ (M*p*q*r*k).properDivisors, ∑ x ∈ T, x = z := by
  have block := blocks hp hq hr hl hpq hqr ph rh
  by_cases hone : k = 1
  · subst k
    rw [mul_one] at hi ⊢
    exact block z lo (by omega)
  have hm : B ∣ M*p*q*r*k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _) _
  have mlt : B < M*p*q*r*k := by
    exact (by decide : B < M).trans_le ((Nat.le_mul_of_pos_right _ hp.pos).trans
      ((Nat.le_mul_of_pos_right _ hq.pos).trans ((Nat.le_mul_of_pos_right _ hr.pos).trans
        (Nat.le_mul_of_pos_right _ kp))))
  have sub : B.divisors ⊆ (M*p*q*r*k).properDivisors := by
    intro d hd
    have hd' := (Nat.mem_divisors.mp hd).1
    exact Nat.mem_properDivisors.mpr ⟨hd'.trans hm, (Nat.le_of_dvd (by decide) hd').trans_lt mlt⟩
  by_cases hsmall : z + 31 ≤ 150000000
  · have sub' : M.properDivisors ⊆ (M*p*q*r*k).properDivisors := by
      have dt : M ∣ M*p*q*r*k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _
      intro d hd
      obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp hd
      exact Nat.mem_properDivisors.mpr ⟨dvd.trans dt, lt.trans_le (Nat.le_of_dvd (by omega) dt)⟩
    exact (prefix_cover.mono sub') z lo hsmall
  let y := (z-70)/k
  have yli : 31 ≤ y := (Nat.le_div_iff_mul_le kp).mpr (by omega)
  have yhi : y ≤ 2*M*p*q := Nat.le_of_mul_le_mul_right
    ((Nat.div_mul_le_self (z-70) k).trans (by omega)) kp
  have rlo : 70 ≤ z - y*k := by have := Nat.div_mul_le_self (z-70) k; unfold y; omega
  have rhi : z - y*k < 70+k := by have := Nat.lt_div_mul_add (a := z-70) kp; unfold y; omega
  obtain ⟨T, ht, hnd, et⟩ := residue ck hone ku rlo rhi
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

/-- The product and geometric sums of two tail powers must agree even
    after reducing their prime bases modulo m. -/
private def impossible (m t y i j : ℕ) : Bool :=
  (List.range m).all fun p => (List.range m).all fun q =>
    decide (p^(i+1)*q^(j+1) % m = t % m → geom p (i+1)*geom q (j+1) % m ≠ y % m)

private theorem geom_mod {p q m : ℕ} (h : p ≡ q [MOD m]) (i : ℕ) :
    geom p i ≡ geom q i [MOD m] := by
  induction i with
  | zero => exact Nat.ModEq.refl _
  | succ i ih => exact ih.add (h.pow _)

private def incompatible (t y i j : ℕ) : Bool :=
  [2,3,4,5,7,8,9,11,13,16,19].any fun m => decide (0 < m) && impossible m t y i j

private theorem incompatible_sound {p q i j : ℕ}
    (h : incompatible (p^(i+1)*q^(j+1)) (geom p (i+1)*geom q (j+1)) i j = true) : False := by
  obtain ⟨m, _, cert⟩ := List.any_eq_true.mp h
  obtain ⟨hm, hc⟩ := Bool.and_eq_true_iff.mp cert
  have pos : 0 < m := of_decide_eq_true hm
  have check := List.all_eq_true.mp (List.all_eq_true.mp hc (p%m)
    (List.mem_range.mpr (Nat.mod_lt _ pos))) (q%m) (List.mem_range.mpr (Nat.mod_lt _ pos))
  have hp : p%m ≡ p [MOD m] := Nat.mod_mod ..
  have hq : q%m ≡ q [MOD m] := Nat.mod_mod ..
  apply of_decide_eq_true check
  · exact (hp.pow _).mul (hq.pow _)
  · exact (geom_mod hp _).mul (geom_mod hq _)

/-- Compute the coefficient of n in a Bézout identity modulo s by Euclidean
    division. The checker tests its congruence before using the coefficient. -/
private def bez (s : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | l+1, a, b, u, v => if b = 0 then u else bez s l b (a%b) v ((u+s-(a/b*v)%s)%s)

private def rejectPair (i t y : ℕ) : Bool :=
  (List.range 3).all fun j => (List.range 3).all fun l =>
    decide (2 < i+j+l ∨ t < 173^(j+1)*173^(l+1)) || incompatible t y j l

/-- A common check for a prefix with either three tail primes (attempt
    to rule it out immediately) or two (test the remaining two powers).
    If s*y = n*t + z, then g*t + (u*z mod s) = h*s, where g = gcd(n,s).
    Hence the size cap leaves a short explicit range of possible h. -/
private def reject (n s : ℕ) (test : ℕ → ℕ → Bool) : Bool :=
  let g := Nat.gcd n s
  let u := bez s 92 s (n%s) 0 1
  let L := (2*10^21-1)/n
  decide (30 < g) || (decide (u*n % s = g % s) && (List.range 30).all fun d =>
    let z := d+1
    let w := u*z%s
    decide (¬ g ∣ z) || (List.range ((g*L+w)/s+1)).all fun h =>
      let t := (h*s-w)/g
      decide (t = 0) || test t ((n*t+z)/s))

private theorem reject_sound {n s t y z : ℕ} {test : ℕ → ℕ → Bool}
    (cert : reject n s test = true) (hn : 0 < n) (hs : 0 < s) (ht : 0 < t)
    (sz : n*t < 2*10^21) (hz : 0 < z) (hu : z ≤ 30) (he : s*y = n*t+z) : test t y = true := by
  let g := Nat.gcd n s
  let u := bez s 92 s (n%s) 0 1
  have dg : g ∣ z := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left n s) t)).mpr
    (he ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_right n s) y : g ∣ n*t + z)
  unfold reject at cert
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at cert
  rcases cert with big | ⟨hm,tab⟩
  · exact ((not_lt_of_ge ((Nat.le_of_dvd hz dg).trans hu)) big).elim
  have aux : g*t + u*z%s ≡ u*n*t + u*z [MOD s] :=
    ((show u*n ≡ g [MOD s] from hm).symm.mul_right t).add (Nat.mod_mod _ _)
  rw [mul_assoc u n t, ← mul_add, ← he] at aux
  have dd := Nat.modEq_zero_iff_dvd.mp (aux.trans (Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_right (dvd_mul_right s y) u)))
  obtain ⟨h, eh⟩ := dd
  rw [mul_comm s] at eh
  have lim : t ≤ (2*10^21-1)/n := (Nat.le_div_iff_mul_le hn).mpr (by rw [mul_comm t n]; omega)
  have hlim : h ≤ (g*((2*10^21-1)/n)+u*z%s)/s := (Nat.le_div_iff_mul_le hs).mpr
    (eh ▸ Nat.add_le_add_right (Nat.mul_le_mul_left g lim) _)
  have et : (h*s-u*z%s)/g = t := by
    rw [← eh, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (Nat.gcd_pos_of_pos_left s hn)]
  have ey : (n*t+z)/s = y := by rw [← he, Nat.mul_div_cancel_left _ hs]
  have zrow := List.all_eq_true.mp tab (z-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hz] at zrow
  simp only [Bool.or_eq_true, decide_eq_true_eq] at zrow
  have hrow := List.all_eq_true.mp (zrow.resolve_left (not_not.mpr dg)) h (List.mem_range.mpr (Nat.lt_succ_of_le hlim))
  change (decide ((h*s-u*z%s)/g = 0) || test ((h*s-u*z%s)/g) ((n*((h*s-u*z%s)/g)+z)/s)) = true at hrow
  simpa only [et, ey, Bool.or_eq_true, decide_eq_true_eq, ht.ne', false_or] using hrow

private def filterPrime (p : ℕ) := Nat.gcd 223092870 p = 1
private instance (p : ℕ) : Decidable (filterPrime p) := by unfold filterPrime; infer_instance

private def row (n s p : ℕ) : Bool :=
  decide (¬filterPrime p) || (List.range 3).all fun i =>
    let a := n*p^(i+1)
    decide (2*10^21 ≤ a*173*173) || reject a (s*geom p (i+1)) (rejectPair i)

private def scan (n s : ℕ) : Bool :=
  (List.range (3*n/(n-s)+1-173)).all fun d => row n s (173+d)

private def factor (d e f a b : ℕ) := 13^d * 19^e * 23^f * 31^a * 71^b
private def sigma (d e f a b : ℕ) :=
  24 * geom 13 (d+1) * geom 19 (e+1) * geom 23 (f+1) * geom 31 (a+1) * geom 71 (b+1)

private def certified (d e f a b : ℕ) : Bool :=
  let n := 2*M*factor d e f a b
  let s := sigma d e f a b
  decide (n ≤ s) || (reject n s (fun _ _ => false) || scan n s)

private theorem ratio {p q : ℕ} (hp : 1 < p) (h : p ≤ q) (i : ℕ) :
    geom q i * (p-1) ≤ q^i*p := by
  induction i with
  | zero => simp [geom]
  | succ i ih =>
    rw [geom, add_mul]
    have aux : q^i*p ≤ q^(i+1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ h
    rw [Nat.mul_sub (q^(i+1)) p 1, mul_one]
    have : q^(i+1) ≤ q^(i+1)*p := Nat.le_mul_of_pos_right _ (by omega)
    omega

private theorem first_bound {n s p q r i j l : ℕ} (hp : 1 < p) (hq : p ≤ q) (hr : p ≤ r)
    (sn : s < n) (gt : n*p^i*(q^j*r^l) < s*geom p i*(geom q j*geom r l)) :
    p ≤ 3*n/(n-s) := by
  have bnd : n*(p-1)^3 < s*p^3 := by
    refine Nat.lt_of_mul_lt_mul_right (a := p^i*(q^j*r^l)) ?_
    calc
      n * (p-1)^3 * (p^i*(q^j*r^l)) = n*p^i*(q^j*r^l)*(p-1)^3 := by ring
      _ < s*geom p i*(geom q j*geom r l)*(p-1)^3 := Nat.mul_lt_mul_of_pos_right gt (pow_pos (by omega) _)
      _ = s*(geom p i*(p-1))*((geom q j*(p-1))*(geom r l*(p-1))) := by ring
      _ ≤ s*(p^i*p)*((q^j*p)*(r^l*p)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (ratio hp le_rfl _))
        (Nat.mul_le_mul (ratio hp hq _) (ratio hp hr _))
      _ = s*p^3*(p^i*(q^j*r^l)) := by ring
  apply (Nat.le_div_iff_mul_le (by omega : 0 < n-s)).mpr
  have poly : p^3 ≤ (p-1)^3 + 3*p^2 := by
    obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    rw [Nat.succ_sub_one, Nat.succ_eq_add_one]
    nlinarith [Nat.zero_le x]
  have big : (n-s)*p^3 ≤ n*(3*p^2) := by
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_left n poly
    rw [mul_add] at this
    omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < p) 2)
  convert big using 1 <;> ring

private theorem pair_sound {n s p q r i j l z : ℕ}
    (cq : 173 ≤ q) (cr : 173 ≤ r) (hs : 0 < s) (hn : 0 < n)
    (cert : row n s p = true) (filter : filterPrime p) (hp : 0 < p)
    (deg : i+j+l < 3) (cap : n*p^(i+1)*(q^(j+1)*r^(l+1)) < 2*10^21)
    (lo : 0 < z) (hi : z ≤ 30)
    (he : s*geom p (i+1)*(geom q (j+1)*geom r (l+1)) = n*p^(i+1)*(q^(j+1)*r^(l+1)) + z) : False := by
  have ht := Nat.mul_le_mul (Nat.pow_le_pow_left cq (j+1)) (Nat.pow_le_pow_left cr (l+1))
  have aux : 173*173 ≤ q^(j+1)*r^(l+1) := by
    exact Nat.mul_le_mul (cq.trans (Nat.le_self_pow (by omega) _)) (cr.trans (Nat.le_self_pow (by omega) _))
  have small : n*p^(i+1)*173*173 < 2*10^21 := by
    rw [mul_assoc (n*_)]
    exact (Nat.mul_le_mul_left _ aux).trans_lt cap
  unfold row at cert
  simp only [Bool.or_eq_true, decide_eq_true_eq] at cert
  have h := List.all_eq_true.mp (cert.resolve_left (not_not.mpr filter)) i (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  have h' := h.resolve_left (not_le_of_gt small)
  have gp : 0 < geom p (i+1) := by rw [geom]; positivity
  have g := reject_sound h' (by positivity) (by positivity) (by positivity) cap lo hi he
  have t := List.all_eq_true.mp (List.all_eq_true.mp g j (List.mem_range.mpr (by omega))) l
    (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at t
  exact incompatible_sound (t.resolve_left (not_or.mpr ⟨by omega, not_lt_of_ge ht⟩))

private theorem scan_sound {n s p q r i j l z : ℕ}
    (hp : p.Prime) (cp : 173 ≤ p) (pq : p < q) (qr : q < r) (hs : 0 < s)
    (sn : s < n) (cert : scan n s = true)
    (deg : i+j+l < 3) (cap : n*p^(i+1)*(q^(j+1)*r^(l+1)) < 2*10^21)
    (lo : 0 < z) (hi : z ≤ 30)
    (he : s*geom p (i+1)*(geom q (j+1)*geom r (l+1)) = n*p^(i+1)*(q^(j+1)*r^(l+1)) + z) : False := by
  have low := first_bound hp.one_lt pq.le (pq.trans qr).le sn
    (show n*p^(i+1)*(q^(j+1)*r^(l+1)) < s*geom p (i+1)*(geom q (j+1)*geom r (l+1)) by omega)
  have cert' := List.all_eq_true.mp cert (p-173) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le cp] at cert'
  have fil : Nat.Coprime 223092870 p := by
    rw [show 223092870 = 2*3*5*7*11*13*17*19*23 by decide]
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    all_goals exact (hp.coprime_iff_not_dvd.mpr (fun d => by
      have := Nat.le_of_dvd (by decide) d; omega)).symm
  exact pair_sound (by omega) (by omega) hs (by omega) cert' fil hp.pos deg cap lo hi he

set_option maxRecDepth 4096 in
private theorem table : ∀ d ∈ range 6, ∀ e ∈ range 5, ∀ f ∈ range 5, ∀ a ∈ range 5, ∀ b ∈ range 4,
    factor d e f a b ≤ 1030000 → certified d e f a b = true := by decide +kernel

private theorem certify {d e f a b : ℕ} (hm : factor d e f a b ≤ 1030000) :
    certified d e f a b = true := by
  have fp : 0 < factor d e f a b := by unfold factor; positivity
  have low : ∀ n : ℕ, n ∣ factor d e f a b → n ≤ 1030000 := fun _ h => (Nat.le_of_dvd fp h).trans hm
  have hd : d < 6 := by
    by_contra! h
    exact absurd (low (13^6) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 13 h) _) _) _) _)) (by decide)
  have he : e < 5 := by
    by_contra! h
    exact absurd (low (19^5) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 19 h) _) _) _) _)) (by decide)
  have hf : f < 5 := by
    by_contra! h
    exact absurd (low (23^5) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_dvd_pow 23 h) _) _) _)) (by decide)
  have ha : a < 5 := by
    by_contra! h
    exact absurd (low (31^5) (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_dvd_pow 31 h) _) _)) (by decide)
  have hb : b < 4 := by
    by_contra! h
    exact absurd (low (71^4) (dvd_mul_of_dvd_right (pow_dvd_pow 71 h) _)) (by decide)
  exact table d (mem_range.mpr hd) e (mem_range.mpr he) f (mem_range.mpr hf) a (mem_range.mpr ha) b (mem_range.mpr hb) hm

private theorem lower {d e f a b p q r i j l z : ℕ}
    (hp : p.Prime) (cp : 173 ≤ p) (pq : p < q) (qr : q < r)
    (hm : factor d e f a b ≤ 1030000)
    (sn : sigma d e f a b < 2*M*factor d e f a b)
    (cap : 2*M*factor d e f a b*p^(i+1)*(q^(j+1)*r^(l+1)) < 2*10^21)
    (lo : 0 < z)
    (he : sigma d e f a b*geom p (i+1)*(geom q (j+1)*geom r (l+1)) =
      2*M*factor d e f a b*p^(i+1)*(q^(j+1)*r^(l+1)) + z) : 31 ≤ z := by
  by_contra! hi
  have deg : i+j+l < 3 := by
    by_contra! bad
    have step := Nat.mul_le_mul (Nat.pow_le_pow_left cp (i+1))
      (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 173 ≤ q) (j+1))
        (Nat.pow_le_pow_left (by omega : 173 ≤ r) (l+1)))
    rw [← pow_add, ← pow_add] at step
    have big := (Nat.pow_le_pow_right (by decide : 0 < 173) (by omega : 6 ≤ i+1+(j+1+(l+1)))).trans step
    have fp : 0 < factor d e f a b := by unfold factor; positivity
    rw [mul_assoc (2*M*_)] at cap
    exact absurd ((Nat.mul_le_mul (Nat.le_mul_of_pos_right _ fp) big).trans_lt cap) (by decide)
  have hs : 0 < sigma d e f a b := by
    unfold sigma
    simp only [geom]
    positivity
  have hn : 0 < 2*M*factor d e f a b := by unfold factor M B; positivity
  have cert := certify hm
  unfold certified at cert
  simp only [Bool.or_eq_true, decide_eq_true_eq] at cert
  rcases cert.resolve_left (not_le_of_gt sn) with h|h
  · rw [mul_assoc (2*M*_)] at cap
    rw [mul_assoc (sigma ..), mul_assoc (2*M*_)] at he
    have tq : 0 < q := by omega
    have tr : 0 < r := by omega
    have tp := hp.pos
    exact Bool.false_ne_true (reject_sound h hn hs (by positivity) cap lo (by omega) he)
  · exact scan_sound hp cp pq qr hs sn h deg cap lo (by omega) he

private def core (d e f a b : ℕ) : ℕ :=
  3*5*13^(d+1)*19^(e+1)*23^(f+1)*31^(a+1)*71^(b+1)

private theorem core_pos (d e f a b : ℕ) : 0 < core d e f a b := by
  unfold core; positivity

private theorem core_split (d e f a b : ℕ) : core d e f a b = M * factor d e f a b := by
  unfold core M B factor; ring

private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem core_sum (d e f a b : ℕ) :
    ∑ x ∈ (core d e f a b).divisors, x = sigma d e f a b := by
  unfold core
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)*31^(a+1)) (71^(b+1)) from by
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
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _), Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [geom_eq (by decide : Nat.Prime 19), geom_eq (by decide : Nat.Prime 23),
    geom_eq (by decide : Nat.Prime 31), geom_eq (by decide : Nat.Prime 71)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5) (13^(d+1)) from
    (show Nat.Coprime (3*5) 13 by decide).pow_right _),
    Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime 3 5)]
  have e3 : ∑ x ∈ Nat.divisors 3, x = 4 := by decide
  have e5 : ∑ x ∈ Nat.divisors 5, x = 6 := by decide
  rw [e3, e5, geom_eq (by decide : Nat.Prime 13)]
  rfl

private theorem core_coprime {p : ℕ} (hp : p.Prime) (hl : 173 ≤ p)
    (d e f a b : ℕ) : (core d e f a b).Coprime p := by
  have hh := coprime_base hp hl
  change (3*5*13*19*23*31*71).Coprime p at hh
  unfold core
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _)] at hh ⊢
  exact hh

private theorem sigma_lt {n d : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : ∑ x ∈ d.divisors, x < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd,lt⟩)
  unfold Nat.Deficient at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega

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

private theorem not_weird {d e f a b p q r i j l : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hl : 173 ≤ p) (pq : p < q) (qr : q < r)
    (hs : core d e f a b*p^(i+1)*q^(j+1)*r^(l+1) < 10^21)
    (hw : (core d e f a b*p^(i+1)*q^(j+1)*r^(l+1)).Weird)
    (hd : ∀ x ∈ (core d e f a b*p^(i+1)*q^(j+1)*r^(l+1)).properDivisors, x.Deficient) : False := by
  have ql := hl.trans pq.le
  have rl := ql.trans qr.le
  let k := factor d e f a b * p^i * q^j * r^l
  let n := core d e f a b*p^(i+1)*q^(j+1)*r^(l+1)
  have nk : n = M*p*q*r*k := by unfold n k; rw [core_split, pow_succ, pow_succ q, pow_succ r]; ring
  have hp' := hp.pos
  have hq' := hq.pos
  have hr' := hr.pos
  have kp : 0 < k := by unfold k factor; positivity
  have sz : M*p*q*r*k < 10^21 := nk ▸ (show n < 10^21 from hs)
  have sz' := (Nat.le_mul_of_pos_right _ kp).trans_lt sz
  have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl M) hl) ql) rl
  have ku : k ≤ 1030000 := by
    have := (Nat.mul_le_mul_right k low).trans_lt sz
    change 187558215 * 173 * 173 * 173 * k < 10^21 at this
    omega
  have ru : r ≤ 179000000 := by
    have t := (Nat.mul_le_mul_right r (Nat.mul_le_mul (Nat.mul_le_mul (le_refl M) hl) ql)).trans_lt sz'
    change 187558215 * 173 * 173 * r < 10^21 at t
    omega
  have pu : p ≤ 50000 := by
    by_contra! hh
    exact absurd ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl M) (by omega : 50000 ≤ p))
      (by omega : 50000 ≤ q)) (by omega : 50000 ≤ r)).trans_lt sz') (by decide)
  have hfac : factor d e f a b ≤ 1030000 := by
    have d : factor d e f a b ∣ k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
    exact (Nat.le_of_dvd kp d).trans ku
  have cp := (core_coprime hp hl d e f a b).pow_right (i+1)
  have cq := ((core_coprime hq ql d e f a b).mul_left
    (((Nat.coprime_primes hp hq).mpr pq.ne).pow_left (i+1))).pow_right (j+1)
  have cr := ((core_coprime hr rl d e f a b).mul_left
    (((Nat.coprime_primes hp hr).mpr (pq.trans qr).ne).pow_left (i+1))).mul_left
    (((Nat.coprime_primes hq hr).mpr qr.ne).pow_left (j+1))
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_lt hw.1
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
    omega
  have hi : z+1 ≤ 2*M*p*q*k := by
    have u := upper (Nat.mul_pos (Nat.mul_pos (core_pos ..) (pow_pos hp.pos _)) (pow_pos hq.pos _)) hr cr hd excess
    rw [core_split] at u
    unfold k
    convert u using 1
    ring
  have sn : sigma d e f a b < 2*M*factor d e f a b := by
    have dv : core d e f a b ∣ n := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
    have lt : core d e f a b < n := by
      exact (lt_mul_of_one_lt_right (core_pos ..) (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero i))).trans_le
        ((Nat.le_mul_of_pos_right _ (pow_pos hq.pos _)).trans (Nat.le_mul_of_pos_right _ (pow_pos hr.pos _)))
    have h := sigma_lt hd dv lt
    rw [core_sum, core_split, ← mul_assoc] at h
    exact h
  have lo : 31 ≤ z+1 := by
    unfold n at excess
    rw [(cr.pow_right (l+1)).sum_divisors_mul, cq.sum_divisors_mul, cp.sum_divisors_mul,
      core_sum, geom_eq hp, geom_eq hq, geom_eq hr, core_split] at excess
    rw [core_split] at hs
    refine lower (i := i) (j := j) (l := l) hp hl pq qr hfac sn ?_ (Nat.succ_pos _) ?_
    · simpa only [← mul_assoc] using Nat.mul_lt_mul_of_pos_left hs (by decide : 0 < 2)
    · simpa only [← mul_assoc] using excess
  have ck : k.Coprime 15 := by
    have cp' := (coprime_B hp (by omega)).coprime_dvd_left (by decide : 15 ∣ B)
    have cq' := (coprime_B hq (by omega)).coprime_dvd_left (by decide : 15 ∣ B)
    have cr' := (coprime_B hr (by omega)).coprime_dvd_left (by decide : 15 ∣ B)
    apply Nat.Coprime.symm
    unfold k factor
    exact ((((((((show Nat.Coprime 15 13 by decide).pow_right d).mul_right
      ((show Nat.Coprime 15 19 by decide).pow_right e)).mul_right
      ((show Nat.Coprime 15 23 by decide).pow_right f)).mul_right
      ((show Nat.Coprime 15 31 by decide).pow_right a)).mul_right
      ((show Nat.Coprime 15 71 by decide).pow_right b)).mul_right
      (cp'.pow_right i)).mul_right (cq'.pow_right j)).mul_right (cr'.pow_right l)
  obtain ⟨T, hT, he⟩ := lift_blocks kp ku ck hp hq hr hl pq qr pu ru (z+1) lo hi
  rw [← nk] at hT
  apply hw.2
  refine ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (core_pos ..) (pow_pos hp.pos _)) (pow_pos hq.pos _))
    (pow_pos hr.pos _), n.properDivisors \ T, sdiff_subset, ?_⟩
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

private theorem closed {v cut : ℕ} {flag : Bool} (hv : 1 ≤ v) (hc : 173 ≤ cut) :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ Fits [(3, 1, true), (5, 1, true), (13, v, flag), (19, 1, false),
        (23, 1, false), (31, 1, false), (71, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) cut) ∧ ys.length = 3 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys hfit _
  obtain ⟨hx,hy,hlen⟩ := hfit
  obtain ⟨⟨p,i⟩,⟨q,j⟩,⟨r,l⟩,rfl⟩ := List.length_eq_three.mp hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨hp₀, _, hp, _, hi, hlt, _, hq, _, hj, hqr, _, hr, _, hl, _⟩ := hy
  obtain ⟨_, rfl, h₁⟩ := fixed_slot hx
  obtain ⟨_, rfl, h₂⟩ := fixed_slot h₁
  obtain ⟨⟨u,g⟩, _, hu, h₃, rfl⟩ := List.forall₂_cons_left_iff.mp h₂
  have ueq : 13 = u := hu.2.1
  subst u
  have hg : 1 ≤ g := hv.trans hu.2.2.1
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g ≠ 0)
  obtain ⟨e, _, rfl, h₄⟩ := free_slot h₃
  obtain ⟨f, _, rfl, h₅⟩ := free_slot h₄
  obtain ⟨a, _, rfl, h₆⟩ := free_slot h₅
  obtain ⟨b, _, rfl, h₇⟩ := free_slot h₆
  obtain rfl := List.forall₂_nil_left_iff.mp h₇
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, pow_one, mul_one, ← mul_assoc]
  intro hs hw hd
  exact not_weird hp hq hr (hc.trans hp₀) (by omega) (by omega) (d := d) (e := e) (f := f) (a := a) (b := b)
    (i := i) (j := j) (l := l) hs hw hd

end OMA.Tail71

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1.H4 := by
  exact ⟨OMA.Tail71.closed (v := 2) (cut := 173) (flag := false) (by decide) (by decide),
    OMA.Tail71.closed (v := 1) (cut := 193) (flag := true) (by decide) (by decide)⟩

