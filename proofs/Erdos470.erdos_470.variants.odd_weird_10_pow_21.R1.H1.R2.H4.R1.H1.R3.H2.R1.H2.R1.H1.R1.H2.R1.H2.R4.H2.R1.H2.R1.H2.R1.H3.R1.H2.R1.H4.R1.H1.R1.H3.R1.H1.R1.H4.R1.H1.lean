import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1
import Mathlib.Tactic

-- Credit: @para1lel
/- The cutoff 151 implication for prefix 3,5,13,19,23,31,89. Adapted from the
53 and 61 prefix interval proofs and the three-prime sieve of @para1lel.
As in Fang (arXiv:2207.12906), work with the excess of sigma over twice n.
Scaled divisor sums and a short unscaled residue cover all excesses other than 30.
For 13 exactly once there are five new primes r, then four squarefree cores and
at most twelve possible product/sum pairs each. With 13 repeated there is no
cut on r. Six core multipliers survive the first congruence. Sieve the resulting
arithmetic progressions by the smallest prime and its divisor sum.
-/
namespace OMA.Upper3189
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
private def base (r : ℕ) := B * 89 * r

private theorem scaled_disjoint {A : Finset ℕ} {a p M : ℕ}
    (ha : ∀ x ∈ A, x ∣ a) (hp : p.Prime) (hc : a.Coprime p) :
    Disjoint A (M.properDivisors.image (· * p)) := by
  refine Finset.disjoint_left.mpr ?_
  intro d hd hm
  obtain ⟨x, _, rfl⟩ := mem_image.mp hm
  exact hp.coprime_iff_not_dvd.mp hc.symm ((dvd_mul_left _ _).trans (ha _ hd))

private theorem extend_scaled {A : Finset ℕ} {a p M : ℕ} (ha : ∀ x ∈ A, x ∣ a) (hm : M ∣ a) :
    ∀ x ∈ A ∪ M.properDivisors.image (· * p), x ∣ a*p := by
  intro x hx
  rcases mem_union.mp hx with h | h
  · exact (ha x h).trans (dvd_mul_right _ _)
  obtain ⟨d, hd, rfl⟩ := mem_image.mp h
  exact mul_dvd_mul_right (((Nat.mem_properDivisors.mp hd).1).trans hm) _

private theorem coprime_B {p : ℕ} (hp : p.Prime) (hl : 89 ≤ p) : B.Coprime p := by
  rw [show B = 3*5*13*19*23*31 from by decide]
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide) d; omega)).symm

private theorem coprime_base {r p : ℕ} (_hr : r.Prime) (rl : 151 ≤ r)
    (hp : p.Prime) (hl : r + 2 ≤ p) : (base r).Coprime p := by
  unfold base
  exact ((coprime_B hp (by omega)).mul_left (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide : 0 < 89) d; omega)).symm).mul_left
      (hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd (by omega : 0 < r) d; omega)).symm

set_option maxRecDepth 4096 in
private theorem first_cover : Covers (B*89).properDivisors 220000000 := by
  exact cover_checked (P := [3,5,13,19,23,31,89]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prefix_cover {r : ℕ} (hr : r.Prime) (rl : 151 ≤ r) (ru : r ≤ 20500) :
    Covers (base r).properDivisors (210000000*r) := by
  have hc : (B*89).Coprime r := (coprime_B hr (by omega)).mul_left
    (hr.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd (by decide : 0 < 89) d; omega)).symm
  have hd : ∀ x ∈ (B*89).properDivisors, x ∣ B*89 := fun _ h => (Nat.mem_properDivisors.mp h).1
  have cov := first_cover.scale first_cover (by decide) hr.pos (by omega) (scaled_disjoint hd hr hc)
  intro z lo hi
  refine (cov.mono ?_) z lo (by omega)
  intro x hx
  refine Nat.mem_properDivisors.mpr ⟨extend_scaled hd (dvd_refl _) x hx, ?_⟩
  rcases mem_union.mp hx with h | h
  · exact (Nat.mem_properDivisors.mp h).2.trans_le (Nat.le_mul_of_pos_right _ hr.pos)
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  exact Nat.mul_lt_mul_of_pos_right (Nat.mem_properDivisors.mp hd).2 hr.pos

private theorem blocks {r p q : ℕ} (hr : r.Prime) (rl : 151 ≤ r)
    (ru : r ≤ 20500) (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p) (hlt : p < q) (hu : q ≤ 190000000) :
    Covers (base r*p*q).properDivisors (2*base r*p + 31) := by
  let M := base r
  have mp : 0 < M := by unfold M base B; omega
  have hcov := prefix_cover hr rl ru
  have cp := coprime_base hr rl hp hp₀
  have cq := Nat.coprime_mul_iff_left.mpr
    ⟨coprime_base hr rl hq (hp₀.trans hlt.le), (Nat.coprime_primes hp hq).mpr hlt.ne⟩
  have base_dvd : ∀ d ∈ M.properDivisors, d ∣ M := fun _ h => (Nat.mem_properDivisors.mp h).1
  have bound : 9*(M*p) ≤ 13*((210000000*r-31)*p) := by
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right p (by unfold M base B; omega)
  have bound' := Nat.mul_le_mul_left (210000000*r-31) hlt.le
  have ph := hp.pos
  have mp' := Nat.mul_pos mp ph
  have h1 := hcov.scale hcov (by omega) hp.pos (by omega) (scaled_disjoint base_dvd hp cp)
  have left := extend_scaled (p := p) base_dvd (dvd_refl M)
  have h2 := h1.scale hcov (by omega) hq.pos (by omega) (scaled_disjoint left hq cq)
  have hltp : M < M*p := lt_mul_of_one_lt_right mp hp.one_lt
  have hltq : M*p < M*p*q := lt_mul_of_one_lt_right (Nat.mul_pos mp hp.pos) hq.one_lt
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
    (by omega)
  intro z lo hi
  change z + 31 ≤ 2*M*p + 31 at hi
  rw [mul_assoc 2 M p] at hi
  refine (h3.mono ?_) z lo (by omega)
  intro d h
  rcases mem_insert.mp h with rfl | h
  · exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, hltq⟩
  refine Nat.mem_properDivisors.mpr ⟨extend_scaled (M := M) left (dvd_mul_right _ _) d h, ?_⟩
  rcases mem_union.mp h with h | h
  · exact (small _ h).trans hltq
  obtain ⟨a, ha, rfl⟩ := mem_image.mp h
  exact Nat.mul_lt_mul_of_pos_right ((Nat.mem_properDivisors.mp ha).2.trans hltp) hq.pos

-- Stop extending as soon as the next coin might be divisible by k.
private def wide : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d :: L => decide (d + 101 ≤ n) && wide (n+d) L

private theorem stop_before {A : Finset ℕ} {L : List ℕ} {k n : ℕ}
    (h : Covers A n) (low : ∀ d ∈ A, d < k) (hl : L.Nodup)
    (hd : ∀ d ∈ L, d ∉ A) (hw : wide n L) (hk : k + 101 ≤ n + L.sum) :
    ∃ F ⊆ A ∪ L.toFinset, (∀ d ∈ F, d < k) ∧ Covers F (k+101) := by
  induction L generalizing A n with
  | nil => exact ⟨A, subset_union_left, low, fun z lo hi => h z lo (hi.trans (by simpa using hk))⟩
  | cons d L ih =>
    obtain ⟨h1,h2⟩ := List.nodup_cons.mp hl
    simp only [wide, Bool.and_eq_true, decide_eq_true_eq] at hw
    by_cases he : d < k
    · have step := h.adjoin (hd d (by simp)) (by omega)
      have nd : ∀ x ∈ insert d A, x < k := by
        intro x hx
        rcases mem_insert.mp hx with rfl|hx
        · exact he
        · exact low x hx
      have ds : ∀ x ∈ L, x ∉ insert d A := by
        intro x hx hm
        rcases mem_insert.mp hm with rfl|h
        · exact h1 hx
        · exact hd x (List.mem_cons_of_mem _ hx) h
      simpa [add_assoc] using ih step nd h2 ds hw.2 (by simpa [add_assoc] using hk)
    exact ⟨A, subset_union_left, low, fun z lo hi => h z lo (by omega)⟩

private theorem residue {k z : ℕ} (hk : k.Coprime 15) (hne : k ≠ 1) (hu : k ≤ 2400000)
    (zl : 70 ≤ z) (zu : z < 70 + k) :
    ∃ T ⊆ B.divisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ x ∈ T, x = z := by
  by_cases hgt : 57 < k
  · let A := seed.toFinset ∪ ([39,57] : List ℕ).toFinset
    let L : List ℕ := [65, 69, 93, 95, 115, 155, 195, 247, 285, 299, 345, 403, 437, 465, 589, 713, 741, 897, 1209, 1235, 1311, 1495, 1767, 2015, 2139, 2185, 2945, 3565, 3705, 4485, 5681, 6045, 6555, 7657, 8835, 9269, 10695, 13547, 17043, 22971, 27807, 28405, 38285, 40641, 46345, 67735, 85215, 114855, 139035, 176111, 203205, 528333, 880555]
    have init : Covers A 206 := extend_list (L := [39,57]) seed_cover (by decide) (by decide) (by decide)
    have small : ∀ d ∈ A, d < k := fun d h =>
      ((by decide +kernel : ∀ v ∈ A, v ≤ 57) d h).trans_lt hgt
    have sup : k + 101 ≤ 206 + L.sum := le_trans (by omega : k + 101 ≤ 2400101) (by decide)
    obtain ⟨F,hF,km,cov⟩ := stop_before init small (by decide) (by decide) (by decide) sup
    have d : ∀ x ∈ A ∪ L.toFinset, x ∣ B ∧ 0 < x := by decide +kernel
    obtain ⟨T,ht,e⟩ := cov z (by omega) (by omega)
    refine ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (hF (ht h))).1, by decide⟩, ?_, e⟩
    exact fun x h hd => (not_le_of_gt (km _ (ht h))) (Nat.le_of_dvd (d x (hF (ht h))).2 hd)
  by_cases hd : k ∣ B
  · have tab : ∀ i ∈ range 58, i.Coprime 15 → i ∣ B → i ≠ 1 →
        i = 13 ∨ i = 19 ∨ i = 23 ∨ i = 31 := by decide +kernel
    rcases tab k (mem_range.mpr (by omega)) hk hd hne with rfl|rfl|rfl|rfl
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
    · let L : List ℕ := [1, 3, 5, 13, 15, 19, 31, 39, 57]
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
  have small_cover : Covers B.properDivisors 2400000 := cover_checked (P := [3,5,13,19,23,31])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨T, ht, e⟩ := small_cover z (by omega) (by omega)
  exact ⟨T, ht.trans Nat.properDivisors_subset_divisors,
    fun x h d => hd (d.trans (Nat.mem_properDivisors.mp (ht h)).1), e⟩

private theorem lift_blocks {k r p q : ℕ} (hr : r.Prime) (rl : 151 ≤ r) (ru : r ≤ 20500) (kp : 0 < k)
    (ku : k ≤ 1300000) (ck : k.Coprime 15) (hp : p.Prime) (hq : q.Prime)
    (hp₀ : r+2 ≤ p) (hlt : p < q) (hu : q ≤ 190000000)
    (z : ℕ) (lo : 31 ≤ z) (hi : z ≤ 2*base r*p*k) :
    ∃ T ⊆ (base r*p*q*k).properDivisors, ∑ x ∈ T, x = z := by
  have block := blocks hr rl ru hp hq hp₀ hlt hu
  by_cases hone : k = 1
  · subst k
    rw [mul_one] at hi ⊢
    exact block z lo (by omega)
  have hm : B ∣ base r*p*q*k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _) _
  have mlt : B < base r*p*q*k := by
    have h : B < base r := by unfold base B; omega
    exact h.trans_le ((Nat.le_mul_of_pos_right _ hp.pos).trans
      ((Nat.le_mul_of_pos_right _ hq.pos).trans (Nat.le_mul_of_pos_right _ kp)))
  have sub : B.divisors ⊆ (base r*p*q*k).properDivisors := by
    intro d hd
    have hd' := (Nat.mem_divisors.mp hd).1
    exact Nat.mem_properDivisors.mpr ⟨hd'.trans hm, (Nat.le_of_dvd (by decide) hd').trans_lt mlt⟩
  by_cases hsmall : z + 31 ≤ 25000000000
  · have sub' : (base r).properDivisors ⊆ (base r*p*q*k).properDivisors := by
      have pos : 0 < base r := by unfold base B; omega
      have dt : base r ∣ base r*p*q*k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
      have hn := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos pos hp.pos) hq.pos) kp
      intro d hd
      obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp hd
      exact Nat.mem_properDivisors.mpr ⟨dvd.trans dt, lt.trans_le (Nat.le_of_dvd hn dt)⟩
    exact ((prefix_cover hr rl ru).mono sub') z lo (by omega)
  let y := (z-70)/k
  have yli : 31 ≤ y := (Nat.le_div_iff_mul_le kp).mpr (by omega)
  have yhi : y ≤ 2*(base r)*p := Nat.le_of_mul_le_mul_right
    ((Nat.div_mul_le_self (z-70) k).trans (by omega)) kp
  have rlo : 70 ≤ z - y*k := by have := Nat.div_mul_le_self (z-70) k; unfold y; omega
  have rhi : z - y*k < 70+k := by have := Nat.lt_div_mul_add (a := z-70) kp; unfold y; omega
  obtain ⟨T, ht, hnd, et⟩ := residue ck hone (le_trans ku (by decide)) rlo rhi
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

private def factor (r e f a b c : ℕ) := 19^e * 23^f * 31^a * 89^b * r^c
private def six (r e f a b c : ℕ) := 56 * geom 19 (e+1) * geom 23 (f+1) * geom 31 (a+1) * geom 89 (b+1) * geom r (c+1)
private def coeff (r : ℕ) := 224 * 24 * 32 * 90 * (1+r)
private def reduced (n : ℕ) := if 5 ∣ n then n/5 else n
private def num (r : ℕ) := 176111 * 89 * r

private theorem reduce5 {s m y : ℕ} (he : s*y = 5*m) : ∃ z, m = reduced s * z := by
  unfold reduced
  split
  · rename_i h
    exact ⟨y, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) (by rw [← he, ← mul_assoc, Nat.mul_div_cancel' h])⟩
  · rename_i h
    exact (((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left
      (show s ∣ 5*m by rw [← he]; exact dvd_mul_right _ _))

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

private def w151 : ℕ → ℕ
  | 151 => 330078971081
  | 2869 => 163264822067
  | 3473 => 11776052767
  | 4681 => 902676515351
  | 13439 => 17436557023729
  | 54511 => 17717666888801
  | 65987 => 81540979917637
  | 79879 => 181596373106489
  | 88939 => 79941311384045
  | 107663 => 115432012233217
  | 255341 => 662705821505131
  | 309097 => 192960777153335
  | 416609 => 845651382938095
  | 1196071 => 1118535593694041
  | 1253753 => 691782024137287
  | _ => 0

private def w157 : ℕ → ℕ
  | 19 => 18187129343
  | 23 => 4842776731
  | 31 => 32050935923
  | 89 => 6848892853
  | 157 => 58997588369
  | 361 => 307883555813
  | 437 => 171580029529
  | 529 => 845152885277
  | 589 => 888653924897
  | 713 => 1313068833541
  | 1691 => 14225571490327
  | 2047 => 1013691206163
  | 2759 => 6159927232939
  | 2983 => 1617267860555
  | 3611 => 3030704090263
  | 4867 => 512208041039
  | 6859 => 10491027317543
  | 7921 => 6207502974653
  | 8303 => 2405357577571
  | 10051 => 20597995152143
  | 11191 => 2707672359803
  | 12167 => 19099894297579
  | 13547 => 14591487713959
  | 13973 => 14588367168505
  | 16399 => 15554331635267
  | 24649 => 40267186499717
  | 29791 => 62824807853363
  | 32129 => 46054507218541
  | 38893 => 200545859123201
  | 47081 => 30216689307493
  | 52421 => 166047915106057
  | 56677 => 35539086725609
  | 63457 => 19449308782157
  | 68609 => 166328609678317
  | 83053 => 155975164888961
  | 92473 => 212836707573461
  | 111941 => 143909143195273
  | 130321 => 251481175628573
  | 150499 => 46786630205423
  | 157757 => 35265904490353
  | 182183 => 327685972658251
  | 190969 => 241366413969557
  | 212629 => 44455102392569
  | 231173 => 171295656206281
  | 245551 => 8971832393123
  | 257393 => 173908790665021
  | 265487 => 85787285716291
  | 311581 => 625385275458833
  | 321379 => 513759840787055
  | 377177 => 72341494756789
  | 433163 => 46065715191271
  | 468331 => 853000610369543
  | 566029 => 689837279296097
  | 566927 => 797573289597379
  | 610451 => 4159583546036095
  | 685193 => 1651586052205381
  | 704969 => 961194100655365
  | 738967 => 389556521155611
  | 764119 => 481884699212507
  | 894539 => 1081548890214823
  | 995999 => 202202233855987
  | 1076863 => 749964654067091
  | 1082863 => 586928940207587
  | 1205683 => 8859077369333855
  | 1243597 => 2113087751605409
  | _ => 0

private def w163 : ℕ → ℕ
  | 19 => 32931004481
  | 23 => 32202218149
  | 31 => 8316378317
  | 89 => 215111477515
  | 361 => 296894271707
  | 437 => 869141418343
  | 529 => 537155876003
  | 589 => 440649082271
  | 713 => 542643447739
  | 1691 => 1114638213673
  | 2047 => 483495625517
  | 2759 => 272371563925
  | 6859 => 15126312736025
  | 7921 => 11764125722627
  | 8303 => 2499044527069
  | 10051 => 15501107047217
  | 11191 => 25553171101637
  | 12167 => 27439993879381
  | 13547 => 2102111978809
  | 16399 => 7027008617213
  | 26569 => 9928253230523
  | 29791 => 73310399878157
  | 32129 => 40429345117267
  | 38893 => 71769647119295
  | 47081 => 71208795315547
  | 52421 => 48278765717431
  | 63457 => 121758255973427
  | 130321 => 154835375190947
  | 150499 => 283453422327377
  | 157757 => 256521727498831
  | 182183 => 163876889214709
  | 190969 => 387934226298923
  | 212629 => 225645145792967
  | 231173 => 579855421103095
  | 245551 => 585168170064797
  | 257393 => 401319021414019
  | 311581 => 244232016604847
  | 377177 => 47688881123851
  | 504811 => 318146966372537
  | 566029 => 755318242138463
  | 610451 => 3638941752427201
  | 611087 => 257708195029501
  | 685193 => 1388714789921659
  | 704969 => 696368908533691
  | 738967 => 613020599162661
  | 823639 => 57925094792933
  | 894539 => 1703485795657369
  | 995999 => 1640301687117133
  | 1082863 => 1066222802236253
  | 1205683 => 63820391872001
  | _ => 0

private def w167 : ℕ → ℕ
  | 19 => 19595431141
  | 23 => 46837439321
  | 31 => 18738937633
  | 89 => 33820194071
  | 167 => 285776468969
  | 361 => 686482230823
  | 437 => 188734401635
  | 529 => 1079344625167
  | 589 => 572371454587
  | 713 => 605746993031
  | 1691 => 3681871314797
  | 2047 => 1790786360065
  | 2759 => 25130771465
  | 3173 => 2245358164883
  | 3841 => 6123186965503
  | 5177 => 9517042688759
  | 6859 => 2803740099613
  | 7921 => 5286417642223
  | 8303 => 14413232544881
  | 10051 => 14339783969173
  | 11191 => 29102798270713
  | 12167 => 25440116784329
  | 13547 => 9972204867773
  | 14863 => 17150747108881
  | 16399 => 21161239792657
  | 27889 => 40697453723887
  | 29791 => 77393837765473
  | 32129 => 76062155092607
  | 38893 => 156769264913179
  | 47081 => 47266978077863
  | 52421 => 100491634586867
  | 60287 => 99494759544449
  | 63457 => 132578376144607
  | 72979 => 116852446005733
  | 88343 => 17463711655001
  | 98363 => 2558381838605
  | 119071 => 303495647389153
  | 130321 => 60742401626383
  | 150499 => 266422321509685
  | 157757 => 42028827752939
  | 182183 => 288229998433001
  | 190969 => 456623651083447
  | 212629 => 59641812937795
  | 231173 => 472700551762739
  | 245551 => 202388688163633
  | 257393 => 251852055906671
  | 282397 => 1289114584665547
  | 311581 => 457166223292363
  | 341849 => 17347151812631
  | 377177 => 556889938845719
  | 460753 => 1112260092415183
  | 529891 => 810068011708213
  | 566029 => 608921438452027
  | 610451 => 5033225796749669
  | 641447 => 1146461384488169
  | 685193 => 243384732660551
  | 704969 => 518101603853447
  | 738967 => 905061034588633
  | 864559 => 818471765353777
  | 894539 => 1016785483615133
  | 995999 => 801554223669665
  | 1082863 => 2404778782454257
  | 1145453 => 2640070090852763
  | 1205683 => 13490255169171973
  | _ => 0

private def w173 : ℕ → ℕ
  | 19 => 13678347343
  | 23 => 22768615979
  | 31 => 10257368707
  | 89 => 3682225445
  | 173 => 148834110449
  | 361 => 759866706517
  | 437 => 345059718281
  | 529 => 447953422093
  | 589 => 355394949841
  | 713 => 1167952276469
  | 1691 => 4660474987751
  | 2047 => 3233086412323
  | 2759 => 888966119483
  | 3287 => 6792993500267
  | 3979 => 1414846656823
  | 5363 => 7769844391919
  | 6859 => 3748029475063
  | 7921 => 12632553945517
  | 8303 => 12068010901619
  | 10051 => 12107537334367
  | 11191 => 10920214105867
  | 12167 => 24564346385531
  | 13547 => 9677547239735
  | 15397 => 7828867831129
  | 16399 => 23677297714003
  | 29791 => 67567508294467
  | 29929 => 26970271329493
  | 32129 => 70067469859421
  | 38893 => 503485131958705
  | 47081 => 4082462737877
  | 52421 => 102657376311353
  | 62453 => 15581207731529
  | 63457 => 10553426418301
  | 75601 => 72564647396557
  | 91517 => 205856601295841
  | 101897 => 144849438204341
  | 123349 => 175912277470633
  | 130321 => 7829781018637
  | 150499 => 142027773581119
  | 157757 => 214092698834465
  | 182183 => 181685899881179
  | 190969 => 386286929297413
  | 212629 => 40038021886249
  | 231173 => 611429759567609
  | 245551 => 365524115944627
  | 257393 => 158751330143789
  | 292543 => 1269568356577891
  | 311581 => 27947203985857
  | 354131 => 668782487331855
  | 377177 => 993183089628581
  | 477307 => 465594450396295
  | 566029 => 466997950455313
  | 568651 => 837870933920887
  | 610451 => 8070555614390735
  | 685193 => 239740440869429
  | 688367 => 1447437019144691
  | 704969 => 547836486990197
  | 738967 => 1148361602940331
  | 894539 => 1480512009514871
  | 927799 => 885790524325003
  | 995999 => 2160617024311811
  | 1082863 => 809404325079283
  | 1186607 => 1559053182812339
  | 1205683 => 10714439826619135
  | _ => 0

private def witness : ℕ → ℕ → ℕ
  | 151 => w151
  | 157 => w157
  | 163 => w163
  | 167 => w167
  | 173 => w173
  | _ => fun _ => 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem larger {r e f a b c t y : ℕ} (hr : r = 151 ∨ r = 157 ∨ r = 163 ∨ r = 167 ∨ r = 173)
    (hm : factor r e f a b c ≤ 1300000)
    (he : num r * factor r e f a b c * t + 1 = reduced (six r e f a b c) * y)
    (hl : base r * factor r e f a b c * t < 10^21) :
    (r = 157 ∨ r = 163 ∨ r = 167 ∨ r = 173) ∧ e = 0 ∧ f = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  have pos : 0 < r := by omega
  have fp : 0 < factor r e f a b c := by unfold factor; positivity
  have low : ∀ n : ℕ, n ∣ factor r e f a b c → n ≤ 1300000 := fun _ h => (Nat.le_of_dvd fp h).trans hm
  have he' : e < 5 := by
    by_contra! h
    have hh := low (19^5) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 19 h) _) _) _) _)
    exact absurd hh (by decide)
  have hf : f < 5 := by
    by_contra! h
    have hh := low (23^5) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 23 h) _) _) _) _)
    exact absurd hh (by decide)
  have ha : a < 5 := by
    by_contra! h
    have hh := low (31^5) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 31 h) _) _) _)
    exact absurd hh (by decide)
  have hb : b < 4 := by
    by_contra! h
    have hh := low (89^4) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 89 h) _) _)
    exact absurd hh (by decide)
  have hc : c < 3 := by
    by_contra! h
    have hh := low (r^3) (dvd_mul_of_dvd_right (pow_dvd_pow r h) _)
    have := Nat.pow_le_pow_left (by omega : 151 ≤ r) 3
    omega
  have tab : ∀ e ∈ range 5, ∀ f ∈ range 5, ∀ a ∈ range 5, ∀ b ∈ range 4, ∀ c ∈ range 3,
      factor r e f a b c ≤ 1300000 →
      ((r = 157 ∨ r = 163 ∨ r = 167 ∨ r = 173) ∧ e = 0 ∧ f = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
      rulesOut (reduced (six r e f a b c)) (num r * factor r e f a b c) (witness r (factor r e f a b c)) := by
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  refine (tab e (mem_range.mpr he') f (mem_range.mpr hf) a (mem_range.mpr ha)
    b (mem_range.mpr hb) c (mem_range.mpr hc) hm).resolve_right ?_
  intro bad
  have hbase : 15*num r = base r := by unfold num base B; ring
  exact ruled bad he (by rw [← mul_assoc, hbase]; exact hl)

-- For the surviving prefixes, solve for the product and divisor sum of
-- the last two prime powers. At most twelve pairs of values remain.
private def impossible (m t y i j : ℕ) : Bool :=
  (List.range m).all fun x => (List.range m).all fun z =>
    decide (x^(i+1)*z^(j+1) % m = t % m → geom x (i+1)*geom z (j+1) % m ≠ y % m)

private def moduli : ℕ → ℕ → ℕ → List ℕ
  | 157, 0, 0 => [19, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2]
  | 157, 1, 0 => [4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2]
  | 157, 1, 1 => [2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3]
  | 157, 2, 0 => [8, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2]
  | 163, 0, 0 => [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5]
  | 163, 1, 0 => [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 7]
  | 163, 1, 1 => [3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2]
  | 163, 2, 0 => [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5]
  | 167, 0, 0 => [8, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2]
  | 167, 1, 0 => [3, 2, 4, 2, 7, 2, 3, 2, 8, 2, 4, 2]
  | 167, 1, 1 => [2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3]
  | 167, 2, 0 => [3, 2, 4, 2, 5, 2, 3, 2, 5, 2, 4, 2]
  | 173, 0, 0 => [4, 2, 5, 2, 3, 2, 5, 2, 4, 2, 3, 2]
  | 173, 1, 0 => [5, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2]
  | 173, 1, 1 => [2, 3, 2, 5, 2, 5, 2, 3, 2, 5, 2, 5]
  | 173, 2, 0 => [4, 2, 3, 2, 4, 2, 7, 2, 3, 2, 7, 2]
  | _, _, _ => []

private def t₀ : ℕ → ℕ
  | 157 => 994801133
  | 163 => 2063451347
  | 167 => 612594943
  | 173 => 1262571997
  | _ => 0

private def y₀ : ℕ → ℕ
  | 157 => 1000699260
  | 163 => 2076169141
  | 167 => 616460620
  | 173 => 1270801590
  | _ => 0

private def tailProduct (r j : ℕ) := t₀ r + coeff r * j
private def tailSum (r j : ℕ) := y₀ r + num r * j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem table {r : ℕ} (hr : r = 157 ∨ r = 163 ∨ r = 167 ∨ r = 173) :
    ∀ w ∈ range 12, ∀ i ∈ range 3, ∀ j ∈ range 2, j ≤ i → i+j ≤ 2 →
      let m := (moduli r i j).getD w 0
      0 < m ∧ impossible m (tailProduct r w) (tailSum r w) i j = true := by
  rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem geom_mod {x y m : ℕ} (h : x ≡ y [MOD m]) (a : ℕ) : geom x a ≡ geom y a [MOD m] := by
  induction a with
  | zero => exact Nat.ModEq.refl _
  | succ a ih => rw [geom, geom]; exact ih.add (h.pow _)

private theorem obstruct {r w i j : ℕ} (hr : r = 157 ∨ r = 163 ∨ r = 167 ∨ r = 173) (hw : w < 12) (p q : ℕ)
    (hij : i+j ≤ 2) (hji : j ≤ i)
    (ht : tailProduct r w = p^(i+1)*q^(j+1))
    (hy : tailSum r w = geom p (i+1)*geom q (j+1)) : False := by
  obtain ⟨hm, h⟩ := table hr w (mem_range.mpr hw) i (mem_range.mpr (by omega))
    j (mem_range.mpr (by omega)) hji hij
  let m := (moduli r i j).getD w 0
  have check := List.all_eq_true.mp (List.all_eq_true.mp h (p%m)
    (List.mem_range.mpr (Nat.mod_lt _ hm))) (q%m) (List.mem_range.mpr (Nat.mod_lt _ hm))
  have hp : p%m ≡ p [MOD m] := Nat.mod_mod ..
  have hq : q%m ≡ q [MOD m] := Nat.mod_mod ..
  rw [ht, hy] at check
  exact of_decide_eq_true check ((hp.pow _).mul (hq.pow _)) ((geom_mod hp _).mul (geom_mod hq _))

private theorem residueClass {r t y : ℕ} (hr : r = 157 ∨ r = 163 ∨ r = 167 ∨ r = 173)
    (hs : base r * t < 10^21) (he : num r * t + 1 = coeff r * y) :
    ∃ j < 12, tailProduct r j = t ∧ tailSum r j = y := by
  have data : t₀ r < coeff r ∧ Nat.gcd (coeff r) (num r) = 1 ∧
      num r * t₀ r + 1 = coeff r * y₀ r ∧ 10^21 ≤ base r * tailProduct r 12 := by
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨lt, cop, base_eq, max_bound⟩ := data
  have hmod : num r * t + 1 ≡ num r * t₀ r + 1 [MOD coeff r] := by
    rw [he, base_eq]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  have rem := Nat.ModEq.cancel_left_of_coprime cop
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hmod)
  let j := t / coeff r
  have tr : tailProduct r j = t := by
    unfold Nat.ModEq at rem
    rw [Nat.mod_eq_of_lt lt] at rem
    unfold tailProduct j
    rw [← rem, Nat.mod_add_div]
  refine ⟨j, ?_, tr, ?_⟩
  · by_contra! h
    have tl : tailProduct r 12 ≤ t := (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _).trans tr.le
    exact (not_le_of_gt hs) (max_bound.trans (Nat.mul_le_mul_left _ tl))
  · apply Nat.eq_of_mul_eq_mul_left ((Nat.zero_le _).trans_lt lt)
    rw [← he, ← tr]
    unfold tailSum tailProduct
    rw [mul_add, ← base_eq, mul_add]
    ring

private theorem noThirty {r p q i j : ℕ} (hr : r = 157 ∨ r = 163 ∨ r = 167 ∨ r = 173)
    (hp : 151 ≤ p) (hcp : p ≤ q)
    (hs : base r * (p^(i+1)*q^(j+1)) < 10^21)
    (he : num r * (p^(i+1)*q^(j+1)) + 1 = coeff r * (geom p (i+1)*geom q (j+1))) : False := by
  obtain ⟨w, hw, tr, yr⟩ := residueClass hr hs he
  have sum : i+j ≤ 2 := by
    by_contra! hh
    have low := Nat.mul_le_mul (le_refl (p^(i+1))) (Nat.pow_le_pow_left hcp (j+1))
    rw [← pow_add] at low
    have high := (Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 5 ≤ i+1+(j+1))).trans low
    have lowM : 20000000000 ≤ base r := by rcases hr with rfl | rfl | rfl | rfl <;> decide
    exact absurd ((Nat.mul_le_mul lowM ((Nat.pow_le_pow_left hp 5).trans high)).trans_lt hs) (by decide)
  rcases le_total j i with hj|hi
  · exact obstruct hr hw p q sum hj tr yr
  · exact obstruct hr hw q p (by omega) hi (by rw [tr, mul_comm]) (by rw [yr, mul_comm])

-- For 13 repeated, the congruence before r,p,q leaves six possible cores.
private def active (k : ℕ) : Prop := k = 13 ∨ k = 1157 ∨ k = 403 ∨ k = 299 ∨ k = 247 ∨ k = 169

private instance (k : ℕ) : Decidable (active k) := by unfold active; infer_instance

private def stepT : ℕ → ℕ
  | 13 => 202383360
  | 1157 => 18014367744
  | 403 => 6280208640
  | 299 => 4663249920
  | 247 => 3855403008
  | 169 => 2632089600
  | _ => 0

private def firstT : ℕ → ℕ
  | 13 => 200359037
  | 1157 => 388118725
  | 403 => 5163974627
  | 299 => 692121739
  | 247 => 935117615
  | 169 => 2350604849
  | _ => 0

private def firstU : ℕ → ℕ
  | 13 => 201722330
  | 1157 => 390710804
  | 403 => 5193875840
  | 299 => 695571016
  | 247 => 939009312
  | 169 => 2365604583
  | _ => 0

private def nT : ℕ → ℕ
  | 13 => 1617
  | 1157 => 1
  | 403 => 2
  | 299 => 4
  | 247 => 5
  | 169 => 10
  | _ => 0

private def T (k j : ℕ) := firstT k + stepT k * j
private def U (k j : ℕ) := firstU k + (15673879*k) * j

-- For r occurring once, (r+1) divides U. For a higher power, test for r³
-- or for the divisor sum 1+r+r². The product cannot contain 7,11 or 41.
private def reject (r t u : ℕ) : Prop :=
  r ∣ t → (r+1 ∣ u → ¬Nat.Coprime 3157 t) ∧
    (r^2 ∣ t → ¬(1+r+r^2) ∣ u ∧ ¬r^3 ∣ t)

private instance (r t u : ℕ) : Decidable (reject r t u) := by unfold reject; infer_instance

-- For k=13 there are up to 1617 candidates, but r∣T cuts these down to
-- one residue class of indices modulo r. The other cores have ≤10 each.
private def indexFor (r : ℕ) : ℕ := ((-200359037 * Nat.gcdA 202383360 r) % (r : ℤ)).toNat
private def checked (r : ℕ) : Prop :=
  Nat.gcd r 202383360 = 1 →
  let i := indexFor r
  i < r ∧ r ∣ T 13 i ∧ ∀ h ∈ range 11, i+r*h < 1617 → reject r (T 13 (i+r*h)) (U 13 (i+r*h))

private instance (r : ℕ) : Decidable (checked r) := by unfold checked; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem checked_all : ∀ j ∈ range 34, ∀ i ∈ range 100, checked (151+2*(100*j+i)) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem others (k : ℕ) (hk : active k) (hne : k ≠ 13) :
    ∀ w ∈ range (nT k), ∀ j ∈ range 34, ∀ i ∈ range 100,
      reject (151+2*(100*j+i)) (T k w) (U k w) := by
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hne rfl).elim
  all_goals decide +kernel

private theorem table_three {k r j : ℕ} (hk : active k) (rl : 151 ≤ r) (ru : r < 6900)
    (odd : Odd r) (ub : j < nT k) (cop : Nat.gcd r (stepT k) = 1) :
    reject r (T k j) (U k j) := by
  obtain ⟨a,ha⟩ := odd
  have eqr : 151 + 2 * (100*((a-75)/100) + (a-75)%100) = r := by omega
  by_cases he : k = 13
  · subst k
    change j < 1617 at ub
    have cert := checked_all ((a-75)/100) (mem_range.mpr (by omega)) ((a-75)%100) (mem_range.mpr (by omega))
    rw [eqr] at cert
    obtain ⟨lt, dv, bad⟩ := cert cop
    intro dr
    have hm : T 13 j ≡ T 13 (indexFor r) [MOD r] :=
      (Nat.modEq_zero_iff_dvd.mpr dr).trans (Nat.modEq_zero_iff_dvd.mpr dv).symm
    have eq : j % r = indexFor r := by
      have aux : j ≡ indexFor r [MOD r] := Nat.ModEq.cancel_left_of_coprime cop
        (Nat.ModEq.add_left_cancel (Nat.ModEq.refl (firstT 13)) hm)
      exact Eq.trans aux (Nat.mod_eq_of_lt lt)
    have hl : j/r < 11 := (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mpr (by omega)
    have e := bad (j/r) (mem_range.mpr hl)
    rw [← eq, Nat.mod_add_div] at e
    exact e ub dr
  have e := others k hk he j (mem_range.mpr ub) ((a-75)/100) (mem_range.mpr (by omega))
    ((a-75)%100) (mem_range.mpr (by omega))
  rwa [eqr] at e

private theorem cop_small {p : ℕ} (hp : p.Prime) (pl : 151 ≤ p) : Nat.Coprime 3157 p := by
  have hl : ∀ m : ℕ, 0 < m → m ≤ 41 → Nat.Coprime m p := by
    intro m mp mu
    exact (hp.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd mp h; omega)).symm
  exact ((hl 7 (by decide) (by decide)).mul_left (hl 11 (by decide) (by decide))).mul_left
    (hl 41 (by decide) (by decide))

set_option maxHeartbeats 800000 in
private theorem sieve {k r c t y : ℕ} (hk : active k) (hr : r.Prime) (rl : 151 ≤ r)
    (rt : r*r ≤ t) (ht : Nat.Coprime 3157 t)
    (hs : 15 * (15673879*k) * (r^(c+1)*t) < 10^21)
    (he : stepT k * (geom r (c+1)*y) = (15673879*k)*(r^(c+1)*t)+1) : False := by
  let z := r^(c+1)*t
  let u := geom r (c+1)*y
  let n := 15673879*k
  change stepT k * u = n*z+1 at he
  change 15*n*z < 10^21 at hs
  have ru : r < 6900 := by
    by_contra! h
    have rn := h.trans (Nat.le_self_pow (show c+1 ≠ 0 by omega) _)
    have m : 203760427 ≤ n := Nat.mul_le_mul_left 15673879 (show 13 ≤ k by unfold active at hk; omega)
    have v := Nat.mul_le_mul (Nat.mul_le_mul_left 15 m) (Nat.mul_le_mul rn ((Nat.mul_le_mul h h).trans rt))
    exact absurd (v.trans_lt hs) (by decide)
  have aux : firstT k < stepT k ∧ Nat.gcd (stepT k) n = 1 ∧
      n * firstT k + 1 = stepT k * firstU k ∧ 10^21 ≤ 15*n*T k (nT k) := by
    unfold n
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨flt,co,eq0,lim⟩ := aux
  have rem : z % stepT k = firstT k := by
    have hm : n*z+1 ≡ n*firstT k+1 [MOD stepT k] := by
      rw [← he, eq0]
      exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)).symm
    exact Eq.trans (Nat.ModEq.cancel_left_of_coprime co
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hm)) (Nat.mod_eq_of_lt flt)
  let j := z / stepT k
  have tr : T k j = z := by unfold T j; rw [← rem, Nat.mod_add_div]
  have ub : j < nT k := by
    by_contra! h
    have low : T k (nT k) ≤ z := (Nat.add_le_add_left (Nat.mul_le_mul_left (stepT k) h) (firstT k)).trans tr.le
    exact (not_le_of_gt hs) (lim.trans (Nat.mul_le_mul_left _ low))
  have ur : U k j = u := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < stepT k by omega)
    rw [he, ← tr]
    unfold U T
    rw [mul_add, ← eq0]
    unfold n
    ring
  have dr : r ∣ z := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : c+1 ≠ 0)) _
  have cop : Nat.gcd r (stepT k) = 1 := by
    apply Nat.dvd_one.mp
    have ha : Nat.gcd r (stepT k) ∣ n*z := dvd_mul_of_dvd_right ((Nat.gcd_dvd_left ..).trans dr) _
    exact (Nat.dvd_add_iff_right ha).mpr (by rw [← he]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) _)
  have h := table_three hk rl ru (hr.odd_of_ne_two (by omega)) ub cop
  rw [tr, ur] at h
  obtain ⟨h1,h2⟩ := h dr
  cases c with
  | zero =>
    apply h1 _ (((cop_small hr rl).pow_right 1).mul_right ht)
    change r+1 ∣ (1+r^1)*y
    rw [pow_one, add_comm r]
    exact dvd_mul_right ..
  | succ c =>
    obtain ⟨h3,h4⟩ := h2 (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
    cases c with
    | zero =>
      apply h3
      change 1+r+r^2 ∣ (1+r^1+r^2)*y
      rw [pow_one]
      exact dvd_mul_right ..
    | succ c => exact h4 (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)

private def F (d e f a b : ℕ) := 13^d * 19^e * 23^f * 31^a * 89^b
private def G (d e f a b : ℕ) := 4 * geom 13 (d+1) * geom 19 (e+1) * geom 23 (f+1) * geom 31 (a+1) * geom 89 (b+1)

private def w89 : ℕ → ℕ
  | 2197 => 22770933173
  | 3211 => 45818176811
  | 3887 => 17287075063
  | 4693 => 50866613237
  | 5239 => 44165980079
  | 5681 => 71114173609
  | 6877 => 87315982253
  | 7657 => 92723070065
  | 9269 => 87806125909
  | 15041 => 30288541081
  | 21983 => 181823322823
  | 26611 => 177876121475
  | 28561 => 413366952521
  | 35867 => 512459539483
  | 41743 => 524738012183
  | 50531 => 651013205011
  | 61009 => 138705238409
  | 68107 => 535636485803
  | 73853 => 966485566477
  | 89167 => 174519303383
  | 89401 => 1189902990881
  | 99541 => 521188607861
  | 102973 => 228628631117
  | 107939 => 130288728019
  | 120497 => 1305645468073
  | 130663 => 1748751352127
  | 145483 => 972594205547
  | 158171 => 1802622180571
  | 176111 => 2083824923671
  | 195533 => 1484982774973
  | 213187 => 2384131763
  | 285779 => 709998653731
  | 345943 => 2649334078927
  | 371293 => 1469791035437
  | 387283 => 5862866547107
  | 417677 => 5809010906365
  | 466271 => 1140283401031
  | 505609 => 34117009263185
  | 542659 => 2015335573427
  | 612053 => 5036940547957
  | 656903 => 2852206978207
  | 681473 => 44931523804537
  | 793117 => 5534418125933
  | 824941 => 11214600186077
  | 885391 => 1099870697111
  | 960089 => 9151189301761
  | 1159171 => 3269622950771
  | 1162213 => 13239408942437
  | 1294033 => 14519454575753
  | _ => 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem only89 {d e f a b t y : ℕ} (hd0 : 0 < d) (hm : F d e f a b ≤ 1300000)
    (he : 15673879 * F d e f a b * t + 1 = reduced (G d e f a b) * y)
    (hl : 15 * (15673879 * F d e f a b) * t < 10^21) :
    active (F d e f a b) ∧ G d e f a b = 5 * stepT (F d e f a b) := by
  have fp : 0 < F d e f a b := by unfold F; positivity
  have low : ∀ n : ℕ, n ∣ F d e f a b → n ≤ 1300000 := fun _ h => (Nat.le_of_dvd fp h).trans hm
  have hd : d < 6 := by
    by_contra! h
    have hh := low (13^6) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 13 h) _) _) _) _)
    exact absurd hh (by decide)
  have he' : e < 5 := by
    by_contra! h
    have hh := low (19^5) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 19 h) _) _) _) _)
    exact absurd hh (by decide)
  have hf : f < 5 := by
    by_contra! h
    have hh := low (23^5) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 23 h) _) _) _)
    exact absurd hh (by decide)
  have ha : a < 5 := by
    by_contra! h
    have hh := low (31^5) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 31 h) _) _)
    exact absurd hh (by decide)
  have hb : b < 4 := by
    by_contra! h
    have hh := low (89^4) (dvd_mul_of_dvd_right (pow_dvd_pow 89 h) _)
    exact absurd hh (by decide)
  have tab : ∀ d ∈ range 6, ∀ e ∈ range 5, ∀ f ∈ range 5, ∀ a ∈ range 5, ∀ b ∈ range 4,
    0 < d → F d e f a b ≤ 1300000 → (active (F d e f a b) ∧ G d e f a b = 5 * stepT (F d e f a b)) ∨
    rulesOut (reduced (G d e f a b)) (15673879 * F d e f a b) (w89 (F d e f a b)) := by decide +kernel
  refine (tab d (mem_range.mpr hd) e (mem_range.mpr he') f (mem_range.mpr hf)
    a (mem_range.mpr ha) b (mem_range.mpr hb) hd0 hm).resolve_right ?_
  exact fun bad => ruled bad he hl

private theorem special {r d e f a b c t y : ℕ} (hr : r.Prime) (rl : 151 ≤ r) (hd : 0 < d)
    (rt : r*r ≤ t) (ht : Nat.Coprime 3157 t)
    (hm : 13^d * factor r e f a b c ≤ 1300000)
    (hs : base r * 13^d * factor r e f a b c * t < 10^21)
    (he : 24 * geom 13 (d+1) * geom 19 (e+1) * geom 23 (f+1) * geom 31 (a+1) * geom 89 (b+1) *
          geom r (c+1) * y = 2*(base r * 13^d * factor r e f a b c * t) + 30) : False := by
  let z := r^(c+1)*t
  let u := geom r (c+1)*y
  have rep : base r * 13^d * factor r e f a b c * t = 15*(15673879 * F d e f a b)*z := by
    unfold base factor F B z
    ring
  rw [rep] at hs he
  have eq : G d e f a b * u = 5 * (15673879 * F d e f a b * z + 1) := by
    have m : 24 * geom 13 (d+1) * geom 19 (e+1) * geom 23 (f+1) * geom 31 (a+1) * geom 89 (b+1) *
        geom r (c+1) * y = 6 * (G d e f a b * u) := by
      unfold G u
      ring
    rw [m, mul_assoc 15] at he
    omega
  have h : F d e f a b ≤ 1300000 := by
    refine (Nat.le_mul_of_pos_right _ (pow_pos hr.pos c)).trans ?_
    simpa only [F, factor, mul_assoc] using hm
  obtain ⟨w, hw⟩ := reduce5 eq
  obtain ⟨activeK, high⟩ := only89 hd h hw hs
  refine sieve (y:=y) activeK hr rl rt ht hs ?_
  rw [high, mul_assoc] at eq
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) eq

private def core (r d e f a b c : ℕ) : ℕ :=
  3*5*13^(d+1)*19^(e+1)*23^(f+1)*31^(a+1)*89^(b+1)*r^(c+1)

private theorem core_pos {r : ℕ} (rl : 91 ≤ r) (d e f a b c : ℕ) : 0 < core r d e f a b c := by
  have : 0 < r := by omega
  unfold core; positivity

private theorem core0 (r : ℕ) : core r 0 0 0 0 0 0 = base r := by
  unfold core base B; ring

private theorem core_split (r d e f a b c : ℕ) : core r d e f a b c = base r * 13^d * factor r e f a b c := by
  unfold core base B factor; ring

private theorem core_dvd {r d e f a b c d' e' f' a' b' c' : ℕ}
    (hd : d ≤ d') (he : e ≤ e') (hf : f ≤ f') (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    core r d e f a b c ∣ core r d' e' f' a' b' c' := by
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

private theorem core_sum {r : ℕ} (hr : r.Prime) (rl : 91 ≤ r) (d e f a b c : ℕ) :
    ∑ x ∈ (core r d e f a b c).divisors, x =
    24 * geom 13 (d+1) * geom 19 (e+1) * geom 23 (f+1) * geom 31 (a+1) * geom 89 (b+1) * geom r (c+1) := by
  unfold core
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)*31^(a+1)*89^(b+1)) (r^(c+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals exact (hr.coprime_iff_not_dvd.mpr (fun d => by
      have := Nat.le_of_dvd (by decide) d; omega)).symm)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)*31^(a+1)) (89^(b+1)) from by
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
    geom_eq (by decide : Nat.Prime 89), geom_eq hr]
  have e3 : ∑ x ∈ Nat.divisors 3, x = 4 := by decide
  have e5 : ∑ x ∈ Nat.divisors 5, x = 6 := by decide
  rw [e3,e5]

private theorem calc_sum {r : ℕ} (hr : r.Prime) (rl : 151 ≤ r) (e f a b c : ℕ) :
    ∑ x ∈ (core r 0 e f a b c).divisors, x = 6 * six r e f a b c := by
  rw [core_sum hr (by omega)]
  unfold six
  simp only [← mul_assoc]
  rfl

private theorem core_coprime {r p : ℕ} (hr : r.Prime) (rl : 151 ≤ r) (hp : p.Prime) (hl : r+2 ≤ p)
    (d e f a b c : ℕ) : (core r d e f a b c).Coprime p := by
  have hh := coprime_base hr rl hp hl
  rw [← core0] at hh
  unfold core at hh ⊢
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _)] at hh ⊢
  exact hh

private theorem sigma_lt {n d : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : ∑ x ∈ d.divisors, x < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd,lt⟩)
  unfold Nat.Deficient at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega

private theorem bounds {r p q k : ℕ} (hp : 151 ≤ p) (hq : 151 ≤ q) (rl : 151 ≤ r) (rp : r ≤ p) (pq : p ≤ q) (hk : 0 < k)
    (hs : base r*p*q*k < 10^21) : k ≤ 1300000 ∧ q ≤ 190000000 ∧ r ≤ 20500 := by
  have high := (Nat.le_mul_of_pos_right (base r*p*q) hk).trans_lt hs
  have bp : 5300000000000 ≤ base r * p :=
    le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left (B*89) rl) hp)
  have low := Nat.mul_le_mul_right k (Nat.mul_le_mul bp hq)
  have ql := Nat.mul_le_mul_right q bp
  constructor
  · have ht := low.trans_lt hs; omega
  refine ⟨by have ht := ql.trans_lt high; omega, ?_⟩
  by_contra! hh
  have rr : 20500 ≤ r := by omega
  have hlow := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (B*89) rr) (rr.trans rp)) (rr.trans (rp.trans pq))
  exact absurd (hlow.trans_lt high) (by decide)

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

private theorem lower {r e f a b c p q i j : ℕ} (hsml : r = 151 ∨ r = 157 ∨ r = 163 ∨ r = 167 ∨ r = 173)
    (hp : 151 ≤ p) (hcp : p ≤ q) (hfac : factor r e f a b c ≤ 1300000)
    (hs : base r * factor r e f a b c * (p^(i+1)*q^(j+1)) < 10^21)
    (he : 6 * six r e f a b c * (geom p (i+1)*geom q (j+1)) =
      2*(base r * factor r e f a b c * (p^(i+1)*q^(j+1))) + 30) :
    False := by
  let t := p^(i+1)*q^(j+1)
  let y := geom p (i+1)*geom q (j+1)
  have hbase : 2*base r = 30*num r := by unfold base B num; ring
  have he' : 6 * (six r e f a b c * y) = 30 * (num r * factor r e f a b c * t) + 30 := by
    simpa only [← mul_assoc, t, y, hbase] using he
  have claim : six r e f a b c * y = 5*(num r * factor r e f a b c * t + 1) := by omega
  obtain ⟨w, hw⟩ := reduce5 claim
  obtain ⟨h6, rfl, rfl, rfl, rfl, rfl⟩ := larger hsml hfac hw hs
  rw [show factor r 0 0 0 0 0 = 1 by simp [factor], mul_one] at hs claim
  have key : six r 0 0 0 0 0 = 5 * coeff r := by
    rcases h6 with rfl | rfl | rfl | rfl <;> decide
  rw [key, mul_assoc] at claim
  exact noThirty h6 hp hcp hs (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) claim.symm)

set_option maxHeartbeats 400000 in
private theorem not_weird {r d e f a b c p q i j : ℕ} (hr : r.Prime) (rl : 151 ≤ r)
    (path : 0 < d ∨ ((r = 151 ∨ r = 157 ∨ r = 163 ∨ r = 167 ∨ r = 173) ∧ d = 0))
    (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p)
    (hlt : p < q) (hs : core r d e f a b c*p^(i+1)*q^(j+1) < 10^21)
    (hw : (core r d e f a b c*p^(i+1)*q^(j+1)).Weird)
    (hd : ∀ v ∈ (core r d e f a b c*p^(i+1)*q^(j+1)).properDivisors, v.Deficient) : False := by
  have sr : 91 ≤ r := by omega
  let k := 13^d * factor r e f a b c * p^i * q^j
  let n := core r d e f a b c*p^(i+1)*q^(j+1)
  have nk : n = base r*p*q*k := by unfold n k; rw [core_split, pow_succ, pow_succ q]; ring
  have kp : 0 < k := by
    have hp' := hp.pos
    have hq' := hq.pos
    have : 0 < r := by omega
    unfold k factor
    positivity
  have pl : 151 ≤ p := by omega
  obtain ⟨ku, qu, ru⟩ := bounds pl (pl.trans hlt.le) rl (by omega) hlt.le kp (nk ▸ (show n < 10^21 from hs))
  have hfac : 13^d * factor r e f a b c ≤ 1300000 := by
    have dv : 13^d * factor r e f a b c ∣ k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _
    exact (Nat.le_of_dvd kp dv).trans ku
  have cp := (core_coprime hr rl hp hp₀ d e f a b c).pow_right (i+1)
  have cq := Nat.coprime_mul_iff_left.mpr ⟨core_coprime hr rl hq (hp₀.trans hlt.le) d e f a b c,
    ((Nat.coprime_primes hp hq).mpr hlt.ne).pow_left (i+1)⟩
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_lt hw.1
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
    omega
  have hi : z+1 ≤ 2*base r*p*k := by
    have u := upper (Nat.mul_pos (core_pos sr ..) (pow_pos hp.pos _)) hq cq hd excess
    rw [core_split] at u
    unfold k
    convert u using 1
    ring
  have not30 : z+1 ≠ 30 := by
    intro h
    unfold n at excess
    rw [h,(cq.pow_right (j+1)).sum_divisors_mul, cp.sum_divisors_mul, geom_eq hp, geom_eq hq,
      mul_assoc (∑ x ∈ (core r d e f a b c).divisors, x), mul_assoc (core r d e f a b c)] at excess
    rw [mul_assoc (core r d e f a b c), core_split] at hs
    rcases path with pos | ⟨pair,rfl⟩
    · rw [core_sum hr sr, core_split] at excess
      have pr : r ≤ p^(i+1) := (show r ≤ p by omega).trans (Nat.le_self_pow (by omega) _)
      have qr : r ≤ q^(j+1) := (show r ≤ q by omega).trans (Nat.le_self_pow (by omega) _)
      have ht := ((cop_small hp pl).pow_right (i+1)).mul_right ((cop_small hq (pl.trans hlt.le)).pow_right (j+1))
      exact special (d:=d) (e:=e) (f:=f) (a:=a) (b:=b) (c:=c) hr rl pos (Nat.mul_le_mul pr qr) ht hfac hs excess
    rw [calc_sum hr rl, core_split, pow_zero, mul_one] at excess
    rw [pow_zero, mul_one] at hs
    rw [pow_zero, one_mul] at hfac
    exact lower (i:=i) (j:=j) pair pl hlt.le hfac hs excess
  have ck : k.Coprime 15 := by
    have cp' := (coprime_B hp (by omega)).coprime_dvd_left (by decide : 15 ∣ B)
    have cq' := (coprime_B hq (by omega)).coprime_dvd_left (by decide : 15 ∣ B)
    have cr : Nat.Coprime 15 r := (coprime_B hr (by omega)).coprime_dvd_left (by decide : 15 ∣ B)
    have cs : Nat.Coprime 15 89 := by decide
    apply Nat.Coprime.symm
    unfold k factor
    exact ((((show Nat.Coprime 15 13 by decide).pow_right d).mul_right
      ((((((show Nat.Coprime 15 19 by decide).pow_right e).mul_right
        ((show Nat.Coprime 15 23 by decide).pow_right f)).mul_right
        ((show Nat.Coprime 15 31 by decide).pow_right a)).mul_right
        (cs.pow_right b)).mul_right (cr.pow_right c))).mul_right (cp'.pow_right i)).mul_right (cq'.pow_right j)
  have odd : Odd n := by
    rw [nk]
    have rOdd : Odd r := hr.odd_of_ne_two (by omega)
    have hpOdd := hp.odd_of_ne_two (by omega)
    have hqOdd := hq.odd_of_ne_two (by omega)
    have so : Odd 89 := by decide
    have ko : Odd k := by
      unfold k factor
      repeat' first | apply Odd.mul | apply Odd.pow
      all_goals first | assumption | decide
    have mo : Odd (base r) := Odd.mul (Odd.mul (by decide : Odd B) so) rOdd
    exact (((mo.mul hpOdd).mul hqOdd).mul ko)
  have three : 3 ∣ n := by
    rw [nk]
    have dv : B ∣ base r*p*q*k := by unfold base; simp only [mul_assoc]; exact dvd_mul_right ..
    exact dvd_trans (by decide : 3 ∣ B) dv
  have four : 24 ∣ ∑ x ∈ n.divisors, x := by
    unfold n
    rw [(cq.pow_right (j+1)).sum_divisors_mul, cp.sum_divisors_mul, core_sum hr sr]
    simp only [mul_assoc]
    exact dvd_mul_of_dvd_left (by decide : 24 ∣ 24) _
  obtain ⟨T, hT, he⟩ : ∃ T ⊆ (base r*p*q*k).properDivisors, ∑ x ∈ T, x = z+1 := by
    by_cases hh : 31 ≤ z+1
    · exact lift_blocks hr rl ru kp ku ck hp hq hp₀ hlt qu (z+1) hh hi
    have sm : z+1 = 6 ∨ z+1 = 18 := by obtain ⟨u, hu⟩ := odd; omega
    have sb : B.properDivisors ⊆ (base r*p*q*k).properDivisors := by
      have dv : B ∣ base r*p*q*k := by unfold base; simp only [mul_assoc]; exact dvd_mul_right ..
      have pos : 0 < base r*p*q*k := nk ▸ hw.pos
      intro x hx
      have h := Nat.mem_properDivisors.mp hx
      exact Nat.mem_properDivisors.mpr ⟨h.1.trans dv,h.2.trans_le (Nat.le_of_dvd pos dv)⟩
    have sub : ({1,3,5,15} : Finset ℕ) ⊆ B.properDivisors := by
      intro x hx
      exact Nat.mem_properDivisors.mpr ((show ∀ x ∈ ({1,3,5,15} : Finset ℕ), x ∣ B ∧ x < B by decide) x hx)
    rcases sm with h|h
    · exact ⟨{1,5}, subset_trans (by decide) (sub.trans sb), by rw [h]; decide⟩
    · exact ⟨{3,15}, subset_trans (by decide) (sub.trans sb), by rw [h]; decide⟩
  rw [← nk] at hT
  apply hw.2
  refine ⟨Nat.mul_pos (Nat.mul_pos (core_pos sr ..) (pow_pos hp.pos _)) (pow_pos hq.pos _),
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

private abbrev slots : List (ℕ × ℕ × Bool) :=
  [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(23,1,false),(31,1,false),(89,1,false)]

private abbrev frozen : List (ℕ × ℕ × Bool) :=
  [(3,1,true),(5,1,true),(13,1,true),(19,1,false),(23,1,false),(31,1,false),(89,1,false)]

private def after (ys : List (ℕ × ℕ)) (cutoff : ℕ) :=
  ys.foldr (fun x rest k =>
    k ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
    (fun _ : ℕ => True) cutoff

private def excludes (zs : List (ℕ × ℕ)) :=
  ((∀ x ∈ zs, x.1.Prime) ∧ zs.Pairwise (fun x y => x.1 < y.1)) →
  let n := (zs.map fun (p,e) => p ^ e).prod
  n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private def closes (ss : List (ℕ × ℕ × Bool)) (k a : ℕ) :=
  ∀ xs ys : List (ℕ × ℕ), List.Forall₂ Fits ss xs ∧ after ys k ∧ ys.length = a → excludes (xs ++ ys)

private theorem cases3189 {r : ℕ} (hr : r.Prime) (hl : 151 ≤ r) (hu : r < 175) :
    r = 151 ∨ r = 157 ∨ r = 163 ∨ r = 167 ∨ r = 173 := by
  have h : ∀ r ∈ Finset.Ico 151 175, Nat.Prime r →
      r = 151 ∨ r = 157 ∨ r = 163 ∨ r = 167 ∨ r = 173 := by decide +kernel
  exact h r (Finset.mem_Ico.mpr ⟨hl,hu⟩) hr

private def primePrefix (e f a b : ℕ) : List (ℕ × ℕ) :=
  [(3,1),(5,1),(13,1),(19,e+1),(23,f+1),(31,a+1),(89,b+1)]

private theorem fits_frozen (e f a b : ℕ) : List.Forall₂ Fits frozen (primePrefix e f a b) := by
  repeat' first | apply List.Forall₂.cons | apply List.Forall₂.nil
  all_goals
    simp [Fits]
    decide

end OMA.Upper3189

open OMA.Upper3189

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
  change closes frozen 175 3 → closes slots 151 3
  intro h175 xs ys ht
  obtain ⟨hx, hy, hl⟩ := ht
  obtain ⟨⟨r,h⟩,ys,rfl,hlen⟩ := List.length_eq_succ_iff.mp hl
  simp only [after, List.foldr_cons] at hy
  obtain ⟨lo, h₂, hr, ho, hh, hy⟩ := hy
  change after ys (r+2) at hy
  obtain ⟨⟨p,i⟩,⟨q,j⟩,rfl⟩ := List.length_eq_two.mp hlen
  have hy₀ := hy
  simp only [after, List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨hp₀, _, hp, _, hi, hlt, _, hq, _, hj, _⟩ := hy
  obtain ⟨_, rfl, hx₁⟩ := fixed_slot hx
  obtain ⟨_, rfl, hx₂⟩ := fixed_slot hx₁
  obtain ⟨d, _, rfl, hx₃⟩ := free_slot hx₂
  obtain ⟨e, _, rfl, hx₄⟩ := free_slot hx₃
  obtain ⟨f, _, rfl, hx₅⟩ := free_slot hx₄
  obtain ⟨a, _, rfl, hx₆⟩ := free_slot hx₅
  obtain ⟨b, _, rfl, hx₇⟩ := free_slot hx₆
  obtain rfl := List.forall₂_nil_left_iff.mp hx₇
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  unfold excludes
  intro hpw
  dsimp only
  intro hs hw hd
  have clearCase : excludes ([(3,1),(5,1),(13,d+1),(19,e+1),(23,f+1),(31,a+1),(89,b+1)] ++
      [(r,c+1),(p,i+1),(q,j+1)]) → False := fun exc => exc hpw hs hw hd
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, pow_one, mul_one, ← mul_assoc] at hs hw hd
  have hpath : 0 < d ∨ ((r = 151 ∨ r = 157 ∨ r = 163 ∨ r = 167 ∨ r = 173) ∧ d = 0) := by
    by_cases h0 : d = 0
    · subst d
      by_cases hu : 175 ≤ r
      · exact (clearCase (h175 (primePrefix e f a b) _ ⟨fits_frozen e f a b, ⟨hu,h₂,hr,ho,hh,hy₀⟩, hl⟩)).elim
      exact Or.inr ⟨cases3189 hr lo (by omega),rfl⟩
    exact Or.inl (Nat.pos_of_ne_zero h0)
  exact not_weird hr lo hpath hp hq hp₀ (by omega)
    (e := e) (f := f) (a := a) (b := b) (c := c) (i := i) (j := j) hs hw hd
