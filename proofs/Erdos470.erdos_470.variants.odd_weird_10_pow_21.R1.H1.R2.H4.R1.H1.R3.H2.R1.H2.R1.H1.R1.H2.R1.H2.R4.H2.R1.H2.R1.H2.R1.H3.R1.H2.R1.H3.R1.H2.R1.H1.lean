import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
import Mathlib.Tactic

/-
The three primes after 47. We adapt the divisor interval method of
@para1lel's 79 branch. See Fang, arXiv:2207.12906.

Deficiency forces 13 and 19 to occur once. An extra 23 forces the
next prime to be at least 1753. With 23 fixed, only primes up to 547
need checking. In both ranges a subset of proper divisors represents
the excess unless it is 30. We exclude 30 by congruences on the tail
product and its divisor sum, using a divisor sieve when 23 repeats.
-/
namespace OMA.Bridge47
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
private def base (r : ℕ) := B * 47 * r

private theorem small_cover : Covers B.properDivisors 2400000 := by
  exact cover_checked (P := [3,5,13,19,23,31]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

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

private theorem coprime_B {p : ℕ} (hp : p.Prime) (hl : 47 ≤ p) : B.Coprime p := by
  rw [show B = 3*5*13*19*23*31 from by decide]
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide) d; omega)).symm

private theorem coprime_base {r p : ℕ} (_hr : r.Prime) (rl : 421 ≤ r)
    (hp : p.Prime) (hl : r + 2 ≤ p) : (base r).Coprime p := by
  unfold base
  exact ((coprime_B hp (by omega)).mul_left (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide : 0 < 47) d; omega)).symm).mul_left
      (hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd (by omega : 0 < r) d; omega)).symm

set_option maxRecDepth 4096 in
private theorem first_cover : Covers (B*47).properDivisors 110000000 := by
  exact cover_checked (P := [3,5,13,19,23,31,47]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prefix_cover {r : ℕ} (hr : r.Prime) (rl : 421 ≤ r) (ru : r ≤ 20500) :
    Covers (base r).properDivisors (100000000*r) := by
  have hc : (B*47).Coprime r := (coprime_B hr (by omega)).mul_left
    (hr.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd (by decide : 0 < 47) d; omega)).symm
  have hd : ∀ x ∈ (B*47).properDivisors, x ∣ B*47 := fun _ h => (Nat.mem_properDivisors.mp h).1
  have cov := first_cover.scale first_cover (by decide) hr.pos (by omega) (scaled_disjoint hd hr hc)
  intro z lo hi
  refine (cov.mono ?_) z lo (by omega)
  intro x hx
  refine Nat.mem_properDivisors.mpr ⟨extend_scaled hd (dvd_refl _) x hx, ?_⟩
  rcases mem_union.mp hx with h | h
  · exact (Nat.mem_properDivisors.mp h).2.trans_le (Nat.le_mul_of_pos_right _ hr.pos)
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  exact Nat.mul_lt_mul_of_pos_right (Nat.mem_properDivisors.mp hd).2 hr.pos

private theorem blocks {r p q : ℕ} (hr : r.Prime) (rl : 421 ≤ r)
    (ru : r ≤ 20500) (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p) (hlt : p < q) (hu : q ≤ 20000000) :
    Covers (base r*p*q).properDivisors (2*base r*p + 31) := by
  let M := base r
  have mp : 0 < M := by unfold M base B; omega
  have hcov := prefix_cover hr rl ru
  have cp := coprime_base hr rl hp hp₀
  have cq := Nat.coprime_mul_iff_left.mpr
    ⟨coprime_base hr rl hq (hp₀.trans hlt.le), (Nat.coprime_primes hp hq).mpr hlt.ne⟩
  have base_dvd : ∀ d ∈ M.properDivisors, d ∣ M := fun _ h => (Nat.mem_properDivisors.mp h).1
  have bound : 9*(M*p) ≤ 13*((100000000*r-31)*p) := by
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right p (by unfold M base B; omega)
  have bound' := Nat.mul_le_mul_left (100000000*r-31) hlt.le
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

-- Only factors of 19*23*31 can divide B and be coprime to 195.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem residue {k z : ℕ} (hk : k.Coprime 195) (hne : k ≠ 1) (hu : k ≤ 6500)
    (zl : 70 ≤ z) (zu : z < 70 + k) :
    ∃ T ⊆ B.divisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ x ∈ T, x = z := by
  by_cases hd : k ∣ B
  · have div := hk.dvd_of_dvd_mul_left (show k ∣ 195 * 13547 from hd)
    have cases : k = 19 ∨ k = 23 ∨ k = 31 ∨ k = 437 ∨ k = 589 ∨ k = 713 ∨ k = 13547 := by
      have div_copy := div
      obtain ⟨a, ha⟩ := div_copy
      by_cases hs : k ≤ 713
      · have tab : ∀ i ∈ range 714, i ∣ 13547 → i ≠ 1 →
            i = 19 ∨ i = 23 ∨ i = 31 ∨ i = 437 ∨ i = 589 ∨ i = 713 := by decide +kernel
        rcases tab k (mem_range.mpr (by omega)) div hne with h|h|h|h|h|h <;> omega
      have ha' : a < 19 := by
        by_contra! he
        have aux := Nat.mul_le_mul (by omega : 714 ≤ k) he
        omega
      have ad : a ∣ 13547 := ⟨k,by rw [mul_comm, ← ha]⟩
      have tab : ∀ i ∈ range 19, i ∣ 13547 → i = 1 := by decide +kernel
      have := tab a (mem_range.mpr ha') ad
      subst a
      omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · let L : List ℕ := [39, 57, 65, 69, 93, 95, 115, 155, 195]
      have cov := extend_list (L := L) seed_cover (by decide) (by decide) (by decide)
      have d : ∀ x ∈ seed.toFinset ∪ L.toFinset, x ∣ B ∧ ¬437 ∣ x := by decide +kernel
      obtain ⟨T, ht, e⟩ := cov z (by omega) (le_trans (by omega : z + 31 ≤ 537) (by decide))
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
    · let L : List ℕ := [39, 57, 65, 69, 93, 95, 115, 155, 195]
      have cov := extend_list (L := L) seed_cover (by decide) (by decide) (by decide)
      have d : ∀ x ∈ seed.toFinset ∪ L.toFinset, x ∣ B ∧ ¬589 ∣ x := by decide +kernel
      obtain ⟨T, ht, e⟩ := cov z (by omega) (le_trans (by omega : z + 31 ≤ 689) (by decide))
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
    · let L : List ℕ := [39, 57, 65, 69, 93, 95, 115, 155, 195]
      have cov := extend_list (L := L) seed_cover (by decide) (by decide) (by decide)
      have d : ∀ x ∈ seed.toFinset ∪ L.toFinset, x ∣ B ∧ ¬713 ∣ x := by decide +kernel
      obtain ⟨T, ht, e⟩ := cov z (by omega) (le_trans (by omega : z + 31 ≤ 813) (by decide))
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
    · let L : List ℕ := [39, 57, 65, 69, 93, 95, 115, 155, 195, 247, 285, 299, 345, 403, 437, 465, 589, 713, 741, 897, 1209, 1235, 1311, 1495, 1767, 2015]
      have cov := extend_list (L := L) seed_cover (by decide) (by decide) (by decide)
      have d : ∀ x ∈ seed.toFinset ∪ L.toFinset, x ∣ B ∧ ¬13547 ∣ x := by decide +kernel
      obtain ⟨T, ht, e⟩ := cov z (by omega) (le_trans (by omega : z + 31 ≤ 13647) (by decide))
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
  obtain ⟨T, ht, e⟩ := small_cover z (by omega) (by omega)
  exact ⟨T, ht.trans Nat.properDivisors_subset_divisors,
    fun x h d => hd (d.trans (Nat.mem_properDivisors.mp (ht h)).1), e⟩

private theorem lift_blocks {k r p q : ℕ} (hr : r.Prime) (rl : 421 ≤ r) (ru : r ≤ 20500) (kp : 0 < k)
    (ku : k ≤ 6500) (ck : k.Coprime 195) (hp : p.Prime) (hq : q.Prime)
    (hp₀ : r+2 ≤ p) (hlt : p < q) (hu : q ≤ 20000000)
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
  by_cases hsmall : z + 31 ≤ 19000000000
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

private def factor (r e f a b c : ℕ) := 19^e * 23^f * 31^a * 47^b * r^c
private def six (r e f a b c : ℕ) := 56 * geom 19 (e+1) * geom 23 (f+1) * geom 31 (a+1) * geom 47 (b+1) * geom r (c+1)
private def coeff (r : ℕ) := 224 * 24 * 32 * 48 * (1+r)
private def reduced (n : ℕ) := if 5 ∣ n then n/5 else n
private def num (r : ℕ) := 176111 * 47 * r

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

private def residue433 : ℕ → ℕ
  | 433 => 1210893921599
  | _ => 0

private def residue443 : ℕ → ℕ
  | 19 => 275242590655
  | 23 => 65630007131
  | 31 => 109987489075
  | 47 => 115529433443
  | 361 => 283528709413
  | 437 => 6378263039129
  | 443 => 1235898451511
  | 529 => 3265278301
  | 589 => 8189837376097
  | 713 => 2128306868549
  | 893 => 2204112200561
  | 1081 => 1179305372821
  | 1457 => 132501383741
  | 6859 => 20223242730727
  | _ => 0

private def residue449 : ℕ → ℕ
  | 19 => 10191211717
  | 23 => 41051352761
  | 31 => 104042339713
  | 47 => 149568661649
  | 361 => 728283892423
  | 437 => 1548283438979
  | 449 => 529479355487
  | 529 => 1184582629807
  | 589 => 1103033134747
  | 713 => 332067272231
  | 893 => 1498086400331
  | 1081 => 2142444256663
  | 1457 => 2359551788879
  | 6859 => 79547787517
  | _ => 0

private def residue457 : ℕ → ℕ
  | 19 => 268992971741
  | 23 => 65623720753
  | 31 => 103436635577
  | 47 => 41191425097
  | 361 => 968801700431
  | 437 => 2355153838123
  | 457 => 1401814518191
  | 529 => 1152354065399
  | 589 => 10149249070211
  | 713 => 221993498287
  | 893 => 3717889691059
  | 1081 => 3651182279327
  | 1457 => 3917902339735
  | 6859 => 123940106644565
  | _ => 0

private def residue461 : ℕ → ℕ
  | 19 => 52521409177
  | 23 => 59870459741
  | 31 => 5758717765
  | 47 => 67250274965
  | 361 => 1316172105763
  | 437 => 8282276133071
  | 461 => 802778636231
  | 529 => 583910889643
  | 589 => 5751256133191
  | 713 => 659081120003
  | 893 => 10115110655927
  | 1081 => 1974193873459
  | 1457 => 2479724722379
  | 6859 => 83397205359025
  | _ => 0

private def residue463 : ℕ → ℕ
  | 19 => 292469972075
  | 23 => 19205292343
  | 31 => 67821806063
  | 47 => 153522732511
  | 361 => 200262872393
  | 437 => 3348835665613
  | 529 => 780079537121
  | 589 => 3083918043701
  | 713 => 354467773417
  | 893 => 15535041985669
  | 1081 => 2282176152953
  | 1457 => 1749890746945
  | 6859 => 48701906067635
  | _ => 0

private def residue479 : ℕ → ℕ
  | 19 => 29513395483
  | 23 => 19675989671
  | 31 => 56971461343
  | 47 => 75855871439
  | 361 => 1169996419033
  | 437 => 1202964707741
  | 479 => 1853934354719
  | 529 => 206403500017
  | 589 => 731587953541
  | 713 => 911800699001
  | 893 => 443929811669
  | 1081 => 1849129487113
  | 1457 => 321459719249
  | 6859 => 15146188236259
  | _ => 0

private def residue487 : ℕ → ℕ
  | 19 => 20914554803
  | 23 => 34330369183
  | 31 => 59419869335
  | 47 => 53261762311
  | 361 => 1237151337953
  | 437 => 7836677585605
  | 487 => 1741391291471
  | 529 => 1857129944249
  | 589 => 3221414770157
  | 713 => 260377441153
  | 893 => 1398962809789
  | 1081 => 143051792017
  | 1457 => 4194127518745
  | 6859 => 99636165984443
  | _ => 0

private def residue491 : ℕ → ℕ
  | 19 => 211773319759
  | 23 => 70983491627
  | 31 => 11478379651
  | 47 => 74077875635
  | 361 => 997261347925
  | 437 => 1155404468873
  | 491 => 1921529640791
  | 529 => 211734247693
  | 589 => 1367478079441
  | 713 => 2440153661045
  | 893 => 7268138274785
  | 1081 => 3604102919365
  | 1457 => 2526244558829
  | 6859 => 91294113652471
  | _ => 0

private def residue499 : ℕ → ℕ
  | 19 => 4945797287
  | 23 => 54706448611
  | 31 => 84913255163
  | 47 => 79491728299
  | 361 => 296781903773
  | 437 => 540384669169
  | 499 => 1977921689159
  | 529 => 1541249659157
  | 589 => 555725856377
  | 713 => 1709184405181
  | 893 => 2667963027721
  | 1081 => 360782832013
  | 1457 => 496911901429
  | 6859 => 14441242132367
  | _ => 0

private def residue503 : ℕ → ℕ
  | 19 => 37299631459
  | 23 => 63021437711
  | 31 => 47492029063
  | 47 => 151213279223
  | 361 => 238583267185
  | 437 => 3852987046037
  | 529 => 1149813057481
  | 589 => 7137804956221
  | 713 => 1864150761233
  | 893 => 698027621645
  | 1081 => 4010090636065
  | 1457 => 2444705439017
  | 6859 => 30385031305963
  | _ => 0

private def residue509 : ℕ → ℕ
  | 19 => 22071944233
  | 23 => 25850383661
  | 31 => 3140551573
  | 47 => 192421907429
  | 361 => 1193005099603
  | 437 => 1576414045631
  | 509 => 1953960877991
  | 529 => 779261166427
  | 589 => 2166412090039
  | 713 => 1185518839091
  | 893 => 1656306262823
  | 1081 => 1520786470243
  | 1457 => 2447133821819
  | 6859 => 3394228319425
  | _ => 0

private def residue521 : ℕ → ℕ
  | 19 => 397993047709
  | 23 => 34753743089
  | 31 => 52712210809
  | 47 => 153246282761
  | 361 => 332375843983
  | 437 => 1922878888811
  | 529 => 1186294668343
  | 589 => 2083065532867
  | 713 => 192751807727
  | 893 => 13595638785779
  | 1081 => 1866767659231
  | 1457 => 2329023215831
  | 6859 => 96865510945045
  | _ => 0

private def residue523 : ℕ → ℕ
  | 19 => 56494489775
  | 23 => 34401833995
  | 31 => 126172028771
  | 47 => 61592776339
  | 361 => 1055446771829
  | 437 => 5028795288361
  | 529 => 1115081486381
  | 589 => 6792607702385
  | 713 => 25431740053
  | 893 => 16638507394945
  | 1081 => 4259420530405
  | 1457 => 888418351885
  | 6859 => 118953841923671
  | _ => 0

private def residue541 : ℕ → ℕ
  | 19 => 53986759817
  | 23 => 55543481101
  | 31 => 65653950581
  | 47 => 47959785157
  | 361 => 1408410502259
  | 437 => 1794040484959
  | 529 => 1571837020283
  | 541 => 2019175511783
  | 589 => 1929543140951
  | 713 => 2605904031571
  | 893 => 1068597878983
  | 1081 => 3087478611331
  | 1457 => 270544231579
  | 6859 => 99461724337697
  | _ => 0

private def residue547 : ℕ → ℕ
  | 19 => 223112581175
  | 23 => 36284546227
  | 31 => 11050906955
  | 47 => 45556931323
  | 361 => 305757117389
  | 437 => 6015070299361
  | 529 => 1292838112709
  | 547 => 849261070439
  | 589 => 10836974165225
  | 713 => 776863006957
  | 893 => 17371587208825
  | 1081 => 517344270013
  | 1457 => 1109531640229
  | 6859 => 88117391224991
  | _ => 0

private def witness : ℕ → ℕ → ℕ
  | 433 => residue433
  | 443 => residue443
  | 449 => residue449
  | 457 => residue457
  | 461 => residue461
  | 463 => residue463
  | 479 => residue479
  | 487 => residue487
  | 491 => residue491
  | 499 => residue499
  | 503 => residue503
  | 509 => residue509
  | 521 => residue521
  | 523 => residue523
  | 541 => residue541
  | 547 => residue547
  | _ => fun _ => 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem larger {r e f a b c t y : ℕ} (hr : r = 433 ∨ r = 443 ∨ r = 449 ∨ r = 457 ∨ r = 461 ∨ r = 463 ∨ r = 467 ∨ r = 479 ∨ r = 487 ∨ r = 491 ∨ r = 499 ∨ r = 503 ∨ r = 509 ∨ r = 521 ∨ r = 523 ∨ r = 541 ∨ r = 547)
    (hm : factor r e f a b c ≤ 6500)
    (he : num r * factor r e f a b c * t + 1 = reduced (six r e f a b c) * y)
    (hl : base r * factor r e f a b c * t < 10^21) :
    (r = 443 ∨ r = 449 ∨ r = 457 ∨ r = 461 ∨ r = 463 ∨ r = 479 ∨ r = 487 ∨ r = 491 ∨ r = 499 ∨ r = 503 ∨ r = 509 ∨ r = 521 ∨ r = 523 ∨ r = 541 ∨ r = 547) ∧ e = 0 ∧ f = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  have pos : 0 < r := by omega
  have fp : 0 < factor r e f a b c := by unfold factor; positivity
  have low : ∀ n : ℕ, n ∣ factor r e f a b c → n ≤ 6500 := fun _ h => (Nat.le_of_dvd fp h).trans hm
  have he' : e < 3 := by
    by_contra! h
    have hh := low (19^3) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 19 h) _) _) _) _)
    exact absurd hh (by decide)
  have hf : f < 3 := by
    by_contra! h
    have hh := low (23^3) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 23 h) _) _) _) _)
    exact absurd hh (by decide)
  have ha : a < 3 := by
    by_contra! h
    have hh := low (31^3) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 31 h) _) _) _)
    exact absurd hh (by decide)
  have hb : b < 3 := by
    by_contra! h
    have hh := low (47^3) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 47 h) _) _)
    exact absurd hh (by decide)
  have hc : c < 3 := by
    by_contra! h
    have hh := low (r^3) (dvd_mul_of_dvd_right (pow_dvd_pow r h) _)
    have := Nat.pow_le_pow_left (by omega : 433 ≤ r) 3
    omega
  have tab : ∀ e ∈ range 3, ∀ f ∈ range 3, ∀ a ∈ range 3, ∀ b ∈ range 3, ∀ c ∈ range 3,
      factor r e f a b c ≤ 6500 →
      ((r = 443 ∨ r = 449 ∨ r = 457 ∨ r = 461 ∨ r = 463 ∨ r = 479 ∨ r = 487 ∨ r = 491 ∨ r = 499 ∨ r = 503 ∨ r = 509 ∨ r = 521 ∨ r = 523 ∨ r = 541 ∨ r = 547) ∧ e = 0 ∧ f = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
      rulesOut (reduced (six r e f a b c)) (num r * factor r e f a b c) (witness r (factor r e f a b c)) := by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  refine (tab e (mem_range.mpr he') f (mem_range.mpr hf) a (mem_range.mpr ha)
    b (mem_range.mpr hb) c (mem_range.mpr hc) hm).resolve_right ?_
  intro bad
  have hbase : 15*num r = base r := by unfold num base B; ring
  exact ruled bad he (by rw [← mul_assoc, hbase]; exact hl)

-- For the squarefree prefix, solve for the product and divisor sum of
-- the last two prime powers. At most five pairs of values remain.
private def impossible (m t y i j : ℕ) : Bool :=
  (List.range m).all fun x => (List.range m).all fun z =>
    decide (x^(i+1)*z^(j+1) % m = t % m → geom x (i+1)*geom z (j+1) % m ≠ y % m)

private def moduli : ℕ → ℕ → ℕ → List ℕ
  | 443, 0, 0 => [2, 7, 2, 3, 2]
  | 443, 1, 0 => [2, 3, 2, 7, 2]
  | 443, 2, 0 => [2, 3, 2, 4, 2]
  | 443, 1, 1 => [3, 2, 5, 2, 7]
  | 449, 0, 0 => [2, 4, 2, 3, 2]
  | 449, 1, 0 => [2, 3, 2, 9, 2]
  | 449, 2, 0 => [2, 3, 2, 5, 2]
  | 449, 1, 1 => [3, 2, 4, 2, 4]
  | 457, 0, 0 => [2, 7, 2, 3, 2]
  | 457, 1, 0 => [2, 7, 2, 3, 2]
  | 457, 2, 0 => [2, 5, 2, 3, 2]
  | 457, 1, 1 => [3, 2, 3, 2, 3]
  | 461, 0, 0 => [2, 4, 2, 5, 2]
  | 461, 1, 0 => [2, 4, 2, 3, 2]
  | 461, 2, 0 => [2, 4, 2, 3, 2]
  | 461, 1, 1 => [4, 2, 3, 2, 4]
  | 463, 0, 0 => [4, 2, 3, 2, 3]
  | 463, 1, 0 => [5, 2, 3, 2, 3]
  | 463, 2, 0 => [4, 2, 3, 2, 3]
  | 463, 1, 1 => [2, 3, 2, 3, 2]
  | 479, 0, 0 => [2, 4, 2, 3, 2]
  | 479, 1, 0 => [2, 3, 2, 4, 2]
  | 479, 2, 0 => [2, 3, 2, 5, 2]
  | 479, 1, 1 => [3, 2, 5, 2, 5]
  | 487, 0, 0 => [3, 2, 4, 2, 3]
  | 487, 1, 0 => [3, 2, 7, 2, 3]
  | 487, 2, 0 => [3, 2, 4, 2, 3]
  | 487, 1, 1 => [2, 3, 2, 3, 2]
  | 491, 0, 0 => [2, 4, 2, 3, 2]
  | 491, 1, 0 => [2, 3, 2, 4, 2]
  | 491, 2, 0 => [2, 3, 2, 7, 2]
  | 491, 1, 1 => [3, 2, 5, 2, 5]
  | 499, 0, 0 => [2, 3, 2, 3, 2]
  | 499, 1, 0 => [2, 3, 2, 3, 2]
  | 499, 2, 0 => [2, 3, 2, 3, 2]
  | 499, 1, 1 => [3, 2, 3, 2, 3]
  | 503, 0, 0 => [2, 3, 2, 4, 2]
  | 503, 1, 0 => [2, 4, 2, 9, 2]
  | 503, 2, 0 => [2, 9, 2, 4, 2]
  | 503, 1, 1 => [5, 2, 5, 2, 3]
  | 509, 0, 0 => [2, 3, 2, 4, 2]
  | 509, 1, 0 => [2, 5, 2, 4, 2]
  | 509, 2, 0 => [2, 5, 2, 4, 2]
  | 509, 1, 1 => [4, 2, 4, 2, 3]
  | 521, 0, 0 => [7, 2, 3, 2, 5]
  | 521, 1, 0 => [3, 2, 4, 2, 5]
  | 521, 2, 0 => [3, 2, 4, 2, 5]
  | 521, 1, 1 => [2, 4, 2, 4, 2]
  | 523, 0, 0 => [4, 2, 3, 2, 3]
  | 523, 1, 0 => [11, 2, 3, 2, 3]
  | 523, 2, 0 => [4, 2, 3, 2, 3]
  | 523, 1, 1 => [2, 3, 2, 3, 2]
  | 541, 0, 0 => [3, 2, 3, 2, 4]
  | 541, 1, 0 => [3, 2, 3, 2, 4]
  | 541, 2, 0 => [3, 2, 3, 2, 4]
  | 541, 1, 1 => [2, 3, 2, 3, 2]
  | 547, 0, 0 => [3, 2, 7, 2, 3]
  | 547, 1, 0 => [3, 2, 4, 2, 3]
  | 547, 2, 0 => [3, 2, 5, 2, 3]
  | 547, 1, 1 => [2, 3, 2, 3, 2]
  | _, _, _ => []

private def t₀ : ℕ → ℕ
  | 443 => 483262765
  | 449 => 35091103
  | 457 => 1450002791
  | 461 => 1242823003
  | 463 => 2217122801
  | 479 => 1686296833
  | 487 => 2468139593
  | 491 => 2628117469
  | 499 => 866430053
  | 503 => 146863705
  | 509 => 1812246283
  | 521 => 2444643751
  | 523 => 2475461885
  | 541 => 839583275
  | 547 => 1355052053
  | _ => 0

private def y₀ : ℕ → ℕ
  | 443 => 483323549
  | 449 => 35096573
  | 457 => 1450285235
  | 461 => 1243088641
  | 463 => 2217617418
  | 479 => 1686794459
  | 487 => 2468952436
  | 491 => 2629026887
  | 499 => 866758111
  | 503 => 146921649
  | 509 => 1813003695
  | 521 => 2445775924
  | 523 => 2476626474
  | 541 => 840031598
  | 547 => 1355803066
  | _ => 0

private def tailProduct (r j : ℕ) := t₀ r + coeff r * j
private def tailSum (r j : ℕ) := y₀ r + num r * j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem table {r : ℕ} (hr : r = 443 ∨ r = 449 ∨ r = 457 ∨ r = 461 ∨ r = 463 ∨ r = 479 ∨ r = 487 ∨ r = 491 ∨ r = 499 ∨ r = 503 ∨ r = 509 ∨ r = 521 ∨ r = 523 ∨ r = 541 ∨ r = 547) :
    ∀ w ∈ range 5, ∀ i ∈ range 3, ∀ j ∈ range 2, j ≤ i → i+j ≤ 2 →
      let m := (moduli r i j).getD w 0
      0 < m ∧ impossible m (tailProduct r w) (tailSum r w) i j = true := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem geom_mod {x y m : ℕ} (h : x ≡ y [MOD m]) (a : ℕ) : geom x a ≡ geom y a [MOD m] := by
  induction a with
  | zero => exact Nat.ModEq.refl _
  | succ a ih => rw [geom, geom]; exact ih.add (h.pow _)

private theorem obstruct {r w i j : ℕ} (hr : r = 443 ∨ r = 449 ∨ r = 457 ∨ r = 461 ∨ r = 463 ∨ r = 479 ∨ r = 487 ∨ r = 491 ∨ r = 499 ∨ r = 503 ∨ r = 509 ∨ r = 521 ∨ r = 523 ∨ r = 541 ∨ r = 547) (hw : w < 5) (p q : ℕ)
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

private theorem residueClass {r t y : ℕ} (hr : r = 443 ∨ r = 449 ∨ r = 457 ∨ r = 461 ∨ r = 463 ∨ r = 479 ∨ r = 487 ∨ r = 491 ∨ r = 499 ∨ r = 503 ∨ r = 509 ∨ r = 521 ∨ r = 523 ∨ r = 541 ∨ r = 547)
    (hs : base r * t < 10^21) (he : num r * t + 1 = coeff r * y) :
    ∃ j < 5, tailProduct r j = t ∧ tailSum r j = y := by
  have data : t₀ r < coeff r ∧ Nat.gcd (coeff r) (num r) = 1 ∧
      num r * t₀ r + 1 = coeff r * y₀ r ∧ 10^21 ≤ base r * tailProduct r 5 := by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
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
    have tl : tailProduct r 5 ≤ t := (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _).trans tr.le
    exact (not_le_of_gt hs) (max_bound.trans (Nat.mul_le_mul_left _ tl))
  · apply Nat.eq_of_mul_eq_mul_left ((Nat.zero_le _).trans_lt lt)
    rw [← he, ← tr]
    unfold tailSum tailProduct
    rw [mul_add, ← base_eq, mul_add]
    ring

private theorem noThirty {r p q i j : ℕ} (hr : r = 443 ∨ r = 449 ∨ r = 457 ∨ r = 461 ∨ r = 463 ∨ r = 479 ∨ r = 487 ∨ r = 491 ∨ r = 499 ∨ r = 503 ∨ r = 509 ∨ r = 521 ∨ r = 523 ∨ r = 541 ∨ r = 547)
    (hp : 1753 ≤ p) (hcp : p ≤ q)
    (hs : base r * (p^(i+1)*q^(j+1)) < 10^21)
    (he : num r * (p^(i+1)*q^(j+1)) + 1 = coeff r * (geom p (i+1)*geom q (j+1))) : False := by
  obtain ⟨w, hw, tr, yr⟩ := residueClass hr hs he
  have sum : i+j ≤ 2 := by
    by_contra! hh
    have low := Nat.mul_le_mul (le_refl (p^(i+1))) (Nat.pow_le_pow_left hcp (j+1))
    rw [← pow_add] at low
    have high := (Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 5 ≤ i+1+(j+1))).trans low
    have lowM : 26500000000 ≤ base r := by unfold base B; omega
    exact absurd ((Nat.mul_le_mul lowM ((Nat.pow_le_pow_left hp 5).trans high)).trans_lt hs) (by decide)
  rcases le_total j i with hj|hi
  · exact obstruct hr hw p q sum hj tr yr
  · exact obstruct hr hw q p (by omega) hi (by rw [tr, mul_comm]) (by rw [yr, mul_comm])

-- When 23 occurs twice, write t = r*p*q and u = (1+r)*(1+p)*(1+q).
-- After solving the linear equation relating t and u there are 1840 indices.
-- The condition r ∣ t leaves at most two of them for each r.
private def T (j : ℕ) := 94057081 + 190267392 * j
private def U (j : ℕ) := 94110766 + 190375991 * j
private def indexFor (r : ℕ) : ℕ := ((-94057081 * Nat.gcdA 190267392 r) % (r : ℤ)).toNat

private def checked (r : ℕ) : Prop :=
  Nat.gcd r 190267392 = 1 →
  let i := indexFor r
  i < r ∧ r ∣ T i ∧ (i < 1840 → ¬r+1 ∣ U i) ∧ (i+r < 1840 → ¬r+1 ∣ U (i+r))

private instance (r : ℕ) : Decidable (checked r) := by unfold checked; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem checked_all : ∀ j ∈ range 53, ∀ i ∈ range 100, checked (1753+100*j+i) := by
  decide +kernel

set_option maxHeartbeats 800000 in
private theorem sieve {r p q : ℕ} (hr : 1753 ≤ r) (h : r ≤ p) (hq : p ≤ q)
    (hs : 2855639865*r*p*q < 10^21) :
    190267392*((1+r)*(1+p)*(1+q)) ≠ 190375991*(r*p*q)+1 := by
  intro he
  have ru : r < 7050 := by
    by_contra! hh
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2855639865 hh) (hh.trans h)) (hh.trans (h.trans hq))
    omega
  let t := r*p*q
  let u := (1+r)*(1+p)*(1+q)
  change 190267392*u = 190375991*t+1 at he
  have ts : 2855639865*t < 10^21 := by simpa only [t, mul_assoc] using hs
  have rem : t % 190267392 = 94057081 := by
    have hm : 190375991*t+1 ≡ 190375991*94057081+1 [MOD 190267392] := by
      rw [← he]
      exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)).trans (by decide)
    exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 190267392 190375991 = 1)
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hm)

  let j := t / 190267392
  have tr : T j = t := by unfold T j; rw [← rem, Nat.mod_add_div]
  have ub : j < 1840 := by
    by_contra! he
    have hlow : T 1840 ≤ t := (Nat.add_le_add_left (Nat.mul_le_mul_left 190267392 he) 94057081).trans tr.le
    exact absurd ((Nat.mul_le_mul_left _ hlow).trans_lt ts) (by decide)
  have ur : U j = u := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 190267392)
    rw [he, ← tr]
    unfold T U
    ring
  clear rem

  have dr : r ∣ t := dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have ds : r+1 ∣ u := by rw [add_comm]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have cop : Nat.gcd r 190267392 = 1 := by
    apply Nat.dvd_one.mp
    have ha : Nat.gcd r 190267392 ∣ 190375991*t := dvd_mul_of_dvd_right ((Nat.gcd_dvd_left ..).trans dr) _
    exact (Nat.dvd_add_iff_right ha).mpr (by rw [← he]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) _)
  let i := indexFor r
  have cert : checked r := by
    have ht := checked_all ((r - 1753) / 100) (mem_range.mpr (by omega)) ((r - 1753)%100) (mem_range.mpr (by omega))
    rwa [show 1753 + 100*((r-1753)/100) + (r-1753)%100 = r by omega] at ht
  obtain ⟨lt, dv, bad, bad'⟩ := cert cop
  have hm : T j ≡ T i [MOD r] := (Nat.modEq_zero_iff_dvd.mpr (tr.symm ▸ dr)).trans (Nat.modEq_zero_iff_dvd.mpr dv).symm
  have eq : j % r = i := by
    have aux : j ≡ i [MOD r] := Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_left_cancel (Nat.ModEq.refl 94057081) hm)
    exact Eq.trans aux (Nat.mod_eq_of_lt lt)
  have alt : ∀ j i : ℕ, j < 1840 → j%r = i → j = i ∨ j = i+r := by
    clear * - hr
    intro j i ub eq
    have dj : j/r < 2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mpr (by omega)
    have eq' := Nat.mod_add_div j r
    rw [eq] at eq'
    rcases (show ∀ k : ℕ, k < 2 → k = 0 ∨ k = 1 by omega) _ dj with h|h
    · left; simpa only [h, mul_zero, add_zero] using eq'.symm
    · right; simpa only [h, mul_one] using eq'.symm
  rw [← ur] at ds
  rcases alt j i ub eq with h|h
  · rw [h] at ds ub; exact bad ub ds
  · rw [h] at ds ub; exact bad' ub ds

private def core (r d e f a b c : ℕ) : ℕ :=
  3*5*13^(d+1)*19^(e+1)*23^(f+1)*31^(a+1)*47^(b+1)*r^(c+1)

private theorem core_pos {r : ℕ} (rl : 49 ≤ r) (d e f a b c : ℕ) : 0 < core r d e f a b c := by
  have : 0 < r := by omega
  unfold core; positivity

private theorem core0 (r : ℕ) : core r 0 0 0 0 0 0 = base r := by
  unfold core base B; ring

private theorem core_split (r e f a b c : ℕ) : core r 0 e f a b c = base r * factor r e f a b c := by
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

private theorem core_sum {r : ℕ} (hr : r.Prime) (rl : 49 ≤ r) (d e f a b c : ℕ) :
    ∑ x ∈ (core r d e f a b c).divisors, x =
    24 * geom 13 (d+1) * geom 19 (e+1) * geom 23 (f+1) * geom 31 (a+1) * geom 47 (b+1) * geom r (c+1) := by
  unfold core
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)*31^(a+1)*47^(b+1)) (r^(c+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals exact (hr.coprime_iff_not_dvd.mpr (fun d => by
      have := Nat.le_of_dvd (by decide) d; omega)).symm)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)*31^(a+1)) (47^(b+1)) from by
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
    geom_eq (by decide : Nat.Prime 47), geom_eq hr]
  have e3 : ∑ x ∈ Nat.divisors 3, x = 4 := by decide
  have e5 : ∑ x ∈ Nat.divisors 5, x = 6 := by decide
  rw [e3,e5]

private theorem calc_sum {r : ℕ} (hr : r.Prime) (rl : 421 ≤ r) (e f a b c : ℕ) :
    ∑ x ∈ (core r 0 e f a b c).divisors, x = 6 * six r e f a b c := by
  rw [core_sum hr (by omega)]
  unfold six
  simp only [← mul_assoc]
  rfl

private theorem core_coprime {r p : ℕ} (hr : r.Prime) (rl : 421 ≤ r) (hp : p.Prime) (hl : r+2 ≤ p)
    (e f a b c : ℕ) : (core r 0 e f a b c).Coprime p := by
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

private theorem freeze {r d e f a b c p q i j : ℕ} (hr : r.Prime) (rl : 49 ≤ r) (hp : p.Prime) (hq : q.Prime)
    (hd : ∀ x ∈ (core r d e f a b c*p^(i+1)*q^(j+1)).properDivisors, x.Deficient) :
    420 ≤ r ∧ d = 0 ∧ e = 0 ∧ (0 < f → 1753 ≤ r ∧ a = 0 ∧ (0 < b → 7847 ≤ r)) := by
  let X := core r d e f a b c
  have low : X < X*p^(i+1)*q^(j+1) := by
    have h₁ := one_lt_pow₀ hp.one_lt (by omega : i+1 ≠ 0)
    have h₂ := pow_pos hq.pos (j+1)
    exact (lt_mul_of_one_lt_right (core_pos rl ..) h₁).trans_le (Nat.le_mul_of_pos_right _ h₂)
  have sub : ∀ n : ℕ, n ∣ X → ∑ x ∈ n.divisors, x < 2*n := by
    intro n hn
    exact sigma_lt hd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _)
      ((Nat.le_of_dvd (core_pos rl ..) hn).trans_lt low)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have t := sub (core r 0 0 0 0 0 0) (core_dvd (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    rw [core_sum hr rl] at t
    simp only [geom, Nat.zero_add, pow_one, core] at t
    omega
  · by_contra h
    have t := sub (core r 1 0 0 0 0 0) (core_dvd (by omega) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    rw [core_sum hr rl] at t
    simp only [geom, Nat.zero_add, pow_one, core] at t
    omega
  · by_contra h
    have t := sub (core r 0 1 0 0 0 0) (core_dvd (Nat.zero_le _) (by omega) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    rw [core_sum hr rl] at t
    simp only [geom, Nat.zero_add, pow_one, core] at t
    omega
  intro hf
  refine ⟨?_, ?_, ?_⟩
  · have t := sub (core r 0 0 1 0 0 0) (core_dvd (Nat.zero_le _) (Nat.zero_le _) (by omega) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    rw [core_sum hr rl] at t
    simp only [geom, Nat.zero_add, pow_one, core] at t
    omega
  · by_contra h
    have t := sub (core r 0 0 1 1 0 0) (core_dvd (Nat.zero_le _) (Nat.zero_le _) (by omega) (by omega) (Nat.zero_le _) (Nat.zero_le _))
    rw [core_sum hr rl] at t
    simp only [geom, Nat.zero_add, pow_one, core] at t
    omega
  intro hb
  have t := sub (core r 0 0 1 0 1 0) (core_dvd (Nat.zero_le _) (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega) (Nat.zero_le _))
  rw [core_sum hr rl] at t
  simp only [geom, Nat.zero_add, pow_one, core] at t
  omega

private theorem prime_bound {r e f a b c p q i j : ℕ} (hr : r = 433 ∨ r = 443 ∨ r = 449 ∨ r = 457 ∨ r = 461 ∨ r = 463 ∨ r = 467 ∨ r = 479 ∨ r = 487 ∨ r = 491 ∨ r = 499 ∨ r = 503 ∨ r = 509 ∨ r = 521 ∨ r = 523 ∨ r = 541 ∨ r = 547)
    (hrp : r.Prime) (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p)
    (hd : ∀ x ∈ (core r 0 e f a b c*p^(i+1)*q^(j+1)).properDivisors, x.Deficient) :
    1753 ≤ p := by
  have dv := core_dvd (r := r) (d' := 0) (Nat.zero_le _) (Nat.zero_le e) (Nat.zero_le f)
    (Nat.zero_le a) (Nat.zero_le b) (Nat.zero_le c)
  have h := mul_dvd_mul dv (pow_dvd_pow p (Nat.succ_le_succ (Nat.zero_le i)))
  have lower := Nat.le_of_dvd (Nat.mul_pos (core_pos (by omega) ..) (pow_pos hp.pos _)) h
  have hq' := one_lt_pow₀ hq.one_lt (by omega : j+1 ≠ 0)
  have t := sigma_lt hd (dvd_mul_of_dvd_left h _) (lower.trans_lt
    (lt_mul_of_one_lt_right (Nat.mul_pos (core_pos (by omega) ..) (pow_pos hp.pos _)) hq'))
  rw [((core_coprime hrp (by omega) hp hp₀ 0 0 0 0 0).pow_right 1).sum_divisors_mul, core_sum hrp (by omega), geom_eq hp] at t
  simp only [geom, Nat.zero_add, pow_one, core] at t
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem bounds {r p q k : ℕ} (hp : 1753 ≤ p) (hq : 1753 ≤ q) (rl : 421 ≤ r) (rp : r ≤ p) (pq : p ≤ q) (hk : 0 < k)
    (hs : base r*p*q*k < 10^21) : k ≤ 6500 ∧ q ≤ 20000000 ∧ r ≤ 20500 := by
  have high := (Nat.le_mul_of_pos_right (base r*p*q) hk).trans_lt hs
  have bp : 90000000000000 ≤ base r * p :=
    le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left (B*47) rl) hp)
  have low := Nat.mul_le_mul_right k (Nat.mul_le_mul bp hq)
  have ql := Nat.mul_le_mul_right q bp
  constructor
  · have ht := low.trans_lt hs; omega
  refine ⟨by have ht := ql.trans_lt high; omega, ?_⟩
  by_contra! hh
  have rr : 20500 ≤ r := by omega
  have hlow := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (B*47) rr) (rr.trans rp)) (rr.trans (rp.trans pq))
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

private theorem extra23 {r p q f b c i j : ℕ} (rl : 1753 ≤ r) (rp : r ≤ p) (pq : p ≤ q)
    (hf : 0 < f) (hb : 0 < b → 7847 ≤ r)
    (hk : factor r 0 f 0 b c * p^i * q^j ≤ 6500)
    (hs : base r * factor r 0 f 0 b c * (p^(i+1)*q^(j+1)) < 10^21) :
    (f = 1 ∨ f = 2) ∧ b = 0 ∧ c = 0 ∧ i = 0 ∧ j = 0 := by
  simp only [factor, pow_zero, one_mul, mul_one] at hk hs
  have rpos : 0 < r := by omega
  have ppos : 0 < p := by omega
  have qpos : 0 < q := by omega
  have hl : 23 ≤ 23^f := Nat.le_self_pow hf.ne' _
  have low : 23^f * 47^b * r^c * p^i ≤ 6500 := (Nat.le_mul_of_pos_right _ (pow_pos qpos j)).trans hk
  have low' : 23^f * 47^b * r^c ≤ 6500 := (Nat.le_mul_of_pos_right _ (pow_pos ppos i)).trans low
  have low'' : 23^f * 47^b ≤ 6500 := (Nat.le_mul_of_pos_right _ (pow_pos rpos c)).trans low'
  have bw := Nat.le_mul_of_pos_right (23^f) (pow_pos (by decide : 0 < 47) b)
  have rw := Nat.le_mul_of_pos_right (23^f * 47^b) (pow_pos rpos c)
  have pw := Nat.le_mul_of_pos_right (23^f * 47^b * r^c) (pow_pos ppos i)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hf' : f < 3 := by
      by_contra! hh
      exact absurd ((Nat.pow_le_pow_right (by decide : 0 < 23) hh).trans (bw.trans low'')) (by decide)
    omega
  · by_contra h
    have rr := hb (Nat.pos_of_ne_zero h)
    have x := Nat.mul_le_mul hl (Nat.le_self_pow h 47)
    have lp := (rr.trans rp).trans (Nat.le_self_pow (Nat.succ_ne_zero i) p)
    have lq := (rr.trans (rp.trans pq)).trans (Nat.le_self_pow (Nat.succ_ne_zero j) q)
    have lb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (B*47) rr) (x.trans rw)) (Nat.mul_le_mul lp lq)
    exact absurd (lb.trans_lt hs) (by decide)
  · by_contra h
    exact absurd ((Nat.mul_le_mul (hl.trans bw) (rl.trans (Nat.le_self_pow h r))).trans low') (by decide)
  · by_contra h
    exact absurd ((Nat.mul_le_mul ((hl.trans bw).trans rw) ((rl.trans rp).trans (Nat.le_self_pow h p))).trans low) (by decide)
  · by_contra h
    exact absurd ((Nat.mul_le_mul (((hl.trans bw).trans rw).trans pw)
      ((rl.trans (rp.trans pq)).trans (Nat.le_self_pow h q))).trans hk) (by decide)

private theorem large_noThirty {r p q f b c i j : ℕ} (hr : r.Prime) (hp : p.Prime) (hq : q.Prime)
    (rl : 1753 ≤ r) (rp : r ≤ p) (pq : p ≤ q) (hf : 0 < f) (hb : 0 < b → 7847 ≤ r)
    (hk : factor r 0 f 0 b c * p^i * q^j ≤ 6500)
    (hs : base r * factor r 0 f 0 b c * (p^(i+1)*q^(j+1)) < 10^21)
    (he : 6 * six r 0 f 0 b c * (geom p (i+1)*geom q (j+1)) =
      2*(base r * factor r 0 f 0 b c * (p^(i+1)*q^(j+1))) + 30) : False := by
  obtain ⟨h,rfl,rfl,rfl,rfl⟩ := extra23 rl rp pq hf hb hk hs
  rcases h with rfl|rfl
  · have e : 30 * (190267392*((1+r)*(1+p)*(1+q))) = 30 * (190375991*(r*p*q)+1) := by
      simp only [base, B, factor, six, geom, Nat.zero_add, pow_one, pow_zero] at he
      convert he using 1 <;> ring
    exact sieve rl rp pq (by convert hs using 1; unfold base B factor; ring)
      (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 30) e)
  · have er := hr.odd_of_ne_two (by omega)
    have ep := hp.odd_of_ne_two (by omega)
    have eq := hq.odd_of_ne_two (by omega)
    obtain ⟨t, ht⟩ : 8 ∣ (1+r)*(1+p)*(1+q) := by
      have even : ∀ x : ℕ, Odd x → 2 ∣ 1+x := by intro x h; obtain ⟨k,hk⟩ := h; exact ⟨k+1,by omega⟩
      exact mul_dvd_mul (mul_dvd_mul (even _ er) (even _ ep)) (even _ eq)
    have e : 30 * (4378647793*(r*p*q)+1) = 30 * (4376494080 * 8 * t) := by
      rw [mul_assoc 4376494080, ← ht]
      simp only [base, B, factor, six, geom, Nat.zero_add, pow_one, pow_zero] at he
      convert he.symm using 1 <;> ring
    exact ruled (r := 28534205423) (by decide)
      (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 30) e) (by convert hs using 1; unfold base B factor; ring)

private theorem lower {r e f a b c p q i j z : ℕ} (hr : r.Prime) (hp₁ : p.Prime) (hq : q.Prime) (rp : r ≤ p)
    (path : (r = 433 ∨ r = 443 ∨ r = 449 ∨ r = 457 ∨ r = 461 ∨ r = 463 ∨ r = 467 ∨ r = 479 ∨ r = 487 ∨ r = 491 ∨ r = 499 ∨ r = 503 ∨ r = 509 ∨ r = 521 ∨ r = 523 ∨ r = 541 ∨ r = 547) ∨ (e = 0 ∧ 0 < f ∧ 1753 ≤ r ∧ a = 0 ∧ (0 < b → 7847 ≤ r)))
    (hk : factor r e f a b c * p^i * q^j ≤ 6500)
    (hp : 1753 ≤ p) (hcp : p ≤ q) (hfac : factor r e f a b c ≤ 6500)
    (hs : base r * factor r e f a b c * (p^(i+1)*q^(j+1)) < 10^21)
    (hz : 0 < z)
    (he : 6 * six r e f a b c * (geom p (i+1)*geom q (j+1)) =
      2*(base r * factor r e f a b c * (p^(i+1)*q^(j+1))) + z) :
    z = 6 ∨ z = 12 ∨ z = 18 ∨ z = 24 ∨ 31 ≤ z := by
  let t := p^(i+1)*q^(j+1)
  let y := geom p (i+1)*geom q (j+1)
  have hbase : 2*base r = 30*num r := by unfold base B num; ring
  have he' : 6 * (six r e f a b c * y) = 30 * (num r * factor r e f a b c * t) + z := by
    simpa only [← mul_assoc, t, y, hbase] using he
  by_contra! hz'
  have z30 : z = 30 := by omega
  have claim : six r e f a b c * y = 5*(num r * factor r e f a b c * t + 1) := by omega
  rcases path with hsml | ⟨rfl,hf,rl,rfl,hb⟩
  case inr =>
    subst z
    exact large_noThirty hr hp₁ hq rl rp hcp hf hb hk hs he
  obtain ⟨w, hw⟩ := reduce5 claim
  obtain ⟨h6, rfl, rfl, rfl, rfl, rfl⟩ := larger hsml hfac hw hs
  rw [show factor r 0 0 0 0 0 = 1 by simp [factor], mul_one] at hs claim
  have key : six r 0 0 0 0 0 = 5 * coeff r := by
    rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [key, mul_assoc] at claim
  exact noThirty h6 hp hcp hs (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) claim.symm)

private theorem not_weird {r e f a b c p q i j : ℕ} (hr : r.Prime) (rl : 421 ≤ r)
    (path : (r = 433 ∨ r = 443 ∨ r = 449 ∨ r = 457 ∨ r = 461 ∨ r = 463 ∨ r = 467 ∨ r = 479 ∨ r = 487 ∨ r = 491 ∨ r = 499 ∨ r = 503 ∨ r = 509 ∨ r = 521 ∨ r = 523 ∨ r = 541 ∨ r = 547) ∨ (e = 0 ∧ 0 < f ∧ 1753 ≤ r ∧ a = 0 ∧ (0 < b → 7847 ≤ r)))
    (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p)
    (hlt : p < q) (hs : core r 0 e f a b c*p^(i+1)*q^(j+1) < 10^21)
    (hw : (core r 0 e f a b c*p^(i+1)*q^(j+1)).Weird)
    (hd : ∀ d ∈ (core r 0 e f a b c*p^(i+1)*q^(j+1)).properDivisors, d.Deficient) : False := by
  have hl : 1753 ≤ p := by
    rcases path with h|h
    · exact prime_bound h hr hp hq hp₀ hd
    · exact h.2.2.1.trans (by omega)
  have ql : 1753 ≤ q := hl.trans hlt.le
  let k := factor r e f a b c * p^i * q^j
  let n := core r 0 e f a b c*p^(i+1)*q^(j+1)
  have nk : n = base r*p*q*k := by unfold n k; rw [core_split, pow_succ, pow_succ q]; ring
  have kp : 0 < k := by
    have hp' := hp.pos
    have hq' := hq.pos
    have : 0 < r := by omega
    unfold k factor
    positivity
  obtain ⟨ku, qu, ru⟩ := bounds hl ql rl (by omega) hlt.le kp (nk ▸ (show n < 10^21 from hs))
  have hfac : factor r e f a b c ≤ 6500 := by
    have d : factor r e f a b c ∣ k := dvd_mul_of_dvd_left (dvd_mul_right ..) _
    exact (Nat.le_of_dvd kp d).trans ku
  have cp := (core_coprime hr rl hp hp₀ e f a b c).pow_right (i+1)
  have cq := Nat.coprime_mul_iff_left.mpr ⟨core_coprime hr rl hq (hp₀.trans hlt.le) e f a b c,
    ((Nat.coprime_primes hp hq).mpr hlt.ne).pow_left (i+1)⟩
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_lt hw.1
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
    omega
  have hi : z+1 ≤ 2*base r*p*k := by
    have u := upper (Nat.mul_pos (core_pos (r := r) (by omega) ..) (pow_pos hp.pos _)) hq cq hd excess
    rw [core_split] at u
    unfold k
    convert u using 1
    ring
  have lo : z+1 = 6 ∨ z+1 = 12 ∨ z+1 = 18 ∨ z+1 = 24 ∨ 31 ≤ z+1 := by
    unfold n at excess
    rw [(cq.pow_right (j+1)).sum_divisors_mul, cp.sum_divisors_mul, calc_sum hr rl,
      geom_eq hp, geom_eq hq, mul_assoc (6 * _), core_split, mul_assoc (base r * _)] at excess
    rw [core_split, mul_assoc (base r * _)] at hs
    exact lower hr hp hq (by omega) path ku hl hlt.le hfac hs (Nat.succ_pos _) excess
  have ck : k.Coprime 195 := by
    have cp' := (coprime_B hp (by omega)).coprime_dvd_left (by decide : 195 ∣ B)
    have cq' := (coprime_B hq (by omega)).coprime_dvd_left (by decide : 195 ∣ B)
    have cr : Nat.Coprime 195 r := (coprime_B hr (by omega)).coprime_dvd_left (by decide : 195 ∣ B)
    apply Nat.Coprime.symm
    unfold k factor
    exact (((((((show Nat.Coprime 195 19 by decide).pow_right e).mul_right
      ((show Nat.Coprime 195 23 by decide).pow_right f)).mul_right
      ((show Nat.Coprime 195 31 by decide).pow_right a)).mul_right
      ((show Nat.Coprime 195 47 by decide).pow_right b)).mul_right (cr.pow_right c)).mul_right
      (cp'.pow_right i)).mul_right (cq'.pow_right j)
  have odd : Odd n := by
    rw [nk]
    have rOdd : Odd r := hr.odd_of_ne_two (by omega)
    have hpOdd := hp.odd_of_ne_two (by omega)
    have hqOdd := hq.odd_of_ne_two (by omega)
    have ko : Odd k := by
      unfold k factor
      repeat' first | apply Odd.mul | apply Odd.pow
      all_goals first | assumption | decide
    have mo : Odd (base r) := Odd.mul (by decide : Odd (B*47)) rOdd
    exact (((mo.mul hpOdd).mul hqOdd).mul ko)
  have four : 4 ∣ ∑ x ∈ n.divisors, x := by
    unfold n
    rw [(cq.pow_right (j+1)).sum_divisors_mul, cp.sum_divisors_mul, core_sum hr (by omega)]
    simp only [mul_assoc]
    exact dvd_mul_of_dvd_left (by decide : 4 ∣ 24) _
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
  refine ⟨Nat.mul_pos (Nat.mul_pos (core_pos (r := r) (by omega) ..) (pow_pos hp.pos _)) (pow_pos hq.pos _),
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
  [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(23,1,false),(31,1,false),(47,1,false)]

private abbrev frozen : List (ℕ × ℕ × Bool) :=
  [(3,1,true),(5,1,true),(13,1,true),(19,1,true),(23,1,false),(31,1,false),(47,1,false)]

private abbrev tail : List (ℕ × ℕ × Bool) :=
  [(3,1,true),(5,1,true),(13,1,true),(19,1,true),(23,1,true),(31,1,false),(47,1,false)]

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

private theorem push {ss : List (ℕ × ℕ × Bool)} {xs ys : List (ℕ × ℕ)} {r h : ℕ}
    (hr : r.Prime) (hh : 0 < h) (hx : List.Forall₂ Fits ss xs) (hy : after ys (r+2))
    (hl : ys.length = 2) (H : closes (ss ++ [(r,1,false)]) (r+2) 2) :
    excludes (xs ++ (r,h) :: ys) := by
  have hk : Fits (r,1,false) (r,h) := ⟨hr, rfl, hh, by simp⟩
  have ht : List.Forall₂ Fits [(r,1,false)] [(r,h)] := .cons hk .nil
  have hxt : List.Forall₂ Fits (ss ++ [(r,1,false)]) (xs ++ [(r,h)]) := by
    clear H
    induction hx with
    | nil => exact ht
    | cons h _ ih => exact .cons h ih
  have hd := H (xs ++ [(r,h)]) ys ⟨hxt, hy, hl⟩
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using hd

private theorem cases47 {r : ℕ} (hr : r.Prime) (hl : 420 ≤ r) (hu : r < 549) :
    r = 421 ∨ r = 431 ∨ r = 439 ∨ (r = 433 ∨ r = 443 ∨ r = 449 ∨ r = 457 ∨ r = 461 ∨ r = 463 ∨ r = 467 ∨ r = 479 ∨ r = 487 ∨ r = 491 ∨ r = 499 ∨ r = 503 ∨ r = 509 ∨ r = 521 ∨ r = 523 ∨ r = 541 ∨ r = 547) := by
  have h : ∀ r ∈ Finset.Ico 420 549, Nat.Prime r → r = 421 ∨ r = 431 ∨ r = 439 ∨
      (r = 433 ∨ r = 443 ∨ r = 449 ∨ r = 457 ∨ r = 461 ∨ r = 463 ∨ r = 467 ∨ r = 479 ∨ r = 487 ∨ r = 491 ∨ r = 499 ∨ r = 503 ∨ r = 509 ∨ r = 521 ∨ r = 523 ∨ r = 541 ∨ r = 547) := by decide +kernel
  exact h r (Finset.mem_Ico.mpr ⟨hl,hu⟩) hr

private def primePrefix (f a b : ℕ) : List (ℕ × ℕ) :=
  [(3,1),(5,1),(13,1),(19,1),(23,f+1),(31,a+1),(47,b+1)]

private theorem fits_frozen (f a b : ℕ) : List.Forall₂ Fits frozen (primePrefix f a b) := by
  repeat' first | apply List.Forall₂.cons | apply List.Forall₂.nil
  all_goals (simp [Fits]; decide)

private theorem fits_tail (a b : ℕ) : List.Forall₂ Fits tail (primePrefix 0 a b) := by
  repeat' first | apply List.Forall₂.cons | apply List.Forall₂.nil
  all_goals (simp [Fits]; decide)

end OMA.Bridge47

open OMA.Bridge47

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
  change (
    closes (frozen ++ [(421,1,false)]) 423 2 ∧
    closes (frozen ++ [(431,1,false)]) 433 2 ∧
    closes (frozen ++ [(439,1,false)]) 441 2 ∧
    closes tail 549 3) → closes slots 49 3
  intro h xs ys ht
  obtain ⟨h421,h431,h439,h549⟩ := h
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
  have clearCase : excludes ([(3,1),(5,1),(13,d+1),(19,e+1),(23,f+1),(31,a+1),(47,b+1)] ++
      [(r,c+1),(p,i+1),(q,j+1)]) → False := fun exc => exc hpw hs hw hd
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, pow_one, mul_one, ← mul_assoc] at hs hw hd
  obtain ⟨rl,rfl,rfl,hf⟩ := freeze hr lo hp hq (d := d) (e := e) (f := f) (a := a) (b := b)
    (c := c) (i := i) (j := j) hd
  by_cases hu : 549 ≤ r
  · by_cases h : f = 0
    · subst f
      exact clearCase (h549 (primePrefix 0 a b) _ ⟨fits_tail a b, ⟨hu,h₂,hr,ho,hh,hy₀⟩, hl⟩)
    have hf' : 0 < f := Nat.pos_of_ne_zero h
    exact not_weird hr (by omega) (Or.inr ⟨rfl,hf',hf hf'⟩) hp hq hp₀ (by omega)
      (e := 0) (f := f) (a := a) (b := b) (c := c) (i := i) (j := j) hs hw hd
  rcases cases47 hr rl (by omega) with rfl|rfl|rfl|hrem
  · exact clearCase (push hr hh (fits_frozen f a b) hy₀ hlen h421)
  · exact clearCase (push hr hh (fits_frozen f a b) hy₀ hlen h431)
  · exact clearCase (push hr hh (fits_frozen f a b) hy₀ hlen h439)
  exact not_weird hr (by omega) (Or.inl hrem) hp hq hp₀ (by omega)
    (e := 0) (f := f) (a := a) (b := b) (c := c) (i := i) (j := j) hs hw hd

