import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1
import Mathlib.Tactic

/-
The missing primes above the prefix 3, 5, 13, 19, 23, 31, 67

The interval and divisor-sum lemmas adapt @para1lel's sibling H2 proof
for 131, 139, 149, 157. See also Fang, arXiv:2207.12906.

Here the skipped primes are 137, 151, 181, 191, 193, 197, 199, 211, 223.
The base times the two larger primes supplies a dense interval of sums.
Extra powers are handled by taking a residue off their multiples. Small
modular certificates for the product and divisor sum of the two remaining
prime powers exclude excess 30.

-/
namespace OMA.Bridge67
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
private def base (r : ℕ) := B * 67 * r

private theorem small_cover : Covers B.properDivisors 2400000 := by
  exact cover_checked (P := [3,5,13,19,23,31]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prefix_cover {r : ℕ} (hr : r = 137 ∨ r = 151 ∨ r = 181 ∨ r = 191 ∨ r = 193 ∨ r = 197 ∨ r = 199 ∨ r = 211 ∨ r = 223) :
    Covers (base r).properDivisors 20000000000 := by
  apply cover_checked (P := [3,5,13,19,23,31,67,r])
  all_goals rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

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

private theorem coprime_B {p : ℕ} (hp : p.Prime) (hl : 67 ≤ p) : B.Coprime p := by
  rw [show B = 3*5*13*19*23*31 from by decide]
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide) d; omega)).symm

private theorem coprime_base {r p : ℕ} (hr : r = 137 ∨ r = 151 ∨ r = 181 ∨ r = 191 ∨ r = 193 ∨ r = 197 ∨ r = 199 ∨ r = 211 ∨ r = 223)
    (hp : p.Prime) (hl : r + 2 ≤ p) : (base r).Coprime p := by
  unfold base
  exact ((coprime_B hp (by omega)).mul_left (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide : 0 < 67) d; omega)).symm).mul_left
      (hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd (by omega : 0 < r) d; omega)).symm

private theorem blocks {r p q : ℕ} (hr : r = 137 ∨ r = 151 ∨ r = 181 ∨ r = 191 ∨ r = 193 ∨ r = 197 ∨ r = 199 ∨ r = 211 ∨ r = 223)
    (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p) (hlt : p < q) (hu : q ≤ 300000000) :
    Covers (base r*p*q).properDivisors (2*base r*p + 31) := by
  let M := base r
  have hm : M ≤ 39999999000 := by unfold M; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have mp : 0 < M := by unfold M; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hcov := prefix_cover hr
  have cp := coprime_base hr hp hp₀
  have cq := Nat.coprime_mul_iff_left.mpr
    ⟨coprime_base hr hq (hp₀.trans hlt.le), (Nat.coprime_primes hp hq).mpr hlt.ne⟩
  have base_dvd : ∀ d ∈ M.properDivisors, d ∣ M := fun _ h => (Nat.mem_properDivisors.mp h).1
  have bound := Nat.mul_le_mul_right p hm
  have h1 := hcov.scale hcov (by decide) hp.pos (by omega) (scaled_disjoint base_dvd hp cp)
  have left := extend_scaled (p := p) base_dvd (dvd_refl M)
  have h2 := h1.scale hcov (by decide) hq.pos (by omega) (scaled_disjoint left hq cq)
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
private theorem residue {k z : ℕ} (hk : k.Coprime 195) (hne : k ≠ 1) (hu : k ≤ 2200000)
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

private theorem lift_blocks {k r p q : ℕ} (hr : r = 137 ∨ r = 151 ∨ r = 181 ∨ r = 191 ∨ r = 193 ∨ r = 197 ∨ r = 199 ∨ r = 211 ∨ r = 223) (kp : 0 < k)
    (ku : k ≤ 2200000) (ck : k.Coprime 195) (hp : p.Prime) (hq : q.Prime)
    (hp₀ : r+2 ≤ p) (hlt : p < q) (hu : q ≤ 300000000)
    (z : ℕ) (lo : 31 ≤ z) (hi : z ≤ 2*base r*p*k) :
    ∃ T ⊆ (base r*p*q*k).properDivisors, ∑ x ∈ T, x = z := by
  have block := blocks hr hp hq hp₀ hlt hu
  by_cases hone : k = 1
  · subst k
    rw [mul_one] at hi ⊢
    exact block z lo (by omega)
  have hm : B ∣ base r*p*q*k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _) _
  have mlt : B < base r*p*q*k := by
    have h : B < base r := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact h.trans_le ((Nat.le_mul_of_pos_right _ hp.pos).trans
      ((Nat.le_mul_of_pos_right _ hq.pos).trans (Nat.le_mul_of_pos_right _ kp)))
  have sub : B.divisors ⊆ (base r*p*q*k).properDivisors := by
    intro d hd
    have hd' := (Nat.mem_divisors.mp hd).1
    exact Nat.mem_properDivisors.mpr ⟨hd'.trans hm, (Nat.le_of_dvd (by decide) hd').trans_lt mlt⟩
  by_cases hsmall : z + 31 ≤ 20000000000
  · have sub' : (base r).properDivisors ⊆ (base r*p*q*k).properDivisors := by
      have pos : 0 < base r := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have dt : base r ∣ base r*p*q*k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
      have hn := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos pos hp.pos) hq.pos) kp
      intro d hd
      obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp hd
      exact Nat.mem_properDivisors.mpr ⟨dvd.trans dt, lt.trans_le (Nat.le_of_dvd hn dt)⟩
    exact ((prefix_cover hr).mono sub') z lo hsmall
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

private def factor (r e f a b c : ℕ) := 19^e * 23^f * 31^a * 67^b * r^c
private def six (r e f a b c : ℕ) := 56 * geom 19 (e+1) * geom 23 (f+1) * geom 31 (a+1) * geom 67 (b+1) * geom r (c+1)
private def coeff (r : ℕ) := 224 * 24 * 32 * 68 * (1+r)
private def reduced (n : ℕ) := if 5 ∣ n then n/5 else n
private def num (r : ℕ) := 176111 * 67 * r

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

private def residue137 : ℕ → ℕ
  | 137 => 91157821003
  | 614993 => 528876899547187
  | 4247 => 4224040166485
  | 3151 => 772474759149
  | 97681 => 75693615421427
  | 72473 => 105707506161307
  | 1666879 => 244698485640221
  | 2603 => 8528858892265
  | 80693 => 37609849605367
  | 59869 => 314736949330943
  | 1855939 => 12104114586657473
  | 1376987 => 1590247337504857
  | 49457 => 31183817117587
  | 1533167 => 1936558461221389
  | 1137511 => 545574063521253
  | 939683 => 2193361000940161
  | _ => 0

private def residue151 : ℕ → ℕ
  | 151 => 170072747275
  | 677839 => 1023529259714803
  | 4681 => 2113492391317
  | 3473 => 1612606734125
  | 107663 => 29782708787891
  | 79879 => 16828529402203
  | 1837217 => 1308158582280029
  | 2869 => 17529113447977
  | 88939 => 730160724145591
  | 65987 => 42090514103231
  | 2045597 => 17383927226315393
  | 1517701 => 2532868894085785
  | 54511 => 5059731519571
  | 1689841 => 1284633525422413
  | 1253753 => 1262058867036965
  | _ => 0

private def residue181 : ℕ → ℕ
  | 181 => 126714129235
  | 812509 => 467606180997883
  | 5611 => 8111294595661
  | 4163 => 2074096691237
  | 129053 => 160580657789243
  | 95749 => 135899955999523
  | 3439 => 21374588538817
  | 106609 => 485537214898975
  | 79097 => 601470860136935
  | 1819231 => 867680423592625
  | 1241479 => 3069218715523225
  | _ => 0

private def residue191 : ℕ → ℕ
  | 36481 => 70787634391685
  | 4489 => 639502230173
  | 300763 => 264249041851295
  | 31 => 28281641051
  | 1130911 => 2050132375285979
  | 139159 => 145222925489603
  | 29791 => 49250020094747
  | 23 => 44617833283
  | 839063 => 1267364478586819
  | 103247 => 12030865428331
  | 713 => 96180170845
  | 685193 => 1035504943817629
  | 529 => 949378231733
  | 16399 => 508227667883
  | 12167 => 4920954762259
  | 377177 => 408697529810317
  | 19 => 19468194695
  | 693139 => 860865255321095
  | 85291 => 11578058410127
  | 589 => 197742649241
  | 566029 => 606661884752345
  | 437 => 1787136556561
  | 1961693 => 404222787472969
  | 13547 => 69462482748367
  | 10051 => 11258583229463
  | 311581 => 600395680906505
  | 231173 => 1572775550254081
  | 361 => 742900798781
  | 1620529 => 1621469726227733
  | 11191 => 16636985036579
  | 8303 => 1655494178251
  | 257393 => 502409646712021
  | 190969 => 403068957389933
  | 6859 => 53247694528367
  | 212629 => 993408026146481
  | 157757 => 213751684438633
  | 130321 => 133380781909685
  | _ => 0

private def residue193 : ℕ → ℕ
  | 193 => 237587449915
  | 37249 => 50756294102011
  | 4489 => 8538267429091
  | 866377 => 370398309625507
  | 300763 => 398265727613665
  | 31 => 37471942693
  | 5983 => 3443784277093
  | 1154719 => 1618916228540581
  | 139159 => 116862504259261
  | 29791 => 42510728830309
  | 23 => 28792777021
  | 4439 => 8993600895869
  | 856727 => 1014811463744957
  | 103247 => 224824016220437
  | 713 => 524321436707
  | 137609 => 53927354385635
  | 685193 => 1416864666203363
  | 529 => 917631189451
  | 102097 => 109165495949707
  | 16399 => 18665826040021
  | 12167 => 15333789132909
  | 377177 => 787542578193395
  | 19 => 34565756665
  | 3667 => 22299389430841
  | 707731 => 166850881851769
  | 85291 => 128626506264049
  | 589 => 2069279940583
  | 113677 => 754008871842727
  | 566029 => 495763399921063
  | 437 => 2844539181935
  | 84341 => 437376304594991
  | 1961693 => 1025756126056247
  | 13547 => 31648516271345
  | 10051 => 13051267227241
  | 1939843 => 1933794505842601
  | 311581 => 225421051980919
  | 231173 => 2047990627648895
  | 361 => 667095443011
  | 69673 => 30422666945539
  | 1620529 => 1094934603252331
  | 11191 => 14281689290077
  | 2159863 => 171850421524381
  | 8303 => 7489833015989
  | 1602479 => 1339040567100149
  | 257393 => 277030336959659
  | 190969 => 315720911392531
  | 6859 => 34119085811473
  | 1323787 => 2910146285103697
  | 212629 => 2396713145817295
  | 157757 => 332475478756119
  | 130321 => 205568832850123
  | _ => 0

private def residue197 : ℕ → ℕ
  | 38809 => 22996042719959
  | 4489 => 1339908190919
  | 300763 => 449987011874093
  | 31 => 39405097121
  | 1203079 => 599818563360329
  | 139159 => 244650840545369
  | 29791 => 61987895100641
  | 23 => 27045138649
  | 892607 => 960838044969793
  | 103247 => 29468154159313
  | 713 => 303930114823
  | 685193 => 1417229916388807
  | 529 => 662894263439
  | 16399 => 1043564172689
  | 12167 => 26699820882505
  | 377177 => 126296624092567
  | 19 => 13411464293
  | 737371 => 1251435894133421
  | 85291 => 88113990639869
  | 589 => 446568949499
  | 566029 => 146320372192187
  | 437 => 166449096931
  | 1961693 => 3428909376106507
  | 13547 => 79358077450621
  | 10051 => 1976445909269
  | 311581 => 646853780602955
  | 231173 => 1689935430899635
  | 361 => 43403901095
  | 1620529 => 2073590683147439
  | 11191 => 16734624048761
  | 8303 => 8802873021937
  | 257393 => 596572916553199
  | 190969 => 369875280926519
  | 6859 => 13274393968541
  | 212629 => 2357427740424899
  | 157757 => 953996369142379
  | 130321 => 253775967999887
  | _ => 0

private def residue199 : ℕ → ℕ
  | 199 => 27936122155
  | 39601 => 5162311605373
  | 4489 => 5618167477957
  | 893311 => 392579395835923
  | 300763 => 409813114691671
  | 31 => 3839146483
  | 6169 => 1672270525813
  | 1227631 => 346779287642083
  | 139159 => 204646762683547
  | 29791 => 57381898279603
  | 23 => 36008308251
  | 4577 => 417048595469
  | 910823 => 1230075112435851
  | 103247 => 225282630864259
  | 713 => 1131676569221
  | 141887 => 304425541699667
  | 685193 => 958329939691461
  | 529 => 705333780637
  | 105271 => 64261530515323
  | 16399 => 19375356581827
  | 12167 => 9744984621419
  | 377177 => 829529139645749
  | 19 => 35214547327
  | 3781 => 3566979242377
  | 752419 => 786613548081967
  | 85291 => 86132290812103
  | 589 => 925110842017
  | 117211 => 945869695383127
  | 566029 => 747384364621537
  | 437 => 502540421849
  | 86963 => 320314567060319
  | 1961693 => 3543902819338961
  | 13547 => 3061917217799
  | 10051 => 17106793403023
  | 2000149 => 2418456985561081
  | 311581 => 355836239110033
  | 231173 => 478076984439881
  | 361 => 707247253093
  | 71839 => 8850329586547
  | 1620529 => 1685465429328637
  | 11191 => 20469093988603
  | 8303 => 10077516414691
  | 1652297 => 2482787144772869
  | 257393 => 254709815939261
  | 190969 => 96873609546517
  | 6859 => 15736748326567
  | 1364941 => 11535781603914529
  | 212629 => 192639857504377
  | 157757 => 174228476944369
  | 130321 => 70740447027613
  | _ => 0

private def residue211 : ℕ → ℕ
  | 44521 => 48372032781073
  | 4489 => 9219839521393
  | 300763 => 699795058942267
  | 31 => 41366863207
  | 1380151 => 2388175008816847
  | 139159 => 78064631610223
  | 29791 => 66122018130727
  | 23 => 46566483695
  | 1023983 => 46109170970391
  | 103247 => 212676838256311
  | 713 => 350758081841
  | 685193 => 1320605131617649
  | 529 => 530523553513
  | 16399 => 24736446349303
  | 12167 => 2083683244287
  | 377177 => 57055966279457
  | 19 => 151670991811
  | 845899 => 6503964425790667
  | 85291 => 143280309615595
  | 589 => 6547650232285
  | 566029 => 306128260515613
  | 437 => 182904467765
  | 1961693 => 4184587539297101
  | 13547 => 14321030030507
  | 10051 => 2587557084307
  | 311581 => 236797182694669
  | 231173 => 400676586834149
  | 361 => 85319941009
  | 1620529 => 3094147167469513
  | 11191 => 19952679341647
  | 8303 => 2695377633943
  | 257393 => 346931907138185
  | 190969 => 265853950353793
  | 6859 => 59907352064587
  | 212629 => 140268018398293
  | 157757 => 485904908364781
  | 130321 => 244922043644905
  | _ => 0

private def residue223 : ℕ → ℕ
  | 223 => 229894364155
  | 49729 => 28606498749541
  | 4489 => 886908756541
  | 1001047 => 1900779111789667
  | 300763 => 528820058254207
  | 31 => 1146984379
  | 6913 => 11129086965925
  | 1541599 => 197310429340411
  | 139159 => 181920333472291
  | 29791 => 62257258318459
  | 23 => 7542691747
  | 5129 => 3788215008701
  | 1143767 => 1132267503360227
  | 103247 => 177374500286667
  | 713 => 1413470222333
  | 158999 => 223767660133667
  | 685193 => 1122224560390973
  | 529 => 631647645781
  | 117967 => 238931457601867
  | 16399 => 15757860204811
  | 12167 => 21178602670707
  | 377177 => 637701377436461
  | 19 => 21951006823
  | 4237 => 45492144447865
  | 944851 => 2308372091310247
  | 85291 => 52991688130159
  | 589 => 6768382725817
  | 131347 => 647900036971111
  | 566029 => 805706516310265
  | 437 => 5211193302065
  | 97451 => 389078430965999
  | 1961693 => 256890828198761
  | 13547 => 146610462419375
  | 10051 => 13727617067767
  | 311581 => 393800767789609
  | 231173 => 908538972575777
  | 361 => 532991338717
  | 80503 => 112922749968835
  | 1620529 => 87315278212021
  | 11191 => 4877718226819
  | 8303 => 21132553151275
  | 1851569 => 1135028204538677
  | 257393 => 196556563958645
  | 190969 => 346195670035981
  | 6859 => 11834949792079
  | 1529557 => 19694273894854033
  | 212629 => 1542345039767761
  | 157757 => 1591746148000649
  | 130321 => 262098064197973
  | _ => 0

private def witness : ℕ → ℕ → ℕ
  | 137 => residue137
  | 151 => residue151
  | 181 => residue181
  | 191 => residue191
  | 193 => residue193
  | 197 => residue197
  | 199 => residue199
  | 211 => residue211
  | 223 => residue223
  | _ => fun _ => 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem larger {r e f a b c t y : ℕ} (hr : r = 137 ∨ r = 151 ∨ r = 181 ∨ r = 191 ∨ r = 193 ∨ r = 197 ∨ r = 199 ∨ r = 211 ∨ r = 223)
    (hm : factor r e f a b c ≤ 2200000)
    (he : num r * factor r e f a b c * t + 1 = reduced (six r e f a b c) * y)
    (hl : base r * factor r e f a b c * t < 10^21) :
    (r = 191 ∨ r = 193 ∨ r = 197 ∨ r = 199 ∨ r = 211 ∨ r = 223) ∧ e = 0 ∧ f = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  have pos : 0 < r := by omega
  have fp : 0 < factor r e f a b c := by unfold factor; positivity
  have low : ∀ n : ℕ, n ∣ factor r e f a b c → n ≤ 2200000 := fun _ h => (Nat.le_of_dvd fp h).trans hm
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
    have hh := low (67^4) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 67 h) _) _)
    exact absurd hh (by decide)
  have hc : c < 3 := by
    by_contra! h
    have hh := low (r^3) (dvd_mul_of_dvd_right (pow_dvd_pow r h) _)
    have := Nat.pow_le_pow_left (by omega : 137 ≤ r) 3
    omega
  have tab : ∀ e ∈ range 5, ∀ f ∈ range 5, ∀ a ∈ range 5, ∀ b ∈ range 4, ∀ c ∈ range 3,
      factor r e f a b c ≤ 2200000 →
      ((r = 191 ∨ r = 193 ∨ r = 197 ∨ r = 199 ∨ r = 211 ∨ r = 223) ∧ e = 0 ∧ f = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
      rulesOut (reduced (six r e f a b c)) (num r * factor r e f a b c) (witness r (factor r e f a b c)) := by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  refine (tab e (mem_range.mpr he') f (mem_range.mpr hf) a (mem_range.mpr ha)
    b (mem_range.mpr hb) c (mem_range.mpr hc) hm).resolve_right ?_
  intro bad
  have hbase : 15*num r = base r := by unfold num base B; ring
  exact ruled bad he (by rw [← mul_assoc, hbase]; exact hl)

-- For the squarefree prefix, solve for the product and divisor sum of
-- the last two prime powers. At most fourteen pairs of values remain.
private def impossible (m t y i j : ℕ) : Bool :=
  (List.range m).all fun x => (List.range m).all fun z =>
    decide (x^(i+1)*z^(j+1) % m = t % m → geom x (i+1)*geom z (j+1) % m ≠ y % m)

private def moduli : ℕ → ℕ → ℕ → List ℕ
  | 191, 0, 0 => [2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4]
  | 191, 1, 0 => [2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5]
  | 191, 2, 0 => [2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4]
  | 191, 1, 1 => [3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2]
  | 193, 0, 0 => [4, 2, 5, 2, 3, 2, 8, 2, 4, 2, 3, 2, 4, 2]
  | 193, 1, 0 => [4, 2, 3, 2, 4, 2, 9, 2, 3, 2, 8, 2, 4, 2]
  | 193, 2, 0 => [4, 2, 3, 2, 4, 2, 8, 2, 3, 2, 13, 2, 4, 2]
  | 193, 1, 1 => [2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3]
  | 197, 0, 0 => [3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2]
  | 197, 1, 0 => [3, 2, 4, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2]
  | 197, 2, 0 => [3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2]
  | 197, 1, 1 => [2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3]
  | 199, 0, 0 => [4, 2, 5, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2]
  | 199, 1, 0 => [13, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 9, 2]
  | 199, 2, 0 => [4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 7, 2, 4, 2]
  | 199, 1, 1 => [2, 3, 2, 5, 2, 5, 2, 3, 2, 5, 2, 5, 2, 3]
  | 211, 0, 0 => [2, 4, 2, 3, 2, 4, 2, 11, 2, 3, 2, 5, 2, 4]
  | 211, 1, 0 => [2, 3, 2, 4, 2, 5, 2, 3, 2, 5, 2, 4, 2, 3]
  | 211, 2, 0 => [2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 7, 2, 3]
  | 211, 1, 1 => [3, 2, 7, 2, 9, 2, 3, 2, 5, 2, 17, 2, 3, 2]
  | 223, 0, 0 => [2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3]
  | 223, 1, 0 => [2, 7, 2, 4, 2, 3, 2, 4, 2, 9, 2, 3, 2, 5]
  | 223, 2, 0 => [2, 4, 2, 7, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4]
  | 223, 1, 1 => [5, 2, 5, 2, 3, 2, 5, 2, 7, 2, 3, 2, 5, 2]
  | _, _, _ => []

private def t₀ : ℕ → ℕ
  | 191 => 2105045765
  | 193 => 1446802555
  | 197 => 1768727423
  | 199 => 1227531373
  | 211 => 1213382521
  | 223 => 2392186789
  | _ => 0

private def y₀ : ℕ → ℕ
  | 191 => 2112208643
  | 193 => 1451803974
  | 197 => 1775027476
  | 199 => 1231966266
  | 211 => 1218112679
  | 223 => 2402122035
  | _ => 0

private def tailProduct (r j : ℕ) := t₀ r + coeff r * j
private def tailSum (r j : ℕ) := y₀ r + num r * j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem table {r : ℕ} (hr : r = 191 ∨ r = 193 ∨ r = 197 ∨ r = 199 ∨ r = 211 ∨ r = 223) :
    ∀ w ∈ range 14, ∀ i ∈ range 3, ∀ j ∈ range 2, j ≤ i → i+j ≤ 2 →
      let m := (moduli r i j).getD w 0
      0 < m ∧ impossible m (tailProduct r w) (tailSum r w) i j = true := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem geom_mod {x y m : ℕ} (h : x ≡ y [MOD m]) (a : ℕ) : geom x a ≡ geom y a [MOD m] := by
  induction a with
  | zero => exact Nat.ModEq.refl _
  | succ a ih => rw [geom, geom]; exact ih.add (h.pow _)

private theorem obstruct {r w i j : ℕ} (hr : r = 191 ∨ r = 193 ∨ r = 197 ∨ r = 199 ∨ r = 211 ∨ r = 223) (hw : w < 14) (p q : ℕ)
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

private theorem residueClass {r t y : ℕ} (hr : r = 191 ∨ r = 193 ∨ r = 197 ∨ r = 199 ∨ r = 211 ∨ r = 223)
    (hs : base r * t < 10^21) (he : num r * t + 1 = coeff r * y) :
    ∃ j < 14, tailProduct r j = t ∧ tailSum r j = y := by
  have data : t₀ r < coeff r ∧ Nat.gcd (coeff r) (num r) = 1 ∧
      num r * t₀ r + 1 = coeff r * y₀ r ∧ 10^21 ≤ base r * tailProduct r 14 := by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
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
    have tl : tailProduct r 14 ≤ t := (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _).trans tr.le
    exact (not_le_of_gt hs) (max_bound.trans (Nat.mul_le_mul_left _ tl))
  · apply Nat.eq_of_mul_eq_mul_left ((Nat.zero_le _).trans_lt lt)
    rw [← he, ← tr]
    unfold tailSum tailProduct
    rw [mul_add, ← base_eq, mul_add]
    ring

private theorem noThirty {r p q i j : ℕ} (hr : r = 191 ∨ r = 193 ∨ r = 197 ∨ r = 199 ∨ r = 211 ∨ r = 223)
    (hp : 139 ≤ p) (hcp : p ≤ q)
    (hs : base r * (p^(i+1)*q^(j+1)) < 10^21)
    (he : num r * (p^(i+1)*q^(j+1)) + 1 = coeff r * (geom p (i+1)*geom q (j+1))) : False := by
  obtain ⟨w, hw, tr, yr⟩ := residueClass hr hs he
  have sum : i+j ≤ 2 := by
    by_contra! hh
    have low := Nat.mul_le_mul (le_refl (p^(i+1))) (Nat.pow_le_pow_left hcp (j+1))
    rw [← pow_add] at low
    have high := (Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 5 ≤ i+1+(j+1))).trans low
    have lowM : 24000000000 ≤ base r := by unfold base B; omega
    exact absurd ((Nat.mul_le_mul lowM ((Nat.pow_le_pow_left hp 5).trans high)).trans_lt hs) (by decide)
  rcases le_total j i with hj|hi
  · exact obstruct hr hw p q sum hj tr yr
  · exact obstruct hr hw q p (by omega) hi (by rw [tr, mul_comm]) (by rw [yr, mul_comm])

private def core (r d e f a b c : ℕ) : ℕ :=
  3*5*13^(d+1)*19^(e+1)*23^(f+1)*31^(a+1)*67^(b+1)*r^(c+1)

private theorem core_pos {r : ℕ} (hr : r = 137 ∨ r = 151 ∨ r = 181 ∨ r = 191 ∨ r = 193 ∨ r = 197 ∨ r = 199 ∨ r = 211 ∨ r = 223) (d e f a b c : ℕ) : 0 < core r d e f a b c := by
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

private theorem core_sum {r : ℕ} (hr : r = 137 ∨ r = 151 ∨ r = 181 ∨ r = 191 ∨ r = 193 ∨ r = 197 ∨ r = 199 ∨ r = 211 ∨ r = 223) (d e f a b c : ℕ) :
    ∑ x ∈ (core r d e f a b c).divisors, x =
    24 * geom 13 (d+1) * geom 19 (e+1) * geom 23 (f+1) * geom 31 (a+1) * geom 67 (b+1) * geom r (c+1) := by
  have hp : r.Prime := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  unfold core
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)*31^(a+1)*67^(b+1)) (r^(c+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)*31^(a+1)) (67^(b+1)) from by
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
    geom_eq (by decide : Nat.Prime 67), geom_eq hp]
  have e3 : ∑ x ∈ Nat.divisors 3, x = 4 := by decide
  have e5 : ∑ x ∈ Nat.divisors 5, x = 6 := by decide
  rw [e3,e5]

private theorem calc_sum {r : ℕ} (hr : r = 137 ∨ r = 151 ∨ r = 181 ∨ r = 191 ∨ r = 193 ∨ r = 197 ∨ r = 199 ∨ r = 211 ∨ r = 223) (e f a b c : ℕ) :
    ∑ x ∈ (core r 0 e f a b c).divisors, x = 6 * six r e f a b c := by
  rw [core_sum hr]
  unfold six
  simp only [← mul_assoc]
  rfl

private theorem core_coprime {r p : ℕ} (hr : r = 137 ∨ r = 151 ∨ r = 181 ∨ r = 191 ∨ r = 193 ∨ r = 197 ∨ r = 199 ∨ r = 211 ∨ r = 223) (hp : p.Prime) (hl : r+2 ≤ p)
    (e f a b c : ℕ) : (core r 0 e f a b c).Coprime p := by
  have hh := coprime_base hr hp hl
  rw [← core0] at hh
  unfold core at hh ⊢
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _)] at hh ⊢
  exact hh

private theorem sigma_lt {n d : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : ∑ x ∈ d.divisors, x < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd,lt⟩)
  unfold Nat.Deficient at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega

private theorem freeze {r d e f a b c p q i j : ℕ} (hr : r = 137 ∨ r = 151) (hp : p.Prime) (hq : q.Prime)
    (hd : ∀ x ∈ (core r d e f a b c*p^(i+1)*q^(j+1)).properDivisors, x.Deficient) :
    d = 0 := by
  let X := core r d e f a b c
  have hr9 : r = 137 ∨ r = 151 ∨ r = 181 ∨ r = 191 ∨ r = 193 ∨ r = 197 ∨ r = 199 ∨ r = 211 ∨ r = 223 := by omega
  have low : X < X*p^(i+1)*q^(j+1) := by
    have h₁ := one_lt_pow₀ hp.one_lt (by omega : i+1 ≠ 0)
    have h₂ := pow_pos hq.pos (j+1)
    exact (lt_mul_of_one_lt_right (core_pos hr9 ..) h₁).trans_le (Nat.le_mul_of_pos_right _ h₂)
  have sub : ∀ n : ℕ, n ∣ X → ∑ x ∈ n.divisors, x < 2*n := by
    intro n hn
    exact sigma_lt hd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _)
      ((Nat.le_of_dvd (core_pos hr9 ..) hn).trans_lt low)
  by_contra h
  have t := sub (core r 1 0 0 0 0 0) (core_dvd (by omega) (Nat.zero_le _) (Nat.zero_le _)
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
  rw [core_sum hr9] at t
  rcases hr with rfl | rfl <;> exact absurd t (by decide)

private theorem bounds {r p q k : ℕ} (hr : r = 137 ∨ r = 151 ∨ r = 181 ∨ r = 191 ∨ r = 193 ∨ r = 197 ∨ r = 199 ∨ r = 211 ∨ r = 223) (hp : 139 ≤ p) (hq : 139 ≤ q) (hk : 0 < k)
    (hs : base r*p*q*k < 10^21) : k ≤ 2200000 ∧ q ≤ 300000000 := by
  have hbase : 24247843035 ≤ base r := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have high := (Nat.le_mul_of_pos_right (base r*p*q) hk).trans_lt hs
  have low := Nat.mul_le_mul_right k (Nat.mul_le_mul (Nat.mul_le_mul hbase hp) hq)
  have ql := Nat.mul_le_mul_right q (Nat.mul_le_mul hbase hp)
  constructor
  · have ht := low.trans_lt hs; omega
  · have ht := ql.trans_lt high; omega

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

private theorem lower {r e f a b c p q i j z : ℕ} (hr : r = 137 ∨ r = 151 ∨ r = 181 ∨ r = 191 ∨ r = 193 ∨ r = 197 ∨ r = 199 ∨ r = 211 ∨ r = 223)
    (hp : 139 ≤ p) (hcp : p ≤ q) (hfac : factor r e f a b c ≤ 2200000)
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
  obtain ⟨w, hw⟩ := reduce5 claim
  obtain ⟨h6, rfl, rfl, rfl, rfl, rfl⟩ := larger hr hfac hw hs
  rw [show factor r 0 0 0 0 0 = 1 by simp [factor], mul_one] at hs claim
  have key : six r 0 0 0 0 0 = 5 * coeff r := by
    rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [key, mul_assoc] at claim
  exact noThirty h6 hp hcp hs (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) claim.symm)

set_option maxHeartbeats 1600000 in
private theorem not_weird {r e f a b c p q i j : ℕ} (hr : r = 137 ∨ r = 151 ∨ r = 181 ∨ r = 191 ∨ r = 193 ∨ r = 197 ∨ r = 199 ∨ r = 211 ∨ r = 223) (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p)
    (hlt : p < q) (hs : core r 0 e f a b c*p^(i+1)*q^(j+1) < 10^21)
    (hw : (core r 0 e f a b c*p^(i+1)*q^(j+1)).Weird)
    (hd : ∀ d ∈ (core r 0 e f a b c*p^(i+1)*q^(j+1)).properDivisors, d.Deficient) : False := by
  have hl : 139 ≤ p := by omega
  have ql : 139 ≤ q := hl.trans hlt.le
  let k := factor r e f a b c * p^i * q^j
  let n := core r 0 e f a b c*p^(i+1)*q^(j+1)
  have nk : n = base r*p*q*k := by unfold n k; rw [core_split, pow_succ, pow_succ q]; ring
  have kp : 0 < k := by
    have hp' := hp.pos
    have hq' := hq.pos
    have : 0 < r := by omega
    unfold k factor
    positivity
  obtain ⟨ku, qu⟩ := bounds hr hl ql kp (nk ▸ (show n < 10^21 from hs))
  have hfac : factor r e f a b c ≤ 2200000 := by
    have d : factor r e f a b c ∣ k := dvd_mul_of_dvd_left (dvd_mul_right ..) _
    exact (Nat.le_of_dvd kp d).trans ku
  have cp := (core_coprime hr hp hp₀ e f a b c).pow_right (i+1)
  have cq := Nat.coprime_mul_iff_left.mpr ⟨core_coprime hr hq (hp₀.trans hlt.le) e f a b c,
    ((Nat.coprime_primes hp hq).mpr hlt.ne).pow_left (i+1)⟩
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_lt hw.1
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
    omega
  have hi : z+1 ≤ 2*base r*p*k := by
    have u := upper (Nat.mul_pos (core_pos hr ..) (pow_pos hp.pos _)) hq cq hd excess
    rw [core_split] at u
    unfold k
    convert u using 1
    ring
  have lo : z+1 = 6 ∨ z+1 = 12 ∨ z+1 = 18 ∨ z+1 = 24 ∨ 31 ≤ z+1 := by
    unfold n at excess
    rw [(cq.pow_right (j+1)).sum_divisors_mul, cp.sum_divisors_mul, calc_sum hr,
      geom_eq hp, geom_eq hq, mul_assoc (6 * _), core_split, mul_assoc (base r * _)] at excess
    rw [core_split, mul_assoc (base r * _)] at hs
    exact lower hr hl hlt.le hfac hs (Nat.succ_pos _) excess
  have ck : k.Coprime 195 := by
    have cp' := (coprime_B hp (by omega)).coprime_dvd_left (by decide : 195 ∣ B)
    have cq' := (coprime_B hq (by omega)).coprime_dvd_left (by decide : 195 ∣ B)
    have cr : Nat.Coprime 195 r := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    apply Nat.Coprime.symm
    unfold k factor
    exact (((((((show Nat.Coprime 195 19 by decide).pow_right e).mul_right
      ((show Nat.Coprime 195 23 by decide).pow_right f)).mul_right
      ((show Nat.Coprime 195 31 by decide).pow_right a)).mul_right
      ((show Nat.Coprime 195 67 by decide).pow_right b)).mul_right (cr.pow_right c)).mul_right
      (cp'.pow_right i)).mul_right (cq'.pow_right j)
  have odd : Odd n := by
    rw [nk]
    have rOdd : Odd r := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hpOdd := hp.odd_of_ne_two (by omega)
    have hqOdd := hq.odd_of_ne_two (by omega)
    have ko : Odd k := by
      unfold k factor
      repeat' first | apply Odd.mul | apply Odd.pow
      all_goals first | assumption | decide
    have mo : Odd (base r) := Odd.mul (by decide : Odd (B*67)) rOdd
    exact (((mo.mul hpOdd).mul hqOdd).mul ko)
  have four : 4 ∣ ∑ x ∈ n.divisors, x := by
    unfold n
    rw [(cq.pow_right (j+1)).sum_divisors_mul, cp.sum_divisors_mul, core_sum hr]
    simp only [mul_assoc]
    exact dvd_mul_of_dvd_left (by decide : 4 ∣ 24) _
  obtain ⟨T, hT, he⟩ : ∃ T ⊆ (base r*p*q*k).properDivisors, ∑ x ∈ T, x = z+1 := by
    by_cases hh : 31 ≤ z+1
    · exact lift_blocks hr kp ku ck hp hq hp₀ hlt qu (z+1) hh hi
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
  refine ⟨Nat.mul_pos (Nat.mul_pos (core_pos hr ..) (pow_pos hp.pos _)) (pow_pos hq.pos _),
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

private abbrev slots (e : ℕ) (fixed : Bool) : List (ℕ × ℕ × Bool) :=
  [(3,1,true),(5,1,true),(13,e,fixed),(19,1,false),(23,1,false),(31,1,false),(67,1,false)]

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

private theorem partition {xs : List (ℕ × ℕ)} (hx : List.Forall₂ Fits (slots 1 false) xs) :
    List.Forall₂ Fits (slots 2 false) xs ∨ List.Forall₂ Fits (slots 1 true) xs := by
  obtain ⟨u,xs,h₁,h₂,rfl⟩ := List.forall₂_cons_left_iff.mp hx
  obtain ⟨v,xs,h₃,h₄,rfl⟩ := List.forall₂_cons_left_iff.mp h₂
  obtain ⟨w,xs,h₅,h₆,rfl⟩ := List.forall₂_cons_left_iff.mp h₄
  obtain ⟨h, h', hd, _⟩ := h₅
  change 1 ≤ w.2 at hd
  by_cases e : 2 ≤ w.2
  · exact .inl (.cons h₁ (.cons h₃ (.cons ⟨h, h', e, by simp⟩ h₆)))
  · exact .inr (.cons h₁ (.cons h₃ (.cons ⟨h, h', hd, fun _ => by dsimp; omega⟩ h₆)))

private theorem closed {r : ℕ} (hr : r = 137 ∨ r = 151 ∨ r = 181 ∨ r = 191 ∨ r = 193 ∨ r = 197 ∨ r = 199 ∨ r = 211 ∨ r = 223) {b : Bool} (hb : b = true ∨ r = 137 ∨ r = 151) :
    closes (slots 1 b ++ [(r,1,false)]) (r+2) 2 := by
  intro xs ys hfit
  unfold excludes
  intro _
  obtain ⟨hx,hy,hlen⟩ := hfit
  obtain ⟨⟨p,i⟩,⟨q,j⟩,rfl⟩ := List.length_eq_two.mp hlen
  simp only [after, List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨hp₀, _, hp, _, hi, hlt, _, hq, _, hj, _⟩ := hy
  obtain ⟨_, rfl, h₁⟩ := fixed_slot hx
  obtain ⟨_, rfl, h₂⟩ := fixed_slot h₁
  obtain ⟨⟨u,l⟩,_,hf,h₃,rfl⟩ := List.forall₂_cons_left_iff.mp h₂
  have hu : 13 = u := hf.2.1
  subst u
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show 0 < l from hf.2.2.1).ne'
  obtain ⟨e, _, rfl, h₄⟩ := free_slot h₃
  obtain ⟨f, _, rfl, h₅⟩ := free_slot h₄
  obtain ⟨a, _, rfl, h₆⟩ := free_slot h₅
  obtain ⟨g, _, rfl, h₇⟩ := free_slot h₆
  obtain ⟨c, _, rfl, h₈⟩ := free_slot h₇
  obtain rfl := List.forall₂_nil_left_iff.mp h₈
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, pow_one, mul_one, ← mul_assoc]
  intro hs hw hd
  have dz : d = 0 := by
    rcases hb with hb|hre
    · have : 1 = d+1 := hf.2.2.2 hb
      omega
    · exact freeze hre hp hq (d := d) (e := e) (f := f) (a := a) (b := g) (c := c) (i := i) (j := j) hd
  subst d
  exact not_weird hr hp hq hp₀ (by omega) (e := e) (f := f) (a := a) (b := g) (c := c) (i := i) (j := j) hs hw hd

private theorem shortPrimes {r : ℕ} (hr : r.Prime) (hl : 129 ≤ r) (hu : r < 173) :
    r = 131 ∨ r = 137 ∨ r = 139 ∨ r = 149 ∨ r = 151 ∨ r = 157 ∨ r = 163 ∨ r = 167 := by
  have h : ∀ r ∈ Finset.Ico 129 173, Nat.Prime r → r = 131 ∨ r = 137 ∨ r = 139 ∨ r = 149 ∨ r = 151 ∨ r = 157 ∨ r = 163 ∨ r = 167 := by decide +kernel
  exact h r (Finset.mem_Ico.mpr ⟨hl,hu⟩) hr

private theorem restPrimes {r : ℕ} (hr : r.Prime) (hl : 173 ≤ r) (hu : r < 225) :
    r = 173 ∨ r = 179 ∨ (r = 137 ∨ r = 151 ∨ r = 181 ∨ r = 191 ∨ r = 193 ∨ r = 197 ∨ r = 199 ∨ r = 211 ∨ r = 223) := by
  have h : ∀ r ∈ Finset.Ico 173 225, Nat.Prime r → r = 173 ∨ r = 179 ∨ (r = 137 ∨ r = 151 ∨ r = 181 ∨ r = 191 ∨ r = 193 ∨ r = 197 ∨ r = 199 ∨ r = 211 ∨ r = 223) := by decide +kernel
  exact h r (Finset.mem_Ico.mpr ⟨hl,hu⟩) hr

end OMA.Bridge67

open OMA.Bridge67

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
  change (
    closes (slots 1 false ++ [(131,1,false)]) 133 2 ∧
    closes (slots 1 false ++ [(139,1,false)]) 141 2 ∧
    closes (slots 1 false ++ [(149,1,false)]) 151 2 ∧
    closes (slots 1 false ++ [(157,1,false)]) 159 2 ∧
    closes (slots 1 false ++ [(163,1,false)]) 165 2 ∧
    closes (slots 1 false ++ [(167,1,false)]) 169 2 ∧
    closes (slots 2 false) 173 3 ∧
    closes (slots 1 true ++ [(173,1,false)]) 175 2 ∧
    closes (slots 1 true ++ [(179,1,false)]) 181 2 ∧
    closes (slots 1 true) 225 3) → closes (slots 1 false) 129 3
  intro h xs ys ht
  obtain ⟨h131,h139,h149,h157,h163,h167,hsq,h173,h179,h225⟩ := h
  obtain ⟨hx, hy, hl⟩ := ht
  obtain ⟨⟨r,h⟩,ys,rfl,hlen⟩ := List.length_eq_succ_iff.mp hl
  simp only [after, List.foldr_cons] at hy
  obtain ⟨lo, h₂, hr, ho, hh, hy⟩ := hy
  change after ys (r+2) at hy
  by_cases hs : r < 173
  · rcases shortPrimes hr lo hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact push hr hh hx hy hlen h131
    · exact push hr hh hx hy hlen (closed (by omega) (by omega))
    · exact push hr hh hx hy hlen h139
    · exact push hr hh hx hy hlen h149
    · exact push hr hh hx hy hlen (closed (by omega) (by omega))
    · exact push hr hh hx hy hlen h157
    · exact push hr hh hx hy hlen h163
    · exact push hr hh hx hy hlen h167
  rcases OMA.Bridge67.partition hx with hsquare|hfix
  · exact hsq xs ((r,h)::ys) ⟨hsquare, ⟨by omega,h₂,hr,ho,hh,hy⟩, hl⟩
  by_cases hu : 225 ≤ r
  · exact h225 xs ((r,h)::ys) ⟨hfix, ⟨hu,h₂,hr,ho,hh,hy⟩, hl⟩
  rcases restPrimes hr (by omega) (by omega) with rfl|rfl|hrem
  · exact push hr hh hfix hy hlen h173
  · exact push hr hh hfix hy hlen h179
  · exact push hr hh hfix hy hlen (closed hrem (.inl rfl))

