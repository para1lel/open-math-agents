import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib.Tactic

/-! # The 43 and 71 branch

The seven hypotheses leave the next-prime values 97, 101, 103, and 107.
We adapt @para1lel's branch at 61 and the search in Fang, arXiv:2207.12906.
Use a common divisor interval even for repeated primes. For excess 30,
filter by the six core exponents. The survivors include a core with 13
squared. Congruences on the two final prime powers suffice for all four.
-/
namespace OMA.Branch4371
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

private def seed : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 43]

private theorem seed_cover : Covers seed.toFinset 161 := by
  have cert : (List.range 100).all (fun i => possible seed (i+31)) = true := by decide +kernel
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
private def extra (P : List ℕ) : List ℕ := ((P.foldl withPrime [1]).drop seed.length).dropLast

private theorem cover_checked {P : List ℕ} {M n : ℕ}
    (chain : (seed ++ extra P).IsChain (· < ·))
    (divs : (seed ++ extra P).all (fun d => decide (d ∣ M ∧ d < M)) = true)
    (grow : growth 161 (extra P) = true) (hs : n ≤ 161 + (extra P).sum) :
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

private abbrev B : ℕ := 3664245
private def base (r : ℕ) := B * 71 * r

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
  rw [show B = 3*5*13*19*23*43 from by decide]
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide) d; omega)).symm

private theorem coprime_base {r p : ℕ} (rl : 97 ≤ r)
    (hp : p.Prime) (hl : r+2 ≤ p) : (base r).Coprime p := by
  have sp : Nat.Prime 71 := by decide
  exact ((coprime_B hp (by omega)).mul_left ((Nat.coprime_primes sp hp).mpr (by omega))).mul_left
    (hp.coprime_iff_not_dvd.mpr (fun d => by
      have := Nat.le_of_dvd (by omega : 0 < r) d; omega)).symm

set_option maxRecDepth 4096 in
private theorem first_cover : Covers (B*71).properDivisors 241000000 := by
  apply cover_checked (P := [3,5,13,19,23,43,71])
  all_goals decide +kernel

private theorem prefix_cover {r : ℕ} (hr : r.Prime) (rl : 97 ≤ r) (ru : r ≤ 107) :
    Covers (base r).properDivisors (240000000*r) := by
  have sp : Nat.Prime 71 := by decide
  have hc : (B*71).Coprime r := (coprime_B hr (by omega)).mul_left ((Nat.coprime_primes sp hr).mpr (by omega))
  have hd : ∀ x ∈ (B*71).properDivisors, x ∣ B*71 := fun _ h => (Nat.mem_properDivisors.mp h).1
  have cov := (first_cover).scale (first_cover) (by decide) hr.pos (by omega) (scaled_disjoint hd hr hc)
  intro z lo hi
  refine (cov.mono ?_) z lo (by omega)
  intro x hx
  refine Nat.mem_properDivisors.mpr ⟨extend_scaled hd (dvd_refl _) x hx, ?_⟩
  rcases mem_union.mp hx with h | h
  · exact (Nat.mem_properDivisors.mp h).2.trans_le (Nat.le_mul_of_pos_right _ hr.pos)
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  exact Nat.mul_lt_mul_of_pos_right (Nat.mem_properDivisors.mp hd).2 hr.pos

private theorem blocks {r p q : ℕ} (hr : r.Prime) (rl : 97 ≤ r)
    (ru : r ≤ 107) (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p) (hlt : p < q) (hu : q ≤ 400000000) :
    Covers (base r*p*q).properDivisors (2*base r*p + 31) := by
  let M := base r
  have mp : 0 < M := by unfold M base B; omega
  have hcov := prefix_cover hr rl ru
  have cp := coprime_base rl hp hp₀
  have cq := Nat.coprime_mul_iff_left.mpr
    ⟨coprime_base rl hq (hp₀.trans hlt.le), (Nat.coprime_primes hp hq).mpr hlt.ne⟩
  have base_dvd : ∀ d ∈ M.properDivisors, d ∣ M := fun _ h => (Nat.mem_properDivisors.mp h).1
  have bound : 5*(M*p) ≤ 9*((240000000*r-31)*p) := by
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right p (by unfold M base B; omega)
  have bound' := Nat.mul_le_mul_left (240000000*r-31) hlt.le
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

private theorem residue {k z : ℕ} (hk : k.Coprime 15) (hne : k ≠ 1) (hu : k ≤ 3400000)
    (zl : 70 ≤ z) (zu : z < 70 + k) :
    ∃ T ⊆ B.divisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ x ∈ T, x = z := by
  by_cases hgt : 43 < k
  · let A := seed.toFinset
    let L : List ℕ := [57, 65, 69, 95, 115, 129, 195, 215, 247, 285, 299, 345, 437, 559, 645, 741, 817, 897, 989, 1235, 1311, 1495, 1677, 2185, 2451, 2795, 2967, 3705, 4085, 4485, 4945, 5681, 6555, 8385, 10621, 12255, 12857, 14835, 17043, 18791, 28405, 31863, 38571, 53105, 56373, 64285, 85215, 93955, 159315, 192855, 244283, 281865, 732849, 1221415]
    have init : Covers A 161 := seed_cover
    have small : ∀ d ∈ A, d < k := fun d h =>
      ((by decide +kernel : ∀ v ∈ A, v ≤ 43) d h).trans_lt hgt
    have sup : k + 101 ≤ 161 + L.sum := le_trans (by omega : k + 101 ≤ 3400101) (by decide)
    obtain ⟨F,hF,km,cov⟩ := stop_before init small (by decide) (by decide) (by decide) sup
    have d : ∀ x ∈ A ∪ L.toFinset, x ∣ B ∧ 0 < x := by decide +kernel
    obtain ⟨T,ht,e⟩ := cov z (by omega) (by omega)
    refine ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (hF (ht h))).1, by decide⟩, ?_, e⟩
    exact fun x h hd => (not_le_of_gt (km _ (ht h))) (Nat.le_of_dvd (d x (hF (ht h))).2 hd)
  by_cases hd : k ∣ B
  · have tab : ∀ i ∈ range 44, i.Coprime 15 → i ∣ B → i ≠ 1 →
        i = 13 ∨ i = 19 ∨ i = 23 ∨ i = 43 := by decide +kernel
    rcases tab k (mem_range.mpr (by omega)) hk hd hne with rfl|rfl|rfl|rfl
    · let L : List ℕ := [1, 3, 5, 15, 19, 23, 43, 57]
      have cert : (List.range 13).all (fun i => possible L (i+70)) = true := by decide +kernel
      have h := List.all_eq_true.mp cert (z-70) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel zl] at h
      obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
      have d : ∀ x ∈ L.toFinset, x ∣ B ∧ ¬13 ∣ x := by decide +kernel
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
    · let L : List ℕ := [1, 3, 5, 13, 15, 23, 39, 43]
      have cert : (List.range 19).all (fun i => possible L (i+70)) = true := by decide +kernel
      have h := List.all_eq_true.mp cert (z-70) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel zl] at h
      obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
      have d : ∀ x ∈ L.toFinset, x ∣ B ∧ ¬19 ∣ x := by decide +kernel
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
    · let L : List ℕ := [1, 3, 5, 13, 15, 19, 39, 43]
      have cert : (List.range 23).all (fun i => possible L (i+70)) = true := by decide +kernel
      have h := List.all_eq_true.mp cert (z-70) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel zl] at h
      obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
      have d : ∀ x ∈ L.toFinset, x ∣ B ∧ ¬23 ∣ x := by decide +kernel
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
    · let L : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 57, 65]
      have cert : (List.range 43).all (fun i => possible L (i+70)) = true := by decide +kernel
      have h := List.all_eq_true.mp cert (z-70) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel zl] at h
      obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
      have d : ∀ x ∈ L.toFinset, x ∣ B ∧ ¬43 ∣ x := by decide +kernel
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
  have small_cover : Covers B.properDivisors 3400000 := cover_checked (P := [3,5,13,19,23,43])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨T, ht, e⟩ := small_cover z (by omega) (by omega)
  exact ⟨T, ht.trans Nat.properDivisors_subset_divisors,
    fun x h d => hd (d.trans (Nat.mem_properDivisors.mp (ht h)).1), e⟩

private theorem lift_blocks {k r p q : ℕ} (hr : r.Prime) (rl : 97 ≤ r) (ru : r ≤ 107) (kp : 0 < k)
    (ku : k ≤ 3400000) (ck : k.Coprime 15) (hp : p.Prime) (hq : q.Prime)
    (hp₀ : r+2 ≤ p) (hlt : p < q) (hu : q ≤ 400000000)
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
  by_cases hsmall : z + 31 ≤ 15000000000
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

private def factor (r d e f a b c : ℕ) := 13^d * 19^e * 23^f * 43^a * 71^b * r^c
private def six (r d e f a b c : ℕ) := 4 * geom 13 (d+1) * geom 19 (e+1) * geom 23 (f+1) * geom 43 (a+1) * geom 71 (b+1) * geom r (c+1)
private def coeff (d r : ℕ) := 4 * geom 13 (d+1) * 4 * 24 * 44 * 72 * (1+r)
private def reduced (n : ℕ) := if 5 ∣ n then n/5 else n
private def num (r : ℕ) := 244283 * 71 * r
private def mBase (d r : ℕ) := base r * 13^d
private def mNum (d r : ℕ) := num r * 13^d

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

private def w97 : ℕ → ℕ
  | 13 => 3330276311
  | 19 => 2259786185
  | 23 => 26331127117
  | 43 => 48815332673
  | 71 => 3618955069
  | 97 => 89648209355
  | 169 => 2979851891
  | 247 => 244754503085
  | 299 => 381743386177
  | 361 => 177038709299
  | 437 => 2295191007007
  | 529 => 766887063611
  | 559 => 192347758853
  | 817 => 1370686783451
  | 923 => 929600748529
  | 989 => 950186572903
  | 1261 => 864513394487
  | 1349 => 8479481581423
  | 1633 => 749748712651
  | 1843 => 2118139269737
  | 1849 => 1241510884931
  | 2197 => 3317979351167
  | 2231 => 1753580445805
  | 3053 => 3158690585143
  | 3211 => 4323447120929
  | 3887 => 2627801825797
  | 4171 => 1438099097825
  | 4693 => 7290549095231
  | 5041 => 3183624784475
  | 5681 => 19116014277595
  | 6859 => 45326320687457
  | 6877 => 8705702205287
  | 6887 => 6993647709277
  | 7267 => 3650137915097
  | 8303 => 13369004434501
  | 9409 => 1325969972651
  | 10051 => 9908295615545
  | 10621 => 23142256812935
  | 11999 => 15871290479221
  | 12167 => 9860309265277
  | 12857 => 20491443893059
  | 15523 => 22317279341081
  | 16393 => 20615511617363
  | 17537 => 111191158274155
  | 18791 => 122008446272989
  | 21229 => 8715962813879
  | 22747 => 9150429534257
  | 23959 => 122271323493581
  | 24037 => 32041845222287
  | 25631 => 35830992568501
  | 28561 => 38896462822331
  | 29003 => 15796045775329
  | 31027 => 90235573814249
  | 35017 => 35230060473107
  | 35131 => 2763061761809
  | 37559 => 33418078858861
  | 39689 => 48406275683155
  | 41743 => 56282148895589
  | 42389 => 82317133421695
  | 42527 => 41895239010997
  | 50531 => 29266512735193
  | 51313 => 83867711039003
  | 54223 => 42902001769253
  | 58007 => 55923218035789
  | 61009 => 73648816494971
  | 65533 => 16058396586503
  | 70219 => 66243656659937
  | 73853 => 94799135568007
  | 79249 => 350485752780731
  | 79507 => 4417914826313
  | 89167 => 606809003441573
  | 89401 => 142822762980419
  | 89531 => 68200670129041
  | 94471 => 74391805829885
  | 95779 => 340657964041625
  | 95933 => 1766176744135
  | 107939 => 32008041883417
  | 115943 => 98393991757405
  | 122317 => 43336102391447
  | 130321 => 48383748597563
  | 130663 => 199463009648093
  | 130853 => 641243458405327
  | 131279 => 55879681127461
  | 138073 => 85321526708963
  | 155987 => 225540532211209
  | 157757 => 147236439290695
  | 158171 => 177499026594097
  | 158401 => 41526914577707
  | 167141 => 134504649591439
  | 178771 => 116623374913289
  | 179353 => 27334488492323
  | 190969 => 239360855149571
  | 201799 => 160252973376317
  | 213109 => 191096118449375
  | 216407 => 97052362360717
  | 216763 => 247664796874385
  | 227981 => 245014586017879
  | 231173 => 1707160438094383
  | 244283 => 470052754956817
  | 275977 => 164367657674067
  | 294937 => 1096644650022563
  | 295711 => 26842516388789
  | 296141 => 100383262433431
  | 311467 => 346241606527937
  | 312481 => 81439920953099
  | 333203 => 490050679163209
  | 357029 => 4549232706895
  | 357911 => 585173796891469
  | 371293 => 32226569990375
  | 377039 => 556694108488741
  | 403351 => 1080340300697837
  | 404587 => 497502999615617
  | 432193 => 482914999365419
  | 455221 => 692866024525727
  | 456703 => 89737804693013
  | 486989 => 311438450480407
  | 488267 => 735341633742817
  | 488977 => 80251523675195
  | 515957 => 356668925347807
  | 523181 => 685675613952247
  | 542659 => 69560808663737
  | 551057 => 4534225150875451
  | 552851 => 462550377597769
  | 589513 => 411889465555731
  | 656903 => 18805027277821
  | 665323 => 822502809428225
  | 667069 => 369986828496071
  | 667489 => 1007337219053771
  | 668039 => 825885196426621
  | 704899 => 1020265210958201
  | 713621 => 1046534770567039
  | 754091 => 2120608092443905
  | 793117 => 334365449901479
  | 805391 => 937964854748773
  | 808013 => 721537857186583
  | 851929 => 646259700146531
  | 863857 => 1126833739377691
  | 912673 => 1175262158702987
  | 912847 => 1420220634766373
  | 960089 => 3419213016549859
  | 974947 => 1206277379748569
  | 978121 => 861111243185939
  | 1030237 => 2185207549512935
  | 1033591 => 1218644484156461
  | 1102133 => 480333038244511
  | 1159171 => 491048347491833
  | 1162213 => 1886627588133263
  | 1163903 => 84407138753173
  | 1180199 => 1050953979838621
  | 1228123 => 63964064815793
  | 1245127 => 1924414281915581
  | 1247129 => 1386511464237859
  | 1334161 => 7843298543150507
  | 1403207 => 648139401808957
  | 1505731 => 1763897530537145
  | 1507259 => 1876293962072977
  | 1510633 => 7486201976203187
  | 1590121 => 1085566893759539
  | 1615037 => 1804526864256967
  | 1694173 => 2283164786567783
  | 1698619 => 1019032511787281
  | 1701089 => 452507015616715
  | 1706627 => 2237993453016697
  | 1794949 => 1728725159061167
  | 1819801 => 2593808484528419
  | 1822727 => 3193379955678973
  | 1828661 => 2570991449153695
  | 2027831 => 2606336537235181
  | 2050841 => 9349274303795875
  | 2056223 => 422023915011253
  | 2059213 => 1100796835316375
  | 2172833 => 634006273891339
  | 2202917 => 14519929335361999
  | 2206459 => 1343197140433361
  | 2324023 => 224326058754029
  | 2331589 => 3856665739391471
  | 2476099 => 17416809134498105
  | 2482597 => 3590150409791567
  | 2486207 => 3268385030256853
  | 2494301 => 901384077161959
  | 2623387 => 358821715530737
  | 2666689 => 4252044039952811
  | 2770417 => 3696959983518107
  | 2813291 => 667612662703489
  | 2817919 => 3116388505688981
  | 2963753 => 356542965895411
  | 2997383 => 1681841967783037
  | 3005249 => 25250024483179819
  | 3009619 => 17505558388306601
  | 3019417 => 404827632393507
  | 3175679 => 957492883945237
  | 3396649 => 5131189416505331
  | _ => 0

private def w101 : ℕ → ℕ
  | 19 => 61983583093
  | 23 => 13841889833
  | 43 => 73506895501
  | 71 => 106386607961
  | 101 => 8306486915
  | 169 => 223535187607
  | 247 => 651177574153
  | 299 => 42191920013
  | 361 => 434951309143
  | 437 => 3517355294291
  | 529 => 545081597887
  | 559 => 229868929153
  | 817 => 5780343704287
  | 923 => 524007139709
  | 989 => 1095429524219
  | 1313 => 2180542653647
  | 1349 => 10627875731555
  | 1633 => 1845249846799
  | 1849 => 2059582701607
  | 1919 => 3909309627857
  | 2197 => 3160487031859
  | 2323 => 2705556395125
  | 3053 => 3067596223115
  | 3211 => 4298574534637
  | 3887 => 5060126670209
  | 4343 => 6833496882953
  | 4693 => 527561172979
  | 5041 => 8582201293663
  | 5681 => 25199232550367
  | 6859 => 23222873820205
  | 6877 => 4407689601019
  | 7171 => 5083591104997
  | 7267 => 12619689898309
  | 8303 => 6366739724993
  | 10051 => 7847411789605
  | 10201 => 940678914247
  | 10621 => 17185584433051
  | 11999 => 4579691085617
  | 12167 => 4980478658201
  | 12857 => 18989431228199
  | 15523 => 5250716332933
  | 17069 => 20529249350987
  | 17537 => 146535480117551
  | 18791 => 134244901067129
  | 21229 => 27161392380043
  | 22747 => 27090258288829
  | 24037 => 5809034100739
  | 24947 => 197008341485525
  | 25631 => 3877200058481
  | 28561 => 28364102538559
  | 30199 => 36685512300553
  | 31027 => 136911546540565
  | 35131 => 17403617421853
  | 36461 => 60311882106635
  | 37559 => 19883701323977
  | 39689 => 32751385178615
  | 41743 => 304379554951009
  | 42527 => 45641405201009
  | 44137 => 168306357773143
  | 50531 => 81930981507653
  | 53429 => 29326748062547
  | 56459 => 38272100259821
  | 58007 => 241161542848553
  | 61009 => 95782613485567
  | 65533 => 28091755078171
  | 70219 => 681425558893
  | 73853 => 14842653531803
  | 79507 => 83708410713589
  | 82517 => 35126121753587
  | 89167 => 570648621870241
  | 89401 => 16107389883943
  | 93223 => 140816455763257
  | 94471 => 107360550574105
  | 95779 => 16355935516933
  | 99889 => 79810819010527
  | 107939 => 116489011858565
  | 115943 => 150368568800249
  | 130321 => 129501004032703
  | 130663 => 194501072571769
  | 131279 => 154552672534817
  | 132613 => 182947269270307
  | 136249 => 1121917729300519
  | 138073 => 140725518175303
  | 155987 => 20237586975413
  | 157757 => 438576730370651
  | 158171 => 97654405710269
  | 164933 => 267206078601955
  | 167141 => 27386730848003
  | 186749 => 301095744145307
  | 190969 => 84165673601767
  | 193819 => 405806097431293
  | 201799 => 189195839720281
  | 216763 => 77862687794077
  | 221897 => 209200296774839
  | 227981 => 288052135843883
  | 231173 => 1444150476675107
  | 234623 => 252782034166481
  | 244283 => 1912886091450461
  | 275977 => 221087447170039
  | 294937 => 2566131639532807
  | 295711 => 337691164993393
  | 308353 => 338553097871407
  | 312481 => 462701626420303
  | 324311 => 112865465109737
  | 333203 => 492514569686261
  | 357029 => 497907152643779
  | 357911 => 432093397850153
  | 371293 => 584689020308347
  | 392587 => 564911479539949
  | 403351 => 891209548376617
  | 432193 => 459248317896175
  | 438643 => 40291376224213
  | 456703 => 241855844339281
  | 473993 => 301302960850295
  | 486989 => 1034605043452907
  | 488267 => 726129433983149
  | 509141 => 159328342062707
  | 515957 => 742966811499539
  | 523181 => 804792309916235
  | 542659 => 3640391035716517
  | 552851 => 883577102581493
  | 573781 => 3574174277032819
  | 589513 => 999465788373175
  | 656903 => 363448874726681
  | 667489 => 204272226710287
  | 692759 => 4268456034849833
  | 694577 => 493828525091039
  | 713621 => 616505492591411
  | 724271 => 316577724902273
  | 733967 => 56369747591009
  | 754091 => 1415714994227789
  | 793117 => 959778072746299
  | 808013 => 729659767104491
  | 838603 => 644965939111213
  | 851929 => 450691394009287
  | 863857 => 1260585260758303
  | 912847 => 459657096834913
  | 960089 => 8217462718504775
  | 978121 => 82328943961783
  | 1015151 => 118772744886209
  | 1030301 => 708992816294843
  | 1033591 => 1266118170854281
  | 1072721 => 9168866604395519
  | 1102133 => 1631394855855059
  | 1159171 => 1554844070202853
  | 1162213 => 1281378075586051
  | 1211899 => 1392560560234717
  | 1228123 => 242352869507389
  | 1228867 => 2138145037667365
  | 1245127 => 872210996381401
  | 1298557 => 1250538014885275
  | 1334161 => 9963654207006079
  | 1403207 => 988784252190809
  | 1507259 => 447362068759709
  | 1510633 => 11094365045776087
  | 1567823 => 1112984933422241
  | 1615037 => 404405328527579
  | 1694173 => 1353369880360699
  | 1698619 => 1672726786792477
  | 1706627 => 1542989897131109
  | 1723969 => 1594314628844527
  | 1771237 => 12131443270363267
  | 1794949 => 9351175814188195
  | 1819801 => 681977234421127
  | 1828661 => 1381810658843603
  | 1897891 => 6843111707367301
  | 2027831 => 1157205524320073
  | 2050841 => 12430302554219783
  | 2056223 => 3488102102135921
  | 2144129 => 1282625691804335
  | 2172833 => 3052357975530575
  | 2202917 => 1043562563448131
  | 2297447 => 1947001750797689
  | 2427737 => 2976877687968839
  | 2476099 => 13637079716530213
  | 2482597 => 3343088757409219
  | 2494301 => 1172072239554683
  | 2519647 => 1960458507598513
  | 2588731 => 835070851385629
  | 2623387 => 1658083976255869
  | 2666689 => 493177965999727
  | 2817919 => 2683138298138065
  | 2884661 => 1443501174659795
  | 2963753 => 5278140439887383
  | 2997383 => 1788887309134745
  | 3005249 => 24127178502126575
  | 3019417 => 3395336807398279
  | 3050099 => 2536920444274901
  | 3133727 => 15046371478230353
  | 3175679 => 1860440074340945
  | _ => 0

private def w103 : ℕ → ℕ
  | 103 => 54859719995
  | 1339 => 2025258901607
  | 1957 => 16106933246777
  | 2369 => 2503207296637
  | 4429 => 4756000427825
  | 7313 => 11097899719021
  | 17407 => 10232913776963
  | 25441 => 152492104274141
  | 30797 => 38860713179185
  | 37183 => 25171852736771
  | 45011 => 118951902106927
  | 54487 => 65072696518283
  | 57577 => 2392968458933
  | 84151 => 27930863389739
  | 95069 => 37517248218337
  | 101867 => 18423223452919
  | 138947 => 474360898219903
  | 168199 => 157842305468699
  | 190447 => 246940553903123
  | 226291 => 389921349874319
  | 314459 => 37128907038919
  | 330733 => 449065541345297
  | 400361 => 138674330208181
  | 483379 => 336897432889679
  | 519223 => 49168078249643
  | 585143 => 325979576252203
  | 706477 => 5180996257208657
  | 708331 => 570335090819831
  | 748501 => 1017842585390921
  | 855209 => 674264436475381
  | 1035253 => 529936912305833
  | 1092727 => 572239099970411
  | 1093963 => 6949042641878039
  | 1235897 => 495031991367973
  | 1253201 => 1186887527072173
  | 1324271 => 606637168780435
  | 1598869 => 1724274275280521
  | 1806311 => 9923157390309307
  | 1935473 => 5748362816123341
  | 2186587 => 3714452694337415
  | 2342941 => 2498159860982561
  | 2475811 => 3051305686541471
  | 2639993 => 2764824918094693
  | 2941783 => 3271600032791051
  | 3195781 => 13321147116983609
  | _ => 0

private def w107 : ℕ → ℕ
  | 13 => 23579293477
  | 19 => 81976976827
  | 23 => 3735494087
  | 43 => 66796500259
  | 71 => 50437961111
  | 169 => 217494631801
  | 247 => 1757339538151
  | 299 => 487681053731
  | 361 => 445133195449
  | 437 => 1222026827261
  | 529 => 947789188561
  | 559 => 61228064239
  | 817 => 4673495179441
  | 923 => 46941560627
  | 989 => 542653422293
  | 1349 => 5199977286893
  | 1633 => 1719900421249
  | 1849 => 419356871401
  | 2197 => 794509362205
  | 3053 => 272493659717
  | 3211 => 983261666755
  | 3887 => 1349727756527
  | 4693 => 41558053981
  | 5041 => 9011030034481
  | 5681 => 31457542663601
  | 6859 => 57719890797955
  | 6877 => 5000791101397
  | 7267 => 1448697948907
  | 8303 => 6615134007215
  | 10051 => 13954523602699
  | 10621 => 54282084978229
  | 11449 => 1685513149801
  | 11999 => 4276768652351
  | 12167 => 5411344312919
  | 12857 => 12454833419753
  | 15523 => 10563660743851
  | 17537 => 74229312845921
  | 18791 => 74595691639415
  | 21229 => 3373531582789
  | 22747 => 32822713364467
  | 24037 => 10240740320077
  | 25631 => 36606818258687
  | 28561 => 45294676934737
  | 31027 => 162575530159387
  | 35131 => 46685580378259
  | 37559 => 43750075811111
  | 39689 => 60015377696537
  | 41743 => 107179402002703
  | 42527 => 56516263365887
  | 50531 => 82589097499115
  | 58007 => 418012930418759
  | 61009 => 66902883860881
  | 65533 => 31929494354869
  | 70219 => 94833294465283
  | 73853 => 70736434063157
  | 79507 => 95652297581371
  | 89167 => 633526988171215
  | 89401 => 86451245782249
  | 94471 => 134666258161879
  | 95779 => 704328436811563
  | 107939 => 29676098085803
  | 115943 => 198188508708599
  | 130321 => 136841417429713
  | 130663 => 219641695796599
  | 131279 => 141745781162831
  | 138073 => 98105209799881
  | 148837 => 135520141385677
  | 155987 => 159546094052987
  | 157757 => 908151290362229
  | 158171 => 116221932746483
  | 167141 => 11688023995469
  | 190969 => 218334367708201
  | 201799 => 250133374349719
  | 216763 => 148075320413971
  | 217531 => 121631363773459
  | 227981 => 403021036415141
  | 231173 => 1292202159806765
  | 244283 => 1915242693161747
  | 263327 => 54289433321087
  | 275977 => 19012342113817
  | 294937 => 1793447043300361
  | 295711 => 544766051717119
  | 312481 => 242126736318529
  | 333203 => 379534167383099
  | 357029 => 626950302697613
  | 357911 => 520342230603719
  | 371293 => 70354422721621
  | 403351 => 2370489360245767
  | 432193 => 266730369981601
  | 456703 => 202336883227423
  | 486989 => 1146850107656933
  | 488267 => 457537324546307
  | 492307 => 115650651486907
  | 515957 => 715193773006397
  | 523181 => 928953936206981
  | 542659 => 365358201057931
  | 552851 => 155560545968699
  | 589513 => 840465596818777
  | 656903 => 429052128627671
  | 667489 => 14375986400641
  | 713621 => 631921151775005
  | 754091 => 4696666699896227
  | 793117 => 1161154383274645
  | 808013 => 318046131825893
  | 812879 => 346187032730831
  | 851929 => 1118760292620361
  | 863857 => 511158072611185
  | 912847 => 469033935345679
  | 960089 => 6895061799078857
  | 978121 => 854920965006169
  | 1033591 => 1505948511868519
  | 1102133 => 1357185629283965
  | 1159171 => 1076820876104779
  | 1162213 => 1552950537426253
  | 1225043 => 673931801730683
  | 1228123 => 1043297849509747
  | 1245127 => 403638828899863
  | 1334161 => 8534039348898961
  | 1403207 => 1464185390181527
  | 1507259 => 757290896258579
  | 1510633 => 13460847385513273
  | 1615037 => 271932182050037
  | 1694173 => 3099726916053205
  | 1698619 => 1829726467853971
  | 1706627 => 1067781607267787
  | 1794949 => 3654527309785261
  | 1819801 => 1663451402710921
  | 1828661 => 1078509375292541
  | 1934881 => 3196382639156929
  | 2027831 => 30369463230119
  | 2050841 => 3809782882532105
  | 2056223 => 2773985447326463
  | 2172833 => 1355889634078529
  | 2202917 => 2062983062706701
  | 2476099 => 9730424832747019
  | 2482597 => 367756724429197
  | 2494301 => 1374043361331029
  | 2623387 => 1592921085012787
  | 2666689 => 2267276391482401
  | 2817919 => 2957825295573919
  | 2827903 => 262866265898143
  | 2963753 => 8851143734906105
  | 2997383 => 26416243932503
  | 3005249 => 16469117585136545
  | 3019417 => 2285621482261897
  | 3175679 => 1642675511575583
  | _ => 0

private def witness : ℕ → ℕ → ℕ
  | 97 => w97
  | 101 => w101
  | 103 => w103
  | 107 => w107
  | _ => fun _ => 0

private def checkLast (r d e f a : ℕ) : Prop :=
  ∀ b ∈ range 4, 13^d * 19^e * 23^f * 43^a * 71^b ≤ 3400000 →
      ∀ c ∈ range 4, factor r d e f a b c ≤ 3400000 →
      (((d = 0 ∧ r = 97) ∨ (d = 0 ∧ r = 101) ∨ (d = 1 ∧ r = 101) ∨ (d = 0 ∧ r = 107)) ∧ e = 0 ∧ f = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
      rulesOut (reduced (six r d e f a b c)) (num r * factor r d e f a b c) (witness r (factor r d e f a b c))

private instance (r d e f a : ℕ) : Decidable (checkLast r d e f a) := by
  unfold checkLast; infer_instance

-- At each exponent stop if the partial cofactor already exceeds the bound.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem larger {r d e f a b c t y : ℕ} (hr : r = 97 ∨ r = 101 ∨ r = 103 ∨ r = 107)
    (hm : factor r d e f a b c ≤ 3400000)
    (he : num r * factor r d e f a b c * t + 1 = reduced (six r d e f a b c) * y)
    (hl : base r * factor r d e f a b c * t < 10^21) :
    ((d = 0 ∧ r = 97) ∨ (d = 0 ∧ r = 101) ∨ (d = 1 ∧ r = 101) ∨ (d = 0 ∧ r = 107)) ∧ e = 0 ∧ f = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  have pos : 0 < r := by omega
  have fp : 0 < factor r d e f a b c := by unfold factor; positivity
  have low : ∀ n : ℕ, n ∣ factor r d e f a b c → n ≤ 3400000 := fun _ h => (Nat.le_of_dvd fp h).trans hm
  have hd' : d < 6 := by
    by_contra! h
    have hh := low (13^6) (dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left (pow_dvd_pow 13 h) _)) _)) _)) _)) _)
    exact absurd hh (by decide)
  have he' : e < 6 := by
    by_contra! h
    have hh := low (19^6) (dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 19 h) _) _)) _)) _)) _)
    exact absurd hh (by decide)
  have hf' : f < 5 := by
    by_contra! h
    have hh := low (23^5) (dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 23 h) _) _)) _)) _)
    exact absurd hh (by decide)
  have ha' : a < 4 := by
    by_contra! h
    have hh := low (43^4) (dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 43 h) _) _)) _)
    exact absurd hh (by decide)
  have hb' : b < 4 := by
    by_contra! h
    have hh := low (71^4) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 71 h) _) _)
    exact absurd hh (by decide)
  have hc' : c < 4 := by
    by_contra! h
    have hh := low (r^4) (dvd_mul_of_dvd_right (pow_dvd_pow r h) _)
    have := Nat.pow_le_pow_left (by omega : 97 ≤ r) 4
    omega
  have tab : ∀ d ∈ range 6, ∀ e ∈ range 6, 13^d * 19^e ≤ 3400000 →
      ∀ f ∈ range 5, 13^d * 19^e * 23^f ≤ 3400000 →
      ∀ a ∈ range 4, 13^d * 19^e * 23^f * 43^a ≤ 3400000 →
      checkLast r d e f a := by
    rcases hr with rfl|rfl|rfl|rfl <;> decide +kernel
  unfold checkLast at tab
  refine (tab d (mem_range.mpr hd') e (mem_range.mpr he') (low _ ?_)
    f (mem_range.mpr hf') (low _ ?_) a (mem_range.mpr ha') (low _ ?_)
    b (mem_range.mpr hb') (low _ ?_) c (mem_range.mpr hc') hm).resolve_right ?_
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  · exact dvd_mul_right ..
  intro bad
  have hbase : 15*num r = base r := by unfold num base B; ring
  exact ruled bad he (by rw [← mul_assoc, hbase]; exact hl)

-- For the surviving prefixes, solve for the product and divisor sum of
-- the last two prime powers. At most twenty-four pairs of values remain.
private def impossible (m t y i j : ℕ) : Bool :=
  (List.range m).all fun x => (List.range m).all fun z =>
    decide (x^(i+1)*z^(j+1) % m = t % m → geom x (i+1)*geom z (j+1) % m ≠ y % m)

private def moduli : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, 97, 0, 0 => [2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3]
  | 0, 97, 1, 0 => [2, 4, 2, 3, 2, 3, 2, 8, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3]
  | 0, 97, 1, 1 => [3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2]
  | 0, 97, 2, 0 => [2, 4, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3]
  | 0, 97, 2, 1 => [2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3]
  | 0, 97, 3, 0 => [2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3]
  | 0, 101, 0, 0 => [4, 2, 3, 2, 4, 2, 7, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 9, 2, 3, 2, 5, 2]
  | 0, 101, 1, 0 => [3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 23, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 5, 2]
  | 0, 101, 1, 1 => [2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3]
  | 0, 101, 2, 0 => [3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 9, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 5, 2]
  | 0, 101, 2, 1 => [4, 2, 3, 2, 4, 2, 7, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 9, 2, 3, 2, 7, 2]
  | 0, 101, 3, 0 => [4, 2, 5, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 9, 2, 4, 2, 3, 2]
  | 1, 101, 0, 0 => [2, 5, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3]
  | 1, 101, 1, 0 => [2, 8, 2, 3, 2, 9, 2, 4, 2, 3, 2, 4, 2, 19, 2, 3, 2, 8, 2, 4, 2, 3, 2, 4]
  | 1, 101, 1, 1 => [4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2]
  | 1, 101, 2, 0 => [2, 17, 2, 3, 2, 8, 2, 4, 2, 3, 2, 4, 2, 8, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4]
  | 1, 101, 2, 1 => [2, 5, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3]
  | 1, 101, 3, 0 => [2, 3, 2, 4, 2, 9, 2, 3, 2, 8, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 5, 2, 4]
  | 0, 107, 0, 0 => [2, 4, 2, 3, 2, 4, 2, 16, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 7]
  | 0, 107, 1, 0 => [2, 3, 2, 4, 2, 16, 2, 3, 2, 11, 2, 4, 2, 3, 2, 4, 2, 7, 2, 3, 2, 5, 2, 4]
  | 0, 107, 1, 1 => [3, 2, 5, 2, 5, 2, 3, 2, 5, 2, 5, 2, 3, 2, 5, 2, 7, 2, 3, 2, 5, 2, 5, 2]
  | 0, 107, 2, 0 => [2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 7, 2, 3, 2, 9, 2, 4, 2, 3, 2, 4, 2, 9]
  | 0, 107, 2, 1 => [2, 4, 2, 3, 2, 4, 2, 8, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 7]
  | 0, 107, 3, 0 => [2, 5, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3]
  | _, _, _, _ => []

private def t₀ : ℕ → ℕ → ℕ
  | 0, 97 => 1209575915
  | 0, 101 => 749214127
  | 1, 101 => 2510681515
  | 0, 107 => 539118817
  | _, _ => 0

private def y₀ : ℕ → ℕ → ℕ
  | 0, 97 => 1219230869
  | 0, 101 => 755499742
  | 1, 101 => 2517910483
  | 0, 107 => 543940847
  | _, _ => 0

private def tailProduct (d r j : ℕ) := t₀ d r + coeff d r * j
private def tailSum (d r j : ℕ) := y₀ d r + mNum d r * j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem table {d r : ℕ} (hr : (d = 0 ∧ r = 97) ∨ (d = 0 ∧ r = 101) ∨ (d = 1 ∧ r = 101) ∨ (d = 0 ∧ r = 107)) :
    ∀ w ∈ range 24, ∀ i ∈ range 4, ∀ j ∈ range 2, j ≤ i → i+j ≤ 3 →
      let m := (moduli d r i j).getD w 0
      0 < m ∧ impossible m (tailProduct d r w) (tailSum d r w) i j = true := by
  rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

private theorem geom_mod {x y m : ℕ} (h : x ≡ y [MOD m]) (a : ℕ) : geom x a ≡ geom y a [MOD m] := by
  induction a with
  | zero => exact Nat.ModEq.refl _
  | succ a ih => rw [geom, geom]; exact ih.add (h.pow _)

private theorem obstruct {d r w i j : ℕ} (hr : (d = 0 ∧ r = 97) ∨ (d = 0 ∧ r = 101) ∨ (d = 1 ∧ r = 101) ∨ (d = 0 ∧ r = 107)) (hw : w < 24) (p q : ℕ)
    (hij : i+j ≤ 3) (hji : j ≤ i)
    (ht : tailProduct d r w = p^(i+1)*q^(j+1))
    (hy : tailSum d r w = geom p (i+1)*geom q (j+1)) : False := by
  obtain ⟨hm, h⟩ := table hr w (mem_range.mpr hw) i (mem_range.mpr (by omega))
    j (mem_range.mpr (by omega)) hji hij
  let m := (moduli d r i j).getD w 0
  have check := List.all_eq_true.mp (List.all_eq_true.mp h (p%m)
    (List.mem_range.mpr (Nat.mod_lt _ hm))) (q%m) (List.mem_range.mpr (Nat.mod_lt _ hm))
  have hp : p%m ≡ p [MOD m] := Nat.mod_mod ..
  have hq : q%m ≡ q [MOD m] := Nat.mod_mod ..
  rw [ht, hy] at check
  exact of_decide_eq_true check ((hp.pow _).mul (hq.pow _)) ((geom_mod hp _).mul (geom_mod hq _))

private theorem residueClass {d r t y : ℕ} (hr : (d = 0 ∧ r = 97) ∨ (d = 0 ∧ r = 101) ∨ (d = 1 ∧ r = 101) ∨ (d = 0 ∧ r = 107))
    (hs : mBase d r * t < 10^21) (he : mNum d r * t + 1 = coeff d r * y) :
    ∃ j < 24, tailProduct d r j = t ∧ tailSum d r j = y := by
  have data : t₀ d r < coeff d r ∧ Nat.gcd (coeff d r) (mNum d r) = 1 ∧
      mNum d r * t₀ d r + 1 = coeff d r * y₀ d r ∧ 10^21 ≤ mBase d r * tailProduct d r 24 := by
    rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
  obtain ⟨lt, cop, base_eq, max_bound⟩ := data
  have hmod : mNum d r * t + 1 ≡ mNum d r * t₀ d r + 1 [MOD coeff d r] := by
    rw [he, base_eq]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  have rem := Nat.ModEq.cancel_left_of_coprime cop
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hmod)
  let j := t / coeff d r
  have tr : tailProduct d r j = t := by
    unfold Nat.ModEq at rem
    rw [Nat.mod_eq_of_lt lt] at rem
    unfold tailProduct j
    rw [← rem, Nat.mod_add_div]
  refine ⟨j, ?_, tr, ?_⟩
  · by_contra! h
    have tl : tailProduct d r 24 ≤ t := (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _).trans tr.le
    exact (not_le_of_gt hs) (max_bound.trans (Nat.mul_le_mul_left _ tl))
  · apply Nat.eq_of_mul_eq_mul_left ((Nat.zero_le _).trans_lt lt)
    rw [← he, ← tr]
    unfold tailSum tailProduct
    rw [mul_add, ← base_eq, mul_add]
    ring

private theorem noThirty {d r p q i j : ℕ} (hr : (d = 0 ∧ r = 97) ∨ (d = 0 ∧ r = 101) ∨ (d = 1 ∧ r = 101) ∨ (d = 0 ∧ r = 107))
    (hp : 112 ≤ p) (hcp : p ≤ q)
    (hs : mBase d r * (p^(i+1)*q^(j+1)) < 10^21)
    (he : mNum d r * (p^(i+1)*q^(j+1)) + 1 = coeff d r * (geom p (i+1)*geom q (j+1))) : False := by
  obtain ⟨w, hw, tr, yr⟩ := residueClass hr hs he
  have sum : i+j ≤ 3 := by
    by_contra! hh
    have low := Nat.mul_le_mul (le_refl (p^(i+1))) (Nat.pow_le_pow_left hcp (j+1))
    rw [← pow_add] at low
    have high := (Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 6 ≤ i+1+(j+1))).trans low
    have lowM : 20000000000 ≤ mBase d r := by rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
    exact absurd ((Nat.mul_le_mul lowM ((Nat.pow_le_pow_left hp 6).trans high)).trans_lt hs) (by decide)
  rcases le_total j i with hj|hi
  · exact obstruct hr hw p q sum hj tr yr
  · exact obstruct hr hw q p (by omega) hi (by rw [tr, mul_comm]) (by rw [yr, mul_comm])

private def core (r d e f a b c : ℕ) : ℕ :=
  3*5*13^(d+1)*19^(e+1)*23^(f+1)*43^(a+1)*71^(b+1)*r^(c+1)

private theorem core_pos {r : ℕ} (rl : 97 ≤ r) (d e f a b c : ℕ) : 0 < core r d e f a b c := by
  have : 0 < r := by omega
  unfold core; positivity

private theorem core0 (r : ℕ) : core r 0 0 0 0 0 0 = base r := by
  unfold core base B; ring

private theorem core_split (r d e f a b c : ℕ) : core r d e f a b c = base r * factor r d e f a b c := by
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

private theorem core_sum {r : ℕ} (hr : r.Prime) (rl : 97 ≤ r) (d e f a b c : ℕ) :
    ∑ x ∈ (core r d e f a b c).divisors, x =
    24 * geom 13 (d+1) * geom 19 (e+1) * geom 23 (f+1) * geom 43 (a+1) * geom 71 (b+1) * geom r (c+1) := by
  have sp : Nat.Prime 71 := by decide
  unfold core
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)*43^(a+1)*71^(b+1)) (r^(c+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals exact (hr.coprime_iff_not_dvd.mpr (fun d => by
      have := Nat.le_of_dvd (by omega) d; omega)).symm)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)*43^(a+1)) (71^(b+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)) (43^(a+1)) from by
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
    geom_eq (by decide : Nat.Prime 23), geom_eq (by decide : Nat.Prime 43),
    geom_eq sp, geom_eq hr]
  have e3 : ∑ x ∈ Nat.divisors 3, x = 4 := by decide
  have e5 : ∑ x ∈ Nat.divisors 5, x = 6 := by decide
  rw [e3,e5]

private theorem calc_sum {r : ℕ} (hr : r.Prime) (rl : 97 ≤ r) (d e f a b c : ℕ) :
    ∑ x ∈ (core r d e f a b c).divisors, x = 6 * six r d e f a b c := by
  rw [core_sum hr rl]
  unfold six
  simp only [← mul_assoc]
  rfl

private theorem core_coprime {r p : ℕ} (rl : 97 ≤ r) (hp : p.Prime) (hl : r+2 ≤ p)
    (d e f a b c : ℕ) : (core r d e f a b c).Coprime p := by
  have hh := coprime_base rl hp hl
  rw [← core0] at hh
  unfold core at hh ⊢
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _)] at hh ⊢
  exact hh

private theorem sigma_lt {n d : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : ∑ x ∈ d.divisors, x < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd,lt⟩)
  unfold Nat.Deficient at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega

private theorem prime_bound {r d e f a b c p q i j : ℕ} (hr : r = 97 ∨ r = 101 ∨ r = 103 ∨ r = 107)
    (rl : 97 ≤ r)
    (hrp : r.Prime) (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p)
    (hd : ∀ x ∈ (core r d e f a b c*p^(i+1)*q^(j+1)).properDivisors, x.Deficient) :
    112 ≤ p := by
  have dv := core_dvd (r := r) (Nat.zero_le d) (Nat.zero_le e) (Nat.zero_le f)
    (Nat.zero_le a) (Nat.zero_le b) (Nat.zero_le c)
  have h := mul_dvd_mul dv (pow_dvd_pow p (Nat.succ_le_succ (Nat.zero_le i)))
  have lower := Nat.le_of_dvd (Nat.mul_pos (core_pos rl ..) (pow_pos hp.pos _)) h
  have hq' := one_lt_pow₀ hq.one_lt (by omega : j+1 ≠ 0)
  have t := sigma_lt hd (dvd_mul_of_dvd_left h _) (lower.trans_lt
    (lt_mul_of_one_lt_right (Nat.mul_pos (core_pos rl ..) (pow_pos hp.pos _)) hq'))
  rw [((core_coprime rl hp hp₀ 0 0 0 0 0 0).pow_right 1).sum_divisors_mul, core_sum hrp rl, geom_eq hp] at t
  simp only [geom, Nat.zero_add, pow_one, core] at t
  rcases hr with rfl | rfl | rfl | rfl <;> omega

private theorem bounds {r p q k : ℕ} (hp : 112 ≤ p) (hq : 112 ≤ q) (rl : 97 ≤ r) (hk : 0 < k)
    (hs : base r*p*q*k < 10^21) : k ≤ 3400000 ∧ q ≤ 400000000 := by
  have high := (Nat.le_mul_of_pos_right (base r*p*q) hk).trans_lt hs
  have bp : 2800000000000 ≤ base r * p :=
    le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left (B*71) rl) hp)
  have low := Nat.mul_le_mul_right k (Nat.mul_le_mul bp hq)
  have ql := Nat.mul_le_mul_right q bp
  constructor
  · have ht := low.trans_lt hs; omega
  have ht := ql.trans_lt high
  omega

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

private theorem lower {r d e f a b c p q i j : ℕ}
    (hsml : r = 97 ∨ r = 101 ∨ r = 103 ∨ r = 107)
    (hp : 112 ≤ p) (hcp : p ≤ q) (hfac : factor r d e f a b c ≤ 3400000)
    (hs : base r * factor r d e f a b c * (p^(i+1)*q^(j+1)) < 10^21)
    (he : 6 * six r d e f a b c * (geom p (i+1)*geom q (j+1)) =
      2*(base r * factor r d e f a b c * (p^(i+1)*q^(j+1))) + 30) : False := by
  let t := p^(i+1)*q^(j+1)
  let y := geom p (i+1)*geom q (j+1)
  have hbase : 2*base r = 30*num r := by unfold base B num; ring
  have he' : 6 * (six r d e f a b c * y) = 30 * (num r * factor r d e f a b c * t) + 30 := by
    simpa only [← mul_assoc, t, y, hbase] using he
  have claim : six r d e f a b c * y = 5*(num r * factor r d e f a b c * t + 1) := by omega
  obtain ⟨w, hw⟩ := reduce5 claim
  obtain ⟨h6, rfl, rfl, rfl, rfl, rfl⟩ := larger hsml hfac hw hs
  rw [show factor r d 0 0 0 0 0 = 13^d by simp [factor]] at hs claim
  have key : six r d 0 0 0 0 0 = 5 * coeff d r := by
    rcases h6 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  rw [key, mul_assoc] at claim
  exact noThirty h6 hp hcp hs (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) claim.symm)

private theorem not_weird {r d e f a b c p q i j : ℕ} (hr : r.Prime)
    (path : r = 97 ∨ r = 101 ∨ r = 103 ∨ r = 107)
    (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p)
    (hlt : p < q) (hs : core r d e f a b c*p^(i+1)*q^(j+1) < 10^21)
    (hw : (core r d e f a b c*p^(i+1)*q^(j+1)).Weird)
    (hd : ∀ v ∈ (core r d e f a b c*p^(i+1)*q^(j+1)).properDivisors, v.Deficient) : False := by
  have rl : 97 ≤ r := by omega
  have ru : r ≤ 107 := by omega
  let k := factor r d e f a b c * p^i * q^j
  let n := core r d e f a b c*p^(i+1)*q^(j+1)
  have nk : n = base r*p*q*k := by unfold n k; rw [core_split, pow_succ, pow_succ q]; ring
  have kp : 0 < k := by
    have hp' := hp.pos
    have hq' := hq.pos
    have : 0 < r := by omega
    unfold k factor
    positivity
  have pl := prime_bound (d:=d) (e:=e) (f:=f) (a:=a) (b:=b) (c:=c) (i:=i) (j:=j) path rl hr hp hq hp₀ hd
  obtain ⟨ku, qu⟩ := bounds pl (pl.trans hlt.le) rl kp (nk ▸ (show n < 10^21 from hs))
  have hfac : factor r d e f a b c ≤ 3400000 := by
    have dv : factor r d e f a b c ∣ k := dvd_mul_of_dvd_left (dvd_mul_right ..) _
    exact (Nat.le_of_dvd kp dv).trans ku
  have cp := (core_coprime rl hp hp₀ d e f a b c).pow_right (i+1)
  have cq := Nat.coprime_mul_iff_left.mpr ⟨core_coprime rl hq (hp₀.trans hlt.le) d e f a b c,
    ((Nat.coprime_primes hp hq).mpr hlt.ne).pow_left (i+1)⟩
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_lt hw.1
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
    omega
  have hi : z+1 ≤ 2*base r*p*k := by
    have u := upper (Nat.mul_pos (core_pos rl ..) (pow_pos hp.pos _)) hq cq hd excess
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
    rw [calc_sum hr rl, core_split] at excess
    exact lower path pl hlt.le hfac hs excess
  have ck : k.Coprime 15 := by
    have cp' := (coprime_B hp (by omega)).coprime_dvd_left (by decide : 15 ∣ B)
    have cq' := (coprime_B hq (by omega)).coprime_dvd_left (by decide : 15 ∣ B)
    have cr : Nat.Coprime 15 r := (coprime_B hr (by omega)).coprime_dvd_left (by decide : 15 ∣ B)
    have cs : Nat.Coprime 15 71 := by decide
    apply Nat.Coprime.symm
    unfold k factor
    exact ((((((((show Nat.Coprime 15 13 by decide).pow_right d).mul_right
      ((show Nat.Coprime 15 19 by decide).pow_right e)).mul_right
        ((show Nat.Coprime 15 23 by decide).pow_right f)).mul_right
        ((show Nat.Coprime 15 43 by decide).pow_right a)).mul_right
        (cs.pow_right b)).mul_right (cr.pow_right c)).mul_right (cp'.pow_right i)).mul_right (cq'.pow_right j)
  have odd : Odd n := by
    rw [nk]
    have rOdd : Odd r := hr.odd_of_ne_two (by omega)
    have hpOdd := hp.odd_of_ne_two (by omega)
    have hqOdd := hq.odd_of_ne_two (by omega)
    have so : Odd 71 := by decide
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
    rw [(cq.pow_right (j+1)).sum_divisors_mul, cp.sum_divisors_mul, core_sum hr rl]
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
  refine ⟨Nat.mul_pos (Nat.mul_pos (core_pos rl ..) (pow_pos hp.pos _)) (pow_pos hq.pos _),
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
  [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(23,1,false),(43,1,false)]

private abbrev more (s : ℕ) := slots ++ [(s,1,false)]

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

private theorem push {ss : List (ℕ × ℕ × Bool)} {xs ys : List (ℕ × ℕ)} {r h n : ℕ}
    (hr : r.Prime) (hh : 0 < h) (hx : List.Forall₂ Fits ss xs) (hy : after ys (r+2))
    (hl : ys.length = n) (H : closes (ss ++ [(r,1,false)]) (r+2) n) :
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

private theorem remaining (h73 : closes (more 71 ++ [(73,1,false)]) 75 2)
    (h79 : closes (more 71 ++ [(79,1,false)]) 81 2)
    (h83 : closes (more 71 ++ [(83,1,false)]) 85 2)
    (h89 : closes (more 71 ++ [(89,1,false)]) 91 2)
    (h109 : closes (more 71) 109 3) : closes (more 71) 73 3 := by
  intro xs ys ht
  obtain ⟨hx, hy, hl⟩ := ht
  obtain ⟨⟨r,h⟩,ys,rfl,hlen⟩ := List.length_eq_succ_iff.mp hl
  simp only [after, List.foldr_cons] at hy
  obtain ⟨lo, h₂, hr, ho, hh, hy⟩ := hy
  change after ys (r+2) at hy
  by_cases hu : 109 ≤ r
  · exact h109 _ _ ⟨hx, ⟨hu,h₂,hr,ho,hh,hy⟩, hl⟩
  have tab : ∀ v ∈ Ico 73 109, Nat.Prime v →
      v = 73 ∨ v = 79 ∨ v = 83 ∨ v = 89 ∨ v = 97 ∨ v = 101 ∨ v = 103 ∨ v = 107 := by decide +kernel
  rcases tab r (mem_Ico.mpr ⟨lo,by omega⟩) hr with rfl|rfl|rfl|rfl|path
  · exact push hr hh hx hy hlen h73
  · exact push hr hh hx hy hlen h79
  · exact push hr hh hx hy hlen h83
  · exact push hr hh hx hy hlen h89
  obtain ⟨⟨p,i⟩,⟨q,j⟩,rfl⟩ := List.length_eq_two.mp hlen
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
  intro _
  dsimp only
  intro hs hw hd
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, pow_one, mul_one, ← mul_assoc] at hs hw hd
  exact not_weird hr path hp hq hp₀ (by omega)
    (d:=d) (e:=e) (f:=f) (a:=a) (b:=b) (c:=c) (i:=i) (j:=j) hs hw hd

end OMA.Branch4371

open OMA.Branch4371

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  change (closes (more 67) 69 3 ∧ closes slots 73 4 ∧
    closes (more 71 ++ [(73,1,false)]) 75 2 ∧ closes (more 71 ++ [(79,1,false)]) 81 2 ∧
    closes (more 71 ++ [(83,1,false)]) 85 2 ∧ closes (more 71 ++ [(89,1,false)]) 91 2 ∧
    closes (more 71) 109 3) → closes slots 63 4
  rintro ⟨h67,hcut,h73,h79,h83,h89,h109⟩ xs ys ⟨hx,hy,hl⟩
  obtain ⟨⟨s,h⟩,ys,rfl,hlen⟩ := List.length_eq_succ_iff.mp hl
  simp only [after, List.foldr_cons] at hy
  obtain ⟨lo,h₂,hs,ho,hh,hy⟩ := hy
  change after ys (s+2) at hy
  by_cases hu : 73 ≤ s
  · exact hcut _ _ ⟨hx, ⟨hu,h₂,hs,ho,hh,hy⟩, hl⟩
  apply push hs hh hx hy hlen
  have tab : ∀ s ∈ Finset.Ico 63 73, Nat.Prime s → s = 67 ∨ s = 71 := by decide +kernel
  rcases tab s (Finset.mem_Ico.mpr ⟨lo,by omega⟩) hs with rfl|rfl
  · exact h67
  · exact remaining h73 h79 h83 h89 h109
