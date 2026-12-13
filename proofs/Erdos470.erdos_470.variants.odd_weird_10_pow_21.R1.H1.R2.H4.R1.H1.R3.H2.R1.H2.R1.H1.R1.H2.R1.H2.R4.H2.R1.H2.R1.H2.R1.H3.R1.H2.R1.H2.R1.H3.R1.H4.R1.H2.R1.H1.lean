import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
import Mathlib.Tactic

/- The 43 and 53 branch

The three cuts leave seven primes between 101 and 131. This adapts the
43 and 59 case of @para1lel and the method of Fang, arXiv:2207.12906.
By deficiency, the penultimate prime is at least 170, so repeated factors
contribute at most 1800000. A scaled interval of subset sums handles
large excess. At excess 30, only five squarefree cores and one with 13
squared survive a first sieve. For each, at most forty pairs of values
remain for the product and divisor sum of the two final prime powers.
-/
namespace OMA.Branch4353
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
private def base (r : ℕ) := B * 53 * r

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

private theorem coprime_base {r p : ℕ} (rl : 101 ≤ r)
    (hp : p.Prime) (hl : r+2 ≤ p) : (base r).Coprime p := by
  have sp : Nat.Prime 53 := by decide
  exact ((coprime_B hp (by omega)).mul_left ((Nat.coprime_primes sp hp).mpr (by omega))).mul_left
    (hp.coprime_iff_not_dvd.mpr (fun d => by
      have := Nat.le_of_dvd (by omega : 0 < r) d; omega)).symm

set_option maxRecDepth 4096 in
private theorem first_cover : Covers (B*53).properDivisors 181000000 := by
  apply cover_checked (P := [3,5,13,19,23,43,53])
  all_goals decide +kernel

private theorem prefix_cover {r : ℕ} (hr : r.Prime) (rl : 101 ≤ r) (ru : r ≤ 131) :
    Covers (base r).properDivisors (180000000*r) := by
  have sp : Nat.Prime 53 := by decide
  have hc : (B*53).Coprime r := (coprime_B hr (by omega)).mul_left ((Nat.coprime_primes sp hr).mpr (by omega))
  have hd : ∀ x ∈ (B*53).properDivisors, x ∣ B*53 := fun _ h => (Nat.mem_properDivisors.mp h).1
  have cov := (first_cover).scale (first_cover) (by decide) hr.pos (by omega) (scaled_disjoint hd hr hc)
  intro z lo hi
  refine (cov.mono ?_) z lo (by omega)
  intro x hx
  refine Nat.mem_properDivisors.mpr ⟨extend_scaled hd (dvd_refl _) x hx, ?_⟩
  rcases mem_union.mp hx with h | h
  · exact (Nat.mem_properDivisors.mp h).2.trans_le (Nat.le_mul_of_pos_right _ hr.pos)
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  exact Nat.mul_lt_mul_of_pos_right (Nat.mem_properDivisors.mp hd).2 hr.pos

private theorem blocks {r p q : ℕ} (hr : r.Prime) (rl : 101 ≤ r)
    (ru : r ≤ 131) (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p) (hlt : p < q) (hu : q ≤ 400000000) :
    Covers (base r*p*q).properDivisors (2*base r*p + 31) := by
  let M := base r
  have mp : 0 < M := by unfold M base B; omega
  have hcov := prefix_cover hr rl ru
  have cp := coprime_base rl hp hp₀
  have cq := Nat.coprime_mul_iff_left.mpr
    ⟨coprime_base rl hq (hp₀.trans hlt.le), (Nat.coprime_primes hp hq).mpr hlt.ne⟩
  have base_dvd : ∀ d ∈ M.properDivisors, d ∣ M := fun _ h => (Nat.mem_properDivisors.mp h).1
  have bound : 5*(M*p) ≤ 9*((180000000*r-31)*p) := by
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right p (by unfold M base B; omega)
  have bound' := Nat.mul_le_mul_left (180000000*r-31) hlt.le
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

private theorem residue {k z : ℕ} (hk : k.Coprime 15) (hne : k ≠ 1) (hu : k ≤ 1800000)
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
  have small_cover : Covers B.properDivisors 1800000 := cover_checked (P := [3,5,13,19,23,43])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨T, ht, e⟩ := small_cover z (by omega) (by omega)
  exact ⟨T, ht.trans Nat.properDivisors_subset_divisors,
    fun x h d => hd (d.trans (Nat.mem_properDivisors.mp (ht h)).1), e⟩

private theorem lift_blocks {k r p q : ℕ} (hr : r.Prime) (rl : 101 ≤ r) (ru : r ≤ 131) (kp : 0 < k)
    (ku : k ≤ 1800000) (ck : k.Coprime 15) (hp : p.Prime) (hq : q.Prime)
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

private def factor (r d e f a b c : ℕ) := 13^d * 19^e * 23^f * 43^a * 53^b * r^c
private def six (r d e f a b c : ℕ) := 4 * geom 13 (d+1) * geom 19 (e+1) * geom 23 (f+1) * geom 43 (a+1) * geom 53 (b+1) * geom r (c+1)
private def coeff (d r : ℕ) := 4 * geom 13 (d+1) * 4 * 24 * 44 * 54 * (1+r)
private def reduced (n : ℕ) := if 5 ∣ n then n/5 else n
private def num (r : ℕ) := 244283 * 53 * r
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

private def w101 : ℕ → ℕ
  | 19 => 113474168839
  | 23 => 19864571843
  | 43 => 8574157327
  | 53 => 40282225937
  | 101 => 20232243617
  | 169 => 135076319869
  | 247 => 1015163991907
  | 299 => 278641523471
  | 361 => 108060170941
  | 437 => 1510767032465
  | 559 => 26838447499
  | 689 => 159470738453
  | 817 => 3781121654677
  | 989 => 785123723465
  | 1007 => 6335390157515
  | 1219 => 29031809815
  | 1313 => 497602522853
  | 1849 => 1515997227949
  | 1919 => 506701633019
  | 2197 => 2422874148913
  | 2279 => 498240068531
  | 2323 => 2384773367815
  | 2809 => 2998564007149
  | 3211 => 769502344495
  | 3887 => 2670176971403
  | 4343 => 2673313474403
  | 4693 => 202671167857
  | 5353 => 2821592751421
  | 5681 => 3902646896213
  | 6859 => 31673491577839
  | 7267 => 8694998213623
  | 8303 => 4769842006091
  | 8957 => 8755441316393
  | 10201 => 5523634860685
  | 10621 => 9854314549417
  | 12167 => 878449754771
  | 12857 => 8980737768173
  | 13091 => 32264559684407
  | 15523 => 6395883609271
  | 15847 => 17143070383795
  | 17069 => 14696948390969
  | 18791 => 63005323022675
  | 19133 => 23506956648809
  | 23161 => 147815472866029
  | 24037 => 1440975639073
  | 24947 => 24834055875623
  | 28561 => 13983462065077
  | 29627 => 22033510266815
  | 30199 => 283412598883
  | 35131 => 43529268145471
  | 36461 => 33454108110713
  | 36517 => 8176463640673
  | 41743 => 85185473574187
  | 42527 => 23418226694363
  | 43301 => 56452855653473
  | 44137 => 116473056516541
  | 50531 => 2098017314039
  | 52417 => 67125870834373
  | 53371 => 1622261169919
  | 56459 => 68958095902511
  | 61009 => 57714253140469
  | 64607 => 56101505211803
  | 69589 => 90272207878129
  | 73853 => 8265855317417
  | 79507 => 59337664258951
  | 82517 => 498170297837297
  | 89167 => 105097511717611
  | 94471 => 5136505768723
  | 97997 => 64193063214233
  | 99889 => 5993598937045
  | 101707 => 369769951684975
  | 107939 => 91725286963127
  | 116441 => 18710941968269
  | 120787 => 40959168703303
  | 123119 => 116464139840459
  | 130321 => 64255978680373
  | 132613 => 11233795382401
  | 138073 => 68640981904141
  | 148877 => 122099017210073
  | 157757 => 749857013918057
  | 158171 => 73370101693727
  | 167141 => 112638654821921
  | 170183 => 200773200424019
  | 186749 => 118543554254249
  | 193819 => 503813655940831
  | 201799 => 114993558449875
  | 206011 => 257941517031871
  | 221897 => 119273408771549
  | 230179 => 215175510922039
  | 231173 => 973667780661761
  | 234623 => 26583412780283
  | 244283 => 924131618643935
  | 248729 => 157751448464333
  | 283709 => 21274190659049
  | 294937 => 1085613239995213
  | 301093 => 1483267663830145
  | 312481 => 40000581566821
  | 324311 => 298624755286019
  | 357029 => 414120061384289
  | 363527 => 1883144587351571
  | 371293 => 360903402098761
  | 385151 => 347853688596731
  | 392587 => 202358032150063
  | 438643 => 28799047932967
  | 440059 => 105666185412223
  | 456703 => 218300055311227
  | 473993 => 211721220570653
  | 474721 => 616599821910181
  | 523181 => 128379278163641
  | 540653 => 27222367933433
  | 542659 => 1154268667518487
  | 552851 => 334420051682951
  | 562913 => 1374595959572837
  | 573781 => 3149632143219985
  | 644851 => 438397881943975
  | 656903 => 286171527709715
  | 667489 => 602908700134309
  | 681421 => 435590938585753
  | 692759 => 2672390478890435
  | 693823 => 861961988550715
  | 733967 => 517432494857003
  | 793117 => 826836625938313
  | 808013 => 25932404073497
  | 822719 => 311851293056699
  | 838603 => 1022998526191
  | 839891 => 122509347855431
  | 904657 => 485589695466613
  | 960089 => 5165630391446093
  | 995923 => 6352079806294183
  | 1014049 => 1090246845995749
  | 1030301 => 37899667596041
  | 1033591 => 1329733141887715
  | 1072721 => 755415134381813
  | 1159171 => 176231963508439
  | 1227533 => 285995871810137
  | 1228123 => 871615870383007
  | 1228867 => 140093468070295
  | 1273961 => 40747899230141
  | 1298557 => 656350925000905
  | 1322191 => 2946121838040043
  | 1403207 => 1301359163222483
  | 1510633 => 9708883072149565
  | 1513733 => 1124501489020289
  | 1567823 => 537063011799275
  | 1570231 => 1849141763267491
  | 1600547 => 1604313391237559
  | 1694173 => 581223750205129
  | 1723969 => 785677946379589
  | 1794949 => 11265431690819713
  | _ => 0

private def w103 : ℕ → ℕ
  | 103 => 6361688969
  | 1339 => 260637972077
  | 1957 => 1165285372787
  | 2369 => 2996404251487
  | 4429 => 4001522830619
  | 5459 => 3535231586437
  | 17407 => 7416991383521
  | 25441 => 124988038287743
  | 30797 => 8251710157723
  | 37183 => 23128071857441
  | 45011 => 284015071441285
  | 57577 => 74836900646855
  | 70967 => 31684203459673
  | 84151 => 435946838157401
  | 101867 => 124500121352029
  | 103721 => 400076629835527
  | 125557 => 6396786026819
  | 190447 => 68097916196561
  | 226291 => 244645574000165
  | 234737 => 266105708763151
  | 289327 => 67214888020241
  | 330733 => 219735971588795
  | 400361 => 428496537789127
  | 483379 => 410591347126373
  | 585143 => 1350220704326905
  | 706477 => 1021080155442299
  | 748501 => 211617420943907
  | 855209 => 1003760856796039
  | 922571 => 712481942953597
  | 1092727 => 63536014651289
  | 1093963 => 88994496670973
  | 1253201 => 383494235649391
  | 1324271 => 656536240346641
  | 1348373 => 6466651427835619
  | 1598869 => 419948692638179
  | 1632241 => 1515125520665807
  | _ => 0

private def w107 : ℕ → ℕ
  | 13 => 5275991191
  | 19 => 61059827977
  | 23 => 8402713997
  | 43 => 3255308929
  | 53 => 67036508255
  | 169 => 112890159667
  | 247 => 128876863981
  | 299 => 164643982721
  | 361 => 140893861363
  | 437 => 1598970925535
  | 559 => 179607556933
  | 689 => 326250832667
  | 817 => 287554690459
  | 989 => 417318228263
  | 1007 => 1639562403845
  | 1219 => 113155159801
  | 1849 => 272860655107
  | 2197 => 450738117439
  | 2279 => 2788662521501
  | 2809 => 2826394826947
  | 3211 => 3621239945569
  | 3887 => 3575377863749
  | 4693 => 2601069776383
  | 5681 => 27704725299611
  | 6859 => 15856882597537
  | 7267 => 9365171587609
  | 8303 => 4591990505093
  | 8957 => 5094687028679
  | 10621 => 3469934668615
  | 11449 => 11496862136707
  | 12167 => 4182005833661
  | 12857 => 17359333543427
  | 13091 => 83457594487769
  | 15523 => 11313673667929
  | 15847 => 17417045472157
  | 18791 => 18825692839517
  | 19133 => 317262287495
  | 23161 => 140526894946243
  | 24037 => 7214603727439
  | 28561 => 5338171140475
  | 29627 => 3862606708433
  | 35131 => 35938815526993
  | 36517 => 34211023673359
  | 41743 => 79654816788901
  | 42527 => 11357703665909
  | 43301 => 3955931689103
  | 50531 => 20947287116057
  | 52417 => 4710179865067
  | 53371 => 32741660134033
  | 61009 => 54918728791867
  | 64607 => 64224996781109
  | 73853 => 72100219577159
  | 79507 => 25298732772745
  | 89167 => 134944192205797
  | 94471 => 80580961779517
  | 97997 => 15911761144919
  | 107939 => 70025846229593
  | 116441 => 133482421834787
  | 120787 => 135039212516809
  | 130321 => 178780504749307
  | 138073 => 124170831045283
  | 148837 => 168560284249039
  | 148877 => 15726227297303
  | 157757 => 281560982248967
  | 158171 => 139103707055729
  | 167141 => 94613850175823
  | 170183 => 64564284168701
  | 201799 => 107232984929149
  | 206011 => 230833564761553
  | 217531 => 272704346853073
  | 231173 => 8407067553263
  | 244283 => 531070835108369
  | 248729 => 241807115355107
  | 263327 => 109351852558709
  | 294937 => 1709340982695523
  | 301093 => 1982943328506895
  | 312481 => 100606507673803
  | 357029 => 214057765460495
  | 363527 => 2264677745626685
  | 371293 => 411827965429159
  | 385151 => 263910831511253
  | 440059 => 251783287169809
  | 456703 => 518862189474901
  | 474721 => 324378141529483
  | 492307 => 484027166218249
  | 523181 => 470904875435447
  | 542659 => 940572062782969
  | 552851 => 242233106259593
  | 562913 => 1222251611021579
  | 606797 => 53326859983319
  | 644851 => 780910385577577
  | 656903 => 195679197217853
  | 667489 => 135468161653387
  | 681421 => 450531671621719
  | 693823 => 670790124521365
  | 793117 => 1034903538227815
  | 808013 => 87876937771991
  | 822719 => 567607427919125
  | 839891 => 722446564209353
  | 960089 => 988307410738595
  | 995923 => 287406466579177
  | 1014049 => 1045869266106187
  | 1033591 => 231076063451245
  | 1159171 => 833841298514233
  | 1225043 => 541404011544905
  | 1227533 => 1675548330051479
  | 1228123 => 325165657990129
  | 1273961 => 1517881589227763
  | 1403207 => 29917433939069
  | 1510633 => 1202709011998579
  | 1513733 => 1138911101835503
  | 1570231 => 1224111960493
  | 1694173 => 1084538763603751
  | 1794949 => 416735456846959
  | _ => 0

private def w109 : ℕ → ℕ
  | 13 => 10234126193
  | 19 => 17657597423
  | 23 => 27781654603
  | 43 => 44900533943
  | 53 => 23719092073
  | 109 => 92276289425
  | 169 => 81493921781
  | 247 => 107836437227
  | 299 => 254378883511
  | 361 => 487439003189
  | 437 => 346939505257
  | 559 => 460482473171
  | 689 => 678417444301
  | 817 => 1060238219597
  | 989 => 392467970401
  | 1007 => 1085147741203
  | 1219 => 1412113962111
  | 1417 => 1665830605973
  | 1849 => 253111921061
  | 2071 => 12399174310475
  | 2197 => 1594979861897
  | 2279 => 2124834668731
  | 2507 => 198521164183
  | 2809 => 3510838638821
  | 3211 => 4240949059799
  | 3887 => 4961230600147
  | 4687 => 4220432111411
  | 4693 => 2910449349833
  | 5681 => 2876602337677
  | 5777 => 2814592701805
  | 6859 => 8392373950871
  | 7267 => 5495850473567
  | 8303 => 4892855401363
  | 8957 => 2493732624577
  | 10621 => 6934046110913
  | 12167 => 11896385119387
  | 12857 => 14456330927077
  | 13091 => 1058147337631
  | 15523 => 20406772394783
  | 15847 => 13482112453307
  | 18421 => 12272822548649
  | 18791 => 23127616416571
  | 19133 => 3658152556033
  | 23161 => 12279429243365
  | 24037 => 4418424328697
  | 26923 => 163837772662199
  | 28561 => 19839092131949
  | 29627 => 36509916641767
  | 32591 => 27434359174195
  | 35131 => 36493596130919
  | 36517 => 33634950786617
  | 39349 => 48589375105001
  | 41743 => 1522194255731
  | 42527 => 56886613542307
  | 43301 => 28070975629369
  | 47633 => 79510087558381
  | 50531 => 2803368184159
  | 52417 => 6705536857277
  | 53371 => 14388092725799
  | 60931 => 22121017043519
  | 61009 => 57286113819821
  | 64607 => 31209354877027
  | 73853 => 5822833549633
  | 75101 => 25381476350689
  | 79507 => 104092079227247
  | 89053 => 14615201154401
  | 89167 => 102862549673267
  | 94471 => 67113059846939
  | 97997 => 65849429090737
  | 107801 => 146050017706501
  | 107939 => 67539941882911
  | 109763 => 119392892620927
  | 116441 => 164180671274629
  | 120787 => 38888025158447
  | 130321 => 153508735803629
  | 132871 => 119504176677275
  | 138073 => 141942699260933
  | 148877 => 78755895995377
  | 157757 => 91789155525505
  | 158171 => 177369897993799
  | 167141 => 189646765819129
  | 170183 => 10662461609563
  | 201541 => 249801633090329
  | 201799 => 178075785900251
  | 206011 => 80429204423399
  | 231173 => 282289578863065
  | 239473 => 116956028225549
  | 244283 => 167544592212919
  | 248411 => 316576126911943
  | 248729 => 146526153258181
  | 294937 => 264539329020485
  | 301093 => 59695022366297
  | 306181 => 84006130610009
  | 312481 => 272275228160669
  | 349999 => 126108678164435
  | 357029 => 91035287532601
  | 363527 => 388986786734107
  | 371293 => 368030193590753
  | 385151 => 384305489465539
  | 423683 => 553749815092543
  | 440059 => 95423326696871
  | 456703 => 302365267684163
  | 474721 => 361531002425309
  | 511537 => 702295428676685
  | 523181 => 405968385092689
  | 542659 => 95274153142655
  | 552851 => 232434174166639
  | 562913 => 282608228891869
  | 619229 => 277626217031425
  | 644851 => 290494721156239
  | 656903 => 262530428939803
  | 667489 => 384118798164701
  | 681421 => 305239589708369
  | 693823 => 973518577149443
  | 747631 => 1560377961647507
  | 792103 => 381870833315963
  | 793117 => 209247129446177
  | 808013 => 397822204264753
  | 822719 => 346053816642691
  | 839891 => 282321557868079
  | 905027 => 1132225180957183
  | 960089 => 1040656603559557
  | 976313 => 1360146859289893
  | 995923 => 377171243215967
  | 1014049 => 415396303736861
  | 1033591 => 205145985311339
  | 1157689 => 6760532917751717
  | 1159171 => 433506848915519
  | 1227533 => 609015569120113
  | 1228123 => 907592721727943
  | 1273961 => 1021264487549749
  | 1295029 => 217709603498729
  | 1326203 => 1278297424786471
  | 1401413 => 213959851509433
  | 1403207 => 1626587027800027
  | 1426919 => 2227650118471867
  | 1510633 => 1784441366650037
  | 1513733 => 819548381249113
  | 1570231 => 898979986437419
  | 1692007 => 1464527419267643
  | 1694173 => 1639156447200353
  | 1727323 => 2134254924456839
  | 1794949 => 1113808793132249
  | _ => 0

private def w113 : ℕ → ℕ
  | 1442897 => 1868998823419577
  | _ => 0

private def w127 : ℕ → ℕ
  | 13 => 6317252195
  | 23 => 4715623057
  | 43 => 67770766997
  | 53 => 77788184011
  | 127 => 31421503865
  | 169 => 99420933167
  | 299 => 297813399445
  | 361 => 151182813935
  | 559 => 882553423529
  | 689 => 846160045879
  | 989 => 1544859647539
  | 1219 => 563221818477
  | 1651 => 1670517055517
  | 1849 => 451684557887
  | 2197 => 3200095662635
  | 2279 => 305847470305
  | 2809 => 3092374046207
  | 2921 => 2929627612399
  | 3887 => 1215816272809
  | 4693 => 6710785104875
  | 5461 => 8567999462123
  | 6731 => 6596633960629
  | 6859 => 34638854331701
  | 7267 => 11918552997389
  | 8303 => 10516503976681
  | 8957 => 8186793848659
  | 12167 => 18172233361537
  | 12857 => 8338570164031
  | 15523 => 18448060832333
  | 15847 => 24593338516961
  | 16129 => 26020479193607
  | 19133 => 2035508767507
  | 21463 => 13217723878481
  | 24037 => 22354633381499
  | 28561 => 21026596730135
  | 29627 => 46641265582885
  | 36517 => 7987647778619
  | 37973 => 45838297761643
  | 42527 => 55495039839769
  | 45847 => 38793938759057
  | 50531 => 59708680664845
  | 52417 => 12870334968263
  | 61009 => 99227947652567
  | 64607 => 25353316037209
  | 70993 => 4684267983575
  | 79507 => 15906029112893
  | 87503 => 23555116699465
  | 89167 => 205022775386057
  | 94471 => 140074576188929
  | 97997 => 72517623974179
  | 107939 => 118302179226445
  | 116441 => 135749065110751
  | 120787 => 72966803952509
  | 125603 => 13271736767245
  | 148877 => 212470997425123
  | 154813 => 127695637953299
  | 157757 => 335409459540115
  | 158171 => 92837806455109
  | 167141 => 35915935049083
  | 201799 => 36536655704897
  | 206011 => 170251992462373
  | 209677 => 49964608405859
  | 234823 => 17087283158081
  | 248729 => 317576532242335
  | 279019 => 261074909768789
  | 289433 => 315831394700191
  | 294937 => 1879443711477791
  | 312481 => 417022410426023
  | 356743 => 105204669328001
  | 357029 => 395028744336187
  | 363527 => 277372079851777
  | 370967 => 416974749107089
  | 371293 => 45542751722675
  | 385151 => 425155588100473
  | 440059 => 434347929431653
  | 474721 => 696099749900903
  | 493649 => 287272697691607
  | 523181 => 391260846635011
  | 552851 => 581358317098813
  | 596011 => 806330620270229
  | 644851 => 164948084107421
  | 656903 => 574485255131905
  | 667489 => 915951468600167
  | 681421 => 221485953914915
  | 693547 => 112395208108949
  | 793117 => 802725135093875
  | 822719 => 187215620302009
  | 839891 => 951209076989053
  | 854837 => 605508615243979
  | 871093 => 516246407304779
  | 922909 => 1087456451990387
  | 1014049 => 728928591918887
  | 1033591 => 14801615194865
  | 1054481 => 1407071622709399
  | 1137539 => 880225080239917
  | 1159171 => 1701677791949741
  | 1228123 => 45204583038149
  | 1273961 => 517519060185583
  | 1403207 => 1368664540196929
  | 1513733 => 2217082993009051
  | 1545209 => 2365089920790271
  | 1570231 => 2549134407963953
  | 1632839 => 1980379992684865
  | _ => 0

private def w131 : ℕ → ℕ
  | 13 => 14235605983
  | 19 => 71494622401
  | 23 => 10017675557
  | 43 => 64677849721
  | 53 => 65115009383
  | 131 => 29381692913
  | 169 => 129802671259
  | 247 => 944389885573
  | 299 => 479140645241
  | 361 => 470032108123
  | 437 => 1103157920231
  | 559 => 436229518621
  | 689 => 60511567427
  | 817 => 2569983915715
  | 989 => 1547178216431
  | 1007 => 1433727302621
  | 1219 => 629882985265
  | 1703 => 735323617397
  | 1849 => 123297087979
  | 2197 => 2744658224455
  | 2279 => 1356973210037
  | 2489 => 12493456694891
  | 2809 => 2716284794539
  | 3013 => 4304230499383
  | 3211 => 3889975671385
  | 3887 => 3901173394973
  | 4693 => 4959304020487
  | 5633 => 1966394067539
  | 5681 => 35686765155395
  | 6859 => 42246053213593
  | 6943 => 6495352990285
  | 7267 => 5090630563153
  | 8303 => 295762966109
  | 8957 => 12650925054863
  | 10621 => 49778583359503
  | 12167 => 17194210641365
  | 12857 => 16392619225835
  | 13091 => 14332736063249
  | 15523 => 5687435908753
  | 15847 => 8751594290101
  | 17161 => 21585768004987
  | 18791 => 13167066209909
  | 19133 => 9466509308495
  | 22139 => 26599772733449
  | 23161 => 86598169976107
  | 24037 => 23181118362583
  | 28561 => 42885927109027
  | 29627 => 12086037935177
  | 32357 => 54138479982167
  | 35131 => 18344445395401
  | 36517 => 42641791249303
  | 39169 => 11377364164051
  | 41743 => 33779845188733
  | 42527 => 45138543703373
  | 43301 => 213977834462999
  | 47291 => 21950182922057
  | 50531 => 53456374366289
  | 52417 => 38839130344723
  | 53371 => 89252898603529
  | 57247 => 452135973865165
  | 61009 => 24695395590499
  | 64607 => 43746267602573
  | 73229 => 72574684259039
  | 73853 => 60549945138959
  | 79507 => 129101945611585
  | 89167 => 358486897733821
  | 90259 => 130932193070401
  | 94471 => 107649951801685
  | 97997 => 148421045091743
  | 107027 => 772745967667265
  | 107939 => 126596777870225
  | 116441 => 7159491137291
  | 120787 => 91485619757953
  | 129559 => 216664093725733
  | 130321 => 195569533776163
  | 131917 => 663414915363103
  | 138073 => 66697389507979
  | 157757 => 977285772032975
  | 158171 => 197145100943081
  | 159689 => 157556991845819
  | 167141 => 67420707811031
  | 170183 => 61173652903445
  | 201799 => 133322010719125
  | 206011 => 348923361946441
  | 223093 => 283553820977575
  | 231173 => 292169038375031
  | 242219 => 286024599743609
  | 244283 => 316798400964329
  | 248729 => 210716105373899
  | 287807 => 333929707050221
  | 294937 => 1984789544394571
  | 298549 => 446837826887527
  | 301093 => 672859171040407
  | 312481 => 377670941247091
  | 326059 => 2302738155829753
  | 357029 => 172741623126935
  | 363527 => 3038095927954517
  | 367979 => 548631377946809
  | 371293 => 56243256982639
  | 385151 => 417920886803501
  | 394703 => 497002028130365
  | 420641 => 283924099636979
  | 440059 => 307074621712009
  | 456703 => 94461846197677
  | 474721 => 6716417363251
  | 509197 => 332179371448543
  | 523181 => 693296780452607
  | 542659 => 1482316033694257
  | 552851 => 911756257798721
  | 562913 => 2367400088090291
  | 614783 => 584270049458477
  | 644851 => 692290707359521
  | 656903 => 820567611662933
  | 667489 => 937350457420339
  | 681421 => 724099609912159
  | 693823 => 442281278349037
  | 737923 => 197246414897137
  | 744211 => 5809657529300161
  | 793117 => 1069971174472495
  | 808013 => 517401874399007
  | 822719 => 714820279730285
  | 839891 => 641584608745601
  | 898529 => 6710241161636531
  | 909533 => 553963860925679
  | 951977 => 152570365383323
  | 960089 => 1760720218728587
  | 995923 => 3567728816359105
  | 1014049 => 747139017220339
  | 1033591 => 1578198522935557
  | 1087693 => 1270498771539871
  | 1159171 => 57205565186929
  | 1173367 => 1212534988759813
  | 1227533 => 1504239791846111
  | 1228123 => 2067707772362857
  | 1273961 => 1097281069477211
  | 1391351 => 3535962119548613
  | 1403207 => 94120898264213
  | 1510633 => 3695318973750235
  | 1513733 => 1773309098022263
  | 1570231 => 1561577576169541
  | 1593877 => 891257564356039
  | 1684267 => 1336511994447193
  | 1694173 => 2444867197069807
  | 1714921 => 63290131108315
  | 1794949 => 3180395691061495
  | _ => 0

private def witness : ℕ → ℕ → ℕ
  | 101 => w101
  | 103 => w103
  | 107 => w107
  | 109 => w109
  | 113 => w113
  | 127 => w127
  | 131 => w131
  | _ => fun _ => 0

private def survives (d r : ℕ) : Prop :=
  (d = 0 ∧ r = 101) ∨ (d = 1 ∧ r = 101) ∨ (d = 0 ∧ r = 107) ∨ (d = 0 ∧ r = 109) ∨ (d = 0 ∧ r = 127) ∨ (d = 0 ∧ r = 131)

private instance (d r : ℕ) : Decidable (survives d r) := by
  unfold survives; infer_instance

private def checkLast (r d e f a : ℕ) : Prop :=
  ∀ b ∈ range 4, 13^d * 19^e * 23^f * 43^a * 53^b ≤ 1800000 →
      ∀ c ∈ range 4, factor r d e f a b c ≤ 1800000 →
      ((survives d r) ∧ e = 0 ∧ f = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
      rulesOut (reduced (six r d e f a b c)) (num r * factor r d e f a b c) (witness r (factor r d e f a b c))

private instance (r d e f a : ℕ) : Decidable (checkLast r d e f a) := by
  unfold checkLast; infer_instance

-- At each exponent stop if the partial cofactor already exceeds the bound.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem larger {r d e f a b c t y : ℕ} (hr : r = 101 ∨ r = 103 ∨ r = 107 ∨ r = 109 ∨ r = 113 ∨ r = 127 ∨ r = 131)
    (hm : factor r d e f a b c ≤ 1800000)
    (he : num r * factor r d e f a b c * t + 1 = reduced (six r d e f a b c) * y)
    (hl : base r * factor r d e f a b c * t < 10^21) :
    (survives d r) ∧ e = 0 ∧ f = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  have pos : 0 < r := by omega
  have fp : 0 < factor r d e f a b c := by unfold factor; positivity
  have low : ∀ n : ℕ, n ∣ factor r d e f a b c → n ≤ 1800000 := fun _ h => (Nat.le_of_dvd fp h).trans hm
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
    have hh := low (53^4) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 53 h) _) _)
    exact absurd hh (by decide)
  have hc' : c < 4 := by
    by_contra! h
    have hh := low (r^4) (dvd_mul_of_dvd_right (pow_dvd_pow r h) _)
    have := Nat.pow_le_pow_left (by omega : 101 ≤ r) 4
    omega
  have tab : ∀ d ∈ range 6, ∀ e ∈ range 6, 13^d * 19^e ≤ 1800000 →
      ∀ f ∈ range 5, 13^d * 19^e * 23^f ≤ 1800000 →
      ∀ a ∈ range 4, 13^d * 19^e * 23^f * 43^a ≤ 1800000 →
      checkLast r d e f a := by
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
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
-- the last two prime powers. At most forty pairs of values remain.
private def impossible (m t y i j : ℕ) : Bool :=
  (List.range m).all fun x => (List.range m).all fun z =>
    decide (x^(i+1)*z^(j+1) % m = t % m → geom x (i+1)*geom z (j+1) % m ≠ y % m)

private def moduli : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, 101, 0, 0 => [2, 13, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 7, 2, 3, 2, 9, 2, 4, 2, 3, 2, 4, 2, 11, 2, 3, 2, 5, 2, 4]
  | 0, 101, 1, 0 => [2, 4, 2, 3, 2, 4, 2, 7, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 9, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 13, 2, 3, 2, 7, 2, 4, 2, 3]
  | 0, 101, 1, 1 => [7, 2, 3, 2, 5, 2, 5, 2, 3, 2, 8, 2, 5, 2, 3, 2, 5, 2, 8, 2, 3, 2, 5, 2, 5, 2, 3, 2, 7, 2, 8, 2, 3, 2, 5, 2, 5, 2, 3, 2]
  | 0, 101, 2, 0 => [2, 7, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 7, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3]
  | 1, 101, 0, 0 => [4, 2, 7, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 9, 2, 3, 2, 9, 2, 4, 2, 3, 2, 4, 2, 7, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 7, 2]
  | 1, 101, 1, 0 => [5, 2, 3, 2, 9, 2, 4, 2, 3, 2, 4, 2, 9, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 7, 2, 3, 2, 16, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2]
  | 1, 101, 1, 1 => [2, 3, 2, 5, 2, 5, 2, 3, 2, 7, 2, 5, 2, 3, 2, 5, 2, 5, 2, 3, 2, 5, 2, 5, 2, 3, 2, 5, 2, 13, 2, 3, 2, 5, 2, 5, 2, 3, 2, 7]
  | 1, 101, 2, 0 => [4, 2, 3, 2, 4, 2, 9, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 8, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 5, 2, 4, 2, 3, 2]
  | 0, 107, 0, 0 => [2, 4, 2, 7, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 9, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 7]
  | 0, 107, 1, 0 => [2, 4, 2, 3, 2, 4, 2, 9, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 19, 2, 4, 2, 3, 2, 4, 2, 9, 2, 3, 2, 5, 2, 4, 2, 3]
  | 0, 107, 1, 1 => [4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2]
  | 0, 107, 2, 0 => [2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 7, 2, 3, 2, 8, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 16, 2, 4, 2, 3]
  | 0, 109, 0, 0 => [2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3]
  | 0, 109, 1, 0 => [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3]
  | 0, 109, 1, 1 => [3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2]
  | 0, 109, 2, 0 => [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3]
  | 0, 127, 0, 0 => [3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2]
  | 0, 127, 1, 0 => [3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2]
  | 0, 127, 1, 1 => [2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3]
  | 0, 127, 2, 0 => [3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 16, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 8, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2]
  | 0, 131, 0, 0 => [3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 7, 2, 3, 2, 8, 2, 4, 2, 3, 2, 4, 2, 8, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 7, 2, 3, 2, 5, 2]
  | 0, 131, 1, 0 => [4, 2, 8, 2, 3, 2, 9, 2, 4, 2, 3, 2, 4, 2, 7, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 8, 2, 3, 2, 11, 2, 4, 2, 3, 2, 4, 2, 9, 2]
  | 0, 131, 1, 1 => [2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3]
  | 0, 131, 2, 0 => [4, 2, 9, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 8, 2, 4, 2, 3, 2, 4, 2, 7, 2]
  | _, _, _, _ => []

private def t₀ : ℕ → ℕ → ℕ
  | 0, 101 => 61326469
  | 1, 101 => 1006936153
  | 0, 107 => 991179691
  | 0, 109 => 1368381629
  | 0, 127 => 958597895
  | 0, 131 => 677370451
  | _, _ => 0

private def y₀ : ℕ → ℕ → ℕ
  | 0, 101 => 61550641
  | 1, 101 => 1005094398
  | 0, 107 => 995350033
  | 0, 109 => 1374372529
  | 0, 127 => 964036862
  | 0, 131 => 681376310
  | _, _ => 0

private def tailProduct (d r j : ℕ) := t₀ d r + coeff d r * j
private def tailSum (d r j : ℕ) := y₀ d r + mNum d r * j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem table {d r : ℕ} (hr : survives d r) :
    ∀ w ∈ range 40, ∀ i ∈ range 3, ∀ j ∈ range 2, j ≤ i → i+j ≤ 2 →
      let m := (moduli d r i j).getD w 0
      0 < m ∧ impossible m (tailProduct d r w) (tailSum d r w) i j = true := by
  rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

private theorem geom_mod {x y m : ℕ} (h : x ≡ y [MOD m]) (a : ℕ) : geom x a ≡ geom y a [MOD m] := by
  induction a with
  | zero => exact Nat.ModEq.refl _
  | succ a ih => rw [geom, geom]; exact ih.add (h.pow _)

private theorem obstruct {d r w i j : ℕ} (hr : survives d r) (hw : w < 40) (p q : ℕ)
    (hij : i+j ≤ 2) (hji : j ≤ i)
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

private theorem residueClass {d r t y : ℕ} (hr : survives d r)
    (hs : mBase d r * t < 10^21) (he : mNum d r * t + 1 = coeff d r * y) :
    ∃ j < 40, tailProduct d r j = t ∧ tailSum d r j = y := by
  have data : t₀ d r < coeff d r ∧ Nat.gcd (coeff d r) (mNum d r) = 1 ∧
      mNum d r * t₀ d r + 1 = coeff d r * y₀ d r ∧ 10^21 ≤ mBase d r * tailProduct d r 40 := by
    rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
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
    have tl : tailProduct d r 40 ≤ t := (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _).trans tr.le
    exact (not_le_of_gt hs) (max_bound.trans (Nat.mul_le_mul_left _ tl))
  · apply Nat.eq_of_mul_eq_mul_left ((Nat.zero_le _).trans_lt lt)
    rw [← he, ← tr]
    unfold tailSum tailProduct
    rw [mul_add, ← base_eq, mul_add]
    ring

private theorem noThirty {d r p q i j : ℕ} (hr : survives d r)
    (hp : 170 ≤ p) (hcp : p ≤ q)
    (hs : mBase d r * (p^(i+1)*q^(j+1)) < 10^21)
    (he : mNum d r * (p^(i+1)*q^(j+1)) + 1 = coeff d r * (geom p (i+1)*geom q (j+1))) : False := by
  obtain ⟨w, hw, tr, yr⟩ := residueClass hr hs he
  have sum : i+j ≤ 2 := by
    by_contra! hh
    have low := Nat.mul_le_mul (le_refl (p^(i+1))) (Nat.pow_le_pow_left hcp (j+1))
    rw [← pow_add] at low
    have high := (Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 5 ≤ i+1+(j+1))).trans low
    have lowM : 19000000000 ≤ mBase d r := by rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
    exact absurd ((Nat.mul_le_mul lowM ((Nat.pow_le_pow_left hp 5).trans high)).trans_lt hs) (by decide)
  rcases le_total j i with hj|hi
  · exact obstruct hr hw p q sum hj tr yr
  · exact obstruct hr hw q p (by omega) hi (by rw [tr, mul_comm]) (by rw [yr, mul_comm])

private def core (r d e f a b c : ℕ) : ℕ :=
  3*5*13^(d+1)*19^(e+1)*23^(f+1)*43^(a+1)*53^(b+1)*r^(c+1)

private theorem core_pos {r : ℕ} (rl : 101 ≤ r) (d e f a b c : ℕ) : 0 < core r d e f a b c := by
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

private theorem core_sum {r : ℕ} (hr : r.Prime) (rl : 101 ≤ r) (d e f a b c : ℕ) :
    ∑ x ∈ (core r d e f a b c).divisors, x =
    24 * geom 13 (d+1) * geom 19 (e+1) * geom 23 (f+1) * geom 43 (a+1) * geom 53 (b+1) * geom r (c+1) := by
  have sp : Nat.Prime 53 := by decide
  unfold core
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)*43^(a+1)*53^(b+1)) (r^(c+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals exact (hr.coprime_iff_not_dvd.mpr (fun d => by
      have := Nat.le_of_dvd (by omega) d; omega)).symm)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)*43^(a+1)) (53^(b+1)) from by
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

private theorem calc_sum {r : ℕ} (hr : r.Prime) (rl : 101 ≤ r) (d e f a b c : ℕ) :
    ∑ x ∈ (core r d e f a b c).divisors, x = 6 * six r d e f a b c := by
  rw [core_sum hr rl]
  unfold six
  simp only [← mul_assoc]
  rfl

private theorem core_coprime {r p : ℕ} (rl : 101 ≤ r) (hp : p.Prime) (hl : r+2 ≤ p)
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

private theorem prime_bound {r d e f a b c p q i j : ℕ} (hr : r = 101 ∨ r = 103 ∨ r = 107 ∨ r = 109 ∨ r = 113 ∨ r = 127 ∨ r = 131)
    (rl : 101 ≤ r)
    (hrp : r.Prime) (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p)
    (hd : ∀ x ∈ (core r d e f a b c*p^(i+1)*q^(j+1)).properDivisors, x.Deficient) :
    170 ≤ p := by
  have dv := core_dvd (r := r) (Nat.zero_le d) (Nat.zero_le e) (Nat.zero_le f)
    (Nat.zero_le a) (Nat.zero_le b) (Nat.zero_le c)
  have h := mul_dvd_mul dv (pow_dvd_pow p (Nat.succ_le_succ (Nat.zero_le i)))
  have lower := Nat.le_of_dvd (Nat.mul_pos (core_pos rl ..) (pow_pos hp.pos _)) h
  have hq' := one_lt_pow₀ hq.one_lt (by omega : j+1 ≠ 0)
  have t := sigma_lt hd (dvd_mul_of_dvd_left h _) (lower.trans_lt
    (lt_mul_of_one_lt_right (Nat.mul_pos (core_pos rl ..) (pow_pos hp.pos _)) hq'))
  rw [((core_coprime rl hp hp₀ 0 0 0 0 0 0).pow_right 1).sum_divisors_mul, core_sum hrp rl, geom_eq hp] at t
  simp only [geom, Nat.zero_add, pow_one, core] at t
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem bounds {r p q k : ℕ} (hp : 170 ≤ p) (hq : 170 ≤ q) (rl : 101 ≤ r) (hk : 0 < k)
    (hs : base r*p*q*k < 10^21) : k ≤ 1800000 ∧ q ≤ 400000000 := by
  have high := (Nat.le_mul_of_pos_right (base r*p*q) hk).trans_lt hs
  have bp : 3300000000000 ≤ base r * p :=
    le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left (B*53) rl) hp)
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
    (hsml : r = 101 ∨ r = 103 ∨ r = 107 ∨ r = 109 ∨ r = 113 ∨ r = 127 ∨ r = 131)
    (hp : 170 ≤ p) (hcp : p ≤ q) (hfac : factor r d e f a b c ≤ 1800000)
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
    rcases h6 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  rw [key, mul_assoc] at claim
  exact noThirty h6 hp hcp hs (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) claim.symm)

private theorem not_weird {r d e f a b c p q i j : ℕ} (hr : r.Prime)
    (path : r = 101 ∨ r = 103 ∨ r = 107 ∨ r = 109 ∨ r = 113 ∨ r = 127 ∨ r = 131)
    (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p)
    (hlt : p < q) (hs : core r d e f a b c*p^(i+1)*q^(j+1) < 10^21)
    (hw : (core r d e f a b c*p^(i+1)*q^(j+1)).Weird)
    (hd : ∀ v ∈ (core r d e f a b c*p^(i+1)*q^(j+1)).properDivisors, v.Deficient) : False := by
  have rl : 101 ≤ r := by omega
  have ru : r ≤ 131 := by omega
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
  have hfac : factor r d e f a b c ≤ 1800000 := by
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
    have cs : Nat.Coprime 15 53 := by decide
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
    have so : Odd 53 := by decide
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

end OMA.Branch4353

open OMA.Branch4353

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
  change (closes (more 53 ++ [(89,1,false)]) 91 2 ∧
    closes (more 53 ++ [(97,1,false)]) 99 2 ∧ closes (more 53) 133 3) → closes (more 53) 85 3
  rintro ⟨h89,h97,h133⟩ xs ys ht
  obtain ⟨hx, hy, hl⟩ := ht
  obtain ⟨⟨r,h⟩,ys,rfl,hlen⟩ := List.length_eq_succ_iff.mp hl
  simp only [after, List.foldr_cons] at hy
  obtain ⟨lo, h₂, hr, ho, hh, hy⟩ := hy
  change after ys (r+2) at hy
  by_cases hu : 133 ≤ r
  · exact h133 _ _ ⟨hx, ⟨hu,h₂,hr,ho,hh,hy⟩, hl⟩
  have tab : ∀ v ∈ Finset.Ico 85 133, Nat.Prime v →
      v = 89 ∨ v = 97 ∨ v = 101 ∨ v = 103 ∨ v = 107 ∨ v = 109 ∨ v = 113 ∨ v = 127 ∨ v = 131 := by
    decide +kernel
  rcases tab r (Finset.mem_Ico.mpr ⟨lo,by omega⟩) hr with rfl|rfl|path
  · exact push hr hh hx hy hlen h89
  · exact push hr hh hx hy hlen h97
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
