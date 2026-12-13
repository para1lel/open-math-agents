import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1
import Mathlib.Tactic

/- For the 43,59 prefix, lower the cutoff from 151 to 111.

We use the scaled divisor intervals from the preceding case of @para1lel
and the method of Fang, arXiv:2207.12906. Deficiency and prime separation
bound the penultimate prime below by 133. Repeated factors then contribute
at most 2400000. For excess 30, four squarefree cores and one core with
19 squared survive a first sieve. A second sieve excludes at most twenty-one
pairs of values of the product and divisor sum of the final prime powers.
-/
namespace OMA.Upper4359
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
private def base (r : ℕ) := B * 59 * r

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

private theorem coprime_base {r p : ℕ} (rl : 113 ≤ r)
    (hp : p.Prime) (hl : r+2 ≤ p) : (base r).Coprime p := by
  have sp : Nat.Prime 59 := by decide
  exact ((coprime_B hp (by omega)).mul_left ((Nat.coprime_primes sp hp).mpr (by omega))).mul_left
    (hp.coprime_iff_not_dvd.mpr (fun d => by
      have := Nat.le_of_dvd (by omega : 0 < r) d; omega)).symm

set_option maxRecDepth 4096 in
private theorem first_cover : Covers (B*59).properDivisors 201000000 := by
  apply cover_checked (P := [3,5,13,19,23,43,59])
  all_goals decide +kernel

private theorem prefix_cover {r : ℕ} (hr : r.Prime) (rl : 113 ≤ r) (ru : r ≤ 149) :
    Covers (base r).properDivisors (200000000*r) := by
  have sp : Nat.Prime 59 := by decide
  have hc : (B*59).Coprime r := (coprime_B hr (by omega)).mul_left ((Nat.coprime_primes sp hr).mpr (by omega))
  have hd : ∀ x ∈ (B*59).properDivisors, x ∣ B*59 := fun _ h => (Nat.mem_properDivisors.mp h).1
  have cov := (first_cover).scale (first_cover) (by decide) hr.pos (by omega) (scaled_disjoint hd hr hc)
  intro z lo hi
  refine (cov.mono ?_) z lo (by omega)
  intro x hx
  refine Nat.mem_properDivisors.mpr ⟨extend_scaled hd (dvd_refl _) x hx, ?_⟩
  rcases mem_union.mp hx with h | h
  · exact (Nat.mem_properDivisors.mp h).2.trans_le (Nat.le_mul_of_pos_right _ hr.pos)
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  exact Nat.mul_lt_mul_of_pos_right (Nat.mem_properDivisors.mp hd).2 hr.pos

private theorem blocks {r p q : ℕ} (hr : r.Prime) (rl : 113 ≤ r)
    (ru : r ≤ 149) (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p) (hlt : p < q) (hu : q ≤ 400000000) :
    Covers (base r*p*q).properDivisors (2*base r*p + 31) := by
  let M := base r
  have mp : 0 < M := by unfold M base B; omega
  have hcov := prefix_cover hr rl ru
  have cp := coprime_base rl hp hp₀
  have cq := Nat.coprime_mul_iff_left.mpr
    ⟨coprime_base rl hq (hp₀.trans hlt.le), (Nat.coprime_primes hp hq).mpr hlt.ne⟩
  have base_dvd : ∀ d ∈ M.properDivisors, d ∣ M := fun _ h => (Nat.mem_properDivisors.mp h).1
  have bound : 5*(M*p) ≤ 9*((200000000*r-31)*p) := by
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right p (by unfold M base B; omega)
  have bound' := Nat.mul_le_mul_left (200000000*r-31) hlt.le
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
  have small_cover : Covers B.properDivisors 2400000 := cover_checked (P := [3,5,13,19,23,43])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨T, ht, e⟩ := small_cover z (by omega) (by omega)
  exact ⟨T, ht.trans Nat.properDivisors_subset_divisors,
    fun x h d => hd (d.trans (Nat.mem_properDivisors.mp (ht h)).1), e⟩

private theorem lift_blocks {k r p q : ℕ} (hr : r.Prime) (rl : 113 ≤ r) (ru : r ≤ 149) (kp : 0 < k)
    (ku : k ≤ 2400000) (ck : k.Coprime 15) (hp : p.Prime) (hq : q.Prime)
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

private def factor (r d e f a b c : ℕ) := 13^d * 19^e * 23^f * 43^a * 59^b * r^c
private def six (r d e f a b c : ℕ) := 4 * geom 13 (d+1) * geom 19 (e+1) * geom 23 (f+1) * geom 43 (a+1) * geom 59 (b+1) * geom r (c+1)
private def coeff (e r : ℕ) := 4 * 14 * geom 19 (e+1) * 24 * 44 * 12 * (1+r)
private def reduced (n : ℕ) := if 5 ∣ n then n/5 else n
private def num (r : ℕ) := 244283 * 59 * r
private def mBase (e r : ℕ) := base r * 19^e
private def mNum (e r : ℕ) := num r * 19^e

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

private def w113 : ℕ → ℕ
  | 1442897 => 1156583910192407
  | _ => 0

private def w127 : ℕ → ℕ
  | 13 => 15616073357
  | 23 => 36020397247
  | 43 => 67237407227
  | 59 => 78964020715
  | 127 => 106048503383
  | 169 => 244773140609
  | 299 => 32899954939
  | 361 => 159215465921
  | 529 => 582603735449
  | 559 => 841286420519
  | 767 => 1287918630871
  | 989 => 191237820349
  | 1357 => 385865435469
  | 1651 => 2410536002291
  | 1849 => 1658936591729
  | 2197 => 3003957004613
  | 2537 => 4184733737281
  | 2921 => 1838745109441
  | 3481 => 4377537467921
  | 3887 => 6929706521383
  | 4693 => 3784587422597
  | 5461 => 8201421027461
  | 6859 => 7820376929627
  | 6877 => 8329374685373
  | 7267 => 5301701519363
  | 7493 => 11063072823445
  | 8303 => 11758487570407
  | 9971 => 2180889770611
  | 12167 => 14710242109903
  | 12857 => 13036464550513
  | 15523 => 12399961817027
  | 16129 => 10560609105449
  | 17641 => 11173486640705
  | 21299 => 24488461786675
  | 21463 => 26565949671167
  | 22747 => 20826831642443
  | 24037 => 37281259462133
  | 28561 => 21276855986201
  | 31211 => 12966448274491
  | 32981 => 36386350032133
  | 37973 => 9021579174277
  | 42527 => 67964287210423
  | 45253 => 23936098232597
  | 45847 => 20833720027583
  | 50531 => 52695821655811
  | 58351 => 60471631796327
  | 61009 => 43470685274969
  | 67183 => 103435169075687
  | 70993 => 13884556558937
  | 79507 => 86790997223123
  | 80063 => 62437927046167
  | 89167 => 108045387073799
  | 89401 => 132982054641521
  | 94471 => 117632166310991
  | 97409 => 38634164015785
  | 107939 => 131785549018819
  | 109091 => 111760097739331
  | 125603 => 7657686702787
  | 129623 => 138783099896959
  | 149683 => 194035693529267
  | 157757 => 228103302683485
  | 158171 => 81924799561291
  | 167141 => 51981586382581
  | 172339 => 100979650400051
  | 190969 => 102586877561009
  | 201799 => 305492699642639
  | 205379 => 152600076061219
  | 209677 => 251978288114573
  | 229333 => 188729658086917
  | 234823 => 122423839334927
  | 276887 => 161606497765183
  | 279019 => 292432136002619
  | 294937 => 449165445601169
  | 295711 => 518030409379511
  | 312481 => 28904889103241
  | 322199 => 476395386845503
  | 357029 => 244361605381429
  | 370967 => 305907872867263
  | 371293 => 641235450378557
  | 404681 => 3338591281556833
  | 405743 => 333505284060007
  | 428753 => 579956828766937
  | 442087 => 286876978364783
  | 489877 => 892666293413957
  | 493649 => 207507690256729
  | 523181 => 135085651838701
  | 552851 => 517090169007571
  | 588289 => 683789886997289
  | 596011 => 504124379562491
  | 656903 => 1152038504187727
  | 667489 => 600101306751689
  | 693547 => 233443606766843
  | 717853 => 642789814032253
  | 758563 => 358535638456643
  | 793117 => 36265154097533
  | 871093 => 584786914348325
  | 873379 => 806180061538499
  | 915857 => 63565805686297
  | 922909 => 341900281235069
  | 951611 => 1550076195864811
  | 978121 => 1767913667816801
  | 1033591 => 874561342941791
  | 1040819 => 1759437975883699
  | 1054481 => 500689020510361
  | 1159171 => 225327102989411
  | 1162213 => 898518216368117
  | 1228123 => 1863685874963147
  | 1256641 => 1378047341359721
  | 1266317 => 1431773791902733
  | 1342073 => 193475515726897
  | 1403207 => 264572775321103
  | 1418183 => 624335872665487
  | 1545209 => 2811038667269809
  | 1632839 => 1292513588932879
  | 1685099 => 637176521353147
  | 1828661 => 1418294375213221
  | 1841449 => 2634257164899329
  | 1945879 => 1583496026512319
  | 1971421 => 3487044661202621
  | 2048383 => 1769074660701527
  | 2050841 => 2029732292355217
  | 2056223 => 2763249630579127
  | 2172833 => 1131013576939657
  | 2240407 => 3198770495615615
  | _ => 0

private def w131 : ℕ → ℕ
  | 13 => 18889261009
  | 19 => 27627827599
  | 23 => 33143135339
  | 43 => 7964507479
  | 59 => 32537224199
  | 131 => 45945192287
  | 169 => 3244100053
  | 247 => 223709603083
  | 299 => 312782022743
  | 361 => 156707086357
  | 437 => 64109207369
  | 529 => 102463600333
  | 559 => 199012660723
  | 767 => 815326866275
  | 817 => 421872355885
  | 989 => 1710906119873
  | 1121 => 7626229921469
  | 1357 => 583876020625
  | 1703 => 1639306890779
  | 1849 => 2425236399493
  | 2197 => 2023428781801
  | 2489 => 2268155270405
  | 2537 => 4295728065941
  | 3013 => 1019745583609
  | 3211 => 779615591287
  | 3481 => 5431431711397
  | 3887 => 1190989933811
  | 4693 => 4304717239849
  | 5633 => 7690318097309
  | 5681 => 2087865554477
  | 6859 => 6282004755511
  | 6877 => 6183607919041
  | 7267 => 5130308828671
  | 7729 => 820900422445
  | 8303 => 13958669660339
  | 9971 => 8062169222447
  | 10051 => 5785215486367
  | 10621 => 833912459425
  | 12167 => 10684677251771
  | 12857 => 17029708699781
  | 14573 => 115850908599665
  | 15523 => 3922183405759
  | 17161 => 27401302779637
  | 17641 => 18003864001429
  | 18791 => 24120699835355
  | 21299 => 20176245148655
  | 22139 => 62719397063
  | 22747 => 36001400320231
  | 24037 => 19134432879961
  | 25783 => 69451942174411
  | 28561 => 49837118816077
  | 31211 => 50673886207127
  | 32357 => 15485467265753
  | 32981 => 44839968938921
  | 35131 => 46469609015047
  | 39169 => 28136898698653
  | 41743 => 4944239346835
  | 42527 => 59903788829891
  | 45253 => 56618351081209
  | 47291 => 88687220771207
  | 48203 => 194063387940791
  | 50531 => 31688610163967
  | 57247 => 82961774117059
  | 58351 => 18084879874483
  | 61009 => 61851847052173
  | 66139 => 91783421579623
  | 69299 => 30172611103343
  | 73229 => 134206193689553
  | 73853 => 105098010548129
  | 79507 => 144263617505551
  | 80063 => 49822515782819
  | 89167 => 23705513554003
  | 89401 => 30252263802757
  | 94471 => 59566555305787
  | 100477 => 7942162711969
  | 107027 => 58313689378703
  | 107939 => 199580832498623
  | 109091 => 7614069880127
  | 129559 => 143495837536363
  | 129623 => 235158163674923
  | 130321 => 136675049187277
  | 130663 => 79223167957339
  | 138073 => 28503348729829
  | 146851 => 622692853350079
  | 149683 => 106246805260399
  | 157757 => 253898737767137
  | 158171 => 242870817503207
  | 167141 => 312067679129177
  | 177767 => 297574679865819
  | 189449 => 325888366057973
  | 190969 => 29862059162053
  | 201799 => 276843858056443
  | 205379 => 287004214309535
  | 223093 => 278224448970889
  | 229333 => 205708217280169
  | 231173 => 52306573617593
  | 242219 => 352365156406103
  | 244283 => 6326394215879
  | 276887 => 419164953751787
  | 287807 => 393745953697571
  | 294937 => 91645648872997
  | 295711 => 345921635099587
  | 312481 => 386199460911997
  | 326059 => 49416013352407
  | 332347 => 391265590572295
  | 335179 => 1994586671367991
  | 357029 => 244053872242073
  | 371293 => 654190090701889
  | 394703 => 73532865031379
  | 404681 => 3373859792382005
  | 405743 => 243766120944179
  | 420641 => 420753522794237
  | 428753 => 561687053015309
  | 432193 => 494725647248989
  | 456011 => 588692603842487
  | 456703 => 718233251883619
  | 489877 => 73746989710825
  | 509197 => 673174756777681
  | 523181 => 627787874251697
  | 542659 => 601643869683487
  | 552851 => 868574804206607
  | 588289 => 847865278016413
  | 593009 => 466830094367213
  | 614783 => 820112610105059
  | 626639 => 1329357311810003
  | 656903 => 856938755335739
  | 667489 => 746334178042813
  | 717853 => 933060187464577
  | 737923 => 786758446302559
  | 744211 => 707819788833103
  | 758563 => 430771096924159
  | 793117 => 481027286931841
  | 808013 => 1472974912044689
  | 859807 => 609284267238979
  | 898529 => 19342723576637
  | 900887 => 1370301585717611
  | 915857 => 21792777583949
  | 951977 => 1232349158083541
  | 960089 => 103095173349605
  | 978121 => 1463658123966517
  | 1012499 => 1649296693154447
  | 1033591 => 1543171494978187
  | 1040819 => 497699003992943
  | 1087693 => 849832619251729
  | 1108669 => 8819690861651137
  | 1159171 => 1432542656903647
  | 1162213 => 289863885459289
  | 1228123 => 2210677627071079
  | 1256641 => 47918674025437
  | 1306201 => 766148914987237
  | 1316681 => 746122936604597
  | 1342073 => 1513129122057029
  | 1391351 => 702994877482763
  | 1403207 => 2394346495046651
  | 1418183 => 2497802161523579
  | 1510633 => 2020299452308117
  | 1521197 => 1050817160618801
  | 1593877 => 440585925189481
  | 1684267 => 1227547235227351
  | 1685099 => 712511729303063
  | 1694173 => 2223357107713729
  | 1698619 => 256562882493703
  | 1794949 => 1620383980969273
  | 1828661 => 2578411800486857
  | 1841449 => 2162742037310293
  | 1909063 => 5164783477980283
  | 1945879 => 350503184904043
  | 2033513 => 3428254871771669
  | 2050841 => 1401277125959717
  | 2056223 => 1476371481496259
  | 2072729 => 382572221236133
  | 2172833 => 3391288475537789
  | 2248091 => 1997566207455527
  | 2310971 => 3391571170907207
  | _ => 0

private def w137 : ℕ → ℕ
  | 137 => 225070582823
  | 1781 => 2262819673091
  | 2603 => 3207919363613
  | 3151 => 1357806507121
  | 5891 => 720335421941
  | 8083 => 10197863557381
  | 23153 => 21244669831247
  | 33839 => 40973292715601
  | 40963 => 32378381507317
  | 49457 => 40635959045903
  | 59869 => 96607719726955
  | 72473 => 128717001450167
  | 76583 => 117278814140297
  | 105079 => 38548524090073
  | 111929 => 147597779505623
  | 135493 => 53342033813587
  | 153577 => 344564870497927
  | 185909 => 94200332504899
  | 253313 => 73551906995807
  | 300989 => 156482744803019
  | 347569 => 536043115145359
  | 439907 => 394632047461973
  | 476897 => 55116040818623
  | 532519 => 880885233738889
  | 642941 => 252912276293771
  | 778297 => 536822415076567
  | 939683 => 989580697116821
  | 942149 => 324817751861459
  | 995579 => 504556744798829
  | 1137511 => 113336043201481
  | 1366027 => 815501939550973
  | 1376987 => 739209276331853
  | 1455077 => 2631144510374003
  | 1666879 => 1539354851899489
  | 1761409 => 3403766953028959
  | 1996501 => 12980778487633507
  | 2126651 => 2937607897548461
  | _ => 0

private def w139 : ℕ → ℕ
  | 13 => 9521863481
  | 19 => 25166329127
  | 23 => 22069587811
  | 43 => 76315713071
  | 59 => 81378686047
  | 169 => 21595631837
  | 247 => 103844485379
  | 299 => 446699244847
  | 361 => 605870502173
  | 437 => 766221107569
  | 529 => 516938116757
  | 559 => 549309850667
  | 767 => 421195194139
  | 817 => 690819907829
  | 989 => 1299063998377
  | 1121 => 1665733385221
  | 1357 => 224258550009
  | 1849 => 648313897997
  | 2197 => 3696005394449
  | 2537 => 1030806385309
  | 3211 => 3571877849423
  | 3481 => 1570634567213
  | 3887 => 1440807979819
  | 4693 => 935828906321
  | 5681 => 4697723134453
  | 6859 => 8572280655887
  | 6877 => 6161595973289
  | 7267 => 13895027771159
  | 8303 => 3504179721451
  | 9971 => 13175024089543
  | 10051 => 3765690571703
  | 10621 => 15863774585993
  | 12167 => 10741852599859
  | 12857 => 4612952764429
  | 14573 => 10929337202137
  | 15523 => 30093957425111
  | 17641 => 27036904980893
  | 18791 => 21698935504723
  | 19321 => 2710979404493
  | 21299 => 1817010345607
  | 22747 => 7574037441599
  | 24037 => 11643073696769
  | 25783 => 41067456782147
  | 28561 => 55487935146773
  | 31211 => 23255065530223
  | 32981 => 10391114338513
  | 35131 => 13683295719263
  | 41743 => 34527908783051
  | 42527 => 56891333967739
  | 45253 => 34751973220001
  | 48203 => 94688412815503
  | 50531 => 34981195773463
  | 58351 => 32718704827883
  | 61009 => 41075069669717
  | 66139 => 99911186374847
  | 73853 => 61623969208201
  | 79507 => 4051586906279
  | 80063 => 147979032599131
  | 89167 => 98277093756299
  | 89401 => 86873957578253
  | 94471 => 122971655192243
  | 107939 => 127666789325527
  | 109091 => 179300110544983
  | 129623 => 29529311676451
  | 130321 => 183677043558293
  | 130663 => 254695164171731
  | 138073 => 236500786462061
  | 149683 => 43047575152391
  | 157757 => 17530077503689
  | 158171 => 156135030772543
  | 167141 => 195475522328833
  | 189449 => 117837394654717
  | 190969 => 210564783567437
  | 201799 => 25609072056947
  | 205379 => 34124866469047
  | 229333 => 142789807897041
  | 231173 => 152011864614241
  | 244283 => 63932656733791
  | 251173 => 418725996199361
  | 276887 => 131687144798179
  | 294937 => 513479554289069
  | 295711 => 351089296064123
  | 312481 => 257359901078213
  | 335179 => 565962104129039
  | 357029 => 19247862574657
  | 367099 => 564306349960607
  | 371293 => 57150450535721
  | 404681 => 353026063732285
  | 405743 => 313563758027371
  | 428753 => 106966726425301
  | 432193 => 159688405754021
  | 444383 => 870480774127291
  | 456703 => 472379900532251
  | 489877 => 486481638401809
  | 523181 => 111856993202713
  | 542659 => 992188842003767
  | 552851 => 178427469652903
  | 588289 => 544493047291877
  | 593009 => 704010637242037
  | 626639 => 1105659037736971
  | 656903 => 1216972394454451
  | 667489 => 509454196438277
  | 717853 => 341072101910121
  | 758563 => 70220492244311
  | 793117 => 845775936994409
  | 808013 => 387258994085881
  | 830803 => 878579461944551
  | 859807 => 841935178441979
  | 915857 => 173700057372949
  | 960089 => 30598645544557
  | 978121 => 1646523679647293
  | 1033591 => 1309111987978883
  | 1040819 => 1988325557844487
  | 1108669 => 1725526694671337
  | 1139939 => 1282064340811927
  | 1159171 => 2010074000778743
  | 1162213 => 2222658319060481
  | 1228123 => 1257519867429311
  | 1256641 => 2107483646020133
  | 1342073 => 1202350132467661
  | 1403207 => 1514091400491379
  | 1418183 => 941146928616691
  | 1510633 => 2724728434288541
  | 1521197 => 1358635343447449
  | 1685099 => 2558627274226927
  | 1694173 => 2652135382965161
  | 1698619 => 2167488594523487
  | 1794949 => 546904641800417
  | 1828661 => 1584819780633073
  | 1841449 => 726785891823197
  | 1945879 => 508676186167907
  | 2050841 => 935662373166253
  | 2056223 => 3001204460486011
  | 2072729 => 80227467910957
  | 2172833 => 1951438058073541
  | _ => 0

private def w149 : ℕ → ℕ
  | 13 => 22852697191
  | 23 => 43479953021
  | 43 => 89593996081
  | 59 => 69283668737
  | 149 => 216524158607
  | 169 => 148394384707
  | 247 => 36866183389
  | 299 => 569344365617
  | 361 => 647963526403
  | 437 => 547554707759
  | 529 => 124313522827
  | 559 => 507622381237
  | 767 => 239351914949
  | 817 => 447726253099
  | 989 => 1826587725047
  | 1121 => 1783110561563
  | 1357 => 1214349143719
  | 1849 => 1727307368467
  | 1937 => 387907327499
  | 2197 => 3911084535439
  | 2537 => 5177103645059
  | 2831 => 3705335896853
  | 3211 => 1518317966353
  | 3427 => 35274395209
  | 3481 => 3521574457843
  | 3887 => 3881274051509
  | 4693 => 5042198046031
  | 5681 => 11394336227243
  | 6407 => 9067425415469
  | 6859 => 10165513805137
  | 6877 => 7424203218679
  | 7267 => 14968869778249
  | 8303 => 9855487939061
  | 8791 => 6002796180925
  | 9971 => 3412772011673
  | 10051 => 16678879793833
  | 10621 => 18268630995223
  | 12167 => 18729423211949
  | 12857 => 9092344153619
  | 14573 => 15221148754631
  | 15523 => 2958812240521
  | 17641 => 36837172159363
  | 18791 => 25243304857613
  | 21299 => 9570436307417
  | 22201 => 23887169940883
  | 22747 => 32955410573089
  | 24037 => 5932356812959
  | 25181 => 52425120897143
  | 25783 => 52104681538141
  | 28561 => 54719551841803
  | 31211 => 48002343162353
  | 32981 => 14119614177743
  | 35131 => 9273735739393
  | 36803 => 14031270791465
  | 41743 => 73356405026581
  | 42527 => 40729686198629
  | 44551 => 36629387619373
  | 45253 => 14037548390911
  | 48203 => 12221236695761
  | 50531 => 59408878597193
  | 53789 => 74311730221367
  | 58351 => 88924413106933
  | 61009 => 73020482365387
  | 65113 => 61861366969267
  | 66139 => 68753892840097
  | 73853 => 80588456306711
  | 78821 => 87855873457823
  | 79507 => 107968201712569
  | 80063 => 134684976798341
  | 83291 => 36466352216993
  | 89167 => 113176393515349
  | 89401 => 2344158795283
  | 94471 => 89811957584173
  | 107939 => 201454619554697
  | 109091 => 87812378530313
  | 114283 => 127395936988273
  | 121733 => 202821697884095
  | 129623 => 4439026917821
  | 130321 => 4921331530123
  | 130663 => 75686677744141
  | 138073 => 226600408213171
  | 147361 => 4671490549723
  | 149683 => 219523971168601
  | 157757 => 117344465013719
  | 158171 => 114086611927073
  | 167029 => 419080719067375
  | 167141 => 108515711861663
  | 189449 => 57679915640867
  | 190969 => 158055067812307
  | 201799 => 210822282955117
  | 202193 => 299461823622219
  | 205379 => 65296757041577
  | 229333 => 338872021817551
  | 231173 => 202859796670271
  | 244283 => 361783044877601
  | 275501 => 107139225342983
  | 276887 => 524776546253309
  | 288613 => 570065270184991
  | 294937 => 491701735993459
  | 295711 => 598655992074853
  | 312481 => 396163124554843
  | 327353 => 149619112711571
  | 335179 => 111578990774257
  | 357029 => 25476097055327
  | 371293 => 333306982387831
  | 378013 => 270697271185591
  | 404681 => 74531329434083
  | 405743 => 840084410584181
  | 421819 => 118924057750657
  | 428753 => 407737796174411
  | 432193 => 2500966609531
  | 456703 => 895273416472261
  | 478439 => 55267424569997
  | 489877 => 447736250721679
  | 510623 => 994475565006821
  | 518669 => 10434412240487
  | 523181 => 100852953732743
  | 542659 => 221787405168937
  | 552851 => 137261518261433
  | 579163 => 1101537549678241
  | 588289 => 1000180763833147
  | 593009 => 1052360635322987
  | 626639 => 382844286440597
  | 656903 => 1215380305250861
  | 667489 => 12780224811547
  | 699257 => 1429147298447699
  | 717853 => 1522187066489911
  | 758563 => 1040872450832041
  | 793117 => 294432513087799
  | 808013 => 1482062727585191
  | 846469 => 1160004835138879
  | 859807 => 587215171818469
  | 915857 => 1538334522820619
  | 954643 => 1968579391949881
  | 960089 => 558021582749747
  | 978121 => 1319341890634723
  | 1021991 => 1295730757843661
  | 1024673 => 1574398624084571
  | 1033591 => 921140435326813
  | 1040819 => 499309242567257
  | 1082783 => 1399140332457701
  | 1108669 => 601205357782807
  | 1159171 => 609939650388073
  | 1162213 => 1607111493125791
  | 1228123 => 580888224508321
  | 1237147 => 1525815378513889
  | 1256641 => 2443898103591163
  | 1309859 => 2443510013913737
  | 1342073 => 2177871180377171
  | 1403207 => 2836077581570669
  | 1418183 => 747480572133101
  | 1485679 => 656608557351157
  | 1497599 => 2621644751186117
  | 1510633 => 2996558457221251
  | 1521197 => 1303847839378439
  | 1582529 => 3242593796449403
  | 1685099 => 3286524071292017
  | 1694173 => 1810275546964471
  | 1698619 => 3544130722361857
  | 1794949 => 2092341713125567
  | 1812883 => 2034679857368761
  | 1828661 => 2611575796611503
  | 1841449 => 1084071423561667
  | 1915693 => 1785205985671111
  | 1945879 => 2061826686609277
  | 2050841 => 3445966936008563
  | 2056223 => 3451177166027621
  | 2072729 => 2588927891754227
  | 2171377 => 22900294182016747
  | 2172833 => 2939030504777051
  | 2312927 => 1587122810812709
  | _ => 0

private def witness : ℕ → ℕ → ℕ
  | 113 => w113
  | 127 => w127
  | 131 => w131
  | 137 => w137
  | 139 => w139
  | 149 => w149
  | _ => fun _ => 0

private def checkLast (r d e f a : ℕ) : Prop :=
  ∀ b ∈ range 4, 13^d * 19^e * 23^f * 43^a * 59^b ≤ 2400000 →
      ∀ c ∈ range 4, factor r d e f a b c ≤ 2400000 →
      (((e = 0 ∧ r = 127) ∨ (e = 0 ∧ r = 131) ∨ (e = 0 ∧ r = 139) ∨ (e = 0 ∧ r = 149) ∨ (e = 1 ∧ r = 149)) ∧ d = 0 ∧ f = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
      rulesOut (reduced (six r d e f a b c)) (num r * factor r d e f a b c) (witness r (factor r d e f a b c))

private instance (r d e f a : ℕ) : Decidable (checkLast r d e f a) := by
  unfold checkLast; infer_instance

-- At each exponent stop if the partial cofactor already exceeds the bound.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem larger {r d e f a b c t y : ℕ} (hr : r = 113 ∨ r = 127 ∨ r = 131 ∨ r = 137 ∨ r = 139 ∨ r = 149)
    (hm : factor r d e f a b c ≤ 2400000)
    (he : num r * factor r d e f a b c * t + 1 = reduced (six r d e f a b c) * y)
    (hl : base r * factor r d e f a b c * t < 10^21) :
    ((e = 0 ∧ r = 127) ∨ (e = 0 ∧ r = 131) ∨ (e = 0 ∧ r = 139) ∨ (e = 0 ∧ r = 149) ∨ (e = 1 ∧ r = 149)) ∧ d = 0 ∧ f = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  have pos : 0 < r := by omega
  have fp : 0 < factor r d e f a b c := by unfold factor; positivity
  have low : ∀ n : ℕ, n ∣ factor r d e f a b c → n ≤ 2400000 := fun _ h => (Nat.le_of_dvd fp h).trans hm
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
    have hh := low (59^4) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 59 h) _) _)
    exact absurd hh (by decide)
  have hc' : c < 4 := by
    by_contra! h
    have hh := low (r^4) (dvd_mul_of_dvd_right (pow_dvd_pow r h) _)
    have := Nat.pow_le_pow_left (by omega : 113 ≤ r) 4
    omega
  have tab : ∀ d ∈ range 6, ∀ e ∈ range 6, 13^d * 19^e ≤ 2400000 →
      ∀ f ∈ range 5, 13^d * 19^e * 23^f ≤ 2400000 →
      ∀ a ∈ range 4, 13^d * 19^e * 23^f * 43^a ≤ 2400000 →
      checkLast r d e f a := by
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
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
-- the last two prime powers. At most twenty-one pairs of values remain.
private def impossible (m t y i j : ℕ) : Bool :=
  (List.range m).all fun x => (List.range m).all fun z =>
    decide (x^(i+1)*z^(j+1) % m = t % m → geom x (i+1)*geom z (j+1) % m ≠ y % m)

private def moduli : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, 127, 0, 0 => [11, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3]
  | 0, 127, 1, 0 => [4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 11, 2, 3]
  | 0, 127, 1, 1 => [2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2]
  | 0, 127, 2, 0 => [8, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 4, 2, 3]
  | 0, 131, 0, 0 => [4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3]
  | 0, 131, 1, 0 => [3, 2, 4, 2, 7, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 9, 2, 3, 2, 5]
  | 0, 131, 1, 1 => [2, 5, 2, 5, 2, 3, 2, 5, 2, 5, 2, 3, 2, 5, 2, 5, 2, 3, 2, 5, 2]
  | 0, 131, 2, 0 => [3, 2, 9, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4]
  | 0, 139, 0, 0 => [5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 19, 2, 3, 2, 3, 2, 4, 2, 3]
  | 0, 139, 1, 0 => [4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 16, 2, 3]
  | 0, 139, 1, 1 => [2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2]
  | 0, 139, 2, 0 => [5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3]
  | 0, 149, 0, 0 => [8, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 7, 2, 4, 2, 3]
  | 0, 149, 1, 0 => [3, 2, 4, 2, 7, 2, 3, 2, 11, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 5]
  | 0, 149, 1, 1 => [2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2]
  | 0, 149, 2, 0 => [3, 2, 4, 2, 5, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 13]
  | 1, 149, 0, 0 => [2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 9, 2, 4, 2, 3, 2]
  | 1, 149, 1, 0 => [2, 7, 2, 4, 2, 3, 2, 4, 2, 9, 2, 3, 2, 9, 2, 4, 2, 3, 2, 4, 2]
  | 1, 149, 1, 1 => [5, 2, 5, 2, 3, 2, 5, 2, 5, 2, 3, 2, 5, 2, 5, 2, 3, 2, 5, 2, 5]
  | 1, 149, 2, 0 => [2, 4, 2, 19, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 5, 2]
  | _, _, _, _ => []

private def t₀ : ℕ → ℕ → ℕ
  | 0, 127 => 1359924521
  | 0, 131 => 1211792797
  | 0, 139 => 1585594853
  | 0, 149 => 256135483
  | 1, 149 => 1285216057
  | _, _ => 0

private def y₀ : ℕ → ℕ → ℕ
  | 0, 127 => 1370221020
  | 0, 131 => 1221259066
  | 0, 139 => 1598678232
  | 0, 149 => 258372820
  | 1, 149 => 1293039651
  | _, _ => 0

private def tailProduct (e r j : ℕ) := t₀ e r + coeff e r * j
private def tailSum (e r j : ℕ) := y₀ e r + mNum e r * j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem table {e r : ℕ} (hr : (e = 0 ∧ r = 127) ∨ (e = 0 ∧ r = 131) ∨ (e = 0 ∧ r = 139) ∨ (e = 0 ∧ r = 149) ∨ (e = 1 ∧ r = 149)) :
    ∀ w ∈ range 21, ∀ i ∈ range 3, ∀ j ∈ range 2, j ≤ i → i+j ≤ 2 →
      let m := (moduli e r i j).getD w 0
      0 < m ∧ impossible m (tailProduct e r w) (tailSum e r w) i j = true := by
  rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

private theorem geom_mod {x y m : ℕ} (h : x ≡ y [MOD m]) (a : ℕ) : geom x a ≡ geom y a [MOD m] := by
  induction a with
  | zero => exact Nat.ModEq.refl _
  | succ a ih => rw [geom, geom]; exact ih.add (h.pow _)

private theorem obstruct {e r w i j : ℕ} (hr : (e = 0 ∧ r = 127) ∨ (e = 0 ∧ r = 131) ∨ (e = 0 ∧ r = 139) ∨ (e = 0 ∧ r = 149) ∨ (e = 1 ∧ r = 149)) (hw : w < 21) (p q : ℕ)
    (hij : i+j ≤ 2) (hji : j ≤ i)
    (ht : tailProduct e r w = p^(i+1)*q^(j+1))
    (hy : tailSum e r w = geom p (i+1)*geom q (j+1)) : False := by
  obtain ⟨hm, h⟩ := table hr w (mem_range.mpr hw) i (mem_range.mpr (by omega))
    j (mem_range.mpr (by omega)) hji hij
  let m := (moduli e r i j).getD w 0
  have check := List.all_eq_true.mp (List.all_eq_true.mp h (p%m)
    (List.mem_range.mpr (Nat.mod_lt _ hm))) (q%m) (List.mem_range.mpr (Nat.mod_lt _ hm))
  have hp : p%m ≡ p [MOD m] := Nat.mod_mod ..
  have hq : q%m ≡ q [MOD m] := Nat.mod_mod ..
  rw [ht, hy] at check
  exact of_decide_eq_true check ((hp.pow _).mul (hq.pow _)) ((geom_mod hp _).mul (geom_mod hq _))

private theorem residueClass {e r t y : ℕ} (hr : (e = 0 ∧ r = 127) ∨ (e = 0 ∧ r = 131) ∨ (e = 0 ∧ r = 139) ∨ (e = 0 ∧ r = 149) ∨ (e = 1 ∧ r = 149))
    (hs : mBase e r * t < 10^21) (he : mNum e r * t + 1 = coeff e r * y) :
    ∃ j < 21, tailProduct e r j = t ∧ tailSum e r j = y := by
  have data : t₀ e r < coeff e r ∧ Nat.gcd (coeff e r) (mNum e r) = 1 ∧
      mNum e r * t₀ e r + 1 = coeff e r * y₀ e r ∧ 10^21 ≤ mBase e r * tailProduct e r 21 := by
    rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
  obtain ⟨lt, cop, base_eq, max_bound⟩ := data
  have hmod : mNum e r * t + 1 ≡ mNum e r * t₀ e r + 1 [MOD coeff e r] := by
    rw [he, base_eq]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  have rem := Nat.ModEq.cancel_left_of_coprime cop
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hmod)
  let j := t / coeff e r
  have tr : tailProduct e r j = t := by
    unfold Nat.ModEq at rem
    rw [Nat.mod_eq_of_lt lt] at rem
    unfold tailProduct j
    rw [← rem, Nat.mod_add_div]
  refine ⟨j, ?_, tr, ?_⟩
  · by_contra! h
    have tl : tailProduct e r 21 ≤ t := (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _).trans tr.le
    exact (not_le_of_gt hs) (max_bound.trans (Nat.mul_le_mul_left _ tl))
  · apply Nat.eq_of_mul_eq_mul_left ((Nat.zero_le _).trans_lt lt)
    rw [← he, ← tr]
    unfold tailSum tailProduct
    rw [mul_add, ← base_eq, mul_add]
    ring

private theorem noThirty {e r p q i j : ℕ} (hr : (e = 0 ∧ r = 127) ∨ (e = 0 ∧ r = 131) ∨ (e = 0 ∧ r = 139) ∨ (e = 0 ∧ r = 149) ∨ (e = 1 ∧ r = 149))
    (hp : 133 ≤ p) (hcp : p ≤ q)
    (hs : mBase e r * (p^(i+1)*q^(j+1)) < 10^21)
    (he : mNum e r * (p^(i+1)*q^(j+1)) + 1 = coeff e r * (geom p (i+1)*geom q (j+1))) : False := by
  obtain ⟨w, hw, tr, yr⟩ := residueClass hr hs he
  have sum : i+j ≤ 2 := by
    by_contra! hh
    have low := Nat.mul_le_mul (le_refl (p^(i+1))) (Nat.pow_le_pow_left hcp (j+1))
    rw [← pow_add] at low
    have high := (Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 5 ≤ i+1+(j+1))).trans low
    have lowM : 24400000000 ≤ mBase e r := by rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
    exact absurd ((Nat.mul_le_mul lowM ((Nat.pow_le_pow_left hp 5).trans high)).trans_lt hs) (by decide)
  rcases le_total j i with hj|hi
  · exact obstruct hr hw p q sum hj tr yr
  · exact obstruct hr hw q p (by omega) hi (by rw [tr, mul_comm]) (by rw [yr, mul_comm])

private def core (r d e f a b c : ℕ) : ℕ :=
  3*5*13^(d+1)*19^(e+1)*23^(f+1)*43^(a+1)*59^(b+1)*r^(c+1)

private theorem core_pos {r : ℕ} (rl : 113 ≤ r) (d e f a b c : ℕ) : 0 < core r d e f a b c := by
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

private theorem core_sum {r : ℕ} (hr : r.Prime) (rl : 113 ≤ r) (d e f a b c : ℕ) :
    ∑ x ∈ (core r d e f a b c).divisors, x =
    24 * geom 13 (d+1) * geom 19 (e+1) * geom 23 (f+1) * geom 43 (a+1) * geom 59 (b+1) * geom r (c+1) := by
  have sp : Nat.Prime 59 := by decide
  unfold core
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)*43^(a+1)*59^(b+1)) (r^(c+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals exact (hr.coprime_iff_not_dvd.mpr (fun d => by
      have := Nat.le_of_dvd (by omega) d; omega)).symm)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)*43^(a+1)) (59^(b+1)) from by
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

private theorem calc_sum {r : ℕ} (hr : r.Prime) (rl : 113 ≤ r) (d e f a b c : ℕ) :
    ∑ x ∈ (core r d e f a b c).divisors, x = 6 * six r d e f a b c := by
  rw [core_sum hr rl]
  unfold six
  simp only [← mul_assoc]
  rfl

private theorem core_coprime {r p : ℕ} (rl : 113 ≤ r) (hp : p.Prime) (hl : r+2 ≤ p)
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

private theorem prime_bound {r d e f a b c p q i j : ℕ} (hr : r = 113 ∨ r = 127 ∨ r = 131 ∨ r = 137 ∨ r = 139 ∨ r = 149)
    (rl : 113 ≤ r)
    (hrp : r.Prime) (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p)
    (hd : ∀ x ∈ (core r d e f a b c*p^(i+1)*q^(j+1)).properDivisors, x.Deficient) :
    133 ≤ p := by
  have dv := core_dvd (r := r) (Nat.zero_le d) (Nat.zero_le e) (Nat.zero_le f)
    (Nat.zero_le a) (Nat.zero_le b) (Nat.zero_le c)
  have h := mul_dvd_mul dv (pow_dvd_pow p (Nat.succ_le_succ (Nat.zero_le i)))
  have lower := Nat.le_of_dvd (Nat.mul_pos (core_pos rl ..) (pow_pos hp.pos _)) h
  have hq' := one_lt_pow₀ hq.one_lt (by omega : j+1 ≠ 0)
  have t := sigma_lt hd (dvd_mul_of_dvd_left h _) (lower.trans_lt
    (lt_mul_of_one_lt_right (Nat.mul_pos (core_pos rl ..) (pow_pos hp.pos _)) hq'))
  rw [((core_coprime rl hp hp₀ 0 0 0 0 0 0).pow_right 1).sum_divisors_mul, core_sum hrp rl, geom_eq hp] at t
  simp only [geom, Nat.zero_add, pow_one, core] at t
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem bounds {r p q k : ℕ} (hp : 133 ≤ p) (hq : 133 ≤ q) (rl : 113 ≤ r) (hk : 0 < k)
    (hs : base r*p*q*k < 10^21) : k ≤ 2400000 ∧ q ≤ 400000000 := by
  have high := (Nat.le_mul_of_pos_right (base r*p*q) hk).trans_lt hs
  have bp : 3200000000000 ≤ base r * p :=
    le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left (B*59) rl) hp)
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
    (hsml : r = 113 ∨ r = 127 ∨ r = 131 ∨ r = 137 ∨ r = 139 ∨ r = 149)
    (hp : 133 ≤ p) (hcp : p ≤ q) (hfac : factor r d e f a b c ≤ 2400000)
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
  rw [show factor r 0 e 0 0 0 0 = 19^e by simp [factor]] at hs claim
  have key : six r 0 e 0 0 0 0 = 5 * coeff e r := by
    rcases h6 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  rw [key, mul_assoc] at claim
  exact noThirty h6 hp hcp hs (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) claim.symm)

private theorem not_weird {r d e f a b c p q i j : ℕ} (hr : r.Prime)
    (path : r = 113 ∨ r = 127 ∨ r = 131 ∨ r = 137 ∨ r = 139 ∨ r = 149)
    (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p)
    (hlt : p < q) (hs : core r d e f a b c*p^(i+1)*q^(j+1) < 10^21)
    (hw : (core r d e f a b c*p^(i+1)*q^(j+1)).Weird)
    (hd : ∀ v ∈ (core r d e f a b c*p^(i+1)*q^(j+1)).properDivisors, v.Deficient) : False := by
  have rl : 113 ≤ r := by omega
  have ru : r ≤ 149 := by omega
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
  have hfac : factor r d e f a b c ≤ 2400000 := by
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
    have cs : Nat.Coprime 15 59 := by decide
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
    have so : Odd 59 := by decide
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
  [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(23,1,false),(43,1,false),(59,1,false)]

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

end OMA.Upper4359

open OMA.Upper4359

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1.H1 := by
  change closes slots 151 3 → closes slots 111 3
  rintro h151 xs ys ht
  obtain ⟨hx, hy, hl⟩ := ht
  obtain ⟨⟨r,h⟩,ys,rfl,hlen⟩ := List.length_eq_succ_iff.mp hl
  simp only [after, List.foldr_cons] at hy
  obtain ⟨lo, h₂, hr, ho, hh, hy⟩ := hy
  change after ys (r+2) at hy
  by_cases hu : 151 ≤ r
  · exact h151 _ _ ⟨hx, ⟨hu,h₂,hr,ho,hh,hy⟩, hl⟩
  have tab : ∀ v ∈ Finset.Ico 111 151, Nat.Prime v →
      v = 113 ∨ v = 127 ∨ v = 131 ∨ v = 137 ∨ v = 139 ∨ v = 149 := by decide +kernel
  have path := tab r (Finset.mem_Ico.mpr ⟨lo,by omega⟩) hr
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
