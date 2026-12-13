import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
import Mathlib.Tactic

/- The 2475 bridge in Fang's odd weird number search (arXiv:2207.12906).
The bound on n forces all tail exponents to be one. As in @para1lel's
other 31-prefix branches, intervals of sums of proper divisors cover all
large excesses. At excess 30, sieve all integers in [2475,3360]. The nine
supplied primes can pass through to the hypotheses. For every other r,
the congruence fixes p*q below the modulus, so small congruences on the
pair p*q, (1+p)*(1+q) suffice. Even the sieve does not need r prime. -/
namespace OMA.Bridge2475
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
private def base (r : ℕ) := B * 43 * r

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

private theorem coprime_B {p : ℕ} (hp : p.Prime) (hl : 43 ≤ p) : B.Coprime p := by
  rw [show B = 3*5*13*19*23*31 from by decide]
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide) d; omega)).symm

private theorem coprime_base {r p : ℕ} (_hr : r.Prime) (rl : 2475 ≤ r)
    (hp : p.Prime) (hl : r + 2 ≤ p) : (base r).Coprime p := by
  unfold base
  exact ((coprime_B hp (by omega)).mul_left (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide : 0 < 43) d; omega)).symm).mul_left
      (hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd (by omega : 0 < r) d; omega)).symm

set_option maxRecDepth 4096 in
private theorem first_cover : Covers (B*43).properDivisors 110000000 := by
  exact cover_checked (P := [3,5,13,19,23,31,43]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prefix_cover {r : ℕ} (hr : r.Prime) (rl : 2475 ≤ r) (ru : r ≤ 3360) :
    Covers (base r).properDivisors (100000000*r) := by
  have hc : (B*43).Coprime r := (coprime_B hr (by omega)).mul_left
    (hr.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd (by decide : 0 < 43) d; omega)).symm
  have hd : ∀ x ∈ (B*43).properDivisors, x ∣ B*43 := fun _ h => (Nat.mem_properDivisors.mp h).1
  have cov := first_cover.scale first_cover (by decide) hr.pos (by omega) (scaled_disjoint hd hr hc)
  intro z lo hi
  refine (cov.mono ?_) z lo (by omega)
  intro x hx
  refine Nat.mem_properDivisors.mpr ⟨extend_scaled hd (dvd_refl _) x hx, ?_⟩
  rcases mem_union.mp hx with h | h
  · exact (Nat.mem_properDivisors.mp h).2.trans_le (Nat.le_mul_of_pos_right _ hr.pos)
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  exact Nat.mul_lt_mul_of_pos_right (Nat.mem_properDivisors.mp hd).2 hr.pos

private theorem blocks {r p q : ℕ} (hr : r.Prime) (rl : 2475 ≤ r)
    (ru : r ≤ 3360) (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p) (hlt : p < q) (hu : q ≤ 1500000) :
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

private def allowed (r : ℕ) : Prop :=
  r = 2531 ∨ r = 2687 ∨ r = 2693 ∨ r = 2699 ∨ r = 2903 ∨ r = 2927 ∨ r = 2953 ∨ r = 3011 ∨ r = 3023

private instance (r : ℕ) : Decidable (allowed r) := by unfold allowed; infer_instance

-- The Euclidean recurrence is only a generator. The sieve checks its output directly.
private def trial : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, x, y => if x = 0 then 0 else ((x - trial n (y%x) x)*y - 1)/x

private def badPair (t y : ℕ) : Prop :=
  ∃ m ∈ Ico 2 6, ∀ a ∈ range m, ∀ b ∈ range m,
    a*b % m ≠ t % m ∨ (1+a)*(1+b) % m ≠ y % m

private instance (t y : ℕ) : Decidable (badPair t y) := by unfold badPair; infer_instance

private def reject (s n t : ℕ) : Prop :=
  Nat.gcd s n ≠ 1 ∨ (t < s ∧ n*t+1 = s*((n*t+1)/s) ∧
    (10^21 ≤ 15*n*t ∨ badPair t ((n*t+1)/s)))

private instance (s n t : ℕ) : Decidable (reject s n t) := by unfold reject; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem sieve : ∀ r ∈ Ico 2475 3361, allowed r ∨
    reject (7569408*(1+r)) (7572773*r) (trial 128 (7572773*r) (7569408*(1+r))) := by
  decide +kernel

private theorem reject_pair {s n t p q : ℕ} (h : reject s n t)
    (he : n*(p*q)+1 = s*((1+p)*(1+q))) (cap : p*q < s)
    (hs : 15*n*(p*q) < 10^21) : False := by
  have g1 : Nat.gcd s n = 1 := by
    have hdiv : Nat.gcd s n ∣ n*(p*q)+1 := by rw [he]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _
    exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) _)).mpr hdiv)
  rcases h with h | ⟨ts, ht, h⟩
  · exact h g1
  have hmod : n*(p*q)+1 ≡ n*t+1 [MOD s] := by
    rw [he, ht]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  have hprod := (Nat.ModEq.cancel_left_of_coprime g1
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hmod)).eq_of_lt_of_lt cap ts
  subst t
  rcases h with too_big | ⟨m,hm,h⟩
  · exact hs.not_ge too_big
  have y := Nat.eq_of_mul_eq_mul_left (by omega : 0 < s) (ht.symm.trans he)
  rw [y] at h
  have mp : 0 < m := lt_of_lt_of_le (by decide) (mem_Ico.mp hm).1
  rcases h (p%m) (mem_range.mpr (Nat.mod_lt _ mp)) (q%m) (mem_range.mpr (Nat.mod_lt _ mp)) with h | h
  · exact h (Nat.mul_mod p q m).symm
  · exact h (by rw [Nat.mul_mod, Nat.add_mod 1 (p%m), Nat.add_mod 1 (q%m),
      Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_mod, ← Nat.mul_mod])

private theorem sum_fixed : ∑ d ∈ (B*43).divisors, d = 227082240 := by
  rw [show B = 3*5*13*19*23*31 from by decide]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13*19*23*31) 43 by decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13*19*23) 31 by decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13*19) 23 by decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13) 19 by decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5) 13 by decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3) 5 by decide)]
  decide

private theorem rule30 {r p q : ℕ} (rl : 2475 ≤ r) (ru : r ≤ 3360) (hn : ¬ allowed r)
    (hs : base r*p*q < 10^21)
    (he : 227082240*(1+r)*(1+p)*(1+q) = 2*(base r*p*q)+30) : False := by
  have eq : 7572773*r*(p*q)+1 = 7569408*(1+r)*((1+p)*(1+q)) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 30)
    calc
      _ = 2*(base r*p*q)+30 := by unfold base B; ring
      _ = _ := by rw [← he]; ring
  have hsize : 15*(7572773*r)*(p*q) < 10^21 := by
    rw [show 15*(7572773*r)*(p*q) = base r*p*q by unfold base B; ring]
    exact hs
  have lower := Nat.mul_le_mul_right (p*q) (Nat.mul_le_mul_left 15 (Nat.mul_le_mul_left 7572773 rl))
  have cap : p*q < 7569408*(1+r) := by omega
  exact reject_pair ((sieve r (mem_Ico.mpr ⟨rl, by omega⟩)).resolve_left hn) eq cap hsize

private theorem not_weird {r p q : ℕ} (hr : r.Prime) (rl : 2475 ≤ r) (ru : r ≤ 3360)
    (hn : ¬ allowed r) (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p) (hlt : p < q)
    (hs : base r*p*q < 10^21) (hw : (base r*p*q).Weird)
    (hd : ∀ v ∈ (base r*p*q).properDivisors, v.Deficient) : False := by
  let n := base r*p*q
  have low := Nat.mul_le_mul_right q (Nat.mul_le_mul (Nat.mul_le_mul_left (B*43) rl)
    (by omega : 2475 ≤ p))
  have bound : 1500000 > q := by unfold base B at hs; unfold B at low; omega
  have cr : (B*43).Coprime r := (coprime_B hr (by omega)).mul_left
    (hr.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd (by decide : 0 < 43) d; omega)).symm
  have cp := coprime_base hr rl hp hp₀
  have cq : (base r*p).Coprime q := Nat.coprime_mul_iff_left.mpr
    ⟨coprime_base hr rl hq (hp₀.trans hlt.le), (Nat.coprime_primes hp hq).mpr hlt.ne⟩
  have full : ∑ i ∈ n.divisors, i = 227082240*(1+r)*(1+p)*(1+q) := by
    unfold n
    rw [cq.sum_divisors_mul, cp.sum_divisors_mul]
    unfold base
    rw [cr.sum_divisors_mul, sum_fixed, hr.sum_divisors, hp.sum_divisors, hq.sum_divisors]
    ring
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_lt hw.1
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
    omega
  have hi : z+1 ≤ 2*base r*p := by
    have hu := Nat.mul_pos (show 0 < base r by unfold base B; omega) hp.pos
    have d := hd (base r*p) (Nat.mem_properDivisors.mpr
      ⟨dvd_mul_right .., lt_mul_of_one_lt_right hu hq.one_lt⟩)
    unfold Nat.Deficient at d
    have d' : ∑ i ∈ (base r*p).divisors, i < 2*(base r*p) := by
      rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
    have dt := Nat.mul_le_mul_right q d'.le
    rw [mul_assoc 2 (base r*p) q] at dt
    unfold n at excess
    rw [cq.sum_divisors_mul, hq.sum_divisors, mul_add, mul_one] at excess
    rw [mul_assoc 2 (base r) p]
    omega
  have not30 : z+1 ≠ 30 := by
    intro h
    rw [h, full] at excess
    exact rule30 rl ru hn hs excess
  have odd : Odd n := (((show Odd (B*43) by decide).mul (hr.odd_of_ne_two (by omega))).mul
    (hp.odd_of_ne_two (by omega))).mul (hq.odd_of_ne_two (by omega))
  have dv : B ∣ n := by unfold n base; simp only [mul_assoc]; exact dvd_mul_right ..
  have three := dvd_trans (by decide : 3 ∣ B) dv
  have four : 24 ∣ ∑ x ∈ n.divisors, x := by
    rw [full]
    simp only [mul_assoc]
    exact dvd_mul_of_dvd_left (by decide : 24 ∣ 227082240) _
  obtain ⟨T,hT,he⟩ : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = z+1 := by
    by_cases hh : 31 ≤ z+1
    · exact blocks hr rl ru hp hq hp₀ hlt bound.le _ hh (by omega)
    have sm : z+1 = 6 ∨ z+1 = 18 := by obtain ⟨u, hu⟩ := odd; omega
    have sb : B.properDivisors ⊆ n.properDivisors := by
      intro x hx
      have h := Nat.mem_properDivisors.mp hx
      exact Nat.mem_properDivisors.mpr ⟨h.1.trans dv,h.2.trans_le (Nat.le_of_dvd hw.pos dv)⟩
    have sub : ({1,3,5,15} : Finset ℕ) ⊆ B.properDivisors := by
      intro x hx
      exact Nat.mem_properDivisors.mpr ((show ∀ x ∈ ({1,3,5,15} : Finset ℕ), x ∣ B ∧ x < B by decide) x hx)
    rcases sm with h|h
    · exact ⟨{1,5}, subset_trans (by decide) (sub.trans sb), by rw [h]; decide⟩
    · exact ⟨{3,15}, subset_trans (by decide) (sub.trans sb), by rw [h]; decide⟩
  apply hw.2
  refine ⟨hw.pos, n.properDivisors \ T, sdiff_subset, ?_⟩
  have hh := sum_sdiff (f := fun x => x) hT
  change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
  change ∑ x ∈ n.properDivisors \ T, x = n
  omega

private theorem single {r p q i j k : ℕ} (rl : 2475 ≤ r) (pl : 2475 ≤ p) (ql : 2475 ≤ q)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hs : B*43*r^i*p^j*q^k < 10^21) : i = 1 ∧ j = 1 ∧ k = 1 := by
  have small : i+j+k < 4 := by
    by_contra! he
    have contradiction : 10^21 ≤ B*43*r^i*p^j*q^k := calc
      _ ≤ B*43*2475^4 := by decide
      _ ≤ B*43*2475^(i+j+k) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)
      _ ≤ _ := by
        rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rl i))
          (Nat.pow_le_pow_left pl j)) (Nat.pow_le_pow_left ql k)
    exact hs.not_ge contradiction
  omega

private def Fits (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private theorem fixed_slot {p : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,1,true) :: L) xs) :
    ∃ ys, xs = (p,1) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  exact ⟨ys, by rw [show p = q from hf.2.1, show 1 = i from hf.2.2.2 rfl], hr⟩

private abbrev slots : List (ℕ × ℕ × Bool) :=
  [(3,1,true),(5,1,true),(13,1,true),(19,1,true),(23,1,true),(31,1,true),(43,1,true)]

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

private theorem remaining {r : ℕ} (hr : r.Prime) (rl : 2475 ≤ r) (ru : r ≤ 3360)
    (hn : ¬ allowed r) : closes (slots ++ [(r,1,false)]) (r+2) 2 := by
  rintro xs ys ⟨hx,hy,hl⟩
  obtain ⟨⟨p,j⟩,⟨q,k⟩,rfl⟩ := List.length_eq_two.mp hl
  simp only [after, List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨hp₀, _, hp, _, hj, hlt, _, hq, _, hk, _⟩ := hy
  obtain ⟨_, rfl, hx1⟩ := fixed_slot hx
  obtain ⟨_, rfl, hx2⟩ := fixed_slot hx1
  obtain ⟨_, rfl, hx3⟩ := fixed_slot hx2
  obtain ⟨_, rfl, hx4⟩ := fixed_slot hx3
  obtain ⟨_, rfl, hx5⟩ := fixed_slot hx4
  obtain ⟨_, rfl, hx6⟩ := fixed_slot hx5
  obtain ⟨_, rfl, hx7⟩ := fixed_slot hx6
  obtain ⟨⟨r',i⟩,tail,hf,ht,rfl⟩ := List.forall₂_cons_left_iff.mp hx7
  obtain rfl := List.forall₂_nil_left_iff.mp ht
  have hi : 1 ≤ i := hf.2.2.1
  have e : r = r' := hf.2.1
  subst r'
  unfold excludes
  intro _
  dsimp only
  intro hs hw hd
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, pow_one, mul_one, ← mul_assoc] at hs hw hd
  obtain ⟨rfl,rfl,rfl⟩ := single (i:=i) (p:=p) (q:=q) rl (by omega) (by omega) hi hj hk hs
  simp only [pow_one] at hs hw hd
  exact not_weird hr rl ru hn hp hq hp₀ (by omega) hs hw hd

end OMA.Bridge2475

open OMA.Bridge2475

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
  change (closes (slots ++ [(2531,1,false)]) 2533 2 ∧
    closes (slots ++ [(2687,1,false)]) 2689 2 ∧
    closes (slots ++ [(2693,1,false)]) 2695 2 ∧
    closes (slots ++ [(2699,1,false)]) 2701 2 ∧
    closes (slots ++ [(2903,1,false)]) 2905 2 ∧
    closes (slots ++ [(2927,1,false)]) 2929 2 ∧
    closes (slots ++ [(2953,1,false)]) 2955 2 ∧
    closes (slots ++ [(3011,1,false)]) 3013 2 ∧
    closes (slots ++ [(3023,1,false)]) 3025 2 ∧
    closes slots 3361 3) → closes slots 2475 3
  rintro ⟨h2531,h2687,h2693,h2699,h2903,h2927,h2953,h3011,h3023,h3361⟩ xs ys ⟨hx,hy,hl⟩
  obtain ⟨⟨r,h⟩,ys,rfl,hlen⟩ := List.length_eq_succ_iff.mp hl
  simp only [after, List.foldr_cons] at hy
  obtain ⟨lo,h₂,hr,ho,hh,hy⟩ := hy
  change after ys (r+2) at hy
  by_cases hu : 3361 ≤ r
  · exact h3361 _ _ ⟨hx, ⟨hu,h₂,hr,ho,hh,hy⟩, hl⟩
  apply push hr hh hx hy hlen
  by_cases he : allowed r
  · rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h2531
    · exact h2687
    · exact h2693
    · exact h2699
    · exact h2903
    · exact h2927
    · exact h2953
    · exact h3011
    · exact h3023
  exact remaining hr lo (by omega) he
