import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @para1lel

/-
For M = 3 · 5 · 13 · 19 · 23 · 31 · 43 · 2927, the size bound forces
n = M · p · q. Write T for the sum of the proper divisors of M. Their
subset sums cover [31, T − 31]. Adjoining
their p- and q-multiples gives an interval containing the excess
σ(n) - 2n. Removing a subset summing to this excess from the proper
divisors of n leaves a pseudoperfect representation.
-/

namespace OMA.DivisorIntervals2927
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
  (([3, 5, 13, 19, 23, 31, 43, 2927].foldl withPrime [1]).drop 8).dropLast

abbrev M : ℕ := 332482598565

set_option maxRecDepth 4096 in
private theorem prefix_cover : Covers M.properDivisors 332414200155 := by
  have hchain : (seed ++ extra).IsChain (· < ·) := by decide +kernel
  have hn : (seed ++ extra).Nodup := (List.isChain_iff_pairwise.mp hchain).imp LT.lt.ne
  obtain ⟨_, hne, dis⟩ := List.nodup_append.mp hn
  have hdis : ∀ d ∈ extra, d ∉ seed.toFinset := fun d hd h =>
    dis d (List.mem_toFinset.mp h) d hd rfl
  have divs : (seed ++ extra).all (fun d => decide (d ∣ M ∧ d < M)) = true := by decide +kernel
  have h := extend_list seed_cover hne hdis (by decide +kernel)
  rw [show 110 + extra.sum = 332414200155 from by decide +kernel] at h
  apply h.mono
  intro d hd
  rw [← List.toFinset_append] at hd
  exact Nat.mem_properDivisors.mpr (of_decide_eq_true (List.all_eq_true.mp divs d (List.mem_toFinset.mp hd)))


private theorem factorization : M = 3 * 5 * 13 * 19 * 23 * 31 * 43 * 2927 := by decide

private theorem coprime_prefix {p : ℕ} (hp : p.Prime) (h : 2929 ≤ p) : M.Coprime p := by
  rw [factorization]
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide) d; omega)).symm

private theorem prime_sum {p : ℕ} (hp : p.Prime) : ∑ i ∈ p.divisors, i = p + 1 := by
  rw [hp.divisors, sum_pair hp.ne_one.symm, add_comm]

private theorem prefix_sum : ∑ i ∈ M.divisors, i = 664896798720 := by
  rw [factorization]
  rw [Nat.Coprime.sum_divisors_mul (by decide : (3*5*13*19*23*31*43).Coprime 2927),
    Nat.Coprime.sum_divisors_mul (by decide : (3*5*13*19*23*31).Coprime 43),
    Nat.Coprime.sum_divisors_mul (by decide : (3*5*13*19*23).Coprime 31),
    Nat.Coprime.sum_divisors_mul (by decide : (3*5*13*19).Coprime 23),
    Nat.Coprime.sum_divisors_mul (by decide : (3*5*13).Coprime 19),
    Nat.Coprime.sum_divisors_mul (by decide : (3*5).Coprime 13),
    Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime 3 5),
    prime_sum (by decide : Nat.Prime 3), prime_sum (by decide : Nat.Prime 5),
    prime_sum (by decide : Nat.Prime 13), prime_sum (by decide : Nat.Prime 19),
    prime_sum (by decide : Nat.Prime 23), prime_sum (by decide : Nat.Prime 31),
    prime_sum (by decide : Nat.Prime 43), prime_sum (by norm_num : Nat.Prime 2927)]

private theorem tail_sum {p : ℕ} (hp : p.Prime) (h : 2929 ≤ p) :
    ∑ i ∈ (M * p).divisors, i = 664896798720 * (p+1) := by
  rw [(coprime_prefix hp h).sum_divisors_mul, prefix_sum, prime_sum hp]

private theorem enough (p q z : ℕ) (hp : 9721 ≤ p) (hq : 9724 ≤ q)
    (he : z + 68398410 * (p*q) = 664896798720 * (p+q+1)) :
    z + 31 ≤ 332414200155 + 332414200124 * p + 332414200124 * q := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hq
  nlinarith [Nat.zero_le (u*v)]

private theorem lower_bounds {p q : ℕ} (hlt : p < q) (hq : q.Prime)
    (hdef : 664896798720 * (p+1) < 2 * 332482598565 * p) :
    9721 ≤ p ∧ 9724 ≤ q := by
  have hp : 9721 ≤ p := by omega
  have hq₂ : q ≠ 9722 := by rintro rfl; exact absurd hq (by norm_num)
  have hq₃ : q ≠ 9723 := by rintro rfl; exact absurd hq (by norm_num)
  omega

/-- With excess 30, the product and sum of the tail primes must both be
    congruent to 2 modulo 3, which is impossible. -/
private theorem no30 (p q : ℕ) (hpq : p*q < 3007676205)
    (he : 30 + 68398410 * (p*q) = 664896798720 * (p+q+1)) : False := by
  have he' : 2279947 * (p*q) + 1 = 22163226624 * (p+q+1) := by linarith only [he]
  have hmod : 2279947 * (p*q) + 1 ≡ 2279947 * 1549274717 + 1 [MOD 22163226624] := by
    rw [he']
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans (by decide)
  have hprod : p*q = 1549274717 :=
    (Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 22163226624 2279947 = 1)
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hmod)).eq_of_lt_of_lt (by omega) (by decide)
  have hsum : p+q = 159374 := by linarith only [hprod, he']
  have mod₃ : p*q % 3 = 2 := by rw [hprod]
  rw [Nat.mul_mod] at mod₃
  have hp₃ : p % 3 < 3 := Nat.mod_lt _ (by decide)
  have hq₃ : q % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases hp' : p % 3 <;> interval_cases hq' : q % 3 <;> omega

private theorem excess_large (p q z : ℕ) (hpq : p*q < 3007676205) (hz : 0 < z)
    (he : z + 68398410 * (p*q) = 664896798720 * (p+q+1)) : 31 ≤ z := by
  by_contra! hs
  have hd : 30 ∣ z := by
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (by decide : 30 ∣ 68398410) (p*q))).mpr
    rw [he]
    exact dvd_mul_of_dvd_left (by decide) _
  have h30 : z = 30 := le_antisymm (by omega) (Nat.le_of_dvd hz hd)
  exact no30 p q hpq (h30 ▸ he)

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

private theorem not_weird {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp₀ : 2929 ≤ p)
    (hlt : p < q) (hs : M*p*q < 10^21) (hw : (M*p*q).Weird)
    (hd : ∀ d ∈ (M*p*q).properDivisors, d.Deficient) : False := by
  have prod : p*q < 3007676205 := by rw [Nat.mul_assoc] at hs; unfold M at hs; omega
  have hq₀ : 2929 ≤ q := by omega
  have qmax : q ≤ 1050000 := by have := Nat.mul_le_mul_right q hp₀; omega
  have cp := coprime_prefix hp hp₀
  have cq := coprime_prefix hq hq₀
  have cq' := Nat.coprime_mul_iff_left.mpr ⟨cq, (Nat.coprime_primes hp hq).mpr hlt.ne⟩
  have tail := hd (M*p) (Nat.mem_properDivisors.mpr
    ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right (Nat.mul_pos (by decide) hp.pos) hq.one_lt⟩)
  obtain ⟨hmin, hmin'⟩ := lower_bounds hlt hq (by
    have t := tail_sum hp hp₀
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at t
    unfold Nat.Deficient at tail
    unfold M at tail t
    omega)
  have hsum : ∑ x ∈ (M*p*q).divisors, x = 664896798720 * (p+1) * (q+1) := by
    rw [cq'.sum_divisors_mul, tail_sum hp hp₀, prime_sum hq]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_lt hw.1
  have excess : z+1 + 68398410 * (p*q) = 664896798720 * (p+q+1) := by
    rw [hz] at hsum
    unfold M at hsum
    linarith
  have base : ∀ d ∈ M.properDivisors, d ∣ M := fun _ h => (Nat.mem_properDivisors.mp h).1
  have h1 := prefix_cover.scale prefix_cover (by decide) hp.pos (by omega)
    (scaled_disjoint base hp cp)
  have h2 := h1.scale prefix_cover (by decide) hq.pos (by omega)
    (scaled_disjoint (extend_scaled (p := p) base (dvd_refl M)) hq cq')
  obtain ⟨T, hT, he⟩ := h2 (z+1) (excess_large _ _ _ prod (by omega) excess)
    (enough _ _ _ hmin hmin' excess)
  have hsub : T ⊆ (M*p*q).properDivisors := by
    intro d h
    refine Nat.mem_properDivisors.mpr ⟨extend_scaled (extend_scaled base (dvd_refl M))
      (dvd_mul_right _ _) d (hT h), ?_⟩
    rcases mem_union.mp (hT h) with h | h
    · exact lt_of_le_of_lt (Nat.le_of_dvd (Nat.mul_pos (by decide) hp.pos)
        (extend_scaled base (dvd_refl M) d h))
        (lt_mul_of_one_lt_right (Nat.mul_pos (by decide) hp.pos) hq.one_lt)
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h
    exact Nat.mul_lt_mul_of_pos_right (lt_trans (Nat.mem_properDivisors.mp ha).2
      (lt_mul_of_one_lt_right (by decide) hp.one_lt)) hq.pos
  apply hw.2
  refine ⟨Nat.mul_pos (Nat.mul_pos (by decide) hp.pos) hq.pos,
    (M*p*q).properDivisors \ T, sdiff_subset, ?_⟩
  have := sum_sdiff (f := fun i => i) hsub
  omega


private theorem reduce_exponents {a p i q j : ℕ} (ha : 1 ≤ a) (hp₀ : 2929 ≤ p)
    (hp : p.Prime) (hi : 0 < i) (hlt : p+2 ≤ q) (hq : q.Prime) (hj : 0 < j)
    (hs : 113591595 * 2927^a * p^i * q^j < 10^21) :
    (113591595 * 2927^a * p^i * q^j).Weird →
    (∀ d ∈ (113591595 * 2927^a * p^i * q^j).properDivisors, d.Deficient) → False := by
  have ap : 2927 ≤ 2927^a := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2927) ha
  have pp : 2929 ≤ p^i := hp₀.trans (by simpa using Nat.pow_le_pow_right hp.pos hi)
  have qp : 2929 ≤ q^j := le_trans (show 2929 ≤ q by omega)
    (by simpa using Nat.pow_le_pow_right hq.pos hj)
  have ea : a = 1 := by
    by_contra ne
    have h := Nat.pow_le_pow_right (by decide : 0 < 2927) (show 2 ≤ a by omega)
    have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 113591595 h) pp) qp
    exact (not_le_of_gt hs) (le_trans (by decide) low)
  have ei : i = 1 := by
    by_contra ne
    have h := (Nat.pow_le_pow_left hp₀ 2).trans (Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ i))
    have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 113591595 ap) h) qp
    exact (not_le_of_gt hs) (le_trans (by decide) low)
  have ej : j = 1 := by
    by_contra ne
    have h := (Nat.pow_le_pow_left (by omega : 2929 ≤ q) 2).trans
      (Nat.pow_le_pow_right hq.pos (by omega : 2 ≤ j))
    have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 113591595 ap) pp) h
    exact (not_le_of_gt hs) (le_trans (by decide) low)
  simp only [ea,ei,ej,pow_one] at hs ⊢
  exact not_weird hp hq hp₀ (by omega) hs

private def Fits (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private theorem fixed_slot {p : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,1,true) :: L) xs) :
    ∃ ys, xs = (p,1) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  exact ⟨ys, by rw [show p = q from hf.2.1, show 1 = i from hf.2.2.2 rfl], hr⟩

end OMA.DivisorIntervals2927

open OMA.DivisorIntervals2927

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro xs ys hfit _
  obtain ⟨hx,hy,hlen⟩ := hfit
  obtain ⟨⟨p,i⟩,⟨q,j⟩,rfl⟩ := List.length_eq_two.mp hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨hp₀, _, hp, _, hi, hlt, _, hq, _, hj, _⟩ := hy
  obtain ⟨_, rfl, h₁⟩ := fixed_slot hx
  obtain ⟨_, rfl, h₂⟩ := fixed_slot h₁
  obtain ⟨_, rfl, h₃⟩ := fixed_slot h₂
  obtain ⟨_, rfl, h₄⟩ := fixed_slot h₃
  obtain ⟨_, rfl, h₅⟩ := fixed_slot h₄
  obtain ⟨_, rfl, h₆⟩ := fixed_slot h₅
  obtain ⟨_, rfl, h₇⟩ := fixed_slot h₆
  obtain ⟨⟨r,a⟩,zs,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h₇
  have ha : 1 ≤ a := hf.2.2.1
  have er : 2927 = r := hf.2.1
  have ez := List.forall₂_nil_left_iff.mp hr
  subst r zs
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, pow_one, mul_one, ← mul_assoc]
  exact reduce_exponents ha hp₀ hp hi hlt hq hj
