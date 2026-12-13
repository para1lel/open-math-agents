import OMAReductions.R_oeis_a350072_R2_H2_R1
import Mathlib

-- Reduction oeis-a350072.R2.H2.R1.H1.R1 of step oeis-a350072.R2.H2.R1.H1
-- Credit: @para1lel
-- Starting from @aiandcivilization #239795 and #239831 and the next-prime
-- formulation of @yuka30240 in R1. The Pell argument is adapted from our
-- #272333, following @laurilehtinen on Ljunggren (A208242, LTS receipt
-- 12875, wiki 611578). The order argument is from our #273433 for the
-- reduction of @7fff-zip #171584.
--
-- A positive determinant between the two order multiples restricts the
-- reverse order d at fixed gap g. The base p must divide g^d−1. We check
-- the factorizations and a cubic Wieferich obstruction through gap 42,
-- using Lucas witnesses for the large primes. Overlapping prime intervals
-- then force p ≥ 15683. For larger gaps each test is finite at fixed g.

namespace OMA.R_oeis_a350072_R2_H2_R1_H1_R1
open Finset OMA.S_oeis_a350072

set_option maxHeartbeats 850000 in
private lemma geom_sum_lt103 {p n : ℕ} (hp : 0 < p) (hn : 2 ≤ n) :
    ∑ i ∈ range (n + 1), p ^ i < (p + 1) ^ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [sum_range_succ]
    nlinarith
  | succ n _ ih =>
    rw [geom_sum_succ, pow_succ' (p + 1), add_mul, one_mul]
    exact add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ih hp)
      (Nat.one_le_pow _ _ (Nat.succ_pos p))

-- The factorization argument adapts @aiandcivilization's singleton_large_p_overflow
-- in oeis-a350072.R2.H2.R1.
set_option maxHeartbeats 850000 in
private lemma reduce103 {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hle : ∀ r : ℕ, p < r → r.Prime → q ≤ r) (he : 2 ≤ e)
    (ho : ∀ r : ℕ, 1 < r → r ∣ 2 * e + 1 → orderOf (p : ZMod q) = r ∧ r ∣ q - 1)
    (hf : ∀ r : ℕ, r.Prime → (∑ j ∈ range (2 * e + 1), p ^ j : ℕ).factorization r ≤
      (q ^ (2 * e)).factorization r) :
    (2 * e + 1).Prime ∧ 7 ≤ p ∧ 2 * (2 * e + 1) ∣ q - 1 ∧
      ∃ a : ℕ, 3 ≤ a ∧ a < 2 * e ∧ (∑ i ∈ range (2 * e + 1), p ^ i) = q ^ a ∧
        p ^ (2 * e) < q ^ a := by
  have hp2 := hp.two_le
  obtain ⟨hord, hd⟩ := ho (2 * e + 1) (by omega) (dvd_refl _)
  have hprime : (2 * e + 1).Prime := by
    have hm : (2 * e + 1).minFac.Prime := Nat.minFac_prime (by omega)
    have heq := hord.symm.trans (ho _ hm.one_lt (Nat.minFac_dvd _)).1
    rw [heq]
    exact hm
  have hdouble : 2 * (2 * e + 1) ∣ q - 1 := by
    have hc : Nat.Coprime 2 (2 * e + 1) := Nat.coprime_two_left.mpr ⟨e, rfl⟩
    exact hc.mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp (hq.even_sub_one (by omega))) hd
  have hp7 : 7 ≤ p := by
    have hbound := Nat.le_of_dvd (show 0 < q - 1 by omega) hdouble
    by_contra! h
    have := hle 7 h (by decide)
    omega
  have hlast : p ^ (2 * e) < ∑ j ∈ range (2 * e + 1), p ^ j := by
    rw [geom_sum_succ']
    exact Nat.lt_add_of_pos_right (sum_pos (fun _ _ => pow_pos hp.pos _)
      ⟨0, mem_range.mpr (by omega)⟩)
  have hdvd : (∑ j ∈ range (2 * e + 1), p ^ j) ∣ q ^ (2 * e) := by
    refine (Nat.factorization_le_iff_dvd (Nat.zero_le _ |>.trans_lt hlast).ne'
      (pow_ne_zero _ hq.ne_zero)).mp (Finsupp.le_def.mpr fun r => ?_)
    by_cases hr : r.Prime
    · exact hf r hr
    · rw [Nat.factorization_eq_zero_of_not_prime _ hr]
      exact Nat.zero_le _
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hq).mp hdvd
  rw [ha] at hlast
  refine ⟨hprime, hp7, hdouble, a, ?_, ?_, ha, hlast⟩
  · obtain ⟨r, hr, hpr, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
    have hq2 : q ≤ p ^ 2 := by
      rw [pow_two]
      exact (hle r hpr hr).trans (hr2.trans (Nat.mul_le_mul_right p hp2))
    by_contra! hsmall
    apply hlast.not_ge
    calc
      q ^ a ≤ q ^ 2 := Nat.pow_le_pow_right hq.pos (by omega)
      _ ≤ (p ^ 2) ^ 2 := Nat.pow_le_pow_left hq2 _
      _ = p ^ (2 * 2) := (pow_mul _ _ _).symm
      _ ≤ p ^ (2 * e) := Nat.pow_le_pow_right hp.pos (by omega)
  · apply (Nat.pow_lt_pow_iff_right hq.one_lt).mp
    rw [← ha]
    exact (geom_sum_lt103 hp.pos (by omega)).trans_le (Nat.pow_le_pow_left hpq _)

set_option maxHeartbeats 5000000 in
private theorem odd_length_impossible {p k y : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k)
    (he : (∑ i ∈ range (2*k+1), p^i) = y^2) : False := by
  let pellB (b : ℕ) : ℕ → ℕ × ℕ := Nat.rec (motive := fun _ => ℕ × ℕ) (1, 1)
    (fun _ w => ((2 * b - 1) * w.1 + 2 * (b - 1) * w.2,
                 2 * b * w.1 + (2 * b - 1) * w.2))
  let XB (b j : ℕ) : ℕ := (pellB b j).1
  let YB (b j : ℕ) : ℕ := (pellB b j).2
  -- Descend the generalized Pell equation to the initial pair.
  have pellB_classified {b : ℕ} (hb : 1 < b) :
      ∀ X Y : ℕ, b * X ^ 2 = (b - 1) * Y ^ 2 + 1 → ∃ j : ℕ, X = XB b j ∧ Y = YB b j := by
    intro X
    induction X using Nat.strong_induction_on with
    | _ X ih =>
      intro Y heq
      have hXpos : 0 < X := by
        by_contra! h0
        have hX0 : X = 0 := by omega
        rw [hX0] at heq
        omega
      by_cases hX1 : X = 1
      · subst hX1
        have hY1 : Y = 1 := by
          have : (b - 1) * Y ^ 2 = (b - 1) * 1 := by omega
          have hY2 : Y ^ 2 = 1 := Nat.eq_of_mul_eq_mul_left (by omega) this
          nlinarith
        exact ⟨0, rfl, hY1⟩
      · have hXgt : 1 < X := by omega
        have hXY : X < Y := by
          by_contra! hle
          have hsq : Y ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hle 2
          have hmul : (b - 1) * Y ^ 2 ≤ (b - 1) * X ^ 2 := Nat.mul_le_mul_left _ hsq
          zify [show 1 ≤ b by omega] at heq hmul hXgt ⊢
          nlinarith
        have hX'pos : 2 * (b - 1) * Y < (2 * b - 1) * X := by
          have hsq : (2 * (b - 1) * Y) ^ 2 < ((2 * b - 1) * X) ^ 2 := by
            zify [show 1 ≤ b by omega, show 1 ≤ 2 * b by omega] at heq ⊢
            nlinarith
          exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq
        have hY'pos : 2 * b * X < (2 * b - 1) * Y := by
          by_contra! hle
          have h1 : ((2 * b - 1) * Y) ^ 2 ≤ (2 * b * X) ^ 2 := Nat.pow_le_pow_left hle 2
          have hY2 : Y ^ 2 ≤ 4 * b := by
            zify [show 1 ≤ b by omega, show 1 ≤ 2 * b by omega] at heq h1 ⊢
            have h4b : (4 * (b : ℤ)) * ((b : ℤ) * (X : ℤ) ^ 2) =
                (4 * (b : ℤ)) * (((b : ℤ) - 1) * (Y : ℤ) ^ 2 + 1) := congrArg _ heq
            linarith
          have hdiff : Y ^ 2 - 1 = b * (Y ^ 2 - X ^ 2) := by
            have hYX2 : X ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left hXY.le 2
            have hY1 : 1 ≤ Y ^ 2 := by nlinarith
            zify [hYX2, hY1, show 1 ≤ b by omega] at heq ⊢
            linarith
          have hgap : X ^ 2 + 4 ≤ Y ^ 2 := by nlinarith
          have hmul : b * 4 ≤ b * (Y ^ 2 - X ^ 2) := Nat.mul_le_mul_left _ (by omega)
          omega
        let X' := (2 * b - 1) * X - 2 * (b - 1) * Y
        let Y' := (2 * b - 1) * Y - 2 * b * X
        have hX'lt : X' < X := by
          dsimp [X']
          zify [hX'pos.le, show 1 ≤ b by omega, show 1 ≤ 2 * b by omega]
          nlinarith
        have heq' : b * X' ^ 2 = (b - 1) * Y' ^ 2 + 1 := by
          dsimp [X', Y']
          zify [hX'pos.le, hY'pos.le, show 1 ≤ b by omega, show 1 ≤ 2 * b by omega] at heq ⊢
          linear_combination heq
        obtain ⟨j, hXj, hYj⟩ := ih X' hX'lt Y' heq'
        refine ⟨j + 1, ?_, ?_⟩
        · change X = (2 * b - 1) * XB b j + 2 * (b - 1) * YB b j
          rw [← hXj, ← hYj]
          dsimp [X', Y']
          zify [hX'pos.le, hY'pos.le, show 1 ≤ b by omega, show 1 ≤ 2 * b by omega]
          ring
        · change Y = 2 * b * XB b j + (2 * b - 1) * YB b j
          rw [← hXj, ← hYj]
          dsimp [X', Y']
          zify [hX'pos.le, hY'pos.le, show 1 ≤ b by omega, show 1 ≤ 2 * b by omega]
          ring

  have real_binom_split (r : ℕ) (u v : ℝ) :
      (∑ s ∈ range (r + 1), ((2 * r + 1).choose (2 * s + 1) : ℝ) * u ^ (2 * s + 1) * v ^ (2 * r - 2 * s)) =
        ((u + v) ^ (2 * r + 1) + (u - v) ^ (2 * r + 1)) / 2 := by
    have hsplit : ∀ m (f : ℕ → ℝ), ∑ k ∈ range (2 * m + 2), f k =
        (∑ s ∈ range (m + 1), f (2 * s)) + ∑ s ∈ range (m + 1), f (2 * s + 1) := by
      intro m f
      induction m with
      | zero => simp [Finset.sum_range_succ]
      | succ k ih =>
        rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, ih,
          Finset.sum_range_succ (f := fun s => f (2 * s)) (k + 1),
          Finset.sum_range_succ (f := fun s => f (2 * s + 1)) (k + 1),
          show 2 * (k + 1) = 2 * k + 2 by omega,
          show 2 * k + 2 + 1 = 2 * k + 3 by omega]
        ring
    have hadd := add_pow u v (2 * r + 1)
    have hsub : (u - v) ^ (2 * r + 1) =
        ∑ k ∈ range (2 * r + 2), u ^ k * (-v) ^ (2 * r + 1 - k) * ((2 * r + 1).choose k : ℝ) := by
      simpa [sub_eq_add_neg] using add_pow u (-v) (2 * r + 1)
    have h1 := hsplit r (fun k => u ^ k * v ^ (2 * r + 1 - k) * ((2 * r + 1).choose k : ℝ))
    have h2 := hsplit r (fun k => u ^ k * (-v) ^ (2 * r + 1 - k) * ((2 * r + 1).choose k : ℝ))
    have hev : ∀ s ∈ range (r + 1),
        u ^ (2 * s) * (-v) ^ (2 * r + 1 - 2 * s) * ((2 * r + 1).choose (2 * s) : ℝ) =
        -(u ^ (2 * s) * v ^ (2 * r + 1 - 2 * s) * ((2 * r + 1).choose (2 * s) : ℝ)) := by
      intro s hs
      have hsle : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [neg_pow, show 2 * r + 1 - 2 * s = 2 * (r - s) + 1 by omega, Odd.neg_one_pow ⟨r - s, rfl⟩]
      ring
    have hodd : ∀ s ∈ range (r + 1),
        u ^ (2 * s + 1) * (-v) ^ (2 * r + 1 - (2 * s + 1)) * ((2 * r + 1).choose (2 * s + 1) : ℝ) =
        u ^ (2 * s + 1) * v ^ (2 * r + 1 - (2 * s + 1)) * ((2 * r + 1).choose (2 * s + 1) : ℝ) := by
      intro s hs
      have hsle : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [neg_pow, show 2 * r + 1 - (2 * s + 1) = 2 * (r - s) by omega, Even.neg_one_pow ⟨r - s, by ring⟩]
      ring
    rw [Finset.sum_congr rfl hev, Finset.sum_neg_distrib, Finset.sum_congr rfl hodd] at h2
    have heq1 : ∑ s ∈ range (r + 1), ((2 * r + 1).choose (2 * s + 1) : ℝ) * u ^ (2 * s + 1) * v ^ (2 * r - 2 * s) =
        ∑ s ∈ range (r + 1), u ^ (2 * s + 1) * v ^ (2 * r + 1 - (2 * s + 1)) * ((2 * r + 1).choose (2 * s + 1) : ℝ) := by
      apply Finset.sum_congr rfl; intro s _; rw [show 2 * r + 1 - (2 * s + 1) = 2 * r - 2 * s by omega]; ring
    linarith only [hadd, hsub, h1, h2, heq1]
  have hp1 := hp.one_lt
  have hpell : p * (p ^ k) ^ 2 = (p - 1) * y ^ 2 + 1 := by
    have hid : (∑ i ∈ range (2 * k + 1), p ^ i) * (p - 1) + 1 = p ^ (2 * k + 1) := by
      simpa only [show p - 1 + 1 = p by omega] using geom_sum_mul_add (p - 1) (2 * k + 1)
    rw [he] at hid
    rw [← pow_mul, mul_comm k 2, ← pow_succ', ← hid, mul_comm (y ^ 2)]
  obtain ⟨j, hXj, _⟩ := pellB_classified hp1 (p ^ k) y hpell
  have hjpos : 0 < j := by
    by_contra! h0
    rw [show j = 0 by omega] at hXj
    change p ^ k = 1 at hXj
    exact (one_lt_pow₀ hp1 hk.ne').ne' hXj
  -- Express the first coordinate by the odd part of a binomial expansion.
  let u := Real.sqrt (p : ℝ)
  let v := Real.sqrt ((p - 1 : ℕ) : ℝ)
  have hu : u ^ 2 = (p : ℝ) := Real.sq_sqrt (by positivity)
  have hv : v ^ 2 = ((p - 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hclosed (z : ℝ) (hz : z ^ 2 = ((p - 1 : ℕ) : ℝ)) (r : ℕ) :
      (u + z) ^ (2 * r + 1) = (XB p r : ℝ) * u + (YB p r : ℝ) * z := by
    induction r with
    | zero =>
      change (u + z) ^ 1 = ((1 : ℕ) : ℝ) * u + ((1 : ℕ) : ℝ) * z
      simp
    | succ r ih =>
      have hsq : (u + z) ^ 2 = ((2 * p - 1 : ℕ) : ℝ) + 2 * u * z := by
        push_cast [show 1 ≤ p by omega, show 1 ≤ 2 * p by omega] at hz ⊢
        linarith only [hu, hz]
      rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, pow_add, ih, hsq]
      change _ = (((2 * p - 1) * XB p r + 2 * (p - 1) * YB p r : ℕ) : ℝ) * u +
        ((2 * p * XB p r + (2 * p - 1) * YB p r : ℕ) : ℝ) * z
      push_cast
      linear_combination 2 * (XB p r : ℝ) * z * hu + 2 * (YB p r : ℝ) * u * hz
  have hXeq : XB p j = ∑ s ∈ range (j + 1),
      (2 * j + 1).choose (2 * s + 1) * p ^ s * (p - 1) ^ (j - s) := by
    have hupos : 0 < u := Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)
    apply Nat.cast_injective (R := ℝ)
    apply mul_right_cancel₀ hupos.ne'
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Eq.trans ?_ (Eq.symm (Finset.sum_congr rfl ?_ : _ =
      ∑ s ∈ range (j + 1), ((2 * j + 1).choose (2 * s + 1) : ℝ) * u ^ (2 * s + 1) * v ^ (2 * j - 2 * s)))
    · rw [real_binom_split, sub_eq_add_neg, hclosed v hv, hclosed (-v) (by rw [neg_sq, hv])]
      ring
    · intro s hs
      have hsle : s ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      push_cast
      rw [pow_succ u, pow_mul u, hu, show 2 * j - 2 * s = 2 * (j - s) by omega, pow_mul v, hv]
      ring
  have hbound (s : ℕ) (hs : 0 < s) : 2 * s + 1 < p ^ s := by
    have h : 4 * s + 1 ≤ 5 ^ s := by
      clear hs
      induction s with
      | zero => decide
      | succ s ih => rw [pow_succ]; omega
    have hle := Nat.pow_le_pow_left hp5 s
    omega
  have hge (r : ℕ) : p ^ r ≤ XB p r := by
    induction r with
    | zero => exact le_refl 1
    | succ r ih =>
      change p ^ (r + 1) ≤ (2 * p - 1) * XB p r + 2 * (p - 1) * YB p r
      rw [pow_succ']
      exact le_trans (Nat.mul_le_mul (by omega) ih) (Nat.le_add_right _ _)
  -- All terms after the first have strictly larger p-adic valuation.
  have : Fact p.Prime := ⟨hp⟩
  let a := padicValNat p (2 * j + 1)
  have hak : a < k := by
    by_contra! hle
    have hd : p ^ k ∣ 2 * j + 1 := (padicValNat_dvd_iff_le (by omega)).mpr hle
    have := Nat.le_of_dvd (by omega) hd
    have := hge j
    have := hbound j hjpos
    omega
  have hdiv : p ^ (a + 1) ∣ XB p j := hXj ▸ Nat.pow_dvd_pow p hak
  rw [hXeq, Finset.sum_range_succ'] at hdiv
  have htail : p ^ (a + 1) ∣ ∑ t ∈ range j,
      (2 * j + 1).choose (2 * (t + 1) + 1) * p ^ (t + 1) * (p - 1) ^ (j - (t + 1)) := by
    apply Finset.dvd_sum
    intro t ht
    let s := t + 1
    have hs : 0 < s := Nat.succ_pos _
    have hsj : s ≤ j := Finset.mem_range.mp ht
    have hlt : padicValNat p (2 * s + 1) < s := by
      by_contra! hle
      have hd : p ^ s ∣ 2 * s + 1 := (padicValNat_dvd_iff_le (by omega)).mpr hle
      exact (hbound s hs).not_ge (Nat.le_of_dvd (by omega) hd)
    have hmul : (2 * s + 1) * (2 * j + 1).choose (2 * s + 1) =
        (2 * j + 1) * (2 * j).choose (2 * s) := by
      linarith only [Nat.add_one_mul_choose_eq (2 * j) (2 * s)]
    have hd : p ^ a ∣ (2 * s + 1) * (2 * j + 1).choose (2 * s + 1) := by
      rw [hmul]
      exact dvd_mul_of_dvd_left pow_padicValNat_dvd _
    have hpos : 0 < (2 * j + 1).choose (2 * s + 1) := Nat.choose_pos (by omega)
    have hle := (padicValNat_dvd_iff_le (by positivity)).mp hd
    rw [padicValNat.mul (by omega) hpos.ne'] at hle
    apply dvd_mul_of_dvd_left
    refine dvd_trans (Nat.pow_dvd_pow p (show a + 1 ≤
      padicValNat p ((2 * j + 1).choose (2 * s + 1)) + s by omega)) ?_
    rw [pow_add]
    exact mul_dvd_mul pow_padicValNat_dvd (dvd_refl _)
  have hhead := (Nat.dvd_add_right htail).mp hdiv
  simp only [mul_zero, zero_add, Nat.choose_one_right, pow_zero, mul_one, Nat.sub_zero] at hhead
  have hcop : Nat.Coprime (p ^ (a + 1)) ((p - 1) ^ j) :=
    ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).pow_right j).pow_left _
  have hbad := (padicValNat_dvd_iff_le (by omega : 2 * j + 1 ≠ 0)).mp
    (hcop.dvd_of_dvd_mul_right hhead)
  omega

set_option maxHeartbeats 850000 in
private lemma setup103 {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hle : ∀ r : ℕ, p < r → r.Prime → q ≤ r) (he : 2 ≤ e)
    (ho : ∀ r : ℕ, 1 < r → r ∣ 2 * e + 1 → orderOf (p : ZMod q) = r ∧ r ∣ q - 1)
    (hf : ∀ r : ℕ, r.Prime → (∑ j ∈ range (2 * e + 1), p ^ j : ℕ).factorization r ≤
      (q ^ (2 * e)).factorization r) :
    11 ≤ p ∧ q < 2*p ∧ (2*e+1).Prime ∧ 2*e+1 ≤ p ∧ 2*(2*e+1) ∣ q-1 ∧
      ∃ a : ℕ, 3 ≤ a ∧ a+2 ≤ 2*e+1 ∧ Odd a ∧ (∑ i ∈ range (2*e+1), p^i) = q^a ∧
        p^(2*e)<q^a := by
  obtain ⟨hn,h7,h2,a,ha,hae,hs,hlt⟩ := reduce103 hp hq hpq hle he ho hf
  obtain ⟨r,hr,hrp,hr2⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have hq2 := (hle r hrp hr).trans hr2
  have hodd := hq.odd_iff.mpr (by omega)
  have hq' : q < 2*p := by obtain ⟨t,ht⟩ := hodd; omega
  have hs2 := Nat.le_of_dvd (by omega : 0<q-1) h2
  have hp11 : 11 ≤ p := by
    by_contra! h
    have hu := hle 11 h (by decide)
    have hp7 : p=7 := by interval_cases p <;> first | rfl | contradiction | norm_num at hp
    have hq11 : q=11 := by omega
    have he2 : e=2 := by omega
    have ha3 : a=3 := by omega
    rw [hp7,hq11,he2,ha3] at hlt
    exact (by decide : ¬ (7:ℕ)^(2*2)<11^3) hlt
  refine ⟨hp11,hq',hn,by omega,h2,a,ha,by omega,?_,hs,hlt⟩
  rcases Nat.even_or_odd a with h | h
  · obtain ⟨b,hb⟩ := h
    rw [hb,← two_mul,mul_comm 2 b,pow_mul] at hs
    exact (odd_length_impossible hp (by omega) (show 0 < e by omega) hs).elim
  exact h

-- In the prime-power case of @7fff-zip's reduction (PR #171584), the
-- exceptional order 1 would give q = n. The odd geometric sum is then
-- congruent to n modulo n², contradicting a ≥ 2.
set_option maxHeartbeats 850000 in
private lemma nontrivialOrder75 {p q n a : ℕ} (hq : q.Prime) (hn : n.Prime)
    (hn3 : 3 ≤ n) (ha : 3 ≤ a) (he : (∑ i ∈ range n, p ^ i) = q ^ a) :
    (p : ZMod q) ≠ 1 := by
  intro h
  have hd : q ∣ n := by
    have hz : ((∑ i ∈ range n, p ^ i : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (he ▸ dvd_pow_self q (by omega : a ≠ 0))
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [h] using hz
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hn).mp hd
  have hmod : 1 ≡ p [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one, h]
  obtain ⟨b, hb⟩ : (q : ℤ) ∣ (p : ℤ) - 1 := by simpa using hmod.dvd
  have hsum : (∑ i ∈ range q, (p : ℤ) ^ i) = (q : ℤ) ^ a := by exact_mod_cast he
  have hs := odd_sq_dvd_geom_sum₂_sub (1 : ℤ) b (hq.odd_iff.mpr hn3)
  rw [show 1 + (q : ℤ) * b = p by omega] at hs
  simp only [one_pow, mul_one, hsum] at hs
  have hsq : (q : ℤ) ^ 2 ∣ (q : ℤ) := by
    simpa using dvd_sub (pow_dvd_pow (q : ℤ) (by omega : 2 ≤ a)) hs
  have hsq' : q ^ 2 ∣ q := by exact_mod_cast hsq
  nlinarith [Nat.le_of_dvd hq.pos hsq']

-- The elementary lifting step also works at p = 2. After cancelling
-- one p, the remaining factors reduce to 1 and p − 1 modulo p.
set_option maxHeartbeats 850000 in
private lemma notWieferich75 {p q a t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (he : q ^ a = p * (p * t + 1) + 1) : ¬ p ^ 2 ∣ q ^ (p - 1) - 1 := by
  intro h
  have hd : p ^ 2 ∣ (q ^ a) ^ (p - 1) - 1 := by
    rw [← pow_mul, mul_comm a]
    exact h.trans (Nat.pow_sub_one_dvd_pow_sub_one q (dvd_mul_right _ _))
  rw [← geom_sum_mul_of_one_le (one_le_pow₀ hq.one_lt.le : 1 ≤ q ^ a), he,
    Nat.add_sub_cancel, mul_left_comm, sq] at hd
  have hdiv := Nat.dvd_of_mul_dvd_mul_left hp.pos hd
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  have hbad : p ∣ p - 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa using hz
  exact (Nat.not_lt_of_ge (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hbad))
    (Nat.sub_lt hp.pos Nat.one_pos)

set_option maxHeartbeats 850000 in
private lemma order75 {p q n a : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hn : n.Prime) (hn3 : 3 ≤ n) (ha : 3 ≤ a)
    (he : (∑ i ∈ range n, p ^ i) = q ^ a) :
    n ∣ q - 1 ∧ q ^ a ∣ p ^ (q - 1) - 1 ∧
      (∃ d b : ℕ, 0 < d ∧ 0 < b ∧ a = d * b ∧ d ∣ p - 1 ∧
        q ^ d ≡ 1 [MOD p] ∧ orderOf (q : ZMod p) = d ∧ ¬ p ^ 2 ∣ q ^ (p - 1) - 1) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have hdn : q ^ a ∣ p ^ n - 1 := ⟨p - 1, by
    rw [← he, geom_sum_mul_of_one_le hp.one_lt.le]⟩
  have hpn : (p : ZMod q) ^ n = 1 := by
    have hu : 1 ≡ p ^ n [MOD q] :=
      (Nat.modEq_iff_dvd' (one_le_pow₀ hp.one_lt.le)).mpr
        ((dvd_pow_self q (by omega : a ≠ 0)).trans hdn)
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact hu.symm
  have ho : orderOf (p : ZMod q) = n :=
    ((Nat.dvd_prime hn).mp (orderOf_dvd_of_pow_eq_one hpn)).resolve_left
      (mt orderOf_eq_one_iff.mp (nontrivialOrder75 hq hn hn3 ha he))
  have hdiv : n ∣ q - 1 := by
    rw [← ho]
    apply ZMod.orderOf_dvd_card_sub_one
    intro h
    rw [h, zero_pow hn.ne_zero] at hpn
    exact zero_ne_one hpn
  refine ⟨hdiv, hdn.trans (Nat.pow_sub_one_dvd_pow_sub_one p hdiv), ?_⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ, q ^ a = p * (p * t + 1) + 1 := by
    refine ⟨∑ i ∈ range (n - 2), p ^ i, ?_⟩
    rw [← he, ← geom_sum_succ, ← geom_sum_succ, show n - 2 + 1 + 1 = n by omega]
  have hqa : (q : ZMod p) ^ a = 1 := by rw [← Nat.cast_pow, ht]; simp
  obtain ⟨b, hb⟩ := orderOf_dvd_of_pow_eq_one hqa
  have hpos : 0 < orderOf (q : ZMod p) * b := by omega
  refine ⟨orderOf (q : ZMod p), b, pos_of_mul_pos_left hpos (Nat.zero_le _),
    pos_of_mul_pos_right hpos (Nat.zero_le _), hb, ?_, ?_, rfl, notWieferich75 hp hq ht⟩
  · apply ZMod.orderOf_dvd_card_sub_one
    intro h
    rw [h, zero_pow (by omega : a ≠ 0)] at hqa
    exact zero_ne_one hqa
  · rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one, pow_orderOf_eq_one]

set_option maxHeartbeats 850000 in
private lemma twiceOrder75 {q n : ℕ} (hq : q.Prime) (hn : n.Prime) (hn3 : 3 ≤ n)
    (hd : n ∣ q - 1) : 2 * n ∣ q - 1 := by
  have hlt := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hd
  exact (hn.odd_iff.mpr hn3).coprime_two_left.mul_dvd_of_dvd_of_dvd
    (even_iff_two_dvd.mp (hq.even_sub_one (by omega))) hd

-- Adapted from shared75 in a75/Shared.lean. The odd exponent leaves the
-- valuation at q − 1 unchanged, while dyadic LTE contributes p + 1.
set_option maxHeartbeats 850000 in
private lemma dyadic103 {p q a e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hq : q.Prime)
    (hq3 : 3 ≤ q) (he : 0 < e) (ho : Odd a) (hs : (∑ i ∈ range (2 * e + 1), p ^ i) = q ^ a) :
    padicValNat 2 (q - 1) = padicValNat 2 (p + 1) + padicValNat 2 e := by
  have hp2 : ¬ 2 ∣ p := by
    rw [← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.mpr (hp.odd_iff.mpr hp3)
  have hq2 : (q : ZMod 2) = 1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact Nat.odd_iff.mp (hq.odd_iff.mpr hq3)
  have hodd : ¬ 2 ∣ ∑ i ∈ range a, q ^ i := by
    rw [← ZMod.natCast_eq_zero_iff]
    have ha : (a : ZMod 2) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd]
      exact Nat.not_even_iff_odd.mpr ho
    simpa [hq2] using ha
  have hqval : padicValNat 2 (q ^ a - 1) = padicValNat 2 (q - 1) := by
    rw [← geom_sum_mul_of_one_le hq.one_lt.le,
      padicValNat.mul (by omega : (∑ i ∈ range a, q ^ i) ≠ 0) (Nat.sub_ne_zero_of_lt hq.one_lt),
      padicValNat.eq_zero_of_not_dvd hodd, zero_add]
  have hid : (q ^ a - 1) * (p - 1) = p * (p ^ (2 * e) - 1) := by
    rw [← hs, geom_sum_succ, Nat.add_sub_cancel, mul_assoc, geom_sum_mul_of_one_le hp.one_lt.le]
  have hmul := congrArg (padicValNat 2) hid
  have he0 : 2 * e ≠ 0 := by omega
  have hl := padicValNat.pow_two_sub_one hp.one_lt hp2 he0 (even_two_mul e)
  rw [padicValNat.mul (by decide : 2 ≠ 0) he.ne', padicValNat_self] at hl
  rw [padicValNat.mul (Nat.sub_ne_zero_of_lt (one_lt_pow₀ hq.one_lt ho.pos.ne'))
        (Nat.sub_ne_zero_of_lt hp.one_lt), hqval,
      padicValNat.mul hp.ne_zero (Nat.sub_ne_zero_of_lt (one_lt_pow₀ hp.one_lt he0)),
      padicValNat.eq_zero_of_not_dvd hp2] at hmul
  omega

set_option maxHeartbeats 850000 in
private lemma height103 {p q a n g : ℕ} (hp : 11 ≤ p) (hq : q = p + g) (hg : 0 < g)
    (hn : n ≤ p) (ha : a + 2 ≤ n) (he : p ^ (n - 1) < q ^ a) :
    p < 3 ^ g ∧ 2 * p < a * g ∧ (n - a) * p < a * g := by
  let d := n - 1 - a
  have hd : 1 ≤ d := by omega
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hp' : (11 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p : ℝ) := by linarith only [hp']
  have hg0 : 0 < (g : ℝ) := Nat.cast_pos.mpr hg
  have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
  have hlog3 : 1 < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
  have hlogp : 2 < Real.log p := by
    apply (Real.lt_log_iff_exp_lt hp0).mpr
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith only [hexp, Real.exp_pos 1, hp']
  have hratio : Real.log q - Real.log p ≤ (g : ℝ) / p := by
    rw [← Real.log_div hq0.ne' hp0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hq0 hp0)).trans_eq ?_
    rw [hq, Nat.cast_add, add_div, div_self hp0.ne']
    ring
  rw [show n - 1 = d + a by omega] at he
  have he' : (p : ℝ) ^ (d + a) < (q : ℝ) ^ a := by exact_mod_cast he
  have hlog := Real.log_lt_log (by positivity) he'
  rw [Real.log_pow, Real.log_pow, Nat.cast_add] at hlog
  have hgap : (d : ℝ) * Real.log p < a * ((g : ℝ) / p) := calc
    _ < (a : ℝ) * (Real.log q - Real.log p) := by linarith only [hlog]
    _ ≤ _ := mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg a)
  have hlast : (d + 1) * p < a * g := by
    have hb : (d : ℝ) + 1 < a * (g : ℝ) / p := by
      rw [mul_div_assoc]
      exact lt_of_le_of_lt (by nlinarith only [hd', hlogp]) hgap
    exact_mod_cast (lt_div_iff₀ hp0).mp hb
  refine ⟨?_, lt_of_le_of_lt (Nat.mul_le_mul_right p (by omega : 2 ≤ d + 1)) hlast, ?_⟩
  · have hap : (a : ℝ) ≤ p := by exact_mod_cast (show a ≤ p by omega)
    have hl : Real.log p < Real.log ((3 : ℝ) ^ g) := calc
      _ ≤ (d : ℝ) * Real.log p := le_mul_of_one_le_left (by linarith only [hlogp]) hd'
      _ < a * ((g : ℝ) / p) := hgap
      _ ≤ p * ((g : ℝ) / p) := mul_le_mul_of_nonneg_right hap (by positivity)
      _ = g := mul_div_cancel₀ _ hp0.ne'
      _ < Real.log ((3 : ℝ) ^ g) := by
        rw [Real.log_pow]
        exact lt_mul_of_one_lt_right hg0 hlog3
    exact_mod_cast (Real.log_lt_log_iff hp0 (by positivity)).mp hl
  · rwa [show n - a = d + 1 by omega]

-- The two order multiples are strictly reversed. Although p<q, the
-- multiplier (p−1)/(2d) is strictly smaller than b(q−1)/(2n).
set_option maxHeartbeats 850000 in
private lemma gap103 {p q a n g d b : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (hg : q=p+g) (hg0 : 0<g) (hn : n≤p) (ha : a+2≤n) (he : p^(n-1)<q^a)
    (ho : Odd a) (hab : a=d*b) (h1 : 2*n ∣ q-1) (h2 : d ∣ p-1) :
    p<3^g ∧ 4*p<b*g^2 ∧ 2*d+2*(n-a) ≤ g ∧
      ∃ j z : ℕ, 0<j ∧ 0<z ∧ q=2*n*j+1 ∧ g=2*d*z+2*(n-a)*j := by
  obtain ⟨he1,he2,he3⟩ := height103 hp11 hg hg0 hn ha he
  have hd2 : 2*d ∣ p-1 := by
    have odd := (show d ∣ a from ⟨_,hab⟩)
    exact (ho.of_dvd_nat odd).coprime_two_left.mul_dvd_of_dvd_of_dvd
      (even_iff_two_dvd.mp (hp.even_sub_one (by omega))) h2
  obtain ⟨j,hj⟩ := h1
  obtain ⟨x,hx⟩ := hd2
  have hj0 : 0<j := by by_contra! h;rw [show j=0 by omega,mul_zero] at hj;omega
  have hgap : n*(p-1)<a*(q-1) := by
    rw [Nat.sub_mul] at he3
    rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one,hg,mul_add]
    omega
  have hxj : x<b*j := by
    apply Nat.lt_of_mul_lt_mul_left (a:=n*(2*d))
    rw [hx,hj,hab] at hgap
    convert hgap using 1 <;> ring
  let z := b*j-x
  have hz : 0<z := by unfold z;omega
  have hz' : z+x=b*j := Nat.sub_add_cancel hxj.le
  have heq : g=2*d*z+2*(n-a)*j := by
    have aux : g+2*d*x=2*n*j := by omega
    suffices g+2*d*x=2*d*z+2*(n-a)*j+2*d*x from Nat.add_right_cancel this
    rw [aux]
    have hna : n-a+a=n := Nat.sub_add_cancel (by omega)
    calc
      2*n*j = 2*((n-a)+a)*j := by rw [hna]
      _ = 2*(n-a)*j + 2*d*(b*j) := by rw [hab];ring
      _ = _ := by rw [←hz'];ring
  have hub : 2*d+2*(n-a) ≤ g := by
    rw [heq];exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hz) (Nat.le_mul_of_pos_right _ hj0)
  refine ⟨he1,?_,hub,j,z,hj0,hz,by omega,heq⟩
  calc
    4*p = 2*(2*p) := by ring
    _ < 2*(a*g) := by omega
    _ = b*g*(2*d) := by rw [hab];ring
    _ ≤ b*g*g := Nat.mul_le_mul_left _ (by omega)
    _ = b*g^2 := by ring

-- Binary powering is certified by induction on the supplied bit budget.
set_option maxHeartbeats 850000 in
private lemma power103 (s m a k : ℕ) (hk : k < 2^s) :
    (Nat.rec (motive:=fun _ => ℕ → ℕ) (fun _ => 1%m)
      (fun _ f i => ((f (i/2))^2 * a^(i%2))%m) s k) = a^k%m := by
  induction s generalizing k with
  | zero => simp [show k=0 by simpa using hk]
  | succ s ih =>
    rw [pow_succ] at hk
    simp only [ih (k/2) (by omega)]
    conv_rhs => rw [show k=k/2*2+k%2 by omega,pow_add,pow_mul]
    exact (((Nat.ModEq.refl (a^(k/2)) : a^(k/2) ≡ a^(k/2) [MOD m]).trans
      (Nat.mod_mod _ _).symm).symm.pow 2).mul_right _

set_option maxHeartbeats 850000 in
private lemma cert103 (p a s : ℕ) (L : List ℕ) (hp : 1<p) (hs : p < 2^s)
    (hl : p-1=L.prod) (hpr : ∀ q ∈ L, Nat.Prime q)
    (check : let f := (Nat.rec (motive:=fun _ => ℕ → ℕ) (fun _ => 1%p)
      (fun _ f i => ((f (i/2))^2*a^(i%2))%p) s)
      f (p-1)=1 ∧ ∀ q ∈ L, f ((p-1)/q) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow,← Nat.cast_one (R := ZMod p),ZMod.natCast_eq_natCast_iff]
    change a^(p-1)%p=1%p
    rw [Nat.mod_eq_of_lt hp,← power103 s p a (p-1) (by omega)]
    exact check.1
  intro q hq hd
  have hmem : q ∈ L := by
    rw [hl] at hd
    obtain ⟨x,hx,hqx⟩ := hq.prime.dvd_prod_iff.mp hd
    exact ((Nat.prime_dvd_prime_iff_eq hq (hpr x hx)).mp hqx).symm ▸ hx
  rw [ne_eq,← Nat.cast_pow,← Nat.cast_one (R := ZMod p),ZMod.natCast_eq_natCast_iff]
  change a^((p-1)/q)%p≠1%p
  rw [Nat.mod_eq_of_lt hp,← power103 s p a _ ((Nat.div_le_self _ _).trans_lt (by omega))]
  exact check.2 q hmem

-- Check a table of Lucas witnesses in increasing order. Each prime used
-- to factor p−1 is either small or already certified in a previous row.
set_option maxHeartbeats 850000 in
private lemma lucasRows103 (L : List (ℕ × ℕ × List ℕ))
    (h : ∀ r ∈ L, let p := r.1; let a := r.2.1; let F := r.2.2
      let f := (Nat.rec (motive:=fun _ => ℕ → ℕ) (fun _ => 1%p)
        (fun _ f i => ((f (i/2))^2*a^(i%2))%p) (Nat.log2 p+1))
      1<p ∧ p<2^(Nat.log2 p+1) ∧ p-1=F.prod ∧
        (∀ q ∈ F, q<p ∧ (q ∈ L.map Prod.fst ∨ q.Prime)) ∧
        f (p-1)=1 ∧ ∀ q ∈ F, f ((p-1)/q) ≠ 1) :
    ∀ p ∈ L.map Prod.fst, Nat.Prime p := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hp
    obtain ⟨⟨x,a,F⟩,hr,rfl⟩ := List.mem_map.mp hp
    obtain ⟨h1,h2,h3,h4,h5⟩ := h _ hr
    refine cert103 x a _ F h1 h2 h3 (fun q hq => ?_) h5
    exact (h4 q hq).2.elim (ih q (h4 q hq).1) id

-- For every admissible odd order d at a given gap g, factor g^d−1.
-- The reverse base must be Wieferich modulo the cube of p+g.
set_option maxHeartbeats 850000 in
private lemma row103 (g : ℕ) (T : List (ℕ × List ℕ)) (P : List ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p)
    (check : ∀ i : Fin (g/2), let d := 2*i.val+1
      3 ≤ d → 2*d+4 ≤ g → ∃ r ∈ T, r.1=d ∧ g^d-1=r.2.prod ∧
        ∀ p ∈ r.2, (p ∈ P ∨ p.Prime) ∧ (g<p →
        let q := p+g
        let f := (Nat.rec (motive:=fun _ => ℕ → ℕ) (fun _ => 1%(q^3))
          (fun _ f i => ((f (i/2))^2*p^(i%2))%(q^3)) (Nat.log2 q+1))
        q-1 < 2^(Nat.log2 q+1) ∧ f (q-1) ≠ 1)) :
    ∀ p d : ℕ, p.Prime → g<p → 3≤d → Odd d → 2*d+4≤g → p ∣ g^d-1 →
      (p+g)^3 ∣ p^(p+g-1)-1 → False := by
  rintro p d hpr hgp hd ⟨i,rfl⟩ hub hdiv hw
  obtain ⟨r,-,hr,he,hqr⟩ := check ⟨i,by omega⟩ hd hub
  rw [he] at hdiv
  obtain ⟨x,hx,hpx⟩ := hpr.prime.dvd_prod_iff.mp hdiv
  obtain ⟨hprim,hrev⟩ := hqr x hx
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hpr (hprim.elim (hp x) id)).mp hpx
  obtain ⟨hlt,hne⟩ := hrev hgp
  apply hne
  rw [power103 _ _ _ _ hlt]
  have hm := (Nat.modEq_iff_dvd' (one_le_pow₀ hpr.one_lt.le)).mpr hw
  exact Eq.trans hm.symm (Nat.mod_eq_of_lt (one_lt_pow₀ (by omega : 1<p+g) (by decide : 3 ≠ 0)))

set_option maxHeartbeats 3500000 in
private lemma gap10_103 : ∀ p d : ℕ, p.Prime → 10<p → 3≤d → Odd d → 2*d+4≤10 → p ∣ 10^d-1 →
    (p+10)^3 ∣ p^(p+10-1)-1 → False := by
  let L : List (ℕ × ℕ × List ℕ) := []
  have hp := lucasRows103 L (by unfold L; decide +kernel)
  exact row103 10 [(3, [3, 3, 3, 37])] (L.map Prod.fst) hp (by unfold L; decide +kernel)

set_option maxHeartbeats 3500000 in
private lemma gap12_103 : ∀ p d : ℕ, p.Prime → 12<p → 3≤d → Odd d → 2*d+4≤12 → p ∣ 12^d-1 →
    (p+12)^3 ∣ p^(p+12-1)-1 → False := by
  let L : List (ℕ × ℕ × List ℕ) := []
  have hp := lucasRows103 L (by unfold L; decide +kernel)
  exact row103 12 [(3, [11, 157])] (L.map Prod.fst) hp (by unfold L; decide +kernel)

set_option maxHeartbeats 3500000 in
private lemma gap14_103 : ∀ p d : ℕ, p.Prime → 14<p → 3≤d → Odd d → 2*d+4≤14 → p ∣ 14^d-1 →
    (p+14)^3 ∣ p^(p+14-1)-1 → False := by
  let L : List (ℕ × ℕ × List ℕ) := [(3761, 3, [2, 2, 2, 2, 5, 47])]
  have hp := lucasRows103 L (by unfold L; decide +kernel)
  exact row103 14 [(3, [13, 211]),
    (5, [11, 13, 3761])] (L.map Prod.fst) hp (by unfold L; decide +kernel)

set_option maxHeartbeats 3500000 in
private lemma gap16_103 : ∀ p d : ℕ, p.Prime → 16<p → 3≤d → Odd d → 2*d+4≤16 → p ∣ 16^d-1 →
    (p+16)^3 ∣ p^(p+16-1)-1 → False := by
  let L : List (ℕ × ℕ × List ℕ) := []
  have hp := lucasRows103 L (by unfold L; decide +kernel)
  exact row103 16 [(3, [3, 3, 5, 7, 13]),
    (5, [3, 5, 5, 11, 31, 41])] (L.map Prod.fst) hp (by unfold L; decide +kernel)

set_option maxHeartbeats 3500000 in
private lemma gap18_103 : ∀ p d : ℕ, p.Prime → 18<p → 3≤d → Odd d → 2*d+4≤18 → p ∣ 18^d-1 →
    (p+18)^3 ∣ p^(p+18-1)-1 → False := by
  let L : List (ℕ × ℕ × List ℕ) := [(337, 10, [2, 2, 2, 2, 3, 7]),
    (449, 3, [2, 2, 2, 2, 2, 2, 7]),
    (2711, 7, [2, 5, 271]),
    (80207, 5, [2, 7, 17, 337])]
  have hp := lucasRows103 L (by unfold L; decide +kernel)
  exact row103 18 [(3, [7, 7, 7, 17]),
    (5, [17, 41, 2711]),
    (7, [17, 449, 80207])] (L.map Prod.fst) hp (by unfold L; decide +kernel)

set_option maxHeartbeats 3500000 in
private lemma gap20_103 : ∀ p d : ℕ, p.Prime → 20<p → 3≤d → Odd d → 2*d+4≤20 → p ∣ 20^d-1 →
    (p+20)^3 ∣ p^(p+20-1)-1 → False := by
  let L : List (ℕ × ℕ × List ℕ) := [(421, 2, [2, 2, 3, 5, 7]),
    (32719, 3, [2, 3, 7, 19, 41])]
  have hp := lucasRows103 L (by unfold L; decide +kernel)
  exact row103 20 [(3, [19, 421]),
    (5, [11, 19, 61, 251]),
    (7, [19, 29, 71, 32719])] (L.map Prod.fst) hp (by unfold L; decide +kernel)

set_option maxHeartbeats 3500000 in
private lemma gap22_103 : ∀ p d : ℕ, p.Prime → 22<p → 3≤d → Odd d → 2*d+4≤22 → p ∣ 22^d-1 →
    (p+22)^3 ∣ p^(p+22-1)-1 → False := by
  let L : List (ℕ × ℕ × List ℕ) := [(1181, 7, [2, 2, 5, 59]),
    (245411, 2, [2, 5, 11, 23, 97]),
    (297613, 2, [2, 2, 3, 3, 7, 1181]),
    (16968421, 2, [2, 2, 3, 3, 3, 5, 7, 67, 67])]
  have hp := lucasRows103 L (by unfold L; decide +kernel)
  exact row103 22 [(3, [3, 3, 7, 13, 13]),
    (5, [3, 7, 245411]),
    (7, [3, 7, 7, 16968421]),
    (9, [3, 3, 3, 7, 13, 13, 127, 297613])] (L.map Prod.fst) hp (by unfold L; decide +kernel)

set_option maxHeartbeats 3500000 in
private lemma gap24_103 : ∀ p d : ℕ, p.Prime → 24<p → 3≤d → Odd d → 2*d+4≤24 → p ∣ 24^d-1 →
    (p+24)^3 ∣ p^(p+24-1)-1 → False := by
  let L : List (ℕ × ℕ × List ℕ) := [(577, 5, [2, 2, 2, 2, 2, 2, 3, 3]),
    (601, 7, [2, 2, 2, 3, 5, 5]),
    (2017, 5, [2, 2, 2, 2, 2, 3, 3, 7]),
    (4987, 2, [2, 3, 3, 277]),
    (28771, 2, [2, 3, 5, 7, 137]),
    (346201, 19, [2, 2, 2, 3, 5, 5, 577])]
  have hp := lucasRows103 L (by unfold L; decide +kernel)
  exact row103 24 [(3, [23, 601]),
    (5, [23, 346201]),
    (7, [23, 29, 239, 28771]),
    (9, [19, 23, 601, 2017, 4987])] (L.map Prod.fst) hp (by unfold L; decide +kernel)

set_option maxHeartbeats 3500000 in
private lemma gap26_103 : ∀ p d : ℕ, p.Prime → 26<p → 3≤d → Odd d → 2*d+4≤26 → p ∣ 26^d-1 →
    (p+26)^3 ∣ p^(p+26-1)-1 → False := by
  let L : List (ℕ × ℕ × List ℕ) := [(331, 3, [2, 3, 5, 11]),
    (1427, 2, [2, 23, 31]),
    (8563, 2, [2, 3, 1427]),
    (8641, 17, [2, 2, 2, 2, 2, 2, 3, 3, 3, 5]),
    (65539, 2, [2, 3, 3, 11, 331]),
    (97395563, 2, [2, 11, 11, 47, 8563]),
    (308933353, 10, [2, 2, 2, 3, 3, 3, 3, 7, 13, 13, 13, 31]),
    (321272407, 3, [2, 3, 3, 3, 3, 7, 13, 19, 31, 37])]
  have hp := lucasRows103 L (by unfold L; decide +kernel)
  exact row103 26 [(3, [5, 5, 19, 37]),
    (5, [5, 5, 5, 11, 8641]),
    (7, [5, 5, 321272407]),
    (9, [5, 5, 19, 37, 308933353]),
    (11, [5, 5, 23, 65539, 97395563])] (L.map Prod.fst) hp (by unfold L; decide +kernel)

set_option maxHeartbeats 3500000 in
private lemma gap28_103 : ∀ p d : ℕ, p.Prime → 28<p → 3≤d → Odd d → 2*d+4≤28 → p ∣ 28^d-1 →
    (p+28)^3 ∣ p^(p+28-1)-1 → False := by
  let L : List (ℕ × ℕ × List ℕ) := [(419, 2, [2, 11, 19]),
    (509, 2, [2, 2, 127]),
    (659, 2, [2, 7, 47]),
    (1019, 2, [2, 509]),
    (7673, 3, [2, 2, 2, 7, 137]),
    (9227, 2, [2, 7, 659]),
    (276229, 6, [2, 2, 3, 3, 7673]),
    (444979, 3, [2, 3, 3, 59, 419]),
    (637421, 2, [2, 2, 5, 7, 29, 157]),
    (4422461, 2, [2, 2, 5, 7, 31, 1019]),
    (6077039, 11, [2, 11, 276229]),
    (50545507, 2, [2, 3, 11, 83, 9227])]
  have hp := lucasRows103 L (by unfold L; decide +kernel)
  exact row103 28 [(3, [3, 3, 3, 3, 271]),
    (5, [3, 3, 3, 637421]),
    (7, [3, 3, 3, 113, 4422461]),
    (9, [3, 3, 3, 3, 3, 19, 19, 271, 444979]),
    (11, [3, 3, 3, 6077039, 50545507])] (L.map Prod.fst) hp (by unfold L; decide +kernel)

set_option maxHeartbeats 3500000 in
private lemma gap30_103 : ∀ p d : ℕ, p.Prime → 30<p → 3≤d → Odd d → 2*d+4≤30 → p ∣ 30^d-1 →
    (p+30)^3 ∣ p^(p+30-1)-1 → False := by
  let L : List (ℕ × ℕ × List ℕ) := [(373, 2, [2, 2, 3, 31]),
    (491, 2, [2, 5, 7, 7]),
    (509, 2, [2, 2, 127]),
    (911, 17, [2, 5, 7, 13]),
    (983, 5, [2, 491]),
    (1621, 2, [2, 2, 3, 3, 3, 3, 5]),
    (13339, 2, [2, 3, 3, 3, 13, 19]),
    (71261, 3, [2, 2, 5, 7, 509]),
    (93997, 11, [2, 2, 3, 3, 7, 373]),
    (178907, 2, [2, 7, 13, 983]),
    (252877, 2, [2, 2, 3, 13, 1621]),
    (837931, 10, [2, 3, 5, 17, 31, 53]),
    (729027001, 21, [2, 2, 2, 3, 3, 3, 5, 5, 5, 13, 31, 67]),
    (610851724137931, 10, [2, 3, 5, 11, 31, 71261, 837931])]
  have hp := lucasRows103 L (by unfold L; decide +kernel)
  exact row103 30 [(3, [7, 7, 19, 29]),
    (5, [29, 837931]),
    (7, [29, 71, 113, 93997]),
    (9, [7, 7, 19, 29, 729027001]),
    (11, [29, 610851724137931]),
    (13, [29, 911, 13339, 178907, 252877])] (L.map Prod.fst) hp (by unfold L; decide +kernel)

set_option maxHeartbeats 3500000 in
private lemma gap32_103 : ∀ p d : ℕ, p.Prime → 32<p → 3≤d → Odd d → 2*d+4≤32 → p ∣ 32^d-1 →
    (p+32)^3 ∣ p^(p+32-1)-1 → False := by
  let L : List (ℕ × ℕ × List ℕ) := [(439, 15, [2, 3, 73]),
    (601, 7, [2, 2, 2, 3, 5, 5]),
    (631, 3, [2, 3, 3, 5, 7]),
    (881, 3, [2, 2, 2, 2, 5, 11]),
    (1801, 11, [2, 2, 2, 3, 3, 5, 5]),
    (3191, 11, [2, 5, 11, 29]),
    (8191, 17, [2, 3, 3, 5, 7, 13]),
    (23311, 3, [2, 3, 3, 5, 7, 37]),
    (122921, 3, [2, 2, 2, 5, 7, 439]),
    (201961, 13, [2, 2, 2, 3, 3, 3, 5, 11, 17]),
    (8620289, 3, [2, 2, 2, 2, 2, 2, 2, 2, 151, 223]),
    (2534364967, 3, [2, 3, 7, 7, 8620289]),
    (145295143558111, 7, [2, 3, 3, 5, 7, 7, 13, 2534364967])]
  have hp := lucasRows103 L (by unfold L; decide +kernel)
  exact row103 32 [(3, [7, 31, 151]),
    (5, [31, 601, 1801]),
    (7, [31, 71, 127, 122921]),
    (9, [7, 31, 73, 151, 631, 23311]),
    (11, [23, 31, 89, 881, 3191, 201961]),
    (13, [31, 8191, 145295143558111])] (L.map Prod.fst) hp (by unfold L; decide +kernel)

set_option maxHeartbeats 3500000 in
private lemma gap34_103 : ∀ p d : ℕ, p.Prime → 34<p → 3≤d → Odd d → 2*d+4≤34 → p ∣ 34^d-1 →
    (p+34)^3 ∣ p^(p+34-1)-1 → False := by
  let L : List (ℕ × ℕ × List ℕ) := [(397, 5, [2, 2, 3, 3, 11]),
    (463, 3, [2, 3, 7, 11]),
    (787, 2, [2, 3, 131]),
    (1069, 6, [2, 2, 3, 89]),
    (1123, 2, [2, 3, 11, 17]),
    (1249, 7, [2, 2, 2, 2, 2, 3, 13]),
    (2621, 2, [2, 2, 5, 131]),
    (7919, 7, [2, 37, 107]),
    (22571, 6, [2, 5, 37, 61]),
    (45343, 6, [2, 3, 3, 11, 229]),
    (77431, 3, [2, 3, 5, 29, 89]),
    (3437617, 5, [2, 2, 2, 2, 3, 7, 13, 787]),
    (13917511, 3, [2, 3, 3, 5, 59, 2621]),
    (22385281, 11, [2, 2, 2, 2, 2, 2, 2, 3, 5, 89, 131]),
    (4264333987, 5, [2, 3, 11, 41, 199, 7919]),
    (2458736461986831391, 7, [2, 3, 5, 7, 13, 17, 89, 397, 1069, 1123, 1249])]
  have hp := lucasRows103 L (by unfold L; decide +kernel)
  exact row103 34 [(3, [3, 3, 11, 397]),
    (5, [3, 11, 61, 22571]),
    (7, [3, 11, 463, 3437617]),
    (9, [3, 3, 3, 11, 37, 397, 13917511]),
    (11, [3, 11, 11, 45343, 4264333987]),
    (13, [3, 11, 2458736461986831391]),
    (15, [3, 3, 11, 61, 397, 22571, 77431, 22385281])] (L.map Prod.fst) hp (by unfold L; decide +kernel)

set_option maxHeartbeats 3500000 in
private lemma gap36_103 : ∀ p d : ℕ, p.Prime → 36<p → 3≤d → Odd d → 2*d+4≤36 → p ∣ 36^d-1 →
    (p+36)^3 ∣ p^(p+36-1)-1 → False := by
  let L : List (ℕ × ℕ × List ℕ) := [(311, 17, [2, 5, 31]),
    (937, 5, [2, 2, 2, 3, 3, 13]),
    (1171, 2, [2, 3, 3, 5, 13]),
    (1201, 11, [2, 2, 2, 2, 3, 5, 5]),
    (1951, 3, [2, 3, 5, 5, 13]),
    (2467, 2, [2, 3, 3, 137]),
    (3259, 3, [2, 3, 3, 181]),
    (3433, 5, [2, 2, 2, 3, 11, 13]),
    (37571, 2, [2, 5, 13, 17, 17]),
    (46441, 7, [2, 2, 2, 3, 3, 3, 5, 43]),
    (55987, 2, [2, 3, 7, 31, 43]),
    (71699, 2, [2, 11, 3259]),
    (760891, 2, [2, 3, 5, 13, 1951]),
    (1950271, 3, [2, 3, 5, 7, 37, 251]),
    (3154757, 2, [2, 2, 11, 71699]),
    (51828151, 7, [2, 3, 5, 5, 11, 101, 311])]
  have hp := lucasRows103 L (by unfold L; decide +kernel)
  exact row103 36 [(3, [5, 7, 31, 43]),
    (5, [5, 5, 7, 11, 101, 311]),
    (7, [5, 7, 7, 29, 197, 55987]),
    (9, [5, 7, 19, 31, 43, 2467, 46441]),
    (11, [5, 7, 23, 3154757, 51828151]),
    (13, [5, 7, 53, 937, 3433, 37571, 760891]),
    (15, [5, 5, 7, 11, 31, 43, 101, 311, 1171, 1201, 1950271])] (L.map Prod.fst) hp (by unfold L; decide +kernel)

set_option maxHeartbeats 3500000 in
private lemma gap38_103 : ∀ p d : ℕ, p.Prime → 38<p → 3≤d → Odd d → 2*d+4≤38 → p ∣ 38^d-1 →
    (p+38)^3 ∣ p^(p+38-1)-1 → False := by
  let L : List (ℕ × ℕ × List ℕ) := [(443, 2, [2, 13, 17]),
    (509, 2, [2, 2, 127]),
    (599, 7, [2, 13, 23]),
    (601, 7, [2, 2, 2, 3, 5, 5]),
    (761, 6, [2, 2, 2, 5, 19]),
    (1009, 11, [2, 2, 2, 2, 3, 3, 7]),
    (1153, 5, [2, 2, 2, 2, 2, 2, 2, 3, 3]),
    (1483, 2, [2, 3, 13, 19]),
    (2267, 2, [2, 11, 103]),
    (5437, 5, [2, 2, 3, 3, 151]),
    (9871, 3, [2, 3, 5, 7, 47]),
    (54371, 6, [2, 5, 5437]),
    (91621, 2, [2, 2, 3, 3, 5, 509]),
    (155387, 2, [2, 7, 11, 1009]),
    (169471, 3, [2, 3, 3, 5, 7, 269]),
    (194681, 3, [2, 2, 2, 5, 31, 157]),
    (224027, 2, [2, 11, 17, 599]),
    (1957357, 2, [2, 2, 3, 3, 54371]),
    (4269211, 2, [2, 3, 5, 11, 17, 761]),
    (327065551, 7, [2, 3, 5, 5, 7, 17, 73, 251]),
    (3092313043, 2, [2, 3, 3, 7, 13, 19, 67, 1483]),
    (8874656639, 7, [2, 2267, 1957357]),
    (28781768489, 3, [2, 2, 2, 11, 327065551]),
    (101526136513, 5, [2, 2, 2, 2, 2, 2, 3, 41, 83, 155387]),
    (266044456723943, 7, [2, 13, 1153, 8874656639]),
    (33193361176106273, 3, [2, 2, 2, 2, 2, 17, 601, 101526136513])]
  have hp := lucasRows103 L (by unfold L; decide +kernel)
  exact row103 38 [(3, [37, 1483]),
    (5, [11, 37, 194681]),
    (7, [37, 3092313043]),
    (9, [37, 109, 163, 1483, 169471]),
    (11, [37, 224027, 28781768489]),
    (13, [37, 79, 443, 266044456723943]),
    (15, [11, 31, 37, 151, 1483, 9871, 91621, 194681]),
    (17, [37, 137, 4269211, 33193361176106273])] (L.map Prod.fst) hp (by unfold L; decide +kernel)

set_option maxHeartbeats 3500000 in
private lemma gap40_103 : ∀ p d : ℕ, p.Prime → 40<p → 3≤d → Odd d → 2*d+4≤40 → p ∣ 40^d-1 →
    (p+40)^3 ∣ p^(p+40-1)-1 → False := by
  let L : List (ℕ × ℕ × List ℕ) := [(317, 2, [2, 2, 79]),
    (367, 6, [2, 3, 61]),
    (431, 7, [2, 5, 43]),
    (547, 2, [2, 3, 7, 13]),
    (677, 2, [2, 2, 13, 13]),
    (1051, 7, [2, 3, 5, 5, 7]),
    (1093, 5, [2, 2, 3, 7, 13]),
    (1601, 3, [2, 2, 2, 2, 2, 2, 5, 5]),
    (1607, 5, [2, 11, 73]),
    (1993, 5, [2, 2, 2, 3, 83]),
    (2243, 2, [2, 19, 59]),
    (6917, 2, [2, 2, 7, 13, 19]),
    (23011, 7, [2, 3, 5, 13, 59]),
    (38569, 14, [2, 2, 2, 3, 1607]),
    (111487, 3, [2, 3, 17, 1093]),
    (148721, 6, [2, 2, 2, 2, 5, 11, 13, 13]),
    (486293, 2, [2, 2, 61, 1993]),
    (2625641, 3, [2, 2, 2, 5, 41, 1601]),
    (5313857, 3, [2, 2, 2, 2, 2, 2, 79, 1051]),
    (8376409, 7, [2, 2, 2, 3, 3, 317, 367]),
    (16353257, 3, [2, 2, 2, 53, 38569]),
    (26259823, 3, [2, 3, 3, 3, 486293]),
    (73405091, 2, [2, 5, 11, 29, 23011]),
    (331205867, 2, [2, 17, 43, 101, 2243]),
    (1079314963, 29, [2, 3, 11, 16353257]),
    (4201025641, 11, [2, 2, 2, 3, 5, 7, 41, 223, 547]),
    (206124513031, 3, [2, 3, 3, 5, 431, 5313857]),
    (282660734773, 2, [2, 2, 3, 3, 13, 23, 26259823]),
    (556492509861557, 2, [2, 2, 17, 111487, 73405091])]
  have hp := lucasRows103 L (by unfold L; decide +kernel)
  exact row103 40 [(3, [3, 3, 13, 547]),
    (5, [3, 13, 2625641]),
    (7, [3, 13, 4201025641]),
    (9, [3, 3, 3, 13, 163, 547, 8376409]),
    (11, [3, 13, 67, 148721, 1079314963]),
    (13, [3, 13, 13, 677, 6917, 282660734773]),
    (15, [3, 3, 13, 31, 547, 2625641, 206124513031]),
    (17, [3, 13, 239, 331205867, 556492509861557])] (L.map Prod.fst) hp (by unfold L; decide +kernel)

set_option maxHeartbeats 3500000 in
private lemma gap42_103 : ∀ p d : ℕ, p.Prime → 42<p → 3≤d → Odd d → 2*d+4≤42 → p ∣ 42^d-1 →
    (p+42)^3 ∣ p^(p+42-1)-1 → False := by
  let L : List (ℕ × ℕ × List ℕ) := [(307, 5, [2, 3, 3, 17]),
    (337, 10, [2, 2, 2, 2, 3, 7]),
    (373, 2, [2, 2, 3, 31]),
    (397, 5, [2, 2, 3, 3, 11]),
    (433, 5, [2, 2, 2, 2, 3, 3, 3]),
    (457, 13, [2, 2, 2, 3, 19]),
    (991, 6, [2, 3, 3, 5, 11]),
    (1409, 3, [2, 2, 2, 2, 2, 2, 2, 11]),
    (1423, 3, [2, 3, 3, 79]),
    (1601, 3, [2, 2, 2, 2, 2, 2, 5, 5]),
    (2383, 5, [2, 3, 397]),
    (2819, 2, [2, 1409]),
    (2897, 3, [2, 2, 2, 2, 181]),
    (2971, 10, [2, 3, 3, 3, 5, 11]),
    (3851, 2, [2, 5, 5, 7, 11]),
    (4523, 5, [2, 7, 17, 19]),
    (5639, 7, [2, 2819]),
    (6067, 2, [2, 3, 3, 337]),
    (9539, 2, [2, 19, 251]),
    (10267, 2, [2, 3, 29, 59]),
    (11279, 7, [2, 5639]),
    (11353, 7, [2, 2, 2, 3, 11, 43]),
    (17851, 2, [2, 3, 5, 5, 7, 17]),
    (26111, 7, [2, 5, 7, 373]),
    (38677, 5, [2, 2, 3, 11, 293]),
    (39163, 2, [2, 3, 61, 107]),
    (52147, 2, [2, 3, 3, 2897]),
    (52223, 5, [2, 26111]),
    (61603, 2, [2, 3, 10267]),
    (478129, 23, [2, 2, 2, 2, 3, 7, 1423]),
    (928253, 2, [2, 2, 13, 17851]),
    (1158007, 5, [2, 3, 17, 11353]),
    (1460117, 2, [2, 2, 7, 52147]),
    (104561131, 10, [2, 3, 5, 307, 11353]),
    (119999023, 19, [2, 3, 11, 13, 17, 19, 433]),
    (288900307, 2, [2, 3, 3, 1423, 11279]),
    (1482402079, 13, [2, 3, 3, 19, 83, 52223]),
    (4852922309, 2, [2, 2, 13, 2383, 39163]),
    (5165158643, 2, [2, 7, 9539, 38677]),
    (5942675707, 2, [2, 3, 11, 97, 928253]),
    (154954759291, 2, [2, 3, 5, 5165158643]),
    (241439529047, 5, [2, 17, 19, 6067, 61603]),
    (82935963690420160273, 10, [2, 2, 2, 2, 3, 17, 19, 107, 478129, 104561131])]
  have hp := lucasRows103 L (by unfold L; decide +kernel)
  exact row103 42 [(3, [13, 41, 139]),
    (5, [11, 41, 181, 1601]),
    (7, [41, 3851, 1460117]),
    (9, [13, 19, 41, 139, 288900307]),
    (11, [41, 991, 2971, 5942675707]),
    (13, [41, 53, 119999023, 4852922309]),
    (15, [11, 13, 41, 61, 139, 181, 1601, 154954759291]),
    (17, [41, 1158007, 82935963690420160273]),
    (19, [41, 229, 457, 4523, 1482402079, 241439529047])] (L.map Prod.fst) hp (by unfold L; decide +kernel)


set_option maxHeartbeats 850000 in
private lemma interval103 {p g d : ℕ} (hp : p.Prime) (hgp : g<p) (hd : 3≤d) (ho : Odd d)
    (hge : Even g) (hb : 2*d+4≤g) (hf : p ∣ g^d-1)
    (hw : (p+g)^3 ∣ p^(p+g-1)-1) : 44 ≤ g := by
  by_contra! hbad
  obtain ⟨w,hw'⟩ := hge
  have hc : g=10 ∨ g=12 ∨ g=14 ∨ g=16 ∨ g=18 ∨ g=20 ∨ g=22 ∨ g=24 ∨ g=26 ∨
      g=28 ∨ g=30 ∨ g=32 ∨ g=34 ∨ g=36 ∨ g=38 ∨ g=40 ∨ g=42 := by omega
  rcases hc with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · exact gap10_103 p d hp hgp hd ho hb hf hw
  · exact gap12_103 p d hp hgp hd ho hb hf hw
  · exact gap14_103 p d hp hgp hd ho hb hf hw
  · exact gap16_103 p d hp hgp hd ho hb hf hw
  · exact gap18_103 p d hp hgp hd ho hb hf hw
  · exact gap20_103 p d hp hgp hd ho hb hf hw
  · exact gap22_103 p d hp hgp hd ho hb hf hw
  · exact gap24_103 p d hp hgp hd ho hb hf hw
  · exact gap26_103 p d hp hgp hd ho hb hf hw
  · exact gap28_103 p d hp hgp hd ho hb hf hw
  · exact gap30_103 p d hp hgp hd ho hb hf hw
  · exact gap32_103 p d hp hgp hd ho hb hf hw
  · exact gap34_103 p d hp hgp hd ho hb hf hw
  · exact gap36_103 p d hp hgp hd ho hb hf hw
  · exact gap38_103 p d hp hgp hd ho hb hf hw
  · exact gap40_103 p d hp hgp hd ho hb hf hw
  · exact gap42_103 p d hp hgp hd ho hb hf hw

set_option maxHeartbeats 850000 in
private lemma jump103 {p q : ℕ} (hp : 2≤p) (hq : p+44≤q)
    (hle : ∀ r : ℕ, p < r → r.Prime → q ≤ r) : 15683 ≤ p := by
  have walk : ∀ (v : ℕ) (l : List ℕ), v ≤ p →
      (v::l).IsChain (fun (i j : ℕ) =>
        ((1 < j ∧ j ≤ 15683 ∧ Nat.gcd j (Nat.factorial 125) = 1) ∨ j.Prime) ∧ j < i+44) →
      ∀ z ∈ l, z ≤ p := by
    intro v l
    induction l generalizing v with
    | nil => simp
    | cons r l ih =>
      intro hv hh z hz
      rw [List.isChain_cons_cons] at hh
      have hr : r ≤ p := by
        by_contra! h
        have hpr : r.Prime := by
          rcases hh.1.1 with ⟨h1,h2,h3⟩ | hpr
          · by_contra hn
            have hsq := Nat.minFac_sq_le_self (show 0 < r by omega) hn
            have hl : r.minFac ≤ 125 := by nlinarith
            have hp' := Nat.minFac_prime (show r ≠ 1 by omega)
            have hdiv := Nat.dvd_gcd (Nat.minFac_dvd r) (hp'.dvd_factorial.mpr hl)
            rw [h3] at hdiv
            exact hp'.not_dvd_one hdiv
          · exact hpr
        have := hle r h hpr
        have := hh.1.2
        omega
      rcases List.mem_cons.mp hz with rfl | hm
      · exact hr
      exact ih _ hr hh.2 z hm
  have hp := walk 2 [43, 83, 113, 151, 193, 233, 271, 313, 353, 389, 431, 467, 509, 547, 587, 619, 661, 701, 743, 773, 811, 853, 887, 929, 971, 1013, 1051, 1093, 1129, 1171, 1213, 1249] hp (by decide +kernel) 1249 (by decide)
  have hp := walk 1249 [1291, 1327, 1367, 1409, 1451, 1493, 1531, 1571, 1613, 1637, 1669, 1709, 1747, 1789, 1831, 1873, 1913, 1951, 1993, 2029, 2069, 2111, 2153, 2179, 2221, 2251, 2293, 2333, 2371, 2411, 2447, 2477] hp (by decide +kernel) 2477 (by decide)
  have hp := walk 2477 [2503, 2543, 2579, 2621, 2663, 2699, 2741, 2777, 2819, 2861, 2903, 2939, 2971, 3011, 3049, 3089, 3121, 3163, 3203, 3229, 3271, 3313, 3347, 3389, 3413, 3449, 3491, 3533, 3571, 3613, 3643, 3677] hp (by decide +kernel) 3677 (by decide)
  have hp := walk 3677 [3719, 3761, 3803, 3833, 3863, 3889, 3931, 3967, 4007, 4049, 4091, 4133, 4159, 4201, 4243, 4283, 4297, 4339, 4373, 4409, 4451, 4493, 4523, 4561, 4603, 4643, 4679, 4721, 4759, 4801, 4831, 4871] hp (by decide +kernel) 4871 (by decide)
  have hp := walk 4871 [4909, 4951, 4993, 5023, 5059, 5101, 5119, 5153, 5189, 5231, 5273, 5309, 5351, 5393, 5431, 5471, 5507, 5531, 5573, 5591, 5623, 5659, 5701, 5743, 5783, 5821, 5861, 5903, 5939, 5981, 6011, 6053] hp (by decide +kernel) 6053 (by decide)
  have hp := walk 6053 [6091, 6133, 6173, 6211, 6247, 6287, 6329, 6367, 6397, 6427, 6469, 6491, 6529, 6571, 6607, 6637, 6679, 6719, 6761, 6803, 6841, 6883, 6917, 6959, 7001, 7043, 7079, 7121, 7159, 7193, 7229, 7253] hp (by decide +kernel) 7253 (by decide)
  have hp := walk 7253 [7283, 7321, 7351, 7393, 7433, 7459, 7499, 7541, 7583, 7621, 7649, 7691, 7727, 7759, 7793, 7829, 7867, 7907, 7949, 7963, 7993, 8017, 8059, 8101, 8123, 8161, 8191, 8233, 8273, 8311, 8353, 8389] hp (by decide +kernel) 8389 (by decide)
  have hp := walk 8389 [8431, 8467, 8501, 8543, 8581, 8623, 8663, 8699, 8741, 8783, 8821, 8863, 8893, 8933, 8971, 9013, 9049, 9091, 9133, 9173, 9209, 9241, 9283, 9323, 9349, 9391, 9433, 9473, 9511, 9551, 9587, 9629] hp (by decide +kernel) 9629 (by decide)
  have hp := walk 9629 [9661, 9697, 9739, 9781, 9817, 9859, 9901, 9941, 9973, 10009, 10039, 10079, 10111, 10151, 10193, 10223, 10259, 10301, 10343, 10369, 10399, 10433, 10463, 10501, 10531, 10567, 10607, 10639, 10667, 10709, 10739, 10781] hp (by decide +kernel) 10781 (by decide)
  have hp := walk 10781 [10799, 10837, 10867, 10909, 10949, 10987, 11027, 11069, 11093, 11131, 11173, 11213, 11251, 11287, 11329, 11369, 11411, 11447, 11489, 11527, 11551, 11593, 11633, 11657, 11699, 11731, 11743, 11783, 11821, 11863, 11903, 11941] hp (by decide +kernel) 11941 (by decide)
  have hp := walk 11941 [11981, 12011, 12049, 12073, 12113, 12149, 12163, 12203, 12241, 12281, 12323, 12347, 12379, 12421, 12457, 12497, 12539, 12577, 12619, 12659, 12697, 12739, 12781, 12823, 12853, 12893, 12923, 12959, 13001, 13043, 13063, 13103] hp (by decide +kernel) 13103 (by decide)
  have hp := walk 13103 [13127, 13163, 13187, 13229, 13267, 13309, 13339, 13381, 13421, 13463, 13499, 13537, 13577, 13619, 13649, 13691, 13729, 13763, 13799, 13841, 13883, 13921, 13963, 13999, 14033, 14071, 14107, 14149, 14177, 14207, 14249, 14281] hp (by decide +kernel) 14281 (by decide)
  have hp := walk 14281 [14323, 14347, 14389, 14431, 14461, 14503, 14543, 14563, 14593, 14633, 14669, 14699, 14741, 14783, 14821, 14851, 14891, 14929, 14969, 14983, 15017, 15053, 15091, 15131, 15173, 15199, 15241, 15277, 15319, 15361, 15401, 15443] hp (by decide +kernel) 15443 (by decide)
  have hp := walk 15443 [15473, 15511, 15551, 15583, 15619, 15661, 15683] hp (by decide +kernel) 15683 (by decide)
  exact hp

-- Full reverse order. Both the length and the power are orders.
def H1 : Prop :=
  ∀ g d p : ℕ, 44 ≤ g → Even g → 3 ≤ d → Odd d → 2*d+4 ≤ g →
    p ∈ (g^d-1).primeFactors → 15683 ≤ p → 4*p < g^2 →
    let q := p+g
    let n := orderOf (p : ZMod q)
    nextPrime p = q → orderOf (q : ZMod p) = d → n.Prime → n ≤ p → 2*n ∣ q-1 →
    d+2 ≤ n → q^d ∣ p^(q-1)-1 → ¬ p^2 ∣ q^(p-1)-1 →
    padicValNat 2 (q-1) = padicValNat 2 (p+1) + padicValNat 2 (n/2) →
    (∃ j z : ℕ, 0<j ∧ 0<z ∧ q=2*n*j+1 ∧ g=2*d*z+2*(n-d)*j) →
    (∑ i ∈ range n, p^i) ≠ q^d

-- Proper reverse order. Read the exponent from the q-part of p^n−1.
def H2 : Prop :=
  ∀ g d p : ℕ, 44 ≤ g → Even g → 3 ≤ d → Odd d → 2*d+4 ≤ g →
    p ∈ (g^d-1).primeFactors → 15683 ≤ p → p < 3^g →
    let q := p+g
    let n := orderOf (p : ZMod q)
    let a := (p^n-1).factorization q
    nextPrime p = q → orderOf (q : ZMod p) = d → n.Prime → n ≤ p → 2*n ∣ q-1 →
    a+2 ≤ n → Odd a → 3 ≤ a/d → a=d*(a/d) → 4*p < (a/d)*g^2 →
    q^a ∣ p^(q-1)-1 → ¬ p^2 ∣ q^(p-1)-1 →
    padicValNat 2 (q-1) = padicValNat 2 (p+1) + padicValNat 2 (n/2) →
    (∃ j z : ℕ, 0<j ∧ 0<z ∧ q=2*n*j+1 ∧ g=2*d*z+2*(n-a)*j) →
    (∑ i ∈ range n, p^i) ≠ q^a

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_oeis_a350072_R2_H2_R1.H1 := by
  intro full proper p e hp he _ horder
  by_contra! hf
  let q := nextPrime p
  have spec : p+1 ≤ q ∧ q.Prime := Nat.find_spec (Nat.exists_infinite_primes (p+1))
  have hpq : p < q := spec.1
  have hq := spec.2
  have hle : ∀ r : ℕ, p < r → r.Prime → q ≤ r := fun _ hr hpr =>
    Nat.find_min' (Nat.exists_infinite_primes (p+1)) ⟨hr,hpr⟩
  obtain ⟨hp11,hq2,hn,hnp,h2,a,ha,hae,hao,hs,hlt⟩ :=
    setup103 hp hq hpq hle he (fun r hr hd => (horder r hr hd).2) hf
  have hnord : orderOf (p : ZMod q) = 2*e+1 := (horder _ (by omega) (dvd_refl _)).2.1
  obtain ⟨-,hw,d,b,hd,hb,hab,hdp,hmod,hord,hnw⟩ := order75 hp hq hn (by omega) ha hs
  let g := q-p
  have hg : q=p+g := by unfold g;omega
  have hg0 : 0<g := by omega
  have hgp : g<p := by omega
  have hge : Even g := by
    obtain ⟨x,hx⟩ := hp.odd_iff.mpr (by omega)
    obtain ⟨y,hy⟩ := hq.odd_iff.mpr (by omega)
    exact ⟨y-x,by omega⟩
  have hgd : p ∣ g^d-1 := by
    have hmg : q ≡ g [MOD p] := by rw [hg];simp [Nat.ModEq]
    exact (Nat.modEq_iff_dvd' (one_le_pow₀ hg0)).mp (hmod.symm.trans (hmg.pow _))
  have hdo := hao.of_dvd_nat (show d ∣ a from ⟨b,hab⟩)
  have hd3 : 3≤d := by
    by_contra! h
    obtain ⟨x,hx⟩ := hdo
    obtain ⟨y,hy⟩ := hge
    rw [show d=1 by omega,pow_one] at hgd
    have := Nat.le_of_dvd (by omega : 0<g-1) hgd
    omega
  obtain ⟨h3g,hbg,hdb,hj⟩ := gap103 hp hp11 hg hg0 hnp hae (by simpa using hlt) hao hab h2 hdp
  have hbnd : 2*d+4≤g := by omega
  have h44 := interval103 hp hgp hd3 hdo hge hbnd hgd
    (by rw [← hg];exact (pow_dvd_pow q ha).trans hw)
  have hp' := jump103 hp.two_le (by omega : p+44≤q) hle
  have hpdiv : p ∈ (g^d-1).primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp,hgd,by have := one_lt_pow₀ (by omega : 1<g) hd.ne';omega⟩
  have hv := dyadic103 hp (by omega) hq (by omega) (by omega) hao hs
  have hdiv : (2*e+1)/2=e := by omega
  by_cases heq : b=1
  · rw [heq,mul_one] at hab
    subst a
    have htest := full g d p h44 hge hd3 hdo hbnd hpdiv hp' (by simpa [heq] using hbg)
    dsimp only at htest
    rw [← hg,hnord,hdiv] at htest
    exact htest rfl hord hn hnp h2 hae hw hnw hv hj hs
  have haf : (p^(2*e+1)-1).factorization q = a := by
    rw [← geom_sum_mul_of_one_le hp.one_lt.le,hs,Nat.factorization_mul (pow_ne_zero _ hq.ne_zero)
      (by omega),Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd
        (Nat.not_dvd_of_pos_of_lt (by omega : 0<p-1) (by omega : p-1<q)),add_zero,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,hq.factorization_self,mul_one]
  have hb3 : 3≤b := by
    obtain ⟨t,ht⟩ := hao.of_dvd_nat (show b ∣ a from ⟨d,by rw [hab,mul_comm]⟩)
    omega
  have htest := proper g d p h44 hge hd3 hdo hbnd hpdiv hp' h3g
  dsimp only at htest
  have hquot : a/d=b := by rw [hab,Nat.mul_div_cancel_left _ hd]
  rw [← hg,hnord,hdiv,haf,hquot] at htest
  exact htest rfl hord hn hnp h2 hae hao hb3 hab hbg hw hnw hv hj hs

end OMA.R_oeis_a350072_R2_H2_R1_H1_R1

