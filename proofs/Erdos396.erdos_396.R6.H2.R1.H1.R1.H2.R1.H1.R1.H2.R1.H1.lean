import OMAReductions.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @para1lel
/-
For a fixed modulus, count positive smooth numbers in any given residue class.
The Chebyshev bounds give a fixed positive mass of reciprocal primes in (Y,Y²]
when Y is a sufficiently large power of 16. For Y ≤ X ≤ Y^k, induction on k
then gives positive density of Y³-smooth integers up to X in that class.
Apply this count to the congruence q*n + j+2 ≡ 0 (mod M).
-/

open Finset Filter Nat
open scoped Classical Nat.Prime

namespace SmoothBand

private def band (a b : ℕ) := primesLE b \ primesLE a

private lemma mem_band {p a b : ℕ} : p ∈ band a b ↔ p.Prime ∧ a < p ∧ p ≤ b := by
  rw [band, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
  grind

private lemma pi_lower (i : ℕ) (hi : 1 ≤ i) :
    (16:ℝ)^i ≤ 8 * i * (π (16^i) : ℝ) := by
  have h : 2 * (1 + 4 * i) ≤ 16^i := by
    induction i, hi using Nat.le_induction with
    | base => decide
    | succ i hi ih => rw [pow_succ]; omega
  have l := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hl : Real.log ((16:ℝ)^i + 1) ≤ (1 + 4 * i) * Real.log 2 := by
    have h1 : (1:ℝ) ≤ 16^i := one_le_pow₀ (by norm_num)
    refine (Real.log_le_log (by positivity) (show (16:ℝ)^i + 1 ≤ 2*16^i by linarith)).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      show (16:ℝ) = 2^4 by norm_num, Real.log_pow]
    norm_num
    linarith
  have hpi := Chebyshev.pi_ge (16^i)
  push_cast at hpi
  have hl0 : Real.log ((16:ℝ)^i) = (i:ℝ) * (4 * Real.log 2) := by
    rw [Real.log_pow, show (16:ℝ) = 2^4 by norm_num, Real.log_pow]; norm_num
  rw [hl0, div_le_iff₀ (by positivity)] at hpi
  have hx : 2 * (1 + 4 * (i:ℝ)) ≤ (16:ℝ)^i := by exact_mod_cast h
  apply le_of_mul_le_mul_right _ l
  linarith [mul_le_mul_of_nonneg_right hx l.le]

private lemma pi_upper : ∃ N : ℕ, ∀ i ≥ N, 4 * (i:ℝ) * (π (16^i) : ℝ) ≤ 3 * 16^i := by
  have ht : Tendsto (fun i : ℕ => (16:ℝ)^i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  apply eventually_atTop.1
  have l := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually (Chebyshev.eventually_primeCounting_le l),
    eventually_ge_atTop 1] with i h hi
  have hl : Real.log ((16:ℝ)^i) = (i:ℝ) * (4 * Real.log 2) := by
    rw [Real.log_pow, show (16:ℝ) = 2^4 by norm_num, Real.log_pow]; norm_num
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  rw [show ⌊(16:ℝ)^i⌋₊ = 16^i by exact_mod_cast (Nat.floor_natCast (R := ℝ) (16^i)),
    h4, hl, le_div_iff₀ (by positivity)] at h
  apply le_of_mul_le_mul_right _ l
  linarith

-- Every interval (16^i,16^(i+1)] contributes at least 1/(64*i).
private lemma step_band (i : ℕ) (hi : 0 < i)
    (hu : 4 * (i:ℝ) * (π (16^i) : ℝ) ≤ 3 * 16^i) :
    1 / (64 * (i:ℝ)) ≤ ∑ p ∈ band (16^i) (16^(i+1)), (1:ℝ)/p := by
  let A := band (16^i) (16^(i+1))
  have sub := primesLE_mono (Nat.pow_le_pow_right (by decide : 0 < 16) (Nat.le_succ i))
  have mem : A.card + π (16^i) = π (16^(i+1)) := by
    simp only [A, band, card_sdiff_of_subset sub, ← primesLE_card_eq_primeCounting]
    exact Nat.sub_add_cancel (card_le_card sub)
  have diff : (16:ℝ)^i ≤ 4 * i * A.card := by
    have h := pi_lower (i+1) (by omega)
    rw [← mem, pow_succ, Nat.cast_succ, Nat.cast_add] at h
    have h1 : (1:ℝ) ≤ i := by exact_mod_cast hi
    have he := mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ A.card + (π (16^i) : ℝ) by positivity)
    linarith
  calc
    _ ≤ A.card * ((1:ℝ)/16^(i+1)) := by
      rw [pow_succ]; field_simp; linarith
    _ = ∑ _p ∈ A, (1:ℝ)/16^(i+1) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨pp,_,ple⟩ := mem_band.mp hp
      exact one_div_le_one_div_of_le (by exact_mod_cast pp.pos) (by exact_mod_cast ple)

private lemma harmonic : ∃ N : ℕ, ∀ i ≥ N,
    1 / 128 ≤ ∑ p ∈ band (16^i) ((16^i)^2), (1:ℝ)/p := by
  obtain ⟨N,hN⟩ := pi_upper
  refine ⟨N+1, fun i hi => ?_⟩
  have ip : 0 < i := by omega
  let F (k : ℕ) := ∑ p ∈ primesLE (16^k), (1:ℝ)/p
  have diff (k r : ℕ) (h : k ≤ r) :
      ∑ p ∈ band (16^k) (16^r), (1:ℝ)/p = F r - F k := by
    exact eq_sub_of_add_eq (sum_sdiff (primesLE_mono (Nat.pow_le_pow_right (by decide) h)))
  have block (j : ℕ) (hj : j ≤ i) : (j:ℝ) * (1 / (128*i)) ≤ F (i+j) - F i := by
    induction j with
    | zero => simp
    | succ j ih =>
      have u := step_band (i+j) (by omega) (hN _ (by omega))
      rw [diff _ _ (by omega)] at u
      have le : (64:ℝ) * (↑(i+j) : ℝ) ≤ 128 * i := by push_cast; exact_mod_cast (by omega : 64*(i+j) ≤ 128*i)
      have lo := one_div_le_one_div_of_le (by positivity) le
      rw [Nat.cast_succ, ← Nat.add_assoc]
      linarith [ih (by omega)]
  rw [← pow_mul, mul_two, diff _ _ (by omega)]
  exact (show (1:ℝ)/128 = i * (1 / (128 * i)) by field_simp).le.trans (block i le_rfl)

private noncomputable def points (M A C X Y : ℕ) : Finset ℕ :=
  (Ioc 0 X).filter fun n => M ∣ A*n + C ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ≤ Y^3

private lemma half_div {X d : ℕ} (hd : 0 < d) (hX : d ≤ X) :
    (X:ℝ) ≤ 2 * (X/d : ℕ) * (d:ℝ) := by
  have h := Nat.div_pos hX hd
  have u := Nat.mul_le_mul_right d (show X / d + 1 ≤ 2 * (X / d) by omega)
  have le : X ≤ 2 * (X / d) * d := by
    rw [Nat.add_mul, one_mul] at u
    exact (Nat.lt_div_mul_add (a := X) hd).le.trans u
  exact_mod_cast le

private lemma base_count {M A C X Y : ℕ} (hM : 0 < M) (cop : A.Coprime M)
    (h : M ≤ X) (small : X ≤ Y^3) :
    1 / (2 * (M:ℝ)) * X ≤ (points M A C X Y).card := by
  let : NeZero M := ⟨hM.ne'⟩
  let z : ZMod M := (A:ZMod M)⁻¹ * (-(A+C : ZMod M))
  let f (k : ℕ) := k*M + z.val + 1
  have hin : Set.MapsTo f (↑(range (X/M))) (↑(points M A C X Y)) := by
    intro k hk
    have kM := Nat.mul_le_mul_right M (show k+1 ≤ X/M from mem_range.mp hk)
    rw [Nat.add_mul, one_mul] at kM
    have le : f k ≤ X := by
      have := Nat.div_mul_le_self X M
      dsimp [f]; have := z.val_lt; omega
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by dsimp [f]; omega,le⟩,?_,
      fun _ _ hd => (Nat.le_of_dvd (by dsimp [f]; omega) hd).trans (le.trans small)⟩
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [f, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
      mul_zero, zero_add, ZMod.natCast_zmod_val, mul_add, mul_one]
    dsimp [z]
    rw [← mul_assoc, ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr cop)]
    ring
  have inj : Set.InjOn f ↑(range (X/M)) := by
    intro a _ b _ hab
    dsimp [f] at hab
    exact Nat.mul_right_cancel hM (by omega)
  have low := card_le_card_of_injOn f hin inj
  rw [card_range] at low
  refine le_trans ?_ (Nat.cast_le.mpr low)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith [half_div hM h]

private lemma count_large {Y X k : ℕ} (hY : 1 < Y) (hk : X ≤ Y^k)
    {n : ℕ} (hn : 0 < n) (hx : n ≤ X) :
    ((band Y (Y^2)).filter fun p => p ∣ n).card ≤ k := by
  let D := (band Y (Y^2)).filter fun p => p ∣ n
  have sub : D ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hm,hd⟩ := mem_filter.mp hp
    exact (mem_band.mp hm).1.mem_primeFactors hd hn.ne'
  apply (Nat.pow_le_pow_iff_right hY).mp
  calc
    Y^D.card = ∏ _p ∈ D, Y := by simp
    _ ≤ ∏ p ∈ D, p := by
      exact prod_le_prod' fun p hp => (mem_band.mp (mem_filter.mp hp).1).2.1.le
    _ ≤ n := Nat.le_of_dvd hn
        ((prod_dvd_prod_of_subset D n.primeFactors (fun p => p) sub).trans (Nat.prod_primeFactors_dvd n))
    _ ≤ Y^k := hx.trans hk

-- A cofactor for A*p gives a point for A by multiplication by p.
-- Sum the counts by the resulting point to use the distinct-prime bound.
private lemma count_pairs {M A C X Y k : ℕ} (hY : 1 < Y) (hk : X ≤ Y^k) :
    (∑ p ∈ band Y (Y^2), (points M (A*p) C (X/p) Y).card) ≤ k * (points M A C X Y).card := by
  let D := points M A C X Y
  let B := band Y (Y^2)
  have embed (p : ℕ) (hp : p ∈ B) :
      (points M (A*p) C (X/p) Y).card ≤ (D.filter fun n => p ∣ n).card := by
    obtain ⟨pp,_,pb⟩ := mem_band.mp hp
    apply card_le_card_of_injOn (fun n => p*n)
    · intro n hn
      obtain ⟨hm,hd,hs⟩ := mem_filter.mp hn
      obtain ⟨hn,hx⟩ := mem_Ioc.mp hm
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos pp.pos hn, ?_⟩,
        by rwa [← mul_assoc],?_⟩, dvd_mul_right p n⟩
      · exact (mul_comm p n).le.trans ((Nat.le_div_iff_mul_le pp.pos).mp hx)
      · intro r rp rd
        rcases rp.dvd_mul.mp rd with d|d
        · exact (Nat.le_of_dvd pp.pos d).trans (pb.trans (Nat.pow_le_pow_right (by omega) (by decide)))
        exact hs r rp d
    · intro a _ b _ h
      exact Nat.mul_left_cancel pp.pos h
  calc
    _ ≤ ∑ p ∈ B, (D.filter fun n => p ∣ n).card := sum_le_sum embed
    _ = ∑ n ∈ D, (B.filter fun p => p ∣ n).card := by
      simp only [card_filter]
      exact sum_comm
    _ ≤ ∑ _n ∈ D, k := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn,hx⟩ := mem_Ioc.mp (mem_filter.mp hn).1
      exact count_large hY hk hn hx
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

private lemma density {M : ℕ} (hM : 0 < M) (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ A C X Y : ℕ, A.Coprime M → M ≤ Y → 1 < Y →
      1 / 128 ≤ ∑ p ∈ band Y (Y^2), (1:ℝ)/p →
      Y ≤ X → X ≤ Y^k → c * X ≤ (points M A C X Y).card := by
  induction k with
  | zero =>
    refine ⟨1, one_pos, ?_⟩
    intro _ _ X Y _ _ hY _ hyx hx
    rw [pow_zero] at hx; omega
  | succ k ih =>
    obtain ⟨c,hc,ih⟩ := ih
    let d : ℝ := 1 / (2 * M)
    let e : ℝ := c / (256 * (↑(k+1 : ℕ) : ℝ))
    refine ⟨min d e, lt_min (by unfold d; positivity) (by unfold e; positivity), ?_⟩
    intro A C X Y cop my hy mass yx hx
    by_cases small : X ≤ Y^3
    · exact (mul_le_mul_of_nonneg_right (min_le_left d e) (by positivity)).trans
        (base_count hM cop (my.trans yx) small)
    have pair (p : ℕ) (hp : p ∈ band Y (Y^2)) :
        c * X * (1 / (p:ℝ)) ≤ 2 * ((points M (A*p) C (X/p) Y).card : ℝ) := by
      obtain ⟨pp,yp,py⟩ := mem_band.mp hp
      have low : Y ≤ X/p := by
        rw [Nat.le_div_iff_mul_le pp.pos]
        apply (Nat.mul_le_mul_left Y py).trans
        rw [← pow_succ']; exact (not_le.mp small).le
      have upper : X/p ≤ Y^k := by
        apply Nat.le_of_mul_le_mul_right _ pp.pos
        rw [pow_succ] at hx
        exact (Nat.div_mul_le_self X p).trans (hx.trans (Nat.mul_le_mul_left _ yp.le))
      have pcop : p.Coprime M := pp.coprime_iff_not_dvd.mpr fun h =>
        (not_le.mpr yp) ((Nat.le_of_dvd hM h).trans my)
      have hh := ih (A*p) C (X/p) Y (cop.mul_left pcop) my hy mass low upper
      have px := pp.pos
      have hdiv := half_div px (show p ≤ X from py.trans ((Nat.pow_le_pow_right
        (by omega : 0 < Y) (by decide : 2 ≤ 3)).trans (not_le.mp small).le))
      rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hdiv hc.le, mul_le_mul_of_nonneg_right hh
        (show 0 ≤ (p:ℝ) by positivity)]
    have whole := sum_le_sum pair
    rw [← mul_sum, ← mul_sum, ← Nat.cast_sum] at whole
    have bound := count_pairs (M := M) (A := A) (C := C) hy hx
    have realbound : (↑(∑ p ∈ band Y (Y^2), (points M (A*p) C (X/p) Y).card) : ℝ) ≤
        (↑(k+1:ℕ) : ℝ) * (points M A C X Y).card := by exact_mod_cast bound
    apply (mul_le_mul_of_nonneg_right (min_le_right d e) (show 0 ≤ (X:ℝ) by positivity)).trans
    unfold e
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left mass (show (0:ℝ) ≤ c*X by positivity)]

private lemma scale {s a T : ℕ} (hs : 2 ≤ s) (hT : 0 < T)
    (ha : a = Nat.log 16 T / (3*s)) (ap : 0 < a) :
    (16^a)^(3*s) ≤ T ∧ T ≤ (16^a)^(6*s) := by
  rw [← pow_mul, ← pow_mul]
  constructor
  · refine le_trans ?_ (Nat.pow_log_le_self 16 hT.ne')
    exact Nat.pow_le_pow_right (by decide) (ha ▸ Nat.div_mul_le_self (Nat.log 16 T) (3*s))
  · refine (Nat.lt_pow_succ_log_self (by decide : 1 < 16) T).le.trans
      (Nat.pow_le_pow_right (by decide) ?_)
    have lt := Nat.lt_div_mul_add (a := Nat.log 16 T) (by omega : 0 < 3*s)
    rw [← ha] at lt
    nlinarith

private lemma lower_scale {Y s q T : ℕ} (hy : 2 ≤ Y) (hs : 2 ≤ s) (hq : 0 < q)
    (hit : Y^(3*s) ≤ T) (hqt : q^s ≤ T) : Y ≤ T/(2*q) := by
  have h1 := (Nat.pow_le_pow_right hq hs).trans hqt
  have h2 : (2*Y)^2 ≤ T := by
    refine le_trans ?_ ((Nat.pow_le_pow_right (by omega : 0 < Y)
      (by omega : 4 ≤ 3*s)).trans hit)
    rw [show (4:ℕ) = 2*2 from rfl, pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith : 2*Y ≤ Y^2) 2
  rw [Nat.le_div_iff_mul_le (by omega), show Y*(2*q) = 2*Y*q by ring]
  rcases le_total q (2*Y) with h|h
  · rw [sq] at h2
    exact (Nat.mul_le_mul_left (2*Y) h).trans h2
  rw [sq] at h1
  exact (Nat.mul_le_mul_right q h).trans h1

private lemma transfer {M j q T X Y y : ℕ} (hM : 0 < M) (hq : 0 < q)
    (large : j+2 ≤ X) (fit : X*(2*q) ≤ T) (smooth : Y^3 ≤ y) :
    (points M q (j+2) X Y).card ≤ ((range T).filter fun t =>
      let v := M*(t+1)-1-(j+1)
      q ∣ v ∧ 0 < v ∧ ∀ p : ℕ, p.Prime → p ∣ v/q → p ≤ y).card := by
  let f (n : ℕ) := (q*n + (j+2))/M - 1
  have eq (n) (hn : n ∈ points M q (j+2) X Y) : M*(f n+1) = q*n + (j+2) := by
    have d := (mem_filter.mp hn).2.1
    have l := Nat.div_pos (Nat.le_of_dvd (by omega) d) hM
    dsimp [f]; rw [Nat.sub_add_cancel l]; exact Nat.mul_div_cancel' d
  apply card_le_card_of_injOn f
  · intro n hn
    have ee := eq n hn
    obtain ⟨hm,_,hs⟩ := mem_filter.mp hn
    obtain ⟨hp,hx⟩ := mem_Ioc.mp hm
    refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
    · have ub := Nat.mul_le_mul_left q hx
      have ab := Nat.mul_le_mul_right X hq
      have lb := Nat.mul_le_mul_right (f n+1) hM
      rw [show X*(2*q) = 2*(q*X) by ring] at fit
      omega
    · dsimp only
      rw [ee, show q*n+(j+2)-1-(j+1) = q*n by omega]
      refine ⟨dvd_mul_right q n, Nat.mul_pos hq hp, fun p pp pd => ?_⟩
      rw [Nat.mul_div_cancel_left _ hq] at pd
      exact (hs p pp pd).trans smooth
  intro n hn m hm he
  have h := eq n hn
  rw [he, eq m hm] at h
  exact Nat.mul_left_cancel hq (by omega)

end SmoothBand

open SmoothBand

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro M j s hM hs
  obtain ⟨N,mass⟩ := SmoothBand.harmonic
  obtain ⟨c,hc,count⟩ := density hM (6*s)
  refine ⟨c/4, by positivity, 16^((N+M+j+3)*(3*s)), ?_⟩
  intro T hT q qp ql qu
  let a := Nat.log 16 T / (3*s)
  let Y := 16^a
  let X := T/(2*q)
  have ha : N+M+j+3 ≤ a := (Nat.le_div_iff_mul_le (by omega : 0 < 3*s)).mpr
    (Nat.le_log_of_pow_le (by decide) hT)
  have ay : a < Y := Nat.lt_pow_self (by decide)
  have my : M ≤ Y := by omega
  obtain ⟨lower,upper⟩ := scale (s := s) (a := a) hs (lt_of_lt_of_le (by positivity) hT)
    rfl (by omega)
  have qpow := (Nat.le_nthRoot_iff (by omega : s ≠ 0)).mp qu
  have yx : Y ≤ X := lower_scale (by omega) hs qp.pos lower qpow
  have ys : Y^3 ≤ nthRoot s T := by
    rw [Nat.le_nthRoot_iff (by omega), ← pow_mul]; exact lower
  have mq : M < q := by
    have : Y ≤ nthRoot (2*s) T := (Nat.le_nthRoot_iff (by omega : 2*s ≠ 0)).mpr
      ((Nat.pow_le_pow_right (by omega : 0 < Y) (by omega : 2*s ≤ 3*s)).trans lower)
    omega
  have cop : q.Coprime M := qp.coprime_iff_not_dvd.mpr fun h =>
    (not_le.mpr mq) (Nat.le_of_dvd hM h)
  have h := count q (j+2) X Y cop my (by omega) (mass a (by omega)) yx
    ((Nat.div_le_self _ _).trans upper)
  have tr := transfer (X := X) (j := j) hM qp.pos (by omega) (Nat.div_mul_le_self T (2*q)) ys
  refine le_trans ?_ (h.trans (Nat.cast_le.mpr tr))
  have qp0 := qp.pos
  have d := half_div (by omega : 0 < 2*q) (show 2*q ≤ T by
    have hX : 1 ≤ T/(2*q) := by change 1 ≤ X; omega
    simpa using (Nat.le_div_iff_mul_le (by omega : 0 < 2*q)).mp hX)
  change (T:ℝ) ≤ 2 * ↑X * ((2*q:ℕ):ℝ) at d
  push_cast at d
  rw [div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left d hc.le]
