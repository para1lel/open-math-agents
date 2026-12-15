import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1

/- The six supplied cases leave first prime 17 or 23 after 3⁴ and 5.
For each, build attainable proper-divisor sums through three quarters of
the product apart from 2, 7, 11, 22 and 34. Lift this coverage through
extra powers and the four remaining primes. The gap bounds use Euler's
estimate and the deficit of each prefix, with size controlling the cases
where a small prime is repeated.

A missing excess forces the powers of both 5 and 23 to be repeated,
since otherwise the excess is divisible by 3. For these prefixes check
σ(m) ∣ 2mx+z at successively longer initial products m, with n=mx.
Each modular obstruction and every upper cutoff is proved below. -/

namespace OMA.Weird45Bridge
open Finset

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | a+1 => geom p a + p^(a+1)

private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem mul_bound {x n d m y a b c : ℕ} (h : x*d ≤ n*m) (r : y*b ≤ a*c) :
    x*y*(d*b) ≤ n*a*(m*c) := by
  rw [mul_mul_mul_comm x, mul_mul_mul_comm n]
  exact Nat.mul_le_mul h r


private theorem coprime_step {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (cm : m.Coprime q) (i : ℕ) : (m*p^i).Coprime q := by
  refine cm.mul_left (Nat.Coprime.pow_left i (hp.coprime_iff_not_dvd.mpr ?_))
  exact fun h => (ne_of_lt pq) ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

private theorem geom_le {p c : ℕ} (cp : c ≤ p) (cp0 : 1 ≤ c) (i : ℕ) :
    geom p i * (c-1) ≤ p^i*c := by
  induction i with
  | zero => simp [geom]
  | succ i ih =>
    rw [geom, add_mul]
    have h : geom p i * (c-1) ≤ p^(i+1) := ih.trans (by rw [pow_succ]; exact Nat.mul_le_mul_left _ cp)
    calc
      _ ≤ p^(i+1)*1 + p^(i+1)*(c-1) := Nat.add_le_add_right (by simpa using h) _
      _ = p^(i+1)*c := by rw [← mul_add, show 1+(c-1)=c by omega]
private def blocks (m s c z : ℕ) : Prop :=
  0 < (c*z)%s ∧ (c*(2*m))%s * (10^21/m) + (c*z)%s < s

private instance (m s c z : ℕ) : Decidable (blocks m s c z) := by unfold blocks; infer_instance

-- The inverse is used only to find witnesses. The modular equalities are checked below.
private def inv (a b : ℕ) : ℕ :=
  if h : 1 < a then b - (inv (b%a) a * b - 1) / a else 1
termination_by a
decreasing_by exact Nat.mod_lt _ (by omega)

private theorem first_power {p i : ℕ} (hp : p.Prime) : p ≤ p^(i+1) := by
  simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ i+1)

private def gaps := [2,7,11,22,34]

private def blocked (m g : ℕ) : Bool :=
  let d := (2*m).gcd g
  let w := g/d
  let v := inv ((2*m/d)%w) w
  gaps.all (fun z => decide (¬d ∣ z)) ||
    (List.range 5).any fun j => gaps.all fun z => decide (blocks m g (v+j*w) z)

private def prune (n t m g : ℕ) : Prop :=
  10^21 ≤ m*t^n ∨ g*t^n ≤ 2*m*(t-1)^n

private instance (n t m g : ℕ) : Decidable (prune n t m g) := by unfold prune; infer_instance

private def valid (p : ℕ) := p%2 ≠ 0 ∧ p%3 ≠ 0 ∧ p%5 ≠ 0 ∧ p%7 ≠ 0

private instance (p : ℕ) : Decidable (valid p) := by unfold valid; infer_instance

private def cap (k : ℕ) := if k=0 then 369 else 539

private def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,t,m,g => decide (prune 1 t m g) || decide (2*m ≤ g) || blocked m g
  | k+1,t,m,g => decide (prune (k+2) t m g) || decide (2*m ≤ g) || blocked m g ||
    (decide (prune (k+2) (cap k) m g) && (List.range (cap k)).all fun p =>
      decide (p < t ∨ ¬valid p) || (List.range 7).all fun j => scan k (p+2) (m*p^(j+1)) (g*geom p (j+1)))

private def mass (u a b : ℕ) := 81*5^(a+1)*u^(b+1)
private def coeff (u a b : ℕ) := 121*geom 5 (a+1)*geom u (b+1)

private def remPrimes := [29,31,41,47,53,59]

private def stage : Bool :=
  (List.range 14).all fun a => (List.range 7).all fun b => remPrimes.all fun t =>
    (List.range 7).all fun d => scan 2 (t+2)
      (mass 23 (a+1) (b+1)*t^(d+1)) (coeff 23 (a+1) (b+1)*geom t (d+1))

set_option maxRecDepth 16384 in
private theorem cert : stage = true := by decide +kernel

private theorem reject {m s c z x : ℕ} (block : blocks m s c z)
    (pos : 0 < m) (lt : m*x < 10^21) (dv : s ∣ 2*(m*x)+z) : False := by
  have xu : x ≤ 10^21/m := (Nat.le_div_iff_mul_le pos).mpr (by rw [mul_comm]; exact lt.le)
  have hi := (Nat.add_le_add_right (Nat.mul_le_mul_left ((c*(2*m))%s) xu) ((c*z)%s)).trans_lt block.2
  have hm : s ∣ c*(2*(m*x)+z) := dvd_mul_of_dvd_right dv c
  rw [Nat.dvd_iff_mod_eq_zero,mul_add,← mul_assoc 2,← mul_assoc c, Nat.add_mod,
    Nat.mul_mod (c*(2*m)), Nat.mul_mod_mod, Nat.mod_add_mod, Nat.mod_eq_of_lt hi] at hm
  have := block.1
  omega


private theorem unblock {m g z x y : ℕ} (pos : 0 < m)
    (lt : m*x < 10^21) (eq : g*y = 2*(m*x)+z) (hz : z ∈ gaps) (ok : blocked m g = true) : False := by
  unfold blocked at ok
  dsimp only at ok
  rcases Bool.or_eq_true_iff.mp ok with no|some
  · have nd := of_decide_eq_true (List.all_eq_true.mp no z hz)
    have u : (2*m).gcd g ∣ 2*(m*x) := by
      rw [← mul_assoc]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _
    exact nd ((Nat.dvd_add_right u).mp (eq ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) y))
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp some
  exact reject (of_decide_eq_true (List.all_eq_true.mp hj z hz)) pos lt (eq ▸ dvd_mul_right g y)

private def Ratio (n p x y : ℕ) : Prop :=
  ∀ u : ℕ, 1 ≤ u → u ≤ p → u^n ≤ x ∧ y*(u-1)^n ≤ x*u^n

private theorem ratio_last {p : ℕ} (hp : p.Prime) (i : ℕ) :
    Ratio 1 p (p^(i+1)) (geom p (i+1)) := by
  intro u low hi
  simp only [pow_one]
  exact ⟨hi.trans (first_power hp),geom_le hi low _⟩

private theorem ratio_cons {p q n x y : ℕ} (hp : p.Prime) (pq : p ≤ q)
    (i : ℕ) (h : Ratio n q x y) : Ratio (n+1) p (p^(i+1)*x) (geom p (i+1)*y) := by
  intro u low hi
  obtain ⟨size,rt⟩ := h u low (hi.trans pq)
  rw [pow_succ' u n,pow_succ' (u-1) n]
  exact ⟨Nat.mul_le_mul (hi.trans (first_power hp)) size, mul_bound (geom_le hi low _) rt⟩

private theorem survives {n p t m g x y z : ℕ} (tl : 2 ≤ t) (tp : t ≤ p)
    (lt : m*x < 10^21) (eq : g*y = 2*(m*x)+z) (pos : 0 < z) (h : Ratio n p x y) :
    ¬prune n t m g := by
  obtain ⟨size,rt⟩ := h t (by omega) tp
  rintro (l|l)
  · exact lt.not_ge (l.trans (Nat.mul_le_mul_left m size))
  have H := Nat.mul_le_mul_left g rt
  have K := Nat.mul_le_mul_right x l
  rw [← mul_assoc,eq,← mul_assoc g, mul_right_comm g x] at H
  rw [mul_right_comm (2*m),mul_assoc 2 m] at K
  exact (Nat.mul_lt_mul_of_pos_right (by omega : 2*(m*x) < 2*(m*x)+z)
    (pow_pos (by omega : 0 < t-1) n)).not_ge (H.trans K)

private theorem isvalid {p : ℕ} (hp : p.Prime) (lo : 29 ≤ p) : valid p := by
  have aux : ∀ d : ℕ, 2 ≤ d → d < p → p%d ≠ 0 := by
    intro d a b h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with e|e <;> omega
  exact ⟨aux 2 (by decide) (by omega),aux 3 (by decide) (by omega),
    aux 5 (by decide) (by omega),aux 7 (by decide) (by omega)⟩

private theorem advance {k m g p t x y z : ℕ} (pos : 0 < m) (df : g < 2*m) (tp : t ≤ p) (lo : 29 ≤ t)
    (hp : p.Prime) (hz : z ∈ gaps) (lt : m*x < 10^21) (eq : g*y = 2*(m*x)+z)
    (rt : Ratio (k+2) p x y) (check : scan (k+1) t m g = true) {i : ℕ} (hi : i < 7) :
    scan k (p+2) (m*p^(i+1)) (g*geom p (i+1)) = true := by
  have zp : 0 < z := (show ∀ v ∈ gaps, 0 < v by decide) z hz
  rw [scan] at check
  rcases Bool.or_eq_true_iff.mp check with bad|check
  · rcases Bool.or_eq_true_iff.mp bad with a|b
    · rcases Bool.or_eq_true_iff.mp a with a|a
      · exact (survives (by omega : 2 ≤ t) tp lt eq zp rt (of_decide_eq_true a)).elim
      · exact (df.not_ge (of_decide_eq_true a)).elim
    · exact (unblock pos lt eq hz b).elim
  obtain ⟨bd,all⟩ := Bool.and_eq_true_iff.mp check
  have pu : p < cap k := by
    by_contra! h
    exact survives (by unfold cap; split_ifs <;> decide : 2 ≤ cap k) h lt eq zp rt (of_decide_eq_true bd)
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all p (List.mem_range.mpr pu)) with small|powers
  · exact ((of_decide_eq_true small).elim tp.not_gt (fun h => h (isvalid hp (lo.trans tp)))).elim
  exact List.all_eq_true.mp powers i (List.mem_range.mpr hi)

set_option maxHeartbeats 900000 in
private theorem tiny {a b d i j l t s p q z : ℕ} (ht : t.Prime) (nt : 29 ≤ t) (rt : t ∈ remPrimes) (hs : s.Prime) (ts : t+2 ≤ s) (hp : p.Prime) (sp : s+2 ≤ p)
    (hq : q.Prime) (pq : p+2 ≤ q) (hz : z ∈ gaps)
    (df0 : coeff 23 (a+1) (b+1)*geom t (d+1) < 2*(mass 23 (a+1) (b+1)*t^(d+1)))
    (df1 : coeff 23 (a+1) (b+1)*geom t (d+1)*geom s (i+1) < 2*(mass 23 (a+1) (b+1)*t^(d+1)*s^(i+1)))
    (df2 : coeff 23 (a+1) (b+1)*geom t (d+1)*geom s (i+1)*geom p (j+1) < 2*(mass 23 (a+1) (b+1)*t^(d+1)*s^(i+1)*p^(j+1)))
    (lt : mass 23 (a+1) (b+1)*t^(d+1)*s^(i+1)*p^(j+1)*q^(l+1) < 10^21)
    (eq : coeff 23 (a+1) (b+1)*geom t (d+1)*geom s (i+1)*geom p (j+1)*geom q (l+1) =
      2*(mass 23 (a+1) (b+1)*t^(d+1)*s^(i+1)*p^(j+1)*q^(l+1))+z) : False := by
  have size : 5^a*23^b*t^d*s^i*p^j*q^l < 1319858303 := by
    by_contra! bad
    apply lt.not_ge
    calc
      10^21 ≤ 1071225*(29*29*29*29)*1319858303 := by decide
      _ ≤ 1071225*(t*s*p*q)*(5^a*23^b*t^d*s^i*p^j*q^l) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul nt (by omega)) (by omega)) (by omega))) bad
      _ = _ := by unfold mass; ring
  have tt := ht.pos
  have ss := hs.pos
  have pp := hp.pos
  have qp := hq.pos
  have ha₀ : a < 14 := by
    by_contra! bad
    have dv : 5^a ∣ 5^a*23^b*t^d*s^i*p^j*q^l := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _) _)
    exact size.not_ge (le_trans (by decide : 1319858303 ≤ 5^14)
      ((Nat.pow_le_pow_left (by omega : 5 ≤ 5) 14).trans
        ((Nat.pow_le_pow_right (by positivity) bad).trans (Nat.le_of_dvd (by positivity) dv))))
  have hb₀ : b < 7 := by
    by_contra! bad
    have dv : 23^b ∣ 5^a*23^b*t^d*s^i*p^j*q^l := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _) _) _)
    exact size.not_ge (le_trans (by decide : 1319858303 ≤ 23^7)
      ((Nat.pow_le_pow_left (by omega : 23 ≤ 23) 7).trans
        ((Nat.pow_le_pow_right (by positivity) bad).trans (Nat.le_of_dvd (by positivity) dv))))
  have hd₀ : d < 7 := by
    by_contra! bad
    have dv : t^d ∣ 5^a*23^b*t^d*s^i*p^j*q^l := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _) _)
    exact size.not_ge (le_trans (by decide : 1319858303 ≤ 29^7)
      ((Nat.pow_le_pow_left (by omega : 29 ≤ t) 7).trans
        ((Nat.pow_le_pow_right (by positivity) bad).trans (Nat.le_of_dvd (by positivity) dv))))
  have hi₀ : i < 7 := by
    by_contra! bad
    have dv : s^i ∣ 5^a*23^b*t^d*s^i*p^j*q^l := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _)
    exact size.not_ge (le_trans (by decide : 1319858303 ≤ 29^7)
      ((Nat.pow_le_pow_left (by omega : 29 ≤ s) 7).trans
        ((Nat.pow_le_pow_right (by positivity) bad).trans (Nat.le_of_dvd (by positivity) dv))))
  have hj₀ : j < 7 := by
    by_contra! bad
    have dv : p^j ∣ 5^a*23^b*t^d*s^i*p^j*q^l := (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
    exact size.not_ge (le_trans (by decide : 1319858303 ≤ 29^7)
      ((Nat.pow_le_pow_left (by omega : 29 ≤ p) 7).trans
        ((Nat.pow_le_pow_right (by positivity) bad).trans (Nat.le_of_dvd (by positivity) dv))))
  have h1 := List.all_eq_true.mp cert a (List.mem_range.mpr ha₀)
  have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr hb₀)
  have h3 := List.all_eq_true.mp h2 t rt
  have h4 := List.all_eq_true.mp h3 d (List.mem_range.mpr hd₀)
  have r1 := ratio_last hq l
  have r2 := ratio_cons hp (by omega : p ≤ q) j r1
  have r3 := ratio_cons hs (by omega : s ≤ p) i r2
  have pos : 0 < mass 23 (a+1) (b+1)*t^(d+1) := by unfold mass; positivity
  have w2 := advance pos df0 ts (by omega) hs hz (by simpa only [mul_assoc] using lt)
    (by simpa only [mul_assoc] using eq) r3 h4 hi₀
  have mp : 0 < mass 23 (a+1) (b+1)*t^(d+1)*s^(i+1) := by positivity
  have w3 := advance mp df1 sp (by omega) hp hz (by simpa only [mul_assoc] using lt)
    (by simpa only [mul_assoc] using eq) r2 w2 hj₀
  rw [scan] at w3
  rcases Bool.or_eq_true_iff.mp w3 with bad|b
  · rcases Bool.or_eq_true_iff.mp bad with bad|bad
    · exact survives (by omega) pq lt eq ((show ∀ v ∈ gaps, 0 < v by decide) z hz) r1 (of_decide_eq_true bad)
    exact df2.not_ge (of_decide_eq_true bad)
  exact unblock (by positivity) lt eq hz b

private theorem grow_geom (p n i : ℕ) : geom p n * p^i ≤ geom p (n+i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have step : ∀ j, geom p j * p + 1 = geom p (j+1) := by
      intro j
      induction j with
      | zero => simp [geom, add_comm]
      | succ j h =>
        conv_rhs => rw [geom, geom, pow_succ p (j+1)]
        conv_lhs => rw [geom, add_mul]
        rw [geom] at h
        omega
    rw [pow_succ,← mul_assoc,← Nat.add_assoc,← step]
    exact (Nat.mul_le_mul_right p ih).trans (Nat.le_add_right ..)

private theorem ratio_lower {p c : ℕ} (pc : p ≤ c) (i : ℕ) :
    p^(i+1)*(c+1) ≤ geom p (i+1)*c := by
  have h := Nat.mul_le_mul_right c (grow_geom p 1 i)
  rw [Nat.add_comm 1 i, show geom p 1 = 1+p by simp [geom]] at h
  refine le_trans ?_ h
  rw [pow_succ, mul_add, mul_one,one_add_mul]
  nlinarith only [Nat.mul_le_mul_left (p^i) pc]

private theorem lower_two (p i : ℕ) : p^(i+2)*geom p 2 ≤ geom p (i+2)*p^2 := by
  have h := Nat.mul_le_mul_right (p^2) (grow_geom p 2 i)
  rw [Nat.add_comm 2 i] at h
  exact le_trans (by ring_nf; exact le_rfl) h

private theorem impossible {m g a b : ℕ} (h : m*a ≤ g*b) (df : g < 2*m)
    (hp : 0 < b) (ha : 2*b ≤ a) : False := by
  have bad := (Nat.mul_le_mul_left m ha).trans h
  rw [← mul_assoc, mul_comm m] at bad
  exact bad.not_gt (Nat.mul_lt_mul_of_pos_right df hp)

private theorem after17 {a b d t : ℕ} (lim : t ≤ 23)
    (df : coeff 17 a b*geom t (d+1) < 2*(mass 17 a b*t^(d+1))) : a = 0 := by
  cases a with
  | zero => rfl
  | succ a =>
    have h := mul_bound (mul_bound (mul_bound (show 81*121 ≤ 121*81 by decide)
      (lower_two 5 a)) (ratio_lower (le_refl 17) b)) (ratio_lower lim d)
    exact (impossible h df (by decide) (by decide)).elim

private theorem after23 {a b d i t s : ℕ} (ht : t.Prime)
    (df : coeff 23 (a+1) (b+1)*geom t (d+1)*geom s (i+1) <
      2*(mass 23 (a+1) (b+1)*t^(d+1)*s^(i+1))) : 37 ≤ t ∨ 51 ≤ s := by
  by_contra! bad
  have tt : t ≤ 31 := by
    by_contra! hi
    exact (show ∀ v ∈ Ico 32 37, ¬ Nat.Prime v by decide) t (mem_Ico.mpr ⟨hi,bad.1⟩) ht
  have h := mul_bound (mul_bound (mul_bound (mul_bound (show 81*121 ≤ 121*81 by decide)
    (lower_two 5 a)) (lower_two 23 b)) (ratio_lower tt d)) (ratio_lower (show s ≤ 51 by omega) i)
  exact impossible h df (by decide) (by decide)

private theorem one_gap {m g p x y z : ℕ} (lo : 1000 ≤ m) (lp : 20 ≤ p)
    (df : g < 2*m) (div : 6 ∣ g) (dm : 3 ∣ m) (zp : 0 < z)
    (eq : g*y = 2*(m*x)+z) (lt : m*x < 10^21) (rt : Ratio 1 p x y) :
    4*(2*p+35) ≤ 3*m := by
  obtain ⟨u,e⟩ := div
  obtain ⟨v,r⟩ := dm
  have h := survives (by omega : 2 ≤ p) le_rfl lt eq zp rt
  by_contra! bad
  apply h
  right
  rw [pow_one,pow_one]
  have a := Nat.mul_le_mul_right p (by omega : g+6 ≤ 2*m)
  rw [add_mul] at a
  rw [Nat.mul_sub, mul_one]
  omega

private theorem two_gap {m g p x y z : ℕ} (lo : 1000 ≤ m) (lp : 20 ≤ p)
    (df : g+18 ≤ 2*m) (zp : 0 < z) (eq : g*y = 2*(m*x)+z)
    (lt : m*x < 10^21) (rt : Ratio 2 p x y) : 4*(2*p+35) ≤ 3*m := by
  have h := survives (by omega : 2 ≤ p) le_rfl lt eq zp rt
  by_contra! bad
  apply h
  right
  have a := Nat.mul_le_mul_right (p^2) df
  have c : 4*m ≤ 18*p := by omega
  have r := Nat.mul_le_mul_right p c
  have e : p^2+1 = (p-1)^2+2*p := by
    cases p with
    | zero => omega
    | succ p => rw [Nat.succ_sub_one]; ring
  nlinarith only [a,r,congrArg (fun y : ℕ => 2*m*y) e,Nat.zero_le m]

private theorem four_gap {u t a b x y z : ℕ} (lu : 17 ≤ u) (zp : 0 < z)
    (lt : mass u a b*x < 10^21) (eq : coeff u a b*y = 2*(mass u a b*x)+z)
    (rt : Ratio 4 t x y) (lo : 6885 ≤ mass u a b) :
    4*(2*t+35) ≤ 3*mass u a b := by
  suffices t < 1000 by omega
  by_contra! h
  apply survives (by decide : 2 ≤ 1000) h lt eq zp rt
  right
  have e := mul_bound (mul_bound (show 121*81 ≤ 81*121 by decide)
    (geom_le (le_refl 5) (by decide) (a+1))) (geom_le lu (by decide) (b+1))
  unfold mass coeff
  linarith only [e, Nat.zero_le (81*5^(a+1)*u^(b+1))]

private theorem three_gap {u t s a b d x y z : ℕ} (lu : 17 ≤ u) (nt : 19 ≤ t) (zp : 0 < z)
    (lt : mass u a b*t^(d+1)*x < 10^21)
    (eq : coeff u a b*geom t (d+1)*y = 2*(mass u a b*t^(d+1)*x)+z)
    (rt : Ratio 3 s x y) : 4*(2*s+35) ≤ 3*(mass u a b*t^(d+1)) := by
  let m := mass u a b*t^(d+1)
  by_cases big : 500000 ≤ m
  · suffices s < 170000 by unfold m at big; omega
    by_contra! h
    exact survives (by decide : 2 ≤ 170000) h lt eq zp rt
      (Or.inl (le_trans (by decide : 10^21 ≤ 500000*170000^3) (Nat.mul_le_mul_right _ big)))
  have lo : 130815 ≤ 405*u*t := Nat.mul_le_mul (Nat.mul_le_mul_left 405 lu) nt
  have me : m = 405*u*t*(5^a*u^b*t^d) := by unfold m mass; ring
  have extra : 5^a*u^b*t^d < 5 := by
    by_contra! bad
    apply big
    rw [me]
    exact le_trans (by decide : 500000 ≤ 130815*5) (Nat.mul_le_mul lo bad)
  have pos : 0 < 5^a*u^b*t^d := by
    have pu : 0 < u := by omega
    have pt : 0 < t := by omega
    positivity
  have az : a=0 := by
    by_contra! h
    exact extra.not_ge (Nat.le_of_dvd pos (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_pow_self 5 h) _) _))
  have bz : b=0 := by
    by_contra! h
    exact extra.not_ge ((by omega : 5 ≤ u).trans (Nat.le_of_dvd pos (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self u h) _) _)))
  have dz : d=0 := by
    by_contra! h
    exact extra.not_ge ((by omega : 5 ≤ t).trans (Nat.le_of_dvd pos (dvd_mul_of_dvd_right
      (dvd_pow_self t h) _)))
  subst a b d
  simp only [mass,Nat.zero_add,pow_one] at lt eq ⊢
  suffices s < 5000 by rw [show 81*5=405 by decide]; omega
  by_contra! h
  apply survives (by decide : 2 ≤ 5000) h lt eq zp rt
  right
  norm_num [coeff,geom]
  have e := mul_bound (show (1+u)*17 ≤ u*18 by omega) (show (1+t)*19 ≤ t*20 by omega)
  linarith only [e, Nat.zero_le (u*t)]

private theorem penultimate {u t s p a b d i x y z : ℕ} (hu : u = 17 ∨ u = 23)
    (U : u = 17 → a = 0) (H : u = 23 → 29 ≤ t) (ut : u+2 ≤ t) (ts : t+2 ≤ s) (sp : s+2 ≤ p)
    (zp : 0 < z) (lt : mass u a b*t^(d+1)*s^(i+1)*x < 10^21)
    (eq : coeff u a b*geom t (d+1)*geom s (i+1)*y = 2*(mass u a b*t^(d+1)*s^(i+1)*x)+z)
    (df : coeff u a b*geom t (d+1)*geom s (i+1) < 2*(mass u a b*t^(d+1)*s^(i+1)))
    (rt : Ratio 2 p x y) : 4*(2*p+35) ≤ 3*(mass u a b*t^(d+1)*s^(i+1)) := by
  let m := mass u a b*t^(d+1)*s^(i+1)
  let k := 5^a*u^b*t^d*s^i
  have pu : 0 < u := by omega
  have pt : 0 < t := by omega
  have ps : 0 < s := by omega
  have pk : 0 < k := by unfold k; positivity
  have e : m = 405*u*t*s*k := by unfold k m mass; ring
  have l : 2747115 ≤ 405*u*t*s :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 405 (by omega : 17 ≤ u))
      (by omega : 19 ≤ t)) (by omega : 21 ≤ s)
  have lm : 1000 ≤ m := by rw [e]; exact le_trans (by omega : 1000 ≤ 405*u*t*s) (Nat.le_mul_of_pos_right _ pk)
  by_cases big : 23000000 ≤ m
  · suffices p < 8000000 by unfold m at big; omega
    by_contra! h
    exact survives (by decide : 2 ≤ 8000000) h lt eq zp rt
      (Or.inl (le_trans (by decide : 10^21 ≤ 23000000*8000000^2) (Nat.mul_le_mul_right _ big)))
  have az : a=0 := by
    rcases hu with hu|hu
    · exact U hu
    by_contra! ha
    have l' := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 405 hu.ge) (H hu))
      (by omega : 31 ≤ s)
    have f : 5 ∣ k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 5 ha) _) _) _
    apply big
    rw [e]
    exact le_trans (by decide : 23000000 ≤ 405*23*29*31*5) (Nat.mul_le_mul l' (Nat.le_of_dvd pk f))
  have bz : b=0 := by
    by_contra! hb
    have f : u ∣ k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self u hb) _) _) _
    apply big
    rw [e]
    exact le_trans (by decide : 23000000 ≤ 2747115*17)
      (Nat.mul_le_mul l ((by omega : 17 ≤ u).trans (Nat.le_of_dvd pk f)))
  apply two_gap lm (by omega) _ zp eq lt rt
  have h1 : 18 ∣ coeff u a b := by subst a b; rcases hu with rfl|rfl <;> decide
  have h2 : 18 ∣ 2*m := by rw [e]; exact ⟨45*u*t*s*k,by ring⟩
  have h3 : 18 ∣ coeff u a b*geom t (d+1)*geom s (i+1) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _
  change _ < 2*m at df
  change _ ≤ 2*m
  omega

private theorem last_gap {u t s p q a b d i j x y z : ℕ} (hu : u = 17 ∨ u = 23)
    (U : u = 17 → a = 0) (H : u = 23 → 29 ≤ t) (ut : u+2 ≤ t) (ts : t+2 ≤ s) (sp : s+2 ≤ p)
    (pq : p+2 ≤ q) (ht : t.Prime) (hs : s.Prime) (hp : p.Prime)
    (zp : 0 < z) (lt : mass u a b*t^(d+1)*s^(i+1)*p^(j+1)*x < 10^21)
    (eq : coeff u a b*geom t (d+1)*geom s (i+1)*geom p (j+1)*y =
      2*(mass u a b*t^(d+1)*s^(i+1)*p^(j+1)*x)+z)
    (df1 : coeff u a b*geom t (d+1)*geom s (i+1) < 2*(mass u a b*t^(d+1)*s^(i+1)))
    (df2 : coeff u a b*geom t (d+1)*geom s (i+1)*geom p (j+1) <
      2*(mass u a b*t^(d+1)*s^(i+1)*p^(j+1))) (rt : Ratio 1 q x y) :
    4*(2*q+35) ≤ 3*(mass u a b*t^(d+1)*s^(i+1)*p^(j+1)) := by
  let m := mass u a b*t^(d+1)*s^(i+1)*p^(j+1)
  have e : m = 405*u*(5^a*u^b*t^(d+1)*s^(i+1)*p^(j+1)) := by unfold m mass; ring
  have pu : 0 < u := by omega
  have tt := ht.pos
  have ss := hs.pos
  have pp := hp.pos
  have lo : 1000 ≤ m := by rw [e]; exact le_trans (by omega : 1000 ≤ 405*u) (Nat.le_mul_of_pos_right _ (by positivity))
  by_cases div : 6 ∣ coeff u a b
  · refine one_gap lo (by omega) df2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left div _) _) _) ?_ zp eq lt rt
    change 3 ∣ m
    rw [e]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 405) _) _
  have h : u = 23 := by
    rcases hu with h|h
    · have az := U h
      subst u a
      exact (div (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 6 ∣ geom 5 1) _) _)).elim
    exact h
  subst u
  have ha : a ≠ 0 := by
    intro ha
    subst a
    exact div (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 6 ∣ geom 5 1) _) _)
  have hb : b ≠ 0 := by
    intro hb
    subst b
    exact div (dvd_mul_of_dvd_right (by decide : 6 ∣ geom 23 1) _)
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
  have he := after23 ht df1
  have L : 1071225 ≤ mass 23 (a+1) (b+1) := Nat.mul_le_mul (Nat.mul_le_mul_left 81
    (Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 2 ≤ a+1+1)))
    (Nat.pow_le_pow_right (by decide : 0 < 23) (by omega : 2 ≤ b+1+1))
  have B : 60000000000 ≤ m := by
    have T := first_power (i:=d) ht
    have S := first_power (i:=i) hs
    have P := first_power (i:=j) hp
    rcases he with h|h
    · exact le_trans (by decide : 60000000000 ≤ 1071225*37*39*41)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul L (by omega)) (by omega)) (by omega))
    · exact le_trans (by decide : 60000000000 ≤ 1071225*29*51*53)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul L (by omega)) (by omega)) (by omega))
  suffices q < 20000000000 by unfold m at B; omega
  by_contra! bad
  exact survives (by decide : 2 ≤ 20000000000) bad lt eq zp rt
    (Or.inl (le_trans (by decide : 10^21 ≤ 60000000000*20000000000^1) (Nat.mul_le_mul_right _ B)))

private def allowed (z : ℕ) := z ≠ 2 ∧ z ≠ 7 ∧ z ≠ 11 ∧ z ≠ 22 ∧ z ≠ 34

private instance (z : ℕ) : Decidable (allowed z) := by unfold allowed; infer_instance

private theorem large {z : ℕ} (h : 35 < z) : allowed z := by unfold allowed; omega

private def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, z ≤ n → allowed z → ∃ T ⊆ A, ∑ x ∈ T, x = z

private theorem lift {A p n : ℕ} (ha : Covers A.properDivisors n)
    (hp : p.Prime) (hc : A.Coprime p) (gap : 2*p+35 ≤ n) (i : ℕ) :
    Covers (A*p^i).properDivisors (n*p^i) := by
  induction i with
  | zero => simpa using ha
  | succ i ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro z hi hall
    have sub : A.properDivisors ⊆ (A*p^i*p).properDivisors := by
      intro d hd
      obtain ⟨a,b⟩ := Nat.mem_properDivisors.mp hd
      exact Nat.mem_properDivisors.mpr ⟨(a.trans (dvd_mul_right ..)).trans (dvd_mul_right ..),
        b.trans_le ((Nat.le_mul_of_pos_right _ (pow_pos hp.pos i)).trans (Nat.le_mul_of_pos_right _ hp.pos))⟩
    by_cases hz : z ≤ n
    · obtain ⟨T,hT,eT⟩ := ha z hz hall
      exact ⟨T,hT.trans sub,eT⟩
    let b := (z-36)/p
    have prev : ∃ y, y ≤ b ∧ b ≤ y+1 ∧ allowed y := by
      by_cases h : 35 < b
      · exact ⟨b,le_rfl,by omega,large h⟩
      obtain ⟨y,_,hy⟩ := (show ∀ k ∈ range 36, ∃ y ∈ range 36, y ≤ k ∧ k ≤ y+1 ∧ allowed y by
        decide +kernel) b (mem_range.mpr (by omega))
      exact ⟨y,hy⟩
    obtain ⟨y,yt⟩ := prev
    have bh : b*p ≤ z-36 := Nat.div_mul_le_self _ _
    have bl : z-36 < b*p+p := Nat.lt_div_mul_add (a := z-36) hp.pos
    have yh := (Nat.mul_le_mul_right p yt.1).trans bh
    have yl := Nat.mul_le_mul_right p yt.2.1
    rw [add_mul, one_mul] at yl
    obtain ⟨T,hT,eT⟩ := ha (z-y*p) (by omega) (large (by omega))
    obtain ⟨U,hU,eU⟩ := ih y (Nat.le_of_mul_le_mul_right (by omega) hp.pos) yt.2.2
    have dis : Disjoint T (U.image (· * p)) := by
      refine disjoint_left.mpr ?_
      intro d hd h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact hp.coprime_iff_not_dvd.mp hc.symm
        ((dvd_mul_left ..).trans (Nat.mem_properDivisors.mp (hT hd)).1)
    refine ⟨T ∪ U.image (· * p),union_subset (hT.trans sub) ?_,?_⟩
    · intro d hd
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
      obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp (hU hx)
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dv p,Nat.mul_lt_mul_of_pos_right lt hp.pos⟩
    · rw [sum_union dis, sum_image, eT]
      · rw [← sum_mul, eU]; omega
      · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hp.pos e

private def choices : List ℕ → ℕ
  | [] => 1
  | d :: L => let bits := choices L; bits ||| (bits <<< d)

private def possible (L : List ℕ) (z : ℕ) := (choices L).testBit z

private theorem possible_sound {L : List ℕ} (hn : L.Nodup) {z : ℕ} (h : possible L z = true) :
    ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = z := by
  induction L generalizing z with
  | nil =>
    simp only [possible, choices, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨∅, empty_subset _, by simp [h]⟩
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp hn
    simp only [possible, choices, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h with h | ⟨le, h⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      exact ⟨T, ht.trans (subset_insert ..), et⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      refine ⟨insert d T, insert_subset_insert d ht, ?_⟩
      rw [sum_insert (fun hx => hd (List.mem_toFinset.mp (ht hx))), et]
      omega

private def grow (m t : ℕ) : ℕ → ℕ → List ℕ → Bool
  | n, _, [] => decide (t ≤ n)
  | n, prev, d :: L => decide (prev < d ∧ d ∣ m ∧ d < m ∧ d+35 ≤ n) && grow m t (n+d) d L

private theorem enlarge {n m t last : ℕ} {S : Finset ℕ} {L : List ℕ}
    (sub : S ⊆ m.properDivisors) (ub : ∀ x ∈ S, x ≤ last)
    (cov : Covers S n) (h : grow m t n last L = true) : Covers m.properDivisors t := by
  induction L generalizing n last S with
  | nil =>
    simp only [grow,decide_eq_true_eq] at h
    intro z hz ok
    obtain ⟨T,ht,e⟩ := cov z (hz.trans h) ok
    exact ⟨T,ht.trans sub,e⟩
  | cons a L ih =>
    simp only [grow,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨la,dv,lt,gap⟩,h⟩ := h
    have add : insert a S ⊆ m.properDivisors := insert_subset (Nat.mem_properDivisors.mpr ⟨dv,lt⟩) sub
    refine ih add ?_ ?_ h
    · intro x hx
      rcases mem_insert.mp hx with rfl|hm
      · exact le_rfl
      · exact (ub x hm).trans la.le
    · intro z hz ok
      by_cases hz₀ : z ≤ n
      · obtain ⟨T,ht,e⟩ := cov z hz₀ ok
        exact ⟨T,ht.trans (subset_insert ..),e⟩
      obtain ⟨T,ht,e⟩ := cov (z-a) (by omega) (large (by omega))
      refine ⟨insert a T,insert_subset_insert _ ht,?_⟩
      rw [sum_insert (fun hh => (not_le.mpr la) (ub _ (ht hh))),e]; omega

private def Scaled (m : ℕ) := ∃ n : ℕ, 3*m ≤ 4*n ∧ Covers m.properDivisors n

private theorem extend {m p : ℕ} (hs : Scaled m) (hp : p.Prime) (cop : m.Coprime p)
    (gap : 4*(2*p+35) ≤ 3*m) (i : ℕ) : Scaled (m*p^i) := by
  obtain ⟨n,le,cov⟩ := hs
  exact ⟨n*p^i,by rw [← mul_assoc,← mul_assoc]; exact Nat.mul_le_mul_right _ le,
    lift cov hp cop (by omega) i⟩

private theorem start {m k n last : ℕ} {L D : List ℕ} (nd : L.Nodup)
    (h : ∀ d ∈ L, d ∣ m ∧ d < m ∧ d ≤ last)
    (ok : ∀ z ∈ range (k+1), allowed z → possible L z = true)
    (cert : grow m n k last D = true) (le : 3*m ≤ 4*n) : Scaled m := by
  have init : Covers L.toFinset k := fun z hz s => possible_sound nd (ok z (mem_range.mpr (by omega)) s)
  refine ⟨n,le,enlarge ?_ ?_ init cert⟩
  · intro d hd
    obtain ⟨a,b,_⟩ := h _ (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨a,b⟩
  · exact fun d hd => (h d (List.mem_toFinset.mp hd)).2.2

private theorem seed17 : Scaled 6885 := by
  exact start (k:=87) (n:=6148) (last:=45) (L:=[1, 3, 5, 9, 15, 17, 27, 45])
    (D:=[51, 81, 85, 135, 153, 255, 405, 459, 765, 1377, 2295]) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem seed23 : Scaled 9315 := by
  exact start (k:=162) (n:=8074) (last:=69) (L:=[1, 3, 5, 9, 15, 23, 27, 45, 69])
    (D:=[81, 115, 135, 207, 345, 405, 621, 1035, 1863, 3105]) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private def reserved (p : ℕ) : List ℕ :=
  if p=5 then [1,3,9] else [1,3,5,9,15,27,45]

private def pair (m p : ℕ) : Prop :=
  0 < p ∧ 41*p ≤ 3*m/4 ∧ (reserved p).Nodup ∧
    (∀ d ∈ reserved p, d ∣ m ∧ d < m ∧ ¬ p ∣ d) ∧
    (∀ r ∈ range p, ∃ j ∈ range 6, possible (reserved p) (r+j*p) = true)

private instance (m p : ℕ) : Decidable (pair m p) := by unfold pair; infer_instance

private theorem repeat_base {A m p : ℕ} (h : pair m p) (dv : m ∣ A) (np : 0 < A)
    (sc : Scaled A) : Scaled (A*p) := by
  obtain ⟨n,le,hc⟩ := sc
  obtain ⟨pp,lb,nd,rsv,sh⟩ := h
  refine ⟨n*p,by rw [← mul_assoc,← mul_assoc]; exact Nat.mul_le_mul_right _ le,?_⟩
  intro z hi ok
  have sub : A.properDivisors ⊆ (A*p).properDivisors := by
    intro d hd
    obtain ⟨a,b⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨a.trans (dvd_mul_right ..),b.trans_le (Nat.le_mul_of_pos_right _ pp)⟩
  by_cases hz : z ≤ n
  · obtain ⟨T,hT,eT⟩ := hc z hz ok
    exact ⟨T,hT.trans sub,eT⟩
  let r := z%p
  obtain ⟨v,hv,c⟩ := sh r (mem_range.mpr (Nat.mod_lt z pp))
  have yl : 41 ≤ z/p := (Nat.le_div_iff_mul_le pp).mpr (by have := Nat.le_of_dvd np dv; omega)
  have yu : z/p ≤ n := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self z p).trans hi) pp
  have vb := mem_range.mp hv
  have good : allowed (z/p-v) := by unfold allowed; omega
  obtain ⟨T,hT,eT⟩ := possible_sound nd c
  let y := z/p-v
  obtain ⟨U,hU,eU⟩ := hc y (by unfold y; omega) good
  have dis : Disjoint T (U.image (· * p)) := by
    refine disjoint_left.mpr ?_
    intro d hd h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact (rsv _ (List.mem_toFinset.mp (hT hd))).2.2 (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * p),union_subset ?_ ?_,?_⟩
  · intro d hd
    obtain ⟨dd,dl,_⟩ := rsv d (List.mem_toFinset.mp (hT hd))
    exact sub (Nat.mem_properDivisors.mpr ⟨dd.trans dv,dl.trans_le (Nat.le_of_dvd np dv)⟩)
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨dve,lt⟩ := Nat.mem_properDivisors.mp (hU hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dve p,Nat.mul_lt_mul_of_pos_right lt pp⟩
  · rw [sum_union dis, sum_image, eT]
    · rw [← sum_mul,eU,add_assoc,← add_mul,show v+y=z/p by unfold y; omega,mul_comm _ p]
      exact Nat.mod_add_div z p
    · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right pp e

private theorem repeat_powers {m p A : ℕ} (h : pair m p) (dv : m ∣ A) (np : 0 < A)
    (sc : Scaled A) (i : ℕ) : Scaled (A*p^i) := by
  have pp := h.1
  induction i with
  | zero => simpa using sc
  | succ i ih =>
    rw [pow_succ,← mul_assoc]
    exact repeat_base h (dv.trans (dvd_mul_right ..)) (by positivity) ih

private theorem base {u : ℕ} (hu : u = 17 ∨ u = 23) (a b : ℕ) : Scaled (mass u a b) := by
  have seed : Scaled (405*u) := by rcases hu with rfl|rfl; exact seed17; exact seed23
  have pu : 0 < u := by omega
  have h1 := repeat_powers (m:=405*u) (p:=5) (by rcases hu with rfl|rfl <;> decide +kernel)
    (dvd_refl _) (by positivity) seed a
  have d1 := dvd_mul_right (405*u) (5^a)
  have h2 := repeat_powers (p:=u) (by rcases hu with rfl|rfl <;> decide +kernel) d1 (by positivity) h1 b
  rw [show mass u a b = 405*u*5^a*u^b by unfold mass; ring]
  exact h2

private theorem sigma_lt {n d : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : ∑ x ∈ d.divisors, x < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd,lt⟩)
  unfold Nat.Deficient at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega

-- Compare the two proper divisors obtained by reducing the last exponent.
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

set_option maxHeartbeats 1800000 in
private theorem not_weird {u a b d i j l t s p q : ℕ}
    (hu : u = 17 ∨ u = 23) (hU : u.Prime) (ut : u+2 ≤ t)
    (U : u = 17 → t ≤ 23) (H : u = 23 → 29 ≤ t)
    (R : u = 23 → 1 ≤ a → t ∈ remPrimes)
    (ht : t.Prime) (hs : s.Prime) (ts : t+2 ≤ s) (hp : p.Prime) (sp : s+2 ≤ p)
    (hq : q.Prime) (pq : p+2 ≤ q)
    (lt : mass u a b*t^(d+1)*s^(i+1)*p^(j+1)*q^(l+1) < 10^21)
    (hw : (mass u a b*t^(d+1)*s^(i+1)*p^(j+1)*q^(l+1)).Weird)
    (hd : ∀ d' ∈ (mass u a b*t^(d+1)*s^(i+1)*p^(j+1)*q^(l+1)).properDivisors, d'.Deficient) : False := by
  let M := mass u a b
  let m := mass u a b*t^(d+1)
  let n := m*s^(i+1)*p^(j+1)*q^(l+1)
  have cop₀ : ∀ v, Nat.Prime v → u < v → M.Coprime v := by
    intro v hv v0
    refine coprime_step hU hv v0 ?_ _
    refine coprime_step (by decide : Nat.Prime 5) hv (by omega) ?_ _
    exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
      (fun h => (by omega : 3<v).ne ((Nat.prime_dvd_prime_iff_eq (by decide) hv).mp h))).pow_left 4
  have ct := cop₀ t ht (by omega)
  have cop : ∀ v, Nat.Prime v → t < v → m.Coprime v := by
    intro v hv v0
    exact coprime_step ht hv v0 (cop₀ v hv (by omega)) (d+1)
  have cs := cop s hs (by omega)
  have cp := coprime_step hs hp (by omega) (cop p hp (by omega)) (i+1)
  have cq := coprime_step hp hq (by omega) (coprime_step hs hq (by omega)
    (cop q hq (by omega)) (i+1)) (j+1)
  have vu := (show Nat.Coprime 81 u by rcases hu with rfl|rfl <;> decide).mul_left
    ((show Nat.Coprime 5 u by rcases hu with rfl|rfl <;> decide).pow_left (a+1))
  have fB : ∑ x ∈ M.divisors, x = coeff u a b := by
    unfold M mass coeff
    rw [(vu.pow_right _).sum_divisors_mul,
      ((by decide : Nat.Coprime 81 5).pow_right _).sum_divisors_mul,
      geom_eq (by decide : Nat.Prime 5),geom_eq hU,
      show (∑ x ∈ Nat.divisors 81, x) = 121 by exact geom_eq (by decide : Nat.Prime 3) 4]
  have f0 : ∑ x ∈ m.divisors, x = coeff u a b*geom t (d+1) := by
    change ∑ x ∈ (M*t^(d+1)).divisors, x = _
    rw [(ct.pow_right _).sum_divisors_mul,fB,geom_eq ht]
  have f1 : ∑ x ∈ (m*s^(i+1)).divisors, x = coeff u a b*geom t (d+1)*geom s (i+1) := by
    rw [(cs.pow_right _).sum_divisors_mul,f0,geom_eq hs]
  have f2 : ∑ x ∈ (m*s^(i+1)*p^(j+1)).divisors, x = coeff u a b*geom t (d+1)*geom s (i+1)*geom p (j+1) := by
    rw [(cp.pow_right _).sum_divisors_mul,f1,geom_eq hp]
  have f3 : ∑ x ∈ n.divisors, x = coeff u a b*geom t (d+1)*geom s (i+1)*geom p (j+1)*geom q (l+1) := by
    unfold n
    rw [(cq.pow_right _).sum_divisors_mul,f2,geom_eq hq]
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n+z+1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n+(z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have eq := excess
  rw [f3] at eq
  have lu : 17 ≤ u := by omega
  have nt : 19 ≤ t := by omega
  have low : 6885 ≤ M := Nat.mul_le_mul
    (Nat.mul_le_mul_left 81 (first_power (i:=a) (by decide : Nat.Prime 5)))
    (lu.trans (first_power (i:=b) hU))
  have mp := Nat.mul_le_mul low (nt.trans (first_power (i:=d) ht))
  have ss := hs.pos
  have pp := hp.pos
  have qp := hq.pos
  have mt : 0 < m := lt_of_lt_of_le (by decide : 0 < 6885*19) mp
  have df0 : coeff u a b*geom t (d+1) < 2*m := by
      rw [← f0]
      apply sigma_lt hd
      · exact ⟨s^(i+1)*p^(j+1)*q^(l+1),by ring⟩
      · have hh : 1 < s^(i+1)*p^(j+1)*q^(l+1) := by
          exact lt_of_lt_of_le (one_lt_pow₀ hs.one_lt (by omega : i+1 ≠ 0)) (Nat.le_of_dvd (by positivity)
            ⟨p^(j+1)*q^(l+1),by ring⟩)
        have H := lt_mul_of_one_lt_right (by positivity : 0 < m) hh
        simpa only [m,mul_assoc] using H
  have df1 : coeff u a b*geom t (d+1)*geom s (i+1) < 2*(m*s^(i+1)) := by
      rw [← f1]
      apply sigma_lt hd
      · exact ⟨p^(j+1)*q^(l+1),by ring⟩
      · have hh : 1 < p^(j+1)*q^(l+1) := by
          exact lt_of_lt_of_le (one_lt_pow₀ hp.one_lt (by omega : j+1 ≠ 0)) (Nat.le_of_dvd (by positivity)
            ⟨q^(l+1),by ring⟩)
        have H := lt_mul_of_one_lt_right (by positivity : 0 < m*s^(i+1)) hh
        simpa only [m,mul_assoc] using H
  have df2 : coeff u a b*geom t (d+1)*geom s (i+1)*geom p (j+1) < 2*(m*s^(i+1)*p^(j+1)) := by
      rw [← f2]
      apply sigma_lt hd
      · exact ⟨q^(l+1),by ring⟩
      · have hh : 1 < q^(l+1) := by
          exact lt_of_lt_of_le (one_lt_pow₀ hq.one_lt (by omega : l+1 ≠ 0)) le_rfl
        have H := lt_mul_of_one_lt_right (by positivity : 0 < m*s^(i+1)*p^(j+1)) hh
        simpa only [m,mul_assoc] using H
  have A : u = 17 → a = 0 := by
    intro h
    have small := U h
    subst u
    exact after17 small df0
  have ok : allowed (z+1) := by
    by_contra bad
    have gt : z+1 ∈ gaps := by
      simp only [gaps,List.mem_cons,List.not_mem_nil]; unfold allowed at bad; omega
    have n3 : ¬3 ∣ coeff u a b := by
      intro dv
      have dvn : 3 ∣ n := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 81) _) _) _) _) _) _
      have dvz : 3 ∣ z+1 := (Nat.dvd_add_right (dvd_mul_of_dvd_right dvn 2)).mp
        (eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dv _) _) _) _)
      exact (show ∀ v ∈ gaps, ¬3 ∣ v by decide) _ gt dvz
    have ha : a ≠ 0 := by
      intro h
      subst a
      exact n3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 3 ∣ geom 5 1) _) _)
    have eu : u = 23 := by omega
    have rt := R eu (by omega)
    have lowt := H eu
    subst u
    have hb : b ≠ 0 := by
      intro h
      subst b
      exact n3 (dvd_mul_of_dvd_right (by decide : 3 ∣ geom 23 1) _)
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
    exact tiny ht lowt rt hs ts hp sp hq pq gt df0 df1 df2 lt eq
  have r1 := ratio_last hq l
  have r2 := ratio_cons hp (by omega : p ≤ q) j r1
  have r3 := ratio_cons hs (by omega : s ≤ p) i r2
  have r4 := ratio_cons ht (by omega : t ≤ s) d r3
  unfold n m at eq
  have zp := Nat.succ_pos z
  have b0 := four_gap (a:=a) (b:=b) lu zp (by simpa only [mul_assoc] using lt)
    (by simpa only [mul_assoc] using eq) r4 low
  have b1 := three_gap (a:=a) (b:=b) (d:=d) lu nt zp (by simpa only [mul_assoc] using lt)
    (by simpa only [mul_assoc] using eq) r3
  have b2 := penultimate hu A H ut ts sp zp (by simpa only [mul_assoc] using lt)
    (by simpa only [mul_assoc] using eq) df1 r2
  have b3 := last_gap hu A H ut ts sp pq ht hs hp zp lt eq df1 df2 r1
  have h0 := extend (base hu a b) ht ct b0 (d+1)
  have h1 := extend h0 hs cs b1 (i+1)
  have h2 := extend h1 hp cp b2 (j+1)
  obtain ⟨k,hk,full⟩ := extend h2 hq cq b3 (l+1)
  have hi := upper (by positivity) hq cq hd excess
  have le := Nat.mul_le_mul_left (m*s^(i+1)*p^(j+1)*q^l) (show 3 ≤ q by omega)
  rw [pow_succ q l,← mul_assoc _ (q^l)] at hk
  rw [mul_assoc 2] at hi
  unfold m at hi le
  obtain ⟨T,hT,eT⟩ := full (z+1) (by omega) ok
  apply hw.2
  refine ⟨hw.pos,n.properDivisors \ T, sdiff_subset, ?_⟩
  have hh := sum_sdiff (f := fun x => x) hT
  change ∑ x ∈ n.properDivisors \ T, x = n
  change (∑ x ∈ n.properDivisors \ T, x) + ∑ x ∈ T, x = ∑ x ∈ n.properDivisors, x at hh
  omega

private def Fits (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private theorem free_slot {p t : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,t,false) :: L) xs) :
    ∃ e ys, xs = (p,e+t) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hi : t ≤ i := hf.2.2.1
  exact ⟨i-t, ys, by rw [show p = q from hf.2.1, Nat.sub_add_cancel hi], hr⟩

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


private theorem fixed_slot {p t : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,t,true) :: L) xs) :
    ∃ ys, xs = (p,t) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  exact ⟨ys,by rw [show p = q from hf.2.1,show t=i from hf.2.2.2 rfl],hr⟩

end OMA.Weird45Bridge

open OMA.Weird45Bridge

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1.H1 := by
  change (closes [(3,4,true),(5,1,false),(19,1,false)] 21 4 ∧
    closes [(3,4,true),(5,1,false)] 25 5 ∧
    closes [(3,4,true),(5,2,false),(23,1,false),(37,1,false)] 39 3 ∧
    closes [(3,4,true),(5,2,false),(23,1,false),(43,1,false)] 45 3 ∧
    closes [(3,4,true),(5,2,false),(23,1,false)] 61 4 ∧
    closes [(3,4,true),(5,1,false),(17,1,false)] 25 4) →
    closes [(3,4,true),(5,1,false)] 15 5
  rintro ⟨h19,h25,h37,h43,h61,h17⟩ xs ys ⟨hx,hy,hlen⟩
  obtain ⟨⟨u,b⟩,ys,rfl,len₁⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨t,d⟩,ys,rfl,len₂⟩ := List.length_eq_succ_iff.mp len₁
  obtain ⟨⟨s,i⟩,ys,rfl,len₃⟩ := List.length_eq_succ_iff.mp len₂
  obtain ⟨⟨p,j⟩,⟨q,l⟩,rfl⟩ := List.length_eq_two.mp len₃
  simp only [after,List.foldr_cons,List.foldr_nil] at hy
  obtain ⟨nu,u2,hu,ou,hb,ut,t2,ht,ot,hd,ts,s2,hs,os,hi,sp,p2,hp,op,hj,pq,q2,hq,oq,hl,_⟩ := hy
  by_cases hiu : 25 ≤ u
  · apply h25 xs [(u,b),(t,d),(s,i),(p,j),(q,l)]
    exact ⟨hx,⟨hiu,u2,hu,ou,hb,ut,t2,ht,ot,hd,ts,s2,hs,os,hi,sp,p2,hp,op,hj,pq,q2,hq,oq,hl,trivial⟩,rfl⟩
  obtain ⟨_,rfl,hx₁⟩ := fixed_slot hx
  obtain ⟨a,_,rfl,hx₂⟩ := free_slot hx₁
  obtain rfl := List.forall₂_nil_left_iff.mp hx₂
  have small : u = 17 ∨ u = 19 ∨ u = 23 :=
    (show ∀ v ∈ Finset.Ico 15 25, Nat.Prime v → v = 17 ∨ v = 19 ∨ v = 23 by decide) u
      (Finset.mem_Ico.mpr ⟨nu,by omega⟩) hu
  have h3 : Fits (3,4,true) (3,4) := by unfold Fits; decide
  have h5 : Fits (5,1,false) (5,a+1) := ⟨(by decide : Nat.Prime 5),rfl,show 1 ≤ a+1 by omega,by simp⟩
  by_cases middle : u=19
  · subst u
    apply h19 [(3,4),(5,a+1),(19,b)] [(t,d),(s,i),(p,j),(q,l)]
    refine ⟨?_,⟨ut,t2,ht,ot,hd,ts,s2,hs,os,hi,sp,p2,hp,op,hj,pq,q2,hq,oq,hl,trivial⟩,rfl⟩
    exact .cons h3 (.cons h5 (.cons ⟨hu,rfl,hb,by simp⟩ .nil))
  have first : u=17 ∨ u=23 := by omega
  by_cases high : u = 17 ∧ 25 ≤ t
  · obtain ⟨rfl,lim⟩ := high
    apply h17 [(3,4),(5,a+1),(17,b)] [(t,d),(s,i),(p,j),(q,l)]
    refine ⟨?_,⟨lim,t2,ht,ot,hd,ts,s2,hs,os,hi,sp,p2,hp,op,hj,pq,q2,hq,oq,hl,trivial⟩,rfl⟩
    exact .cons h3 (.cons h5 (.cons ⟨hu,rfl,hb,by simp⟩ .nil))
  have U : u = 17 → t ≤ 23 := by
    intro e
    by_contra! bad
    have h : t = 24 := by omega
    subst t
    exact (by decide : ¬Nat.Prime 24) ht
  have H : u = 23 → 29 ≤ t := by
    intro e
    by_contra! bad
    exact (show ∀ v ∈ Finset.Ico 25 29, ¬ Nat.Prime v by decide) t
      (Finset.mem_Ico.mpr ⟨by omega,bad⟩) ht
  by_cases cut : u=23 ∧ 1 ≤ a ∧ (t=37 ∨ t=43 ∨ 61 ≤ t)
  · obtain ⟨rfl,ha,h⟩ := cut
    have h52 : Fits (5,2,false) (5,a+1) :=
      ⟨(by decide : Nat.Prime 5),rfl,show 2 ≤ a+1 by omega,by simp⟩
    have h23 : Fits (23,1,false) (23,b) := ⟨hu,rfl,hb,by simp⟩
    rcases h with rfl|rfl|lim
    · apply h37 [(3,4),(5,a+1),(23,b),(37,d)] [(s,i),(p,j),(q,l)]
      exact ⟨.cons h3 (.cons h52 (.cons h23 (.cons ⟨ht,rfl,hd,by simp⟩ .nil))),
        ⟨ts,s2,hs,os,hi,sp,p2,hp,op,hj,pq,q2,hq,oq,hl,trivial⟩,rfl⟩
    · apply h43 [(3,4),(5,a+1),(23,b),(43,d)] [(s,i),(p,j),(q,l)]
      exact ⟨.cons h3 (.cons h52 (.cons h23 (.cons ⟨ht,rfl,hd,by simp⟩ .nil))),
        ⟨ts,s2,hs,os,hi,sp,p2,hp,op,hj,pq,q2,hq,oq,hl,trivial⟩,rfl⟩
    · apply h61 [(3,4),(5,a+1),(23,b)] [(t,d),(s,i),(p,j),(q,l)]
      exact ⟨.cons h3 (.cons h52 (.cons h23 .nil)),⟨lim,t2,ht,ot,hd,ts,s2,hs,os,hi,sp,p2,hp,op,hj,pq,q2,hq,oq,hl,trivial⟩,rfl⟩
  have R : u = 23 → 1 ≤ a → t ∈ remPrimes := by
    intro e ha
    exact (show ∀ v ∈ Finset.Ico 29 61, Nat.Prime v → v ≠ 37 → v ≠ 43 → v ∈ remPrimes by decide +kernel)
      t (Finset.mem_Ico.mpr ⟨H e,by omega⟩) ht (by omega) (by omega)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  unfold excludes
  intro _
  dsimp only
  intro lt hw hd
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← mul_assoc] at lt hw hd
  exact not_weird (a:=a) (b:=b) (d:=d) (i:=i) (j:=j) (l:=l)
    first hu ut U H R ht hs ts hp sp hq pq lt hw hd
