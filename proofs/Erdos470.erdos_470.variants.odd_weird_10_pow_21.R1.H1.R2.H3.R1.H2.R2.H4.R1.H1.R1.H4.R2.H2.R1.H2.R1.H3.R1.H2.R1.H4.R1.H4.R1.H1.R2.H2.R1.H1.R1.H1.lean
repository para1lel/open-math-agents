import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H2_R1_H1_R1

/- The cuts leave first primes 13 and 23. In the second case Euler's
bound forces the next prime to be 29 or 31. In both cases an interval
of attainable sums grows with the product. It omits only 2, 7, 11, 22,
35. Deficiency of proper divisors bounds the next prime. If the final
prime is too large, use complementary sums in the preceding product.

For 13 these gaps are impossible by divisibility. For 23, check the
congruence g ∣ 2mx+z where m is the current prefix, g its divisor sum,
x the remaining product, and z a gap. Split off a further prime power
only when the congruence and Euler bound do not already exclude it. -/

namespace OMA.Weird95Five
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

private def gaps := [2,7,11,22,35]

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

private def cap (k : ℕ) := if k=0 then 631 else 201

private def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,t,m,g => decide (prune 1 t m g) || decide (2*m ≤ g) || blocked m g
  | k+1,t,m,g => decide (prune (k+2) t m g) || decide (2*m ≤ g) || blocked m g ||
    (decide (prune (k+2) (cap k) m g) && (List.range (cap k)).all fun p =>
      decide (p < t ∨ ¬valid p) || (List.range 9).all fun j => scan k (p+2) (m*p^(j+1)) (g*geom p (j+1)))

private def mass (a b t h : ℕ) := 9*5^(a+1)*23^(b+1)*t^(h+1)
private def coeff (a b t h : ℕ) := 13*geom 5 (a+1)*geom 23 (b+1)*geom t (h+1)

private def stage (t : ℕ) : Bool :=
  (List.range 18).all fun a => (List.range 9).all fun b => (List.range 9).all fun h =>
    scan 2 (t+2) (mass a b t h) (coeff a b t h)

set_option maxRecDepth 8192 in
private theorem cert : stage 29 = true ∧ stage 31 = true := by decide +kernel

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

private theorem loss {p : ℕ} (hp : 0 < p) (n : ℕ) :
    p^(n+1) ≤ (p-1)^(n+1)+(n+1)*p^n := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
    have ha := Nat.mul_le_mul_right p ih
    rw [← pow_succ,add_mul,mul_assoc,← pow_succ] at ha
    have hb := Nat.pow_le_pow_left (Nat.sub_le p 1) (n+1)
    have he : (p-1)^(n+1)*p = (p-1)^(n+1+1)+(p-1)^(n+1) := by
      rw [pow_succ _ (n+1),← mul_add_one, Nat.sub_add_cancel (show 1 ≤ p from hp)]
    rw [he] at ha
    rw [add_mul (n+1) 1,one_mul]
    omega

private theorem tail_bound {m g p x y z k : ℕ} (hp : 2 ≤ p) (rt : Ratio (k+1) p x y)
    (lt : m*x < 10^21) (eq : g*y = 2*(m*x)+z) (zp : 0 < z) :
    2*m*p < g*p + 2*m*(k+1) := by
  have aa := survives hp le_rfl lt eq zp rt
  have bb := lt_of_not_ge (show ¬g*p^(k+1) ≤ 2*m*(p-1)^(k+1) from fun h => aa (.inr h))
  have cc := Nat.mul_le_mul_left (2*m) (loss (by omega : 0 < p) k)
  rw [mul_add] at cc
  have dd := cc.trans_lt (Nat.add_lt_add_right bb _)
  rw [pow_succ' p k,← mul_assoc (2*m) p,← mul_assoc g p,← mul_assoc (2*m) (k+1),← add_mul] at dd
  exact Nat.lt_of_mul_lt_mul_right dd

private theorem gap_of_diff {m g p k : ℕ} (km : k ≤ 4) (lo : 585 ≤ m)
    (d : g+26 ≤ 2*m) (ab : 2*m*p < g*p+2*m*k) : 4*(2*p+35) ≤ 3*m := by
  have h := Nat.mul_le_mul_right p d
  rw [add_mul] at h
  have := Nat.mul_le_mul_left (2*m) km
  omega

private theorem gap_of_short {m g p k : ℕ} (km : k ≤ 2) (lo : 585 ≤ m)
    (d : g+13 ≤ 2*m) (ab : 2*m*p < g*p+2*m*k) : 4*(2*p+35) ≤ 3*m := by
  have h := Nat.mul_le_mul_right p d
  rw [add_mul] at h
  have := Nat.mul_le_mul_left (2*m) km
  omega

private theorem diff {m g d : ℕ} (defic : g < 2*m) (one : d ∣ m) (two : d ∣ g) : g+d ≤ 2*m := by
  have h := Nat.le_of_dvd (by omega : 0 < 2*m-g)
    (Nat.dvd_sub (dvd_mul_of_dvd_right one 2) two)
  omega

private theorem isvalid {p : ℕ} (hp : p.Prime) (lo : 29 ≤ p) : valid p := by
  have aux : ∀ d : ℕ, 2 ≤ d → d < p → p%d ≠ 0 := by
    intro d a b h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with e|e <;> omega
  exact ⟨aux 2 (by decide) (by omega),aux 3 (by decide) (by omega),
    aux 5 (by decide) (by omega),aux 7 (by decide) (by omega)⟩

private theorem advance {k m g p t x y z : ℕ} (pos : 0 < m) (df : g < 2*m) (tp : t ≤ p) (lo : 29 ≤ t)
    (hp : p.Prime) (hz : z ∈ gaps) (lt : m*x < 10^21) (eq : g*y = 2*(m*x)+z)
    (rt : Ratio (k+2) p x y) (check : scan (k+1) t m g = true) {i : ℕ} (hi : i < 9) :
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
    exact survives (by unfold cap; split <;> decide : 2 ≤ cap k) h lt eq zp rt (of_decide_eq_true bd)
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all p (List.mem_range.mpr pu)) with small|powers
  · exact ((of_decide_eq_true small).elim tp.not_gt (fun h => h (isvalid hp (lo.trans tp)))).elim
  exact List.all_eq_true.mp powers i (List.mem_range.mpr hi)

set_option maxHeartbeats 900000 in
private theorem tiny {a b h i j l t s p q z : ℕ} (ht : t.Prime) (two : t=29 ∨ t=31)
    (hs : s.Prime) (ts : t+2 ≤ s) (hp : p.Prime) (sp : s+2 ≤ p)
    (hq : q.Prime) (pq : p+2 ≤ q) (hz : z ∈ gaps)
    (df0 : coeff a b t h < 2*mass a b t h)
    (df1 : coeff a b t h*geom s (i+1) < 2*(mass a b t h*s^(i+1)))
    (df2 : coeff a b t h*geom s (i+1)*geom p (j+1) < 2*(mass a b t h*s^(i+1)*p^(j+1)))
    (lt : mass a b t h*s^(i+1)*p^(j+1)*q^(l+1) < 10^21)
    (eq : coeff a b t h*geom s (i+1)*geom p (j+1)*geom q (l+1) =
      2*(mass a b t h*s^(i+1)*p^(j+1)*q^(l+1))+z) : False := by
  have tl : 29 ≤ t := by omega
  have size : 5^a*23^b*t^h*s^i*p^j*q^l < 1118346983849 := by
    by_contra! bad
    apply lt.not_ge
    calc
      10^21 ≤ 1035*(29*31*31*31)*1118346983849 := by decide
      _ ≤ 1035*(t*s*p*q)*(5^a*23^b*t^h*s^i*p^j*q^l) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          tl (by omega)) (by omega)) (by omega))) bad
      _ = _ := by unfold mass; ring
  have tp := ht.pos
  have ss := hs.pos
  have pp := hp.pos
  have qp := hq.pos
  have ha₀ : a < 18 := by
    by_contra! bad
    have dv : 5^a ∣ 5^a*23^b*t^h*s^i*p^j*q^l := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _) _)
    exact size.not_ge (le_trans (by decide : 1118346983849 ≤ 5^18)
      ((Nat.pow_le_pow_left (by omega : 5 ≤ 5) 18).trans
        ((Nat.pow_le_pow_right (by positivity) bad).trans (Nat.le_of_dvd (by positivity) dv))))
  have hb₀ : b < 9 := by
    by_contra! bad
    have dv : 23^b ∣ 5^a*23^b*t^h*s^i*p^j*q^l := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _) _) _)
    exact size.not_ge (le_trans (by decide : 1118346983849 ≤ 23^9)
      ((Nat.pow_le_pow_left (by omega : 23 ≤ 23) 9).trans
        ((Nat.pow_le_pow_right (by positivity) bad).trans (Nat.le_of_dvd (by positivity) dv))))
  have hh₀ : h < 9 := by
    by_contra! bad
    have dv : t^h ∣ 5^a*23^b*t^h*s^i*p^j*q^l := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _) _)
    exact size.not_ge (le_trans (by decide : 1118346983849 ≤ 29^9)
      ((Nat.pow_le_pow_left (by omega : 29 ≤ t) 9).trans
        ((Nat.pow_le_pow_right (by positivity) bad).trans (Nat.le_of_dvd (by positivity) dv))))
  have hi₀ : i < 9 := by
    by_contra! bad
    have dv : s^i ∣ 5^a*23^b*t^h*s^i*p^j*q^l := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _)
    exact size.not_ge (le_trans (by decide : 1118346983849 ≤ 31^9)
      ((Nat.pow_le_pow_left (by omega : 31 ≤ s) 9).trans
        ((Nat.pow_le_pow_right (by positivity) bad).trans (Nat.le_of_dvd (by positivity) dv))))
  have hj₀ : j < 9 := by
    by_contra! bad
    have dv : p^j ∣ 5^a*23^b*t^h*s^i*p^j*q^l := (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
    exact size.not_ge (le_trans (by decide : 1118346983849 ≤ 31^9)
      ((Nat.pow_le_pow_left (by omega : 31 ≤ p) 9).trans
        ((Nat.pow_le_pow_right (by positivity) bad).trans (Nat.le_of_dvd (by positivity) dv))))
  have h0 : stage t = true := by rcases two with rfl|rfl; exact cert.1; exact cert.2
  have h1 := List.all_eq_true.mp h0 a (List.mem_range.mpr ha₀)
  have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr hb₀)
  have h3 := List.all_eq_true.mp h2 h (List.mem_range.mpr hh₀)
  have r1 := ratio_last hq l
  have r2 := ratio_cons hp (by omega : p ≤ q) j r1
  have r3 := ratio_cons hs (by omega : s ≤ p) i r2
  have pos : 0 < mass a b t h := by unfold mass; positivity
  have w2 := advance pos df0 ts (by omega) hs hz (by simpa only [mul_assoc] using lt)
    (by simpa only [mul_assoc] using eq) r3 h3 hi₀
  have mp : 0 < mass a b t h*s^(i+1) := by positivity
  have w3 := advance mp df1 sp (by omega) hp hz (by simpa only [mul_assoc] using lt)
    (by simpa only [mul_assoc] using eq) r2 w2 hj₀
  rw [scan] at w3
  rcases Bool.or_eq_true_iff.mp w3 with bad|b
  · rcases Bool.or_eq_true_iff.mp bad with bad|bad
    · exact survives (by omega) pq lt eq ((show ∀ v ∈ gaps, 0 < v by decide) z hz) r1 (of_decide_eq_true bad)
    exact df2.not_ge (of_decide_eq_true bad)
  exact unblock (by positivity) lt eq hz b

private def allowed (z : ℕ) := z ≠ 2 ∧ z ≠ 7 ∧ z ≠ 11 ∧ z ≠ 22 ∧ z ≠ 35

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

private theorem seed585 : Scaled 585 := by
  exact start (k:=276) (n:=439) (last:=117) (L:=[1, 3, 5, 9, 13, 15, 39, 45, 65, 117])
    (D:=[195]) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)

private theorem seed30015 : Scaled 30015 := by
  exact start (k:=263) (n:=22512) (last:=87) (L:=[1, 3, 5, 9, 15, 23, 29, 45, 69, 87])
    (D:=[115, 145, 207, 261, 345, 435, 667, 1035, 1305, 2001, 3335, 6003, 10005]) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)

private theorem seed32085 : Scaled 32085 := by
  exact start (k:=271) (n:=24064) (last:=93) (L:=[1, 3, 5, 9, 15, 23, 31, 45, 69, 93])
    (D:=[115, 155, 207, 279, 345, 465, 713, 1035, 1395, 2139, 3565, 6417, 10695]) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)

private def reserved (m p : ℕ) : List ℕ :=
  if p=5 then [1,3,9,if m=585 then 13 else 23]
  else if p=13 then [1,3,5,9,15,45]
  else if p=23 then [1,3,5,9,15,m/1035,45]
  else [1,3,5,9,15,23,45]

private def pair (m p : ℕ) : Prop :=
  0 < p ∧ 31*p ≤ 3*m/4 ∧ (reserved m p).Nodup ∧
    (∀ d ∈ reserved m p, d ∣ m ∧ d < m ∧ ¬ p ∣ d) ∧
    (∀ r ∈ range p, ∃ j ∈ range 6, ∃ k ∈ range 6, j ≠ k ∧
      possible (reserved m p) (r+j*p) = true ∧ possible (reserved m p) (r+k*p) = true)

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
  obtain ⟨j,hj,k,hk,ne,aj,ak⟩ := sh r (mem_range.mpr (Nat.mod_lt z pp))
  have yl : 31 ≤ z/p := (Nat.le_div_iff_mul_le pp).mpr (by have := Nat.le_of_dvd np dv; omega)
  have yu : z/p ≤ n := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self z p).trans hi) pp
  have choose : ∃ v : ℕ, v < 6 ∧ allowed (z/p-v) ∧ possible (reserved m p) (r+v*p) = true := by
    have := mem_range.mp hj
    have := mem_range.mp hk
    by_cases avail : allowed (z/p-j)
    · exact ⟨j,mem_range.mp hj,avail,aj⟩
    · exact ⟨k,mem_range.mp hk,by unfold allowed at *; omega,ak⟩
  obtain ⟨v,vb,good,c⟩ := choose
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

private theorem base13 (a b : ℕ) : Scaled (9*5^(a+1)*13^(b+1)) := by
  have h1 := repeat_powers (m:=585) (p:=5) (by decide +kernel) (dvd_refl _) (by decide) seed585 a
  have h2 := repeat_powers (m:=585) (p:=13) (by decide +kernel) (dvd_mul_right 585 (5^a))
    (by positivity) h1 b
  rw [show 9*5^(a+1)*13^(b+1)=585*5^a*13^b by ring]
  exact h2

private theorem base23 {t : ℕ} (two : t=29 ∨ t=31) (a b h : ℕ) : Scaled (mass a b t h) := by
  rcases two with rfl|rfl
  · have h1 := repeat_powers (m:=30015) (p:=5) (by decide +kernel) (dvd_refl _) (by decide) seed30015 a
    have h2 := repeat_powers (m:=30015) (p:=23) (by decide +kernel) (dvd_mul_right 30015 (5^a))
      (by positivity) h1 b
    have h3 := repeat_powers (m:=30015) (p:=29) (by decide +kernel)
      (dvd_mul_of_dvd_left (dvd_mul_right 30015 (5^a)) (23^b)) (by positivity) h2 h
    rw [show mass a b 29 h = 30015*5^a*23^b*29^h by unfold mass; ring]
    exact h3
  · have h1 := repeat_powers (m:=32085) (p:=5) (by decide +kernel) (dvd_refl _) (by decide) seed32085 a
    have h2 := repeat_powers (m:=32085) (p:=23) (by decide +kernel) (dvd_mul_right 32085 (5^a))
      (by positivity) h1 b
    have h3 := repeat_powers (m:=32085) (p:=31) (by decide +kernel)
      (dvd_mul_of_dvd_left (dvd_mul_right 32085 (5^a)) (23^b)) (by positivity) h2 h
    rw [show mass a b 31 h = 32085*5^a*23^b*31^h by unfold mass; ring]
    exact h3

private theorem penultimate {a b t h s i p q : ℕ} (ht : t.Prime) (hs : s.Prime) (tl : 29 ≤ t)
    (sl : 31 ≤ s) (pq : p < q)
    (bd : mass a b t h*s^(i+1)*p*q < 10^21)
    (ab : 2*(mass a b t h*s^(i+1))*p < coeff a b t h*geom s (i+1)*p + 2*(mass a b t h*s^(i+1))*2) :
    4*(2*p+35) ≤ 3*(mass a b t h*s^(i+1)) := by
  by_cases big : 20000000 ≤ mass a b t h*s^(i+1)
  · have hu : p ≤ 7400000 := by
      by_contra! bad
      exact bd.not_ge (le_trans (by decide : 10^21 ≤ 20000000*7400000*7400000)
        (Nat.mul_le_mul (Nat.mul_le_mul big (by omega)) (by omega)))
    omega
  have ef : 5^a*23^b*t^h*s^i < 22 := by
    by_contra! bad
    apply big
    calc
      _ ≤ 1035*29*31*22 := by decide
      _ ≤ 1035*t*s*(5^a*23^b*t^h*s^i) := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ tl) sl) bad
      _ = _ := by unfold mass; ring
  have tp := ht.pos
  have ss := hs.pos
  have ap : a < 2 := by
    by_contra! bad
    exact ef.not_ge ((by decide : 22 ≤ 5^2).trans ((Nat.pow_le_pow_right (by decide) bad).trans
      (Nat.le_of_dvd (by positivity) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _))))
  have bz : b=0 := by
    by_contra bad
    exact ef.not_ge ((by decide : 22 ≤ 23^1).trans ((Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ b)).trans
      (Nat.le_of_dvd (by positivity) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _))))
  have th : h=0 := by
    by_contra bad
    exact ef.not_ge ((by omega : 22 ≤ t).trans ((first_power (i:=h-1) ht).trans
      (Nat.le_of_dvd (by positivity) (by rw [Nat.sub_add_cancel (by omega : 1 ≤ h)]; exact dvd_mul_of_dvd_left (dvd_mul_left ..) _))))
  have si : i=0 := by
    by_contra bad
    exact ef.not_ge ((by omega : 22 ≤ s).trans ((first_power (i:=i-1) hs).trans
      (Nat.le_of_dvd (by positivity) (by rw [Nat.sub_add_cancel (by omega : 1 ≤ i)]; exact dvd_mul_left ..))))
  subst b h i
  have rt := mul_bound (mul_bound (mul_bound (mul_bound (by decide : 13*9 ≤ 9*13)
    (show geom 5 (a+1)*25 ≤ 5^(a+1)*31 by interval_cases a <;> decide))
    (by decide : geom 23 (0+1)*23 ≤ 23^(0+1)*24))
    (show geom t (0+1)*29 ≤ t^(0+1)*30 by simp [geom]; omega))
    (show geom s (0+1)*31 ≤ s^(0+1)*32 by simp [geom]; omega)
  have lo := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 9)
    (first_power (i:=a) (by decide : Nat.Prime 5))) (le_refl (23^(0+1))))
    (tl.trans (first_power (i:=0) ht))) (sl.trans (first_power (i:=0) hs))
  have wide : coeff a 0 t 0*geom s (0+1)+13 ≤ 2*(mass a 0 t 0*s^(0+1)) := by
    unfold coeff mass; omega
  exact gap_of_short (by decide) (le_trans (by decide) lo) wide ab

private theorem final_alt {a b t h s i p j q l : ℕ} (ht : t.Prime) (hs : s.Prime) (hp : p.Prime)
    (hq : q.Prime) (tl : 29 ≤ t) (sl : 31 ≤ s) (pl : 37 ≤ p)
    (bound : mass a b t h*s^(i+1)*p^(j+1)*q^(l+1) < 10^21)
    (df : coeff a b t h*geom s (i+1)*geom p (j+1) < 2*(mass a b t h*s^(i+1)*p^(j+1))) :
    4*(2*q+35) ≤ 3*(mass a b t h*s^(i+1)*p^(j+1)) ∨
    (30000000 ≤ mass a b t h*s^(i+1)*p^(j+1) ∧ l=0 ∧
      coeff a b t h*geom s (i+1)*geom p (j+1)+2 ≤ 2*(mass a b t h*s^(i+1)*p^(j+1))) := by
  let A := mass a b t h*s^(i+1)*p^(j+1)
  have lo : 30000000 ≤ A := by
    exact le_trans (by decide : 30000000 ≤ 9*5*23*29*31*37)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 9 (first_power (by decide : Nat.Prime 5)))
          (first_power (by decide : Nat.Prime 23))) (tl.trans (first_power ht)))
          (sl.trans (first_power hs))) (pl.trans (first_power hp)))
  by_cases ok : 4*(2*q+35) ≤ 3*A
  · exact .inl ok
  have ql : 10000000 ≤ q := by omega
  have j₀ : l=0 := by
    by_contra n
    exact bound.not_ge (le_trans (by decide : 10^21 ≤ 30000000*10000000^2)
      (Nat.mul_le_mul lo ((Nat.pow_le_pow_left ql 2).trans
        (Nat.pow_le_pow_right hq.pos (by omega)))))
  have au : A < 100000000000 := by
    by_contra! bad
    have ql' : 10000000000 ≤ q := by omega
    exact bound.not_ge (le_trans (by decide : 10^21 ≤ 100000000000*10000000000)
      (Nat.mul_le_mul bad (ql'.trans (first_power hq))))
  have one : h=0 ∨ i=0 ∨ j=0 := by
    by_contra! bad
    apply au.not_ge
    refine le_trans (by decide : 100000000000 ≤ 9*5*23*29^2*31^2*37^2) ?_
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left 9 (first_power (by decide : Nat.Prime 5)))
        (first_power (by decide : Nat.Prime 23)))
      ((Nat.pow_le_pow_left tl 2).trans (Nat.pow_le_pow_right ht.pos (by omega))))
      ((Nat.pow_le_pow_left sl 2).trans (Nat.pow_le_pow_right hs.pos (by omega))))
      ((Nat.pow_le_pow_left pl 2).trans (Nat.pow_le_pow_right hp.pos (by omega)))
  have g2 : ∀ v : ℕ, Nat.Prime v → 2 < v → 2 ∣ geom v (0+1) := by
    intro v hv h
    obtain ⟨k,rfl⟩ := hv.odd_of_ne_two (by omega)
    simp [geom]; omega
  have gd : 2 ∣ coeff a b t h*geom s (i+1)*geom p (j+1) := by
    rcases one with rfl|rfl|rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (g2 t ht (by omega)) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (g2 s hs (by omega)) _) _
    · exact dvd_mul_of_dvd_right (g2 p hp (by omega)) _
  exact .inr ⟨lo,j₀,by omega⟩

private theorem sigma_lt {n d : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : ∑ x ∈ d.divisors, x < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd,lt⟩)
  unfold Nat.Deficient at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega

-- Compare the two proper divisors obtained by reducing the last exponent.
private theorem upper {u q j z : ℕ} (hu : 0 < u) (hq : q.Prime) (hc : u.Coprime q)
    (hd : ∀ x ∈ (u*q^(j+1)).properDivisors, x.Deficient)
    (hz : ∑ i ∈ (u*q^(j+1)).divisors, i = 2*(u*q^(j+1)) + z) : z ≤ 2*u*q^j := by
  have lt := lt_mul_of_one_lt_right hu (one_lt_pow₀ hq.one_lt (by omega : j+1 ≠ 0))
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

private theorem final_step {m q l z : ℕ} (low : 585 ≤ m) (ql : 3 ≤ q) (hq : q.Prime) (cop : m.Coprime q)
    (sc : Scaled m) (hd : ∀ x ∈ (m*q^(l+1)).properDivisors, x.Deficient)
    (hz : ∑ x ∈ (m*q^(l+1)).divisors, x = 2*(m*q^(l+1))+z)
    (alt : 4*(2*q+35) ≤ 3*m ∨ (30000000 ≤ m ∧ l = 0 ∧
      (∑ x ∈ m.divisors, x)+2 ≤ 2*m)) (ok : allowed z) :
    ∃ T ⊆ (m*q^(l+1)).properDivisors, ∑ x ∈ T, x = z := by
  obtain ⟨n,le,cov⟩ := sc
  by_cases gap : 4*(2*q+35) ≤ 3*m
  · have h := lift cov hq cop (by omega) (l+1)
    refine h z ((upper (by omega) hq cop hd hz).trans ?_) ok
    rw [pow_succ', ← mul_assoc]
    exact Nat.mul_le_mul_right _ (le_trans (by omega : 2*m ≤ n*3)
      (Nat.mul_le_mul_left _ (by omega)))
  obtain ⟨big,rfl,defic⟩ := alt.resolve_left gap
  rw [Nat.zero_add,pow_one] at hz ⊢
  have qsum : (∑ x ∈ q.divisors, x) = 1+q := by simpa [geom] using geom_eq hq 1
  rw [cop.sum_divisors_mul,qsum,mul_add,mul_one] at hz
  have sub : m.properDivisors ⊆ (m*q).properDivisors := by
    intro d hd
    obtain ⟨a,b⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨a.trans (dvd_mul_right ..),
      b.trans_le (Nat.le_mul_of_pos_right _ hq.pos)⟩
  by_cases small : z ≤ n
  · obtain ⟨T,hT,eT⟩ := cov z small ok
    exact ⟨T,hT.trans sub,eT⟩
  have gd := Nat.mul_le_mul_right q defic
  rw [add_mul,mul_assoc 2] at gd
  have qlo : q+35 < z := by omega
  have rep : ∃ U ⊆ m.properDivisors, ∑ x ∈ U, x = z-q := by
    by_cases h : z-q ≤ n
    · exact cov _ h (large (by omega))
    let w := ∑ x ∈ m.properDivisors, x
    have wh : ∑ x ∈ m.divisors, x = w+m := Nat.sum_divisors_eq_sum_properDivisors_add_self
    obtain ⟨U,hU,eU⟩ := cov (w-(z-q)) (by omega) (large (by omega))
    refine ⟨m.properDivisors \ U, sdiff_subset,?_⟩
    have hh := sum_sdiff (f := fun x => x) hU
    change (∑ x ∈ m.properDivisors \ U, x) + ∑ x ∈ U, x = w at hh
    omega
  obtain ⟨U,hU,eU⟩ := rep
  have un : q ∉ U := fun h => hq.coprime_iff_not_dvd.mp cop.symm
    (Nat.mem_properDivisors.mp (hU h)).1
  refine ⟨insert q U, insert_subset ?_ (hU.trans sub),?_⟩
  · exact Nat.mem_properDivisors.mpr ⟨dvd_mul_left ..,lt_mul_of_one_lt_left hq.pos (by omega)⟩
  · rw [sum_insert un,eU]; omega

private theorem second13 {a b t h s p q : ℕ} (ht : t.Prime) (tl : 15 ≤ t) (sp : s < p) (pq : p < q)
    (bound : 9*5^(a+1)*13^(b+1)*t^(h+1)*s*p*q < 10^21)
    (df : 13*geom 5 (a+1)*geom 13 (b+1)*geom t (h+1) < 2*(9*5^(a+1)*13^(b+1)*t^(h+1)))
    (ab : 2*(9*5^(a+1)*13^(b+1)*t^(h+1))*s <
        13*geom 5 (a+1)*geom 13 (b+1)*geom t (h+1)*s+2*(9*5^(a+1)*13^(b+1)*t^(h+1))*3) :
    4*(2*s+35) ≤ 3*(9*5^(a+1)*13^(b+1)*t^(h+1)) := by
  by_cases both : a ≠ 0 ∧ b ≠ 0
  · have big : 570375 ≤ 9*5^(a+1)*13^(b+1)*t^(h+1) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9
        (Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 2 ≤ a+1)))
        (Nat.pow_le_pow_right (by decide : 0 < 13) (by omega : 2 ≤ b+1)))
        (tl.trans (first_power ht))
    have lim : s ≤ 200000 := by
      by_contra! bad
      exact bound.not_ge (le_trans (by decide : 10^21 ≤ 570375*200000*200000*200000)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul big (by omega)) (by omega)) (by omega)))
    omega
  have dg : 26 ∣ 13*geom 5 (a+1)*geom 13 (b+1)*geom t (h+1) := by
    rcases (by omega : a=0 ∨ b=0) with rfl|rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
    · rw [mul_right_comm 13]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
  have dv : 26 ∣ 2*(9*5^(a+1)*13^(b+1)*t^(h+1)) :=
    mul_dvd_mul (dvd_refl 2) (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero b)) _) _)
  have lo : 585 ≤ 9*5^(a+1)*13^(b+1)*t^(h+1) := by
    exact Nat.le_of_dvd (by have := ht.pos; positivity) ⟨5^a*13^b*t^(h+1),by ring⟩
  apply gap_of_diff (by decide) lo _ ab
  omega

set_option maxHeartbeats 2000000 in
private theorem leading13 {a b h i j l t s p q : ℕ} (ht : t.Prime) (tl : 15 ≤ t)
    (hs : s.Prime) (ts : t+2 ≤ s) (hp : p.Prime) (sp : s+2 ≤ p)
    (hq : q.Prime) (pq : p+2 ≤ q)
    (lt : 9*5^(a+1)*13^(b+1)*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1) < 10^21)
    (hw : (9*5^(a+1)*13^(b+1)*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1)).Weird)
    (hd : ∀ d ∈ (9*5^(a+1)*13^(b+1)*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1)).properDivisors, d.Deficient) : False := by
  let m := 9*5^(a+1)*13^(b+1)
  let n := m*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1)
  have cop : ∀ v, Nat.Prime v → 13 < v → m.Coprime v := by
    intro v hv v0
    refine coprime_step (by decide : Nat.Prime 13) hv v0 ?_ _
    refine coprime_step (by decide : Nat.Prime 5) hv (by omega) ?_ _
    exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
      (fun h => (by omega : 3<v).ne ((Nat.prime_dvd_prime_iff_eq (by decide) hv).mp h))).pow_left 2
  have ct := cop t ht (by omega)
  have cs := coprime_step ht hs (by omega) (cop s hs (by omega)) (h+1)
  have cp := coprime_step hs hp (by omega) (coprime_step ht hp (by omega)
    (cop p hp (by omega)) (h+1)) (i+1)
  have cq := coprime_step hp hq (by omega) (coprime_step hs hq (by omega) (coprime_step ht hq
    (by omega) (cop q hq (by omega)) (h+1)) (i+1)) (j+1)
  have v := (by decide : Nat.Coprime 9 13).mul_left
    ((by decide : Nat.Coprime 5 13).pow_left (a+1))
  have f0 : ∑ x ∈ m.divisors, x = 13*geom 5 (a+1)*geom 13 (b+1) := by
    unfold m
    rw [(v.pow_right _).sum_divisors_mul,((by decide : Nat.Coprime 9 5).pow_right _).sum_divisors_mul,
      geom_eq (by decide : Nat.Prime 5),geom_eq (by decide : Nat.Prime 13),
      show (∑ x ∈ Nat.divisors 9, x) = 13 by exact geom_eq (by decide : Nat.Prime 3) 2]
  have f1 : ∑ x ∈ (m*t^(h+1)).divisors, x = 13*geom 5 (a+1)*geom 13 (b+1)*geom t (h+1) := by
    rw [(ct.pow_right _).sum_divisors_mul,f0,geom_eq ht]
  have f2 : ∑ x ∈ (m*t^(h+1)*s^(i+1)).divisors, x = 13*geom 5 (a+1)*geom 13 (b+1)*geom t (h+1)*geom s (i+1) := by
    rw [(cs.pow_right _).sum_divisors_mul,f1,geom_eq hs]
  have f3 : ∑ x ∈ (m*t^(h+1)*s^(i+1)*p^(j+1)).divisors, x = 13*geom 5 (a+1)*geom 13 (b+1)*geom t (h+1)*geom s (i+1)*geom p (j+1) := by
    rw [(cp.pow_right _).sum_divisors_mul,f2,geom_eq hp]
  have f4 : ∑ x ∈ (m*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1)).divisors, x = 13*geom 5 (a+1)*geom 13 (b+1)*geom t (h+1)*geom s (i+1)*geom p (j+1)*geom q (l+1) := by
    rw [(cq.pow_right _).sum_divisors_mul,f3,geom_eq hq]
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n+z+1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n+(z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have eq := excess
  rw [show n = m*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1) from rfl,f4] at eq
  have r1 := ratio_last hq l
  have r2 := ratio_cons hp (by omega : p ≤ q) j r1
  have r3 := ratio_cons hs (by omega : s ≤ p) i r2
  have r4 := ratio_cons ht (by omega : t ≤ s) h r3
  have mt : 0 < m := by unfold m; positivity
  have tp := ht.pos
  have ss := hs.pos
  have pp := hp.pos
  have qp := hq.pos
  have mp : 585 ≤ m := by
    unfold m
    exact le_trans (by decide : 585 ≤ 9*5*13) (Nat.mul_le_mul (Nat.mul_le_mul_left 9
      (first_power (i:=a) (by decide : Nat.Prime 5))) (first_power (i:=b) (by decide : Nat.Prime 13)))
  have df0 : 13*geom 5 (a+1)*geom 13 (b+1) < 2*(m) := by
    rw [← f0]
    apply sigma_lt hd
    · exact ⟨t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1),by unfold m; ring⟩
    · have hh : 1 < t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1) := by
        exact lt_of_lt_of_le (one_lt_pow₀ ht.one_lt (by omega : h+1 ≠ 0)) (Nat.le_of_dvd (by positivity)
            ⟨s^(i+1)*p^(j+1)*q^(l+1),by ring⟩)
      have H := lt_mul_of_one_lt_right (by positivity : 0 < m) hh
      simpa only [m,mul_assoc] using H
  have ab0 := tail_bound (m:=m) (g:=13*geom 5 (a+1)*geom 13 (b+1)) (z:=z+1)
    (by omega : 2 ≤ t) r4 (by simpa only [m,mul_assoc] using lt)
    (by simpa only [mul_assoc] using eq) (Nat.succ_pos z)
  have ml1 := (show 585 ≤ m from mp).trans
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < t^(h+1)))
  have df1 : 13*geom 5 (a+1)*geom 13 (b+1)*geom t (h+1) < 2*(m*t^(h+1)) := by
    rw [← f1]
    apply sigma_lt hd
    · exact ⟨s^(i+1)*p^(j+1)*q^(l+1),by unfold m; ring⟩
    · have hh : 1 < s^(i+1)*p^(j+1)*q^(l+1) := by
        exact lt_of_lt_of_le (one_lt_pow₀ hs.one_lt (by omega : i+1 ≠ 0)) (Nat.le_of_dvd (by positivity)
            ⟨p^(j+1)*q^(l+1),by ring⟩)
      have H := lt_mul_of_one_lt_right (by positivity : 0 < m*t^(h+1)) hh
      simpa only [m,mul_assoc] using H
  have ab1 := tail_bound (m:=m*t^(h+1)) (g:=13*geom 5 (a+1)*geom 13 (b+1)*geom t (h+1)) (z:=z+1)
    (by omega : 2 ≤ s) r3 (by simpa only [m,mul_assoc] using lt)
    (by simpa only [mul_assoc] using eq) (Nat.succ_pos z)
  have ml2 := (show 585 ≤ m*t^(h+1) from ml1).trans
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < s^(i+1)))
  have df2 : 13*geom 5 (a+1)*geom 13 (b+1)*geom t (h+1)*geom s (i+1) < 2*(m*t^(h+1)*s^(i+1)) := by
    rw [← f2]
    apply sigma_lt hd
    · exact ⟨p^(j+1)*q^(l+1),by unfold m; ring⟩
    · have hh : 1 < p^(j+1)*q^(l+1) := by
        exact lt_of_lt_of_le (one_lt_pow₀ hp.one_lt (by omega : j+1 ≠ 0)) (Nat.le_of_dvd (by positivity)
            ⟨q^(l+1),by ring⟩)
      have H := lt_mul_of_one_lt_right (by positivity : 0 < m*t^(h+1)*s^(i+1)) hh
      simpa only [m,mul_assoc] using H
  have ab2 := tail_bound (m:=m*t^(h+1)*s^(i+1)) (g:=13*geom 5 (a+1)*geom 13 (b+1)*geom t (h+1)*geom s (i+1)) (z:=z+1)
    (by omega : 2 ≤ p) r2 (by simpa only [m,mul_assoc] using lt)
    (by simpa only [mul_assoc] using eq) (Nat.succ_pos z)
  have ml3 := (show 585 ≤ m*t^(h+1)*s^(i+1) from ml2).trans
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < p^(j+1)))
  have df3 : 13*geom 5 (a+1)*geom 13 (b+1)*geom t (h+1)*geom s (i+1)*geom p (j+1) < 2*(m*t^(h+1)*s^(i+1)*p^(j+1)) := by
    rw [← f3]
    apply sigma_lt hd
    · exact ⟨q^(l+1),by unfold m; ring⟩
    · have hh : 1 < q^(l+1) := by
        exact lt_of_lt_of_le (one_lt_pow₀ hq.one_lt (by omega : l+1 ≠ 0)) le_rfl
      have H := lt_mul_of_one_lt_right (by positivity : 0 < m*t^(h+1)*s^(i+1)*p^(j+1)) hh
      simpa only [m,mul_assoc] using H
  have ab3 := tail_bound (m:=m*t^(h+1)*s^(i+1)*p^(j+1)) (g:=13*geom 5 (a+1)*geom 13 (b+1)*geom t (h+1)*geom s (i+1)*geom p (j+1)) (z:=z+1)
    (by omega : 2 ≤ q) r1 (by simpa only [m,mul_assoc] using lt)
    (by simpa only [mul_assoc] using eq) (Nat.succ_pos z)
  have dv0 : 13 ∣ m := dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero b)) _
  have dg0 : 13 ∣ 13*geom 5 (a+1)*geom 13 (b+1) := dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have up := mul_bound (mul_bound (by decide : 13*9 ≤ 9*13)
    (geom_le (le_refl 5) (by decide) (a+1))) (geom_le (le_refl 13) (by decide) (b+1))
  have wide : 13*geom 5 (a+1)*geom 13 (b+1)+26 ≤ 2*m := by unfold m at mp ⊢; omega
  have gap0 := gap_of_diff (by decide) mp wide ab0
  have dv1 := dvd_mul_of_dvd_left dv0 (t^(h+1))
  have dg1 := dvd_mul_of_dvd_left dg0 (geom t (h+1))
  have gap1 := second13 (a:=a) (b:=b) (h:=h) ht tl (by omega : s < p) (by omega : p < q)
    (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (first_power hs))
      (first_power hp)) (first_power hq)) lt) df1 ab1
  have dv2 := dvd_mul_of_dvd_left dv1 (s^(i+1))
  have dg2 := dvd_mul_of_dvd_left dg1 (geom s (i+1))
  have gap2 := gap_of_short (by decide) ml2 (diff df2 dv2 dg2) ab2
  have dv3 := dvd_mul_of_dvd_left dv2 (p^(j+1))
  have dg3 := dvd_mul_of_dvd_left dg2 (geom p (j+1))
  have gap3 := gap_of_short (by decide) ml3 (diff df3 dv3 dg3) ab3
  have dv4 := dvd_mul_of_dvd_left dv3 (q^(l+1))
  have dg4 := dvd_mul_of_dvd_left dg3 (geom q (l+1))
  have ct1 := extend (base13 a b) ht ct gap0 (h+1)
  have cs1 := extend ct1 hs cs gap1 (i+1)
  have cp1 := extend cs1 hp cp gap2 (j+1)
  have ok : allowed (z+1) := by
    rw [eq] at dg4
    have d := (Nat.dvd_add_right (dvd_mul_of_dvd_right dv4 2)).mp dg4
    unfold allowed; omega
  obtain ⟨T,hT,eT⟩ := final_step ml3 (by omega) hq cq cp1 hd excess (.inl gap3) ok
  apply hw.2
  refine ⟨hw.pos,n.properDivisors \ T, sdiff_subset, ?_⟩
  have hh := sum_sdiff (f := fun x => x) hT
  change ∑ x ∈ n.properDivisors \ T, x = n
  change (∑ x ∈ n.properDivisors \ T, x) + ∑ x ∈ T, x = ∑ x ∈ n.properDivisors, x at hh
  omega

set_option maxHeartbeats 2000000 in
private theorem leading23 {a b h i j l t s p q : ℕ} (ht : t.Prime) (tl : 25 ≤ t)
    (hs : s.Prime) (ts : t+2 ≤ s) (hp : p.Prime) (sp : s+2 ≤ p)
    (hq : q.Prime) (pq : p+2 ≤ q)
    (cut : 33 ≤ t → a=0)
    (lt : 9*5^(a+1)*23^(b+1)*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1) < 10^21)
    (hw : (9*5^(a+1)*23^(b+1)*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1)).Weird)
    (hd : ∀ d ∈ (9*5^(a+1)*23^(b+1)*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1)).properDivisors, d.Deficient) : False := by
  let m := 9*5^(a+1)*23^(b+1)
  let n := m*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1)
  have cop : ∀ v, Nat.Prime v → 23 < v → m.Coprime v := by
    intro v hv v0
    refine coprime_step (by decide : Nat.Prime 23) hv v0 ?_ _
    refine coprime_step (by decide : Nat.Prime 5) hv (by omega) ?_ _
    exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
      (fun h => (by omega : 3<v).ne ((Nat.prime_dvd_prime_iff_eq (by decide) hv).mp h))).pow_left 2
  have ct := cop t ht (by omega)
  have cs := coprime_step ht hs (by omega) (cop s hs (by omega)) (h+1)
  have cp := coprime_step hs hp (by omega) (coprime_step ht hp (by omega)
    (cop p hp (by omega)) (h+1)) (i+1)
  have cq := coprime_step hp hq (by omega) (coprime_step hs hq (by omega) (coprime_step ht hq
    (by omega) (cop q hq (by omega)) (h+1)) (i+1)) (j+1)
  have v := (by decide : Nat.Coprime 9 23).mul_left
    ((by decide : Nat.Coprime 5 23).pow_left (a+1))
  have f0 : ∑ x ∈ m.divisors, x = 13*geom 5 (a+1)*geom 23 (b+1) := by
    unfold m
    rw [(v.pow_right _).sum_divisors_mul,((by decide : Nat.Coprime 9 5).pow_right _).sum_divisors_mul,
      geom_eq (by decide : Nat.Prime 5),geom_eq (by decide : Nat.Prime 23),
      show (∑ x ∈ Nat.divisors 9, x) = 13 by exact geom_eq (by decide : Nat.Prime 3) 2]
  have f1 : ∑ x ∈ (m*t^(h+1)).divisors, x = 13*geom 5 (a+1)*geom 23 (b+1)*geom t (h+1) := by
    rw [(ct.pow_right _).sum_divisors_mul,f0,geom_eq ht]
  have f2 : ∑ x ∈ (m*t^(h+1)*s^(i+1)).divisors, x = 13*geom 5 (a+1)*geom 23 (b+1)*geom t (h+1)*geom s (i+1) := by
    rw [(cs.pow_right _).sum_divisors_mul,f1,geom_eq hs]
  have f3 : ∑ x ∈ (m*t^(h+1)*s^(i+1)*p^(j+1)).divisors, x = 13*geom 5 (a+1)*geom 23 (b+1)*geom t (h+1)*geom s (i+1)*geom p (j+1) := by
    rw [(cp.pow_right _).sum_divisors_mul,f2,geom_eq hp]
  have f4 : ∑ x ∈ (m*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1)).divisors, x = 13*geom 5 (a+1)*geom 23 (b+1)*geom t (h+1)*geom s (i+1)*geom p (j+1)*geom q (l+1) := by
    rw [(cq.pow_right _).sum_divisors_mul,f3,geom_eq hq]
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n+z+1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n+(z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have eq := excess
  rw [show n = m*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1) from rfl,f4] at eq
  have r1 := ratio_last hq l
  have r2 := ratio_cons hp (by omega : p ≤ q) j r1
  have r3 := ratio_cons hs (by omega : s ≤ p) i r2
  have small : t < 37 := by
    by_contra! w
    have sl : 41 ≤ s := by
      by_contra! bad
      exact (show ∀ v ∈ Ico 39 41, ¬ Nat.Prime v by decide) s (mem_Ico.mpr ⟨by omega,bad⟩) hs
    have pl : 43 ≤ p := by omega
    have ql : 47 ≤ q := by
      by_contra! bad
      exact (show ∀ v ∈ Ico 45 47, ¬ Nat.Prime v by decide) q (mem_Ico.mpr ⟨by omega,bad⟩) hq
    have ub := mul_bound (mul_bound (mul_bound (mul_bound (mul_bound (mul_bound
      (by decide : 13*9 ≤ 9*13) (by rw [cut (by omega)]; decide : geom 5 (a+1)*5 ≤ 5^(a+1)*6))
      (geom_le (le_refl 23) (by decide) (b+1))) (geom_le w (by decide) (h+1)))
      (geom_le sl (by decide) (i+1))) (geom_le pl (by decide) (j+1))) (geom_le ql (by decide) (l+1))
    unfold m at eq
    omega
  have two := (show ∀ v ∈ Ico 25 37, Nat.Prime v → v=29 ∨ v=31 by decide) t (mem_Ico.mpr ⟨tl,small⟩) ht
  have lo : 29 ≤ t := by omega
  have sl : 31 ≤ s := by omega
  have pl : 37 ≤ p := by
    by_contra! w
    exact (show ∀ v ∈ Ico 33 37, ¬Nat.Prime v by decide) p (mem_Ico.mpr ⟨by omega,w⟩) hp
  have mt : 0 < m := by unfold m; positivity
  have tp := ht.pos
  have ss := hs.pos
  have pp := hp.pos
  have qp := hq.pos
  have mp : 585 ≤ m := by
    unfold m
    exact le_trans (by decide : 585 ≤ 9*5*23) (Nat.mul_le_mul (Nat.mul_le_mul_left 9
      (first_power (i:=a) (by decide : Nat.Prime 5))) (first_power (i:=b) (by decide : Nat.Prime 23)))
  have ml1 := (show 585 ≤ m from mp).trans
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < t^(h+1)))
  have df1 : 13*geom 5 (a+1)*geom 23 (b+1)*geom t (h+1) < 2*(m*t^(h+1)) := by
    rw [← f1]
    apply sigma_lt hd
    · exact ⟨s^(i+1)*p^(j+1)*q^(l+1),by unfold m; ring⟩
    · have hh : 1 < s^(i+1)*p^(j+1)*q^(l+1) := by
        exact lt_of_lt_of_le (one_lt_pow₀ hs.one_lt (by omega : i+1 ≠ 0)) (Nat.le_of_dvd (by positivity)
            ⟨p^(j+1)*q^(l+1),by ring⟩)
      have H := lt_mul_of_one_lt_right (by positivity : 0 < m*t^(h+1)) hh
      simpa only [m,mul_assoc] using H
  have ab1 := tail_bound (m:=m*t^(h+1)) (g:=13*geom 5 (a+1)*geom 23 (b+1)*geom t (h+1)) (z:=z+1)
    (by omega : 2 ≤ s) r3 (by simpa only [m,mul_assoc] using lt)
    (by simpa only [mul_assoc] using eq) (Nat.succ_pos z)
  have ml2 := (show 585 ≤ m*t^(h+1) from ml1).trans
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < s^(i+1)))
  have df2 : 13*geom 5 (a+1)*geom 23 (b+1)*geom t (h+1)*geom s (i+1) < 2*(m*t^(h+1)*s^(i+1)) := by
    rw [← f2]
    apply sigma_lt hd
    · exact ⟨p^(j+1)*q^(l+1),by unfold m; ring⟩
    · have hh : 1 < p^(j+1)*q^(l+1) := by
        exact lt_of_lt_of_le (one_lt_pow₀ hp.one_lt (by omega : j+1 ≠ 0)) (Nat.le_of_dvd (by positivity)
            ⟨q^(l+1),by ring⟩)
      have H := lt_mul_of_one_lt_right (by positivity : 0 < m*t^(h+1)*s^(i+1)) hh
      simpa only [m,mul_assoc] using H
  have ab2 := tail_bound (m:=m*t^(h+1)*s^(i+1)) (g:=13*geom 5 (a+1)*geom 23 (b+1)*geom t (h+1)*geom s (i+1)) (z:=z+1)
    (by omega : 2 ≤ p) r2 (by simpa only [m,mul_assoc] using lt)
    (by simpa only [mul_assoc] using eq) (Nat.succ_pos z)
  have ml3 := (show 585 ≤ m*t^(h+1)*s^(i+1) from ml2).trans
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < p^(j+1)))
  have df3 : 13*geom 5 (a+1)*geom 23 (b+1)*geom t (h+1)*geom s (i+1)*geom p (j+1) < 2*(m*t^(h+1)*s^(i+1)*p^(j+1)) := by
    rw [← f3]
    apply sigma_lt hd
    · exact ⟨q^(l+1),by unfold m; ring⟩
    · have hh : 1 < q^(l+1) := by
        exact lt_of_lt_of_le (one_lt_pow₀ hq.one_lt (by omega : l+1 ≠ 0)) le_rfl
      have H := lt_mul_of_one_lt_right (by positivity : 0 < m*t^(h+1)*s^(i+1)*p^(j+1)) hh
      simpa only [m,mul_assoc] using H
  have ub := mul_bound (mul_bound (mul_bound (by decide : 13*9 ≤ 9*13)
    (geom_le (le_refl 5) (by decide) (a+1))) (geom_le (le_refl 23) (by decide) (b+1)))
    (geom_le lo (by decide) (h+1))
  have wide : coeff a b t h + 26 ≤ 2*(m*t^(h+1)) := by
    unfold coeff; unfold m at ml1 ⊢; omega
  have gap1 := gap_of_diff (by decide) ml1 wide ab1
  have gap2 := penultimate (a:=a) (b:=b) (h:=h) (i:=i) ht hs lo sl (by omega : p<q)
    (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ (first_power hp)) (first_power hq)) lt) ab2
  have alt := final_alt (a:=a) (b:=b) (h:=h) (i:=i) (j:=j) (l:=l) ht hs hp hq lo sl pl lt df3
  have cs1 := extend (base23 two a b h) hs cs gap1 (i+1)
  have cp1 := extend cs1 hp cp gap2 (j+1)
  have ok : allowed (z+1) := by
    by_contra bad
    exact tiny (a:=a) (b:=b) (h:=h) (i:=i) (j:=j) (l:=l)
      ht two hs ts hp sp hq pq (z:=z+1)
      (by simp only [gaps,List.mem_cons,List.not_mem_nil]; unfold allowed at bad; omega)
      df1 df2 df3 lt eq
  have final := final_step ml3 (by omega) hq cq cp1 hd excess
  obtain ⟨T,hT,eT⟩ := final (by rw [f3]; exact alt) ok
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

end OMA.Weird95Five

open OMA.Weird95Five

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H2_R1_H1_R1.H1 := by
  change (closes [(3,2,true),(5,1,false),(17,1,false)] 19 4 ∧
    closes [(3,2,true),(5,1,false),(19,1,false)] 21 4 ∧
    closes [(3,2,true),(5,1,false)] 25 5 ∧
    closes [(3,2,true),(5,2,false),(23,1,false)] 33 4) →
    closes [(3,2,true),(5,1,false)] 13 5
  rintro ⟨c17,c19,c25,c33⟩ xs ys ⟨hx,hy,hlen⟩
  obtain ⟨⟨u,b⟩,ys,rfl,len₂⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨t,h⟩,ys,rfl,len₁⟩ := List.length_eq_succ_iff.mp len₂
  obtain ⟨⟨s,i⟩,ys,rfl,len⟩ := List.length_eq_succ_iff.mp len₁
  obtain ⟨⟨p,j⟩,⟨q,l⟩,rfl⟩ := List.length_eq_two.mp len
  simp only [after,List.foldr_cons,List.foldr_nil] at hy
  obtain ⟨ul,u2,hu,ou,hb,tl,t2,ht,ot,hh,ts,s2,hs,os,hi,sp,p2,hp,op,hj,pq,q2,hq,oq,hl,_⟩ := hy
  obtain ⟨_,rfl,hx₁⟩ := fixed_slot hx
  obtain ⟨a,_,rfl,hx₂⟩ := free_slot hx₁
  obtain rfl := List.forall₂_nil_left_iff.mp hx₂
  have tail : ∀ z, z ≤ t → after [(t,h),(s,i),(p,j),(q,l)] z := by
    intro z hz
    exact ⟨hz,t2,ht,ot,hh,ts,s2,hs,os,hi,sp,p2,hp,op,hj,pq,q2,hq,oq,hl,trivial⟩
  by_cases wide : 25 ≤ u
  · exact c25 [(3,2),(5,a+1)] [(u,b),(t,h),(s,i),(p,j),(q,l)]
      ⟨hx,⟨wide,u2,hu,ou,hb,tail _ tl⟩,rfl⟩
  have cases := (show ∀ x ∈ Finset.Ico 13 25, Nat.Prime x → x=13 ∨ x=17 ∨ x=19 ∨ x=23 by decide)
    u (Finset.mem_Ico.mpr ⟨ul,by omega⟩) hu
  by_cases h17 : u=17
  · subst u
    refine c17 [(3,2),(5,a+1),(17,b)] _ ⟨?_,tail _ tl,rfl⟩
    refine .cons ?_ (.cons ?_ (.cons ?_ .nil))
    all_goals norm_num [Fits] <;> omega
  by_cases h19 : u=19
  · subst u
    refine c19 [(3,2),(5,a+1),(19,b)] _ ⟨?_,tail _ tl,rfl⟩
    refine .cons ?_ (.cons ?_ (.cons ?_ .nil))
    all_goals norm_num [Fits] <;> omega
  by_cases h33 : u=23 ∧ 33 ≤ t ∧ 0 < a
  · obtain ⟨rfl,le,_⟩ := h33
    refine c33 [(3,2),(5,a+1),(23,b)] _ ⟨?_,tail _ le,rfl⟩
    refine .cons ?_ (.cons ?_ (.cons ?_ .nil))
    all_goals norm_num [Fits] <;> omega
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  unfold excludes
  intro _
  dsimp only
  intro lt hw hd
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← mul_assoc] at lt hw hd
  rcases (by omega : u=13 ∨ u=23) with rfl|rfl
  · exact leading13 (a:=a) (b:=b) (h:=h) (i:=i) (j:=j) (l:=l) ht tl hs ts hp sp hq pq lt hw hd
  · exact leading23 (a:=a) (b:=b) (h:=h) (i:=i) (j:=j) (l:=l) ht tl hs ts hp sp hq pq
      (by omega) lt hw hd
