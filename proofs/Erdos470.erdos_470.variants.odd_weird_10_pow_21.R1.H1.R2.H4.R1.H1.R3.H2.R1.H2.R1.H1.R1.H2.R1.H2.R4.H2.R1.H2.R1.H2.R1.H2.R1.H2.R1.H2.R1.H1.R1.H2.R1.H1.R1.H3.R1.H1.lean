import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1

/- Sort the prime factors and apply three cutoffs. The remaining fifth
prime u is either 29, 31, or 37. In the last case 43 comes next.
The divisors of 3·5²·13·23·u cover the initial interval up to three
quarters of the prefix with six allowed gaps, and this coverage lifts
through every further prime power.

The divisor sum is a multiple of four, leaving only excesses 2 and 10.
At u = 29 or 31, congruences modulo the divisor sum of the prefix
already exclude all possibilities. For 37,43 use Euler bounds and
modular multipliers with up to two further prime powers. -/

namespace OMA.Weird1323Root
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

private def gaps := [2,10]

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

private def cap (k : ℕ) := if k=0 then 505 else 246

private def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,t,m,g => decide (prune 2 t m g) || decide (2*m ≤ g) || blocked m g
  | k+1,t,m,g => decide (prune (k+3) t m g) || decide (2*m ≤ g) || blocked m g ||
    (decide (prune (k+3) (cap k) m g) && (List.range (cap k)).all fun p =>
      decide (p < t ∨ ¬valid p) || (List.range 5).all fun j => scan k (p+2) (m*p^(j+1)) (g*geom p (j+1)))

private def mass (a b c d : ℕ) := 3*25*13^(a+1)*23^(b+1)*37^(c+1)*43^(d+1)
private def coeff (a b c d : ℕ) := 124*geom 13 (a+1)*geom 23 (b+1)*geom 37 (c+1)*geom 43 (d+1)

private def stage : Bool :=
  (List.range 7).all fun a => (List.range 5).all fun b => (List.range 5).all fun c =>
    (List.range 5).all fun d => scan 2 47 (mass a b c d) (coeff a b c d)

set_option maxRecDepth 8192 in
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
    (rt : Ratio (k+3) p x y) (check : scan (k+1) t m g = true) {i : ℕ} (hi : i < 5) :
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
private theorem tiny {a b c d h i j l t s p q z : ℕ} (ht : t.Prime) (tl : 47 ≤ t)
    (hs : s.Prime) (ts : t+2 ≤ s) (hp : p.Prime) (sp : s+2 ≤ p)
    (hq : q.Prime) (pq : p+2 ≤ q) (hz : z ∈ gaps)
    (df0 : coeff a b c d < 2*mass a b c d)
    (df1 : coeff a b c d*geom t (h+1) < 2*(mass a b c d*t^(h+1)))
    (df2 : coeff a b c d*geom t (h+1)*geom s (i+1) < 2*(mass a b c d*t^(h+1)*s^(i+1)))
    (lt : mass a b c d*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1) < 10^21)
    (eq : coeff a b c d*geom t (h+1)*geom s (i+1)*geom p (j+1)*geom q (l+1) =
      2*(mass a b c d*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1))+z) : False := by
  have size : 13^a*23^b*37^c*43^d*t^h*s^i*p^j*q^l < 5743888 := by
    by_contra! bad
    apply lt.not_ge
    calc
      10^21 ≤ 35678175*(47*47*47*47)*5743888 := by decide
      _ ≤ 35678175*(t*s*p*q)*(13^a*23^b*37^c*43^d*t^h*s^i*p^j*q^l) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          tl (by omega)) (by omega)) (by omega))) bad
      _ = _ := by unfold mass; ring
  have tp := ht.pos
  have ss := hs.pos
  have pp := hp.pos
  have qp := hq.pos
  have ha₀ : a < 7 := by
    by_contra! bad
    have dv : 13^a ∣ 13^a*23^b*37^c*43^d*t^h*s^i*p^j*q^l := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _) _) _) _)
    exact size.not_ge (le_trans (by decide : 5743888 ≤ 13^7)
      ((Nat.pow_le_pow_left (by omega : 13 ≤ 13) 7).trans
        ((Nat.pow_le_pow_right (by positivity) bad).trans (Nat.le_of_dvd (by positivity) dv))))
  have hb₀ : b < 5 := by
    by_contra! bad
    have dv : 23^b ∣ 13^a*23^b*37^c*43^d*t^h*s^i*p^j*q^l := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _) _) _) _) _)
    exact size.not_ge (le_trans (by decide : 5743888 ≤ 23^5)
      ((Nat.pow_le_pow_left (by omega : 23 ≤ 23) 5).trans
        ((Nat.pow_le_pow_right (by positivity) bad).trans (Nat.le_of_dvd (by positivity) dv))))
  have hc₀ : c < 5 := by
    by_contra! bad
    have dv : 37^c ∣ 13^a*23^b*37^c*43^d*t^h*s^i*p^j*q^l := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _) _) _) _)
    exact size.not_ge (le_trans (by decide : 5743888 ≤ 37^5)
      ((Nat.pow_le_pow_left (by omega : 37 ≤ 37) 5).trans
        ((Nat.pow_le_pow_right (by positivity) bad).trans (Nat.le_of_dvd (by positivity) dv))))
  have hd₀ : d < 5 := by
    by_contra! bad
    have dv : 43^d ∣ 13^a*23^b*37^c*43^d*t^h*s^i*p^j*q^l := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _) _) _)
    exact size.not_ge (le_trans (by decide : 5743888 ≤ 43^5)
      ((Nat.pow_le_pow_left (by omega : 43 ≤ 43) 5).trans
        ((Nat.pow_le_pow_right (by positivity) bad).trans (Nat.le_of_dvd (by positivity) dv))))
  have hh₀ : h < 5 := by
    by_contra! bad
    have dv : t^h ∣ 13^a*23^b*37^c*43^d*t^h*s^i*p^j*q^l := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _) _)
    exact size.not_ge (le_trans (by decide : 5743888 ≤ 47^5)
      ((Nat.pow_le_pow_left (by omega : 47 ≤ t) 5).trans
        ((Nat.pow_le_pow_right (by positivity) bad).trans (Nat.le_of_dvd (by positivity) dv))))
  have hi₀ : i < 5 := by
    by_contra! bad
    have dv : s^i ∣ 13^a*23^b*37^c*43^d*t^h*s^i*p^j*q^l := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _)
    exact size.not_ge (le_trans (by decide : 5743888 ≤ 47^5)
      ((Nat.pow_le_pow_left (by omega : 47 ≤ s) 5).trans
        ((Nat.pow_le_pow_right (by positivity) bad).trans (Nat.le_of_dvd (by positivity) dv))))
  have h1 := List.all_eq_true.mp cert a (List.mem_range.mpr ha₀)
  have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr hb₀)
  have h3 := List.all_eq_true.mp h2 c (List.mem_range.mpr hc₀)
  have h4 := List.all_eq_true.mp h3 d (List.mem_range.mpr hd₀)
  have r1 := ratio_last hq l
  have r2 := ratio_cons hp (by omega : p ≤ q) j r1
  have r3 := ratio_cons hs (by omega : s ≤ p) i r2
  have r4 := ratio_cons ht (by omega : t ≤ s) h r3
  have pos : 0 < mass a b c d := by unfold mass; positivity
  have w2 := advance pos df0 tl (by omega) ht hz (by simpa only [mul_assoc] using lt)
    (by simpa only [mul_assoc] using eq) r4 h4 hh₀
  have mp : 0 < mass a b c d*t^(h+1) := by positivity
  have w3 := advance mp df1 ts (by omega) hs hz (by simpa only [mul_assoc] using lt)
    (by simpa only [mul_assoc] using eq) r3 w2 hi₀
  rw [scan] at w3
  rcases Bool.or_eq_true_iff.mp w3 with bad|b
  · rcases Bool.or_eq_true_iff.mp bad with bad|bad
    · exact survives (by omega) sp (by simpa only [mul_assoc] using lt)
        (by simpa only [mul_assoc] using eq) ((show ∀ v ∈ gaps, 0 < v by decide) z hz) r2 (of_decide_eq_true bad)
    exact df2.not_ge (of_decide_eq_true bad)
  exact unblock (x:=p^(j+1)*q^(l+1)) (y:=geom p (j+1)*geom q (l+1)) (by positivity) (by simpa only [mul_assoc] using lt)
    (by simpa only [mul_assoc] using eq) hz b

private def allowed (z : ℕ) := z ≠ 2 ∧ z ≠ 7 ∧ z ≠ 10 ∧ z ≠ 11 ∧ z ≠ 12 ∧ z ≠ 35

private instance (z : ℕ) : Decidable (allowed z) := by unfold allowed; infer_instance

private theorem large {z : ℕ} (h : 35 < z) : allowed z := by unfold allowed; omega

private def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, z ≤ n → allowed z → ∃ T ⊆ A, ∑ x ∈ T, x = z

private theorem lift {A p n : ℕ} (ha : Covers A.properDivisors n)
    (hp : p.Prime) (hc : A.Coprime p) (gap : 4*p+35 ≤ n) (i : ℕ) :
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
    have prev : ∃ y, y ≤ b ∧ b ≤ y+3 ∧ allowed y := by
      by_cases h : 35 < b
      · exact ⟨b,le_rfl,by omega,large h⟩
      obtain ⟨y,_,hy⟩ := (show ∀ k ∈ range 36, ∃ y ∈ range 36, y ≤ k ∧ k ≤ y+3 ∧ allowed y by
        decide +kernel) b (mem_range.mpr (by omega))
      exact ⟨y,hy⟩
    obtain ⟨y,yt⟩ := prev
    have bh : b*p ≤ z-36 := Nat.div_mul_le_self _ _
    have bl : z-36 < b*p+p := Nat.lt_div_mul_add (a := z-36) hp.pos
    have yh := (Nat.mul_le_mul_right p yt.1).trans bh
    have yl := Nat.mul_le_mul_right p yt.2.1
    rw [add_mul] at yl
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
    (gap : 4*(4*p+35) ≤ 3*m) (i : ℕ) : Scaled (m*p^i) := by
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

private def mass0 (u a b c : ℕ) := 3*25*13^(a+1)*23^(b+1)*u^(c+1)
private def coeff0 (u a b c : ℕ) := 124*geom 13 (a+1)*geom 23 (b+1)*geom u (c+1)

private theorem seed {u : ℕ} (hu : u=29 ∨ u=31 ∨ u=37) : Scaled (22425*u) := by
  rcases hu with rfl|rfl|rfl
  · exact start (k:=117) (n:=487744) (last:=39) (L:=[1, 3, 5, 13, 15, 23, 25, 29, 39])
      (D:=[65, 69, 75, 87, 115, 145, 195, 299, 325, 345, 377, 435, 575, 667, 725, 897, 975, 1131, 1495, 1725, 1885, 2001, 2175, 3335, 4485, 5655, 7475, 8671, 9425, 10005, 16675, 22425, 26013, 28275, 43355, 50025, 130065, 216775]) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  · exact start (k:=119) (n:=521382) (last:=39) (L:=[1, 3, 5, 13, 15, 23, 25, 31, 39])
      (D:=[65, 69, 75, 93, 115, 155, 195, 299, 325, 345, 403, 465, 575, 713, 775, 897, 975, 1209, 1495, 1725, 2015, 2139, 2325, 3565, 4485, 6045, 7475, 9269, 10075, 10695, 17825, 22425, 27807, 30225, 46345, 53475, 139035, 231725]) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  · exact start (k:=125) (n:=622294) (last:=39) (L:=[1, 3, 5, 13, 15, 23, 25, 37, 39])
      (D:=[65, 69, 75, 111, 115, 185, 195, 299, 325, 345, 481, 555, 575, 851, 897, 925, 975, 1443, 1495, 1725, 2405, 2553, 2775, 4255, 4485, 7215, 7475, 11063, 12025, 12765, 21275, 22425, 33189, 36075, 55315, 63825, 165945, 276575]) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private def reserved (p : ℕ) : List ℕ :=
  if p=13 then [1,3,5,15,23]
  else if p=23 then [1,3,5,13,15,25]
  else [1,3,5,13,15,23,25]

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

private theorem base {u : ℕ} (hu : u=29 ∨ u=31 ∨ u=37) (a b c : ℕ) : Scaled (mass0 u a b c) := by
  have bu : 0 < u := by omega
  have h1 := repeat_powers (m:=22425*u) (p:=13) (by rcases hu with rfl|rfl|rfl <;> decide +kernel)
    (dvd_refl _) (by positivity) (seed hu) a
  have d1 := dvd_mul_right (22425*u) (13^a)
  have h2 := repeat_powers (p:=23) (by rcases hu with rfl|rfl|rfl <;> decide +kernel) d1 (by positivity) h1 b
  have d2 := dvd_mul_of_dvd_left d1 (23^b)
  have h3 := repeat_powers (p:=u) (by rcases hu with rfl|rfl|rfl <;> decide +kernel) d2 (by positivity) h2 c
  rwa [show mass0 u a b c = 22425*u*13^a*23^b*u^c by unfold mass0; ring]

private def check0 (u a b c : ℕ) :=
  10^21 ≤ mass0 u a b c*31^5 ∨ blocked (mass0 u a b c) (coeff0 u a b c) = true
private instance (u a b c : ℕ) : Decidable (check0 u a b c) := by unfold check0; infer_instance

private theorem verify0 : ∀ u ∈ [29,31], ∀ a ∈ range 7, ∀ b ∈ range 6, ∀ c ∈ range 6,
    check0 u a b c := by decide +kernel

private theorem tiny0 {u a b c x y z : ℕ} (hu : u = 29 ∨ u = 31) (hx : 31^5 ≤ x)
    (lt : mass0 u a b c*x < 10^21) (eq : coeff0 u a b c*y = 2*(mass0 u a b c*x)+z)
    (hz : z ∈ gaps) : False := by
  have ul : 29 ≤ u := by omega
  have up : 0 < u := by omega
  have size : 13^a*23^b*u^c < 53710734 := by
    by_contra! bad
    apply lt.not_ge
    calc
      10^21 ≤ 22425*29*53710734*31^5 := by decide
      _ ≤ 22425*u*(13^a*23^b*u^c)*x := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ul) bad) hx
      _ = _ := by unfold mass0; ring
  have ha : a < 7 := by
    by_contra! bad
    apply size.not_ge
    exact le_trans (by decide : 53710734 ≤ 13^7) (le_trans (Nat.pow_le_pow_right (by decide) bad)
      (Nat.le_of_dvd (by positivity) (dvd_mul_of_dvd_left (dvd_mul_right ..) _)))
  have hb : b < 6 := by
    by_contra! bad
    apply size.not_ge
    exact le_trans (by decide : 53710734 ≤ 23^6) (le_trans (Nat.pow_le_pow_right (by decide) bad)
      (Nat.le_of_dvd (by positivity) (dvd_mul_of_dvd_left (dvd_mul_left ..) _)))
  have hc : c < 6 := by
    by_contra! bad
    apply size.not_ge
    exact le_trans (by decide : 53710734 ≤ 29^6) (le_trans (Nat.pow_le_pow_left ul _)
      (le_trans (Nat.pow_le_pow_right up bad) (Nat.le_of_dvd (by positivity) (dvd_mul_left ..))))
  rcases verify0 u (by simp; exact hu) a (mem_range.mpr ha) b (mem_range.mpr hb) c (mem_range.mpr hc) with h|h
  · exact lt.not_ge (h.trans (Nat.mul_le_mul_left _ hx))
  · exact unblock (by unfold mass0; positivity) lt eq hz h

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

private theorem grow_tail {M t s p q : ℕ} (lo : 20160075 ≤ M) (tl : 31 ≤ t)
    (ts : t < s) (sp : s < p) (pq : p < q) (bd : M*t*s*p*q < 10^21) :
    4*(4*t+35) ≤ 3*M ∧ 4*(4*s+35) ≤ 3*(M*t) ∧
    4*(4*p+35) ≤ 3*(M*t*s) ∧ 4*(4*q+35) ≤ 3*(M*t*s*p) := by
  have r : t ≤ 3200 := by
    by_contra! bad
    exact bd.not_ge (le_trans (by decide : 10^21 ≤ 20160075*3200*3200*3200*3200)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul lo (by omega))
        (by omega)) (by omega)) (by omega)))
  have mt := Nat.mul_le_mul lo tl
  have ms := Nat.mul_le_mul mt (by omega : 31 ≤ s)
  have msp := Nat.mul_le_mul ms (by omega : 31 ≤ p)
  have a : s ≤ 13000 := by
    by_contra! bad
    exact bd.not_ge (le_trans (by decide : 10^21 ≤ 20160075*31*13000*13000*13000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul mt (by omega)) (by omega)) (by omega)))
  have b : p ≤ 240000 := by
    by_contra! bad
    exact bd.not_ge (le_trans (by decide : 10^21 ≤ 20160075*31*31*240000*240000)
      (Nat.mul_le_mul (Nat.mul_le_mul ms (by omega)) (by omega)))
  have c : q ≤ 1700000000 := by
    by_contra! bad
    exact bd.not_ge (le_trans (by decide : 10^21 ≤ 20160075*31*31*31*1700000000)
      (Nat.mul_le_mul msp (by omega)))
  omega

set_option maxHeartbeats 1320000 in
private theorem not_weird {u v a b c d h i j l t s p q : ℕ}
    (hu : u.Prime) (hU : u=29 ∨ u=31 ∨ u=37) (hv : v.Prime) (uv : u+2 ≤ v)
    (h37 : u = 37 → v = 43 ∧ 47 ≤ t)
    (ht : t.Prime) (vt : v+2 ≤ t) (hs : s.Prime) (ts : t+2 ≤ s)
    (hp : p.Prime) (sp : s+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (lt : mass0 u a b c*v^(d+1)*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1) < 10^21)
    (hw : (mass0 u a b c*v^(d+1)*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1)).Weird)
    (hd : ∀ d' ∈ (mass0 u a b c*v^(d+1)*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1)).properDivisors, d'.Deficient) : False := by
  let m := mass0 u a b c*v^(d+1)
  let n := m*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1)
  have ul : 29 ≤ u := by omega
  have vl : 31 ≤ v := by omega
  have tl : 31 ≤ t := by omega
  have bu := hu.pos
  have bv := hv.pos
  have cop0 : ∀ w, Nat.Prime w → u < w → (mass0 u a b c).Coprime w := by
    intro w hw' w0
    refine coprime_step hu hw' w0 ?_ _
    refine coprime_step (by decide : Nat.Prime 23) hw' (by omega) ?_ _
    refine coprime_step (by decide : Nat.Prime 13) hw' (by omega) ?_ _
    refine coprime_step (by decide : Nat.Prime 5) hw' (by omega) ?_ 2
    exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
      (fun h => (by omega : 3<w).ne ((Nat.prime_dvd_prime_iff_eq (by decide) hw').mp h))
  have cop : ∀ w, Nat.Prime w → v < w → m.Coprime w := by
    intro w hw' w0
    exact coprime_step hv hw' w0 (cop0 w hw' (by omega)) _
  have ct := cop t ht (by omega)
  have cs := coprime_step ht hs (by omega) (cop s hs (by omega)) (h+1)
  have cp := coprime_step hs hp (by omega) (coprime_step ht hp (by omega)
    (cop p hp (by omega)) (h+1)) (i+1)
  have cq := coprime_step hp hq (by omega) (coprime_step hs hq (by omega)
    (coprime_step ht hq (by omega) (cop q hq (by omega)) (h+1)) (i+1)) (j+1)
  have v23 := (by decide : Nat.Coprime (3*25) 23).mul_left
    ((by decide : Nat.Coprime 13 23).pow_left (a+1))
  have u23 : (3*25*13^(a+1)*23^(b+1)).Coprime u := by
    refine coprime_step (by decide : Nat.Prime 23) hu (by omega) ?_ _
    refine coprime_step (by decide : Nat.Prime 13) hu (by omega) ?_ _
    refine coprime_step (by decide : Nat.Prime 5) hu (by omega) ?_ 2
    exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
      (fun h => (by omega : 3<u).ne ((Nat.prime_dvd_prime_iff_eq (by decide) hu).mp h))
  have copv := cop0 v hv (by omega)
  have f0 : ∑ x ∈ m.divisors, x = coeff0 u a b c*geom v (d+1) := by
    unfold m coeff0
    rw [(copv.pow_right _).sum_divisors_mul]
    unfold mass0
    rw [(u23.pow_right _).sum_divisors_mul,
      (v23.pow_right _).sum_divisors_mul,((by decide : Nat.Coprime (3*25) 13).pow_right _).sum_divisors_mul,
      geom_eq (by decide : Nat.Prime 13),geom_eq (by decide : Nat.Prime 23),
      geom_eq hu,geom_eq hv,
      (by decide : Nat.Coprime 3 25).sum_divisors_mul,
      show (∑ x ∈ Nat.divisors 3, x) = 4 by exact geom_eq (by decide : Nat.Prime 3) 1,
      show (∑ x ∈ Nat.divisors 25, x) = 31 by exact geom_eq (by decide : Nat.Prime 5) 2]
  have f1 : ∑ x ∈ (m*t^(h+1)).divisors, x = coeff0 u a b c*geom v (d+1)*geom t (h+1) := by
    rw [(ct.pow_right _).sum_divisors_mul,f0,geom_eq ht]
  have f2 : ∑ x ∈ (m*t^(h+1)*s^(i+1)).divisors, x = coeff0 u a b c*geom v (d+1)*geom t (h+1)*geom s (i+1) := by
    rw [(cs.pow_right _).sum_divisors_mul,f1,geom_eq hs]
  have f3 : ∑ x ∈ (m*t^(h+1)*s^(i+1)*p^(j+1)).divisors, x = coeff0 u a b c*geom v (d+1)*geom t (h+1)*geom s (i+1)*geom p (j+1) := by
    rw [(cp.pow_right _).sum_divisors_mul,f2,geom_eq hp]
  have f4 : ∑ x ∈ (m*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1)).divisors, x = coeff0 u a b c*geom v (d+1)*geom t (h+1)*geom s (i+1)*geom p (j+1)*geom q (l+1) := by
    rw [(cq.pow_right _).sum_divisors_mul,f3,geom_eq hq]
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n+z+1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n+(z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have eq := excess
  rw [show n = m*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1) from rfl,f4] at eq
  have mn : 650325 ≤ mass0 u a b c := by
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (3*25)
      (first_power (by decide : Nat.Prime 13))) (first_power (by decide : Nat.Prime 23)))
      (ul.trans (first_power hu))
  have mv := Nat.mul_le_mul_left (mass0 u a b c) (first_power (i:=d) hv)
  have mp : 20160075 ≤ m := (Nat.mul_le_mul mn vl).trans mv
  have tp := ht.pos
  have ss := hs.pos
  have pp := hp.pos
  have qp := hq.pos
  have mt : 0 < m := by omega
  have ok : allowed (z+1) := by
    by_contra bad
    have gt : z+1 ∈ gaps := by
      have odd : Odd n := by
        unfold n m mass0
        have ot := ht.odd_of_ne_two (by omega)
        have os := hs.odd_of_ne_two (by omega)
        have op := hp.odd_of_ne_two (by omega)
        have oq := hq.odd_of_ne_two (by omega)
        exact ((((((((show Odd (3*25 : ℕ) by decide).mul
          ((by decide : Odd (13:ℕ)).pow)).mul ((by decide : Odd (23:ℕ)).pow)).mul
          ((hu.odd_of_ne_two (by omega)).pow)).mul ((hv.odd_of_ne_two (by omega)).pow)).mul
          (ot.pow)).mul (os.pow)).mul (op.pow)).mul (oq.pow)
      have dv : 4 ∣ 2*n + (z+1) := by
        rw [← excess]
        unfold n
        rw [f4]
        unfold coeff0
        repeat first | exact (by decide : 4 ∣ (124 : ℕ)) | apply dvd_mul_of_dvd_left
      obtain ⟨w,hw₀⟩ := odd
      simp only [gaps,List.mem_cons,List.not_mem_nil]; unfold allowed at bad; omega
    by_cases hu37 : u = 37
    · obtain ⟨hv43,t47⟩ := h37 hu37
      subst u v
      apply tiny (a:=a) (b:=b) (c:=c) (d:=d) (h:=h) (i:=i) (j:=j) (l:=l)
        ht t47 hs ts hp sp hq pq gt _ _ _ lt eq
      · unfold coeff
        unfold mass0 coeff0 at f0
        rw [← f0]
        apply sigma_lt hd
        · exact ⟨t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1),by unfold m; ring⟩
        · have hh : 1 < t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1) := by
            exact lt_of_lt_of_le (one_lt_pow₀ ht.one_lt (by omega : h+1 ≠ 0)) (Nat.le_of_dvd (by positivity)
              ⟨s^(i+1)*p^(j+1)*q^(l+1),by ring⟩)
          have H := lt_mul_of_one_lt_right (by positivity : 0 < m) hh
          simpa only [m,mul_assoc] using H
      · unfold coeff
        unfold mass0 coeff0 at f1
        rw [← f1]
        apply sigma_lt hd
        · exact ⟨s^(i+1)*p^(j+1)*q^(l+1),by unfold m; ring⟩
        · have hh : 1 < s^(i+1)*p^(j+1)*q^(l+1) := by
            exact lt_of_lt_of_le (one_lt_pow₀ hs.one_lt (by omega : i+1 ≠ 0)) (Nat.le_of_dvd (by positivity)
              ⟨p^(j+1)*q^(l+1),by ring⟩)
          have H := lt_mul_of_one_lt_right (by positivity : 0 < m*t^(h+1)) hh
          simpa only [m,mul_assoc] using H
      · unfold coeff
        unfold mass0 coeff0 at f2
        rw [← f2]
        apply sigma_lt hd
        · exact ⟨p^(j+1)*q^(l+1),by unfold m; ring⟩
        · have hh : 1 < p^(j+1)*q^(l+1) := by
            exact lt_of_lt_of_le (one_lt_pow₀ hp.one_lt (by omega : j+1 ≠ 0)) (Nat.le_of_dvd (by positivity)
              ⟨q^(l+1),by ring⟩)
          have H := lt_mul_of_one_lt_right (by positivity : 0 < m*t^(h+1)*s^(i+1)) hh
          simpa only [m,mul_assoc] using H
    have hx : 31^5 ≤ v^(d+1)*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (vl.trans (first_power hv))
        (tl.trans (first_power ht))) (le_trans (by omega : 31 ≤ s) (first_power hs)))
        (le_trans (by omega : 31 ≤ p) (first_power hp))) (le_trans (by omega : 31 ≤ q) (first_power hq))
    apply tiny0 (a:=a) (b:=b) (c:=c) (u:=u) (by omega) hx _
      (y:=geom v (d+1)*geom t (h+1)*geom s (i+1)*geom p (j+1)*geom q (l+1)) _ gt
    · simpa only [mul_assoc] using lt
    · simpa only [mul_assoc,m] using eq
  have lt' := first_power (i:=h) ht
  have ls := first_power (i:=i) hs
  have lp := first_power (i:=j) hp
  have lq := first_power (i:=l) hq
  have a₁ := Nat.mul_le_mul_left m lt'
  have a₂ := Nat.mul_le_mul a₁ ls
  have a₃ := Nat.mul_le_mul a₂ lp
  obtain ⟨b₁,b₂,b₃,b₄⟩ := grow_tail mp tl (by omega : t<s) (by omega : s<p) (by omega : p<q)
    (lt_of_le_of_lt (Nat.mul_le_mul a₃ lq) lt)
  have lvv : v ≤ 3000 := by
    by_contra! bad
    apply lt.not_ge
    exact le_trans (by decide : 10^21 ≤ 650325*3000*3000*3000*3000*3000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul mn
        (le_trans (by omega : 3000 ≤ v) (first_power hv))) (le_trans (by omega : 3000 ≤ t) lt'))
        (le_trans (by omega : 3000 ≤ s) ls)) (le_trans (by omega : 3000 ≤ p) lp))
        (le_trans (by omega : 3000 ≤ q) lq))
  have h0 := extend (base hU a b c) hv copv (by omega) (d+1)
  have h1 := extend h0 ht ct b₁ (h+1)
  have h2 := extend h1 hs cs (b₂.trans (Nat.mul_le_mul_left 3 a₁)) (i+1)
  have h3 := extend h2 hp cp (b₃.trans (Nat.mul_le_mul_left 3 a₂)) (j+1)
  obtain ⟨k,hk,full⟩ := extend h3 hq cq (b₄.trans (Nat.mul_le_mul_left 3 a₃)) (l+1)
  have hi := upper (by positivity) hq cq hd excess
  have le := Nat.mul_le_mul_left (m*t^(h+1)*s^(i+1)*p^(j+1)*q^l) (show 3 ≤ q by omega)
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

private theorem split_at {n : ℕ} {l : List ℕ} {x : ℕ} (ord : (x::l).Pairwise (· < ·))
    (hx : ∀ i ∈ x::l, i.Prime ∧ Odd i ∧ 0 < Nat.factorization n i) (len : l ≠ []) :
    ∃ y t, l = y::t ∧ x+2 ≤ y ∧ (y::t).Pairwise (· < ·) ∧
      ∀ i ∈ y::t, i.Prime ∧ Odd i ∧ 0 < Nat.factorization n i := by
  obtain ⟨y,t,rfl⟩ := List.exists_cons_of_ne_nil len
  obtain ⟨o,more⟩ := List.pairwise_cons.mp ord
  have sy : x < y := o y (by simp)
  obtain ⟨a,ha⟩ := (hx x (by simp)).2.1
  obtain ⟨b,hb⟩ := (hx y (by simp)).2.1
  exact ⟨y,t,rfl,by omega,more,fun i h => hx i (List.mem_cons_of_mem x h)⟩

private theorem decompose {n : ℕ} (pos : 0 < n) (odd : Odd n) (h3 : 3 ∣ n)
    (count : n.primeFactors.card = 10) (h9 : ¬ 9 ∣ n) (h5 : 5 ∣ n) (h7 : ¬ 7 ∣ n)
    (h11 : ¬ 11 ∣ n) (h13 : 13 ∣ n) (f5 : n.factorization 5 = 2)
    (h17 : ¬17 ∣ n) (h19 : ¬19 ∣ n) (h23 : 23 ∣ n) :
    ∃ a b c d h i j l u v t s p q : ℕ,
      u.Prime ∧ 25 ≤ u ∧ v.Prime ∧ u+2 ≤ v ∧
      t.Prime ∧ v+2 ≤ t ∧ s.Prime ∧ t+2 ≤ s ∧ p.Prime ∧ s+2 ≤ p ∧ q.Prime ∧ p+2 ≤ q ∧
      n = mass0 u a b c*v^(d+1)*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1) := by
  let L := n.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 10 := (Finset.length_sort _).trans count
  have ord : L.Pairwise (· < ·) := n.primeFactors.sortedLT_sort.pairwise
  have prod : n = (L.map fun i => i^n.factorization i).prod := by
    rw [← List.prod_toFinset _ (Finset.sort_nodup _ _),Finset.sort_toFinset]
    exact Nat.prod_primeFactors_pow_factorization pos.ne'
  have hi : ∀ i ∈ L, i.Prime ∧ Odd i ∧ 0 < n.factorization i := by
    intro i h
    obtain ⟨hp,dv,_⟩ := Nat.mem_primeFactors.mp ((Finset.mem_sort _).mp h)
    refine ⟨hp,hp.odd_of_ne_two ?_,(hp.dvd_iff_one_le_factorization pos.ne').mp dv⟩
    rintro rfl; exact odd.not_two_dvd_nat dv
  have mem : ∀ p, Nat.Prime p → p ∣ n → p ∈ L := fun p hp dvd =>
    (Finset.mem_sort _).mpr (Nat.mem_primeFactors.mpr ⟨hp,dvd,pos.ne'⟩)
  have l3 := mem _ (by decide) h3
  have l5 := mem _ (by decide) h5
  have l13 := mem _ (by decide) h13
  have l23 := mem _ (by decide) h23
  clear mem
  obtain ⟨x,L0,eq,h0⟩ := List.length_eq_succ_iff.mp hlen
  rw [← eq] at ord hi l3 l5 l13 l23 prod
  have x3 : x=3 := by
    have lb := (hi x (by simp)).1.two_le
    obtain ⟨o,ho⟩ := (hi x (by simp)).2.1
    have le : x ≤ 3 := (List.mem_cons.mp l3).elim (fun e => e.ge) (fun e => ((List.pairwise_cons.mp ord).1 _ e).le)
    omega
  subst x
  obtain ⟨y,L1,rfl,y5,o1,H1⟩ := split_at ord hi (by intro e; simp [e] at h0)
  simp only [List.length_cons,Nat.succ.injEq] at h0
  have y_eq : y=5 := by
    have hy : 5 ∈ y::L1 := (List.mem_cons.mp l5).resolve_left (by decide)
    exact le_antisymm ((List.mem_cons.mp hy).elim (fun e => e.ge) (fun e => ((List.pairwise_cons.mp o1).1 _ e).le)) y5
  subst y
  obtain ⟨z,L2,rfl,z7,o2,H2⟩ := split_at o1 H1 (by intro e; simp [e] at h0)
  simp only [List.length_cons,Nat.succ.injEq] at h0
  have z_eq : z=13 := by
    have hz : 13 ∈ z::L2 := (List.mem_cons.mp ((List.mem_cons.mp l13).resolve_left (by decide))).resolve_left (by decide)
    have zu : z ≤ 13 := (List.mem_cons.mp hz).elim (fun e => e.ge) (fun e => ((List.pairwise_cons.mp o2).1 _ e).le)
    have zp := (H2 z (by simp)).1
    have dz := (zp.dvd_iff_one_le_factorization pos.ne').mpr (H2 z (by simp)).2.2
    rcases (show ∀ x ∈ Icc 7 13, Nat.Prime x → x=7 ∨ x=11 ∨ x=13 by decide)
      z (mem_Icc.mpr ⟨z7,zu⟩) zp with rfl|rfl|rfl <;> first | rfl | contradiction
  subst z
  obtain ⟨w,L3,rfl,b3,o3,H3⟩ := split_at o2 H2 (by intro e; simp [e] at h0)
  simp only [List.length_cons,Nat.succ.injEq] at h0
  have w_eq : w=23 := by
    have hw : 23 ∈ w::L3 := by
      have h := (List.mem_cons.mp l23).resolve_left (by decide)
      have i := (List.mem_cons.mp h).resolve_left (by decide)
      exact (List.mem_cons.mp i).resolve_left (by decide)
    have wu : w ≤ 23 := (List.mem_cons.mp hw).elim (fun e => e.ge) (fun e => ((List.pairwise_cons.mp o3).1 _ e).le)
    have wp := (H3 w (by simp)).1
    have dw := (wp.dvd_iff_one_le_factorization pos.ne').mpr (H3 w (by simp)).2.2
    rcases (show ∀ x ∈ Icc 15 23, Nat.Prime x → x=17 ∨ x=19 ∨ x=23 by decide)
      w (mem_Icc.mpr ⟨b3,wu⟩) wp with rfl|rfl|rfl <;> first | rfl | contradiction
  subst w
  obtain ⟨u,L4,rfl,b4,o4,H4⟩ := split_at o3 H3 (by intro e; simp [e] at h0)
  simp only [List.length_cons,Nat.succ.injEq] at h0
  obtain ⟨v,L5,rfl,b5,o5,H5⟩ := split_at o4 H4 (by intro e; simp [e] at h0)
  simp only [List.length_cons,Nat.succ.injEq] at h0
  obtain ⟨t,L6,rfl,b6,o6,H6⟩ := split_at o5 H5 (by intro e; simp [e] at h0)
  simp only [List.length_cons,Nat.succ.injEq] at h0
  obtain ⟨s,L7,rfl,b7,o7,H7⟩ := split_at o6 H6 (by intro e; simp [e] at h0)
  simp only [List.length_cons,Nat.succ.injEq] at h0
  obtain ⟨p,L8,rfl,b8,o8,H8⟩ := split_at o7 H7 (by intro e; simp [e] at h0)
  simp only [List.length_cons,Nat.succ.injEq] at h0
  obtain ⟨q,L9,rfl,b9,o9,H9⟩ := split_at o8 H8 (by intro e; simp [e] at h0)
  simp only [List.length_cons,Nat.succ.injEq] at h0
  obtain ⟨p2,_,h2p⟩ := H2 13 (by simp)
  obtain ⟨p3,_,h3p⟩ := H3 23 (by simp)
  obtain ⟨p4,_,h4p⟩ := H4 u (by simp)
  obtain ⟨p5,_,h5p⟩ := H5 v (by simp)
  obtain ⟨p6,_,h6p⟩ := H6 t (by simp)
  obtain ⟨p7,_,h7p⟩ := H7 s (by simp)
  obtain ⟨p8,_,h8p⟩ := H8 p (by simp)
  obtain ⟨p9,_,h9p⟩ := H9 q (by simp)
  have f3 : n.factorization 3 = 1 := by
    have l := (Nat.Prime.dvd_iff_one_le_factorization (by decide) pos.ne').mp h3
    have r : ¬ 2 ≤ n.factorization 3 := fun e => h9
      ((Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 3) pos.ne').mpr e)
    omega
  obtain rfl := List.length_eq_zero_iff.mp h0
  obtain ⟨a,ea⟩ := Nat.exists_eq_succ_of_ne_zero h2p.ne'
  obtain ⟨b,eb⟩ := Nat.exists_eq_succ_of_ne_zero h3p.ne'
  obtain ⟨c,ec⟩ := Nat.exists_eq_succ_of_ne_zero h4p.ne'
  obtain ⟨d,ed⟩ := Nat.exists_eq_succ_of_ne_zero h5p.ne'
  obtain ⟨h,eh⟩ := Nat.exists_eq_succ_of_ne_zero h6p.ne'
  obtain ⟨i,ei⟩ := Nat.exists_eq_succ_of_ne_zero h7p.ne'
  obtain ⟨j,ej⟩ := Nat.exists_eq_succ_of_ne_zero h8p.ne'
  obtain ⟨l,el⟩ := Nat.exists_eq_succ_of_ne_zero h9p.ne'
  refine ⟨a,b,c,d,h,i,j,l,u,v,t,s,p,q,p4,b4,p5,b5,p6,b6,p7,b7,p8,b8,p9,b9,?_⟩
  simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,← mul_assoc,
    f3,f5,ea,eb,ec,ed,eh,ei,ej,el,pow_one,mass0,Nat.succ_eq_add_one, show (5:ℕ)^2=25 by decide] using prod

end OMA.Weird1323Root

open OMA.Weird1323Root

set_option maxHeartbeats 1400000 in

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro cuts n lt odd ab hd h3 cnt h9 h5 h7 _ _ h11 h13 f5 h17 h19 h23
  obtain ⟨c0,c41,c45,_⟩ := cuts
  by_contra np
  have hw : n.Weird := ⟨ab,np⟩
  obtain ⟨a,b,c,d,h,i,j,l,u,v,t,s,p,q,hu,lu,hv,uv,ht,vt,hs,ts,hp,sp,hq,pq,rfl⟩ :=
    decompose hw.pos odd h3 cnt h9 h5 h7 h11 h13 f5 h17 h19 h23
  have hu' := hu.odd_of_ne_two (by omega)
  have hv' := hv.odd_of_ne_two (by omega)
  have ht' := ht.odd_of_ne_two (by omega)
  have hs' := hs.odd_of_ne_two (by omega)
  have hp' := hp.odd_of_ne_two (by omega)
  have hq' := hq.odd_of_ne_two (by omega)
  let Z : List (ℕ × ℕ) := [(3,1),(5,2),(13,a+1),(23,b+1),(u,c+1),(v,d+1),(t,h+1),(s,i+1),(p,j+1),(q,l+1)]
  have ordered : ((∀ x ∈ Z, x.1.Prime) ∧ Z.Pairwise (fun x y => x.1 < y.1)) := by
    simp only [Z,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const, List.pairwise_cons,List.Pairwise.nil,
      and_true]
    repeat' first | apply And.intro | assumption | decide | omega
  have avoid : ¬ (((∀ x ∈ Z, x.1.Prime) ∧ Z.Pairwise (fun x y => x.1 < y.1)) →
      let m := (Z.map fun (p,e) => p^e).prod
      m < 10^21 → m.Weird → (∀ k ∈ m.properDivisors, k.Deficient) → False) := by
    intro ex
    specialize ex ordered
    simp only [Z,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,← mul_assoc,
      pow_one,show (5:ℕ)^2=25 by decide] at ex
    exact ex lt hw hd
  by_cases hi : 39 ≤ u
  ·
    apply avoid
    exact c0 [(3,1),(5,2),(13,a+1),(23,b+1)] [(u,c+1),(v,d+1),(t,h+1),(s,i+1),(p,j+1),(q,l+1)] (by
      refine ⟨?_,?_,rfl⟩
      · repeat' apply List.Forall₂.cons
        all_goals first | exact .nil | simp <;> first | decide | omega
      · simp only [List.foldr_cons,List.foldr_nil]
        repeat' first | apply And.intro | assumption | trivial | omega | decide)
  have hU := (show ∀ x ∈ Finset.Ico 25 39, Nat.Prime x → x=29 ∨ x=31 ∨ x=37 by decide)
    u (Finset.mem_Ico.mpr ⟨lu,by omega⟩) hu
  have h37 : u = 37 → v = 43 ∧ 47 ≤ t := by
    intro eq
    subst u
    by_cases more : 45 ≤ v
    · exfalso
      apply avoid
      exact c45 [(3,1),(5,2),(13,a+1),(23,b+1),(37,c+1)] [(v,d+1),(t,h+1),(s,i+1),(p,j+1),(q,l+1)] (by
        refine ⟨?_,?_,rfl⟩
        · repeat' apply List.Forall₂.cons
          all_goals first | exact .nil | simp <;> first | decide | omega
        · simp only [List.foldr_cons,List.foldr_nil]
          repeat' first | apply And.intro | assumption | trivial | omega | decide)
    rcases (show ∀ x ∈ Finset.Ico 39 45, Nat.Prime x → x=41 ∨ x=43 by decide)
        v (Finset.mem_Ico.mpr ⟨uv,by omega⟩) hv with rfl|rfl
    · exfalso
      apply avoid
      exact c41 [(3,1),(5,2),(13,a+1),(23,b+1),(37,c+1),(41,d+1)] [(t,h+1),(s,i+1),(p,j+1),(q,l+1)] (by
        refine ⟨?_,?_,rfl⟩
        · repeat' apply List.Forall₂.cons
          all_goals first | exact .nil | simp <;> first | decide | omega
        · simp only [List.foldr_cons,List.foldr_nil]
          repeat' first | apply And.intro | assumption | trivial | omega | decide)
    · refine ⟨rfl,?_⟩
      by_contra! bad
      exact (show ∀ x ∈ Finset.Ico 45 47, ¬Nat.Prime x by decide) t (Finset.mem_Ico.mpr ⟨vt,bad⟩) ht
  exact not_weird hu hU hv uv h37 ht vt hs ts hp sp hq pq lt hw hd
