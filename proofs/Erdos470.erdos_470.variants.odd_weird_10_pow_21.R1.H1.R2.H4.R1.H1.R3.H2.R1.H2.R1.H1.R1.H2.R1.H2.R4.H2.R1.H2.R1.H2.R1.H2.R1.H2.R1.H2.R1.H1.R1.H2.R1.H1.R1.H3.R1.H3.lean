import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1

/- Both branches follow from the same bound for four final primes at
least 47. Divisors of 3·5²·13·23·37·43 cover three quarters of this
prefix with only six small gaps. Unscaled residues preserve coverage
through the repeated prime factors. Product bounds then allow lifting
through all four final powers.

The divisor sum is a multiple of four, leaving only excesses 2 and 10.
At each prefix m the remaining product x must satisfy σ(m) ∣ 2mx+z.
Divisibility, modular multipliers, deficiency and Euler's bound allow
this check to stop after at most two additional prime powers. -/

namespace OMA.Weird13233743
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

private theorem seed : Scaled 35678175 := by
  exact start (k:=125) (n:=26758632) (last:=39) (L:=[1, 3, 5, 13, 15, 23, 25, 37, 39])
    (D:=[43, 65, 69, 75, 111, 115, 129, 185, 195, 215, 299, 325, 345, 481, 555, 559, 575, 645, 851, 897, 925, 975, 989, 1075, 1443, 1495, 1591, 1677, 1725, 2405, 2553, 2775, 2795, 2967, 3225, 4255, 4485, 4773, 4945, 7215, 7475, 7955, 8385, 11063, 12025, 12765, 12857, 13975, 14835, 20683, 21275, 22425, 23865, 24725, 33189, 36075, 36593, 38571, 39775, 41925, 55315, 62049, 63825, 64285, 74175, 103415, 109779, 119325, 165945, 182965, 192855, 276575, 310245, 321425, 475709, 517075, 548895, 829725, 914825, 964275, 1427127, 1551225, 2378545, 2744475, 7135635, 11892725]) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private def reserved (p : ℕ) : List ℕ :=
  if p=13 then [1,3,5,15,23]
  else if p=23 then [1,3,5,13,15,25]
  else if p=37 then [1,3,5,13,15,23,25]
  else [1,3,5,13,15,23,25,37]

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

private theorem base (a b c d : ℕ) : Scaled (mass a b c d) := by
  have h1 := repeat_powers (m:=35678175) (p:=13) (by decide +kernel) (dvd_refl _) (by decide) seed a
  have d1 := dvd_mul_right 35678175 (13^a)
  have h2 := repeat_powers (p:=23) (by decide +kernel) d1 (by positivity) h1 b
  have d2 := dvd_mul_of_dvd_left d1 (23^b)
  have h3 := repeat_powers (p:=37) (by decide +kernel) d2 (by positivity) h2 c
  have d3 := dvd_mul_of_dvd_left d2 (37^c)
  have h4 := repeat_powers (p:=43) (by decide +kernel) d3 (by positivity) h3 d
  rw [show mass a b c d = 35678175*13^a*23^b*37^c*43^d by unfold mass; ring]
  exact h4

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

private theorem grow_tail {M t s p q : ℕ} (lo : 35678175 ≤ M) (tl : 47 ≤ t)
    (ts : t < s) (sp : s < p) (pq : p < q) (bd : M*t*s*p*q < 10^21) :
    4*(4*t+35) ≤ 3*M ∧ 4*(4*s+35) ≤ 3*(M*t) ∧
    4*(4*p+35) ≤ 3*(M*t*s) ∧ 4*(4*q+35) ≤ 3*(M*t*s*p) := by
  have r : t ≤ 3000 := by
    by_contra! bad
    exact bd.not_ge (le_trans (by decide : 10^21 ≤ 35678175*3000*3000*3000*3000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul lo (by omega))
        (by omega)) (by omega)) (by omega)))
  have mt := Nat.mul_le_mul lo tl
  have ms := Nat.mul_le_mul mt (by omega : 47 ≤ s)
  have msp := Nat.mul_le_mul ms (by omega : 47 ≤ p)
  have a : s ≤ 10000 := by
    by_contra! bad
    exact bd.not_ge (le_trans (by decide : 10^21 ≤ 35678175*47*10000*10000*10000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul mt (by omega)) (by omega)) (by omega)))
  have b : p ≤ 200000 := by
    by_contra! bad
    exact bd.not_ge (le_trans (by decide : 10^21 ≤ 35678175*47*47*200000*200000)
      (Nat.mul_le_mul (Nat.mul_le_mul ms (by omega)) (by omega)))
  have c : q ≤ 300000000 := by
    by_contra! bad
    exact bd.not_ge (le_trans (by decide : 10^21 ≤ 35678175*47*47*47*300000000)
      (Nat.mul_le_mul msp (by omega)))
  omega

set_option maxHeartbeats 1300000 in
private theorem not_weird {a b c d h i j l t s p q : ℕ}
    (ht : t.Prime) (tl : 47 ≤ t) (hs : s.Prime) (ts : t+2 ≤ s)
    (hp : p.Prime) (sp : s+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (lt : mass a b c d*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1) < 10^21)
    (hw : (mass a b c d*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1)).Weird)
    (hd : ∀ d' ∈ (mass a b c d*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1)).properDivisors, d'.Deficient) : False := by
  let m := mass a b c d
  let n := m*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1)
  have cop : ∀ v, Nat.Prime v → 43 < v → m.Coprime v := by
    intro v hv v0
    refine coprime_step (by decide : Nat.Prime 43) hv v0 ?_ _
    refine coprime_step (by decide : Nat.Prime 37) hv (by omega) ?_ _
    refine coprime_step (by decide : Nat.Prime 23) hv (by omega) ?_ _
    refine coprime_step (by decide : Nat.Prime 13) hv (by omega) ?_ _
    refine coprime_step (by decide : Nat.Prime 5) hv (by omega) ?_ 2
    exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
      (fun h => (by omega : 3<v).ne ((Nat.prime_dvd_prime_iff_eq (by decide) hv).mp h))
  have ct := cop t ht (by omega)
  have cs := coprime_step ht hs (by omega) (cop s hs (by omega)) (h+1)
  have cp := coprime_step hs hp (by omega) (coprime_step ht hp (by omega)
    (cop p hp (by omega)) (h+1)) (i+1)
  have cq := coprime_step hp hq (by omega) (coprime_step hs hq (by omega)
    (coprime_step ht hq (by omega) (cop q hq (by omega)) (h+1)) (i+1)) (j+1)
  have v23 := (by decide : Nat.Coprime (3*25) 23).mul_left
    ((by decide : Nat.Coprime 13 23).pow_left (a+1))
  have v37 := ((by decide : Nat.Coprime (3*25) 37).mul_left
    ((by decide : Nat.Coprime 13 37).pow_left (a+1))).mul_left
    ((by decide : Nat.Coprime 23 37).pow_left (b+1))
  have v43 := (((by decide : Nat.Coprime (3*25) 43).mul_left
    ((by decide : Nat.Coprime 13 43).pow_left (a+1))).mul_left
    ((by decide : Nat.Coprime 23 43).pow_left (b+1))).mul_left
    ((by decide : Nat.Coprime 37 43).pow_left (c+1))
  have f0 : ∑ x ∈ m.divisors, x = coeff a b c d := by
    unfold m mass coeff
    rw [(v43.pow_right _).sum_divisors_mul,(v37.pow_right _).sum_divisors_mul,
      (v23.pow_right _).sum_divisors_mul,((by decide : Nat.Coprime (3*25) 13).pow_right _).sum_divisors_mul,
      geom_eq (by decide : Nat.Prime 13),geom_eq (by decide : Nat.Prime 23),
      geom_eq (by decide : Nat.Prime 37),geom_eq (by decide : Nat.Prime 43),
      (by decide : Nat.Coprime 3 25).sum_divisors_mul,
      show (∑ x ∈ Nat.divisors 3, x) = 4 by exact geom_eq (by decide : Nat.Prime 3) 1,
      show (∑ x ∈ Nat.divisors 25, x) = 31 by exact geom_eq (by decide : Nat.Prime 5) 2]
  have f1 : ∑ x ∈ (m*t^(h+1)).divisors, x = coeff a b c d*geom t (h+1) := by
    rw [(ct.pow_right _).sum_divisors_mul,f0,geom_eq ht]
  have f2 : ∑ x ∈ (m*t^(h+1)*s^(i+1)).divisors, x = coeff a b c d*geom t (h+1)*geom s (i+1) := by
    rw [(cs.pow_right _).sum_divisors_mul,f1,geom_eq hs]
  have f3 : ∑ x ∈ (m*t^(h+1)*s^(i+1)*p^(j+1)).divisors, x = coeff a b c d*geom t (h+1)*geom s (i+1)*geom p (j+1) := by
    rw [(cp.pow_right _).sum_divisors_mul,f2,geom_eq hp]
  have f4 : ∑ x ∈ (m*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1)).divisors, x = coeff a b c d*geom t (h+1)*geom s (i+1)*geom p (j+1)*geom q (l+1) := by
    rw [(cq.pow_right _).sum_divisors_mul,f3,geom_eq hq]
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n+z+1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n+(z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have eq := excess
  rw [show n = m*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1) from rfl,f4] at eq
  have mp : 35678175 ≤ m := by
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (3*25)
      (first_power (by decide : Nat.Prime 13))) (first_power (by decide : Nat.Prime 23)))
      (first_power (by decide : Nat.Prime 37))) (first_power (by decide : Nat.Prime 43))
  have tp := ht.pos
  have ss := hs.pos
  have pp := hp.pos
  have qp := hq.pos
  have mt : 0 < m := by omega
  have ok : allowed (z+1) := by
    by_contra bad
    have gt : z+1 ∈ gaps := by
      have odd : Odd n := by
        unfold n m mass
        have ot := ht.odd_of_ne_two (by omega)
        have os := hs.odd_of_ne_two (by omega)
        have op := hp.odd_of_ne_two (by omega)
        have oq := hq.odd_of_ne_two (by omega)
        exact ((((((((show Odd (3*25 : ℕ) by decide).mul
          ((by decide : Odd (13:ℕ)).pow)).mul ((by decide : Odd (23:ℕ)).pow)).mul
          ((by decide : Odd (37:ℕ)).pow)).mul ((by decide : Odd (43:ℕ)).pow)).mul
          (ot.pow)).mul (os.pow)).mul (op.pow)).mul (oq.pow)
      have dv : 4 ∣ 2*n + (z+1) := by
        rw [← excess]
        unfold n
        rw [f4]
        unfold coeff
        repeat first | exact (by decide : 4 ∣ (124 : ℕ)) | apply dvd_mul_of_dvd_left
      obtain ⟨w,hw₀⟩ := odd
      simp only [gaps,List.mem_cons,List.not_mem_nil]; unfold allowed at bad; omega
    apply tiny (a:=a) (b:=b) (c:=c) (d:=d) (h:=h) (i:=i) (j:=j) (l:=l)
      ht tl hs ts hp sp hq pq gt _ _ _ lt eq
    · rw [← f0]
      apply sigma_lt hd
      · exact ⟨t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1),by unfold m; ring⟩
      · have hh : 1 < t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1) := by
          exact lt_of_lt_of_le (one_lt_pow₀ ht.one_lt (by omega : h+1 ≠ 0)) (Nat.le_of_dvd (by positivity)
            ⟨s^(i+1)*p^(j+1)*q^(l+1),by ring⟩)
        have H := lt_mul_of_one_lt_right (by positivity : 0 < m) hh
        simpa only [m,mul_assoc] using H
    · rw [← f1]
      apply sigma_lt hd
      · exact ⟨s^(i+1)*p^(j+1)*q^(l+1),by unfold m; ring⟩
      · have hh : 1 < s^(i+1)*p^(j+1)*q^(l+1) := by
          exact lt_of_lt_of_le (one_lt_pow₀ hs.one_lt (by omega : i+1 ≠ 0)) (Nat.le_of_dvd (by positivity)
            ⟨p^(j+1)*q^(l+1),by ring⟩)
        have H := lt_mul_of_one_lt_right (by positivity : 0 < m*t^(h+1)) hh
        simpa only [m,mul_assoc] using H
    · rw [← f2]
      apply sigma_lt hd
      · exact ⟨p^(j+1)*q^(l+1),by unfold m; ring⟩
      · have hh : 1 < p^(j+1)*q^(l+1) := by
          exact lt_of_lt_of_le (one_lt_pow₀ hp.one_lt (by omega : j+1 ≠ 0)) (Nat.le_of_dvd (by positivity)
            ⟨q^(l+1),by ring⟩)
        have H := lt_mul_of_one_lt_right (by positivity : 0 < m*t^(h+1)*s^(i+1)) hh
        simpa only [m,mul_assoc] using H
  have lt' := first_power (i:=h) ht
  have ls := first_power (i:=i) hs
  have lp := first_power (i:=j) hp
  have lq := first_power (i:=l) hq
  have a₁ := Nat.mul_le_mul_left m lt'
  have a₂ := Nat.mul_le_mul a₁ ls
  have a₃ := Nat.mul_le_mul a₂ lp
  obtain ⟨b₁,b₂,b₃,b₄⟩ := grow_tail mp tl (by omega : t<s) (by omega : s<p) (by omega : p<q)
    (lt_of_le_of_lt (Nat.mul_le_mul a₃ lq) lt)
  have h1 := extend (base a b c d) ht ct b₁ (h+1)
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

end OMA.Weird13233743

open OMA.Weird13233743

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  change closes [(3,1,true),(5,2,true),(13,1,false),(23,1,false),(37,1,false),(43,1,false),(47,1,false)] 49 3 ∧
    closes [(3,1,true),(5,2,true),(13,1,false),(23,1,false),(37,1,false),(43,1,false)] 63 4
  constructor
  · rintro xs ys ⟨hx,hy,hlen⟩
    obtain ⟨_,rfl,hx₁⟩ := fixed_slot hx
    obtain ⟨_,rfl,hx₂⟩ := fixed_slot hx₁
    obtain ⟨a,_,rfl,hx₃⟩ := free_slot hx₂
    obtain ⟨b,_,rfl,hx₄⟩ := free_slot hx₃
    obtain ⟨c,_,rfl,hx₅⟩ := free_slot hx₄
    obtain ⟨d,_,rfl,hx₆⟩ := free_slot hx₅
    obtain ⟨h,_,rfl,hx₇⟩ := free_slot hx₆
    obtain rfl := List.forall₂_nil_left_iff.mp hx₇
    obtain ⟨⟨s,i⟩,ys,rfl,len⟩ := List.length_eq_succ_iff.mp hlen
    obtain ⟨⟨p,j⟩,⟨q,l⟩,rfl⟩ := List.length_eq_two.mp len
    simp only [after,List.foldr_cons,List.foldr_nil] at hy
    obtain ⟨ts,_,hs,_,hi,sp,_,hp,_,hj,pq,_,hq,_,hl,_⟩ := hy
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    unfold excludes
    intro _
    dsimp only
    intro lt hw hd
    simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one,← mul_assoc] at lt hw hd
    exact not_weird (a:=a) (b:=b) (c:=c) (d:=d) (h:=h) (i:=i) (j:=j) (l:=l)
      (t:=47) (by decide) le_rfl hs ts hp sp hq pq lt hw hd
  · rintro xs ys ⟨hx,hy,hlen⟩
    obtain ⟨_,rfl,hx₁⟩ := fixed_slot hx
    obtain ⟨_,rfl,hx₂⟩ := fixed_slot hx₁
    obtain ⟨a,_,rfl,hx₃⟩ := free_slot hx₂
    obtain ⟨b,_,rfl,hx₄⟩ := free_slot hx₃
    obtain ⟨c,_,rfl,hx₅⟩ := free_slot hx₄
    obtain ⟨d,_,rfl,hx₆⟩ := free_slot hx₅
    obtain rfl := List.forall₂_nil_left_iff.mp hx₆
    obtain ⟨⟨t,h⟩,ys,rfl,len₁⟩ := List.length_eq_succ_iff.mp hlen
    obtain ⟨⟨s,i⟩,ys,rfl,len⟩ := List.length_eq_succ_iff.mp len₁
    obtain ⟨⟨p,j⟩,⟨q,l⟩,rfl⟩ := List.length_eq_two.mp len
    simp only [after,List.foldr_cons,List.foldr_nil] at hy
    obtain ⟨tl,_,ht,_,hh,ts,_,hs,_,hi,sp,_,hp,_,hj,pq,_,hq,_,hl,_⟩ := hy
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
    exact not_weird (a:=a) (b:=b) (c:=c) (d:=d) (h:=h) (i:=i) (j:=j) (l:=l)
      ht (by omega) hs ts hp sp hq pq lt hw hd
