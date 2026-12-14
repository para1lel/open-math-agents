import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1

/- The Euler bound forces the exponent at 3 to be at least three.
The divisors of 3³·13·17·19 represent every sum through 88000 except
nine small gaps. A reserve of representatives lifts the interval through
repeated factors, then each new prime power scales it. For the last
prime use the deficiency of the preceding product, or its large size.

At each small gap z the remaining powers have product x with g ∣ 2mx+z,
where m is the prefix and g its divisor sum. Check divisibility first,
then modular multipliers. Only if these fail, split off the next prime
power using the Euler bound. At most three more powers are needed. -/

namespace OMA.Weird131719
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

private def gaps := [2,5,6,7,8,11,15,24,38]

private def blocked (m g : ℕ) : Bool :=
  let d := (2*m).gcd g
  let w := g/d
  let v := inv ((2*m/d)%w) w
  gaps.all (fun z => decide (¬d ∣ z)) ||
    (List.range 5).any fun j => gaps.all fun z => decide (blocks m g (v+j*w) z)

private def prune (n t m g : ℕ) : Prop :=
  10^21 ≤ m*t^n ∨ g*t^n ≤ 2*m*(t-1)^n

private instance (n t m g : ℕ) : Decidable (prune n t m g) := by unfold prune; infer_instance

private def primes := [29,31,37,41,43,47,53]

private def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,t,m,g => decide (prune 1 t m g) || blocked m g
  | k+1,t,m,g => decide (prune (k+2) t m g) || blocked m g ||
    (decide (prune (k+2) 59 m g) && primes.all fun p =>
      decide (p < t) || (List.range 7).all fun j => scan k (p+2) (m*p^(j+1)) (g*geom p (j+1)))

private def mass (e a b c : ℕ) := 3^(e+3)*13^(a+1)*17^(b+1)*19^(c+1)
private def coeff (e a b c : ℕ) := geom 3 (e+3)*geom 13 (a+1)*geom 17 (b+1)*geom 19 (c+1)

private def stage (e : ℕ) : Bool :=
  (List.range 10).all fun a => (List.range 9).all fun b => (List.range 9).all fun c =>
    scan 3 29 (mass e a b c) (coeff e a b c)

set_option maxRecDepth 8192 in
private theorem cert : (List.range 22).all stage = true := by decide +kernel

private theorem first_power {p i : ℕ} (hp : p.Prime) : p ≤ p^(i+1) := by
  simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ i+1)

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

private theorem chosen {p : ℕ} (hp : p.Prime) (lo : 29 ≤ p) (hi : p < 59) : p ∈ primes := by
  exact (show ∀ v ∈ Ico 29 59, Nat.Prime v → v ∈ primes by decide +kernel) p (mem_Ico.mpr ⟨lo,hi⟩) hp

private theorem advance {k m g p t x y z : ℕ} (pos : 0 < m) (tp : t ≤ p) (lo : 29 ≤ t)
    (hp : p.Prime) (hz : z ∈ gaps) (lt : m*x < 10^21) (eq : g*y = 2*(m*x)+z)
    (rt : Ratio (k+2) p x y) (check : scan (k+1) t m g = true) {i : ℕ} (hi : i < 7) :
    scan k (p+2) (m*p^(i+1)) (g*geom p (i+1)) = true := by
  have zp : 0 < z := (show ∀ v ∈ gaps, 0 < v by decide) z hz
  rw [scan] at check
  rcases Bool.or_eq_true_iff.mp check with bad|check
  · rcases Bool.or_eq_true_iff.mp bad with a|b
    · exact (survives (by omega : 2 ≤ t) tp lt eq zp rt (of_decide_eq_true a)).elim
    · exact (unblock pos lt eq hz b).elim
  obtain ⟨cap,all⟩ := Bool.and_eq_true_iff.mp check
  have pu : p < 59 := by
    by_contra! h
    exact survives (by decide : 2 ≤ 59) h lt eq zp rt (of_decide_eq_true cap)
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all p (chosen hp (lo.trans tp) pu)) with small|powers
  · exact (tp.not_gt (of_decide_eq_true small)).elim
  exact List.all_eq_true.mp powers i (List.mem_range.mpr hi)

set_option maxHeartbeats 900000 in
private theorem tiny {e a b c h i j l t s p q z : ℕ} (ht : t.Prime) (tl : 29 ≤ t)
    (hs : s.Prime) (ts : t+2 ≤ s) (hp : p.Prime) (sp : s+2 ≤ p)
    (hq : q.Prime) (pq : p+2 ≤ q) (hz : z ∈ gaps)
    (lt : mass e a b c*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1) < 10^21)
    (eq : coeff e a b c*geom t (h+1)*geom s (i+1)*geom p (j+1)*geom q (l+1) =
      2*(mass e a b c*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1))+z) : False := by
  have size : 3^e*13^a*17^b*19^c*t^h*s^i*p^j*q^l < 12470916450 := by
    by_contra! bad
    apply lt.not_ge
    calc
      10^21 ≤ 113373*(29*29*29*29)*12470916450 := by decide
      _ ≤ 113373*(t*s*p*q)*(3^e*13^a*17^b*19^c*t^h*s^i*p^j*q^l) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          tl (by omega)) (by omega)) (by omega))) bad
      _ = _ := by unfold mass; ring
  have tp := ht.pos
  have ss := hs.pos
  have pp := hp.pos
  have qp := hq.pos
  have he₀ : e < 22 := by
    by_contra! bad
    have dv : 3^e ∣ 3^e*13^a*17^b*19^c*t^h*s^i*p^j*q^l := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _) _) _) _
    exact size.not_ge (le_trans (by decide : 12470916450 ≤ 3^22)
      ((Nat.pow_le_pow_left (by omega : 3 ≤ 3) 22).trans
        ((Nat.pow_le_pow_right (by positivity) bad).trans (Nat.le_of_dvd (by positivity) dv))))
  have ha₀ : a < 10 := by
    by_contra! bad
    have dv : 13^a ∣ 3^e*13^a*17^b*19^c*t^h*s^i*p^j*q^l := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _) _) _) _) _
    exact size.not_ge (le_trans (by decide : 12470916450 ≤ 13^10)
      ((Nat.pow_le_pow_left (by omega : 13 ≤ 13) 10).trans
        ((Nat.pow_le_pow_right (by positivity) bad).trans (Nat.le_of_dvd (by positivity) dv))))
  have hb₀ : b < 9 := by
    by_contra! bad
    have dv : 17^b ∣ 3^e*13^a*17^b*19^c*t^h*s^i*p^j*q^l := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _) _) _) _
    exact size.not_ge (le_trans (by decide : 12470916450 ≤ 17^9)
      ((Nat.pow_le_pow_left (by omega : 17 ≤ 17) 9).trans
        ((Nat.pow_le_pow_right (by positivity) bad).trans (Nat.le_of_dvd (by positivity) dv))))
  have hc₀ : c < 9 := by
    by_contra! bad
    have dv : 19^c ∣ 3^e*13^a*17^b*19^c*t^h*s^i*p^j*q^l := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _) _) _
    exact size.not_ge (le_trans (by decide : 12470916450 ≤ 19^9)
      ((Nat.pow_le_pow_left (by omega : 19 ≤ 19) 9).trans
        ((Nat.pow_le_pow_right (by positivity) bad).trans (Nat.le_of_dvd (by positivity) dv))))
  have hh₀ : h < 7 := by
    by_contra! bad
    have dv : t^h ∣ 3^e*13^a*17^b*19^c*t^h*s^i*p^j*q^l := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _) _
    exact size.not_ge (le_trans (by decide : 12470916450 ≤ 29^7)
      ((Nat.pow_le_pow_left (by omega : 29 ≤ t) 7).trans
        ((Nat.pow_le_pow_right (by positivity) bad).trans (Nat.le_of_dvd (by positivity) dv))))
  have hi₀ : i < 7 := by
    by_contra! bad
    have dv : s^i ∣ 3^e*13^a*17^b*19^c*t^h*s^i*p^j*q^l := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _
    exact size.not_ge (le_trans (by decide : 12470916450 ≤ 29^7)
      ((Nat.pow_le_pow_left (by omega : 29 ≤ s) 7).trans
        ((Nat.pow_le_pow_right (by positivity) bad).trans (Nat.le_of_dvd (by positivity) dv))))
  have hj₀ : j < 7 := by
    by_contra! bad
    have dv : p^j ∣ 3^e*13^a*17^b*19^c*t^h*s^i*p^j*q^l := dvd_mul_of_dvd_left (dvd_mul_left ..) _
    exact size.not_ge (le_trans (by decide : 12470916450 ≤ 29^7)
      ((Nat.pow_le_pow_left (by omega : 29 ≤ p) 7).trans
        ((Nat.pow_le_pow_right (by positivity) bad).trans (Nat.le_of_dvd (by positivity) dv))))
  have h0 := List.all_eq_true.mp cert e (List.mem_range.mpr he₀)
  have h1 := List.all_eq_true.mp h0 a (List.mem_range.mpr ha₀)
  have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr hb₀)
  have h3 := List.all_eq_true.mp h2 c (List.mem_range.mpr hc₀)
  have r1 := ratio_last hq l
  have r2 := ratio_cons hp (by omega : p ≤ q) j r1
  have r3 := ratio_cons hs (by omega : s ≤ p) i r2
  have r4 := ratio_cons ht (by omega : t ≤ s) h r3
  have pos : 0 < mass e a b c := by unfold mass; positivity
  have w1 := advance pos tl (by decide) ht hz (by simpa only [mul_assoc] using lt)
    (by simpa only [mul_assoc] using eq) r4 h3 hh₀
  have w2 := advance (Nat.mul_pos pos (pow_pos tp _)) ts (by omega) hs hz
    (by simpa only [mul_assoc] using lt) (by simpa only [mul_assoc] using eq) r3 w1 hi₀
  have mp : 0 < mass e a b c*t^(h+1)*s^(i+1) := by positivity
  have w3 := advance mp sp (by omega) hp hz (by simpa only [mul_assoc] using lt)
    (by simpa only [mul_assoc] using eq) r2 w2 hj₀
  rw [scan] at w3
  rcases Bool.or_eq_true_iff.mp w3 with bad|b
  · exact survives (by omega) pq lt eq ((show ∀ v ∈ gaps, 0 < v by decide) z hz) r1 (of_decide_eq_true bad)
  exact unblock (by positivity) lt eq hz b

private def allowed (z : ℕ) := z ≠ 2 ∧ z ≠ 5 ∧ z ≠ 6 ∧ z ≠ 7 ∧ z ≠ 8 ∧ z ≠ 11 ∧ z ≠ 15 ∧ z ≠ 24 ∧ z ≠ 38

private instance (z : ℕ) : Decidable (allowed z) := by unfold allowed; infer_instance

private theorem large {z : ℕ} (h : 38 < z) : allowed z := by unfold allowed; omega

private def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, z ≤ n → allowed z → ∃ T ⊆ A, ∑ x ∈ T, x = z

private theorem lift {A p n : ℕ} (ha : Covers A.properDivisors n)
    (hp : p.Prime) (hc : A.Coprime p) (gap : 5*p+38 ≤ n) (i : ℕ) :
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
    let b := (z-39)/p
    have prev : ∃ y, y ≤ b ∧ b ≤ y+4 ∧ allowed y := by
      by_cases h : 38 < b
      · exact ⟨b,le_rfl,by omega,large h⟩
      obtain ⟨y,_,hy⟩ := (show ∀ k ∈ range 39, ∃ y ∈ range 39, y ≤ k ∧ k ≤ y+4 ∧ allowed y by
        decide +kernel) b (mem_range.mpr (by omega))
      exact ⟨y,hy⟩
    obtain ⟨y,yt⟩ := prev
    have bh : b*p ≤ z-39 := Nat.div_mul_le_self _ _
    have bl : z-39 < b*p+p := Nat.lt_div_mul_add (a := z-39) hp.pos
    have yh := (Nat.mul_le_mul_right p yt.1).trans bh
    have yl := Nat.mul_le_mul_right p yt.2.1
    rw [add_mul, show 4*p = p+p+p+p by ring] at yl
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

private def seed : List ℕ := [1, 3, 9, 13, 17, 19, 27, 39, 51, 57]

private theorem initial : Covers seed.toFinset 197 := by
  have cert : ∀ z ∈ range 198, allowed z → possible seed z = true := by decide +kernel
  intro z hz ok
  exact possible_sound (by decide : seed.Nodup) (cert z (mem_range.mpr (by omega)) ok)

private def grow (m t : ℕ) : ℕ → ℕ → List ℕ → Bool
  | n, _, [] => decide (t ≤ n)
  | n, prev, d :: L => decide (prev < d ∧ d ∣ m ∧ d < m ∧ d+38 ≤ n) && grow m t (n+d) d L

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

private theorem first : Covers (113373:ℕ).properDivisors 88000 := by
  have h : ∀ d ∈ seed, d ∣ 113373 ∧ d < 113373 ∧ d ≤ 57 := by decide +kernel
  refine enlarge (last:=57) (L:=[117, 153, 171, 221, 247, 323, 351, 459, 513, 663, 741, 969, 1989, 2223, 2907, 4199, 5967, 6669, 8721, 12597, 37791]) ?_ ?_ initial (by decide +kernel)
  · intro d hd
    obtain ⟨a,b,_⟩ := h _ (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨a,b⟩
  · exact fun d hd => (h d (List.mem_toFinset.mp hd)).2.2

private def reserve (p : ℕ) : List ℕ :=
  if p=3 then [1,13] else if p=13 then [1,3,9,17,19] else
  if p=17 then [1,3,9,13,19] else [1,3,9,13,17]

private theorem shift {p : ℕ} (hp : p=3 ∨ p=13 ∨ p=17 ∨ p=19) :
    (reserve p).Nodup ∧ (∀ d ∈ reserve p, d ∣ 113373 ∧ d < 113373 ∧ ¬ p ∣ d) ∧
    (∀ r ∈ range p, ∃ j ∈ range 5, possible (reserve p) (r+j*p) = true) := by
  rcases hp with rfl|rfl|rfl|rfl <;> decide +kernel

private theorem repeat_base {A n p : ℕ} (hp : p=3 ∨ p=13 ∨ p=17 ∨ p=19)
    (dv : 113373 ∣ A) (np : 0 < A) (nl : 88000 ≤ n) (hc : Covers A.properDivisors n) :
    Covers (A*p).properDivisors (n*p) := by
  intro z hi ok
  have pp : 0 < p := by omega
  have sub : A.properDivisors ⊆ (A*p).properDivisors := by
    intro d hd
    obtain ⟨a,b⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨a.trans (dvd_mul_right ..),b.trans_le (Nat.le_mul_of_pos_right _ pp)⟩
  by_cases hz : z ≤ n
  · obtain ⟨T,hT,eT⟩ := hc z hz ok
    exact ⟨T,hT.trans sub,eT⟩
  obtain ⟨nd,rsv,sh⟩ := shift hp
  let r := z%p
  obtain ⟨v,hv,c⟩ := sh r (mem_range.mpr (Nat.mod_lt z pp))
  have yl : 50 ≤ z/p := (Nat.le_div_iff_mul_le pp).mpr (by omega)
  have yu : z/p ≤ n := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self z p).trans hi) pp
  have vb := mem_range.mp hv
  obtain ⟨T,hT,eT⟩ := possible_sound nd c
  let y := z/p-v
  obtain ⟨U,hU,eU⟩ := hc y (by unfold y; omega) (by unfold allowed y; omega)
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

private theorem repeat_many {A n p : ℕ} (hp : p=3 ∨ p=13 ∨ p=17 ∨ p=19)
    (dv : 113373 ∣ A) (np : 0 < A) (nl : 88000 ≤ n) (hc : Covers A.properDivisors n) (i : ℕ) :
    Covers (A*p^i).properDivisors (n*p^i) := by
  have pp : 0 < p := by omega
  induction i with
  | zero => simpa using hc
  | succ i ih =>
    rw [pow_succ,← mul_assoc,← mul_assoc]
    exact repeat_base hp (dv.trans (dvd_mul_right ..)) (by positivity)
      (nl.trans (Nat.le_mul_of_pos_right _ (by positivity))) ih

private theorem above_two {a b c h i j l t s p q : ℕ}
    (tl : 29 ≤ t) (sl : 31 ≤ s) (pl : 37 ≤ p) (ql : 41 ≤ q) :
    geom 3 2*geom 13 (a+1)*geom 17 (b+1)*geom 19 (c+1)*geom t (h+1)*geom s (i+1)*geom p (j+1)*geom q (l+1) ≤
      2*(3^2*13^(a+1)*17^(b+1)*19^(c+1)*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1)) := by
  have h := (mul_bound (mul_bound (mul_bound (mul_bound (mul_bound (mul_bound (mul_bound (by decide : geom 3 2*9 ≤ 3^2*13) (geom_le (by omega : 13 ≤ 13) (by decide) (a+1))) (geom_le (by omega : 17 ≤ 17) (by decide) (b+1))) (geom_le (by omega : 19 ≤ 19) (by decide) (c+1))) (geom_le (by omega : 29 ≤ t) (by decide) (h+1))) (geom_le (by omega : 31 ≤ s) (by decide) (i+1))) (geom_le (by omega : 37 ≤ p) (by decide) (j+1))) (geom_le (by omega : 41 ≤ q) (by decide) (l+1)))
  omega

private def prevNum (e a b c t h s i p j : ℕ) := mass e a b c*t^(h+1)*s^(i+1)*p^(j+1)
private def prevSum (e a b c t h s i p j : ℕ) :=
  coeff e a b c*geom t (h+1)*geom s (i+1)*geom p (j+1)

set_option maxHeartbeats 1200000 in
private theorem final_gap {e a b c t h s i p j q : ℕ} (ht : t.Prime) (hs : s.Prime) (hp : p.Prime) (tl : 29 ≤ t) (sl : 31 ≤ s) (pl : 37 ≤ p)
    (bound : prevNum e a b c t h s i p j*q < 10^21)
    (defic : prevSum e a b c t h s i p j < 2*prevNum e a b c t h s i p j)
    (ab : 2*prevNum e a b c t h s i p j*(q-1) < prevSum e a b c t h s i p j*q) :
    7*q ≤ prevNum e a b c t h s i p j := by
  by_cases small : 100000000000 ≤ prevNum e a b c t h s i p j
  · have h := Nat.mul_le_mul_right q small
    omega
  have short : prevSum e a b c t h s i p j + 18 ≤ 2*prevNum e a b c t h s i p j := by
    by_cases empty : b = 0
    · subst b
      have d₁ : 18 ∣ prevSum e a 0 c t h s i p j := by
        unfold prevSum coeff
        rw [show geom 17 (0+1)=18 by decide]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _) _) _
      have d₂ : 18 ∣ 2*prevNum e a 0 c t h s i p j := by
        unfold prevNum mass
        rw [show 3^(e+3)=9*(3^(e+1)) by ring]
        simp only [mul_assoc]
        rw [← mul_assoc 2 9]
        exact dvd_mul_right 18 _
      omega
    have floor := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3^(e+3)))
        (Nat.pow_le_pow_right (by decide : 0 < 13) (by omega : 1 ≤ a+1)))
        (Nat.pow_le_pow_right (by decide : 0 < 17) (by omega : 2 ≤ b+1)))
        (Nat.pow_le_pow_right (by decide : 0 < 19) (by omega : 1 ≤ c+1)))
        (tl.trans (first_power (i:=h) ht)))
        (sl.trans (first_power (i:=i) hs)))
        (pl.trans (first_power (i:=j) hp))
    unfold prevNum mass at small ⊢
    have ee : e=0 := by
      by_contra bad
      have z := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 4 ≤ e+3)
      omega
    subst e
    unfold prevSum coeff
    have hh := (mul_bound (mul_bound (mul_bound (mul_bound (mul_bound (mul_bound (by decide : geom 3 (0+3)*27 ≤ 3^(0+3)*40) (geom_le (by omega : 13 ≤ 13) (by decide) (a+1))) (geom_le (by omega : 17 ≤ 17) (by decide) (b+1))) (geom_le (by omega : 19 ≤ 19) (by decide) (c+1))) (geom_le (by omega : 29 ≤ t) (by decide) (h+1))) (geom_le (by omega : 31 ≤ s) (by decide) (i+1))) (geom_le (by omega : 37 ≤ p) (by decide) (j+1)))
    omega
  have h := Nat.mul_le_mul_right q short
  rw [Nat.mul_sub,mul_one] at ab
  rw [add_mul] at h
  omega

private theorem core_cop {r : ℕ} (hr : r.Prime) (lo : 19 < r) (e a b c : ℕ) :
    (mass e a b c).Coprime r := by
  refine coprime_step (by decide : Nat.Prime 19) hr lo ?_ _
  refine coprime_step (by decide : Nat.Prime 17) hr (by omega) ?_ _
  refine coprime_step (by decide : Nat.Prime 13) hr (by omega) ?_ _
  exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
    (fun h => (by omega : 3<r).ne ((Nat.prime_dvd_prime_iff_eq (by decide) hr).mp h))).pow_left _

private theorem base_cover (e a b c : ℕ) :
    Covers (mass e a b c).properDivisors (88000*3^e*13^a*17^b*19^c) := by
  have h0 := repeat_many (p:=3) (by simp) (dvd_refl 113373) (by decide) le_rfl first e
  have h1 := repeat_many (p:=13) (by simp) (dvd_mul_right 113373 (3^e)) (by positivity)
    (Nat.le_mul_of_pos_right _ (by positivity)) h0 a
  have h2 := repeat_many (p:=17) (by simp) (A:=113373*3^e*13^a) (n:=88000*3^e*13^a)
    (dvd_mul_of_dvd_left (dvd_mul_right ..) _) (by positivity)
    (Nat.le_of_dvd (by positivity) (dvd_mul_of_dvd_left (dvd_mul_right ..) _)) h1 b
  have h3 := repeat_many (p:=19) (by simp) (A:=113373*3^e*13^a*17^b) (n:=88000*3^e*13^a*17^b)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) (by positivity)
    (Nat.le_of_dvd (by positivity) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _)) h2 c
  rw [show mass e a b c = 113373*3^e*13^a*17^b*19^c by unfold mass; ring]
  exact h3

set_option maxHeartbeats 900000 in
private theorem full_cover {e a b c t h s i p j q l : ℕ}
    (ht : t.Prime) (hs : s.Prime) (hp : p.Prime) (hq : q.Prime)
    (tl : 29 ≤ t) (ts : t+2 ≤ s) (sp : s+2 ≤ p) (pq : p+2 ≤ q)
    (endgap : 7*q ≤ prevNum e a b c t h s i p j)
    (bound : prevNum e a b c t h s i p j*q^(l+1) < 10^21) :
    Covers (prevNum e a b c t h s i p j*q^(l+1)).properDivisors
      (88000*3^e*13^a*17^b*19^c*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1)) := by
  have small : 113373*t*s*p*q < 10^21 := by
    have low : 113373 ≤ mass e a b c := by
      exact Nat.le_of_dvd (by unfold mass; positivity)
        ⟨3^e*13^a*17^b*19^c,by unfold mass; ring⟩
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      low (first_power ht)) (first_power hs)) (first_power hp)) (first_power hq)) bound
  have tu : t ≤ 10000 := by
    by_contra! bad
    exact small.not_ge (le_trans (by decide : 10^21 ≤ 113373*10000*10000*10000*10000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _)
        (by omega)) (by omega)) (by omega)) (by omega)))
  have su : s ≤ 200000 := by
    by_contra! bad
    exact small.not_ge (le_trans (by decide : 10^21 ≤ 113373*29*200000*200000*200000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _)
        tl) (by omega)) (by omega)) (by omega)))
  have pu : p ≤ 4000000 := by
    by_contra! bad
    exact small.not_ge (le_trans (by decide : 10^21 ≤ 113373*29*31*4000000*4000000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _)
        tl) (by omega)) (by omega)) (by omega)))
  have ct := core_cop ht (by omega) e a b c
  have cs := coprime_step ht hs (by omega) (core_cop hs (by omega) e a b c) (h+1)
  have cp := coprime_step hs hp (by omega) (coprime_step ht hp (by omega)
    (core_cop hp (by omega) e a b c) (h+1)) (i+1)
  have cq := coprime_step hp hq (by omega) (coprime_step hs hq (by omega) (coprime_step ht hq
    (by omega) (core_cop hq (by omega) e a b c) (h+1)) (i+1)) (j+1)
  have first_low : 88000 ≤ 88000*3^e*13^a*17^b*19^c := by
    exact Nat.le_of_dvd (by positivity) ⟨3^e*13^a*17^b*19^c,by ring⟩
  have h1 := lift (base_cover e a b c) ht ct (by omega) (h+1)
  have st := Nat.mul_le_mul first_low (tl.trans (first_power (i:=h) ht))
  have h2 := lift h1 hs cs (by omega) (i+1)
  have ss := Nat.mul_le_mul st ((by omega : 31 ≤ s).trans (first_power (i:=i) hs))
  have h3 := lift h2 hp cp (by omega) (j+1)
  refine lift h3 hq cq ?_ (l+1)
  have rel : 88000*prevNum e a b c t h s i p j =
      113373*(88000*3^e*13^a*17^b*19^c*t^(h+1)*s^(i+1)*p^(j+1)) := by
    unfold prevNum mass; ring
  have stp := Nat.mul_le_mul ss ((by omega : 33 ≤ p).trans (first_power (i:=j) hp))
  omega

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

set_option maxHeartbeats 1200000 in
private theorem not_weird {f a b c h i j l t s p q : ℕ} (ht : t.Prime) (tl₀ : 25 ≤ t)
    (hs : s.Prime) (ts : t+2 ≤ s) (hp : p.Prime) (sp : s+2 ≤ p)
    (hq : q.Prime) (pq : p+2 ≤ q)
    (lt : 3^(f+2)*13^(a+1)*17^(b+1)*19^(c+1)*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1) < 10^21)
    (hw : (3^(f+2)*13^(a+1)*17^(b+1)*19^(c+1)*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1)).Weird)
    (hd : ∀ d ∈ (3^(f+2)*13^(a+1)*17^(b+1)*19^(c+1)*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1)).properDivisors,
      d.Deficient) : False := by
  have tl : 29 ≤ t := by
    by_contra! w
    exact (show ∀ r ∈ Ico 25 29, ¬Nat.Prime r by decide) t (mem_Ico.mpr ⟨tl₀,w⟩) ht
  have sl : 31 ≤ s := by omega
  have pl : 37 ≤ p := by
    by_contra! w
    exact (show ∀ r ∈ Ico 33 37, ¬Nat.Prime r by decide) p (mem_Ico.mpr ⟨by omega,w⟩) hp
  have ql : 41 ≤ q := by
    by_contra! w
    exact (show ∀ r ∈ Ico 39 41, ¬Nat.Prime r by decide) q (mem_Ico.mpr ⟨by omega,w⟩) hq
  let m := 3^(f+2)*13^(a+1)*17^(b+1)*19^(c+1)
  let n := m*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1)
  have cop : ∀ r, Nat.Prime r → 19 < r → m.Coprime r := by
    intro r hr r0
    refine coprime_step (by decide : Nat.Prime 19) hr r0 ?_ _
    refine coprime_step (by decide : Nat.Prime 17) hr (by omega) ?_ _
    refine coprime_step (by decide : Nat.Prime 13) hr (by omega) ?_ _
    exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
      (fun h => (by omega : 3<r).ne ((Nat.prime_dvd_prime_iff_eq (by decide) hr).mp h))).pow_left _
  have ct := cop t ht (by omega)
  have cs := coprime_step ht hs (by omega) (cop s hs (by omega)) (h+1)
  have cp := coprime_step hs hp (by omega) (coprime_step ht hp (by omega)
    (cop p hp (by omega)) (h+1)) (i+1)
  have cq := coprime_step hp hq (by omega) (coprime_step hs hq (by omega) (coprime_step ht hq
    (by omega) (cop q hq (by omega)) (h+1)) (i+1)) (j+1)
  have v13 := (by decide : Nat.Coprime 3 13).pow_left (f+2)
  have v17 := ((by decide : Nat.Coprime 3 17).pow_left (f+2)).mul_left
    ((by decide : Nat.Coprime 13 17).pow_left (a+1))
  have v19 := (((by decide : Nat.Coprime 3 19).pow_left (f+2)).mul_left
    ((by decide : Nat.Coprime 13 19).pow_left (a+1))).mul_left
    ((by decide : Nat.Coprime 17 19).pow_left (b+1))
  have fact : ∑ x ∈ (m*t^(h+1)*s^(i+1)*p^(j+1)).divisors, x =
      geom 3 (f+2)*geom 13 (a+1)*geom 17 (b+1)*geom 19 (c+1)*geom t (h+1)*geom s (i+1)*geom p (j+1) := by
    rw [(cp.pow_right _).sum_divisors_mul,(cs.pow_right _).sum_divisors_mul,
      (ct.pow_right _).sum_divisors_mul]
    unfold m
    rw [(v19.pow_right _).sum_divisors_mul,(v17.pow_right _).sum_divisors_mul,
      (v13.pow_right _).sum_divisors_mul,geom_eq (by decide : Nat.Prime 3),
      geom_eq (by decide : Nat.Prime 13),geom_eq (by decide : Nat.Prime 17),
      geom_eq (by decide : Nat.Prime 19),geom_eq ht,geom_eq hs,geom_eq hp]
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n+z+1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n+(z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have eq := excess
  unfold n at eq
  rw [(cq.pow_right _).sum_divisors_mul,fact,geom_eq hq] at eq
  cases f with
  | zero =>
    exact (Nat.lt_add_of_pos_right (Nat.succ_pos z)).not_ge
      (eq ▸ above_two (a:=a) (b:=b) (c:=c) (h:=h) (i:=i) (j:=j) (l:=l) tl sl pl ql)
  | succ e =>
    let M := prevNum e a b c t h s i p j
    let G := prevSum e a b c t h s i p j
    change M*q^(l+1) < 10^21 at lt
    change G*geom q (l+1) = 2*(M*q^(l+1))+(z+1) at eq
    have mp : 0 < M := by unfold M prevNum mass; positivity
    have defic : G < 2*M := by
      have d := sigma_lt hd (dvd_mul_right M (q^(l+1)))
        (lt_mul_of_one_lt_right mp (one_lt_pow₀ hq.one_lt (Nat.succ_ne_zero l)))
      exact lt_of_eq_of_lt fact.symm d
    have ab : 2*M*(q-1) < G*q := by
      have ok := survives (by omega : 2 ≤ q) le_rfl lt eq (Nat.succ_pos z) (ratio_last hq l)
      simpa only [pow_one,not_le] using (show ¬G*q^1 ≤ 2*M*(q-1)^1 from fun h => ok (.inr h))
    have eg := final_gap ht hs hp tl sl pl (lt_of_le_of_lt (Nat.mul_le_mul_left M (first_power hq)) lt)
      defic ab
    have cov := full_cover ht hs hp hq tl ts sp pq eg lt
    have ub := upper mp hq cq hd excess
    have bound : z+1 ≤ 88000*3^e*13^a*17^b*19^c*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1) := by
      refine ub.trans ?_
      calc
        _ = (2*113373)*(3^e*13^a*17^b*19^c*t^(h+1)*s^(i+1)*p^(j+1)*q^l) := by
          unfold M prevNum mass; ring
        _ ≤ (88000*q)*(3^e*13^a*17^b*19^c*t^(h+1)*s^(i+1)*p^(j+1)*q^l) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    have ok : allowed (z+1) := by
      by_contra bad
      exact tiny ht tl hs ts hp sp hq pq (by simp only [gaps,List.mem_cons,List.not_mem_nil]; unfold allowed at bad; omega)
        lt eq
    obtain ⟨T,hT,eT⟩ := cov (z+1) bound ok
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


end OMA.Weird131719

open OMA.Weird131719

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  change closes [(3,2,false),(13,1,false),(17,1,false),(19,1,false)] 25 4
  rintro xs ys ⟨hx,hy,hlen⟩
  obtain ⟨⟨t,h⟩,ys,rfl,len₁⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨s,i⟩,ys,rfl,len⟩ := List.length_eq_succ_iff.mp len₁
  obtain ⟨⟨p,j⟩,⟨q,l⟩,rfl⟩ := List.length_eq_two.mp len
  simp only [after, List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨tl, _, ht, _, hh, ts, _, hs₀, _, hi, sp, _, hp, _, hj, pq, _, hq, _, hl, _⟩ := hy
  obtain ⟨f,_,rfl,hx₁⟩ := free_slot hx
  obtain ⟨a,_,rfl,hx₂⟩ := free_slot hx₁
  obtain ⟨b,_,rfl,hx₃⟩ := free_slot hx₂
  obtain ⟨c,_,rfl,hx₄⟩ := free_slot hx₃
  obtain rfl := List.forall₂_nil_left_iff.mp hx₄
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  unfold excludes
  intro _
  dsimp only
  intro hs hw hd
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← mul_assoc] at hs hw hd
  exact not_weird (f:=f) (a:=a) (b:=b) (c:=c) (h:=h) (i:=i) (j:=j) (l:=l)
    ht tl hs₀ ts hp sp hq pq hs hw hd
