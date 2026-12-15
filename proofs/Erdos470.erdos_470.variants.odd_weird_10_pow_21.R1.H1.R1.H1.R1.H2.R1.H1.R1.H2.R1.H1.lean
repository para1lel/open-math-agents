import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

/- Write n=bq and b=3·5²·7^(e+1)·p^(a+1)·r^(h+1) with 7<p<r<q.
The proper divisors of 525 cover half their sum apart from 2,14,17.
At each lift, one of two representatives of a residue gives a safe
quotient. Symmetry gives the interval and gap assumptions with L=18,
g=2. Thus the excess is 2 or 14, by reduction modulo four.

Euler bounds control p and r. The final test uses the exact equality
(2b−σ(b))q=σ(b)−z for each of the two possible excesses z. -/

namespace OMA.Weird525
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
private theorem first_power {p i : ℕ} (hp : p.Prime) : p ≤ p^(i+1) := by
  simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ i+1)

private def valid (p : ℕ) := p%2 ≠ 0 ∧ p%3 ≠ 0 ∧ p%5 ≠ 0 ∧ p%7 ≠ 0

private instance (p : ℕ) : Decidable (valid p) := by unfold valid; infer_instance


private def first (e : ℕ) := 75*7^(e+1)
private def sum1 (e : ℕ) := 124*geom 7 (e+1)
private def middle (e p a : ℕ) := first e * p^(a+1)
private def sum2 (e p a : ℕ) := sum1 e * geom p (a+1)
private def final (e p a r h : ℕ) := middle e p a * r^(h+1)
private def sum3 (e p a r h : ℕ) := sum2 e p a * geom r (h+1)

-- The only possible last prime q satisfies (2*b - s)*q = s-z.
private def lastOK (b s z : ℕ) :=
  let d := 2*b-s
  let t := (s-z)/d
  d*t+z ≠ s ∨ b*t ≥ 10^21

private instance (b s z : ℕ) : Decidable (lastOK b s z) := by unfold lastOK; dsimp; infer_instance

private def tailOK (m g r : ℕ) :=
  10^21 ≤ m*r*r ∨ g*r^2 ≤ 2*m*(r-1)^2 ∨ ¬valid r ∨
    ∀ h ∈ range 14,
      let b := m*r^(h+1)
      let s := g*geom r (h+1)
      10^21 ≤ b*r ∨ 2*b ≤ s ∨ lastOK b s 2 ∧ lastOK b s 14

private instance (m g r : ℕ) : Decidable (tailOK m g r) := by unfold tailOK; infer_instance

private def scan (m g p : ℕ) :=
  let bound := 4*m/(2*m-g)
  19*bound+36 ≤ g ∧
   (¬(Nat.gcd (2*m) g ∣ 14) ∨ ∀ r ∈ Icc (p+2) bound, tailOK m g r)

private instance (m g p : ℕ) : Decidable (scan m g p) := by unfold scan; dsimp; infer_instance

private def firstOK (e p : ℕ) :=
  ¬ valid p ∨ sum1 e*p*(p+2)*(p+4) ≤ 2*first e*(p-1)*(p+1)*(p+3) ∨
    19*p+36 ≤ sum1 e ∧ ∀ a ∈ range 15,
      10^21 ≤ middle e p a * p * p ∨ 2*middle e p a ≤ sum2 e p a ∨
      scan (middle e p a) (sum2 e p a) p

private instance (e p : ℕ) : Decidable (firstOK e p) := by unfold firstOK; infer_instance

set_option maxRecDepth 8192 in
private theorem certificate : ∀ e ∈ range 20, ∀ p ∈ Ico 11 83, firstOK e p := by decide +kernel

private theorem isvalid {p : ℕ} (hp : p.Prime) (lo : 11 ≤ p) : valid p := by
  have aux : ∀ d : ℕ, 2 ≤ d → d < p → p%d ≠ 0 := by
    intro d a b h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with e|e <;> omega
  exact ⟨aux 2 (by decide) (by omega),aux 3 (by decide) (by omega),
    aux 5 (by decide) (by omega),aux 7 (by decide) (by omega)⟩

private theorem geom_floor (p i : ℕ) : p^i ≤ geom p i := by
  cases i <;> simp [geom]

private theorem den_step {g m : ℕ} (den : 3*m ≤ 2*g) (p i : ℕ) :
    3*(m*p^i) ≤ 2*(g*geom p i) := by
  rw [← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul den (geom_floor p i)

private theorem den1 (e : ℕ) : 3*first e ≤ 2*sum1 e :=
  den_step (by decide : 3*75 ≤ 2*124) 7 (e+1)

private theorem close_last {b s z q : ℕ} (df : s < 2*b) (lt : b*q < 10^21)
    (eq : s*(q+1) = 2*(b*q)+z) (ok : lastOK b s z) : False := by
  have h : (2*b-s)*q+z=s := by
    rw [Nat.sub_mul]
    have le := Nat.mul_le_mul_right q df.le
    rw [mul_add,mul_one,← mul_assoc] at eq
    omega
  have d : 0 < 2*b-s := by omega
  have t : (s-z)/(2*b-s) = q := by
    rw [show s-z = (2*b-s)*q by omega,Nat.mul_div_cancel_left q d]
  unfold lastOK at ok
  dsimp only at ok
  rw [t] at ok
  exact ok.elim (fun ne => ne h) lt.not_ge

-- Bounds use p,p+2,p+4 as lower estimates for the last three primes.
private theorem euler3 {m g p r q c i j : ℕ} (cl : 2 ≤ c) (cp : c ≤ p) (pr : p+2 ≤ r)
    (rq : r+2 ≤ q) (ab : 2*(m*p^i*r^j*q) < g*geom p i*geom r j*(q+1)) :
    2*m*(c-1)*(c+1)*(c+3) < g*c*(c+2)*(c+4) := by
  have l1 := geom_le cp (by omega) i
  have l2 := geom_le (by omega : c+2 ≤ r) (by omega) j
  have l3 := geom_le (by omega : c+4 ≤ q) (by omega) 1
  rw [geom,geom,pow_one,add_comm 1 q] at l3
  rw [show c+2-1 = c+1 by omega] at l2
  rw [show c+4-1 = c+3 by omega] at l3
  have c12 := mul_bound l1 l2
  have c123 := mul_bound c12 l3
  by_contra! bad
  apply ab.not_ge
  calc
    _ = g*(geom p i*geom r j*(q+1)) := by ring
    _ ≤ 2*m*(p^i*r^j*q) := by
      have D : 0 < (c-1)*(c+1)*(c+3) := by
        have : 0 < c-1 := by omega
        positivity
      apply Nat.le_of_mul_le_mul_right _ D
      calc
        _ = g*((geom p i*geom r j*(q+1))*((c-1)*(c+1)*(c+3))) := by ring
        _ ≤ g*(p^i*r^j*q*(c*(c+2)*(c+4))) := Nat.mul_le_mul_left _ c123
        _ = g*c*(c+2)*(c+4)*(p^i*r^j*q) := by ring
        _ ≤ 2*m*(c-1)*(c+1)*(c+3)*(p^i*r^j*q) := Nat.mul_le_mul_right _ bad
        _ = _ := by ring
    _ = _ := by ring

private theorem euler2 {m g r q j : ℕ} (rl : 11 ≤ r) (rq : r+2 ≤ q)
    (ab : 2*(m*r^j*q) < g*geom r j*(q+1)) : 2*m*(r-1)^2 < g*r^2 := by
  have l2 := geom_le (le_refl r) (by omega) j
  have l3 := geom_le (by omega : r ≤ q) (by omega) 1
  rw [geom,geom,pow_one,add_comm 1 q] at l3
  have c23 := mul_bound l2 l3
  by_contra! bad
  apply ab.not_ge
  calc
    _ = g*(geom r j*(q+1)) := by ring
    _ ≤ 2*m*(r^j*q) := by
      have D : 0 < (r-1)*(r-1) := by
        have : 0 < r-1 := by omega
        positivity
      apply Nat.le_of_mul_le_mul_right _ D
      simp only [pow_two] at bad
      calc
        _ = g*((geom r j*(q+1))*((r-1)*(r-1))) := by ring
        _ ≤ g*(r^j*q*(r*r)) := Nat.mul_le_mul_left _ c23
        _ = g*(r*r)*(r^j*q) := by ring
        _ ≤ 2*m*((r-1)*(r-1))*(r^j*q) := Nat.mul_le_mul_right _ bad
        _ = _ := by ring
    _ = _ := by ring

private theorem first_lt {e p r q a h : ℕ} (pr : p+2 ≤ r) (rq : r+2 ≤ q)
    (ab : 2*(final e p a r h*q) < sum3 e p a r h*(q+1)) : p < 83 := by
  by_contra! bad
  have h0 := euler3 (m:=first e) (g:=sum1 e) (i:=a+1) (j:=h+1) (by decide : 2 ≤ 83) bad pr rq ab
  have lim := geom_le (le_refl 7) (by decide) (e+1)
  unfold first sum1 at h0
  omega

private theorem bounds {e p r q a h : ℕ} (lp : 11 ≤ p) (pr : p+2 ≤ r)
    (rq : r+2 ≤ q) (lt : final e p a r h*q < 10^21) : e < 20 ∧ a < 15 ∧ h < 14 := by
  have lr : 13 ≤ r := by omega
  have lq : 13 ≤ q := by omega
  have F : 525 ≤ first e := Nat.mul_le_mul_left 75
    (Nat.pow_le_pow_right (by decide : 0 < 7) (by omega : 1 ≤ e+1))
  have P : 11 ≤ p^(a+1) := le_trans lp (by
    simpa using Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 1 ≤ a+1))
  have R : 13 ≤ r^(h+1) := le_trans lr (by
    simpa using Nat.pow_le_pow_right (by omega : 0 < r) (by omega : 1 ≤ h+1))
  refine ⟨?_,?_,?_⟩
  · by_contra! bad
    have base : 75*7^21 ≤ first e := Nat.mul_le_mul_left 75 (Nat.pow_le_pow_right (by decide : 0 < 7) (by omega))
    exact lt.not_ge (le_trans (by decide : 10^21 ≤ 75*7^21*11*13*13)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul base P) R) lq))
  · by_contra! bad
    have large : 11^16 ≤ p^(a+1) := (Nat.pow_le_pow_left lp _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    exact lt.not_ge (le_trans (by decide : 10^21 ≤ 525*11^16*13*13)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul F large) R) lq))
  · by_contra! bad
    have large : 13^15 ≤ r^(h+1) := (Nat.pow_le_pow_left lr _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    exact lt.not_ge (le_trans (by decide : 10^21 ≤ 525*11*13^15*13)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul F P) large) lq))

private theorem upper_r {m g r : ℕ} (df : g < 2*m) (rate : 2*m*(r-1)^2 < g*r^2)
    (rl : 11 ≤ r) : r ≤ 4*m/(2*m-g) := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*m-g)).mpr
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < r)
  rw [Nat.mul_sub,Nat.sub_mul]
  rw [Nat.sub_le_iff_le_add]
  obtain ⟨t,rfl⟩ : ∃ t, r=t+1 := ⟨r-1,by omega⟩
  rw [Nat.add_sub_cancel] at rate
  nlinarith only [rate,Nat.zero_le (2*m)]

private theorem last_step {m g r q h z : ℕ} (rl : 11 ≤ r) (hr : r.Prime) (rq : r+2 ≤ q)
    (hs : h < 14) (df : g*geom r (h+1) < 2*(m*r^(h+1)))
    (lt : m*r^(h+1)*q < 10^21) (rate : 2*m*(r-1)^2 < g*r^2)
    (eq : g*geom r (h+1)*(q+1) = 2*(m*r^(h+1)*q)+z) (Z : z=2 ∨ z=14)
    (checked : tailOK m g r) : False := by
  rcases checked with bad|bad|bad|pairs
  · exact lt.not_ge (bad.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (first_power hr)) (by omega)))
  · exact rate.not_ge bad
  · exact bad (isvalid hr rl)
  rcases pairs h (mem_range.mpr hs) with bad|bad|ok
  · exact lt.not_ge (bad.trans (Nat.mul_le_mul_left _ (by omega)))
  · exact df.not_ge bad
  rcases Z with rfl|rfl
  · exact close_last df lt eq ok.1
  · exact close_last df lt eq ok.2

private theorem gcd_gap {m g r q h z : ℕ}
    (eq : g*geom r (h+1)*(q+1) = 2*(m*r^(h+1)*q)+z) (Z : z=2 ∨ z=14) :
    (2*m).gcd g ∣ 14 := by
  have left : (2*m).gcd g ∣ 2*(m*r^(h+1)*q)+z := by
    rw [← eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) _) _
  have right : (2*m).gcd g ∣ 2*(m*r^(h+1)*q) := by
    rw [← mul_assoc,← mul_assoc]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _) _
  have d : (2*m).gcd g ∣ z := (Nat.dvd_add_iff_right right).mpr left
  exact dvd_trans d (by rcases Z with rfl|rfl <;> decide)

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

private def sig (m : ℕ) := ∑ x ∈ m.properDivisors, x
private def rep (m z : ℕ) := ∃ T ⊆ m.properDivisors, ∑ x ∈ T, x = z
private def safe (z : ℕ) := z ≠ 2 ∧ z ≠ 14 ∧ z ≠ 17
private instance (z : ℕ) : Decidable (safe z) := by unfold safe; infer_instance
private def cover (m : ℕ) := ∀ z : ℕ, 2*z ≤ sig m → safe z → rep m z
private def residues (m p : ℕ) := ∀ r ∈ range p, ∃ u : ℕ, u ≤ p+34 ∧ u%p = r ∧ rep m u ∧ rep m (u+p)

private theorem interval {m z : ℕ} (h : cover m) (hs : safe z) (hu : z+18 ≤ sig m) : rep m z := by
  by_cases lo : 2*z ≤ sig m
  · exact h z lo hs
  obtain ⟨T,ht,he⟩ := h (sig m-z) (by omega) (by unfold safe; omega)
  refine ⟨m.properDivisors \ T, sdiff_subset, ?_⟩
  have hh := sum_sdiff (f := fun x => x) ht
  change (∑ x ∈ m.properDivisors \ T, x) + ∑ x ∈ T, x = sig m at hh
  omega

private theorem residue_of_cover {m p : ℕ} (h : cover m) (hp : 0 < p)
    (size : 5*p+60 ≤ sig m) : residues m p := by
  intro r hr
  have lt := mem_range.mp hr
  let u := 18 + (r + 18*p - 18)%p
  have low : 18 ≤ u := by unfold u; omega
  have hi : u ≤ p+17 := by unfold u; have := Nat.mod_lt (r+18*p-18) hp; omega
  refine ⟨u,by omega,?_,interval h (by unfold safe; omega) (by omega),
    interval h (by unfold safe; omega) (by omega)⟩
  unfold u
  rw [Nat.add_mod_mod,show 18 + (r+18*p-18) = r+18*p by omega,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lt]

private theorem seed : cover 525 := by
  have check : ∀ z ∈ range 234, safe z → possible [1, 3, 5, 7, 15, 21, 25, 35, 75, 105, 175] z = true := by decide +kernel
  intro z lo hs
  have eq : sig 525 = 467 := by decide +kernel
  obtain ⟨T,ht,he⟩ := possible_sound (by decide) (check z (mem_range.mpr (by omega)) hs)
  exact ⟨T,ht.trans (by decide +kernel),he⟩

private theorem reserve7 : residues 75 7 := by
  have check : ∀ r ∈ range 7, ∃ u ∈ range 42, u%7 = r ∧
      possible [1, 3, 5, 15, 25] u = true ∧ possible [1, 3, 5, 15, 25] (u+7) = true := by decide +kernel
  intro r hr
  obtain ⟨u,hu,eq,he,hf⟩ := check r hr
  obtain ⟨T,ht,hs⟩ := possible_sound (by decide) he
  obtain ⟨V,hv,hw⟩ := possible_sound (by decide) hf
  exact ⟨u,Nat.le_of_lt_succ (mem_range.mp hu),eq,⟨T,ht.trans (by decide +kernel),hs⟩,
    V,hv.trans (by decide +kernel),hw⟩

private theorem geom_rec (p i : ℕ) : geom p (i+1) = 1+p*geom p i := by
  induction i with
  | zero => simp [geom]
  | succ i ih =>
    change geom p (i+1) + p^(i+2) = 1+p*(geom p i+p^(i+1))
    rw [ih]; ring

private theorem sig_pow {m p : ℕ} (hp : p.Prime) (cp : m.Coprime p) (i : ℕ) :
    sig (m*p^i)+m*p^i = (sig m+m) * geom p i := by
  unfold sig
  rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self,← Nat.sum_divisors_eq_sum_properDivisors_add_self,
    (cp.pow_right i).sum_divisors_mul,geom_eq hp]

private theorem sig_mono {m n : ℕ} (div : m ∣ n) (hn : 0 < n) : sig m ≤ sig n := by
  have sub : m.properDivisors ⊆ n.properDivisors := by
    intro x hx
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hx
    exact Nat.mem_properDivisors.mpr ⟨dv.trans div,lt.trans_le (Nat.le_of_dvd hn div)⟩
  exact sum_le_sum_of_subset sub

-- Consecutive quotient choices avoid the isolated holes 2,14 and 17.
private theorem lift {m p i : ℕ} (hm : 0 < m) (hp : p.Prime) (lo : 7 ≤ p) (cp : m.Coprime p)
    (res : residues m p) (size : 5*p+60 ≤ sig (m*p^i)) (den : m ≤ 2*sig (m*p^i))
    (h : cover (m*p^i)) : cover (m*p^(i+1)) := by
  have pp := hp.pos
  have st : sig (m*p^(i+1)) = sig m + m + p*sig (m*p^i) := by
    have a := sig_pow hp cp (i+1)
    have b := sig_pow hp cp i
    rw [geom_rec] at a
    have c := congrArg (p*·) b
    apply Nat.add_right_cancel (m:=m*p^(i+1))
    rw [a]
    calc
      _ = sig m + m + p*((sig m + m)*geom p i) := by ring
      _ = _ := by rw [← c]; ring
  have mono := sig_mono (dvd_mul_right m (p^i)) (by positivity)
  rw [show m*p^(i+1) = m*p^i*p by ring] at st ⊢
  intro z ub safez
  have sub : (m*p^i).properDivisors ⊆ (m*p^i*p).properDivisors := by
    intro d hd
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dv _,lt.trans_le (Nat.le_mul_of_pos_right _ pp)⟩
  by_cases low : z+18 ≤ sig (m*p^i)
  · obtain ⟨T,ht,he⟩ := interval h safez low
    exact ⟨T,ht.trans sub,he⟩
  obtain ⟨u,hu,eu,l0,l1⟩ := res (z%p) (mem_range.mpr (Nat.mod_lt _ pp))
  have uz : u ≤ z := by omega
  obtain ⟨d,hd⟩ := Nat.modEq_iff_dvd' uz |>.mp (show Nat.ModEq p u z from eu)
  have eq : u+p*d = z := by omega
  have dl : 4 ≤ d := by
    by_contra! bad
    have := Nat.mul_le_mul_left p (by omega : d ≤ 3)
    omega
  have du : d+18 ≤ sig (m*p^i) := by
    by_contra! bad
    have h1 := Nat.mul_le_mul_left p (by omega : 2*d ≥ sig (m*p^i) + sig (m*p^i)/2 + 1)
    have h2 := Nat.mul_le_mul_right (sig (m*p^i)/2) lo
    rw [mul_add,mul_add,mul_left_comm p 2 d] at h1
    omega
  have aux : ∃ a k : ℕ, rep m a ∧ rep (m*p^i) k ∧ a+p*k=z := by
    by_cases hsafe : safe d
    · exact ⟨u,d,l0,interval h hsafe du,eq⟩
    · refine ⟨u+p,d-1,l1,interval h (by unfold safe at *; omega) (by omega),?_⟩
      rw [add_assoc,show p+p*(d-1) = p*d by nlinarith only [congrArg (p*·) (show 1+(d-1)=d by omega)]]; exact eq
  obtain ⟨a,k,⟨U,hU,eU⟩,⟨T,ht,et⟩,ek⟩ := aux
  have dis : Disjoint U (T.image (p*·)) := by
    refine disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx'
    have dv := dvd_trans (dvd_mul_right p y) (Nat.mem_properDivisors.mp (hU hx)).1
    exact hp.not_dvd_one (by simpa [cp.symm.gcd_eq_one] using Nat.dvd_gcd (dvd_refl _) dv)
  refine ⟨U ∪ T.image (p*·), union_subset ?_ ?_, ?_⟩
  · intro x hx
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp (hU hx)
    exact sub (Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dv _,lt.trans_le
      (Nat.le_mul_of_pos_right _ (pow_pos pp _))⟩)
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [mul_comm p y]
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp (ht hy)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dv p,Nat.mul_lt_mul_of_pos_right lt pp⟩
  · rw [sum_union dis,sum_image]
    · rw [eU,← Finset.mul_sum T (fun x => x) p,et,ek]
    · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left pp e

private theorem grow_cover {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (lo : 7 ≤ p)
    (cp : m.Coprime p) (sz : 5*p+60 ≤ sig m) (dn : m ≤ 2*sig m) (h : cover m) (i : ℕ) :
    cover (m*p^i) := by
  have pp := hp.pos
  induction i with
  | zero => simpa using h
  | succ i ih =>
    have le := sig_mono (dvd_mul_right m (p^i)) (by positivity)
    exact lift hm hp lo cp (residue_of_cover h pp sz) (by omega) (by omega) ih

private theorem seed_powers (e : ℕ) : cover (first e) := by
  induction e with
  | zero => exact seed
  | succ e ih =>
    have le : 467 ≤ sig (first e) := by
      rw [show 467 = sig 525 by decide +kernel]
      exact sig_mono ⟨7^e,by unfold first; ring⟩ (by unfold first; positivity)
    unfold first at le
    exact lift (by decide) (by decide) (by decide) (by decide) reserve7 (by omega) (by omega) ih

private theorem sides {m z : ℕ} (h : cover m) (ub : z ≤ sig m)
    (lo : safe z) (hi : safe (sig m-z)) : rep m z := by
  by_cases k : 2*z ≤ sig m
  · exact h z k lo
  obtain ⟨T,ht,hT⟩ := h (sig m-z) (by omega) hi
  refine ⟨m.properDivisors \ T, sdiff_subset, ?_⟩
  have hh := sum_sdiff (f:=fun x => x) ht
  change (∑ x ∈ m.properDivisors \ T, x) + ∑ x ∈ T, x = sig m at hh
  omega

private def intRep (m : ℕ) (z : ℤ) := ∃ T ⊆ m.properDivisors, (∑ x ∈ T, (x : ℤ)) = z

private theorem close_gap {m : ℕ} (z : ℤ) (h : cover m) (ub : 0 ≤ z) (le : z ≤ sig m)
    (lo : safe z.toNat) (hi : safe (sig m-z.toNat)) : intRep m z := by
  obtain ⟨T,ht,e⟩ := sides h (by omega : z.toNat ≤ sig m) lo hi
  refine ⟨T,ht,?_⟩
  rw [← Nat.cast_sum,e,Int.toNat_of_nonneg ub]

private theorem excess_gap {m : ℕ} {E G : ℤ} (h : cover m) (sz : 467 ≤ sig m)
    (defic : sig m + 2 ≤ m) (npos : 0 < E) (rem : ∃ x : ℤ, E = 4*x + 2)
    (no : ¬ ∃ T ⊆ m.divisors, (∑ x ∈ T, (x : ℤ)) = E)
    (cond : ∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2*g+1)*(2*L+8*g+8) ≤ (sig m : ℤ) →
      2 ≤ (m : ℤ)-sig m → (∀ y : ℤ, L ≤ y → y ≤ (sig m : ℤ)-L → intRep m y) →
      (∀ k : ℤ, 0 ≤ k → k < sig m → ∃ i : ℤ, intRep m i ∧ k-g < i ∧ i ≤ k) →
      E < L ∧ G < L) : E = 2 ∨ E = 14 := by
  have h0 : E < 18 := by
    refine (cond 18 2 (by decide) (by decide) (by omega) (by omega) ?_ ?_).1
    · intro y yl yu
      exact close_gap y h (by omega) (by omega) (by unfold safe; omega) (by unfold safe; omega)
    · intro k kp kl
      by_cases S : safe k.toNat ∧ safe (sig m-k.toNat)
      · exact ⟨k,close_gap k h kp (by omega) S.1 S.2,by omega,le_rfl⟩
      · unfold safe at S
        exact ⟨k-1,close_gap (k-1) h (by omega) (by omega) (by unfold safe; omega)
          (by unfold safe; omega),by omega,by omega⟩
  rcases rem with ⟨x,hx⟩
  by_contra! bad
  obtain ⟨T,ht,eq⟩ := close_gap E h (by omega) (by omega) (by unfold safe; omega) (by unfold safe; omega)
  exact no ⟨T,ht.trans Nat.properDivisors_subset_divisors,eq⟩

private theorem room {x y p : ℕ} (sx : sig x + x = y) (large : 525 ≤ x)
    (dn : 3*x ≤ 2*y) (avail : 19*p+36 ≤ y) :
    5*p+60 ≤ sig x ∧ x ≤ 2*sig x := by omega

private theorem cop_first {e p : ℕ} (hp : p.Prime) (lp : 11 ≤ p) : (first e).Coprime p := by
  refine coprime_step (by decide : Nat.Prime 7) hp (by omega) ?_ _
  change (3*5^2).Coprime p
  refine coprime_step (by decide : Nat.Prime 5) hp (by omega) ?_ _
  exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
    (fun h => (by omega : 3<p).ne ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h))

private theorem sum_first (e : ℕ) : sig (first e) + first e = sum1 e := by
  unfold first sum1
  rw [sig_pow (by decide : Nat.Prime 7) (by decide : Nat.Coprime 75 7),
    show sig 75+75 = 124 by decide +kernel]

private theorem sum_middle {e p a : ℕ} (hp : p.Prime) (lp : 11 ≤ p) :
    sig (middle e p a) + middle e p a = sum2 e p a := by
  unfold middle sum2
  rw [sig_pow hp (cop_first hp lp),sum_first]

private theorem cop_mid {e p a r : ℕ} (hp : p.Prime) (lp : 11 ≤ p) (hr : r.Prime) (pr : p+2 ≤ r) :
    (middle e p a).Coprime r := coprime_step hp hr (by omega) (cop_first hr (by omega)) _

private theorem sum_final {e p a r h : ℕ} (hp : p.Prime) (lp : 11 ≤ p)
    (hr : r.Prime) (pr : p+2 ≤ r) : sig (final e p a r h) + final e p a r h = sum3 e p a r h := by
  unfold final sum3
  rw [sig_pow hr (cop_mid hp lp hr pr),sum_middle hp lp]

private theorem factor_four (e p a r h : ℕ) : 4 ∣ sum3 e p a r h := by
  unfold sum3 sum2 sum1
  repeat first | exact (by decide : 4 ∣ (124 : ℕ)) | apply dvd_mul_of_dvd_left

private theorem eq_last {b s q : ℕ} {E : ℤ} (odd : Odd (b*q)) (fac : 4 ∣ s)
    (eq : ((s*(q+1) : ℕ) : ℤ) = 2*((b*q : ℕ) : ℤ)+E) : ∃ x : ℤ, E = 4*x + 2 := by
  have f := dvd_mul_of_dvd_left fac (q+1)
  obtain ⟨w,hw⟩ := f
  obtain ⟨t,ht⟩ := odd
  exact ⟨(w:ℤ)-t-1,by omega⟩

set_option maxHeartbeats 1200000 in
private theorem solve {e p a r h q : ℕ} {E G : ℤ}
    (proof : ∀ e ∈ range 20, ∀ p ∈ Ico 11 83, firstOK e p)
    (hp : p.Prime) (lp : 11 ≤ p) (hr : r.Prime) (pr : p+2 ≤ r) (rq : r+2 ≤ q)
    (lt : final e p a r h*q < 10^21) (odd : Odd (final e p a r h*q))
    (df : sum2 e p a < 2*middle e p a) (dfb : sum3 e p a r h < 2*final e p a r h)
    (pos : 0 < E) (eq : ((sum3 e p a r h*(q+1) : ℕ) : ℤ) = 2*((final e p a r h*q : ℕ) : ℤ)+E)
    (no : ¬ ∃ T ⊆ (final e p a r h).divisors, (∑ x ∈ T, (x : ℤ)) = E)
    (cond : ∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2*g+1)*(2*L+8*g+8) ≤ (sig (final e p a r h) : ℤ) →
      2 ≤ (final e p a r h : ℤ)-sig (final e p a r h) →
      (∀ y : ℤ, L ≤ y → y ≤ (sig (final e p a r h) : ℤ)-L → intRep (final e p a r h) y) →
      (∀ k : ℤ, 0 ≤ k → k < sig (final e p a r h) → ∃ i : ℤ, intRep (final e p a r h) i ∧ k-g < i ∧ i ≤ k) →
      E < L ∧ G < L) : False := by
  have lr : 11 ≤ r := by omega
  have pp := hp.pos
  have rp := hr.pos
  have fp : 0 < first e := by unfold first; positivity
  have mp : 0 < middle e p a := by unfold middle; positivity
  have bp : 0 < final e p a r h := by unfold final; positivity
  have ab : 2*(final e p a r h*q) < sum3 e p a r h*(q+1) := by omega
  have I := first_lt pr rq ab
  obtain ⟨eb,ae,hh⟩ := bounds lp pr rq lt
  have early := euler3 (m:=first e) (g:=sum1 e) (i:=a+1) (j:=h+1) (by omega : 2 ≤ p) le_rfl pr rq ab
  obtain ⟨pc,stage⟩ := ((proof e (mem_range.mpr eb) p (mem_Ico.mpr ⟨lp,I⟩)).resolve_left
    (not_not.mpr (isvalid hp lp))).resolve_left early.not_ge
  have mpower := first_power (i:=h) hr
  have small : middle e p a * p * p < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (le_trans (by omega : p ≤ r) mpower)) (by omega)) lt
  obtain ⟨rc,tail⟩ := ((stage a (mem_range.mpr ae)).resolve_left small.not_ge).resolve_left df.not_ge
  have rate := euler2 (m:=middle e p a) (g:=sum2 e p a) (j:=h+1) lr rq ab
  have rb := upper_r df rate lr
  have f0 : 525 ≤ first e := Nat.mul_le_mul_left 75
    (Nat.pow_le_pow_right (by decide : 0 < 7) (by omega : 1 ≤ e+1))
  have m0 : 525 ≤ middle e p a := le_trans f0 (Nat.le_mul_of_pos_right _ (pow_pos pp _))
  obtain ⟨room1,den⟩ := room (sum_first e) f0 (den1 e) pc
  have h1 := grow_cover fp hp (by omega) (cop_first hp lp) room1 den (seed_powers e) (a+1)
  obtain ⟨room2,den'⟩ := room (p:=r) (sum_middle hp lp) m0 (den_step (den1 e) _ _) (by omega)
  have h2 := grow_cover mp hr (by omega) (cop_mid hp lp hr pr) room2 den' h1 (h+1)
  have sig0 : 467 ≤ sig (final e p a r h) := by
    rw [show 467 = sig 525 by decide +kernel]
    apply sig_mono _ bp
    exact ⟨7^e*p^(a+1)*r^(h+1),by unfold final middle first; ring⟩
  have diff : sig (final e p a r h) + 2 ≤ final e p a r h := by
    have sm := sum_final (e:=e) (a:=a) (h:=h) hp lp hr pr
    obtain ⟨g,hg⟩ := factor_four e p a r h
    omega
  have gap := excess_gap h2 sig0 diff pos (eq_last odd (factor_four e p a r h) eq) no cond
  let z := E.toNat
  have hz : z = 2 ∨ z = 14 := by unfold z; omega
  have ez : sum3 e p a r h*(q+1) = 2*(final e p a r h*q)+z := by unfold z; omega
  have dv := gcd_gap (m:=middle e p a) (g:=sum2 e p a) (r:=r) (h:=h) ez hz
  have ok := (tail.resolve_left (not_not.mpr dv)) r (mem_Icc.mpr ⟨pr,rb⟩)
  exact last_step lr hr rq hh dfb lt rate ez hz ok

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

private theorem decompose {b q : ℕ} (f3 : b.factorization 3 ≤ 1) (h5 : 5 ∣ b)
    (f5 : b.factorization 5 = 2) (cnt : (b*q).primeFactors.card = 6) (h7 : 7 ∣ b)
    (bb : 1 < b) (hq : q.Prime) (cop : b.Coprime q)
    (order : ∀ p ∈ b.primeFactors, p < q) (odd : Odd (b*q)) (dv : 3 ∣ b*q) :
    ∃ e p a r h : ℕ, p.Prime ∧ 11 ≤ p ∧ r.Prime ∧ p+2 ≤ r ∧ r+2 ≤ q ∧ b = final e p a r h := by
  have bp : 0 < b := by omega
  have q7 := order 7 (Nat.mem_primeFactors.mpr ⟨by decide,h7,bp.ne'⟩)
  have h3 : 3 ∣ b := ((by decide : Nat.Prime 3).dvd_mul.mp dv).resolve_right
    (fun h => (by omega : 3 < q).ne ((Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h))
  have f3' : b.factorization 3 = 1 := le_antisymm f3 ((by decide : Nat.Prime 3).dvd_iff_one_le_factorization bp.ne' |>.mp h3)
  rw [Nat.primeFactors_mul bp.ne' hq.ne_zero,card_union_of_disjoint cop.disjoint_primeFactors,
    show q.primeFactors={q} by simpa using Nat.primeFactors_prime_pow (by decide : 1 ≠ (0:ℕ)) hq,card_singleton] at cnt
  let L := b.primeFactors.sort (· ≤ ·)
  have len : L.length = 5 := (Finset.length_sort _).trans (by omega)
  have ord : L.Pairwise (· < ·) := b.primeFactors.sortedLT_sort.pairwise
  have prod : b = (L.map fun i => i^b.factorization i).prod := by
    rw [← List.prod_toFinset _ (Finset.sort_nodup _ _),Finset.sort_toFinset]
    exact Nat.prod_primeFactors_pow_factorization bp.ne'
  have hi : ∀ i ∈ L, i.Prime ∧ Odd i ∧ 0 < b.factorization i := by
    intro i hs
    obtain ⟨hp,di,_⟩ := Nat.mem_primeFactors.mp ((Finset.mem_sort _).mp hs)
    refine ⟨hp,hp.odd_of_ne_two ?_,(hp.dvd_iff_one_le_factorization bp.ne').mp di⟩
    rintro rfl; exact odd.not_two_dvd_nat (dvd_mul_of_dvd_left di q)
  have mem : ∀ p, Nat.Prime p → p ∣ b → p ∈ L := fun p hp hd =>
    (Finset.mem_sort _).mpr (Nat.mem_primeFactors.mpr ⟨hp,hd,bp.ne'⟩)
  have l3 := mem 3 (by decide) h3
  have l5 := mem 5 (by decide) h5
  have l7 := mem 7 (by decide) h7
  have ltq : ∀ p ∈ L, p < q := fun p hd => order p ((Finset.mem_sort _).mp hd)
  obtain ⟨x,xs,hs⟩ := List.exists_cons_of_ne_nil (by intro h; simp [h] at len : L ≠ [])
  rw [hs] at len ord hi prod l3 l5 l7 ltq
  have first3 : x=3 := by
    have le : x ≤ 3 := (List.mem_cons.mp l3).elim (fun e => e.ge) (fun t => ((List.pairwise_cons.mp ord).1 _ t).le)
    have hx := (hi x (by simp)).1.two_le
    obtain ⟨j,hj⟩ := (hi x (by simp)).2.1
    omega
  subst x
  obtain ⟨y,ys,hy,yl,oy,iy⟩ := split_at ord hi (by intro h; simp [h] at len)
  subst xs
  have fy : y=5 := by
    have in5 := (List.mem_cons.mp l5).resolve_left (by decide)
    have le : y ≤ 5 := (List.mem_cons.mp in5).elim (fun e => e.ge) (fun t => ((List.pairwise_cons.mp oy).1 _ t).le)
    omega
  subst y
  obtain ⟨w,ws,hw,wl,ow,iw⟩ := split_at oy iy (by intro h; simp [h] at len)
  subst ys
  have fw : w=7 := by
    have in7 := (List.mem_cons.mp ((List.mem_cons.mp l7).resolve_left (by decide))).resolve_left (by decide)
    have le : w ≤ 7 := (List.mem_cons.mp in7).elim (fun e => e.ge) (fun t => ((List.pairwise_cons.mp ow).1 _ t).le)
    omega
  subst w
  obtain ⟨p,ps,he,pl,op,ip⟩ := split_at ow iw (by intro h; simp [h] at len)
  subst ws
  obtain ⟨r,rs,hr,rl,_,ir⟩ := split_at op ip (by intro h; simp [h] at len)
  subst ps
  have nil : rs=[] := by simp at len; exact len
  subst rs
  obtain ⟨hp,_,ea⟩ := ip p (by simp)
  obtain ⟨hr,ro,eh⟩ := ir r (by simp)
  have ee := (iw 7 (by simp)).2.2
  have lp : 11 ≤ p := by
    by_contra! bad
    exact (show ∀ i ∈ Ico 9 11, ¬Nat.Prime i by decide) p (mem_Ico.mpr ⟨pl,bad⟩) hp
  have lq := ltq r (by simp)
  obtain ⟨x,hx⟩ := ro
  obtain ⟨y,hy⟩ := hq.odd_of_ne_two (by omega)
  refine ⟨b.factorization 7-1,p,b.factorization p-1,r,b.factorization r-1,hp,lp,hr,rl,by omega,?_⟩
  simp only [final,middle,first,Nat.sub_add_cancel ee,Nat.sub_add_cancel ea,Nat.sub_add_cancel eh]
  simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,f3',f5,pow_one,
    mul_assoc,show 75=3*5^2 by decide] using prod

private theorem sigma_lt {n d : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : ∑ x ∈ d.divisors, x < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd,lt⟩)
  unfold Nat.Deficient at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega

private theorem finish {b q : ℕ} (proof : ∀ e ∈ range 20, ∀ p ∈ Ico 11 83, firstOK e p)
    (f3 : b.factorization 3 ≤ 1) (h5 : 5 ∣ b) (f5 : b.factorization 5 = 2)
    (cnt : (b*q).primeFactors.card = 6) (h7 : 7 ∣ b) (bb : 1 < b) (hq : q.Prime) (cop : b.Coprime q)
    (order : ∀ p ∈ b.primeFactors, p < q) (lt : b*q < 10^21) (odd : Odd (b*q))
    (hd : ∀ d ∈ (b*q).properDivisors, d.Deficient) (dv : 3 ∣ b*q) {E G : ℤ}
    (eq : (ArithmeticFunction.sigma 1 (b*q) : ℤ) = 2*((b*q : ℕ) : ℤ)+E)
    (no : ¬ ∃ T ⊆ b.divisors, (∑ x ∈ T, (x : ℤ)) = E) (pos : 0 < E)
    (cond : ∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2*g+1)*(2*L+8*g+8) ≤ (sig b : ℤ) →
      2 ≤ (b : ℤ)-sig b →
      (∀ y : ℤ, L ≤ y → y ≤ (sig b : ℤ)-L → intRep b y) →
      (∀ k : ℤ, 0 ≤ k → k < sig b → ∃ i : ℤ, intRep b i ∧ k-g < i ∧ i ≤ k) →
      E < L ∧ G < L) : False := by
  obtain ⟨e,p,a,r,h,hp,lp,hr,pr,rq,rfl⟩ := decompose f3 h5 f5 cnt h7 bb hq cop order odd dv
  have bm : 0 < middle e p a := by have := hp.pos; unfold middle first; positivity
  have rp := hr.pos
  have grow : middle e p a < final e p a r h :=
    lt_mul_of_one_lt_right bm (one_lt_pow₀ hr.one_lt (by omega : h+1 ≠ 0))
  have lq := lt_mul_of_one_lt_right (by omega : 0 < final e p a r h) hq.one_lt
  have sb : ∑ d ∈ (final e p a r h).divisors, d = sum3 e p a r h := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact sum_final hp lp hr pr
  have dfb : sum3 e p a r h < 2*final e p a r h := by
    rw [← sb]
    exact sigma_lt hd (dvd_mul_right ..) lq
  have df : sum2 e p a < 2*middle e p a := by
    rw [← sum_middle hp lp, sig,← Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact sigma_lt hd (dvd_mul_of_dvd_left (dvd_mul_right ..) _) (grow.trans lq)
  have sq : ∑ d ∈ q.divisors, d = q+1 := by
    have gg := geom_eq hq 1
    rw [pow_one] at gg
    rw [gg,geom,geom,zero_add,pow_one,add_comm]
  rw [ArithmeticFunction.sigma_one_apply,cop.sum_divisors_mul,sb,sq] at eq
  exact solve proof hp lp hr pr rq lt odd df dfb pos eq no cond

end OMA.Weird525

open OMA.Weird525

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro b q f3 h5 f5 cnt h7 bb hq _ cop order n lt odd _ hd dv _ E P R G no _ pos cond
  exfalso
  refine finish (E:=E) (G:=G) certificate f3 h5 f5 cnt h7 bb hq cop order lt odd hd dv ?_ no pos ?_
  · unfold E n
    omega
  · unfold P at cond
    rw [← Nat.cast_sum] at cond
    exact cond
