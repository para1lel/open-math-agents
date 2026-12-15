import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

/-
Sort the ten prime factors and recover their positive exponents. The first
five supplied alternatives leave just 3,5,17,19,23,37 and four larger
primes. We handle the full 37 branch independently of the remaining cuts.

Start the proper-divisor sum intervals with 255·19·23, and reserve small
representatives modulo a prime when raising its exponent. Of the initial
gaps only 30 can be an excess, by divisibility of the divisor sum by 24.
For that case, the size bound leaves 141 initial exponent choices. Test
each σ(M)σ(X) = 2MX + 30 by ordered Euler bounds and by reducing modulo
σ(M), extending M with the next larger prime power when necessary.

Credit @para1lel. The numerical bound is due to Fang (arXiv:2207.12906).
-/

open Finset
namespace OMA.Weird1703Root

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

private def candidates : List ℕ := [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179]
private def first (t : ℕ) := (candidates.find? (fun v => decide (t ≤ v))).getD t

private theorem cand {p : ℕ} (hp : p.Prime) (lo : 17 ≤ p) (hi : p ≤ 179) : p ∈ candidates :=
  (show ∀ v ∈ Icc 17 179, Nat.Prime v → v ∈ candidates by decide +kernel)
    p (mem_Icc.mpr ⟨lo,hi⟩) hp

private theorem first_le {t p : ℕ} (hp : p.Prime) (bt : 17 ≤ t) (tp : t ≤ p) :
    t ≤ first t ∧ first t ≤ p := by
  by_cases h : 179 < t
  · have e : candidates.find? (fun v => decide (t ≤ v)) = none := by
      rw [List.find?_eq_none]
      intro x hx
      have hx' := (show ∀ n ∈ candidates, n ≤ 179 by decide +kernel) x hx
      simp [show ¬t ≤ x by omega]
    simp [first,e,tp]
  have f := (show ∀ x ∈ Icc 17 179, x ≤ first x ∧ first x ≤ 179 ∧
    ∀ y ∈ candidates, x ≤ y → first x ≤ y by decide +kernel) t (mem_Icc.mpr ⟨bt,by omega⟩)
  refine ⟨f.1,?_⟩
  by_cases b : p ≤ 179
  · exact f.2.2 p (cand hp (bt.trans tp) b) tp
  omega

private def denom : ℕ → ℕ → ℕ
  | 0,_ => 1
  | n+1,t => let p := first t; (p-1)*denom n (p+2)
private def numer : ℕ → ℕ → ℕ
  | 0,_ => 1
  | n+1,t => let p := first t; p*numer n (p+2)

private theorem den_pos (n : ℕ) {t : ℕ} (bt : 17 ≤ t) : 0 < denom n t := by
  induction n generalizing t with
  | zero => exact Nat.one_pos
  | succ n ih =>
    have he : t ≤ first t := by
      unfold first
      cases h : List.find? _ candidates with
      | none => exact le_rfl
      | some a =>
        have e : decide (t ≤ a) = true := List.find?_some (p := fun v => decide (t ≤ v)) h
        exact of_decide_eq_true e
    rw [denom]
    exact Nat.mul_pos (by omega) (ih (by omega))

private def Profile (n p x y : ℕ) := ∀ t, 17 ≤ t → t ≤ p →
  numer n t ≤ x ∧ y*denom n t ≤ x*numer n t

private theorem profile_last {p : ℕ} (hp : p.Prime) (i : ℕ) :
    Profile 1 p (p^(i+1)) (geom p (i+1)) := by
  intro t bt tp
  obtain ⟨lo,up⟩ := first_le hp bt tp
  simp only [numer,denom,mul_one]
  exact ⟨up.trans (first_power hp),geom_le up (by omega) _⟩

private theorem profile_cons {p q n x y : ℕ} (hp : p.Prime) (pq : p+2 ≤ q)
    (i : ℕ) (h : Profile n q x y) : Profile (n+1) p (p^(i+1)*x) (geom p (i+1)*y) := by
  intro t bt tp
  obtain ⟨lo,up⟩ := first_le hp bt tp
  obtain ⟨a,b⟩ := h (first t+2) (by omega) (by omega)
  rw [numer,denom]
  exact ⟨Nat.mul_le_mul (up.trans (first_power hp)) a,mul_bound (geom_le up (by omega) _) b⟩

private def mass (u v w a b c d : ℕ) := 15*17^(a+1)*u^(b+1)*v^(c+1)*w^(d+1)
private def coeff (u v w a b c d : ℕ) := 24*geom 17 (a+1)*geom u (b+1)*geom v (c+1)*geom w (d+1)

private def blocks (m s c z : ℕ) : Prop :=
  0 < (c*z)%s ∧ (c*(2*m))%s * (10^21/m) + (c*z)%s < s

private instance (m s c z : ℕ) : Decidable (blocks m s c z) := by unfold blocks; infer_instance

-- The inverse is used only to find witnesses. The modular equalities are checked below.
private def inv (a b : ℕ) : ℕ :=
  if h : 1 < a then b - (inv (b%a) a * b - 1) / a else 1
termination_by a
decreasing_by exact Nat.mod_lt _ (by omega)

private def blocked (m g z : ℕ) : Bool :=
  let d := (2*m).gcd g
  let w := g/d
  decide (¬ d ∣ z) || decide (blocks m g (inv ((2*m/d)%w) w) z)

private def prune (n t m g : ℕ) := 10^21 ≤ m*numer n t ∨ g*numer n t ≤ 2*m*denom n t
private instance (n t m g : ℕ) : Decidable (prune n t m g) := by unfold prune; infer_instance

private def terminal (m g z : ℕ) :=
  let q := 2*m/(2*m-g)
  (q-1)*(2*m-g)+z < g ∧ ¬ q ∣ g-z
private instance (m g z : ℕ) : Decidable (terminal m g z) := by unfold terminal; dsimp only; infer_instance

private def cap (k : ℕ) := if k=0 then 151 else if k=1 then 173 else 101

private def scan : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,t,m,g,z => decide (prune 1 t m g) || decide (2*m ≤ g) || blocked m g z || decide (terminal m g z)
  | k+1,t,m,g,z => decide (prune (k+2) t m g) || decide (2*m ≤ g) || blocked m g z ||
      (decide (prune (k+2) (cap k) m g) && candidates.all fun p =>
        decide (p < t ∨ cap k ≤ p) || decide (prune (k+2) p m g) ||
          (List.range 5).all fun i => scan k (p+2) (m*p^(i+1)) (g*geom p (i+1)) z)

private def expo : List (ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 0), (0, 0, 0, 1), (0, 0, 0, 2), (0, 0, 0, 3), (0, 0, 0, 4), (0, 0, 1, 0), (0, 0, 1, 1), (0, 0, 1, 2), (0, 0, 1, 3), (0, 0, 1, 4), (0, 0, 2, 0), (0, 0, 2, 1), (0, 0, 2, 2), (0, 0, 2, 3), (0, 0, 3, 0), (0, 0, 3, 1), (0, 0, 3, 2), (0, 0, 4, 0), (0, 0, 4, 1), (0, 0, 5, 0), (0, 1, 0, 0), (0, 1, 0, 1), (0, 1, 0, 2), (0, 1, 0, 3), (0, 1, 0, 4), (0, 1, 1, 0), (0, 1, 1, 1), (0, 1, 1, 2), (0, 1, 1, 3), (0, 1, 2, 0), (0, 1, 2, 1), (0, 1, 2, 2), (0, 1, 3, 0), (0, 1, 3, 1), (0, 1, 4, 0), (0, 2, 0, 0), (0, 2, 0, 1), (0, 2, 0, 2), (0, 2, 0, 3), (0, 2, 1, 0), (0, 2, 1, 1), (0, 2, 1, 2), (0, 2, 2, 0), (0, 2, 2, 1), (0, 2, 3, 0), (0, 3, 0, 0), (0, 3, 0, 1), (0, 3, 0, 2), (0, 3, 1, 0), (0, 3, 1, 1), (0, 3, 2, 0), (0, 4, 0, 0), (0, 4, 0, 1), (0, 4, 1, 0), (0, 5, 0, 0), (0, 6, 0, 0), (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 0, 2), (1, 0, 0, 3), (1, 0, 0, 4), (1, 0, 1, 0), (1, 0, 1, 1), (1, 0, 1, 2), (1, 0, 1, 3), (1, 0, 2, 0), (1, 0, 2, 1), (1, 0, 2, 2), (1, 0, 3, 0), (1, 0, 3, 1), (1, 0, 4, 0), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 0, 2), (1, 1, 0, 3), (1, 1, 1, 0), (1, 1, 1, 1), (1, 1, 1, 2), (1, 1, 2, 0), (1, 1, 2, 1), (1, 1, 3, 0), (1, 2, 0, 0), (1, 2, 0, 1), (1, 2, 0, 2), (1, 2, 1, 0), (1, 2, 1, 1), (1, 2, 2, 0), (1, 3, 0, 0), (1, 3, 0, 1), (1, 3, 1, 0), (1, 4, 0, 0), (1, 4, 1, 0), (1, 5, 0, 0), (2, 0, 0, 0), (2, 0, 0, 1), (2, 0, 0, 2), (2, 0, 0, 3), (2, 0, 1, 0), (2, 0, 1, 1), (2, 0, 1, 2), (2, 0, 2, 0), (2, 0, 2, 1), (2, 0, 3, 0), (2, 1, 0, 0), (2, 1, 0, 1), (2, 1, 0, 2), (2, 1, 1, 0), (2, 1, 1, 1), (2, 1, 2, 0), (2, 2, 0, 0), (2, 2, 0, 1), (2, 2, 1, 0), (2, 2, 2, 0), (2, 3, 0, 0), (2, 3, 1, 0), (2, 4, 0, 0), (3, 0, 0, 0), (3, 0, 0, 1), (3, 0, 0, 2), (3, 0, 1, 0), (3, 0, 1, 1), (3, 0, 2, 0), (3, 1, 0, 0), (3, 1, 0, 1), (3, 1, 1, 0), (3, 1, 2, 0), (3, 2, 0, 0), (3, 2, 1, 0), (3, 3, 0, 0), (4, 0, 0, 0), (4, 0, 0, 1), (4, 0, 1, 0), (4, 0, 2, 0), (4, 1, 0, 0), (4, 1, 1, 0), (4, 2, 0, 0), (5, 0, 0, 0), (5, 0, 0, 1), (5, 0, 1, 0), (5, 1, 0, 0), (6, 0, 0, 0)]

private def stage : Bool := expo.all fun ⟨a,b,c,d⟩ =>
  scan 3 39 (mass 19 23 37 a b c d) (coeff 19 23 37 a b c d) 30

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
    (lt : m*x < 10^21) (eq : g*y = 2*(m*x)+z) (ok : blocked m g z = true) : False := by
  unfold blocked at ok
  dsimp only at ok
  rcases Bool.or_eq_true_iff.mp ok with no|some
  · have nd := of_decide_eq_true no
    have u : (2*m).gcd g ∣ 2*(m*x) := by
      rw [← mul_assoc]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _
    exact nd ((Nat.dvd_add_right u).mp (eq ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) y))
  exact reject (of_decide_eq_true some) pos lt (eq ▸ dvd_mul_right g y)

private theorem survives {t p g n m x y z : ℕ} (lo : 17 ≤ t) (tp : t ≤ p)
    (lt : m*x < 10^21) (eq : g*y = 2*(m*x)+z) (pos : 0 < z) (h : Profile n p x y) :
    ¬prune n t m g := by
  obtain ⟨size,rt⟩ := h t (by omega) tp
  rintro (l|l)
  · exact lt.not_ge (l.trans (Nat.mul_le_mul_left m size))
  have H := Nat.mul_le_mul_left g rt
  have K := Nat.mul_le_mul_right x l
  rw [← mul_assoc,eq,← mul_assoc g, mul_right_comm g x] at H
  rw [mul_right_comm (2*m),mul_assoc 2 m] at K
  exact (Nat.mul_lt_mul_of_pos_right (by omega : 2*(m*x) < 2*(m*x)+z)
    (den_pos n lo)).not_ge (H.trans K)

private theorem advance {k m g p t x y z : ℕ} (pos : 0 < m) (df : g < 2*m) (tp : t ≤ p) (lo : 17 ≤ t)
    (hp : p.Prime) (zp : 0 < z) (lt : m*x < 10^21) (eq : g*y = 2*(m*x)+z)
    (rt : Profile (k+2) p x y) (check : scan (k+1) t m g z = true) {i : ℕ} (hi : i < 5) :
    scan k (p+2) (m*p^(i+1)) (g*geom p (i+1)) z = true := by
  rw [scan] at check
  rcases Bool.or_eq_true_iff.mp check with bad|check
  · rcases Bool.or_eq_true_iff.mp bad with a|b
    · rcases Bool.or_eq_true_iff.mp a with a|a
      · exact (survives (by omega : 17 ≤ t) tp lt eq zp rt (of_decide_eq_true a)).elim
      · exact (df.not_ge (of_decide_eq_true a)).elim
    · exact (unblock pos lt eq b).elim
  obtain ⟨bd,all⟩ := Bool.and_eq_true_iff.mp check
  have pu : p < cap k := by
    by_contra! h
    exact survives (by unfold cap; split_ifs <;> decide : 17 ≤ cap k) h lt eq zp rt (of_decide_eq_true bd)
  have cp := cand hp (lo.trans tp) (pu.le.trans (by unfold cap; split_ifs <;> decide))
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all p cp) with small|powers
  · rcases Bool.or_eq_true_iff.mp small with h|h
    · exact ((of_decide_eq_true h).elim tp.not_gt pu.not_ge).elim
    exact (survives (lo.trans tp) (le_refl p) lt eq zp rt (of_decide_eq_true h)).elim
  exact List.all_eq_true.mp powers i (List.mem_range.mpr hi)

private theorem geom_split (p i : ℕ) : geom p (i+1) = p*geom p i + 1 := by
  induction i with
  | zero => simp [geom,add_comm]
  | succ i ih =>
    calc
      _ = p*geom p i + 1 + p^(i+1+1) := by rw [geom,ih]
      _ = _ := by rw [geom,pow_succ p (i+1)]; ring

private theorem final {m g z p i : ℕ} (hp : p.Prime) (df : g < 2*m)
    (eq : g*geom p (i+1) = 2*(m*p^(i+1))+z) (zp : 0 < z) (h : terminal m g z) : False := by
  let q := 2*m/(2*m-g)
  have ng : 0 < 2*m-g := by omega
  have ub : p ≤ q := by
    have f := Nat.mul_le_mul_left g (geom_le (le_refl p) hp.one_lt.le (i+1))
    rw [← mul_assoc,eq] at f
    have hh := (Nat.mul_lt_mul_of_pos_right (by omega : 2*(m*p^(i+1)) < 2*(m*p^(i+1))+z)
      (by have := hp.one_lt; omega : 0 < p-1)).trans_le f
    have hi : 2*m*(p-1) < g*p := by
      refine Nat.lt_of_mul_lt_mul_left (show p^(i+1)*(2*m*(p-1)) < p^(i+1)*(g*p) from ?_)
      linarith only [hh]
    have hh' := hp.one_lt
    unfold q
    apply (Nat.le_div_iff_mul_le ng).mpr
    rw [Nat.mul_sub_left_distrib] at hi ⊢
    rw [mul_one] at hi
    rw [mul_comm p, mul_comm p]
    omega
  have lb : q ≤ p := by
    by_contra! l
    have cmp : p*(2*m-g)+z < g := (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (show p ≤ q-1 by omega)) z).trans_lt h.1
    have sm : 2*m*p+z < g*(p+1) := by
      rw [Nat.mul_sub_left_distrib] at cmp
      rw [mul_add,mul_one,mul_comm g p,mul_comm (2*m)]; omega
    have bd : p^i*(p+1) ≤ geom p (i+1) := by
      rw [geom,mul_add,mul_one,← pow_succ]
      have hb : p^i ≤ geom p i := by cases i <;> simp [geom]
      omega
    have pos : 0 < p^i := pow_pos hp.pos _
    have low := Nat.mul_le_mul_left g bd
    have zz := Nat.le_mul_of_pos_right z pos
    rw [eq,pow_succ] at low
    linarith only [low,zz,Nat.mul_lt_mul_of_pos_right sm pos]
  have pe := le_antisymm ub lb
  rw [geom_split,pow_succ] at eq
  have bv : p ∣ g-z := by
    have hsum : g-z = 2*(m*p^i)*p-g*geom p i*p := by
      have hx : g+g*geom p i*p = z+2*(m*p^i)*p := by linarith only [eq]
      omega
    rw [hsum]; exact Nat.dvd_sub (dvd_mul_left ..) (dvd_mul_left ..)
  exact h.2 (show q ∣ g-z by rw [← pe]; exact bv)

private theorem finish {m g z p i t : ℕ} (hp : p.Prime) (tp : t ≤ p) (lo : 17 ≤ t)
    (df : g < 2*m) (lt : m*p^(i+1) < 10^21) (eq : g*geom p (i+1) = 2*(m*p^(i+1))+z)
    (zp : 0 < z) (check : scan 0 t m g z = true) : False := by
  rw [scan] at check
  rcases Bool.or_eq_true_iff.mp check with bad|ok
  · rcases Bool.or_eq_true_iff.mp bad with bad|blocked
    · rcases Bool.or_eq_true_iff.mp bad with bad|bad
      · exact survives lo tp lt eq zp (profile_last hp _) (of_decide_eq_true bad)
      exact df.not_ge (of_decide_eq_true bad)
    exact unblock (by omega) lt eq blocked
  exact final hp df eq zp (of_decide_eq_true ok)

private theorem run_scan {m g z t r s p q h i j l : ℕ}
    (lo : 17 ≤ t) (hr : r.Prime) (tr : t ≤ r) (hs : s.Prime) (rs : r+2 ≤ s)
    (hp : p.Prime) (sp : s+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (hh : h < 5) (hi : i < 5) (hj : j < 5)
    (df0 : g < 2*m)
    (df1 : g*geom r (h+1) < 2*(m*r^(h+1)))
    (df2 : g*geom r (h+1)*geom s (i+1) < 2*(m*r^(h+1)*s^(i+1)))
    (df3 : g*geom r (h+1)*geom s (i+1)*geom p (j+1) < 2*(m*r^(h+1)*s^(i+1)*p^(j+1)))
    (lt : m*r^(h+1)*s^(i+1)*p^(j+1)*q^(l+1) < 10^21)
    (eq : g*geom r (h+1)*geom s (i+1)*geom p (j+1)*geom q (l+1) =
      2*(m*r^(h+1)*s^(i+1)*p^(j+1)*q^(l+1))+z)
    (zp : 0 < z) (check : scan 3 t m g z = true) : False := by
  have h1 := profile_last hq l
  have h2 := profile_cons hp pq j h1
  have h3 := profile_cons hs sp i h2
  have h4 := profile_cons hr rs h h3
  have a := advance (by omega) df0 tr lo hr zp (x:=r^(h+1)*(s^(i+1)*(p^(j+1)*q^(l+1))))
    (y:=geom r (h+1)*(geom s (i+1)*(geom p (j+1)*geom q (l+1))))
    (by simpa only [mul_assoc] using lt) (by simpa only [mul_assoc] using eq) h4 check hh
  have b := advance (by omega) df1 rs (by omega) hs zp (x:=s^(i+1)*(p^(j+1)*q^(l+1)))
    (y:=geom s (i+1)*(geom p (j+1)*geom q (l+1)))
    (by simpa only [mul_assoc] using lt) (by simpa only [mul_assoc] using eq) h3 a hi
  have c := advance (by omega) df2 sp (by omega) hp zp (x:=p^(j+1)*q^(l+1))
    (y:=geom p (j+1)*geom q (l+1))
    (by simpa only [mul_assoc] using lt) (by simpa only [mul_assoc] using eq) h2 b hj
  exact finish hq pq (by omega) df3 lt eq zp c

private def okExp (a b c d : ℕ) :=
  17^a*19^b*23^c*37^d ≤ 55226893 → (a,b,c,d) ∈ expo
private instance (a b c d : ℕ) : Decidable (okExp a b c d) := by unfold okExp; infer_instance

private theorem exp_mem {a b c d : ℕ} (h : 17^a*19^b*23^c*37^d ≤ 55226893) :
    (a,b,c,d) ∈ expo := by
  have ha : a < 7 := by
    by_contra! h0
    have lo := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 17) h0) (show 1 ≤ 19^b by exact Nat.one_le_pow _ _ (by decide))) (show 1 ≤ 23^c by exact Nat.one_le_pow _ _ (by decide))) (show 1 ≤ 37^d by exact Nat.one_le_pow _ _ (by decide)))
    norm_num at lo
    omega
  have hb : b < 7 := by
    by_contra! h0
    have lo := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ 17^a by exact Nat.one_le_pow _ _ (by decide)) (Nat.pow_le_pow_right (by decide : 0 < 19) h0)) (show 1 ≤ 23^c by exact Nat.one_le_pow _ _ (by decide))) (show 1 ≤ 37^d by exact Nat.one_le_pow _ _ (by decide)))
    norm_num at lo
    omega
  have hc : c < 6 := by
    by_contra! h0
    have lo := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ 17^a by exact Nat.one_le_pow _ _ (by decide)) (show 1 ≤ 19^b by exact Nat.one_le_pow _ _ (by decide))) (Nat.pow_le_pow_right (by decide : 0 < 23) h0)) (show 1 ≤ 37^d by exact Nat.one_le_pow _ _ (by decide)))
    norm_num at lo
    omega
  have hd : d < 5 := by
    by_contra! h0
    have lo := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ 17^a by exact Nat.one_le_pow _ _ (by decide)) (show 1 ≤ 19^b by exact Nat.one_le_pow _ _ (by decide))) (show 1 ≤ 23^c by exact Nat.one_le_pow _ _ (by decide))) (Nat.pow_le_pow_right (by decide : 0 < 37) h0))
    norm_num at lo
    omega
  exact (show ∀ a ∈ range 7, ∀ b ∈ range 7, ∀ c ∈ range 6, ∀ d ∈ range 5,
    okExp a b c d by decide +kernel) a (mem_range.mpr ha) b (mem_range.mpr hb)
      c (mem_range.mpr hc) d (mem_range.mpr hd) h

private theorem small_exp {p i : ℕ} (lb : 39 ≤ p) {k : ℕ} (e : p^i ∣ k)
    (pos : 0 < k) (ku : k ≤ 55226893) : i < 5 := by
  by_contra! bad
  have := (Nat.pow_le_pow_right (by decide : 0 < 39) bad).trans
    ((Nat.pow_le_pow_left lb _).trans (Nat.le_of_dvd pos e))
  omega

set_option maxHeartbeats 800000 in
private theorem small_check {r s p q a b c d h i j l : ℕ}
    (wr : 39 ≤ r) (hr : r.Prime) (hs : s.Prime) (rs : r+2 ≤ s) (hp : p.Prime) (sp : s+2 ≤ p)
    (hq : q.Prime) (pq : p+2 ≤ q)
    (lt : mass 19 23 37 a b c d*r^(h+1)*s^(i+1)*p^(j+1)*q^(l+1) < 10^21) :
    h < 5 ∧ i < 5 ∧ j < 5 ∧
      scan 3 39 (mass 19 23 37 a b c d) (coeff 19 23 37 a b c d) 30 = true := by
  have lb : 18107120064135 ≤ 255*19*23*37*numer 4 39 := by decide +kernel
  have h0 := (profile_cons hr rs 0 (profile_cons hs sp 0
    (profile_cons hp pq 0 (profile_last hq 0))) 39 (by omega) wr).1
  simp only [zero_add,pow_one,← mul_assoc] at h0
  have base := lb.trans (Nat.mul_le_mul_left _ h0)
  let k := 17^a*19^b*23^c*37^d*r^h*s^i*p^j*q^l
  have kp : 0 < k := by
    have := hr.pos
    have := hs.pos
    have := hp.pos
    have := hq.pos
    unfold k; positivity
  have ku : k ≤ 55226893 := by
    have step := Nat.mul_le_mul_right k base
    have he : 255*19*23*37*(r*s*p*q)*k = mass 19 23 37 a b c d*r^(h+1)*s^(i+1)*p^(j+1)*q^(l+1) := by
      unfold mass k; ring
    rw [he] at step
    exact (show ∀ t : ℕ, 18107120064135*t < 10^21 → t ≤ 55226893 by intro; omega) k (step.trans_lt lt)
  have prefDv : 17^a*19^b*23^c*37^d ∣ k := by
    unfold k; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _
  have mem := exp_mem ((Nat.le_of_dvd kp prefDv).trans ku)
  refine ⟨small_exp (by omega : 39 ≤ r) ?_ kp ku,small_exp (by omega : 39 ≤ s) ?_ kp ku,
    small_exp (by omega : 39 ≤ p) ?_ kp ku,List.all_eq_true.mp cert (a,b,c,d) mem⟩
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_left ..) _

private def holes : List ℕ := [2, 7, 10, 11, 12, 13, 14, 30, 53]
private def allowed (z : ℕ) := z ∉ holes
private instance (z : ℕ) : Decidable (allowed z) := by unfold allowed; infer_instance
private theorem large {z : ℕ} (h : 95 < z) : allowed z := fun hz =>
  h.not_ge ((show ∀ x ∈ holes, x ≤ 95 by decide +kernel) z hz)

private def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, z ≤ n → allowed z → ∃ T ⊆ A, ∑ x ∈ T, x = z

private theorem lift {A p n : ℕ} (ha : Covers A.properDivisors n)
    (hp : p.Prime) (hc : A.Coprime p) (gap : 6*p+95 ≤ n) (i : ℕ) :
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
    let b := (z-96)/p
    have prev : ∃ y, y ≤ b ∧ b ≤ y+5 ∧ allowed y := by
      by_cases h : 95 < b
      · exact ⟨b,le_rfl,by omega,large h⟩
      obtain ⟨y,_,hy⟩ := (show ∀ k ∈ range 96, ∃ y ∈ range 96, y ≤ k ∧ k ≤ y+5 ∧ allowed y by
        decide +kernel) b (mem_range.mpr (by omega))
      exact ⟨y,hy⟩
    obtain ⟨y,yt⟩ := prev
    have bh : b*p ≤ z-96 := Nat.div_mul_le_self _ _
    have bl : z-96 < b*p+p := Nat.lt_div_mul_add (a := z-96) hp.pos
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
  | n, prev, d :: L => decide (prev < d ∧ d ∣ m ∧ d < m ∧ d+95 ≤ n) && grow m t (n+d) d L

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
    (gap : 4*(6*p+95) ≤ 3*m) (i : ℕ) : Scaled (m*p^i) := by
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
private theorem seed : Scaled (255*19*23) := by
  exact start (k:=249) (n:=95829) (last:=85) (L:=[1, 3, 5, 15, 17, 19, 23, 51, 57, 69, 85])
      (D:=[95, 115, 255, 285, 323, 345, 391, 437, 969, 1173, 1311, 1615, 1955, 2185, 4845, 5865, 6555, 7429, 22287, 37145]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)


private def Reserve (m p : ℕ) := ∀ r < p, ∃ d ≤ 512, d%p = r ∧
  ∃ T ⊆ m.properDivisors, (∀ x ∈ T, ¬p ∣ x) ∧ ∑ x ∈ T, x = d

private theorem reserve {m p : ℕ} {L : List ℕ} (nd : L.Nodup)
    (ok : ∀ d ∈ L, d ∣ m ∧ d < m ∧ ¬p ∣ d)
    (rc : ∀ r ∈ range p, ∃ i ∈ range 16, r+p*i ≤ 512 ∧ possible L (r+p*i) = true)
    : Reserve m p := by
  intro r hr
  obtain ⟨i,_,hi,can⟩ := rc _ (mem_range.mpr hr)
  obtain ⟨T,ht,e⟩ := possible_sound nd can
  refine ⟨_,hi,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr],T,?_,?_,e⟩
  · intro x hx
    obtain ⟨a,b,_⟩ := ok x (List.mem_toFinset.mp (ht hx))
    exact Nat.mem_properDivisors.mpr ⟨a,b⟩
  · exact fun x hx => (ok x (List.mem_toFinset.mp (ht hx))).2.2

private theorem reserve17 : Reserve 111435 17 ∧ Reserve 111435 19 ∧ Reserve 111435 23 := by
  refine ⟨reserve (L := [1,3,5,15,19,57,95]) ?_ ?_ ?_,
      reserve (L := [1,3,5,15,17,51,85,255]) ?_ ?_ ?_,
      reserve (L := [1,3,5,15,17,51,85,255]) ?_ ?_ ?_⟩ <;> decide +kernel

private theorem boost {A M p : ℕ} (hs : Scaled M) (da : A ∣ M) (hp : p.Prime)
    (lb : 100000 ≤ M) (ub : p ≤ 43) (R : Reserve A p) (i : ℕ) : Scaled (M*p^i) := by
  induction i with
  | zero => simpa using hs
  | succ i ih =>
    obtain ⟨n,le,cov⟩ := ih
    rw [pow_succ,← mul_assoc]
    refine ⟨n*p,by rw [← mul_assoc 3,← mul_assoc 4]; exact Nat.mul_le_mul_right _ le,?_⟩
    intro z hi hall
    have step : M*p^i ≤ M*p^i*p := Nat.le_mul_of_pos_right _ hp.pos
    by_cases hz : z ≤ n
    · obtain ⟨T,ht,e⟩ := cov z hz hall
      refine ⟨T,?_,e⟩
      intro d hd
      obtain ⟨a,b⟩ := Nat.mem_properDivisors.mp (ht hd)
      exact Nat.mem_properDivisors.mpr ⟨a.trans (dvd_mul_right ..),b.trans_le step⟩
    obtain ⟨d,bd,ds,T,hT,nt,eT⟩ := R _ (Nat.mod_lt z hp.pos)
    have mm := Nat.le_mul_of_pos_right M (pow_pos hp.pos i)
    have dz : d ≤ z := by omega
    have dv : p ∣ z-d := (Nat.modEq_iff_dvd' dz).mp ds
    obtain ⟨y,hy⟩ := dv
    rw [mul_comm] at hy
    have ybig : 95 < y := by
      by_contra! ey
      have := Nat.mul_le_mul ey ub
      omega
    obtain ⟨U,hU,eU⟩ := cov y (Nat.le_of_mul_le_mul_right (by omega) hp.pos) (large ybig)
    have dis : Disjoint T (U.image (· * p)) := by
      refine disjoint_left.mpr ?_
      intro x hx hh
      obtain ⟨u,_,rfl⟩ := mem_image.mp hh
      exact nt _ hx (dvd_mul_left ..)
    refine ⟨T ∪ U.image (· * p),union_subset ?_ ?_,?_⟩
    · intro f hf
      obtain ⟨a,b⟩ := Nat.mem_properDivisors.mp (hT hf)
      exact Nat.mem_properDivisors.mpr ⟨((a.trans da).trans (dvd_mul_right ..)).trans (dvd_mul_right ..),
        b.trans_le (((Nat.le_of_dvd (by omega) da).trans mm).trans step)⟩
    · intro x hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp (hU hu)
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dv p,Nat.mul_lt_mul_of_pos_right lt hp.pos⟩
    · rw [sum_union dis, sum_image, eT]
      · rw [← sum_mul,eU]; omega
      · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hp.pos e

private theorem prefix_cov (a b c : ℕ) : Scaled (15*17^(a+1)*19^(b+1)*23^(c+1)) := by
  obtain ⟨l1,l2,l3⟩ := reserve17
  have g1 := boost seed (dvd_refl _) (by decide) (by decide) (by decide) l1 a
  have g2 := boost g1 (dvd_mul_right ..) (by decide)
    (le_trans (by decide) (Nat.le_mul_of_pos_right _ (by positivity))) (by decide) l2 b
  have g3 := boost g2 ((dvd_mul_right ..).trans (dvd_mul_right ..)) (by decide)
    ((le_trans (by decide) (Nat.le_mul_of_pos_right _ (by positivity))).trans
      (Nat.le_mul_of_pos_right _ (by positivity))) (by decide) l3 c
  rwa [show 15*17^(a+1)*19^(b+1)*23^(c+1) = 255*19*23*17^a*19^b*23^c by ring]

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

private theorem grow_tail {M t s p q : ℕ} (lo : 3231615 ≤ M) (tl : 31 ≤ t)
    (ts : t < s) (sp : s < p) (pq : p < q) (bd : M*t*s*p*q < 10^21) :
    4*(6*t+95) ≤ 3*M ∧ 4*(6*s+95) ≤ 3*(M*t) ∧
    4*(6*p+95) ≤ 3*(M*t*s) ∧ 4*(6*q+95) ≤ 3*(M*t*s*p) := by
  have r : t ≤ 5000 := by
    by_contra! bad
    exact bd.not_ge (le_trans (by decide : 10^21 ≤ 3231615*5000*5000*5000*5000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul lo (by omega))
        (by omega)) (by omega)) (by omega)))
  have mt := Nat.mul_le_mul lo tl
  have ms := Nat.mul_le_mul mt (by omega : 31 ≤ s)
  have msp := Nat.mul_le_mul ms (by omega : 31 ≤ p)
  have a : s ≤ 25000 := by
    by_contra! bad
    exact bd.not_ge (le_trans (by decide : 10^21 ≤ 3231615*31*25000*25000*25000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul mt (by omega)) (by omega)) (by omega)))
  have b : p ≤ 600000 := by
    by_contra! bad
    exact bd.not_ge (le_trans (by decide : 10^21 ≤ 3231615*31*31*600000*600000)
      (Nat.mul_le_mul (Nat.mul_le_mul ms (by omega)) (by omega)))
  have c : q ≤ 10500000000 := by
    by_contra! bad
    exact bd.not_ge (le_trans (by decide : 10^21 ≤ 3231615*31*31*31*10500000000)
      (Nat.mul_le_mul msp (by omega)))
  omega

private theorem mod12 {n z : ℕ} (odd : Odd n) (d3 : 3 ∣ n) (ds : 12 ∣ 2*n+z) :
    z%12 = 6 := by
  obtain ⟨o,ho⟩ := odd
  omega

private theorem base_coprime {p : ℕ} (hp : p.Prime) (h : 15 < p) : Nat.Coprime 15 p := by
  refine (hp.coprime_iff_not_dvd.mpr ?_).symm
  exact fun d => h.not_ge (Nat.le_of_dvd (by decide) d)

set_option maxHeartbeats 2400000 in
private theorem not_weird {a b c d h i j l t s p q : ℕ}
    (ht : t.Prime) (wt : 39 ≤ t) (hs : s.Prime) (ts : t+2 ≤ s)
    (hp : p.Prime) (sp : s+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (lt : mass 19 23 37 a b c d*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1) < 10^21)
    (hw : (mass 19 23 37 a b c d*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1)).Weird)
    (hd : ∀ d' ∈ (mass 19 23 37 a b c d*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1)).properDivisors, d'.Deficient) : False := by
  have hu : Nat.Prime 19 := by decide
  have hv : Nat.Prime 23 := by decide
  have hw' : Nat.Prime 37 := by decide
  have su : 19 ≤ (19:ℕ) := le_rfl
  have sv : 23 ≤ (23:ℕ) := le_rfl
  have lw : 29 ≤ (37:ℕ) := by decide
  let m := mass 19 23 37 a b c d
  let n := m*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1)
  have c17 : Nat.Coprime 15 17 := by decide
  have cu := coprime_step (by decide : Nat.Prime 17) hu (by omega) (base_coprime hu (by omega)) (a+1)
  have cv := coprime_step hu hv (by omega)
    (coprime_step (by decide : Nat.Prime 17) hv (by omega) (base_coprime hv (by omega)) (a+1)) (b+1)
  have cw := coprime_step hv hw' (by omega) (coprime_step hu hw' (by omega)
    (coprime_step (by decide : Nat.Prime 17) hw' (by omega) (base_coprime hw' (by omega)) (a+1)) (b+1)) (c+1)
  have cop : ∀ r, Nat.Prime r → 37 < r → m.Coprime r := by
    intro r hr wr
    exact coprime_step hw' hr wr (coprime_step hv hr (by omega) (coprime_step hu hr (by omega)
      (coprime_step (by decide : Nat.Prime 17) hr (by omega) (base_coprime hr (by omega)) (a+1))
        (b+1)) (c+1)) (d+1)
  have ct := cop t ht (by omega)
  have cs := coprime_step ht hs (by omega) (cop s hs (by omega)) (h+1)
  have cp := coprime_step hs hp (by omega) (coprime_step ht hp (by omega)
    (cop p hp (by omega)) (h+1)) (i+1)
  have cq := coprime_step hp hq (by omega) (coprime_step hs hq (by omega)
    (coprime_step ht hq (by omega) (cop q hq (by omega)) (h+1)) (i+1)) (j+1)
  have f0 : ∑ x ∈ m.divisors, x = coeff 19 23 37 a b c d := by
    unfold m mass coeff
    rw [(cw.pow_right _).sum_divisors_mul,(cv.pow_right _).sum_divisors_mul,
      (cu.pow_right _).sum_divisors_mul,(c17.pow_right _).sum_divisors_mul,
      geom_eq (by decide : Nat.Prime 17),geom_eq hu,geom_eq hv,geom_eq hw',
      show (∑ x ∈ Nat.divisors 15, x) = 24 by decide +kernel]
  have f1 : ∑ x ∈ (m*t^(h+1)).divisors, x = coeff 19 23 37 a b c d*geom t (h+1) := by
    rw [(ct.pow_right _).sum_divisors_mul,f0,geom_eq ht]
  have f2 : ∑ x ∈ (m*t^(h+1)*s^(i+1)).divisors, x = coeff 19 23 37 a b c d*geom t (h+1)*geom s (i+1) := by
    rw [(cs.pow_right _).sum_divisors_mul,f1,geom_eq hs]
  have f3 : ∑ x ∈ (m*t^(h+1)*s^(i+1)*p^(j+1)).divisors, x = coeff 19 23 37 a b c d*geom t (h+1)*geom s (i+1)*geom p (j+1) := by
    rw [(cp.pow_right _).sum_divisors_mul,f2,geom_eq hp]
  have f4 : ∑ x ∈ (m*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1)).divisors, x = coeff 19 23 37 a b c d*geom t (h+1)*geom s (i+1)*geom p (j+1)*geom q (l+1) := by
    rw [(cq.pow_right _).sum_divisors_mul,f3,geom_eq hq]
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n+z+1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n+(z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have eq := excess
  rw [show n = m*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1) from rfl,f4] at eq
  have m0 : 111435 ≤ 15*17^(a+1)*19^(b+1)*23^(c+1) := by
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 15
      (first_power (by decide : Nat.Prime 17))) (su.trans (first_power hu))) (sv.trans (first_power hv))
  have mp : 3231615 ≤ m := Nat.mul_le_mul m0 (lw.trans (first_power hw'))
  have tl : 31 ≤ t := by omega
  have tp := ht.pos
  have ss := hs.pos
  have pp := hp.pos
  have qp := hq.pos
  have mt : 0 < m := by omega
  have zpos : 0 < z+1 := Nat.succ_pos _
  have base0 : Scaled m := extend (prefix_cov a b c) hw' cw (by omega) (d+1)
  have lt' := first_power (i:=h) ht
  have ls := first_power (i:=i) hs
  have lp := first_power (i:=j) hp
  have lq := first_power (i:=l) hq
  have a₁ := Nat.mul_le_mul_left m lt'
  have a₂ := Nat.mul_le_mul a₁ ls
  have a₃ := Nat.mul_le_mul a₂ lp
  obtain ⟨b₁,b₂,b₃,b₄⟩ := grow_tail mp tl (by omega : t<s) (by omega : s<p) (by omega : p<q)
    (lt_of_le_of_lt (Nat.mul_le_mul a₃ lq) lt)
  have h1 := extend base0 ht ct b₁ (h+1)
  have h2 := extend h1 hs cs (b₂.trans (Nat.mul_le_mul_left 3 a₁)) (i+1)
  have h3 := extend h2 hp cp (b₃.trans (Nat.mul_le_mul_left 3 a₂)) (j+1)
  obtain ⟨k,hk,full⟩ := extend h3 hq cq (b₄.trans (Nat.mul_le_mul_left 3 a₃)) (l+1)
  have hi := upper (by positivity) hq cq hd excess
  have le := Nat.mul_le_mul_left (m*t^(h+1)*s^(i+1)*p^(j+1)*q^l) (show 3 ≤ q by omega)
  rw [pow_succ q l,← mul_assoc _ (q^l)] at hk
  rw [mul_assoc 2] at hi
  unfold m at hi le hk
  have exc : ¬∃ S ⊆ n.properDivisors, ∑ x ∈ S, x = z+1 := by
    rintro ⟨S,hS,eS⟩
    apply hw.2
    refine ⟨hw.pos,n.properDivisors \ S,sdiff_subset,?_⟩
    have hh := sum_sdiff (f:=fun x => x) hS
    change ∑ x ∈ n.properDivisors \ S, x = n
    change (∑ x ∈ n.properDivisors \ S, x) + ∑ x ∈ S, x = ∑ x ∈ n.properDivisors, x at hh
    omega
  have bad : ¬allowed (z+1) := fun good => exc (full _ (by omega) good)
  have odd : Odd n := by
    unfold n m mass
    exact ((((((((show Odd (15 : ℕ) by decide).mul ((by decide : Odd (17:ℕ)).pow)).mul
      ((hu.odd_of_ne_two (by omega)).pow)).mul ((hv.odd_of_ne_two (by omega)).pow)).mul
      ((hw'.odd_of_ne_two (by omega)).pow)).mul ((ht.odd_of_ne_two (by omega)).pow)).mul
      ((hs.odd_of_ne_two (by omega)).pow)).mul ((hp.odd_of_ne_two (by omega)).pow)).mul
      ((hq.odd_of_ne_two (by omega)).pow)
  have dv : 255*19*23*37 ∣ n := by
    unfold n m mass
    refine ⟨17^a*19^b*23^c*37^d*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1),?_⟩
    ring
  have md : (z+1)%12 = 6 := by
    have ds : 12 ∣ 2*n+(z+1) := by
      rw [← excess]
      unfold n
      rw [f4]
      unfold coeff
      repeat first | exact (by decide : 12 ∣ (24 : ℕ)) | apply dvd_mul_of_dvd_left
    have d3 : 3 ∣ n := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (by decide : 3 ∣ (255 : ℕ)) 19) 23) 37).trans dv
    exact mod12 odd d3 ds
  have eg : z+1=30 := (show ∀ k ∈ holes, k%12=6 → k=30 by decide +kernel)
    (z+1) (not_not.mp bad) md
  rw [eg] at zpos eq
  obtain ⟨hh,ii,jj,check⟩ := small_check wt ht hs ts hp sp hq pq lt
  refine run_scan (by omega) ht wt hs ts hp sp hq pq hh ii jj ?_ ?_ ?_ ?_ lt eq zpos check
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
  · rw [← f3]
    exact sigma_lt hd (dvd_mul_right ..)
      (lt_mul_of_one_lt_right (by change 0 < m*t^(h+1)*s^(i+1)*p^(j+1); positivity)
        (one_lt_pow₀ hq.one_lt (by omega : l+1 ≠ 0)))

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
    (h11 : ¬ 11 ∣ n) (h13 : ¬13 ∣ n) (h17 : 17 ∣ n) (f5 : n.factorization 5 = 1) :
    ∃ a b c d h i j l u v w t s p q : ℕ,
      u.Prime ∧ 19 ≤ u ∧ v.Prime ∧ u+2 ≤ v ∧ w.Prime ∧ v+2 ≤ w ∧
      t.Prime ∧ w+2 ≤ t ∧ s.Prime ∧ t+2 ≤ s ∧ p.Prime ∧ s+2 ≤ p ∧ q.Prime ∧ p+2 ≤ q ∧
      n = mass u v w a b c d*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1) := by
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
  have l17 := mem _ (by decide) h17
  clear mem
  obtain ⟨x,L0,eq,h0⟩ := List.length_eq_succ_iff.mp hlen
  rw [← eq] at ord hi l3 l5 l17 prod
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
  have z_eq : z=17 := by
    have hz : 17 ∈ z::L2 := (List.mem_cons.mp ((List.mem_cons.mp l17).resolve_left (by decide))).resolve_left (by decide)
    have zu : z ≤ 17 := (List.mem_cons.mp hz).elim (fun e => e.ge) (fun e => ((List.pairwise_cons.mp o2).1 _ e).le)
    have zp := (H2 z (by simp)).1
    have dz := (zp.dvd_iff_one_le_factorization pos.ne').mpr (H2 z (by simp)).2.2
    rcases (show ∀ x ∈ Icc 7 17, Nat.Prime x → x=7 ∨ x=11 ∨ x=13 ∨ x=17 by decide)
      z (mem_Icc.mpr ⟨z7,zu⟩) zp with rfl|rfl|rfl|rfl <;> first | rfl | contradiction
  subst z
  obtain ⟨u,L3,rfl,b3,o3,H3⟩ := split_at o2 H2 (by intro e; simp [e] at h0)
  simp only [List.length_cons,Nat.succ.injEq] at h0
  obtain ⟨v,L4,rfl,b4,o4,H4⟩ := split_at o3 H3 (by intro e; simp [e] at h0)
  simp only [List.length_cons,Nat.succ.injEq] at h0
  obtain ⟨w,L5,rfl,b5,o5,H5⟩ := split_at o4 H4 (by intro e; simp [e] at h0)
  simp only [List.length_cons,Nat.succ.injEq] at h0
  obtain ⟨t,L6,rfl,b6,o6,H6⟩ := split_at o5 H5 (by intro e; simp [e] at h0)
  simp only [List.length_cons,Nat.succ.injEq] at h0
  obtain ⟨s,L7,rfl,b7,o7,H7⟩ := split_at o6 H6 (by intro e; simp [e] at h0)
  simp only [List.length_cons,Nat.succ.injEq] at h0
  obtain ⟨p,L8,rfl,b8,o8,H8⟩ := split_at o7 H7 (by intro e; simp [e] at h0)
  simp only [List.length_cons,Nat.succ.injEq] at h0
  obtain ⟨q,L9,rfl,b9,o9,H9⟩ := split_at o8 H8 (by intro e; simp [e] at h0)
  simp only [List.length_cons,Nat.succ.injEq] at h0
  obtain ⟨p2,_,h2p⟩ := H2 17 (by simp)
  obtain ⟨p3,_,h3p⟩ := H3 u (by simp)
  obtain ⟨p4,_,h4p⟩ := H4 v (by simp)
  obtain ⟨p5,_,h5p⟩ := H5 w (by simp)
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
  refine ⟨a,b,c,d,h,i,j,l,u,v,w,t,s,p,q,p3,b3,p4,b4,p5,b5,p6,b6,p7,b7,p8,b8,p9,b9,?_⟩
  simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,← mul_assoc,
    f3,f5,ea,eb,ec,ed,eh,ei,ej,el,pow_one,mass,Nat.succ_eq_add_one, show (3:ℕ)*5=15 by decide] using prod

end OMA.Weird1703Root

open OMA.Weird1703Root

set_option maxHeartbeats 1400000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro cuts n lt odd ab hd h3 cnt h9 h5 h7 _ h11 h13 h17 f5
  obtain ⟨c0,c1,c29,c31,c39,_⟩ := cuts
  by_contra np
  have hw : n.Weird := ⟨ab,np⟩
  obtain ⟨a,b,c,d,h,i,j,l,u,v,w,t,s,p,q,hu,lu,hv,uv,hw',vw,ht,wt,hs,ts,hp,sp,hq,pq,rfl⟩ :=
    decompose hw.pos odd h3 cnt h9 h5 h7 h11 h13 h17 f5
  have hu' := hu.odd_of_ne_two (by omega)
  have hv' := hv.odd_of_ne_two (by omega)
  have hw₁ := hw'.odd_of_ne_two (by omega)
  have ht' := ht.odd_of_ne_two (by omega)
  have hs' := hs.odd_of_ne_two (by omega)
  have hp' := hp.odd_of_ne_two (by omega)
  have hq' := hq.odd_of_ne_two (by omega)
  let Z : List (ℕ × ℕ) := [(3,1),(5,1),(17,a+1),(u,b+1),(v,c+1),(w,d+1),(t,h+1),(s,i+1),(p,j+1),(q,l+1)]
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
      pow_one,show (3:ℕ)*5=15 by decide] at ex
    exact ex lt hw hd
  by_cases a0 : 21 ≤ u
  ·
    apply avoid
    exact c0 [(3,1),(5,1),(17,a+1)] [(u,b+1),(v,c+1),(w,d+1),(t,h+1),(s,i+1),(p,j+1),(q,l+1)] (by
      refine ⟨?_,?_,rfl⟩
      · repeat' apply List.Forall₂.cons
        all_goals first | exact .nil | simp <;> first | decide | omega
      · simp only [List.foldr_cons,List.foldr_nil]
        repeat' first | apply And.intro | assumption | trivial | omega | decide)
  have eu : u=19 := (show ∀ x ∈ Ico 19 21, Nat.Prime x → x=19 by decide) u (mem_Ico.mpr ⟨lu,by omega⟩) hu
  subst u
  by_cases a1 : 25 ≤ v
  ·
    apply avoid
    exact c1 [(3,1),(5,1),(17,a+1),(19,b+1)] [(v,c+1),(w,d+1),(t,h+1),(s,i+1),(p,j+1),(q,l+1)] (by
      refine ⟨?_,?_,rfl⟩
      · repeat' apply List.Forall₂.cons
        all_goals first | exact .nil | simp <;> first | decide | omega
      · simp only [List.foldr_cons,List.foldr_nil]
        repeat' first | apply And.intro | assumption | trivial | omega | decide)
  have ev : v=23 := (show ∀ x ∈ Ico 21 25, Nat.Prime x → x=23 by decide) v (mem_Ico.mpr ⟨uv,by omega⟩) hv
  subst v
  by_cases a2 : 39 ≤ w
  ·
    apply avoid
    exact c39 [(3,1),(5,1),(17,a+1),(19,b+1),(23,c+1)] [(w,d+1),(t,h+1),(s,i+1),(p,j+1),(q,l+1)] (by
      refine ⟨?_,?_,rfl⟩
      · repeat' apply List.Forall₂.cons
        all_goals first | exact .nil | simp <;> first | decide | omega
      · simp only [List.foldr_cons,List.foldr_nil]
        repeat' first | apply And.intro | assumption | trivial | omega | decide)
  rcases (show ∀ x ∈ Ico 25 39, Nat.Prime x → x=29 ∨ x=31 ∨ x=37 by decide)
    w (mem_Ico.mpr ⟨vw,by omega⟩) hw' with rfl|rfl|rfl
  ·
    apply avoid
    exact c29 [(3,1),(5,1),(17,a+1),(19,b+1),(23,c+1),(29,d+1)] [(t,h+1),(s,i+1),(p,j+1),(q,l+1)] (by
      refine ⟨?_,?_,rfl⟩
      · repeat' apply List.Forall₂.cons
        all_goals first | exact .nil | simp <;> first | decide | omega
      · simp only [List.foldr_cons,List.foldr_nil]
        repeat' first | apply And.intro | assumption | trivial | omega | decide)
  ·
    apply avoid
    exact c31 [(3,1),(5,1),(17,a+1),(19,b+1),(23,c+1),(31,d+1)] [(t,h+1),(s,i+1),(p,j+1),(q,l+1)] (by
      refine ⟨?_,?_,rfl⟩
      · repeat' apply List.Forall₂.cons
        all_goals first | exact .nil | simp <;> first | decide | omega
      · simp only [List.foldr_cons,List.foldr_nil]
        repeat' first | apply And.intro | assumption | trivial | omega | decide)
  · exact not_weird ht wt hs ts hp sp hq pq lt hw hd
