import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

/-
After 3·5·17, write u,v,w for the next primes. Euler's upper bounds,
using the least admissible primes in each remaining position, give just
38 possible triples for the three statements combined. For the 13 base
pairs u,v, start a subset-sum interval with a short list of divisors of
255uv. Lift through repeated small powers by reserving representatives
of every residue, then lift through the final five prime powers.

Since the divisor sum is divisible by 24, the only gaps still possible
are 30 and 42. Test σ(M)σ(X) = 2MX + z for the remaining product X.
At each prime, prune by size or the Euler bound, or multiply modulo σ(M)
to force a positive remainder smaller than the modulus. At the last
prime, the abundance equation and the geometric sum bound give both
an upper bound and a lower bound, and divisibility excludes equality.

Credit @para1lel. The finite bound is due to Fang (arXiv:2207.12906).
-/

open Finset
namespace OMA.Weird1703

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

private def candidates : List ℕ := [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149]
private def first (t : ℕ) := (candidates.find? (fun v => decide (t ≤ v))).getD t

private theorem cand {p : ℕ} (hp : p.Prime) (lo : 17 ≤ p) (hi : p ≤ 149) : p ∈ candidates :=
  (show ∀ v ∈ Icc 17 149, Nat.Prime v → v ∈ candidates by decide +kernel)
    p (mem_Icc.mpr ⟨lo,hi⟩) hp

private theorem first_le {t p : ℕ} (hp : p.Prime) (bt : 17 ≤ t) (tp : t ≤ p) :
    t ≤ first t ∧ first t ≤ p := by
  by_cases h : 149 < t
  · have e : candidates.find? (fun v => decide (t ≤ v)) = none := by
      rw [List.find?_eq_none]
      intro x hx
      have hx' := (show ∀ n ∈ candidates, n ≤ 149 by decide +kernel) x hx
      simp [show ¬t ≤ x by omega]
    simp [first,e,tp]
  have f := (show ∀ x ∈ Icc 17 149, x ≤ first x ∧ first x ≤ 149 ∧
    ∀ y ∈ candidates, x ≤ y → first x ≤ y by decide +kernel) t (mem_Icc.mpr ⟨bt,by omega⟩)
  refine ⟨f.1,?_⟩
  by_cases b : p ≤ 149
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

private def seedPairs : List (ℕ × ℕ) := [(19,23), (19,29), (19,31), (19,37), (19,41), (19,43), (23,29), (23,31), (23,37), (23,41), (29,31), (29,37), (31,37)]
private def triples : List (ℕ × ℕ × ℕ) := [(19,23,29), (19,29,31), (19,29,37), (19,29,41), (19,29,43), (19,29,47), (19,29,53), (19,29,59), (19,31,37), (19,31,41), (19,31,43), (19,31,47), (19,31,53), (19,31,59), (19,37,41), (19,37,43), (19,37,47), (19,37,53), (19,41,43), (19,41,47), (19,43,47), (23,29,31), (23,29,37), (23,29,41), (23,29,43), (23,29,47), (23,31,37), (23,31,41), (23,31,43), (23,31,47), (23,37,41), (23,37,43), (23,41,43), (29,31,37), (29,31,41), (29,31,43), (29,37,41), (31,37,41)]

private def selected (i j k : ℕ) := i+2 ≤ j → j+2 ≤ k → (j=23 → k=29) →
  30*(16*(i-1)*(j-1)*(k-1)*denom 4 (k+2)) < 24*(17*i*j*k*numer 4 (k+2)) →
  (i,j,k) ∈ triples

private instance (i j k : ℕ) : Decidable (selected i j k) := by unfold selected; infer_instance

private theorem triple_bound {a b c d u v w r x y : ℕ} (hu : u.Prime) (uv : u+2 ≤ v)
    (hv : v.Prime) (vw : v+2 ≤ w) (hw : w.Prime) (wr : w+2 ≤ r)
    (su : 19 ≤ u) (sv : 23 ≤ v) (special : v=23 → w=29)
    (ratio : Profile 4 r x y)
    (ab : 2*(15*17^(a+1)*u^(b+1)*v^(c+1)*w^(d+1)*x) <
      24*geom 17 (a+1)*geom u (b+1)*geom v (c+1)*geom w (d+1)*y) :
    (u,v,w) ∈ triples := by
  have h7 := profile_cons hu uv b (profile_cons hv vw c (profile_cons hw wr d ratio))
  have h6 := profile_cons hv vw c (profile_cons hw wr d ratio)
  have h5 := profile_cons hw wr d ratio
  have ub : u < 37 := by
    by_contra! e
    have bnd := mul_bound (geom_le (le_refl 17) (by decide) (a+1)) (h7 37 (by decide) e).2
    norm_num [denom,numer,first,candidates] at bnd
    linarith only [bnd,ab,Nat.zero_le (17^(a+1)*u^(b+1)*v^(c+1)*w^(d+1)*x)]
  have vb : v < 47 := by
    by_contra! e
    have bnd := mul_bound (mul_bound (geom_le (le_refl 17) (by decide) (a+1))
      (geom_le su (by decide) (b+1))) (h6 47 (by decide) e).2
    norm_num [denom,numer,first,candidates] at bnd
    linarith only [bnd,ab,Nat.zero_le (17^(a+1)*u^(b+1)*v^(c+1)*w^(d+1)*x)]
  have wb : w < 73 := by
    by_contra! e
    have bnd := mul_bound (mul_bound (mul_bound (geom_le (le_refl 17) (by decide) (a+1))
      (geom_le su (by decide) (b+1))) (geom_le sv (by decide) (c+1))) (h5 73 (by decide) e).2
    norm_num [denom,numer,first,candidates] at bnd
    linarith only [bnd,ab,Nat.zero_le (17^(a+1)*u^(b+1)*v^(c+1)*w^(d+1)*x)]
  have minw : 29 ≤ w := by
    by_cases h : v=23
    · exact (special h).ge
    by_contra! f
    exact (show ∀ i ∈ Ico 25 29, ¬ Nat.Prime i by decide) w (mem_Ico.mpr ⟨by omega,f⟩) hw
  have bd := mul_bound (mul_bound (mul_bound (mul_bound (geom_le (le_refl 17) (by decide) (a+1))
    (geom_le (le_refl u) (by omega) (b+1))) (geom_le (le_refl v) (by omega) (c+1)))
    (geom_le (le_refl w) (by omega) (d+1))) (ratio (w+2) (by omega) wr).2
  have pr : 30*(16*(u-1)*(v-1)*(w-1)*denom 4 (w+2)) < 24*(17*u*v*w*numer 4 (w+2)) := by
    have h1 : 0 < u-1 := by omega
    have h2 : 0 < v-1 := by omega
    have h3 : 0 < w-1 := by omega
    have e := Nat.mul_lt_mul_of_pos_right ab (Nat.mul_pos (by positivity : 0 < 16*(u-1)*(v-1)*(w-1))
      (den_pos 4 (by omega : 17 ≤ w+2)))
    have hh := e.trans_le (by simpa only [mul_assoc] using Nat.mul_le_mul_left 24 bd)
    have aa : (17^(a+1)*u^(b+1)*v^(c+1)*w^(d+1)*x)*(30*(16*(u-1)*(v-1)*(w-1)*denom 4 (w+2))) <
        (17^(a+1)*u^(b+1)*v^(c+1)*w^(d+1)*x)*(24*(17*u*v*w*numer 4 (w+2))) := by
      linarith only [hh]
    exact Nat.lt_of_mul_lt_mul_left aa
  have cu := (show ∀ i ∈ Ico 19 37, Nat.Prime i → i ∈ [19,23,29,31] by decide +kernel)
    u (mem_Ico.mpr ⟨su,ub⟩) hu
  have cv := (show ∀ i ∈ Ico 23 47, Nat.Prime i → i ∈ [23,29,31,37,41,43] by decide +kernel)
    v (mem_Ico.mpr ⟨sv,vb⟩) hv
  have cw := (show ∀ i ∈ Ico 29 73, Nat.Prime i → i ∈ [29,31,37,41,43,47,53,59,61,67,71] by decide +kernel)
    w (mem_Ico.mpr ⟨minw,wb⟩) hw
  exact (show ∀ i ∈ [19,23,29,31], ∀ j ∈ [23,29,31,37,41,43],
    ∀ k ∈ [29,31,37,41,43,47,53,59,61,67,71], selected i j k by decide +kernel) u cu v cv w cw uv vw special pr

private def gap (u v w : ℕ) : ℕ :=
  if u≠29 ∧ v≠29 ∧ w≠29 then 30 else if u=29 ∧ v=31 ∧ w=43 then 42 else 0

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

private def cap (k : ℕ) := if k=0 then 139 else if k=1 then 107 else 79

private def scan : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,t,m,g,z => decide (prune 1 t m g) || decide (2*m ≤ g) || blocked m g z || decide (terminal m g z)
  | k+1,t,m,g,z => decide (prune (k+2) t m g) || decide (2*m ≤ g) || blocked m g z ||
      (decide (prune (k+2) (cap k) m g) && candidates.all fun p =>
        decide (p < t ∨ cap k ≤ p) || decide (prune (k+2) p m g) ||
          (List.range 5).all fun i => scan k (p+2) (m*p^(i+1)) (g*geom p (i+1)) z)

private def expo : List (ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 0), (0, 0, 0, 1), (0, 0, 0, 2), (0, 0, 0, 3), (0, 0, 0, 4), (0, 0, 1, 0), (0, 0, 1, 1), (0, 0, 1, 2), (0, 0, 1, 3), (0, 0, 2, 0), (0, 0, 2, 1), (0, 0, 2, 2), (0, 0, 3, 0), (0, 0, 3, 1), (0, 0, 3, 2), (0, 0, 4, 0), (0, 0, 4, 1), (0, 0, 5, 0), (0, 1, 0, 0), (0, 1, 0, 1), (0, 1, 0, 2), (0, 1, 0, 3), (0, 1, 0, 4), (0, 1, 1, 0), (0, 1, 1, 1), (0, 1, 1, 2), (0, 1, 1, 3), (0, 1, 2, 0), (0, 1, 2, 1), (0, 1, 2, 2), (0, 1, 3, 0), (0, 1, 3, 1), (0, 1, 4, 0), (0, 2, 0, 0), (0, 2, 0, 1), (0, 2, 0, 2), (0, 2, 0, 3), (0, 2, 1, 0), (0, 2, 1, 1), (0, 2, 1, 2), (0, 2, 2, 0), (0, 2, 2, 1), (0, 2, 3, 0), (0, 3, 0, 0), (0, 3, 0, 1), (0, 3, 0, 2), (0, 3, 1, 0), (0, 3, 1, 1), (0, 3, 2, 0), (0, 4, 0, 0), (0, 4, 0, 1), (0, 4, 1, 0), (0, 5, 0, 0), (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 0, 2), (1, 0, 0, 3), (1, 0, 0, 4), (1, 0, 1, 0), (1, 0, 1, 1), (1, 0, 1, 2), (1, 0, 1, 3), (1, 0, 2, 0), (1, 0, 2, 1), (1, 0, 2, 2), (1, 0, 3, 0), (1, 0, 3, 1), (1, 0, 4, 0), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 0, 2), (1, 1, 0, 3), (1, 1, 1, 0), (1, 1, 1, 1), (1, 1, 1, 2), (1, 1, 2, 0), (1, 1, 2, 1), (1, 1, 3, 0), (1, 2, 0, 0), (1, 2, 0, 1), (1, 2, 0, 2), (1, 2, 1, 0), (1, 2, 1, 1), (1, 2, 2, 0), (1, 3, 0, 0), (1, 3, 0, 1), (1, 3, 1, 0), (1, 4, 0, 0), (2, 0, 0, 0), (2, 0, 0, 1), (2, 0, 0, 2), (2, 0, 0, 3), (2, 0, 1, 0), (2, 0, 1, 1), (2, 0, 1, 2), (2, 0, 2, 0), (2, 0, 2, 1), (2, 0, 3, 0), (2, 1, 0, 0), (2, 1, 0, 1), (2, 1, 0, 2), (2, 1, 1, 0), (2, 1, 1, 1), (2, 1, 2, 0), (2, 2, 0, 0), (2, 2, 0, 1), (2, 2, 1, 0), (2, 3, 0, 0), (2, 4, 0, 0), (3, 0, 0, 0), (3, 0, 0, 1), (3, 0, 0, 2), (3, 0, 1, 0), (3, 0, 1, 1), (3, 0, 2, 0), (3, 1, 0, 0), (3, 1, 0, 1), (3, 1, 1, 0), (3, 2, 0, 0), (3, 3, 0, 0), (4, 0, 0, 0), (4, 0, 0, 1), (4, 0, 1, 0), (4, 1, 0, 0), (4, 2, 0, 0), (5, 0, 0, 0), (5, 1, 0, 0), (6, 0, 0, 0)]

private def stage : Bool := triples.all fun ⟨u,v,w⟩ =>
  let z := gap u v w
  decide (z = 0) || expo.all fun ⟨a,b,c,d⟩ =>
    scan 3 (w+2) (mass u v w a b c d) (coeff u v w a b c d) z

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
  17^a*19^b*31^c*37^d ≤ 40974792 → (a,b,c,d) ∈ expo
private instance (a b c d : ℕ) : Decidable (okExp a b c d) := by unfold okExp; infer_instance

private theorem exp_mem {a b c d : ℕ} (h : 17^a*19^b*31^c*37^d ≤ 40974792) :
    (a,b,c,d) ∈ expo := by
  have ha : a < 7 := by
    by_contra! h0
    have lo := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 17) h0) (show 1 ≤ 19^b by exact Nat.one_le_pow _ _ (by decide))) (show 1 ≤ 31^c by exact Nat.one_le_pow _ _ (by decide))) (show 1 ≤ 37^d by exact Nat.one_le_pow _ _ (by decide)))
    norm_num at lo
    omega
  have hb : b < 6 := by
    by_contra! h0
    have lo := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ 17^a by exact Nat.one_le_pow _ _ (by decide)) (Nat.pow_le_pow_right (by decide : 0 < 19) h0)) (show 1 ≤ 31^c by exact Nat.one_le_pow _ _ (by decide))) (show 1 ≤ 37^d by exact Nat.one_le_pow _ _ (by decide)))
    norm_num at lo
    omega
  have hc : c < 6 := by
    by_contra! h0
    have lo := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ 17^a by exact Nat.one_le_pow _ _ (by decide)) (show 1 ≤ 19^b by exact Nat.one_le_pow _ _ (by decide))) (Nat.pow_le_pow_right (by decide : 0 < 31) h0)) (show 1 ≤ 37^d by exact Nat.one_le_pow _ _ (by decide)))
    norm_num at lo
    omega
  have hd : d < 5 := by
    by_contra! h0
    have lo := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ 17^a by exact Nat.one_le_pow _ _ (by decide)) (show 1 ≤ 19^b by exact Nat.one_le_pow _ _ (by decide))) (show 1 ≤ 31^c by exact Nat.one_le_pow _ _ (by decide))) (Nat.pow_le_pow_right (by decide : 0 < 37) h0))
    norm_num at lo
    omega
  exact (show ∀ a ∈ range 7, ∀ b ∈ range 6, ∀ c ∈ range 6, ∀ d ∈ range 5,
    okExp a b c d by decide +kernel) a (mem_range.mpr ha) b (mem_range.mpr hb)
      c (mem_range.mpr hc) d (mem_range.mpr hd) h

private theorem small_exp {p i : ℕ} (lb : 39 ≤ p) {k : ℕ} (e : p^i ∣ k)
    (pos : 0 < k) (ku : k ≤ 40974792) : i < 5 := by
  by_contra! bad
  have := (Nat.pow_le_pow_right (by decide : 0 < 39) bad).trans
    ((Nat.pow_le_pow_left lb _).trans (Nat.le_of_dvd pos e))
  omega

private def Light (u v w : ℕ) := gap u v w ≠ 0 →
  24405248782095 ≤ 255*u*v*w*numer 4 (w+2) ∧ 31 ≤ v ∧ 37 ≤ w
private instance (u v w : ℕ) : Decidable (Light u v w) := by unfold Light; infer_instance

set_option maxHeartbeats 800000 in
private theorem small_check {u v w r s p q a b c d h i j l : ℕ}
    (T : (u,v,w) ∈ triples) (su : 19 ≤ u) (wr : w+2 ≤ r)
    (hr : r.Prime) (hs : s.Prime) (rs : r+2 ≤ s) (hp : p.Prime) (sp : s+2 ≤ p)
    (hq : q.Prime) (pq : p+2 ≤ q)
    (nz : 0 < gap u v w)
    (lt : mass u v w a b c d*r^(h+1)*s^(i+1)*p^(j+1)*q^(l+1) < 10^21)
    (cert : stage = true) : h < 5 ∧ i < 5 ∧ j < 5 ∧
      scan 3 (w+2) (mass u v w a b c d) (coeff u v w a b c d) (gap u v w) = true := by
  obtain ⟨lb,bv,bw⟩ := (show ∀ v ∈ triples, Light v.1 v.2.1 v.2.2 by decide +kernel) _ T nz.ne'
  change 24405248782095 ≤ 255*u*v*w*numer 4 (w+2) at lb
  change 31 ≤ v at bv
  change 37 ≤ w at bw
  have h0 := (profile_cons hr rs 0 (profile_cons hs sp 0
    (profile_cons hp pq 0 (profile_last hq 0))) (w+2) (by omega) wr).1
  simp only [zero_add,pow_one,← mul_assoc] at h0
  have base := lb.trans (Nat.mul_le_mul_left _ h0)
  let k := 17^a*u^b*v^c*w^d*r^h*s^i*p^j*q^l
  have kp : 0 < k := by
    have := hr.pos
    have := hs.pos
    have := hp.pos
    have := hq.pos
    unfold k; positivity
  have ku : k ≤ 40974792 := by
    have step := Nat.mul_le_mul_right k base
    have he : 255*u*v*w*(r*s*p*q)*k = mass u v w a b c d*r^(h+1)*s^(i+1)*p^(j+1)*q^(l+1) := by
      unfold mass k; ring
    rw [he] at step
    exact (show ∀ t : ℕ, 24405248782095*t < 10^21 → t ≤ 40974792 by intro; omega) k (step.trans_lt lt)
  have prefDv : 17^a*u^b*v^c*w^d ∣ k := by
    unfold k; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _
  have mem := exp_mem ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (17^a))
    (Nat.pow_le_pow_left su b)) (Nat.pow_le_pow_left bv c)) (Nat.pow_le_pow_left bw d)).trans
      ((Nat.le_of_dvd kp prefDv).trans ku))
  have ch := List.all_eq_true.mp cert (u,v,w) T
  dsimp only at ch
  rcases Bool.or_eq_true_iff.mp ch with e|ok
  · exact (nz.ne' (of_decide_eq_true e)).elim
  refine ⟨small_exp (by omega : 39 ≤ r) ?_ kp ku,small_exp (by omega : 39 ≤ s) ?_ kp ku,
    small_exp (by omega : 39 ≤ p) ?_ kp ku,List.all_eq_true.mp ok (a,b,c,d) mem⟩
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_left ..) _

private def holes : List ℕ := [2, 7, 10, 11, 12, 13, 14, 27, 28, 29, 30, 31, 34, 39, 42, 43, 44, 47, 48, 49, 50, 53, 58, 65, 79, 80, 81, 95]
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
private theorem seed {u v : ℕ} (h : (u,v) ∈ seedPairs) : Scaled (255*u*v) := by
  simp only [seedPairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact start (k:=249) (n:=95829) (last:=85) (L:=[1, 3, 5, 15, 17, 19, 23, 51, 57, 69, 85])
      (D:=[95, 115, 255, 285, 323, 345, 391, 437, 969, 1173, 1311, 1615, 1955, 2185, 4845, 5865, 6555, 7429, 22287, 37145]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  · exact start (k:=186) (n:=118599) (last:=85) (L:=[1, 3, 5, 15, 17, 19, 29, 51, 57, 85])
      (D:=[87, 95, 145, 255, 285, 323, 435, 493, 551, 969, 1479, 1615, 1653, 2465, 2755, 4845, 7395, 8265, 9367, 28101, 46835]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  · exact start (k:=281) (n:=126189) (last:=93) (L:=[1, 3, 5, 15, 17, 19, 31, 51, 57, 85, 93])
      (D:=[95, 155, 255, 285, 323, 465, 527, 589, 969, 1581, 1615, 1767, 2635, 2945, 4845, 7905, 8835, 10013, 30039, 50065]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  · exact start (k:=194) (n:=148959) (last:=85) (L:=[1, 3, 5, 15, 17, 19, 37, 51, 57, 85])
      (D:=[95, 111, 185, 255, 285, 323, 555, 629, 703, 969, 1615, 1887, 2109, 3145, 3515, 4845, 9435, 10545, 11951, 35853, 59755]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  · exact start (k:=198) (n:=164139) (last:=85) (L:=[1, 3, 5, 15, 17, 19, 41, 51, 57, 85])
      (D:=[95, 123, 205, 255, 285, 323, 615, 697, 779, 969, 1615, 2091, 2337, 3485, 3895, 4845, 10455, 11685, 13243, 39729, 66215]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  · exact start (k:=200) (n:=171729) (last:=85) (L:=[1, 3, 5, 15, 17, 19, 43, 51, 57, 85])
      (D:=[95, 129, 215, 255, 285, 323, 645, 731, 817, 969, 1615, 2193, 2451, 3655, 4085, 4845, 10965, 12255, 13889, 41667, 69445]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  · exact start (k:=202) (n:=140859) (last:=85) (L:=[1, 3, 5, 15, 17, 23, 29, 51, 69, 85])
      (D:=[87, 115, 145, 255, 345, 391, 435, 493, 667, 1173, 1479, 1955, 2001, 2465, 3335, 5865, 7395, 10005, 11339, 34017, 56695]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  · exact start (k:=297) (n:=149865) (last:=93) (L:=[1, 3, 5, 15, 17, 23, 31, 51, 69, 85, 93])
      (D:=[115, 155, 255, 345, 391, 465, 527, 713, 1173, 1581, 1955, 2139, 2635, 3565, 5865, 7905, 10695, 12121, 36363, 60605]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  · exact start (k:=210) (n:=176883) (last:=85) (L:=[1, 3, 5, 15, 17, 23, 37, 51, 69, 85])
      (D:=[111, 115, 185, 255, 345, 391, 555, 629, 851, 1173, 1887, 1955, 2553, 3145, 4255, 5865, 9435, 12765, 14467, 43401, 72335]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  · exact start (k:=214) (n:=194895) (last:=85) (L:=[1, 3, 5, 15, 17, 23, 41, 51, 69, 85])
      (D:=[115, 123, 205, 255, 345, 391, 615, 697, 943, 1173, 1955, 2091, 2829, 3485, 4715, 5865, 10455, 14145, 16031, 48093, 80155]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  · exact start (k:=228) (n:=185379) (last:=87) (L:=[1, 3, 5, 15, 17, 29, 31, 51, 85, 87])
      (D:=[93, 145, 155, 255, 435, 465, 493, 527, 899, 1479, 1581, 2465, 2635, 2697, 4495, 7395, 7905, 13485, 15283, 45849, 76415]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  · exact start (k:=234) (n:=218769) (last:=87) (L:=[1, 3, 5, 15, 17, 29, 37, 51, 85, 87])
      (D:=[111, 145, 185, 255, 435, 493, 555, 629, 1073, 1479, 1887, 2465, 3145, 3219, 5365, 7395, 9435, 16095, 18241, 54723, 91205]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  · exact start (k:=242) (n:=232731) (last:=93) (L:=[1, 3, 5, 15, 17, 31, 37, 51, 85, 93])
      (D:=[111, 155, 185, 255, 465, 527, 555, 629, 1147, 1581, 1887, 2635, 3145, 3441, 5735, 7905, 9435, 17205, 19499, 58497, 97495]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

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

private theorem reserve17 {u v : ℕ} (h : (u,v) ∈ seedPairs) :
    Reserve (255*u*v) 17 ∧ Reserve (255*u*v) u ∧ Reserve (255*u*v) v := by
  simp only [seedPairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨reserve (L := [1,3,5,15,19,57,95]) ?_ ?_ ?_,
      reserve (L := [1,3,5,15,17,51,85,255]) ?_ ?_ ?_,
      reserve (L := [1,3,5,15,17,51,85,255]) ?_ ?_ ?_⟩ <;> decide +kernel
  · refine ⟨reserve (L := [1,3,5,15,19,57,95]) ?_ ?_ ?_,
      reserve (L := [1,3,5,15,17,51,85,255]) ?_ ?_ ?_,
      reserve (L := [1,3,5,15,17,51,85,255]) ?_ ?_ ?_⟩ <;> decide +kernel
  · refine ⟨reserve (L := [1,3,5,15,19,57,95]) ?_ ?_ ?_,
      reserve (L := [1,3,5,15,17,51,85,255]) ?_ ?_ ?_,
      reserve (L := [1,3,5,15,17,51,85,255]) ?_ ?_ ?_⟩ <;> decide +kernel
  · refine ⟨reserve (L := [1,3,5,15,19,57,95]) ?_ ?_ ?_,
      reserve (L := [1,3,5,15,17,51,85,255]) ?_ ?_ ?_,
      reserve (L := [1,3,5,15,17,51,85,255]) ?_ ?_ ?_⟩ <;> decide +kernel
  · refine ⟨reserve (L := [1,3,5,15,19,57,95]) ?_ ?_ ?_,
      reserve (L := [1,3,5,15,17,51,85,255]) ?_ ?_ ?_,
      reserve (L := [1,3,5,15,17,51,85,255]) ?_ ?_ ?_⟩ <;> decide +kernel
  · refine ⟨reserve (L := [1,3,5,15,19,57,95]) ?_ ?_ ?_,
      reserve (L := [1,3,5,15,17,51,85,255]) ?_ ?_ ?_,
      reserve (L := [1,3,5,15,17,51,85,255]) ?_ ?_ ?_⟩ <;> decide +kernel
  · refine ⟨reserve (L := [1,3,5,15,23,69,115]) ?_ ?_ ?_,
      reserve (L := [1,3,5,15,17,51,85,255]) ?_ ?_ ?_,
      reserve (L := [1,3,5,15,17,51,85,255]) ?_ ?_ ?_⟩ <;> decide +kernel
  · refine ⟨reserve (L := [1,3,5,15,23,69,115]) ?_ ?_ ?_,
      reserve (L := [1,3,5,15,17,51,85,255]) ?_ ?_ ?_,
      reserve (L := [1,3,5,15,17,51,85,255]) ?_ ?_ ?_⟩ <;> decide +kernel
  · refine ⟨reserve (L := [1,3,5,15,23,69,115]) ?_ ?_ ?_,
      reserve (L := [1,3,5,15,17,51,85,255]) ?_ ?_ ?_,
      reserve (L := [1,3,5,15,17,51,85,255]) ?_ ?_ ?_⟩ <;> decide +kernel
  · refine ⟨reserve (L := [1,3,5,15,23,69,115]) ?_ ?_ ?_,
      reserve (L := [1,3,5,15,17,51,85,255]) ?_ ?_ ?_,
      reserve (L := [1,3,5,15,17,51,85,255]) ?_ ?_ ?_⟩ <;> decide +kernel
  · refine ⟨reserve (L := [1,3,5,15,29,87,145]) ?_ ?_ ?_,
      reserve (L := [1,3,5,15,17,51,85,255]) ?_ ?_ ?_,
      reserve (L := [1,3,5,15,17,51,85,255]) ?_ ?_ ?_⟩ <;> decide +kernel
  · refine ⟨reserve (L := [1,3,5,15,29,87,145]) ?_ ?_ ?_,
      reserve (L := [1,3,5,15,17,51,85,255]) ?_ ?_ ?_,
      reserve (L := [1,3,5,15,17,51,85,255]) ?_ ?_ ?_⟩ <;> decide +kernel
  · refine ⟨reserve (L := [1,3,5,15,31,93,155]) ?_ ?_ ?_,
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

private theorem prefix_cov {u v : ℕ} (hu : u.Prime) (hv : v.Prime) (pair : (u,v) ∈ seedPairs)
    (a b c : ℕ) : Scaled (15*17^(a+1)*u^(b+1)*v^(c+1)) := by
  have bounds := (show ∀ t ∈ seedPairs, t.1 ≤ 43 ∧ t.2 ≤ 43 ∧ 100000 ≤ 255*t.1*t.2 by decide +kernel) _ pair
  change u ≤ 43 ∧ v ≤ 43 ∧ 100000 ≤ 255*u*v at bounds
  obtain ⟨l1,l2,l3⟩ := reserve17 pair
  have g1 := boost (seed pair) (dvd_refl _) (by decide) bounds.2.2 (by omega) l1 a
  have g2 := boost g1 (dvd_mul_right ..) hu
    (bounds.2.2.trans (Nat.le_mul_of_pos_right _ (by positivity))) bounds.1 l2 b
  have g3 := boost g2 ((dvd_mul_right ..).trans (dvd_mul_right ..)) hv
    ((bounds.2.2.trans (Nat.le_mul_of_pos_right _ (by positivity))).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hu.pos _))) bounds.2.1 l3 c
  rwa [show 15*17^(a+1)*u^(b+1)*v^(c+1) = 255*u*v*17^a*u^b*v^c by ring]

private def seed_small (u v w : ℕ) := [1,3,5,15,17,u,v,w]
private def SmallOK (u v w : ℕ) :=
  (seed_small u v w).Nodup ∧
    (∀ d ∈ seed_small u v w, d ∣ 255*u*v*w ∧ d < 255*u*v*w) ∧
    (∀ z ∈ holes, z%12 = 6 → z ≠ gap u v w → possible (seed_small u v w) z = true)
private instance (u v w : ℕ) : Decidable (SmallOK u v w) := by unfold SmallOK; infer_instance

private theorem leftovers {u v w z n : ℕ} (T : (u,v,w) ∈ triples)
    (hz : ¬ allowed z) (md : z%12 = 6) (dv : 255*u*v*w ∣ n) (hn : 0 < n)
    (exclude : ¬ ∃ S ⊆ n.properDivisors, ∑ d ∈ S, d = z) : z = gap u v w := by
  obtain ⟨hnodup,hsub,hok⟩ := (show ∀ t ∈ triples, SmallOK t.1 t.2.1 t.2.2 by decide +kernel) _ T
  by_contra! e
  obtain ⟨S,hS,hs⟩ := possible_sound hnodup (hok z (not_not.mp hz) md e)
  refine exclude ⟨S,?_,hs⟩
  intro d hd
  obtain ⟨a,b⟩ := hsub d (List.mem_toFinset.mp (hS hd))
  exact Nat.mem_properDivisors.mpr ⟨a.trans dv,b.trans_le (Nat.le_of_dvd hn dv)⟩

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

private theorem base_coprime {p : ℕ} (hp : p.Prime) (h : 15 < p) : Nat.Coprime 15 p := by
  refine (hp.coprime_iff_not_dvd.mpr ?_).symm
  exact fun d => h.not_ge (Nat.le_of_dvd (by decide) d)

set_option maxHeartbeats 2400000 in
private theorem not_weird {a b c d h i j l u v w t s p q : ℕ}
    (hu : u.Prime) (su : 19 ≤ u) (hv : v.Prime) (sv : 23 ≤ v) (uv : u+2 ≤ v)
    (hw' : w.Prime) (vw : v+2 ≤ w) (lw : 29 ≤ w) (route : v = 23 → w = 29)
    (ht : t.Prime) (wt : w+2 ≤ t) (hs : s.Prime) (ts : t+2 ≤ s)
    (hp : p.Prime) (sp : s+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (lt : mass u v w a b c d*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1) < 10^21)
    (hw : (mass u v w a b c d*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1)).Weird)
    (hd : ∀ d' ∈ (mass u v w a b c d*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1)).properDivisors, d'.Deficient) : False := by
  let m := mass u v w a b c d
  let n := m*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1)
  have c17 : Nat.Coprime 15 17 := by decide
  have cu := coprime_step (by decide : Nat.Prime 17) hu (by omega) (base_coprime hu (by omega)) (a+1)
  have cv := coprime_step hu hv (by omega)
    (coprime_step (by decide : Nat.Prime 17) hv (by omega) (base_coprime hv (by omega)) (a+1)) (b+1)
  have cw := coprime_step hv hw' (by omega) (coprime_step hu hw' (by omega)
    (coprime_step (by decide : Nat.Prime 17) hw' (by omega) (base_coprime hw' (by omega)) (a+1)) (b+1)) (c+1)
  have cop : ∀ r, Nat.Prime r → w < r → m.Coprime r := by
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
  have f0 : ∑ x ∈ m.divisors, x = coeff u v w a b c d := by
    unfold m mass coeff
    rw [(cw.pow_right _).sum_divisors_mul,(cv.pow_right _).sum_divisors_mul,
      (cu.pow_right _).sum_divisors_mul,(c17.pow_right _).sum_divisors_mul,
      geom_eq (by decide : Nat.Prime 17),geom_eq hu,geom_eq hv,geom_eq hw',
      show (∑ x ∈ Nat.divisors 15, x) = 24 by decide +kernel]
  have f1 : ∑ x ∈ (m*t^(h+1)).divisors, x = coeff u v w a b c d*geom t (h+1) := by
    rw [(ct.pow_right _).sum_divisors_mul,f0,geom_eq ht]
  have f2 : ∑ x ∈ (m*t^(h+1)*s^(i+1)).divisors, x = coeff u v w a b c d*geom t (h+1)*geom s (i+1) := by
    rw [(cs.pow_right _).sum_divisors_mul,f1,geom_eq hs]
  have f3 : ∑ x ∈ (m*t^(h+1)*s^(i+1)*p^(j+1)).divisors, x = coeff u v w a b c d*geom t (h+1)*geom s (i+1)*geom p (j+1) := by
    rw [(cp.pow_right _).sum_divisors_mul,f2,geom_eq hp]
  have f4 : ∑ x ∈ (m*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1)).divisors, x = coeff u v w a b c d*geom t (h+1)*geom s (i+1)*geom p (j+1)*geom q (l+1) := by
    rw [(cq.pow_right _).sum_divisors_mul,f3,geom_eq hq]
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n+z+1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n+(z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have eq := excess
  rw [show n = m*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1) from rfl,f4] at eq
  have m0 : 111435 ≤ 15*17^(a+1)*u^(b+1)*v^(c+1) := by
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
  have profile := profile_cons ht ts h (profile_cons hs sp i (profile_cons hp pq j (profile_last hq l)))
  have T := triple_bound (a:=a) (b:=b) (c:=c) (d:=d) hu uv hv vw hw' wt su sv route profile (by
    simp only [← mul_assoc]
    unfold m mass at eq
    unfold coeff at eq
    linarith only [eq,zpos])
  obtain ⟨pair,wmax⟩ := (show ∀ r ∈ triples, (r.1,r.2.1) ∈ seedPairs ∧ r.2.2 ≤ 59
    by decide +kernel) _ T
  change w ≤ 59 at wmax
  have base0 : Scaled m := extend (prefix_cov hu hv pair a b c) hw' cw (by omega) (d+1)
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
  have dv : 255*u*v*w ∣ n := by
    unfold n m mass
    refine ⟨17^a*u^b*v^c*w^d*t^(h+1)*s^(i+1)*p^(j+1)*q^(l+1),?_⟩
    ring
  have md : (z+1)%12 = 6 := by
    have ds : 12 ∣ 2*n+(z+1) := by
      rw [← excess]
      unfold n
      rw [f4]
      unfold coeff
      repeat first | exact (by decide : 12 ∣ (24 : ℕ)) | apply dvd_mul_of_dvd_left
    have d3 : 3 ∣ n := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (by decide : 3 ∣ (255 : ℕ)) u) v) w).trans dv
    obtain ⟨o,ho⟩ := odd
    omega
  have eg := leftovers T bad md dv hw.pos exc
  rw [eg] at zpos eq
  obtain ⟨hh,ii,jj,check⟩ := small_check T su wt ht hs ts hp sp hq pq zpos lt cert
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

private theorem sharpen23 {p : ℕ} (hp : p.Prime) (lp : 21 ≤ p) : 23 ≤ p := by
  by_contra! bad
  exact (show ∀ i ∈ Ico 21 23, ¬Nat.Prime i by decide +kernel) p (mem_Ico.mpr ⟨lp,bad⟩) hp

private theorem sharpen29 {p : ℕ} (hp : p.Prime) (lp : 25 ≤ p) : 29 ≤ p := by
  by_contra! bad
  exact (show ∀ i ∈ Ico 25 29, ¬Nat.Prime i by decide +kernel) p (mem_Ico.mpr ⟨lp,bad⟩) hp

end OMA.Weird1703

open OMA.Weird1703

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  change closes [(3,1,true),(5,1,true),(17,1,false)] 21 7 ∧
    closes [(3,1,true),(5,1,true),(17,1,false),(19,1,false)] 25 6 ∧
    closes [(3,1,true),(5,1,true),(17,1,false),(19,1,false),(23,1,false),(29,1,false)] 31 4
  refine ⟨?_,?_,?_⟩
  · rintro xs ys ⟨hx,hy,hlen⟩
    obtain ⟨_,rfl,hx₁⟩ := fixed_slot hx
    obtain ⟨_,rfl,hx₂⟩ := fixed_slot hx₁
    obtain ⟨a,_,rfl,hx₃⟩ := free_slot hx₂
    obtain rfl := List.forall₂_nil_left_iff.mp hx₃
    obtain ⟨⟨u,b⟩,ys,rfl,len₁⟩ := List.length_eq_succ_iff.mp hlen
    obtain ⟨⟨v,c⟩,ys,rfl,len₂⟩ := List.length_eq_succ_iff.mp len₁
    obtain ⟨⟨w,d⟩,ys,rfl,len₃⟩ := List.length_eq_succ_iff.mp len₂
    obtain ⟨⟨t,h⟩,ys,rfl,len₄⟩ := List.length_eq_succ_iff.mp len₃
    obtain ⟨⟨s,i⟩,ys,rfl,len₅⟩ := List.length_eq_succ_iff.mp len₄
    obtain ⟨⟨p,j⟩,⟨q,l⟩,rfl⟩ := List.length_eq_two.mp len₅
    simp only [after,List.foldr_cons,List.foldr_nil] at hy
    obtain ⟨ul,_,hu,_,hb,uv,_,hv,_,hc,vw,_,hw,_,hd,wt,_,ht,_,hh,ts,_,hs,_,hi,sp,_,hp,_,hj,pq,_,hq,_,hl,_⟩ := hy
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    unfold excludes
    intro _
    dsimp only
    intro lt hw₀ hd
    simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one,← mul_assoc] at lt hw₀ hd
    have lu := sharpen23 hu ul
    have lv := sharpen29 hv (by omega)
    exact not_weird (a:=a) (b:=b) (c:=c) (d:=d) (h:=h) (i:=i) (j:=j) (l:=l)
      hu (by omega) hv (by omega) uv hw vw (by omega) (by omega) ht wt hs ts hp sp hq pq lt hw₀ hd
  · rintro xs ys ⟨hx,hy,hlen⟩
    obtain ⟨_,rfl,hx₁⟩ := fixed_slot hx
    obtain ⟨_,rfl,hx₂⟩ := fixed_slot hx₁
    obtain ⟨a,_,rfl,hx₃⟩ := free_slot hx₂
    obtain ⟨b,_,rfl,hx₄⟩ := free_slot hx₃
    obtain rfl := List.forall₂_nil_left_iff.mp hx₄
    obtain ⟨⟨v,c⟩,ys,rfl,len₁⟩ := List.length_eq_succ_iff.mp hlen
    obtain ⟨⟨w,d⟩,ys,rfl,len₂⟩ := List.length_eq_succ_iff.mp len₁
    obtain ⟨⟨t,h⟩,ys,rfl,len₃⟩ := List.length_eq_succ_iff.mp len₂
    obtain ⟨⟨s,i⟩,ys,rfl,len₄⟩ := List.length_eq_succ_iff.mp len₃
    obtain ⟨⟨p,j⟩,⟨q,l⟩,rfl⟩ := List.length_eq_two.mp len₄
    simp only [after,List.foldr_cons,List.foldr_nil] at hy
    obtain ⟨vl,_,hv,_,hc,vw,_,hw,_,hd,wt,_,ht,_,hh,ts,_,hs,_,hi,sp,_,hp,_,hj,pq,_,hq,_,hl,_⟩ := hy
    obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    unfold excludes
    intro _
    dsimp only
    intro lt hw₀ hd
    simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one,← mul_assoc] at lt hw₀ hd
    have lv := sharpen29 hv vl
    exact not_weird (a:=a) (b:=b) (c:=c) (d:=d) (h:=h) (i:=i) (j:=j) (l:=l)
      (u:=19) (by decide) le_rfl hv (by omega) (by omega) hw vw (by omega) (by omega)
      ht wt hs ts hp sp hq pq lt hw₀ hd
  · rintro xs ys ⟨hx,hy,hlen⟩
    obtain ⟨_,rfl,hx₁⟩ := fixed_slot hx
    obtain ⟨_,rfl,hx₂⟩ := fixed_slot hx₁
    obtain ⟨a,_,rfl,hx₃⟩ := free_slot hx₂
    obtain ⟨b,_,rfl,hx₄⟩ := free_slot hx₃
    obtain ⟨c,_,rfl,hx₅⟩ := free_slot hx₄
    obtain ⟨d,_,rfl,hx₆⟩ := free_slot hx₅
    obtain rfl := List.forall₂_nil_left_iff.mp hx₆
    obtain ⟨⟨t,h⟩,ys,rfl,len₁⟩ := List.length_eq_succ_iff.mp hlen
    obtain ⟨⟨s,i⟩,ys,rfl,len₂⟩ := List.length_eq_succ_iff.mp len₁
    obtain ⟨⟨p,j⟩,⟨q,l⟩,rfl⟩ := List.length_eq_two.mp len₂
    simp only [after,List.foldr_cons,List.foldr_nil] at hy
    obtain ⟨tl,_,ht,_,hh,ts,_,hs,_,hi,sp,_,hp,_,hj,pq,_,hq,_,hl,_⟩ := hy
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    unfold excludes
    intro _
    dsimp only
    intro lt hw₀ hd
    simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one,← mul_assoc] at lt hw₀ hd
    exact not_weird (a:=a) (b:=b) (c:=c) (d:=d) (h:=h) (i:=i) (j:=j) (l:=l)
      (u:=19) (v:=23) (w:=29) (by decide) le_rfl (by decide) le_rfl (by decide)
      (by decide) (by decide) le_rfl (fun _ => rfl) ht tl hs ts hp sp hq pq lt hw₀ hd
