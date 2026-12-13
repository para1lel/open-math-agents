import OMAStatements.S_mo_343067
import Mathlib

/-!
MathOverflow 343067. In a counterexample the three vertices have residues
0, 3, 1 modulo 4 in some order. Write x and y for the first two. Divide each
of x, y and x+y by the fourth power of its radical. The odd quotients are
coprime, are 3 modulo 4 and agree modulo 16. If the product of all three
quotients is below 114, a short local sieve leaves just (1,3,19).
Otherwise the edge gives a strict quantitative radical bound.
-/

namespace OMA.R_mo_343067_R1

open OMA.S_mo_343067 UniqueFactorizationMonoid

/-- The exceptional diagonal quartic with the divisibility constraints on
its squarefree variables. In particular (2,1,1) is not admissible. -/
def H1 : Prop := ∀ u v w : ℕ, Squarefree u → Squarefree v → Squarefree w →
  u.Coprime v → 2 ∣ u → 3 ∣ v → 19 ∣ w → u^4 + 3*v^4 ≠ 19*w^4

/-- Exclude triangles with an oriented edge of large radical defect. -/
def H2 : Prop := ∀ x y t : ℕ, 1 < x → 1 < y → 1 < t →
  x.Coprime y → y.Coprime t → t.Coprime x →
  x % 16 = 0 → y % 4 = 3 → t % 4 = 1 → (y+t) % 16 = 0 →
  (∀ n ∈ [x,y,t,x+y,y+t,t+x], radical n ^ 4 ∣ n) →
  456 * (radical x * radical y * radical (x+y))^4 < (x+y)^3 → False

theorem fourth {n : ℕ} (hn : 0 < n) (hh : 3 < h n) :
    1 < n ∧ radical n ^ 4 ∣ n := by
  have one : n ≠ 1 := by
    rintro rfl
    simp [h] at hh
  refine ⟨by omega, ?_⟩
  rw [Nat.radical_eq_prod_primeFactors, ← Finset.prod_pow]
  have prod := Nat.prod_factorization_pow_eq_self hn.ne'
  rw [Finsupp.prod, Nat.support_factorization] at prod
  conv_rhs => rw [← prod]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  rw [h, dif_pos (show n.primeFactors.Nonempty from ⟨p, hp⟩)] at hh
  exact Nat.pow_dvd_pow p (Nat.le_trans hh (Finset.inf'_le n.factorization hp))

theorem prime_rad {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n) :
    p ∣ radical n := by
  rw [Nat.radical_eq_prod_primeFactors]
  exact Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩)

theorem parity {n : ℕ} (hn : 0 < n) (hv : radical n ^ 4 ∣ n) :
    n % 16 = 0 ∨ n % 2 = 1 := by
  by_cases h2 : 2 ∣ n
  · exact Or.inl (Nat.mod_eq_zero_of_dvd ((pow_dvd_pow_of_dvd
      (prime_rad hn Nat.prime_two h2) 4).trans hv))
  · right; omega

theorem odd_coeff {n d : ℕ} (hn : n % 2 = 1) (eq : n = d * radical n ^ 4) :
    n % 16 = d % 16 := by
  have odd : radical n % 2 = 1 := by
    by_contra h
    have hd : 2 ∣ radical n := by omega
    have := hd.trans (show radical n ∣ n by
      rw [Nat.radical_eq_prod_primeFactors]; exact Nat.prod_primeFactors_dvd n)
    omega
  have f : radical n ^ 4 ≡ 1 [MOD 16] := by
    refine ((Nat.mod_modEq (radical n) 16).symm.pow 4).trans ?_
    have hm : radical n % 16 % 2 = 1 := by omega
    have hl := Nat.mod_lt (radical n) (by decide : 0 < 16)
    generalize radical n % 16 = r at hm hl ⊢
    interval_cases r <;> first | decide | omega
  have e := f.mul_left d
  rw [mul_one, ← eq] at e
  exact e

theorem small_pair (d e : ℕ) (hd : d%4 = 3) (he : e%4 = 3)
    (same : d%16 = e%16) (lt : d < e) (bound : d*e < 114) :
    d = 3 ∧ (e = 19 ∨ e = 35) := by
  have three : d = 3 := by
    by_contra h
    have := Nat.mul_le_mul (show 7 ≤ d by omega) (show 23 ≤ e by omega)
    omega
  subst d
  omega

theorem fourth_mod (n : ℕ) (p : ℕ) (hp : p = 3 ∨ p = 5) :
    n^4 % p = 0 ∨ n^4 % p = 1 := by
  rw [Nat.pow_mod]
  have hl := Nat.mod_lt n (show 0 < p by omega)
  generalize n%p = r at hl ⊢
  rcases hp with rfl | rfl <;> interval_cases r <;> decide

theorem local_sieve (x y u v w : ℕ) (cp : x.Coprime y) (hu : x = u^4) :
    ¬ ((y = 3*v^4 ∧ x+y = 35*w^4) ∨ (y = 19*v^4 ∧ x+y = 3*w^4) ∨
      (y = 35*v^4 ∧ x+y = 3*w^4)) := by
  have ndiv (p : ℕ) (hp : p.Prime) (hpy : p ∣ y) (hpx : p ∣ x) : False :=
    hp.not_dvd_one (cp.gcd_eq_one ▸ Nat.dvd_gcd hpx hpy : p ∣ 1)
  rintro (⟨dy,ez⟩ | ⟨dy,ez⟩ | ⟨dy,ez⟩)
  · have one := fourth_mod u 5 (Or.inr rfl)
    have two := fourth_mod v 5 (Or.inr rfl)
    exact ndiv 5 (by decide) (by omega) (by omega)
  · have one := fourth_mod u 3 (Or.inl rfl)
    have two := fourth_mod v 3 (Or.inl rfl)
    exact ndiv 3 (by decide) (by omega) (by omega)
  · have one := fourth_mod u 5 (Or.inr rfl)
    have two := fourth_mod w 5 (Or.inr rfl)
    exact ndiv 5 (by decide) (by omega) (by omega)

theorem small_edge (exc : H1) (x y A d e : ℕ) (hx : 1 < x) (hy : 1 < y)
    (cop : x.Coprime y) (even : x%16 = 0) (odd : y%4 = 3)
    (ax : x = A * radical x^4) (dy : y = d * radical y^4)
    (ez : x+y = e * radical (x+y)^4) (small : A*d*e < 114) : False := by
  have hd := odd_coeff (n := y) (by omega) dy
  have he := odd_coeff (n := x+y) (by omega) ez
  have cd : d.Coprime e := Nat.Coprime.of_dvd ⟨_,dy⟩ ⟨_,ez⟩
    (Nat.coprime_add_self_right.mpr cop.symm)
  have ne : d ≠ e := by
    intro eq
    rw [eq, Nat.coprime_self] at cd
    omega
  have pos : 1 ≤ A := by
    by_contra! h
    rw [show A = 0 by omega, zero_mul] at ax
    omega
  rw [mul_assoc] at small
  have pair : d*e < 114 := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ pos) small
  have opts : (d=3 ∧ (e=19 ∨ e=35)) ∨ (e=3 ∧ (d=19 ∨ d=35)) := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact Or.inl (small_pair d e (by omega) (by omega) (by omega) h pair)
    · rw [mul_comm] at pair
      exact Or.inr (small_pair e d (by omega) (by omega) (by omega) h pair)
  have base : x = radical x ^ 4 := by
    have lo : 57 ≤ d*e := by rcases opts with ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩ <;> decide
    have := Nat.mul_le_mul_left A lo
    rwa [show A = 1 by omega, one_mul] at ax
  have sieve := local_sieve x y (radical x) (radical y) (radical (x+y)) cop base
  rcases opts with ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩
  · apply exc (radical x) (radical y) (radical (x+y)) squarefree_radical
      squarefree_radical squarefree_radical
    · apply Nat.Coprime.of_dvd _ _ cop <;> rw [Nat.radical_eq_prod_primeFactors] <;>
        exact Nat.prod_primeFactors_dvd _
    · exact prime_rad (by omega) Nat.prime_two (by omega)
    · exact prime_rad (by omega) (by decide) ⟨_,dy⟩
    · exact prime_rad (by omega) (by decide) ⟨_,ez⟩
    · rwa [← base, ← dy]
  · exact sieve (.inl ⟨dy,ez⟩)
  · exact sieve (.inr (.inl ⟨dy,ez⟩))
  · exact sieve (.inr (.inr ⟨dy,ez⟩))

theorem oriented (exc : H1) (gap : H2) (x y t : ℕ)
    (hx : 1 < x) (hy : 1 < y) (ht : 1 < t)
    (xy : x.Coprime y) (yt : y.Coprime t) (tx : t.Coprime x)
    (even : x%16 = 0) (odd : y%4 = 3) (other : t%4 = 1) (sum : (y+t)%16 = 0)
    (vx : radical x^4 ∣ x) (vy : radical y^4 ∣ y) (vt : radical t^4 ∣ t)
    (vz : radical (x+y)^4 ∣ x+y) (vs : radical (y+t)^4 ∣ y+t)
    (vr : radical (t+x)^4 ∣ t+x) : False := by
  obtain ⟨A,ax⟩ := vx
  obtain ⟨d,dy⟩ := vy
  obtain ⟨e,ez⟩ := vz
  rw [mul_comm] at ax dy ez
  by_cases small : A*d*e < 114
  · exact small_edge exc x y A d e hx hy xy even odd ax dy ez small
  apply gap x y t hx hy ht xy yt tx even odd other sum
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro n hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨A, ax.trans (mul_comm _ _)⟩
    · exact ⟨d, dy.trans (mul_comm _ _)⟩
    · exact vt
    · exact ⟨e, ez.trans (mul_comm _ _)⟩
    · exact vs
    · exact vr
  · have cross : 4*x*y < (x+y)^2 := by
      rcases lt_or_gt_of_ne (show x ≠ y by omega) with h | h <;> nlinarith
    calc
      _ = 4 * (114 * (radical x * radical y * radical (x+y))^4) := by ring
      _ ≤ 4 * (A*d*e * (radical x * radical y * radical (x+y))^4) := by gcongr; omega
      _ = 4*x*y*(x+y) := by
        rw [mul_pow, mul_pow]
        calc
          _ = 4*(A * radical x^4)*(d * radical y^4)*(e * radical (x+y)^4) := by ring
          _ = _ := by rw [← ax, ← dy, ← ez]
      _ < (x+y)^2*(x+y) := Nat.mul_lt_mul_of_pos_right cross (by omega)
      _ = _ := by ring

theorem main : H1 → H2 → type_of% @OMA.S_mo_343067.main := by
  intro exc gap a b c ha hb hc ab bc ca
  by_contra! fail
  obtain ⟨fa,fb,fc,fab,fbc,fca⟩ := fail
  obtain ⟨aa,va⟩ := fourth ha fa
  obtain ⟨bb,vb⟩ := fourth hb fb
  obtain ⟨cc,vc⟩ := fourth hc fc
  obtain ⟨_,vab⟩ := fourth (by omega) fab
  obtain ⟨_,vbc⟩ := fourth (by omega) fbc
  obtain ⟨_,vca⟩ := fourth (by omega) fca
  change a.Coprime b at ab
  change b.Coprime c at bc
  change c.Coprime a at ca
  have evenCase (x y t : ℕ) (hx : 1 < x) (hy : 1 < y) (ht : 1 < t)
      (xy : x.Coprime y) (yt : y.Coprime t) (tx : t.Coprime x)
      (vx : radical x^4 ∣ x) (vy : radical y^4 ∣ y) (vt : radical t^4 ∣ t)
      (vz : radical (x+y)^4 ∣ x+y) (vs : radical (y+t)^4 ∣ y+t)
      (vr : radical (t+x)^4 ∣ t+x) (even : x % 16 = 0) : False := by
    have ox : 2 ∣ x := by omega
    have oy := Nat.odd_iff.mp (Nat.coprime_two_left.mp (Nat.Coprime.of_dvd_left ox xy))
    have ot := Nat.odd_iff.mp (Nat.coprime_two_left.mp (Nat.Coprime.of_dvd_left ox tx.symm))
    have sum := (parity (by omega) vs).resolve_right (by omega)
    by_cases h : y%4 = 3
    · exact oriented exc gap x y t hx hy ht xy yt tx even h (by omega) sum vx vy vt vz vs vr
    · rw [add_comm t x] at vr
      rw [add_comm y t] at vs sum
      rw [add_comm x y] at vz
      exact oriented exc gap x t y hx ht hy tx.symm yt.symm xy.symm even (by omega)
        (by omega) sum vx vt vy vr vs vz
  have someEven : a%16 = 0 ∨ b%16 = 0 ∨ c%16 = 0 := by
    have := parity ha va
    have := parity hb vb
    have := parity hc vc
    have := parity (by omega) vab
    have := parity (by omega) vbc
    have := parity (by omega) vca
    omega
  rcases someEven with e | e | e
  · exact evenCase a b c aa bb cc ab bc ca va vb vc vab vbc vca e
  · exact evenCase b c a bb cc aa bc ca ab vb vc va vbc vca vab e
  · exact evenCase c a b cc aa bb ca ab bc vc va vb vca vab vbc e

end OMA.R_mo_343067_R1
