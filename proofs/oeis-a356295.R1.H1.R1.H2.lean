import OMAReductions.R_oeis_a356295_R1_H1_R1

-- Credit: @para1lel
/-!
Count the nonnegative solutions to x^3 + y^2 = n locally at three primes.
On one nonsingular residue pair, the monomials 1, x, x^2, y, xy support
a nontrivial short relation by pigeonholing their Taylor coefficients.
The relation gives at most five abscissas. There are at most two possible
ordinate residues per abscissa residue, so a prime p costs at most 10*p.
This is a finite-ring variant of the p-adic determinant method.
-/

open Finset Polynomial
namespace CubeSquare

private abbrev R (p : ℕ) := ZMod (p^4)

private def red {p : ℕ} (i : ℕ) (h : i ≤ 4) : R p →+* ZMod (p^i) :=
  ZMod.castHom (pow_dvd_pow p h) _

private def res (p : ℕ) : R p →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 4 ≠ 0)) _

private lemma divides {p : ℕ} [NeZero p] {d : ℕ} (hd : d ∣ p^4)
    (x : R p) (hx : ZMod.castHom hd (ZMod d) x = 0) : (d : R p) ∣ x := by
  have hv := ZMod.natCast_zmod_val x
  rw [← hv, map_natCast, ZMod.natCast_eq_zero_iff] at hx
  rw [← hv]
  obtain ⟨k,hk⟩ := hx
  exact ⟨k, by rw [hk, Nat.cast_mul]⟩

private lemma prod_zero {p : ℕ} [NeZero p] (d : R p) (hd : res p d = 0)
    (u v : R p) {i j : ℕ} (hj : j ≤ 4) (he : j+i = 4)
    (h : red j hj u = red j hj v) : u*d^i = v*d^i := by
  have hm : (p : R p) ^ j ∣ u-v := by
    rw [← Nat.cast_pow]
    exact divides (pow_dvd_pow p hj) _ (by change red j hj (u-v) = 0; rw [map_sub,h,sub_self])
  have hd' : (p : R p) ∣ d := divides _ _ hd
  have heq := mul_dvd_mul hm (pow_dvd_pow_of_dvd hd' i)
  rw [← pow_add, he, ← Nat.cast_pow, ZMod.natCast_self, zero_dvd_iff, sub_mul] at heq
  exact sub_eq_zero.mp heq

private lemma unit {p : ℕ} [Fact p.Prime] (x : R p) (h : res p x ≠ 0) : IsUnit x := by
  have hv := ZMod.natCast_zmod_val x
  rw [← hv, map_natCast, Ne, ZMod.natCast_eq_zero_iff] at h
  rw [← hv, ZMod.isUnit_iff_coprime]
  exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr h).symm.pow_right 4

private lemma solve_mul {p : ℕ} {a : R p} (ha : IsUnit a) (b : R p) : ∃ c, a*c=b := by
  obtain ⟨v,rfl⟩ := ha
  exact ⟨↑v⁻¹*b, by simp⟩

-- Match the coefficients through degree three in the implicit equation.
-- Both the pivot 2*y and the sum of the two candidate ordinates are units.
private lemma taylor {p : ℕ} [Fact p.Prime] (hp : 2 < p) (x y : R p) (hy : res p y ≠ 0) :
    ∃ a b c : R p, ∀ z w : R p, res p z = res p x → res p w = res p y →
      z^3+w^2=x^3+y^2 → w = y+a*(z-x)+b*(z-x)^2+c*(z-x)^3 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    have e : ((2:ℕ) : ZMod p) ≠ 0 := by rw [Ne,ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) hp
    exact_mod_cast e
  have hunit : IsUnit (2*y) := unit _ (by rw [map_mul,map_ofNat]; exact mul_ne_zero h2 hy)
  obtain ⟨a, ha⟩ := solve_mul hunit (-3*x^2)
  obtain ⟨b, hb⟩ := solve_mul hunit (-3*x-a^2)
  obtain ⟨c, hc⟩ := solve_mul hunit (-1-2*a*b)
  refine ⟨a,b,c,?_⟩
  intro z w hz hw he
  let d := z-x
  have hd : res p d = 0 := by unfold d; rw [map_sub,hz,sub_self]
  have hd4 : d^4 = 0 := by
    have heq := pow_dvd_pow_of_dvd (divides (dvd_pow_self p (by decide : 4 ≠ 0)) d hd) 4
    rwa [← Nat.cast_pow, ZMod.natCast_self, zero_dvd_iff] at heq
  let v := y+a*d+b*d^2+c*d^3
  have hv : res p v = res p y := by simp [v,hd]
  have hvw : IsUnit (w+v) := by
    apply unit
    rw [map_add,hw,hv,← two_mul]
    exact mul_ne_zero h2 hy
  change w = v
  apply hvw.mul_right_cancel
  have he' : (x+d)^3+w^2=x^3+y^2 := by rw [show x+d = z by unfold d; ring]; exact he
  unfold v
  linear_combination he' - d*ha - d^2*hb - d^3*hc - (b^2+2*a*c+2*b*c*d+c^2*d^2)*hd4


private abbrev Box (t : ℕ) :=
  Fin (t^12) × Fin (t^8) × Fin (t^4) × Fin (t^6) × Fin (t^2)

private def value {t : ℕ} (k : Box t) (x y : ℕ) : ℕ :=
  k.1.val + k.2.1.val*x + k.2.2.1.val*x^2 + k.2.2.2.1.val*y + k.2.2.2.2.val*x*y

private def coeffs {p t : ℕ} (x y a b c : R p) (k : Box t) : R p × R p × R p × R p :=
  let ⟨l,m,r,s,u⟩ := k
  (l.val + m.val*x + r.val*x^2 + s.val*y + u.val*x*y,
   m.val + 2*r.val*x + s.val*a + u.val*(x*a+y),
   r.val + s.val*b + u.val*(x*b+a),
   s.val*c + u.val*(x*c+b))

private lemma expand_value {p t : ℕ} (x y a b c : R p) (k : Box t) (z w : ℕ)
    (hw : (w : R p) = y+a*(z-x)+b*(z-x)^2+c*(z-x)^3) (hd : ((z : R p)-x)^4 = 0) :
    let u := coeffs x y a b c k
    (value k z w : R p) = u.1 + u.2.1*(z-x)^1 + u.2.2.1*(z-x)^2 + u.2.2.2*(z-x)^3 := by
  rcases k with ⟨l,m,r,s,u⟩
  simp only [value, coeffs, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, hw]
  linear_combination (u.val*c)*hd

private abbrev Codes (p : ℕ) := R p × ZMod (p^3) × ZMod (p^2) × ZMod (p^1)

private def code {p t : ℕ} (x y a b c : R p) (k : Box t) : Codes p :=
  let u := coeffs x y a b c k
  (u.1, red 3 (by decide) u.2.1, red 2 (by decide) u.2.2.1, red 1 (by decide) u.2.2.2)

-- The coefficient of (z-x)^i only matters modulo p^(4-i), so there
-- are at most p^(4+3+2+1) codes. Equal codes give equal values modulo p^4.
private lemma collision {p t : ℕ} [Fact p.Prime] (hp : 2 < p) (ht : p^10 < t^32)
    (x y : R p) (hy : res p y ≠ 0) :
    ∃ k l : Box t, k ≠ l ∧ ∀ z w : ℕ, (z : ZMod p) = res p x → (w : ZMod p) = res p y →
      (z : R p)^3 + (w : R p)^2 = x^3+y^2 → (value k z w : R p) = value l z w := by
  obtain ⟨a,b,c,h⟩ := taylor hp x y hy
  have hc : Fintype.card (Codes p) < Fintype.card (Box t) := by
    simp only [Codes, Box, R, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    convert ht using 1 <;> ring
  obtain ⟨k,l,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt (code x y a b c) hc
  refine ⟨k,l,hne,?_⟩
  intro z w hz hw heq
  have hz' : res p z = res p x := by rw [map_natCast]; exact hz
  have hw' : res p w = res p y := by rw [map_natCast]; exact hw
  have hd : res p ((z:R p)-x) = 0 := by rw [map_sub,hz',sub_self]
  have hd4 : ((z:R p)-x)^4 = 0 := by
    have e := pow_dvd_pow_of_dvd (divides (dvd_pow_self p (by decide : 4 ≠ 0)) _ hd) 4
    rwa [← Nat.cast_pow, ZMod.natCast_self, zero_dvd_iff] at e
  have he' := h z w hz' hw' heq
  rw [expand_value x y a b c k z w he' hd4, expand_value x y a b c l z w he' hd4]
  simp only [code, Prod.mk.injEq] at he
  rw [he.1, prod_zero _ hd _ _ (i := 1) (j := 3) (by decide) (by decide) he.2.1,
    prod_zero _ hd _ _ (i := 2) (j := 2) (by decide) (by decide) he.2.2.1,
    prod_zero _ hd _ _ (i := 3) (j := 1) (by decide) (by decide) he.2.2.2]

-- Eliminating y gives an integer polynomial of degree at most five.
-- The two nonzero summands have degrees of opposite parity.
private lemma remove_y (n : ℕ) (P Q : ℤ[X]) (hP : P.natDegree ≤ 2) (hQ : Q.natDegree ≤ 1)
    (hne : Q = 0 → P ≠ 0) :
    ∃ S : Finset ℕ, S.card ≤ 5 ∧ ∀ x y : ℕ, x^3+y^2=n →
      P.eval (x:ℤ) + Q.eval (x:ℤ)*y = 0 → y^2 ∈ S := by
  let f := X^3 - C (n:ℤ)
  have hf : f.natDegree = 3 := natDegree_X_pow_sub_C
  have hf0 : f ≠ 0 := fun e => by rw [e,natDegree_zero] at hf; omega
  let g := P^2 + Q^2*f
  have hg : g.natDegree ≤ 5 := by
    apply natDegree_add_le_of_degree_le
    · rw [natDegree_pow]; omega
    · exact (natDegree_mul_le).trans (by rw [natDegree_pow,hf]; omega)
  have hg0 : g ≠ 0 := by
    intro he
    have he' : P^2 = -(Q^2*f) := eq_neg_of_add_eq_zero_left he
    by_cases hq : Q = 0
    · apply hne hq
      rw [hq] at he'
      simpa using he'
    have hd := congrArg natDegree he'
    rw [natDegree_pow,natDegree_neg,natDegree_mul (pow_ne_zero 2 hq) hf0,
      natDegree_pow,hf] at hd
    omega
  refine ⟨g.roots.toFinset.image (fun x => n-x.toNat^3),
    card_image_le.trans ((Multiset.toFinset_card_le _).trans ((card_roots' g).trans hg)),?_⟩
  intro x y he h
  refine mem_image.mpr ⟨x, Multiset.mem_toFinset.mpr ((mem_roots hg0).mpr ?_), by simp; omega⟩
  have e : (x:ℤ)^3+y^2=n := by exact_mod_cast he
  change g.eval (x:ℤ) = 0
  simp only [g,f,eval_add,eval_mul,eval_pow,eval_sub,eval_X,eval_C]
  rw [eq_neg_of_add_eq_zero_left h]
  linear_combination (Q.eval (x:ℤ))^2*e

private lemma relation_bound {t : ℕ} (n : ℕ) (k l : Box t) (hne : k ≠ l) :
    ∃ S : Finset ℕ, S.card ≤ 5 ∧ ∀ x y : ℕ, x^3+y^2=n → value k x y = value l x y → y^2 ∈ S := by
  rcases k with ⟨a,b,c,d,e⟩
  rcases l with ⟨u,v,w,r,s⟩
  let P : ℤ[X] := C ((a.val:ℤ)-u.val) + C ((b.val:ℤ)-v.val)*X + C ((c.val:ℤ)-w.val)*X^2
  let Q : ℤ[X] := C ((d.val:ℤ)-r.val) + C ((e.val:ℤ)-s.val)*X
  have hP : P.natDegree ≤ 2 := by unfold P; compute_degree!
  have hQ : Q.natDegree ≤ 1 := by unfold Q; compute_degree!
  have hpq : Q = 0 → P ≠ 0 := by
    intro hq hp
    apply hne
    have ha := congrArg (fun f : ℤ[X] => f.eval 0) hp
    have hb := congrArg (fun f : ℤ[X] => f.eval 1) hp
    have hc := congrArg (fun f : ℤ[X] => f.eval (-1)) hp
    have hd := congrArg (fun f : ℤ[X] => f.eval 0) hq
    have he := congrArg (fun f : ℤ[X] => f.eval 1) hq
    norm_num [P,Q] at ha hb hc hd he
    simp only [Prod.mk.injEq,Fin.ext_iff]
    omega
  obtain ⟨S,hs,hh⟩ := remove_y n P Q hP hQ hpq
  refine ⟨S,hs,?_⟩
  intro x y h he
  apply hh x y h
  have hz := congrArg (Nat.cast : ℕ → ℤ) he
  simp only [value,Nat.cast_add,Nat.cast_mul,Nat.cast_pow] at hz
  simp only [P,Q,eval_add,eval_mul,eval_X,eval_C,eval_pow]
  linear_combination hz

-- The size estimate turns the congruence into an exact relation on
-- each residue pair, to which the polynomial root bound applies.
private lemma local_bound {p t n : ℕ} [Fact p.Prime] (hp : 2 < p) (ht : p^10 < t^32)
    (hv : ∀ k : Box t, ∀ z w : ℕ, z^3+w^2=n → value k z w < p^4)
    (x y : R p) (hy : res p y ≠ 0) (he : x^3+y^2=n) :
    ∃ S : Finset ℕ, S.card ≤ 5 ∧ ∀ z w : ℕ, z^3+w^2=n → (z : ZMod p) = res p x →
      (w : ZMod p) = res p y → w^2 ∈ S := by
  obtain ⟨k,l,hne,h⟩ := collision hp ht x y hy
  obtain ⟨S,hs,hS⟩ := relation_bound n k l hne
  refine ⟨S,hs,?_⟩
  intro z w e hz hw
  have e' : (z : R p)^3 + (w : R p)^2 = x^3+y^2 := by
    rw [he,← Nat.cast_pow,← Nat.cast_pow,← Nat.cast_add,e]
  have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp (h z w hz hw e')
  exact hS z w e (hmod.eq_of_lt_of_lt (hv k z w e) (hv l z w e))

private lemma per_abscissa {p t n : ℕ} [Fact p.Prime] (hp : 2 < p) (ht : p^10 < t^32)
    (hv : ∀ k : Box t, ∀ z w : ℕ, z^3+w^2=n → value k z w < p^4) (r : ZMod p) :
    ∃ S : Finset ℕ, S.card ≤ 10 ∧ ∀ z w : ℕ, z^3+w^2=n → (z : ZMod p) = r →
      ¬p ∣ w → w^2 ∈ S := by
  by_cases hex : ∃ u v : ℕ, u^3+v^2=n ∧ (u : ZMod p) = r ∧ ¬p ∣ v
  · obtain ⟨u,v,e,rfl,hv'⟩ := hex
    have e' : (u : R p)^3+(v : R p)^2=n := by
      rw [← Nat.cast_pow,← Nat.cast_pow,← Nat.cast_add,e]
    have hunit : res p v ≠ 0 := by rwa [map_natCast,Ne,ZMod.natCast_eq_zero_iff]
    obtain ⟨S,hs,hS⟩ := local_bound hp ht hv u v hunit e'
    obtain ⟨T,ht',hT⟩ := local_bound hp ht hv u (-(v:R p))
      (by rw [map_neg,neg_ne_zero]; exact hunit) (by rw [neg_sq]; exact e')
    refine ⟨S ∪ T, (card_union_le _ _).trans (by omega), ?_⟩
    intro z w e₁ hz _
    have e₁' : (z : ZMod p)^3+(w : ZMod p)^2=(u : ZMod p)^3+(v : ZMod p)^2 := by
      simp only [← Nat.cast_pow,← Nat.cast_add,e₁,e]
    rw [hz] at e₁'
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (add_left_cancel e₁') with hw|hw
    · exact mem_union_left _ (hS _ _ e₁ (by rwa [map_natCast]) (by rwa [map_natCast]))
    · exact mem_union_right _ (hT _ _ e₁ (by rwa [map_natCast]) (by rwa [map_neg,map_natCast]))
  · refine ⟨∅,by simp,?_⟩
    exact fun z w e hz hw => (hex ⟨z,w,e,hz,hw⟩).elim

private lemma per_prime {p t n : ℕ} (h : p.Prime) (hp : 2 < p) (ht : p^10 < t^32)
    (hv : ∀ k : Box t, ∀ z w : ℕ, z^3+w^2=n → value k z w < p^4) :
    ∃ S : Finset ℕ, S.card ≤ p*10 ∧ ∀ z w : ℕ, z^3+w^2=n → ¬p ∣ w → w^2 ∈ S := by
  let _ : Fact p.Prime := ⟨h⟩
  choose f hf hU using per_abscissa hp ht hv
  refine ⟨univ.biUnion f, ?_, ?_⟩
  · simpa [ZMod.card] using card_biUnion_le_card_mul univ f 10 (fun r _ => hf r)
  · exact fun z w e hw => mem_biUnion.mpr ⟨z,mem_univ _,hU _ z w e rfl hw⟩

-- The box has volume t^32. The code space has size p^10, with p of order t^3.
-- The fixed scale factors leave room for the loss of 10 per residue and for
-- the range of the three primes. Only the existence of a threshold matters.
private abbrev D : ℕ := 10^9
private abbrev M : ℕ := 10^24

private lemma bounds {n t x y : ℕ} (hn : n ≤ (2*D*t)^12) (he : x^3+y^2=n) :
    x ≤ (2*D*t)^4 ∧ y ≤ (2*D*t)^6 := by
  constructor
  · apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    rw [← pow_mul]
    exact le_trans (show x^3 ≤ n by omega) hn
  · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul]
    exact le_trans (show y^2 ≤ n by omega) hn

private lemma small_value {n t p : ℕ} (hn : n ≤ (2*D*t)^12)
    (hp : M*t^3 < p) (k : Box t) (x y : ℕ) (he : x^3+y^2=n) : value k x y < p^4 := by
  obtain ⟨hx,hy⟩ := bounds hn he
  rcases k with ⟨a,b,c,d,e⟩
  calc
    value (a,b,c,d,e) x y ≤ t^12 + t^8*(2*D*t)^4 + t^4*((2*D*t)^4)^2 +
        t^6*(2*D*t)^6 + t^2*(2*D*t)^4*(2*D*t)^6 := by
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a.isLt.le
        (Nat.mul_le_mul b.isLt.le hx)) (Nat.mul_le_mul c.isLt.le (Nat.pow_le_pow_left hx 2)))
        (Nat.mul_le_mul d.isLt.le hy)) (Nat.mul_le_mul (Nat.mul_le_mul e.isLt.le hx) hy)
    _ = (1 + (2*D)^4 + (2*D)^8 + (2*D)^6 + (2*D)^10) * t^12 := by ring
    _ ≤ M^4 * t^12 := Nat.mul_le_mul_right _ (by decide)
    _ = (M*t^3)^4 := by ring
    _ < p^4 := (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mpr hp

private lemma small_codes {t p : ℕ} (ht : (8*M)^5 < t) (hp : p ≤ 8*(M*t^3)) :
    p^10 < t^32 := by
  have ht0 : 0 < t := by omega
  calc
    p^10 ≤ (8*(M*t^3))^10 := Nat.pow_le_pow_left hp _
    _ = ((8*M)^5)^2 * t^30 := by ring
    _ < t^2 * t^30 := Nat.mul_lt_mul_of_pos_right
      ((Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mpr ht) (by positivity)
    _ = t^32 := by ring

private lemma at_scale {n t p : ℕ} (hn : n ≤ (2*D*t)^12) (ht : (8*M)^5 < t)
    (hp : p.Prime) (hl : M*t^3 < p) (hu : p ≤ 8*(M*t^3)) :
    ∃ S : Finset ℕ, S.card ≤ p*10 ∧ ∀ z w : ℕ, z^3+w^2=n → ¬p ∣ w → w^2 ∈ S := by
  have ht0 : 0 < t := by omega
  have hl' : 2 < p := lt_of_le_of_lt (le_trans (show 2 ≤ M by decide)
    (Nat.le_mul_of_pos_right _ (pow_pos ht0 3))) hl
  exact per_prime hp hl' (small_codes ht hu) (small_value hn hl)

private lemma large_product {t p q r : ℕ} (ht : 0 < t) (hp : M*t^3 < p)
    (hq : M*t^3 < q) (hr : M*t^3 < r) : (2*D*t)^6 < p*q*r := by
  calc
    (2*D*t)^6 = (2*D)^6*t^6 := mul_pow _ _ _
    _ < M^3*t^6 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ ≤ M^3*t^9 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht (by decide))
    _ = (M*t^3)*(M*t^3)*(M*t^3) := by ring
    _ ≤ p*q*r := Nat.mul_le_mul (Nat.mul_le_mul hp.le hq.le) hr.le

-- Every nonzero ordinate is smaller than the product of our three primes,
-- so the three smooth covers together capture the entire curve.
private theorem cover (n t : ℕ) (hl : (D*t)^12 ≤ n) (hu : n ≤ (2*D*t)^12)
    (ht : (8*M)^5 < t) (hnc : ¬ ∃ m : ℕ, n = m^3) :
    ∃ S : Finset ℕ, S.card ≤ n.sqrt.sqrt ∧ ∀ x y : ℕ, x^3+y^2=n → y^2 ∈ S := by
  have ht0 : 0 < t := by omega
  have hm : 0 < M*t^3 := Nat.mul_pos (by decide) (pow_pos ht0 _)
  obtain ⟨p,hp,hpl,hpu⟩ := Nat.exists_prime_lt_and_le_two_mul (M*t^3) hm.ne'
  obtain ⟨q,hq,hql,hqu⟩ := Nat.exists_prime_lt_and_le_two_mul (2*(M*t^3)) (by omega)
  obtain ⟨r,hr,hrl,hru⟩ := Nat.exists_prime_lt_and_le_two_mul (4*(M*t^3)) (by omega)
  obtain ⟨A,ha,hA⟩ := at_scale hu ht hp hpl (by omega)
  obtain ⟨B,hb,hB⟩ := at_scale hu ht hq (by omega) (by omega)
  obtain ⟨C,hc,hC⟩ := at_scale hu ht hr (by omega) (by omega)
  refine ⟨A ∪ B ∪ C, ?_, ?_⟩
  · calc
      (A ∪ B ∪ C).card ≤ (A ∪ B).card + C.card := card_union_le _ _
      _ ≤ A.card + B.card + C.card := Nat.add_le_add (card_union_le _ _) (le_refl _)
      _ ≤ 140*(M*t^3) := by omega
      _ = 140*M*t^3 := by ring
      _ ≤ D^3*t^3 := Nat.mul_le_mul_right _ (by decide)
      _ = (D*t)^3 := (mul_pow _ _ _).symm
      _ ≤ n.sqrt.sqrt := by
        rw [Nat.le_sqrt',Nat.le_sqrt',← pow_mul,← pow_mul]
        exact hl
  intro x y he
  by_cases hpy : p ∣ y
  · by_cases hqy : q ∣ y
    · have hry : ¬r ∣ y := by
        intro h
        have hpq := (Nat.coprime_primes hp hq).mpr (by omega)
        have hpr := (Nat.coprime_primes hp hr).mpr (by omega)
        have hqr := (Nat.coprime_primes hq hr).mpr (by omega)
        have hd := (hpr.mul_left hqr).mul_dvd_of_dvd_of_dvd
          (hpq.mul_dvd_of_dvd_of_dvd hpy hqy) h
        have hy : 0 < y := by
          by_contra! h'
          apply hnc
          exact ⟨x,by simpa [show y=0 by omega] using he.symm⟩
        exact (large_product (q:=q) (r:=r) ht0 hpl (by omega) (by omega)).not_ge
          ((Nat.le_of_dvd hy hd).trans (bounds hu he).2)
      exact mem_union_right _ (hC x y he hry)
    exact mem_union_left _ (mem_union_right _ (hB x y he hqy))
  exact mem_union_left _ (mem_union_left _ (hA x y he hpy))

private lemma choose_scale (n : ℕ) (h : (D*((8*M)^5+1))^12 ≤ n) :
    ∃ t : ℕ, (D*t)^12 ≤ n ∧ n ≤ (2*D*t)^12 ∧ (8*M)^5 < t := by
  let f : ℕ → Prop := fun t => (D*t)^12 ≤ n
  let _ : DecidablePred f := fun t => Nat.decLe _ _
  let t := Nat.findGreatest f n
  have bound (k : ℕ) (hk : f k) : k ≤ n :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < D)).trans ((Nat.le_pow (by decide : 0 < 12)).trans hk)
  have ht : (8*M)^5 < t := by
    by_contra! he
    exact Nat.findGreatest_is_greatest (P := f) (n := n)
      (show t < (8*M)^5 + 1 from Nat.lt_succ_of_le he) (bound _ h) h
  have hn : ¬ f (t+1) := by
    intro he
    exact Nat.findGreatest_is_greatest (P := f) (n := n) (Nat.lt_succ_self t) (bound _ he) he
  refine ⟨t,Nat.findGreatest_spec (P := f) (bound _ h) h,?_,ht⟩
  have hl : D*(t+1) ≤ 2*D*t := by
    rw [mul_assoc, mul_left_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  exact (lt_of_not_ge hn).le.trans (Nat.pow_le_pow_left hl _)

private theorem finish : ∃ N : ℕ, ∀ n ≥ N, (¬ ∃ m : ℕ, n = m^3) →
    ∃ S : Finset ℕ, S.card ≤ n.sqrt.sqrt ∧ ∀ x y : ℕ, x^3+y^2=n → y^2 ∈ S := by
  refine ⟨(D*((8*M)^5+1))^12,?_⟩
  intro n hn hnc
  obtain ⟨t,hl,hu,ht⟩ := choose_scale n hn
  exact cover n t hl hu ht hnc

end CubeSquare

theorem OMA.solution : OMA.R_oeis_a356295_R1_H1_R1.H2 := by
  exact CubeSquare.finish

