import OMAReductions.R_mo_446494_R2_H2_R1

-- Reduction mo-446494.R2.H2.R1.H2.R1 of step mo-446494.R2.H2.R1.H2
-- Credit: @para1lel

namespace OMA.R_mo_446494_R2_H2_R1_H2_R1

/-!
Normalize at a residue where the four values are 1 modulo 3, as in
MathOverflow 446494 and @damred's reduction #258235. Clear a common
multiplier M = 3^d u, writing M αᵢ(t+3X) = M + gᵢ. We study the first
Newton slope A/B of the gᵢ relative to M, in lowest terms. The weight
of a nonzero coefficient c at j is A j + B v₃(c). At this slope some
gᵢ has weight Bd, and all have weight at least Bd.

Write U for their sum. The cubic equation forces U to have weight
*exactly* Bd + B/3. A larger weight would give an ordinary Markoff
triple over F₃[X] vanishing at zero. Vieta descent rules this out.
Thus 3 divides B. In the first remaining case, the terms of U attaining
this weight have indices congruent to B/3 modulo B. In the second they
are congruent to 2B/3. These supply the two possible Frobenius corrections
to the Markoff equation. The argument also excludes all slopes ≤ 1/3.
-/

open Polynomial Finset

def H1 : Prop :=
  ∀ (g : Fin 4 → ℤ[X]) (d A B : ℕ) (u P q : ℤ),
    let M := 3 ^ d * u
    let U := ∑ i, g i
    let w := fun (f : ℤ[X]) (j : ℕ) => A * j + B * padicValInt 3 (f.coeff j)
    0 < B → A.Coprime B → B < 3 * A → 3 ∣ B → A % 3 = 1 →
    ¬ (3 : ℤ) ∣ u → ¬ (3 : ℤ) ∣ P →
    (∀ i, 3 * M ∣ (g i).coeff 0) → (∀ i (n : ℤ), M ∣ (g i).eval n) →
    (∀ i, ∀ j ∈ (g i).support, B * d ≤ w (g i) j) →
    (∃ i, ∃ j ∈ (g i).support, w (g i) j = B * d) →
    (∀ j ∈ U.support, 3 * (B * d) + B ≤ 3 * w U j) →
    (∃ j ∈ U.support, 3 * w U j = 3 * (B * d) + B) →
    (∀ j ∈ U.support, 3 * w U j = 3 * (B * d) + B → ∃ k, 3*j = B*(3*k+4)) →
    (∑ i, (C M + g i) ^ 3) ≠ (C M) ^ 3 * (C (3 * P) * X + C (4 + 9 * q))

def H2 : Prop :=
  ∀ (g : Fin 4 → ℤ[X]) (d A B : ℕ) (u P q : ℤ),
    let M := 3 ^ d * u
    let U := ∑ i, g i
    let w := fun (f : ℤ[X]) (j : ℕ) => A * j + B * padicValInt 3 (f.coeff j)
    0 < B → A.Coprime B → B < 3 * A → 3 ∣ B → A % 3 = 2 →
    ¬ (3 : ℤ) ∣ u → ¬ (3 : ℤ) ∣ P →
    (∀ i, 3 * M ∣ (g i).coeff 0) → (∀ i (n : ℤ), M ∣ (g i).eval n) →
    (∀ i, ∀ j ∈ (g i).support, B * d ≤ w (g i) j) →
    (∃ i, ∃ j ∈ (g i).support, w (g i) j = B * d) →
    (∀ j ∈ U.support, 3 * (B * d) + B ≤ 3 * w U j) →
    (∃ j ∈ U.support, 3 * w U j = 3 * (B * d) + B) →
    (∀ j ∈ U.support, 3 * w U j = 3 * (B * d) + B → ∃ k, 3*j = B*(3*k+2)) →
    (∑ i, (C M + g i) ^ 3) ≠ (C M) ^ 3 * (C (3 * P) * X + C (4 + 9 * q))

section Markoff

/- The ternary quadratic form is anisotropic on every coordinate plane. -/
private lemma anisotropic {x y : (ZMod 3)[X]} (h : x ^ 2 + y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  by_cases hx : x = 0
  · simp [hx] at h
    exact ⟨hx, h⟩
  by_cases hy : y = 0
  · simp [hy, hx] at h
  have eq : x ^ 2 = -(y ^ 2) := eq_neg_of_add_eq_zero_left h
  have lc := congrArg leadingCoeff eq
  rw [leadingCoeff_neg, leadingCoeff_pow, leadingCoeff_pow] at lc
  have hbad : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → a ^ 2 ≠ -(b ^ 2) := by decide
  exact (hbad _ _ (leadingCoeff_ne_zero.mpr hx) (leadingCoeff_ne_zero.mpr hy) lc).elim

private lemma markoff (x y z : (ZMod 3)[X])
    (hx : x.coeff 0 = 0) (hy : y.coeff 0 = 0) (hz : z.coeff 0 = 0)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = x * y * z) : x = 0 ∧ y = 0 ∧ z = 0 := by
  suffices aux : ∀ n : ℕ, ∀ a b c : (ZMod 3)[X], a.natDegree + b.natDegree + c.natDegree ≤ n →
      a.coeff 0 = 0 → b.coeff 0 = 0 → c.coeff 0 = 0 →
      a ^ 2 + b ^ 2 + c ^ 2 = a * b * c → a = 0 ∧ b = 0 ∧ c = 0 from
    aux _ x y z le_rfl hx hy hz h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have largest (a b c : (ZMod 3)[X]) (ha : a.coeff 0 = 0) (hb : b.coeff 0 = 0)
        (hc : c.coeff 0 = 0) (hab : a.natDegree ≤ c.natDegree) (hbc : b.natDegree ≤ c.natDegree)
        (hn : a.natDegree + b.natDegree + c.natDegree ≤ n)
        (he : a ^ 2 + b ^ 2 + c ^ 2 = a * b * c) : a = 0 ∧ b = 0 ∧ c = 0 := by
      by_cases az : a = 0
      · exact ⟨az, anisotropic (by simpa [az] using he)⟩
      by_cases bz : b = 0
      · obtain ⟨e,_⟩ := anisotropic (x := a) (y := c) (by simpa [bz] using he)
        exact (az e).elim
      by_cases cz : c = 0
      · obtain ⟨e,_⟩ := anisotropic (x := a) (y := b) (by simpa [cz] using he)
        exact (az e).elim
      have ap : 0 < a.natDegree := Nat.pos_of_ne_zero fun e =>
        az ((eq_C_of_natDegree_eq_zero e).trans (by rw [ha, map_zero]))
      have bp : 0 < b.natDegree := Nat.pos_of_ne_zero fun e =>
        bz ((eq_C_of_natDegree_eq_zero e).trans (by rw [hb, map_zero]))
      have db := natDegree_add_le (a ^ 2) (b ^ 2)
      simp only [natDegree_pow] at db
      have dt := natDegree_add_le (a ^ 2 + b ^ 2) (c ^ 2)
      rw [he, natDegree_mul (mul_ne_zero az bz) cz, natDegree_mul az bz, natDegree_pow] at dt
      let r := a * b - c
      have hr : c * r = a ^ 2 + b ^ 2 := by unfold r; linear_combination -he
      have rn : r ≠ 0 := fun e => az (anisotropic (x := a) (y := b)
        (hr.symm.trans (by rw [e, mul_zero]))).1
      have dr := congrArg natDegree hr
      rw [natDegree_mul cz rn] at dr
      have lower : a.natDegree + b.natDegree + r.natDegree < n := by omega
      have hr0 : r.coeff 0 = 0 := by simp [r, coeff_mul, ha, hc]
      have eqr : a ^ 2 + b ^ 2 + r ^ 2 = a * b * r := by unfold r; linear_combination he
      exact (az (ih _ lower a b r le_rfl ha hb hr0 eqr).1).elim
    intro a b c hn ha hb hc he
    by_cases hab : a.natDegree ≤ c.natDegree
    · by_cases hbc : b.natDegree ≤ c.natDegree
      · exact largest a b c ha hb hc hab hbc hn he
      · obtain ⟨u,v,w⟩ := largest a c b ha hc hb (by omega) (by omega) (by omega)
          (by linear_combination he)
        exact ⟨u,w,v⟩
    · by_cases hba : b.natDegree ≤ a.natDegree
      · obtain ⟨u,v,w⟩ := largest b c a hb hc ha hba (by omega) (by omega)
          (by linear_combination he)
        exact ⟨w,u,v⟩
      · obtain ⟨u,v,w⟩ := largest a c b ha hc hb (by omega) (by omega) (by omega)
          (by linear_combination he)
        exact ⟨u,w,v⟩

private lemma nontrivial_defect (G : Fin 4 → (ZMod 3)[X]) (a : (ZMod 3)[X])
    (ha : a^2 = 1) (hg : ∀ i, (G i).coeff 0 = 0) (hs : ∑ i, G i = 0)
    (hn : ∃ i, G i ≠ 0) :
    (G 0 + G 1)*(G 1 + G 2)*(G 0 + G 2) - a*(∑ i, G i ^ 2) ≠ 0 := by
  intro he
  rw [Fin.sum_univ_four] at hs he
  let x := G 0 + G 1
  let y := G 1 + G 2
  let z := G 0 + G 2
  have hx : x.coeff 0 = 0 := by simp [x, hg]
  have hy : y.coeff 0 = 0 := by simp [y, hg]
  have hz : z.coeff 0 = 0 := by simp [z, hg]
  have eq : (a*x)^2 + y^2 + z^2 = a*x*y*z := by
    rw [mul_pow, ha, one_mul]
    unfold x y z
    linear_combination -a * he - (G 0 ^ 2 + G 1 ^ 2 + G 2 ^ 2 + G 3 ^ 2) * ha +
      (G 0 + G 1 + G 2 - G 3) * hs
  obtain ⟨h1,h2,h3⟩ := markoff _ _ _ (by simp [coeff_mul, hx]) hy hz eq
  have h4 : x = 0 := by rw [← one_mul x, ← ha, sq, mul_assoc, h1, mul_zero]
  unfold x at h4
  unfold y at h2
  unfold z at h3
  have ho : G 0 = 0 := by
    apply (mul_eq_zero.mp (show 2 * G 0 = 0 by linear_combination h4 - h2 + h3)).resolve_left
    intro e
    have h := congrArg (eval (0 : ZMod 3)) e
    exact (by decide : (2 : ZMod 3) ≠ 0) (by simpa using h)
  obtain ⟨i,hi⟩ := hn
  apply hi
  fin_cases i
  · exact ho
  · simpa [ho] using h4
  · simpa [ho] using h3
  · change G 3 = 0
    linear_combination hs - h4 - h3 + ho

private lemma product_high {G : Fin 4 → (ZMod 3)[X]} (a : (ZMod 3)[X]) (k : ℕ)
    (h : ∀ i, X^k ∣ G i) :
    X^(2*k) ∣ (G 0 + G 1)*(G 1 + G 2)*(G 0 + G 2) - a*(∑ i, G i ^ 2) := by
  rw [Nat.mul_comm, pow_mul, sq]
  exact dvd_sub (dvd_mul_of_dvd_left (mul_dvd_mul (dvd_add (h 0) (h 1))
    (dvd_add (h 1) (h 2))) _) (dvd_mul_of_dvd_right (dvd_sum fun i _ => by
      rw [sq]; exact mul_dvd_mul (h i) (h i)) _)

private lemma cube_term (t : (ZMod 3)[X]) (j : ℕ) : (t^3).coeff (j*3) = t.coeff j := by
  rw [← map_frobenius_expand, coeff_map, coeff_expand_mul (by decide : 0 < 3)]
  exact ZMod.pow_card _

end Markoff

private lemma threepow (d : ℕ) : padicValInt 3 ((3:ℤ)^d) = d := by
  induction d with
  | zero => norm_num [padicValInt.eq_zero_of_not_dvd (p := 3) (z := 1) (by decide)]
  | succ d ih =>
    rw [pow_succ, padicValInt.mul (by positivity) (by decide), ih]
    exact congrArg (d + ·) (padicValInt.self (show 1 < 3 by decide))

private lemma factor_three {x : ℤ} (hx : x ≠ 0) :
    ∃ w : ℤ, x = 3 ^ padicValInt 3 x * w ∧ ¬ (3 : ℤ) ∣ w := by
  obtain ⟨n,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hx) 3 (by decide)
  have h : ¬ (3 : ℤ) ∣ (u : ℤ) := by exact_mod_cast hu
  have hs : ¬ (3 : ℤ) ∣ x.sign := by
    rcases lt_or_gt_of_ne hx with h|h
    · rw [Int.sign_eq_neg_one_of_neg h]; decide
    · rw [Int.sign_eq_one_of_pos h]; decide
  let w : ℤ := x.sign * u
  have hw : ¬ (3 : ℤ) ∣ w := fun e => (Int.prime_three.dvd_mul.mp e).elim hs h
  have e : x = 3 ^ n * w := by
    unfold w
    calc
      x = x.sign * x.natAbs := (Int.sign_mul_natAbs _).symm
      _ = _ := by rw [he]; push_cast; ring
  have hv : padicValInt 3 x = n := by
    have hw0 : w ≠ 0 := fun h => hw (h ▸ dvd_zero _)
    rw [e, padicValInt.mul (by positivity) hw0, threepow,
      padicValInt.eq_zero_of_not_dvd (p := 3) (by exact hw), add_zero]
  exact ⟨w, by rw [hv]; exact e, hw⟩

/- W E j c z says that cXʲ has weight at least E, with residue z at
   weight E. We only take initial forms, never rounding the slope. -/
section Weight
variable {A B : ℕ} {W : ℕ → ℕ → ℤ → ZMod 3 → Prop}
  (hB : 0 < B)
  (hw : ∀ E j c z, W E j c z ↔ ∃ v : ℕ, ∃ w : ℤ, c = 3 ^ v * w ∧
    E ≤ A * j + B * v ∧ z = if E = A * j + B * v then (w : ZMod 3) else 0)

include hB hw

private lemma wzero (E j : ℕ) : W E j 0 0 := by
  refine (hw ..).mpr ⟨E,0,by simp,?_,by simp⟩
  have := Nat.mul_le_mul_right E hB
  omega

omit hB in
private lemma wraise {E E' j c z} (h : W E j c z) (hlt : E' < E) : W E' j c 0 := by
  obtain ⟨v,w,hc,he,_⟩ := (hw ..).mp h
  exact (hw ..).mpr ⟨v,w,hc,hlt.le.trans he,(if_neg (hlt.trans_le he).ne).symm⟩

omit hw in
private lemma walign {E j v v' : ℕ} {w w' : ℤ} (hle : v ≤ v')
    (hc : (3 : ℤ) ^ v * w = 3 ^ v' * w') (he : E ≤ A * j + B * v) :
    (if E = A * j + B * v then (w : ZMod 3) else 0) =
      (if E = A * j + B * v' then (w' : ZMod 3) else 0) := by
  rcases hle.eq_or_lt with rfl|lt
  · rw [mul_left_cancel₀ (by positivity : (3:ℤ)^v ≠ 0) hc]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lt
  rw [Nat.succ_eq_add_one, add_assoc, pow_add, mul_assoc] at hc
  have e := mul_left_cancel₀ (by positivity : (3:ℤ)^v ≠ 0) hc
  have q : (w : ZMod 3) = 0 := by
    rw [e, pow_add, pow_one, Int.cast_mul, Int.cast_mul, show ((3:ℤ) : ZMod 3) = 0 by decide,
      zero_mul, zero_mul]
  have hm := Nat.mul_lt_mul_of_pos_left lt hB
  rw [q, if_neg (by omega : E ≠ A * j + B * (v.succ + k))]
  simp

private lemma wunique {E j c z z'} (h : W E j c z) (h' : W E j c z') : z = z' := by
  obtain ⟨v,w,e,he,rfl⟩ := (hw ..).mp h
  obtain ⟨v',w',e',he',rfl⟩ := (hw ..).mp h'
  rcases le_total v v' with l|l
  · exact walign hB l (e.symm.trans e') he
  · exact (walign hB l (e'.symm.trans e) he').symm

private lemma wadd {E j c z c' z'} (h : W E j c z) (h' : W E j c' z') :
    W E j (c + c') (z + z') := by
  obtain ⟨v,w,e,he,rfl⟩ := (hw ..).mp h
  obtain ⟨v',w',e',he',rfl⟩ := (hw ..).mp h'
  have aux (n m : ℕ) (a b : ℤ) (hn : E ≤ A * j + B * n) (hl : n ≤ m) :
      W E j (3 ^ n * a + 3 ^ m * b)
        ((if E = A * j + B * n then (a : ZMod 3) else 0) +
         (if E = A * j + B * m then (b : ZMod 3) else 0)) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
    refine (hw ..).mpr ⟨n,a + 3 ^ k * b,by rw [pow_add, mul_add, mul_assoc],hn,?_⟩
    have p := walign hB (j := j) hl
      (show (3:ℤ)^n * (3 ^ k * b) = 3 ^ (n+k) * b by rw [pow_add, mul_assoc]) hn
    rw [← p]; split <;> simp
  rw [e, e']
  rcases le_total v v' with l|l
  · exact aux v v' w w' he l
  · rw [add_comm]
    conv => arg 4; rw [add_comm]
    exact aux v' v w' w he' l

omit hB in
private lemma wmul {E E' j k c z c' z'} (h : W E j c z) (h' : W E' k c' z') :
    W (E + E') (j + k) (c * c') (z * z') := by
  obtain ⟨v,w,e,he,rfl⟩ := (hw ..).mp h
  obtain ⟨v',w',e',he',rfl⟩ := (hw ..).mp h'
  refine (hw ..).mpr ⟨v+v',w*w',by rw [e,e',pow_add]; ring,?_,?_⟩
  · rw [mul_add, mul_add]; omega
  · rw [mul_add, mul_add B]; push_cast
    split_ifs <;> first | omega | simp

private lemma wsum {ι : Type} {E j} (s : Finset ι) (f : ι → ℤ) (g : ι → ZMod 3)
    (h : ∀ i ∈ s, W E j (f i) (g i)) : W E j (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wzero hB hw E j
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact wadd hB hw (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

private lemma wform {E} {f : ℤ[X]}
    (hf : ∀ j ∈ f.support, E ≤ A * j + B * padicValInt 3 (f.coeff j)) :
    ∃ p : (ZMod 3)[X], (∀ j, W E j (f.coeff j) (p.coeff j)) ∧
      ∀ j ∈ f.support, E = A * j + B * padicValInt 3 (f.coeff j) → p.coeff j ≠ 0 := by
  have aux (j : ℕ) : ∃ z, W E j (f.coeff j) z ∧
      (j ∉ f.support → z = 0) ∧
      (j ∈ f.support → E = A * j + B * padicValInt 3 (f.coeff j) → z ≠ 0) := by
    by_cases hj : j ∈ f.support
    · obtain ⟨w,e,hw0⟩ := factor_three (mem_support_iff.mp hj)
      refine ⟨_,(hw ..).mpr ⟨_,w,e,hf j hj,rfl⟩,fun h => (h hj).elim,fun _ h => ?_⟩
      rw [if_pos h, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hw0
    · rw [notMem_support_iff.mp hj]
      exact ⟨0,wzero hB hw E j,fun _ => rfl,fun h => (hj h).elim⟩
  choose z hz using aux
  let p := ∑ j ∈ f.support, C (z j) * X ^ j
  have h (j : ℕ) : p.coeff j = z j := by
    unfold p
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow, sum_ite_eq]
    split <;> [rfl; exact ((hz j).2.1 ‹_›).symm]
  exact ⟨p, fun j => h j ▸ (hz j).1, fun j hj he => by rw [h]; exact (hz j).2.2 hj he⟩

variable {R : ℕ → ℤ[X] → (ZMod 3)[X] → Prop}
  (hr : ∀ E p q, R E p q ↔ ∀ j, W E j (p.coeff j) (q.coeff j))
include hr

private lemma runique {E p q q'} (h : R E p q) (h' : R E p q') : q = q' :=
  Polynomial.ext fun j => wunique hB hw ((hr ..).mp h j) ((hr ..).mp h' j)

omit hB in
private lemma rlower {E E' p q} (h : R E p q) (hlt : E' < E) : R E' p 0 := by
  refine (hr ..).mpr fun j => ?_
  rw [coeff_zero]
  exact wraise hw ((hr ..).mp h j) hlt

private lemma radd {E p p' q q'} (h : R E p q) (h' : R E p' q') : R E (p+p') (q+q') := by
  refine (hr ..).mpr fun j => ?_
  rw [coeff_add, coeff_add]
  exact wadd hB hw ((hr ..).mp h j) ((hr ..).mp h' j)

private lemma rmul {E E' p p' q q'} (h : R E p q) (h' : R E' p' q') :
    R (E+E') (p*p') (q*q') := by
  refine (hr ..).mpr fun j => ?_
  rw [coeff_mul, coeff_mul]
  refine wsum hB hw _ _ _ (fun i hi => ?_)
  have he : i.1 + i.2 = j := mem_antidiagonal.mp hi
  rw [← he]
  exact wmul hw ((hr ..).mp h i.1) ((hr ..).mp h' i.2)

private lemma rpow {E p q} (h : R E p q) (n : ℕ) : R (n*E) (p^n) (q^n) := by
  induction n with
  | zero =>
    rw [zero_mul, pow_zero, pow_zero]
    refine (hr ..).mpr fun j => ?_
    rw [coeff_one, coeff_one]
    by_cases hj : j = 0
    · subst j
      exact (hw ..).mpr ⟨0,1,by simp, by simp, by simp⟩
    · rw [if_neg hj, if_neg hj]
      exact wzero hB hw _ _
  | succ n ih =>
    rw [Nat.succ_mul, pow_succ, pow_succ]
    exact rmul hB hw hr ih h

private lemma rc (v : ℕ) (u : ℤ) : R (B*v) (C (3^v*u)) (C (u : ZMod 3)) := by
  refine (hr ..).mpr fun j => ?_
  rw [coeff_C, coeff_C]
  split
  · subst j; exact (hw ..).mpr ⟨v,u,rfl,by simp,by simp⟩
  · exact wzero hB hw _ _

private lemma rx (hA : 0 < A) : R 0 X 0 := by
  refine (hr ..).mpr fun j => ?_
  rw [coeff_X, coeff_zero]
  split
  · subst j; exact (hw ..).mpr ⟨0,1,by simp,by simp,by simp [hA.ne]⟩
  · exact wzero hB hw _ _

private lemma rsub {E p p' q q'} (h : R E p q) (h' : R E p' q') : R E (p-p') (q-q') := by
  have hneg : R 0 (-1) (-1) := by simpa using rc hB hw hr 0 (-1)
  simpa [sub_eq_add_neg] using radd hB hw hr h (by
    simpa only [zero_add, neg_one_mul] using rmul hB hw hr hneg h')

private lemma rsquareSum {E} {p : Fin 4 → ℤ[X]} {q : Fin 4 → (ZMod 3)[X]}
    (h : ∀ i, R E (p i) (q i)) (n : ℕ) : R (n*E) (∑ i, p i ^ n) (∑ i, q i ^ n) := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  exact radd hB hw hr (radd hB hw hr (radd hB hw hr
    (rpow hB hw hr (h 0) n) (rpow hB hw hr (h 1) n)) (rpow hB hw hr (h 2) n))
      (rpow hB hw hr (h 3) n)

private lemma rmin (p : ℤ[X]) (hp : p ≠ 0) :
    ∃ j ∈ p.support, (∀ k ∈ p.support,
      A*j + B*padicValInt 3 (p.coeff j) ≤ A*k + B*padicValInt 3 (p.coeff k)) ∧
      ∃ q, R (A*j+B*padicValInt 3 (p.coeff j)) p q ∧ q ≠ 0 := by
  obtain ⟨j,hj,h⟩ := exists_min_image p.support (fun k => A*k + B*padicValInt 3 (p.coeff k))
    (show p.support.Nonempty from ⟨_,mem_support_iff.mpr (by
      rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hp)⟩)
  obtain ⟨q,hq,hkey⟩ := wform hB hw (f := p) h
  exact ⟨j,hj,h,q,(hr ..).mpr hq,fun e => hkey j hj rfl (by rw [e,coeff_zero])⟩

private lemma rzero (E : ℕ) : R E 0 0 := by
  exact (hr ..).mpr (fun j => by rw [coeff_zero,coeff_zero]; exact wzero hB hw E j)

private lemma runit {E p q} (h : R E p q) (hp : p = 0) : q = 0 := by
  subst p
  exact runique hB hw hr h (rzero hB hw hr E)

private lemma rthree {E p q} (h : R E p q) : R (E+B) (3*p) q := by
  have t : R B 3 1 := by simpa using rc hB hw hr 1 1
  simpa [add_comm B] using rmul hB hw hr t h

/- The initial form of U³ is the cube of that of U, so there can be
   no cancellation at its minimal weight. Multiplication by 3 on the
   right shifts the weight by B. -/
private lemma cubic_order {E : ℕ} {U T : ℤ[X]} {s D : (ZMod 3)[X]}
    (hu : R E U s) (ht : R (3*E) T D) (he : U^3 = 3*T) :
    s = 0 ∧ (D ≠ 0 →
      (∀ k ∈ U.support, 3 * E + B ≤ 3 * (A*k+B*padicValInt 3 (U.coeff k))) ∧
      (∃ k ∈ U.support, 3 * (A*k+B*padicValInt 3 (U.coeff k)) = 3 * E + B) ∧
      ∃ t : (ZMod 3)[X], t^3 = D ∧
        ∀ j ∈ U.support, 3*(A*j+B*padicValInt 3 (U.coeff j)) = 3*E+B → t.coeff j ≠ 0) := by
  have e := rthree hB hw hr ht
  rw [← he] at e
  have h0 := rlower hw hr e (Nat.lt_add_of_pos_right hB)
  have hs : s^3 = 0 := runique hB hw hr (rpow hB hw hr hu 3) h0
  refine ⟨by simpa using hs, fun hd => ?_⟩
  have hu' : U ≠ 0 := by
    intro hz
    exact hd (runit hB hw hr e (by rw [hz]; simp))
  obtain ⟨j,hj,hmin,t,ht',ht0⟩ := rmin hB hw hr U hu'
  have ht3 := rpow hB hw hr ht' 3
  have eq : 3 * (A*j+B*padicValInt 3 (U.coeff j)) = 3*E+B := by
    rcases lt_trichotomy (3*(A*j+B*padicValInt 3 (U.coeff j))) (3*E+B) with hl|hl|hl
    · exact (pow_ne_zero 3 ht0 (runique hB hw hr ht3 (rlower hw hr e hl))).elim
    · exact hl
    · exact (hd (runique hB hw hr e (rlower hw hr ht3 hl))).elim
  rw [eq] at ht3
  refine ⟨fun k hk => by rw [← eq]; exact Nat.mul_le_mul_left _ (hmin k hk),
    ⟨j,hj,eq⟩,t,runique hB hw hr ht3 e,?_⟩
  intro k hk heq
  obtain ⟨c,hc,hc'⟩ := factor_three (mem_support_iff.mp hk)
  have nz := wunique hB hw ((hr ..).mp ht' k) ((hw ..).mpr ⟨_,c,hc,by omega,
    show (c : ZMod 3) = _ by rw [if_pos (by omega)]⟩)
  rw [nz, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hc'

/- Put b = g₀+g₁+g₂ and substitute g₃ = U−b. The first summand in
   the defect, coming from the slope P, survives precisely when A = 0. -/
private lemma cubic_defect {g : Fin 4 → ℤ[X]} {G : Fin 4 → (ZMod 3)[X]}
    {E : ℕ} {m : ℤ[X]} {a : (ZMod 3)[X]} (P q : ℤ)
    (hm : R E m a) (hg : ∀ i, R E (g i) (G i))
    (he : (∑ i, (m + g i)^3) = m^3 * (C (3 * P) * X + C (4 + 9 * q))) :
    let s := ∑ i, G i
    let h := G 0 + G 1 + G 2
    let L : (ZMod 3)[X] := if A = 0 then C (P : ZMod 3) * X else 0
    let D := a^3 * L + (G 0 + G 1)*(G 1 + G 2)*(G 0 + G 2) + s^2*h - s*h^2 -
      a*(∑ i, G i ^ 2) - a^2*s
    ∃ T : ℤ[X], R (3*E) T D ∧ (∑ i, g i)^3 = 3*T := by
  intro s h L D
  let u := ∑ i, g i
  let b := g 0 + g 1 + g 2
  have hu : R E u s := by simpa [u,s] using rsquareSum hB hw hr hg 1
  have hb : R E b h := radd hB hw hr (radd hB hw hr (hg 0) (hg 1)) (hg 2)
  have hp : R 0 (C P) (C (P : ZMod 3)) := by simpa using rc hB hw hr 0 P
  have hq : R 0 (C (3*q)) 0 := by
    have ht : R B (C (3*q)) (C (q : ZMod 3)) := by simpa using rc hB hw hr 1 q
    exact rlower hw hr ht hB
  have hl : R 0 (C P * X + C (3*q)) L := by
    by_cases hA : A = 0
    · have hx : R 0 X X := by
        refine (hr ..).mpr fun j => ?_
        rw [coeff_X, coeff_X]
        split
        · exact (hw ..).mpr ⟨0,1,by simp,by simp,by simp[hA]⟩
        · exact wzero hB hw _ _
      simpa [L,hA] using radd hB hw hr (rmul hB hw hr hp hx) hq
    · simpa [L,hA] using radd hB hw hr (rmul hB hw hr hp (rx hB hw hr (Nat.pos_of_ne_zero hA))) hq
  have e1 := rmul hB hw hr (rpow hB hw hr hm 3) hl
  have e2 := rmul hB hw hr (rmul hB hw hr (radd hB hw hr (hg 0) (hg 1))
    (radd hB hw hr (hg 1) (hg 2))) (radd hB hw hr (hg 0) (hg 2))
  have e3 := rmul hB hw hr (rpow hB hw hr hu 2) hb
  have e4 := rmul hB hw hr hu (rpow hB hw hr hb 2)
  have e5 := rmul hB hw hr hm (rsquareSum hB hw hr hg 2)
  have e6 := rmul hB hw hr (rpow hB hw hr hm 2) hu
  rw [add_zero] at e1
  rw [show E+E+E=3*E by omega] at e2
  rw [show 2*E+E=3*E by omega] at e3 e6
  rw [show E+2*E=3*E by omega] at e4 e5
  refine ⟨_, rsub hB hw hr (rsub hB hw hr (rsub hB hw hr (radd hB hw hr
    (radd hB hw hr e1 e2) e3) e4) e5) e6, ?_⟩
  unfold u b
  simp only [Fin.sum_univ_four, map_mul, map_add, map_ofNat] at he ⊢
  linear_combination he

private lemma correction (hab : A.Coprime B) {g : Fin 4 → ℤ[X]} {G : Fin 4 → (ZMod 3)[X]}
    {d : ℕ} {u P q : ℤ} (hu : ¬ (3 : ℤ) ∣ u) (hp : ¬ (3 : ℤ) ∣ P)
    (hg : ∀ i, R (B*d) (g i) (G i)) (h0 : ∀ i, (G i).coeff 0 = 0)
    (hn : 0 < A → ∃ i, G i ≠ 0)
    (he : (∑ i, (C (3^d*u) + g i)^3) = C (3^d*u)^3 * (C (3*P) * X + C (4+9*q))) :
    let U := ∑ i, g i
    0 < A ∧ (∀ k ∈ U.support, 3 * (B*d) + B ≤ 3 * (A*k + B*padicValInt 3 (U.coeff k))) ∧
    (∃ k ∈ U.support, 3 * (A*k + B*padicValInt 3 (U.coeff k)) = 3 * (B*d) + B) ∧
    (∀ j ∈ U.support, 3*(A*j+B*padicValInt 3 (U.coeff j)) = 3*(B*d)+B →
      2*B ≤ 3*j) := by
  intro U
  let a : (ZMod 3)[X] := C (u : ZMod 3)
  have ha : a^2 = 1 := by
    have e : (u : ZMod 3) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd u 3).mp hu
    have aux : ∀ b : ZMod 3, b ≠ 0 → b^2 = 1 := by decide
    unfold a; rw [← map_pow, aux _ e, map_one]
  have r : R (B*d) U (∑ i, G i) := by simpa [U] using rsquareSum hB hw hr hg 1
  obtain ⟨T,ht,hue⟩ := cubic_defect hB hw hr P q (rc hB hw hr d u) hg he
  obtain ⟨hs,hc⟩ := cubic_order hB hw hr r ht hue
  simp only [hs,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,add_zero,sub_zero] at hc
  have hA : 0 < A := by
    by_contra! h
    have h' : A = 0 := by omega
    rw [if_pos h'] at hc
    let D := (G 0 + G 1)*(G 1 + G 2)*(G 0 + G 2) - a*(∑ i, G i ^ 2)
    have hd : D.coeff 1 = 0 := X_pow_dvd_iff.mp (product_high a 1 fun i =>
      X_pow_dvd_iff.mpr fun k hk => by rw [show k = 0 by omega, h0]) 1 (by decide)
    let L := a^3 * (C (P : ZMod 3) * X)
    have hL : L.coeff 1 ≠ 0 := by
      have hP : (P : ZMod 3) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd P 3).mp hp
      unfold L
      rw [pow_succ a 2, ha, one_mul]
      unfold a
      rw [coeff_C_mul, coeff_C_mul, coeff_X_one, mul_one]
      exact mul_ne_zero (mt (ZMod.intCast_zmod_eq_zero_iff_dvd u 3).mp hu) hP
    rw [add_sub_assoc] at hc
    have hne : L + D ≠ 0 := by
      intro e
      have g' := congrArg (fun p : (ZMod 3)[X] => p.coeff 1) e
      simp [hd,hL] at g'
    obtain ⟨_,_,t,ht',_⟩ := hc hne
    change t^3 = L + D at ht'
    apply hL
    rw [← show (L+D).coeff 1 = L.coeff 1 by simp [hd], ← ht']
    norm_num [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_range_succ]
    have hf : (3 : ZMod 3) = 0 := by decide
    linear_combination (t.coeff 0^2 * t.coeff 1) * hf
  rw [if_neg hA.ne',mul_zero,zero_add] at hc
  obtain ⟨hl,hwit,t,ht',key⟩ := hc (nontrivial_defect G a ha h0 hs (hn hA))
  refine ⟨hA,hl,hwit,fun j hj hj' => ?_⟩
  have hgB (i : Fin 4) : X^B ∣ G i := by
    apply X_pow_dvd_iff.mpr
    intro k hk
    by_cases hk0 : k = 0
    · rw [hk0,h0]
    obtain ⟨v,w,_,_,e⟩ := (hw ..).mp ((hr ..).mp (hg i) k)
    rw [e, if_neg]
    intro et
    have hkd : B ∣ k := hab.symm.dvd_of_dvd_mul_left
      ((Nat.dvd_add_iff_left (dvd_mul_right B v)).mpr (et ▸ dvd_mul_right B d))
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hkd).not_gt hk
  have high : X^(2*B) ∣ t^3 := by rw [ht']; exact product_high a B hgB
  by_contra! small
  apply key j hj hj'
  rw [← cube_term]
  exact X_pow_dvd_iff.mp high _ (by omega)

end Weight

/- Extremise the slope over the finite union of the coefficient supports. -/
private lemma extremal (g : Fin 4 → ℤ[X]) (d : ℕ)
    (hz : ∀ i, (g i).coeff 0 ≠ 0 → d ≤ padicValInt 3 ((g i).coeff 0)) :
    ∃ A B : ℕ, 0 < B ∧ A.Coprime B ∧
      (∀ i, ∀ j ∈ (g i).support, B*d ≤ A*j+B*padicValInt 3 ((g i).coeff j)) ∧
      (0 < A → ∃ i, ∃ j ∈ (g i).support, A*j+B*padicValInt 3 ((g i).coeff j) = B*d) := by
  let s := univ.sigma (fun i => (g i).support)
  let v := fun p : (i : Fin 4) × ℕ => padicValInt 3 ((g p.1).coeff p.2)
  let f := fun p : (i : Fin 4) × ℕ => ((d : ℚ) - v p) / p.2
  have member (i : Fin 4) (j : ℕ) (hj : j ∈ (g i).support) : (⟨i,j⟩ : (i : Fin 4) × ℕ) ∈ s :=
    mem_sigma.mpr ⟨mem_univ _,hj⟩
  by_cases h : ∃ p ∈ s, 0 < f p
  · obtain ⟨p,hp,fp⟩ := h
    obtain ⟨q,hq,maxq⟩ := exists_max_image s f ⟨p,hp⟩
    have fq := fp.trans_le (maxq p hp)
    let A := (f q).num.natAbs
    let B := (f q).den
    have hb : 0 < B := Rat.den_pos _
    have e : f q = (A : ℚ) / B := by
      have ha : (A : ℤ) = (f q).num := by
        unfold A; rw [Int.natCast_natAbs, abs_of_pos (Rat.num_pos.mpr fq)]
      rw [← Rat.num_div_den (f q)]
      change _ / (B : ℚ) = _
      rw [← ha, Int.cast_natCast]
    refine ⟨A,B,hb,Rat.reduced _,?_,fun _ => ⟨q.1,q.2,(mem_sigma.mp hq).2,?_⟩⟩
    · intro i j hj
      rcases Nat.eq_zero_or_pos j with h0|h0
      · subst j
        simpa using Nat.mul_le_mul_left B (hz i (mem_support_iff.mp hj))
      have hi := maxq ⟨i,j⟩ (member i j hj)
      rw [e] at hi
      change ((d : ℚ) - padicValInt 3 ((g i).coeff j)) / (j : ℚ) ≤ _ at hi
      have hle := (div_le_div_iff₀ (by positivity : 0 < (j : ℚ)) (by positivity : 0 < (B : ℚ))).mp hi
      have ht : (B:ℚ)*d ≤ (A:ℚ)*j + B*(padicValInt 3 ((g i).coeff j):ℚ) := by linarith
      exact_mod_cast ht
    · have hq' : q.2 ≠ 0 := fun h => by simp [f,h] at fq
      change ((d:ℚ) - padicValInt 3 ((g q.1).coeff q.2)) / (q.2 : ℚ) = _ at e
      have he := (div_eq_div_iff (by exact_mod_cast hq' : (q.2 : ℚ) ≠ 0)
        (by positivity : (B : ℚ) ≠ 0)).mp e
      have ht : (A:ℚ)*q.2 + B*(padicValInt 3 ((g q.1).coeff q.2):ℚ) = (B:ℚ)*d := by linarith
      exact_mod_cast ht
  · refine ⟨0,1,by decide,by decide,?_,by simp⟩
    intro i j hj
    simp only [one_mul, zero_mul, zero_add]
    rcases Nat.eq_zero_or_pos j with h0|h0
    · subst j; exact hz i (mem_support_iff.mp hj)
    by_contra! lt
    exact h ⟨⟨i,j⟩,member i j hj, div_pos (sub_pos.mpr (by exact_mod_cast lt)) (by exact_mod_cast h0)⟩

private lemma enough_three {v : ℕ} {c : ℤ} (hc : c ≠ 0) (h : (3 : ℤ)^v ∣ c) :
    v ≤ padicValInt 3 c := by
  obtain ⟨a,rfl⟩ := h
  rw [padicValInt.mul (by positivity) (right_ne_zero_of_mul hc), threepow]
  exact Nat.le_add_right _ _

private lemma clear_three {d : ℕ} {c : ℤ} (h : c ≠ 0 → d ≤ padicValInt 3 c) :
    (3 : ℤ)^d ∣ c := by
  by_cases hc : c = 0
  · simp [hc]
  obtain ⟨w,e,_⟩ := factor_three hc
  exact e.symm ▸ dvd_mul_of_dvd_left (pow_dvd_pow 3 (h hc)) w

private lemma linear_obstruction (g : Fin 4 → ℤ[X]) {P q u : ℤ} {d : ℕ}
    (hu : ¬ (3 : ℤ) ∣ u) (hp : ¬ (3 : ℤ) ∣ P)
    (hc : ∀ i, 3 * (3^d*u) ∣ (g i).coeff 0)
    (h1 : ∀ i, (3:ℤ)^d ∣ (g i).coeff 1)
    (hU : (3:ℤ)^(d+1) ∣ (∑ i, g i).coeff 1)
    (he : (∑ i, (C (3^d*u) + g i)^3) = C (3^d*u)^3 * (C (3*P) * X + C (4+9*q))) : False := by
  let M : ℤ := 3^d*u
  have e := congrArg (fun p : ℤ[X] => (derivative p).eval 0) he
  have hd (f : ℤ[X]) : (derivative f).eval 0 = f.coeff 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]; simp
  have hD (i : Fin 4) : (g i).eval 0 = (g i).coeff 0 := (coeff_zero_eq_eval_zero _).symm
  change (derivative (∑ i, (C M + g i)^3)).eval 0 =
    (derivative ((C M)^3 * (C (3*P)*X + C (4+9*q)))).eval 0 at e
  rw [← map_pow] at e
  simp only [derivative_sum, derivative_pow, derivative_mul, derivative_add, derivative_C,
    derivative_X, zero_add, mul_one, zero_mul, eval_finsetSum, eval_mul, eval_C, eval_add, eval_pow, add_zero,
    hd,hD] at e
  norm_num only [Nat.reduceSub, Nat.cast_ofNat] at e
  have e' : (∑ i, (M + (g i).coeff 0)^2 * (g i).coeff 1) = M^3 * P := by
    apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
    rw [Finset.mul_sum]
    simp only [← mul_assoc] at e ⊢
    rw [e]; ring
  have ht : (3:ℤ)^(3*d+1) ∣ M^3 * P := by
    rw [← e']
    have hbase : (3:ℤ)^(3*d+1) ∣ M^2 * (∑ i, g i).coeff 1 := by
      rw [show 3*d+1 = d*2+(d+1) by omega,pow_add,pow_mul]
      exact mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_mul_right _ u) _) hU
    rw [finsetSum_coeff,Finset.mul_sum] at hbase
    have helper {l r t : ℤ} (ha : l ∣ r) (hb : l ∣ t - r) : l ∣ t := by
      simpa using dvd_add hb ha
    apply helper hbase
    rw [← Finset.sum_sub_distrib]
    exact dvd_sum (fun i _ => by
      obtain ⟨a,ha⟩ := hc i
      obtain ⟨b,hb⟩ := h1 i
      refine ⟨(2*u^2*a+3*u^2*a^2)*b,?_⟩
      unfold M
      rw [ha,hb,show 3*d+1=d*3+1 by omega,pow_succ (3 : ℤ) (d*3),pow_mul]
      ring)
  unfold M at ht
  rw [show 3*d+1=d*3+1 by omega,pow_succ,pow_mul,mul_pow,mul_assoc] at ht
  have h3 : (3:ℤ) ∣ u^3 * P := (mul_dvd_mul_iff_left (by positivity : ((3:ℤ)^d)^3 ≠ 0)).mp ht
  exact (Int.prime_three.dvd_mul.mp h3).elim (fun h => hu (Int.prime_three.dvd_of_dvd_pow h)) hp

/- The correction starts in degree ≥ 2B/3 and is supported in just
   one congruence class. In the first class the term at B/3 is absent. -/
private lemma correction_class {A B d j v : ℕ} (hB : 0 < B) (hab : A.Coprime B)
    (h : 3*(A*j+B*v) = 3*(B*d)+B) (hmin : 2*B ≤ 3*j) :
    (A%3 = 1 ∧ ∃ k, 3*j = B*(3*k+4)) ∨ (A%3 = 2 ∧ ∃ k, 3*j = B*(3*k+2)) := by
  have h1 : A*(3*j) + B*(3*v) = B*(3*d+1) := by linear_combination h
  have h2 := hab.symm.dvd_of_dvd_mul_left (show B ∣ A*(3*j) from
    (Nat.dvd_add_iff_left (dvd_mul_right B (3*v))).mpr (by rw [h1]; exact dvd_mul_right _ _))
  obtain ⟨n,hn⟩ := h2
  rw [hn, mul_left_comm, ← mul_add] at h1
  have e := Nat.eq_of_mul_eq_mul_left hB h1
  have hm : (A%3)*(n%3)%3 = 1 := by rw [← Nat.mul_mod]; omega
  have hn' : 2 ≤ n := by
    rw [mul_comm 2, hn] at hmin
    exact le_of_mul_le_mul_left hmin hB
  have cls : (A%3=1 ∧ n%3=1) ∨ (A%3=2 ∧ n%3=2) := by
    rcases (by omega : A%3=0 ∨ A%3=1 ∨ A%3=2) with hA|hA|hA <;> rw [hA] at hm <;> omega
  rcases cls with ⟨ha,hnm⟩|⟨ha,hnm⟩
  · left; refine ⟨ha,(n-4)/3,?_⟩
    rw [hn]; congr 1; omega
  · right; refine ⟨ha,(n-2)/3,?_⟩
    rw [hn]; congr 1; omega

/- The linear equation forces the sum of the degree-one coefficients
   to be a unit at scale 3^d if A/B ≤ 1/3. The correction estimate
   and its gap exclude that possibility, including the endpoint. -/
private lemma integral_case (hfirst : H1) (hsecond : H2) (g : Fin 4 → ℤ[X]) {P q M : ℤ}
    (hm : M ≠ 0) (hp : ¬ (3 : ℤ) ∣ P) (hc : ∀ i, 3*M ∣ (g i).coeff 0)
    (hv : ∀ i (n : ℤ), M ∣ (g i).eval n)
    (he : (∑ i, (C M + g i)^3) = C M^3 * (C (3*P)*X + C (4+9*q))) : False := by
  obtain ⟨u,e,hu⟩ := factor_three hm
  let d := padicValInt 3 M
  have em : M = 3^d*u := e
  rw [em] at hc hv he
  have hconstant (i : Fin 4) : (3:ℤ)^(d+1) ∣ (g i).coeff 0 := by
    apply dvd_trans _ (hc i)
    rw [pow_succ', ← mul_assoc]
    exact dvd_mul_right _ _
  obtain ⟨A,B,hB,hab,hwt,hwit⟩ := extremal g d fun i hi =>
    (Nat.le_succ _).trans (enough_three hi (hconstant i))
  let W := fun E j (c : ℤ) (z : ZMod 3) => ∃ v : ℕ, ∃ w : ℤ, c = 3 ^ v * w ∧
    E ≤ A * j + B * v ∧ z = if E = A * j + B * v then (w : ZMod 3) else 0
  let R := fun E (p : ℤ[X]) (q : (ZMod 3)[X]) => ∀ j, W E j (p.coeff j) (q.coeff j)
  have hw : ∀ E j c z, W E j c z ↔ ∃ v : ℕ, ∃ w : ℤ, c = 3 ^ v * w ∧
      E ≤ A * j + B * v ∧ z = if E = A * j + B * v then (w : ZMod 3) else 0 :=
    fun _ _ _ _ => Iff.rfl
  have hr : ∀ E p q, R E p q ↔ ∀ j, W E j (p.coeff j) (q.coeff j) := fun _ _ _ => Iff.rfl
  choose G hG hkey using (fun i => wform hB hw (hwt i))
  have hg0 (i : Fin 4) : (G i).coeff 0 = 0 := by
    obtain ⟨b,hb⟩ := hconstant i
    exact wunique hB hw (hG i 0) ((hw ..).mpr ⟨d+1,b,hb,by rw [mul_zero,mul_add];omega,
      by rw [if_neg (by rw [mul_zero,mul_add];omega)]⟩)
  have hn : 0 < A → ∃ i, G i ≠ 0 := by
    intro h
    obtain ⟨i,j,hj,hew⟩ := hwit h
    exact ⟨i,fun e => hkey i j hj hew.symm (by rw [e,coeff_zero])⟩
  obtain ⟨ha,hl,hwtn,hmin⟩ := correction hB hw hr hab hu hp (G := G) hG hg0 hn he
  have hlarge : B < 3*A := by
    by_contra! h
    apply linear_obstruction g hu hp hc _ _ he
    · intro i
      apply clear_three
      intro hi
      have hw' := hwt i 1 (mem_support_iff.mpr hi)
      rw [mul_one] at hw'
      by_contra! ht
      have e' := Nat.mul_le_mul_left B ht
      rw [Nat.mul_succ] at e'
      omega
    · apply clear_three
      intro ht
      have hbig := hl 1 (mem_support_iff.mpr ht)
      rw [mul_one] at hbig
      have hstrict : 3*(B*d) + B < 3*(A + B*padicValInt 3 ((∑ i,g i).coeff 1)) := by
        apply lt_of_le_of_ne hbig
        intro he'
        have hx := hmin 1 (mem_support_iff.mpr ht) (by rw [mul_one,he'])
        omega
      by_contra! hk
      have e' := Nat.mul_le_mul_left B (show padicValInt 3 ((∑ i, g i).coeff 1) ≤ d by omega)
      omega
  have hdiv : 3 ∣ B := by
    obtain ⟨j,_,hej⟩ := hwtn
    omega
  have ha3 : ¬ 3 ∣ A := by
    intro h
    have h0 := Nat.dvd_gcd h hdiv
    rw [hab.gcd_eq_one] at h0
    omega
  rcases (by omega : A % 3 = 1 ∨ A % 3 = 2) with h|h
  · exact hfirst g d A B u P q hB hab hlarge hdiv h hu hp hc hv hwt (hwit ha) hl hwtn
      (fun j hj je => ((correction_class hB hab je (hmin j hj je)).resolve_right
        (fun e => by have := e.1; omega)).2) he
  · exact hsecond g d A B u P q hB hab hlarge hdiv h hu hp hc hv hwt (hwit ha) hl hwtn
      (fun j hj je => ((correction_class hB hab je (hmin j hj je)).resolve_left
        (fun e => by have := e.1; omega)).2) he

private lemma clear_denominators (f : Fin 4 → ℚ[X]) :
    ∃ M : ℤ, M ≠ 0 ∧ ∃ F : Fin 4 → ℤ[X],
      ∀ i, (F i).map (Int.castRingHom ℚ) = C (M : ℚ) * f i := by
  let s := univ.sigma fun i => (f i).support
  let vals := fun p : (i : Fin 4) × ℕ => (f p.1).coeff p.2
  let M := ∏ p ∈ s, (vals p).den
  have hm : M ≠ 0 := prod_ne_zero_iff.mpr fun p _ => Rat.den_ne_zero _
  have h (i : Fin 4) : C (M : ℚ) * f i ∈ lifts (Int.castRingHom ℚ) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro j
    rw [coeff_C_mul]
    by_cases hj : j ∈ (f i).support
    · have hp : (⟨i,j⟩ : (i : Fin 4) × ℕ) ∈ s := mem_sigma.mpr ⟨mem_univ _,hj⟩
      obtain ⟨k,hk⟩ := (show ((f i).coeff j).den ∣ M from dvd_prod_of_mem (fun p => (vals p).den) hp)
      refine ⟨(k : ℤ)*((f i).coeff j).num,?_⟩
      rw [hk, Int.coe_castRingHom]
      push_cast
      rw [mul_comm (↑((f i).coeff j).den : ℚ),mul_assoc,Rat.den_mul_eq_num]
    · exact ⟨0,by rw [notMem_support_iff.mp hj,mul_zero,map_zero]⟩
  choose F hF using fun i => (mem_lifts _).mp (h i)
  refine ⟨M, by exact_mod_cast hm,F,?_⟩
  simpa using hF

theorem main : H1 → H2 → OMA.R_mo_446494_R2_H2_R1.H2 := by
  intro hfirst hsecond α P Q hint _ _ he
  by_contra hp
  let t := (4-Q)*P^5
  have hq : (P*t+Q)%9 = 4 := by
    apply OMA.R_mo_446494_R2_H2_R1.intModNine _ 4
    unfold t
    push_cast
    linear_combination (4 - (Q : ZMod 9)) * OMA.R_mo_446494_R2_H2_R1.sixthPow P hp
  obtain ⟨q,hqt⟩ : ∃ q : ℤ, P*t+Q = 4+9*q := ⟨(P*t+Q)/9,by omega⟩
  let f := fun i => (α i).comp (C (3:ℚ)*X + C (t:ℚ))
  have heq : (∑ i, f i ^ 3) = C (3*(P:ℚ)) * X + C (4+9*(q:ℚ)) := by
    have e := congrArg (fun p : ℚ[X] => p.comp (C (3:ℚ)*X+C (t:ℚ))) he
    simp only [Polynomial.sum_comp, pow_comp, add_comp, mul_comp, C_comp, X_comp] at e
    have q' : (P:ℚ)*t+Q = 4+9*(q:ℚ) := by exact_mod_cast hqt
    unfold f
    rw [e,← q', map_add, map_mul, map_mul]
    ring
  have hf (i : Fin 4) (n : ℤ) : ∃ a : ℤ, (f i).eval (n : ℚ) = a := by
    obtain ⟨a,ha⟩ := hint i (3*n+t)
    refine ⟨a,?_⟩
    simpa [f,eval_comp] using ha
  choose w hw using hf
  have h4 : (w 0 0 ^ 3 + w 1 0 ^ 3 + w 2 0 ^ 3 + w 3 0 ^ 3) % 9 = 4 := by
    have h := congrArg (eval ((0 : ℤ) : ℚ)) heq
    rw [Fin.sum_univ_four] at h
    simp only [eval_add, eval_pow, hw, eval_mul, eval_C, eval_X] at h
    simp only [Int.cast_zero,mul_zero,zero_add] at h
    have hh : w 0 0 ^ 3 + w 1 0 ^ 3 + w 2 0 ^ 3 + w 3 0 ^ 3 = 4 + 9*q := by exact_mod_cast h
    omega
  have hpt (i : Fin 4) : w i 0 % 3 = 1 := by
    obtain ⟨u,v,r,s⟩ := OMA.R_mo_446494_R2_H2_R1.pt4 _ _ _ _ h4
    fin_cases i <;> assumption
  obtain ⟨M,hm,F,hF⟩ := clear_denominators f
  have hw' (i : Fin 4) (n : ℤ) : (F i).eval n = M*w i n := by
    have h := congrArg (eval (n : ℚ)) (hF i)
    rw [eval_intCast_map, eval_mul, eval_C, hw, Int.coe_castRingHom, Int.cast_id] at h
    change (↑((F i).eval n) : ℚ) = _ at h
    exact_mod_cast h
  let g := fun i => F i - C M
  apply integral_case hfirst hsecond g (q := q) hm hp
  · intro i
    refine ⟨(w i 0 - 1)/3,?_⟩
    have eq : w i 0 = 1 + 3*((w i 0 - 1)/3) := by have := hpt i; omega
    unfold g
    rw [coeff_sub, coeff_C_zero, coeff_zero_eq_eval_zero, hw']
    linear_combination M * eq
  · intro i n
    refine ⟨w i n - 1,?_⟩
    unfold g
    rw [eval_sub,eval_C,hw',mul_sub,mul_one]
  · apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    have eq (i : Fin 4) : C M + g i = F i := by unfold g; abel
    simp only [eq,Polynomial.map_sum,Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_add,
      Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom, hF, mul_pow]
    rw [← Finset.mul_sum, heq]
    push_cast
    ring

end OMA.R_mo_446494_R2_H2_R1_H2_R1
