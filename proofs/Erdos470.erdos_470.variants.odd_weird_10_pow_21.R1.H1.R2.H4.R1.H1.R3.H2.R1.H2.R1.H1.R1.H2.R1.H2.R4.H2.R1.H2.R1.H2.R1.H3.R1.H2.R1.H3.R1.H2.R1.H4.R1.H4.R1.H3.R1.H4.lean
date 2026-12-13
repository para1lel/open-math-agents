import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.R1.H4: hypothesis H4 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.R1
-- Credit: @para1lel
-- H4 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, true), (31, 1, false), (47, 1, false), (773, 1, false)] 775 2 (10 ^ 21) ∧     closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, true), (31, 1, false), (47, 1, false), (787, 1, false)] 789 2 (10 ^ 21) ∧     closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, true), (31, 1, false), (47, 1, false)] 861 3 (10 ^ 21)

-- The proof works uniformly for every first remaining prime B ≥ 773.
-- Three scalings of the same divisor interval cover all excesses ≥ 31.
-- For the smaller ones, abundance bounds B and a modular test eliminates
-- all candidates without enumerating the two larger primes.
namespace LargeTail
open Finset

private abbrev Valid (B : ℕ) := Nat.Prime B ∧ 773 ≤ B
private abbrev M (B : ℕ) := 124158255 * B
variable {B : ℕ}

private abbrev Base (a : ℕ) := a ∣ 124158255 ∧ a < 124158255
private def Covers (P : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ t, 31 ≤ t → t ≤ b → ∃ s : Finset ℕ, (∀ d ∈ s, P d) ∧ ∑ d ∈ s, d = t

private def extend : ℕ → ℕ → List ℕ → Bool
  | _, b, [] => decide (4000000 ≤ b)
  | lo, b, x :: l => decide (lo < x ∧ x ∣ 124158255 ∧ x < 124158255 ∧ x + 30 ≤ b) && extend x (b+x) l

private lemma extend_sound (l : List ℕ) (lo b : ℕ)
    (h : Covers (fun d => Base d ∧ d ≤ lo) b) (ok : extend lo b l = true) :
    Covers (Base) 4000000 := by
  induction l generalizing lo b with
  | nil =>
    have endpt : 4000000 ≤ b := by simpa [extend] using ok
    intro t ht hu
    obtain ⟨s,hs,he⟩ := h t ht (hu.trans endpt)
    exact ⟨s,fun d hd => (hs d hd).1,he⟩
  | cons x l ih =>
    rw [extend, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨gt,dv,lt,gap⟩,tail⟩ := ok
    apply ih x (b+x) _ tail
    intro t ht hu
    by_cases small : t ≤ b
    · obtain ⟨s,hs,he⟩ := h t ht small
      exact ⟨s,fun d hd => ⟨(hs d hd).1,(hs d hd).2.trans gt.le⟩,he⟩
    obtain ⟨s,hs,he⟩ := h (t-x) (by omega) (by omega)
    have fresh : x ∉ s := fun hx => (not_le.mpr gt) (hs x hx).2
    refine ⟨insert x s, ?_, by rw [sum_insert fresh,he]; omega⟩
    intro d hd
    rcases mem_insert.mp hd with rfl|hd
    · exact ⟨⟨dv,lt⟩,le_rfl⟩
    · exact ⟨(hs d hd).1,(hs d hd).2.trans gt.le⟩

private def small : Finset ℕ := {1, 3, 5, 13, 15, 19, 23, 31}

set_option maxHeartbeats 1000000 in
private lemma base_interval : Covers (Base) 4000000 := by
  have box : ∀ i : Fin 49, ∃ s ∈ small.powerset, ∑ d ∈ s, d = i.val + 31 := by decide +kernel
  have good : ∀ d ∈ small, d ∣ 124158255 ∧ d < 124158255 ∧ d ≤ 31 := by decide
  let l := [47, 95, 155, 345, 611, 1235, 2185, 4485,
      9165, 17043, 34827, 67735, 114855, 210795, 435643, 880555,
      1335035, 2641665]
  apply extend_sound l 31 79 _ (by decide +kernel)
  intro t hl hu
  obtain ⟨s,hs,he⟩ := box ⟨t-31,by omega⟩
  refine ⟨s, ?_, he.trans (Nat.sub_add_cancel hl)⟩
  intro d hd
  exact and_assoc.mpr (good d (mem_powerset.mp hs hd))

-- The quotient gives the coefficient of the new copy. The remainder,
-- buffered by 31, is still in the old interval.
private lemma add_copy {X P : ℕ → Prop} {L : ℕ} (base : Covers X L) (len : 31 ≤ L) {b r : ℕ} (hc : Covers P b) (hr : 0 < r)
    (gap : 31 + r*31 ≤ b) (dis : ∀ d, X d → ¬P (r*d)) :
    Covers (fun d => P d ∨ ∃ a, X a ∧ d = r*a) (b+r*L) := by
  intro t ht hu
  by_cases low : t ≤ b
  · obtain ⟨s,hs,h⟩ := hc t ht low
    exact ⟨s,fun d hd => .inl (hs d hd),h⟩
  let k := min ((t-31)/r) L
  have kl : 31 ≤ k := by
    apply le_min _ len
    rw [Nat.le_div_iff_mul_le hr, mul_comm]
    omega
  have ku : k ≤ L := min_le_right _ _
  have upper : r*k ≤ t-31 := by
    apply le_trans (Nat.mul_le_mul_left _ (min_le_left _ _))
    exact Nat.mul_div_le _ _
  have lower : t-r*k ≤ b := by
    unfold k
    rcases le_total ((t-31)/r) L with hm|hm
    · rw [min_eq_left hm]
      have h := Nat.lt_mul_div_succ (t-31) hr
      rw [mul_add, mul_one] at h
      omega
    · rw [min_eq_right hm]; omega
  obtain ⟨s,hs,hse⟩ := hc (t-r*k) (by omega) lower
  obtain ⟨u,hu,hue⟩ := base k kl ku
  have hd : Disjoint s (u.image (r * ·)) := by
    refine disjoint_left.mpr ?_
    intro d hd hdu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hdu
    exact dis a (hu a ha) (hs _ hd)
  refine ⟨s ∪ u.image (r * ·), ?_, ?_⟩
  · intro d h
    rcases mem_union.mp h with hh|hh
    · exact .inl (hs d hh)
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hh
    exact .inr ⟨a,hu a ha,rfl⟩
  · rw [sum_union hd, hse, sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hr h),
      ← Finset.mul_sum, hue]
    omega

private abbrev Good (B a : ℕ) := a ∣ M B ∧ a < M B

private lemma initial (hb : Valid B) (lt : B < 2200) : Covers (Good B) 3000000000 := by
  have bp := hb.2
  have dis : ∀ d, Base d → ¬Base (B*d) := by
    intro d _ h
    have dv := dvd_trans (dvd_mul_right _ _) h.1
    have no : B.Coprime 124158255 := by
      have cop (r : ℕ) (hr : 0 < r) (le : r ≤ 47) : B.Coprime r :=
        hb.1.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; omega)
      rw [show 124158255 = 3*5*13*19*23*31*47 by decide]
      simp only [Nat.coprime_mul_iff_right]
      repeat' first | constructor | exact cop _ (by decide) (by decide)
    exact hb.1.coprime_iff_not_dvd.mp no dv
  have full := add_copy base_interval (by decide) base_interval hb.1.pos (by omega) dis
  intro t ht hu
  obtain ⟨s,hs,he⟩ := full t ht (by omega)
  refine ⟨s,?_,he⟩
  intro d hd
  unfold Good M
  rcases hs d hd with h|⟨a,ha,rfl⟩
  · exact ⟨dvd_mul_of_dvd_left h.1 _,h.2.trans_le (Nat.le_mul_of_pos_right _ hb.1.pos)⟩
  · rw [mul_comm B]
    exact ⟨Nat.mul_dvd_mul ha.1 (dvd_refl B),Nat.mul_lt_mul_of_pos_right ha.2 hb.1.pos⟩

-- Source: submitted/f865a9ce5e76bcb0f4ba.lean (via LTS Wiki)
-- We use the excess-subset criterion in the form of the complementary sum.
private lemma no_gap (hb : Valid B) (lt : B < 2200) {p q R : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (pm : ¬p ∣ (M B)) (qm : ¬q ∣ (M B)) (pq : p < q) (pr : p ∣ R) (qr : q ∣ R)
    (pl : 773 ≤ p) (bound : (M B)*R < 10^21) (weird : ((M B)*R).Weird)
    (lb : 2*((M B)*R)+31 ≤ ArithmeticFunction.sigma 1 ((M B)*R))
    (ub : ArithmeticFunction.sigma 1 ((M B)*R) ≤ 2*((M B)*R)+R*3000000000) : False := by
  have rn : 0 < R := by
    by_contra! h
    have hz : R = 0 := by omega
    simp [hz, Nat.Weird, Nat.Abundant] at weird
  have endpt : R ≤ 10420000000 := by
    have := (Nat.mul_le_mul_right R (Nat.mul_le_mul_left 124158255 hb.2)).trans_lt bound
    omega
  have pqr := (Nat.coprime_primes hp hq |>.mpr pq.ne).mul_dvd_of_dvd_of_dvd pr qr
  have prod := Nat.le_of_dvd rn pqr
  have psize := (Nat.mul_le_mul_left p (pl.trans pq.le)).trans prod
  have d1 : ∀ d, Good B d → ¬ Good B (p*d) :=
    fun d _ h => pm (dvd_trans (dvd_mul_right p d) h.1)
  have first := add_copy (initial hb lt) (by decide) (initial hb lt) hp.pos (by omega) d1
  have d2 : ∀ d, Good B d → ¬(Good B (R*d) ∨ ∃ a, Good B a ∧ R*d = p*a) := by
    intro d _ h
    have hqd : q ∣ R*d := dvd_mul_of_dvd_left qr d
    rcases h with hm|⟨a,ha,he⟩
    · exact qm (dvd_trans hqd hm.1)
    rw [he] at hqd
    rcases hq.dvd_mul.mp hqd with hqp|hqa
    · exact (not_le.mpr pq) (Nat.le_of_dvd hp.pos hqp)
    · exact qm (dvd_trans hqa ha.1)
  have both := add_copy (initial hb lt) (by decide) first rn (by omega) d2
  rw [ArithmeticFunction.sigma_one_apply] at lb ub
  obtain ⟨s,hs,he⟩ := both ((∑ d ∈ ((M B)*R).divisors, d) - 2*((M B)*R)) (by omega) (by omega)
  have subset : s ⊆ ((M B)*R).properDivisors := by
    intro d hd
    obtain ⟨a,r,ha,hr,eq⟩ : ∃ a r : ℕ, Good B a ∧ r ∣ R ∧ d = r*a := by
      rcases hs d hd with (hg|⟨a,ha,hh⟩)|⟨a,ha,hh⟩
      · exact ⟨d,1,hg,one_dvd _,(one_mul _).symm⟩
      · exact ⟨a,p,ha,pr,hh⟩
      · exact ⟨a,R,ha,dvd_refl _,hh⟩
    rw [Nat.mem_properDivisors,eq,mul_comm r]
    exact ⟨Nat.mul_dvd_mul ha.1 hr, (Nat.mul_le_mul_left _ (Nat.le_of_dvd rn hr)).trans_lt
      (Nat.mul_lt_mul_of_pos_right ha.2 rn)⟩
  refine weird.2 ⟨by have := hb.1.pos; unfold M; positivity,
    ((M B)*R).properDivisors \ s, sdiff_subset, ?_⟩
  have sub := sum_sdiff (f := fun d : ℕ => d) subset
  have tot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := (M B)*R)
  omega

open ArithmeticFunction

private def ps (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => ps p e + p^(e+1)

private lemma ps_sigma {p : ℕ} (h : Nat.Prime p) (e : ℕ) : sigma 1 (p^e) = ps p e := by
  rw [sigma_one_apply_prime_pow h]
  induction e with
  | zero => simp [ps]
  | succ e ih => rw [sum_range_succ, ih, ps]

private lemma ps_bound {p k : ℕ} (h : k+1 ≤ p) (e : ℕ) : k * ps p e ≤ (k+1)*p^e := by
  induction e with
  | zero => simp [ps]
  | succ e ih =>
    rw [ps,pow_succ]
    have hi := Nat.mul_le_mul_right (p^e) h
    linarith only [ih,hi]

private def A (B f g h : ℕ) :=
  3^1 * 5^1 * 13^1 * 19^1 * 23^1 * 31^(f+1) * 47^(g+1) * B^(h+1)

private def S (B f g h : ℕ) :=
  4 * 6 * ps 13 1 * ps 19 1 * ps 23 1 * ps 31 (f+1) * ps 47 (g+1) * ps B (h+1)

private lemma factored (B f g h : ℕ) :
    A B f g h = M B * (31^f * 47^g * B^h) := by
  unfold A M
  ring

private lemma prod_sigma {a b : ℕ} (hc : a.Coprime b) : sigma 1 (a*b) = sigma 1 a * sigma 1 b :=
  isMultiplicative_sigma.map_mul_of_coprime hc

set_option maxHeartbeats 500000 in
private lemma sigA (hb : Valid B) (f g h : ℕ) : sigma 1 (A B f g h) = S B f g h := by
  unfold A S
  have rule (x y z : ℕ) (hc : x.Coprime y) (hy : Nat.Prime y) :
      sigma 1 (x * y^z) = sigma 1 x * ps y z := by rw [prod_sigma (hc.pow_right _), ps_sigma hy]
  have cop : (3^1*5^1*13^1*19^1*23^1*31^(f+1)*47^(g+1)).Coprime B := by
    have cop (r : ℕ) (hr : 0 < r) (le : r ≤ 47) : r.Coprime B :=
      (hb.1.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; have := hb.2; omega)).symm
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _),pow_one]
    repeat' first | constructor | exact cop _ (by decide) (by decide)
  rw [rule _ _ _ cop hb.1,rule,rule,rule,rule,rule,rule,ps_sigma (by decide : Nat.Prime 3)]
  all_goals first | rfl | decide +kernel | (simp only [Nat.coprime_mul_iff_left,
    Nat.coprime_pow_left_iff (Nat.succ_pos _), pow_one]; decide +kernel)

private lemma tail_coprime (hB : Valid B) {p : ℕ} (hp : Nat.Prime p) (h : B < p)
    (f g i : ℕ) : p.Coprime (A B f g i) := by
  have step (a : ℕ) (ha : 0 < a) (hb : a ≤ B) : p.Coprime a :=
    hp.coprime_iff_not_dvd.mpr (fun hd => (not_le.mpr h) ((Nat.le_of_dvd ha hd).trans hb))
  unfold A
  simp only [Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff (Nat.succ_pos _), pow_one]
  have := hB.2
  repeat' first | constructor | exact step _ (by omega) (by omega)

private lemma weak {n a : ℕ} (h : ∀ d ∈ n.properDivisors, d.Deficient)
    (ha : a ∣ n) (lt : a < n) : sigma 1 a < 2*a := by
  have defic := h a (Nat.mem_properDivisors.mpr ⟨ha,lt⟩)
  unfold Nat.Deficient at defic
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

-- If the excess is positive and below 31, divisibility forces 30.
private lemma tiny {U V Z Y : ℕ} (du : 30 ∣ 2*U) (dv : 30 ∣ V)
    (lo : 2*(U*Z) < V*Y) (hi : V*Y < 2*(U*Z)+31) : V*Y = 2*(U*Z)+30 := by
  have d := Nat.dvd_sub (dvd_mul_of_dvd_left dv Y) (dvd_mul_of_dvd_left du Z)
  rw [mul_assoc 2] at d
  obtain ⟨i,hi'⟩ := d
  omega

-- Multiplying by k leaves the residue 30. This converts an excess of
-- 30 to V ∣ 30*(Z+k), sharply restricting the possible tail product Z.
private lemma residue {U V Z Y : ℕ} (k : ℕ) (hk : k*(2*U) ≡ 30 [MOD V])
    (he : V*Y = 2*(U*Z)+30) : V ∣ 30*(Z+k) := by
  have h : k*(V*Y) ≡ 30*(Z+k) [MOD V] := by
    rw [he,← mul_assoc 2 U Z,mul_add,mul_add 30,← mul_assoc k,mul_comm 30 k]
    exact (hk.mul_right Z).add_right _
  exact (h.dvd_iff dvd_rfl).mp (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

-- If Z = x^e * y and Y = sigma(Z), the polynomial identity below
-- eliminates y. One modulus without a root excludes the pair (Z,Y).
private def blocked (Z Y e : ℕ) : Prop :=
  ∃ m : Fin 38, 0 < m.val ∧ ∀ i : Fin m.val,
    ¬ Y * i.val^e ≡ ps i.val e * (Z+i.val^e) [MOD m.val]

private instance (Z Y e : ℕ) : Decidable (blocked Z Y e) := by
  unfold blocked
  infer_instance

private lemma ps_mod {x y m : ℕ} (e : ℕ) (h : x ≡ y [MOD m]) :
    ps x e ≡ ps y e [MOD m] := by
  induction e with
  | zero => exact Nat.ModEq.refl _
  | succ n ih => exact ih.add (h.pow _)

private lemma blocked_impossible (x y e : ℕ)
    (h : blocked (x^e*y) (ps x e*ps y 1) e) : False := by
  obtain ⟨m,hm,h⟩ := h
  apply h ⟨x % m.val, Nat.mod_lt x hm⟩
  have hor := Nat.mod_modEq x m.val
  have hp := hor.pow e
  have eq : ps x e*ps y 1 * x^e = ps x e * (x^e*y+x^e) := by
    simp only [ps]; ring
  apply (hp.mul_left _).trans
  rw [eq]
  exact ((ps_mod e hor).mul (hp.add_left _)).symm

private lemma ill_shaped {p q e f : ℕ} (pl : 773 ≤ p) (pq : p < q)
    (pe : 0 < e) (qf : 0 < f) (bound : p^e*q^f ≤ 10420000000)
    (bad : blocked (p^e*q^f) (ps p e*ps q f) 1 ∧ blocked (p^e*q^f) (ps p e*ps q f) 2) : False := by
  have ht : e+f < 4 := by
    by_contra! he
    have h := (Nat.pow_le_pow_right (by decide : 0 < 773) he).trans
      (show 773^(e+f) ≤ p^e*q^f by
        rw [pow_add]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left pl e) (Nat.pow_le_pow_left (pl.trans pq.le) f))
    omega
  rcases (show f=1 ∨ e=1 ∧ f=2 by omega) with rfl|⟨rfl,rfl⟩
  · rcases (show e=1 ∨ e=2 by omega) with rfl|rfl
    · exact blocked_impossible p q 1 (by simpa only [pow_one] using bad.1)
    · exact blocked_impossible p q 2 (by simpa only [pow_one] using bad.2)
  · rw [pow_one,mul_comm p,mul_comm (ps p 1)] at bad
    exact blocked_impossible q p 2 bad.2

-- A possible product Z of the final two prime powers must satisfy
-- V ∣ 30*(Z+k), where 2*U*k is congruent to 30 modulo V. There are
-- at most two candidates. For each one, the implied divisor sum Y
-- fails the polynomial test for both possible exponent patterns.
private def checkPair (U V : ℕ) : Prop :=
  30 ∣ 2*U ∧ 30 ∣ V ∧ (30 < (2*U).gcd V ∨
    (let k := (Nat.gcdA (2*U) V % (↑(V/30) : ℤ)).toNat
     let t := 30*(10^21/U+k)
     k*(2*U) ≡ 30 [MOD V] ∧ 0 < k ∧ t < V*3 ∧
     ∀ i : Fin 2, V*(i.val+1) ≤ t →
       let Z := V*(i.val+1)/30-k
       let Y := (2*U*Z+30)/V
       blocked Z Y 1 ∧ blocked Z Y 2))

private instance (U V : ℕ) : Decidable (checkPair U V) := by
  unfold checkPair
  infer_instance

private def casesAt (b : ℕ) : Prop :=
  checkPair (A b 0 0 0) (S b 0 0 0) ∧ checkPair (A b 0 0 1) (S b 0 0 1) ∧
  checkPair (A b 1 0 0) (S b 1 0 0) ∧ checkPair (A b 0 1 0) (S b 0 1 0) ∧
  checkPair (A b 1 1 0) (S b 1 1 0) ∧ checkPair (A b 2 0 0) (S b 2 0 0) ∧
  checkPair (A b 0 2 0) (S b 0 2 0)

private instance (b : ℕ) : Decidable (casesAt b) := by
  unfold casesAt
  infer_instance

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
private lemma checked : ∀ i : Fin 714, casesAt (773+2*i.val) := by decide +kernel

private lemma cert_sound {p q e f U V : ℕ} (pl : 773 ≤ p) (pq : p < q)
    (pe : 0 < e) (qf : 0 < f) (pos : 0 < U) (vp : 0 < V)
    (bound : U*(p^e*q^f) < 10^21) (small : p^e*q^f ≤ 10420000000)
    (good : checkPair U V) (lo : 2*(U*(p^e*q^f)) < V*(ps p e * ps q f)) :
    2*(U*(p^e*q^f))+31 ≤ V*(ps p e * ps q f) := by
  by_contra! hi
  let Z := p^e*q^f
  let Y := ps p e*ps q f
  have he : V*Y = 2*(U*Z)+30 := tiny good.1 good.2.1 lo hi
  rcases good.2.2 with large|ok
  · have hv : (2*U).gcd V ∣ 2*U*Z + 30 := by
      rw [mul_assoc 2,←he]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) Y
    have hu := dvd_mul_of_dvd_left (Nat.gcd_dvd_left (2*U) V) Z
    exact (not_le.mpr large) (Nat.le_of_dvd (by decide : 0 < 30) ((Nat.dvd_add_iff_right hu).mpr hv))
  let k := (Nat.gcdA (2*U) V % (↑(V/30) : ℤ)).toNat
  have kp : 0 < k := ok.2.1
  have lim : 30*(10^21/U+k) < V*3 := ok.2.2.1
  obtain ⟨s,hs⟩ := residue k ok.1 he
  have le : Z ≤ 10^21/U := (Nat.le_div_iff_mul_le pos).mpr ((mul_comm Z U).trans_le bound.le)
  have lt : s < 3 := by
    by_contra! too
    have := Nat.mul_le_mul_left V too
    omega
  have sp : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at hs; omega)
  have eq : V*(s-1+1) = 30*(Z+k) := by rw [Nat.sub_add_cancel sp]; exact hs.symm
  have hab := ok.2.2.2 ⟨s-1,by omega⟩ (by exact eq.trans_le (by omega))
  have hz : V*(s-1+1)/30-k = Z := by rw [eq]; omega
  have hy : (2*U*Z+30)/V = Y := by rw [mul_assoc 2, ←he, Nat.mul_div_cancel_left _ vp]
  dsimp only at hab
  rw [hz,hy] at hab
  exact ill_shaped pl pq pe qf small hab

private lemma minBound {p q i j W k : ℕ} (lb : k ≤ B) (lp : B+2 ≤ p)
    (pq : p < q) (pi : 0 < i) (qj : 0 < j) (bound : M B * W * (p^i*q^j) < 10^21) :
    124158255*k*W*(k*k) < 10^21 := by
  exact (Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lb))
    (Nat.mul_le_mul ((show k ≤ p by omega).trans (Nat.le_self_pow pi.ne' _))
      ((show k ≤ q by omega).trans (Nat.le_self_pow qj.ne' _)))).trans_lt bound

private lemma exponent_bound (hb : Valid B) (f g h : ℕ) :
    31^(f+g+h) ≤ 31^f*47^g*B^h ∧ B^h ≤ 31^f*47^g*B^h := by
  have := hb.2
  rw [pow_add,pow_add]
  exact ⟨Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
    (Nat.pow_le_pow_left (by omega) _),Nat.le_mul_of_pos_left _ (by positivity)⟩

-- If B is large the size bound permits only a single extra factor of
-- 31 or 47. Even maximal geometric-series bounds then give deficiency.
private lemma first_limit (hb : Valid B) {p q f g h i j : ℕ} (lp : B+2 ≤ p)
    (pq : p < q) (pi : 0 < i) (qj : 0 < j)
    (bound : A B f g h * (p^i*q^j) < 10^21)
    (ab : 2*(A B f g h * (p^i*q^j)) < S B f g h * (ps p i * ps q j)) : B < 2200 := by
  by_contra! high
  rw [factored] at bound
  have cut := minBound high lp pq pi qj bound
  obtain ⟨w1,w2⟩ := exponent_bound hb f g h
  have few : f+g+h < 2 := by
    by_contra! many
    have := Nat.pow_le_pow_right (by decide : 0 < 31) many
    omega
  have hz : h = 0 := by
    by_contra ne
    have := Nat.le_self_pow ne B
    omega
  have ratio := Nat.mul_le_mul (ps_bound (k := 2199) high (h+1))
    (Nat.mul_le_mul (ps_bound (p := p) (k := 2199) (by omega) i)
      (ps_bound (p := q) (k := 2199) (by omega) j))
  subst h
  rcases (show f=0 ∧ g=0 ∨ f=1 ∧ g=0 ∨ f=0 ∧ g=1 by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num [A,S,ps] at ab ratio <;> linarith only [ab,ratio,Nat.zero_le (B*(p^i*q^j))]

private lemma upper {a p q i j : ℕ} (pl : 773 ≤ p) (pq : p < q)
    (defic : sigma 1 a < 2*a) (cp : p.Coprime a) (cq : q.Coprime a)
    (hp : p.Prime) (hq : q.Prime) :
    sigma 1 (a*(p^i*q^j)) ≤ 2*(a*(p^i*q^j)) + a*(p^i*q^j)/100 := by
  have split := (cp.symm.pow_right i).mul_right (cq.symm.pow_right j)
  have cop := ((Nat.coprime_primes hp hq).mpr pq.ne).pow_left i |>.pow_right j
  rw [prod_sigma split,prod_sigma cop,ps_sigma hp,ps_sigma hq]
  have h := Nat.mul_le_mul defic.le
    (Nat.mul_le_mul (ps_bound (k := 772) pl i) (ps_bound (k := 772) (p := q) (by omega) j))
  have h' : (772*772)*(sigma 1 a*(ps p i*ps q j)) ≤
      (2*773*773)*(a*(p^i*q^j)) := by linarith only [h]
  omega

private lemma selected (hb : Valid B) (lt : B < 2200) {f g h : ℕ}
    (cut : 31^f*47^g*B^h ≤ 17437) : checkPair (A B f g h) (S B f g h) := by
  have b := hb.2
  obtain ⟨k,hk⟩ := hb.1.odd_of_ne_two (by omega)
  have all := checked ⟨k-386,by omega⟩
  change casesAt (773+2*(k-386)) at all
  rw [show 773+2*(k-386) = B by omega] at all
  obtain ⟨c0,c1,c2,c3,c4,c5,c6⟩ := all
  obtain ⟨w1,w2⟩ := exponent_bound hb f g h
  have few : f+g+h < 3 := by
    by_contra! many
    have := Nat.pow_le_pow_right (by decide : 0 < 31) many
    omega
  by_cases z : h = 0
  · subst h
    rcases (show f=0 ∧ g=0 ∨ f=1 ∧ g=0 ∨ f=0 ∧ g=1 ∨ f=1 ∧ g=1 ∨ f=2 ∧ g=0 ∨ f=0 ∧ g=2
      by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
  have hz : f+g = 0 := by
    by_contra hs
    have := Nat.mul_le_mul
      ((Nat.le_self_pow hs 31).trans (show 31^(f+g) ≤ 31^f*47^g by
        rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)))
      (b.trans (Nat.le_self_pow z B))
    omega
  have hl : h < 2 := by
    by_contra! high
    have := (Nat.pow_le_pow_left b 2).trans (Nat.pow_le_pow_right hb.1.pos high)
    omega
  obtain ⟨rfl,rfl,rfl⟩ : f = 0 ∧ g = 0 ∧ h = 1 := by omega
  exact c1

set_option maxHeartbeats 750000 in
private lemma finish (hb : Valid B) {f g h p q i j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lp : B+2 ≤ p) (pq : p < q) (pi : 0 < i) (qj : 0 < j)
    (bound : A B f g h * (p^i*q^j) < 10^21)
    (weird : (A B f g h * (p^i*q^j)).Weird)
    (defic : ∀ x ∈ (A B f g h * (p^i*q^j)).properDivisors, x.Deficient) : False := by
  have bp : 0 < B := hb.1.pos
  let a := A B f g h
  let w := 31^f * 47^g * B^h
  let z := p^i*q^j
  have af : a = M B*w := factored B f g h
  have cp : p.Coprime a := tail_coprime hb hp (by omega) _ _ _
  have cq : q.Coprime a := tail_coprime hb hq (by omega) _ _ _
  have defA : sigma 1 a < 2*a := by
    have hz : 1 < z := by
      have := Nat.mul_le_mul (Nat.le_self_pow pi.ne' p) (Nat.one_le_pow j q hq.pos)
      unfold z; omega
    exact weak defic (dvd_mul_right a z) (lt_mul_of_one_lt_right (by unfold a A; positivity) hz)
  have sig : sigma 1 (a*z) = S B f g h * (ps p i*ps q j) := by
    have cop := ((Nat.coprime_primes hp hq).mpr pq.ne).pow_left i |>.pow_right j
    have split := (cp.symm.pow_right i).mul_right (cq.symm.pow_right j)
    unfold a z
    rw [prod_sigma split,prod_sigma cop,ps_sigma hp,ps_sigma hq,sigA hb]
  have ab : 2*(a*z) < S B f g h * (ps p i*ps q j) := by
    rw [←sig,sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp weird.1
  have lt := first_limit hb lp pq pi qj bound ab
  have wp : 0 < w := by unfold w; positivity
  have pl : 773 ≤ p := by have := hb.2; omega
  have afb : M B*w*(p^i*q^j) < 10^21 := by rw [←af]; exact bound
  have cw : w ≤ 17437 := by have := minBound hb.2 lp pq pi qj afb; omega
  have sm : p^i*q^j ≤ 10420000000 := by
    have h := Nat.mul_le_mul_right (p^i*q^j)
      ((Nat.mul_le_mul_left 124158255 hb.2).trans (Nat.le_mul_of_pos_right (M B) wp))
    omega
  have low : 2*(a*z)+31 ≤ sigma 1 (a*z) := by
    rw [sig]
    have sp : 0 < S B f g h := Nat.pos_of_ne_zero (by intro e; rw [e,zero_mul] at ab; omega)
    exact cert_sound pl pq pi qj (by unfold a A; positivity) sp bound sm (selected hb lt cw) ab
  have high : sigma 1 (a*z) ≤ 2*(a*z) + a*z/100 :=
    upper pl pq defA cp cq hp hq
  have fac : A B f g h * (p^i*q^j) = M B*(w*z) := by rw [show A B f g h = M B*w from af, mul_assoc]
  change 2*(A B f g h * (p^i*q^j))+31 ≤ sigma 1 (A B f g h * (p^i*q^j)) at low
  change sigma 1 (A B f g h * (p^i*q^j)) ≤
    2*(A B f g h * (p^i*q^j)) + (A B f g h * (p^i*q^j))/100 at high
  rw [fac] at bound weird low high
  have dv : M B ∣ a := by rw [af]; exact dvd_mul_right (M B) w
  refine no_gap hb lt hp hq (hp.coprime_iff_not_dvd.mp (cp.of_dvd_right dv))
    (hq.coprime_iff_not_dvd.mp (cq.of_dvd_right dv)) pq ?_ ?_ pl bound weird low ?_
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self p pi.ne') _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self q qj.ne') _) _
  · have := Nat.mul_le_mul_right (w*z) (Nat.mul_le_mul_left 124158255 lt.le)
    unfold M at high ⊢
    omega

private abbrev Fit (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private lemma fixed {r : ℕ} {s xs} (h : List.Forall₂ Fit ((r,1,true) :: s) xs) :
    ∃ ys, List.Forall₂ Fit s ys ∧ xs = (r,1)::ys := by
  obtain ⟨⟨a,b⟩,ys,hx,hy,rfl⟩ := List.forall₂_cons_left_iff.mp h
  exact ⟨ys,hy,by rw [show r = a from hx.2.1, show 1 = b from hx.2.2.2 rfl]⟩

private lemma flexible {r : ℕ} {s xs} (h : List.Forall₂ Fit ((r,1,false) :: s) xs) :
    ∃ k ys, List.Forall₂ Fit s ys ∧ xs = (r,k+1)::ys := by
  obtain ⟨⟨a,b⟩,ys,hx,hy,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hb : 1 ≤ b := hx.2.2.1
  exact ⟨b-1,ys,hy,by rw [show r = a from hx.2.1,Nat.sub_add_cancel hb]⟩

private lemma closes (hb : Valid B) :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ Fit [(3,1,true),(5,1,true),(13,1,true),(19,1,true),
        (23,1,true),(31,1,false),(47,1,false),(B,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) (B+2)) ∧ ys.length = 2 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys input _
  obtain ⟨hx,hy,hsize⟩ := input
  obtain ⟨⟨p,i⟩,⟨q,j⟩,rfl⟩ := List.length_eq_two.mp hsize
  obtain ⟨lp,_,hp,_,pi,next,_,hq,_,qj,_⟩ := hy
  obtain ⟨_,h1,rfl⟩ := fixed hx
  obtain ⟨_,h2,rfl⟩ := fixed h1
  obtain ⟨_,h3,rfl⟩ := fixed h2
  obtain ⟨_,h4,rfl⟩ := fixed h3
  obtain ⟨_,h5,rfl⟩ := fixed h4
  obtain ⟨f,_,h6,rfl⟩ := flexible h5
  obtain ⟨g,_,h7,rfl⟩ := flexible h6
  obtain ⟨h,_,h8,rfl⟩ := flexible h7
  rw [List.forall₂_nil_left_iff.mp h8]
  have pq : p < q := by change p+2 ≤ q at next; omega
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one]
  have ret := finish hb (f := f) (g := g) (h := h) hp hq lp pq pi qj
  simpa only [A, mul_assoc] using ret

private lemma tail :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ Fit [(3,1,true),(5,1,true),(13,1,true),(19,1,true),
        (23,1,true),(31,1,false),(47,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 861) ∧ ys.length = 3 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys input _
  obtain ⟨hx,hy,hsize⟩ := input
  obtain _ | ⟨⟨B,m⟩,ys⟩ := ys
  · contradiction
  have ln : ys.length = 2 := by simpa using hsize
  obtain ⟨⟨p,i⟩,⟨q,j⟩,rfl⟩ := List.length_eq_two.mp ln
  obtain ⟨lb,_,hB,_,hm,lp,_,hp,_,pi,next,_,hq,_,qj,_⟩ := hy
  obtain ⟨_,h1,rfl⟩ := fixed hx
  obtain ⟨_,h2,rfl⟩ := fixed h1
  obtain ⟨_,h3,rfl⟩ := fixed h2
  obtain ⟨_,h4,rfl⟩ := fixed h3
  obtain ⟨_,h5,rfl⟩ := fixed h4
  obtain ⟨f,_,h6,rfl⟩ := flexible h5
  obtain ⟨g,_,h7,rfl⟩ := flexible h6
  rw [List.forall₂_nil_left_iff.mp h7]
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hb : Valid B := ⟨hB,by change 861 ≤ B at lb; omega⟩
  have pq : p < q := by change p+2 ≤ q at next; omega
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one]
  have ret := finish hb (f := f) (g := g) (h := h) hp hq lp pq pi qj
  simpa only [A, mul_assoc] using ret

end LargeTail

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1.H4 := by
  exact ⟨LargeTail.closes (B := 773) ⟨by decide +kernel,le_rfl⟩,
    LargeTail.closes (B := 787) ⟨by decide +kernel,by decide⟩, LargeTail.tail⟩

