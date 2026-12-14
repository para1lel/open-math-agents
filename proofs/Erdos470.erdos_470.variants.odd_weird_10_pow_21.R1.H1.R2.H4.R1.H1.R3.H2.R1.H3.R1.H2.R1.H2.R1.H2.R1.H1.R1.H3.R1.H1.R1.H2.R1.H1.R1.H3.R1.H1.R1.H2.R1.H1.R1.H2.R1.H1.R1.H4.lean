import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Credit: @para1lel
-- A simple 41 forces excess 6 modulo 12. Repeated 41 allows a short residue sieve.
-- A common interval of subset sums absorbs every larger excess.
namespace FourTail
open Finset

private abbrev M : ℕ := 14676975
private abbrev Div (a d : ℕ) := d ∣ a ∧ d < a
private abbrev Base := Div M

private def Covers (P : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ t, 37 ≤ t → t ≤ b → ∃ s : Finset ℕ, (∀ d ∈ s, P d) ∧ ∑ d ∈ s, d = t

private def extend : ℕ → ℕ → List ℕ → Bool
  | _, b, [] => decide (3000000 ≤ b)
  | lo, b, x :: l => decide (lo < x ∧ x ∣ M ∧ x < M ∧ x + 36 ≤ b) && extend x (b+x) l

private lemma extend_sound (l : List ℕ) (lo b : ℕ)
    (h : Covers (fun d => Base d ∧ d ≤ lo) b) (ok : extend lo b l = true) :
    Covers (Base) 3000000 := by
  induction l generalizing lo b with
  | nil =>
    have endpt : 3000000 ≤ b := by simpa [extend] using ok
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

private def small : Finset ℕ := {1, 3, 5, 9, 15, 25, 37, 41, 45}

set_option maxHeartbeats 1000000 in
private lemma base_interval : Covers (Base) 3000000 := by
  have box : ∀ i : Fin 108, ∃ s ∈ small.powerset, ∑ d ∈ s, d = i.val + 37 := by decide +kernel
  have good : ∀ d ∈ small, d ∣ M ∧ d < M ∧ d ≤ 45 := by decide
  let l := [75, 129, 225, 387, 645, 1517, 3075, 5289, 9675, 15867, 26445,
    44075, 79335, 132225, 195693, 396675, 587079, 978465, 1630775]
  apply extend_sound l 45 144 _ (by decide +kernel)
  intro t hl hu
  obtain ⟨s,hs,he⟩ := box ⟨t-37,by omega⟩
  refine ⟨s, ?_, he.trans (Nat.sub_add_cancel hl)⟩
  intro d hd
  exact and_assoc.mpr (good d (mem_powerset.mp hs hd))

-- The quotient gives the coefficient of the new copy. The remainder,
-- buffered by 37, is still in the old interval.
private lemma add_copy {X P : ℕ → Prop} {L : ℕ} (base : Covers X L) (len : 37 ≤ L) {b r : ℕ} (hc : Covers P b) (hr : 0 < r)
    (gap : 37 + r*37 ≤ b) (dis : ∀ d, X d → ¬P (r*d)) :
    Covers (fun d => P d ∨ ∃ a, X a ∧ d = r*a) (b+r*L) := by
  intro t ht hu
  by_cases low : t ≤ b
  · obtain ⟨s,hs,h⟩ := hc t ht low
    exact ⟨s,fun d hd => .inl (hs d hd),h⟩
  let k := min ((t-37)/r) L
  have kl : 37 ≤ k := by
    apply le_min _ len
    rw [Nat.le_div_iff_mul_le hr, mul_comm]
    omega
  have ku : k ≤ L := min_le_right _ _
  have upper : r*k ≤ t-37 := by
    apply le_trans (Nat.mul_le_mul_left _ (min_le_left _ _))
    exact Nat.mul_div_le _ _
  have lower : t-r*k ≤ b := by
    unfold k
    rcases le_total ((t-37)/r) L with hm|hm
    · rw [min_eq_left hm]
      have h := Nat.lt_mul_div_succ (t-37) hr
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

private lemma boost {m r b : ℕ} (hc : Covers (Div m) b)
    (hr : 0 < r) (gap : 37 + r*37 ≤ b) (dis : ¬r ∣ m) : Covers (Div (m*r)) (b*r) := by
  have sep : ∀ d, Div m d → ¬Div m (r*d) :=
    fun d _ h => dis (dvd_trans (dvd_mul_right r d) h.1)
  have both := add_copy hc (by omega) hc hr gap sep
  intro t ht hu
  obtain ⟨s,hs,he⟩ := both t ht (by rw [mul_comm b] at hu; omega)
  refine ⟨s, ?_,he⟩
  intro d hd
  rcases hs d hd with ha | ⟨a,ha,rfl⟩
  · exact ⟨dvd_mul_of_dvd_left ha.1 _,ha.2.trans_le (Nat.le_mul_of_pos_right m hr)⟩
  · rw [mul_comm r]
    exact ⟨Nat.mul_dvd_mul ha.1 (dvd_refl _), Nat.mul_lt_mul_of_pos_right ha.2 hr⟩

private lemma express {n t b : ℕ} (hc : Covers (Div n) b) (mn : M ∣ n) (nn : 0 < n)
    (ht : 0 < t ∧ 2 ∣ t ∧ t ≠ 2 ∧ t ≠ 22 ∧ t ≠ 36) (hu : t ≤ b) :
    ∃ s : Finset ℕ, (∀ d ∈ s, Div n d) ∧ ∑ d ∈ s, d = t := by
  by_cases h : 37 ≤ t
  · exact hc t h hu
  have ex : ∃ s ∈ small.powerset, ∑ d ∈ s, d = t := by
    have tab : ∀ a : Fin 37, 0 < a.val → 2 ∣ a.val → a.val ≠ 2 → a.val ≠ 22 → a.val ≠ 36 →
        ∃ s ∈ small.powerset, ∑ d ∈ s, d = a.val := by decide +kernel
    exact tab ⟨t,by omega⟩ ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2
  obtain ⟨s,hs,he⟩ := ex
  refine ⟨s, ?_,he⟩
  intro d hd
  have g : ∀ d ∈ small, d ∣ M ∧ d < M := by decide
  have a := g d (mem_powerset.mp hs hd)
  exact ⟨a.1.trans mn,a.2.trans_le (Nat.le_of_dvd nn mn)⟩

-- Source: submitted/f865a9ce5e76bcb0f4ba.lean (via LTS Wiki)
-- The complement of an excess representation sums to the number itself.
private lemma no_gap {n b : ℕ} (weird : n.Weird) (hc : Covers (Div n) b) (mn : M ∣ n)
    (nn : 0 < n) (odd : Odd n) (dv : 12 ∣ ArithmeticFunction.sigma 1 n ∨
      (2 ∣ ArithmeticFunction.sigma 1 n ∧ ArithmeticFunction.sigma 1 n ≠ 2*n+2 ∧
        ArithmeticFunction.sigma 1 n ≠ 2*n+22 ∧ ArithmeticFunction.sigma 1 n ≠ 2*n+36))
    (ub : ArithmeticFunction.sigma 1 n ≤ 2*n+b) : False := by
  have ab := Nat.abundant_iff_sum_divisors.mp weird.1
  rw [ArithmeticFunction.sigma_one_apply] at dv ub
  obtain ⟨k,hk⟩ := odd
  have div3 : 3 ∣ n := dvd_trans (by decide : 3 ∣ M) mn
  obtain ⟨s,hs,he⟩ := express hc mn nn (t := ((∑ d ∈ n.divisors, d) - 2*n)) (by omega) (by omega)
  have subset : s ⊆ n.properDivisors := fun d hd => Nat.mem_properDivisors.mpr (hs d hd)
  refine weird.2 ⟨nn,n.properDivisors \ s,sdiff_subset,?_⟩
  have sub := sum_sdiff (f := fun d : ℕ => d) subset
  have tot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  omega

-- At each lift a prime dividing the new scale is absent from the old
-- product. This makes the two sets of divisors disjoint.
private lemma coverage {C T B p U : ℕ} (hc : C.Prime) (ht : T.Prime) (hb : B.Prime)
    (hp : p.Prime) (cl : 61 ≤ C) (ct : C < T) (lt : 67 ≤ T)
    (tb : T < B) (bp : B < p) (pu : p ∣ U) (pu' : p ≤ U)
    (size : M*C*T*B*U < 10^21) : Covers (Div (M*C*T*B*U)) (3000000*C*T*B*U) := by
  have cr : C ≤ 10000 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M h.le)
      (show 10000 ≤ T by omega)) (show 10000 ≤ B by omega)) (show 10000 ≤ U by omega)).trans_lt size
    norm_num [M] at this
  have um : U ≤ 250000000 := by
    have := (Nat.mul_le_mul_right U (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left M cl) lt) (show 67 ≤ B by omega))).trans_lt size
    unfold M at this
    omega
  have bm : B ≤ 1000000 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M cl)
      lt) h.le) (show 1000000 ≤ U by omega)).trans_lt size
    norm_num [M] at this
  have nt {r : ℕ} (hr : r.Prime) (low : 61 ≤ r) : ¬r ∣ M := by
    have step (a : ℕ) (ha : 0 < a) (le : a ≤ 43) : r.Coprime a :=
      hr.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd ha h; omega)
    apply hr.coprime_iff_not_dvd.mp
    change r.Coprime (3*3*5*5*37*41*43)
    simp only [Nat.coprime_mul_iff_right]
    repeat' first | constructor | exact step _ (by decide) (by decide)
  have ntc {r : ℕ} (hr : r.Prime) (low : C < r) : ¬r ∣ M*C := by
    intro h
    rcases hr.dvd_mul.mp h with d | d
    · exact nt hr (by omega) d
    · exact low.not_ge (Nat.le_of_dvd hc.pos d)
  have c0 := boost base_interval hc.pos (by omega) (nt hc cl)
  have c1 := boost c0 ht.pos (by omega) (ntc ht ct)
  have nb : ¬B ∣ M*C*T := by
    intro h
    rcases hb.dvd_mul.mp h with d|d
    · exact ntc hb (by omega) d
    · exact tb.not_ge (Nat.le_of_dvd ht.pos d)
  have sp := Nat.mul_le_mul (Nat.mul_le_mul_left 3000000 cl) lt
  have c2 := boost c1 hb.pos (by omega) nb
  have nu : ¬U ∣ M*C*T*B := by
    intro h
    rcases hp.dvd_mul.mp (pu.trans h) with d|d
    · rcases hp.dvd_mul.mp d with dd|dd
      · exact ntc hp (by omega) dd
      · have := Nat.le_of_dvd ht.pos dd; omega
    · have := Nat.le_of_dvd hb.pos d; omega
  have space := Nat.mul_le_mul sp (show 67 ≤ B by omega)
  exact boost c2 (by omega) (by omega) nu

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

private lemma prod_sigma {a b : ℕ} (hc : a.Coprime b) : sigma 1 (a*b) = sigma 1 a * sigma 1 b :=
  isMultiplicative_sigma.map_mul_of_coprime hc

private lemma weak {n a : ℕ} (h : ∀ d ∈ n.properDivisors, d.Deficient)
    (ha : a ∣ n) (lt : a < n) : sigma 1 a < 2*a := by
  have defic := h a (Nat.mem_properDivisors.mpr ⟨ha,lt⟩)
  unfold Nat.Deficient at defic
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private def A (C k e f g h : ℕ) :=
  3^2 * 5^(k+2) * 37^(e+1) * 41^(f+1) * 43^(g+1) * C^(h+1)
private def S (C k e f g h : ℕ) :=
  ps 3 2 * ps 5 (k+2) * ps 37 (e+1) * ps 41 (f+1) * ps 43 (g+1) * ps C (h+1)

private lemma copA {C t : ℕ} (hp : t.Prime) (cl : 61 ≤ C) (lt : C < t) (k e f g h : ℕ) :
    (A C k e f g h).Coprime t := by
  have cop (x : ℕ) (hr : 0 < x) (le : x ≤ C) : x.Coprime t :=
    (hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; omega)).symm
  unfold A
  simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
  repeat' first | constructor | exact cop _ (by omega) (by omega)

private lemma sigmaA {C : ℕ} (hc : C.Prime) (cl : 61 ≤ C) (k e f g h : ℕ) :
    sigma 1 (A C k e f g h) = S C k e f g h := by
  have rule (x y z : ℕ) (cp : x.Coprime y) (hy : Nat.Prime y) :
      sigma 1 (x * y^z) = sigma 1 x * ps y z := by rw [prod_sigma (cp.pow_right _), ps_sigma hy]
  have cop (x : ℕ) (hr : 0 < x) (le : x ≤ 43) : x.Coprime C :=
    (hc.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; omega)).symm
  have cc : (3^2 * 5^(k+2) * 37^(e+1) * 41^(f+1) * 43^(g+1)).Coprime C := by
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
    repeat' first | constructor | exact cop _ (by decide) (by decide)
  unfold A S
  rw [rule _ _ _ cc hc,rule,rule,rule,rule,ps_sigma (by decide : Nat.Prime 3)]
  all_goals first | decide +kernel | (simp only [Nat.coprime_mul_iff_left,
    Nat.coprime_pow_left_iff (Nat.succ_pos _)]; decide +kernel)

private lemma even_tail {T B p q v u i j : ℕ} (tc : 67 ≤ T) (bc : T < B)
    (pl : B < p) (pq : p < q) (ot : Odd T) (ob : Odd B) (op : Odd p) (oq : Odd q)
    (small : T^v * B^u * p^i * q^j < 55429) :
    2 ∣ ps T (v+1) * ps B (u+1) * ps p (i+1) * ps q (j+1) := by
  have simple : v = 0 ∨ u = 0 ∨ i = 0 ∨ j = 0 := by
    by_contra! bad
    have a := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_self_pow bad.1 T)
      (Nat.le_self_pow bad.2.1 B)) (Nat.le_self_pow bad.2.2.1 p)) (Nat.le_self_pow bad.2.2.2 q)
    have b := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul tc (show 67 ≤ B by omega))
      (show 67 ≤ p by omega)) (show 67 ≤ q by omega)
    omega
  have twice {x : ℕ} (h : Odd x) : 2 ∣ ps x (0+1) := by
    obtain ⟨k,hk⟩ := h
    change 2 ∣ 1 + x^1
    rw [pow_one]
    omega
  rcases simple with rfl | rfl | rfl | rfl
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (twice ot) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (twice ob) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (twice op) _) _
  · exact dvd_mul_of_dvd_right (twice oq) _

private lemma upper {x q j : ℕ} (hq : q.Prime) (lq : 67 ≤ q) (pos : 0 < x) (cop : x.Coprime q)
    (defic : ∀ d ∈ (x*q^(j+1)).properDivisors, d.Deficient) :
    sigma 1 (x*q^(j+1)) ≤ 2*(x*q^(j+1)) + x*q^(j+1)/24 := by
  have hq1 : 1 < q^(j+1) := (show 1 < q by omega).trans_le (Nat.le_self_pow (by omega) _)
  have use := weak defic (dvd_mul_right x _) (lt_mul_of_one_lt_right pos hq1)
  rw [prod_sigma (cop.pow_right _),ps_sigma hq]
  have more := Nat.mul_le_mul use.le (ps_bound (k := 66) lq (j+1))
  have cut : 66*(sigma 1 x*ps q (j+1)) ≤ 134*(x*q^(j+1)) := by linarith only [more]
  omega

private lemma tiny {U V Z Y : ℕ} (pos : 0 < U)
    (lo : 2*(U*Z) < V*Y) (hi : V*Y < 2*(U*Z)+37) :
    ∃ t, 0 < t ∧ t ≤ 36 / (2*U).gcd V ∧ V*Y = 2*(U*Z)+(2*U).gcd V*t := by
  have hv := dvd_mul_of_dvd_left (Nat.gcd_dvd_right (2*U) V) Y
  have hu := dvd_mul_of_dvd_left (Nat.gcd_dvd_left (2*U) V) Z
  rw [mul_assoc 2] at hu
  obtain ⟨t,et⟩ := Nat.dvd_sub hv hu
  have dp := Nat.gcd_pos_of_pos_left V (by omega : 0 < 2*U)
  refine ⟨t, Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at et; omega),
    (Nat.le_div_iff_mul_le dp).mpr ?_, by omega⟩
  rw [mul_comm]; omega

-- A modular inverse turns a small excess into a short arithmetic
-- progression containing the product Z of the four largest prime powers.
private lemma residue {U V Z Y d t : ℕ} (k : ℕ) (hk : k*(2*U) ≡ d [MOD V])
    (he : V*Y = 2*(U*Z)+d*t) : V ∣ d*(Z+k*t) := by
  have h : k*(V*Y) ≡ d*(Z+k*t) [MOD V] := by
    rw [he,← mul_assoc 2 U Z,mul_add,mul_add d,← mul_assoc k,← mul_assoc k d,
      mul_comm k d,mul_assoc d k]
    exact (hk.mul_right Z).add_right _
  exact (h.dvd_iff dvd_rfl).mp (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

-- The least prime divisor of a product of four prime powers is at most
-- the fourth root. Retain this condition as well as coprimality to 30.
private def admissible (Z : ℕ) :=
  Z.Coprime 30 ∧ ∃ t : Fin 410, 67 ≤ t.val ∧ t.val^4 ≤ Z ∧ t.val ∣ Z

private instance (Z : ℕ) : Decidable (admissible Z) := by
  unfold admissible
  infer_instance

private def checkPair (U V : ℕ) : Prop :=
  let d := (2*U).gcd V
  36 < d ∨
    (let k := (Nat.gcdA (2*U) V % (↑(V/d) : ℤ)).toNat
     k*(2*U) ≡ d [MOD V] ∧
     ∀ t : Fin (36/d),
       (d*(t.val+1) = 2 ∨ d*(t.val+1) = 22 ∨ d*(t.val+1) = 36) →
       let a := k*(t.val+1)
       let bound := d*(10^21/U+a)
       ∀ i : Fin (bound/V), d*a < V*(i.val+1) → V*(i.val+1) ≤ bound →
         ¬admissible (V*(i.val+1)/d-a))

private instance (U V : ℕ) : Decidable (checkPair U V) := by
  unfold checkPair
  infer_instance

private lemma pair_sound {U V Z Y : ℕ} (pos : 0 < U) (vp : 0 < V) (zp : 0 < Z)
    (bound : U*Z < 10^21) (good : checkPair U V)
    (zc : admissible Z) (bad : V*Y = 2*(U*Z)+2 ∨ V*Y = 2*(U*Z)+22 ∨ V*Y = 2*(U*Z)+36) : False := by
  have lo : 2*(U*Z) < V*Y := by omega
  have hi : V*Y < 2*(U*Z)+37 := by omega
  let d := (2*U).gcd V
  have dp : 0 < d := Nat.gcd_pos_of_pos_left V (by omega : 0 < 2*U)
  obtain ⟨t,tp,tl,he⟩ := tiny pos lo hi
  rcases good with large|ok
  · have ht := (Nat.le_div_iff_mul_le dp).mp tl
    have := Nat.le_mul_of_pos_left d tp
    omega
  let k := (Nat.gcdA (2*U) V % (↑(V/d) : ℤ)).toNat
  let a := k*t
  have check := ok.2 ⟨t-1,by omega⟩
  dsimp only at check
  rw [Nat.sub_add_cancel tp] at check
  obtain ⟨s,hs⟩ := residue k ok.1 he
  change d*(Z+a) = V*s at hs
  have le : Z ≤ 10^21/U := (Nat.le_div_iff_mul_le pos).mpr ((mul_comm Z U).trans_le bound.le)
  have lower : d*a < V*s := hs ▸ Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_left zp) dp
  have upper : V*s ≤ d*(10^21/U+a) := hs ▸ Nat.mul_le_mul_left _ (Nat.add_le_add_right le _)
  have lt : s ≤ d*(10^21/U+a)/V := (Nat.le_div_iff_mul_le vp).mpr (by rw [mul_comm s]; exact upper)
  have sp : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at lower; omega)
  have valid : s - 1 < d*(10^21/U+a)/V := by omega
  have wanted : d*t = 2 ∨ d*t = 22 ∨ d*t = 36 := by
    change V*Y = 2*(U*Z)+d*t at he
    omega
  have cc := check wanted ⟨s-1,valid⟩
  dsimp only at cc
  rw [Nat.sub_add_cancel sp] at cc
  apply cc lower upper
  change admissible (V*s/d - a)
  rw [←hs,Nat.mul_div_cancel_left _ dp,Nat.add_sub_cancel]
  exact zc

-- The sixth prime has a fourth-power lower bound on the remaining product.
-- Once 41 repeats this bounds both C and the additional exponents.
set_option maxHeartbeats 2400000 in
private lemma repeated_ok {C k e f g h : ℕ} (hc : C.Prime) (cl : 61 ≤ C)
    (small : 5^k * 37^e * 41^(f+1) * 43^g * C^h < 55429)
    (mass : A C k e (f+1) g h * C^4 < 10^21) :
    checkPair (A C k e (f+1) g h) (S C k e (f+1) g h) := by
  have cp := hc.pos
  have low : 5^k * 37^e * 41^f * 43^g * C^h < 1352 := by
    rw [show 5^k * 37^e * 41^(f+1) * 43^g * C^h =
      (5^k * 37^e * 41^f * 43^g * C^h) * 41 by ring] at small
    omega
  have block : C < 279 := by
    by_contra! big
    rw [show A C k e (f+1) g h * C^4 =
      (5^k * 37^e * 41^f * 43^g * C^h) * (M * 41 * C^5) by unfold A M; ring] at mass
    have p : 1 ≤ 5^k * 37^e * 41^f * 43^g * C^h := by exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    have := (Nat.mul_le_mul p (Nat.mul_le_mul_left (M*41) (Nat.pow_le_pow_left big 5))).trans_lt mass
    norm_num [M] at this
  have b₀ := (Nat.le_mul_of_pos_left _ (show 0 < 5^k * 37^e * 41^f * 43^g by positivity)).trans_lt low
  have b₁ := (Nat.le_mul_of_pos_right _ (show 0 < C^h by positivity)).trans_lt low
  have b₂ := (Nat.le_mul_of_pos_left _ (show 0 < 5^k * 37^e * 41^f by positivity)).trans_lt b₁
  have b₃ := (Nat.le_mul_of_pos_right _ (show 0 < 43^g by positivity)).trans_lt b₁
  have b₄ := (Nat.le_mul_of_pos_left _ (show 0 < 5^k * 37^e by positivity)).trans_lt b₃
  have b₅ := (Nat.le_mul_of_pos_right _ (show 0 < 41^f by positivity)).trans_lt b₃
  have b₆ := (Nat.le_mul_of_pos_left _ (show 0 < 5^k by positivity)).trans_lt b₅
  have b₇ := (Nat.le_mul_of_pos_right _ (show 0 < 37^e by positivity)).trans_lt b₅
  have cut {x r : ℕ} (l : 37 ≤ x) (sm : x^r < 1352) : r < 2 := by
    by_contra! big
    have := (Nat.pow_le_pow_left l 2).trans (Nat.pow_le_pow_right (by omega : 0 < x) big)
    omega
  have ks : k < 5 := by
    by_contra! big
    have := Nat.pow_le_pow_right (by decide : 0 < 5) big
    omega
  have tab : ∀ a : Fin 218, (61+a.val).Prime → ∀ b : Fin 5, ∀ x y z w : Fin 2,
      let c := 61+a.val
      let m := A c b.val x.val (y.val+1) z.val w.val
      m*c^4 < 10^21 → checkPair m (S c b.val x.val (y.val+1) z.val w.val) := by decide +kernel
  have tt := tab ⟨C-61,by omega⟩
  dsimp only at tt
  rw [show 61+(C-61) = C by omega] at tt
  exact tt hc ⟨k,ks⟩ ⟨e,cut (by decide) b₆⟩ ⟨f,cut (by decide) b₄⟩
    ⟨g,cut (by decide) b₂⟩ ⟨h,cut (by omega) b₀⟩ mass

set_option maxHeartbeats 1750000 in
private lemma finish {C T B p q k e f g h v u i j : ℕ}
    (ht : T.Prime) (hb : B.Prime) (hp : p.Prime) (hq : q.Prime)
    (ot : Odd T) (ob : Odd B) (op : Odd p) (oq : Odd q)
    (cprime : C.Prime) (cl : 61 ≤ C) (ct₀ : C < T) (lt : 67 ≤ T) (tb : T < B) (bp : B < p) (pq : p < q)
    (size : A C k e f g h * T^(v+1) * B^(u+1) * p^(i+1) * q^(j+1) < 10^21)
    (weird : (A C k e f g h * T^(v+1) * B^(u+1) * p^(i+1) * q^(j+1)).Weird)
    (defic : ∀ d ∈ (A C k e f g h * T^(v+1) * B^(u+1) * p^(i+1) * q^(j+1)).properDivisors,
      d.Deficient) : False := by
  have cpos := cprime.pos
  have tp := ht.pos
  have bh := hb.pos
  have pp := hp.pos
  have qp := hq.pos
  let a := A C k e f g h
  let x := a * T^(v+1) * B^(u+1) * p^(i+1)
  let w := (5^k * 37^e * 41^f * 43^g * C^h) * (T^v * B^u * p^i * q^j)
  let U := w * p * q
  have wp : 0 < w := by unfold w; positivity
  have pos : 0 < x := by unfold x a A; positivity
  have fac : x*q^(j+1) = M*C*T*B*U := by unfold x a A M U w; ring
  change x*q^(j+1) < 10^21 at size
  rw [fac] at size
  have ws : w < 55429 := by
    have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M cl) lt)
      (show 67 ≤ B by omega)) (Nat.mul_le_mul (Nat.mul_le_mul_left w (show 67 ≤ p by omega))
        (show 67 ≤ q by omega))
    have lim := low.trans_lt size
    unfold M at lim
    omega
  have front : 5^k * 37^e * 41^f * 43^g * C^h < 55429 :=
    (Nat.le_mul_of_pos_right _ (show 0 < T^v * B^u * p^i * q^j by positivity)).trans_lt ws
  have rest : T^v * B^u * p^i * q^j < 55429 :=
    (Nat.le_mul_of_pos_left _ (show 0 < 5^k * 37^e * 41^f * 43^g * C^h by positivity)).trans_lt ws
  have ct : a.Coprime T := copA ht cl ct₀ _ _ _ _ _
  have cb : (a * T^(v+1)).Coprime B := (copA hb cl (by omega) _ _ _ _ _).mul_left
    (((Nat.coprime_primes ht hb).mpr tb.ne).pow_left _)
  have cp : (a * T^(v+1) * B^(u+1)).Coprime p := ((copA hp cl (by omega) _ _ _ _ _).mul_left
    (((Nat.coprime_primes ht hp).mpr (by omega)).pow_left _)).mul_left
    (((Nat.coprime_primes hb hp).mpr bp.ne).pow_left _)
  have cq : x.Coprime q := (((copA hq cl (by omega) _ _ _ _ _).mul_left
    (((Nat.coprime_primes ht hq).mpr (by omega)).pow_left _)).mul_left
    (((Nat.coprime_primes hb hq).mpr (by omega)).pow_left _)).mul_left
    (((Nat.coprime_primes hp hq).mpr pq.ne).pow_left _)
  let z := T^(v+1)*B^(u+1)*p^(i+1)*q^(j+1)
  let y := ps T (v+1)*ps B (u+1)*ps p (i+1)*ps q (j+1)
  have split : sigma 1 (x*q^(j+1)) = S C k e f g h * y := by
    rw [prod_sigma (cq.pow_right _),ps_sigma hq]
    unfold x
    rw [prod_sigma (cp.pow_right _),ps_sigma hp,prod_sigma (cb.pow_right _),ps_sigma hb,
      prod_sigma (ct.pow_right _),ps_sigma ht]
    unfold a y
    rw [sigmaA cprime cl]
    simp only [mul_assoc]
  change (x*q^(j+1)).Weird at weird
  have cases : 12 ∣ sigma 1 (x*q^(j+1)) ∨ (2 ∣ sigma 1 (x*q^(j+1)) ∧
      sigma 1 (x*q^(j+1)) ≠ 2*(x*q^(j+1))+2 ∧ sigma 1 (x*q^(j+1)) ≠ 2*(x*q^(j+1))+22 ∧
      sigma 1 (x*q^(j+1)) ≠ 2*(x*q^(j+1))+36) := by
    have even : 2 ∣ y := even_tail lt tb bp pq ot ob op oq rest
    rw [split]
    by_cases simple : f = 0
    · left
      have first : 6 ∣ S C k e f g h := by
        unfold S
        rw [simple]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (by decide) _) _) _
      exact Nat.mul_dvd_mul first even
    right
    have eq : x*q^(j+1) = a*z := by unfold x z; simp only [mul_assoc]
    have vp : 0 < S C k e f g h := by
      have ab := Nat.abundant_iff_sum_divisors.mp weird.1
      rw [←sigma_one_apply,split] at ab
      by_contra! bad
      rw [Nat.eq_zero_of_le_zero bad,zero_mul] at ab
      omega
    rw [eq]
    have cp30 {r : ℕ} (hr : r.Prime) (low : 30 < r) : r.Coprime 30 :=
      hr.coprime_iff_not_dvd.mpr (fun h => low.not_ge (Nat.le_of_dvd (by decide) h))
    have cop : z.Coprime 30 := by
      unfold z
      exact ((((cp30 ht (by omega)).pow_left _).mul_left ((cp30 hb (by omega)).pow_left _)).mul_left
        ((cp30 hp (by omega)).pow_left _)).mul_left ((cp30 hq (by omega)).pow_left _)
    have bound : a*z < 10^21 := by rw [←eq,fac]; exact size
    have zl : C^4 ≤ z := by
      rw [show C^4 = C*C*C*C by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (ct₀.le.trans (Nat.le_self_pow (by omega : v+1 ≠ 0) T))
        ((show C ≤ B by omega).trans (Nat.le_self_pow (by omega : u+1 ≠ 0) B)))
        ((show C ≤ p by omega).trans (Nat.le_self_pow (by omega : i+1 ≠ 0) p)))
        ((show C ≤ q by omega).trans (Nat.le_self_pow (by omega : j+1 ≠ 0) q))
    have tz : T^4 ≤ z := by
      rw [show T^4 = T*T*T*T by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.le_self_pow (by omega : v+1 ≠ 0) T)
        (tb.le.trans (Nat.le_self_pow (by omega : u+1 ≠ 0) B)))
        ((show T ≤ p by omega).trans (Nat.le_self_pow (by omega : i+1 ≠ 0) p)))
        ((show T ≤ q by omega).trans (Nat.le_self_pow (by omega : j+1 ≠ 0) q))
    have cut : T < 410 := by
      by_contra! big
      have al : M*41*61 ≤ a := by
        obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero simple
        rw [show a = (5^k * 37^e * 41^f * 43^g * C^h) * (M*41*C) by unfold a A M; rw [pow_succ 41 (Nat.succ f),pow_succ 41 f]; ring]
        exact (Nat.mul_le_mul_left (M*41) cl).trans (Nat.le_mul_of_pos_left _ (by positivity))
      have lim := (Nat.mul_le_mul al ((Nat.pow_le_pow_left big 4).trans tz)).trans_lt bound
      norm_num [M] at lim
    have adm : admissible z := by
      refine ⟨cop,⟨T,cut⟩,lt,tz,?_⟩
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_pow_self _ (by omega : v+1 ≠ 0)) _) _) _
    have cert : checkPair a (S C k e f g h) := by
      obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero simple
      exact repeated_ok cprime cl front ((Nat.mul_le_mul_left a zl).trans_lt bound)
    have impossible := pair_sound (Y := y) (by unfold a A; positivity) vp
      (by unfold z; positivity) bound cert adm
    exact ⟨dvd_mul_of_dvd_right even _,fun h => impossible (.inl h),
      fun h => impossible (.inr (.inl h)),fun h => impossible (.inr (.inr h))⟩
  have high := upper (j := j) hq (by omega) pos cq defic
  have odd : Odd (x*q^(j+1)) := by
    have co : Odd C := cprime.odd_of_ne_two (by omega)
    unfold x a A
    repeat' first | apply Odd.mul | apply Odd.pow | assumption | decide
  rw [fac] at cases high odd weird
  have pu : p ∣ U := dvd_mul_of_dvd_left (dvd_mul_left p w) q
  have uu : 0 < U := by unfold U; positivity
  have hc := coverage cprime ht hb hp cl ct₀ lt tb bp pu (Nat.le_of_dvd uu pu) size
  apply no_gap weird hc (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_right M C) T) B) U) (by unfold M; positivity) odd cases
  unfold M at high ⊢
  simp only [mul_assoc] at high ⊢
  omega

private abbrev Fit (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private lemma fixed {r m : ℕ} {s xs} (h : List.Forall₂ Fit ((r,m,true) :: s) xs) :
    ∃ ys, List.Forall₂ Fit s ys ∧ xs = (r,m)::ys := by
  obtain ⟨⟨a,b⟩,ys,hx,hy,rfl⟩ := List.forall₂_cons_left_iff.mp h
  exact ⟨ys,hy,by rw [show r = a from hx.2.1, show m = b from hx.2.2.2 rfl]⟩

private lemma flexible {r : ℕ} {s xs} (h : List.Forall₂ Fit ((r,1,false) :: s) xs) :
    ∃ k ys, List.Forall₂ Fit s ys ∧ xs = (r,k+1)::ys := by
  obtain ⟨⟨a,b⟩,ys,hx,hy,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hb : 1 ≤ b := hx.2.2.1
  exact ⟨b-1,ys,hy,by rw [show r = a from hx.2.1,Nat.sub_add_cancel hb]⟩

private lemma five {s xs} (h : List.Forall₂ Fit ((5,2,false) :: s) xs) :
    ∃ k ys, List.Forall₂ Fit s ys ∧ xs = (5,k+2)::ys := by
  obtain ⟨⟨a,b⟩,ys,hx,hy,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hb : 2 ≤ b := hx.2.2.1
  exact ⟨b-2,ys,hy,by rw [show 5 = a from hx.2.1,Nat.sub_add_cancel hb]⟩

end FourTail

open FourTail

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
  refine ⟨?_,?_,?_⟩
  · intro xs ys input _
    obtain ⟨hx,hy,hsize⟩ := input
    obtain _ | ⟨⟨C,w⟩,ys⟩ := ys
    · contradiction
    obtain ⟨cl,_,hc,_,hw,hy⟩ := hy
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
    obtain _ | ⟨⟨T,l⟩,ys⟩ := ys
    · simp at hsize
    obtain _ | ⟨⟨B,m⟩,ys⟩ := ys
    · simp at hsize
    have ln : ys.length = 2 := by simpa using hsize
    obtain ⟨⟨p,r⟩,⟨q,s⟩,rfl⟩ := List.length_eq_two.mp ln
    obtain ⟨lt,_,ht,ot,hl,lb,_,hb,ob,hm,lp,_,hp,op,hr,lq,_,hq,oq,hs,_⟩ := hy
    obtain ⟨_,h1,rfl⟩ := fixed hx
    obtain ⟨k,_,h2,rfl⟩ := five h1
    obtain ⟨e,_,h3,rfl⟩ := flexible h2
    obtain ⟨f,_,h4,rfl⟩ := flexible h3
    obtain ⟨g,_,h5,rfl⟩ := flexible h4
    rw [List.forall₂_nil_left_iff.mp h5]
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    change T+2 ≤ B at lb
    change B+2 ≤ p at lp
    change p+2 ≤ q at lq
    simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one]
    change C+2 ≤ T at lt
    simpa only [A,mul_assoc] using finish (C := C) (k := k) (e := e) (f := f) (g := g)
        (h := h) (v := v) (u := u) (i := i) (j := j) ht hb hp hq ot ob op oq
        hc (show 61 ≤ C by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro xs ys input _
    obtain ⟨hx,hy,hsize⟩ := input
    obtain _ | ⟨⟨T,l⟩,ys⟩ := ys
    · contradiction
    obtain _ | ⟨⟨B,m⟩,ys⟩ := ys
    · simp at hsize
    have ln : ys.length = 2 := by simpa using hsize
    obtain ⟨⟨p,r⟩,⟨q,s⟩,rfl⟩ := List.length_eq_two.mp ln
    obtain ⟨lt,_,ht,ot,hl,lb,_,hb,ob,hm,lp,_,hp,op,hr,lq,_,hq,oq,hs,_⟩ := hy
    obtain ⟨_,h1,rfl⟩ := fixed hx
    obtain ⟨k,_,h2,rfl⟩ := five h1
    obtain ⟨e,_,h3,rfl⟩ := flexible h2
    obtain ⟨f,_,h4,rfl⟩ := flexible h3
    obtain ⟨g,_,h5,rfl⟩ := flexible h4
    obtain ⟨h,_,h6,rfl⟩ := flexible h5
    rw [List.forall₂_nil_left_iff.mp h6]
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    change T+2 ≤ B at lb
    change B+2 ≤ p at lp
    change p+2 ≤ q at lq
    simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one]
    simpa only [A,mul_assoc] using finish (C := 67) (k := k) (e := e) (f := f) (g := g)
        (h := h) (v := v) (u := u) (i := i) (j := j) ht hb hp hq ot ob op oq
        (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro xs ys input _
    obtain ⟨hx,hy,hsize⟩ := input
    obtain _ | ⟨⟨T,l⟩,ys⟩ := ys
    · contradiction
    obtain _ | ⟨⟨B,m⟩,ys⟩ := ys
    · simp at hsize
    have ln : ys.length = 2 := by simpa using hsize
    obtain ⟨⟨p,r⟩,⟨q,s⟩,rfl⟩ := List.length_eq_two.mp ln
    obtain ⟨lt,_,ht,ot,hl,lb,_,hb,ob,hm,lp,_,hp,op,hr,lq,_,hq,oq,hs,_⟩ := hy
    obtain ⟨_,h1,rfl⟩ := fixed hx
    obtain ⟨k,_,h2,rfl⟩ := five h1
    obtain ⟨e,_,h3,rfl⟩ := flexible h2
    obtain ⟨f,_,h4,rfl⟩ := flexible h3
    obtain ⟨g,_,h5,rfl⟩ := flexible h4
    obtain ⟨h,_,h6,rfl⟩ := flexible h5
    rw [List.forall₂_nil_left_iff.mp h6]
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    change T+2 ≤ B at lb
    change B+2 ≤ p at lp
    change p+2 ≤ q at lq
    simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one]
    simpa only [A,mul_assoc] using finish (C := 61) (k := k) (e := e) (f := f) (g := g)
        (h := h) (v := v) (u := u) (i := i) (j := j) ht hb hp hq ot ob op oq
        (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

