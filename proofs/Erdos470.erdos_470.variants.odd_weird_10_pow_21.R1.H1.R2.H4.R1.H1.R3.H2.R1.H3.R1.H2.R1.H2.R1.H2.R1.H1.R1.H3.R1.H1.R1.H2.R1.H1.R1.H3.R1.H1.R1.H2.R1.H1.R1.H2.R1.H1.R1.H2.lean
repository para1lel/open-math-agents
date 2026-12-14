import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Credit: @para1lel
-- A simple 41 forces excess 6 modulo 12. Repeated 41 allows a short residue sieve.
-- A common interval of subset sums absorbs every larger excess.
namespace FourTail
open Finset

private abbrev M : ℕ := 341325
private abbrev Div (a d : ℕ) := d ∣ a ∧ d < a
private abbrev Base := Div M

private def Covers (P : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ t, 37 ≤ t → t ≤ b → ∃ s : Finset ℕ, (∀ d ∈ s, P d) ∧ ∑ d ∈ s, d = t

private def extend : ℕ → ℕ → List ℕ → Bool
  | _, b, [] => decide (205000 ≤ b)
  | lo, b, x :: l => decide (lo < x ∧ x ∣ M ∧ x < M ∧ x + 36 ≤ b) && extend x (b+x) l

private lemma extend_sound (l : List ℕ) (lo b : ℕ)
    (h : Covers (fun d => Base d ∧ d ≤ lo) b) (ok : extend lo b l = true) :
    Covers (Base) 205000 := by
  induction l generalizing lo b with
  | nil =>
    have endpt : 205000 ≤ b := by simpa [extend] using ok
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
private lemma base_interval : Covers (Base) 205000 := by
  have box : ∀ i : Fin 108, ∃ s ∈ small.powerset, ∑ d ∈ s, d = i.val + 37 := by decide +kernel
  have good : ∀ d ∈ small, d ∣ M ∧ d < M ∧ d ≤ 45 := by decide
  let l := [75, 123, 225, 369, 615, 1025, 1845, 3075, 4551, 9225, 13653, 22755,
    37925, 68265, 113775]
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
private lemma coverage {D C T B p U : ℕ} (hd : D.Prime) (hc : C.Prime) (ht : T.Prime) (hb : B.Prime)
    (hp : p.Prime) (dl : 47 ≤ D) (dc : D < C) (cl : 51 ≤ C) (ct : C < T) (lt : 51 ≤ T)
    (tb : T < B) (bp : B < p) (pu : p ∣ U) (pu' : p ≤ U)
    (size : M*D*C*T*B*U < 10^21) : Covers (Div (M*D*C*T*B*U)) (205000*D*C*T*B*U) := by
  have cr : C ≤ 5000 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M dl) h.le)
      (show 5000 ≤ T by omega)) (show 5000 ≤ B by omega)) (show 5000 ≤ U by omega)).trans_lt size
    norm_num [M] at this
  have um : U ≤ 470000000 := by
    have := (Nat.mul_le_mul_right U (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left M dl) cl) lt) (show 51 ≤ B by omega))).trans_lt size
    unfold M at this
    omega
  have bm : B ≤ 1000000 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M dl) cl)
      lt) h.le) (show 1000000 ≤ U by omega)).trans_lt size
    norm_num [M] at this
  have nt {r : ℕ} (hr : r.Prime) (low : 47 ≤ r) : ¬r ∣ M := by
    have step (a : ℕ) (ha : 0 < a) (le : a ≤ 41) : r.Coprime a :=
      hr.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd ha h; omega)
    apply hr.coprime_iff_not_dvd.mp
    change r.Coprime (3*3*5*5*37*41)
    simp only [Nat.coprime_mul_iff_right]
    repeat' first | constructor | exact step _ (by decide) (by decide)
  have ntd {r : ℕ} (hr : r.Prime) (low : D < r) : ¬r ∣ M*D := by
    intro h
    rcases hr.dvd_mul.mp h with d | d
    · exact nt hr (by omega) d
    · exact low.not_ge (Nat.le_of_dvd hd.pos d)
  have ntc {r : ℕ} (hr : r.Prime) (low : C < r) : ¬r ∣ M*D*C := by
    intro h
    rcases hr.dvd_mul.mp h with d | d
    · exact ntd hr (by omega) d
    · exact low.not_ge (Nat.le_of_dvd hc.pos d)
  have cd := boost base_interval hd.pos (by omega) (nt hd dl)
  have c0 := boost cd hc.pos (by omega) (ntd hc dc)
  have minspace := Nat.mul_le_mul (Nat.mul_le_mul_left 205000 dl) cl
  have c1 := boost c0 ht.pos (by omega) (ntc ht ct)
  have nb : ¬B ∣ M*D*C*T := by
    intro h
    rcases hb.dvd_mul.mp h with d|d
    · exact ntc hb (by omega) d
    · exact tb.not_ge (Nat.le_of_dvd ht.pos d)
  have sp := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 205000 dl) cl) lt
  have c2 := boost c1 hb.pos (by omega) nb
  have nu : ¬U ∣ M*D*C*T*B := by
    intro h
    rcases hp.dvd_mul.mp (pu.trans h) with d|d
    · rcases hp.dvd_mul.mp d with dd|dd
      · exact ntc hp (by omega) dd
      · have := Nat.le_of_dvd ht.pos dd; omega
    · have := Nat.le_of_dvd hb.pos d; omega
  have space := Nat.mul_le_mul sp (show 51 ≤ B by omega)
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

private def A (D C k e f g h : ℕ) :=
  3^2 * 5^(k+2) * 37^(e+1) * 41^(f+1) * D^(g+1) * C^(h+1)
private def S (D C k e f g h : ℕ) :=
  ps 3 2 * ps 5 (k+2) * ps 37 (e+1) * ps 41 (f+1) * ps D (g+1) * ps C (h+1)

private lemma copA {D C t : ℕ} (hp : t.Prime) (dl : 47 ≤ D) (dc : D < C) (lt : C < t) (k e f g h : ℕ) :
    (A D C k e f g h).Coprime t := by
  have cop (x : ℕ) (hr : 0 < x) (le : x ≤ C) : x.Coprime t :=
    (hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; omega)).symm
  unfold A
  simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
  repeat' first | constructor | exact cop _ (by omega) (by omega)

private lemma sigmaA {D C : ℕ} (hd : D.Prime) (hc : C.Prime) (dl : 47 ≤ D) (dc : D < C) (k e f g h : ℕ) :
    sigma 1 (A D C k e f g h) = S D C k e f g h := by
  have rule (x y z : ℕ) (cp : x.Coprime y) (hy : Nat.Prime y) :
      sigma 1 (x * y^z) = sigma 1 x * ps y z := by rw [prod_sigma (cp.pow_right _), ps_sigma hy]
  have cop (x : ℕ) (hr : 0 < x) (le : x ≤ D) : x.Coprime C :=
    (hc.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; omega)).symm
  have cd : (3^2 * 5^(k+2) * 37^(e+1) * 41^(f+1)).Coprime D := by
    have cp (x : ℕ) (hr : 0 < x) (le : x ≤ 41) : x.Coprime D :=
      (hd.coprime_iff_not_dvd.mpr (fun hh => by have := Nat.le_of_dvd hr hh; omega)).symm
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
    repeat' first | constructor | exact cp _ (by decide) (by decide)
  have cc : (3^2 * 5^(k+2) * 37^(e+1) * 41^(f+1) * D^(g+1)).Coprime C := by
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
    repeat' first | constructor | exact cop _ (by omega) (by omega)
  unfold A S
  rw [rule _ _ _ cc hc,rule _ _ _ cd hd,rule,rule,rule,ps_sigma (by decide : Nat.Prime 3)]
  all_goals first | decide +kernel | (simp only [Nat.coprime_mul_iff_left,
    Nat.coprime_pow_left_iff (Nat.succ_pos _)]; decide +kernel)

private lemma even_tail {T B p q v u i j : ℕ} (tc : 51 ≤ T) (bc : T < B)
    (pl : B < p) (pq : p < q) (ot : Odd T) (ob : Odd B) (op : Odd p) (oq : Odd q)
    (small : T^v * B^u * p^i * q^j < 180669) :
    2 ∣ ps T (v+1) * ps B (u+1) * ps p (i+1) * ps q (j+1) := by
  have simple : v = 0 ∨ u = 0 ∨ i = 0 ∨ j = 0 := by
    by_contra! bad
    have a := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_self_pow bad.1 T)
      (Nat.le_self_pow bad.2.1 B)) (Nat.le_self_pow bad.2.2.1 p)) (Nat.le_self_pow bad.2.2.2 q)
    have b := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul tc (show 51 ≤ B by omega))
      (show 51 ≤ p by omega)) (show 51 ≤ q by omega)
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

private lemma upper {x q j : ℕ} (hq : q.Prime) (lq : 51 ≤ q) (pos : 0 < x) (cop : x.Coprime q)
    (defic : ∀ d ∈ (x*q^(j+1)).properDivisors, d.Deficient) :
    sigma 1 (x*q^(j+1)) ≤ 2*(x*q^(j+1)) + x*q^(j+1)/24 := by
  have hq1 : 1 < q^(j+1) := (show 1 < q by omega).trans_le (Nat.le_self_pow (by omega) _)
  have use := weak defic (dvd_mul_right x _) (lt_mul_of_one_lt_right pos hq1)
  rw [prod_sigma (cop.pow_right _),ps_sigma hq]
  have more := Nat.mul_le_mul use.le (ps_bound (k := 50) lq (j+1))
  have cut : 50*(sigma 1 x*ps q (j+1)) ≤ 102*(x*q^(j+1)) := by linarith only [more]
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
  Z.Coprime 30 ∧ ∃ t : Fin 420, 51 ≤ t.val ∧ t.val^4 ≤ Z ∧ t.val ∣ Z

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
private def lastTwo (d c k x y : ℕ) :=
  ∀ z w : Fin 3,
    let m := A d c k x (y+1) z.val w.val
    m*c^4 < 10^21 → checkPair m (S d c k x (y+1) z.val w.val)

private instance (d c k x y : ℕ) : Decidable (lastTwo d c k x y) := by
  unfold lastTwo
  infer_instance

set_option maxHeartbeats 4000000 in
private lemma repeated_ok {D C k e f g h : ℕ} (hd : D.Prime) (hc : C.Prime) (dl : 47 ≤ D) (dc : D < C) (cl : 51 ≤ C)
    (small : 5^k * 37^e * 41^(f+1) * D^g * C^h < 180669)
    (mass : A D C k e (f+1) g h * C^4 < 10^21) :
    checkPair (A D C k e (f+1) g h) (S D C k e (f+1) g h) := by
  have dp := hd.pos
  have cp := hc.pos
  have low : 5^k * 37^e * 41^f * D^g * C^h < 4407 := by
    rw [show 5^k * 37^e * 41^(f+1) * D^g * C^h =
      (5^k * 37^e * 41^f * D^g * C^h) * 41 by ring] at small
    omega
  have block : C < 274 := by
    by_contra! big
    rw [show A D C k e (f+1) g h * C^4 =
      (5^k * 37^e * 41^f * D^g * C^h) * (M * 41 * D * C^5) by unfold A M; ring] at mass
    have p : 1 ≤ 5^k * 37^e * 41^f * D^g * C^h := by exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    have := (Nat.mul_le_mul p (Nat.mul_le_mul (Nat.mul_le_mul_left (M*41) dl) (Nat.pow_le_pow_left big 5))).trans_lt mass
    norm_num [M] at this
  have b₀ := (Nat.le_mul_of_pos_left _ (show 0 < 5^k * 37^e * 41^f * D^g by positivity)).trans_lt low
  have b₁ := (Nat.le_mul_of_pos_right _ (show 0 < C^h by positivity)).trans_lt low
  have b₂ := (Nat.le_mul_of_pos_left _ (show 0 < 5^k * 37^e * 41^f by positivity)).trans_lt b₁
  have b₃ := (Nat.le_mul_of_pos_right _ (show 0 < D^g by positivity)).trans_lt b₁
  have b₄ := (Nat.le_mul_of_pos_left _ (show 0 < 5^k * 37^e by positivity)).trans_lt b₃
  have b₅ := (Nat.le_mul_of_pos_right _ (show 0 < 41^f by positivity)).trans_lt b₃
  have b₆ := (Nat.le_mul_of_pos_left _ (show 0 < 5^k by positivity)).trans_lt b₅
  have b₇ := (Nat.le_mul_of_pos_right _ (show 0 < 37^e by positivity)).trans_lt b₅
  have cut {x r : ℕ} (l : 37 ≤ x) (sm : x^r < 4407) : r < 3 := by
    by_contra! big
    have := (Nat.pow_le_pow_left l 3).trans (Nat.pow_le_pow_right (by omega : 0 < x) big)
    omega
  have ks : k < 6 := by
    by_contra! big
    have := Nat.pow_le_pow_right (by decide : 0 < 5) big
    omega
  have tab : ∀ a : Fin 112, (51+2*a.val).Prime → ∀ b : Fin a.val.succ.succ,
      (47+2*b.val).Prime →
      let c := 51+2*a.val
      let d := 47+2*b.val
      let v := M*41*d*c^5
      v < 10^21 → ∀ k : Fin 6, 5^k.val*v < 10^21 → ∀ x : Fin 3,
      37^x.val*(5^k.val*v) < 10^21 → ∀ y : Fin 3,
      41^y.val*(37^x.val*(5^k.val*v)) < 10^21 → lastTwo d c k.val x.val y.val := by decide +kernel
  obtain ⟨i,hi⟩ := hc.odd_of_ne_two (by omega)
  obtain ⟨j,hj⟩ := hd.odd_of_ne_two (by omega)
  have tt := tab ⟨i-25,by omega⟩
  dsimp only at tt
  rw [show 51+2*(i-25) = C by omega] at tt
  have tx := tt hc ⟨j-23,by omega⟩
  dsimp only at tx
  rw [show 47+2*(j-23) = D by omega] at tx
  let v := M*41*D*C^5
  have m₀ : D^g*(41^f*(37^e*(5^k*v))) < 10^21 := by
    rw [show A D C k e (f+1) g h * C^4 = D^g*(41^f*(37^e*(5^k*v)))*C^h by unfold A v M;ring] at mass
    exact (Nat.le_mul_of_pos_right _ (show 0 < C^h by positivity)).trans_lt mass
  have base := (Nat.le_mul_of_pos_left _ (show 0 < D^g by positivity)).trans_lt m₀
  have m₁ := (Nat.le_mul_of_pos_left _ (show 0 < 41^f by positivity)).trans_lt base
  have m₂ := (Nat.le_mul_of_pos_left _ (show 0 < 37^e by positivity)).trans_lt m₁
  have m₃ := (Nat.le_mul_of_pos_left _ (show 0 < 5^k by positivity)).trans_lt m₂
  exact tx hd m₃ ⟨k,ks⟩ m₂ ⟨e,cut (by decide) b₆⟩ m₁ ⟨f,cut (by decide) b₄⟩ base
    ⟨g,cut (by omega) b₂⟩ ⟨h,cut (by omega) b₀⟩ mass

set_option maxHeartbeats 1750000 in
private lemma finish {D C T B p q k e f g h v u i j : ℕ}
    (ht : T.Prime) (hb : B.Prime) (hp : p.Prime) (hq : q.Prime)
    (ot : Odd T) (ob : Odd B) (op : Odd p) (oq : Odd q)
    (dprime : D.Prime) (cprime : C.Prime) (dl : 47 ≤ D) (dc : D < C) (cl : 51 ≤ C) (ct₀ : C < T) (lt : 51 ≤ T) (tb : T < B) (bp : B < p) (pq : p < q)
    (size : A D C k e f g h * T^(v+1) * B^(u+1) * p^(i+1) * q^(j+1) < 10^21)
    (weird : (A D C k e f g h * T^(v+1) * B^(u+1) * p^(i+1) * q^(j+1)).Weird)
    (defic : ∀ d ∈ (A D C k e f g h * T^(v+1) * B^(u+1) * p^(i+1) * q^(j+1)).properDivisors,
      d.Deficient) : False := by
  have dpos := dprime.pos
  have cpos := cprime.pos
  have tp := ht.pos
  have bh := hb.pos
  have pp := hp.pos
  have qp := hq.pos
  let a := A D C k e f g h
  let x := a * T^(v+1) * B^(u+1) * p^(i+1)
  let w := (5^k * 37^e * 41^f * D^g * C^h) * (T^v * B^u * p^i * q^j)
  let U := w * p * q
  have wp : 0 < w := by unfold w; positivity
  have pos : 0 < x := by unfold x a A; positivity
  have fac : x*q^(j+1) = M*D*C*T*B*U := by unfold x a A M U w; ring
  change x*q^(j+1) < 10^21 at size
  rw [fac] at size
  have ws : w < 180669 := by
    have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M dl) cl) lt)
      (show 51 ≤ B by omega)) (Nat.mul_le_mul (Nat.mul_le_mul_left w (show 51 ≤ p by omega))
        (show 51 ≤ q by omega))
    have lim := low.trans_lt size
    unfold M at lim
    omega
  have front : 5^k * 37^e * 41^f * D^g * C^h < 180669 :=
    (Nat.le_mul_of_pos_right _ (show 0 < T^v * B^u * p^i * q^j by positivity)).trans_lt ws
  have rest : T^v * B^u * p^i * q^j < 180669 :=
    (Nat.le_mul_of_pos_left _ (show 0 < 5^k * 37^e * 41^f * D^g * C^h by positivity)).trans_lt ws
  have ct : a.Coprime T := copA ht dl dc ct₀ _ _ _ _ _
  have cb : (a * T^(v+1)).Coprime B := (copA hb dl dc (by omega) _ _ _ _ _).mul_left
    (((Nat.coprime_primes ht hb).mpr tb.ne).pow_left _)
  have cp : (a * T^(v+1) * B^(u+1)).Coprime p := ((copA hp dl dc (by omega) _ _ _ _ _).mul_left
    (((Nat.coprime_primes ht hp).mpr (by omega)).pow_left _)).mul_left
    (((Nat.coprime_primes hb hp).mpr bp.ne).pow_left _)
  have cq : x.Coprime q := (((copA hq dl dc (by omega) _ _ _ _ _).mul_left
    (((Nat.coprime_primes ht hq).mpr (by omega)).pow_left _)).mul_left
    (((Nat.coprime_primes hb hq).mpr (by omega)).pow_left _)).mul_left
    (((Nat.coprime_primes hp hq).mpr pq.ne).pow_left _)
  let z := T^(v+1)*B^(u+1)*p^(i+1)*q^(j+1)
  let y := ps T (v+1)*ps B (u+1)*ps p (i+1)*ps q (j+1)
  have split : sigma 1 (x*q^(j+1)) = S D C k e f g h * y := by
    rw [prod_sigma (cq.pow_right _),ps_sigma hq]
    unfold x
    rw [prod_sigma (cp.pow_right _),ps_sigma hp,prod_sigma (cb.pow_right _),ps_sigma hb,
      prod_sigma (ct.pow_right _),ps_sigma ht]
    unfold a y
    rw [sigmaA dprime cprime dl dc]
    simp only [mul_assoc]
  change (x*q^(j+1)).Weird at weird
  have cases : 12 ∣ sigma 1 (x*q^(j+1)) ∨ (2 ∣ sigma 1 (x*q^(j+1)) ∧
      sigma 1 (x*q^(j+1)) ≠ 2*(x*q^(j+1))+2 ∧ sigma 1 (x*q^(j+1)) ≠ 2*(x*q^(j+1))+22 ∧
      sigma 1 (x*q^(j+1)) ≠ 2*(x*q^(j+1))+36) := by
    have even : 2 ∣ y := even_tail lt tb bp pq ot ob op oq rest
    rw [split]
    by_cases simple : f = 0
    · left
      have first : 6 ∣ S D C k e f g h := by
        unfold S
        rw [simple]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (by decide) _) _) _
      exact Nat.mul_dvd_mul first even
    right
    have eq : x*q^(j+1) = a*z := by unfold x z; simp only [mul_assoc]
    have vp : 0 < S D C k e f g h := by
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
    have cut : T < 420 := by
      by_contra! big
      have al : M*41*47*51 ≤ a := by
        obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero simple
        rw [show a = (5^k * 37^e * 41^f * D^g * C^h) * (M*41*D*C) by unfold a A M; rw [pow_succ 41 (Nat.succ f),pow_succ 41 f]; ring]
        exact (Nat.mul_le_mul (Nat.mul_le_mul_left (M*41) dl) cl).trans (Nat.le_mul_of_pos_left _ (by positivity))
      have lim := (Nat.mul_le_mul al ((Nat.pow_le_pow_left big 4).trans tz)).trans_lt bound
      norm_num [M] at lim
    have adm : admissible z := by
      refine ⟨cop,⟨T,cut⟩,lt,tz,?_⟩
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_pow_self _ (by omega : v+1 ≠ 0)) _) _) _
    have cert : checkPair a (S D C k e f g h) := by
      obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero simple
      exact repeated_ok dprime cprime dl dc cl front ((Nat.mul_le_mul_left a zl).trans_lt bound)
    have impossible := pair_sound (Y := y) (by unfold a A; positivity) vp
      (by unfold z; positivity) bound cert adm
    exact ⟨dvd_mul_of_dvd_right even _,fun h => impossible (.inl h),
      fun h => impossible (.inr (.inl h)),fun h => impossible (.inr (.inr h))⟩
  have high := upper (j := j) hq (by omega) pos cq defic
  have odd : Odd (x*q^(j+1)) := by
    have do₁ : Odd D := dprime.odd_of_ne_two (by omega)
    have co : Odd C := cprime.odd_of_ne_two (by omega)
    unfold x a A
    repeat' first | apply Odd.mul | apply Odd.pow | assumption | decide
  rw [fac] at cases high odd weird
  have pu : p ∣ U := dvd_mul_of_dvd_left (dvd_mul_left p w) q
  have uu : 0 < U := by unfold U; positivity
  have hc := coverage dprime cprime ht hb hp dl dc cl ct₀ lt tb bp pu (Nat.le_of_dvd uu pu) size
  apply no_gap weird hc (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right M D) C) T) B) U) (by unfold M; positivity) odd cases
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

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  refine ⟨?_,?_,?_⟩
  · intro xs ys input _
    obtain ⟨hx,hy,hsize⟩ := input
    obtain _ | ⟨⟨D,z⟩,ys⟩ := ys
    · contradiction
    obtain ⟨dl,_,hd,_,hz,hy⟩ := hy
    obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz.ne'
    obtain _ | ⟨⟨C,w⟩,ys⟩ := ys
    · simp at hsize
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
    rw [List.forall₂_nil_left_iff.mp h4]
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
    simpa only [A,mul_assoc] using finish (D := D) (C := C) (k := k) (e := e) (f := f) (g := g)
        (h := h) (v := v) (u := u) (i := i) (j := j) ht hb hp hq ot ob op oq
        hd hc (by omega) (by omega) (show 51 ≤ C by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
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
    simpa only [A,mul_assoc] using finish (D := 47) (C := C) (k := k) (e := e) (f := f) (g := g)
        (h := h) (v := v) (u := u) (i := i) (j := j) ht hb hp hq ot ob op oq
        (by decide) hc (by omega) (by omega) (show 51 ≤ C by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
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
    simpa only [A,mul_assoc] using finish (D := 47) (C := 53) (k := k) (e := e) (f := f) (g := g)
        (h := h) (v := v) (u := u) (i := i) (j := j) ht hb hp hq ot ob op oq
        (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

