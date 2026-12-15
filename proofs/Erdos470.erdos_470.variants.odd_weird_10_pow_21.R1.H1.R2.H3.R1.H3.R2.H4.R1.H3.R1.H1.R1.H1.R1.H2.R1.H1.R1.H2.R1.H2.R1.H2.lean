import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Credit: @para1lel
-- The interval starts at 20. Shorter excesses are ruled out by a
-- congruence after the seventh prime power.
namespace EightFactors
open Finset ArithmeticFunction

private abbrev M : ℕ := 79833897
private abbrev Div (a d : ℕ) := d ∣ a ∧ d < a
private abbrev Base := Div M

private def Covers (P : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ t, 20 ≤ t → t ≤ b → ∃ s : Finset ℕ, (∀ d ∈ s, P d) ∧ ∑ d ∈ s, d = t

private def extend : ℕ → ℕ → List ℕ → Bool
  | _, b, [] => decide (74000000 ≤ b)
  | lo, b, x :: l => decide (lo < x ∧ x ∣ M ∧ x < M ∧ x + 19 ≤ b) && extend x (b+x) l

private lemma extend_sound (l : List ℕ) (lo b : ℕ)
    (h : Covers (fun d => Base d ∧ d ≤ lo) b) (ok : extend lo b l = true) :
    Covers (Base) 74000000 := by
  induction l generalizing lo b with
  | nil =>
    have endpt : 74000000 ≤ b := by simpa [extend] using ok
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

private def small : Finset ℕ := {1,3,9,11,13,23,27,29,31}

set_option maxHeartbeats 1200000 in
private lemma base_interval : Covers Base 74000000 := by
  have box : ∀ i : Fin 108, ∃ s ∈ small.powerset, ∑ d ∈ s, d = i.val + 20 := by decide +kernel
  have good : ∀ d ∈ small, d ∣ M ∧ d < M ∧ d ≤ 31 := by decide
  let l := [33, 39, 69, 87, 93, 99, 117, 143, 207,
    253, 261, 279, 297, 299, 319, 341, 351, 377,
    403, 429, 621, 667, 713, 759, 783, 837, 897,
    899, 957, 1023, 1131, 1209, 1287, 2001, 2139, 2277,
    2691, 2697, 2871, 3069, 3289, 3393, 3627, 3861, 4147,
    4433, 6003, 6417, 6831, 7337, 7843, 8073, 8091, 8613,
    8671, 9207, 9269, 9867, 9889, 10179, 10881, 11687, 12441,
    13299, 18009, 19251, 20677, 22011, 23529, 24273, 26013, 27807,
    29601, 29667, 35061, 37323, 39897, 62031, 66033, 70587, 78039,
    83421, 88803, 89001, 95381, 101959, 105183, 111969, 119691, 128557,
    186093, 198099, 211761, 227447, 234117, 250263, 267003, 268801, 286143,
    305877, 315549, 385671, 558279, 682341, 806403, 858429, 917631, 1157013,
    2047023, 2419209, 2575287, 2752893, 2956811, 3471039, 6141069, 7257627, 8870433,
    26611299]
  apply extend_sound l 31 127 _ (by decide +kernel)
  intro t hl hu
  obtain ⟨s,hs,he⟩ := box ⟨t-20,by omega⟩
  refine ⟨s, ?_, he.trans (Nat.sub_add_cancel hl)⟩
  intro d hd
  exact and_assoc.mpr (good d (mem_powerset.mp hs hd))

-- The quotient gives the coefficient of the new copy. The remainder,
-- buffered by 20, is still in the old interval.
private lemma add_copy {X P : ℕ → Prop} {L : ℕ} (base : Covers X L) (len : 20 ≤ L) {b r : ℕ} (hc : Covers P b) (hr : 0 < r)
    (gap : 20 + r*20 ≤ b) (dis : ∀ d, X d → ¬P (r*d)) :
    Covers (fun d => P d ∨ ∃ a, X a ∧ d = r*a) (b+r*L) := by
  intro t ht hu
  by_cases low : t ≤ b
  · obtain ⟨s,hs,h⟩ := hc t ht low
    exact ⟨s,fun d hd => .inl (hs d hd),h⟩
  let k := min ((t-20)/r) L
  have kl : 20 ≤ k := by
    apply le_min _ len
    rw [Nat.le_div_iff_mul_le hr, mul_comm]
    omega
  have ku : k ≤ L := min_le_right _ _
  have upper : r*k ≤ t-20 := by
    apply le_trans (Nat.mul_le_mul_left _ (min_le_left _ _))
    exact Nat.mul_div_le _ _
  have lower : t-r*k ≤ b := by
    unfold k
    rcases le_total ((t-20)/r) L with hm|hm
    · rw [min_eq_left hm]
      have h := Nat.lt_mul_div_succ (t-20) hr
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
    (hr : 0 < r) (gap : 20 + r*20 ≤ b) (dis : ¬r ∣ m) : Covers (Div (m*r)) (b*r) := by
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

private def G (a b c d e f : ℕ) := 3^a*11^b*13^c*23^d*29^e*31^f
private def A (a b c d e f : ℕ) := 3^(a+3)*11^(b+1)*13^(c+1)*23^(d+1)*29^(e+1)*31^(f+1)
private def S (a b c d e f : ℕ) := ps 3 (a+3)*ps 11 (b+1)*ps 13 (c+1)*ps 23 (d+1)*ps 29 (e+1)*ps 31 (f+1)

private lemma factor (a b c d e f : ℕ) : A a b c d e f = M * G a b c d e f := by
  simp only [A,G,M,pow_add]
  ring

private lemma sigmaA (a b c d e f : ℕ) : sigma 1 (A a b c d e f) = S a b c d e f := by
  have rule (x y z : ℕ) (hc : x.Coprime y) (hy : Nat.Prime y) :
      sigma 1 (x * y^z) = sigma 1 x * ps y z := by rw [prod_sigma (hc.pow_right _), ps_sigma hy]
  unfold A S
  rw [rule,rule,rule,rule,rule,ps_sigma (by decide : Nat.Prime 3)]
  all_goals first
    | decide +kernel
    | simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
      decide +kernel

private lemma away {p : ℕ} (hp : p.Prime) (pl : 81 ≤ p) (a b c d e f : ℕ) :
    (A a b c d e f).Coprime p := by
  have cop (r : ℕ) (hr : 0 < r) (lt : r < p) : r.Coprime p := by
    exact (hp.coprime_iff_not_dvd.mpr (fun h => lt.not_ge (Nat.le_of_dvd hr h))).symm
  simp only [A,Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
  repeat' first | constructor | exact cop _ (by decide) (by omega)

private lemma ratio {U V p q i j : ℕ} (ab : 2*(U*p^i*q^j) < V*ps p i*ps q j)
    {x y : ℕ} (xp : x+1 ≤ p) (yq : y+1 ≤ q) (x0 : 0 < x) (y0 : 0 < y) :
    2*U*(x*y) < V*((x+1)*(y+1)) := by
  have bound := Nat.mul_le_mul (ps_bound xp i) (ps_bound yq j)
  have hlt := Nat.mul_lt_mul_of_pos_left ab (Nat.mul_pos x0 y0)
  have hle := Nat.mul_le_mul_left V bound
  suffices (2*U*(x*y))*(p^i*q^j) < (V*((x+1)*(y+1)))*(p^i*q^j) from Nat.lt_of_mul_lt_mul_right this
  calc
    _ = (x*y)*(2*(U*p^i*q^j)) := by ring
    _ < _ := hlt
    _ = V*((x*ps p i)*(y*ps q j)) := by ring
    _ ≤ _ := hle
    _ = _ := by ring

private lemma tiny {U V Z Y : ℕ} (pos : 0 < U)
    (lo : 2*(U*Z) < V*Y) (hi : V*Y < 2*(U*Z)+20) :
    ∃ t, 0 < t ∧ t ≤ 19 / (2*U).gcd V ∧ V*Y = 2*(U*Z)+(2*U).gcd V*t := by
  have hv := dvd_mul_of_dvd_left (Nat.gcd_dvd_right (2*U) V) Y
  have hu := dvd_mul_of_dvd_left (Nat.gcd_dvd_left (2*U) V) Z
  rw [mul_assoc 2] at hu
  obtain ⟨t,et⟩ := Nat.dvd_sub hv hu
  have dp := Nat.gcd_pos_of_pos_left V (by omega : 0 < 2*U)
  refine ⟨t, Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at et; omega),
    (Nat.le_div_iff_mul_le dp).mpr ?_, by omega⟩
  rw [mul_comm]; omega

-- A modular inverse turns a small excess into a short arithmetic
-- progression containing the product Z of the last prime power.
private lemma residue {U V Z Y d t : ℕ} (k : ℕ) (hk : k*(2*U) ≡ d [MOD V])
    (he : V*Y = 2*(U*Z)+d*t) : V ∣ d*(Z+k*t) := by
  have h : k*(V*Y) ≡ d*(Z+k*t) [MOD V] := by
    rw [he,← mul_assoc 2 U Z,mul_add,mul_add d,← mul_assoc k,← mul_assoc k d,
      mul_comm k d,mul_assoc d k]
    exact (hk.mul_right Z).add_right _
  exact (h.dvd_iff dvd_rfl).mp (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

private def lastOK (U V : ℕ) : Prop :=
  let d := (2*U).gcd V
  19 < d ∨
    (let k := (Nat.gcdA (2*U) V % (↑(V/d) : ℤ)).toNat
     k*(2*U) ≡ d [MOD V] ∧
     ∀ t : Fin (19/d), d*(10^21/U) + d*(k*(t.val+1))%V < V)

private instance (U V : ℕ) : Decidable (lastOK U V) := by
  unfold lastOK
  infer_instance

private lemma last_sound {U V Z Y : ℕ} (pos : 0 < U) (zp : 0 < Z)
    (bound : U*Z < 10^21) (good : lastOK U V) (lo : 2*(U*Z) < V*Y) :
    2*(U*Z)+20 ≤ V*Y := by
  by_contra! hi
  let d := (2*U).gcd V
  have dp : 0 < d := Nat.gcd_pos_of_pos_left V (by omega : 0 < 2*U)
  obtain ⟨t,tp,tl,he⟩ := tiny pos lo hi
  rcases good with large|ok
  · have ht := (Nat.le_div_iff_mul_le dp).mp tl
    have := Nat.le_mul_of_pos_left d tp
    omega
  let k := (Nat.gcdA (2*U) V % (↑(V/d) : ℤ)).toNat
  have check := ok.2 ⟨t-1,by omega⟩
  dsimp only at check
  rw [Nat.sub_add_cancel tp] at check
  have dv := residue k ok.1 he
  change V ∣ d*(Z+k*t) at dv
  rw [mul_add] at dv
  have le : Z ≤ 10^21/U := (Nat.le_div_iff_mul_le pos).mpr ((mul_comm Z U).trans_le bound.le)
  have lt : d*Z + d*(k*t)%V < V := lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left d le) _) check
  have dm : V ∣ d*Z + d*(k*t)%V := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod_mod]
    exact Nat.dvd_iff_mod_eq_zero.mp dv
  exact lt.not_ge (Nat.le_of_dvd (by positivity) dm)

private def primes : List ℕ := [83, 89, 97, 101, 103, 107, 109, 113, 127,
    131, 137, 139, 149, 151, 157, 163, 167, 173,
    179, 181, 191, 193, 197, 199, 211, 223, 227,
    229, 233, 239, 241, 251, 257, 263, 269, 271,
    277, 281, 283, 293, 307, 311, 313, 317, 331,
    337, 347, 349, 353, 359, 367, 373, 379, 383,
    389, 397, 401, 409, 419, 421, 431, 433, 439,
    443, 449, 457, 461, 463, 467, 479, 487, 491,
    499, 503, 509, 521, 523, 541, 547, 557, 563,
    569, 571, 577, 587, 593, 599, 601, 607, 613,
    617, 619, 631, 641, 643, 647, 653, 659, 661,
    673, 677, 683, 691]

private lemma mem_primes {x : ℕ} (hp : x.Prime) (lo : 81 ≤ x) (hi : x < 700) : x ∈ primes := by
  have all : ∀ i : Fin 619, (81+i.val).Prime → 81+i.val ∈ primes := by decide +kernel
  have h := all ⟨x-81,by omega⟩
  dsimp only at h
  rw [show 81+(x-81) = x by omega] at h
  exact h hp

private def cell (U V p : ℕ) : Prop :=
  U*p*p < 10^21 → 2*U*((p-1)*(p-1)) < V*(p*p) →
  ∀ i : Fin 5, U*p^(i.val+1)*p < 10^21 →
    V*ps p (i.val+1) < 2*(U*p^(i.val+1)) → lastOK (U*p^(i.val+1)) (V*ps p (i.val+1))

private instance (U V p : ℕ) : Decidable (cell U V p) := by
  unfold cell
  infer_instance

private def rowOK (U V : ℕ) : Prop :=
  (U < M*23 → V*(81*300) ≤ 2*U*(80*299)) ∧
  (V < 2*U → 2*U*(80*80) < V*(81*81) → (2*U).gcd V ≤ 19 →
    (U*700*700 ≥ 10^21 ∨ V*(700*700) ≤ 2*U*(699*699)) ∧
    (primes.all fun p => decide (cell U V p)) = true)

private instance (U V : ℕ) : Decidable (rowOK U V) := by
  unfold rowOK
  infer_instance

set_option maxHeartbeats 4000000 in
private lemma table : ∀ b c : Fin 9, ∀ d : Fin 7, 11^b.val*13^c.val*23^d.val < 1909161347 →
    ∀ e : Fin 7, 11^b.val*13^c.val*23^d.val*29^e.val < 1909161347 →
    ∀ f : Fin 7, 11^b.val*13^c.val*23^d.val*29^e.val*31^f.val < 1909161347 →
    ∀ a : Fin 20, G a.val b.val c.val d.val e.val f.val < 1909161347 →
    rowOK (A a.val b.val c.val d.val e.val f.val) (S a.val b.val c.val d.val e.val f.val) := by
  decide +kernel

private lemma selected {a b c d e f : ℕ} (h : G a b c d e f < 1909161347) :
    rowOK (A a b c d e f) (S a b c d e f) := by
  have cap {x r n : ℕ} (xp : 0 < x) (lo : 1909161347 ≤ x^n) (sm : x^r < 1909161347) : r < n := by
    by_contra! hn
    exact sm.not_ge (lo.trans (Nat.pow_le_pow_right xp hn))
  have pp {x y : ℕ} (xl : 0 < x) (yl : 0 < y) (sm : x*y < 1909161347) :
      x < 1909161347 ∧ y < 1909161347 :=
    ⟨(Nat.le_mul_of_pos_right _ yl).trans_lt sm,(Nat.le_mul_of_pos_left _ xl).trans_lt sm⟩
  have hh := h
  unfold G at hh
  simp only [mul_assoc] at hh
  have m := (Nat.le_mul_of_pos_left _ (show 0 < 3^a by positivity)).trans_lt hh
  simp only [←mul_assoc] at m
  obtain ⟨m1,hf⟩ := pp (by positivity) (by positivity) m
  obtain ⟨m2,he⟩ := pp (by positivity) (by positivity) m1
  obtain ⟨m3,hd⟩ := pp (by positivity) (by positivity) m2
  obtain ⟨hb,hc⟩ := pp (by positivity) (by positivity) m3
  have ha := (pp (by positivity) (by positivity) hh).1
  exact table ⟨b, cap (by decide) (by decide) hb⟩ ⟨c,cap (by decide) (by decide) hc⟩
    ⟨d,cap (by decide) (by decide) hd⟩ m2 ⟨e,cap (by decide) (by decide) he⟩ m1
    ⟨f,cap (by decide) (by decide) hf⟩ m ⟨a,cap (by decide) (by decide) ha⟩ h

-- Cross the threshold 1840 with the smallest possible divisor. Removing
-- any prime factor takes it back below that threshold.
private lemma reach {p w : ℕ} (pp : 0 < p) (hi : p ≤ 3540000)
    (smooth : p < 1840 → ∀ r : ℕ, r.Prime → r ∣ w → r ≤ 1840)
    (large : 1840 ≤ p*w) : ∃ d, d ∣ w ∧ 1840 ≤ p*d ∧ p*d ≤ 3540000 := by
  by_cases hp : 1840 ≤ p
  · exact ⟨1,one_dvd _,by simpa using hp,by simpa using hi⟩
  have ex : ∃ d : ℕ, d ∣ w ∧ 1840 ≤ p*d := ⟨w,dvd_refl _,large⟩
  let d := Nat.find ex
  have spec : d ∣ w ∧ 1840 ≤ p*d := Nat.find_spec ex
  refine ⟨d,spec.1,spec.2,?_⟩
  have d0 : 0 < d := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at spec; omega)
  have d1 : d ≠ 1 := by intro h; rw [h,mul_one] at spec; omega
  have prime := Nat.minFac_prime d1
  have dl := Nat.minFac_dvd d
  have sm := smooth (by omega) d.minFac prime (dl.trans spec.1)
  obtain ⟨r,eq⟩ := dl
  have rp : 0 < r := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at eq; omega)
  have rd : r ∣ d := ⟨d.minFac,eq.trans (Nat.mul_comm _ _)⟩
  have less : r < d := by rw [eq]; exact lt_mul_of_one_lt_left rp prime.one_lt
  have low : p*r < 1840 := by
    by_contra! h
    exact less.not_ge (Nat.find_min' ex ⟨rd.trans spec.1,h⟩)
  rw [eq,mul_left_comm]
  exact (Nat.mul_le_mul sm low.le).trans (by decide)

private lemma support {R U : ℕ} (rp : 0 < R) (up : 0 < U) (hi : R ≤ 3540000)
    (step : 1840 ≤ R ∨ U < 1840) (nr : ¬R ∣ M) (nu : ¬U ∣ M*R)
    (size : M*R*U < 10^21) : Covers (Div (M*R*U)) (74000000*R*U) := by
  have small : U ≤ 3700000*R-1 := by
    rcases step with l|l
    · have bound := (Nat.mul_le_mul_right U (Nat.mul_le_mul_left M l)).trans_lt size
      unfold M at bound
      omega
    · omega
  exact boost (boost base_interval rp (by omega) nr) up (by omega) nu

private lemma no_base {r : ℕ} (hr : r.Prime) (rl : 81 ≤ r) : ¬r ∣ M := by
  have step (a : ℕ) (ha : 0 < a) (le : a ≤ 31) : r.Coprime a :=
    hr.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd ha h; omega)
  apply hr.coprime_iff_not_dvd.mp
  change r.Coprime (3*3*3*11*13*23*29*31)
  simp only [Nat.coprime_mul_iff_right]
  repeat' first | constructor | exact step _ (by decide) (by decide)

-- The complementary divisors represent n after removing the excess.
-- Source: submitted/f865a9ce5e76bcb0f4ba.lean (via LTS Wiki)
private lemma done_of_split {R U : ℕ} (hi : R ≤ 3540000)
    (step : 1840 ≤ R ∨ U < 1840) (nr : ¬R ∣ M) (nu : ¬U ∣ M*R)
    (size : M*R*U < 10^21) (weird : (M*R*U).Weird)
    (lb : 2*(M*R*U)+20 ≤ sigma 1 (M*R*U))
    (ub : sigma 1 (M*R*U) ≤ 2*(M*R*U)+(M*R*U)/24) : False := by
  have ab := Nat.abundant_iff_sum_divisors.mp weird.1
  have nn : 0 < M*R*U := Nat.pos_of_ne_zero (by intro h; rw [h] at ab; simp at ab)
  have up : 0 < U := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at nn; omega)
  have rp : 0 < R := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero,zero_mul] at nn; omega)
  have hc := support rp up hi step nr nu size
  rw [sigma_one_apply] at lb ub
  let n := M*R*U
  have high : (M*R*U)/24 ≤ 74000000*R*U := by
    unfold M
    simp only [mul_assoc]
    omega
  obtain ⟨s,hs,he⟩ := hc ((∑ d ∈ n.divisors, d) - 2*n) (by unfold n; omega) (by unfold n; omega)
  have subset : s ⊆ n.properDivisors := fun d hd => Nat.mem_properDivisors.mpr (hs d hd)
  refine weird.2 ⟨nn,n.properDivisors \ s,sdiff_subset,?_⟩
  have sub := sum_sdiff (f := fun d : ℕ => d) subset
  have tot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  change 2*n < ∑ d ∈ n.divisors, d at ab
  change ∑ d ∈ n.properDivisors \ s, d = n
  omega

private lemma coverage {n p q i j a b c d e f : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pl : 81 ≤ p) (pq : p < q) (gap : p*G a b c d e f < 1840 → q < 300)
    (fac : n = A a b c d e f*p^(i+1)*q^(j+1))
    (size : n < 10^21) (weird : n.Weird) (lb : 2*n+20 ≤ sigma 1 n)
    (ub : sigma 1 n ≤ 2*n+n/24) : False := by
  have done {R U : ℕ} (eq : n = M*R*U) (hi : R ≤ 3540000)
      (step : 1840 ≤ R ∨ U < 1840) (nr : ¬R ∣ M) (nu : ¬U ∣ M*R) : False := by
    rw [eq] at size weird lb ub
    exact done_of_split hi step nr nu size weird lb ub
  let w := G a b c d e f * p^i
  let x := p*w
  have de : n = M*x*q^(j+1) := by rw [fac,factor]; unfold x w; ring
  have pc : ¬p ∣ M := no_base hp pl
  have qc : ¬q ∣ M := no_base hq (by omega)
  have pqc : p.Coprime q := (Nat.coprime_primes hp hq).mpr pq.ne
  have np : ¬p ∣ q := hp.coprime_iff_not_dvd.mp pqc
  have pX : p ∣ x := dvd_mul_right _ _
  have qX : ¬q ∣ M*x := by
    apply hq.coprime_iff_not_dvd.mp
    rw [show M*x = A a b c d e f*p^(i+1) by rw [factor]; unfold x w; ring]
    exact ((away hq (by omega) a b c d e f).mul_left (pqc.pow_left _)).symm
  have qp := hq.pos
  have pp := hp.pos
  have wp : 0 < w := by unfold w G; positivity
  have P : p ≤ 3540000 := by
    have low := Nat.mul_le_mul (Nat.mul_le_mul_left M (Nat.le_of_dvd (Nat.mul_pos pp wp) pX))
      (pq.le.trans (Nat.le_self_pow (by omega : j+1 ≠ 0) q))
    rw [←de] at low
    by_contra! h
    have bad := (Nat.mul_le_mul (Nat.mul_le_mul_left M h.le) h.le).trans_lt (low.trans_lt size)
    norm_num [M] at bad
  by_cases big : 1840 ≤ x
  · have smooth : p < 1840 → ∀ r : ℕ, r.Prime → r ∣ w → r ≤ 1840 := by
      intro small r prime dv
      by_contra! large
      have cop : r.Coprime (M*x) := by
        rw [show M*x = A a b c d e f*p^(i+1) by rw [factor]; unfold x w; ring]
        have other := prime.coprime_iff_not_dvd.mpr (fun h => large.not_ge ((Nat.le_of_dvd pp h).trans small.le))
        exact ((away prime (by omega) a b c d e f).mul_left (other.symm.pow_left _)).symm
      exact prime.coprime_iff_not_dvd.mp cop (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right dv p) M)
    obtain ⟨r,hr,lr,ur⟩ := reach pp P smooth big
    obtain ⟨s,hs⟩ := hr
    have re : x = p*r*s := by unfold x; rw [hs,mul_assoc]
    apply done (R := p*r) (U := s*q^(j+1)) (by rw [de,re]; ring) ur (.inl lr)
    · exact fun h => pc ((dvd_mul_right p r).trans h)
    · intro h
      have qq := (dvd_mul_of_dvd_right (dvd_pow_self q (Nat.succ_ne_zero j)) s).trans h
      rw [re,←mul_assoc] at qX
      exact qX (dvd_mul_of_dvd_left qq s)
  by_cases small : q^(j+1) < 1840
  · exact done de (by omega) (.inr small) (fun h => pc (pX.trans h))
      (fun h => qX ((dvd_pow_self q (Nat.succ_ne_zero j)).trans h))
  have ql : q < 300 := gap (by
    have aux : p*G a b c d e f ≤ x := Nat.mul_le_mul_left p (Nat.le_mul_of_pos_right _ (by positivity))
    omega)
  have smooth : q < 1840 → ∀ r : ℕ, r.Prime → r ∣ q^j → r ≤ 1840 := by
    intro _ r prime div
    exact (Nat.le_of_dvd qp (prime.dvd_of_dvd_pow div)).trans (by omega)
  obtain ⟨r,hr,lr,ur⟩ := reach qp (by omega) smooth (by rw [←pow_succ']; omega)
  obtain ⟨s,hs⟩ := hr
  apply done (R := q*r) (U := x*s) (by rw [de,pow_succ',hs];ring) ur (.inl lr)
  · exact fun h => qc ((dvd_mul_right q r).trans h)
  · intro h
    have pd := (dvd_mul_of_dvd_left pX s).trans h
    have dv := (hp.dvd_mul.mp pd).resolve_left pc
    exact np (hp.dvd_of_dvd_pow (show p ∣ q^(j+1) by
      rw [pow_succ',hs,←mul_assoc]; exact dvd_mul_of_dvd_left dv _))

set_option maxHeartbeats 2000000 in
private lemma finish {p q i j a b c d e f : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pl : 81 ≤ p) (pq : p < q) (size : A a b c d e f*p^(i+1)*q^(j+1) < 10^21)
    (weird : (A a b c d e f*p^(i+1)*q^(j+1)).Weird)
    (defic : ∀ x ∈ (A a b c d e f*p^(i+1)*q^(j+1)).properDivisors, x.Deficient) : False := by
  let U := A a b c d e f
  let V := S a b c d e f
  let P := p^(i+1)
  let Q := q^(j+1)
  have qp := hq.pos
  have pp := hp.pos
  have up : 0 < U := by unfold U A; positivity
  have gp : 0 < G a b c d e f := by unfold G; positivity
  have lp : p ≤ P := Nat.le_self_pow (by omega) _
  have lq : q ≤ Q := Nat.le_self_pow (by omega) _
  have co : (U*P).Coprime q := (away hq (by omega) a b c d e f).mul_left
    (((Nat.coprime_primes hp hq).mpr pq.ne).pow_left _)
  have ueq : sigma 1 U = V := sigmaA a b c d e f
  have peq : sigma 1 (U*P) = V*ps p (i+1) := by
    rw [prod_sigma ((away hp pl a b c d e f).pow_right _),ueq,ps_sigma hp]
  have eq : sigma 1 (U*P*Q) = V*ps p (i+1)*ps q (j+1) := by
    rw [prod_sigma (co.pow_right _),peq,ps_sigma hq]
  have ab := Nat.abundant_iff_sum_divisors.mp weird.1
  rw [←sigma_one_apply,eq] at ab
  have w := weak defic (dvd_mul_right (U*P) Q) (lt_mul_of_one_lt_right (by positivity) (by omega))
  have w0 := weak defic (dvd_mul_of_dvd_left (dvd_mul_right U P) Q)
    ((lt_mul_of_one_lt_right up (show 1 < P by omega)).trans_le (Nat.le_mul_of_pos_right _ (by omega : 0 < Q)))
  rw [peq] at w
  rw [ueq] at w0
  have m : U*p*p < 10^21 := (Nat.mul_le_mul (Nat.mul_le_mul_left U lp) (pq.le.trans lq)).trans_lt size
  have g : G a b c d e f < 1909161347 := by
    have low := (Nat.mul_le_mul (Nat.mul_le_mul_left U pl) pl).trans_lt m
    unfold U at low
    rw [factor] at low
    unfold M at low
    omega
  have row := selected g
  have gap : p*G a b c d e f < 1840 → q < 300 := by
    intro sm
    by_contra! big
    have lim := (Nat.mul_le_mul_right (G a b c d e f) pl).trans_lt sm
    have ug : A a b c d e f < M*23 := by rw [factor]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
    exact (row.1 ug).not_gt (ratio ab pl big (by decide) (by decide))
  apply coverage hp hq pl pq gap rfl size weird
  · rw [eq]
    by_contra! hi
    have gd : (2*U).gcd V ≤ 19 := by
      have ds := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_right (2*U) V) (ps p (i+1))) (ps q (j+1))
      have dn := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left (2*U) V) P) Q
      rw [mul_assoc 2 U, mul_assoc 2] at dn
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt ab) (Nat.dvd_sub ds dn)
      omega
    have cert := row.2 w0 (ratio ab pl (show 81 ≤ q by omega) (by decide) (by decide)) gd
    have ph : p < 700 := by
      by_contra! ge
      rcases cert.1 with l|l
      · exact l.not_gt ((Nat.mul_le_mul (Nat.mul_le_mul_left U ge) ge).trans_lt m)
      · exact l.not_gt (ratio ab ge (show 700 ≤ q by omega) (by decide) (by decide))
    have ok := cert.2
    rw [List.all_eq_true] at ok
    have cellp := of_decide_eq_true (ok p (mem_primes hp pl ph))
    have test := cellp m (by
      have r := ratio ab (show p-1+1 ≤ p by omega) (show p-1+1 ≤ q by omega) (by omega) (by omega)
      rwa [Nat.sub_add_cancel pp] at r)
    have il : i < 5 := by
      by_contra! ib
      have fg : M ≤ U := by unfold U; rw [factor]; exact Nat.le_mul_of_pos_right _ gp
      have high := (Nat.mul_le_mul (Nat.mul_le_mul fg (show 81^6 ≤ P by unfold P; gcongr;omega))
        (pl.trans (pq.le.trans lq))).trans_lt size
      norm_num [M] at high
    have good := test ⟨i,il⟩ ((Nat.mul_le_mul_left (U*P) (pq.le.trans lq)).trans_lt size) w
    exact hi.not_ge (last_sound (by positivity) (by positivity) size good ab)
  · rw [eq]
    have bound := Nat.mul_le_mul w.le (ps_bound (k := 80) (p := q) (by omega) (j+1))
    have cut : 80*(V*ps p (i+1)*ps q (j+1)) ≤ 162*(U*P*Q) := by unfold Q; linarith only [bound]
    unfold U P Q at cut
    omega

private abbrev Fit (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private lemma flexible {r m : ℕ} {s xs} (h : List.Forall₂ Fit ((r,m,false) :: s) xs) :
    ∃ k ys, List.Forall₂ Fit s ys ∧ xs = (r,k+m)::ys := by
  obtain ⟨⟨a,b⟩,ys,hx,hy,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hb : m ≤ b := hx.2.2.1
  exact ⟨b-m,ys,hy,by rw [show r = a from hx.2.1,Nat.sub_add_cancel hb]⟩

end EightFactors
open EightFactors

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro xs ys input _
  obtain ⟨hx,hy,hsize⟩ := input
  obtain ⟨⟨p,r⟩,⟨q,s⟩,rfl⟩ := List.length_eq_two.mp hsize
  obtain ⟨lp,_,hp,_,hr,lq,_,hq,_,hs,_⟩ := hy
  obtain ⟨a,_,h1,rfl⟩ := flexible hx
  obtain ⟨b,_,h2,rfl⟩ := flexible h1
  obtain ⟨c,_,h3,rfl⟩ := flexible h2
  obtain ⟨d,_,h4,rfl⟩ := flexible h3
  obtain ⟨e,_,h5,rfl⟩ := flexible h4
  obtain ⟨f,_,h6,rfl⟩ := flexible h5
  rw [List.forall₂_nil_left_iff.mp h6]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  change p+2 ≤ q at lq
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  simpa only [A,mul_assoc] using finish (a := a) (b := b) (c := c) (d := d) (e := e) (f := f)
    (i := i) (j := j) hp hq lp (by omega)

