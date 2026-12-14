import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1
-- Credit: @para1lel
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3, 1, true), (5, 1, true), (17, 1, false), (19, 1, false), (23, 1, false), (31, 1, false)] 33 4 (10 ^ 21)

-- First bound both free primes with the geometric-series estimate.
-- Scaled divisor intervals and modular obstruction certificates then
-- exclude all positive excesses, including the ones below 31.
namespace Core31
open Finset

private abbrev Valid (T B : ℕ) := Nat.Prime B ∧ 37 ≤ B ∧ T < B
private abbrev Choice (T : ℕ) := Nat.Prime T ∧ 37 ≤ T
private abbrev M (T B : ℕ) := 3454485 * T * B
variable {T B : ℕ}

private abbrev Base (a : ℕ) := a ∣ 3454485 ∧ a < 3454485

private def Covers (P : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ t, 31 ≤ t → t ≤ b → ∃ s : Finset ℕ, (∀ d ∈ s, P d) ∧ ∑ d ∈ s, d = t

private def extend : ℕ → ℕ → List ℕ → Bool
  | _, b, [] => decide (3000000 ≤ b)
  | lo, b, x :: l => decide (lo < x ∧ x ∣ 3454485 ∧ x < 3454485 ∧ x + 30 ≤ b) && extend x (b+x) l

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

private def small : Finset ℕ := {1,3,5,15,17,19,23,31}

private lemma base_interval : Covers (Base) 3000000 := by
  have box : ∀ i : Fin 53, ∃ s ∈ small.powerset, ∑ d ∈ s, d = i.val + 31 := by decide +kernel
  have good : ∀ d ∈ small, d ∣ 3454485 ∧ d < 3454485 ∧ d ≤ 31 := by decide
  let l := [51, 95, 155, 345, 589, 1173, 2185, 3565, 7905, 13547, 22287, 37145, 40641, 50065, 60605, 67735, 111435, 150195, 181815, 203205, 230299, 690897, 1151495]
  apply extend_sound l 31 83 _ (by decide +kernel)
  intro t hl hu
  obtain ⟨s,hs,he⟩ := box ⟨t-31,by omega⟩
  refine ⟨s, ?_, he.trans (Nat.sub_add_cancel hl)⟩
  intro d hd
  exact and_assoc.mpr (good d (mem_powerset.mp hs hd))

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

private abbrev Div (m a : ℕ) := a ∣ m ∧ a < m

private lemma prime_copy {m r b c : ℕ} (base : Covers (Div m) b)
    (hr : 0 < r) (nr : ¬r ∣ m) (gap : 31 + r*31 ≤ b) (le : c ≤ b+r*b) :
    Covers (Div (m*r)) c := by
  have dis : ∀ d, Div m d → ¬Div m (r*d) := by
    intro d _ h
    exact nr (dvd_trans (dvd_mul_right _ _) h.1)
  have full := add_copy base (by omega) base hr gap dis
  intro t ht hu
  obtain ⟨s,hs,he⟩ := full t ht (hu.trans le)
  refine ⟨s,?_,he⟩
  intro d hd
  rcases hs d hd with h|⟨a,ha,rfl⟩
  · exact ⟨dvd_mul_of_dvd_left h.1 _,h.2.trans_le (Nat.le_mul_of_pos_right _ hr)⟩
  · rw [mul_comm r]
    exact ⟨Nat.mul_dvd_mul ha.1 (dvd_refl r),Nat.mul_lt_mul_of_pos_right ha.2 hr⟩

private lemma initial (ch : Choice T) (hb : Valid T B) (lt : B < 789) :
    Covers (Div (M T B)) (3000000*T*B) := by
  have bp := hb.2
  have tp := ch.2
  have nt : T.Coprime 3454485 := by
    have cop (r : ℕ) (hr : 0 < r) (le : r < T) : T.Coprime r :=
      ch.1.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; omega)
    rw [show 3454485 = 3*5*17*19*23*31 by decide]
    simp only [Nat.coprime_mul_iff_right]
    repeat' first | constructor | exact cop _ (by omega) (by omega)
  have small : Covers (Div (3454485*T)) (3000000*T) :=
    prime_copy (m := 3454485) base_interval ch.1.pos
      (ch.1.coprime_iff_not_dvd.mp nt) (by omega) (by rw [mul_comm T]; omega)
  have cop (r : ℕ) (hr : 0 < r) (le : r < B) : B.Coprime r :=
    hb.1.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; omega)
  have no : B.Coprime (3454485*T) := by
    rw [show 3454485 = 3*5*17*19*23*31 by decide]
    simp only [Nat.coprime_mul_iff_right]
    repeat' first | constructor | exact cop _ (by omega) (by omega)
  exact prime_copy small hb.1.pos (hb.1.coprime_iff_not_dvd.mp no) (by omega)
    (by rw [mul_comm B]; omega)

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

private def A (T B u e f g v h : ℕ) :=
  3^1 * 5^1 * 17^(u+1)*19^(e+1) * 23^(f+1) * 31^(g+1) * T^(v+1) * B^(h+1)

private def S (T B u e f g v h : ℕ) :=
  4 * 6 * ps 17 (u+1) * ps 19 (e+1) * ps 23 (f+1) * ps 31 (g+1) * ps T (v+1) * ps B (h+1)

private lemma factored (T B u e f g v h : ℕ) :
    A T B u e f g v h = M T B * (17^u * 19^e * 23^f * 31^g * T^v * B^h) := by
  unfold A M
  ring

private lemma prod_sigma {a b : ℕ} (hc : a.Coprime b) : sigma 1 (a*b) = sigma 1 a * sigma 1 b :=
  isMultiplicative_sigma.map_mul_of_coprime hc

set_option maxHeartbeats 1000000 in
private lemma sigA (ch : Choice T) (hb : Valid T B) (u e f g v h : ℕ) :
    sigma 1 (A T B u e f g v h) = S T B u e f g v h := by
  unfold A S
  have rule (x y z : ℕ) (hc : x.Coprime y) (hy : Nat.Prime y) :
      sigma 1 (x * y^z) = sigma 1 x * ps y z := by rw [prod_sigma (hc.pow_right _), ps_sigma hy]
  have cop : (3^1*5^1*17^(u+1)*19^(e+1)*23^(f+1)*31^(g+1)*T^(v+1)).Coprime B := by
    have tp := ch.2
    have tb := hb.2
    have cop (x : ℕ) (hr : 0 < x) (le : x < B) : x.Coprime B :=
      (hb.1.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; have := hb.2; omega)).symm
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _),pow_one]
    repeat' first | constructor | exact cop _ (by omega) (by omega)
  have tc : (3^1*5^1*17^(u+1)*19^(e+1)*23^(f+1)*31^(g+1)).Coprime T := by
    have tp := ch.2
    have step (r : ℕ) (hr : 0 < r) (le : r < T) : r.Coprime T :=
      (ch.1.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; omega)).symm
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _),pow_one]
    repeat' first | constructor | exact step _ (by omega) (by omega)
  rw [rule _ _ _ cop hb.1,rule _ _ _ tc ch.1,rule,rule,rule,rule,rule,ps_sigma (by decide : Nat.Prime 3)]
  all_goals first | rfl | decide +kernel | (simp only [Nat.coprime_mul_iff_left,
    Nat.coprime_pow_left_iff (Nat.succ_pos _), pow_one]; decide +kernel)

private lemma tail_coprime (tp : 0 < T) (hB : Valid T B) {p : ℕ} (hp : Nat.Prime p) (h : B < p)
    (u e f g v i : ℕ) : p.Coprime (A T B u e f g v i) := by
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

-- The prefix gcd d divides the excess. Check every positive
-- multiplier up to 30/d, including repeated powers in the prefix.
private lemma tiny {U V Z Y : ℕ} (pos : 0 < U)
    (lo : 2*(U*Z) < V*Y) (hi : V*Y < 2*(U*Z)+31) :
    ∃ t, 0 < t ∧ t ≤ 30 / (2*U).gcd V ∧ V*Y = 2*(U*Z)+(2*U).gcd V*t := by
  have hv := dvd_mul_of_dvd_left (Nat.gcd_dvd_right (2*U) V) Y
  have hu := dvd_mul_of_dvd_left (Nat.gcd_dvd_left (2*U) V) Z
  rw [mul_assoc 2] at hu
  obtain ⟨t,et⟩ := Nat.dvd_sub hv hu
  have dp := Nat.gcd_pos_of_pos_left V (by omega : 0 < 2*U)
  refine ⟨t, Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at et; omega),
    (Nat.le_div_iff_mul_le dp).mpr ?_, by omega⟩
  rw [mul_comm]; omega

-- A modular inverse turns a small excess into a short arithmetic
-- progression containing the product Z of the two largest prime powers.
private lemma residue {U V Z Y d t : ℕ} (k : ℕ) (hk : k*(2*U) ≡ d [MOD V])
    (he : V*Y = 2*(U*Z)+d*t) : V ∣ d*(Z+k*t) := by
  have h : k*(V*Y) ≡ d*(Z+k*t) [MOD V] := by
    rw [he,← mul_assoc 2 U Z,mul_add,mul_add d,← mul_assoc k,← mul_assoc k d,
      mul_comm k d,mul_assoc d k]
    exact (hk.mul_right Z).add_right _
  exact (h.dvd_iff dvd_rfl).mp (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

-- The last copy needs an interval of length at least 31 R. Primitive
-- deficiency of the nine-prime divisor forces 31 R < 2 p L where L
-- is the length supplied by the first eight primes. Both p and q
-- contribute a separate copy of that entire interval.
private abbrev V₀ (T B : ℕ) := 6635520*(T+1)*(B+1)
private abbrev L (T B : ℕ) := 3000000*T*B
private def gapEst (T B : ℕ) : Prop :=
  31*10^21*(2*M T B-V₀ T B) ≤ 2*L T B*M T B*V₀ T B
private instance (T B : ℕ) : Decidable (gapEst T B) := by unfold gapEst; infer_instance

set_option maxHeartbeats 4500000 in
private lemma gapAll : ∀ t : Fin 46, ∀ b : Fin 376,
    gapEst (37+2*t.val) (37+2*b.val) := by decide +kernel

private lemma gap_bound (ch : Choice T) (hb : Valid T B) (small : T < 129) (lt : B < 789)
    {p R : ℕ} (bound : M T B*R < 10^21)
    (hd : V₀ T B*(p+1) < 2*(M T B*p)) : 31*R ≤ 2*L T B*p := by
  have t := ch.2
  have b := hb.2.1
  obtain ⟨i,hi⟩ := ch.1.odd_of_ne_two (by omega)
  obtain ⟨j,hj⟩ := hb.1.odd_of_ne_two (by omega)
  have chk := gapAll ⟨i-18,by omega⟩ ⟨j-18,by omega⟩
  change gapEst (37+2*(i-18)) (37+2*(j-18)) at chk
  rw [show 37+2*(i-18) = T by omega,show 37+2*(j-18) = B by omega] at chk
  unfold gapEst at chk
  have lo : V₀ T B < (2*M T B - V₀ T B)*p := by
    rw [Nat.mul_sub_right_distrib,Nat.lt_sub_iff_add_lt,add_comm]
    rw [mul_add,mul_one,←mul_assoc] at hd
    exact hd
  have pos : 0 < 2*M T B - V₀ T B := by
    by_contra! le
    rw [show 2*M T B - V₀ T B = 0 by omega,zero_mul] at lo
    omega
  have g := Nat.mul_le_mul_left (2*L T B*M T B) lo.le
  have sm := Nat.mul_le_mul (Nat.mul_le_mul_left 31 bound.le) (le_refl (2*M T B - V₀ T B))
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0 < M T B by unfold M; positivity) pos)
  refine le_trans (b := 31*(M T B*R)*(2*M T B - V₀ T B)) (by apply le_of_eq; ring) ?_
  exact ((sm.trans chk).trans g).trans (by apply le_of_eq; ring)

-- Source: submitted/f865a9ce5e76bcb0f4ba.lean (via LTS Wiki)
-- We use the excess-subset criterion in the form of the complementary sum.
private lemma no_gap (ch : Choice T) (hb : Valid T B) (small : T < 129) (lt : B < 789) {p q R : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (pm : ¬p ∣ (M T B)) (qm : ¬q ∣ (M T B)) (pq : p < q) (pr : p ∣ R) (qr : q ∣ R)
    (defic : ∀ x ∈ ((M T B)*R).properDivisors, x.Deficient)
    (pl : 37 ≤ p) (bound : (M T B)*R < 10^21) (weird : ((M T B)*R).Weird)
    (lb : 2*((M T B)*R)+31 ≤ ArithmeticFunction.sigma 1 ((M T B)*R))
    (ub : ArithmeticFunction.sigma 1 ((M T B)*R) ≤ 2*((M T B)*R)+R*(3000000*T*B)) : False := by
  have tp := ch.2
  have rn : 0 < R := by
    by_contra! h
    have hz : R = 0 := by omega
    simp [hz, Nat.Weird, Nat.Abundant] at weird
  have endpt : R ≤ 212000000000 := by
    have := (Nat.mul_le_mul_right R (Nat.mul_le_mul (Nat.mul_le_mul_left 3454485 tp) hb.2.1)).trans_lt bound
    omega
  have pqr := (Nat.coprime_primes hp hq |>.mpr pq.ne).mul_dvd_of_dvd_of_dvd pr qr
  have prod := Nat.le_of_dvd rn pqr
  have psize : p < 1000000 := by
    by_contra! high
    have := (Nat.mul_le_mul high (high.trans pq.le)).trans prod
    omega
  have wide := Nat.mul_le_mul (Nat.mul_le_mul_left 3000000 tp) hb.2.1
  have d1 : ∀ d, Div (M T B) d → ¬ Div (M T B) (p*d) :=
    fun d _ h => pm (dvd_trans (dvd_mul_right p d) h.1)
  have first := add_copy (initial ch hb lt) (by omega) (initial ch hb lt) hp.pos (by omega) d1
  have hd : V₀ T B*(p+1) < 2*(M T B*p) := by
    have pos : 0 < M T B := by have := hb.1.pos; unfold M; positivity
    have dp := weak defic (Nat.mul_dvd_mul_left (M T B) pr)
      (Nat.mul_lt_mul_of_pos_left ((lt_mul_of_one_lt_right hp.pos hq.one_lt).trans_le prod) pos)
    have sm : sigma 1 (M T B) = V₀ T B := by
      have z := sigA ch hb 0 0 0 0 0 0
      norm_num [A,S,ps,show (3:ℕ)*5*17*19*23*31 = 3454485 by decide] at z
      unfold M V₀
      simpa only [add_comm, mul_comm, mul_left_comm, mul_assoc] using z
    have sp : sigma 1 p = p+1 := by simpa [ps,add_comm] using ps_sigma hp 1
    rw [prod_sigma (hp.coprime_iff_not_dvd.mpr pm).symm,sm,sp] at dp
    exact dp
  have gl := gap_bound ch hb small lt bound hd
  unfold L at gl
  have qlim : q ≤ 3000000*T*B := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    have l₁ := Nat.mul_le_mul_left 31 prod
    linarith only [l₁,gl,Nat.zero_le R]
  have d2 : ∀ d, Div (M T B) d → ¬(Div (M T B) (q*d) ∨ ∃ a, Div (M T B) a ∧ q*d = p*a) := by
    intro d _ h
    have hqd : q ∣ q*d := dvd_mul_right _ _
    rcases h with hm|⟨a,ha,he⟩
    · exact qm (dvd_trans hqd hm.1)
    rw [he] at hqd
    rcases hq.dvd_mul.mp hqd with hqp|hqa
    · exact (not_le.mpr pq) (Nat.le_of_dvd hp.pos hqp)
    · exact qm (dvd_trans hqa ha.1)
  have second := add_copy (initial ch hb lt) (by omega) first hq.pos
    (by have := Nat.mul_le_mul_right (3000000*T*B) pl; omega) d2
  have d3 : ∀ d, Div (M T B) d → ¬((Div (M T B) (R*d) ∨ ∃ a, Div (M T B) a ∧ R*d = p*a) ∨
      ∃ a, Div (M T B) a ∧ R*d = q*a) := by
    intro d _ h
    have hqd : q ∣ R*d := dvd_mul_of_dvd_left qr d
    rcases h with (hm|⟨a,ha,he⟩)|⟨a,ha,he⟩
    · exact qm (dvd_trans hqd hm.1)
    · rw [he] at hqd
      exact qm (dvd_trans (hq.dvd_mul.mp hqd |>.resolve_left
        (fun h => (not_le.mpr pq) (Nat.le_of_dvd hp.pos h))) ha.1)
    · have hpd : p ∣ R*d := dvd_mul_of_dvd_left pr d
      rw [he] at hpd
      exact pm (dvd_trans (hp.dvd_mul.mp hpd |>.resolve_left
        (hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp hq).mpr pq.ne))) ha.1)
  have both := add_copy (initial ch hb lt) (by omega) second rn (by
    have := Nat.mul_le_mul_right (3000000*T*B) pq.le
    rw [mul_assoc 2,mul_comm _ p] at gl
    omega) d3
  rw [ArithmeticFunction.sigma_one_apply] at lb ub
  obtain ⟨s,hs,he⟩ := both ((∑ d ∈ ((M T B)*R).divisors, d) - 2*((M T B)*R)) (by omega) (by omega)
  have subset : s ⊆ ((M T B)*R).properDivisors := by
    intro d hd
    obtain ⟨a,r,ha,hr,eq⟩ : ∃ a r : ℕ, Div (M T B) a ∧ r ∣ R ∧ d = r*a := by
      rcases hs d hd with ((hg|⟨a,ha,hh⟩)|⟨a,ha,hh⟩)|⟨a,ha,hh⟩
      · exact ⟨d,1,hg,one_dvd _,(one_mul _).symm⟩
      · exact ⟨a,p,ha,pr,hh⟩
      · exact ⟨a,q,ha,qr,hh⟩
      · exact ⟨a,R,ha,dvd_refl _,hh⟩
    rw [Nat.mem_properDivisors,eq,mul_comm r]
    exact ⟨Nat.mul_dvd_mul ha.1 hr, (Nat.mul_le_mul_left _ (Nat.le_of_dvd rn hr)).trans_lt
      (Nat.mul_lt_mul_of_pos_right ha.2 rn)⟩
  refine weird.2 ⟨by have := hb.1.pos; unfold M; positivity,
    ((M T B)*R).properDivisors \ s, sdiff_subset, ?_⟩
  have sub := sum_sdiff (f := fun d : ℕ => d) subset
  have tot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := (M T B)*R)
  omega

private abbrev wheel : ℕ := 3*5*7*11*13*17*19*23*29*31

private lemma wheel_cop {x : ℕ} (hp : Nat.Prime x) (low : 37 ≤ x) : x.Coprime wheel := by
  have step (r : ℕ) (hr : 0 < r) (le : r ≤ 31) : x.Coprime r :=
    hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hr hd; omega)
  unfold wheel
  simp only [Nat.coprime_mul_iff_right]
  repeat' first | constructor | exact step _ (by decide) (by decide)

-- If Z is the product of the final prime powers and Y their divisor
-- sum, the smaller prime p is between Z/(Y-Z) and 2Z/(Y-Z)+2.
-- After stripping p^e, the residual pair z,y satisfies y-1 = q*(y-z).
-- Scan the odd integers directly; the divisibility tests avoid computing
-- the residual quotient until a possible factor has survived.
private def strip (Z Y r : ℕ) : Prop :=
  ∀ k : Fin 7,
    let P := r^(k.val+1)
    let S := ps r (k.val+1)
    P ∣ Z → S ∣ Y → ¬ (Y/S-Z/P) ∣ (Y/S-1)

private instance (Z Y r : ℕ) : Decidable (strip Z Y r) := by unfold strip; infer_instance

private def sieve (Z Y base : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 =>
    let r := 2*(base+n)+1
    if Z % r == 0 then decide (strip Z Y r) && sieve Z Y base n
    else sieve Z Y base n

private lemma sieve_sound {Z Y base n k : ℕ} (checked : sieve Z Y base n = true)
    (lo : base ≤ k) (hi : k < base+n) (div : 2*k+1 ∣ Z) : strip Z Y (2*k+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sieve] at checked
    by_cases eq : k = base+n
    · subst k
      rw [Nat.mod_eq_zero_of_dvd div] at checked
      have h : (decide (strip Z Y (2*(base+n)+1)) && sieve Z Y base n) = true := checked
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    · apply ih _ (by omega)
      split at checked
      · simp only [Bool.and_eq_true] at checked
        exact checked.2
      · exact checked

private def excluded (Z Y : ℕ) : Prop :=
  ¬Z.Coprime wheel ∨
  let lower := Z/(Y-Z)/2
  let higher := (2*Z/(Y-Z)+3)/2+1
  sieve Z Y lower (higher-lower) = true

private instance (Z Y : ℕ) : Decidable (excluded Z Y) := by
  unfold excluded
  infer_instance

private lemma ps_id (x : ℕ) (k : ℕ) : ps x k + x*x^k = 1+x*ps x k := by
  induction k with
  | zero => simp [ps]
  | succ k ih => rw [ps,pow_succ]; linarith only [ih]

private lemma ps_pos {x : ℕ} (_hx : 0 < x) (k : ℕ) : x^k ≤ ps x k := by
  cases k with
  | zero => simp [ps]
  | succ k => rw [ps]; omega

private lemma ill_shaped {p q e f : ℕ} (pl : 37 ≤ p) (pq : p < q) (hp : p.Prime) (hq : q.Prime)
    (pe : 0 < e) (_qf : 0 < f) (bound : p^e*q^f ≤ 212000000000)
    (bad : excluded (p^e*q^f) (ps p e*ps q f)) : False := by
  let Z := p^e*q^f
  let Y := ps p e*ps q f
  have pp := hp.pos
  have qp := hq.pos
  have pos : 0 < Z := by unfold Z; positivity
  have h₁ : (p+1)*Z ≤ p*Y := by
    have one : (p+1)*p^e ≤ p*ps p e := by
      obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pe.ne'
      rw [ps,pow_succ]
      linarith only [Nat.mul_le_mul_left p (ps_pos pp e)]
    unfold Y Z
    linarith only [Nat.mul_le_mul one (ps_pos qp f)]
  have yp : Z < Y := by
    by_contra! le
    linarith only [Nat.mul_le_mul_left p le,h₁,pos]
  have dp : 0 < Y-Z := by omega
  have lower : Z/(Y-Z) ≤ p := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul dp).mpr
    have eq := Nat.mul_sub_left_distrib p Y Z
    have hy := Nat.mul_le_mul_left p yp.le
    change Z < (p+1)*(Y-Z)
    rw [add_mul,one_mul] at h₁ ⊢
    omega
  have higher : p < 2*Z/(Y-Z)+3 := by
    have h₂ := Nat.mul_le_mul (ps_bound (p := p) (k := p-1) (by omega) e)
      (ps_bound (p := q) (k := p-1) (by omega) f)
    rw [Nat.sub_add_cancel pp] at h₂
    have p2 : (p-2+1) = p-1 := by omega
    have p3 : p-2+2 = p := by omega
    have h₃ : (p-2+1)^2 * Y ≤ (p-2+2)^2 * Z := by
      rw [p2,p3];unfold Y Z;linarith only [h₂]
    have h₄ : (p-2)*(Y-Z) ≤ 2*Z := by
      have eq := congrArg (fun a => (p-2+1)^2*a) (Nat.sub_add_cancel yp.le)
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < p-2+2)
      linarith only [h₃,eq,pos,dp]
    have := (Nat.le_div_iff_mul_le dp).mpr h₄
    omega
  have lm : e < 8 := by
    by_contra! h
    have := (Nat.pow_le_pow_right (by decide : 0 < 37) h).trans
      ((Nat.pow_le_pow_left pl e).trans (Nat.le_mul_of_pos_right _ (pow_pos qp f)))
    omega
  rcases bad with no|test
  · exact no (((wheel_cop hp pl).pow_left e).mul_left ((wheel_cop hq (by omega)).pow_left f))
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  have chk : strip (p^e*q^f) (ps p e*ps q f) p := by
    have h := sieve_sound (k := k) test (by unfold Y Z at lower; omega)
      (by unfold Y Z at lower higher; omega) (by rw [←hk]; exact dvd_mul_of_dvd_left (dvd_pow_self _ pe.ne') _)
    rw [←hk] at h
    exact h
  have h' := chk ⟨e-1,by omega⟩
  dsimp only at h'
  rw [Nat.sub_add_cancel pe] at h'
  have y₀ : 0 < ps p e := (pow_pos pp _).trans_le (ps_pos pp _)
  apply h' (dvd_mul_right _ _) (dvd_mul_right _ _)
  rw [Nat.mul_div_cancel_left _ y₀,Nat.mul_div_cancel_left _ (pow_pos pp e)]
  refine ⟨q, ?_⟩
  have ge := Nat.mul_le_mul_left q (ps_pos qp f)
  have eq := ps_id q f
  rw [mul_comm _ q,Nat.mul_sub_left_distrib]
  omega

private def checkPair (U V : ℕ) : Prop :=
  let d := (2*U).gcd V
  30 < d ∨
    (let k := (Nat.gcdA (2*U) V % (↑(V/d) : ℤ)).toNat
     k*(2*U) ≡ d [MOD V] ∧
     ∀ t : Fin (30/d),
       let a := k*(t.val+1)
       let bound := d*(10^21/U+a)
       ∀ i : Fin (bound/V), d*a < V*(i.val+1) → V*(i.val+1) ≤ bound →
         let Z := V*(i.val+1)/d-a
         let Y := (2*U*Z+d*(t.val+1))/V
         excluded Z Y)

private instance (U V : ℕ) : Decidable (checkPair U V) := by
  unfold checkPair
  infer_instance

private def budget (n : ℕ) :=
  if 10^21 ≤ n then 0 else if 10^21 ≤ n*17 then 1 else if 10^21 ≤ n*17^2 then 2
  else if 10^21 ≤ n*17^3 then 3 else if 10^21 ≤ n*17^4 then 4
  else if 10^21 ≤ n*17^5 then 5 else if 10^21 ≤ n*17^6 then 6 else 7

private lemma budget_sound {n k : ℕ} (lt : k < 7) (size : n*17^k < 10^21) : k < budget n := by
  unfold budget
  split_ifs <;> interval_cases k <;> norm_num at size ⊢ <;> omega

private def Fits (t b : ℕ) : Prop :=
  5702400 * (t-1) * (b-1)^3 < 5527176 * t * b^3

private instance (t b : ℕ) : Decidable (Fits t b) := by
  unfold Fits
  infer_instance

private def casesAt (T b : ℕ) : Prop := T < b → b.Coprime wheel → Fits T b →
  ∀ v : Fin 6, ∀ h : Fin (6-v.val),
    let n := M T b*T^v.val*b^h.val*(b*b)
    ∀ u : Fin (budget n), ∀ e : Fin (budget n-u.val), ∀ f : Fin (budget n-u.val-e.val),
      ∀ g : Fin (budget n-u.val-e.val-f.val),
        let U := A T b u.val e.val f.val g.val v.val h.val
        let V := S T b u.val e.val f.val g.val v.val h.val
        V < 2*U → U*(b*b) < 10^21 → 2*U*(b-1)^2 < V*b^2 → checkPair U V

private instance (T b : ℕ) : Decidable (casesAt T b) := by
  unfold casesAt
  infer_instance

set_option maxHeartbeats 72000000 in
set_option maxRecDepth 12000 in
private lemma checked : ∀ i : Fin 46, (37+2*i.val).Coprime wheel →
    ∀ j : Fin 376, casesAt (37+2*i.val) (37+2*j.val) := by
  decide +kernel

private lemma cert_sound {p q e f U V : ℕ} (pl : 37 ≤ p) (pq : p < q) (hp : p.Prime) (hq : q.Prime)
    (pe : 0 < e) (qf : 0 < f) (pos : 0 < U) (vp : 0 < V)
    (bound : U*(p^e*q^f) < 10^21) (small : p^e*q^f ≤ 212000000000)
    (good : checkPair U V) (lo : 2*(U*(p^e*q^f)) < V*(ps p e * ps q f)) :
    2*(U*(p^e*q^f))+31 ≤ V*(ps p e * ps q f) := by
  by_contra! hi
  let Z := p^e*q^f
  let Y := ps p e*ps q f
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
  have zp : 0 < Z := by
    have hp : 0 < p := by omega
    have hq : 0 < q := by omega
    unfold Z; positivity
  have lower : d*a < V*s := hs ▸ Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_left zp) dp
  have upper : V*s ≤ d*(10^21/U+a) := hs ▸ Nat.mul_le_mul_left _ (Nat.add_le_add_right le _)
  have lt : s ≤ d*(10^21/U+a)/V := (Nat.le_div_iff_mul_le vp).mpr (by rw [mul_comm s]; exact upper)
  have sp : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at lower; omega)
  have hab := check ⟨s-1,by change s-1 < d*(10^21/U+a)/V; omega⟩
  dsimp only at hab
  rw [Nat.sub_add_cancel sp] at hab
  have bad := hab lower upper
  have hz : V*s/d-a = Z := by rw [←hs,Nat.mul_div_cancel_left _ dp,Nat.add_sub_cancel]
  have hy : (2*U*Z+d*t)/V = Y := by rw [mul_assoc 2, ←he, Nat.mul_div_cancel_left _ vp]
  change excluded (V*s/d-a) ((2*U*(V*s/d-a)+d*t)/V) at bad
  rw [hz,hy] at bad
  exact ill_shaped pl pq hp hq pe qf small bad

private lemma limits (ch : Choice T) (hb : Valid T B) {p q u e f g v h i j : ℕ}
    (lp : B+2 ≤ p) (pq : p < q)
    (ab : 2*(A T B u e f g v h * (p^i*q^j)) < S T B u e f g v h * (ps p i * ps q j)) :
    T < 129 ∧ B < 789 ∧ Fits T B := by
  have tp := ch.2
  have bp := hb.2
  have needed (x y : ℕ) (xp : 1 < x) (yp : 1 < y) (tx : x ≤ T) (byl : y ≤ B) : Fits x y := by
    have step (r z k : ℕ) (h : 0 < z) (hr : z ≤ r) : (z-1)*ps r k ≤ z*r^k := by
      have w := ps_bound (k := z-1) (p := r) (by omega) k
      rwa [Nat.sub_add_cancel h] at w
    have h17 := ps_bound (p := 17) (k := 16) le_rfl (u+1)
    have h19 := ps_bound (p := 19) (k := 18) le_rfl (e+1)
    have h23 := ps_bound (p := 23) (k := 22) le_rfl (f+1)
    have h31 := ps_bound (p := 31) (k := 30) le_rfl (g+1)
    have rest := Nat.mul_le_mul (step T x (v+1) (by omega) tx)
      (Nat.mul_le_mul (step B y (h+1) (by omega) byl)
        (Nat.mul_le_mul (step p y i (by omega) (by omega)) (step q y j (by omega) (by omega))))
    have ratio := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h17 h19) h23) h31) rest
    unfold Fits
    by_contra! bad
    have lo := Nat.mul_le_mul_right
      (17^(u+1)*19^(e+1)*23^(f+1)*31^(g+1)*T^(v+1)*B^(h+1)*(p^i*q^j)) bad
    unfold A S at ab
    have wt : 0 < (x-1)*(y-1)^3 := Nat.mul_pos (by omega) (pow_pos (by omega) _)
    have hi := Nat.mul_lt_mul_of_pos_right ab wt
    linarith only [ratio,lo,hi]
  refine ⟨?_,?_,needed T B (by omega) (by omega) le_rfl le_rfl⟩
  · by_contra! big
    exact (by decide : ¬Fits 129 129) (needed 129 129 (by decide) (by decide) big (by omega))
  · by_contra! big
    exact (by decide : ¬Fits 37 789) (needed 37 789 (by decide) (by decide) tp big)

private lemma upper {a p q i j : ℕ} (pl : 37 ≤ p) (pq : p < q)
    (defic : sigma 1 a < 2*a) (cp : p.Coprime a) (cq : q.Coprime a)
    (hp : p.Prime) (hq : q.Prime) :
    sigma 1 (a*(p^i*q^j)) ≤ 2*(a*(p^i*q^j)) + a*(p^i*q^j)/8 := by
  have split := (cp.symm.pow_right i).mul_right (cq.symm.pow_right j)
  have cop := ((Nat.coprime_primes hp hq).mpr pq.ne).pow_left i |>.pow_right j
  rw [prod_sigma split,prod_sigma cop,ps_sigma hp,ps_sigma hq]
  have h := Nat.mul_le_mul defic.le
    (Nat.mul_le_mul (ps_bound (k := 36) pl i) (ps_bound (k := 36) (p := q) (by omega) j))
  have h' : (36*36)*(sigma 1 a*(ps p i*ps q j)) ≤
      (2*37*37)*(a*(p^i*q^j)) := by linarith only [h]
  omega

private lemma selected (ch : Choice T) (hb : Valid T B) (small : T < 129) (lt : B < 789)
    (fits : Fits T B) {u e f g v h : ℕ} (size : A T B u e f g v h * (B*B) < 10^21)
    (strict : S T B u e f g v h < 2*A T B u e f g v h)
    (dense : 2*(A T B u e f g v h)*(B-1)^2 < S T B u e f g v h * B^2) :
    checkPair (A T B u e f g v h) (S T B u e f g v h) := by
  have b := hb.2.1
  have t := ch.2
  obtain ⟨j,hj⟩ := ch.1.odd_of_ne_two (by omega)
  obtain ⟨k,hk⟩ := hb.1.odd_of_ne_two (by omega)
  have cert := checked ⟨j-18,by omega⟩
  change (37+2*(j-18)).Coprime wheel → ∀ i : Fin 376, casesAt (37+2*(j-18)) (37+2*i.val) at cert
  rw [show 37+2*(j-18) = T by omega] at cert
  have row := cert (wheel_cop ch.1 t) ⟨k-18, by omega⟩
  change casesAt T (37+2*(k-18)) at row
  rw [show 37+2*(k-18) = B by omega] at row
  have mass : M T B*T^v*B^h*(B*B)*(17^u*19^e*23^f*31^g) < 10^21 := by
    rw [factored] at size
    convert size using 1
    ring
  have vt : v+h < 6 := by
    by_contra! high
    have vh : 37^6 ≤ T^v * B^h := by
      apply (Nat.pow_le_pow_right (by decide : 0 < 37) high).trans
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left t _) (Nat.pow_le_pow_left b _)
    have sm : M T B * (T^v*B^h) * (B*B) < 10^21 := by
      rw [←mul_assoc (M T B)]
      exact (Nat.le_mul_of_pos_right _ (by positivity : 0 < 17^u*19^e*23^f*31^g)).trans_lt mass
    have := (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left 3454485 t) b) vh) (Nat.mul_le_mul b b)).trans_lt sm
    omega
  have lim : u+e+f+g < budget (M T B*T^v*B^h*(B*B)) := by
    have wb : 17^(u+e+f+g) ≤ 17^u*19^e*23^f*31^g := by
      rw [pow_add,pow_add,pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left (by decide) _)) (Nat.pow_le_pow_left (by decide) _))
          (Nat.pow_le_pow_left (by decide) _)
    have low := (Nat.mul_le_mul_left _ wb).trans_lt mass
    apply budget_sound _ low
    by_contra! many
    have mn := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3454485 t) b) (Nat.mul_le_mul b b)
    have grow := Nat.le_mul_of_pos_right (M T B) (by positivity : 0 < T^v)
    have grow' := Nat.le_mul_of_pos_right (M T B*T^v) (by positivity : 0 < B^h)
    have := (Nat.mul_le_mul (mn.trans (Nat.mul_le_mul_right (B*B) (grow.trans grow')))
      (Nat.pow_le_pow_right (by decide : 0 < 17) many)).trans_lt low
    omega
  exact row hb.2.2 (wheel_cop hb.1 b) fits ⟨v,by omega⟩ ⟨h,by dsimp;omega⟩
    ⟨u,by dsimp;omega⟩ ⟨e,by dsimp;omega⟩ ⟨f,by dsimp;omega⟩ ⟨g,by dsimp;omega⟩ strict size dense

set_option maxHeartbeats 750000 in
private lemma finish (ch : Choice T) (hb : Valid T B) {u e f g v h p q i j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lp : B+2 ≤ p) (pq : p < q) (pi : 0 < i) (qj : 0 < j)
    (bound : A T B u e f g v h * (p^i*q^j) < 10^21)
    (weird : (A T B u e f g v h * (p^i*q^j)).Weird)
    (defic : ∀ x ∈ (A T B u e f g v h * (p^i*q^j)).properDivisors, x.Deficient) : False := by
  have tp := ch.2
  have tpos : 0 < T := by omega
  have bp : 0 < B := hb.1.pos
  let a := A T B u e f g v h
  let w := 17^u * 19^e * 23^f * 31^g * T^v * B^h
  let z := p^i*q^j
  have af : a = M T B*w := factored T B u e f g v h
  have cp : p.Coprime a := tail_coprime tpos hb hp (by omega) _ _ _ _ _ _
  have cq : q.Coprime a := tail_coprime tpos hb hq (by omega) _ _ _ _ _ _
  have defA : sigma 1 a < 2*a := by
    have hz : 1 < z := by
      have := Nat.mul_le_mul (Nat.le_self_pow pi.ne' p) (Nat.one_le_pow j q hq.pos)
      unfold z; omega
    exact weak defic (dvd_mul_right a z) (lt_mul_of_one_lt_right (by unfold a A; positivity) hz)
  have sig : sigma 1 (a*z) = S T B u e f g v h * (ps p i*ps q j) := by
    have cop := ((Nat.coprime_primes hp hq).mpr pq.ne).pow_left i |>.pow_right j
    have split := (cp.symm.pow_right i).mul_right (cq.symm.pow_right j)
    unfold a z
    rw [prod_sigma split,prod_sigma cop,ps_sigma hp,ps_sigma hq,sigA ch hb]
  have ab : 2*(a*z) < S T B u e f g v h * (ps p i*ps q j) := by
    rw [←sig,sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp weird.1
  obtain ⟨small,lt,fits⟩ := limits ch hb lp pq ab
  have wp : 0 < w := by unfold w; positivity
  have pl : 37 ≤ p := by have := hb.2; omega
  have sm : p^i*q^j ≤ 212000000000 := by
    have h := Nat.mul_le_mul_right (p^i*q^j)
      ((Nat.mul_le_mul (Nat.mul_le_mul_left 3454485 tp) hb.2.1).trans (Nat.le_mul_of_pos_right (M T B) wp))
    have := h.trans_lt (show M T B*w*(p^i*q^j) < 10^21 by rw [←af]; exact bound)
    omega
  have size : A T B u e f g v h * (B*B) < 10^21 := by
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      ((show B ≤ p by omega).trans (Nat.le_self_pow pi.ne' _))
      ((show B ≤ q by omega).trans (Nat.le_self_pow qj.ne' _)))).trans_lt bound
  have low : 2*(a*z)+31 ≤ sigma 1 (a*z) := by
    rw [sig]
    have sp : 0 < S T B u e f g v h := Nat.pos_of_ne_zero (by intro e; rw [e,zero_mul] at ab; omega)
    have dense : 2*(A T B u e f g v h)*(B-1)^2 < S T B u e f g v h * B^2 := by
      have bt := hb.2.1
      have hp' := ps_bound (p := p) (k := B-1) (by omega) i
      have hq' := ps_bound (p := q) (k := B-1) (by omega) j
      rw [Nat.sub_add_cancel (by omega : 1 ≤ B)] at hp' hq'
      by_contra! bad
      have left := Nat.mul_lt_mul_of_pos_right ab (pow_pos (by omega : 0 < B-1) 2)
      have right := Nat.mul_le_mul_left (S T B u e f g v h) (Nat.mul_le_mul hp' hq')
      have bound' := Nat.mul_le_mul_right (p^i*q^j) bad
      unfold a z at left
      linarith only [left,right,bound']
    exact cert_sound pl pq hp hq pi qj (by unfold a A; positivity) sp bound sm
      (selected ch hb small lt fits size (by rw [←sigA ch hb]; exact defA) dense) ab
  have high : sigma 1 (a*z) ≤ 2*(a*z) + a*z/8 :=
    upper pl pq defA cp cq hp hq
  have fac : A T B u e f g v h * (p^i*q^j) = M T B*(w*z) := by rw [show A T B u e f g v h = M T B*w from af, mul_assoc]
  change 2*(A T B u e f g v h * (p^i*q^j))+31 ≤ sigma 1 (A T B u e f g v h * (p^i*q^j)) at low
  change sigma 1 (A T B u e f g v h * (p^i*q^j)) ≤
    2*(A T B u e f g v h * (p^i*q^j)) + (A T B u e f g v h * (p^i*q^j))/8 at high
  rw [fac] at bound weird defic low high
  have dv : M T B ∣ a := by rw [af]; exact dvd_mul_right (M T B) w
  refine no_gap ch hb small lt hp hq (hp.coprime_iff_not_dvd.mp (cp.of_dvd_right dv))
    (hq.coprime_iff_not_dvd.mp (cq.of_dvd_right dv)) pq ?_ ?_ defic pl bound weird low ?_
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self p pi.ne') _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self q qj.ne') _) _
  · have boundM : M T B ≤ 8 * (3000000*T*B) := by
      unfold M
      linarith only [Nat.zero_le (T*B)]
    have comp := Nat.mul_le_mul_right (w*z) boundM
    rw [mul_assoc 8,mul_comm (3000000*T*B)] at comp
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

private lemma tail :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ Fit [(3,1,true),(5,1,true),(17,1,false),(19,1,false),
        (23,1,false),(31,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 33) ∧ ys.length = 4 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys input _
  obtain ⟨hx,hy,hsize⟩ := input
  obtain _ | ⟨⟨T,t⟩,ys⟩ := ys
  · simp at hsize
  obtain _ | ⟨⟨B,m⟩,ys⟩ := ys
  · simp at hsize
  have ln : ys.length = 2 := by simpa using hsize
  obtain ⟨⟨p,i⟩,⟨q,j⟩,rfl⟩ := List.length_eq_two.mp ln
  obtain ⟨tlo,_,hT,_,tm,lb,_,hB,_,hm,lp,_,hp,_,pi,next,_,hq,_,qj,_⟩ := hy
  obtain ⟨_,h1,rfl⟩ := fixed hx
  obtain ⟨_,h2,rfl⟩ := fixed h1
  obtain ⟨u,_,h3,rfl⟩ := flexible h2
  obtain ⟨e,_,h4,rfl⟩ := flexible h3
  obtain ⟨f,_,h5,rfl⟩ := flexible h4
  obtain ⟨g,_,h6,rfl⟩ := flexible h5
  rw [List.forall₂_nil_left_iff.mp h6]
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero tm.ne'
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  change 33 ≤ T at tlo
  change T.Prime at hT
  have below : 37 ≤ T := by by_contra! too; interval_cases T <;> revert hT <;> decide
  change T+2 ≤ B at lb
  have ch : Choice T := ⟨hT,below⟩
  have hb : Valid T B := ⟨hB,by omega⟩
  have pq : p < q := by change p+2 ≤ q at next; omega
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one]
  have ret := finish ch hb (u := u) (e := e) (f := f) (g := g) (v := v) (h := h) hp hq lp pq pi qj
  simpa only [A, mul_assoc] using ret

end Core31

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
  exact Core31.tail

