import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

-- Credit: @para1lel
namespace Reconstruct
open ArithmeticFunction Finset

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

-- A bit at index m*z+y records a possible simultaneous residue of
-- the product z and the divisor sum y of the last two prime powers.
-- The finite verification below checks every entry needed for soundness.
private abbrev Rule := ℕ × ℕ × List (ℕ × ℕ)
private def rules : List Rule := [
    (1,1,[(4,0x151f),
      (3,0x5f),
      (5,0x1348ebf),
      (7,0x9708f2754dff),
      (9,0x4940db49203b692423ff)]),
    (1,2,[(4,0x1a4f),
      (3,0x6f),
      (7,0x678f366be2ff),
      (9,0x49a026892604d12489ff),
      (11,0x5a7ec63bbab69deb7f8f6d8f5237ff),
      (13,0x1c0fecabfc68f7357d9eee2cbe6cefb1ebde618bfff),
      (23,0x1b36cdec5c9dbebbab699defa5fef23cfcedbbb38bf54ef5b533c7aef36bbf2a547ceb6bf21f3be7e7bb35c8bc3beaf9f612eaf9c7f6e2aef4edf63b39f08667fffff)]),
    (1,3,[(4,0x111f),
      (3,0x6f),
      (5,0x11953f),
      (8,0x1110111011101ff),
      (11,0x1a5d57b6bf0e7c61fadbd574aea8fff)]),
    (2,2,[(3,0x1b),
      (2,0xa),
      (5,0x1e0034e),
      (7,0xf0154fcb)]),
    (1,4,[]),
    (2,3,[])]

private def possible (m mask z y : ℕ) : Bool :=
  decide ((mask >>> (m*(z%m)+y%m))%2 = 1)

private def valid (a b m mask : ℕ) : Prop :=
  0 < m ∧ ∀ x y : Fin m,
    possible m mask (x.val^a*y.val^b) (ps x.val a*ps y.val b) = true

private instance (a b m mask : ℕ) : Decidable (valid a b m mask) := by
  unfold valid
  infer_instance

set_option maxHeartbeats 4000000 in
private lemma masks_checked : (rules.all fun row => row.2.2.all fun f =>
    decide (valid row.1 row.2.1 f.1 f.2)) = true := by decide +kernel

private lemma ps_mod (x m a : ℕ) : ps (x%m) a ≡ ps x a [MOD m] := by
  induction a with
  | zero => exact Nat.ModEq.refl _
  | succ a ih =>
      have h : x%m ≡ x [MOD m] := Nat.mod_mod _ _
      exact ih.add (h.pow (a+1))

private def tailOK (B z y : ℕ) : Bool :=
  rules.all fun row => decide (z ≤ B^(row.1+row.2.1)) ||
    !(row.2.2.all fun f => possible f.1 f.2 z y)

private lemma tail_bad {B p q a b : ℕ} (bp : B < p) (bq : B < q)
    (a0 : 0 < a) (b0 : 0 < b) (len : a+b ≤ 5) (ab : a ≤ b) :
    tailOK B (p^a*q^b) (ps p a * ps q b) ≠ true := by
  have full : ∀ i j : Fin 5, i.val ≤ j.val → i.val+j.val ≤ 3 →
      (rules.any fun row => decide (row.1 = i.val+1 ∧ row.2.1 = j.val+1)) = true := by decide +kernel
  simp only [List.any_eq_true,decide_eq_true_eq] at full
  obtain ⟨row,hr,ha,hb⟩ := full ⟨a-1,by omega⟩ ⟨b-1,by omega⟩ (by dsimp; omega) (by dsimp; omega)
  dsimp only at ha hb
  rw [Nat.sub_add_cancel a0] at ha
  rw [Nat.sub_add_cancel b0] at hb
  intro ht
  have sound := masks_checked
  rw [List.all_eq_true] at sound
  have cert := sound row hr
  rw [List.all_eq_true] at cert
  rw [tailOK,List.all_eq_true] at ht
  have test := ht row hr
  rw [ha,hb,Bool.or_eq_true,decide_eq_true_eq] at test
  have low : B^(a+b) < p^a*q^b := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left bp a0.ne') (Nat.pow_lt_pow_left bq b0.ne')
  have bad := test.resolve_left low.not_ge
  have good : (row.2.2.all fun f => possible f.1 f.2 (p^a*q^b) (ps p a * ps q b)) = true := by
    rw [List.all_eq_true]
    intro f hf
    have v := of_decide_eq_true (cert f hf)
    rw [ha,hb] at v
    have check := v.2 ⟨_,Nat.mod_lt p v.1⟩ ⟨_,Nat.mod_lt q v.1⟩
    have h₁ : p%f.1 ≡ p [MOD f.1] := Nat.mod_mod _ _
    have h₂ : q%f.1 ≡ q [MOD f.1] := Nat.mod_mod _ _
    have hz := (h₁.pow a).mul (h₂.pow b)
    have hy := (ps_mod p f.1 a).mul (ps_mod q f.1 b)
    unfold Nat.ModEq at hz hy
    unfold possible at check ⊢
    dsimp only at check
    rwa [hz,hy] at check
  simp [good] at bad

-- Euclidean descent computes a candidate inverse. The check of k*(2*U)
-- modulo V below certifies it without trusting the recursion limit.
private def inverse : ℕ → ℕ → ℕ → ℕ
  | _, _, 0 => 0
  | x, m, n+1 =>
    let a := x % m
    if a ≤ 1 then a else m - (m*inverse m a n-1)/a

private lemma residue {U V Z Y d t : ℕ} (k : ℕ) (hk : k*(2*U) ≡ d [MOD V])
    (he : V*Y = 2*(U*Z)+d*t) : V ∣ d*(Z+k*t) := by
  have h : k*(V*Y) ≡ d*(Z+k*t) [MOD V] := by
    rw [he,← mul_assoc 2 U Z,mul_add,mul_add d,← mul_assoc k,← mul_assoc k d,
      mul_comm k d,mul_assoc d k]
    exact (hk.mul_right Z).add_right _
  exact (h.dvd_iff dvd_rfl).mp (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

private def scanOK (U V : ℕ) (test : ℕ → ℕ → Bool) : Prop :=
  let d := (2*U).gcd V
  ¬d ∣ 30 ∨
    (let w := V/d
     let k := inverse (2*U/d) w 120
     let a := k*(30/d)%w
     k*(2*U) ≡ d [MOD V] ∧
     ∀ i : Fin ((10^21/U+a)/w), a < w*(i.val+1) →
       let z := w*(i.val+1)-a
       test z ((2*(U*z)+30)/V) = true)

private instance (U V : ℕ) (test : ℕ → ℕ → Bool) : Decidable (scanOK U V test) := by
  unfold scanOK
  infer_instance

private lemma scan_sound {U V Z Y : ℕ} {test : ℕ → ℕ → Bool} (up : 0 < U)
    (zp : 0 < Z) (size : U*Z < 10^21) (eq : V*Y = 2*(U*Z)+30) (ok : scanOK U V test) :
    test Z Y = true := by
  let d := (2*U).gcd V
  have dp : 0 < d := Nat.gcd_pos_of_pos_left V (by omega : 0 < 2*U)
  have vp : 0 < V := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at eq; omega)
  have dv : d ∣ V := Nat.gcd_dvd_right _ _
  have dd : d ∣ 30 := by
    have h := dvd_mul_of_dvd_left dv Y
    rw [eq,←mul_assoc 2] at h
    have rest := Nat.dvd_sub h (dvd_mul_of_dvd_left (Nat.gcd_dvd_left (2*U) V) Z)
    rwa [Nat.add_sub_cancel_left] at rest
  let w := V/d
  let k := inverse (2*U/d) w 120
  let a := k*(30/d)%w
  have dw : d*w = V := Nat.mul_div_cancel' dv
  have wp : 0 < w := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at dw; omega)
  have cert := ok.resolve_left (not_not.mpr dd)
  have div : w ∣ Z+a := by
    have r := residue (t := 30/d) k cert.1 (Y := Y) (Z := Z) (by rw [Nat.mul_div_cancel' dd,eq])
    change V ∣ d * (Z + k * (30 / d)) at r
    rw [←dw] at r
    have s := Nat.dvd_of_mul_dvd_mul_left dp r
    unfold a
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod_mod]
    exact Nat.dvd_iff_mod_eq_zero.mp s
  obtain ⟨i,hi⟩ := div
  have ip : 0 < i := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hi; omega)
  have zl : Z ≤ 10^21/U := (Nat.le_div_iff_mul_le up).mpr ((mul_comm Z U).trans_le size.le)
  have il : i ≤ (10^21/U+a)/w := (Nat.le_div_iff_mul_le wp).mpr (by rw [mul_comm i,←hi];omega)
  have step := cert.2 ⟨i-1,by change i-1 < (10^21/U+a)/w; omega⟩
  dsimp only at step
  rw [Nat.sub_add_cancel ip] at step
  change a < w*i → test (w*i-a) ((2*(U*(w*i-a))+30)/V) = true at step
  rw [←hi,Nat.add_sub_cancel,←eq,Nat.mul_div_cancel_left _ vp] at step
  exact step (by omega)

private abbrev wheel : ℕ := 2*3*5*7*11*13*17*19*23*29*31*37*41

private lemma away {p : ℕ} (pp : p.Prime) (pl : 43 ≤ p) : p.Coprime wheel := by
  have step (d : ℕ) (pos : 0 < d) (ds : d < 43) : p.Coprime d :=
    pp.coprime_iff_not_dvd.mpr (fun div => ds.not_ge ((Nat.le_of_dvd pos div).trans' pl))
  unfold wheel
  simp only [Nat.coprime_mul_iff_right]
  repeat' first | constructor | exact step _ (by decide) (by decide)

private def K (b c d e f : ℕ) : ℕ := 15*13^(b+1)*19^(c+1)*23^(d+1)*31^(e+1)*59^(f+1)
private def J (b c d e f : ℕ) : ℕ := 24*ps 13 (b+1)*ps 19 (c+1)*ps 23 (d+1)*ps 31 (e+1)*ps 59 (f+1)

private def checkB (U V B : ℕ) : Prop :=
  V*(B+1) < 2*U*B → U*B^3 < 10^21 → B.Coprime wheel →
  ∀ g : Fin 3, let x := U*B^(g.val+1); let y := V*ps B (g.val+1)
               x*B^2 < 10^21 → y < 2*x → scanOK x y (tailOK B)

private instance (U V B : ℕ) : Decidable (checkB U V B) := by unfold checkB; infer_instance

private def row (b c d e f : ℕ) : Prop :=
  let U := K b c d e f
  let V := J b c d e f
  let L := if b = 0 then 151 else 871
  U*151^3 < 10^21 → V < 2*U → (2*U).gcd V ∣ 30 →
    (2*U*(L-1) ≤ V*L) ∧ (U*L^3 < 10^21 →
    if b = 0 then ∀ i : Fin 16, checkB U V (151 + 2*i.val)
    else let count := if b=1 ∧ f=0 then 3516 else 1246
         U*(871+2*count)^3 ≥ 10^21 ∧ ∀ i : Fin count, checkB U V (871 + 2*i.val))

private instance (b c d e f : ℕ) : Decidable (row b c d e f) := by unfold row; infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private lemma rows : ∀ b c d e f : Fin 6, row b c d e f := by decide +kernel

private abbrev Div (a d : ℕ) := d ∣ a ∧ d < a

private def Covers (P : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ t, 31 ≤ t → t ≤ b → ∃ s : Finset ℕ, (∀ d ∈ s, P d) ∧ ∑ d ∈ s, d = t

private def extend (M U : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _, b, [] => decide (U ≤ b)
  | lo, b, x :: l => decide (lo < x ∧ x ∣ M ∧ x < M ∧ x + 30 ≤ b) && extend M U x (b+x) l

private lemma extend_sound {M U : ℕ} (l : List ℕ) (lo b : ℕ)
    (h : Covers (fun d => Div M d ∧ d ≤ lo) b) (ok : extend M U lo b l = true) :
    Covers (Div M) U := by
  induction l generalizing lo b with
  | nil =>
    have endpt : U ≤ b := by simpa [extend] using ok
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

private lemma seed3315 : Covers (Div 3315) 2700 := by
  let small : Finset ℕ := {1,3,5,13,15,17,39,51}
  have box : ∀ i : Fin 86, ∃ s ∈ small.powerset, ∑ d ∈ s, d = i.val + 31 := by decide +kernel
  have good : ∀ d ∈ small, (d ∣ 3315 ∧ d < 3315) ∧ d ≤ 51 := by decide
  let l := [65,85,195,221,255,663,1105]
  apply extend_sound l 51 116 _ (by decide +kernel)
  intro t hl hu
  obtain ⟨s,hs,he⟩ := box ⟨t-31,by omega⟩
  exact ⟨s,fun d hd => good d (mem_powerset.mp hs hd),he.trans (Nat.sub_add_cancel hl)⟩

private lemma seed2471235 : Covers (Div 2471235) 2000000 := by
  let small : Finset ℕ := {1,3,5,13,15,19,23,29}
  have box : ∀ i : Fin 65, ∃ s ∈ small.powerset, ∑ d ∈ s, d = i.val + 31 := by decide +kernel
  have good : ∀ d ∈ small, (d ∣ 2471235 ∧ d < 2471235) ∧ d ≤ 29 := by decide
  let l := [65,115,195,437,741,1495,2755,5681,10005,21489,38019,63365,107445,130065,164749,190095,494247,823745]
  apply extend_sound l 29 95 _ (by decide +kernel)
  intro t hl hu
  obtain ⟨s,hs,he⟩ := box ⟨t-31,by omega⟩
  exact ⟨s,fun d hd => good d (mem_powerset.mp hs hd),he.trans (Nat.sub_add_cancel hl)⟩

private lemma seed155858235 : Covers (Div 155858235) 100000000 := by
  let small : Finset ℕ := {1,3,5,13,15,19,23,31}
  have box : ∀ i : Fin 49, ∃ s ∈ small.powerset, ∑ d ∈ s, d = i.val + 31 := by decide +kernel
  have good : ∀ d ∈ small, (d ∣ 155858235 ∧ d < 155858235) ∧ d ≤ 31 := by decide
  let l := [39,69,155,299,589,1121,2301,4485,8835,17641,34751,67735,128915,264615,528333,1005537,1675895,2734355,5027685,10390549,11989095,31171647,51952745]
  apply extend_sound l 31 79 _ (by decide +kernel)
  intro t hl hu
  obtain ⟨s,hs,he⟩ := box ⟨t-31,by omega⟩
  exact ⟨s,fun d hd => good d (mem_powerset.mp hs hd),he.trans (Nat.sub_add_cancel hl)⟩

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

private lemma boost {m r b : ℕ} (hc : Covers (Div m) b)
    (hr : 0 < r) (gap : 31 + r*31 ≤ b) (dis : ¬r ∣ m) : Covers (Div (m*r)) (b*(r+1)) := by
  have sep : ∀ d, Div m d → ¬Div m (r*d) :=
    fun d _ h => dis (dvd_trans (dvd_mul_right r d) h.1)
  have both := add_copy hc (by omega) hc hr gap sep
  intro t ht hu
  obtain ⟨s,hs,he⟩ := both t ht (by rw [mul_add,mul_one,mul_comm b] at hu; omega)
  refine ⟨s, ?_,he⟩
  intro d hd
  rcases hs d hd with ha | ⟨a,ha,rfl⟩
  · exact ⟨dvd_mul_of_dvd_left ha.1 _,ha.2.trans_le (Nat.le_mul_of_pos_right m hr)⟩
  · rw [mul_comm r]
    exact ⟨Nat.mul_dvd_mul ha.1 (dvd_refl _), Nat.mul_lt_mul_of_pos_right ha.2 hr⟩

-- Source: submitted/f865a9ce5e76bcb0f4ba.lean (via LTS Wiki)
-- The complement of a set representing the excess sums to n.
set_option maxHeartbeats 1000000 in
private lemma tiny_excess {n L : ℕ} (weird : n.Weird) (hc : Covers (Div n) L) (mn : 195 ∣ n)
    (nn : 0 < n) (odd : Odd n) (dv : 24 ∣ sigma 1 n) (ub : sigma 1 n ≤ 2*n+L) :
    sigma 1 n = 2*n+30 := by
  have ab := Nat.abundant_iff_sum_divisors.mp weird.1
  rw [sigma_one_apply] at dv ub ⊢
  obtain ⟨k,hk⟩ := odd
  have div3 : 3 ∣ n := dvd_trans (by decide : 3 ∣ 195) mn
  by_contra ne
  let t := (∑ d ∈ n.divisors, d) - 2*n
  have rep : ∃ s : Finset ℕ, (∀ d ∈ s, Div n d) ∧ ∑ d ∈ s, d = t := by
    by_cases h : 31 ≤ t
    · exact hc t h (by unfold t; omega)
    let small : Finset ℕ := {1,5,13}
    have ex : ∃ s ∈ small.powerset, ∑ d ∈ s, d = t := by
      have cases : t = 6 ∨ t = 18 := by clear mn; unfold t at h ⊢; omega
      rcases cases with hh|hh <;> rw [hh] <;> decide +kernel
    obtain ⟨s,hs,he⟩ := ex
    refine ⟨s, ?_,he⟩
    intro d hd
    have g : ∀ d ∈ small, d ∣ 195 ∧ d < 195 := by decide
    have a := g d (mem_powerset.mp hs hd)
    exact ⟨a.1.trans mn,a.2.trans_le (Nat.le_of_dvd nn mn)⟩
  obtain ⟨s,hs,he⟩ := rep
  have subset : s ⊆ n.properDivisors := fun d hd => Nat.mem_properDivisors.mpr (hs d hd)
  refine weird.2 ⟨nn,n.properDivisors \ s,sdiff_subset,?_⟩
  have sub := sum_sdiff (f := fun d : ℕ => d) subset
  have tot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  unfold t at he
  omega

private lemma thirty {a b n : ℕ} (hw : n.Weird) (nn : 0 < n)
    (ex : sigma 1 n = 2*n+30) (da : a ∣ n) (db : b ∣ n)
    (la : a < n) (lb : b < n) (diff : a ≠ b) (sum : a+b=30) : False := by
  let s : Finset ℕ := {a,b}
  have eq : ∑ d ∈ s, d = 30 := by simp [s,diff,sum]
  have subset : s ⊆ n.properDivisors := by
    intro d h
    simp only [s,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact Nat.mem_properDivisors.mpr ⟨da,la⟩
    · exact Nat.mem_properDivisors.mpr ⟨db,lb⟩
  refine hw.2 ⟨nn,n.properDivisors \ s,sdiff_subset,?_⟩
  have sub := sum_sdiff (f := fun d : ℕ => d) subset
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at ex
  omega

private lemma grow {x a b p r : ℕ} (s : a*x ≤ b*sigma 1 x) (cop : x.Coprime p)
    (hp : p.Prime) (hr : p ≤ r) : (a*(r+1))*(x*p) ≤ (b*r)*sigma 1 (x*p) := by
  rw [prod_sigma cop,show sigma 1 p = p+1 by simpa [ps,add_comm] using ps_sigma hp 1]
  have h : (r+1)*p ≤ r*(p+1) := by nlinarith
  have tot := Nat.mul_le_mul s h
  linarith only [tot]

private lemma conflict {x a b : ℕ} (s : a*x ≤ b*sigma 1 x) (le : 2*b ≤ a)
    (pos : 0 < b) (hx : sigma 1 x < 2*x) : False := by
  have := Nat.mul_lt_mul_of_pos_left hx pos
  have := Nat.mul_le_mul_right x le
  nlinarith only [s, ‹b*sigma 1 x < b*(2*x)›, this]

private lemma smallFactor {d r : ℕ} (pp : r.Prime) (pos : 0 < d) (lt : d < r) : d.Coprime r :=
  (pp.coprime_iff_not_dvd.mpr (fun h => lt.not_ge (Nat.le_of_dvd pos h))).symm

private lemma avoid {m r : ℕ} (cop : m.Coprime r) (pr : r.Prime) : ¬r ∣ m :=
  pr.coprime_iff_not_dvd.mp cop.symm

private lemma attach {m p q : ℕ} (c : m.Coprime q) (pp : p.Prime) (pq : q.Prime)
    (lt : p < q) : (m*p).Coprime q := c.mul_left ((Nat.coprime_primes pp pq).mpr lt.ne)

private lemma less {U V p i : ℕ} (weak : V*ps p (i+1) < 2*(U*p^(i+1))) : V < 2*U := by
  have h : p^(i+1) ≤ ps p (i+1) := by rw [ps]; omega
  rw [←mul_assoc] at weak
  exact Nat.lt_of_mul_lt_mul_right ((Nat.mul_le_mul_left V h).trans_lt weak)

private lemma gcd_small {U V Z Y : ℕ} (eq : V*Y = 2*(U*Z)+30) : (2*U).gcd V ∣ 30 := by
  have a := dvd_mul_of_dvd_left (Nat.gcd_dvd_right (2*U) V) Y
  rw [eq,←mul_assoc 2] at a
  have h := Nat.dvd_sub a (dvd_mul_of_dvd_left (Nat.gcd_dvd_left (2*U) V) Z)
  rwa [Nat.add_sub_cancel_left] at h

private lemma end_bound {x q j : ℕ} (hq : q.Prime) (lq : 21 ≤ q) (pos : 0 < x) (cop : x.Coprime q)
    (defic : ∀ d ∈ (x*q^(j+1)).properDivisors, d.Deficient) :
    sigma 1 (x*q^(j+1)) ≤ 2*(x*q^(j+1)) + x*q^(j+1)/10 := by
  have hq1 : 1 < q^(j+1) := (show 1 < q by omega).trans_le (Nat.le_self_pow (by omega) _)
  have use := weak defic (dvd_mul_right x _) (lt_mul_of_one_lt_right pos hq1)
  rw [prod_sigma (cop.pow_right _),ps_sigma hq]
  have more := Nat.mul_le_mul use.le (ps_bound (k := 20) lq (j+1))
  have cut : 20*(sigma 1 x*ps q (j+1)) ≤ 42*(x*q^(j+1)) := by linarith only [more]
  omega

private lemma mulCop {x p q k : ℕ} (c : x.Coprime q) (hp : p.Prime) (hq : q.Prime)
    (lt : p < q) : (x*p^k).Coprime q :=
  c.mul_left (((Nat.coprime_primes hp hq).mpr lt.ne).pow_left _)

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p+1 := by
  simpa [ps,add_comm] using ps_sigma hp 1

private lemma dropLast {x p : ℕ} (cop : x.Coprime p) (hp : p.Prime)
    (lt : sigma 1 (x*p) < 2*(x*p)) : sigma 1 x < 2*x := by
  rw [prod_sigma cop,sigma_prime hp,←mul_assoc] at lt
  exact Nat.lt_of_mul_lt_mul_right ((Nat.mul_le_mul_left (sigma 1 x) (Nat.le_succ _)).trans_lt lt)

set_option maxHeartbeats 2500000 in
private lemma cover3315 {A T B p r q W : ℕ}
    (hA : A.Prime) (hT : T.Prime) (hB : B.Prime) (hp : p.Prime) (hr : r.Prime) (hq : q.Prime)
    (low : 19 ≤ A) (high : A < 75) (AT : A+2 ≤ T) (TB : T+2 ≤ B) (Bp : B+2 ≤ p) (pr : p+2 ≤ r) (rq : r+2 ≤ q)
    (qw : q ∣ W) (wp : 0 < W) (size : 3315*A*T*B*p*r*W < 10^21)
    (defic : ∀ x ∈ (3315*A*T*B*p*r*W).properDivisors, x.Deficient) :
    Covers (Div (3315*A*T*B*p*r*W)) (2700*(A+1)*(T+1)*(B+1)*(p+1)*(r+1)*W) := by
  have base : 6048*3315 ≤ 3315*sigma 1 3315 := by
    rw [show 3315 = 3*5*13*17 by decide,prod_sigma (by decide),prod_sigma (by decide),prod_sigma (by decide),
      sigma_prime (by decide : Nat.Prime 3),sigma_prime (by decide : Nat.Prime 5),sigma_prime (by decide : Nat.Prime 13),sigma_prime (by decide : Nat.Prime 17)]
  have basecop {r : ℕ} (pr : r.Prime) (gt : 17 < r) : Nat.Coprime 3315 r := by
    rw [show 3315 = 3*5*13*17 by decide]
    simp only [Nat.coprime_mul_iff_left]
    repeat' first | constructor | exact smallFactor pr (by decide) (by omega)
  have coA : (3315).Coprime A := (basecop hA (by omega))
  have coT : (3315*A).Coprime T := (attach (basecop hT (by omega)) hA hT (by omega))
  have coB : (3315*A*T).Coprime B := (attach (attach (basecop hB (by omega)) hA hB (by omega)) hT hB (by omega))
  have cop : (3315*A*T*B).Coprime p := (attach (attach (attach (basecop hp (by omega)) hA hp (by omega)) hT hp (by omega)) hB hp (by omega))
  have cor : (3315*A*T*B*p).Coprime r := (attach (attach (attach (attach (basecop hr (by omega)) hA hr (by omega)) hT hr (by omega)) hB hr (by omega)) hp hr (by omega))
  have coq : (3315*A*T*B*p*r).Coprime q := (attach (attach (attach (attach (attach (basecop hq (by omega)) hA hq (by omega)) hT hq (by omega)) hB hq (by omega)) hp hq (by omega)) hr hq (by omega))
  have ql := Nat.le_of_dvd wp qw
  have weak5 := weak defic (dvd_mul_right (3315*A*T*B*p*r) W) (lt_mul_of_one_lt_right (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hA.pos) hT.pos) hB.pos) hp.pos) hr.pos) (by omega))
  have weak4 := dropLast cor hr weak5
  have weak3 := dropLast cop hp weak4
  have weak2 := dropLast coB hB weak3
  have weak1 := dropLast coT hT weak2
  have lowB : 33 ≤ B := by
    by_contra! h
    exact conflict (grow (r := 32) (grow (r := 32) (grow (r := 32) base coA hA (by omega)) coT hT (by omega)) coB hB (by omega)) (by decide) (by decide) weak3
  have lowp : 44 ≤ p := by
    by_contra! h
    exact conflict (grow (r := 43) (grow (r := 43) (grow (r := 43) (grow (r := 43) base coA hA (by omega)) coT hT (by omega)) coB hB (by omega)) cop hp (by omega)) (by decide) (by decide) weak4
  have lowr : 54 ≤ r := by
    by_contra! h
    exact conflict (grow (r := 53) (grow (r := 53) (grow (r := 53) (grow (r := 53) (grow (r := 53) base coA hA (by omega)) coT hT (by omega)) coB hB (by omega)) cop hp (by omega)) cor hr (by omega)) (by decide) (by decide) weak5
  have multiplier : 196491470175 ≤ 3315*A*T*B*p*r := by
    by_cases ax : A ≤ 26
    ·
      have lowBa : 37 ≤ B := by
        by_contra! h
        exact conflict (grow (r := 36) (grow (r := 36) (grow (r := 26) base coA hA (by omega)) coT hT (by omega)) coB hB (by omega)) (by decide) (by decide) weak3
      have lowpa : 55 ≤ p := by
        by_contra! h
        exact conflict (grow (r := 54) (grow (r := 54) (grow (r := 54) (grow (r := 26) base coA hA (by omega)) coT hT (by omega)) coB hB (by omega)) cop hp (by omega)) (by decide) (by decide) weak4
      have lowra : 73 ≤ r := by
        by_contra! h
        exact conflict (grow (r := 72) (grow (r := 72) (grow (r := 72) (grow (r := 72) (grow (r := 26) base coA hA (by omega)) coT hT (by omega)) coB hB (by omega)) cop hp (by omega)) cor hr (by omega)) (by decide) (by decide) weak5
      exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul   (le_refl 3315) (show 19 ≤ A by omega)) (show 21 ≤ T by omega)) (show 37 ≤ B by omega)) (show 55 ≤ p by omega)) (show 73 ≤ r by omega))
    · exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul   (le_refl 3315) (show 27 ≤ A by omega)) (show 29 ≤ T by omega)) (show 33 ≤ B by omega)) (show 44 ≤ p by omega)) (show 54 ≤ r by omega))
  have boundT : T ≤ 1740 := by
    by_contra! h
    have hfalse := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3315) (show 19 ≤ A by omega)) (show 1740 ≤ T by omega)) (show 1740 ≤ B by omega)) (show 1740 ≤ p by omega)) (show 1740 ≤ r by omega)) (show 1740 ≤ W by omega)).trans_lt size
    norm_num at hfalse
  have boundB : B ≤ 6000 := by
    by_contra! h
    have hfalse := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3315) (show 19 ≤ A by omega)) (show 21 ≤ T by omega)) (show 6000 ≤ B by omega)) (show 6000 ≤ p by omega)) (show 6000 ≤ r by omega)) (show 6000 ≤ W by omega)).trans_lt size
    norm_num at hfalse
  have boundp : p ≤ 35000 := by
    by_contra! h
    have hfalse := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3315) (show 19 ≤ A by omega)) (show 21 ≤ T by omega)) (show 33 ≤ B by omega)) (show 35000 ≤ p by omega)) (show 35000 ≤ r by omega)) (show 35000 ≤ W by omega)).trans_lt size
    norm_num at hfalse
  have boundr : r ≤ 1000000 := by
    by_contra! h
    have hfalse := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3315) (show 19 ≤ A by omega)) (show 21 ≤ T by omega)) (show 33 ≤ B by omega)) (show 44 ≤ p by omega)) (show 1000000 ≤ r by omega)) (show 1000000 ≤ W by omega)).trans_lt size
    norm_num at hfalse
  have residual := (Nat.mul_le_mul_right W multiplier).trans_lt size
  have scale1 := boost seed3315 hA.pos (by omega) (avoid coA hA)
  have reach1 := (Nat.mul_le_mul (le_refl 2700) (show 20 ≤ A+1 by omega))
  have scale2 := boost scale1 hT.pos (by omega) (avoid coT hT)
  have reach2 := (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2700) (show 20 ≤ A+1 by omega)) (show 22 ≤ T+1 by omega))
  have scale3 := boost scale2 hB.pos (by omega) (avoid coB hB)
  have reach3 := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2700) (show 20 ≤ A+1 by omega)) (show 22 ≤ T+1 by omega)) (show 34 ≤ B+1 by omega))
  have scale4 := boost scale3 hp.pos (by omega) (avoid cop hp)
  have reach4 := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2700) (show 20 ≤ A+1 by omega)) (show 22 ≤ T+1 by omega)) (show 34 ≤ B+1 by omega)) (show 45 ≤ p+1 by omega))
  have scale5 := boost scale4 hr.pos (by omega) (avoid cor hr)
  have final : ¬ W ∣ 3315*A*T*B*p*r := fun h => avoid coq hq (qw.trans h)
  have lastscale := boost scale5 wp (by
    have ge : 2700*(3315*A*T*B*p*r) ≤ 3315*(2700*(A+1)*(T+1)*(B+1)*(p+1)*(r+1)) := by
      have h : 2700*(A*T*B*p*r) ≤ 2700*(A+1)*(T+1)*(B+1)*(p+1)*(r+1) := by
        simp only [←mul_assoc]
        gcongr <;> omega
      linarith only [h]
    omega) final
  intro t hl hu
  apply lastscale t hl
  exact hu.trans (Nat.mul_le_mul_left _ (Nat.le_succ W))

set_option maxHeartbeats 2500000 in
private lemma cover2471235 {B p r q W : ℕ}
    (hB : B.Prime) (hp : p.Prime) (hr : r.Prime) (hq : q.Prime)
    (low : 31 ≤ B) (Bp : B+2 ≤ p) (pr : p+2 ≤ r) (rq : r+2 ≤ q)
    (qw : q ∣ W) (wp : 0 < W) (size : 2471235*B*p*r*W < 10^21)
    (defic : ∀ x ∈ (2471235*B*p*r*W).properDivisors, x.Deficient) :
    Covers (Div (2471235*B*p*r*W)) (2000000*(B+1)*(p+1)*(r+1)*W) := by
  have base : 4838400*2471235 ≤ 2471235*sigma 1 2471235 := by
    rw [show 2471235 = 3*5*13*19*23*29 by decide,prod_sigma (by decide),prod_sigma (by decide),prod_sigma (by decide),prod_sigma (by decide),prod_sigma (by decide),
      sigma_prime (by decide : Nat.Prime 3),sigma_prime (by decide : Nat.Prime 5),sigma_prime (by decide : Nat.Prime 13),sigma_prime (by decide : Nat.Prime 19),sigma_prime (by decide : Nat.Prime 23),sigma_prime (by decide : Nat.Prime 29)]
  have basecop {r : ℕ} (pr : r.Prime) (gt : 29 < r) : Nat.Coprime 2471235 r := by
    rw [show 2471235 = 3*5*13*19*23*29 by decide]
    simp only [Nat.coprime_mul_iff_left]
    repeat' first | constructor | exact smallFactor pr (by decide) (by omega)
  have coB : (2471235).Coprime B := (basecop hB (by omega))
  have cop : (2471235*B).Coprime p := (attach (basecop hp (by omega)) hB hp (by omega))
  have cor : (2471235*B*p).Coprime r := (attach (attach (basecop hr (by omega)) hB hr (by omega)) hp hr (by omega))
  have coq : (2471235*B*p*r).Coprime q := (attach (attach (attach (basecop hq (by omega)) hB hq (by omega)) hp hq (by omega)) hr hq (by omega))
  have ql := Nat.le_of_dvd wp qw
  have weak3 := weak defic (dvd_mul_right (2471235*B*p*r) W) (lt_mul_of_one_lt_right (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hB.pos) hp.pos) hr.pos) (by omega))
  have weak2 := dropLast cor hr weak3
  have weak1 := dropLast cop hp weak2
  have lowB : 47 ≤ B := by
    by_contra! h
    exact conflict (grow (r := 46) base coB hB (by omega)) (by decide) (by decide) weak1
  have boundB : B ≤ 4500 := by
    by_contra! h
    have hfalse := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2471235) (show 4500 ≤ B by omega)) (show 4500 ≤ p by omega)) (show 4500 ≤ r by omega)) (show 4500 ≤ W by omega)).trans_lt size
    norm_num at hfalse
  have boundp : p ≤ 25000 := by
    by_contra! h
    have hfalse := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2471235) (show 47 ≤ B by omega)) (show 25000 ≤ p by omega)) (show 25000 ≤ r by omega)) (show 25000 ≤ W by omega)).trans_lt size
    norm_num at hfalse
  have boundr : r ≤ 600000 := by
    by_contra! h
    have hfalse := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2471235) (show 47 ≤ B by omega)) (show 49 ≤ p by omega)) (show 600000 ≤ r by omega)) (show 600000 ≤ W by omega)).trans_lt size
    norm_num at hfalse
  have multiplier := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2471235) (show 47 ≤ B by omega)) (show 49 ≤ p by omega)) (show 51 ≤ r by omega))
  have residual := (Nat.mul_le_mul_right W multiplier).trans_lt size
  have scale1 := boost seed2471235 hB.pos (by omega) (avoid coB hB)
  have reach1 := (Nat.mul_le_mul (le_refl 2000000) (show 48 ≤ B+1 by omega))
  have scale2 := boost scale1 hp.pos (by omega) (avoid cop hp)
  have reach2 := (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2000000) (show 48 ≤ B+1 by omega)) (show 50 ≤ p+1 by omega))
  have scale3 := boost scale2 hr.pos (by omega) (avoid cor hr)
  have final : ¬ W ∣ 2471235*B*p*r := fun h => avoid coq hq (qw.trans h)
  have lastscale := boost scale3 wp (by
    have last := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2000000) (show 48 ≤ B+1 by omega)) (show 50 ≤ p+1 by omega)) (show 52 ≤ r+1 by omega))
    omega) final
  intro t hl hu
  apply lastscale t hl
  exact hu.trans (Nat.mul_le_mul_left _ (Nat.le_succ W))

set_option maxHeartbeats 2500000 in
private lemma cover155858235 {B p q W : ℕ}
    (hB : B.Prime) (hp : p.Prime) (hq : q.Prime)
    (low : 61 ≤ B) (Bp : B+2 ≤ p) (pq : p+2 ≤ q)
    (qw : q ∣ W) (wp : 0 < W) (size : 155858235*B*p*W < 10^21)
    (defic : ∀ x ∈ (155858235*B*p*W).properDivisors, x.Deficient) :
    151 ≤ B ∧ Covers (Div (155858235*B*p*W)) (100000000*(B+1)*(p+1)*W) := by
  have base : 309657600*155858235 ≤ 155858235*sigma 1 155858235 := by
    rw [show 155858235 = 3*5*13*19*23*31*59 by decide,prod_sigma (by decide),prod_sigma (by decide),prod_sigma (by decide),prod_sigma (by decide),prod_sigma (by decide),prod_sigma (by decide),
      sigma_prime (by decide : Nat.Prime 3),sigma_prime (by decide : Nat.Prime 5),sigma_prime (by decide : Nat.Prime 13),sigma_prime (by decide : Nat.Prime 19),sigma_prime (by decide : Nat.Prime 23),sigma_prime (by decide : Nat.Prime 31),sigma_prime (by decide : Nat.Prime 59)]
  have basecop {r : ℕ} (pr : r.Prime) (gt : 59 < r) : Nat.Coprime 155858235 r := by
    rw [show 155858235 = 3*5*13*19*23*31*59 by decide]
    simp only [Nat.coprime_mul_iff_left]
    repeat' first | constructor | exact smallFactor pr (by decide) (by omega)
  have coB : (155858235).Coprime B := (basecop hB (by omega))
  have cop : (155858235*B).Coprime p := (attach (basecop hp (by omega)) hB hp (by omega))
  have coq : (155858235*B*p).Coprime q := (attach (attach (basecop hq (by omega)) hB hq (by omega)) hp hq (by omega))
  have ql := Nat.le_of_dvd wp qw
  have weak2 := weak defic (dvd_mul_right (155858235*B*p) W) (lt_mul_of_one_lt_right (Nat.mul_pos (Nat.mul_pos (by decide) hB.pos) hp.pos) (by omega))
  have weak1 := dropLast cop hp weak2
  have lowB : 151 ≤ B := by
    by_contra! h
    exact conflict (grow (r := 150) base coB hB (by omega)) (by decide) (by decide) weak1
  refine ⟨lowB,?_⟩
  have boundB : B ≤ 18600 := by
    by_contra! h
    have hfalse := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 155858235) (show 18600 ≤ B by omega)) (show 18600 ≤ p by omega)) (show 18600 ≤ W by omega)).trans_lt size
    norm_num at hfalse
  have boundp : p ≤ 300000 := by
    by_contra! h
    have hfalse := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 155858235) (show 151 ≤ B by omega)) (show 300000 ≤ p by omega)) (show 300000 ≤ W by omega)).trans_lt size
    norm_num at hfalse
  have multiplier := (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 155858235) (show 151 ≤ B by omega)) (show 153 ≤ p by omega))
  have residual := (Nat.mul_le_mul_right W multiplier).trans_lt size
  have scale1 := boost seed155858235 hB.pos (by omega) (avoid coB hB)
  have reach1 := (Nat.mul_le_mul (le_refl 100000000) (show 152 ≤ B+1 by omega))
  have scale2 := boost scale1 hp.pos (by omega) (avoid cop hp)
  have final : ¬ W ∣ 155858235*B*p := fun h => avoid coq hq (qw.trans h)
  have lastscale := boost scale2 wp (by
    have last := (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 100000000) (show 152 ≤ B+1 by omega)) (show 154 ≤ p+1 by omega))
    omega) final
  intro t hl hu
  apply lastscale t hl
  exact hu.trans (Nat.mul_le_mul_left _ (Nat.le_succ W))

set_option maxHeartbeats 1600000 in
private lemma exclude59 {b c d e f g i j B p q : ℕ} (hB : B.Prime)
    (low : 151 ≤ B) (high : b = 0 → B < 183) (bp : B < p) (pq : p < q)
    (size : K b c d e f*B^(g+1)*p^(i+1)*q^(j+1) < 10^21)
    (defic : J b c d e f*ps B (g+1) < 2*(K b c d e f*B^(g+1)))
    (excess : J b c d e f*ps B (g+1)*ps p (i+1)*ps q (j+1) =
      2*(K b c d e f*B^(g+1)*p^(i+1)*q^(j+1))+30) : False := by
  let U := K b c d e f
  let V := J b c d e f
  have up : 0 < U := by unfold U K; positivity
  have bp' : 0 < B := by omega
  have p₀ : 0 < p := by omega
  have q₀ : 0 < q := by omega
  have lp : B ≤ p^(i+1) := bp.le.trans (Nat.le_self_pow (by omega) _)
  have lq : B ≤ q^(j+1) := (bp.trans pq).le.trans (Nat.le_self_pow (by omega) _)
  have fit : U*B^3 < 10^21 := by
    rw [show U*B^3 = U*B*B*B by ring]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left U
      (Nat.le_self_pow (by omega : g+1 ≠ 0) B)) lp) lq).trans_lt size
  have minfit := (Nat.mul_le_mul_left U (Nat.pow_le_pow_left low 3)).trans_lt fit
  have times : U = 155858235*(13^b*19^c*23^d*31^e*59^f) := by unfold U K;ring
  have val : b+c+d+e+f < 6 := by
    have min : 13^(b+c+d+e+f) ≤ 13^b*19^c*23^d*31^e*59^f := by
      simp only [pow_add]
      gcongr <;> decide
    by_contra! h
    have z := Nat.mul_le_mul_right (151^3) (Nat.mul_le_mul_left 155858235
      ((Nat.pow_le_pow_right (by decide : 0 < 13) h).trans min))
    rw [←times] at z
    exact (by decide : ¬155858235*13^6*151^3 < 10^21) (z.trans_lt minfit)
  have kl : 155858235 ≤ U := by rw [times]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have count : g+1+(i+1)+(j+1) < 6 := by
    by_contra! h
    have min : 155858235*151^(g+1+(i+1)+(j+1)) ≤ U*B^(g+1)*p^(i+1)*q^(j+1) := by
      simp only [pow_add,←mul_assoc]
      gcongr <;> omega
    have z := (Nat.mul_le_mul_left 155858235 (Nat.pow_le_pow_right (by decide : 0 < 151) h)).trans min
    exact (by decide : ¬155858235*151^6 < 10^21) (z.trans_lt size)
  have frac : V*(B+1) < 2*U*B := by
    have le' : (B+1)*B^g ≤ ps B (g+1) := by
      have ge : B^g ≤ ps B g := by cases g <;> simp [ps]
      rw [ps,pow_succ,add_mul,one_mul,mul_comm B,add_comm]
      exact Nat.add_le_add_right ge _
    suffices V*(B+1)*B^g < 2*U*B*B^g from Nat.lt_of_mul_lt_mul_right this
    rw [mul_assoc, mul_assoc (2*U), ←pow_succ']
    exact lt_of_le_of_lt (Nat.mul_le_mul_left V le') (by simpa only [U,V,mul_assoc] using defic)
  have eq : V*(ps B (g+1)*(ps p (i+1)*ps q (j+1))) =
      2*(U*(B^(g+1)*(p^(i+1)*q^(j+1))))+30 := by simpa only [U,V,mul_assoc] using excess
  have table := rows ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩ ⟨e,by omega⟩ ⟨f,by omega⟩
  change row b c d e f at table
  obtain ⟨floor',scan⟩ := table minfit (less defic) (gcd_small eq)
  obtain ⟨r,rr⟩ := hB.odd_of_ne_two (by omega)
  have test : checkB U V B := by
    by_cases hb : b = 0
    · have bound := high hb
      rw [if_pos hb] at scan
      have cert := scan minfit
      rw [if_pos hb] at cert
      have found := cert ⟨r-75,by omega⟩
      dsimp only at found
      rwa [show 151+2*(r-75)=B by omega] at found
    · rw [if_neg hb] at floor'
      have lo : 871 ≤ B := by
        by_contra! sm
        change 2*U*(871-1) ≤ V*871 at floor'
        have h : V < 2*U := less defic
        have c₀ := Nat.mul_le_mul h.le (show 0 ≤ 870-B by omega)
        have plus := Nat.sub_add_cancel (show B ≤ 870 by omega)
        nlinarith only [frac,floor',c₀,congrArg (fun x => V*x) plus,congrArg (fun x => 2*U*x) plus]
      rw [if_neg hb] at scan
      have cert := scan ((Nat.mul_le_mul_left U (Nat.pow_le_pow_left lo 3)).trans_lt fit)
      rw [if_neg hb] at cert
      let z := if b=1 ∧ f=0 then 3516 else 1246
      have cap : B < 871+2*z := by
        by_contra! h
        exact cert.1.not_gt ((Nat.mul_le_mul_left U (Nat.pow_le_pow_left h 3)).trans_lt fit)
      have found := cert.2 ⟨r-435,show r-435 < z by omega⟩
      dsimp only at found
      rwa [show 871+2*(r-435)=B by omega] at found
  rw [←mul_assoc U,←mul_assoc V] at eq
  rw [mul_assoc _ (p^(i+1))] at size
  have checked := test frac fit (away hB (by omega)) ⟨g,by omega⟩
    ((Nat.mul_le_mul_left _ (by rw [sq];exact Nat.mul_le_mul lp lq)).trans_lt size) defic
  have hy := scan_sound (by positivity) (by positivity) size eq checked
  rcases le_total (i+1) (j+1) with h|h
  · exact tail_bad (a := i+1) (b := j+1) bp (bp.trans pq) (by omega) (by omega) (by omega) h hy
  · rw [mul_comm (p^(i+1)),mul_comm (ps p (i+1))] at hy
    exact tail_bad (a := j+1) (b := i+1) (bp.trans pq) bp (by omega) (by omega) (by omega) h hy

private def K17 (b c : ℕ) := 15*13^(b+1)*17^(c+1)
private def J17 (b c : ℕ) := 24*ps 13 (b+1)*ps 17 (c+1)

private lemma sigK17 (b c : ℕ) : sigma 1 (K17 b c) = J17 b c := by
  have rule (x y z : ℕ) (hc : x.Coprime y) (hy : Nat.Prime y) :
      sigma 1 (x * y^z) = sigma 1 x * ps y z := by rw [prod_sigma (hc.pow_right _),ps_sigma hy]
  have s : sigma 1 15 = 24 := by
    rw [show 15 = 3^1*5^1 by decide,prod_sigma (by decide),ps_sigma (by decide),ps_sigma (by decide)]
    decide
  unfold K17 J17
  rw [rule,rule,s]
  all_goals first
    | decide +kernel
    | simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
      decide +kernel

set_option maxHeartbeats 2800000 in
private lemma finish17 {A T B p r q b c d e f g i j : ℕ}
    (hA : A.Prime) (hT : T.Prime) (hB : B.Prime) (hp : p.Prime) (hr : r.Prime) (hq : q.Prime)
    (low : 19 ≤ A) (AT : A+2 ≤ T) (TB : T+2 ≤ B) (Bp : B+2 ≤ p) (pr : p+2 ≤ r) (rq : r+2 ≤ q)
    (size : K17 b c*A^(d+1)*T^(e+1)*B^(f+1)*p^(g+1)*r^(i+1)*q^(j+1) < 10^21)
    (odd : Odd (K17 b c*A^(d+1)*T^(e+1)*B^(f+1)*p^(g+1)*r^(i+1)*q^(j+1))) (weird : (K17 b c*A^(d+1)*T^(e+1)*B^(f+1)*p^(g+1)*r^(i+1)*q^(j+1)).Weird)
    (defic : ∀ x ∈ (K17 b c*A^(d+1)*T^(e+1)*B^(f+1)*p^(g+1)*r^(i+1)*q^(j+1)).properDivisors, x.Deficient) : False := by
  have A₀ := hA.pos
  have T₀ := hT.pos
  have B₀ := hB.pos
  have p₀ := hp.pos
  have r₀ := hr.pos
  have q₀ := hq.pos
  let x := K17 b c*A^(d+1)*T^(e+1)*B^(f+1)*p^(g+1)*r^(i+1)
  let y := J17 b c*ps A (d+1)*ps T (e+1)*ps B (f+1)*ps p (g+1)*ps r (i+1)
  have pos : 0 < x := by unfold x K17; positivity
  have coA : (K17 b c).Coprime A := by
    simp only [K17,Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
    repeat' first | constructor | exact smallFactor hA (by decide) (by omega)
  have coT : (K17 b c*A^(d+1)).Coprime T := by
    simp only [K17,Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
    repeat' first | constructor | exact smallFactor hT (by first | decide | omega) (by omega)
  have coB : (K17 b c*A^(d+1)*T^(e+1)).Coprime B := by
    simp only [K17,Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
    repeat' first | constructor | exact smallFactor hB (by first | decide | omega) (by omega)
  have cop : (K17 b c*A^(d+1)*T^(e+1)*B^(f+1)).Coprime p := by
    simp only [K17,Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
    repeat' first | constructor | exact smallFactor hp (by first | decide | omega) (by omega)
  have cor : (K17 b c*A^(d+1)*T^(e+1)*B^(f+1)*p^(g+1)).Coprime r := by
    simp only [K17,Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
    repeat' first | constructor | exact smallFactor hr (by first | decide | omega) (by omega)
  have coq : (K17 b c*A^(d+1)*T^(e+1)*B^(f+1)*p^(g+1)*r^(i+1)).Coprime q := by
    simp only [K17,Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
    repeat' first | constructor | exact smallFactor hq (by first | decide | omega) (by omega)
  have split : sigma 1 (x*q^(j+1)) = y*ps q (j+1) := by
    unfold x y
    rw [prod_sigma (coq.pow_right _),prod_sigma (cor.pow_right _),prod_sigma (cop.pow_right _),prod_sigma (coB.pow_right _),prod_sigma (coT.pow_right _),prod_sigma (coA.pow_right _),
      ps_sigma hA,ps_sigma hT,ps_sigma hB,ps_sigma hp,ps_sigma hr,ps_sigma hq,sigK17]
  have cap : A < 75 := by
    by_contra! ge
    have large := Nat.abundant_iff_sum_divisors.mp weird.1
    rw [←sigma_one_apply,split] at large
    unfold y K17 J17 at large
    have step := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (ps_bound (p := 13) (k := 12) (by decide) (b+1)) (ps_bound (p := 17) (k := 16) (by decide) (c+1)))
      (ps_bound (p := A) (k := 74) (by omega) (d+1)))
      (ps_bound (p := T) (k := 74) (by omega) (e+1)))
      (ps_bound (p := B) (k := 74) (by omega) (f+1)))
      (ps_bound (p := p) (k := 74) (by omega) (g+1)))
      (ps_bound (p := r) (k := 74) (by omega) (i+1)))
      (ps_bound (p := q) (k := 74) (by omega) (j+1)))
    have nonneg := Nat.zero_le (13^(b+1)*17^(c+1)*A^(d+1)*T^(e+1)*B^(f+1)*p^(g+1)*r^(i+1)*q^(j+1))
    linarith only [large,step,nonneg]
  let W := 13^b*17^c*A^d*T^e*B^f*p^g*r^i*q^(j+1)
  have ff : x*q^(j+1) = 3315*A*T*B*p*r*W := by unfold x W K17; ring
  have wp : 0 < W := by unfold W; positivity
  have qw : q ∣ W := dvd_mul_of_dvd_right (dvd_pow_self q (Nat.succ_ne_zero j)) _
  have cert := cover3315 hA hT hB hp hr hq low cap AT TB Bp pr rq qw wp
    (by rw [←ff]; exact size) (by rw [←ff];exact defic)
  have cover := cert
  rw [←ff] at cover
  have mn : 3315 ∣ x*q^(j+1) := by
    rw [ff]
    repeat' first | exact dvd_refl _ | apply dvd_mul_of_dvd_left
  have dv : 24 ∣ sigma 1 (x*q^(j+1)) := by
    rw [split]
    unfold y J17
    repeat' first | exact dvd_refl _ | apply dvd_mul_of_dvd_left
  have ub := end_bound (j := j) hq (by omega) pos coq defic
  have high : sigma 1 (x*q^(j+1)) ≤ 2*(x*q^(j+1))+2700*(A+1)*(T+1)*(B+1)*(p+1)*(r+1)*W := by
    rw [ff] at ub ⊢
    have bound : 3315*A*T*B*p*r*W ≤ 10*(2700*(A+1)*(T+1)*(B+1)*(p+1)*(r+1)*W) := by
      simp only [←mul_assoc]
      gcongr <;> first | decide | omega
    omega
  have nn := Nat.mul_pos pos (pow_pos q₀ (j+1))
  have ex := tiny_excess (n := x*q^(j+1)) weird cover ((by decide : 195 ∣ 3315).trans mn) nn odd dv high
  have lt := Nat.le_of_dvd nn mn
  exact thirty (a := 13) (b := 17) weird nn ex (dvd_trans (by decide) mn)
    (dvd_trans (by decide) mn) (lt_of_lt_of_le (by decide) lt) (lt_of_lt_of_le (by decide) lt) (by decide) (by decide)

private def K29 (b c d e : ℕ) := 15*13^(b+1)*19^(c+1)*23^(d+1)*29^(e+1)
private def J29 (b c d e : ℕ) := 24*ps 13 (b+1)*ps 19 (c+1)*ps 23 (d+1)*ps 29 (e+1)

private lemma sigK29 (b c d e : ℕ) : sigma 1 (K29 b c d e) = J29 b c d e := by
  have rule (x y z : ℕ) (hc : x.Coprime y) (hy : Nat.Prime y) :
      sigma 1 (x * y^z) = sigma 1 x * ps y z := by rw [prod_sigma (hc.pow_right _),ps_sigma hy]
  have s : sigma 1 15 = 24 := by
    rw [show 15 = 3^1*5^1 by decide,prod_sigma (by decide),ps_sigma (by decide),ps_sigma (by decide)]
    decide
  unfold K29 J29
  rw [rule,rule,rule,rule,s]
  all_goals first
    | decide +kernel
    | simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
      decide +kernel

set_option maxHeartbeats 2800000 in
private lemma finish29 {B p r q b c d e f g i j : ℕ}
    (hB : B.Prime) (hp : p.Prime) (hr : r.Prime) (hq : q.Prime)
    (low : 31 ≤ B) (Bp : B+2 ≤ p) (pr : p+2 ≤ r) (rq : r+2 ≤ q)
    (size : K29 b c d e*B^(f+1)*p^(g+1)*r^(i+1)*q^(j+1) < 10^21)
    (odd : Odd (K29 b c d e*B^(f+1)*p^(g+1)*r^(i+1)*q^(j+1))) (weird : (K29 b c d e*B^(f+1)*p^(g+1)*r^(i+1)*q^(j+1)).Weird)
    (defic : ∀ x ∈ (K29 b c d e*B^(f+1)*p^(g+1)*r^(i+1)*q^(j+1)).properDivisors, x.Deficient) : False := by
  have B₀ := hB.pos
  have p₀ := hp.pos
  have r₀ := hr.pos
  have q₀ := hq.pos
  let x := K29 b c d e*B^(f+1)*p^(g+1)*r^(i+1)
  let y := J29 b c d e*ps B (f+1)*ps p (g+1)*ps r (i+1)
  have pos : 0 < x := by unfold x K29; positivity
  have coB : (K29 b c d e).Coprime B := by
    simp only [K29,Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
    repeat' first | constructor | exact smallFactor hB (by decide) (by omega)
  have cop : (K29 b c d e*B^(f+1)).Coprime p := by
    simp only [K29,Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
    repeat' first | constructor | exact smallFactor hp (by first | decide | omega) (by omega)
  have cor : (K29 b c d e*B^(f+1)*p^(g+1)).Coprime r := by
    simp only [K29,Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
    repeat' first | constructor | exact smallFactor hr (by first | decide | omega) (by omega)
  have coq : (K29 b c d e*B^(f+1)*p^(g+1)*r^(i+1)).Coprime q := by
    simp only [K29,Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
    repeat' first | constructor | exact smallFactor hq (by first | decide | omega) (by omega)
  have split : sigma 1 (x*q^(j+1)) = y*ps q (j+1) := by
    unfold x y
    rw [prod_sigma (coq.pow_right _),prod_sigma (cor.pow_right _),prod_sigma (cop.pow_right _),prod_sigma (coB.pow_right _),
      ps_sigma hB,ps_sigma hp,ps_sigma hr,ps_sigma hq,sigK29]
  let W := 13^b*19^c*23^d*29^e*B^f*p^g*r^i*q^(j+1)
  have ff : x*q^(j+1) = 2471235*B*p*r*W := by unfold x W K29; ring
  have wp : 0 < W := by unfold W; positivity
  have qw : q ∣ W := dvd_mul_of_dvd_right (dvd_pow_self q (Nat.succ_ne_zero j)) _
  have cert := cover2471235 hB hp hr hq low Bp pr rq qw wp
    (by rw [←ff]; exact size) (by rw [←ff];exact defic)
  have cover := cert
  rw [←ff] at cover
  have mn : 2471235 ∣ x*q^(j+1) := by
    rw [ff]
    repeat' first | exact dvd_refl _ | apply dvd_mul_of_dvd_left
  have dv : 24 ∣ sigma 1 (x*q^(j+1)) := by
    rw [split]
    unfold y J29
    repeat' first | exact dvd_refl _ | apply dvd_mul_of_dvd_left
  have ub := end_bound (j := j) hq (by omega) pos coq defic
  have high : sigma 1 (x*q^(j+1)) ≤ 2*(x*q^(j+1))+2000000*(B+1)*(p+1)*(r+1)*W := by
    rw [ff] at ub ⊢
    have bound : 2471235*B*p*r*W ≤ 10*(2000000*(B+1)*(p+1)*(r+1)*W) := by
      simp only [←mul_assoc]
      gcongr <;> first | decide | omega
    omega
  have nn := Nat.mul_pos pos (pow_pos q₀ (j+1))
  have ex := tiny_excess (n := x*q^(j+1)) weird cover ((by decide : 195 ∣ 2471235).trans mn) nn odd dv high
  have lt := Nat.le_of_dvd nn mn
  exact thirty (a := 1) (b := 29) weird nn ex (dvd_trans (by decide) mn)
    (dvd_trans (by decide) mn) (lt_of_lt_of_le (by decide) lt) (lt_of_lt_of_le (by decide) lt) (by decide) (by decide)

private lemma sigK (b c d e f : ℕ) : sigma 1 (K b c d e f) = J b c d e f := by
  have rule (x y z : ℕ) (hc : x.Coprime y) (hy : Nat.Prime y) :
      sigma 1 (x * y^z) = sigma 1 x * ps y z := by rw [prod_sigma (hc.pow_right _),ps_sigma hy]
  have s : sigma 1 15 = 24 := by
    rw [show 15 = 3^1*5^1 by decide,prod_sigma (by decide),ps_sigma (by decide),ps_sigma (by decide)]
    decide
  unfold K J
  rw [rule,rule,rule,rule,rule,s]
  all_goals first
    | decide +kernel
    | simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
      decide +kernel

set_option maxHeartbeats 2800000 in
private lemma finish59 {B p q b c d e f g i j : ℕ}
    (hB : B.Prime) (hp : p.Prime) (hq : q.Prime)
    (low : 61 ≤ B) (Bp : B+2 ≤ p) (pq : p+2 ≤ q)
    (cut : b = 0 → B < 183) (size : K b c d e f*B^(g+1)*p^(i+1)*q^(j+1) < 10^21)
    (odd : Odd (K b c d e f*B^(g+1)*p^(i+1)*q^(j+1))) (weird : (K b c d e f*B^(g+1)*p^(i+1)*q^(j+1)).Weird)
    (defic : ∀ x ∈ (K b c d e f*B^(g+1)*p^(i+1)*q^(j+1)).properDivisors, x.Deficient) : False := by
  have B₀ := hB.pos
  have p₀ := hp.pos
  have q₀ := hq.pos
  let x := K b c d e f*B^(g+1)*p^(i+1)
  let y := J b c d e f*ps B (g+1)*ps p (i+1)
  have pos : 0 < x := by unfold x K; positivity
  have coB : (K b c d e f).Coprime B := by
    simp only [K,Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
    repeat' first | constructor | exact smallFactor hB (by decide) (by omega)
  have cop : (K b c d e f*B^(g+1)).Coprime p := by
    simp only [K,Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
    repeat' first | constructor | exact smallFactor hp (by first | decide | omega) (by omega)
  have coq : (K b c d e f*B^(g+1)*p^(i+1)).Coprime q := by
    simp only [K,Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
    repeat' first | constructor | exact smallFactor hq (by first | decide | omega) (by omega)
  have split : sigma 1 (x*q^(j+1)) = y*ps q (j+1) := by
    unfold x y
    rw [prod_sigma (coq.pow_right _),prod_sigma (cop.pow_right _),prod_sigma (coB.pow_right _),
      ps_sigma hB,ps_sigma hp,ps_sigma hq,sigK]
  let W := 13^b*19^c*23^d*31^e*59^f*B^g*p^i*q^(j+1)
  have ff : x*q^(j+1) = 155858235*B*p*W := by unfold x W K; ring
  have wp : 0 < W := by unfold W; positivity
  have qw : q ∣ W := dvd_mul_of_dvd_right (dvd_pow_self q (Nat.succ_ne_zero j)) _
  have cert := cover155858235 hB hp hq low Bp pq qw wp
    (by rw [←ff]; exact size) (by rw [←ff];exact defic)
  obtain ⟨lim,cover⟩ := cert
  rw [←ff] at cover
  have mn : 155858235 ∣ x*q^(j+1) := by
    rw [ff]
    repeat' first | exact dvd_refl _ | apply dvd_mul_of_dvd_left
  have dv : 24 ∣ sigma 1 (x*q^(j+1)) := by
    rw [split]
    unfold y J
    repeat' first | exact dvd_refl _ | apply dvd_mul_of_dvd_left
  have ub := end_bound (j := j) hq (by omega) pos coq defic
  have high : sigma 1 (x*q^(j+1)) ≤ 2*(x*q^(j+1))+100000000*(B+1)*(p+1)*W := by
    rw [ff] at ub ⊢
    have bound : 155858235*B*p*W ≤ 10*(100000000*(B+1)*(p+1)*W) := by
      simp only [←mul_assoc]
      gcongr <;> first | decide | omega
    omega
  have nn := Nat.mul_pos pos (pow_pos q₀ (j+1))
  have ex := tiny_excess (n := x*q^(j+1)) weird cover ((by decide : 195 ∣ 155858235).trans mn) nn odd dv high
  have w := weak defic (dvd_mul_right x (q^(j+1))) (lt_mul_of_one_lt_right pos
    ((show 1 < q by omega).trans_le (Nat.le_self_pow (by omega) _)))
  unfold x at w
  rw [prod_sigma (cop.pow_right _),prod_sigma (coB.pow_right _),ps_sigma hp,ps_sigma hB,sigK] at w
  rw [split] at ex
  exact exclude59 hB lim cut (by omega) (by omega) size (less w) ex

-- The sorted-factor product follows the coordinate construction of PR 15985.
set_option maxHeartbeats 2500000 in
private lemma ordered {n : ℕ} (odd : Odd n) (h3 : 3 ∣ n) (card : n.primeFactors.card = 10)
    (no9 : ¬9 ∣ n) (h5 : 5 ∣ n) (no7 : ¬7 ∣ n) (no11 : ¬11 ∣ n) (h13 : 13 ∣ n)
    (v5 : n.factorization 5 = 1) :
    ∃ P D T B p r q b c d e f g i j : ℕ,
      P.Prime ∧ D.Prime ∧ T.Prime ∧ B.Prime ∧ p.Prime ∧ r.Prime ∧ q.Prime ∧
      17 ≤ P ∧ P+2 ≤ D ∧ D+2 ≤ T ∧ T+2 ≤ B ∧ B+2 ≤ p ∧ p+2 ≤ r ∧ r+2 ≤ q ∧
      n = 15*13^(b+1)*P^(c+1)*D^(d+1)*T^(e+1)*B^(f+1)*p^(g+1)*r^(i+1)*q^(j+1) := by
  let L := n.primeFactors.sort
  have len : L.length = 10 := by simpa [L] using card
  have ordered : L.Pairwise (· < ·) := n.primeFactors.sortedLT_sort.pairwise
  have facts (z : ℕ) (hz : z ∈ L) : z.Prime ∧ Odd z ∧ 0 < n.factorization z ∧ z ∣ n := by
    have hm : z ∈ n.primeFactors := by simpa [L] using hz
    have prime := Nat.prime_of_mem_primeFactors hm
    have dv := Nat.dvd_of_mem_primeFactors hm
    exact ⟨prime,odd.of_dvd_nat dv,prime.factorization_pos_of_dvd odd.pos.ne' dv,dv⟩
  have mem (z : ℕ) (hp : z.Prime) (hd : z ∣ n) : z ∈ L :=
    by simpa [L] using (Nat.mem_primeFactors.mpr ⟨hp,hd,odd.pos.ne'⟩)
  have prod : (L.map (fun z => z ^ n.factorization z)).prod = n := by
    rw [←List.prod_toFinset _ (Finset.sort_nodup _ _),Finset.sort_toFinset]
    exact (Nat.prod_primeFactors_pow_factorization odd.pos.ne').symm
  have shape (xs : List ℕ) (h : xs.length = 10) : ∃ a u v P D T B p r q, xs = [a,u,v,P,D,T,B,p,r,q] := by
    obtain _ | ⟨a,xs⟩ := xs
    · simp at h
    obtain _ | ⟨u,xs⟩ := xs
    · simp at h
    obtain _ | ⟨v,xs⟩ := xs
    · simp at h
    obtain _ | ⟨P,xs⟩ := xs
    · simp at h
    obtain _ | ⟨D,xs⟩ := xs
    · simp at h
    obtain _ | ⟨T,xs⟩ := xs
    · simp at h
    obtain _ | ⟨B,xs⟩ := xs
    · simp at h
    obtain _ | ⟨p,xs⟩ := xs
    · simp at h
    obtain ⟨r,q,rfl⟩ := List.length_eq_two.mp (by simpa using h : xs.length = 2)
    exact ⟨a,u,v,P,D,T,B,p,r,q,rfl⟩
  obtain ⟨a,u,v,P,D,T,B,p,r,q,orderEq⟩ := shape L len
  have m3 := mem 3 (by decide) h3
  have m5 := mem 5 (by decide) h5
  have m13 := mem 13 (by decide) h13
  rw [orderEq] at ordered m3 m5 m13 prod facts
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m3 m5 m13
  obtain ⟨ha,oa,ea,da⟩ := facts a (by simp)
  obtain ⟨hu,ou,eu,du⟩ := facts u (by simp)
  obtain ⟨hv,ov,ev,dv⟩ := facts v (by simp)
  obtain ⟨hP,oP,eP,dP⟩ := facts P (by simp)
  obtain ⟨hD,oD,eD,dD⟩ := facts D (by simp)
  obtain ⟨hT,oT,eT,dT⟩ := facts T (by simp)
  obtain ⟨hB,oB,eB,dB⟩ := facts B (by simp)
  obtain ⟨hp,op,ep,dp⟩ := facts p (by simp)
  obtain ⟨hr,or,er,dr⟩ := facts r (by simp)
  obtain ⟨hq,oq,eq,dq⟩ := facts q (by simp)
  have orda := (List.pairwise_cons.mp ordered).1 u (by simp)
  replace ordered := (List.pairwise_cons.mp ordered).2
  have ordu := (List.pairwise_cons.mp ordered).1 v (by simp)
  replace ordered := (List.pairwise_cons.mp ordered).2
  have ordv := (List.pairwise_cons.mp ordered).1 P (by simp)
  replace ordered := (List.pairwise_cons.mp ordered).2
  have ordP := (List.pairwise_cons.mp ordered).1 D (by simp)
  replace ordered := (List.pairwise_cons.mp ordered).2
  have ordD := (List.pairwise_cons.mp ordered).1 T (by simp)
  replace ordered := (List.pairwise_cons.mp ordered).2
  have ordT := (List.pairwise_cons.mp ordered).1 B (by simp)
  replace ordered := (List.pairwise_cons.mp ordered).2
  have ordB := (List.pairwise_cons.mp ordered).1 p (by simp)
  replace ordered := (List.pairwise_cons.mp ordered).2
  have ordp := (List.pairwise_cons.mp ordered).1 r (by simp)
  replace ordered := (List.pairwise_cons.mp ordered).2
  have ordr := (List.pairwise_cons.mp ordered).1 q (by simp)
  replace ordered := (List.pairwise_cons.mp ordered).2
  have gap {m r : ℕ} (om : Odd m) (oddR : Odd r) (lt : m < r) : m+2 ≤ r := by
    obtain ⟨a,ha⟩ := om
    obtain ⟨b,hb⟩ := oddR
    omega
  have gapa := gap oa ou orda
  have gapu := gap ou ov ordu
  have gapv := gap ov oP ordv
  have gapP := gap oP oD ordP
  have gapD := gap oD oT ordD
  have gapT := gap oT oB ordT
  have gapB := gap oB op ordB
  have gapp := gap op or ordp
  have gapr := gap or oq ordr
  have aa : a = 3 := by
    obtain ⟨u,e⟩ := oa
    have := ha.one_lt
    omega
  have uu : u = 5 := by omega
  have vv : v = 13 := by
    obtain ⟨w,h⟩ := ov
    have v7 : v ≠ 7 := fun h => no7 (h ▸ dv)
    have v11 : v ≠ 11 := fun h => no11 (h ▸ dv)
    have v9 : v ≠ 9 := fun h => no9 (h ▸ dv)
    omega
  subst a u v
  have minP : 17 ≤ P := by
    obtain ⟨w,h⟩ := oP
    have p15 : P ≠ 15 := fun h => (by decide : ¬Nat.Prime 15) (h ▸ hP)
    omega
  have val3 : n.factorization 3 = 1 := by
    have small : ¬2 ≤ n.factorization 3 := fun h => no9
      (((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization odd.pos.ne').mpr h)
    omega
  obtain ⟨b,vv⟩ := Nat.exists_eq_succ_of_ne_zero ev.ne'
  obtain ⟨c,vP⟩ := Nat.exists_eq_succ_of_ne_zero eP.ne'
  obtain ⟨d,vD⟩ := Nat.exists_eq_succ_of_ne_zero eD.ne'
  obtain ⟨e,vT⟩ := Nat.exists_eq_succ_of_ne_zero eT.ne'
  obtain ⟨f,vB⟩ := Nat.exists_eq_succ_of_ne_zero eB.ne'
  obtain ⟨g,vp⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
  obtain ⟨i,vr⟩ := Nat.exists_eq_succ_of_ne_zero er.ne'
  obtain ⟨j,vq⟩ := Nat.exists_eq_succ_of_ne_zero eq.ne'
  refine ⟨P,D,T,B,p,r,q,b,c,d,e,f,g,i,j,hP,hD,hT,hB,hp,hr,hq,minP,gapP,gapD,gapT,gapB,gapp,gapr,?_⟩
  refine prod.symm.trans ?_
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,val3,v5,
    vv,vP,vD,vT,vB,vp,vr,vq,Nat.succ_eq_add_one,pow_one]
  ring

private abbrev Fit (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private abbrev Tail (ys : List (ℕ × ℕ)) (k : ℕ) :=
  ys.foldr (fun x rest t => t ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1+2))
    (fun _ : ℕ => True) k

private def Full (zs : List (ℕ × ℕ)) : Prop :=
  ((∀ x ∈ zs, x.1.Prime) ∧ zs.Pairwise (fun x y => x.1 < y.1)) ∧
    let n := (zs.map fun x => x.1 ^ x.2).prod
    n < 10^21 ∧ n.Weird ∧ (∀ d ∈ n.properDivisors, d.Deficient)

private def Closed (ss : List (ℕ × ℕ × Bool)) (k m : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    List.Forall₂ Fit ss xs ∧ Tail ys k ∧ ys.length = m →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun x => x.1 ^ x.2).prod
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private lemma close {ss k m} (h : Closed ss k m) (xs ys : List (ℕ × ℕ))
    (all : Full (xs++ys)) (match₁ : List.Forall₂ Fit ss xs) (tail : Tail ys k) (len : ys.length = m) : False :=
  h xs ys ⟨match₁,tail,len⟩ all.1 all.2.1 all.2.2.1 all.2.2.2

set_option maxHeartbeats 2500000 in
private lemma reconstruct
    (c1 : Closed [(3,1,true),(5,1,true),(13,1,false)] 21 7)
    (c2 : Closed [(3,1,true),(5,1,true),(13,1,false),(19,1,false)] 25 6)
    (c3 : Closed [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(23,1,false)] 33 5)
    (c4 : Closed [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(23,1,false),(31,1,false),(43,1,false)] 45 3)
    (c5 : Closed [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(23,1,false),(31,1,false),(47,1,false)] 49 3)
    (c6 : Closed [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(23,1,false),(31,1,false),(53,1,false)] 55 3)
    (c7 : Closed [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(23,1,false),(31,1,false)] 61 4)
    (c8 : Closed [(3,1,true),(5,1,true),(13,1,true),(19,1,false),(23,1,false),(31,1,false),(59,1,false)] 183 3)
    {n : ℕ} (size : n < 10^21) (odd : Odd n) (ab : n.Abundant)
    (defic : ∀ d ∈ n.properDivisors, d.Deficient) (h3 : 3 ∣ n)
    (card : n.primeFactors.card = 10) (no9 : ¬9 ∣ n) (h5 : 5 ∣ n) (no7 : ¬7 ∣ n)
    (no11 : ¬11 ∣ n) (h13 : 13 ∣ n) (v5 : n.factorization 5 = 1) : n.Pseudoperfect := by
  by_contra bad
  have weird : n.Weird := ⟨ab,bad⟩
  obtain ⟨P,D,T,B,p,r,q,b,c,d,e,f,g,i,j,hP,hD,hT,hB,hp,hr,hq,lo,PD,DT,TB,Bp,pr,rq,eq⟩ :=
    ordered odd h3 card no9 h5 no7 no11 h13 v5
  clear h3 card no9 h5 no7 no11 h13 v5 bad ab
  rw [eq] at size odd weird defic
  clear eq n
  have all : Full [(3,1),(5,1),(13,b+1),(P,c+1),(D,d+1),(T,e+1),(B,f+1),(p,g+1),(r,i+1),(q,j+1)] := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
      repeat' first | apply And.intro | assumption | decide
    · simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
        implies_true,and_true]
      repeat' first | apply And.intro | exact List.Pairwise.nil | exact True.intro | omega
    · simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,pow_one,←mul_assoc]
      exact ⟨size,weird,defic⟩
  have oddP := hP.odd_of_ne_two (by omega)
  have oddD := hD.odd_of_ne_two (by omega)
  have oddT := hT.odd_of_ne_two (by omega)
  have oddB := hB.odd_of_ne_two (by omega)
  have oddp := hp.odd_of_ne_two (by omega)
  have oddr := hr.odd_of_ne_two (by omega)
  have oddq := hq.odd_of_ne_two (by omega)
  by_cases bigP : 21 ≤ P
  · refine close c1 [(3,1),(5,1),(13,b+1)] [(P,c+1),(D,d+1),(T,e+1),(B,f+1),(p,g+1),(r,i+1),(q,j+1)] all ?_ ?_ rfl
    · repeat' first | apply List.Forall₂.cons | exact List.Forall₂.nil
      all_goals norm_num [Fit]
    · simp only [Tail,List.foldr_cons,List.foldr_nil]
      repeat' first | apply And.intro | assumption | exact True.intro | omega
  have patP : P = 17 ∨ P = 19 := by
    interval_cases P <;> first | decide | norm_num at hP
  rcases patP with rfl|rfl
  · exact finish17 hD hT hB hp hr hq PD DT TB Bp pr rq size odd weird defic
  by_cases bigD : 25 ≤ D
  · refine close c2 [(3,1),(5,1),(13,b+1),(19,c+1)] [(D,d+1),(T,e+1),(B,f+1),(p,g+1),(r,i+1),(q,j+1)] all ?_ ?_ rfl
    · repeat' first | apply List.Forall₂.cons | exact List.Forall₂.nil
      all_goals norm_num [Fit]
    · simp only [Tail,List.foldr_cons,List.foldr_nil]
      repeat' first | apply And.intro | assumption | exact True.intro | omega
  have patD : D = 23 := by
    interval_cases D <;> first | decide | norm_num at hD
  subst D
  by_cases bigT : 33 ≤ T
  · refine close c3 [(3,1),(5,1),(13,b+1),(19,c+1),(23,d+1)] [(T,e+1),(B,f+1),(p,g+1),(r,i+1),(q,j+1)] all ?_ ?_ rfl
    · repeat' first | apply List.Forall₂.cons | exact List.Forall₂.nil
      all_goals norm_num [Fit]
    · simp only [Tail,List.foldr_cons,List.foldr_nil]
      repeat' first | apply And.intro | assumption | exact True.intro | omega
  have patT : T = 29 ∨ T = 31 := by
    interval_cases T <;> first | decide | norm_num at hT
  rcases patT with rfl|rfl
  · exact finish29 hB hp hr hq TB Bp pr rq size odd weird defic
  by_cases bigB : 61 ≤ B
  · refine close c7 [(3,1),(5,1),(13,b+1),(19,c+1),(23,d+1),(31,e+1)] [(B,f+1),(p,g+1),(r,i+1),(q,j+1)] all ?_ ?_ rfl
    · repeat' first | apply List.Forall₂.cons | exact List.Forall₂.nil
      all_goals norm_num [Fit]
    · simp only [Tail,List.foldr_cons,List.foldr_nil]
      repeat' first | apply And.intro | assumption | exact True.intro | omega
  have patB : B = 37 ∨ B = 41 ∨ B = 43 ∨ B = 47 ∨ B = 53 ∨ B = 59 := by
    interval_cases B <;> first | decide | norm_num at hB
  rcases patB with rfl|rfl|rfl|rfl|rfl|rfl
  · let R := 13^b*19^c*23^d*31^e*37^f*p^(g+1)*r^(i+1)
    have p₀ := hp.pos
    have r₀ := hr.pos
    have eq : 15*13^(b+1)*19^(c+1)*23^(d+1)*31^(e+1)*37^(f+1)*p^(g+1)*r^(i+1)*q^(j+1) = 97741605*(R*q^(j+1)) := by unfold R;ring
    rw [eq] at defic
    have pos : 0 < R := by unfold R; positivity
    have ln : 1 < R*q^(j+1) := (hq.one_lt.trans_le (Nat.le_self_pow (by omega : j+1 ≠ 0) _)).trans_le
      (Nat.le_mul_of_pos_left _ pos)
    have impossible := weak defic (dvd_mul_right 97741605 _) (lt_mul_of_one_lt_right (by decide) ln)
    rw [show 97741605 = 3*5*13*19*23*31*37 by decide,prod_sigma (by decide),prod_sigma (by decide),prod_sigma (by decide),prod_sigma (by decide),prod_sigma (by decide),prod_sigma (by decide),
      sigma_prime (by decide : Nat.Prime 3),sigma_prime (by decide : Nat.Prime 5),sigma_prime (by decide : Nat.Prime 13),sigma_prime (by decide : Nat.Prime 19),sigma_prime (by decide : Nat.Prime 23),sigma_prime (by decide : Nat.Prime 31),sigma_prime (by decide : Nat.Prime 37)] at impossible
    exact (by decide : ¬196116480 < 2*97741605) impossible
  · let R := 13^b*19^c*23^d*31^e*41^f*p^(g+1)*r^(i+1)
    have p₀ := hp.pos
    have r₀ := hr.pos
    have eq : 15*13^(b+1)*19^(c+1)*23^(d+1)*31^(e+1)*41^(f+1)*p^(g+1)*r^(i+1)*q^(j+1) = 108308265*(R*q^(j+1)) := by unfold R;ring
    rw [eq] at defic
    have pos : 0 < R := by unfold R; positivity
    have ln : 1 < R*q^(j+1) := (hq.one_lt.trans_le (Nat.le_self_pow (by omega : j+1 ≠ 0) _)).trans_le
      (Nat.le_mul_of_pos_left _ pos)
    have impossible := weak defic (dvd_mul_right 108308265 _) (lt_mul_of_one_lt_right (by decide) ln)
    rw [show 108308265 = 3*5*13*19*23*31*41 by decide,prod_sigma (by decide),prod_sigma (by decide),prod_sigma (by decide),prod_sigma (by decide),prod_sigma (by decide),prod_sigma (by decide),
      sigma_prime (by decide : Nat.Prime 3),sigma_prime (by decide : Nat.Prime 5),sigma_prime (by decide : Nat.Prime 13),sigma_prime (by decide : Nat.Prime 19),sigma_prime (by decide : Nat.Prime 23),sigma_prime (by decide : Nat.Prime 31),sigma_prime (by decide : Nat.Prime 41)] at impossible
    exact (by decide : ¬216760320 < 2*108308265) impossible
  · refine close c4 [(3,1),(5,1),(13,b+1),(19,c+1),(23,d+1),(31,e+1),(43,f+1)] [(p,g+1),(r,i+1),(q,j+1)] all ?_ ?_ rfl
    · repeat' first | apply List.Forall₂.cons | exact List.Forall₂.nil
      all_goals norm_num [Fit]
    · simp only [Tail,List.foldr_cons,List.foldr_nil]
      repeat' first | apply And.intro | assumption | exact True.intro | omega
  · refine close c5 [(3,1),(5,1),(13,b+1),(19,c+1),(23,d+1),(31,e+1),(47,f+1)] [(p,g+1),(r,i+1),(q,j+1)] all ?_ ?_ rfl
    · repeat' first | apply List.Forall₂.cons | exact List.Forall₂.nil
      all_goals norm_num [Fit]
    · simp only [Tail,List.foldr_cons,List.foldr_nil]
      repeat' first | apply And.intro | assumption | exact True.intro | omega
  · refine close c6 [(3,1),(5,1),(13,b+1),(19,c+1),(23,d+1),(31,e+1),(53,f+1)] [(p,g+1),(r,i+1),(q,j+1)] all ?_ ?_ rfl
    · repeat' first | apply List.Forall₂.cons | exact List.Forall₂.nil
      all_goals norm_num [Fit]
    · simp only [Tail,List.foldr_cons,List.foldr_nil]
      repeat' first | apply And.intro | assumption | exact True.intro | omega
  · by_cases lim : b = 0 → 183 ≤ p → False
    · exact finish59 hp hr hq Bp pr rq (by intro hb; exact lt_of_not_ge (lim hb)) size odd weird defic
    have h0 : b = 0 := by by_contra t;exact lim (fun a => (t a).elim)
    have ge : 183 ≤ p := by by_contra t;exact lim (fun _ => t)
    subst b
    refine close c8 [(3,1),(5,1),(13,1),(19,c+1),(23,d+1),(31,e+1),(59,f+1)] [(p,g+1),(r,i+1),(q,j+1)] all ?_ ?_ rfl
    · repeat' first | apply List.Forall₂.cons | exact List.Forall₂.nil
      all_goals norm_num [Fit]
    · simp only [Tail,List.foldr_cons,List.foldr_nil]
      repeat' first | apply And.intro | assumption | exact True.intro | omega

end Reconstruct

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  rintro ⟨a,b,c,d,e,f,g,h⟩ n size odd ab defic h3 card no9 h5 no7 _ no11 h13 v5
  exact Reconstruct.reconstruct a b c d e f g h size odd ab defic h3 card no9 h5 no7 no11 h13 v5
