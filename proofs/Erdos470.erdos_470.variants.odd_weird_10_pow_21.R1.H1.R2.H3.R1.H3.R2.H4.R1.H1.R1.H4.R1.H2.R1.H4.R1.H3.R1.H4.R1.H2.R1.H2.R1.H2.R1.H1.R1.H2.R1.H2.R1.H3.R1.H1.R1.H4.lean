import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1

/- In the divisors of 3^4·5²·37·43, a seed of 26 weights represents
all sums up to 2609993 apart from 2, 7, 11 and 22. Unscaled residues
allow the interval to grow with every repeated factor. The size bound
allows the remaining four prime powers to be introduced one at a time.

For a missing sum z, split n=mx after the 43-power and test the necessary
congruence σ(m) ∣ 2mx+z with x < 10^21/m. Split off a further prime
power only when divisibility, modular multipliers, deficiency and Euler's
upper bound have all failed to exclude the prefix. -/

namespace OMA.Weird8143
open Finset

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
private def blocks (m s c z : ℕ) : Prop :=
  0 < (c*z)%s ∧ (c*(2*m))%s * (10^21/m) + (c*z)%s < s

private instance (m s c z : ℕ) : Decidable (blocks m s c z) := by unfold blocks; infer_instance

-- The inverse is used only to find witnesses. The modular equalities are checked below.
private def inv (a b : ℕ) : ℕ :=
  if h : 1 < a then b - (inv (b%a) a * b - 1) / a else 1
termination_by a
decreasing_by exact Nat.mod_lt _ (by omega)

private theorem first_power {p i : ℕ} (hp : p.Prime) : p ≤ p^(i+1) := by
  simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ i+1)

private def gaps := [2,7,11,22]

private def blocked (m g : ℕ) : Bool :=
  let d := (2*m).gcd g
  let w := g/d
  let v := inv ((2*m/d)%w) w
  gaps.all (fun z => decide (¬d ∣ z)) ||
    (List.range 5).any fun j => gaps.all fun z => decide (blocks m g (v+j*w) z)

private def prune (n t m g : ℕ) : Prop :=
  10^21 ≤ m*t^n ∨ g*t^n ≤ 2*m*(t-1)^n

private instance (n t m g : ℕ) : Decidable (prune n t m g) := by unfold prune; infer_instance

private def valid (p : ℕ) := p%2 ≠ 0 ∧ p%3 ≠ 0 ∧ p%5 ≠ 0 ∧ p%7 ≠ 0

private instance (p : ℕ) : Decidable (valid p) := by unfold valid; infer_instance

private def cap (k : ℕ) := if k=0 then 282 else if k=1 then 332 else 211

private def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,t,m,g => decide (prune 1 t m g) || decide (2*m ≤ g) || blocked m g
  | k+1,t,m,g => decide (prune (k+2) t m g) || decide (2*m ≤ g) || blocked m g ||
    (decide (prune (k+2) (cap k) m g) && (List.range (cap k)).all fun p =>
      decide (p < t ∨ ¬valid p) || (List.range 4).all fun j => scan k (p+2) (m*p^(j+1)) (g*geom p (j+1)))

private def mass (a b c : ℕ) := 81*5^(a+2)*37^(b+1)*43^(c+1)
private def coeff (a b c : ℕ) := 121*geom 5 (a+2)*geom 37 (b+1)*geom 43 (c+1)

private def stage : Bool :=
  (List.range 11).all fun a => (List.range 5).all fun b => (List.range 5).all fun c => scan 3 71 (mass a b c) (coeff a b c)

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
    (lt : m*x < 10^21) (eq : g*y = 2*(m*x)+z) (hz : z ∈ gaps) (ok : blocked m g = true) : False := by
  unfold blocked at ok
  dsimp only at ok
  rcases Bool.or_eq_true_iff.mp ok with no|some
  · have nd := of_decide_eq_true (List.all_eq_true.mp no z hz)
    have u : (2*m).gcd g ∣ 2*(m*x) := by
      rw [← mul_assoc]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _
    exact nd ((Nat.dvd_add_right u).mp (eq ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) y))
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp some
  exact reject (of_decide_eq_true (List.all_eq_true.mp hj z hz)) pos lt (eq ▸ dvd_mul_right g y)

private def Ratio (n p x y : ℕ) : Prop :=
  ∀ u : ℕ, 1 ≤ u → u ≤ p → u^n ≤ x ∧ y*(u-1)^n ≤ x*u^n

private theorem ratio_last {p : ℕ} (hp : p.Prime) (i : ℕ) :
    Ratio 1 p (p^(i+1)) (geom p (i+1)) := by
  intro u low hi
  simp only [pow_one]
  exact ⟨hi.trans (first_power hp),geom_le hi low _⟩

private theorem ratio_cons {p q n x y : ℕ} (hp : p.Prime) (pq : p ≤ q)
    (i : ℕ) (h : Ratio n q x y) : Ratio (n+1) p (p^(i+1)*x) (geom p (i+1)*y) := by
  intro u low hi
  obtain ⟨size,rt⟩ := h u low (hi.trans pq)
  rw [pow_succ' u n,pow_succ' (u-1) n]
  exact ⟨Nat.mul_le_mul (hi.trans (first_power hp)) size, mul_bound (geom_le hi low _) rt⟩

private theorem survives {n p t m g x y z : ℕ} (tl : 2 ≤ t) (tp : t ≤ p)
    (lt : m*x < 10^21) (eq : g*y = 2*(m*x)+z) (pos : 0 < z) (h : Ratio n p x y) :
    ¬prune n t m g := by
  obtain ⟨size,rt⟩ := h t (by omega) tp
  rintro (l|l)
  · exact lt.not_ge (l.trans (Nat.mul_le_mul_left m size))
  have H := Nat.mul_le_mul_left g rt
  have K := Nat.mul_le_mul_right x l
  rw [← mul_assoc,eq,← mul_assoc g, mul_right_comm g x] at H
  rw [mul_right_comm (2*m),mul_assoc 2 m] at K
  exact (Nat.mul_lt_mul_of_pos_right (by omega : 2*(m*x) < 2*(m*x)+z)
    (pow_pos (by omega : 0 < t-1) n)).not_ge (H.trans K)

private theorem isvalid {p : ℕ} (hp : p.Prime) (lo : 29 ≤ p) : valid p := by
  have aux : ∀ d : ℕ, 2 ≤ d → d < p → p%d ≠ 0 := by
    intro d a b h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with e|e <;> omega
  exact ⟨aux 2 (by decide) (by omega),aux 3 (by decide) (by omega),
    aux 5 (by decide) (by omega),aux 7 (by decide) (by omega)⟩

private theorem advance {k m g p t x y z : ℕ} (pos : 0 < m) (df : g < 2*m) (tp : t ≤ p) (lo : 29 ≤ t)
    (hp : p.Prime) (hz : z ∈ gaps) (lt : m*x < 10^21) (eq : g*y = 2*(m*x)+z)
    (rt : Ratio (k+2) p x y) (check : scan (k+1) t m g = true) {i : ℕ} (hi : i < 4) :
    scan k (p+2) (m*p^(i+1)) (g*geom p (i+1)) = true := by
  have zp : 0 < z := (show ∀ v ∈ gaps, 0 < v by decide) z hz
  rw [scan] at check
  rcases Bool.or_eq_true_iff.mp check with bad|check
  · rcases Bool.or_eq_true_iff.mp bad with a|b
    · rcases Bool.or_eq_true_iff.mp a with a|a
      · exact (survives (by omega : 2 ≤ t) tp lt eq zp rt (of_decide_eq_true a)).elim
      · exact (df.not_ge (of_decide_eq_true a)).elim
    · exact (unblock pos lt eq hz b).elim
  obtain ⟨bd,all⟩ := Bool.and_eq_true_iff.mp check
  have pu : p < cap k := by
    by_contra! h
    exact survives (by unfold cap; split_ifs <;> decide : 2 ≤ cap k) h lt eq zp rt (of_decide_eq_true bd)
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all p (List.mem_range.mpr pu)) with small|powers
  · exact ((of_decide_eq_true small).elim tp.not_gt (fun h => h (isvalid hp (lo.trans tp)))).elim
  exact List.all_eq_true.mp powers i (List.mem_range.mpr hi)

set_option maxHeartbeats 900000 in
private theorem tiny {a b c d i j l t s p q z : ℕ} (ht : t.Prime) (nt : 71 ≤ t) (hs : s.Prime) (ts : t+2 ≤ s) (hp : p.Prime) (sp : s+2 ≤ p)
    (hq : q.Prime) (pq : p+2 ≤ q) (hz : z ∈ gaps)
    (df : coeff a b c < 2*mass a b c)
    (df0 : coeff a b c*geom t (d+1) < 2*(mass a b c*t^(d+1)))
    (df1 : coeff a b c*geom t (d+1)*geom s (i+1) < 2*(mass a b c*t^(d+1)*s^(i+1)))
    (df2 : coeff a b c*geom t (d+1)*geom s (i+1)*geom p (j+1) < 2*(mass a b c*t^(d+1)*s^(i+1)*p^(j+1)))
    (lt : mass a b c*t^(d+1)*s^(i+1)*p^(j+1)*q^(l+1) < 10^21)
    (eq : coeff a b c*geom t (d+1)*geom s (i+1)*geom p (j+1)*geom q (l+1) =
      2*(mass a b c*t^(d+1)*s^(i+1)*p^(j+1)*q^(l+1))+z) : False := by
  have size : 5^a*37^b*43^c*t^d*s^i*p^j*q^l < 12214380 := by
    by_contra! bad
    apply lt.not_ge
    calc
      10^21 ≤ 3221775*(71*71*71*71)*12214380 := by decide
      _ ≤ 3221775*(t*s*p*q)*(5^a*37^b*43^c*t^d*s^i*p^j*q^l) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul nt (by omega)) (by omega)) (by omega))) bad
      _ = _ := by unfold mass; ring
  have tt := ht.pos
  have ss := hs.pos
  have pp := hp.pos
  have qp := hq.pos
  have ha₀ : a < 11 := by
    by_contra! bad
    have dv : 5^a ∣ 5^a*37^b*43^c*t^d*s^i*p^j*q^l := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _) _) _)
    exact size.not_ge (le_trans (by decide : 12214380 ≤ 5^11)
      ((Nat.pow_le_pow_left (by omega : 5 ≤ 5) 11).trans
        ((Nat.pow_le_pow_right (by positivity) bad).trans (Nat.le_of_dvd (by positivity) dv))))
  have hb₀ : b < 5 := by
    by_contra! bad
    have dv : 37^b ∣ 5^a*37^b*43^c*t^d*s^i*p^j*q^l := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _) _) _) _)
    exact size.not_ge (le_trans (by decide : 12214380 ≤ 37^5)
      ((Nat.pow_le_pow_left (by omega : 37 ≤ 37) 5).trans
        ((Nat.pow_le_pow_right (by positivity) bad).trans (Nat.le_of_dvd (by positivity) dv))))
  have hc₀ : c < 5 := by
    by_contra! bad
    have dv : 43^c ∣ 5^a*37^b*43^c*t^d*s^i*p^j*q^l := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _) _) _)
    exact size.not_ge (le_trans (by decide : 12214380 ≤ 43^5)
      ((Nat.pow_le_pow_left (by omega : 43 ≤ 43) 5).trans
        ((Nat.pow_le_pow_right (by positivity) bad).trans (Nat.le_of_dvd (by positivity) dv))))
  have hd₀ : d < 4 := by
    by_contra! bad
    have dv : t^d ∣ 5^a*37^b*43^c*t^d*s^i*p^j*q^l := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _) _)
    exact size.not_ge (le_trans (by decide : 12214380 ≤ 71^4)
      ((Nat.pow_le_pow_left (by omega : 71 ≤ t) 4).trans
        ((Nat.pow_le_pow_right (by positivity) bad).trans (Nat.le_of_dvd (by positivity) dv))))
  have hi₀ : i < 4 := by
    by_contra! bad
    have dv : s^i ∣ 5^a*37^b*43^c*t^d*s^i*p^j*q^l := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _)
    exact size.not_ge (le_trans (by decide : 12214380 ≤ 71^4)
      ((Nat.pow_le_pow_left (by omega : 71 ≤ s) 4).trans
        ((Nat.pow_le_pow_right (by positivity) bad).trans (Nat.le_of_dvd (by positivity) dv))))
  have hj₀ : j < 4 := by
    by_contra! bad
    have dv : p^j ∣ 5^a*37^b*43^c*t^d*s^i*p^j*q^l := (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
    exact size.not_ge (le_trans (by decide : 12214380 ≤ 71^4)
      ((Nat.pow_le_pow_left (by omega : 71 ≤ p) 4).trans
        ((Nat.pow_le_pow_right (by positivity) bad).trans (Nat.le_of_dvd (by positivity) dv))))
  have h1 := List.all_eq_true.mp cert a (List.mem_range.mpr ha₀)
  have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr hb₀)
  have h3 := List.all_eq_true.mp h2 c (List.mem_range.mpr hc₀)
  have r1 := ratio_last hq l
  have r2 := ratio_cons hp (by omega : p ≤ q) j r1
  have r3 := ratio_cons hs (by omega : s ≤ p) i r2
  have r4 := ratio_cons ht (by omega : t ≤ s) d r3
  have low : 0 < mass a b c := by unfold mass; positivity
  have h4 := advance low df nt (by decide) ht hz (by simpa only [mul_assoc] using lt)
    (by simpa only [mul_assoc] using eq) r4 h3 hd₀
  have pos : 0 < mass a b c*t^(d+1) := by unfold mass; positivity
  have w2 := advance pos df0 ts (by omega) hs hz (by simpa only [mul_assoc] using lt)
    (by simpa only [mul_assoc] using eq) r3 h4 hi₀
  have mp : 0 < mass a b c*t^(d+1)*s^(i+1) := by positivity
  have w3 := advance mp df1 sp (by omega) hp hz (by simpa only [mul_assoc] using lt)
    (by simpa only [mul_assoc] using eq) r2 w2 hj₀
  rw [scan] at w3
  rcases Bool.or_eq_true_iff.mp w3 with bad|b
  · rcases Bool.or_eq_true_iff.mp bad with bad|bad
    · exact survives (by omega) pq lt eq ((show ∀ v ∈ gaps, 0 < v by decide) z hz) r1 (of_decide_eq_true bad)
    exact df2.not_ge (of_decide_eq_true bad)
  exact unblock (by positivity) lt eq hz b

private def allowed (z : ℕ) := z ≠ 2 ∧ z ≠ 7 ∧ z ≠ 11 ∧ z ≠ 22

private instance (z : ℕ) : Decidable (allowed z) := by unfold allowed; infer_instance

private theorem large {z : ℕ} (h : 35 < z) : allowed z := by unfold allowed; omega

private def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, z ≤ n → allowed z → ∃ T ⊆ A, ∑ x ∈ T, x = z

private theorem lift {A p n : ℕ} (ha : Covers A.properDivisors n)
    (hp : p.Prime) (hc : A.Coprime p) (gap : 2*p+35 ≤ n) (i : ℕ) :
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
    let b := (z-36)/p
    have prev : ∃ y, y ≤ b ∧ b ≤ y+1 ∧ allowed y := by
      by_cases h : 35 < b
      · exact ⟨b,le_rfl,by omega,large h⟩
      obtain ⟨y,_,hy⟩ := (show ∀ k ∈ range 36, ∃ y ∈ range 36, y ≤ k ∧ k ≤ y+1 ∧ allowed y by
        decide +kernel) b (mem_range.mpr (by omega))
      exact ⟨y,hy⟩
    obtain ⟨y,yt⟩ := prev
    have bh : b*p ≤ z-36 := Nat.div_mul_le_self _ _
    have bl : z-36 < b*p+p := Nat.lt_div_mul_add (a := z-36) hp.pos
    have yh := (Nat.mul_le_mul_right p yt.1).trans bh
    have yl := Nat.mul_le_mul_right p yt.2.1
    rw [add_mul, one_mul] at yl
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
  | n, prev, d :: L => decide (prev < d ∧ d ∣ m ∧ d < m ∧ d+35 ≤ n) && grow m t (n+d) d L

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
    (gap : 4*(2*p+35) ≤ 3*m) (i : ℕ) : Scaled (m*p^i) := by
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

private theorem seed : Scaled 3221775 := by
  exact start (k:=142) (n:=2609993) (last:=43) (L:=[1, 3, 5, 9, 15, 25, 27, 37, 43])
    (D:=[81, 185, 333, 675, 1161, 2025, 3483, 7955, 14985, 29025, 42957, 87075, 128871, 214785, 357975, 644355, 1073925]) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private def reserved (p : ℕ) : List ℕ :=
  if p=5 then [1,3,9]
  else if p=37 then [1,3,5,9,15,25,27]
  else [1,3,5,9,15,25,27,37]

private def pair (m p : ℕ) : Prop :=
  0 < p ∧ 31*p ≤ 3*m/4 ∧ (reserved p).Nodup ∧
    (∀ d ∈ reserved p, d ∣ m ∧ d < m ∧ ¬ p ∣ d) ∧
    (∀ r ∈ range p, ∃ j ∈ range 6, possible (reserved p) (r+j*p) = true)

private instance (m p : ℕ) : Decidable (pair m p) := by unfold pair; infer_instance

private theorem repeat_base {A m p : ℕ} (h : pair m p) (dv : m ∣ A) (np : 0 < A)
    (sc : Scaled A) : Scaled (A*p) := by
  obtain ⟨n,le,hc⟩ := sc
  obtain ⟨pp,lb,nd,rsv,sh⟩ := h
  refine ⟨n*p,by rw [← mul_assoc,← mul_assoc]; exact Nat.mul_le_mul_right _ le,?_⟩
  intro z hi ok
  have sub : A.properDivisors ⊆ (A*p).properDivisors := by
    intro d hd
    obtain ⟨a,b⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨a.trans (dvd_mul_right ..),b.trans_le (Nat.le_mul_of_pos_right _ pp)⟩
  by_cases hz : z ≤ n
  · obtain ⟨T,hT,eT⟩ := hc z hz ok
    exact ⟨T,hT.trans sub,eT⟩
  let r := z%p
  obtain ⟨v,hv,c⟩ := sh r (mem_range.mpr (Nat.mod_lt z pp))
  have yl : 31 ≤ z/p := (Nat.le_div_iff_mul_le pp).mpr (by have := Nat.le_of_dvd np dv; omega)
  have yu : z/p ≤ n := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self z p).trans hi) pp
  have vb := mem_range.mp hv
  have good : allowed (z/p-v) := by unfold allowed; omega
  obtain ⟨T,hT,eT⟩ := possible_sound nd c
  let y := z/p-v
  obtain ⟨U,hU,eU⟩ := hc y (by unfold y; omega) good
  have dis : Disjoint T (U.image (· * p)) := by
    refine disjoint_left.mpr ?_
    intro d hd h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact (rsv _ (List.mem_toFinset.mp (hT hd))).2.2 (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * p),union_subset ?_ ?_,?_⟩
  · intro d hd
    obtain ⟨dd,dl,_⟩ := rsv d (List.mem_toFinset.mp (hT hd))
    exact sub (Nat.mem_properDivisors.mpr ⟨dd.trans dv,dl.trans_le (Nat.le_of_dvd np dv)⟩)
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨dve,lt⟩ := Nat.mem_properDivisors.mp (hU hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dve p,Nat.mul_lt_mul_of_pos_right lt pp⟩
  · rw [sum_union dis, sum_image, eT]
    · rw [← sum_mul,eU,add_assoc,← add_mul,show v+y=z/p by unfold y; omega,mul_comm _ p]
      exact Nat.mod_add_div z p
    · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right pp e

private theorem repeat_powers {m p A : ℕ} (h : pair m p) (dv : m ∣ A) (np : 0 < A)
    (sc : Scaled A) (i : ℕ) : Scaled (A*p^i) := by
  have pp := h.1
  induction i with
  | zero => simpa using sc
  | succ i ih =>
    rw [pow_succ,← mul_assoc]
    exact repeat_base h (dv.trans (dvd_mul_right ..)) (by positivity) ih

private theorem base (a b c : ℕ) : Scaled (mass a b c) := by
  have h1 := repeat_powers (m:=3221775) (p:=5) (by decide +kernel) (dvd_refl _) (by decide) seed a
  have d1 := dvd_mul_right 3221775 (5^a)
  have h2 := repeat_powers (p:=37) (by decide +kernel) d1 (by positivity) h1 b
  have d2 := dvd_mul_of_dvd_left d1 (37^b)
  have h3 := repeat_powers (p:=43) (by decide +kernel) d2 (by positivity) h2 c
  rw [show mass a b c = 3221775*5^a*37^b*43^c by unfold mass; ring]
  exact h3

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

private theorem grow_tail {M s p q : ℕ} (lo : 196528275 ≤ M) (ts : 67 ≤ s)
    (sp : s < p) (pq : p < q) (bd : M*s*p*q < 10^21) :
    4*(2*s+35) ≤ 3*M ∧ 4*(2*p+35) ≤ 3*(M*s) ∧ 4*(2*q+35) ≤ 3*(M*s*p) := by
  have a : s ≤ 20000 := by
    by_contra! bad
    exact bd.not_ge (le_trans (by decide : 10^21 ≤ 196528275*20000*20000*20000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul lo (by omega)) (by omega)) (by omega)))
  have b : p ≤ 300000 := by
    by_contra! bad
    exact bd.not_ge (le_trans (by decide : 10^21 ≤ 196528275*67*300000*300000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul lo ts) (by omega)) (by omega)))
  have ms := Nat.mul_le_mul lo ts
  have msp := Nat.mul_le_mul ms (by omega : 67 ≤ p)
  have c : q ≤ 1200000000 := by
    by_contra! bad
    exact bd.not_ge (le_trans (by decide : 10^21 ≤ 196528275*67*67*1200000000)
      (Nat.mul_le_mul msp (by omega)))
  omega

set_option maxHeartbeats 1300000 in
private theorem not_weird {a b c d i j l t s p q : ℕ}
    (ht : t.Prime) (nt₀ : 69 ≤ t) (hs : s.Prime) (ts : t+2 ≤ s) (hp : p.Prime) (sp : s+2 ≤ p)
    (hq : q.Prime) (pq : p+2 ≤ q)
    (lt : mass a b c*t^(d+1)*s^(i+1)*p^(j+1)*q^(l+1) < 10^21)
    (hw : (mass a b c*t^(d+1)*s^(i+1)*p^(j+1)*q^(l+1)).Weird)
    (hd : ∀ d' ∈ (mass a b c*t^(d+1)*s^(i+1)*p^(j+1)*q^(l+1)).properDivisors, d'.Deficient) : False := by
  have nt : 71 ≤ t := by
    by_contra! bad
    exact (show ∀ v ∈ Ico 69 71, ¬ Nat.Prime v by decide) t (mem_Ico.mpr ⟨nt₀,bad⟩) ht
  let M := mass a b c
  let m := mass a b c*t^(d+1)
  let n := m*s^(i+1)*p^(j+1)*q^(l+1)
  have cop₀ : ∀ v, Nat.Prime v → 43 < v → M.Coprime v := by
    intro v hv v0
    refine coprime_step (by decide : Nat.Prime 43) hv (by omega) ?_ _
    refine coprime_step (by decide : Nat.Prime 37) hv (by omega) ?_ _
    refine coprime_step (by decide : Nat.Prime 5) hv (by omega) ?_ _
    exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
      (fun h => (by omega : 3<v).ne ((Nat.prime_dvd_prime_iff_eq (by decide) hv).mp h))).pow_left 4
  have ct := cop₀ t ht (by omega)
  have cop : ∀ v, Nat.Prime v → t < v → m.Coprime v := by
    intro v hv v0
    exact coprime_step ht hv v0 (cop₀ v hv (by omega)) (d+1)
  have cs := cop s hs (by omega)
  have cp := coprime_step hs hp (by omega) (cop p hp (by omega)) (i+1)
  have cq := coprime_step hp hq (by omega) (coprime_step hs hq (by omega)
    (cop q hq (by omega)) (i+1)) (j+1)
  have v37 := (by decide : Nat.Coprime 81 37).mul_left
    ((by decide : Nat.Coprime 5 37).pow_left (a+2))
  have v43 := ((by decide : Nat.Coprime 81 43).mul_left
    ((by decide : Nat.Coprime 5 43).pow_left (a+2))).mul_left
    ((by decide : Nat.Coprime 37 43).pow_left (b+1))
  have fB : ∑ x ∈ M.divisors, x = coeff a b c := by
    unfold M mass coeff
    rw [(v43.pow_right _).sum_divisors_mul,
      (v37.pow_right _).sum_divisors_mul,((by decide : Nat.Coprime 81 5).pow_right _).sum_divisors_mul,
      geom_eq (by decide : Nat.Prime 5),geom_eq (by decide : Nat.Prime 37),
      geom_eq (by decide : Nat.Prime 43),
      show (∑ x ∈ Nat.divisors 81, x) = 121 by exact geom_eq (by decide : Nat.Prime 3) 4]
  have f0 : ∑ x ∈ m.divisors, x = coeff a b c*geom t (d+1) := by
    change ∑ x ∈ (M*t^(d+1)).divisors, x = _
    rw [(ct.pow_right _).sum_divisors_mul,fB,geom_eq ht]
  have f1 : ∑ x ∈ (m*s^(i+1)).divisors, x = coeff a b c*geom t (d+1)*geom s (i+1) := by
    rw [(cs.pow_right _).sum_divisors_mul,f0,geom_eq hs]
  have f2 : ∑ x ∈ (m*s^(i+1)*p^(j+1)).divisors, x = coeff a b c*geom t (d+1)*geom s (i+1)*geom p (j+1) := by
    rw [(cp.pow_right _).sum_divisors_mul,f1,geom_eq hp]
  have f3 : ∑ x ∈ n.divisors, x = coeff a b c*geom t (d+1)*geom s (i+1)*geom p (j+1)*geom q (l+1) := by
    unfold n
    rw [(cq.pow_right _).sum_divisors_mul,f2,geom_eq hq]
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n+z+1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n+(z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have eq := excess
  rw [f3] at eq
  have low : 3221775 ≤ M := by
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 81
      (Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 2 ≤ a+2)))
      (first_power (by decide : Nat.Prime 37))) (first_power (by decide : Nat.Prime 43))
  have tpow := first_power (i:=d) ht
  have mp : 196528275 ≤ m := le_trans (by decide : 196528275 ≤ 3221775*71)
    (Nat.mul_le_mul low (nt.trans tpow))
  have tt := ht.pos
  have ss := hs.pos
  have pp := hp.pos
  have qp := hq.pos
  have mt : 0 < m := by omega
  have ok : allowed (z+1) := by
    by_contra bad
    have gt : z+1 ∈ gaps := by
      simp only [gaps,List.mem_cons,List.not_mem_nil]; unfold allowed at bad; omega
    apply tiny (a:=a) (b:=b) (c:=c) (d:=d) (i:=i) (j:=j) (l:=l)
      ht nt hs ts hp sp hq pq gt _ _ _ _ lt eq
    · rw [← fB]
      apply sigma_lt hd
      · exact ⟨t^(d+1)*s^(i+1)*p^(j+1)*q^(l+1),by unfold M; ring⟩
      · have hh : 1 < t^(d+1)*s^(i+1)*p^(j+1)*q^(l+1) := by
          exact lt_of_lt_of_le (one_lt_pow₀ ht.one_lt (by omega : d+1 ≠ 0)) (Nat.le_of_dvd (by positivity)
            ⟨s^(i+1)*p^(j+1)*q^(l+1),by ring⟩)
        have H := lt_mul_of_one_lt_right (by omega : 0 < M) hh
        simpa only [M,m,mul_assoc] using H
    · rw [← f0]
      apply sigma_lt hd
      · exact ⟨s^(i+1)*p^(j+1)*q^(l+1),by unfold m; ring⟩
      · have hh : 1 < s^(i+1)*p^(j+1)*q^(l+1) := by
          exact lt_of_lt_of_le (one_lt_pow₀ hs.one_lt (by omega : i+1 ≠ 0)) (Nat.le_of_dvd (by positivity)
            ⟨p^(j+1)*q^(l+1),by ring⟩)
        have H := lt_mul_of_one_lt_right (by positivity : 0 < m) hh
        simpa only [m,mul_assoc] using H
    · rw [← f1]
      apply sigma_lt hd
      · exact ⟨p^(j+1)*q^(l+1),by unfold m; ring⟩
      · have hh : 1 < p^(j+1)*q^(l+1) := by
          exact lt_of_lt_of_le (one_lt_pow₀ hp.one_lt (by omega : j+1 ≠ 0)) (Nat.le_of_dvd (by positivity)
            ⟨q^(l+1),by ring⟩)
        have H := lt_mul_of_one_lt_right (by positivity : 0 < m*s^(i+1)) hh
        simpa only [m,mul_assoc] using H
    · rw [← f2]
      apply sigma_lt hd
      · exact ⟨q^(l+1),by unfold m; ring⟩
      · have hh : 1 < q^(l+1) := by
          exact lt_of_lt_of_le (one_lt_pow₀ hq.one_lt (by omega : l+1 ≠ 0)) le_rfl
        have H := lt_mul_of_one_lt_right (by positivity : 0 < m*s^(i+1)*p^(j+1)) hh
        simpa only [m,mul_assoc] using H
  have ls := first_power (i:=i) hs
  have lp := first_power (i:=j) hp
  have lq := first_power (i:=l) hq
  have a₁ := Nat.mul_le_mul_left m ls
  have a₂ := Nat.mul_le_mul a₁ lp
  have tl : t ≤ 5000 := by
    by_contra! bad
    apply lt.not_ge
    exact (le_trans (by decide : 10^21 ≤ 3221775*5000*5000*5000*5000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low
        ((by omega : 5000 ≤ t).trans tpow)) ((by omega : 5000 ≤ s).trans ls))
          ((by omega : 5000 ≤ p).trans lp)) ((by omega : 5000 ≤ q).trans lq)))
  have h0 := extend (base a b c) ht ct (by change 4*(2*t+35) ≤ 3*M; omega) (d+1)
  obtain ⟨b₁,b₂,b₃⟩ := grow_tail mp (by omega : 67 ≤ s) (by omega : s < p) (by omega : p < q)
    (lt_of_le_of_lt (Nat.mul_le_mul a₂ lq) lt)
  have h1 := extend h0 hs cs b₁ (i+1)
  have h2 := extend h1 hp cp (b₂.trans (Nat.mul_le_mul_left 3 a₁)) (j+1)
  obtain ⟨k,hk,full⟩ := extend h2 hq cq (b₃.trans (Nat.mul_le_mul_left 3 a₂)) (l+1)
  have hi := upper (by positivity) hq cq hd excess
  have le := Nat.mul_le_mul_left (m*s^(i+1)*p^(j+1)*q^l) (show 3 ≤ q by omega)
  rw [pow_succ q l,← mul_assoc _ (q^l)] at hk
  rw [mul_assoc 2] at hi
  unfold m at hi le
  obtain ⟨T,hT,eT⟩ := full (z+1) (by omega) ok
  apply hw.2
  refine ⟨hw.pos,n.properDivisors \ T, sdiff_subset, ?_⟩
  have hh := sum_sdiff (f := fun x => x) hT
  change ∑ x ∈ n.properDivisors \ T, x = n
  change (∑ x ∈ n.properDivisors \ T, x) + ∑ x ∈ T, x = ∑ x ∈ n.properDivisors, x at hh
  omega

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

end OMA.Weird8143

open OMA.Weird8143

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
  change closes [(3,4,true),(5,2,false),(37,1,false),(43,1,false)] 69 4
  rintro xs ys ⟨hx,hy,hlen⟩
  obtain ⟨⟨t,d⟩,ys,rfl,len₀⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨s,i⟩,ys,rfl,len⟩ := List.length_eq_succ_iff.mp len₀
  obtain ⟨⟨p,j⟩,⟨q,l⟩,rfl⟩ := List.length_eq_two.mp len
  simp only [after,List.foldr_cons,List.foldr_nil] at hy
  obtain ⟨nt,_,ht,_,hd,ts,_,hs,_,hi,sp,_,hp,_,hj,pq,_,hq,_,hl,_⟩ := hy
  obtain ⟨_,rfl,hx₁⟩ := fixed_slot hx
  obtain ⟨a,_,rfl,hx₂⟩ := free_slot hx₁
  obtain ⟨b,_,rfl,hx₃⟩ := free_slot hx₂
  obtain ⟨c,_,rfl,hx₄⟩ := free_slot hx₃
  obtain rfl := List.forall₂_nil_left_iff.mp hx₄
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  unfold excludes
  intro _
  dsimp only
  intro lt hw hd
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← mul_assoc] at lt hw hd
  exact not_weird (a:=a) (b:=b) (c:=c) (d:=d) (i:=i) (j:=j) (l:=l)
    ht nt hs ts hp sp hq pq lt hw hd
