import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1

/- The remaining branches at 31 have either a single 5 and m ≥ 37,
or a repeated 5, m = 43 and p < 61. Divisor subset sums grow from
five finite certificates. A short modular sieve excludes the exceptional
small excesses 42, 2 and 22. -/
namespace OMA.ThirtyOneAtNine
open Finset

private def holes (v m z : ℕ) : Prop := z < 84 ∧
  (if v = 1 then z % 6 ≠ 0 ∨ (43 ≤ m ∧ z = 42) else z % 2 ≠ 0 ∨ z = 2 ∨ z = 22)
private instance (v m z : ℕ) : Decidable (holes v m z) := by
  unfold holes; split <;> infer_instance
private def Reach (n z : ℕ) : Prop := ∃ T ⊆ n.divisors, ∑ i ∈ T, i = z
private def Good (v m n : ℕ) : Prop := ∀ z, 10*z ≤ 7*n → ¬ holes v m z → Reach n z

/-- Every sum from c through n−c has a witness. -/
def Covers (c : ℕ) (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, c ≤ z → z + c ≤ n → ∃ T ⊆ A, ∑ x ∈ T, x = z

theorem Covers.mono {c : ℕ} {A B : Finset ℕ} {n : ℕ} (h : Covers c A n) (ab : A ⊆ B) : Covers c B n := by
  intro z lo hi
  obtain ⟨T, ht, e⟩ := h z lo hi
  exact ⟨T, ht.trans ab, e⟩

theorem Covers.adjoin {c : ℕ} {A : Finset ℕ} {n d : ℕ} (h : Covers c A n) (hd : d ∉ A)
    (gap : d + 2*c ≤ n) : Covers c (insert d A) (n + d) := by
  intro z lo hi
  by_cases hz : z + c ≤ n
  · exact h.mono (subset_insert d A) z lo hz
  obtain ⟨T, ht, e⟩ := h (z-d) (by omega) (by omega)
  exact ⟨insert d T, insert_subset_insert d ht, by
    rw [sum_insert (fun hmem => hd (ht hmem)), e]; omega⟩

private def mask : List ℕ → ℕ
  | [] => 1
  | x :: xs => let a := mask xs; a ||| (a <<< x)

private theorem witness {L : List ℕ} {z : ℕ} (hL : L.Nodup) (hz : (mask L).testBit z = true) :
    ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = z := by
  induction L generalizing z with
  | nil =>
    change (2^1-1 : ℕ).testBit z = true at hz
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hz
    exact ⟨∅, empty_subset _, by rw [sum_empty]; omega⟩
  | cons d L ih =>
    obtain ⟨hd,hl⟩ := List.nodup_cons.mp hL
    simp only [mask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hz
    rw [List.toFinset_cons]
    rcases hz with h | ⟨h,hz⟩
    · obtain ⟨T,ht,e⟩ := ih hl h
      exact ⟨T, ht.trans (subset_insert ..), e⟩
    obtain ⟨T,ht,e⟩ := ih hl hz
    exact ⟨insert d T, insert_subset_insert d ht, by
      rw [sum_insert (fun hm => hd (List.mem_toFinset.mp (ht hm))), e]; omega⟩

private def growth : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d :: L => decide (d + 168 ≤ n) && growth (n+d) L

private theorem extend_list {L : List ℕ} {A : Finset ℕ} {n c : ℕ} (base : Covers c A n)
    (nodup : L.Nodup) (dis : ∀ d ∈ L, d ∉ A) (ok : growth n L = true) (cl : c ≤ 84) :
    Covers c (A ∪ L.toFinset) (n+L.sum) := by
  induction L generalizing A n with
  | nil => simpa using base
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp nodup
    simp only [growth, Bool.and_eq_true, decide_eq_true_eq] at ok
    have step := base.adjoin (dis d (by simp)) (by have := ok.1; omega)
    have hdis : ∀ v ∈ L, v ∉ insert d A := by
      intro v hv h
      rcases mem_insert.mp h with rfl|h
      · exact hd hv
      exact dis v (List.mem_cons_of_mem _ hv) h
    simpa [add_assoc] using ih step hn hdis ok.2

private def certify (v m n : ℕ) (L R : List ℕ) : Prop :=
  L.Nodup ∧ (∀ x ∈ L, x ∣ n) ∧ R.Nodup ∧ (∀ x ∈ R, x ∣ n ∧ x ∉ L.toFinset) ∧
  ((mask L >>> 84) % 2^(L.sum-167) = 2^(L.sum-167)-1) ∧
  (∀ z ∈ List.range 84, ¬ holes v m z → (mask L).testBit z = true) ∧
  growth L.sum R = true ∧ 7*n+840 ≤ 10*(L.sum+R.sum)

private instance certDec (v m n : ℕ) (L R : List ℕ) : Decidable (certify v m n L R) := by unfold certify; infer_instance

private theorem good_of_cert {v m n : ℕ} {L R : List ℕ} (pos : 0 < n) (h : certify v m n L R) : Good v m n := by
  obtain ⟨hn,ds,nod,dis,bits,small,ok,lim⟩ := h
  have ha : Covers 84 L.toFinset L.sum := by
    intro z lo hi
    apply witness hn
    have hh := congrArg (fun t : ℕ => t.testBit (z-84)) bits
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
      Nat.add_sub_of_le lo] at hh
    have hz : z-84 < L.sum-167 := by omega
    simpa only [decide_eq_true hz, Bool.true_and] using hh
  have cov := extend_list ha nod (fun v hv => (dis v hv).2) ok le_rfl
  have inc : L.toFinset ⊆ n.divisors := fun v hv => Nat.mem_divisors.mpr ⟨ds v (List.mem_toFinset.mp hv),pos.ne'⟩
  intro z up nz
  by_cases lo : 84 ≤ z
  · refine (cov.mono (B := n.divisors) ?_) z lo (by omega)
    intro d hd
    rcases mem_union.mp hd with h | h
    · exact inc h
    exact Nat.mem_divisors.mpr ⟨(dis d (List.mem_toFinset.mp h)).1,pos.ne'⟩
  obtain ⟨T,ht,e⟩ := witness hn (small z (List.mem_range.mpr (by omega)) nz)
  exact ⟨T,ht.trans inc,e⟩

private def seed (m : ℕ) := [1,3,5,9,15,31,m,45,93,3*m]
private def rest (m : ℕ) := [155,5*m,279,9*m,465,15*m,31*m,1395,45*m,93*m,155*m,279*m,465*m]

private theorem seed_test : ∀ m ∈ [37,41,43,47],
    certify 1 m (45*31*m) (seed m) (rest m) := by decide +kernel

private theorem seed25 : certify 2 43 (225*31*43) [1,3,5,9,15,25,31,43,45,75,93]
    [129,155,215,225,279,387,465,645,775,1075,1333,1395,1935,2325,3225,3999,
      6665,6975,9675,11997,19995,33325,59985,99975] := by decide +kernel

private theorem reach_union {a b k r u : ℕ} (hb : 0 < b) (hk : 0 < k)
    (ab : a ∣ b) (left : ∃ T ⊆ a.divisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ d ∈ T, d = r)
    (right : Reach b u) : Reach (b*k) (r+u*k) := by
  obtain ⟨T,hT,dis,eq⟩ := left
  obtain ⟨U,hU,eu⟩ := right
  have hp := Nat.mul_pos hb hk
  have dj : Disjoint T (U.image (· * k)) := by
    refine Finset.disjoint_left.mpr ?_
    intro d hd hm
    obtain ⟨x,_,rfl⟩ := mem_image.mp hm
    exact dis _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * k), union_subset ?_ ?_, ?_⟩
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left ((Nat.mem_divisors.mp (hT hd)).1.trans ab) _,hp.ne'⟩
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_right (Nat.mem_divisors.mp (hU hx)).1 _,hp.ne'⟩
  rw [sum_union dj,sum_image,eq]
  · rw [← sum_mul,eu]
  exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hk e

private theorem no_gap {v m w : ℕ} (h : 84 ≤ w) : ¬ holes v m w := fun hw => (Nat.not_lt_of_ge h) hw.1

private theorem Good.grow {v m a k : ℕ} (h : Good v m a) (kp : 0 < k)
    (large : 10*(84+84*k) ≤ 7*a) : Good v m (a*k) := by
  intro z hi nz
  by_cases small : 10*z ≤ 7*a
  · obtain ⟨U,hU,e⟩ := h _ small nz
    exact ⟨U,fun x hx => Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.mem_divisors.mp (hU hx)).1 k,
      (Nat.mul_pos (by omega) kp).ne'⟩,e⟩
  let w := 84+(z-84)%k
  let y := (z-84)/k
  have eq : w+y*k = z := by
    unfold w y
    rw [mul_comm _ k,add_assoc,Nat.mod_add_div,Nat.add_sub_of_le (by omega)]
  have wu : w < 84+k := Nat.add_lt_add_left (Nat.mod_lt _ kp) _
  have wl : 84 ≤ w := Nat.le_add_right ..
  obtain ⟨V,hV,eV⟩ := h w (by omega) (no_gap wl)
  have yl : 84 ≤ y := (Nat.le_div_iff_mul_le kp).mpr (by omega)
  let T := V.filter fun v => ¬ k ∣ v
  obtain ⟨u,hu⟩ : k ∣ ∑ x ∈ V with k ∣ x, x := dvd_sum fun x hx => (mem_filter.mp hx).2
  have sw : (∑ x ∈ T, x)+(y+u)*k = z := by
    have hs := sum_filter_add_sum_filter_not V (fun v => k ∣ v) id
    change (∑ x ∈ V with k ∣ x, x)+(∑ x ∈ T, x) = ∑ x ∈ V, x at hs
    rw [hu,eV] at hs
    rw [add_mul,mul_comm u k]; omega
  have yh : 10*(y+u) ≤ 7*a := by
    apply Nat.le_of_mul_le_mul_right _ kp
    rw [mul_assoc 10,mul_assoc 7]; omega
  rw [← sw]
  exact reach_union (by omega) kp dvd_rfl
    ⟨T,(filter_subset _ _).trans hV,fun _ hx => (mem_filter.mp hx).2,rfl⟩ (h _ yh (no_gap (by omega)))

set_option maxHeartbeats 450000 in
private theorem large_good {v D m p q r s t u k : ℕ} (start : Good v m (D*31*m))
    (dl : 45 ≤ D) (ml : 37 ≤ m) (mp : m < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (st : s < t) (tuord : t < u) (pu : p < 100) (kp : 0 < k)
    (sz : D*31*m*p*q*r*s*t*u*k < 10^21) : Good v m (D*31*m*p*q*r*s*t*u*k) := by
  have bnd := (Nat.le_mul_of_pos_right _ kp).trans_lt sz
  have l2 := Nat.mul_le_mul (Nat.mul_le_mul_right 31 dl) ml
  have g2 := start
  have g3 := g2.grow (by omega : 0 < p) (by omega)
  have l3 := Nat.mul_le_mul l2 (by omega : 37 ≤ p)
  have qu : q < 1000 := by
    by_contra! big
    have lim := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul l3 big) (by omega : 1000 ≤ r)) (by omega : 1000 ≤ s)) (by omega : 1000 ≤ t)) (by omega : 1000 ≤ u)).trans_lt bnd
    exact absurd lim (by decide)
  have g4 := g3.grow (by omega : 0 < q) (by omega)
  have l4 := Nat.mul_le_mul l3 (by omega : 37 ≤ q)
  have ru : r < 3000 := by
    by_contra! big
    have lim := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul l4 big) (by omega : 3000 ≤ s)) (by omega : 3000 ≤ t)) (by omega : 3000 ≤ u)).trans_lt bnd
    exact absurd lim (by decide)
  have g5 := g4.grow (by omega : 0 < r) (by omega)
  have l5 := Nat.mul_le_mul l4 (by omega : 37 ≤ r)
  have su : s < 10000 := by
    by_contra! big
    have lim := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul l5 big) (by omega : 10000 ≤ t)) (by omega : 10000 ≤ u)).trans_lt bnd
    exact absurd lim (by decide)
  have g6 := g5.grow (by omega : 0 < s) (by omega)
  have l6 := Nat.mul_le_mul l5 (by omega : 37 ≤ s)
  have tu : t < 120000 := by
    by_contra! big
    have lim := (Nat.mul_le_mul (Nat.mul_le_mul l6 big) (by omega : 120000 ≤ u)).trans_lt bnd
    exact absurd lim (by decide)
  have g7 := g6.grow (by omega : 0 < t) (by omega)
  have l7 := Nat.mul_le_mul l6 (by omega : 37 ≤ t)
  have uu : u < 300000000 := by
    by_contra! big
    have lim := (Nat.mul_le_mul l7 big).trans_lt bnd
    exact absurd lim (by decide)
  have g8 := g7.grow (by omega : 0 < u) (by omega)
  have l8 := Nat.mul_le_mul l7 (by omega : 37 ≤ u)
  have ku : k < 10000000 := by
    have := (Nat.mul_le_mul_right k l8).trans_lt sz
    omega
  exact g8.grow kp (by omega)

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => geom p i + p^(i+1)
private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem small_coprime {a p : ℕ} (hp : p.Prime) (hl : a < p) (ha : 0 < a) :
    a.Coprime p := by
  exact (hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd ha d; omega)).symm
private theorem even_geom_one {p : ℕ} (hp : p.Prime) (pl : 29 ≤ p) : 2 ∣ geom p 1 := by
  obtain ⟨u,h⟩ := hp.odd_of_ne_two (by omega)
  change 2 ∣ 1 + p^1
  rw [pow_one]
  omega

private def Ratio (q D x y : ℕ) : Prop := x ≤ y ∧ q*y ≤ q*x + D*y

private theorem ratio_one {q p : ℕ} (hp : q ≤ p) (i : ℕ) :
    Ratio q 1 (p^i) (geom p i) := by
  have id : p*geom p i + 1 = p*p^i + geom p i := by
    induction i with
    | zero => simp [geom]
    | succ i ih => rw [geom,mul_add,pow_succ' p i]; omega
  have le : p^i ≤ geom p i := by cases i <;> simp [geom]
  have h := Nat.mul_le_mul_right (geom p i-p^i) hp
  rw [Nat.mul_sub, Nat.mul_sub] at h
  exact ⟨le, by omega⟩

private theorem crude {p d x y : ℕ} (h : Ratio p d x y) :
    (p-d)*y ≤ p*x := by
  rw [Nat.sub_mul]
  have := h.2
  omega

private theorem join_le {a b c d u v x y : ℕ} (h : a*x ≤ b*y) (k : c*u ≤ d*v) :
    a*c*(x*u) ≤ b*d*(y*v) := by
  rw [mul_mul_mul_comm a c, mul_mul_mul_comm b d]
  exact Nat.mul_le_mul h k

private theorem geom_pos (p e : ℕ) : 0 < geom p e := by
  induction e with
  | zero => exact Nat.one_pos
  | succ e ih => rw [geom]; omega

private def bez (s : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | l+1, a, b, u, v => if b = 0 then u else bez s l b (a%b) v ((u+s-(a/b*v)%s)%s)

private def rule (n s z : ℕ) (test : ℕ → ℕ → ℕ → Bool) : Bool :=
  let g := Nat.gcd n s
  let u := bez s 92 s (n%s) 0 1
  let L := (2*10^21-1)/n
  let w := u*z%s
  let bound := (g*L+w)/s
  decide (¬ g ∣ z) || (decide (u*n % s = g % s) &&
    (decide (bound = 0) || test bound w g))

private theorem wheel {p : ℕ} (hp : p.Prime) (pl : 29 ≤ p) : Nat.Coprime 223092870 p := by
  change Nat.Coprime (2*3*5*7*11*13*17*19*23) p
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro d
    have := Nat.le_of_dvd (by decide) d
    omega

private theorem Ratio.mul {q d e x y u v : ℕ} (a : Ratio q d x y) (b : Ratio q e u v) :
    Ratio q (d+e) (x*u) (y*v) := by
  refine ⟨Nat.mul_le_mul a.1 b.1, ?_⟩
  calc
    q*(y*v) ≤ (q*x+d*y)*v := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ a.2
    _ = (q*v)*x + d*(y*v) := by ring
    _ ≤ (q*u+e*v)*x + d*(y*v) := Nat.add_le_add_right (Nat.mul_le_mul_right _ b.2) _
    _ = q*(x*u)+d*(y*v)+(e*v)*x := by ring
    _ ≤ q*(x*u)+d*(y*v)+(e*v)*y := Nat.add_le_add_left (Nat.mul_le_mul_left _ a.1) _
    _ = q*(x*u)+(d+e)*(y*v) := by ring

private theorem Ratio.bound {p d x y n s z : ℕ} (rat : Ratio p d x y)
    (eq : s*y = n*x+z) (defic : s < n) (xp : 0 < x) :
    p ≤ d*n/(n-s) := by
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt defic)).mpr
  have low : p*n*y ≤ p*s*y + d*n*y := calc
    p*n*y = n*(p*y) := by ring
    _ ≤ n*(p*x + d*y) := Nat.mul_le_mul_left _ rat.2
    _ = p*(n*x) + d*n*y := by ring
    _ ≤ p*(s*y) + d*n*y := Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
    _ = p*s*y + d*n*y := by ring
  rw [Nat.mul_sub]
  have := Nat.le_of_mul_le_mul_right (show p*n*y ≤ (p*s+d*n)*y by rw [add_mul]; exact low) (xp.trans_le rat.1)
  omega

/-- Multiplying s*y = n*t+z by u satisfying u*n ≡ gcd(n,s) [MOD s]
    places the tail product in an explicitly bounded progression. -/
private theorem rule_sound {n s t y z : ℕ} {test : ℕ → ℕ → ℕ → Bool}
    (cert : rule n s z test = true) (hn : 0 < n) (hs : 0 < s) (ht : 0 < t)
    (sz : n*t < 2*10^21) (he : s*y = n*t+z) :
    ∃ B w g h, 0 < h ∧ h ≤ B ∧ (h*s-w)/g = t ∧ test B w g = true := by
  let g := Nat.gcd n s
  let u := bez s 92 s (n%s) 0 1
  have dg : g ∣ z := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left n s) t)).mpr
    (he ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_right n s) y : g ∣ n*t + z)
  unfold rule at cert
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at cert
  obtain ⟨hm,tab⟩ := cert.resolve_left (not_not.mpr dg)
  have aux : g*t + u*z%s ≡ u*n*t + u*z [MOD s] :=
    ((show u*n ≡ g [MOD s] from hm).symm.mul_right t).add (Nat.mod_mod _ _)
  rw [mul_assoc u n t, ← mul_add, ← he] at aux
  have dd := Nat.modEq_zero_iff_dvd.mp (aux.trans (Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_right (dvd_mul_right s y) u)))
  obtain ⟨h, eh⟩ := dd
  rw [mul_comm s] at eh
  have lim : t ≤ (2*10^21-1)/n := (Nat.le_div_iff_mul_le hn).mpr (by rw [mul_comm t n]; omega)
  have hlim : h ≤ (g*((2*10^21-1)/n)+u*z%s)/s := (Nat.le_div_iff_mul_le hs).mpr
    (eh ▸ Nat.add_le_add_right (Nat.mul_le_mul_left g lim) _)
  have et : (h*s-u*z%s)/g = t := by
    rw [← eh, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (Nat.gcd_pos_of_pos_left s hn)]
  have hpos : 0 < h := by
    by_contra! hz
    rw [show h = 0 by omega, zero_mul] at eh
    have := Nat.mul_pos (Nat.gcd_pos_of_pos_left s hn) ht
    unfold g at eh
    omega
  exact ⟨_,_,_,h,hpos,hlim,et,tab.resolve_left (Nat.ne_of_gt (hpos.trans_le hlim))⟩

/-- The first unknown prime must divide the remaining product, be larger
than the last prime, and satisfy the bound obtained from the abundance ratio. -/
private def reject (n s z k l : ℕ) : Bool :=
  rule n s z fun B w g => decide (s < n) && (List.range B).all fun i =>
    let t := ((i+1)*s-w)/g
    decide (¬ Nat.Coprime 223092870 t) ||
      (List.range (k*n/(n-s)-l)).all fun j => decide (¬ (j+(l+1)) ∣ t)

private theorem reject_sound {n s z k l r x y : ℕ}
    (ok : reject n s z k l = true) (hn : 0 < n) (hs : 0 < s)
    (lr : l < r) (rat : Ratio r k x y) (div : r ∣ x) (cp : Nat.Coprime 223092870 x)
    (hx : 0 < x) (sz : n*x < 2*10^21) (eq : s*y = n*x+z) : False := by
  unfold reject at ok
  obtain ⟨B,w,g,h,hp,hu,et,rows⟩ := rule_sound ok hn hs hx sz eq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at rows
  have ub := rat.bound eq rows.1 hx
  have row := List.all_eq_true.mp rows.2 (h-1) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel hp, et, Bool.or_eq_true, decide_eq_true_eq] at row
  have bad := List.all_eq_true.mp (row.resolve_left (not_not.mpr cp))
    (r-(l+1)) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel lr, decide_eq_true_eq] at bad
  exact bad div

/-- At each prime, pass only the remaining quotient to the next check. -/
private def scan (cap b limit : ℕ) (test : ℕ → ℕ → Bool) : Bool :=
  decide (cap < b^limit) && (List.range limit).all fun i => decide (cap < b^i) || test (cap / b^i) i

private theorem scan_sound {cap b limit i tail : ℕ} {test : ℕ → ℕ → Bool}
    (ok : scan cap b limit test = true) (hb : 0 < b)
    (ht : 0 < tail) (h : tail * b^i ≤ cap) :
    test (cap / b^i) i = true ∧ tail ≤ cap / b^i := by
  simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at ok
  have hi : i < limit := by
    by_contra! hle
    exact ok.1.not_ge ((Nat.pow_le_pow_right hb hle).trans ((Nat.le_mul_of_pos_left _ ht).trans h))
  have row := List.all_eq_true.mp ok.2 i (List.mem_range.mpr hi)
  have lo := (Nat.le_mul_of_pos_left _ ht).trans h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at row
  exact ⟨row.resolve_left (not_lt_of_ge lo), (Nat.le_div_iff_mul_le (pow_pos hb i)).mpr h⟩

private def block (n A B C D a b c d : ℕ) :=
  n*A^(a+1)*B^(b+1)*C^(c+1)*D^(d+1)
private def geomBlock (s A B C D a b c d : ℕ) :=
  s*geom A (a+1)*geom B (b+1)*geom C (c+1)*geom D (d+1)

private def table (n s A B C D z k : ℕ) : Bool :=
  scan ((2*10^21-1)/(n*A*B*C*D*47^k)) D 6 fun cap₃ d =>
  scan cap₃ C 6 fun cap₂ c =>
  scan cap₂ B 6 fun cap₁ b =>
  scan cap₁ A 12 fun _ a =>
  decide (A = 5 ∧ a = 0) ||
    reject (block n A B C D a b c d) (geomBlock s A B C D a b c d) z k D

private theorem table_sound {n s A B C D a b c d z k r x y : ℕ}
    (ok : table n s A B C D z k = true) (hn : 0 < n) (hs : 0 < s)
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hd : 0 < D) (ha' : A = 5 → a ≠ 0)
    (dr : D < r) (rat : Ratio r k x y) (div : r ∣ x) (cp : Nat.Coprime 223092870 x)
    (xl : 47^k ≤ x) (sz : block n A B C D a b c d * x < 2*10^21)
    (eq : geomBlock s A B C D a b c d * y = block n A B C D a b c d * x + z) : False := by
  have budget : A^a*B^b*C^c*D^d ≤ (2*10^21-1)/(n*A*B*C*D*47^k) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    have lim := (Nat.mul_le_mul_left (block n A B C D a b c d) xl).trans_lt sz
    rw [show A^a*B^b*C^c*D^d*(n*A*B*C*D*47^k) = block n A B C D a b c d * 47^k by
      unfold block; simp only [pow_succ A, pow_succ B, pow_succ C, pow_succ D]; ac_rfl]
    omega
  unfold table at ok
  obtain ⟨row₃,l₃⟩ := scan_sound ok hd (by positivity) budget
  obtain ⟨row₂,l₂⟩ := scan_sound row₃ hc (by positivity) l₃
  obtain ⟨row₁,l₁⟩ := scan_sound row₂ hb (by positivity) l₂
  rw [← one_mul (A^a)] at l₁
  obtain ⟨row,_⟩ := scan_sound row₁ ha Nat.one_pos l₁
  simp only [Bool.or_eq_true, decide_eq_true_eq] at row
  have good := row.resolve_left (fun h => ha' h.1 h.2)
  refine reject_sound good (by unfold block; positivity) ?_ dr rat div cp
    ((pow_pos (by decide : 0 < 47) k).trans_le xl) sz eq
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hs (geom_pos ..))
    (geom_pos ..)) (geom_pos ..)) (geom_pos ..)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem single_table : ∀ m ∈ [43,47], ∀ p ∈ [47,53,59], ∀ q ∈ [53,59,61,67],
    m < p → p < q → table 90 78 31 m p q 42 4 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem many_table : ∀ p ∈ [47,53,59], ∀ z ∈ [2,22],
    table 18 13 5 31 43 p z 5 = true := by decide +kernel

/-- The last alternative makes odd divisor sums impossible below the size cap:
every large prime would have to occur at least twice. -/
private def Prefix (v i p n s : ℕ) : Prop :=
  (∑ x ∈ n.divisors, x = s) ∧ (∀ q, Nat.Prime q → p < q → n.Coprime q) ∧
  3 ∣ n ∧ (v = 1 → 6 ∣ s) ∧ (2 ∣ s ∨ 45*961^i ≤ n)

private theorem first_prefix {v : ℕ} (vp : 1 ≤ v) : Prefix v 0 5 (9*5^v) (13*geom 5 v) := by
  refine ⟨?_,?_,dvd_mul_of_dvd_left (by decide) _,?_,Or.inr ?_⟩
  · have cp : Nat.Coprime (3^2) (5^v) := (by decide : Nat.Coprime (3^2) 5).pow_right v
    change (∑ x ∈ (3^2*5^v : ℕ).divisors, x) = _
    rw [cp.sum_divisors_mul,geom_eq (by decide : Nat.Prime 3),geom_eq (by decide : Nat.Prime 5)]
    rfl
  · intro q hq lt
    exact ((small_coprime hq (by omega : 3 < q) (by decide)).pow_left 2).mul_left
      ((small_coprime hq lt (by decide)).pow_left v)
  · rintro rfl; decide
  exact Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) vp)

private theorem Prefix.more {v i p n s q : ℕ} (x : Prefix v i p n s) (hp : p < q)
    (hq : q.Prime) (lo : 31 ≤ q) (e : ℕ) : Prefix v (i+1) q (n*q^(e+1)) (s*geom q (e+1)) := by
  obtain ⟨eq,cp,div3,div6,high⟩ := x
  refine ⟨?_,?_,dvd_mul_of_dvd_left div3 _,fun hv => dvd_mul_of_dvd_left (div6 hv) _,?_⟩
  · rw [((cp q hq hp).pow_right _).sum_divisors_mul,eq,geom_eq hq]
  · exact fun r hr l => (cp r hr (hp.trans l)).mul_left ((small_coprime hr l hq.pos).pow_left _)
  rcases high with h|h
  · exact Or.inl (dvd_mul_of_dvd_left h _)
  cases e with
  | zero => exact Or.inl (dvd_mul_of_dvd_right (even_geom_one hq (by omega)) _)
  | succ e =>
    right
    rw [pow_succ 961,← mul_assoc]
    refine Nat.mul_le_mul h ?_
    exact (Nat.pow_le_pow_left lo 2).trans (Nat.pow_le_pow_right hq.pos (by omega))

private def number (v m p q r s t u a b c e f g h j : ℕ) :=
  9*5^v*31^(a+1)*m^(b+1)*p^(c+1)*q^(e+1)*r^(f+1)*s^(g+1)*t^(h+1)*u^(j+1)

private def sigma (v m p q r s t u a b c e f g h j : ℕ) :=
  13*geom 5 v*geom 31 (a+1)*geom m (b+1)*geom p (c+1)*geom q (e+1)*geom r (f+1)*geom s (g+1)*geom t (h+1)*geom u (j+1)

private theorem compare_ratio {v m p q r s t u a b c e f g h j : ℕ} (D E M P Q R S T U : ℕ)
    (base : D*(13*geom 5 v) ≤ E*(9*5^v)) (hm : M ≤ m) (hp : P ≤ p) (hq : Q ≤ q) (hr : R ≤ r) (hs : S ≤ s) (ht : T ≤ t) (hu : U ≤ u) :
    D*30*(M-1)*(P-1)*(Q-1)*(R-1)*(S-1)*(T-1)*(U-1) * sigma v m p q r s t u a b c e f g h j ≤
      E*31*M*P*Q*R*S*T*U * number v m p q r s t u a b c e f g h j := by
  exact (join_le (join_le (join_le (join_le (join_le (join_le (join_le (join_le base
    (crude (ratio_one (le_refl 31) (a+1))))
    (crude (ratio_one hm (b+1))))
    (crude (ratio_one hp (c+1))))
    (crude (ratio_one hq (e+1))))
    (crude (ratio_one hr (f+1))))
    (crude (ratio_one hs (g+1))))
    (crude (ratio_one ht (h+1))))
    (crude (ratio_one hu (j+1))))

private theorem next_prime {p A B : ℕ} (pr : p.Prime) (lo : A < p)
    (gap : ∀ v ∈ List.range B, A < v → ¬ Nat.Prime v) : B ≤ p := by
  by_contra! h
  exact gap p (List.mem_range.mpr h) lo pr

private theorem upper_bound {v m p q r s t u a b c e f g h j : ℕ} (ml : 37 ≤ m)
    (mp : m < p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) (tu : t < u) :
    10*sigma v m p q r s t u a b c e f g h j ≤ 27*number v m p q r s t u a b c e f g h j := by
  have base : 36*(13*geom 5 v) ≤ 65*(9*5^v) := by
    have off := crude (ratio_one (le_refl 5) v)
    omega
  have low := compare_ratio (v := v) (m := m) (p := p) (q := q) (r := r) (s := s) (t := t) (u := u)
      (a := a) (b := b) (c := c) (e := e) (f := f) (g := g) (h := h) (j := j)
    36 65 37 37 37 37 37 37 37 base (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  omega

set_option maxHeartbeats 650000 in
private theorem restrict {m p q r s t u a b c e f g h j : ℕ} (ml : 37 ≤ m)
    (mp : m < p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) (tu : t < u)
    (hm : m.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (ab : 2*number 1 m p q r s t u a b c e f g h j < sigma 1 m p q r s t u a b c e f g h j) :
    m ∈ [37,41,43,47] ∧ p < 100 ∧
    (43 ≤ m → m ∈ [43,47] ∧ p ∈ [47,53,59] ∧ q ∈ [53,59,61,67]) := by
  have mu : m < 53 := by
    by_contra! big
    have p59 := next_prime hp (by omega : 53 < p) (B := 59) (by decide +kernel)
    have q61 := next_prime hq (by omega : 59 < q) (B := 61) (by decide +kernel)
    have r67 := next_prime hr (by omega : 61 < r) (B := 67) (by decide +kernel)
    have s71 := next_prime hs (by omega : 67 < s) (B := 71) (by decide +kernel)
    have t73 := next_prime ht (by omega : 71 < t) (B := 73) (by decide +kernel)
    have u79 := next_prime hu (by omega : 73 < u) (B := 79) (by decide +kernel)
    have low := compare_ratio (v := 1) (m := m) (p := p) (q := q) (r := r) (s := s) (t := t) (u := u)
      (a := a) (b := b) (c := c) (e := e) (f := f) (g := g) (h := h) (j := j)
      45 78 53 59 61 67 71 73 79 (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  have pu : p < 100 := by
    by_contra! big

    have low := compare_ratio (v := 1) (m := m) (p := p) (q := q) (r := r) (s := s) (t := t) (u := u)
      (a := a) (b := b) (c := c) (e := e) (f := f) (g := g) (h := h) (j := j)
      45 78 37 100 100 100 100 100 100 (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  have mc := (by decide +kernel : ∀ x ∈ List.range 53, 37 ≤ x → Nat.Prime x → x ∈ [37,41,43,47])
    m (List.mem_range.mpr mu) ml hm
  refine ⟨mc,pu,?_⟩
  intro mb
  have pl := next_prime hp (by omega : 43 < p) (B := 47) (by decide +kernel)
  have ql := next_prime hq (by omega : 47 < q) (B := 53) (by decide +kernel)
  have pu2 : p < 61 := by
    by_contra! big
    have q67 := next_prime hq (by omega : 61 < q) (B := 67) (by decide +kernel)
    have r71 := next_prime hr (by omega : 67 < r) (B := 71) (by decide +kernel)
    have s73 := next_prime hs (by omega : 71 < s) (B := 73) (by decide +kernel)
    have t79 := next_prime ht (by omega : 73 < t) (B := 79) (by decide +kernel)
    have u83 := next_prime hu (by omega : 79 < u) (B := 83) (by decide +kernel)
    have low := compare_ratio (v := 1) (m := m) (p := p) (q := q) (r := r) (s := s) (t := t) (u := u)
      (a := a) (b := b) (c := c) (e := e) (f := f) (g := g) (h := h) (j := j)
      45 78 43 61 67 71 73 79 83 (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  have qu : q < 71 := by
    by_contra! big
    have r73 := next_prime hr (by omega : 71 < r) (B := 73) (by decide +kernel)
    have s79 := next_prime hs (by omega : 73 < s) (B := 79) (by decide +kernel)
    have t83 := next_prime ht (by omega : 79 < t) (B := 83) (by decide +kernel)
    have u89 := next_prime hu (by omega : 83 < u) (B := 89) (by decide +kernel)
    have low := compare_ratio (v := 1) (m := m) (p := p) (q := q) (r := r) (s := s) (t := t) (u := u)
      (a := a) (b := b) (c := c) (e := e) (f := f) (g := g) (h := h) (j := j)
      45 78 43 47 71 73 79 83 89 (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  exact ⟨(by decide +kernel : ∀ x ∈ List.range 53, 43 ≤ x → Nat.Prime x → x ∈ [43,47])
      m (List.mem_range.mpr mu) mb hm,
    (by decide +kernel : ∀ x ∈ List.range 61, 47 ≤ x → Nat.Prime x → x ∈ [47,53,59])
      p (List.mem_range.mpr pu2) pl hp,
    (by decide +kernel : ∀ x ∈ List.range 71, 53 ≤ x → Nat.Prime x → x ∈ [53,59,61,67])
      q (List.mem_range.mpr qu) ql hq⟩

/-- Auxiliary data for the unresolved part of the prime product. -/
private def Remainder (r k x y : ℕ) : Prop :=
  Ratio r k x y ∧ r ∣ x ∧ Nat.Coprime 223092870 x ∧ 47^k ≤ x

private theorem rest_one {r : ℕ} (hr : r.Prime) (rl : 47 ≤ r) (i : ℕ) :
    Remainder r 1 (r^(i+1)) (geom r (i+1)) := by
  refine ⟨ratio_one le_rfl _, dvd_pow_self _ (Nat.succ_ne_zero i),
    (wheel hr (by omega)).pow_right _, ?_⟩
  rw [pow_one]
  exact rl.trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)

private theorem Remainder.extend {r k x y p : ℕ} (h : Remainder r k x y) (hp : p.Prime)
    (rp : r ≤ p) (pl : 47 ≤ p) (i : ℕ) :
    Remainder r (k+1) (x*p^(i+1)) (y*geom p (i+1)) := by
  obtain ⟨rat,dv,cp,low⟩ := h
  refine ⟨rat.mul (ratio_one rp _),dvd_mul_of_dvd_left dv _,
    Nat.coprime_mul_iff_right.mpr ⟨cp, (wheel hp (by omega)).pow_right _⟩, ?_⟩
  rw [pow_succ 47]
  exact Nat.mul_le_mul low (pl.trans (Nat.le_self_pow (Nat.succ_ne_zero _) _))

private theorem single_gap {m p q r s t u a b c e f g h j z : ℕ}
    (ml : 43 ≤ m) (mp : m < p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) (tu : t < u)
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (mc : m ∈ [43,47]) (pc : p ∈ [47,53,59]) (qc : q ∈ [53,59,61,67])
    (sz : number 1 m p q r s t u a b c e f g h j < 10^21)
    (eq : sigma 1 m p q r s t u a b c e f g h j = 2*number 1 m p q r s t u a b c e f g h j + z) :
    z ≠ 42 := by
  rintro rfl
  have pl := (by decide : ∀ t ∈ [47,53,59], 47 ≤ t) p pc
  have H4 := rest_one hr (by omega) f
  have H5 := H4.extend hs (by omega) (by omega) g
  have H6 := H5.extend ht (by omega) (by omega) h
  have H7 := H6.extend hu (by omega) (by omega) j
  obtain ⟨rat,dv,cp,low⟩ := H7
  have sz' := Nat.mul_lt_mul_of_pos_left sz (by decide : 0 < 2)
  refine table_sound (a := a) (b := b) (c := c) (d := e)
    (single_table m mc p pc q qc mp pq) (by decide) (by decide)
    (by decide) (by omega) (by omega) (by omega) (by omega) qr rat dv cp low ?_ ?_
  · simp only [block, ← mul_assoc]
    unfold number at sz'
    simp only [← mul_assoc] at sz'
    exact sz'
  simp only [block, geomBlock, ← mul_assoc]
  unfold number sigma at eq
  simp only [← mul_assoc] at eq
  exact eq

private theorem many_gap {v p q r s t u a b c e f g h j z : ℕ}
    (vp : 2 ≤ v) (pl : 47 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) (tu : t < u)
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (pc : p ∈ [47,53,59])
    (sz : number v 43 p q r s t u a b c e f g h j < 10^21)
    (eq : sigma v 43 p q r s t u a b c e f g h j = 2*number v 43 p q r s t u a b c e f g h j + z) :
    z ∉ [2,22] := by
  intro hz
  obtain ⟨w,hv⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
  subst v
  have H3 := rest_one hq (by omega) e
  have H4 := H3.extend hr (by omega) (by omega) f
  have H5 := H4.extend hs (by omega) (by omega) g
  have H6 := H5.extend ht (by omega) (by omega) h
  have H7 := H6.extend hu (by omega) (by omega) j
  obtain ⟨rat,dv,cp,low⟩ := H7
  have sz' := Nat.mul_lt_mul_of_pos_left sz (by decide : 0 < 2)
  refine table_sound (a := w) (b := a) (c := b) (d := c)
    (many_table p pc z hz) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by omega) (by omega) pq rat dv cp low ?_ ?_
  · simp only [block, ← mul_assoc]
    unfold number at sz'
    simp only [← mul_assoc] at sz'
    exact sz'
  simp only [block, geomBlock, ← mul_assoc]
  unfold number sigma at eq
  simp only [← mul_assoc] at eq
  exact eq

set_option maxHeartbeats 700000 in
private theorem full_coverage {v w i m p q r s t u a b c e f g h j : ℕ} (ml : 37 ≤ m)
    (mp : m < p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) (tu : t < u) (pu : p < 100)
    (exp : v = w + i) (wl : 1 ≤ w) (seed : Good v m (9*5^w*31*m))
    (sz : number v m p q r s t u a b c e f g h j < 10^21) : Good v m (number v m p q r s t u a b c e f g h j) := by
  let k := 5^i*31^a*m^b*p^c*q^e*r^f*s^g*t^h*u^j
  have kp : 0 < k := by
    have mpos : 0 < m := by omega
    have ppos : 0 < p := by omega
    have qpos : 0 < q := by omega
    have rpos : 0 < r := by omega
    have spos : 0 < s := by omega
    have tpos : 0 < t := by omega
    have upos : 0 < u := by omega
    unfold k
    positivity
  have nk : number v m p q r s t u a b c e f g h j = 9*5^w*31*m*p*q*r*s*t*u*k := by
    unfold number k
    rw [exp,pow_add,pow_succ 31,pow_succ m,pow_succ p,pow_succ q,pow_succ r,pow_succ s,pow_succ t,pow_succ u]
    ac_rfl
  rw [nk] at sz ⊢
  exact large_good seed (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) wl))
    ml mp pq qr rs st tu pu kp sz

private theorem finish {v n s m : ℕ} (ok : Good v m n) (up : 10*s ≤ 27*n) (hw : n.Weird)
    (eq : ∑ x ∈ n.divisors, x = s) (clear : ∀ z, s = 2*n+z → ¬ holes v m z) : False := by
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at eq
  have nz := clear (z+1) (by omega)
  obtain ⟨T,hT,et⟩ := ok (z+1) (by omega) nz
  have sub : T ⊆ n.properDivisors := by
    intro x hx
    have le : x ≤ z+1 := by rw [← et]; exact single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hx
    exact Nat.mem_properDivisors.mpr ⟨(Nat.mem_divisors.mp (hT hx)).1,by omega⟩
  apply hw.2
  refine ⟨by omega, n.properDivisors \ T, sdiff_subset, ?_⟩
  have h := sum_sdiff (f := fun i => i) sub
  change ∑ i ∈ n.properDivisors \ T, i = n
  omega

set_option maxHeartbeats 1000000 in
private theorem excluded {v m p q r s t u a b c e f g h j : ℕ} (vp : 1 ≤ v) (ml : 37 ≤ m)
    (mp : m < p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) (tu : t < u)
    (hm : m.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (many : 2 ≤ v → m = 43 ∧ p < 61)
    (sz : number v m p q r s t u a b c e f g h j < 10^21) (hw : (number v m p q r s t u a b c e f g h j).Weird) : False := by
  have F1 := (first_prefix vp).more (by decide : 5 < 31) (by decide) (by decide) a
  have F2 := F1.more (by omega : 31 < m) hm (by omega) b
  have F3 := F2.more mp hp (by omega) c
  have F4 := F3.more pq hq (by omega) e
  have F5 := F4.more qr hr (by omega) f
  have F6 := F5.more rs hs (by omega) g
  have F7 := F6.more st ht (by omega) h
  have F8 := F7.more tu hu (by omega) j
  have F : Prefix v 8 u (number v m p q r s t u a b c e f g h j) (sigma v m p q r s t u a b c e f g h j) := F8
  obtain ⟨eq,_,div3,div6,high⟩ := F
  have up := upper_bound (v := v) (m := m) (p := p) (q := q) (r := r) (s := s) (t := t) (u := u)
      (a := a) (b := b) (c := c) (e := e) (f := f) (g := g) (h := h) (j := j) ml mp pq qr rs st tu
  by_cases one : v = 1
  · subst v
    have ab : 2*number 1 m p q r s t u a b c e f g h j < sigma 1 m p q r s t u a b c e f g h j := by
      have ha : number 1 m p q r s t u a b c e f g h j < ∑ x ∈ (number 1 m p q r s t u a b c e f g h j).properDivisors, x := hw.1
      rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at eq
      omega
    obtain ⟨mc,pu,extra⟩ := restrict (a := a) (b := b) (c := c) (e := e) (f := f) (g := g) (h := h) (j := j)
      ml mp pq qr rs st tu hm hp hq hr hs ht hu ab
    have seed := good_of_cert (by omega : 0 < 45*31*m) (seed_test m mc)
    have cov := full_coverage (v := 1) (w := 1) (i := 0) (a := a) (b := b) (c := c) (e := e) (f := f) (g := g) (h := h) (j := j)
      ml mp pq qr rs st tu pu rfl le_rfl seed sz
    refine finish cov up hw eq ?_
    intro z he hole
    have dz := div6 rfl
    have hmz := hole.2
    rw [if_pos rfl] at hmz
    obtain ⟨ml',hz⟩ := hmz.resolve_left (by omega)
    obtain ⟨mc',pc,qc⟩ := extra ml'
    exact single_gap (a := a) (b := b) (c := c) (e := e) (f := f) (g := g) (h := h) (j := j)
      ml' mp pq qr rs st tu hr hs ht hu mc' pc qc sz he hz
  have v2 : 2 ≤ v := by omega
  obtain ⟨me,pu⟩ := many v2
  subst m
  have pl := next_prime hp mp (B := 47) (by decide +kernel)
  have pc := (by decide +kernel : ∀ x ∈ List.range 61, 47 ≤ x → Nat.Prime x → x ∈ [47,53,59])
    p (List.mem_range.mpr pu) pl hp
  have seed : Good v 43 (225*31*43) := by
    simpa only [Good,holes,if_neg one,if_neg (by decide : (2:ℕ) ≠ 1)] using good_of_cert (by decide) seed25
  have cov := full_coverage (w := 2) (i := v-2) (a := a) (b := b) (c := c) (e := e) (f := f) (g := g) (h := h) (j := j)
    ml mp pq qr rs st tu (by omega) (by omega) (by decide) seed sz
  refine finish cov up hw eq ?_
  intro z he hole
  have even := high.resolve_right (by omega)
  have hmz := hole.2
  rw [if_neg one] at hmz
  have hz := hmz.resolve_left (by omega)
  exact many_gap (a := a) (b := b) (c := c) (e := e) (f := f) (g := g) (h := h) (j := j)
    v2 pl pq qr rs st tu hq hr hs ht hu pc sz he (by simpa using hz)

private abbrev Tail (xs : List (ℕ × ℕ)) (k : ℕ) : Prop :=
  xs.foldr (fun x rest cutoff => cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧
    0 < x.2 ∧ rest (x.1+2)) (fun _ : ℕ => True) k

private theorem remainder {m p v a b c : ℕ} {ys : List (ℕ × ℕ)}
    (vp : 1 ≤ v) (ml : 37 ≤ m) (mp : m < p) (hm : m.Prime) (hp : p.Prime)
    (len : ys.length = 5) (hy : Tail ys (p+2)) (many : 2 ≤ v → m = 43 ∧ p < 61) :
    let n := (([(3,2),(5,v),(31,a+1),(m,b+1),(p,c+1)] ++ ys).map fun (p,e) => p^e).prod
    n < 10^21 → n.Weird → False := by
  obtain ⟨⟨q,ie⟩,ys₄,rfl,len₄⟩ := List.length_eq_succ_iff.mp len
  obtain ⟨⟨r,if'⟩,ys₃,rfl,len₃⟩ := List.length_eq_succ_iff.mp len₄
  obtain ⟨⟨s,ig⟩,⟨t,ih⟩,⟨u,ij⟩,rfl⟩ := List.length_eq_three.mp len₃
  simp only [Tail,List.foldr_cons,List.foldr_nil] at hy
  obtain ⟨pq,_,hq,_,ep,qr,_,hr,_,fp,rs,_,hs,_,gp,st,_,ht,_,hp',tu,_,hu,_,jp,_⟩ := hy
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
  obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero fp.ne'
  obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero gp.ne'
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp'.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero jp.ne'
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← mul_assoc]
  exact excluded (a := a) (b := b) (c := c) (e := e) (f := f) (g := g) (h := h) (j := j)
    vp ml mp (by omega) (by omega) (by omega) (by omega) (by omega) hm hp hq hr hs ht hu many

private def Fits (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private theorem get_slots {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits [(3,2,true),(5,1,false),(31,1,false)] xs) :
    ∃ v e : ℕ, xs = [(3,2),(5,v),(31,e)] ∧ 1 ≤ v ∧ 1 ≤ e := by
  cases h with
  | cons h₃ rest =>
    cases rest with
    | cons h₅ rest =>
      cases rest with
      | cons h₃₁ rest =>
        cases rest
        refine ⟨_,_,?_,h₅.2.2.1,h₃₁.2.2.1⟩
        apply congrArg₂ List.cons
        · exact Prod.ext h₃.2.1.symm (h₃.2.2.2 rfl).symm
        apply congrArg₂ List.cons
        · exact Prod.ext h₅.2.1.symm rfl
        apply congrArg₂ List.cons
        · exact Prod.ext h₃₁.2.1.symm rfl
        rfl

end OMA.ThirtyOneAtNine
open OMA.ThirtyOneAtNine

set_option maxHeartbeats 650000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h xs ys hyp valid n sz hw deficient
  obtain ⟨_,_,_,_,h37,h41,h45,h61,_⟩ := h
  obtain ⟨slots,tail,len⟩ := hyp
  obtain ⟨v,ea,rfl,vp,ap⟩ := get_slots slots
  obtain ⟨⟨m,eb⟩,ys₆,rfl,len₆⟩ := List.length_eq_succ_iff.mp len
  obtain ⟨⟨p,ec⟩,ys,rfl,len₅⟩ := List.length_eq_succ_iff.mp len₆
  obtain ⟨ml,mm,hm,om,bp,mp,pm,hp,op,cp,rest⟩ := tail
  change 33 ≤ m at ml
  change m+2 ≤ p at mp
  change m.Prime at hm
  change p.Prime at hp
  change 0 < eb at bp
  change 0 < ec at cp
  have minM := next_prime hm (by omega : 32 < m) (B := 37) (by decide +kernel)
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show ea ≠ 0 by omega)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bp.ne'
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero cp.ne'
  have done : (2 ≤ v → m = 43 ∧ p < 61) → False := fun many =>
    remainder (a := a) (b := b) (c := c) vp minM (by omega) hm hp len₅ rest many sz hw
  by_cases v2 : 2 ≤ v
  · have s3 : Fits (3,2,true) (3,2) := ⟨by dsimp; decide,rfl,le_rfl,fun _ => rfl⟩
    have s5 : Fits (5,2,false) (5,v) := ⟨by dsimp; decide,rfl,v2,by simp⟩
    have s31 : Fits (31,1,false) (31,a+1) := ⟨by dsimp; decide,rfl,ap,by simp⟩
    have sm : Fits (m,1,false) (m,b+1) := ⟨hm,rfl,bp,by simp⟩
    by_cases u : m < 45
    · have mc := (by decide +kernel : ∀ x ∈ List.range 45, 37 ≤ x → Nat.Prime x →
          x = 37 ∨ x = 41 ∨ x = 43) m (List.mem_range.mpr u) minM hm
      rcases mc with rfl|rfl|rfl
      · exact h37 [(3,2),(5,v),(31,a+1),(37,b+1)] ((p,c+1)::ys)
          ⟨.cons s3 (.cons s5 (.cons s31 (.cons sm .nil))),⟨mp,pm,hp,op,cp,rest⟩,len₆⟩
          valid sz hw deficient
      · exact h41 [(3,2),(5,v),(31,a+1),(41,b+1)] ((p,c+1)::ys)
          ⟨.cons s3 (.cons s5 (.cons s31 (.cons sm .nil))),⟨mp,pm,hp,op,cp,rest⟩,len₆⟩
          valid sz hw deficient
      by_cases cutoff : 61 ≤ p
      · exact h61 [(3,2),(5,v),(31,a+1),(43,b+1)] ((p,c+1)::ys)
          ⟨.cons s3 (.cons s5 (.cons s31 (.cons sm .nil))),⟨cutoff,pm,hp,op,cp,rest⟩,len₆⟩
          valid sz hw deficient
      exact done (fun _ => ⟨rfl,by omega⟩)
    exact h45 [(3,2),(5,v),(31,a+1)] ((m,b+1)::(p,c+1)::ys)
      ⟨.cons s3 (.cons s5 (.cons s31 .nil)),
        ⟨le_of_not_gt u,mm,hm,om,bp,mp,pm,hp,op,cp,rest⟩,by simp [len₅]⟩ valid sz hw deficient
  exact done (fun ge => (v2 ge).elim)
