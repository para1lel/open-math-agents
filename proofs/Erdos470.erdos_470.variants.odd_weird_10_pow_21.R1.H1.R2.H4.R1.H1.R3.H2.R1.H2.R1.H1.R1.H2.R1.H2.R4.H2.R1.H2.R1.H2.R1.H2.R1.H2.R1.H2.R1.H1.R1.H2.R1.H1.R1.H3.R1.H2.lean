import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1

/- Lift a consecutive interval of subset sums from a divisor set to all
multiples needed here. Bound the first free prime using the geometric
series estimates for the 13- and 23-powers. -/
namespace OMA.SixAbove23
open Finset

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
private theorem envelope (a b : ℕ) :
    16*(124*geom 13 (a+1)*geom 23 (b+1)) ≤ 30*(75*13^(a+1)*23^(b+1)) := by
  have h := join_le (crude (ratio_one (le_refl 13) (a+1)))
    (crude (ratio_one (le_refl 23) (b+1)))
  simp only [mul_assoc]
  omega

private theorem first_bound {u n s x y : ℕ} (small : 16*s ≤ 30*n)
    (rat : Ratio u 6 x y) (ab : 2*(n*x) < s*y) : u < 150 := by
  by_contra! big
  have h : Ratio 150 6 x y := by
    refine ⟨rat.1,?_⟩
    have e := Nat.mul_le_mul_right (y-x) big
    rw [Nat.mul_sub, Nat.mul_sub] at e
    have h' := rat.2
    omega
  have bound := join_le small (crude h)
  omega

private def holes (z : ℕ) : Prop := z < 51 ∧ (z % 4 ≠ 2 ∨ z ∈ [2,10,50])
private instance (z : ℕ) : Decidable (holes z) := by unfold holes; infer_instance
private def Reach (n z : ℕ) : Prop := ∃ T ⊆ n.divisors, ∑ i ∈ T, i = z
private def Good (n : ℕ) : Prop := ∀ z, 10*z ≤ 7*n → ¬ holes z → Reach n z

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
  | n, d :: L => decide (d + 102 ≤ n) && growth (n+d) L

private theorem extend_list {L : List ℕ} {A : Finset ℕ} {n c : ℕ} (base : Covers c A n)
    (nodup : L.Nodup) (dis : ∀ d ∈ L, d ∉ A) (ok : growth n L = true) (cl : c ≤ 51) :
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

private def certify (n : ℕ) (L R : List ℕ) : Prop :=
  L.Nodup ∧ (∀ x ∈ L, x ∣ n) ∧ R.Nodup ∧ (∀ x ∈ R, x ∣ n ∧ x ∉ L.toFinset) ∧
  ((mask L >>> 51) % 2^(L.sum-101) = 2^(L.sum-101)-1) ∧
  (∀ z ∈ List.range 51, ¬ holes z → (mask L).testBit z = true) ∧
  growth L.sum R = true ∧ 7*n+510 ≤ 10*(L.sum+R.sum)

private instance certDec (n : ℕ) (L R : List ℕ) : Decidable (certify n L R) := by unfold certify; infer_instance

private theorem good_of_cert {n : ℕ} {L R : List ℕ} (pos : 0 < n) (h : certify n L R) : Good n := by
  obtain ⟨hn,ds,nod,dis,bits,small,ok,lim⟩ := h
  have ha : Covers 51 L.toFinset L.sum := by
    intro z lo hi
    apply witness hn
    have hh := congrArg (fun t : ℕ => t.testBit (z-51)) bits
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
      Nat.add_sub_of_le lo] at hh
    have hz : z-51 < L.sum-101 := by omega
    simpa only [decide_eq_true hz, Bool.true_and] using hh
  have cov := extend_list ha nod (fun v hv => (dis v hv).2) ok le_rfl
  have inc : L.toFinset ⊆ n.divisors := fun v hv => Nat.mem_divisors.mpr ⟨ds v (List.mem_toFinset.mp hv),pos.ne'⟩
  intro z up nz
  by_cases lo : 51 ≤ z
  · refine (cov.mono (B := n.divisors) ?_) z lo (by omega)
    intro d hd
    rcases mem_union.mp hd with h | h
    · exact inc h
    exact Nat.mem_divisors.mpr ⟨(dis d (List.mem_toFinset.mp h)).1,pos.ne'⟩
  obtain ⟨T,ht,e⟩ := witness hn (small z (List.mem_range.mpr (by omega)) nz)
  exact ⟨T,ht.trans inc,e⟩

set_option maxRecDepth 4000 in
private theorem seed : certify 22425 [1,3,5,13,15,23,25,39,65]
    [69,75,115,195,299,325,345,575,897,975,1495,1725,4485,7475] := by decide +kernel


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

private theorem no_gap {w : ℕ} (h : 51 ≤ w) : ¬ holes w := fun hw => (Nat.not_lt_of_ge h) hw.1

private theorem Good.grow {a k : ℕ} (h : Good a) (kp : 0 < k)
    (large : 10*(51+51*k) ≤ 7*a) : Good (a*k) := by
  intro z hi nz
  by_cases small : 10*z ≤ 7*a
  · obtain ⟨U,hU,e⟩ := h _ small nz
    exact ⟨U,fun x hx => Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.mem_divisors.mp (hU hx)).1 k,
      (Nat.mul_pos (by omega) kp).ne'⟩,e⟩
  let w := 51+(z-51)%k
  let y := (z-51)/k
  have eq : w+y*k = z := by
    unfold w y
    rw [mul_comm _ k,add_assoc,Nat.mod_add_div,Nat.add_sub_of_le (by omega)]
  have wu : w < 51+k := Nat.add_lt_add_left (Nat.mod_lt _ kp) _
  have wl : 51 ≤ w := Nat.le_add_right ..
  obtain ⟨V,hV,eV⟩ := h w (by omega) (no_gap wl)
  have yl : 51 ≤ y := (Nat.le_div_iff_mul_le kp).mpr (by omega)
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

private theorem coverage {u v p q r t k : ℕ} (ul : 37 ≤ u) (uv : u < v) (vp : v < p)
    (pq : p < q) (qr : q < r) (rt : r < t) (uu : u < 150)
    (kp : 0 < k) (sz : 22425*u*v*p*q*r*t*k < 10^21) : Good (22425*u*v*p*q*r*t*k) := by
  have base : Good 22425 := good_of_cert (by decide) seed
  have bnd := (Nat.le_mul_of_pos_right _ kp).trans_lt sz
  have lu := Nat.mul_le_mul_left 22425 ul
  have lv := Nat.mul_le_mul lu (by omega : 37 ≤ v)
  have lp := Nat.mul_le_mul lv (by omega : 37 ≤ p)
  have vu : v < 2000 := by
    by_contra! b
    exact absurd ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul lu b)
      (by omega : 2000 ≤ p)) (by omega : 2000 ≤ q)) (by omega : 2000 ≤ r))
        (by omega : 2000 ≤ t)).trans_lt bnd) (by decide)
  have gu := base.grow (by omega : 0 < u) (by omega)
  have qu : q < 15000 := by
    by_contra! b
    exact absurd ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul lp b)
      (by omega : 15000 ≤ r)) (by omega : 15000 ≤ t)).trans_lt bnd) (by decide)
  have gv := gu.grow (by omega : 0 < v) (by omega)
  have gp := gv.grow (by omega : 0 < p) (by omega)
  have gq := gp.grow (by omega : 0 < q) (by omega)
  have lq := Nat.mul_le_mul lp (by omega : 37 ≤ q)
  have ru : r < 200000 := by
    by_contra! b
    exact absurd ((Nat.mul_le_mul (Nat.mul_le_mul lq b) (by omega : 200000 ≤ t)).trans_lt bnd) (by decide)
  have gr := gq.grow (by omega : 0 < r) (by omega)
  have lr := Nat.mul_le_mul lq (by omega : 37 ≤ r)
  have tu : t < 1000000000 := by
    by_contra! b
    exact absurd ((Nat.mul_le_mul lr b).trans_lt bnd) (by decide)
  have gt := gr.grow (by omega : 0 < t) (by omega)
  have lt := Nat.mul_le_mul lr (by omega : 37 ≤ t)
  have kl := (Nat.mul_le_mul_right k lt).trans_lt sz
  exact gt.grow kp (by omega)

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


/-- A step consumes the next prime power and passes the shorter tail
to its continuation. The divisor-sum estimate bounds the prime. -/
private def step (k l n s z : ℕ) (test : ℕ → ℕ → ℕ → Bool) : Bool :=
  decide (n ≤ s) || rule n s z fun _ _ _ =>
    (List.range (min 15000 ((1+k)*n/(n-s))-l)).all fun i =>
      let p := i+(l+1)
      decide (2*10^21 ≤ n*p^(k+1)) || decide (¬ Nat.Coprime 223092870 p) ||
        (List.range 5).all fun j =>
          decide (2*10^21 ≤ n*p^(j+1)*p^k) || test p (n*p^(j+1)) (s*geom p (j+1))

private theorem step_sound {n s z l p k j x y : ℕ} {test : ℕ → ℕ → ℕ → Bool}
    (cert : step k l n s z test = true) (hs : 0 < s) (de : s < n)
    (sz : n*p^(j+1)*x < 2*10^21) (eq : s*geom p (j+1)*y = n*p^(j+1)*x+z)
    (lp : l < p) (pl : 37 ≤ p) (hp : p.Prime) (pu : p ≤ 15000) (ju : j < 5)
    (rat : Ratio p k x y) (low : p^k ≤ x) : test p (n*p^(j+1)) (s*geom p (j+1)) = true := by
  have xp := (pow_pos hp.pos k).trans_le low
  have hx := Nat.mul_pos (pow_pos hp.pos (j+1)) xp
  have full := (ratio_one (le_refl p) (j+1)).mul rat
  have size := sz
  have he := eq
  rw [mul_assoc] at size
  rw [mul_assoc, mul_assoc n] at he
  simp only [step,Bool.or_eq_true,decide_eq_true_eq] at cert
  obtain ⟨_,_,_,_,_,_,_,rows⟩ := rule_sound (cert.resolve_left de.not_ge) (hs.trans de) hs hx size he
  have lim : p ≤ min 15000 ((1+k)*n/(n-s)) := le_min pu (full.bound he de hx)
  have row := List.all_eq_true.mp rows (p-(l+1)) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel lp,Bool.or_eq_true,decide_eq_true_eq] at row
  have cap : n*p^(k+1) < 2*10^21 := by
    rw [pow_succ',← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left n (Nat.le_self_pow (Nat.succ_ne_zero j) p)) low).trans_lt sz
  have t := List.all_eq_true.mp (row.resolve_left (fun h => h.elim (not_le.mpr cap)
    (not_not.mpr (wheel hp (by omega))))) j (List.mem_range.mpr ju)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at t
  exact t.resolve_left (not_le.mpr ((Nat.mul_le_mul_left (n*p^(j+1)) low).trans_lt sz))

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

private def baseNumber (a b : ℕ) := 75*13^(a+1)*23^(b+1)
private def prefixSum (a b : ℕ) := 124*geom 13 (a+1)*geom 23 (b+1)
private def extra (a b : ℕ) := 13^a*23^b

private theorem fold_prefix (a b : ℕ) : baseNumber a b = 22425 * extra a b := by
  unfold baseNumber extra
  rw [pow_succ 13,pow_succ 23]
  ring

private def test (n s z : ℕ) : Bool :=
  step 5 36 n s z fun u C D => step 4 u C D z fun v E F => step 3 v E F z fun p G H =>
    step 2 p G H z fun _ J K => rule J K z (fun _ _ _ => false)

private def scanAll : Bool :=
  scan ((10^21-1)/(22425*37^6)) 23 6 fun u b =>
  scan u 13 7 fun _ a =>
  [2,10,50].all (test (2*baseNumber a b) (prefixSum a b))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem certificate : scanAll = true := by decide +kernel

private theorem lookup {a b z : ℕ} (sz : baseNumber a b * 37^6 < 10^21)
    (hz : z ∈ [2,10,50]) : test (2*baseNumber a b) (prefixSum a b) z = true := by
  have budget : extra a b ≤ (10^21-1)/(22425*37^6) := by
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    rw [fold_prefix,mul_comm 22425,mul_assoc] at sz
    omega
  unfold extra at budget
  have ok := certificate
  unfold scanAll at ok
  obtain ⟨row,l⟩ := scan_sound ok (by decide) (by positivity) budget
  rw [← one_mul (13^a)] at l
  exact List.all_eq_true.mp (scan_sound row (by decide) Nat.one_pos l).1 z hz

private def Built (p n s : ℕ) : Prop :=
  (∑ x ∈ n.divisors, x = s) ∧ (∀ q, Nat.Prime q → p < q → n.Coprime q) ∧ 4 ∣ s ∧ Odd n

private theorem built75 : Built 5 75 124 := by
  refine ⟨?_,?_,by decide,⟨37,rfl⟩⟩
  · change (∑ x ∈ (3^1*5^2 : ℕ).divisors, x) = 124
    rw [(by decide : Nat.Coprime (3^1) (5^2)).sum_divisors_mul,
      geom_eq (by decide : Nat.Prime 3),geom_eq (by decide : Nat.Prime 5)]
    rfl
  intro q hq l
  exact (small_coprime hq (by omega : 3 < q) (by decide)).mul_left
    ((small_coprime hq l (by decide)).pow_left 2)

private theorem Built.next {p n s q : ℕ} (x : Built p n s) (hp : p < q)
    (hq : q.Prime) (large : 2 < q) (e : ℕ) : Built q (n*q^(e+1)) (s*geom q (e+1)) := by
  obtain ⟨eq,cp,div4,odd⟩ := x
  refine ⟨?_,?_,dvd_mul_of_dvd_left div4 _,odd.mul ((hq.odd_of_ne_two large.ne').pow)⟩
  · rw [((cp q hq hp).pow_right _).sum_divisors_mul,eq,geom_eq hq]
  exact fun r hr l => (cp r hr (hp.trans l)).mul_left ((small_coprime hr l hq.pos).pow_left _)

private theorem builtBase (a b : ℕ) : Built 23 (baseNumber a b) (prefixSum a b) := by
  have F := built75.next (by decide : 5 < 13) (by decide) (by decide) a
  exact F.next (by decide : 13 < 23) (by decide) (by decide) b

private theorem abundant_bound {n s p x y : ℕ} (de : s < 2*n)
    (pl : 37 ≤ p) (h : Ratio p 6 x y) : 10*(s*y) ≤ 27*(n*x) := by
  have rat : Ratio 37 6 x y := by
    refine ⟨h.1,?_⟩
    have e := Nat.mul_le_mul_right (y-x) pl
    rw [Nat.mul_sub, Nat.mul_sub] at e
    have h' := h.2
    omega
  have bound := join_le (show 1*s ≤ 2*n by omega) (crude rat)
  omega

private theorem sigma_lt {n d : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : ∑ x ∈ d.divisors, x < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd,lt⟩)
  unfold Nat.Deficient at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega


private theorem strict {n s x : ℕ} (h : ∀ d ∈ (n*x).properDivisors, d.Deficient)
    (hn : 0 < n) (hx : 1 < x) (eq : ∑ i ∈ n.divisors, i = s) : s < 2*n := by
  have lt : n < n*x := by simpa using Nat.mul_lt_mul_of_pos_left hx hn
  rw [← eq]
  exact sigma_lt h (dvd_mul_right _ _) lt

private theorem finish {n s : ℕ} (ok : Good n) (up : 10*s ≤ 27*n) (hw : n.Weird)
    (eq : ∑ x ∈ n.divisors, x = s) (div4 : 4 ∣ s) (odd : Odd n) :
    ∃ z ∈ [2,10,50], s = 2*n+z := by
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at eq
  by_cases hh : z+1 ∈ [2,10,50]
  · exact ⟨_,hh,by omega⟩
  obtain ⟨k,hk⟩ := odd
  have nz : ¬ holes (z+1) := fun h => (h.2.resolve_right hh) (by omega)
  obtain ⟨T,hT,et⟩ := ok (z+1) (by omega) nz
  have sub : T ⊆ n.properDivisors := by
    intro x hx
    have le : x ≤ z+1 := by rw [← et]; exact single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hx
    exact Nat.mem_properDivisors.mpr ⟨(Nat.mem_divisors.mp (hT hx)).1,by omega⟩
  exfalso
  apply hw.2
  refine ⟨by omega, n.properDivisors \ T, sdiff_subset, ?_⟩
  have h := sum_sdiff (f := fun i => i) sub
  change ∑ i ∈ n.properDivisors \ T, i = n
  omega

private theorem cover_all {u v p q r t a b c d e f g h : ℕ}
    (ul : 37 ≤ u) (uv : u < v) (vp : v < p) (pq : p < q) (qr : q < r) (rt : r < t)
    (uu : u < 150) (sz : baseNumber a b*u^(c+1)*v^(d+1)*p^(e+1)*q^(f+1)*r^(g+1)*t^(h+1) < 10^21) : Good (baseNumber a b*u^(c+1)*v^(d+1)*p^(e+1)*q^(f+1)*r^(g+1)*t^(h+1)) := by
  have upos : 0 < u := by omega
  have vpos : 0 < v := by omega
  have ppos : 0 < p := by omega
  have qpos : 0 < q := by omega
  have rpos : 0 < r := by omega
  have tpos : 0 < t := by omega
  let k := extra a b*u^c*v^d*p^e*q^f*r^g*t^h
  have kp : 0 < k := by unfold k extra; positivity
  have en : baseNumber a b*u^(c+1)*v^(d+1)*p^(e+1)*q^(f+1)*r^(g+1)*t^(h+1) = 22425*u*v*p*q*r*t*k := by
    unfold k
    rw [fold_prefix,pow_succ u,pow_succ v,pow_succ p,pow_succ q,pow_succ r,pow_succ t]
    ac_rfl
  rw [en] at sz ⊢
  exact coverage ul uv vp pq qr rt uu kp sz

private theorem prime_bounds {u v p q r t a b c d e f g h : ℕ}
    (ul : 37 ≤ u) (uv : u < v) (vp : v < p) (pq : p < q) (qr : q < r) (rt : r < t)
    (sz : baseNumber a b*u^(c+1)*v^(d+1)*p^(e+1)*q^(f+1)*r^(g+1)*t^(h+1) < 10^21) :
    baseNumber a b * 37^6 < 10^21 ∧ q ≤ 15000 ∧ c < 5 ∧ d < 5 ∧ e < 5 ∧ f < 5 := by
  have lo : 22425 ≤ baseNumber a b := by
    rw [fold_prefix]
    exact Nat.le_mul_of_pos_right _ (by unfold extra; positivity)
  have su := Nat.le_self_pow (Nat.succ_ne_zero c) u
  have lu := (by omega : 37 ≤ u).trans su
  have sv := Nat.le_self_pow (Nat.succ_ne_zero d) v
  have lv := (by omega : 37 ≤ v).trans sv
  have sp := Nat.le_self_pow (Nat.succ_ne_zero e) p
  have lp := (by omega : 37 ≤ p).trans sp
  have sq := Nat.le_self_pow (Nat.succ_ne_zero f) q
  have lq := (by omega : 37 ≤ q).trans sq
  have sr := Nat.le_self_pow (Nat.succ_ne_zero g) r
  have lr := (by omega : 37 ≤ r).trans sr
  have st := Nat.le_self_pow (Nat.succ_ne_zero h) t
  have lt := (by omega : 37 ≤ t).trans st
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [show (37:ℕ)^6 = 37*37*37*37*37*37 by decide, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      ← mul_assoc, ← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ lu) lv) lp) lq) lr) lt).trans_lt sz
  · by_contra! big
    exact absurd ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (lo) lu) lv) lp) ((by omega : 15000 ≤ q).trans sq)) ((by omega : 15000 ≤ r).trans sr)) ((by omega : 15000 ≤ t).trans st)).trans_lt sz) (by decide)
  · by_contra! big
    have high := (Nat.pow_le_pow_left (by omega : 37 ≤ u) 6).trans (Nat.pow_le_pow_right
      (by omega : 0 < u) (by omega : 6 ≤ c+1))
    exact absurd ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (lo) high) lv) lp) lq) lr) lt).trans_lt sz) (by decide)
  · by_contra! big
    have high := (Nat.pow_le_pow_left (by omega : 37 ≤ v) 6).trans (Nat.pow_le_pow_right
      (by omega : 0 < v) (by omega : 6 ≤ d+1))
    exact absurd ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (lo) lu) high) lp) lq) lr) lt).trans_lt sz) (by decide)
  · by_contra! big
    have high := (Nat.pow_le_pow_left (by omega : 37 ≤ p) 6).trans (Nat.pow_le_pow_right
      (by omega : 0 < p) (by omega : 6 ≤ e+1))
    exact absurd ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (lo) lu) lv) high) lq) lr) lt).trans_lt sz) (by decide)
  · by_contra! big
    have high := (Nat.pow_le_pow_left (by omega : 37 ≤ q) 6).trans (Nat.pow_le_pow_right
      (by omega : 0 < q) (by omega : 6 ≤ f+1))
    exact absurd ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (lo) lu) lv) lp) high) lr) lt).trans_lt sz) (by decide)

private theorem abundant {n s : ℕ} (w : n.Weird) (h : ∑ x ∈ n.divisors, x = s) : 2*n < s := by
  have a := w.1
  change n < ∑ x ∈ n.properDivisors, x at a
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  omega

set_option maxHeartbeats 1500000 in
private theorem excluded {u v p q r t a b c d e f g h : ℕ}
    (ul : 37 ≤ u) (uv : u < v) (vp : v < p) (pq : p < q) (qr : q < r) (rt : r < t)
    (hu : u.Prime) (hv : v.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ht : t.Prime)
    (sz : baseNumber a b*u^(c+1)*v^(d+1)*p^(e+1)*q^(f+1)*r^(g+1)*t^(h+1) < 10^21)
    (hw : (baseNumber a b*u^(c+1)*v^(d+1)*p^(e+1)*q^(f+1)*r^(g+1)*t^(h+1)).Weird)
    (hd : ∀ x ∈ (baseNumber a b*u^(c+1)*v^(d+1)*p^(e+1)*q^(f+1)*r^(g+1)*t^(h+1)).properDivisors, x.Deficient) : False := by
  have F := builtBase a b
  have Fu := F.next (by omega : 23 < u) hu (by omega) c
  have Fv := Fu.next uv hv (by omega) d
  have Fp := Fv.next vp hp (by omega) e
  have Fq := Fp.next pq hq (by omega) f
  have Fr := Fq.next qr hr (by omega) g
  obtain ⟨sum,_,div4,odd⟩ := Fr.next rt ht (by omega) h
  have gp := Nat.le_self_pow (Nat.succ_ne_zero g) r
  have ht' := Nat.le_self_pow (Nat.succ_ne_zero h) t
  have qx : q^2 ≤ r^(g+1)*t^(h+1) := by
    rw [pow_two]
    exact Nat.mul_le_mul (qr.le.trans gp) ((qr.trans rt).le.trans ht')
  have px : p^3 ≤ q^(f+1)*(r^(g+1)*t^(h+1)) := by
    rw [pow_succ' p 2]
    exact Nat.mul_le_mul (pq.le.trans (Nat.le_self_pow (Nat.succ_ne_zero f) q))
      ((Nat.pow_le_pow_left pq.le 2).trans qx)
  have vx : v^4 ≤ p^(e+1)*(q^(f+1)*(r^(g+1)*t^(h+1))) := by
    rw [pow_succ' v 3]
    exact Nat.mul_le_mul (vp.le.trans (Nat.le_self_pow (Nat.succ_ne_zero e) p))
      ((Nat.pow_le_pow_left vp.le 3).trans px)
  have ux : u^5 ≤ v^(d+1)*(p^(e+1)*(q^(f+1)*(r^(g+1)*t^(h+1)))) := by
    rw [pow_succ' u 4]
    exact Nat.mul_le_mul (uv.le.trans (Nat.le_self_pow (Nat.succ_ne_zero d) v))
      ((Nat.pow_le_pow_left uv.le 4).trans vx)
  have x1 : 1 < r^(g+1)*t^(h+1) := by
    have := (Nat.pow_le_pow_left (by omega : 37 ≤ q) 2).trans qx
    omega
  have xq : 1 < q^(f+1)*(r^(g+1)*t^(h+1)) :=
    x1.trans_le (Nat.le_mul_of_pos_left _ (pow_pos hq.pos _))
  have xp : 1 < p^(e+1)*(q^(f+1)*(r^(g+1)*t^(h+1))) :=
    xq.trans_le (Nat.le_mul_of_pos_left _ (pow_pos hp.pos _))
  have xv : 1 < v^(d+1)*(p^(e+1)*(q^(f+1)*(r^(g+1)*t^(h+1)))) :=
    xp.trans_le (Nat.le_mul_of_pos_left _ (pow_pos hv.pos _))
  have xu : 1 < u^(c+1)*(v^(d+1)*(p^(e+1)*(q^(f+1)*(r^(g+1)*t^(h+1))))) :=
    xv.trans_le (Nat.le_mul_of_pos_left _ (pow_pos hu.pos _))
  have bp : 0 < baseNumber a b := by unfold baseNumber; positivity
  have sp : 0 < prefixSum a b := by
    exact Nat.mul_pos (Nat.mul_pos (by decide : 0 < 124) (geom_pos ..)) (geom_pos ..)
  have bu := Nat.mul_pos bp (pow_pos hu.pos (c+1))
  have su := Nat.mul_pos sp (geom_pos u (c+1))
  have bv := Nat.mul_pos bu (pow_pos hv.pos (d+1))
  have sv := Nat.mul_pos su (geom_pos v (d+1))
  rw [mul_assoc _ (r^(g+1)) (t^(h+1)),mul_assoc _ (q^(f+1))] at hd
  have dep := strict hd (Nat.mul_pos bv (pow_pos hp.pos _)) xq Fp.1
  rw [mul_assoc _ (p^(e+1))] at hd
  have dev := strict hd bv xp Fv.1
  rw [mul_assoc _ (v^(d+1))] at hd
  have deu := strict hd bu xv Fu.1
  rw [mul_assoc _ (u^(c+1))] at hd
  have de := strict hd bp xu F.1
  have ratu := (ratio_one (by omega : u ≤ v) (d+1)).mul
    ((ratio_one (by omega : u ≤ p) (e+1)).mul
    ((ratio_one (by omega : u ≤ q) (f+1)).mul
    ((ratio_one (by omega : u ≤ r) (g+1)).mul
    ((ratio_one (by omega : u ≤ t) (h+1))))))
  have ratv := (ratio_one (by omega : v ≤ p) (e+1)).mul
    ((ratio_one (by omega : v ≤ q) (f+1)).mul
    ((ratio_one (by omega : v ≤ r) (g+1)).mul
    ((ratio_one (by omega : v ≤ t) (h+1)))))
  have ratp := (ratio_one (by omega : p ≤ q) (f+1)).mul
    ((ratio_one (by omega : p ≤ r) (g+1)).mul
    ((ratio_one (by omega : p ≤ t) (h+1))))
  have ratq := (ratio_one (by omega : q ≤ r) (g+1)).mul
    ((ratio_one (by omega : q ≤ t) (h+1)))
  have full := (ratio_one (le_refl u) (c+1)).mul ratu
  have up := abundant_bound de ul full
  have uu := first_bound (envelope a b) full (by simpa only [baseNumber,prefixSum,mul_assoc] using abundant hw sum)
  obtain ⟨z,hz,eq⟩ := finish (cover_all ul uv vp pq qr rt uu sz) (by simpa only [mul_assoc] using up)
    hw sum div4 odd
  obtain ⟨budget,qu,cu,du,eu,fu⟩ := prime_bounds ul uv vp pq qr rt sz
  have twice := Nat.mul_lt_mul_of_pos_left sz (by decide : 0 < 2)
  simp only [← mul_assoc] at deu dev dep twice eq
  rw [mul_assoc _ (r^(g+1)) (t^(h+1))] at twice eq
  rw [mul_assoc _ (geom r (g+1)) (geom t (h+1))] at eq
  have cert := lookup budget hz
  have szp := twice
  have eqp := eq
  rw [mul_assoc _ (q^(f+1))] at szp eqp
  rw [mul_assoc _ (geom q (f+1))] at eqp
  have szv := szp
  have eqv := eqp
  rw [mul_assoc _ (p^(e+1))] at szv eqv
  rw [mul_assoc _ (geom p (e+1))] at eqv
  have szu := szv
  have equ := eqv
  rw [mul_assoc _ (v^(d+1))] at szu equ
  rw [mul_assoc _ (geom v (d+1))] at equ
  have c₁ := step_sound cert sp de szu equ (by omega) ul hu (by omega) cu ratu ux
  have c₂ := step_sound c₁ su deu szv eqv uv (by omega) hv (by omega) du ratv vx
  have c₃ := step_sound c₂ sv dev szp eqp vp (by omega) hp (by omega) eu ratp px
  have c₄ := step_sound c₃ (Nat.mul_pos sv (geom_pos ..)) dep twice eq pq (by omega) hq qu fu ratq qx
  obtain ⟨_,_,_,_,_,_,_,bad⟩ := rule_sound c₄
    (Nat.mul_pos (by omega) (pow_pos hq.pos (f+1)))
    (Nat.mul_pos (Nat.mul_pos sv (geom_pos ..)) (geom_pos ..)) (by omega) twice eq
  contradiction

private def Fits (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private theorem get_slots {xs : List (ℕ × ℕ)} {tail : List (ℕ × ℕ × Bool)}
    (h : List.Forall₂ Fits ((3,1,true)::(5,2,true)::(13,1,false)::(23,1,false)::tail) xs) :
    ∃ (a b : ℕ) (ys : List (ℕ × ℕ)), xs = (3,1)::(5,2)::(13,a)::(23,b)::ys ∧
      1 ≤ a ∧ 1 ≤ b ∧ List.Forall₂ Fits tail ys := by
  cases h with | cons h3 rest =>
  cases rest with | cons h5 rest =>
  cases rest with | cons h13 rest =>
  cases rest with | cons h23 rest =>
  refine ⟨_,_,_,?_,h13.2.2.1,h23.2.2.1,rest⟩
  apply congrArg₂ List.cons
  · exact Prod.ext h3.2.1.symm (h3.2.2.2 rfl).symm
  apply congrArg₂ List.cons
  · exact Prod.ext h5.2.1.symm (h5.2.2.2 rfl).symm
  apply congrArg₂ List.cons
  · exact Prod.ext h13.2.1.symm rfl
  apply congrArg₂ List.cons
  · exact Prod.ext h23.2.1.symm rfl
  rfl

private theorem free_slot {p : ℕ} {xs : List (ℕ × ℕ)} {tail : List (ℕ × ℕ × Bool)}
    (h : List.Forall₂ Fits ((p,1,false)::tail) xs) :
    ∃ (e : ℕ) (ys : List (ℕ × ℕ)), xs = (p,e)::ys ∧ 1 ≤ e ∧ List.Forall₂ Fits tail ys := by
  cases h with | cons hp rest =>
  exact ⟨_,_,congrArg₂ List.cons (Prod.ext hp.2.1.symm rfl) rfl,hp.2.2.1,rest⟩

private def Chain (ys : List (ℕ × ℕ)) (start : ℕ) : Prop :=
  ys.foldr (fun x rest cutoff =>
    cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1+2))
    (fun _ : ℕ => True) start

private theorem lower {ys : List (ℕ × ℕ)} {l k : ℕ} (h : Chain ys k) (le : l ≤ k) : Chain ys l := by
  cases ys with
  | nil => trivial
  | cons y ys => exact ⟨le.trans h.1,h.2⟩

private theorem six {ia ib : ℕ} (ap : 1 ≤ ia) (bp : 1 ≤ ib)
    (ys : List (ℕ × ℕ)) (len : ys.length = 6) (tail : Chain ys 37) :
    let n := (((3,1)::(5,2)::(13,ia)::(23,ib)::ys).map fun (p,e) => p^e).prod
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  obtain ⟨⟨u,ic⟩,zs,rfl⟩ := List.exists_cons_of_ne_nil (show ys ≠ [] by intro e; simp [e] at len)
  obtain ⟨⟨v,id⟩,ws,rfl⟩ := List.exists_cons_of_ne_nil (show zs ≠ [] by intro e; simp [e] at len)
  cases ws with
  | nil => simp at len
  | cons x ys =>
    obtain ⟨p,ie⟩ := x
    obtain ⟨⟨q,jf⟩,⟨r,ig⟩,⟨t,ih⟩,rfl⟩ := List.length_eq_three.mp (show ys.length = 3 by simpa using len)
    simp only [Chain,List.foldr_cons,List.foldr_nil] at tail
    obtain ⟨ul,_,hu,_,cp,uv,_,hv,_,dp,vp,_,hp,_,ep,pq,_,hq,_,fp,qr,_,hr,_,gp,rt,_,ht,_,hh,_⟩ := tail
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show ia ≠ 0 by omega)
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show ib ≠ 0 by omega)
    obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show ic ≠ 0 by omega)
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show id ≠ 0 by omega)
    obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show ie ≠ 0 by omega)
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show jf ≠ 0 by omega)
    obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show ig ≠ 0 by omega)
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show ih ≠ 0 by omega)
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,pow_one,← mul_assoc]
    exact excluded (a := a) (b := b) (c := c) (d := d) (e := e) (f := f) (g := g) (h := h)
      ul (by omega) (by omega) (by omega) (by omega) (by omega) hu hv hp hq hr ht

end OMA.SixAbove23
open OMA.SixAbove23

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  refine ⟨?_,?_,?_⟩
  · intro xs ys hyp _
    obtain ⟨slots,tail,len⟩ := hyp
    obtain ⟨ia,ib,zs,rfl,ap,bp,rest⟩ := get_slots slots
    cases rest
    exact six ap bp ys len (lower (k := 39) tail (by decide))
  · intro xs ys hyp _
    obtain ⟨slots,tail,len⟩ := hyp
    obtain ⟨ia,ib,zs,rfl,ap,bp,rest⟩ := get_slots slots
    obtain ⟨ic,ws,rfl,cp,rest⟩ := free_slot rest
    obtain ⟨id,ts,rfl,dp,rest⟩ := free_slot rest
    cases rest
    exact six ap bp ((37,ic)::(41,id)::ys) (by simp [len])
      ⟨le_rfl,(by decide : 2 < 37),(by decide : Nat.Prime 37),⟨18,rfl⟩,cp,
       (by decide : 37+2 ≤ 41),(by decide : 2 < 41),(by decide : Nat.Prime 41),⟨20,rfl⟩,dp,tail⟩
  intro xs ys hyp _
  obtain ⟨slots,tail,len⟩ := hyp
  obtain ⟨ia,ib,zs,rfl,ap,bp,rest⟩ := get_slots slots
  obtain ⟨ic,ws,rfl,cp,rest⟩ := free_slot rest
  cases rest
  exact six ap bp ((37,ic)::ys) (by simp [len])
    ⟨le_rfl,(by decide : 2 < 37),(by decide : Nat.Prime 37),⟨18,rfl⟩,cp,
      lower (ys := ys) (l := 39) (k := 45) tail (by decide)⟩
