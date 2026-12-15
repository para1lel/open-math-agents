import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1
-- Credit: @para1lel
-- H2 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3, 2, true), (5, 1, false), (17, 1, false)] 19 7 (10 ^ 21)

/- Every sum from 193 through 446 is already covered by proper divisors
of 765. Adjoining the least prime d and 3d gives a seed for an interval
of length proportional to d. At the next prime the small gaps are isolated,
so the quotient can be decreased by at most one to interpolate the sums. -/
namespace OMA.SevenAfterSeventeen
open Finset

private abbrev M : ℕ := 3^2*5^1*17
private def holes : List ℕ := [2,7,11,39,43,192]
private def first : List ℕ := [19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167]
private theorem first_list : ∀ i ∈ List.range 170, 19 ≤ i → Nat.Prime i → i ∈ first := by decide +kernel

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

/-- Build an interval with a scaled copy of a second interval. The small
    unscaled summands fill in the gaps between consecutive multiples. -/
theorem Covers.scale {c : ℕ} {A B : Finset ℕ} {n m p : ℕ} (ha : Covers c A n) (hb : Covers c B m)
    (cp : 0 < c) (hm : 2*c ≤ m) (hp : 0 < p) (hw : c * p + 2*c ≤ n)
    (dis : Disjoint A (B.image (· * p))) :
    Covers c (A ∪ B.image (· * p)) (n + (m-c) * p) := by
  intro z lo hi
  by_cases hz : z + c ≤ n
  · exact ha.mono subset_union_left z lo hz
  let y := min ((z-c)/p) (m-c)
  have yl : c ≤ y := le_min ((Nat.le_div_iff_mul_le hp).mpr (by omega)) (by omega)
  have yu : y ≤ m - c := min_le_right _ _
  have ylo : y * p ≤ z - c := (Nat.le_div_iff_mul_le hp).mp (min_le_left _ _)
  have yhi : z - y * p + c ≤ n := by
    unfold y
    rcases le_total ((z-c)/p) (m-c) with h | h
    · rw [min_eq_left h]
      have pl := Nat.le_mul_of_pos_left p cp
      have := Nat.lt_div_mul_add (a := z-c) hp
      omega
    · rw [min_eq_right h]
      omega
  obtain ⟨T, ht, et⟩ := ha (z - y*p) (by omega) yhi
  obtain ⟨U, hu, eu⟩ := hb y yl (by omega)
  refine ⟨T ∪ U.image (· * p), union_subset_union ht (image_mono _ hu), ?_⟩
  rw [sum_union (dis.mono ht (image_mono _ hu)), sum_image, et]
  · rw [← sum_mul, eu]
    omega
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hp e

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
  | n, d :: L => decide (d + 386 ≤ n) && growth (n+d) L

private theorem extend_list {L : List ℕ} {A : Finset ℕ} {n c : ℕ} (base : Covers c A n)
    (nodup : L.Nodup) (dis : ∀ d ∈ L, d ∉ A) (ok : growth n L = true) (cl : c ≤ 193) :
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

private def base : List ℕ := [1,3,5,9,15,17,45,51,85,153,255]
private def seed (d : ℕ) := base ++ [d,3*d]
private def rest (d : ℕ) := [5*d,9*d,15*d,17*d,45*d,51*d,85*d,153*d,255*d]

private theorem seeds : base.Nodup ∧ (∀ x ∈ base, x ∣ M ∧ x < M) ∧
    (∀ i ∈ List.range 193, i ∉ holes → (mask base).testBit i = true) ∧
    (∀ i ∈ holes, i-1 ∉ holes) := by decide +kernel

private theorem tiny {n z : ℕ} (dv : M ∣ n) (np : 0 < n)
    (hu : z < 193) (miss : z ∉ holes) : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = z := by
  obtain ⟨hn,ds,bits,_⟩ := seeds
  obtain ⟨T,hT,e⟩ := witness hn (bits z (List.mem_range.mpr (by omega)) miss)
  refine ⟨T,?_,e⟩
  intro v hv
  obtain ⟨div,lt⟩ := ds v (List.mem_toFinset.mp (hT hv))
  exact Nat.mem_properDivisors.mpr ⟨div.trans dv,lt.trans_le (Nat.le_of_dvd np dv)⟩

set_option maxRecDepth 6000 in
private theorem seed_test : ∀ d ∈ first,
    (seed d).Nodup ∧ (∀ x ∈ seed d, x ∣ M*d ∧ x < M*d) ∧
    (∀ i ∈ List.range (639+4*d), 193 ≤ i → i+193 ≤ 639+4*d → (mask (seed d)).testBit i = true) ∧
    (rest d).Nodup ∧ (∀ x ∈ rest d, x ∉ (seed d).toFinset ∧ x ∣ M*d ∧ x < M*d) ∧
    growth (639+4*d) (rest d) = true ∧ 639*d ≤ 639+4*d+(rest d).sum := by decide +kernel

private theorem start {d : ℕ} (hd : d ∈ first) : Covers 193 (M*d).properDivisors (639*d) := by
  obtain ⟨hn,ds,bits,nod,dis,ok,lim⟩ := seed_test d hd
  have ha : Covers 193 (seed d).toFinset (639+4*d) := by
    intro z lo hi
    exact witness hn (bits z (List.mem_range.mpr (by omega)) lo hi)
  have cov := extend_list ha nod (fun v h => (dis v h).1) ok le_rfl
  intro z lo hi
  refine (cov.mono ?_) z lo (hi.trans lim)
  intro v hv
  rcases mem_union.mp hv with h | h
  · exact Nat.mem_properDivisors.mpr (ds v (List.mem_toFinset.mp h))
  exact Nat.mem_properDivisors.mpr (dis v (List.mem_toFinset.mp h)).2

private theorem scaled_disjoint {A M : Finset ℕ} {a p : ℕ}
    (ha : ∀ x ∈ A, x ∣ a) (hp : p.Prime) (hc : a.Coprime p) :
    Disjoint A (M.image (· * p)) := by
  refine Finset.disjoint_left.mpr ?_
  intro d hd hm
  obtain ⟨x, _, rfl⟩ := mem_image.mp hm
  exact hp.coprime_iff_not_dvd.mp hc.symm ((dvd_mul_left _ _).trans (ha _ hd))

private theorem extend_prime {a v p c : ℕ} (h : Covers c a.properDivisors v) (hp : p.Prime)
    (hc : a.Coprime p) (cp : 0 < c) (hsize : c*p + 2*c ≤ v) : Covers c (a*p).properDivisors (v*p) := by
  have dvd : ∀ d ∈ a.properDivisors, d ∣ a := fun _ x => (Nat.mem_properDivisors.mp x).1
  have h' := h.scale h cp (by omega) hp.pos hsize (scaled_disjoint dvd hp hc)
  intro z lo hi
  refine (h'.mono ?_) z lo ?_
  · intro d hd
    rcases mem_union.mp hd with h | h
    · obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp h
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dv _, lt.trans_le (Nat.le_mul_of_pos_right _ hp.pos)⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hx
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dv p, Nat.mul_lt_mul_of_pos_right lt hp.pos⟩
  · rw [Nat.sub_mul]; omega

private theorem small_coprime {a p : ℕ} (hp : p.Prime) (hl : 19 ≤ p) (ha : 0 < a) (hh : a < 19) :
    a.Coprime p := by
  exact (hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd ha d; omega)).symm

private theorem coprime_base {p : ℕ} (hp : p.Prime) (hl : 19 ≤ p) : M.Coprime p := by
  change Nat.Coprime (3^2*5^1*17) p
  have c : Nat.Coprime 3 p := small_coprime hp hl (by decide) (by decide)
  have c5 : Nat.Coprime 5 p := small_coprime hp hl (by decide) (by decide)
  exact ((c.pow_left 2).mul_left (c5.pow_left 1)).mul_left (small_coprime hp hl (by decide : 0 < 17) (by decide))


private theorem interpolation {a v p w : ℕ} (h : Covers 193 a.properDivisors v) (hp : p.Prime)
    (hc : a.Coprime p) (dv : M ∣ a) (ap : 0 < a) (hsize : 2*p + 386 ≤ v) (ww : w+193 ≤ v) :
    Covers 193 (a*p).properDivisors (w*p) := by
  have dvd : ∀ d ∈ a.properDivisors, d ∣ a := fun _ x => (Nat.mem_properDivisors.mp x).1
  have dis := scaled_disjoint (M := a.properDivisors) dvd hp hc
  have pp := hp.pos
  let B := a.properDivisors
  have sum : Covers 193 (B ∪ B.image (· * p)) (v+(v-193)*p) := by
    intro z lo hi
    by_cases hz : z+193 ≤ v
    · exact h.mono subset_union_left z lo hz
    let y := min ((z-193)/p) (v-193)
    have yu : y ≤ v-193 := min_le_right _ _
    have yl : y*p ≤ z-193 := (Nat.le_div_iff_mul_le pp).mp (min_le_left _ _)
    have yhi : z-y*p+193 ≤ v := by
      unfold y
      rcases le_total ((z-193)/p) (v-193) with e|e
      · rw [min_eq_left e]
        have := Nat.lt_div_mul_add (a := z-193) pp
        omega
      rw [min_eq_right e]; omega
    have choose : ∃ w ≤ y, z-w*p+193 ≤ v ∧ ∃ U ⊆ B, ∑ x ∈ U, x = w := by
      by_cases big : 193 ≤ y
      · exact ⟨y,le_rfl,yhi,h y big (by omega)⟩
      by_cases bad : y ∈ holes
      · have yy : y = (z-193)/p := by unfold y at *; omega
        have upper := Nat.lt_div_mul_add (a := z-193) pp
        rw [← yy] at upper
        refine ⟨y-1,Nat.sub_le ..,?_,tiny dv ap (by omega) (seeds.2.2.2 _ bad)⟩
        rw [Nat.sub_mul,one_mul]; omega
      exact ⟨y,le_rfl,yhi,tiny dv ap (by omega) bad⟩
    obtain ⟨w,hw,hw',U,hu,eu⟩ := choose
    have := (Nat.mul_le_mul_right p hw).trans yl
    obtain ⟨T,ht,et⟩ := h (z-w*p) (by omega) hw'
    refine ⟨T ∪ U.image (· * p), union_subset_union ht (image_mono _ hu), ?_⟩
    rw [sum_union (dis.mono ht (image_mono _ hu)), sum_image, et]
    · rw [← sum_mul,eu]; omega
    exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right pp e
  intro z lo hi
  refine (sum.mono ?_) z lo ?_
  · intro d hd
    rcases mem_union.mp hd with h | h
    · obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp h
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dv _, lt.trans_le (Nat.le_mul_of_pos_right _ hp.pos)⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hx
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dv p, Nat.mul_lt_mul_of_pos_right lt hp.pos⟩
  · exact hi.trans ((Nat.mul_le_mul_right p (show w ≤ v-193 by omega)).trans (Nat.le_add_left ..))

private theorem lift_blocks {k a b z c : ℕ} (kp : 0 < k) (ku : k ≤ 78000000) (cl : c ≤ 193)
    (bl : 20000000000 ≤ b) (block : Covers c a.properDivisors (b+c))
    (lo : c ≤ z) (hi : z ≤ b*k) : ∃ T ⊆ (a*k).properDivisors, ∑ x ∈ T, x = z := by
  have sub : a.properDivisors ⊆ (a*k).properDivisors := by
    intro d hd
    obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dvd _, lt.trans_le (Nat.le_mul_of_pos_right _ kp)⟩
  by_cases hsmall : z ≤ b
  · exact (block.mono sub) z lo (by omega)
  let w := c+(z-c)%k
  let y := (z-c)/k
  have eq : w + y*k = z := by
    unfold w y
    rw [mul_comm _ k, add_assoc, Nat.mod_add_div, Nat.add_sub_of_le lo]
  have wu : w < c+k := Nat.add_lt_add_left (Nat.mod_lt _ kp) _
  obtain ⟨V,hV,eV⟩ := block w (Nat.le_add_right ..) (by omega)
  have yl : c ≤ y := by
    by_contra! h
    have := Nat.mul_le_mul_right k (show y ≤ 193 by omega)
    omega
  let T := V.filter fun v => ¬ k ∣ v
  have sk : k ∣ ∑ x ∈ V with k ∣ x, x := dvd_sum fun x hx => (mem_filter.mp hx).2
  obtain ⟨u,hu⟩ := sk
  have sw : (∑ x ∈ T, x) + (y+u)*k = z := by
    have hs := sum_filter_add_sum_filter_not V (fun v => k ∣ v) id
    change (∑ x ∈ V with k ∣ x, x) + (∑ x ∈ T, x) = ∑ x ∈ V, x at hs
    rw [hu,eV] at hs
    rw [add_mul, mul_comm u k]; omega
  have yh : y+u ≤ b := Nat.le_of_mul_le_mul_right (by omega : (y+u)*k ≤ b*k) kp
  obtain ⟨U,hU,eU⟩ := block (y+u) (by omega) (by omega)
  have dis : Disjoint T (U.image (· * k)) := by
    refine Finset.disjoint_left.mpr ?_
    intro d hd hm
    obtain ⟨x,_,rfl⟩ := mem_image.mp hm
    exact (mem_filter.mp hd).2 (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * k), union_subset ?_ ?_, ?_⟩
  · exact (filter_subset _ _).trans (hV.trans sub)
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp (hU hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dvd k, Nat.mul_lt_mul_of_pos_right lt kp⟩
  rw [sum_union dis, sum_image]
  · rw [← sum_mul,eU,sw]
  exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right kp e

private theorem blocks {d m p q r s t : ℕ} (du : d < 170) (dd : d.Prime) (dl : 19 ≤ d) (dm : d < m)
    (hm : m.Prime) (ml : 23 ≤ m) (mp : m < p) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hl : 29 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (st : s < t) (ql : 29 ≤ q) (rl : 31 ≤ r) (sl : 33 ≤ s)
    (mu : m < 641) (pu : p < 1246) (qu : q ≤ 3200)
    (ru : r ≤ 15000) (su : s ≤ 320000) (tu : t ≤ 2900000000) :
    Covers 193 (M*d*m*p*q*r*s*t).properDivisors (2*M*d*m*p*q*r*s+193) := by
  have mpos := hm.pos
  have pl := hp.pos
  have qp := hq.pos
  have rp := hr.pos
  have sp := hs.pos
  have dp := dd.pos
  have cp : 0 < (193:ℕ) := by decide
  have init := start (first_list d (List.mem_range.mpr du) dl dd)
  have dl' := Nat.mul_le_mul_left 639 dl
  have base := interpolation (w := 620*d) init hm
    ((coprime_base hm (by omega)).mul_left ((Nat.coprime_primes dd hm).mpr dm.ne)) (dvd_mul_right ..) (by unfold M; positivity) (by omega) (by omega)
  have cop : ∀ w : ℕ, w.Prime → m < w → (M*d*m).Coprime w := fun w hw mw =>
    ((coprime_base hw (by omega)).mul_left
      ((Nat.coprime_primes dd hw).mpr (by omega))).mul_left ((Nat.coprime_primes hm hw).mpr mw.ne)
  have mlim := Nat.mul_le_mul (Nat.mul_le_mul_left 620 dl) ml
  have h1 := extend_prime base hp (cop p hp mp) cp (by omega)
  have l1 := Nat.mul_le_mul mlim hl
  have h2 := extend_prime h1 hq ((cop q hq (by omega)).mul_left
    ((Nat.coprime_primes hp hq).mpr pq.ne)) cp (by omega)
  have l2 := Nat.mul_le_mul l1 ql
  have h3 := extend_prime h2 hr (((cop r hr (by omega)).mul_left
    ((Nat.coprime_primes hp hr).mpr (by omega))).mul_left
    ((Nat.coprime_primes hq hr).mpr qr.ne)) cp (by omega)
  have l3 := Nat.mul_le_mul l2 rl
  have h4 := extend_prime h3 hs ((((cop s hs (by omega)).mul_left
    ((Nat.coprime_primes hp hs).mpr (by omega))).mul_left
    ((Nat.coprime_primes hq hs).mpr (by omega))).mul_left
    ((Nat.coprime_primes hr hs).mpr rs.ne)) cp (by omega)
  have h5 := interpolation (w := 600*d*m*p*q*r*s) h4 ht (((((cop t ht (by omega)).mul_left
    ((Nat.coprime_primes hp ht).mpr (by omega))).mul_left
    ((Nat.coprime_primes hq ht).mpr (by omega))).mul_left
    ((Nat.coprime_primes hr ht).mpr (by omega))).mul_left
    ((Nat.coprime_primes hs ht).mpr st.ne)) (by
      repeat' first | exact dvd_mul_right .. | apply dvd_mul_of_dvd_left) (by unfold M; positivity) (by
      have := Nat.mul_le_mul l3 sl
      omega) (by
        have mul : 193 ≤ 20*d*m*p*q*r*s := le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 20 dl) ml) hl) ql) rl) sl)
        exact (Nat.add_le_add_left mul _).trans (le_of_eq (by ring)))
  have big : 2*M*d+193 ≤ 600*d*t := by
    have easy : 2*M*d+193 ≤ 600*d*19 := by change 2*765*d+_ ≤ _;omega
    exact easy.trans (Nat.mul_le_mul_left _ (by omega))
  have low : 0 < m*p*q*r*s := by positivity
  intro z lo hi
  refine h5 z lo (hi.trans ?_)
  calc
    2*M*d*m*p*q*r*s+193 ≤ (2*M*d+193)*(m*p*q*r*s) := by
      rw [add_mul]; have := Nat.le_mul_of_pos_right (193) low; simp only [mul_assoc] at *; omega
    _ ≤ (600*d*t)*(m*p*q*r*s) := Nat.mul_le_mul_right _ big
    _ = 600*d*m*p*q*r*s*t := by ring

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => geom p i + p^(i+1)



private def factor (m p d f e u v a : ℕ) := 5^f*17^e*d^u*m^v*p^a
private def core (m p d f e u v a : ℕ) := 3^2*5^(f+1)*17^(e+1)*d^(u+1)*m^(v+1)*p^(a+1)
private def sigma (m p d f e u v a : ℕ) :=
  geom 3 2*geom 5 (f+1)*geom 17 (e+1)*geom d (u+1)*geom m (v+1)*geom p (a+1)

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

private def reject (q n s z : ℕ) : Bool :=
  decide (n ≤ s) || rule n s z fun bound w g =>
    (List.range bound).all fun i =>
      let x := ((i+1)*s-w)/g
      decide (x ≤ q^3)

private def checkGap (p n s z : ℕ) : Bool :=
  rule n s z fun _ _ _ =>
    (List.range (min 3200 (4*n/(n-s))-p)).all fun i =>
      let q := i+(p+1)
      decide (2*10^21 ≤ n*q^4) || decide (¬ Nat.Coprime 223092870 q) || (List.range 6).all fun j =>
        decide (2*10^21 ≤ n*q^(j+1)*q^3) || reject q (n*q^(j+1)) (s*geom q (j+1)) z

/-- At each prime, pass only the remaining quotient to the next check. -/
private def scan (cap b limit : ℕ) (test : ℕ → ℕ → Bool) : Bool :=
  (List.range limit).all fun i => decide (cap < b^i) || test (cap / b^i) i

private theorem scan_sound {cap b limit i tail : ℕ} {test : ℕ → ℕ → Bool}
    (ok : scan cap b limit test = true) (hb : 0 < b) (hi : i < limit)
    (ht : 0 < tail) (h : tail * b^i ≤ cap) :
    test (cap / b^i) i = true ∧ tail ≤ cap / b^i := by
  have row := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  have lo := (Nat.le_mul_of_pos_left _ ht).trans h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at row
  exact ⟨row.resolve_left (not_lt_of_ge lo), (Nat.le_div_iff_mul_le (pow_pos hb i)).mpr h⟩

private def cut (n s : ℕ) : Bool := decide (¬ Nat.gcd n s ∣ 2)
private def second : List ℕ := [23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,529,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631]
private def third : List ℕ := [29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,841,853,857,859,863,877,881,883,887,899,907,911,919,929,937,941,947,953,961,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1073,1087,1091,1093,1097,1103,1109,1117,1123,1129,1147,1151,1153,1163,1171,1181,1187,1189,1193,1201,1213,1217,1223,1229,1231,1237]

set_option maxRecDepth 6000 in
private theorem ranges :
    (List.range 641).filter (fun x => decide (23 ≤ x ∧ Nat.Coprime 9699690 x)) = second ∧
    (List.range 1246).filter (fun x => decide (29 ≤ x ∧ Nat.Coprime 223092870 x)) = third := by decide +kernel

private def afterTwo (n s m : ℕ) : Bool :=
  decide (n ≤ s) || cut n s || third.all fun p =>
    decide (¬ m < p) || decide (2*10^21 ≤ n*p^5) || scan ((2*10^21-1)/(n*p^5)) p 6 fun _ a =>
      let N := n*p^(a+1)
      let S := s*geom p (a+1)
      decide (N ≤ S) || cut N S || checkGap p N S 2

private def afterOne (n s d : ℕ) : Bool :=
  decide (n ≤ s) || cut n s || second.all fun m =>
    decide (¬ d < m) || decide (2*10^21 ≤ n*m^6) || scan ((2*10^21-1)/(n*m^6)) m 7 fun _ v =>
      afterTwo (n*m^(v+1)) (s*geom m (v+1)) m

private def checkPrefix (d : ℕ) : Bool :=
  scan 78000000 d 7 fun c u =>
  scan c 17 7 fun b e =>
  scan b 5 12 fun _ f =>
    afterOne (2*(3^2*5^(f+1)*17^(e+1)*d^(u+1)))
      (geom 3 2*geom 5 (f+1)*geom 17 (e+1)*geom d (u+1)) d

set_option maxRecDepth 10000 in
private theorem table : first.all checkPrefix = true := by decide +kernel

private theorem wheel_small {p : ℕ} (hp : p.Prime) (pl : 23 ≤ p) : Nat.Coprime 9699690 p := by
  change Nat.Coprime (2*3*5*7*11*13*17*19) p
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro d
    have := Nat.le_of_dvd (by decide) d
    omega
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

/-- The product and divisor sum have relative difference at most D/q
    measured against the larger quantity, if all D primes are at least q. -/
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

private theorem reject_sound {n s q r x y z : ℕ} (cert : reject q n s z = true)
    (hs : 0 < s) (de : s < n) (sz : n*x < 2*10^21) (he : s*y = n*x+z)
    (qr : q < r) (rx : r^3 ≤ x) : False := by
  have xl := (Nat.pow_lt_pow_left qr (by decide : 3 ≠ 0)).trans_le rx
  have xp : 0 < x := by omega
  simp only [reject,Bool.or_eq_true, decide_eq_true_eq] at cert
  obtain ⟨B,w,g,h,hp,hu,et,rows⟩ := rule_sound (cert.resolve_left (not_le.mpr de))
    (hs.trans de) hs xp sz he
  have row := List.all_eq_true.mp rows (h-1) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel hp, et, decide_eq_true_eq] at row
  exact xl.not_ge row

private theorem checkGap_sound {n s p q r j x y z : ℕ} (cert : checkGap p n s z = true)
    (hs : 0 < s) (de : s < n) (sz : n*q^(j+1)*x < 2*10^21)
    (he : s*geom q (j+1)*y = n*q^(j+1)*x+z)
    (deq : s*geom q (j+1) < n*q^(j+1)) (ql : 29 ≤ q) (pq : p < q) (qr : q < r)
    (hq : q.Prime) (hr : r.Prime) (qu : q ≤ 3200) (ju : j < 6)
    (ratq : Ratio q 3 x y) (rx : r^3 ≤ x) : False := by
  have xp := (pow_pos hr.pos 3).trans_le rx
  have hx := Nat.mul_pos (pow_pos hq.pos (j+1)) xp
  have full := (ratio_one (le_refl q) (j+1)).mul ratq
  have size := sz
  have eq := he
  rw [mul_assoc] at size
  rw [mul_assoc, mul_assoc n] at eq
  unfold checkGap at cert
  obtain ⟨_,_,_,_,_,_,_,rows⟩ := rule_sound cert (hs.trans de) hs hx size eq
  have lim : q ≤ min 3200 (4*n/(n-s)) := le_min qu (full.bound eq de hx)
  have row := List.all_eq_true.mp rows (q-(p+1)) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel pq, Bool.or_eq_true, decide_eq_true_eq] at row
  have cap : n*q^4 < 2*10^21 := by
    rw [pow_succ',← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left n (Nat.le_self_pow (Nat.succ_ne_zero j) q))
      ((Nat.pow_le_pow_left qr.le 3).trans rx)).trans_lt sz
  have test := List.all_eq_true.mp (row.resolve_left (fun h => h.elim (not_le.mpr cap) (not_not.mpr (wheel hq (by omega)))))
    j (List.mem_range.mpr ju)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at test
  have low := (Nat.mul_le_mul_left (n*q^(j+1)) ((Nat.pow_le_pow_left qr.le 3).trans rx)).trans_lt sz
  have hg := Nat.mul_pos hs ((pow_pos hq.pos (j+1)).trans_le (ratio_one (le_refl q) (j+1)).1)
  exact reject_sound (test.resolve_left (not_le.mpr low)) hg deq sz he qr rx


private theorem cut_sound {n s x y z : ℕ} (hz : z = 2)
    (eq : s*y = n*x+z) : cut n s ≠ true := by
  intro test
  have no : ¬ Nat.gcd n s ∣ z := by rw [hz]; exact of_decide_eq_true test
  have h := dvd_mul_of_dvd_left (Nat.gcd_dvd_right n s) y
  rw [eq] at h
  exact no ((Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left n s) x)).mp h)

private theorem gaps {m p d f e u v a x y z q r j : ℕ} (hd : d ∈ first) (hm : m ∈ second)
    (hp : p ∈ third) (dl : 19 ≤ d) (dm : d < m) (ml : 23 ≤ m) (mp : m < p) (pl : 29 ≤ p)
    (budget : factor m p d f e u v a * (M*d*m*p^5) < 10^21)
    (ku : factor m p d f e u v a ≤ 78000000) (size : core m p d f e u v a * q^(j+1)*x < 10^21)
    (defic : sigma m p d f e u v a < 2*core m p d f e u v a)
    (eq : sigma m p d f e u v a * geom q (j+1)*y = 2*(core m p d f e u v a * q^(j+1)*x)+z)
    (deq : sigma m p d f e u v a * geom q (j+1) < 2*(core m p d f e u v a * q^(j+1)))
    (pq : p < q) (qr : q < r) (hq : q.Prime) (hr : r.Prime)
    (ql : 29 ≤ q) (qu : q ≤ 3200) (ju : j < 6)
    (ratq : Ratio q 3 x y) (rx : r^3 ≤ x) :
    z ≠ 2 := by
  intro hz
  have kp : 0 < p := by omega
  have mp0 : 0 < m := by omega
  have dp : 0 < d := by omega
  have fac : 0 < factor m p d f e u v a := by unfold factor; positivity
  have eu : e < 7 := by
    by_contra! h
    have dv : 17^7 ∣ factor m p d f e u v a :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 17 h) _) _) _) _
    exact absurd ((Nat.le_of_dvd fac dv).trans ku) (by decide)
  have fu : f < 12 := by
    by_contra! h
    have dv : 5^12 ∣ factor m p d f e u v a :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 5 h) _) _) _) _
    exact absurd ((Nat.le_of_dvd fac dv).trans ku) (by decide)
  have uu : u < 7 := by
    by_contra! h
    have dv : d^7 ∣ factor m p d f e u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow d h) _) _) _)
    exact absurd ((Nat.pow_le_pow_left dl 7).trans ((Nat.le_of_dvd fac dv).trans ku)) (by decide)
  have vu : v < 7 := by
    by_contra! h
    have dv : m^7 ∣ factor m p d f e u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow m h) _) _)
    exact absurd ((Nat.pow_le_pow_left (by omega : 23 ≤ m) 7).trans ((Nat.le_of_dvd fac dv).trans ku)) (by decide)
  have au : a < 6 := by
    by_contra! h
    have dv : p^6 ∣ factor m p d f e u v a :=
      (dvd_mul_of_dvd_right (pow_dvd_pow p h) _)
    exact absurd ((Nat.pow_le_pow_left pl 6).trans ((Nat.le_of_dvd fac dv).trans ku)) (by decide)
  let N := 2*(3^2*5^(f+1)*17^(e+1)*d^(u+1))
  let S := geom 3 2*geom 5 (f+1)*geom 17 (e+1)*geom d (u+1)
  let P := m^(v+1)
  let A := geom m (v+1)
  let Q := p^(a+1)
  let B := geom p (a+1)
  have np : 0 < N := by unfold N; positivity
  have cmp : 2*core m p d f e u v a = N*P*Q := by simp only [core,N,P,Q,mul_assoc]
  change S*A*B < 2*core m p d f e u v a at defic
  rw [cmp] at defic
  have vdef : S*A < N*P := by
    by_contra! h
    exact defic.not_ge (Nat.mul_le_mul h (ratio_one (le_refl p) (a+1)).1)
  have udef : S < N := by
    by_contra! h
    exact vdef.not_ge (Nat.mul_le_mul h (ratio_one (le_refl m) (v+1)).1)
  rw [← mul_assoc 2, ← mul_assoc 2, cmp] at eq
  rw [← mul_assoc 2, cmp] at deq
  change S*A*B*geom q (j+1)*y = N*P*Q*q^(j+1)*x+z at eq
  have sz : N*P*Q*q^(j+1)*x < 2*10^21 := by
    rw [← cmp,mul_assoc 2,mul_assoc 2]; omega
  have rem : 5^f*17^e*d^u ≤ 78000000 := by
    exact (Nat.le_mul_of_pos_right _ (pow_pos mp0 v)).trans
      ((Nat.le_mul_of_pos_right _ (pow_pos kp a)).trans ku)
  have tab := List.all_eq_true.mp table d hd
  unfold checkPrefix at tab
  obtain ⟨t1,h1⟩ := scan_sound tab dp uu (by positivity) rem
  obtain ⟨t2,h2⟩ := scan_sound t1 (by decide) eu (by positivity) h1
  obtain ⟨t4,_⟩ := scan_sound t2 (by decide) fu Nat.one_pos (by simpa using h2 : 1 * 5^f ≤ _)
  have cap : p^a*(N*P*p^5) < 2*10^21 := by
    have := Nat.mul_lt_mul_of_pos_left budget (by decide : 0 < (2 : ℕ))
    refine lt_of_eq_of_lt ?_ this
    unfold factor M N P
    rw [pow_add 5 f 1, pow_succ 17, pow_succ d, pow_succ m]
    ring
  have capm : m^v*(N*m^6) < 2*10^21 := by
    refine lt_of_le_of_lt ?_ cap
    have hm : N*P*m^5 ≤ N*P*p^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left mp.le 5)
    refine le_trans ?_ (hm.trans (Nat.le_mul_of_pos_left _ (pow_pos kp a)))
    unfold P
    exact le_of_eq (by ring)
  have lowm := (Nat.le_mul_of_pos_left _ (pow_pos mp0 v)).trans_lt capm
  have lowp := (Nat.le_mul_of_pos_left _ (pow_pos kp a)).trans_lt cap
  have b1 : S*(A*B*geom q (j+1)*y) = N*(P*Q*q^(j+1)*x)+z := by simpa only [mul_assoc] using eq
  have b2 : S*A*(B*geom q (j+1)*y) = N*P*(Q*q^(j+1)*x)+z := by simpa only [mul_assoc] using eq
  have b3 : S*A*B*(geom q (j+1)*y) = N*P*Q*(q^(j+1)*x)+z := by simpa only [mul_assoc] using eq
  have one : afterOne N S d = true := t4
  simp only [afterOne,Bool.or_eq_true,decide_eq_true_eq] at one
  have one := one.resolve_left (fun h => h.elim (not_le.mpr udef) (cut_sound hz b1))
  have t5 := List.all_eq_true.mp one m hm
  simp only [Bool.or_eq_true,decide_eq_true_eq] at t5
  have t5 := t5.resolve_left (fun h => h.elim (not_not.mpr dm) (not_le.mpr lowm))
  have km : 1*m^v ≤ (2*10^21-1)/(N*m^6) := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < N*m^6)).mpr
    rw [one_mul]; omega
  obtain ⟨two,_⟩ := scan_sound t5 mp0 vu Nat.one_pos km
  change afterTwo (N*P) (S*A) m = true at two
  simp only [afterTwo,Bool.or_eq_true,decide_eq_true_eq] at two
  have two := two.resolve_left (fun h => h.elim (not_le.mpr vdef) (cut_sound hz b2))
  have t6 := List.all_eq_true.mp two p hp
  simp only [Bool.or_eq_true,decide_eq_true_eq] at t6
  have t6 := t6.resolve_left (fun h => h.elim (not_not.mpr mp) (not_le.mpr lowp))
  have kp' : 1*p^a ≤ (2*10^21-1)/(N*P*p^5) := by
    apply (Nat.le_div_iff_mul_le (by unfold P; positivity : 0 < N*P*p^5)).mpr
    rw [one_mul]; omega
  obtain ⟨three,_⟩ := scan_sound t6 kp au Nat.one_pos kp'
  simp only [Bool.or_eq_true,decide_eq_true_eq] at three
  have tests := three.resolve_left (fun h => h.elim (not_le.mpr defic) (cut_sound hz b3))
  have hs : 0 < S*A*B := by
    have pos : ∀ r i, 0 < geom r i := by
      intro r i
      induction i with
      | zero => exact Nat.one_pos
      | succ i ih => exact Nat.add_pos_left ih _
    unfold S A B
    repeat' first | apply Nat.mul_pos | exact pos ..
  subst z
  exact checkGap_sound tests hs defic sz eq deq ql pq qr hq hr qu ju ratq rx

private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem core_sum {d m p : ℕ} (dd : d.Prime) (dl : 19 ≤ d) (dm : d < m)
    (hm : m.Prime) (pp : p.Prime) (mp : m < p) (f e u v a : ℕ) :
    ∑ x ∈ (core m p d f e u v a).divisors, x = sigma m p d f e u v a := by
  unfold core sigma
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^2*5^(f+1)*17^(e+1)*d^(u+1)*m^(v+1)) (p^(a+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals first | exact (Nat.coprime_primes hm pp).mpr mp.ne
                    | exact (Nat.coprime_primes dd pp).mpr (by omega)
                    | exact small_coprime pp (by omega) (by decide) (by decide))]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^2*5^(f+1)*17^(e+1)*d^(u+1)) (m^(v+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals first | exact (Nat.coprime_primes dd hm).mpr dm.ne
                    | exact small_coprime hm (by omega) (by decide) (by decide))]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^2*5^(f+1)*17^(e+1)) (d^(u+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals exact small_coprime dd (by omega) (by decide) (by decide))]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^2*5^(f+1)) (17^(e+1)) from by
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^2) (5^(f+1)) from by
    simp only [Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [geom_eq (by decide : Nat.Prime 3), geom_eq (by decide : Nat.Prime 5), geom_eq (by decide : Nat.Prime 17),
    geom_eq dd,
    geom_eq hm, geom_eq pp]

private theorem sigma_lt {n d : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : ∑ x ∈ d.divisors, x < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd,lt⟩)
  unfold Nat.Deficient at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega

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


private theorem crude {p d x y : ℕ} (h : Ratio p d x y) :
    (p-d)*y ≤ p*x := by
  rw [Nat.sub_mul]
  have := h.2
  omega

private theorem join_le {a b c d u v x y : ℕ} (h : a*x ≤ b*y) (k : c*u ≤ d*v) :
    a*c*(x*u) ≤ b*d*(y*v) := by
  rw [mul_mul_mul_comm a c, mul_mul_mul_comm b d]
  exact Nat.mul_le_mul h k

private theorem abundancy {d m p f e u v a j q x y z : ℕ}
    (ab : sigma m p d f e u v a * geom q (j+1)*y =
      2*(core m p d f e u v a*q^(j+1)*x) + (z+1))
    (A B C : ℕ) (ca : A ≤ d) (cb : B ≤ m) (cc : C ≤ p) (cq : C ≤ q)
    (Cmin : 5 < C) (amin : 1 < A) (bmin : 1 < B) (h : Ratio C 3 x y) :
    1152*(A-1)*(B-1)*(C-5) < 1105*A*B*C := by
  have base : 9*geom 3 2 ≤ 13*3^2 := by decide
  have tail : Ratio C 5 (p^(a+1)*q^(j+1)*x) (geom p (a+1)*geom q (j+1)*y) :=
    ((ratio_one cc _).mul (ratio_one cq _)).mul h
  have pref := join_le (join_le base (crude (ratio_one (le_refl 5) (f+1))))
    (crude (ratio_one (le_refl 17) (e+1)))
  rw [show 9*(5-1)*(17-1) = (576:ℕ) by decide, show 13*5*17 = (1105:ℕ) by decide] at pref
  have lim := join_le (join_le (join_le pref (crude (ratio_one ca (u+1))))
    (crude (ratio_one cb (v+1)))) (crude tail)
  let N := core m p d f e u v a*q^(j+1)*x
  let L := 576*(A-1)*(B-1)*(C-5)
  have lp : 0 < L := by unfold L; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide)
    (Nat.sub_pos_of_lt amin)) (Nat.sub_pos_of_lt bmin)) (Nat.sub_pos_of_lt Cmin)
  have low : L * (2*N+(z+1)) ≤ 1105*A*B*C*N := by
    unfold L N
    rw [← ab]
    unfold sigma core
    simp only [mul_assoc] at lim ⊢
    exact lim
  have hit := (Nat.mul_lt_mul_of_pos_left (by omega : 2*N < 2*N+(z+1)) lp).trans_le low
  rw [← mul_assoc L 2, show L*2 = 1152*(A-1)*(B-1)*(C-5) by unfold L; ring] at hit
  exact Nat.lt_of_mul_lt_mul_right hit


/-- If the divisor sum of i+1 factors is not divisible by four, then at
least i of the primes have contributed an extra copy to the product. -/
private def Count (i X Y : ℕ) : Prop :=
  4 ∣ Y ∨ (2 ∣ Y ∧ 23^i ≤ X) ∨ 23^(i+1) ≤ X

private theorem even_geom_one {p : ℕ} (hp : p.Prime) (pl : 19 ≤ p) : 2 ∣ geom p 1 := by
  obtain ⟨u,h⟩ := hp.odd_of_ne_two (by omega)
  change 2 ∣ 1 + p^1
  rw [pow_one]
  omega

private theorem count_head {p : ℕ} (hp : p.Prime) (pl : 23 ≤ p) (v : ℕ) :
    Count 0 (p^v) (geom p (v+1)) := by
  cases v with
  | zero => exact .inr (.inl ⟨even_geom_one hp (by omega),le_rfl⟩)
  | succ v => exact .inr (.inr (by simpa using pl.trans (Nat.le_self_pow (Nat.succ_ne_zero _) p : p ≤ p^(v+1))))

private theorem Count.step {i X Y p : ℕ} (h : Count i X Y) (hp : p.Prime) (pl : 23 ≤ p) (v : ℕ) :
    Count (i+1) (X*p^v) (Y*geom p (v+1)) := by
  rcases h with h|⟨hy,hx⟩|hx
  · exact .inl (dvd_mul_of_dvd_left h _)
  · cases v with
    | zero => exact .inl (Nat.mul_dvd_mul hy (even_geom_one hp (by omega)))
    | succ v =>
      refine .inr (.inl ⟨dvd_mul_of_dvd_left hy _,?_⟩)
      rw [pow_succ]
      exact Nat.mul_le_mul hx (pl.trans (Nat.le_self_pow (Nat.succ_ne_zero _) p))
  · cases v with
    | zero => exact .inr (.inl ⟨dvd_mul_of_dvd_right (even_geom_one hp (by omega)) _,by simpa using hx⟩)
    | succ v =>
      refine .inr (.inr ?_)
      rw [pow_succ 23]
      exact Nat.mul_le_mul hx (pl.trans (Nat.le_self_pow (Nat.succ_ne_zero _) p))

private theorem not_weird {m d f e u v a p q r s t j l b c : ℕ}
    (pmin : 29 ≤ p) (dmin : 19 ≤ d) (ml : 23 ≤ m) (dd : d.Prime) (dm : d < m) (hm : m.Prime) (mp : m < p) (pp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) (qmin : 31 ≤ q) (rmin : 33 ≤ r) (smin : 35 ≤ s) (tmin : 37 ≤ t) :
    let n := core m p d f e u v a * q^(j+1)*r^(l+1)*s^(b+1)*t^(c+1)
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n sz hw hd
  have dl : 19 ≤ d := by omega
  have dpos := dd.pos
  have mpos := hm.pos
  have pl := pp.pos
  have qp := hq.pos
  have rp := hr.pos
  have sp := hs.pos
  have tp := ht.pos
  have hl : 29 ≤ p := pmin
  let k := factor m p d f e u v a * q^j*r^l*s^b*t^c
  have kp : 0 < k := by unfold k factor; positivity
  have nk : n = M*d*m*p*q*r*s*t*k := by
    unfold n core M k factor
    rw [pow_add 5 f 1, pow_succ 17, pow_succ d, pow_succ m, pow_succ p, pow_succ q,
      pow_succ r, pow_succ s, pow_succ t]
    ring
  have bound := sz
  rw [nk] at bound
  have base := Nat.mul_le_mul (Nat.mul_le_mul_left M dmin) ml
  have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul base hl) qmin) rmin) smin
  have ku : k ≤ 78000000 := by
    have := (Nat.mul_le_mul_right k (Nat.mul_le_mul low tmin)).trans_lt bound
    change 765*19*23*29*31*33*35*37*k < 10^21 at this
    omega
  have tu : t ≤ 2900000000 := by
    have := (Nat.mul_le_mul_right t low).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    change 765*19*23*29*31*33*35*t < 10^21 at this
    omega
  have qu : q ≤ 3200 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul base hl) (by omega : 3200 ≤ q)) (by omega : 3200 ≤ r))
      (by omega : 3200 ≤ s)) (by omega : 3200 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have ru : r ≤ 15000 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul base hl) qmin) (by omega : 15000 ≤ r))
      (by omega : 15000 ≤ s)) (by omega : 15000 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have su : s ≤ 320000 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul base hl) qmin) rmin) (by omega : 320000 ≤ s))
      (by omega : 320000 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have p5 : M*d*m*p^5 ≤ M*d*m*p*q*r*s*t := by
    rw [show M*d*m*p^5 = M*d*m*p*p*p*p*p by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (le_refl _) pq.le) (by omega)) (by omega)) (by omega)
  have fc : ∀ w : ℕ, w.Prime → p < w → (core m p d f e u v a).Coprime w := by
    intro w hv pv
    have C := (((coprime_base hv (by omega)).mul_left ((Nat.coprime_primes dd hv).mpr (by omega))).mul_left ((Nat.coprime_primes hm hv).mpr (by omega))).mul_left
      ((Nat.coprime_primes pp hv).mpr pv.ne)
    unfold core
    change Nat.Coprime (3^2*5^1*17*d*m*p) w at C
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)] at C ⊢
    exact C
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have original := excess
  let x := r^(l+1)*s^(b+1)*t^(c+1)
  let y := geom r (l+1)*geom s (b+1)*geom t (c+1)
  have split : n = core m p d f e u v a*q^(j+1)*x := by unfold n x; simp only [mul_assoc]
  have qcop := (fc q hq pq).pow_right (j+1)
  have cp : (core m p d f e u v a*q^(j+1)).Coprime x := by
    unfold x
    simp only [Nat.coprime_mul_iff_right,Nat.coprime_pow_right_iff (Nat.succ_pos _),
      Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
    exact ⟨⟨⟨fc r hr (by omega),(Nat.coprime_primes hq hr).mpr qr.ne⟩,
      ⟨fc s hs (by omega),(Nat.coprime_primes hq hs).mpr (by omega)⟩⟩,
      ⟨fc t ht (by omega),(Nat.coprime_primes hq ht).mpr (by omega)⟩⟩
  have sx : ∑ i ∈ x.divisors, i = y := by
    have c₁ := (Nat.coprime_primes hr hs).mpr rs.ne
    have c₂ := (Nat.coprime_primes hr ht).mpr (show r ≠ t by omega)
    have c₃ := (Nat.coprime_primes hs ht).mpr st.ne
    unfold x y
    rw [(((c₂.pow_left _).mul_left (c₃.pow_left _)).pow_right _).sum_divisors_mul,
      ((c₁.pow_left _).pow_right _).sum_divisors_mul, geom_eq hr, geom_eq hs, geom_eq ht]
  rw [split, cp.sum_divisors_mul, sx, qcop.sum_divisors_mul,core_sum dd dl dm hm pp mp, geom_eq hq] at excess
  have ratio : ∀ v ≤ r, Ratio v 3 x y := fun v hv =>
    ((ratio_one hv (l+1)).mul (ratio_one (hv.trans rs.le) (b+1))).mul
      (ratio_one (by omega) (c+1))
  have du : d < 170 := by
    by_contra! h
    exact absurd (abundancy excess 170 170 170 h (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (ratio 170 (by omega))) (by decide)
  have mu : m < 641 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left M dmin) h) (by omega : 641 ≤ p))
      (by omega : 641 ≤ q)) (by omega : 641 ≤ r)) (by omega : 641 ≤ s))
      (by omega : 641 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have pu : p < 1246 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul base h) (by omega : 1246 ≤ q)) (by omega : 1246 ≤ r))
      (by omega : 1246 ≤ s)) (by omega : 1246 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have md := first_list d (List.mem_range.mpr du) dmin dd
  have no_two : z+1 ≠ 2 := by
    have rx : r^3 ≤ x := by
      rw [show r^3 = r*r*r by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_self_pow (Nat.succ_ne_zero _) r)
        (rs.le.trans (Nat.le_self_pow (Nat.succ_ne_zero _) s)))
        ((by omega : r ≤ t).trans (Nat.le_self_pow (Nat.succ_ne_zero _) t))
    have xp := (one_lt_pow₀ hr.one_lt (by decide : 3 ≠ 0)).trans_le rx
    have l₁ := lt_mul_of_one_lt_right (by unfold core; positivity : 0 < core m p d f e u v a)
      (one_lt_pow₀ hq.one_lt (Nat.succ_ne_zero j))
    have l₂ := lt_mul_of_one_lt_right ((by unfold core; positivity : 0 < core m p d f e u v a).trans l₁) xp
    rw [split] at hd
    have defic := sigma_lt hd (dvd_mul_of_dvd_left (dvd_mul_right ..) _) (l₁.trans l₂)
    have deq := sigma_lt hd (dvd_mul_right ..) l₂
    rw [core_sum dd dl dm hm pp mp] at defic
    rw [qcop.sum_divisors_mul, core_sum dd dl dm hm pp mp, geom_eq hq] at deq
    have dv : factor m p d f e u v a ∣ k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _
    have fk := Nat.le_of_dvd kp dv
    have budget : factor m p d f e u v a * (M*d*m*p^5) < 10^21 := by
      rw [mul_comm]
      exact (Nat.mul_le_mul p5 fk).trans_lt bound
    have ju : j < 6 := by
      by_contra! h
      have d5 : q^6 ∣ k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow q h) _) _) _) _
      exact absurd ((Nat.pow_le_pow_left qmin 6).trans ((Nat.le_of_dvd kp d5).trans ku)) (by decide)
    have mm : m ∈ second := by
      rw [← ranges.1]
      exact List.mem_filter.mpr ⟨List.mem_range.mpr mu,decide_eq_true ⟨ml,wheel_small hm ml⟩⟩
    have pm : p ∈ third := by
      rw [← ranges.2]
      exact List.mem_filter.mpr ⟨List.mem_range.mpr pu,decide_eq_true ⟨pmin,wheel pp pmin⟩⟩
    exact gaps md mm pm dmin dm ml mp pmin budget (fk.trans ku) (split ▸ sz) defic excess deq pq qr hq hr (by omega) qu ju (ratio q qr.le) rx
  have lo : z+1 ∉ holes := by
    have odd : Odd n := by
      unfold n core
      repeat' first | apply Odd.mul | apply Odd.pow
      all_goals first | decide | exact dd.odd_of_ne_two (by omega) | exact hm.odd_of_ne_two (by omega)
                      | exact pp.odd_of_ne_two (by omega) | exact hq.odd_of_ne_two (by omega)
                      | exact hr.odd_of_ne_two (by omega) | exact hs.odd_of_ne_two (by omega)
                      | exact ht.odd_of_ne_two (by omega)
    have counted := (((((count_head hm ml v).step pp (by omega) a).step hq (by omega) j).step
      hr (by omega) l).step hs (by omega) b).step ht (by omega) c
    let X := m^v*p^a*q^j*r^l*s^b*t^c
    let Y := geom m (v+1)*geom p (a+1)*geom q (j+1)*geom r (l+1)*geom s (b+1)*geom t (c+1)
    change Count 5 X Y at counted
    have kx : d^u*X ≤ k := by
      have h := Nat.le_mul_of_pos_left (d^u*X) (by positivity : 0 < 5^f*17^e)
      simpa only [k,X,factor,mul_assoc] using h
    have four : 4 ∣ geom d (u+1)*Y := by
      rcases counted with h|⟨hy,hx⟩|hx
      · exact dvd_mul_of_dvd_right h _
      · cases u with
        | zero => exact Nat.mul_dvd_mul (even_geom_one dd dl) hy
        | succ u =>
          have large := Nat.mul_le_mul (dl.trans (Nat.le_self_pow (Nat.succ_ne_zero u) d)) hx
          exact absurd ((large.trans kx).trans ku) (by decide)
      · have := (Nat.le_mul_of_pos_left X (pow_pos dpos u)).trans kx
        omega
    have total : 4 ∣ 2*n+(z+1) := by
      rw [split,← excess]
      have := dvd_mul_of_dvd_right four (geom 3 2*geom 5 (f+1)*geom 17 (e+1))
      simpa only [sigma,Y,y,mul_assoc] using this
    obtain ⟨w,hw⟩ := odd
    simp only [holes,List.mem_cons,List.not_mem_nil,or_false]
    omega
  have hi : z+1 ≤ 2*M*d*m*p*q*r*s*k := by
    let pref := core m p d f e u v a*q^(j+1)*r^(l+1)*s^(b+1)
    have hv : 0 < pref := by unfold pref core; positivity
    have cv : pref.Coprime t := by
      unfold pref
      rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left]
      exact ⟨⟨⟨fc t ht (by omega), ((Nat.coprime_primes hq ht).mpr (by omega)).pow_left _⟩,
        ((Nat.coprime_primes hr ht).mpr (by omega)).pow_left _⟩, ((Nat.coprime_primes hs ht).mpr st.ne).pow_left _⟩
    have h := Nat.mul_le_mul_right t (upper (j := c) hv ht cv hd original)
    have hn : pref*t^(c+1) = M*d*m*p*q*r*s*t*k := nk
    apply Nat.le_of_mul_le_mul_right _ tp
    refine h.trans (le_of_eq ?_)
    rw [mul_assoc (2*pref),← pow_succ,mul_assoc 2 pref,hn]
    ring
  have dv : M*d*m*p*q ∣ M*d*m*p*q*r*s*t := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
  have bl : 20000000000 ≤ 2*M*d*m*p*q*r*s := by
    have := Nat.mul_le_mul_left 2 low
    simp only [← mul_assoc] at this
    exact le_trans (by decide) this
  have block := blocks du dd dmin dm hm ml mp pp hq hr hs ht (by omega) pq qr rs st (by omega) (by omega) (by omega) mu pu qu ru su tu
  have repr : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = z+1 := by
    by_cases large : 193 ≤ z+1
    · rw [nk]
      exact lift_blocks kp ku le_rfl bl block large hi
    refine tiny ?_ (by unfold n core; positivity) (by omega) lo
    rw [nk]
    exact dvd_mul_of_dvd_left (dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _) dv) _
  obtain ⟨T,hT,he⟩ := repr
  apply hw.2
  have np : 0 < n := by unfold n core; positivity
  refine ⟨np, n.properDivisors \ T, sdiff_subset, ?_⟩
  have hh := sum_sdiff (f := fun x => x) hT
  change ∑ x ∈ n.properDivisors \ T, x = n
  omega

private def Fits (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private theorem free_slot {p v : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,v,false) :: L) xs) :
    ∃ e ys, xs = (p,e+v) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hi : v ≤ i := hf.2.2.1
  exact ⟨i-v, ys, by rw [show p = q from hf.2.1, Nat.sub_add_cancel hi], hr⟩

private theorem finish {f e d u m v p a : ℕ} (hd : d.Prime) (dl : 19 ≤ d) (dm : d < m) (ml : 23 ≤ m) (hm : m.Prime)
    (mp : m < p) (hp : p.Prime) (pmin : 29 ≤ p)
    (ys : List (ℕ × ℕ)) (len : ys.length = 4)
    (rest : ys.foldr (fun x w cutoff => cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧
      0 < x.2 ∧ w (x.1+2)) (fun _ : ℕ => True) (p+2)) :
    let n := (([(3,2),(5,f+1),(17,e+1),(d,u+1),(m,v+1),(p,a+1)] ++ ys).map fun (p,e) => p^e).prod
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  obtain ⟨⟨q,j⟩,ys₃,rfl,len₃⟩ := List.length_eq_succ_iff.mp len
  obtain ⟨⟨r,l⟩,⟨s,b⟩,⟨t,c⟩,rfl⟩ := List.length_eq_three.mp len₃
  simp only [List.foldr_cons, List.foldr_nil] at rest
  obtain ⟨ql, _, hq, _, hj, hqr, _, hr, _, hl, hrs, _, hs, _, hb, hst, _, ht, _, hc, _⟩ := rest
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← mul_assoc]
  exact not_weird (d := d) (f := f) (e := e) (u := u) (v := v) (a := a) (j := j) (l := l) (b := b) (c := c)
    pmin dl ml hd dm hm mp hp hq hr hs ht
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)

end OMA.SevenAfterSeventeen
open OMA.SevenAfterSeventeen
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro xs ys h _
  obtain ⟨hx,hy,len⟩ := h
  obtain ⟨⟨d3,a3⟩,xs₅,hfit,h₅,rfl⟩ := List.forall₂_cons_left_iff.mp hx
  have d3e : 3 = d3 := hfit.2.1
  have a3e : 2 = a3 := hfit.2.2.2 rfl
  subst d3 a3
  obtain ⟨f,xs₄,rfl,h₄⟩ := free_slot h₅
  obtain ⟨e,xs₃,rfl,h₃⟩ := free_slot h₄
  obtain rfl := List.forall₂_nil_left_iff.mp h₃
  obtain ⟨⟨d,i⟩,ys₆,rfl,len₆⟩ := List.length_eq_succ_iff.mp len
  obtain ⟨⟨m,im⟩,ys₅,rfl,len₅⟩ := List.length_eq_succ_iff.mp len₆
  obtain ⟨⟨p,ip⟩,ys₄,rfl,len₄⟩ := List.length_eq_succ_iff.mp len₅
  simp only [List.foldr_cons] at hy
  obtain ⟨dl,_,hd,_,si,ml,_,hm,_,im0,pl,_,hp,_,ip0,rest⟩ := hy
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero si.ne'
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero im0.ne'
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ip0.ne'
  have ml' : 23 ≤ m := by
    by_contra! h
    exact (show ∀ i ∈ [21,22], ¬ Nat.Prime i by decide) m (by simp; omega) hm
  have pl' : 29 ≤ p := by
    by_contra! h
    exact (show ∀ i ∈ [25,26,27,28], ¬ Nat.Prime i by decide) p (by simp; omega) hp
  exact finish (f := f) (e := e) (u := u) (m := m) (v := v) (a := a)
    hd dl (by omega) ml' hm (by omega) hp pl' ys₄ len₄ rest

