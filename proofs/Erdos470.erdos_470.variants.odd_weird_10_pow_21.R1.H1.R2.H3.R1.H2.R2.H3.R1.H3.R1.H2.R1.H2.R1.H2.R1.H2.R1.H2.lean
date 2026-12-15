import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @para1lel
-- H2 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3,1,true),(5,2,true),(7,1,true),(19,4,true)] 423 3 (10^21) →     closes [(3,1,true),(5,2,true),(7,1,true),(19,4,true),(367,1,true)] 29223 2 (10^21) →     closes [(3,1,true),(5,2,true),(7,1,true)] 21 4 (10^21) →     closes [(3,1,true),(5,2,true),(7,2,false)] 19 4 (10^21) →     closes [(3,1,true),(5,4,false),(7,1,false)] 21 4 (10^21) →     (∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →         3 ∣ n → n.primeFactors.card = 7 → n.factorization 3 = 1 →         5 ∣ n → 7 ∣ n → n.Pseudoperfect)

/- In addition to the supplied cutoffs, treat all odd exponents at 5 below 4,
and the prefix 3·25·7·19^u.  The argument covers subset sums of divisors in
[108,7n/10], and below 108 except for 2,14,17,107. For the last prefix, the
exceptional even sums require a separate congruence calculation. -/
namespace OMA.SevenFactorsAtOne
open Finset

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => geom p i + p^(i+1)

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
private def wheel : ℕ := 223092870
private theorem cop_wheel {p : ℕ} (hp : p.Prime) (l : 29 ≤ p) : Nat.Coprime wheel p := by
  change Nat.Coprime (2*3*5*7*11*13*17*19*23) p
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro d
    have := Nat.le_of_dvd (by decide) d
    omega
private def pairSieve (m x y i j : ℕ) : Bool :=
  decide (x ≤ m^(i+j+2)) || [3,4,5,7].any fun k =>
    (List.range k).all fun p => (List.range k).all fun q =>
      decide (x%k ≠ p^(i+1)*q^(j+1)%k ∨ y%k ≠ geom p (i+1)*geom q (j+1)%k)

private def badGap (m n s z : ℕ) : Bool :=
  rule n s z fun bound w g => (List.range bound).all fun h =>
    let x := ((h+1)*s-w)/g
    let y := (n*x+z)/s
    decide (¬ Nat.Coprime wheel x) || ((List.range 3).all fun i =>
      (List.range 3).all fun j => pairSieve m x y i j)

private def nineteen (u v m : ℕ) := 525*19^u*m^v
private def nineteenSum (u v m : ℕ) := 992*geom 19 u*geom m v

private def sharp (m : ℕ) : Bool :=
  decide (m < 363 ∨ ¬ Nat.Coprime wheel m) || [4,6].all fun u =>
    (List.range 4).all fun i =>
      let n := nineteen u (i+1) m
      let s := nineteenSum u (i+1) m
      decide (10^21 ≤ n*m^2 ∨ 2*n ≤ s) || (badGap m (2*n) s 2 && badGap m (2*n) s 14)

set_option maxRecDepth 6000 in
private theorem all_sharp : (List.range 1092).all sharp = true := by decide +kernel

private def holes : List ℕ := [2,14,17,107]
private def Reach (n z : ℕ) : Prop := ∃ T ⊆ n.divisors, ∑ i ∈ T, i = z
private def Good (n : ℕ) : Prop := ∀ z, 10*z ≤ 7*n → z ∉ holes → Reach n z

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
  | n, d :: L => decide (d + 216 ≤ n) && growth (n+d) L

private theorem extend_list {L : List ℕ} {A : Finset ℕ} {n c : ℕ} (base : Covers c A n)
    (nodup : L.Nodup) (dis : ∀ d ∈ L, d ∉ A) (ok : growth n L = true) (cl : c ≤ 108) :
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
  ((mask L >>> 108) % 2^(L.sum-215) = 2^(L.sum-215)-1) ∧
  (∀ z ∈ List.range 108, z ∉ holes → (mask L).testBit z = true) ∧
  growth L.sum R = true ∧ 7*n+1080 ≤ 10*(L.sum+R.sum)

private instance certDec (n : ℕ) (L R : List ℕ) : Decidable (certify n L R) := by unfold certify; infer_instance

private theorem good_of_cert {n : ℕ} {L R : List ℕ} (pos : 0 < n) (h : certify n L R) : Good n := by
  obtain ⟨hn,ds,nod,dis,bits,small,ok,lim⟩ := h
  have ha : Covers 108 L.toFinset L.sum := by
    intro z lo hi
    apply witness hn
    have hh := congrArg (fun t : ℕ => t.testBit (z-108)) bits
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
      Nat.add_sub_of_le lo] at hh
    have hz : z-108 < L.sum-215 := by omega
    simpa only [decide_eq_true hz, Bool.true_and] using hh
  have cov := extend_list ha nod (fun v hv => (dis v hv).2) ok le_rfl
  have inc : L.toFinset ⊆ n.divisors := fun v hv => Nat.mem_divisors.mpr ⟨ds v (List.mem_toFinset.mp hv),pos.ne'⟩
  intro z up nz
  by_cases lo : 108 ≤ z
  · refine (cov.mono (B := n.divisors) ?_) z lo (by omega)
    intro d hd
    rcases mem_union.mp hd with h | h
    · exact inc h
    exact Nat.mem_divisors.mpr ⟨(dis d (List.mem_toFinset.mp h)).1,pos.ne'⟩
  obtain ⟨T,ht,e⟩ := witness hn (small z (List.mem_range.mpr (by omega)) nz)
  exact ⟨T,ht.trans inc,e⟩

private def rows : List (ℕ × List ℕ × List ℕ) := [
  (1365,[1,3,5,7,13,15,21,35,39,65,91,105,195],[273,455]),
  (1785,[1,3,5,7,15,17,21,35,51,85,105,119,255],[357,595]),
  (1995,[1,3,5,7,15,19,21,35,57,95,105,133,285],[399,665]),
  (2415,[1,3,5,7,15,21,23,35,69,105,115,161,345],[483,805]),
  (3045,[1,3,5,7,15,21,29,35,87,105,145],[203,435,609,1015]),
  (3255,[1,3,5,7,15,21,31,35,93,105,155],[217,465,651,1085]),
  (3885,[1,3,5,7,15,21,35,37,105,111,185],[259,555,777,1295]),
  (4305,[1,3,5,7,15,21,35,41,105,123,205],[287,615,861,1435]),
  (4515,[1,3,5,7,15,21,35,43,105,129,215],[301,645,903,1505]),
  (17745,[1,3,5,7,13,15,21,35,39,65,91,105],[169,195,273,455,507,845,1183,1365,2535,3549,5915]),
  (30345,[1,3,5,7,15,17,21,35,51,85,105,119,255],[289,357,595,867,1445,1785,2023,4335,6069,10115]),
  (37905,[1,3,5,7,15,19,21,35,57,95,105,133,285],[361,399,665,1083,1805,1995,2527,5415,7581,12635]),
  (55545,[1,3,5,7,15,21,23,35,69,105,115,161,345],[483,529,805,1587,2415,2645,3703,7935,11109,18515]),
  (88305,[1,3,5,7,15,21,29,35,87,105,145],[203,435,609,841,1015,2523,3045,4205,5887,12615,17661,29435]),
  (100905,[1,3,5,7,15,21,31,35,93,105,155],[217,465,651,961,1085,2883,3255,4805,6727,14415,20181,33635]),
  (143745,[1,3,5,7,15,21,35,37,105,111,185],[259,555,777,1295,1369,3885,4107,6845,9583,20535,28749,47915]),
  (176505,[1,3,5,7,15,21,35,41,105,123,205],[287,615,861,1435,1681,4305,5043,8405,11767,25215,35301,58835]),
  (194145,[1,3,5,7,15,21,35,43,105,129,215],[301,645,903,1505,1849,4515,5547,9245,12943,27735,38829,64715]),
  (12495,[1,3,5,7,15,17,21,35,49,51,85,105],[119,147,245,255,357,595,735,833,1785,2499,4165]),
  (13965,[1,3,5,7,15,19,21,35,49,57,95,105],[133,147,245,285,399,665,735,931,1995,2793,4655]),
  (16905,[1,3,5,7,15,21,23,35,49,69,105],[115,147,161,245,345,483,735,805,1127,2415,3381,5635]),
  (21315,[1,3,5,7,15,21,29,35,49,87,105,145],[147,203,245,435,609,735,1015,1421,3045,4263,7105]),
  (22785,[1,3,5,7,15,21,31,35,49,93,105],[147,155,217,245,465,651,735,1085,1519,3255,4557,7595]),
  (27195,[1,3,5,7,15,21,35,37,49,105,111],[147,185,245,259,555,735,777,1295,1813,3885,5439,9065]),
  (30135,[1,3,5,7,15,21,35,41,49,105,123],[147,205,245,287,615,735,861,1435,2009,4305,6027,10045]),
  (31605,[1,3,5,7,15,21,35,43,49,105,129],[147,215,245,301,645,735,903,1505,2107,4515,6321,10535]),
  (34545,[1,3,5,7,15,21,35,47,49,105,141],[147,235,245,329,705,735,987,1645,2303,4935,6909,11515]),
  (38955,[1,3,5,7,15,21,35,49,53,105,147],[159,245,265,371,735,795,1113,1855,2597,5565,7791,12985]),
  (43365,[1,3,5,7,15,21,35,49,59,105,147],[177,245,295,413,735,885,1239,2065,2891,6195,8673,14455]),
  (9975,[1,3,5,7,15,19,21,25,35,57,75,95],[105,133,175,285,399,475,525,665,1425,1995,3325]),
  (12075,[1,3,5,7,15,21,23,25,35,69,75,105],[115,161,175,345,483,525,575,805,1725,2415,4025]),
  (15225,[1,3,5,7,15,21,25,29,35,75,87,105],[145,175,203,435,525,609,725,1015,2175,3045,5075]),
  (16275,[1,3,5,7,15,21,25,31,35,75,93,105],[155,175,217,465,525,651,775,1085,2325,3255,5425]),
  (19425,[1,3,5,7,15,21,25,35,37,75,105],[111,175,185,259,525,555,777,925,1295,2775,3885,6475]),
  (21525,[1,3,5,7,15,21,25,35,41,75,105,123],[175,205,287,525,615,861,1025,1435,3075,4305,7175]),
  (22575,[1,3,5,7,15,21,25,35,43,75,105,129],[175,215,301,525,645,903,1075,1505,3225,4515,7525]),
  (24675,[1,3,5,7,15,21,25,35,47,75,105,141],[175,235,329,525,705,987,1175,1645,3525,4935,8225]),
  (27825,[1,3,5,7,15,21,25,35,53,75,105,159],[175,265,371,525,795,1113,1325,1855,3975,5565,9275]),
  (30975,[1,3,5,7,15,21,25,35,59,75,105,175],[177,295,413,525,885,1239,1475,2065,4425,6195,10325]),
  (32025,[1,3,5,7,15,21,25,35,61,75,105,175],[183,305,427,525,915,1281,1525,2135,4575,6405,10675]),
  (35175,[1,3,5,7,15,21,25,35,67,75,105,175],[201,335,469,525,1005,1407,1675,2345,5025,7035,11725]),
  (37275,[1,3,5,7,15,21,25,35,71,75,105,175],[213,355,497,525,1065,1491,1775,2485,5325,7455,12425]),
  (38325,[1,3,5,7,15,21,25,35,73,75,105,175],[219,365,511,525,1095,1533,1825,2555,5475,7665,12775]),
  (41475,[1,3,5,7,15,21,25,35,75,79,105,175],[237,395,525,553,1185,1659,1975,2765,5925,8295,13825]),
  (43575,[1,3,5,7,15,21,25,35,75,83,105,175],[249,415,525,581,1245,1743,2075,2905,6225,8715,14525]),
  (46725,[1,3,5,7,15,21,25,35,75,89,105,175],[267,445,525,623,1335,1869,2225,3115,6675,9345,15575]),
  (50925,[1,3,5,7,15,21,25,35,75,97,105,175],[291,485,525,679,1455,2037,2425,3395,7275,10185,16975]),
  (53025,[1,3,5,7,15,21,25,35,75,101,105],[175,303,505,525,707,1515,2121,2525,3535,7575,10605,17675]),
  (54075,[1,3,5,7,15,21,25,35,75,103,105],[175,309,515,525,721,1545,2163,2575,3605,7725,10815,18025]),
  (56175,[1,3,5,7,15,21,25,35,75,105,107],[175,321,525,535,749,1605,2247,2675,3745,8025,11235,18725]),
  (57225,[1,3,5,7,15,21,25,35,75,105,109],[175,327,525,545,763,1635,2289,2725,3815,8175,11445,19075]),
  (59325,[1,3,5,7,15,21,25,35,75,105,113],[175,339,525,565,791,1695,2373,2825,3955,8475,11865,19775]),
  (66675,[1,3,5,7,15,21,25,35,75,105,127,175,381],[525,635,889,1905,2667,3175,4445,9525,13335,22225]),
  (68775,[1,3,5,7,15,21,25,35,75,105,131,175,393],[525,655,917,1965,2751,3275,4585,9825,13755,22925]),
  (71925,[1,3,5,7,15,21,25,35,75,105,137,175,411],[525,685,959,2055,2877,3425,4795,10275,14385,23975]),
  (72975,[1,3,5,7,15,21,25,35,75,105,139,175,417],[525,695,973,2085,2919,3475,4865,10425,14595,24325])]

private def keys := rows.map Prod.fst

set_option maxRecDepth 4000 in
private theorem rows_sound : ∀ x ∈ rows, certify x.1 x.2.1 x.2.2 := by decide +kernel

private theorem from_rows {n : ℕ} (hn : 0 < n) (hk : n ∈ keys) : Good n := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hk
  exact good_of_cert hn (rows_sound x hx)

private def mids : List ℕ := [389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129]
private def midsL (m : ℕ) : List ℕ := [1,3,5,7,11,15,21,33,35,55,77,105,165,231,385,1155,m,3*m]
private def midsR (m : ℕ) : List ℕ := [5*m,7*m,11*m,15*m,21*m,33*m,35*m,55*m,77*m,105*m,165*m,231*m,385*m]

set_option maxRecDepth 4000 in
private theorem mids_sound : ∀ m ∈ mids, certify (1155*m) (midsL m) (midsR m) := by decide +kernel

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

private theorem no_gap {w : ℕ} (h : 108 ≤ w) : w ∉ holes := by simp [holes]; omega

private theorem Good.grow {a k : ℕ} (h : Good a) (kp : 0 < k)
    (large : 10*(108+108*k) ≤ 7*a) : Good (a*k) := by
  intro z hi nz
  by_cases small : 10*z ≤ 7*a
  · obtain ⟨U,hU,e⟩ := h _ small nz
    exact ⟨U,fun x hx => Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.mem_divisors.mp (hU hx)).1 k,
      (Nat.mul_pos (by omega) kp).ne'⟩,e⟩
  let w := 108+(z-108)%k
  let y := (z-108)/k
  have eq : w+y*k = z := by
    unfold w y
    rw [mul_comm _ k,add_assoc,Nat.mod_add_div,Nat.add_sub_of_le (by omega)]
  have wu : w < 108+k := Nat.add_lt_add_left (Nat.mod_lt _ kp) _
  have wl : 108 ≤ w := Nat.le_add_right ..
  obtain ⟨V,hV,eV⟩ := h w (by omega) (no_gap wl)
  have yl : 108 ≤ y := (Nat.le_div_iff_mul_le kp).mpr (by omega)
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

private theorem Good.raise {a k : ℕ} (h : Good a) (kp : 0 < k) (e : ℕ)
    (large : 10*(108+108*k) ≤ 7*a) : Good (a*k^e) := by
  induction e with
  | zero => simpa
  | succ e ih =>
    rw [pow_succ,← mul_assoc]
    exact ih.grow kp (large.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos kp e))))

private theorem Good.extend {a p : ℕ} (h : Good a) (hp : p.Prime) (cp : a.Coprime p)
    (gap : 10*(108+2*p) ≤ 7*a) (e : ℕ) : Good (a*p^e) := by
  induction e with
  | zero => simpa
  | succ e ih =>
    rw [pow_succ,← mul_assoc]
    intro z hi nz
    have pp := hp.pos
    let b := a*p^e
    have ab : a ∣ b := dvd_mul_right ..
    have bp : 0 < b := Nat.mul_pos (by omega) (pow_pos pp e)
    have choose : ∃ u, u*p ≤ z ∧ 10*(z-u*p) ≤ 7*a ∧ z-u*p ∉ holes ∧ u ∉ holes := by
      by_cases sm : 10*z ≤ 7*a
      · exact ⟨0,by simp,by simpa,by simpa,by decide⟩
      let y := (z-108)/p
      have yy : y*p ≤ z-108 := (Nat.le_div_iff_mul_le pp).mp le_rfl
      have top : z-108 < y*p+p := Nat.lt_div_mul_add pp
      by_cases bad : y ∈ holes
      · have prev : y-1 ∉ holes := (by decide : ∀ j ∈ holes, j-1 ∉ holes) y bad
        have yp : 0 < y := (by decide : ∀ j ∈ holes, 0 < j) y bad
        refine ⟨y-1,?_,?_,no_gap ?_,prev⟩ <;> rw [Nat.sub_mul,one_mul] <;> omega
      exact ⟨y,by omega,by omega,no_gap (by omega),bad⟩
    obtain ⟨u,le,sz,ok,miss⟩ := choose
    have wh : 10*u ≤ 7*b := by
      apply Nat.le_of_mul_le_mul_right _ pp
      rw [mul_assoc 10,mul_assoc 7]
      exact (Nat.mul_le_mul_left _ le).trans hi
    obtain ⟨T,ht,et⟩ := h _ sz ok
    rw [← Nat.sub_add_cancel le]
    exact reach_union bp pp ab ⟨T,ht,fun d hd dv =>
      hp.coprime_iff_not_dvd.mp cp.symm (dv.trans (Nat.mem_divisors.mp (ht hd)).1),et⟩ (ih _ wh miss)

private def base (a b : ℕ) := 3*5^a*7^b
private def sumB (a b : ℕ) := 4*geom 5 a*geom 7 b
private def Remaining (a b d : ℕ) : Prop := (a = 1 ∨ a = 3 ∨ (a = 2 ∧ b = 1 ∧ d = 19))
private instance (a b d : ℕ) : Decidable (Remaining a b d) := by unfold Remaining; infer_instance
private def pre (a b d u : ℕ) := base a b * d^u
private def sumA (a b d u : ℕ) := sumB a b * geom d u

private def okM (n s m : ℕ) : Bool :=
  decide (m < 13 ∨ ¬ Nat.Coprime 2310 m) || (List.range 19).all fun i =>
    let b := n*m^(i+1)
    let t := s*geom m (i+1)
    decide (10^21 ≤ b ∨ 2*b ≤ t ∨ t+12 ≤ 2*b)

private def deficit (n s : ℕ) : Bool :=
  let low := s/(2*n-s)
  let high := (2*n+12)/(2*n-s)
  (List.range (high-low+1)).all fun i => okM n s (low+i)

private def factors (a b d u : ℕ) : Bool :=
  let n := pre a b d u
  let s := sumA a b d u
  decide (10^21 ≤ n ∨ 2*n ≤ s) || (
    decide (a ≠ 1 ∨ b = 1 ∨ 17 ≤ d) &&
    decide (d ≠ 11 ∨ n = 1155 ∧ s = 2304) &&
    decide ((n = 1155 ∧ s = 2304) ∨ s+42 ≤ 2*n) &&
    decide (a ≠ 2 ∨ (6 ∣ Nat.gcd (2*n) s ∨ 10 ∣ Nat.gcd (2*n) s) ∨
        ((u = 4 ∨ u = 6 ∨ 9 ≤ u) ∧ 362*(2*n-s) ≤ s ∧ 6*n < 1092*(2*n-s))) &&
    deficit n s)

private def beginning (a b d : ℕ) : Bool :=
  let n := base a b
  let s := sumB a b
  decide (¬ Remaining a b d ∨ 8*n < (2*n-s)*d) || (decide (a ≠ 1 ∨ (b = 1 ∧ d < 47) ∨ (b ≥ 2 ∧ d ≤ 60)) && (List.range 20).all fun i => factors a b d (i+1))

private def dList : List ℕ := [11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139]
private def initial (a b : ℕ) : Bool :=
  let n := base a b
  let s := sumB a b
  decide (s < 2*n ∧ 8*n < 145*(2*n-s)) && dList.all (beginning a b)

private theorem initial_cert : [1,2,3].all (fun a => (List.range 25).all fun j => initial a (j+1)) = true := by decide +kernel

private theorem dList_full : ∀ d ∈ List.range 145, 11 ≤ d → Nat.Prime d → d ∈ dList := by decide +kernel

private theorem choice_of_seed : ∀ d ∈ dList,
    (11 < d → d < 47 → 105*d ∈ keys ∧ 105*d^2 ∈ keys) ∧
    (17 ≤ d → d ≤ 60 → 735*d ∈ keys) ∧ (19 ≤ d → 525*d ∈ keys) := by decide +kernel

private theorem good_pre {a b d u : ℕ} (k : Remaining a b d) (dl : 11 < d) (bpos : 0 < b)
    (upos : 0 < u) (ds : d ∈ dList)
    (small : a ≠ 1 ∨ b = 1 ∧ d < 47 ∨ b ≥ 2 ∧ d ≥ 17 ∧ d ≤ 60)
    (dl3 : a = 3 → 19 ≤ d) : Good (pre a b d u) := by
  obtain ⟨a1,a7,a5⟩ := choice_of_seed d ds
  have dp : 0 < d := by omega
  unfold pre base
  rcases k with rfl|rfl|⟨rfl,rfl,rfl⟩
  · rcases small.resolve_left (by simp) with ⟨rfl,sm⟩|⟨bb,mn,mx⟩
    · obtain ⟨s₁,s₂⟩ := a1 dl sm
      by_cases eq : u = 1
      · subst u
        simpa [show 3*5^1*7^1 = (105:ℕ) by decide] using from_rows (by omega : 0 < 105*d) s₁
      obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ u by omega)
      rw [pow_add,← mul_assoc]
      have hg : Good (105*d^2) := from_rows (by positivity) s₂
      apply hg.raise dp w
      have := Nat.mul_le_mul_left d dl.le
      rw [pow_two]; omega
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le bb
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le upos
    have hg : Good (735*d) := from_rows (by positivity) (a7 mn mx)
    have hh := hg.raise dp w (by omega)
    have hh' := hh.raise (by decide : 0 < 7) v (by have := Nat.le_mul_of_pos_right (735*d) (pow_pos dp w); omega)
    rw [show 3*5^1*7^(2+v)*d^(1+w) = 735*d*d^w*7^v by ring]
    exact hh'
  · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le bpos
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le upos
    have hg : Good (525*d) := from_rows (by positivity) (a5 (dl3 rfl))
    have hh := hg.raise dp w (by omega)
    have lim := Nat.le_mul_of_pos_right (525*d) (pow_pos dp w)
    have hh' := hh.grow (by decide : 0 < 5) (by omega)
    rw [show 3*5^3*7^(1+v)*d^(1+w) = 525*d*d^w*5*7^v by ring]
    exact hh'.raise (by decide) v (by omega)
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le upos
    rw [pow_add,← mul_assoc]
    exact (from_rows (by decide : 0 < 525*19) (a5 le_rfl)).raise (by decide) w (by decide)

private theorem geom_mod (k p u : ℕ) : geom p u ≡ geom (p%k) u [MOD k] := by
  induction u with
  | zero => exact Nat.ModEq.refl _
  | succ i ih =>
    rw [geom,geom]
    exact ih.add ((show p ≡ p%k [MOD k] from (Nat.mod_mod p k).symm).pow _)

private theorem badGap_sound {m n s z p q i j : ℕ} (cert : badGap m n s z)
    (hn : 0 < n) (hs : 0 < s) (pm : m < p) (pq : p < q) (ml : 363 ≤ m)
    (pr : p.Prime) (qr : q.Prime) (il : i ∈ List.range 3) (jl : j ∈ List.range 3)
    (sz : n*(p^(i+1)*q^(j+1)) < 2*10^21)
    (he : s*(geom p (i+1)*geom q (j+1)) = n*(p^(i+1)*q^(j+1))+z) : False := by
  unfold badGap at cert
  obtain ⟨B,w,g,h,hp,hB,et,tab⟩ := rule_sound cert hn hs (Nat.mul_pos (pow_pos pr.pos _) (pow_pos qr.pos _)) sz he
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have h0 := List.all_eq_true.mp tab a (List.mem_range.mpr hB)
  dsimp only at h0
  rw [et,← he,Nat.mul_div_cancel_left _ hs] at h0
  have co := (cop_wheel pr (by omega)).pow_right (i+1) |>.mul_right ((cop_wheel qr (by omega)).pow_right (j+1))
  simp only [Bool.or_eq_true,decide_eq_true_eq] at h0
  have chk := h0.resolve_left (not_not.mpr co)
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp chk i il) j jl
  unfold pairSieve at h1
  have low : m^(i+j+2) < p^(i+1)*q^(j+1) := by
    rw [show i+j+2 = i+1+(j+1) by omega,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left pm (by omega)) (Nat.pow_lt_pow_left (by omega) (by omega))
  simp only [Bool.or_eq_true,decide_eq_true_eq] at h1
  have h2 := h1.resolve_left (not_le.mpr low)
  obtain ⟨k,km,kt⟩ := List.any_eq_true.mp h2
  have kp : 0 < k := (by decide : ∀ l ∈ [3,4,5,7], 0 < l) k km
  have h3 := List.all_eq_true.mp (List.all_eq_true.mp kt (p%k)
    (List.mem_range.mpr (Nat.mod_lt _ kp))) (q%k) (List.mem_range.mpr (Nat.mod_lt _ kp))
  rcases of_decide_eq_true h3 with ne|ne
  · exact ne (((show p ≡ p%k [MOD k] from (Nat.mod_mod p k).symm).pow (i+1)).mul
      ((show q ≡ q%k [MOD k] from (Nat.mod_mod q k).symm).pow (j+1)))
  exact ne ((geom_mod k p _).mul (geom_mod k q _))

private theorem geom_pos (p e : ℕ) : 0 < geom p e := by
  induction e with
  | zero => exact Nat.one_pos
  | succ e ih => rw [geom]; omega

private theorem small_19 {m p q u v i j z : ℕ} (ml : 363 ≤ m) (mu : m < 1092)
    (mp : m < p) (pq : p < q) (mr : m.Prime) (pr : p.Prime) (qr : q.Prime)
    (hu : u = 4 ∨ u = 6 ∨ 9 ≤ u) (vp : 0 < v) (ip : 0 < i) (jp : 0 < j)
    (sz : nineteen u v m * (p^i*q^j) < 10^21) (df : nineteenSum u v m < 2 * nineteen u v m)
    (he : nineteenSum u v m*(geom p i*geom q j) = 2*nineteen u v m*(p^i*q^j)+z)
    (zv : z = 2 ∨ z = 14) : False := by
  have lb : 525*19^u*363^v*(363^i*363^j) < 10^21 := by
    apply lt_of_le_of_lt _ sz
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ml _))
      (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _))
  have cutoff : ∀ a b c d, a ≤ u → b ≤ v → c ≤ i → d ≤ j →
      525*19^a*363^b*(363^c*363^d) < 10^21 := by
    intro a b c d au bv ci dj
    apply lt_of_le_of_lt _ lb
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) au))
      (Nat.pow_le_pow_right (by decide) bv)) (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ci)
      (Nat.pow_le_pow_right (by decide) dj))
  have ul : 4 ≤ u := by omega
  have ht : u ∈ [4,6] := by
    rcases hu with h|h|h
    · simp [h]
    · simp [h]
    exact absurd (cutoff 9 1 1 1 h vp ip jp) (by decide)
  have vl : v < 5 := lt_of_not_ge fun h => absurd (cutoff 4 5 1 1 ul h ip jp) (by decide)
  have iu : i < 4 := lt_of_not_ge fun h => absurd (cutoff 4 1 4 1 ul vp h jp) (by decide)
  have ju : j < 4 := lt_of_not_ge fun h => absurd (cutoff 4 1 1 4 ul vp ip h) (by decide)
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero vp.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ip.ne'
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero jp.ne'
  have tab := List.all_eq_true.mp all_sharp m (List.mem_range.mpr mu)
  unfold sharp at tab
  simp only [Bool.or_eq_true,decide_eq_true_eq] at tab
  have t0 := tab.resolve_left (fun h => h.elim (not_lt.mpr ml) (· (cop_wheel mr (by omega))))
  have t1 := List.all_eq_true.mp (List.all_eq_true.mp t0 u ht) a (List.mem_range.mpr (by omega))
  have lower : m^2 ≤ p^(b+1)*q^(c+1) := by
    rw [sq]
    exact Nat.mul_le_mul (mp.le.trans (Nat.le_self_pow (by omega) _)) ((mp.trans pq).le.trans (Nat.le_self_pow (by omega) _))
  have small := (Nat.mul_le_mul_left _ lower).trans_lt sz
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at t1
  have ck := t1.resolve_left (fun h => h.elim (not_le.mpr small) (not_le.mpr df))
  have ok : badGap m (2 * nineteen u (a+1) m) (nineteenSum u (a+1) m) z := by
    rcases zv with rfl | rfl
    · exact ck.1
    exact ck.2
  exact badGap_sound ok (by have := mr.pos; unfold nineteen; positivity)
    (Nat.mul_pos (Nat.mul_pos (by decide) (geom_pos ..)) (geom_pos ..)) mp pq ml pr qr
    (List.mem_range.mpr (by omega)) (List.mem_range.mpr (by omega))
    (by rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left sz (by decide)) he

private theorem lower_next {n s m v : ℕ} (vp : 0 < v)
    (df' : s*geom m v < 2*(n*m^v)) : s < m*(2*n-s) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero vp.ne'
  have higher : s*(1+m) < 2*n*m := by
    have e : (1+m)*m^i ≤ geom m (i+1) := by
      rw [add_mul,one_mul,← pow_succ',geom]
      exact Nat.add_le_add_right (ratio_one le_rfl i).1 _
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (m^i))
    rw [mul_assoc, mul_assoc _ m,← pow_succ',mul_assoc 2]
    exact (Nat.mul_le_mul_left s e).trans_lt df'
  rw [Nat.mul_sub,mul_comm m (2*n),mul_comm m s]
  rw [mul_add,mul_one] at higher; omega

private theorem deficit_sound {n s m v : ℕ} (cert : deficit n s = true) (df : s < 2*n)
    (mr : m.Prime) (ml : 13 ≤ m) (vp : 0 < v) (vu : v < 20)
    (cap : n*m^v < 10^21) (df' : s*geom m v < 2*(n*m^v)) :
    s*geom m v + 12 ≤ 2*(n*m^v) := by
  have pos := Nat.sub_pos_of_lt df
  have mp := mr.pos
  by_cases limit : m*(2*n-s) ≤ 2*n+12
  · have low : s/(2*n-s) ≤ m := Nat.le_of_lt ((Nat.div_lt_iff_lt_mul pos).mpr (lower_next vp df'))
    have high := (Nat.le_div_iff_mul_le pos).mpr limit
    obtain ⟨i,ei⟩ := Nat.exists_eq_add_of_le low
    unfold deficit at cert
    have ck := List.all_eq_true.mp cert i (List.mem_range.mpr (by omega))
    rw [← ei] at ck
    have cp : Nat.Coprime 2310 m := by
      change Nat.Coprime (2*3*5*7*11) m
      simp only [Nat.coprime_mul_iff_left]
      repeat' apply And.intro
      all_goals
        apply Nat.Coprime.symm
        apply mr.coprime_iff_not_dvd.mpr
        intro h
        have := Nat.le_of_dvd (by decide) h
        omega
    simp only [okM,Bool.or_eq_true,decide_eq_true_eq] at ck
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero vp.ne'
    have tab := ck.resolve_left (fun h => h.elim (not_lt.mpr ml) (· cp))
    have row := List.all_eq_true.mp tab i (List.mem_range.mpr (by omega))
    exact ((of_decide_eq_true row).resolve_left (not_le.mpr cap)).resolve_left (not_le.mpr df')
  have rt := (ratio_one (show m ≤ m from le_rfl) v).2
  have x := Nat.mul_le_mul_left s rt
  have cap' : s*m+2*n+12 ≤ 2*n*m := by
    rw [Nat.mul_sub,mul_comm m s,mul_comm m (2*n)] at limit
    omega
  have bd := Nat.mul_le_mul_right (m^v) cap'
  have aux := Nat.mul_le_mul_right 12 (Nat.le_self_pow vp.ne' m)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m-1 by omega)
  rw [mul_comm _ (m-1),mul_comm (2*(n*m^v)) (m-1), Nat.sub_mul,Nat.sub_mul,one_mul,one_mul]
  have hh : m*(s*geom m v+12)+2*(n*m^v) ≤ m*(2*(n*m^v))+(s*geom m v+12) := by linarith only [bd,aux,x]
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
private theorem small_coprime {a p : ℕ} (hp : p.Prime) (hl : a < p) (ha : 0 < a) :
    a.Coprime p := by
  exact (hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd ha d; omega)).symm
set_option maxRecDepth 3000 in
private theorem last_mid {m p q v w j z : ℕ} (mr : m.Prime) (qr : q.Prime)
    (ml : 385 ≤ m) (mp : m+2 ≤ p) (pq : p+2 ≤ q)
    (eq : 2304*(geom m v*geom p w*geom q j) = 2310*(m^v*p^w*q^j)+z) : m ∈ mids := by
  have mt : m < 1151 := by
    by_contra! ge
    have ql : 1163 ≤ q := by
      by_contra! h
      exact (by decide +kernel : ∀ i ∈ [1155,1156,1157,1158,1159,1160,1161,1162], ¬ Nat.Prime i)
        q (by simp; omega) qr
    have a := crude (ratio_one ge v)
    have b := crude (ratio_one (show 1153 ≤ p by omega) w)
    have c := crude (ratio_one ql j)
    have rat := join_le (join_le a b) c
    norm_num at rat
    have xp := Nat.mul_pos (Nat.mul_pos (pow_pos mr.pos v) (pow_pos (show 0 < p by omega) w)) (pow_pos qr.pos j)
    omega
  have co : Nat.Coprime (wheel*29*31) m := ((cop_wheel mr (by omega)).mul_left
    (small_coprime mr (by omega) (by decide))).mul_left (small_coprime mr (by omega) (by decide))
  have tab : (List.range 1151).all (fun i => decide (385 ≤ i → Nat.Coprime (wheel*29*31) i → i ∈ mids)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp tab m (List.mem_range.mpr mt)) ml co

private def Exceptional (n s u : ℕ) : Prop :=
    (6 ∣ Nat.gcd (2*n) s ∨ 10 ∣ Nat.gcd (2*n) s) ∨
    ((u = 4 ∨ u = 6 ∨ 9 ≤ u) ∧ 362*(2*n-s) ≤ s ∧ 6*n < 1092*(2*n-s))

private theorem build_prefix {a b d u m v p w q j z : ℕ}
    (top : Remaining a b d) (dl3 : a = 3 → 19 ≤ d) (dl : 11 ≤ d) (dr : d.Prime)
    (dm : d+2 ≤ m) (mp : m+2 ≤ p) (pq : p+2 ≤ q) (mr : m.Prime) (qr : q.Prime)
    (bp : 0 < b) (bu : b ≤ 25) (up : 0 < u) (uu : u ≤ 20) (vp : 0 < v) (vu : v < 20)
    (cap : pre a b d u*m^v < 10^21) (co : (pre a b d u).Coprime m)
    (df : sumA a b d u < 2*pre a b d u)
    (df' : sumA a b d u*geom m v < 2*(pre a b d u*m^v))
    (eq : sumA a b d u*(geom m v*geom p w*geom q j) = 2*pre a b d u*(m^v*p^w*q^j)+z) :
    Good (pre a b d u*m^v) ∧ sumA a b d u*geom m v+12 ≤ 2*(pre a b d u*m^v) ∧
      (a = 2 → Exceptional (pre a b d u) (sumA a b d u) u) := by
  have al : a ∈ [1,2,3] := by unfold Remaining at top; simp; omega
  have tab := List.all_eq_true.mp initial_cert a al
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bp.ne'
  have init := List.all_eq_true.mp tab i (List.mem_range.mpr (by omega))
  simp only [initial,Bool.and_eq_true,decide_eq_true_eq] at init
  obtain ⟨⟨db,bd⟩,rows⟩ := init
  have z1 : sumB a (i+1)*(geom d u*geom m v*geom p w*geom q j) =
      2*base a (i+1)*(d^u*m^v*p^w*q^j)+z := by simpa only [sumA,pre,mul_assoc] using eq
  have rt := (((ratio_one (show d ≤ d from le_rfl) u).mul (ratio_one (show d ≤ m by omega) v)).mul
    (ratio_one (show d ≤ p by omega) w)).mul (ratio_one (show d ≤ q by omega) j)
  have mp0 := mr.pos
  have pp0 : 0 < p := by omega
  have qp0 := qr.pos
  have xpos : 0 < d^u*m^v*p^w*q^j := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos dr.pos _) (pow_pos mp0 _)) (pow_pos pp0 _)) (pow_pos qp0 _)
  have lim := (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt db)).mp (rt.bound z1 db xpos)
  rw [mul_comm d,← mul_assoc (1+1+1+1) 2] at lim
  change (2 * base a (i+1)-sumB a (i+1))*d ≤ 8*base a (i+1) at lim
  have du : d < 145 := by
    by_contra! high
    have := Nat.mul_le_mul_left (2*base a (i+1)-sumB a (i+1)) high
    rw [mul_comm _ 145] at this
    omega
  have ds := dList_full d (List.mem_range.mpr du) dl dr
  have row := List.all_eq_true.mp rows d ds
  simp only [beginning,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at row
  obtain ⟨small,rs⟩ := row.resolve_left (fun h => h.elim (· top) (not_lt.mpr lim))
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero up.ne'
  have tests := List.all_eq_true.mp rs l (List.mem_range.mpr (by omega))
  simp only [factors,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at tests
  have short := (Nat.le_mul_of_pos_right _ (pow_pos mr.pos v)).trans_lt cap
  obtain ⟨⟨⟨⟨sm,not11⟩,big⟩,exc⟩,dc⟩ := tests.resolve_left (fun h => h.elim (not_le.mpr short) (not_le.mpr df))
  refine ⟨?_,deficit_sound dc df mr (by omega) vp vu cap df',fun ha => exc.resolve_left (not_not.mpr ha)⟩
  have low := lower_next vp df'
  rcases big with ⟨ep,es⟩|large
  · rw [ep,es] at eq low
    rw [ep]
    have mm := last_mid mr qr (by omega) mp pq eq
    have h0 := good_of_cert (show 0 < 1155*m from Nat.mul_pos (by decide) mr.pos) (mids_sound m mm)
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero vp.ne'
    rw [pow_succ',← mul_assoc]
    exact h0.raise mr.pos t (by omega)
  have gt : 11 < d := by
    by_contra! h
    obtain ⟨ep,es⟩ := not11.resolve_left (not_not.mpr (by omega))
    omega
  have rt' := ((ratio_one (show m ≤ m from le_rfl) v).mul (ratio_one (show m ≤ p by omega) w)).mul
    (ratio_one (show m ≤ q by omega) j)
  have mu := (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt df)).mp (rt'.bound eq df (Nat.mul_pos (Nat.mul_pos (pow_pos mp0 _) (pow_pos pp0 _)) (pow_pos qp0 _)))
  have := (Nat.mul_le_mul_left m (Nat.le_sub_of_add_le (by rw [add_comm]; exact large : 42 + sumA a i.succ d l.succ ≤ 2*pre a i.succ d l.succ))).trans mu
  have g := good_pre (u := l.succ) (b := i.succ) top gt (by omega) (by omega) ds (by omega) dl3
  apply g.extend mr co _ v
  have bigN : 1155 ≤ pre a i.succ d l.succ := by
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.le_self_pow (show a ≠ 0 by simp at al; omega) 5))
      (Nat.le_self_pow (Nat.succ_ne_zero i) 7)) (dl.trans (Nat.le_self_pow (Nat.succ_ne_zero l) d))
  omega

private theorem ordinary_gap {n s z m p q v w j k : ℕ} (hk : k = 6 ∨ k = 10)
    (dn : k ∣ 2*n) (ds : k ∣ s)
    (df : s*geom m v*geom p w < 2*(n*m^v*p^w))
    (eq : s*geom m v*geom p w*geom q j = 2*(n*m^v*p^w)*q^j+z)
    (qr : q.Prime) : 3*q ≤ n*m^v*p^w ∧ z ∉ holes := by
  let N := n*m^v*p^w
  let S := s*geom m v*geom p w
  have c : k ∣ 2*N := by
    unfold N; rw [← mul_assoc 2,← mul_assoc 2]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dn _) _
  have d : k ∣ S := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ds _) _
  have e : k ∣ z := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left c _)).mpr (eq ▸ dvd_mul_of_dvd_left d _)
  have large : 6 ≤ 2*N-S := (show 6 ≤ k by omega).trans (Nat.le_of_dvd (Nat.sub_pos_of_lt df) (Nat.dvd_sub c d))
  have qu := (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt df)).mp ((ratio_one (show q ≤ q from le_rfl) j).bound eq df (pow_pos qr.pos _))
  have := (Nat.mul_le_mul_left q large).trans qu
  refine ⟨by unfold N S at *; omega,?_⟩
  rcases hk with rfl|rfl <;> simp [holes] <;> omega

private theorem finish_gap {a b d u m v p w q j z : ℕ}
    (top : Remaining a b d) (dm : d+2 ≤ m) (mp : m+2 ≤ p) (pq : p+2 ≤ q)
    (mr : m.Prime) (pr : p.Prime) (qr : q.Prime) (vp : 0 < v) (wp : 0 < w) (jp : 0 < j)
    (cap : pre a b d u*m^v*p^w*q^j < 10^21)
    (df : sumA a b d u < 2*pre a b d u)
    (df' : sumA a b d u*geom m v < 2*(pre a b d u*m^v))
    (df'' : sumA a b d u*geom m v*geom p w < 2*(pre a b d u*m^v*p^w))
    (eq : sumA a b d u*geom m v*geom p w*geom q j = 2*(pre a b d u*m^v*p^w)*q^j+z)
    (exc : a = 2 → Exceptional (pre a b d u) (sumA a b d u) u) :
    3*q ≤ pre a b d u*m^v*p^w ∧ z ∉ holes := by
  have common : ∀ k, k = 6 ∨ k = 10 → k ∣ Nat.gcd (2*pre a b d u) (sumA a b d u) →
      3*q ≤ pre a b d u*m^v*p^w ∧ z ∉ holes := fun k h dv =>
    ordinary_gap h (dv.trans (Nat.gcd_dvd_left ..)) (dv.trans (Nat.gcd_dvd_right ..)) df'' eq qr
  rcases top with h|h|⟨rfl,rfl,rfl⟩
  · subst a
    apply common 6 (Or.inl rfl)
    unfold pre base sumA sumB
    rw [← mul_assoc 2,← mul_assoc 2,← mul_assoc 2]
    apply Nat.dvd_gcd
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
  · subst a
    apply common 6 (Or.inl rfl)
    unfold pre base sumA sumB
    rw [← mul_assoc 2,← mul_assoc 2,← mul_assoc 2]
    apply Nat.dvd_gcd
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
  rcases exc rfl with (h|h)|⟨uval,mn,mx⟩
  · exact common 6 (Or.inl rfl) h
  · exact common 10 (Or.inr rfl) h
  have dl := Nat.sub_pos_of_lt df
  have mlow := lower_next vp df'
  have ml : 363 ≤ m := by
    by_contra! lt
    exact not_lt.mpr ((Nat.mul_le_mul_right _ (show m ≤ 362 by omega)).trans mn) mlow
  have eq' : sumA 2 1 19 u*(geom m v*geom p w*geom q j) = 2*pre 2 1 19 u*(m^v*p^w*q^j)+z := by
    simpa only [mul_assoc] using eq
  have rt := ((ratio_one (show m ≤ m from le_rfl) v).mul (ratio_one (show m ≤ p by omega) w)).mul
    (ratio_one (show m ≤ q by omega) j)
  have xm := Nat.mul_pos (Nat.mul_pos (pow_pos mr.pos v) (pow_pos pr.pos w)) (pow_pos qr.pos j)
  have lim := (Nat.le_div_iff_mul_le dl).mp (rt.bound eq' df xm)
  have mu : m < 1092 := by
    by_contra! h
    have := Nat.mul_le_mul_right (2*pre 2 1 19 u-sumA 2 1 19 u) h
    omega
  constructor
  · have huge : 525*19^4*363*363 ≤ pre 2 1 19 u*m^v*p^w :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 525 (Nat.pow_le_pow_right (by decide) (show 4 ≤ u by omega)))
        (ml.trans (Nat.le_self_pow vp.ne' m))) ((show 363 ≤ p by omega).trans (Nat.le_self_pow wp.ne' p))
    have upper := (Nat.mul_le_mul huge (Nat.le_self_pow jp.ne' q)).trans_lt cap
    omega
  intro bad
  have even : 2 ∣ z := by
    have di : 2 ∣ sumA 2 1 19 u*geom m v*geom p w*geom q j := by
      unfold sumA sumB
      repeat' apply dvd_mul_of_dvd_left
      decide
    rw [eq,mul_assoc 2] at di
    omega
  simp only [holes,List.mem_cons,List.not_mem_nil,or_false] at bad
  exact small_19 (u := u) (v := v) (i := w) (j := j) ml mu (by omega) (by omega) mr pr qr uval vp wp jp
    (by simpa only [nineteen,pre,show base 2 1 = 525 by decide,mul_assoc] using cap) df'
    (by simpa only [nineteen,nineteenSum,pre,sumA,show base 2 1 = 525 by decide,show sumB 2 1 = 992 by decide,mul_assoc] using eq)
    (show z = 2 ∨ z = 14 by omega)

private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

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

private theorem sBase {a b d u : ℕ} (dl : 11 ≤ d) (dr : d.Prime) :
    ∑ i ∈ (pre a b d u).divisors, i = sumA a b d u := by
  have cd : (base a b).Coprime d := ((small_coprime dr (by omega) (by decide) : Nat.Coprime 3 d).mul_left
    ((small_coprime dr (by omega) (by decide) : Nat.Coprime 5 d).pow_left a)).mul_left
    ((small_coprime dr (by omega) (by decide) : Nat.Coprime 7 d).pow_left b)
  have c7 : (3*5^a).Coprime 7 := (show Nat.Coprime 3 7 by decide).mul_left
    ((show Nat.Coprime 5 7 by decide).pow_left a)
  have c5 : Nat.Coprime 3 (5^a) := (show Nat.Coprime 3 5 by decide).pow_right a
  unfold pre sumA sumB
  rw [(cd.pow_right _).sum_divisors_mul,geom_eq dr]
  unfold base
  rw [(c7.pow_right _).sum_divisors_mul, geom_eq (by decide : Nat.Prime 7),c5.sum_divisors_mul,
    geom_eq (by decide : Nat.Prime 5),show ∑ i ∈ (3:ℕ).divisors, i = 4 by decide]

private theorem preCoprime {a b d u p : ℕ} (dl : 11 ≤ d) (dp : 0 < d) (lt : d < p) (pr : p.Prime) :
    (pre a b d u).Coprime p := by
  unfold pre base
  exact (((small_coprime pr (by omega) (by decide) : Nat.Coprime 3 p).mul_left
    ((small_coprime pr (by omega) (by decide) : Nat.Coprime 5 p).pow_left a)).mul_left
    ((small_coprime pr (by omega) (by decide) : Nat.Coprime 7 p).pow_left b)).mul_left
    ((small_coprime pr lt dp).pow_left u)

private theorem finish_good {B q j z : ℕ} (bp : 0 < B) (qr : q.Prime) (cq : B.Coprime q) (ql : 11 ≤ q)
    (hd : ∀ d ∈ (B*q^j).properDivisors, d.Deficient) (jp : 0 < j)
    (eq : ∑ i ∈ (B*q^j).divisors, i = 2*(B*q^j)+z) (ok : Good (B*q^j)) (nz : z ∉ holes) :
    (B*q^j).Pseudoperfect := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero jp.ne'
  have cap := upper (j := c) bp qr cq hd eq
  have m := Nat.mul_le_mul_left (B*q^c) ql
  have np := Nat.mul_pos bp (pow_pos qr.pos (c+1))
  have high : 10*z ≤ 7*(B*q^(c+1)) := by
    rw [pow_succ,← mul_assoc B]
    rw [mul_assoc 2] at cap; omega
  obtain ⟨T,hT,et⟩ := ok _ high nz
  have sub : T ⊆ (B*q^(c+1)).properDivisors := by
    intro x hx
    have le : x ≤ z := by rw [← et]; exact single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hx
    exact Nat.mem_properDivisors.mpr ⟨(Nat.mem_divisors.mp (hT hx)).1,by omega⟩
  refine ⟨np,_,sdiff_subset (s := (B*q^(c+1)).properDivisors) (t := T),?_⟩
  change ∑ i ∈ (B*q^(c+1)).divisors, i = 2*(B*q^(c+1))+z at eq
  have h := sum_sdiff (f := fun i => i) sub
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at eq
  change ∑ i ∈ (B*q^(c+1)).properDivisors \ T, i = B*q^(c+1)
  omega

private theorem powering {x y v U : ℕ} (xy : x ≤ y) (yp : 0 < y) (h : y^v < 10^21) (high : 10^21 ≤ x^U) : v < U := by
  by_contra! hv
  exact not_lt.mpr (high.trans ((Nat.pow_le_pow_left xy _).trans (Nat.pow_le_pow_right yp hv))) h

private theorem proper_cut {a b d u m v p w q j : ℕ}
    (dl : 11 ≤ d) (dr : d.Prime) (bp : 0 < b) (up : 0 < u)
    (mr : m.Prime) (pr : p.Prime) (qr : q.Prime) (vp : 0 < v) (wp : 0 < w) (jp : 0 < j)
    (hd : ∀ h ∈ (pre a b d u*m^v*p^w*q^j).properDivisors, h.Deficient) :
    (2 ≤ a → 19 ≤ d) ∧ (3 ≤ a → 21 ≤ d) := by
  have npos : 0 < pre a b d u := by have := dr.pos; unfold pre base; positivity
  have lt1 := lt_mul_of_one_lt_right npos (one_lt_pow₀ mr.one_lt vp.ne')
  have lt2 := lt_mul_of_one_lt_right (npos.trans lt1) (one_lt_pow₀ pr.one_lt wp.ne')
  have lt3 := lt_mul_of_one_lt_right ((npos.trans lt1).trans lt2) (one_lt_pow₀ qr.one_lt jp.ne')
  have cut : ∀ c, c ≤ a → sumA c 1 d 1 < 2*pre c 1 d 1 := by
    intro c ca
    rw [← sBase dl dr]
    have dvd : pre c 1 d 1 ∣ pre a b d u := mul_dvd_mul
      (mul_dvd_mul (mul_dvd_mul_left _ (pow_dvd_pow _ ca)) (pow_dvd_pow _ bp)) (pow_dvd_pow _ up)
    exact sigma_lt hd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dvd _) _) _)
      ((Nat.le_of_dvd npos dvd).trans_lt (lt1.trans (lt2.trans lt3)))
  constructor
  · intro h
    have r := cut 2 h
    norm_num [pre,base,sumA,sumB,geom] at r
    by_contra! e
    have dd : d ≠ 18 := by rintro rfl; exact (by decide : ¬ Nat.Prime 18) dr
    omega
  intro h
  have r := cut 3 h
  norm_num [pre,base,sumA,sumB,geom] at r
  by_contra! e
  have dd : d ≠ 20 := by rintro rfl; exact (by decide : ¬ Nat.Prime 20) dr
  omega

set_option maxHeartbeats 500000 in
private theorem residual {a b d u m v p w q j : ℕ}
    (top : Remaining a b d) (dl3 : a = 3 → 19 ≤ d) (dl : 11 ≤ d) (dr : d.Prime)
    (dm : d+2 ≤ m) (mp : m+2 ≤ p) (pq : p+2 ≤ q) (mr : m.Prime) (pr : p.Prime) (qr : q.Prime)
    (ap : 0 < a) (bp : 0 < b) (up : 0 < u) (vp : 0 < v) (wp : 0 < w) (jp : 0 < j)
    (cap : pre a b d u*m^v*p^w*q^j < 10^21) (hw : (pre a b d u*m^v*p^w*q^j).Weird)
    (hd : ∀ h ∈ (pre a b d u*m^v*p^w*q^j).properDivisors, h.Deficient) : False := by
  let A := pre a b d u
  let N := A*m^v
  let B := N*p^w
  have hA : 0 < A := by have := dr.pos; unfold A pre base; positivity
  have hN : 0 < N := Nat.mul_pos hA (pow_pos mr.pos _)
  have hB : 0 < B := Nat.mul_pos hN (pow_pos pr.pos _)
  have lt1 : A < N := lt_mul_of_one_lt_right hA (one_lt_pow₀ mr.one_lt vp.ne')
  have lt2 : N < B := lt_mul_of_one_lt_right hN (one_lt_pow₀ pr.one_lt wp.ne')
  have lt3 : B < B*q^j := lt_mul_of_one_lt_right hB (one_lt_pow₀ qr.one_lt jp.ne')
  have ca : A.Coprime m := preCoprime dl dr.pos (by omega) mr
  have cn : N.Coprime p := (preCoprime dl dr.pos (by omega) pr).mul_left ((small_coprime pr (by omega) mr.pos).pow_left _)
  have cb : B.Coprime q := ((preCoprime dl dr.pos (by omega) qr).mul_left
    ((small_coprime qr (by omega) mr.pos).pow_left _)).mul_left ((small_coprime qr (by omega) pr.pos).pow_left _)
  have sa : ∑ i ∈ A.divisors, i = sumA a b d u := sBase dl dr
  have sn : ∑ i ∈ N.divisors, i = sumA a b d u*geom m v := by
    unfold N; rw [(ca.pow_right _).sum_divisors_mul,sa,geom_eq mr]
  have sb : ∑ i ∈ B.divisors, i = sumA a b d u*geom m v*geom p w := by
    unfold B; rw [(cn.pow_right _).sum_divisors_mul,sn,geom_eq pr]
  have df := sigma_lt hd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right A _) _) _) (lt1.trans (lt2.trans lt3))
  have df' := sigma_lt hd (dvd_mul_of_dvd_left (dvd_mul_right N _) _) (lt2.trans lt3)
  have df'' := sigma_lt hd (dvd_mul_right B _) lt3
  rw [sa] at df
  rw [sn] at df'
  rw [sb] at df''
  have abundant := hw.1
  unfold Nat.Abundant at abundant
  obtain ⟨z,ez⟩ := Nat.exists_eq_add_of_le abundant.le
  have eq : ∑ i ∈ (B*q^j).divisors, i = 2*(B*q^j)+z := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self,ez]; ring
  have eq' := eq
  rw [(cb.pow_right _).sum_divisors_mul,sb,geom_eq qr,← mul_assoc 2 B] at eq'
  have capN : N < 10^21 := lt2.trans (lt3.trans cap)
  have bu : b ≤ 25 := by
    have r : 7^b < 10^21 := (Nat.le_mul_of_pos_left (7^b) (by positivity : 0 < 3*5^a)).trans_lt
      ((Nat.le_mul_of_pos_right _ (pow_pos dr.pos u)).trans_lt (lt1.trans capN))
    exact Nat.le_of_lt_succ (powering le_rfl (by decide) r (by decide))
  have uu : u ≤ 20 := Nat.le_of_lt_succ (powering dl dr.pos
    ((Nat.le_mul_of_pos_left _ (by unfold base; positivity : 0 < base a b)).trans_lt (lt1.trans capN)) (by decide))
  have vu : v < 20 := powering (show 13 ≤ m by omega) mr.pos
    ((Nat.le_mul_of_pos_left _ hA).trans_lt capN) (by decide)
  obtain ⟨hg,gap,exc⟩ := build_prefix (w := w) (j := j) (z := z) top dl3 dl dr dm mp pq mr qr bp bu up uu vp vu capN ca df df'
    (by simpa only [B,N,A,mul_assoc] using eq')
  obtain ⟨qsmall,ok⟩ := finish_gap top dm mp pq mr pr qr vp wp jp cap df df' df'' eq' exc
  have minA : 1155 ≤ A := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.le_self_pow ap.ne' 5))
    (Nat.le_self_pow bp.ne' 7)) (dl.trans (Nat.le_self_pow up.ne' d))
  have nmin : 1155*13 ≤ N := Nat.mul_le_mul minA ((show 13 ≤ m by omega).trans (Nat.le_self_pow vp.ne' _))
  have joint : sumA a b d u*geom m v*(geom p w*geom q j) = 2*N*(p^w*q^j)+z := by
    simpa only [B,mul_assoc] using eq'
  have y := ((ratio_one (show p ≤ p from le_rfl) w).mul (ratio_one (show p ≤ q by omega) j)).bound joint df'
    (Nat.mul_pos (pow_pos pr.pos _) (pow_pos qr.pos _))
  have pl := (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt df')).mp y
  have gapN : 12 ≤ 2*N-sumA a b d u*geom m v := Nat.le_sub_of_add_le (by rw [add_comm]; exact gap)
  have pu := (Nat.mul_le_mul_left p gapN).trans pl
  change Good N at hg
  have gB : Good B := hg.extend pr cn (by omega) w
  change 3*q ≤ B at qsmall
  exact hw.2 (finish_good hB qr cb (by omega) hd jp eq (gB.extend qr cb (by omega) j) ok)

private abbrev Valid (xs : List (ℕ × ℕ)) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise fun x y => x.1 < y.1

private abbrev Power (n : ℕ) (x : ℕ × ℕ) : Prop :=
  2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ x.2 = n.factorization x.1 ∧ x.1 ∣ n

private abbrev Tail (xs : List (ℕ × ℕ)) (k : ℕ) : Prop :=
  xs.foldr (fun x rest cutoff => cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧
    0 < x.2 ∧ rest (x.1+2)) (fun _ : ℕ => True) k

private theorem tail {n : ℕ} {xs : List (ℕ × ℕ)} (ok : ∀ x ∈ xs, Power n x)
    (ord : xs.Pairwise fun x y => x.1 < y.1) {k : ℕ} (lo : ∀ x ∈ xs, k ≤ x.1) : Tail xs k := by
  induction xs generalizing k with
  | nil => exact True.intro
  | cons x xs ih =>
    obtain ⟨xlt,pw⟩ := List.pairwise_cons.mp ord
    obtain ⟨pos,pr,odd,exp,_⟩ := ok x (by simp)
    refine ⟨lo x (by simp),pos,pr,odd,exp,ih (fun y hy => ok y (List.mem_cons_of_mem _ hy)) pw ?_⟩
    intro y hy
    have h := xlt y hy
    obtain ⟨u,hu⟩ := odd
    obtain ⟨v,hv⟩ := (ok y (List.mem_cons_of_mem _ hy)).2.2.1
    omega

private theorem ordered {n : ℕ} (hn : n ≠ 0) (odd : Odd n) (card : n.primeFactors.card = 7) :
    ∃ xs : List (ℕ × ℕ), xs.length = 7 ∧ Valid xs ∧ (∀ x ∈ xs, Power n x) ∧
      (∀ p : ℕ, p.Prime → p ∣ n → (p, n.factorization p) ∈ xs) ∧
      (xs.map fun (p,e) => p^e).prod = n := by
  let ps := n.primeFactors.sort (· ≤ ·)
  let F : ℕ → ℕ × ℕ := fun p => (p,n.factorization p)
  have nd : ps.Nodup := Finset.sort_nodup ..
  have lt : ps.Pairwise (· < ·) := by
    have ne : ps.Pairwise (· ≠ ·) := nd
    have le : ps.Pairwise (· ≤ ·) := Finset.pairwise_sort ..
    exact (List.pairwise_and_iff.mpr ⟨le,ne⟩).imp fun h => lt_of_le_of_ne h.1 h.2
  have mem : ∀ p, p ∈ ps ↔ p ∈ n.primeFactors := by
    intro p
    rw [← List.mem_toFinset, show ps.toFinset = n.primeFactors from Finset.sort_toFinset ..]
  have ok : ∀ x ∈ ps.map F, Power n x := by
    refine List.forall_mem_map.mpr ?_
    intro p hp
    obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp ((mem p).mp hp)
    have np : p ≠ 2 := by
      intro eq
      subst p
      exact Nat.not_even_iff_odd.mpr odd (even_iff_two_dvd.mpr dv)
    have pos : 1 ≤ n.factorization p := (prime.pow_dvd_iff_le_factorization (k := 1) hn).mp (by simpa using dv)
    exact ⟨lt_of_le_of_ne prime.two_le np.symm,prime,prime.odd_of_ne_two np,pos,rfl,dv⟩
  refine ⟨ps.map F,by simp [ps,card],⟨fun x hx => (ok x hx).2.1,List.pairwise_map.mpr lt⟩,ok,?_,?_⟩
  · intro p hp dv
    exact List.mem_map_of_mem (f := F) ((mem p).mpr (Nat.mem_primeFactors.mpr ⟨hp,dv,hn⟩))
  rw [List.map_map]
  change (ps.map fun p => p^n.factorization p).prod = n
  rw [← List.prod_toFinset _ nd,show ps.toFinset = n.primeFactors from Finset.sort_toFinset ..]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

private theorem primes {n : ℕ} (hn : n ≠ 0) (odd : Odd n) (card : n.primeFactors.card = 7)
    (d3 : 3 ∣ n) (eq3 : n.factorization 3 = 1) (d5 : 5 ∣ n) (d7 : 7 ∣ n) :
    ∃ a b : ℕ, ∃ ys : List (ℕ × ℕ), let xs := [(3,1),(5,a),(7,b)] ++ ys
      0 < a ∧ 0 < b ∧ ys.length = 4 ∧ Valid xs ∧ Tail ys 11 ∧ (xs.map fun (p,e) => p^e).prod = n := by
  obtain ⟨xs,len,val,ok,mem,prod⟩ := ordered hn odd card
  obtain ⟨⟨a,i⟩,xs₆,rfl,l₆⟩ := List.length_eq_succ_iff.mp len
  obtain ⟨⟨b,j⟩,xs₅,rfl,l₅⟩ := List.length_eq_succ_iff.mp l₆
  obtain ⟨⟨D,f⟩,ys,rfl,l₄⟩ := List.length_eq_succ_iff.mp l₅
  obtain ⟨alt,pa⟩ := List.pairwise_cons.mp val.2
  obtain ⟨blt,pb⟩ := List.pairwise_cons.mp pa
  obtain ⟨Dlt,py⟩ := List.pairwise_cons.mp pb
  have ha : Power n (a,i) := ok _ (by simp)
  have hb : Power n (b,j) := ok _ (by simp)
  have hD : Power n (D,f) := ok _ (by simp)
  have ha3 : a = 3 := by
    rcases List.mem_cons.mp (mem 3 (by decide) d3) with eq|h
    · exact (congrArg Prod.fst eq).symm
    exact absurd (alt _ h) (not_lt_of_ge (show 3 ≤ a from ha.1))
  subst a
  have hb5 : b = 5 := by
    have ub : b ≤ 5 := by
      rcases List.mem_cons.mp (mem 5 (by decide) d5) with eq|h
      · exact absurd (congrArg Prod.fst eq) (by decide : (5:ℕ) ≠ 3)
      rcases List.mem_cons.mp h with eq|h
      · exact le_of_eq (congrArg Prod.fst eq).symm
      exact le_of_lt (blt _ h)
    have lb : 3 < b := alt (b,j) (by simp)
    exact (by decide : ∀ i ∈ List.range 6, 3 < i → Nat.Prime i → i = 5) b
      (List.mem_range.mpr (by omega)) lb hb.2.1
  subst b
  have heq : D = 7 := by
    have ub : D ≤ 7 := by
      rcases List.mem_cons.mp (mem 7 (by decide) d7) with eq|h
      · exact absurd (congrArg Prod.fst eq) (by decide : (7:ℕ) ≠ 3)
      rcases List.mem_cons.mp h with eq|h
      · exact absurd (congrArg Prod.fst eq) (by decide : (7:ℕ) ≠ 5)
      rcases List.mem_cons.mp h with eq|h
      · exact le_of_eq (congrArg Prod.fst eq).symm
      exact le_of_lt (Dlt _ h)
    have lb : 5 < D := blt (D,f) (by simp)
    exact (by decide : ∀ i ∈ List.range 8, 5 < i → Nat.Prime i → i = 7) D
      (List.mem_range.mpr (by omega)) lb hD.2.1
  subst D
  have h3 : i = 1 := Eq.trans (show i = n.factorization 3 from ha.2.2.2.2.1) eq3
  subst i
  have good : ∀ x ∈ ys, Power n x := fun x hx => ok _ (by simp [hx])
  refine ⟨j,f,ys,hb.2.2.2.1,hD.2.2.2.1,l₄,val,tail good py ?_,prod⟩
  intro x hx
  have hl : 7 < x.1 := Dlt x hx
  by_contra! lt
  exact (by decide : ∀ i ∈ List.range 11, 7 < i → ¬ Nat.Prime i)
    x.1 (List.mem_range.mpr lt) hl (good x hx).2.1

private def Fits (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

end OMA.SevenFactorsAtOne

open OMA.SevenFactorsAtOne

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro _ _ ht21 ht19 h4 n sz odd ab hd d3 card eq3 d5 d7
  by_contra hn
  have np : n ≠ 0 := by rintro rfl; exact Nat.not_even_iff_odd.mpr odd Even.zero
  obtain ⟨a,b,ys,ap,bp,len,val,tl,prod⟩ := primes np odd card d3 eq3 d5 d7
  obtain ⟨⟨d,u⟩,ys,rfl,la⟩ := List.length_eq_succ_iff.mp len
  obtain ⟨⟨m,v⟩,ys,rfl,lb⟩ := List.length_eq_succ_iff.mp la
  obtain ⟨⟨p,w⟩,ys,rfl,lc⟩ := List.length_eq_succ_iff.mp lb
  obtain ⟨⟨q,j⟩,ys,rfl,ld⟩ := List.length_eq_succ_iff.mp lc
  obtain rfl := List.length_eq_zero_iff.mp ld
  obtain ⟨dl,dp,dr,od,up,rest⟩ := tl
  have weird : n.Weird := ⟨ab,hn⟩
  rw [← prod] at sz weird hd
  have s3 : Fits (3,1,true) (3,1) := ⟨by dsimp; decide,rfl,le_rfl,fun _ => rfl⟩
  have s7 : Fits (7,1,false) (7,b) := ⟨by dsimp; decide,rfl,bp,by simp⟩
  let xs := [(3,1),(5,a),(7,b)]
  let ys := [(d,u),(m,v),(p,w),(q,j)]
  have leave : (a = 2 → 21 ≤ d → b = 1 → False) ∧
      (a = 2 → 19 ≤ d → 2 ≤ b → False) ∧ (4 ≤ a → 21 ≤ d → False) := by
    have h5 (ha : a = 2) : Fits (5,2,true) (5,a) := ⟨by dsimp; decide,rfl,ha.ge,fun _ => ha.symm⟩
    refine ⟨?_,?_,?_⟩
    · intro ha h b1
      have f : Fits (7,1,true) (7,b) := ⟨by dsimp; decide,rfl,bp,fun _ => b1.symm⟩
      exact ht21 xs ys ⟨.cons s3 (.cons (h5 ha) (.cons f .nil)),⟨h,dp,dr,od,up,rest⟩,rfl⟩ val sz weird hd
    · intro ha h b2
      have f : Fits (7,2,false) (7,b) := ⟨by dsimp; decide,rfl,b2,by simp⟩
      exact ht19 xs ys ⟨.cons s3 (.cons (h5 ha) (.cons f .nil)),⟨h,dp,dr,od,up,rest⟩,rfl⟩ val sz weird hd
    intro hi h
    have f : Fits (5,4,false) (5,a) := ⟨by dsimp; decide,rfl,hi,by simp⟩
    exact h4 xs ys ⟨.cons s3 (.cons f (.cons s7 .nil)),⟨h,dp,dr,od,up,rest⟩,rfl⟩ val sz weird hd
  obtain ⟨dm,_,mr,_,vp,mp,_,pr,_,wp,pq,_,qr,_,jp,_⟩ := rest
  change 11 ≤ d at dl
  change d+2 ≤ m at dm
  change m+2 ≤ p at mp
  change p+2 ≤ q at pq
  change Nat.Prime d at dr
  have product : (xs ++ ys |>.map fun (p,e) => p^e).prod = pre a b d u*m^v*p^w*q^j := by
    simp [xs,ys,pre,base,mul_assoc]
  rw [product] at sz weird hd
  obtain ⟨dl2,dl3⟩ := proper_cut dl dr bp up mr pr qr vp wp jp hd
  obtain ⟨ret1,ret2,ret3⟩ := leave
  have top : Remaining a b d := by
    by_cases h : a = 2
    · have lo := dl2 h.ge
      have b1 : b = 1 := by by_contra! ne; exact ret2 h lo (by omega)
      have hi : d < 21 := lt_of_not_ge fun ge => ret1 h ge b1
      have ne : d ≠ 20 := by rintro rfl; exact (by decide : ¬ Nat.Prime 20) dr
      exact Or.inr (Or.inr ⟨h,b1,by omega⟩)
    have hi : a < 4 := lt_of_not_ge fun ge => ret3 ge (dl3 (by omega))
    unfold Remaining; omega
  exact residual top (fun h => (show 19 ≤ 21 by decide).trans (dl3 h.ge)) dl dr dm mp pq mr pr qr
    ap bp up vp wp jp sz weird hd

