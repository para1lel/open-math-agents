import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/- A repeated greatest prime allows a stronger size bound on the
remaining primes. Combine it with a divisibility condition on the
excess and explicit intervals of subset sums. -/
namespace OMA.RepeatedLarge
open Finset ArithmeticFunction

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => geom p i + p^(i+1)
private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]
private def holes (M z : ℕ) : Prop := z < 210 ∧ M.testBit z ≠ true
private instance (M z : ℕ) : Decidable (holes M z) := by unfold holes; infer_instance
private def Reach (n z : ℕ) : Prop := ∃ T ⊆ n.divisors, ∑ i ∈ T, i = z
private def Good (M n : ℕ) : Prop := ∀ z, 10*z ≤ 3*n → ¬ holes M z → Reach n z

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
  | n, d :: L => decide (d + 420 ≤ n) && growth (n+d) L

private theorem extend_list {L : List ℕ} {A : Finset ℕ} {n c : ℕ} (base : Covers c A n)
    (nodup : L.Nodup) (dis : ∀ d ∈ L, d ∉ A) (ok : growth n L = true) (cl : c ≤ 210) :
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

private def certify (M n : ℕ) (L R : List ℕ) : Prop :=
  L.Nodup ∧ (∀ x ∈ L, x ∣ n) ∧ R.Nodup ∧ (∀ x ∈ R, x ∣ n ∧ x ∉ L.toFinset) ∧
  ((mask L >>> 210) % 2^(L.sum-419) = 2^(L.sum-419)-1) ∧
  (mask L % 2^210 = M) ∧
  growth L.sum R = true ∧ 3*n+2100 ≤ 10*(L.sum+R.sum)

private instance certDec (M n : ℕ) (L R : List ℕ) : Decidable (certify M n L R) := by unfold certify; infer_instance

private theorem good_of_cert {M n : ℕ} {L R : List ℕ} (pos : 0 < n) (h : certify M n L R) : Good M n := by
  obtain ⟨hn,ds,nod,dis,bits,small,ok,lim⟩ := h
  have ha : Covers 210 L.toFinset L.sum := by
    intro z lo hi
    apply witness hn
    have hh := congrArg (fun t : ℕ => t.testBit (z-210)) bits
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
      Nat.add_sub_of_le lo] at hh
    have hz : z-210 < L.sum-419 := by omega
    simpa only [decide_eq_true hz, Bool.true_and] using hh
  have cov := extend_list ha nod (fun v hv => (dis v hv).2) ok le_rfl
  have inc : L.toFinset ⊆ n.divisors := fun v hv => Nat.mem_divisors.mpr ⟨ds v (List.mem_toFinset.mp hv),pos.ne'⟩
  intro z up nz
  by_cases lo : 210 ≤ z
  · refine (cov.mono (B := n.divisors) ?_) z lo (by omega)
    intro d hd
    rcases mem_union.mp hd with h | h
    · exact inc h
    exact Nat.mem_divisors.mpr ⟨(dis d (List.mem_toFinset.mp h)).1,pos.ne'⟩
  have ok := not_not.mp (fun h => nz ⟨by omega,h⟩)
  rw [← small,Nat.testBit_mod_two_pow,decide_eq_true (show z < 210 by omega),Bool.true_and] at ok
  obtain ⟨T,ht,e⟩ := witness hn ok
  exact ⟨T,ht.trans inc,e⟩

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

private theorem no_gap {M w : ℕ} (h : 210 ≤ w) : ¬ holes M w := fun hw => (Nat.not_lt_of_ge h) hw.1

private theorem Good.grow {M a k : ℕ} (h : Good M a) (kp : 0 < k)
    (large : 10*(210+210*k) ≤ 3*a) : Good M (a*k) := by
  intro z hi nz
  by_cases small : 10*z ≤ 3*a
  · obtain ⟨U,hU,e⟩ := h _ small nz
    exact ⟨U,fun x hx => Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.mem_divisors.mp (hU hx)).1 k,
      (Nat.mul_pos (by omega) kp).ne'⟩,e⟩
  let w := 210+(z-210)%k
  let y := (z-210)/k
  have eq : w+y*k = z := by
    unfold w y
    rw [mul_comm _ k,add_assoc,Nat.mod_add_div,Nat.add_sub_of_le (by omega)]
  have wu : w < 210+k := Nat.add_lt_add_left (Nat.mod_lt _ kp) _
  have wl : 210 ≤ w := Nat.le_add_right ..
  obtain ⟨V,hV,eV⟩ := h w (by omega) (no_gap wl)
  have yl : 210 ≤ y := (Nat.le_div_iff_mul_le kp).mpr (by omega)
  let T := V.filter fun v => ¬ k ∣ v
  obtain ⟨u,hu⟩ : k ∣ ∑ x ∈ V with k ∣ x, x := dvd_sum fun x hx => (mem_filter.mp hx).2
  have sw : (∑ x ∈ T, x)+(y+u)*k = z := by
    have hs := sum_filter_add_sum_filter_not V (fun v => k ∣ v) id
    change (∑ x ∈ V with k ∣ x, x)+(∑ x ∈ T, x) = ∑ x ∈ V, x at hs
    rw [hu,eV] at hs
    rw [add_mul,mul_comm u k]; omega
  have yh : 10*(y+u) ≤ 3*a := by
    apply Nat.le_of_mul_le_mul_right _ kp
    rw [mul_assoc 10,mul_assoc 3]; omega
  rw [← sw]
  exact reach_union (by omega) kp dvd_rfl
    ⟨T,(filter_subset _ _).trans hV,fun _ hx => (mem_filter.mp hx).2,rfl⟩ (h _ yh (no_gap (by omega)))

/-- Each pair stores a divisor and the bitmap of small sums we need from it.
The following lemma checks each mask against actual divisors. -/
private def seeds : List (ℕ × ℕ) := [
  (37791, 1645504557321206042154969182557350504982735865633438850965534235),
  (289731, 1645504557321206042154969182557350504982735865633157375166734363),
  (45747, 1645504557321206042154969182557350504982735865345208474561639963),
  (51129, 1645504557321206042154969182557350504982735865632312932819498523),
  (66861, 1645504557321206042154969182557350504982735828667893092311774747),
  (57681, 1645504557321206042154969182557350504982698086701699073196914203),
  (64467, 1645504557321206042154969182557350504982735856408941034326423067),
  (78039, 1542660497968702010666061874913963663397397766752000369506874907),
  (84303, 1645504557321206042154969182557350504982735861012860205797357083),
  (61659, 1645504557321206042154969182557350504363728067057830018764207643),
  (68913, 1645504557321206042154969182557350504982433634178605423766763035),
  (365313, 1645504557321206042154969182557350465368654608501390999969292315),
  (83421, 1645504557321206042154969182557349552387875633802949894894482971),
  (102051, 1645504557321206042154925626414384624820651148087073660091119131)]

private theorem seed_sound {d M : ℕ} (mem : (d,M) ∈ seeds) : 37791 ≤ d ∧ Good M d := by
  simp only [seeds,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h
    exact ⟨by decide,good_of_cert (by decide) (by decide +kernel :
      certify 1645504557321206042154969182557350504982735865633438850965534235 37791 [1,3,9,13,17,19,39,51,57,117,153,171] [221,247,323,663,741,969,1989,2223,2907,4199])⟩
  · cases h
    exact ⟨by decide,good_of_cert (by decide) (by decide +kernel :
      certify 1645504557321206042154969182557350504982735865633157375166734363 289731 [1,3,13,17,19,23,39,51,57,69,221,247] [299,323,391,437,663,741,897,969,1173,1311,4199,5083,5681,7429,12597,15249,17043,22287])⟩
  · cases h
    exact ⟨by decide,good_of_cert (by decide) (by decide +kernel :
      certify 1645504557321206042154969182557350504982735865345208474561639963 45747 [1,3,9,13,17,23,39,51,69,117,153,207] [221,299,391,663,897,1173,1989,2691,3519,5083])⟩
  · cases h
    exact ⟨by decide,good_of_cert (by decide) (by decide +kernel :
      certify 1645504557321206042154969182557350504982735865632312932819498523 51129 [1,3,9,13,19,23,39,57,69,117,171,207] [247,299,437,741,897,1311,2223,2691,3933,5681])⟩
  · cases h
    exact ⟨by decide,good_of_cert (by decide) (by decide +kernel :
      certify 1645504557321206042154969182557350504982735828667893092311774747 66861 [1,3,9,17,19,23,51,57,69,153,171,207] [323,391,437,969,1173,1311,2907,3519,3933,7429])⟩
  · cases h
    exact ⟨by decide,good_of_cert (by decide) (by decide +kernel :
      certify 1645504557321206042154969182557350504982698086701699073196914203 57681 [1,3,9,13,17,29,39,51,87,117,153,221] [261,377,493,663,1131,1479,1989,3393,4437,6409])⟩
  · cases h
    exact ⟨by decide,good_of_cert (by decide) (by decide +kernel :
      certify 1645504557321206042154969182557350504982735856408941034326423067 64467 [1,3,9,13,19,29,39,57,87,117,171,247] [261,377,551,741,1131,1653,2223,3393,4959,7163])⟩
  · cases h
    exact ⟨by decide,good_of_cert (by decide) (by decide +kernel :
      certify 1542660497968702010666061874913963663397397766752000369506874907 78039 [1,3,9,13,23,29,39,69,87,117,207,261] [299,377,667,897,1131,2001,2691,3393,6003,8671])⟩
  · cases h
    exact ⟨by decide,good_of_cert (by decide) (by decide +kernel :
      certify 1645504557321206042154969182557350504982735861012860205797357083 84303 [1,3,9,17,19,29,51,57,87,153,171,261] [323,493,551,969,1479,1653,2907,4437,4959,9367])⟩
  · cases h
    exact ⟨by decide,good_of_cert (by decide) (by decide +kernel :
      certify 1645504557321206042154969182557350504363728067057830018764207643 61659 [1,3,9,13,17,31,39,51,93,117,153,221] [279,403,527,663,1209,1581,1989,3627,4743,6851])⟩
  · cases h
    exact ⟨by decide,good_of_cert (by decide) (by decide +kernel :
      certify 1645504557321206042154969182557350504982433634178605423766763035 68913 [1,3,9,13,19,31,39,57,93,117,171,247] [279,403,589,741,1209,1767,2223,3627,5301,7657])⟩
  · cases h
    exact ⟨by decide,good_of_cert (by decide) (by decide +kernel :
      certify 1645504557321206042154969182557350465368654608501390999969292315 365313 [1,3,13,17,19,29,39,51,57,87,221,247] [323,377,493,551,663,741,969,1131,1479,1653,4199,6409,7163,9367,12597,19227,21489,28101])⟩
  · cases h
    exact ⟨by decide,good_of_cert (by decide) (by decide +kernel :
      certify 1645504557321206042154969182557349552387875633802949894894482971 83421 [1,3,9,13,23,31,39,69,93,117,207,279] [299,403,713,897,1209,2139,2691,3627,6417,9269])⟩
  · cases h
    exact ⟨by decide,good_of_cert (by decide) (by decide +kernel :
      certify 1645504557321206042154925626414384624820651148087073660091119131 102051 [1,3,9,17,23,29,51,69,87,153,207,261] [391,493,667,1173,1479,2001,3519,4437,6003,11339])⟩

private def maxP (d : ℕ) := if d < 60000 then 52 else 79

/-- The gcd of the partial sum and twice the partial product divides the
excess. Only multiples of that gcd need to be represented below 210. -/
private def hits (n s : ℕ) : Bool :=
  let g := (2*n).gcd s
  seeds.any fun x =>
    decide (x.1 ∣ n) && decide (n/x.1 ∣ (maxP x.1).factorial^14) &&
    (List.range (210/g+1)).all fun i => decide (210 ≤ i*g) || x.2.testBit (i*g)

/-- At each future stage, the largest possible next prime must be small
enough to apply Good.grow. The last prime contributes two factors. -/
private def ready : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, n, l => decide (10^21 ≤ n * (n/700)^(k+2)) && ready k (n*l) l

private def first : List ℕ → ℕ
  | [] => 97
  | p :: _ => p

private def sizeFloor : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | 1, ps => first ps * first ps
  | k+2, ps => first ps * sizeFloor (k+1) ps.tail

private def upper : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, n, s => decide (s ≤ 2*n)
  | k+1, ps, n, s => upper k ps.tail (n*(first ps - 1)) (s*first ps)

/-- A branch may stop at a deficient-number contradiction, a size bound,
a geometric-series bound, a successful subset-sum test, or the forced
value of the last prime being even. -/
private def branch (k : ℕ) (ps : List ℕ) (n s : ℕ) : Bool :=
  decide (2*n ≤ s) || decide (10^21 ≤ n * sizeFloor k ps) || upper k ps n s ||
  (ready k n (first ps) && hits n s) || (decide (k = 1) && decide ((2*n/(2*n-s)) % 2 ≠ 1))

private def powers (p n s : ℕ) (test : ℕ → ℕ → Bool) (e : ℕ) : Bool :=
  decide (10^21 ≤ n*p^(e+1)) &&
    (List.range e).all fun i => decide (10^21 ≤ n*p^(i+1)) || test (n*p^(i+1)) (s*geom p (i+1))

private def walk (k : ℕ) (test : List ℕ → ℕ → ℕ → Bool) (n s : ℕ) : List ℕ → Bool
  | [] => branch k [] n s
  | p :: ps => branch k (p::ps) n s ||
      (powers p n s (test ps) 19 && walk k test n s ps)

private def sieve : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | 1, ps, n, s => branch 1 ps n s
  | k+2, ps, n, s => walk (k+2) (sieve (k+1)) n s ps

private def deck := [13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89]

set_option maxRecDepth 9000 in
set_option maxHeartbeats 8000000 in
private theorem accepted : ∀ k ∈ List.range 18,
    0 < k → sieve k deck 3 4 = true ∧ sieve k deck 9 13 = true := by decide +kernel

private theorem Good.mul_power {M n p : ℕ} (h : Good M n) (hp : 0 < p)
    (b : 700*(1+p) ≤ n) (e : ℕ) : Good M (n*p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    have := b.trans (Nat.le_mul_of_pos_right n (pow_pos hp e))
    rw [pow_succ, ← mul_assoc]
    exact ih.grow hp (by omega)

private theorem Good.smooth {M n : ℕ} (h : Good M n) (lo : 37791 ≤ n) (k : ℕ)
    (dk : k ∣ (maxP n).factorial^14) : Good M (n*k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases ek : k = 1
    · simpa [ek] using h
    have pk := Nat.minFac_prime ek
    have dv := Nat.minFac_dvd k
    have ku := pk.dvd_factorial.mp (pk.dvd_of_dvd_pow (dv.trans dk))
    have kp := Nat.pos_of_dvd_of_pos dk (pow_pos (Nat.factorial_pos _) _)
    have kk := Nat.div_lt_self kp pk.one_lt
    have dd := (Nat.div_dvd_of_dvd dv).trans dk
    have ok := ih _ kk dd
    have room : 700*(1+k.minFac) ≤ n*(k/k.minFac) := by
      have := Nat.le_mul_of_pos_right n (Nat.div_pos (Nat.le_of_dvd kp dv) pk.pos)
      unfold maxP at ku
      split at ku <;> omega
    simpa only [mul_assoc,Nat.div_mul_cancel dv] using ok.grow pk.pos (by omega)

private theorem hits_sound {n s z : ℕ} (hn : 0 < n) (ok : hits n s = true)
    (dv : (2*n).gcd s ∣ z) : ∃ M, Good M n ∧ ¬ holes M z := by
  obtain ⟨⟨d,M⟩,mem,h⟩ := List.any_eq_true.mp ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨dvd,f⟩,chk⟩ := h
  obtain ⟨lo,seed⟩ := seed_sound mem
  refine ⟨M,by simpa only [Nat.mul_div_cancel' dvd] using seed.smooth lo _ f,?_⟩
  rintro ⟨small,bad⟩
  obtain ⟨i,rfl⟩ := dv
  have gp := Nat.gcd_pos_of_pos_left s (Nat.mul_pos (by decide : 0 < 2) hn)
  have lim : i ≤ 210 / (2*n).gcd s := (Nat.le_div_iff_mul_le gp).mpr (by rw [mul_comm]; exact small.le)
  have test := List.all_eq_true.mp chk i (List.mem_range.mpr (Nat.lt_succ_of_le lim))
  rw [mul_comm i] at test
  simp only [Bool.or_eq_true,decide_eq_true_eq] at test
  exact bad (test.resolve_left (not_le.mpr small))

/-- The last prime occurs at least twice. All earlier primes carry
positive exponents. The two accumulators are the product of the prefix
and its sum of divisors. -/
private inductive Tail (N S : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop where
  | last {l n s q : ℕ} (e : ℕ) (lo : l ≤ q) (pr : Nat.Prime q) (odd : q % 2 = 1)
      (defic : s < 2*n) (val : q = 2*n/(2*n-s))
      (en : N = n*q^(e+2)) (es : S = s*geom q (e+2)) : Tail N S 1 l n s
  | cons {k l n s p : ℕ} (e : ℕ) (lo : l ≤ p) (pr : Nat.Prime p)
      (rest : Tail N S k (p+1) (n*p^(e+1)) (s*geom p (e+1))) : Tail N S (k+1) l n s

private theorem Tail.ne {N S k l n s : ℕ} (T : Tail N S k l n s) : k ≠ 0 := by cases T <;> omega

private theorem Tail.divides {N S k l n s : ℕ} (T : Tail N S k l n s) : n ∣ N ∧ s ∣ S := by
  induction T with
  | last e lo pr odd de v en es => rw [en,es]; exact ⟨dvd_mul_right ..,dvd_mul_right ..⟩
  | cons e lo pr rest ih => exact ⟨(dvd_mul_right ..).trans ih.1,(dvd_mul_right ..).trans ih.2⟩

private theorem Tail.weight {N S k l n s : ℕ} (T : Tail N S k l n s) : n*l^(k+1) ≤ N := by
  induction T with
  | @last l n s q e lo pr odd de v en es =>
    rw [en]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left lo 2).trans (Nat.pow_le_pow_right pr.pos (by omega)))
  | @cons k l n s p e lo pr rest ih =>
    rw [pow_succ' l (k+1),← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left n (lo.trans (Nat.le_self_pow (Nat.succ_ne_zero e) p)))
      (Nat.pow_le_pow_left (by omega : l ≤ p+1) (k+1))).trans ih

private theorem Tail.lift {N S k l n s M a b : ℕ} (T : Tail N S k l n s)
    (sz : N < 10^21) (ok : ready k a b = true) (an : a ≤ n) (bl : b ≤ l) (g : Good M n) :
    Good M N := by
  induction T generalizing a with
  | @last l n s q e lo pr odd de v en es =>
    have size := (Tail.weight (Tail.last e (le_refl q) pr odd de v en es)).trans_lt sz
    simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at ok
    have large := ok.1
    have h : q < a/700 := by
      by_contra! fail
      exact not_le.mpr size (large.trans (Nat.mul_le_mul an (Nat.pow_le_pow_left fail 2)))
    rw [en]
    exact g.mul_power pr.pos (by omega) _
  | @cons k l n s p e lo pr rest ih =>
    have size := (Tail.weight (Tail.cons e (le_refl p) pr rest)).trans_lt sz
    simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at ok
    have large := ok.1
    have h : p < a/700 := by
      by_contra! fail
      exact not_le.mpr size (large.trans (Nat.mul_le_mul an (Nat.pow_le_pow_left fail (k+2))))
    exact ih ok.2
      (Nat.mul_le_mul an ((bl.trans lo).trans (Nat.le_self_pow (Nat.succ_ne_zero e) p)))
      (by omega) (g.mul_power pr.pos (by omega) _)

private theorem Tail.use_hits {N S k l n s z : ℕ} (T : Tail N S k l n s)
    (sz : N < 10^21) (hn : 0 < n) (eq : S = 2*N+z) (up : 10*z ≤ 3*N)
    (r : ready k n l = true) (hs : hits n s = true) : Reach N z := by
  have d := T.divides
  have dv := (Nat.gcd_dvd_left (2*n) s).trans (mul_dvd_mul_left 2 d.1)
  have ds := (Nat.gcd_dvd_right (2*n) s).trans d.2
  rw [eq] at ds
  obtain ⟨M,g,nh⟩ := hits_sound hn hs ((Nat.dvd_add_iff_right dv).mpr ds)
  exact T.lift sz r le_rfl le_rfl g _ up nh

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


/-- Between two consecutive entries of the deck there is no prime. Once
the deck is exhausted, 97 remains a valid lower bound. -/
private def ordered : List ℕ → Bool
  | [] => true
  | p::ps => decide (2 ≤ p) && decide (first ps ≤ 97) &&
    (List.range 97).all (fun q => decide (q.Prime → p < q → first ps ≤ q)) && ordered ps

private theorem ordered_next {ps : List ℕ} (h : ordered ps = true) :
    2 ≤ first ps ∧ ordered ps.tail = true ∧ ∀ q : ℕ, q.Prime → first ps < q → first ps.tail ≤ q := by
  cases ps with
  | nil => exact ⟨by decide,rfl,fun _ _ le => le.le⟩
  | cons p ps =>
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at h
    refine ⟨h.1.1.1,h.2,?_⟩
    intro q pr lt
    change first ps ≤ q
    by_cases small : q < 97
    · exact of_decide_eq_true (List.all_eq_true.mp h.1.2 q (List.mem_range.mpr small)) pr lt
    · exact h.1.1.2.trans (by omega)

private theorem Tail.advance {N S k p n s : ℕ} {ps : List ℕ}
    (T : Tail N S k (p+1) n s) (h : ordered ps = true) (m : first ps ≤ p) :
    Tail N S k (first ps.tail) n s := by
  cases T with
  | last e lo pr odd de v en es => exact .last e ((ordered_next h).2.2 _ pr (by omega)) pr odd de v en es
  | cons e lo pr rest => exact .cons e ((ordered_next h).2.2 _ pr (by omega)) pr rest

private theorem Tail.deficient {N S k p n s : ℕ} (T : Tail N S k p n s) : s < 2*n := by
  induction T with
  | last e lo pr odd de v en es => exact de
  | @cons k l n s p e lo pr rest ih =>
    apply Nat.lt_of_mul_lt_mul_right (a := p^(e+1))
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left s (ratio_one (le_refl p) (e+1)).1).trans_lt ih

private theorem Tail.minSize {N S k n s : ℕ} {ps : List ℕ}
    (T : Tail N S k (first ps) n s) (o : ordered ps = true) : n*sizeFloor k ps ≤ N := by
  induction k generalizing ps n s with
  | zero => exact (T.ne rfl).elim
  | succ k ih => cases T with
  | @last _ _ _ q e lo pr odd de v en es =>
    rw [en,sizeFloor,← sq]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left lo 2).trans (Nat.pow_le_pow_right pr.pos (by omega)))
  | @cons _ _ _ _ p e lo pr rest =>
    have adv := rest.advance o lo
    have nk := rest.ne
    cases k with
    | zero => contradiction
    | succ k =>
      rw [sizeFloor,← mul_assoc]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (lo.trans
        (Nat.le_self_pow (Nat.succ_ne_zero e) p)))).trans (ih adv (ordered_next o).2.1)

private theorem Tail.upper_bound {N S k n s a b : ℕ} {ps : List ℕ}
    (T : Tail N S k (first ps) n s) (o : ordered ps = true)
    (pa : 0 < a) (bound : a*s ≤ b*n) (u : upper k ps a b = true) : S ≤ 2*N := by
  induction k generalizing n s a b ps with
  | zero => exact (T.ne rfl).elim
  | succ k ih =>
    have lo := (ordered_next o).1
    have pp := Nat.mul_pos pa (show 0 < first ps-1 by omega)
    rw [upper] at u
    cases T with
    | @last _ _ _ q e le pr odd de v en es =>
      have cap : b*first ps ≤ 2*(a*(first ps-1)) := of_decide_eq_true u
      have hh := join_le bound (crude (ratio_one le (e+2)))
      rw [← en,← es] at hh
      apply Nat.le_of_mul_le_mul_left _ pp
      exact hh.trans (by rw [mul_left_comm _ 2]; exact (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ cap))
    | @cons _ _ _ _ p e le pr rest =>
      exact ih (rest.advance o le) (ordered_next o).2.1 pp (join_le bound (crude (ratio_one le (e+1)))) u

private theorem Tail.finish {N S k n s z : ℕ} {ps : List ℕ}
    (T : Tail N S k (first ps) n s) (o : ordered ps = true)
    (sz : N < 10^21) (ab : 2*N < S) (eq : S = 2*N+z) (up : 10*z ≤ 3*N)
    (ok : branch k ps n s = true) : Reach N z := by
  have de := T.deficient
  simp only [branch,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with (((big | lim) | bound) | ⟨r,h⟩) | ⟨rfl,even⟩
  · omega
  · exact absurd (lim.trans (T.minSize o)) (not_le.mpr sz)
  · exact absurd (T.upper_bound o (a := n) (b := s) (by omega) (mul_comm n s).le bound) (not_le.mpr ab)
  · exact T.use_hits sz (by omega) eq up r h
  · cases T with
    | last e lo pr odd de v en es => exact (even (v ▸ odd)).elim
    | cons e lo pr rest => exact (rest.ne rfl).elim

private theorem powers_sound {p n s e : ℕ} {test : ℕ → ℕ → Bool} (pr : p.Prime)
    (lim : n*p^(e+1) < 10^21) (ok : powers p n s test 19 = true) :
    test (n*p^(e+1)) (s*geom p (e+1)) = true := by
  simp only [powers,Bool.and_eq_true,decide_eq_true_eq] at ok
  have lt : e < 19 := by
    by_contra! bad
    exact not_le.mpr lim (ok.1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pr.pos (by omega))))
  have chk := List.all_eq_true.mp ok.2 e (List.mem_range.mpr lt)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at chk
  exact chk.resolve_left (not_le.mpr lim)

private theorem Tail.sieve_sound {N S k n s z : ℕ} {ps : List ℕ}
    (T : Tail N S k (first ps) n s) (o : ordered ps = true)
    (sz : N < 10^21) (ab : 2*N < S) (eq : S = 2*N+z) (up : 10*z ≤ 3*N)
    (ok : sieve k ps n s = true) : Reach N z := by
  induction k generalizing n s ps with
  | zero => exact (T.ne rfl).elim
  | succ k ih =>
    cases k with
    | zero => exact T.finish o sz ab eq up ok
    | succ k =>
      rw [sieve] at ok
      induction ps with
      | nil => exact T.finish o sz ab eq up ok
      | cons p ps skip =>
        rw [walk,Bool.or_eq_true,Bool.and_eq_true] at ok
        rcases ok with endNow | ⟨test,left⟩
        · exact T.finish o sz ab eq up endNow
        have ord : ordered ps = true := (ordered_next o).2.1
        cases T with
        | @cons _ _ _ _ q e lo pr rest =>
          change p ≤ q at lo
          rcases lo.eq_or_lt with rfl | lt
          · have hn : 0 < N := by
              have := rest.deficient
              have h := rest.weight
              have a : 0 < n*p^(e+1) := by omega
              exact lt_of_lt_of_le (Nat.mul_pos a (pow_pos (Nat.succ_pos p) _)) h
            have lim := (Nat.le_of_dvd hn rest.divides.1).trans_lt sz
            exact ih (rest.advance o le_rfl) ord (powers_sound pr lim test)
          · apply skip <;> first | exact ord | exact left | exact Tail.cons e ((ordered_next o).2.2 _ pr lt) pr rest

private theorem starts {N S k n s z : ℕ}
    (T : Tail N S k 13 n s) (init : n = 3 ∧ s = 4 ∨ n = 9 ∧ s = 13)
    (sz : N < 10^21) (ab : 2*N < S) (eq : S = 2*N+z) (up : 10*z ≤ 3*N) : Reach N z := by
  have small : k < 18 := by
    by_contra! large
    have hi := Nat.mul_le_mul (show 3 ≤ n by omega)
      (Nat.pow_le_pow_right (show 0 < 13 by decide) (show 19 ≤ k+1 by omega))
    exact absurd (hi.trans_lt (T.weight.trans_lt sz)) (by decide)
  have pair := accepted k (List.mem_range.mpr small) (Nat.pos_of_ne_zero T.ne)
  have orderedDeck : ordered deck = true := by decide +kernel
  apply Tail.sieve_sound (ps := deck) T orderedDeck sz ab eq up
  rcases init with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact pair.1
  · exact pair.2

private theorem small_coprime {a p : ℕ} (hp : p.Prime) (hl : a < p) (ha : 0 < a) :
    a.Coprime p := by
  exact (hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd ha d; omega)).symm

private def total (n : ℕ) := ∑ x ∈ n.divisors, x

private theorem of_prefix {b q j : ℕ} (pr : q.Prime) (oq : q % 2 = 1)
    (de : total b < 2*b) (val : q = 2*b/(2*b-total b)) (cp : b.Coprime q)
    {L : List ℕ} {l n s : ℕ} (Q : l ≤ q) (sorted : L.Pairwise (· < ·))
    (ps : ∀ p ∈ L, Nat.Prime p ∧ l ≤ p ∧ p < q ∧ 0 < b.factorization p)
    (nc : ∀ p, Nat.Prime p → l ≤ p → n.Coprime p)
    (en : b = n*(L.map fun p => p ^ b.factorization p).prod)
    (es : total n = s) :
    Tail (b*q^(j+2)) (total (b*q^(j+2))) (L.length+1) l n s := by
  induction L generalizing l n s with
  | nil =>
    simp only [List.map_nil,List.prod_nil,mul_one] at en
    subst n s
    refine Tail.last j Q pr oq de val rfl ?_
    unfold total
    rw [(cp.pow_right _).sum_divisors_mul,geom_eq pr]
  | cons p L ih =>
    obtain ⟨pp,lp,pq,ep⟩ := ps p (List.mem_cons_self ..)
    obtain ⟨e,he⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
    obtain ⟨plt,ord⟩ := List.pairwise_cons.mp sorted
    refine Tail.cons e lp pp (ih pq ord ?_ ?_ ?_ ?_)
    · intro r hr
      obtain ⟨rr,_,rq,er⟩ := ps r (List.mem_cons_of_mem _ hr)
      exact ⟨rr,plt _ hr,rq,er⟩
    · intro r rr h
      exact (nc r rr (by omega)).mul_left ((small_coprime rr h pp.pos).pow_left _)
    · simpa only [List.map_cons,List.prod_cons,he,mul_assoc] using en
    · unfold total at es ⊢
      rw [((nc p pp lp).pow_right _).sum_divisors_mul,es,geom_eq pp]

private theorem build {b q j : ℕ} (pr : q.Prime) (ql : 13 ≤ q)
    (de : total b < 2*b) (val : q = 2*b/(2*b-total b)) (cp : b.Coprime q)
    (bp : 0 < b) (three : 3 ∣ b) (ht : b.factorization 3 ≤ 2)
    (lower : ∀ p ∈ b.primeFactors, p ≠ 3 → 13 ≤ p)
    (upper : ∀ p ∈ b.primeFactors, p < q) :
    ∃ k n s, Tail (b*q^(j+2)) (total (b*q^(j+2))) k 13 n s ∧
      ((n = 3 ∧ s = 4) ∨ (n = 9 ∧ s = 13)) := by
  let F := b.primeFactors.erase 3
  let L := F.sort (· ≤ ·)
  have mem : 3 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,three,bp.ne'⟩
  have sorted : L.Pairwise (· < ·) := F.sortedLT_sort.pairwise
  have ps : ∀ p ∈ L, Nat.Prime p ∧ 13 ≤ p ∧ p < q ∧ 0 < b.factorization p := by
    intro p h
    have memF : p ∈ F := by simpa only [L,← List.mem_toFinset,Finset.sort_toFinset] using h
    obtain ⟨ne,m⟩ := Finset.mem_erase.mp memF
    obtain ⟨pp,d,_⟩ := Nat.mem_primeFactors.mp m
    exact ⟨pp,lower p m ne,upper p m,pp.factorization_pos_of_dvd bp.ne' d⟩
  have en : b = 3^b.factorization 3*(L.map fun p => p^b.factorization p).prod := by
    rw [← List.prod_toFinset _ (F.sort_nodup _), F.sort_toFinset]
    have e := Nat.prod_factorization_pow_eq_self bp.ne'
    rw [Finsupp.prod,Nat.support_factorization] at e
    rw [← Finset.mul_prod_erase _ _ mem] at e
    exact e.symm
  have nc : ∀ p, p.Prime → 13 ≤ p → (3^b.factorization 3).Coprime p :=
    fun p pp l => (small_coprime pp (by omega : 3 < p) (by decide)).pow_left _
  have oddq := pr.eq_two_or_odd.resolve_left (by omega)
  refine ⟨_,_,_,of_prefix (j := j) pr oddq de val cp ql sorted ps nc en rfl,?_⟩
  have lo := (by decide : Nat.Prime 3).factorization_pos_of_dvd bp.ne' three
  rcases (by omega : b.factorization 3 = 1 ∨ b.factorization 3 = 2) with h | h
  · left
    rw [h,total,geom_eq (by decide : Nat.Prime 3)]
    exact ⟨rfl,rfl⟩
  · right
    rw [h,total,geom_eq (by decide : Nat.Prime 3)]
    exact ⟨rfl,rfl⟩

private theorem large {b q j : ℕ} (pr : q.Prime) (top : ∀ p ∈ b.primeFactors, p < q)
    (bp : 0 < b) (many : 5 < (b*q^(j+2)).primeFactors.card) : 13 ≤ q := by
  by_contra! small
  have inc : (b*q^(j+2)).primeFactors ⊆ {2,3,5,7,11} := by
    intro p m
    obtain ⟨pp,d,_⟩ := Nat.mem_primeFactors.mp m
    have pq : p ≤ q := by
      rcases pp.dvd_mul.mp d with dv | dv
      · exact (top p (Nat.mem_primeFactors.mpr ⟨pp,dv,bp.ne'⟩)).le
      · exact ((Nat.prime_dvd_prime_iff_eq pp pr).mp (pp.dvd_of_dvd_pow dv)).le
    have smallPrimes : ∀ p ∈ List.range 13, p.Prime → p ∈ ({2,3,5,7,11} : Finset ℕ) := by decide
    exact smallPrimes p (List.mem_range.mpr (by omega)) pp
  exact not_le.mpr many ((Finset.card_le_card inc).trans (by decide))

private theorem quotient {b q : ℕ} {P D : ℤ} (psum : (total b : ℤ) = P+b)
    (den : D = b-P) (de : 0 < D) (val : (q:ℤ) = 2*P/D+2) :
    total b < 2*b ∧ q = 2*b/(2*b-total b) := by
  have h : total b < 2*b := by omega
  refine ⟨h,?_⟩
  apply Int.ofNat_inj.mp
  rw [Int.natCast_ediv,Int.natCast_sub h.le]
  have d : ((2*b : ℕ):ℤ) - total b = D := by omega
  rw [d, val,← Int.add_mul_ediv_right _ _ de.ne']
  congr 1
  omega

private theorem small_excess {b q j z : ℕ} (ql : 13 ≤ q) (cp : b.Coprime q)
    (pr : q.Prime) (de : total b < 2*b)
    (eq : total (b*q^(j+2)) = 2*(b*q^(j+2))+z) : 10*z ≤ 3*(b*q^(j+2)) := by
  have est := join_le (show 1*total b ≤ 2*b by omega) (crude (ratio_one ql (j+2)))
  unfold total at eq est
  rw [(cp.pow_right _).sum_divisors_mul,geom_eq pr] at eq
  omega

private theorem emit {n z : ℕ} {E : ℤ} (w : Reach n z) (small : 10*z ≤ 3*n)
    (pos : 0 < n) (cast : (z:ℤ) = E) :
    ∃ T ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ T, (d : ℤ)) = E := by
  obtain ⟨T,sub,e⟩ := w
  refine ⟨T,?_,by rw [← Nat.cast_sum,e,cast]⟩
  intro d mem
  have le : d ≤ ∑ x ∈ T, x := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) mem
  exact Finset.mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mem_divisors (sub mem), by omega⟩,
    by omega⟩

end OMA.RepeatedLarge

open OMA.RepeatedLarge ArithmeticFunction in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro b q j ht hf hv he hb pr _ cp top n sz odd ab _ th many E P D _ _ _ de _ val _ _ _ _ _ _
  have bp : 0 < b := by omega
  have ql := large (j := j) pr top bp many
  have three : 3 ∣ b := by
    have h3 : Nat.Prime 3 := by decide
    rcases h3.dvd_mul.mp th with d | d
    · exact d
    · exact absurd ((Nat.prime_dvd_prime_iff_eq h3 pr).mp (h3.dvd_of_dvd_pow d)) (by omega)
  have low : ∀ p ∈ b.primeFactors, p ≠ 3 → 13 ≤ p := by
    intro p m h3
    obtain ⟨pp,d,_⟩ := Nat.mem_primeFactors.mp m
    by_contra! sm
    have smallPrimes : ∀ p ∈ List.range 13, p.Prime → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by decide
    rcases smallPrimes p (List.mem_range.mpr sm) pp with rfl | rfl | rfl | rfl | rfl
    · have bad : 2 ∣ n := d.trans (dvd_mul_right ..)
      exact Nat.not_even_iff_odd.mpr odd (even_iff_two_dvd.mpr bad)
    · exact h3 rfl
    · exact hf d
    · exact hv d
    · exact he d
  have psum : (total b : ℤ) = P+b := by
    rw [total,Nat.sum_divisors_eq_sum_properDivisors_add_self,Nat.cast_add,Nat.cast_sum]
  obtain ⟨defb,v⟩ := quotient psum (show D = b-P by rfl) de val
  obtain ⟨k,a,s,T,init⟩ := build (j := j) pr ql defb v cp bp three ht low top
  have abundant : 2*n < total n := by
    change n < ∑ x ∈ n.properDivisors, x at ab
    rw [total,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  let z := total n - 2*n
  have eq : total n = 2*n+z := by dsimp [z]; omega
  have small := small_excess (j := j) ql cp pr defb eq
  have reach := starts T init sz abundant eq small
  apply emit reach small (Nat.mul_pos bp (pow_pos pr.pos _))
  change (z:ℤ) = (sigma 1 n : ℤ) - 2*n
  rw [sigma_one_apply]
  change (z:ℤ) = (total n : ℤ)-2*n
  omega
