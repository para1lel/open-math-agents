import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1
-- Credit: @para1lel
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3, 2, true), (7, 1, false), (17, 1, false)] 29 7 (10 ^ 21)

/-
Let n=1071·dmpqrst·k, where d through t are the seven increasing primes.
Since 3 occurs with exponent two, the ratio σ to number for the initial
three prime powers is at most 1547/864. This bounds d,m,p by 66,82,119.
Use two Bézout congruences and the ratio bound for the remaining prime
powers to exclude small gaps in the subset sums of divisors.

The interval of available sums starts at 117. Build it on 1071·d, extend
through the six other primes, then multiply by k. For the final residue
select divisors not divisible by k, using coprimality of distinct primes.
The upper bound on the excess comes from deficiency of n/t.
-/

namespace OMA.SevenPrimesAfter17
open Finset

private abbrev M : ℕ := 9*7*17
private def first : List ℕ := [29,31,37,41,43,47,53,59,61]
private def second : List ℕ := [31,37,41,43,47,53,59,61,67,71,73,79]
private def third : List ℕ := [37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113]
private def holes : List ℕ := [2,5,6,14,15,23,35,43,44,53,56,65,86]

/-- All sums in the interval from 117 to `n - 117` occur in `A`. -/
def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, 117 ≤ z → z + 117 ≤ n → ∃ T ⊆ A, ∑ x ∈ T, x = z

theorem Covers.mono {A B : Finset ℕ} {n : ℕ} (h : Covers A n) (ab : A ⊆ B) : Covers B n := by
  intro z lo hi
  obtain ⟨T, ht, e⟩ := h z lo hi
  exact ⟨T, ht.trans ab, e⟩

theorem Covers.adjoin {A : Finset ℕ} {n d : ℕ} (h : Covers A n) (hd : d ∉ A)
    (gap : d + 233 ≤ n) : Covers (insert d A) (n + d) := by
  intro z lo hi
  by_cases hz : z + 117 ≤ n
  · exact h.mono (subset_insert d A) z lo hz
  obtain ⟨T, ht, e⟩ := h (z-d) (by omega) (by omega)
  exact ⟨insert d T, insert_subset_insert d ht, by
    rw [sum_insert (fun hmem => hd (ht hmem)), e]; omega⟩

/-- Build an interval with a scaled copy of a second interval. The small
    unscaled summands fill in the gaps between consecutive multiples. -/
theorem Covers.scale {A B : Finset ℕ} {n m p : ℕ} (ha : Covers A n) (hb : Covers B m)
    (hm : 234 ≤ m) (hp : 0 < p) (hw : 117 * p + 234 ≤ n)
    (dis : Disjoint A (B.image (· * p))) :
    Covers (A ∪ B.image (· * p)) (n + (m-117) * p) := by
  intro z lo hi
  by_cases hz : z + 117 ≤ n
  · exact ha.mono subset_union_left z lo hz
  let y := min ((z-117)/p) (m-117)
  have yl : 117 ≤ y := le_min ((Nat.le_div_iff_mul_le hp).mpr (by omega)) (by omega)
  have yu : y ≤ m - 117 := min_le_right _ _
  have ylo : y * p ≤ z - 117 := (Nat.le_div_iff_mul_le hp).mp (min_le_left _ _)
  have yhi : z - y * p + 117 ≤ n := by
    unfold y
    rcases le_total ((z-117)/p) (m-117) with h | h
    · rw [min_eq_left h]
      have := Nat.lt_div_mul_add (a := z-117) hp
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
  | n, d :: L => decide (d + 233 ≤ n) && growth (n+d) L

private theorem extend_list {L : List ℕ} {A : Finset ℕ} {n k : ℕ} (base : Covers A n)
    (nodup : L.Nodup) (dis : ∀ d ∈ L, d ∉ A) (ok : growth n L = true)
    (small : ∀ d ∈ A, d < k) {z : ℕ} (lo : 117 ≤ z) (hi : z + 117 ≤ n + L.sum)
    (lim : z ≤ k+116) : ∃ T ⊆ A ∪ L.toFinset, (∀ d ∈ T, d < k) ∧ ∑ d ∈ T, d = z := by
  induction L generalizing A n with
  | nil =>
    obtain ⟨T,hT,e⟩ := base z lo (by simpa using hi)
    exact ⟨T,hT.trans subset_union_left,fun d hd => small d (hT hd),e⟩
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp nodup
    simp only [growth, Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases h : d < k
    · have step := base.adjoin (dis d (by simp)) ok.1
      have hdis : ∀ a ∈ L, a ∉ insert d A := by
        intro a ha ha'
        rcases mem_insert.mp ha' with rfl | h'
        · exact hd ha
        · exact dis a (List.mem_cons_of_mem _ ha) h'
      have hsm : ∀ a ∈ insert d A, a < k := by
        intro a ha
        rcases mem_insert.mp ha with rfl|h'
        · exact h
        exact small a h'
      simpa using ih step hn hdis ok.2 hsm (by simpa [add_assoc] using hi)
    obtain ⟨T,hT,e⟩ := base z lo (by omega)
    exact ⟨T,hT.trans subset_union_left,fun d hd => small d (hT hd),e⟩

private def seed (d : ℕ) : List ℕ := [1,3,7,9,17,21,51,63,119,153,d,3*d,7*d,9*d]
private def more (d : ℕ) : List ℕ := [357,17*d,21*d,1071,51*d,63*d,119*d,153*d,357*d]
private def special (d m : ℕ) : List ℕ := [1,3,7,9,17,21,51,63,153,d,3*d,7*d,9*d,m]

private theorem interval {L : List ℕ} {n : ℕ} (hn : L.Nodup)
    (ok : (mask L >>> 117) % 2^(n-233) = 2^(n-233)-1) : Covers L.toFinset n := by
  intro z lo hi
  have h := congrArg (fun a => Nat.testBit a (z-117)) ok
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight,
    Nat.add_sub_of_le lo, show z-117 < n-233 by omega, decide_true, Bool.true_and] at h
  exact witness hn h

private theorem prefix_cover {d : ℕ} (hd : d ∈ first ++ second) :
    Covers (M*d).properDivisors (800*d) := by
  have tab : ∀ i ∈ first ++ second,
      (seed i).Nodup ∧ (mask (seed i) >>> 117) % 2^((seed i).sum-233) = 2^((seed i).sum-233)-1 ∧
      (more i).Nodup ∧ (∀ v ∈ more i, v ∉ seed i) ∧ growth (seed i).sum (more i) = true ∧
      800*i ≤ (seed i).sum + (more i).sum ∧
      ∀ v ∈ seed i ++ more i, v ∣ M*i ∧ v < M*i := by decide +kernel
  obtain ⟨hn,mask_ok,nd,dis,gr,lb,dvs⟩ := tab d hd
  intro z lo hi
  have small : ∀ v ∈ (seed d).toFinset, v < M*d := fun v hv =>
    (dvs v (List.mem_append_left _ (List.mem_toFinset.mp hv))).2
  have hd0 : 0 < d := (by decide : ∀ i ∈ first ++ second, 0 < i) d hd
  obtain ⟨T,hT,_,eT⟩ := extend_list (interval hn mask_ok) nd
    (by simpa only [List.mem_toFinset] using dis) gr small lo (hi.trans lb) (by unfold M; omega)
  refine ⟨T,?_,eT⟩
  intro v hv
  exact Nat.mem_properDivisors.mpr (dvs v (by simpa only [List.mem_append,List.mem_toFinset,mem_union] using hT hv))

private theorem tiny {n d z : ℕ} (hd : d ∈ first) (dv : M*d ∣ n) (np : 0 < n)
    (hu : z < 117) (miss : z ∉ holes) : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = z := by
  have tab : ∀ i ∈ first, (seed i).Nodup ∧ (∀ v ∈ seed i, v ∣ M*i ∧ v < M*i) ∧
      ∀ x ∈ List.range 117, x ∉ holes → (mask (seed i)).testBit x = true := by decide +kernel
  obtain ⟨hn,ds,bits⟩ := tab d hd
  obtain ⟨T,hT,e⟩ := witness hn (bits z (List.mem_range.mpr hu) miss)
  refine ⟨T,?_,e⟩
  intro v hv
  obtain ⟨div,lt⟩ := ds v (List.mem_toFinset.mp (hT hv))
  exact Nat.mem_properDivisors.mpr ⟨div.trans dv,lt.trans_le (Nat.le_of_dvd np dv)⟩

private theorem special_cover {d m a w : ℕ} (hd : d ∈ first) (hm : m ∈ second) (dm : d < m)
    (dv : M*d*m ∣ a) (ap : 0 < a) (lo : 117 ≤ w) (hi : w ≤ 235) :
    ∃ T ⊆ a.properDivisors, (∀ v ∈ T, ¬ 119 ∣ v) ∧ ∑ v ∈ T, v = w := by
  have tab : ∀ i ∈ first, ∀ j ∈ second, i < j → (special i j).Nodup ∧
      (mask (special i j) >>> 117) % 2^119 = 2^119-1 ∧
      ∀ v ∈ special i j, v ∣ M*i*j ∧ v < M*i*j ∧ ¬ 119 ∣ v := by decide +kernel
  obtain ⟨hn,bits,ds⟩ := tab d hd m hm dm
  obtain ⟨T,hT,e⟩ := interval (n := 352) hn bits w lo (by omega)
  refine ⟨T,?_,fun v hv => (ds v (List.mem_toFinset.mp (hT hv))).2.2,e⟩
  intro v hv
  obtain ⟨div,lt,_⟩ := ds v (List.mem_toFinset.mp (hT hv))
  exact Nat.mem_properDivisors.mpr ⟨div.trans dv,lt.trans_le (Nat.le_of_dvd ap dv)⟩

private theorem scaled_disjoint {A B : Finset ℕ} {a p : ℕ}
    (ha : ∀ x ∈ A, x ∣ a) (hp : p.Prime) (hc : a.Coprime p) :
    Disjoint A (B.image (· * p)) := by
  refine Finset.disjoint_left.mpr ?_
  intro d hd hm
  obtain ⟨x, _, rfl⟩ := mem_image.mp hm
  exact hp.coprime_iff_not_dvd.mp hc.symm ((dvd_mul_left _ _).trans (ha _ hd))

private theorem extend_prime {a v p : ℕ} (h : Covers a.properDivisors v) (hp : p.Prime)
    (hc : a.Coprime p) (hsize : 117*p + 234 ≤ v) : Covers (a*p).properDivisors (v*p) := by
  have dvd : ∀ d ∈ a.properDivisors, d ∣ a := fun _ x => (Nat.mem_properDivisors.mp x).1
  have h' := h.scale h (by omega) hp.pos hsize (scaled_disjoint dvd hp hc)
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

private theorem small_coprime {a p : ℕ} (hp : p.Prime) (hl : 29 ≤ p) (ha : 0 < a) (hh : a < 29) :
    a.Coprime p := by
  exact (hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd ha d; omega)).symm

private theorem coprime_base {p : ℕ} (hp : p.Prime) (hl : 29 ≤ p) : M.Coprime p := by
  change Nat.Coprime (9*7*17) p
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact small_coprime hp hl (by decide) (by decide)

private theorem avoid_div {k x y n : ℕ} (hc : x.Coprime y)
    (dx : k ∣ n*x) (dy : k ∣ n*y) : k ∣ n := by
  have := Nat.dvd_gcd dx dy
  rwa [Nat.gcd_mul_left,hc.gcd_eq_one,mul_one] at this

private theorem residue {d m p q k w a : ℕ}
    (hd : d ∈ first) (hm : m ∈ second) (dl : 29 ≤ d) (dm : d < m) (mp : m < p) (pq : p < q)
    (dd : d.Prime) (pm : m.Prime) (pp : p.Prime) (hq : q.Prime) (qu : q ≤ 2302) (pu : p < 120)
    (dv : M*d*m*p*q ∣ a) (ap : 0 < a) (ku : k ≤ 6392000) (kl : 17 < k)
    (kc : Nat.Coprime 3 k) (lo : 117 ≤ w) (hi : w ≤ k+116) :
    ∃ T ⊆ a.properDivisors, (∀ x ∈ T, ¬ k ∣ x) ∧ ∑ x ∈ T, x = w := by
  have use_block : ∀ {b n : ℕ}, b ∣ a → ¬ k ∣ b → Covers b.properDivisors n → w+117 ≤ n →
      ∃ T ⊆ a.properDivisors, (∀ x ∈ T, ¬ k ∣ x) ∧ ∑ x ∈ T, x = w := by
    intro b n bd skip cov hu
    obtain ⟨T,hT,e⟩ := cov w lo hu
    refine ⟨T,?_,fun x hx kx => skip (kx.trans (Nat.mem_properDivisors.mp (hT hx)).1),e⟩
    intro x hx
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp (hT hx)
    exact Nat.mem_properDivisors.mpr ⟨dv.trans bd,lt.trans_le (Nat.le_of_dvd ap bd)⟩
  have dm_dv : M*d*m ∣ a := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right ..) _) dv
  have pref := prefix_cover (List.mem_append_left second hd)
  have hdm := (Nat.coprime_primes dd pm).mpr dm.ne
  by_cases h : k ∣ M*d
  · have bound : k ∣ 119*d := by
      have z : k ∣ 3^2*(119*d) := by rw [show 3^2*(119*d) = M*d by unfold M; ring]; exact h
      exact (kc.symm.pow_right 2).dvd_of_dvd_mul_left z
    have ds : d ≤ 61 := (by decide : ∀ i ∈ first, i ≤ 61) d hd
    have := Nat.le_of_dvd (by omega : 0 < 119*d) bound
    by_cases h' : k ∣ M*m
    · have mk := avoid_div hdm h h'
      have k119 : k ∣ 119 := (kc.symm.pow_right 2).dvd_of_dvd_mul_left mk
      have eq := (by decide +kernel : ∀ i ∈ List.range 120, 17 < i → i ∣ 119 → i = 119) k
        (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) k119))) kl k119
      subst k
      exact special_cover hd hm dm dm_dv ap lo hi
    exact use_block (dvd_trans (mul_dvd_mul_right (dvd_mul_right ..) _) dm_dv) h'
      (prefix_cover (List.mem_append_right first hm)) (by omega)
  have add_two : ∀ x y : ℕ, x.Prime → y.Prime → d < x → x < y → x < 120 → y ≤ 2302 →
      M*d*x*y ∣ a → ¬ k ∣ M*d*x*y →
      ∃ T ⊆ a.properDivisors, (∀ v ∈ T, ¬ k ∣ v) ∧ ∑ v ∈ T, v = w := by
    intro x y hx hy dx xy xu yu da skip
    have init := extend_prime pref hx ((coprime_base hx (by omega)).mul_left
      ((Nat.coprime_primes dd hx).mpr dx.ne)) (by omega)
    have low := Nat.mul_le_mul (show 23200 ≤ 800*d by omega) (show 31 ≤ x by
      have := (by decide : ∀ i ∈ second, 31 ≤ i) m hm
      by_cases h : x = 30
      · subst x; exact absurd hx (by decide)
      omega)
    have cover := extend_prime init hy (((coprime_base hy (by omega)).mul_left
      ((Nat.coprime_primes dd hy).mpr (by omega))).mul_left
      ((Nat.coprime_primes hx hy).mpr xy.ne)) (by omega)
    have := Nat.mul_le_mul low (show 31 ≤ y by omega)
    exact use_block da skip cover (by omega)
  have da₁ : M*d*m*p ∣ a := dvd_trans (dvd_mul_right ..) dv
  have da₂ : M*d*m*q ∣ a := dvd_trans (mul_dvd_mul_right (dvd_mul_right ..) q) dv
  have da₃ : M*d*p*q ∣ a := dvd_trans (mul_dvd_mul_right (mul_dvd_mul_right (dvd_mul_right ..) p) q) dv
  by_cases h₁ : k ∣ M*d*m*p
  · by_cases h₂ : k ∣ M*d*m*q
    · have early := avoid_div ((Nat.coprime_primes pp hq).mpr pq.ne) h₁ h₂
      refine add_two p q pp hq (by omega) pq pu qu da₃ ?_
      intro third
      rw [mul_assoc (M*d) p q] at third
      exact h (avoid_div (((Nat.coprime_primes pm pp).mpr mp.ne).mul_right
        ((Nat.coprime_primes pm hq).mpr (by omega))) early third)
    exact add_two m q pm hq dm (by omega) (by omega) qu da₂ h₂
  exact add_two m p pm pp dm mp (by omega) (by omega) da₁ h₁

private theorem lift_blocks {k a b z : ℕ}
    (kp : 0 < k) (ku : k ≤ 6392000) (bl : 100000000 ≤ b)
    (block : Covers a.properDivisors (b*17+117))
    (res : ∀ w : ℕ, 17 < k → 117 ≤ w → w ≤ k+116 →
      ∃ T ⊆ a.properDivisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ d ∈ T, d = w)
    (lo : 117 ≤ z) (hi : z ≤ b*k) : ∃ T ⊆ (a*k).properDivisors, ∑ d ∈ T, d = z := by
  have sub : a.properDivisors ⊆ (a*k).properDivisors := by
    intro x hx
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hx
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dv _,lt.trans_le (Nat.le_mul_of_pos_right _ kp)⟩
  by_cases h : z ≤ b*17
  · exact (block.mono sub) z lo (by omega)
  have kl : 17 < k := by
    by_contra! h'
    have := hi.trans (Nat.mul_le_mul_left b h')
    omega
  let w := 117+(z-117)%k
  let y := (z-117)/k
  have eq : w + y*k = z := by
    unfold w y
    rw [mul_comm _ k, add_assoc, Nat.mod_add_div, Nat.add_sub_of_le lo]
  have wu : w < 117+k := Nat.add_lt_add_left (Nat.mod_lt _ kp) _
  obtain ⟨T,hT,avoid,eT⟩ := res w kl (Nat.le_add_right ..) (by omega)
  have yl : 117 ≤ y := by
    by_contra! h'
    have := Nat.mul_le_mul_right k (show y ≤ 116 by omega)
    omega
  have yh : y ≤ b := Nat.le_of_mul_le_mul_right (by omega : y*k ≤ b*k) kp
  obtain ⟨U,hU,eU⟩ := block y yl (by omega)
  have dis : Disjoint T (U.image (· * k)) := by
    refine Finset.disjoint_left.mpr ?_
    intro d hd hm
    obtain ⟨x,_,rfl⟩ := mem_image.mp hm
    exact avoid _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * k), union_subset ?_ ?_, ?_⟩
  · exact hT.trans sub
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp (hU hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dvd k, Nat.mul_lt_mul_of_pos_right lt kp⟩
  rw [sum_union dis, sum_image, eT]
  · rw [← sum_mul,eU,eq]
  exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right kp e

private theorem blocks {d m p q r s t : ℕ} (hd : d ∈ first) (dd : d.Prime) (dl : 29 ≤ d) (dm : d < m)
    (hm : m.Prime) (ml : 31 ≤ m)
    (mp : m < p) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hl : 31 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (st : s < t) (tl : 53 ≤ t) (mu : m < 83) (pu : p < 120) (qu : q ≤ 2302)
    (ru : r ≤ 8814) (su : s ≤ 126200) (tu : t ≤ 339000000) :
    Covers (M*d*m*p*q*r*s*t).properDivisors (2*M*d*m*p*q*r*s*17+117) := by
  have mpos := hm.pos
  have pl := hp.pos
  have ql := hq.pos
  have rl := hr.pos
  have sl := hs.pos
  have base := extend_prime (prefix_cover (List.mem_append_left second hd)) hm
    ((coprime_base hm (by omega)).mul_left ((Nat.coprime_primes dd hm).mpr dm.ne)) (by omega)
  have lowm := Nat.mul_le_mul (show 23200 ≤ 800*d by omega) ml
  have cop : ∀ w : ℕ, w.Prime → m < w → (M*d*m).Coprime w := fun w hw mw =>
    ((coprime_base hw (by omega)).mul_left
      ((Nat.coprime_primes dd hw).mpr (by omega))).mul_left ((Nat.coprime_primes hm hw).mpr mw.ne)
  have h1 := extend_prime base hp (cop p hp mp) (by omega)
  have h1low := Nat.mul_le_mul lowm hl
  have h2 := extend_prime h1 hq ((cop q hq (by omega)).mul_left
    ((Nat.coprime_primes hp hq).mpr pq.ne)) (by omega)
  have l2 := Nat.mul_le_mul h1low (by omega : 32 ≤ q)
  have h3 := extend_prime h2 hr (((cop r hr (by omega)).mul_left
    ((Nat.coprime_primes hp hr).mpr (by omega))).mul_left
    ((Nat.coprime_primes hq hr).mpr qr.ne)) (by omega)
  have l3 := Nat.mul_le_mul l2 (by omega : 31 ≤ r)
  have h4 := extend_prime h3 hs ((((cop s hs (by omega)).mul_left
    ((Nat.coprime_primes hp hs).mpr (by omega))).mul_left
    ((Nat.coprime_primes hq hs).mpr (by omega))).mul_left
    ((Nat.coprime_primes hr hs).mpr rs.ne)) (by omega)
  have l4 := Nat.mul_le_mul l3 (by omega : 31 ≤ s)
  have h5 := extend_prime h4 ht (((((cop t ht (by omega)).mul_left
    ((Nat.coprime_primes hp ht).mpr (by omega))).mul_left
    ((Nat.coprime_primes hq ht).mpr (by omega))).mul_left
    ((Nat.coprime_primes hr ht).mpr (by omega))).mul_left
    ((Nat.coprime_primes hs ht).mpr st.ne)) (by omega)
  have big : 2*M*17+117 ≤ 800*t := by change 2*1071*17+117 ≤ _; omega
  have dp := dd.pos
  have low : 0 < d*m*p*q*r*s := by positivity
  intro z lo hi
  refine h5 z lo (hi.trans ?_)
  calc
    2*M*d*m*p*q*r*s*17+117 ≤ (2*M*17+117)*(d*m*p*q*r*s) := by nlinarith only [low]
    _ ≤ (800*t)*(d*m*p*q*r*s) := Nat.mul_le_mul_right _ big
    _ = 800*d*m*p*q*r*s*t := by ring

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => geom p i + p^(i+1)



private def factor (m p d e f u v a : ℕ) := 7^e*17^f*d^u*m^v*p^a
private def core (m p d e f u v a : ℕ) := 3^2*7^(e+1)*17^(f+1)*d^(u+1)*m^(v+1)*p^(a+1)
private def sigma (m p d e f u v a : ℕ) :=
  geom 3 2*geom 7 (e+1)*geom 17 (f+1)*geom d (u+1)*geom m (v+1)*geom p (a+1)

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

private def clearTail (q n s x y : ℕ) : Bool :=
  decide (x ≤ q^3) || (List.range (min 8814 (3*n/(n-s))-q)).all fun i =>
    let r := i+(q+1)
    decide (¬ r ∣ x) || decide (x < r^3) || decide (¬ Nat.Coprime 223092870 r) ||
    decide (¬ r^2 ∣ x ∧ ¬ r+1 ∣ y)

private def reject (q n s z : ℕ) : Bool :=
  decide (n ≤ s) || rule n s z fun bound w g =>
    (List.range bound).all fun i =>
      let x := ((i+1)*s-w)/g
      clearTail q n s x ((n*x+z)/s)

private def checkGap (p n s z : ℕ) : Bool :=
  rule n s z fun _ _ _ =>
    (List.range (min 2302 (4*n/(n-s))-p)).all fun i =>
      let q := i+(p+1)
      decide (¬ Nat.Coprime 223092870 q) || (List.range 5).all fun j =>
        decide (2*10^21 ≤ n*q^(j+1)*q^3) || reject q (n*q^(j+1)) (s*geom q (j+1)) z

private def certified (m p d e f u v a : ℕ) : Bool :=
  let s := sigma m p d e f u v a
  let n := 2*core m p d e f u v a
  decide (n ≤ s) ||
    (decide (117 ≤ n.gcd s) || (decide (9 ∣ n.gcd s) ||
      (decide (2 ∣ s) && [2,6,14,44,56,86].all (checkGap p n s))))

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

private def checkPrime (d m p : ℕ) : Bool :=
  decide (¬ m < p) ||
    scan (min 6392000 ((10^21-1)/(M*d*m*p^5))) p 5 fun c a =>
    scan c m 5 fun c v =>
    scan c d 5 fun c u =>
    scan c 17 6 fun c f =>
    scan c 7 9 fun _ e => certified m p d e f u v a

set_option maxRecDepth 4096 in
private theorem table : (first.all fun d => second.all fun m =>
    decide (¬ d < m) || third.all (checkPrime d m)) = true := by
  decide +kernel

private theorem wheel {p : ℕ} (hp : p.Prime) (pl : 29 ≤ p) : Nat.Coprime 223092870 p := by
  change Nat.Coprime (2*3*5*7*11*13*17*19*23) p
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact small_coprime hp pl (by decide) (by decide)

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
    (hl : 31 ≤ q) (qr : q < r) (hr : r.Prime) (ru : r ≤ 8814) (rat : Ratio r 3 x y)
    (rd : r ∣ x) (rx : r^3 ≤ x) (rd' : r^2 ∣ x ∨ r+1 ∣ y) : False := by
  have xl := (Nat.pow_lt_pow_left qr (by decide : 3 ≠ 0)).trans_le rx
  have xp : 0 < x := by omega
  simp only [reject,Bool.or_eq_true, decide_eq_true_eq] at cert
  obtain ⟨B,w,g,h,hp,hu,et,rows⟩ := rule_sound (cert.resolve_left (not_le.mpr de))
    (hs.trans de) hs xp sz he
  have row := List.all_eq_true.mp rows (h-1) (List.mem_range.mpr (by omega))
  have ey : (n*x+z)/s = y := by rw [← he,Nat.mul_div_cancel_left _ hs]
  simp only [Nat.sub_add_cancel hp, et, ey, clearTail, Bool.or_eq_true, decide_eq_true_eq] at row
  have lim := le_min ru (rat.bound he de xp)
  have test := List.all_eq_true.mp (row.resolve_left (not_le.mpr xl)) (r-(q+1))
    (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel qr, Bool.or_eq_true, decide_eq_true_eq] at test
  obtain ⟨h₁,h₂⟩ := test.resolve_left (fun c => c.elim (fun h => h.elim
    (fun hd => hd rd) (not_lt_of_ge rx)) (fun h => h (wheel hr (by omega))))
  exact rd'.elim h₁ h₂

private theorem checkGap_sound {n s p q r j x y z : ℕ} (cert : checkGap p n s z = true)
    (hs : 0 < s) (de : s < n) (sz : n*q^(j+1)*x < 2*10^21)
    (he : s*geom q (j+1)*y = n*q^(j+1)*x+z)
    (deq : s*geom q (j+1) < n*q^(j+1)) (pl : 31 ≤ p) (pq : p < q) (qr : q < r)
    (hq : q.Prime) (hr : r.Prime) (qu : q ≤ 2302) (ru : r ≤ 8814) (ju : j < 5)
    (rat : Ratio r 3 x y) (ratq : Ratio q 3 x y)
    (rd : r ∣ x) (rx : r^3 ≤ x) (rd' : r^2 ∣ x ∨ r+1 ∣ y) : False := by
  have xp := (pow_pos hr.pos 3).trans_le rx
  have hx := Nat.mul_pos (pow_pos hq.pos (j+1)) xp
  have full := (ratio_one (le_refl q) (j+1)).mul ratq
  have size := sz
  have eq := he
  rw [mul_assoc] at size
  rw [mul_assoc, mul_assoc n] at eq
  unfold checkGap at cert
  obtain ⟨_,_,_,_,_,_,_,rows⟩ := rule_sound cert (hs.trans de) hs hx size eq
  have lim : q ≤ min 2302 (4*n/(n-s)) := le_min qu (full.bound eq de hx)
  have row := List.all_eq_true.mp rows (q-(p+1)) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel pq, Bool.or_eq_true, decide_eq_true_eq] at row
  have test := List.all_eq_true.mp (row.resolve_left (not_not.mpr (wheel hq (by omega))))
    j (List.mem_range.mpr ju)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at test
  have low := (Nat.mul_le_mul_left (n*q^(j+1)) ((Nat.pow_le_pow_left qr.le 3).trans rx)).trans_lt sz
  have hg := Nat.mul_pos hs ((pow_pos hq.pos (j+1)).trans_le (ratio_one (le_refl q) (j+1)).1)
  exact reject_sound (test.resolve_left (not_le.mpr low)) hg deq sz he (by omega) qr hr ru rat rd rx rd'

private theorem mul_bound {d b y x a c v u : ℕ} (h : d*y ≤ b*x) (h' : a*v ≤ c*u) :
    d*a*(y*v) ≤ b*c*(x*u) := by
  rw [mul_mul_mul_comm d a y v, mul_mul_mul_comm b c x u]
  exact Nat.mul_le_mul h h'

private theorem restrict_first {m p d e f u v a q j x y z : ℕ} (dl : 29 ≤ d) (dm : d < m)
    (ml : 31 ≤ m) (mp : m < p) (pq : p < q) (xp : 0 < x)
    (eq : sigma m p d e f u v a * geom q (j+1)*y = 2*(core m p d e f u v a * q^(j+1) * x)+z)
    (rat : ∀ i ≤ p, Ratio i 3 x y) : d < 67 ∧ m < 83 ∧ p < 120 := by
  have h3 : 9*geom 3 2 ≤ 13*3^2 := by decide
  have h7 : 6*geom 7 (e+1) ≤ 7*7^(e+1) := by
    have := (ratio_one (le_refl 7) (e+1)).2; omega
  have h17 : 16*geom 17 (f+1) ≤ 17*17^(f+1) := by
    have := (ratio_one (le_refl 17) (f+1)).2; omega
  have hd : 28*geom d (u+1) ≤ 29*d^(u+1) := by
    have := (ratio_one dl (u+1)).2; omega
  have hm : 30*geom m (v+1) ≤ 31*m^(v+1) := by
    have := (ratio_one ml (v+1)).2; omega
  have pre := mul_bound (mul_bound h3 h7) h17
  have pos : 0 < 3^2*7^(e+1)*17^(f+1)*d^(u+1)*m^(v+1)*p^(a+1)*q^(j+1)*x := by
    have dp : 0 < d := by omega
    have mp' : 0 < m := by omega
    have pp : 0 < p := by omega
    have qp : 0 < q := by omega
    positivity
  unfold sigma core at eq
  simp only [mul_assoc] at pos eq
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    have tail := ((((ratio_one h (u+1)).mul (ratio_one (by omega : 67 ≤ m) (v+1))).mul
      (ratio_one (by omega : 67 ≤ p) (a+1))).mul (ratio_one (by omega : 67 ≤ q) (j+1))).mul
      (rat 67 (by omega))
    have post : 60*(geom d (u+1)*geom m (v+1)*geom p (a+1)*geom q (j+1)*y) ≤
        67*(d^(u+1)*m^(v+1)*p^(a+1)*q^(j+1)*x) := by have := tail.2; omega
    have bad := mul_bound pre post
    simp only [mul_assoc] at bad
    omega
  · by_contra! h
    have tail := (((ratio_one h (v+1)).mul (ratio_one (by omega : 83 ≤ p) (a+1))).mul
      (ratio_one (by omega : 83 ≤ q) (j+1))).mul (rat 83 (by omega))
    have post : 77*(geom m (v+1)*geom p (a+1)*geom q (j+1)*y) ≤
        83*(m^(v+1)*p^(a+1)*q^(j+1)*x) := by have := tail.2; omega
    have bad := mul_bound (mul_bound pre hd) post
    simp only [mul_assoc] at bad
    omega
  · by_contra! h
    have tail := ((ratio_one h (a+1)).mul (ratio_one (by omega : 120 ≤ q) (j+1))).mul
      (rat 120 (by omega))
    have post : 115*(geom p (a+1)*geom q (j+1)*y) ≤
        120*(p^(a+1)*q^(j+1)*x) := by have := tail.2; omega
    have bad := mul_bound (mul_bound (mul_bound pre hd) hm) post
    simp only [mul_assoc] at bad
    omega

private theorem gaps {m p d e f u v a x y z q r j : ℕ} (hd : d ∈ first) (hm : m ∈ second)
    (hp : p ∈ third) (dl : 29 ≤ d) (dm : d < m) (ml : 31 ≤ m)
    (mp : m < p) (pl : 31 ≤ p) (zp : 0 < z)
    (budget : factor m p d e f u v a * (M*d*m*p^5) < 10^21)
    (ku : factor m p d e f u v a ≤ 6392000) (size : core m p d e f u v a * q^(j+1) * x < 10^21)
    (defic : sigma m p d e f u v a < 2*core m p d e f u v a)
    (eq : sigma m p d e f u v a * geom q (j+1)*y = 2*(core m p d e f u v a * q^(j+1) * x)+z)
    (deq : sigma m p d e f u v a * geom q (j+1) < 2*(core m p d e f u v a * q^(j+1)))
    (pq : p < q) (qr : q < r) (hq : q.Prime) (hr : r.Prime)
    (qu : q ≤ 2302) (ru : r ≤ 8814) (ju : j < 5)
    (rat : Ratio r 3 x y) (ratq : Ratio q 3 x y)
    (rd : r ∣ x) (rx : r^3 ≤ x) (rd' : r^2 ∣ x ∨ r+1 ∣ y) :
    z ∉ holes := by
  have kp : 0 < p := by omega
  have mp0 : 0 < m := by omega
  have dp : 0 < d := by omega
  have fac : 0 < factor m p d e f u v a := by unfold factor; positivity
  have eu : e < 9 := by
    by_contra! h
    have dv : 7^9 ∣ factor m p d e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 7 h) _) _) _) _)
    exact absurd ((Nat.le_of_dvd fac dv).trans ku) (by decide)
  have fu : f < 6 := by
    by_contra! h
    have dv : 17^6 ∣ factor m p d e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 17 h) _) _) _) _)
    exact absurd ((Nat.le_of_dvd fac dv).trans ku) (by decide)
  have uu : u < 5 := by
    by_contra! h
    have dv : d^5 ∣ factor m p d e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow d h) _) _) _)
    exact absurd ((Nat.pow_le_pow_left dl 5).trans ((Nat.le_of_dvd fac dv).trans ku)) (by decide)
  have vu : v < 5 := by
    by_contra! h
    have dv : m^5 ∣ factor m p d e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow m h) _) _)
    exact absurd ((Nat.pow_le_pow_left (by omega : 31 ≤ m) 5).trans ((Nat.le_of_dvd fac dv).trans ku)) (by decide)
  have au : a < 5 := by
    by_contra! h
    have dv : p^5 ∣ factor m p d e f u v a :=
      (dvd_mul_of_dvd_right (pow_dvd_pow p h) _)
    exact absurd ((Nat.pow_le_pow_left pl 5).trans ((Nat.le_of_dvd fac dv).trans ku)) (by decide)
  have row := List.all_eq_true.mp (List.all_eq_true.mp table d hd) m hm
  simp only [Bool.or_eq_true,decide_eq_true_eq] at row
  have tab := List.all_eq_true.mp (row.resolve_left (not_not.mpr dm)) p hp
  simp only [checkPrime,Bool.or_eq_true,decide_eq_true_eq] at tab
  have scanned := tab.resolve_left (not_not.mpr mp)
  have rem : factor m p d e f u v a ≤ (10^21-1)/(M*d*m*p^5) := by
    apply (Nat.le_div_iff_mul_le (by unfold M; positivity : 0 < M*d*m*p^5)).mpr
    omega
  have rem := le_min ku rem
  unfold factor at rem
  obtain ⟨t1,h1⟩ := scan_sound scanned kp au (by positivity) rem
  obtain ⟨t2,h2⟩ := scan_sound t1 mp0 vu (by positivity) h1
  obtain ⟨t3,h3⟩ := scan_sound t2 dp uu (by positivity) h2
  obtain ⟨t4,h4⟩ := scan_sound t3 (by decide) fu (by positivity) h3
  obtain ⟨cert,_⟩ := scan_sound t4 (by decide) eu Nat.one_pos (by simpa using h4 : 1 * 7^e ≤ _)
  simp only [certified, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at cert
  have checks := cert.resolve_left (not_le.mpr defic)
  have hn : 0 < 2 * core m p d e f u v a := by unfold core; positivity
  have hs : 0 < sigma m p d e f u v a := by
    have pos : ∀ r i, 0 < geom r i := by
      intro r i
      induction i with
      | zero => exact Nat.one_pos
      | succ i ih => exact Nat.add_pos_left ih _
    unfold sigma
    repeat' first | apply Nat.mul_pos | exact pos ..
  rw [← mul_assoc 2, ← mul_assoc 2] at eq
  rw [← mul_assoc 2] at deq
  have sz : 2*core m p d e f u v a*q^(j+1)*x < 2*10^21 := by
    rw [mul_assoc 2, mul_assoc 2]; omega
  intro hz
  have prop : ∀ i ∈ holes, i < 117 ∧ ¬ 9 ∣ i ∧ (2 ∣ i → i ∈ [2,6,14,44,56,86]) := by decide
  obtain ⟨small,odd,exceptions⟩ := prop z hz
  have dv := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (Nat.gcd_dvd_right (2*core m p d e f u v a) (sigma m p d e f u v a)) (geom q (j+1))) y
  rw [eq] at dv
  have add := (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (Nat.gcd_dvd_left (2*core m p d e f u v a) (sigma m p d e f u v a)) (q^(j+1))) x)).mp dv
  rcases checks with cg|cg|checks
  · exact (not_le.mpr small) (cg.trans (Nat.le_of_dvd zp add))
  · exact odd (cg.trans add)
  have even := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left checks.1 (geom q (j+1))) y
  rw [eq] at even
  have hz := exceptions ((Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) x)).mp even)
  exact checkGap_sound (List.all_eq_true.mp checks.2 z hz) hs defic sz eq deq (by omega) pq qr hq hr qu ru ju
    rat ratq rd rx rd'

private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem core_sum {d m p : ℕ} (dd : d.Prime) (dl : 29 ≤ d) (dm : d < m)
    (hm : m.Prime) (pp : p.Prime) (mp : m < p) (e f u v a : ℕ) :
    ∑ x ∈ (core m p d e f u v a).divisors, x = sigma m p d e f u v a := by
  unfold core sigma
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^2*7^(e+1)*17^(f+1)*d^(u+1)*m^(v+1)) (p^(a+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals first | exact (Nat.coprime_primes hm pp).mpr mp.ne
                    | exact (Nat.coprime_primes dd pp).mpr (by omega)
                    | exact small_coprime pp (by omega) (by decide) (by decide))]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^2*7^(e+1)*17^(f+1)*d^(u+1)) (m^(v+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals first | exact (Nat.coprime_primes dd hm).mpr dm.ne
                    | exact small_coprime hm (by omega) (by decide) (by decide))]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^2*7^(e+1)*17^(f+1)) (d^(u+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals exact small_coprime dd dl (by decide) (by decide))]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^2*7^(e+1)) (17^(f+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^2) (7^(e+1)) from by
    simp only [Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [geom_eq (by decide : Nat.Prime 3), geom_eq (by decide : Nat.Prime 7),
    geom_eq (by decide : Nat.Prime 17), geom_eq dd,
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


private theorem not_weird {m d e f u v a p q r s t j l b c : ℕ}
    (dl : 29 ≤ d) (dd : d.Prime) (dm : d < m) (hm : m.Prime) (mp : m < p) (pp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) :
    let n := core m p d e f u v a * q^(j+1)*r^(l+1)*s^(b+1)*t^(c+1)
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n sz hw hd
  have dpos := dd.pos
  have mpos := hm.pos
  have pl := pp.pos
  have qp := hq.pos
  have rp := hr.pos
  have sp := hs.pos
  have tp := ht.pos
  have step : ∀ a ∈ [(32,37),(38,41),(42,43),(44,47),(48,53)], ∀ i ∈ List.range 53,
      a.1 ≤ i → Nat.Prime i → a.2 ≤ i := by decide +kernel
  have advance : ∀ a ∈ [(32,37),(38,41),(42,43),(44,47),(48,53)], ∀ i, a.1 ≤ i → Nat.Prime i → a.2 ≤ i := by
    intro a ha i h hp
    by_cases lt : i < 53
    · exact step a ha i (List.mem_range.mpr lt) h hp
    exact le_trans ((by decide : ∀ a ∈ [(32,37),(38,41),(42,43),(44,47),(48,53)], a.2 ≤ 53) a ha) (by omega)
  have ml : 31 ≤ m := by
    by_cases h : m = 30
    · subst m; exact absurd hm (by decide)
    omega
  have hl : 37 ≤ p := advance (32,37) (by simp) p (by omega) pp
  have q41 : 41 ≤ q := advance (38,41) (by simp) q (by omega) hq
  have r43 : 43 ≤ r := advance (42,43) (by simp) r (by omega) hr
  have s47 : 47 ≤ s := advance (44,47) (by simp) s (by omega) hs
  have t53 : 53 ≤ t := advance (48,53) (by simp) t (by omega) ht
  let k := factor m p d e f u v a * q^j*r^l*s^b*t^c
  have kp : 0 < k := by unfold k factor; positivity
  have nk : n = M*d*m*p*q*r*s*t*k := by
    unfold n core M k factor
    rw [pow_succ 7, pow_succ 17, pow_succ d, pow_succ m, pow_succ p, pow_succ q,
      pow_succ r, pow_succ s, pow_succ t]
    ring
  have bound := sz
  rw [nk] at bound
  have base := Nat.mul_le_mul (Nat.mul_le_mul_left M dl) ml
  have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul base hl) q41) r43) s47
  have ku : k ≤ 6392000 := by
    have := (Nat.mul_le_mul_right k (Nat.mul_le_mul low t53)).trans_lt bound
    change 1071*29*31*37*41*43*47*53*k < 10^21 at this
    omega
  have tu : t ≤ 339000000 := by
    have := (Nat.mul_le_mul_right t low).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    change 1071*29*31*37*41*43*47*t < 10^21 at this
    omega
  have qu : q ≤ 2302 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul base hl) (by omega : 2302 ≤ q)) (by omega : 2302 ≤ r))
      (by omega : 2302 ≤ s)) (by omega : 2302 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have ru : r ≤ 8814 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul base hl) q41) (by omega : 8814 ≤ r))
      (by omega : 8814 ≤ s)) (by omega : 8814 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have su : s ≤ 126200 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul base hl) q41) r43) (by omega : 126200 ≤ s))
      (by omega : 126200 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have p5 : M*d*m*p^5 ≤ M*d*m*p*q*r*s*t := by
    rw [show M*d*m*p^5 = M*d*m*p*p*p*p*p by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (le_refl _) pq.le) (by omega)) (by omega)) (by omega)
  have fc : ∀ w : ℕ, w.Prime → p < w → (core m p d e f u v a).Coprime w := by
    intro w hv pv
    have C := (((coprime_base hv (by omega)).mul_left ((Nat.coprime_primes dd hv).mpr (by omega))).mul_left ((Nat.coprime_primes hm hv).mpr (by omega))).mul_left
      ((Nat.coprime_primes pp hv).mpr pv.ne)
    unfold core
    change Nat.Coprime (3^2*7*17*d*m*p) w at C
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)] at C ⊢
    exact C
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have bounded : d ∈ first ∧ m ∈ second ∧ m < 83 ∧ p < 120 ∧ z+1 ∉ holes := by
    let x := r^(l+1)*s^(b+1)*t^(c+1)
    let y := geom r (l+1)*geom s (b+1)*geom t (c+1)
    have split : n = core m p d e f u v a*q^(j+1)*x := by unfold n x; simp only [mul_assoc]
    have qcop := (fc q hq pq).pow_right (j+1)
    have cp : (core m p d e f u v a*q^(j+1)).Coprime x := by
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
    have rx : r^3 ≤ x := by
      rw [show r^3 = r*r*r by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_self_pow (Nat.succ_ne_zero _) r)
        (rs.le.trans (Nat.le_self_pow (Nat.succ_ne_zero _) s)))
        ((by omega : r ≤ t).trans (Nat.le_self_pow (Nat.succ_ne_zero _) t))
    have xp := (one_lt_pow₀ hr.one_lt (by decide : 3 ≠ 0)).trans_le rx
    have l₁ := lt_mul_of_one_lt_right (by unfold core; positivity : 0 < core m p d e f u v a)
      (one_lt_pow₀ hq.one_lt (Nat.succ_ne_zero j))
    have l₂ := lt_mul_of_one_lt_right ((by unfold core; positivity : 0 < core m p d e f u v a).trans l₁) xp
    rw [split] at hd
    have defic := sigma_lt hd (dvd_mul_of_dvd_left (dvd_mul_right ..) _) (l₁.trans l₂)
    have deq := sigma_lt hd (dvd_mul_right ..) l₂
    rw [core_sum dd dl dm hm pp mp] at defic
    rw [qcop.sum_divisors_mul, core_sum dd dl dm hm pp mp, geom_eq hq] at deq
    have dv : factor m p d e f u v a ∣ k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _
    have fk := Nat.le_of_dvd kp dv
    have budget : factor m p d e f u v a * (M*d*m*p^5) < 10^21 := by
      rw [mul_comm]
      exact (Nat.mul_le_mul p5 fk).trans_lt bound
    have ju : j < 5 := by
      by_contra! h
      have d5 : q^5 ∣ k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow q h) _) _) _) _
      exact absurd ((Nat.pow_le_pow_left q41 5).trans ((Nat.le_of_dvd kp d5).trans ku)) (by decide)
    have ratio : ∀ v ≤ r, Ratio v 3 x y := fun v hv =>
      ((ratio_one hv (l+1)).mul (ratio_one (hv.trans rs.le) (b+1))).mul
        (ratio_one (by omega) (c+1))
    have rd : r ∣ x := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self r (Nat.succ_ne_zero l)) _) _
    obtain ⟨du,mu,pu⟩ := restrict_first dl dm ml mp pq (by unfold x; positivity) excess
      (fun i hi => ratio i (by omega))
    have md := (by decide +kernel : ∀ i ∈ List.range 67, 29 ≤ i → Nat.Prime i → i ∈ first) d
      (List.mem_range.mpr du) dl dd
    have mm := (by decide +kernel : ∀ i ∈ List.range 83, 31 ≤ i → Nat.Prime i → i ∈ second) m
      (List.mem_range.mpr mu) ml hm
    have pm := (by decide +kernel : ∀ i ∈ List.range 120, 37 ≤ i → Nat.Prime i → i ∈ third) p
      (List.mem_range.mpr pu) hl pp
    refine ⟨md,mm,mu,pu,?_⟩
    refine gaps md mm pm dl dm ml mp (by omega) (Nat.succ_pos _) budget (fk.trans ku) (split ▸ sz) defic excess deq pq qr hq hr qu ru ju
      (ratio r le_rfl) (ratio q qr.le) rd rx ?_
    by_cases h : l = 0
    · right
      subst l
      have e : geom r (0+1) = r+1 := by simp [geom,add_comm]
      unfold y
      rw [e]
      exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
    left
    have h2 : 2 ≤ l+1 := by omega
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow r h2) _) _
  obtain ⟨md,mm,mu,pu,lo⟩ := bounded
  have hi : z+1 ≤ 2*M*d*m*p*q*r*s*k := by
    let pref := core m p d e f u v a*q^(j+1)*r^(l+1)*s^(b+1)
    have hv : 0 < pref := by unfold pref core; positivity
    have cv : pref.Coprime t := by
      unfold pref
      rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left]
      exact ⟨⟨⟨fc t ht (by omega), ((Nat.coprime_primes hq ht).mpr (by omega)).pow_left _⟩,
        ((Nat.coprime_primes hr ht).mpr (by omega)).pow_left _⟩, ((Nat.coprime_primes hs ht).mpr st.ne).pow_left _⟩
    have h := Nat.mul_le_mul_right t (upper (j := c) hv ht cv hd excess)
    have hn : pref*t^(c+1) = M*d*m*p*q*r*s*t*k := nk
    apply Nat.le_of_mul_le_mul_right _ tp
    refine h.trans (le_of_eq ?_)
    rw [mul_assoc (2*pref),← pow_succ,mul_assoc 2 pref,hn]
    ring
  have dv : M*d*m*p*q ∣ M*d*m*p*q*r*s*t := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
  have bl : 100000000 ≤ 2*M*d*m*p*q*r*s := by
    have := Nat.mul_le_mul_left 2 low
    simp only [← mul_assoc] at this
    exact le_trans (by decide) this
  have block := blocks md dd dl dm hm ml mp pp hq hr hs ht (by omega) pq qr rs st t53 mu pu qu ru su tu
  have repr : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = z+1 := by
    by_cases large : 117 ≤ z+1
    · rw [nk]
      have kc : Nat.Coprime 3 k := by
        unfold k factor
        simp only [Nat.coprime_mul_iff_right]
        repeat' apply And.intro
        all_goals apply Nat.Coprime.pow_right
        all_goals first
          | decide
          | exact small_coprime dd dl (by decide) (by decide)
          | exact small_coprime hm (by omega) (by decide) (by decide)
          | exact small_coprime pp (by omega) (by decide) (by decide)
          | exact small_coprime hq (by omega) (by decide) (by decide)
          | exact small_coprime hr (by omega) (by decide) (by decide)
          | exact small_coprime hs (by omega) (by decide) (by decide)
          | exact small_coprime ht (by omega) (by decide) (by decide)
      refine lift_blocks kp ku bl block ?_ large hi
      exact fun w kl => residue md mm dl dm mp pq dd hm pp hq qu pu dv (by unfold M; positivity) ku kl kc
    refine tiny md ?_ (by unfold n core; positivity) (by omega) lo
    rw [nk]
    exact dvd_mul_of_dvd_left (dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) dv) _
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

private theorem exact_slot {p v : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,v,true) :: L) xs) :
    ∃ ys, xs = (p,v) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  exact ⟨ys,by rw [show p = q from hf.2.1,show v = i from hf.2.2.2 rfl],hr⟩

end OMA.SevenPrimesAfter17

open OMA.SevenPrimesAfter17

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro xs ys h _
  obtain ⟨hx,hy,hlen⟩ := h
  obtain ⟨xs₂,rfl,h₂⟩ := exact_slot hx
  obtain ⟨e,xs₁,rfl,h₁⟩ := free_slot h₂
  obtain ⟨f,xs₀,rfl,h₀⟩ := free_slot h₁
  obtain rfl := List.forall₂_nil_left_iff.mp h₀
  change ys.length = 7 at hlen
  obtain ⟨⟨d,iu⟩,ys₆,rfl,len₆⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨m,iv⟩,ys₅,rfl,len₅⟩ := List.length_eq_succ_iff.mp len₆
  obtain ⟨⟨p,jp⟩,ys₄,rfl,len₄⟩ := List.length_eq_succ_iff.mp len₅
  obtain ⟨⟨q,j⟩,ys₃,rfl,len₃⟩ := List.length_eq_succ_iff.mp len₄
  obtain ⟨⟨r,l⟩,⟨s,b⟩,⟨t,c⟩,rfl⟩ := List.length_eq_three.mp len₃
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨dl, _, dd, _, iu0, dm, _, hm, _, iv0, mp, _, hp, _, hi, ql, _, hq, _, hj, hqr, _, hr, _, hl, hrs, _, hs, _, hb, hst, _, ht, _, hc, _⟩ := hy
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero iu0.ne'
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero iv0.ne'
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← mul_assoc]
  exact not_weird (d := d) (e := e) (f := f) (u := u) (v := v) (a := a) (j := j) (l := l) (b := b) (c := c)
    dl dd (by omega) hm (by omega) hp hq hr hs ht (by omega) (by omega) (by omega) (by omega)

