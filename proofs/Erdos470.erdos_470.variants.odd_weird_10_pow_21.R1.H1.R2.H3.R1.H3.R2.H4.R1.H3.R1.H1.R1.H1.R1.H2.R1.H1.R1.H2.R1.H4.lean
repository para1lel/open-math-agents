import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Credit: @para1lel
/-
# Two further primes from 83 after 3³, 11, 13, 19, 23 and 31

Write J for the product of the first six prime powers and U for its
sum of divisors. For the two remaining primes x < p, the estimate
σ(q^t)/q^t ≤ q/(q−1) gives an explicit upper bound for x. Apply the
same estimate at p to the deficient prefix Jx^i. A finite check then
bounds p by 10⁸, giving room to extend the interval of proper divisor
sums starting at 19 through both remaining powers.

For the six smaller missing sums E, first use U ∣ 2Jz + E with z the
remaining factor. Repeat the projection after adjoining x^i. If it
still leaves possibilities, the last prime lies among two consecutive
integers by the upper and lower estimates on its divisor sum.

The interval and sigma lemmas below are adapted from OMA.Erdos470S15T2:
https://github.com/lefttosolve2/open-math-agents/blob/f011eb41c82c7c2ed1fba6e7105375ad6babd1ee/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1.lean
-/


namespace OddWeirdPairAfter31At83
open Finset ArithmeticFunction

private def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

private lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ}
    (hv : v ∉ D) (hcover : Covered D a b) (hstep : a + v ≤ b + 1) :
    Covered (insert v D) a (b + v) := by
  intro x hlo hhi
  by_cases hxb : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x hlo hxb
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    have hvt : v ∉ t := fun hmem => hv (ht hmem)
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert hvt, hs]
    omega

private def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let b := subsetMask ds
    b ||| (b <<< d)

private lemma subsetSum_of_testBit : ∀ {l : List ℕ} {x : ℕ},
    l.Nodup → (subsetMask l).testBit x = true →
    ∃ t ⊆ l.toFinset, ∑ d ∈ t, d = x
  | [], x, _, htb => by
    simp only [subsetMask] at htb
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at htb
    subst hx0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, x, hnd, htb => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at htb
    rcases htb with h1 | h2
    · obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' h1
      exact ⟨t, ht.trans (by rw [List.toFinset_cons]; exact Finset.subset_insert d _), hts⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hdx, htb'⟩ := h2
      obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' htb'
      have hdt : d ∉ t := fun hm => hnot (List.mem_toFinset.mp (ht hm))
      refine ⟨insert d t, ?_, ?_⟩
      · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d ht
      · rw [Finset.sum_insert hdt, hts]; omega

private def strictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyInc (b :: rest)

private lemma strictlyInc_pairwise : ∀ {l : List ℕ}, strictlyInc l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => .cons (by simp) .nil
  | a :: b :: rest, h => by
    simp only [strictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have hpw := strictlyInc_pairwise h.2
    refine .cons ?_ hpw
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

private lemma strictlyInc_nodup {l : List ℕ} (h : strictlyInc l = true) : l.Nodup :=
  (strictlyInc_pairwise h).imp Nat.ne_of_lt

private def checkGreedy (C : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | S, d :: rest => decide (2 * C + d ≤ S + 1) && checkGreedy C (S + d) rest

private lemma checkGreedy_sound : ∀ {rest : List ℕ} {D : Finset ℕ} {C S : ℕ},
    checkGreedy C S rest = true →
    rest.Nodup →
    (∀ d ∈ rest, d ∉ D) →
    C ≤ S →
    Covered D C (S - C) →
    Covered (D ∪ rest.toFinset) C (S + rest.sum - C)
  | [], D, C, S, _, _, _, _, hcov => by simpa using hcov
  | d :: rest, D, C, S, hchk, hnd, hdisj, hCS, hcov => by
    simp only [checkGreedy, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hdD : d ∉ D := hdisj d (by simp)
    have hcov1 : Covered (insert d D) C (S + d - C) := by
      rw [show S + d - C = S - C + d by omega]
      exact subsetSumIntervalInsert hdD hcov (by omega)
    have hdisj' : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hD
      · exact hnot hx
      · exact hdisj x (by simp [hx]) hD
    have hrec := checkGreedy_sound hchk.2 hnd' hdisj' (by omega) hcov1
    have hunion : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x; simp [List.toFinset_cons]
    rw [hunion] at hrec
    simpa [List.sum_cons, add_assoc] using hrec

private def checkBitsRange (bits C B : ℕ) : Bool :=
  let len := B - C + 1
  let mask := (1 <<< len) - 1
  ((bits >>> C) &&& mask) == mask

private lemma testBit_of_checkBitsRange {bits C B x : ℕ}
    (hchk : checkBitsRange bits C B = true) (hlo : C ≤ x) (hhi : x ≤ B) :
    bits.testBit x = true := by
  simp only [checkBitsRange, beq_iff_eq] at hchk
  have h1 := congrArg (fun n => n.testBit (x - C)) hchk
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one] at h1
  have hlt : x - C < B - C + 1 := by omega
  simp only [hlt, decide_true, Bool.and_true] at h1
  rwa [show C + (x - C) = x by omega] at h1

private def insertSorted (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: as => if x ≤ a then x :: a :: as else a :: insertSorted x as

private def sortDivisors : List ℕ → List ℕ
  | [] => []
  | a :: as => insertSorted a (sortDivisors as)

private def powList (p : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | e + 1 => powList p e ++ [p ^ (e + 1)]

private def properDivsFromSpecs (specs : List (ℕ × ℕ)) (m : ℕ) : List ℕ :=
  let ds := specs.foldl (fun ds pe => ds.flatMap fun d => (powList pe.1 pe.2).map (d * ·)) [1]
  sortDivisors (ds.filter (· < m))

private def checkDivSet (specs : List (ℕ × ℕ)) (m prefLen C targetSum : ℕ) : Bool :=
  let ds := properDivsFromSpecs specs m
  let pref := ds.take prefLen
  let rest := ds.drop prefLen
  let Spref := pref.sum
  let bits := subsetMask pref
  strictlyInc ds &&
  ds.all (fun d => m % d == 0 && decide (d < m)) &&
  (ds.sum == targetSum) &&
  decide (2 * C ≤ Spref) &&
  checkBitsRange bits C (Spref - C) &&
  checkGreedy C Spref rest

private lemma checkDivSet_sound {specs : List (ℕ × ℕ)} {m prefLen C targetSum : ℕ}
    (hchk : checkDivSet specs m prefLen C targetSum = true) :
    Covered m.properDivisors C (targetSum - C) := by
  unfold checkDivSet at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hsum_eq⟩, h2C⟩, hbits⟩, hgreedy⟩ := hchk
  set ds := properDivsFromSpecs specs m
  set pref := ds.take prefLen
  set rest := ds.drop prefLen
  have hnd : ds.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = ds := List.take_append_drop prefLen ds
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hnd_pref : pref.Nodup := (List.nodup_append.mp hnd_split).1
  have hnd_rest : rest.Nodup := (List.nodup_append.mp hnd_split).2.1
  have hdisj_pr : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hmem
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hmem) d hd rfl
  have hcov_pref : Covered pref.toFinset C (pref.sum - C) := by
    intro x hlo hhi
    exact subsetSum_of_testBit hnd_pref (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all : Covered (pref.toFinset ∪ rest.toFinset) C (pref.sum + rest.sum - C) :=
    checkGreedy_sound hgreedy hnd_rest hdisj_pr (by omega) hcov_pref
  have hfin_eq : pref.toFinset ∪ rest.toFinset = ds.toFinset := by
    rw [← hsplit, List.toFinset_append]
  have hsum_add : pref.sum + rest.sum = ds.sum := by
    rw [← List.sum_append, hsplit]
  rw [hfin_eq, hsum_add, hsum_eq] at hcov_all
  intro x hlo hhi
  obtain ⟨t, ht, hs⟩ := hcov_all x hlo hhi
  refine ⟨t, fun d hd => ?_, hs⟩
  have h1 := hdvd d (List.mem_toFinset.mp (ht hd))
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩

private lemma properDivisors_mono {m n : ℕ} (hmn : m ∣ n) (hn : 0 < n) :
    m.properDivisors ⊆ n.properDivisors := by
  intro d hd
  obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdiv.trans hmn, hlt.trans_le (Nat.le_of_dvd hn hmn)⟩

private def Residues (m p A : ℕ) : Prop :=
  ∀ r < p, ∃ d ≤ A, d % p = r ∧
    ∃ t ⊆ m.properDivisors, (∀ a ∈ t, ¬p ∣ a) ∧ ∑ a ∈ t, a = d

private lemma residues_mono {m n p A : ℕ} (hmn : m ∣ n) (hn : 0 < n)
    (h : Residues m p A) : Residues n p A := by
  intro r hr
  obtain ⟨d, hd, he, t, ht, hp, hsum⟩ := h r hr
  exact ⟨d, hd, he, t, ht.trans (properDivisors_mono hmn hn), hp, hsum⟩

private def checkResidues (m p A : ℕ) (ds : List ℕ) : Bool :=
  let mask := subsetMask ds
  strictlyInc ds &&
    ds.all (fun d => m % d == 0 && decide (d < m) && decide (¬ p ∣ d)) &&
    (List.range p).all fun r => (List.range (A + 1)).any fun v => v % p == r && mask.testBit v

private lemma checkResidues_sound {m p A : ℕ} {ds : List ℕ}
    (h : checkResidues m p A ds = true) : Residues m p A := by
  simp only [checkResidues, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨hinc, hds⟩, hres⟩ := h
  intro r hr
  obtain ⟨v, hv, hvr⟩ := List.any_eq_true.mp (hres r (List.mem_range.mpr hr))
  simp only [Bool.and_eq_true] at hvr
  obtain ⟨hvr, hbit⟩ := hvr
  obtain ⟨t, ht, hsum⟩ := subsetSum_of_testBit (strictlyInc_nodup hinc) hbit
  refine ⟨v, by have := List.mem_range.mp hv; omega, beq_iff_eq.mp hvr, t, ?_, ?_, hsum⟩
  · intro d hd
    have h := hds d (List.mem_toFinset.mp (ht hd))
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h.1.1, h.1.2⟩
  · intro d hd
    have h := hds d (List.mem_toFinset.mp (ht hd))
    exact h.2

private lemma residues_of_cover {m p C T : ℕ} (hp : 0 < p) (hnd : ¬ p ∣ m)
    (hT : C + p - 1 ≤ T) (hcov : Covered m.properDivisors C T) :
    Residues m p (C + p - 1) := by
  intro r hr
  let d := C + (r + p - C % p) % p
  have hmod := Nat.mod_lt (r + p - C % p) hp
  have hCmod := Nat.mod_lt C hp
  have hl : C ≤ d := Nat.le_add_right _ _
  have hd : d ≤ C + p - 1 := by dsimp [d]; omega
  have hrem : d % p = r := by
    change (C + (r + p - C % p) % p) % p = r
    calc
      _ = (C % p + ((r + p - C % p) % p) % p) % p := Nat.add_mod _ _ _
      _ = (C % p + (r + p - C % p)) % p := by
        have h := Nat.add_mod (C % p) (r + p - C % p) p
        simpa only [Nat.mod_mod] using h.symm
      _ = r := by rw [show C % p + (r + p - C % p) = r + p by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  obtain ⟨t, ht, hsum⟩ := hcov d hl (hd.trans hT)
  exact ⟨d, hd, hrem, t, ht, fun x hx hx' => hnd (hx'.trans (Nat.mem_properDivisors.mp (ht hx)).1), hsum⟩

private lemma cover_mul {m p C A T : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hres : Residues m p A) (hcov : Covered m.properDivisors C T)
    (gap : ∀ x : ℕ, T < x → x < p*C + A → ∃ u ⊆ (m*p).properDivisors, ∑ d ∈ u, d = x) : Covered (m * p).properDivisors C (T * p) := by
  intro x hx hxt
  have hmp : 0 < m * p := Nat.mul_pos hm hp
  have hsub := properDivisors_mono (dvd_mul_right m p) hmp
  by_cases hsmall : x ≤ T
  · obtain ⟨t, ht, ht'⟩ := hcov x hx hsmall
    exact ⟨t, ht.trans hsub, ht'⟩
  by_cases hstep : x < p*C+A
  · exact gap x (by omega) hstep
  obtain ⟨a, ha, hamod, u, hu, hfree, hsum⟩ := hres (x % p) (Nat.mod_lt x hp)
  have hax : a ≤ x := by omega
  have hpa : p ∣ x - a := Nat.ModEq.dvd' hamod
  obtain ⟨y, hy⟩ := hpa
  have hxy : x = a + p * y := by omega
  have hyl : C ≤ y := by
    apply Nat.le_of_mul_le_mul_left _ hp
    omega
  have hyh : y ≤ T := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [mul_comm p T]
    omega
  obtain ⟨t, ht, hts⟩ := hcov y hyl hyh
  have hdis : Disjoint u (t.image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro z hz hzi
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hzi
    exact hfree _ hz (dvd_mul_right p d)
  refine ⟨u ∪ t.image (p * ·), ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hsub (hu hz)
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp (ht hd)
      rw [mul_comm p d]
      exact Nat.mem_properDivisors.mpr
        ⟨Nat.mul_dvd_mul_right hdiv p, Nat.mul_lt_mul_of_pos_right hlt hp⟩
  · rw [Finset.sum_union hdis, hsum,
      Finset.sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp he),
      ← Finset.mul_sum, hts, hxy]

private lemma cover_mul_pow {m p C A T : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hres : Residues m p A) (hcov : Covered m.properDivisors C T)
    (hstep : p * C + A ≤ T + 1) (e : ℕ) :
    Covered (m * p ^ e).properDivisors C (T * p ^ e) := by
  induction e with
  | zero => simpa using hcov
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    have hpow : 0 < p ^ e := pow_pos hp _
    have hm' := Nat.mul_pos hm hpow
    have hstep' := hstep.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right T hpow) 1)
    exact cover_mul hm' hp (residues_mono (dvd_mul_right m _) hm' hres) ih (by intros;omega)

private lemma pp_of_sum {n : ℕ} (ha : n.Abundant)
    (h : ∃ t ⊆ n.properDivisors, ∑ d ∈ t, d = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  obtain ⟨t, ht, hsum⟩ := h
  refine ⟨ha.pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [sigma_one_apply] at hsum
  unfold Nat.Abundant at ha
  omega

private abbrev B : ℕ := 52304967
private abbrev T : ℕ := 43508686

private lemma covered_base : Covered B.properDivisors 19 T := by
  have hc : Covered (73359:ℕ).properDivisors 19 61022 :=
    checkDivSet_sound (specs := [(3,3),(11,1),(13,1),(19,1)]) (prefLen := 7) (targetSum := 61041) (by decide +kernel)
  have h23 := cover_mul_pow (m := 73359) (p := 23) (A := 50) (by decide) (by decide)
    (checkResidues_sound (ds := [1,3,9,11,13,19]) (by decide +kernel)) hc (by decide) 1
  exact cover_mul_pow (m := 73359*23^1) (p := 31) (A := 50) (by decide) (by decide)
    (checkResidues_sound (ds := [1,3,9,11,13,19,27]) (by decide +kernel)) h23 (by decide) 1

private lemma grow {X p : ℕ} (xp : 0 < X) (hp : 0 < p) (r : Residues B p 70)
    (size : p*19 + 70 ≤ T+1) (cov : Covered (B*X).properDivisors 19 (T*X)) (e : ℕ) :
    Covered (B*(X*p^e)).properDivisors 19 (T*(X*p^e)) := by
  have pos : 0 < B*X := Nat.mul_pos (by decide) xp
  rw [← mul_assoc, ← mul_assoc]
  exact cover_mul_pow pos hp (residues_mono (dvd_mul_right B X) pos r) cov
    (size.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right T xp) 1)) e

private lemma sigma_bound (p e a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) (hap : a ≤ p) :
    sigma 1 (p ^ e) * (a - 1) ≤ p ^ e * a := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hg := geom_sum_mul_of_one_le hp1 (e + 1)
  rw [← sigma_one_apply_prime_pow hp] at hg
  have hx : sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
    have hpos : 0 < p ^ (e + 1) := Nat.pow_pos hp.pos
    omega
  have hh : p ^ e ≤ sigma 1 (p ^ e) := by
    rw [sigma_one_apply_prime_pow hp]
    exact Finset.single_le_sum (f := fun k : ℕ => p ^ k) (fun _ _ => Nat.zero_le _) (by simp)
  have hmul := Nat.mul_le_mul_right (p - a) hh
  have hp' : p - 1 = (a - 1) + (p - a) := by omega
  have hpa : p = a + (p - a) := by omega
  rw [hp', Nat.mul_add, pow_succ] at hx
  have hsplit : p ^ e * p = p ^ e * a + p ^ e * (p - a) := by
    calc p ^ e * p = p ^ e * (a + (p - a)) := congrArg (p ^ e * ·) hpa
      _ = _ := Nat.mul_add ..
  omega

private lemma bound_mul {s t a b c d n m : ℕ}
    (h₁ : s * a ≤ n * b) (h₂ : t * c ≤ m * d) :
    (s * t) * (a * c) ≤ (n * m) * (b * d) := by
  calc (s * t) * (a * c) = (s * a) * (t * c) := by ac_rfl
    _ ≤ (n * b) * (m * d) := Nat.mul_le_mul h₁ h₂
    _ = (n * m) * (b * d) := by ac_rfl

private lemma sigma_list (l : List (ℕ × ℕ)) (hp : ∀ x ∈ l, x.1.Prime)
    (hs : l.Pairwise (fun x y => x.1 < y.1)) :
    sigma 1 ((l.map fun x => x.1 ^ x.2).prod) = (l.map fun x => sigma 1 (x.1 ^ x.2)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    have hcop : (a.1 ^ a.2).Coprime (l.map fun x => x.1 ^ x.2).prod := by
      rw [Nat.coprime_list_prod_right_iff]
      intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      have hab := (List.pairwise_cons.mp hs).1 b hb
      have hcop' : a.1.Coprime b.1 :=
        (Nat.coprime_primes (hp a (by simp)) (hp b (by simp [hb]))).mpr hab.ne
      exact (hcop'.pow_left _).pow_right _
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop,
      ih (fun x hx => hp x (List.mem_cons_of_mem a hx)) (List.pairwise_cons.mp hs).2]

private def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e * p + 1

private lemma powerSum_eq_sum (p e : ℕ) :
    powerSum p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih =>
    rw [powerSum, ih, Finset.sum_mul, Finset.sum_range_succ' (fun i => p ^ i) (e + 1)]
    simp only [pow_zero, pow_succ]

private lemma powerSum_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) = powerSum p e := by
  rw [sigma_one_apply_prime_pow hp, powerSum_eq_sum]
private def multiplier (J S E : ℕ) : ℕ :=
  let g := Nat.gcd (2*J) S
  let modulus := S/g
  if E % g != 0 then modulus else
    (Nat.gcdA (2*J/g) modulus % (modulus : ℤ)).toNat

private def quick (J S E : ℕ) : Bool :=
  let w := multiplier J S E
  let a := w*(2*J)%S
  let b := w*E%S
  decide (0 < b ∧ a*(10^21/J)+b < S)

private lemma quick_ok {J S E s z : ℕ} (ok : quick J S E = true)
    (pos : 0 < J) (bound : J*z < 10^21) (eq : S*s = 2*J*z+E) : False := by
  let w := multiplier J S E
  unfold quick at ok
  dsimp only at ok
  obtain ⟨lo, hi⟩ := of_decide_eq_true ok
  have hz : z ≤ 10^21 / J := (Nat.le_div_iff_mul_le pos).mpr (by rw [mul_comm];exact bound.le)
  have reduced : (w*(2*J) % S * z + w*E % S) % S = 0 := by
    rw [Nat.add_mod_mod, Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]
    rw [mul_assoc, ← Nat.mul_add, ← eq, mul_left_comm, Nat.mul_mod_right]
  have hs := lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left (w*(2*J)%S) hz) (w*E%S)) hi
  rw [Nat.mod_eq_of_lt hs] at reduced
  exact Nat.ne_of_gt (Nat.add_pos_right _ lo) reduced

private def lastTest (J S E : ℕ) : Bool :=
  let d := 2*J-S
  let u := 2*J/d
  decide (E < d) && [u-1,u].all fun p =>
    decide (10^21 ≤ J*p^11) && (List.range' 1 10).all fun t =>
      decide (S*powerSum p t ≠ 2*J*p^t+E)

set_option maxHeartbeats 1400000 in
private lemma last_ok {J S E p t : ℕ} (test : lastTest J S E = true)
    (pp : p.Prime) (ht : 0 < t) (ep : 0 < E)
    (sz : J*p^t < 10^21) (eq : S*sigma 1 (p^t) = 2*J*p^t+E) : False := by
  let d := 2*J-S
  let u := 2*J/d
  unfold lastTest at test
  dsimp only at test
  rw [Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨gap,test⟩ := test
  have de : E < d := gap
  have dp : 0 < d := by omega
  have sdef : d+S = 2*J := Nat.sub_add_cancel (by omega)
  have ph := pp.one_lt
  have hi : p ≤ u := by
    apply (Nat.le_div_iff_mul_le dp).mpr
    by_contra! h
    have small : S*p ≤ 2*J*(p-1) := by
      rw [Nat.mul_sub,Nat.mul_one]
      rw [mul_comm p,show d*p = 2*J*p-S*p by unfold d;rw [Nat.sub_mul]] at h
      omega
    have hh := bound_mul small (sigma_bound p t p pp pp.pos le_rfl)
    rw [eq,mul_comm (p-1)] at hh
    have pos : 0 < p*(p-1) := Nat.mul_pos pp.pos (by omega)
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right ep) pos)) hh
  have lo : S ≤ d*p+E := by
    obtain ⟨x,rfl⟩ : ∃ x, t=x+1 := ⟨t-1,by omega⟩
    have h3 : p^(x+1) + p^x ≤ sigma 1 (p^(x+1)) := by
      rw [sigma_one_apply_prime_pow pp,Finset.sum_range_succ]
      rw [add_comm]
      exact Nat.add_le_add_right (Finset.single_le_sum (f:=fun i => p^i)
        (fun _ _ => Nat.zero_le _) (by simp)) _
    have h4 := Nat.mul_le_mul_left S h3
    rw [eq,mul_add,← sdef,add_mul,pow_succ] at h4
    have a := Nat.le_mul_of_pos_right E (pow_pos pp.pos x)
    by_contra! lt
    have h5 := Nat.mul_lt_mul_of_pos_right lt (pow_pos pp.pos x)
    rw [add_mul,mul_assoc d,mul_comm p] at h5
    omega
  have pl : u < p+2 := by
    apply (Nat.div_lt_iff_lt_mul dp).mpr
    rw [mul_comm (p+2), mul_add]
    omega
  have mem : p ∈ [u-1,u] := by simp only [List.mem_cons,List.not_mem_nil,or_false];omega
  have ok := List.all_eq_true.mp test p mem
  rw [Bool.and_eq_true,decide_eq_true_eq] at ok
  have tu : t < 11 := by
    by_contra! h
    exact (not_le_of_gt sz) (ok.1.trans (Nat.mul_le_mul_left J (Nat.pow_le_pow_right pp.pos h)))
  have tm : t ∈ List.range' 1 10 := List.mem_range'.mpr ⟨t-1,by omega,by omega⟩
  have bad := of_decide_eq_true (List.all_eq_true.mp ok.2 t tm)
  rw [powerSum_eq_sigma pp] at eq
  exact bad eq


private def factor (a b c d h : ℕ) := 11^a * 13^b * 19^c * 23^d * 31^h
private def J (a b c d h : ℕ) := B * factor a b c d h
private def S (a b c d h : ℕ) := powerSum 3 3 * (powerSum 11 (a+1) * (powerSum 13 (b+1) * (powerSum 19 (c+1) * (powerSum 23 (d+1) * (powerSum 31 (h+1))))))

private def F := Nat.factorial 82
private abbrev cap : ℕ := 100000000
private def cutoff (N U : ℕ) := 3+4*N/(2*N-U)

private def scan (N U : ℕ) (test : ℕ → ℕ → Bool) : Bool :=
  (List.range' 83 (cutoff N U - 83)).all fun x =>
    decide (Nat.gcd x F ≠ 1) || (List.range' 1 5).all fun i =>
      decide (10^21 ≤ N*x^i*x) ||
        let A := N*x^i
        let W := U*powerSum x i
        decide (2*A ≤ W) || test A W

private def verify (N U : ℕ) : Bool :=
  let v := cutoff N U
  decide (1 < v ∧ U*v^2 ≤ 2*N*(v-1)^2) &&
    (decide (10^21 ≤ N*83*cap) || scan N U (fun A W =>
      decide (10^21 ≤ A*cap ∨ W*cap ≤ 2*A*(cap-1)))) &&
    [2,5,6,7,8,18].all fun E => quick N U E ||
      scan N U (fun A W => quick A W E || lastTest A W E)

private def test (a b c d h : ℕ) :=
  decide (10^21 ≤ J a b c d h * 83^2) ||
    decide (2*J a b c d h ≤ S a b c d h) || verify (J a b c d h) (S a b c d h)

private abbrev Verified : Prop :=
  ∀ a : Fin 10, ∀ b : Fin 9, ∀ c : Fin 8, ∀ d : Fin 7, ∀ h : Fin 7, test a.val b.val c.val d.val h.val = true

private lemma factor_bound (a b c d h : ℕ) : 1 ≤ factor a b c d h := by
  exact Nat.succ_le_of_lt (by unfold factor; positivity)

private lemma prefix_eq (a b c d h : ℕ) :
    J a b c d h = 3^3*(11^(a+1)*(13^(b+1)*(19^(c+1)*(23^(d+1)*(31^(h+1)))))) := by unfold J factor B;ring

private lemma fixed_ratio (a b c d h : ℕ) :
    S a b c d h * (2 * (10 * (12 * (18 * (22 * (30)))))) ≤ J a b c d h * (3 * (11 * (13 * (19 * (23 * (31)))))) := by
  have bound := bound_mul (sigma_bound 3 3 3 (by decide) (by decide) le_rfl) (bound_mul (sigma_bound 11 (a+1) 11 (by decide) (by decide) le_rfl) (bound_mul (sigma_bound 13 (b+1) 13 (by decide) (by decide) le_rfl) (bound_mul (sigma_bound 19 (c+1) 19 (by decide) (by decide) le_rfl) (bound_mul (sigma_bound 23 (d+1) 23 (by decide) (by decide) le_rfl) ((sigma_bound 31 (h+1) 31 (by decide) (by decide) le_rfl))))))
  rw [prefix_eq]
  rw [powerSum_eq_sigma (by decide : Nat.Prime 3),
    powerSum_eq_sigma (by decide : Nat.Prime 11),
    powerSum_eq_sigma (by decide : Nat.Prime 13),
    powerSum_eq_sigma (by decide : Nat.Prime 19),
    powerSum_eq_sigma (by decide : Nat.Prime 23),
    powerSum_eq_sigma (by decide : Nat.Prime 31)] at bound
  exact bound

private lemma total {a b c d h x p i t : ℕ}
    (xp : x.Prime) (xl : 83 ≤ x) (pp : p.Prime) (pl : x+2 ≤ p) :
    sigma 1 (J a b c d h * (x^i*p^t)) = S a b c d h * (sigma 1 (x^i)*sigma 1 (p^t)) := by
  let l : List (ℕ × ℕ) := [(3,3),(11,a+1),(13,b+1),(19,c+1),(23,d+1),(31,h+1),(x,i),(p,t)]
  have pr : ∀ w ∈ l, w.1.Prime := by
    simp only [l, List.forall_mem_cons]
    exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,xp,pp,by simp⟩
  have pw : l.Pairwise (fun w z => w.1 < z.1) := by
    simp only [l, List.pairwise_cons, List.forall_mem_cons]
    simp; omega
  have eq := sigma_list l pr pw
  simp only [l,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    powerSum_eq_sigma (by decide : Nat.Prime 3),
    powerSum_eq_sigma (by decide : Nat.Prime 11),
    powerSum_eq_sigma (by decide : Nat.Prime 13),
    powerSum_eq_sigma (by decide : Nat.Prime 19),
    powerSum_eq_sigma (by decide : Nat.Prime 23),
    powerSum_eq_sigma (by decide : Nat.Prime 31)] at eq
  rw [prefix_eq]
  unfold S
  simpa only [mul_assoc] using eq

private lemma base_coprime {p : ℕ} (hp : p.Prime) (pl : 83 ≤ p) (a b c d h : ℕ) : p.Coprime (J a b c d h) := by
  have f (q : ℕ) (pos : 0 < q) (hq : q ≤ 31) : p.Coprime q :=
    hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd pos d;omega)
  rw [prefix_eq]
  exact ((f 3 (by decide) (by decide)).pow_right _).mul_right
    (((f 11 (by decide) (by decide)).pow_right _).mul_right
    (((f 13 (by decide) (by decide)).pow_right _).mul_right
    (((f 19 (by decide) (by decide)).pow_right _).mul_right
    (((f 23 (by decide) (by decide)).pow_right _).mul_right
    (((f 31 (by decide) (by decide)).pow_right _))))))

private lemma start (a b c d h : ℕ) : Covered (J a b c d h).properDivisors 19 (T*factor a b c d h) := by
  have r11 : Residues B 11 70 := checkResidues_sound (ds := [1,3,9,13,19]) (by decide +kernel)
  have r13 : Residues B 13 70 := checkResidues_sound (ds := [1,3,9,11,19]) (by decide +kernel)
  have r19 : Residues B 19 70 := checkResidues_sound (ds := [1,3,9,11,13]) (by decide +kernel)
  have r23 : Residues B 23 70 := checkResidues_sound (ds := [1,3,9,11,13,19]) (by decide +kernel)
  have r31 : Residues B 31 70 := checkResidues_sound (ds := [1,3,9,11,13,19,27]) (by decide +kernel)
  have base : Covered (B*1).properDivisors 19 (T*1) := by simpa using covered_base
  have c1 := grow (by positivity) (by decide) r11 (by decide) base a
  have c2 := grow (by positivity) (by decide) r13 (by decide) c1 b
  have c3 := grow (by positivity) (by decide) r19 (by decide) c2 c
  have c4 := grow (by positivity) (by decide) r23 (by decide) c3 d
  simpa only [J,one_mul, factor] using grow (by positivity) (by decide) r31 (by decide) c4 h

private lemma final_lift {A p U : ℕ} (hA : B ∣ A) (ha : 0 < A) (hp : 55 ≤ p)
    (hnd : ¬p ∣ A) (hc : Covered A.properDivisors 19 U) (room : 7*p+19 ≤ U) (t : ℕ) :
    Covered (A*p^t).properDivisors 19 (U*p^t) := by
  have hp0 : 0 < p := by omega
  have hr := residues_of_cover hp0 hnd (show 19+p-1 ≤ U by omega) hc
  have fresh (d : ℕ) : d*p ∉ A.properDivisors := by
    intro h
    exact hnd (dvd_trans (dvd_mul_left _ d) (Nat.mem_properDivisors.mp h).1)
  have step : Covered (A*p).properDivisors 19 (U*p) := by
    apply cover_mul ha hp0 hr hc
    intro x low high
    have f1 : p ∉ A.properDivisors := by simpa using fresh 1
    have f3 := fresh 3
    have f9 := fresh 9
    have f11 := fresh 11
    have f13 := fresh 13
    have c1 := subsetSumIntervalInsert f1 hc (by omega)
    have c3 := subsetSumIntervalInsert (v := 3*p) (by simp only [Finset.mem_insert, f3, or_false]; omega) c1 (by omega)
    have c9 := subsetSumIntervalInsert (v := 9*p) (by simp only [Finset.mem_insert, f9, or_false]; omega) c3 (by omega)
    have c11 := subsetSumIntervalInsert (v := 11*p) (by simp only [Finset.mem_insert, f11, or_false]; omega) c9 (by omega)
    have c13 := subsetSumIntervalInsert (v := 13*p) (by simp only [Finset.mem_insert, f13, or_false]; omega) c11 (by omega)
    obtain ⟨D,hD,hs⟩ := c13 x (by omega) (by omega)
    have mult (d : ℕ) (h : d ∈ B.properDivisors) : d*p ∈ (A*p).properDivisors := by
      obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp (properDivisors_mono hA ha h)
      exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right dv p,Nat.mul_lt_mul_of_pos_right lt hp0⟩
    refine ⟨D,hD.trans ?_,hs⟩
    have sub := properDivisors_mono (dvd_mul_right A p) (Nat.mul_pos ha hp0)
    simpa only [Finset.insert_subset_iff] using
      (show 13*p ∈ (A*p).properDivisors ∧ 11*p ∈ (A*p).properDivisors ∧
        9*p ∈ (A*p).properDivisors ∧ 3*p ∈ (A*p).properDivisors ∧ p ∈ (A*p).properDivisors ∧
        A.properDivisors ⊆ (A*p).properDivisors from
        ⟨mult 13 (Nat.mem_properDivisors.mpr (by decide)),mult 11 (Nat.mem_properDivisors.mpr (by decide)),
         mult 9 (Nat.mem_properDivisors.mpr (by decide)),mult 3 (Nat.mem_properDivisors.mpr (by decide)),
         by simpa using mult 1 (Nat.mem_properDivisors.mpr (by decide)),sub⟩)
  cases t with
  | zero => simpa using hc
  | succ t =>
    have pos := Nat.mul_pos ha hp0
    rw [pow_succ', ← mul_assoc, ← mul_assoc]
    apply cover_mul_pow pos hp0 (residues_mono (dvd_mul_right A p) pos hr) step
    have l := Nat.mul_le_mul_right p (show 26 ≤ U by omega)
    omega


private lemma exponents {a b c d h : ℕ} (size : J a b c d h * 83^2 < 10^21) :
    a < 10 ∧ b < 9 ∧ c < 8 ∧ d < 7 ∧ h < 7 := by
  have small : 11^a * 13^b * 19^c * 23^d * 31^h < 2775242150 := by
    rw [show J a b c d h * 83^2 = (52304967 * 83^2)*(11^a * 13^b * 19^c * 23^d * 31^h) by unfold J B factor;ring] at size
    omega
  have pa : 0 < 11^a := by positivity
  have pb : 0 < 13^b := by positivity
  have pc : 0 < 19^c := by positivity
  have pd : 0 < 23^d := by positivity
  have ph : 0 < 31^h := by positivity
  have s1 := (Nat.le_mul_of_pos_right _ ph).trans_lt small
  have sd := (Nat.le_mul_of_pos_right _ pd).trans_lt s1
  have s2 := (Nat.le_mul_of_pos_right _ pc).trans_lt sd
  refine ⟨?_,?_,?_,?_,?_⟩
  · have u := (Nat.le_mul_of_pos_right _ pb).trans_lt s2
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 11) bad
    omega
  · have u := (Nat.le_mul_of_pos_left _ pa).trans_lt s2
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 13) bad
    omega
  · have u := (Nat.le_mul_of_pos_left _ (Nat.mul_pos pa pb)).trans_lt sd
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 19) bad
    omega
  · have u := (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos pa pb) pc)).trans_lt s1
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 23) bad
    omega
  · have u := (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos pa pb) pc) pd)).trans_lt small
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 31) bad
    omega

private lemma geometric {N U v x p i t : ℕ}
    (xp : x.Prime) (pp : p.Prime) (pl : x+2 ≤ p)
    (hv : 1 < v) (bound : U*v^2 ≤ 2*N*(v-1)^2)
    (ab : 2*(N*(x^i*p^t)) < U*(sigma 1 (x^i)*sigma 1 (p^t))) : x < v := by
  by_contra! bad
  have h := bound_mul bound (bound_mul (sigma_bound x i v xp hv.le bad)
    (sigma_bound p t v pp hv.le (by omega)))
  have hsub : 0 < v-1 := by omega
  have n := Nat.mul_lt_mul_of_pos_right ab (show 0 < v^2*(v-1)^2 by positivity)
  simp only [pow_succ,pow_zero,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] at h n
  exact not_lt_of_ge h n

private lemma small_factors {p : ℕ} (hp : p.Prime) (pl : 83 ≤ p) : p.Coprime F := by
  rw [F,hp.coprime_iff_not_dvd,hp.dvd_factorial];omega

private lemma scan_ok {N U x i : ℕ} {test : ℕ → ℕ → Bool}
    (xp : x.Prime) (xl : 83 ≤ x) (hi : 0 < i) (base : 52304967 ≤ N)
    (small : N*x^i*x < 10^21) (xu : x < cutoff N U)
    (hd : U*sigma 1 (x^i) < 2*(N*x^i)) (ok : scan N U test = true) :
    test (N*x^i) (U*powerSum x i) = true := by
  have mem : x ∈ List.range' 83 (cutoff N U - 83) := List.mem_range'.mpr ⟨x-83,by omega,by omega⟩
  have result := List.all_eq_true.mp ok x mem
  rw [Bool.or_eq_true,decide_eq_true_eq] at result
  have all := result.resolve_left (not_not.mpr (small_factors xp xl))
  have ub : i < 6 := by
    by_contra! hi'
    have no := (Nat.mul_le_mul (Nat.mul_le_mul base ((Nat.pow_le_pow_left xl 6).trans
      (Nat.pow_le_pow_right xp.pos hi'))) xl).trans_lt small
    exact absurd no (by decide)
  have memi : i ∈ List.range' 1 5 := List.mem_range'.mpr ⟨i-1,by omega,by omega⟩
  have tst := List.all_eq_true.mp all i memi
  simp only [Bool.or_eq_true,decide_eq_true_eq,powerSum_eq_sigma xp] at tst hd
  exact (tst.resolve_left (not_le_of_gt small)).resolve_left (not_le_of_gt hd)

private lemma p_limit {N U x p i t : ℕ} (xp : x.Prime) (xl : 83 ≤ x) (hi : 0 < i)
    (pp : p.Prime) (ht : 0 < t) (base : 52304967 ≤ N)
    (small : N*x^i*x < 10^21) (xu : x < cutoff N U)
    (hd : U*sigma 1 (x^i) < 2*(N*x^i)) (size : N*x^i*p^t < 10^21)
    (ab : 2*(N*x^i*p^t) < U*sigma 1 (x^i)*sigma 1 (p^t))
    (ok : 10^21 ≤ N*83*cap ∨ scan N U (fun A W =>
      decide (10^21 ≤ A*cap ∨ W*cap ≤ 2*A*(cap-1))) = true) : p < cap := by
  by_contra! bad
  have pcap := bad.trans (Nat.le_self_pow ht.ne' p)
  rcases ok with early | late
  · exact (not_le_of_gt size) (early.trans (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (xl.trans (Nat.le_self_pow hi.ne' _))) pcap))
  have upper := of_decide_eq_true (scan_ok xp xl hi base small xu hd late)
  have fine := upper.resolve_left (not_le_of_gt ((Nat.mul_le_mul_left _ pcap).trans_lt size))
  rw [powerSum_eq_sigma xp] at ab
  have no := bound_mul fine (sigma_bound p t cap pp (by decide) bad)
  rw [mul_comm (cap-1),mul_assoc 2] at no
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right ab (show 0 < cap*(cap-1) by decide))) no

private lemma exclude {N U x p i t E : ℕ} (xp : x.Prime) (xl : 83 ≤ x) (hi : 0 < i)
    (pp : p.Prime) (ht : 0 < t) (base : 52304967 ≤ N)
    (small : N*x^i*x < 10^21) (xu : x < cutoff N U)
    (hd : U*sigma 1 (x^i) < 2*(N*x^i)) (size : N*x^i*p^t < 10^21) (ep : 0 < E)
    (eq : U*sigma 1 (x^i)*sigma 1 (p^t) = 2*(N*x^i*p^t)+E)
    (ok : (quick N U E || scan N U (fun A W => quick A W E || lastTest A W E)) = true) : False := by
  have hj : 0 < N := by omega
  rw [Bool.or_eq_true] at ok
  rcases ok with early | late
  · exact quick_ok (s := sigma 1 (x^i)*sigma 1 (p^t)) (z := x^i*p^t) early hj
      (by rwa [← mul_assoc]) (by simpa only [mul_assoc] using eq)
  have test := scan_ok xp xl hi base small xu hd late
  rw [Bool.or_eq_true] at test
  rw [powerSum_eq_sigma xp,← mul_assoc 2] at eq
  rcases test with short | last
  · exact quick_ok short (Nat.mul_pos hj (pow_pos xp.pos i)) size eq
  exact last_ok last pp ht ep size eq

private def divisors : List ℕ := [1,3,9,11,13]

private lemma small_sum (E : ℕ) (sm : E < 19) (left : E ∉ [2,5,6,7,8,18]) :
    ∃ t ⊆ B.properDivisors, ∑ d ∈ t, d = E := by
  have test : ∀ e : Fin 19, e.val ∉ [2,5,6,7,8,18] →
      (subsetMask divisors).testBit e.val = true := by decide +kernel
  obtain ⟨t,ht,hs⟩ := subsetSum_of_testBit (strictlyInc_nodup (by decide : strictlyInc divisors = true))
    (test ⟨E,sm⟩ left)
  refine ⟨t,?_,hs⟩
  intro d hd
  have valid : ∀ v ∈ divisors, B % v = 0 ∧ v < B := by decide
  have dv := valid d (List.mem_toFinset.mp (ht hd))
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero dv.1,dv.2⟩

set_option maxHeartbeats 1700000 in
private lemma certify {a b c d h x p i t : ℕ}
    (xp : x.Prime) (xl : 83 ≤ x) (hi : 0 < i)
    (pp : p.Prime) (pl : x+2 ≤ p) (ht : 0 < t)
    (size : J a b c d h * (x^i*p^t) < 10^21) (hw : (J a b c d h * (x^i*p^t)).Weird)
    (defic : ∀ v ∈ (J a b c d h * (x^i*p^t)).properDivisors, v.Deficient) (ok : Verified) : False := by
  let n := J a b c d h * (x^i*p^t)
  have ha : n.Abundant := hw.1
  have ab : 2*n < sigma 1 n := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Abundant at ha
    omega
  have eq : sigma 1 n = S a b c d h * (sigma 1 (x^i)*sigma 1 (p^t)) := total xp xl pp pl
  have v0 := factor_bound a b c d h
  have base : 52304967 ≤ J a b c d h := Nat.mul_le_mul_left B v0
  have hj : 0 < J a b c d h := by omega
  have X := Nat.le_self_pow hi.ne' x
  have P := Nat.le_self_pow ht.ne' p
  have L : 83 ≤ x^i := xl.trans X
  have R : x ≤ p^t := (show x ≤ p by omega).trans P
  have sx : J a b c d h*x^i*p^t < 10^21 := by rwa [mul_assoc]
  have sm : J a b c d h*x^i*x < 10^21 := (Nat.mul_le_mul_left _ R).trans_lt sx
  have small : J a b c d h * 83^2 < 10^21 := by
    rw [sq,← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ L) xl).trans_lt sm
  have deflt (w z : ℕ) (wpos : 0 < w) (zbig : 1 < z) (prod : n = w*z) : sigma 1 w < 2*w := by
    have hd := defic w (Nat.mem_properDivisors.mpr (by
      change w ∣ n ∧ w < n
      rw [prod]
      exact ⟨dvd_mul_right _ _,by simpa using Nat.mul_lt_mul_of_pos_left zbig wpos⟩))
    unfold Nat.Deficient at hd
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have dn : S a b c d h < 2*J a b c d h := by
    have lt := deflt (J a b c d h) (x^i*p^t) hj (by have := Nat.le_mul_of_pos_right (x^i) (pow_pos pp.pos t);omega) rfl
    have hh := total (a := a) (b := b) (c := c) (d := d) (h := h) (i := 0) (t := 0) xp xl pp pl
    simp only [pow_zero,mul_one,show sigma 1 1 = 1 by simp] at hh
    rwa [← hh]
  have dx : S a b c d h*sigma 1 (x^i) < 2*(J a b c d h*x^i) := by
    have lt := deflt (J a b c d h*x^i) (p^t) (Nat.mul_pos hj (pow_pos xp.pos i)) (by omega) (mul_assoc _ _ _).symm
    have hh := total (a := a) (b := b) (c := c) (d := d) (h := h) (i := i) (t := 0) xp xl pp pl
    simp only [pow_zero,mul_one,show sigma 1 1 = 1 by simp] at hh
    rwa [← hh]
  obtain ⟨aa,bb,cc,dd,hh⟩ := exponents small
  have good := ok ⟨a,aa⟩ ⟨b,bb⟩ ⟨c,cc⟩ ⟨d,dd⟩ ⟨h,hh⟩
  simp only [test,Bool.or_eq_true,decide_eq_true_eq] at good
  have data := good.resolve_left (not_or.mpr ⟨not_le_of_gt small,not_le_of_gt dn⟩)
  simp only [verify,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at data
  have xu := geometric (i := i) (t := t) xp pp pl data.1.1.1 data.1.1.2 (by rw [← eq]; exact ab)
  let E := sigma 1 n - 2*n
  apply hw.2
  apply pp_of_sum ha
  have top : E ≤ T*(factor a b c d h*(x^i*p^t)) := by
    have bound := bound_mul (fixed_ratio a b c d h)
      (bound_mul (sigma_bound x i 83 xp (by decide) xl) (sigma_bound p t 83 pp (by decide) (by omega)))
    unfold E
    rw [eq]
    unfold n J B T
    unfold J B at bound
    rw [mul_assoc 52304967] at bound ⊢
    norm_num at bound ⊢
    omega
  by_cases big : 19 ≤ E
  · have pu := p_limit xp xl hi pp ht base sm xu dx sx
      (by rw [mul_assoc (S a b c d h),mul_assoc (J a b c d h),← eq];exact ab) data.1.2
    have xb : x < 5000000 := by
      by_contra! bad
      have no := (Nat.mul_le_mul base (Nat.mul_le_mul (bad.trans X) (bad.trans R))).trans_lt size
      exact absurd no (by decide)
    have c1 := final_lift (dvd_mul_right _ _) hj (by omega)
      (xp.coprime_iff_not_dvd.mp (base_coprime xp xl a b c d h)) (start a b c d h)
      (by unfold T;omega) i
    have v1 := Nat.mul_le_mul v0 L
    have j1 := Nat.mul_pos hj (pow_pos xp.pos i)
    have d1 := (base_coprime pp (by omega) a b c d h).mul_right
      (((Nat.coprime_primes pp xp).mpr (by omega)).pow_right i)
    have c2 := final_lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) j1 (by omega)
      (pp.coprime_iff_not_dvd.mp d1) c1 (by rw [mul_assoc T];unfold T;unfold cap at pu;omega) t
    rw [mul_assoc (B * factor a b c d h),mul_assoc T,mul_assoc T,mul_assoc (factor a b c d h)] at c2
    exact c2 E big top
  have ep : 0 < E := Nat.sub_pos_of_lt ab
  by_cases mem : E ∈ [2,5,6,7,8,18]
  case neg =>
    obtain ⟨D,hD,hs⟩ := small_sum E (by omega) mem
    have dv : B ∣ n := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    exact ⟨D,Finset.Subset.trans hD (properDivisors_mono dv ha.pos),hs⟩
  have done := List.all_eq_true.mp data.2 E mem
  exfalso
  apply exclude xp xl hi pp ht base sm xu dx sx ep _ done
  rw [mul_assoc (S a b c d h),mul_assoc (J a b c d h),← eq]
  change sigma 1 n = 2*n+E
  unfold E;omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked : Verified := by decide +kernel

end OddWeirdPairAfter31At83

open OddWeirdPairAfter31At83

set_option maxHeartbeats 2100000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4
  have pe (w : ℕ × ℕ) {p : ℕ} (hw : p = w.1) {u : ℕ} (he : u ≤ w.2) : ∃ e, w = (p,e+u) :=
    ⟨w.2-u, Prod.ext hw.symm (by dsimp; omega)⟩
  intro closes xs ys hs _
  rcases hs with ⟨hs,ht,hl⟩
  match ys with
  | [(x,i),(p,t)] =>
    obtain ⟨xl,_,xp,_,hi,pl,_,pp,_,ht,_⟩ := ht
    cases hs with | cons h3 hs =>
    cases hs with | cons h11 hs =>
    cases hs with | cons h13 hs =>
    cases hs with | cons h19 hs =>
    cases hs with | cons h23 hs =>
    cases hs with | cons h31 hs =>
    cases hs
    obtain ⟨A,rfl⟩ := pe _ h3.2.1 h3.2.2.1
    have a0 : A = 0 := by have h := h3.2.2.2 rfl; dsimp at h;omega
    subst A
    obtain ⟨a,rfl⟩ := pe _ h11.2.1 h11.2.2.1
    obtain ⟨b,rfl⟩ := pe _ h13.2.1 h13.2.2.1
    obtain ⟨c,rfl⟩ := pe _ h19.2.1 h19.2.2.1
    obtain ⟨d,rfl⟩ := pe _ h23.2.1 h23.2.2.1
    obtain ⟨h,rfl⟩ := pe _ h31.2.1 h31.2.2.1
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    have pack : 3^3*(11^(a+1)*(13^(b+1)*(19^(c+1)*(23^(d+1)*(31^(h+1)*(x^i*p^t)))))) = J a b c d h * (x^i*p^t) := by rw [prefix_eq];ring
    rw [pack]
    intro size weird defic
    exact certify xp xl hi pp pl ht size weird defic checked
  | [] => cases hl
  | [_] => cases hl
  | _ :: _ :: _ :: _ => simp at hl

