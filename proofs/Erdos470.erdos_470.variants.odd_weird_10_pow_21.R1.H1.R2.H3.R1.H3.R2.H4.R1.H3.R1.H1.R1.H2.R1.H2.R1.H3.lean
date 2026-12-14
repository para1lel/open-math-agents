import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1

-- Credit: @para1lel
/-
# Three further primes from 31 after 3³, 11, 17, 19 and 29

The proper divisors of 3³·11·17·19·29 realize [36,2401965]. Lift this
interval through the successive prime powers using the fresh divisors
q, 3q, 9q, 11q and 17q. If the next interval failed to overlap for
the final prime p, the size bound would force p to the first power
and two of 11,17,29 to the first power. The deficiency of n/p would
then be a positive multiple of 18, too large for n to be abundant.

For an unattainable excess below 36, project U ∣ 2Nz + E with
N the prefix, U its divisor sum and z the remaining factor. Where
necessary, bound the least prime of z by abundancy and extend the
prefix by that prime power. Two extensions suffice.

The interval and sigma lemmas below are adapted from OMA.Erdos470S15T2:
https://github.com/lefttosolve2/open-math-agents/blob/f011eb41c82c7c2ed1fba6e7105375ad6babd1ee/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1.lean
-/



namespace OddWeirdSeventeenNineteen29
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

private lemma cover_mul_fresh_pow {m p C T : ℕ} (hm : 0 < m) (hp : 0 < p) (hC : 1 ≤ C)
    (hnd : ¬ p ∣ m) (hcov : Covered m.properDivisors C T)
    (hstep : p * (C + 1) + C ≤ T + 2) (e : ℕ) :
    Covered (m * p ^ e).properDivisors C (T * p ^ e) := by
  have hpC : p * C + p = p * (C + 1) := by ring
  have hCp : C + p - 1 + 1 = C + p := Nat.sub_add_cancel (by omega)
  have hpC_pos : 1 ≤ p * C := Nat.mul_pos hp hC
  have hT : C + p - 1 ≤ T := by omega
  have hres := residues_of_cover hp hnd hT hcov
  exact cover_mul_pow hm hp hres hcov (by omega) e

private lemma pp_of_sum {n : ℕ} (ha : n.Abundant)
    (h : ∃ t ⊆ n.properDivisors, ∑ d ∈ t, d = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  obtain ⟨t, ht, hsum⟩ := h
  refine ⟨ha.pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [sigma_one_apply] at hsum
  unfold Nat.Abundant at ha
  omega

private abbrev B : ℕ := 2781999
private abbrev T : ℕ := 2401965

private lemma covered_base : Covered B.properDivisors 36 T :=
  checkDivSet_sound (specs := [(3,3),(11,1),(17,1),(19,1),(29,1)])
    (prefLen := 15) (targetSum := 2402001) (by decide +kernel)

private lemma grow {X p : ℕ} (xp : 0 < X) (hp : 0 < p) (r : Residues B p 70)
    (size : p*36 + 70 ≤ T+1) (cov : Covered (B*X).properDivisors 36 (T*X)) (e : ℕ) :
    Covered (B*(X*p^e)).properDivisors 36 (T*(X*p^e)) := by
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

private def factor (a b c d h : ℕ) := 3^a * 11^b * 17^c * 19^d * 29^h
private def J (a b c d h : ℕ) := B * factor a b c d h
private def S (a b c d h : ℕ) :=
  powerSum 3 (a+3) * (powerSum 11 (b+1) * (powerSum 17 (c+1) * (powerSum 19 (d+1) * powerSum 29 (h+1))))

private def F := Nat.factorial 29

private def two (N U E x : ℕ) : Bool :=
  quick N U E || (decide (U*205^2 ≤ 2*N*204^2) &&
    (List.range' 31 174).all fun m =>
      decide (Nat.gcd m F ≠ 1) || decide (m < x+2) || (List.range' 1 7).all fun e =>
        decide (10^21 ≤ N*m^e*m) || quick (N*m^e) (U*powerSum m e) E)

private def check (N U E : ℕ) : Bool :=
  quick N U E || (decide (U*205^3 ≤ 2*N*204^3) &&
    (List.range' 31 174).all fun x =>
      decide (Nat.gcd x F ≠ 1) || (List.range' 1 7).all fun i =>
        decide (10^21 ≤ N*x^i*x^2) || two (N*x^i) (U*powerSum x i) E x)

private def test (a b c d h : ℕ) :=
  decide (10^21 ≤ J a b c d h * 31^3) ||
    [2,5,6,7,8,16,25,35].all (fun E => check (J a b c d h) (S a b c d h) E)

private abbrev Verified : Prop :=
  ∀ a : Fin 22, ∀ b : Fin 10, ∀ c : Fin 9, ∀ d : Fin 8, ∀ h : Fin 7, test a.val b.val c.val d.val h.val = true

private lemma factor_bound (a b c d h : ℕ) : 1 ≤ factor a b c d h := by
  exact Nat.succ_le_of_lt (by unfold factor; positivity)

private lemma prefix_eq (a b c d h : ℕ) :
    J a b c d h = 3^(a+3)*(11^(b+1)*(17^(c+1)*(19^(d+1)*29^(h+1)))) := by
  unfold J factor B;ring

private lemma fixed_ratio (a b c d h : ℕ) :
    S a b c d h * (2 * (10 * (16 * (18 * 28)))) ≤ J a b c d h * (3 * (11 * (17 * (19 * 29)))) := by
  have bound := bound_mul (sigma_bound 3 (a+3) 3 (by decide) (by decide) le_rfl)
    (bound_mul (sigma_bound 11 (b+1) 11 (by decide) (by decide) le_rfl)
      (bound_mul (sigma_bound 17 (c+1) 17 (by decide) (by decide) le_rfl)
        (bound_mul (sigma_bound 19 (d+1) 19 (by decide) (by decide) le_rfl)
          (sigma_bound 29 (h+1) 29 (by decide) (by decide) le_rfl))))
  rw [prefix_eq]
  rw [powerSum_eq_sigma (by decide : Nat.Prime 3),powerSum_eq_sigma (by decide : Nat.Prime 11),
    powerSum_eq_sigma (by decide : Nat.Prime 17),powerSum_eq_sigma (by decide : Nat.Prime 19),powerSum_eq_sigma (by decide : Nat.Prime 29)] at bound
  exact bound

private lemma total {a b c d h x m p i e t : ℕ}
    (xp : x.Prime) (xl : 31 ≤ x) (mp : m.Prime) (ml : x+2 ≤ m)
    (pp : p.Prime) (pl : m+2 ≤ p) :
    sigma 1 (J a b c d h * (x^i*(m^e*p^t))) = S a b c d h * (sigma 1 (x^i)*(sigma 1 (m^e)*sigma 1 (p^t))) := by
  let l : List (ℕ × ℕ) := [(3,a+3),(11,b+1),(17,c+1),(19,d+1),(29,h+1),(x,i),(m,e),(p,t)]
  have pr : ∀ w ∈ l, w.1.Prime := by
    simp only [l, List.forall_mem_cons]
    exact ⟨by decide,by decide,by decide,by decide,by decide,xp,mp,pp,by simp⟩
  have pw : l.Pairwise (fun w z => w.1 < z.1) := by
    simp only [l, List.pairwise_cons, List.forall_mem_cons]
    simp; omega
  have eq := sigma_list l pr pw
  simp only [l,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    powerSum_eq_sigma (by decide : Nat.Prime 3),powerSum_eq_sigma (by decide : Nat.Prime 11),
    powerSum_eq_sigma (by decide : Nat.Prime 17),powerSum_eq_sigma (by decide : Nat.Prime 19),
    powerSum_eq_sigma (by decide : Nat.Prime 29)] at eq
  rw [prefix_eq]
  unfold S
  simpa only [mul_assoc] using eq

private lemma final_lift {A p U : ℕ} (hA : B ∣ A) (ha : 0 < A) (hp : 31 ≤ p)
    (hnd : ¬p ∣ A) (hc : Covered A.properDivisors 36 U) (room : 7*p+36 ≤ U) (t : ℕ) :
    Covered (A*p^t).properDivisors 36 (U*p^t) := by
  have hp0 : 0 < p := by omega
  have hr := residues_of_cover hp0 hnd (show 36+p-1 ≤ U by omega) hc
  have fresh (d : ℕ) : d*p ∉ A.properDivisors := by
    intro h
    exact hnd (dvd_trans (dvd_mul_left _ d) (Nat.mem_properDivisors.mp h).1)
  have step : Covered (A*p).properDivisors 36 (U*p) := by
    apply cover_mul ha hp0 hr hc
    intro x low high
    have f1 : p ∉ A.properDivisors := by simpa using fresh 1
    have f3 := fresh 3
    have f9 := fresh 9
    have f11 := fresh 11
    have f17 := fresh 17
    have c1 := subsetSumIntervalInsert f1 hc (by omega)
    have c3 := subsetSumIntervalInsert (v := 3*p) (by simp only [Finset.mem_insert, f3, or_false]; omega) c1 (by omega)
    have c9 := subsetSumIntervalInsert (v := 9*p) (by simp only [Finset.mem_insert, f9, or_false]; omega) c3 (by omega)
    have c11 := subsetSumIntervalInsert (v := 11*p) (by simp only [Finset.mem_insert, f11, or_false]; omega) c9 (by omega)
    have c17 := subsetSumIntervalInsert (v := 17*p) (by simp only [Finset.mem_insert, f17, or_false]; omega) c11 (by omega)
    obtain ⟨D,hD,hs⟩ := c17 x (by omega) (by omega)
    have mult (d : ℕ) (h : d ∈ B.properDivisors) : d*p ∈ (A*p).properDivisors := by
      obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp (properDivisors_mono hA ha h)
      exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right dv p,Nat.mul_lt_mul_of_pos_right lt hp0⟩
    refine ⟨D,hD.trans ?_,hs⟩
    have sub := properDivisors_mono (dvd_mul_right A p) (Nat.mul_pos ha hp0)
    simpa only [Finset.insert_subset_iff] using
      (show 17*p ∈ (A*p).properDivisors ∧ 11*p ∈ (A*p).properDivisors ∧
        9*p ∈ (A*p).properDivisors ∧ 3*p ∈ (A*p).properDivisors ∧ p ∈ (A*p).properDivisors ∧
        A.properDivisors ⊆ (A*p).properDivisors from
        ⟨mult 17 (Nat.mem_properDivisors.mpr (by decide)),mult 11 (Nat.mem_properDivisors.mpr (by decide)),
         mult 9 (Nat.mem_properDivisors.mpr (by decide)),mult 3 (Nat.mem_properDivisors.mpr (by decide)),
         by simpa using mult 1 (Nat.mem_properDivisors.mpr (by decide)),sub⟩)
  cases t with
  | zero => simpa using hc
  | succ t =>
    have pos := Nat.mul_pos ha hp0
    rw [pow_succ', ← mul_assoc, ← mul_assoc]
    apply cover_mul_pow pos hp0 (residues_mono (dvd_mul_right A p) pos hr) step
    have l := Nat.mul_le_mul_right p (show 43 ≤ U by omega)
    omega

private lemma geometric {N U v x m p i e t : ℕ}
    (xp : x.Prime) (mp : m.Prime) (pp : p.Prime) (ml : x+2 ≤ m) (pl : m+2 ≤ p)
    (hv : 1 < v) (bound : U*v^3 ≤ 2*N*(v-1)^3)
    (ab : 2*(N*(x^i*(m^e*p^t))) < U*(sigma 1 (x^i)*(sigma 1 (m^e)*sigma 1 (p^t)))) : x < v := by
  by_contra! bad
  have h := bound_mul bound (bound_mul (sigma_bound x i v xp hv.le bad)
    (bound_mul (sigma_bound m e v mp hv.le (by omega)) (sigma_bound p t v pp hv.le (by omega))))
  have hsub : 0 < v-1 := by omega
  have n := Nat.mul_lt_mul_of_pos_right ab (show 0 < v^3*(v-1)^3 by positivity)
  simp only [pow_succ,pow_zero,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] at h n
  exact not_lt_of_ge h n

private lemma small_factors {p : ℕ} (hp : p.Prime) (pl : 31 ≤ p) : p.Coprime F := by
  rw [F,hp.coprime_iff_not_dvd,hp.dvd_factorial];omega

private lemma exclude {a b c d h x m p i e t : ℕ}
    (xp : x.Prime) (xl : 31 ≤ x) (hi : 0 < i)
    (mp : m.Prime) (ml : x+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t) {E : ℕ}
    (bound : J a b c d h * (x^i*(m^e*p^t)) < 10^21) (eq : S a b c d h * (sigma 1 (x^i)*(sigma 1 (m^e)*sigma 1 (p^t))) = 2*(J a b c d h * (x^i*(m^e*p^t))) + E)
    (pos : 0 < E) (ok : check (J a b c d h) (S a b c d h) E = true) : False := by
  have base : 2781999 ≤ J a b c d h := Nat.mul_le_mul_left B (factor_bound a b c d h)
  have hj : 0 < J a b c d h := by omega
  rw [check, Bool.or_eq_true] at ok
  rcases ok with quick | later
  · exact quick_ok quick hj bound (by rw [mul_assoc 2]; exact eq)
  rw [Bool.and_eq_true,decide_eq_true_eq] at later
  have xu : x < 205 := geometric xp mp pp ml pl (by decide) later.1 (by rw [eq];omega)
  have mem : x ∈ List.range' 31 174 := by
    rw [List.mem_range'];exact ⟨x-31,by omega,by omega⟩
  have result := List.all_eq_true.mp later.2 x mem
  rw [Bool.or_eq_true,decide_eq_true_eq] at result
  have all := result.resolve_left (not_not.mpr (small_factors xp xl))
  have xm : x ≤ m^e := (show x ≤ m by omega).trans (Nat.le_self_pow he.ne' _)
  have xp' : x ≤ p^t := (show x ≤ p by omega).trans (Nat.le_self_pow ht.ne' _)
  have size : J a b c d h*x^i*x^2 < 10^21 := by
    rw [sq,mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul xm xp'))) bound
  have ub : i < 8 := by
    by_contra! hi'
    have no := (Nat.mul_le_mul (Nat.mul_le_mul base ((Nat.pow_le_pow_left xl 8).trans
      (Nat.pow_le_pow_right xp.pos hi'))) (Nat.pow_le_pow_left xl 2)).trans_lt size
    exact absurd no (by decide)
  have memi : i ∈ List.range' 1 7 := by rw [List.mem_range'];exact ⟨i-1,by omega,by omega⟩
  have test := List.all_eq_true.mp all i memi
  simp only [Bool.or_eq_true,decide_eq_true_eq] at test
  have sx : (J a b c d h*x^i)*(m^e*p^t) < 10^21 := by rw [mul_assoc];exact bound
  have done := test.resolve_left (not_le_of_gt size)
  have eqx : (S a b c d h * powerSum x i) * (sigma 1 (m^e) * sigma 1 (p^t)) =
      2*((J a b c d h*x^i)*(m^e*p^t)) + E := by
    simpa only [mul_assoc,powerSum_eq_sigma xp] using eq
  have hjx := Nat.mul_pos hj (pow_pos xp.pos i)
  rw [two, Bool.or_eq_true] at done
  rcases done with early | check₂
  · exact quick_ok early hjx sx (by rw [mul_assoc 2];exact eqx)
  rw [Bool.and_eq_true, decide_eq_true_eq] at check₂
  have mu : m < 205 := by
    by_contra! bad
    have cm := bound_mul check₂.1 (bound_mul (sigma_bound m e 205 mp (by decide) bad)
      (sigma_bound p t 205 pp (by decide) (by omega)))
    have ab : 2*((J a b c d h*x^i)*(m^e*p^t)) <
        (S a b c d h * powerSum x i) * (sigma 1 (m^e) * sigma 1 (p^t)) := by rw [eqx];omega
    have n := Nat.mul_lt_mul_of_pos_right ab (show 0 < 205^2*(205-1)^2 by decide)
    norm_num only [show 205-1 = 204 by decide,pow_two,mul_assoc,mul_comm,mul_left_comm] at cm n
    exact not_lt_of_ge cm n
  have memm : m ∈ List.range' 31 174 := by
    rw [List.mem_range'];exact ⟨m-31,by omega,by omega⟩
  have testm := List.all_eq_true.mp check₂.2 m memm
  simp only [Bool.or_eq_true,decide_eq_true_eq] at testm
  have allm := testm.resolve_left (not_or.mpr ⟨not_not.mpr (small_factors mp (by omega)),not_lt.mpr ml⟩)
  have sizem : (J a b c d h*x^i)*m^e*m < 10^21 := by
    rw [mul_assoc]; exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      ((show m ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)))) sx
  have lowu : 31 ≤ m := by omega
  have eu : e < 8 := by
    by_contra! bad
    have no := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul base (xl.trans (Nat.le_self_pow hi.ne' _)))
      ((Nat.pow_le_pow_left lowu 8).trans (Nat.pow_le_pow_right mp.pos bad))) lowu).trans_lt sizem
    exact absurd no (by decide)
  have meme : e ∈ List.range' 1 7 := by rw [List.mem_range'];exact ⟨e-1,by omega,by omega⟩
  have teste := List.all_eq_true.mp allm e meme
  rw [Bool.or_eq_true,decide_eq_true_eq] at teste
  apply quick_ok (teste.resolve_left (not_le_of_gt sizem)) (Nat.mul_pos hjx (pow_pos mp.pos e))
    (z := p^t) (s := sigma 1 (p^t)) (by rw [mul_assoc];exact sx)
  simpa only [mul_assoc,powerSum_eq_sigma mp] using eqx

private def divisors : List ℕ := [1,3,9,11,17,19,27,29,33]

private lemma small_sum (E : ℕ) (sm : E < 36) (left : E ∉ [2,5,6,7,8,16,25,35]) :
    ∃ t ⊆ B.properDivisors, ∑ d ∈ t, d = E := by
  have test : ∀ e : Fin 36, e.val ∉ [2,5,6,7,8,16,25,35] →
      (subsetMask divisors).testBit e.val = true := by decide +kernel
  obtain ⟨t,ht,hs⟩ := subsetSum_of_testBit (strictlyInc_nodup (by decide : strictlyInc divisors = true))
    (test ⟨E,sm⟩ left)
  refine ⟨t,?_,hs⟩
  intro d hd
  have valid : ∀ v ∈ divisors, B % v = 0 ∧ v < B := by decide
  have dv := valid d (List.mem_toFinset.mp (ht hd))
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero dv.1,dv.2⟩
private lemma base_coprime {p : ℕ} (hp : p.Prime) (pl : 31 ≤ p) (a b c d h : ℕ) : p.Coprime (J a b c d h) := by
  have f (q : ℕ) (pos : 0 < q) (hq : q ≤ 29) : p.Coprime q :=
    hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd pos d;omega)
  rw [prefix_eq]
  exact ((f 3 (by decide) (by decide)).pow_right _).mul_right
    (((f 11 (by decide) (by decide)).pow_right _).mul_right
      (((f 17 (by decide) (by decide)).pow_right _).mul_right
        (((f 19 (by decide) (by decide)).pow_right _).mul_right
          ((f 29 (by decide) (by decide)).pow_right _))))

private lemma start (a b c d h : ℕ) : Covered (J a b c d h).properDivisors 36 (T*factor a b c d h) := by
  have r3 : Residues B 3 70 := checkResidues_sound (ds := [1,11]) (by decide +kernel)
  have r11 : Residues B 11 70 := checkResidues_sound (ds := [1,3,9,17]) (by decide +kernel)
  have r17 : Residues B 17 70 := checkResidues_sound (ds := [1,3,9,11,19]) (by decide +kernel)
  have r19 : Residues B 19 70 := checkResidues_sound (ds := [1,3,9,11,17,27]) (by decide +kernel)
  have r29 : Residues B 29 70 := checkResidues_sound (ds := [1,3,9,11,17,19,27]) (by decide +kernel)
  have base : Covered (B*1).properDivisors 36 (T*1) := by simpa using covered_base
  have c1 := grow (by positivity) (by decide) r3 (by decide) base a
  have c2 := grow (by positivity) (by decide) r11 (by decide) c1 b
  have c3 := grow (by positivity) (by decide) r17 (by decide) c2 c
  have c4 := grow (by positivity) (by decide) r19 (by decide) c3 d
  simpa only [J,one_mul, factor] using grow (by positivity) (by decide) r29 (by decide) c4 h

private lemma small_factor {a b c d h : ℕ} (small : factor a b c d h < 35) :
    18 ∣ S a b c d h := by
  have pos (p q : ℕ) (hp : 0 < p) : 1 ≤ p^q := by exact Nat.succ_le_of_lt (pow_pos hp _)
  have floor := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (pos 3 a (by decide)) (le_refl (11^b))) (le_refl (17^c))) (pos 19 d (by decide))) (le_refl (29^h))
  simp only [one_mul,mul_one] at floor
  have sm : 11^b*17^c*29^h < 35 := floor.trans_lt small
  have ca : 11^b*17^c < 35 := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 29^h)).trans_lt sm
  have or0 : (b = 0 ∧ c = 0) ∨ (b = 0 ∧ h = 0) ∨ (c = 0 ∧ h = 0) := by
    by_cases bz : b = 0
    · by_cases cz : c = 0
      · exact .inl ⟨bz,cz⟩
      right;left; refine ⟨bz,?_⟩
      by_contra hz
      have bad := (Nat.mul_le_mul (Nat.mul_le_mul (pos 11 b (by decide)) (Nat.le_self_pow cz 17))
        (Nat.le_self_pow hz 29)).trans_lt sm
      exact absurd bad (by decide)
    · right;right;constructor
      · by_contra cz
        exact absurd ((Nat.mul_le_mul (Nat.le_self_pow bz 11) (Nat.le_self_pow cz 17)).trans_lt ca) (by decide)
      · by_contra hz
        have bad := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_self_pow bz 11) (pos 17 c (by decide)))
          (Nat.le_self_pow hz 29)).trans_lt sm
        exact absurd bad (by decide)
  unfold S
  rcases or0 with ⟨_,rfl⟩|⟨rfl,rfl⟩|⟨rfl,_⟩
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide) _) _) _
  · rw [show powerSum 11 (0+1) = 12 by decide,show powerSum 29 (0+1) = 30 by decide]
    refine ⟨20*(powerSum 3 (a+3)*powerSum 17 (c+1)*powerSum 19 (d+1)),by ring⟩
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide) _) _) _

set_option maxHeartbeats 1400000 in
private lemma last_bound {a b c d h x m p i e t : ℕ}
    (pp : p.Prime) (ht : 0 < t) (X : 31 ≤ x^i) (M : 31 ≤ m^e)
    (size : J a b c d h * (x^i*(m^e*p^t)) < 10^21)
    (defic : ∀ v ∈ (J a b c d h * (x^i*(m^e*p^t))).properDivisors, v.Deficient)
    (ab : 2*(J a b c d h * (x^i*(m^e*p^t))) < S a b c d h * (sigma 1 (x^i)*(sigma 1 (m^e)*sigma 1 (p^t))))
    (eqQ : sigma 1 (J a b c d h * (x^i*m^e)) = S a b c d h * (sigma 1 (x^i)*sigma 1 (m^e))) :
    7*p+36 ≤ T*(factor a b c d h*(x^i*m^e)) := by
  let y := factor a b c d h*(x^i*m^e)
  let Q := J a b c d h * (x^i*m^e)
  have y0 : 961 ≤ y := Nat.mul_le_mul (factor_bound a b c d h) (Nat.mul_le_mul X M)
  have qy : Q = 2781999*y := by simp only [Q,J,B,y,mul_assoc]
  have q0 : 0 < Q := by omega
  have mass : Q*p^t < 10^21 := by rw [show Q*p^t = J a b c d h * (x^i*(m^e*p^t)) by unfold Q;ring]; exact size
  change 7*p+36 ≤ 2401965*y
  by_contra! bad
  have py : 340000*y ≤ p := by omega
  have yup : y < 33500 := by
    by_contra! hi
    have bad' := (Nat.mul_le_mul (show 2781999*33500 ≤ Q by omega)
      ((show 340000*33500 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))).trans_lt mass
    exact absurd bad' (by decide)
  have t1 : t = 1 := by
    by_contra hn
    have bad' := (Nat.mul_le_mul (show 2781999*961 ≤ Q by omega)
      ((Nat.pow_le_pow_left (show 340000*961 ≤ p by omega) 2).trans
        (Nat.pow_le_pow_right pp.pos (by omega : 2 ≤ t)))).trans_lt mass
    exact absurd bad' (by decide)
  subst t
  have sf : factor a b c d h < 35 := by
    have l : factor a b c d h * 961 ≤ y := Nat.mul_le_mul_left _ (Nat.mul_le_mul X M)
    omega
  have d18 : 18 ∣ sigma 1 Q := by rw [eqQ]; exact dvd_mul_of_dvd_left (small_factor sf) _
  have q18 : 18 ∣ 2*Q := by omega
  have lt : sigma 1 Q < 2*Q := by
    have hd := defic Q (Nat.mem_properDivisors.mpr (by
      rw [show J a b c d h * (x^i*(m^e*p^1)) = Q*p by unfold Q;ring]
      exact ⟨dvd_mul_right _ _, by simpa using Nat.mul_lt_mul_of_pos_left pp.one_lt q0⟩))
    unfold Nat.Deficient at hd
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have bd : sigma 1 Q + 18 ≤ 2*Q := by omega
  have al : 2*(Q*p) < sigma 1 Q * (p+1) := by
    rw [eqQ]
    have sp : sigma 1 (p^1) = p+1 := by rw [powerSum_eq_sigma pp];simp [powerSum]
    rw [sp] at ab
    simpa only [Q,mul_assoc,pow_one] using ab
  have z := Nat.mul_le_mul_right (p+1) bd
  nlinarith only [z,al,qy,py,y0]

set_option maxHeartbeats 1200000 in
private lemma coverage {a b c d h x m p i e t : ℕ}
    (xp : x.Prime) (xl : 31 ≤ x) (hi : 0 < i)
    (mp : m.Prime) (ml : x+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (size : J a b c d h * (x^i*(m^e*p^t)) < 10^21)
    (defic : ∀ v ∈ (J a b c d h * (x^i*(m^e*p^t))).properDivisors, v.Deficient)
    (ab : 2*(J a b c d h * (x^i*(m^e*p^t))) < S a b c d h * (sigma 1 (x^i)*(sigma 1 (m^e)*sigma 1 (p^t)))) :
    Covered (J a b c d h * (x^i*(m^e*p^t))).properDivisors 36 (T*(factor a b c d h*(x^i*(m^e*p^t)))) := by
  have v0 := factor_bound a b c d h
  have base : 2781999 ≤ J a b c d h := Nat.mul_le_mul_left B v0
  have X : 31 ≤ x^i := xl.trans (Nat.le_self_pow hi.ne' x)
  have M : 31 ≤ m^e := (show 31 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)
  have xu : x < 72000 := by
    by_contra! bad
    have a0 (q e : ℕ) (h : x ≤ q) (he : 0 < e) : 72000 ≤ q^e :=
      (bad.trans h).trans (Nat.le_self_pow he.ne' _)
    have no := (Nat.mul_le_mul base (Nat.mul_le_mul (a0 x i le_rfl hi)
      (Nat.mul_le_mul (a0 m e (by omega) he) (a0 p t (by omega) ht)))).trans_lt size
    exact absurd no (by decide)
  have mu : m < 3500000 := by
    by_contra! bad
    have no := (Nat.mul_le_mul base (Nat.mul_le_mul X
      (Nat.mul_le_mul (bad.trans (Nat.le_self_pow he.ne' m))
        ((show 3500000 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))))).trans_lt size
    exact absurd no (by decide)
  have hJ : 0 < J a b c d h := by omega
  have c1 := final_lift (dvd_mul_right _ _) hJ xl
    (xp.coprime_iff_not_dvd.mp (base_coprime xp xl a b c d h)) (start a b c d h)
    (by unfold T;omega) i
  have v1 := Nat.mul_le_mul v0 X
  have j1 := Nat.mul_pos hJ (pow_pos xp.pos i)
  have d1 := (base_coprime mp (by omega) a b c d h).mul_right
    (((Nat.coprime_primes mp xp).mpr (by omega)).pow_right i)
  have c2 := final_lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) j1 (by omega)
    (mp.coprime_iff_not_dvd.mp d1) c1 (by rw [mul_assoc T]; unfold T;omega) e
  have v2 := Nat.mul_le_mul v1 M
  have j2 := Nat.mul_pos j1 (pow_pos mp.pos e)
  have d2 := ((base_coprime pp (by omega) a b c d h).mul_right
    (((Nat.coprime_primes pp xp).mpr (by omega)).pow_right i)).mul_right
    (((Nat.coprime_primes pp mp).mpr (by omega)).pow_right e)
  have eqQ : sigma 1 (J a b c d h * (x^i*m^e)) = S a b c d h * (sigma 1 (x^i)*sigma 1 (m^e)) := by
    simpa using total (a := a) (b := b) (c := c) (d := d) (h := h) (i := i) (e := e) (t := 0) xp xl mp ml pp pl
  have room := last_bound pp ht X M size defic ab eqQ
  have c3 := final_lift (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) j2 (by omega)
    (pp.coprime_iff_not_dvd.mp d2) c2 (by simpa only [mul_assoc] using room) t
  simpa only [J,mul_assoc] using c3

private lemma exponents {a b c d h : ℕ} (size : J a b c d h * 31^3 < 10^21) :
    a < 22 ∧ b < 10 ∧ c < 9 ∧ d < 8 ∧ h < 7 := by
  have small : 3^a * 11^b * 17^c * 19^d * 29^h < 12065850750 := by
    rw [show J a b c d h * 31^3 = (2781999 * 31^3)*(3^a * 11^b * 17^c * 19^d * 29^h) by unfold J B factor;ring] at size
    omega
  have pa : 0 < 3^a := by positivity
  have pb : 0 < 11^b := by positivity
  have pc : 0 < 17^c := by positivity
  have pd : 0 < 19^d := by positivity
  have ph : 0 < 29^h := by positivity
  have s1 := (Nat.le_mul_of_pos_right _ ph).trans_lt small
  have sd := (Nat.le_mul_of_pos_right _ pd).trans_lt s1
  have s2 := (Nat.le_mul_of_pos_right _ pc).trans_lt sd
  refine ⟨?_,?_,?_,?_,?_⟩
  · have u := (Nat.le_mul_of_pos_right _ pb).trans_lt s2
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 3) bad
    omega
  · have u := (Nat.le_mul_of_pos_left _ pa).trans_lt s2
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 11) bad
    omega
  · have u := (Nat.le_mul_of_pos_left _ (Nat.mul_pos pa pb)).trans_lt sd
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 17) bad
    omega
  · have u := (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos pa pb) pc)).trans_lt s1
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 19) bad
    omega
  · have u := (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos pa pb) pc) pd)).trans_lt small
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 29) bad
    omega

set_option maxHeartbeats 1000000 in
private lemma certify {a b c d h x m p i e t : ℕ}
    (xp : x.Prime) (xl : 31 ≤ x) (hi : 0 < i)
    (mp : m.Prime) (ml : x+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (size : J a b c d h * (x^i*(m^e*p^t)) < 10^21) (hw : (J a b c d h * (x^i*(m^e*p^t))).Weird) (defic : ∀ v ∈ (J a b c d h * (x^i*(m^e*p^t))).properDivisors, v.Deficient) (ok : Verified) : False := by
  let n := J a b c d h * (x^i*(m^e*p^t))
  have ha : n.Abundant := hw.1
  have ab : 2*n < sigma 1 n := by
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    rw [sigma_one_apply]
    unfold Nat.Abundant at ha
    omega
  let E := sigma 1 n - 2*n
  have eq : sigma 1 n = S a b c d h * (sigma 1 (x^i)*(sigma 1 (m^e)*sigma 1 (p^t))) := total xp xl mp ml pp pl
  apply hw.2
  apply pp_of_sum ha
  have top : E ≤ T*(factor a b c d h*(x^i*(m^e*p^t))) := by
    have bound := bound_mul (fixed_ratio a b c d h)
      (bound_mul (sigma_bound x i 31 xp (by decide) xl)
        (bound_mul (sigma_bound m e 31 mp (by decide) (by omega))
          (sigma_bound p t 31 pp (by decide) (by omega))))
    unfold E
    rw [eq]
    unfold n J B T at *
    rw [mul_assoc 2781999] at bound ⊢
    norm_num at bound ⊢
    omega
  by_cases L : 36 ≤ E
  · exact coverage xp xl hi mp ml he pp pl ht size defic (by rw [← eq];exact ab) E L top
  have small : J a b c d h * 31^3 < 10^21 := by
    rw [show 31^3 = 31*(31*31) by decide]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul (xl.trans (Nat.le_self_pow hi.ne' x))
      (Nat.mul_le_mul ((show 31 ≤ m by omega).trans (Nat.le_self_pow he.ne' m))
        ((show 31 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))))) size
  have ep : 0 < E := Nat.sub_pos_of_lt ab
  obtain ⟨aa,bb,cc,dd,hh⟩ := exponents small
  have good := ok ⟨a,aa⟩ ⟨b,bb⟩ ⟨c,cc⟩ ⟨d,dd⟩ ⟨h,hh⟩
  rw [test,Bool.or_eq_true,decide_eq_true_eq] at good
  by_cases mem : E ∈ [2,5,6,7,8,16,25,35]
  case neg =>
    obtain ⟨D,hD,hs⟩ := small_sum E (by omega) mem
    have dv : B ∣ n := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    exact ⟨D,Finset.Subset.trans hD (properDivisors_mono dv ha.pos),hs⟩
  have done := List.all_eq_true.mp (good.resolve_left (not_le_of_gt small)) E mem
  exfalso
  apply exclude xp xl hi mp ml he pp pl ht size _ ep done
  rw [← eq]
  change sigma 1 n = 2*n+E
  unfold E;omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked : Verified := by decide +kernel

end OddWeirdSeventeenNineteen29

open OddWeirdSeventeenNineteen29

set_option maxHeartbeats 2100000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3
  have pe (w : ℕ × ℕ) {p : ℕ} (hw : p = w.1) {u : ℕ} (he : u ≤ w.2) : ∃ e, w = (p,e+u) :=
    ⟨w.2-u, Prod.ext hw.symm (by dsimp; omega)⟩
  intro closes xs ys hs _
  rcases hs with ⟨hs,ht,hl⟩
  match ys with
  | [(x,i),(m,e),(p,t)] =>
    obtain ⟨xl,_,xp,_,hi,ml,_,mp,_,he,pl,_,pp,_,ht,_⟩ := ht
    cases hs with | cons h3 hs =>
    cases hs with | cons h11 hs =>
    cases hs with | cons h17 hs =>
    cases hs with | cons h19 hs =>
    cases hs with | cons h29 hs =>
    cases hs
    obtain ⟨a,rfl⟩ := pe _ h3.2.1 h3.2.2.1
    obtain ⟨b,rfl⟩ := pe _ h11.2.1 h11.2.2.1
    obtain ⟨c,rfl⟩ := pe _ h17.2.1 h17.2.2.1
    obtain ⟨d,rfl⟩ := pe _ h19.2.1 h19.2.2.1
    obtain ⟨h,rfl⟩ := pe _ h29.2.1 h29.2.2.1
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    have pack : 3^(a+3)*(11^(b+1)*(17^(c+1)*(19^(d+1)*(29^(h+1)*(x^i*(m^e*p^t)))))) =
        J a b c d h * (x^i*(m^e*p^t)) := by rw [prefix_eq];ring
    rw [pack]
    intro size weird defic
    exact certify xp xl hi mp ml he pp pl ht size weird defic checked
  | [] => cases hl
  | [_] => cases hl
  | [_,_] => cases hl
  | _ :: _ :: _ :: _ :: _ => simp at hl

