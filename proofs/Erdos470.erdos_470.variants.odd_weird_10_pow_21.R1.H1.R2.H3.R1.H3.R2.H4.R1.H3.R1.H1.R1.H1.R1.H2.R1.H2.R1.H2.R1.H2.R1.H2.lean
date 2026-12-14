import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @para1lel
/-
# Three further primes from 103 after 3, 11, 13, 17² and 19

Start with the proper-divisor interval [9,3576762] of 3⁴·11·13·17·19.
Lift first through the extra power of 17, then through the other powers.
The size bound controls the gaps in the three final lifts.

For excess E = σ(n)−2n below 9, write n = Nz with prefix divisor sum U.
Then U divides 2Nz+E. Project this congruence first at the fixed prefix,
then after the next prime power, bounding that prime by abundancy.
When one residue remains below the size cap, check coprimality to 43!.

The interval and sigma lemmas below are adapted from OMA.Erdos470S15T2:
https://github.com/lefttosolve2/open-math-agents/blob/f011eb41c82c7c2ed1fba6e7105375ad6babd1ee/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1.lean
-/



namespace OddWith17Square19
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

private abbrev B : ℕ := 3741309
private abbrev T : ℕ := 3576762

private lemma covered_base : Covered B.properDivisors 9 T :=
  checkDivSet_sound (specs := [(3,4),(11,1),(13,1),(17,1),(19,1)])
    (prefLen := 15) (targetSum := 3576771) (by decide +kernel)

private lemma grow {X p : ℕ} (xp : 0 < X) (hp : 0 < p) (r : Residues B p 40)
    (size : p*9 + 40 ≤ T+1) (cov : Covered (B*X).properDivisors 9 (T*X)) (e : ℕ) :
    Covered (B*(X*p^e)).properDivisors 9 (T*(X*p^e)) := by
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

private def factor (a b c h : ℕ) := 17 * 3^a * 11^b * 13^c * 19^h
private def J (a b c h : ℕ) := B * factor a b c h
private def S (a b c h : ℕ) :=
  powerSum 3 (a+4) * (powerSum 11 (b+1) * (powerSum 13 (c+1) * (307 * powerSum 19 (h+1))))

private def F := Nat.factorial 43

private def project (N U E : ℕ) : Bool :=
  let w := multiplier N U E
  let a := w*(2*N)%U
  let b := w*E%U
  decide (0 < b ∧ a*(10^21/N)+b < U + U ∧
    (a*(10^21/N)+b < U ∨ (0 < a ∧ Nat.gcd ((U-b)/a) F ≠ 1)))

private lemma project_ok {N U E z s : ℕ} (ok : project N U E = true) (pos : 0 < N)
    (bound : N*z < 10^21) (cp : z.Coprime F) (eq : U*s = 2*N*z + E) : False := by
  let w := multiplier N U E
  let a := w*(2*N)%U
  let b := w*E%U
  have hz : z ≤ 10^21/N := (Nat.le_div_iff_mul_le pos).mpr (by rw [mul_comm];exact bound.le)
  have reduced : (a*z + b) % U = 0 := by
    unfold a b
    rw [Nat.add_mod_mod, Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]
    rw [mul_assoc, ← Nat.mul_add, ← eq, mul_left_comm, Nat.mul_mod_right]
  change decide (0 < b ∧ a*(10^21/N)+b < U + U ∧
    (a*(10^21/N)+b < U ∨ (0 < a ∧ Nat.gcd ((U-b)/a) F ≠ 1))) = true at ok
  obtain ⟨lo,hi,test⟩ := of_decide_eq_true ok
  have h := Nat.mul_le_mul_left a hz
  have hu : U ≤ a*z + b := by
    by_contra! bad
    rw [Nat.mod_eq_of_lt bad] at reduced
    omega
  have only : a*z+b = U := by
    rw [Nat.mod_eq_sub_mod hu,Nat.mod_eq_of_lt (by omega)] at reduced
    omega
  rcases test with bad | ⟨ha,hg⟩
  · omega
  rw [← only,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ ha] at hg
  exact hg cp

private def check (N U E : ℕ) : Bool :=
  quick N U E ||
  (let limit := if U * 205^3 ≤ 2*N*204^3 then 205 else 500
   decide (U * limit^3 ≤ 2*N*(limit-1)^3) && (List.range' 103 (limit-103)).all fun x =>
    decide (Nat.gcd x F ≠ 1) || (List.range' 1 4).all fun i =>
      let K := N*x^i
      decide (10^21 ≤ K*x^2) || project K (U*powerSum x i) E)

private def test (a b c h : ℕ) :=
  decide (10^21 ≤ J a b c h * 103^3) ||
    [1,2,3,4,5,6,7,8].all (fun E => check (J a b c h) (S a b c h) E)

private abbrev Verified : Prop :=
  ∀ a : Fin 16, ∀ b : Fin 7, ∀ c : Fin 7, ∀ h : Fin 6, test a.val b.val c.val h.val = true

private lemma factor_bound (a b c h : ℕ) : 17 ≤ factor a b c h := by
  unfold factor
  exact (((Nat.le_mul_of_pos_right _ (by positivity : 0 < 3^a)).trans
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < 11^b))).trans
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < 13^c))).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

private lemma prefix_eq (a b c h : ℕ) :
    J a b c h = 3^(a+4)*(11^(b+1)*(13^(c+1)*(17^2*19^(h+1)))) := by
  unfold J factor B;ring

private lemma fixed_ratio (a b c h : ℕ) :
    S a b c h * (2 * (10 * (12 * (289 * 18)))) ≤ J a b c h * (3 * (11 * (13 * (307 * 19)))) := by
  have bound := bound_mul (sigma_bound 3 (a+4) 3 (by decide) (by decide) le_rfl)
    (bound_mul (sigma_bound 11 (b+1) 11 (by decide) (by decide) le_rfl)
      (bound_mul (sigma_bound 13 (c+1) 13 (by decide) (by decide) le_rfl)
        (bound_mul (show 307*289 ≤ 17^2*307 by decide)
          (sigma_bound 19 (h+1) 19 (by decide) (by decide) le_rfl))))
  rw [prefix_eq]
  rw [powerSum_eq_sigma (by decide : Nat.Prime 3),powerSum_eq_sigma (by decide : Nat.Prime 11),
    powerSum_eq_sigma (by decide : Nat.Prime 13),powerSum_eq_sigma (by decide : Nat.Prime 19)] at bound
  exact bound

private lemma total {a b c h x m p i e t : ℕ}
    (xp : x.Prime) (xl : 103 ≤ x) (mp : m.Prime) (ml : x+2 ≤ m)
    (pp : p.Prime) (pl : m+2 ≤ p) :
    sigma 1 (J a b c h * (x^i*(m^e*p^t))) = S a b c h * (sigma 1 (x^i)*(sigma 1 (m^e)*sigma 1 (p^t))) := by
  let l : List (ℕ × ℕ) := [(3,a+4),(11,b+1),(13,c+1),(17,2),(19,h+1),(x,i),(m,e),(p,t)]
  have pr : ∀ w ∈ l, w.1.Prime := by
    simp only [l, List.forall_mem_cons]
    exact ⟨by decide,by decide,by decide,by decide,by decide,xp,mp,pp,by simp⟩
  have pw : l.Pairwise (fun w z => w.1 < z.1) := by
    simp only [l, List.pairwise_cons, List.forall_mem_cons]
    simp; omega
  have eq := sigma_list l pr pw
  simp only [l,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    powerSum_eq_sigma (by decide : Nat.Prime 3),powerSum_eq_sigma (by decide : Nat.Prime 11),
    powerSum_eq_sigma (by decide : Nat.Prime 13),powerSum_eq_sigma (by decide : Nat.Prime 17),
    powerSum_eq_sigma (by decide : Nat.Prime 19)] at eq
  rw [prefix_eq]
  unfold S
  rw [show powerSum 17 2 = 307 by decide] at eq
  simpa only [mul_assoc] using eq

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

private lemma small_factors {p : ℕ} (hp : p.Prime) (pl : 103 ≤ p) : p.Coprime F := by
  rw [F,hp.coprime_iff_not_dvd,hp.dvd_factorial];omega

private lemma exclude {a b c h x m p i e t : ℕ}
    (xp : x.Prime) (xl : 103 ≤ x) (hi : 0 < i)
    (mp : m.Prime) (ml : x+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t) {E : ℕ}
    (bound : J a b c h * (x^i*(m^e*p^t)) < 10^21) (eq : S a b c h * (sigma 1 (x^i)*(sigma 1 (m^e)*sigma 1 (p^t))) = 2*(J a b c h * (x^i*(m^e*p^t))) + E)
    (pos : 0 < E) (ok : check (J a b c h) (S a b c h) E = true) : False := by
  have base : 63602253 ≤ J a b c h := Nat.mul_le_mul_left B (factor_bound a b c h)
  have hj : 0 < J a b c h := by omega
  rw [check, Bool.or_eq_true] at ok
  rcases ok with quick | later
  · exact quick_ok quick hj bound (by rw [mul_assoc 2]; exact eq)
  let v := if S a b c h * 205^3 ≤ 2*J a b c h*204^3 then 205 else 500
  have vlo : 1 < v := by unfold v; split <;> decide
  dsimp only at later
  rw [Bool.and_eq_true,decide_eq_true_eq] at later
  have xu : x < v := geometric xp mp pp ml pl vlo later.1 (by rw [eq];omega)
  have mem : x ∈ List.range' 103 (v-103) := by
    rw [List.mem_range'];exact ⟨x-103,by omega,by omega⟩
  have result := List.all_eq_true.mp later.2 x mem
  rw [Bool.or_eq_true,decide_eq_true_eq] at result
  have all := result.resolve_left (not_not.mpr (small_factors xp xl))
  have xm : x ≤ m^e := (show x ≤ m by omega).trans (Nat.le_self_pow he.ne' _)
  have xp' : x ≤ p^t := (show x ≤ p by omega).trans (Nat.le_self_pow ht.ne' _)
  have size : J a b c h*x^i*x^2 < 10^21 := by
    rw [sq,mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul xm xp'))) bound
  have ub : i < 5 := by
    by_contra! hi'
    have no := (Nat.mul_le_mul (Nat.mul_le_mul base ((Nat.pow_le_pow_left xl 5).trans
      (Nat.pow_le_pow_right xp.pos hi'))) (Nat.pow_le_pow_left xl 2)).trans_lt size
    exact absurd no (by decide)
  have memi : i ∈ List.range' 1 4 := by rw [List.mem_range'];exact ⟨i-1,by omega,by omega⟩
  have test := List.all_eq_true.mp all i memi
  simp only [Bool.or_eq_true,decide_eq_true_eq] at test
  have cp := ((small_factors mp (by omega)).pow_left e).mul_left ((small_factors pp (by omega)).pow_left t)
  have sx : (J a b c h*x^i)*(m^e*p^t) < 10^21 := by rw [mul_assoc];exact bound
  apply project_ok (test.resolve_left (not_le_of_gt size)) (Nat.mul_pos hj (pow_pos xp.pos i)) sx cp
      (s := sigma 1 (m^e) * sigma 1 (p^t))
  simpa only [mul_assoc, powerSum_eq_sigma xp] using eq

private lemma base_coprime {p : ℕ} (hp : p.Prime) (pl : 103 ≤ p) (a b c h : ℕ) : p.Coprime (J a b c h) := by
  have f (q : ℕ) (pos : 0 < q) (hq : q ≤ 19) : p.Coprime q :=
    hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd pos d;omega)
  rw [prefix_eq]
  exact ((f 3 (by decide) (by decide)).pow_right _).mul_right
    (((f 11 (by decide) (by decide)).pow_right _).mul_right
      (((f 13 (by decide) (by decide)).pow_right _).mul_right
        (((f 17 (by decide) (by decide)).pow_right _).mul_right
          ((f 19 (by decide) (by decide)).pow_right _))))

private lemma start (a b c h : ℕ) : Covered (J a b c h).properDivisors 9 (T*factor a b c h) := by
  have r3 : Residues B 3 40 := checkResidues_sound (ds := [1,11]) (by decide +kernel)
  have r11 : Residues B 11 40 := checkResidues_sound (ds := [1,3,9,13,17]) (by decide +kernel)
  have r13 : Residues B 13 40 := checkResidues_sound (ds := [1,3,9,11,17]) (by decide +kernel)
  have r17 : Residues B 17 40 := checkResidues_sound (ds := [1,3,9,11,13]) (by decide +kernel)
  have r19 : Residues B 19 40 := checkResidues_sound (ds := [1,3,9,11,13]) (by decide +kernel)
  have base : Covered (B*1).properDivisors 9 (T*1) := by simpa using covered_base
  have c0 := grow (by decide) (by decide) r17 (by decide) base 1
  have c1 := grow (by positivity) (by decide) r3 (by decide) c0 a
  have c2 := grow (by positivity) (by decide) r11 (by decide) c1 b
  have c3 := grow (by positivity) (by decide) r13 (by decide) c2 c
  exact grow (by positivity) (by decide) r19 (by decide) c3 h

set_option maxHeartbeats 1200000 in
private lemma coverage {a b c h x m p i e t : ℕ}
    (xp : x.Prime) (xl : 103 ≤ x) (hi : 0 < i)
    (mp : m.Prime) (ml : x+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (size : J a b c h * (x^i*(m^e*p^t)) < 10^21) :
    Covered (J a b c h * (x^i*(m^e*p^t))).properDivisors 9 (T*(factor a b c h*(x^i*(m^e*p^t)))) := by
  have v0 := factor_bound a b c h
  have base : 63602253 ≤ J a b c h := Nat.mul_le_mul_left B v0
  have X : 103 ≤ x^i := xl.trans (Nat.le_self_pow hi.ne' x)
  have M : 103 ≤ m^e := (show 103 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)
  have xu : x < 26000 := by
    by_contra! bad
    have a0 (q e : ℕ) (h : x ≤ q) (he : 0 < e) : 26000 ≤ q^e :=
      (bad.trans h).trans (Nat.le_self_pow he.ne' _)
    have no := (Nat.mul_le_mul base (Nat.mul_le_mul (a0 x i le_rfl hi)
      (Nat.mul_le_mul (a0 m e (by omega) he) (a0 p t (by omega) ht)))).trans_lt size
    exact absurd no (by decide)
  have mu : m < 400000 := by
    by_contra! bad
    have no := (Nat.mul_le_mul base (Nat.mul_le_mul X
      (Nat.mul_le_mul (bad.trans (Nat.le_self_pow he.ne' m))
        ((show 400000 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))))).trans_lt size
    exact absurd no (by decide)
  have pu : p < 1500000000 := by
    by_contra! bad
    have no := (Nat.mul_le_mul base (Nat.mul_le_mul X (Nat.mul_le_mul M
      (bad.trans (Nat.le_self_pow ht.ne' p))))).trans_lt size
    exact absurd no (by decide)
  have hJ : 0 < J a b c h := by omega
  have c1 := cover_mul_fresh_pow hJ xp.pos (by decide : 1 ≤ 9)
    (xp.coprime_iff_not_dvd.mp (base_coprime xp xl a b c h)) (start a b c h)
    (by unfold T;omega) i
  have v1 := Nat.mul_le_mul v0 X
  have j1 := Nat.mul_pos hJ (pow_pos xp.pos i)
  have d1 := (base_coprime mp (by omega) a b c h).mul_right
    (((Nat.coprime_primes mp xp).mpr (by omega)).pow_right i)
  have c2 := cover_mul_fresh_pow j1 mp.pos (by decide : 1 ≤ 9)
    (mp.coprime_iff_not_dvd.mp d1) c1 (by rw [mul_assoc T]; unfold T;omega) e
  have v2 := Nat.mul_le_mul v1 M
  have j2 := Nat.mul_pos j1 (pow_pos mp.pos e)
  have d2 := ((base_coprime pp (by omega) a b c h).mul_right
    (((Nat.coprime_primes pp xp).mpr (by omega)).pow_right i)).mul_right
    (((Nat.coprime_primes pp mp).mpr (by omega)).pow_right e)
  have c3 := cover_mul_fresh_pow j2 pp.pos (by decide : 1 ≤ 9)
    (pp.coprime_iff_not_dvd.mp d2) c2 (by unfold T;simp only [mul_assoc] at v2 ⊢;omega) t
  simpa only [mul_assoc] using c3

private lemma exponents {a b c h : ℕ} (size : J a b c h * 103^3 < 10^21) :
    a < 16 ∧ b < 7 ∧ c < 7 ∧ h < 6 := by
  have small : 3^a * 11^b * 13^c * 19^h < 14388511 := by
    rw [show J a b c h * 103^3 = (63602253 * 103^3)*(3^a * 11^b * 13^c * 19^h) by unfold J B factor;ring] at size
    omega
  have pa : 0 < 3^a := by positivity
  have pb : 0 < 11^b := by positivity
  have pc : 0 < 13^c := by positivity
  have ph : 0 < 19^h := by positivity
  have s1 := (Nat.le_mul_of_pos_right _ ph).trans_lt small
  have s2 := (Nat.le_mul_of_pos_right _ pc).trans_lt s1
  refine ⟨?_,?_,?_,?_⟩
  · have u := (Nat.le_mul_of_pos_right _ pb).trans_lt s2
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 3) bad
    omega
  · have u := (Nat.le_mul_of_pos_left _ pa).trans_lt s2
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 11) bad
    omega
  · have u := (Nat.le_mul_of_pos_left _ (Nat.mul_pos pa pb)).trans_lt s1
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 13) bad
    omega
  · have u := (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos pa pb) pc)).trans_lt small
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 19) bad
    omega

set_option maxHeartbeats 1000000 in
private lemma certify {a b c h x m p i e t : ℕ}
    (xp : x.Prime) (xl : 103 ≤ x) (hi : 0 < i)
    (mp : m.Prime) (ml : x+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (size : J a b c h * (x^i*(m^e*p^t)) < 10^21) (hw : (J a b c h * (x^i*(m^e*p^t))).Weird) (ok : Verified) : False := by
  let n := J a b c h * (x^i*(m^e*p^t))
  have ha : n.Abundant := hw.1
  have ab : 2*n < sigma 1 n := by
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    rw [sigma_one_apply]
    unfold Nat.Abundant at ha
    omega
  let E := sigma 1 n - 2*n
  have eq : sigma 1 n = S a b c h * (sigma 1 (x^i)*(sigma 1 (m^e)*sigma 1 (p^t))) := total xp xl mp ml pp pl
  apply hw.2
  apply pp_of_sum ha
  have top : E ≤ T*(factor a b c h*(x^i*(m^e*p^t))) := by
    have bound := bound_mul (fixed_ratio a b c h)
      (bound_mul (sigma_bound x i 103 xp (by decide) xl)
        (bound_mul (sigma_bound m e 103 mp (by decide) (by omega))
          (sigma_bound p t 103 pp (by decide) (by omega))))
    unfold E
    rw [eq]
    unfold n J B T at *
    rw [mul_assoc 3741309] at bound ⊢
    norm_num at bound ⊢
    omega
  by_cases L : 9 ≤ E
  · exact coverage xp xl hi mp ml he pp pl ht size E L top
  have small : J a b c h * 103^3 < 10^21 := by
    rw [show 103^3 = 103*(103*103) by decide]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul (xl.trans (Nat.le_self_pow hi.ne' x))
      (Nat.mul_le_mul ((show 103 ≤ m by omega).trans (Nat.le_self_pow he.ne' m))
        ((show 103 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))))) size
  have ep : 0 < E := Nat.sub_pos_of_lt ab
  obtain ⟨aa,bb,cc,hh⟩ := exponents small
  have good := ok ⟨a,aa⟩ ⟨b,bb⟩ ⟨c,cc⟩ ⟨h,hh⟩
  rw [test,Bool.or_eq_true,decide_eq_true_eq] at good
  have mem : E ∈ [1,2,3,4,5,6,7,8] := by simp;omega
  have done := List.all_eq_true.mp (good.resolve_left (not_le_of_gt small)) E mem
  exfalso
  apply exclude xp xl hi mp ml he pp pl ht size _ ep done
  rw [← eq]
  change sigma 1 n = 2*n+E
  unfold E;omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked : Verified := by decide +kernel

end OddWith17Square19

open OddWith17Square19

set_option maxHeartbeats 2100000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2
  have fixed (w : ℕ × ℕ) {p e : ℕ} (hw : p = w.1) (he : (true : Bool) = true → e = w.2) : w = (p,e) :=
    Prod.ext hw.symm (he rfl).symm
  have pe (w : ℕ × ℕ) {p : ℕ} (hw : p = w.1) {u : ℕ} (he : u ≤ w.2) : ∃ e, w = (p,e+u) :=
    ⟨w.2-u, Prod.ext hw.symm (by dsimp; omega)⟩
  intro closes xs ys hs _
  rcases hs with ⟨hs,ht,hl⟩
  match ys with
  | [(x,i),(m,e),(p,t)] =>
    obtain ⟨xl,_,xp,_,hi,ml,_,mp,_,he,pl,_,pp,_,ht,_⟩ := ht
    cases hs with | cons h3 hs =>
    cases hs with | cons h11 hs =>
    cases hs with | cons h13 hs =>
    cases hs with | cons h17 hs =>
    cases hs with | cons h19 hs =>
    cases hs
    obtain ⟨a,rfl⟩ := pe _ h3.2.1 h3.2.2.1
    obtain ⟨b,rfl⟩ := pe _ h11.2.1 h11.2.2.1
    obtain ⟨c,rfl⟩ := pe _ h13.2.1 h13.2.2.1
    cases fixed _ h17.2.1 h17.2.2.2
    obtain ⟨h,rfl⟩ := pe _ h19.2.1 h19.2.2.1
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    have pack : 3^(a+4)*(11^(b+1)*(13^(c+1)*(17^2*(19^(h+1)*(x^i*(m^e*p^t)))))) =
        J a b c h * (x^i*(m^e*p^t)) := by rw [prefix_eq];ring
    rw [pack]
    intro size weird _
    exact certify xp xl hi mp ml he pp pl ht size weird checked
  | [] => cases hl
  | [_] => cases hl
  | [_,_] => cases hl
  | _ :: _ :: _ :: _ :: _ => simp at hl

