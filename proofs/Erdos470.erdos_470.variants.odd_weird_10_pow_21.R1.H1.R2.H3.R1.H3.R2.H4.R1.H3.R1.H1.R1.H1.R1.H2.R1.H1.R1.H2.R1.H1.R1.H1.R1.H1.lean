import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

-- Credit: @para1lel
/-
# Five further primes from 25 after 3², 11 and 13

The geometric estimates force exponent at least three at 3. The case
with first two primes 29,31 is exactly the premise. Otherwise the
second extra prime is at least 37. The first extra prime v is in
{29,31,37} and the remaining primes are below 53,61,81,620.

Lift [36,89000] from the divisors of 3861v. The ten small missing
sums are excluded by successive modular projections and the upper
bound p/(p−1) on the last prime's abundancy ratio.

The interval and sigma lemmas below are adapted from OMA.Erdos470S15T2:
https://github.com/lefttosolve2/open-math-agents/blob/f011eb41c82c7c2ed1fba6e7105375ad6babd1ee/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1.lean
-/



namespace OddWeirdElevenThirteen25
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

private def B (v : ℕ) := 3861*v
private abbrev T : ℕ := 89000
private def factor (a b c h v : ℕ) := 3^a*11^b*13^c*v^h
private def J (a b c h v : ℕ) := B v * factor a b c h v
private def S (a b c h v : ℕ) :=
  powerSum 3 (a+3)*(powerSum 11 (b+1)*(powerSum 13 (c+1)*powerSum v (h+1)))

private def F := Nat.factorial 36
private def last (N U E lo : ℕ) : Bool :=
  quick N U E || decide (U*lo ≤ 2*N*(lo-1))

private def step (next : ℕ → ℕ → ℕ → ℕ → Bool) (cap N U E lo : ℕ) : Bool :=
  quick N U E || ((List.range' lo (cap-lo)).all fun x =>
    decide (Nat.gcd x F ≠ 1) || (List.range' 1 7).all fun i =>
      decide (10^21 ≤ N*x^i*x) || next (N*x^i) (U*powerSum x i) E (x+2))

private def test (a b c h v : ℕ) :=
  decide (10^21 ≤ J a b c h v * 37^4) ||
    [2,5,6,7,8,18,19,29,32,35].all (fun E =>
      step (step (step last 81) 61) 53 (J a b c h v) (S a b c h v) E (max 37 (v+2)))

private def fixed (a b c : ℕ) :=
  decide (10^21 ≤ 111969 * (3^a*11^b*13^c) * 37^4) ||
    [29,31,37].all fun v => (List.range 7).all fun h => test a b c h v

private abbrev Verified : Prop :=
  ∀ a : Fin 21, ∀ b : Fin 10, ∀ c : Fin 9, fixed a.val b.val c.val = true

private lemma prefix_eq (a b c h v : ℕ) :
    J a b c h v = 3^(a+3)*(11^(b+1)*(13^(c+1)*v^(h+1))) := by
  unfold J B factor;ring

private lemma total {a b c h v x g m p i j k t : ℕ}
    (vp : v.Prime) (vl : 29 ≤ v) (xp : x.Prime) (xl : v+2 ≤ x)
    (gp : g.Prime) (gl : x+2 ≤ g) (mp : m.Prime) (ml : g+2 ≤ m)
    (pp : p.Prime) (pl : m+2 ≤ p) :
    sigma 1 (3^a*(11^(b+1)*(13^(c+1)*(v^(h+1)*(x^i*(g^j*(m^k*p^t))))))) =
    sigma 1 (3^a)*(sigma 1 (11^(b+1))*(sigma 1 (13^(c+1))*(sigma 1 (v^(h+1))*(sigma 1 (x^i)*(sigma 1 (g^j)*(sigma 1 (m^k)*sigma 1 (p^t))))))) := by
  let l : List (ℕ × ℕ) := [(3,a),(11,b+1),(13,c+1),(v,h+1),(x,i),(g,j),(m,k),(p,t)]
  have pr : ∀ w ∈ l, w.1.Prime := by
    simp only [l, List.forall_mem_cons]
    exact ⟨by decide,by decide,by decide,vp,xp,gp,mp,pp,by simp⟩
  have pw : l.Pairwise (fun w z => w.1 < z.1) := by
    simp only [l, List.pairwise_cons, List.forall_mem_cons]
    simp; omega
  have eq := sigma_list l pr pw
  simpa only [l,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using eq

private lemma gap {x : ℕ} (xp : x.Prime) (z : ℕ) (ok : ∀ w : Fin z, 25 ≤ w.val → w.val.Prime → w.val ∈ [29,31,37,41,43,47,53,59])
    (lx : 25 ≤ x) (ux : x < z) : x ∈ [29,31,37,41,43,47,53,59] := ok ⟨x,ux⟩ lx xp

private lemma gaps {x : ℕ} (xp : x.Prime) (lx : 25 ≤ x) :
    29 ≤ x ∧ (31 < x → 37 ≤ x) ∧ (37 < x → 41 ≤ x) ∧ (43 < x → 47 ≤ x) ∧
    (47 < x → 53 ≤ x) ∧ (53 < x → 59 ≤ x) := by
  by_cases ux : x < 59
  · have h := gap xp 59 (by decide) lx ux
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    omega
  omega

private lemma ab_limit {N Y l r : ℕ} (ab : 2*N < Y) (b : Y*l ≤ N*r)
    (lp : 0 < l) (hle : r ≤ 2*l) : False := by
  have no := (Nat.mul_lt_mul_of_pos_right ab lp).trans_le (b.trans (Nat.mul_le_mul_left N hle))
  rw [mul_comm 2 N, mul_assoc] at no
  exact lt_irrefl _ no

set_option maxHeartbeats 1400000 in
private lemma caps {a b c h v x g m p i j k t : ℕ}
    (vp : v.Prime) (vl : 29 ≤ v) (xp : x.Prime) (xl : v+2 ≤ x)
    (gp : g.Prime) (gl : x+2 ≤ g) (mp : m.Prime) (ml : g+2 ≤ m)
    (pp : p.Prime) (pl : m+2 ≤ p) (x37 : 37 ≤ x)
    (ab : 2*(3^(a+3)*(11^(b+1)*(13^(c+1)*(v^(h+1)*(x^i*(g^j*(m^k*p^t))))))) <
      sigma 1 (3^(a+3))*(sigma 1 (11^(b+1))*(sigma 1 (13^(c+1))*(sigma 1 (v^(h+1))*(sigma 1 (x^i)*(sigma 1 (g^j)*(sigma 1 (m^k)*sigma 1 (p^t)))))))) :
    v ≤ 37 ∧ x < 53 ∧ g < 61 ∧ m < 81 ∧ p < 620 := by
  have gg := gaps gp (by omega)
  have mg := gaps mp (by omega)
  have pg := gaps pp (by omega)
  have vg := gaps vp (by omega)
  have xg := gaps xp (by omega)
  refine ⟨?_,?_,?_,?_,?_⟩
  · by_contra! bad
    exact ab_limit ab (bound_mul (sigma_bound 3 (a+3) 3 (by decide) (by decide) (by omega))
      (bound_mul (sigma_bound 11 (b+1) 11 (by decide) (by decide) (by omega))
      (bound_mul (sigma_bound 13 (c+1) 13 (by decide) (by decide) (by omega))
      (bound_mul (sigma_bound v (h+1) 41 vp (by decide) (by omega))
      (bound_mul (sigma_bound x i 43 xp (by decide) (by omega))
      (bound_mul (sigma_bound g j 47 gp (by decide) (by omega))
      (bound_mul (sigma_bound m k 53 mp (by decide) (by omega))
      (sigma_bound p t 59 pp (by decide) (by omega))))))))) (by decide) (by decide)
  · by_contra! bad
    exact ab_limit ab (bound_mul (sigma_bound 3 (a+3) 3 (by decide) (by decide) (by omega))
      (bound_mul (sigma_bound 11 (b+1) 11 (by decide) (by decide) (by omega))
      (bound_mul (sigma_bound 13 (c+1) 13 (by decide) (by decide) (by omega))
      (bound_mul (sigma_bound v (h+1) 29 vp (by decide) (by omega))
      (bound_mul (sigma_bound x i 53 xp (by decide) (by omega))
      (bound_mul (sigma_bound g j 53 gp (by decide) (by omega))
      (bound_mul (sigma_bound m k 53 mp (by decide) (by omega))
      (sigma_bound p t 53 pp (by decide) (by omega))))))))) (by decide) (by decide)
  · by_contra! bad
    exact ab_limit ab (bound_mul (sigma_bound 3 (a+3) 3 (by decide) (by decide) (by omega))
      (bound_mul (sigma_bound 11 (b+1) 11 (by decide) (by decide) (by omega))
      (bound_mul (sigma_bound 13 (c+1) 13 (by decide) (by decide) (by omega))
      (bound_mul (sigma_bound v (h+1) 29 vp (by decide) (by omega))
      (bound_mul (sigma_bound x i 37 xp (by decide) (by omega))
      (bound_mul (sigma_bound g j 61 gp (by decide) (by omega))
      (bound_mul (sigma_bound m k 61 mp (by decide) (by omega))
      (sigma_bound p t 61 pp (by decide) (by omega))))))))) (by decide) (by decide)
  · by_contra! bad
    exact ab_limit ab (bound_mul (sigma_bound 3 (a+3) 3 (by decide) (by decide) (by omega))
      (bound_mul (sigma_bound 11 (b+1) 11 (by decide) (by decide) (by omega))
      (bound_mul (sigma_bound 13 (c+1) 13 (by decide) (by decide) (by omega))
      (bound_mul (sigma_bound v (h+1) 29 vp (by decide) (by omega))
      (bound_mul (sigma_bound x i 37 xp (by decide) (by omega))
      (bound_mul (sigma_bound g j 41 gp (by decide) (by omega))
      (bound_mul (sigma_bound m k 81 mp (by decide) (by omega))
      (sigma_bound p t 81 pp (by decide) (by omega))))))))) (by decide) (by decide)
  · by_contra! bad
    exact ab_limit ab (bound_mul (sigma_bound 3 (a+3) 3 (by decide) (by decide) (by omega))
      (bound_mul (sigma_bound 11 (b+1) 11 (by decide) (by decide) (by omega))
      (bound_mul (sigma_bound 13 (c+1) 13 (by decide) (by decide) (by omega))
      (bound_mul (sigma_bound v (h+1) 29 vp (by decide) (by omega))
      (bound_mul (sigma_bound x i 37 xp (by decide) (by omega))
      (bound_mul (sigma_bound g j 41 gp (by decide) (by omega))
      (bound_mul (sigma_bound m k 43 mp (by decide) (by omega))
      (sigma_bound p t 620 pp (by decide) (by omega))))))))) (by decide) (by decide)

private lemma start {v : ℕ} (vl : v ∈ [29,31,37]) (a b c h : ℕ) :
    Covered (J a b c h v).properDivisors 36 (T*factor a b c h v) := by
  have seed : Covered (B v).properDivisors 36 T := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at vl
    rcases vl with rfl|rfl|rfl
    · exact fun n l u => checkDivSet_sound (specs := [(3,3),(11,1),(13,1),(29,1)])
        (m := B 29) (C := 36) (prefLen := 15) (targetSum := 89631)
        (by decide +kernel) n (by omega) (by unfold T at u;omega)
    · exact fun n l u => checkDivSet_sound (specs := [(3,3),(11,1),(13,1),(31,1)])
        (m := B 31) (C := 30) (prefLen := 15) (targetSum := 95349)
        (by decide +kernel) n (by omega) (by unfold T at u;omega)
    · exact fun n l u => checkDivSet_sound (specs := [(3,3),(11,1),(13,1),(37,1)])
        (m := B 37) (C := 36) (prefLen := 15) (targetSum := 112503)
        (by decide +kernel) n (by omega) (by unfold T at u;omega)
  have base : Covered (B v*1).properDivisors 36 (T*1) := by simpa using seed
  have vl' := vl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at vl'
  have bp : 0 < B v := by unfold B;omega
  have bv : 3861 ∣ B v := dvd_mul_right _ _
  have r3 := residues_mono bv bp (show Residues 3861 3 85 from checkResidues_sound (ds := [1,11]) (by decide +kernel))
  have r11 := residues_mono bv bp (show Residues 3861 11 85 from checkResidues_sound (ds := [1,3,9,13,27]) (by decide +kernel))
  have r13 := residues_mono bv bp (show Residues 3861 13 85 from checkResidues_sound (ds := [1,3,9,11,27,33]) (by decide +kernel))
  have rv : Residues (B v) v 85 := by
    rcases vl' with rfl | rfl | rfl <;>
      exact checkResidues_sound (ds := [1,3,9,11,13,27,33]) (by decide +kernel)
  have grow {X p : ℕ} (xp : 0 < X) (hp : 0 < p) (r : Residues (B v) p 85)
      (size : p*36 + 85 ≤ T+1) (cov : Covered (B v*X).properDivisors 36 (T*X)) (e : ℕ) :
      Covered (B v*(X*p^e)).properDivisors 36 (T*(X*p^e)) := by
    have pos : 0 < B v*X := Nat.mul_pos bp xp
    rw [← mul_assoc, ← mul_assoc]
    exact cover_mul_pow pos hp (residues_mono (dvd_mul_right (B v) X) pos r) cov
      (size.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right T xp) 1)) e
  have c1 := grow (by decide) (by decide) r3 (by decide) base a
  have c2 := grow (by positivity) (by decide) r11 (by decide) c1 b
  have c3 := grow (by positivity) (by decide) r13 (by decide) c2 c
  simpa only [J,factor,one_mul] using grow (by positivity) (by omega) rv (by unfold T;omega) c3 h

private lemma prime_free {p v : ℕ} (pp : p.Prime) (vl : 29 ≤ v) (lo : v+2 ≤ p)
    (a b c h : ℕ) : p.Coprime (J a b c h v) := by
  have f (q : ℕ) (pos : 0 < q) (hq : q ≤ v) : p.Coprime q :=
    pp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd pos d;omega)
  rw [prefix_eq]
  exact ((f 3 (by decide) (by omega)).pow_right _).mul_right
    (((f 11 (by decide) (by omega)).pow_right _).mul_right
      (((f 13 (by decide) (by omega)).pow_right _).mul_right ((f v (by omega) le_rfl).pow_right _)))

private lemma coverage {a b c h v x g m p i j k t : ℕ}
    (vp : v.Prime) (vl : 29 ≤ v) (xp : x.Prime) (xl : v+2 ≤ x)
    (gp : g.Prime) (gl : x+2 ≤ g) (mp : m.Prime) (ml : g+2 ≤ m)
    (pp : p.Prime) (pl : m+2 ≤ p) (vals : v ∈ [29,31,37]) (pu : p < 620) :
    Covered (J a b c h v * (x^i*(g^j*(m^k*p^t)))).properDivisors 36 (T*(factor a b c h v*(x^i*(g^j*(m^k*p^t))))) := by
  have xp0 := xp.pos
  have gp0 := gp.pos
  have mp0 := mp.pos
  have vp0 := vp.pos
  have lead := start vals a b c h
  have fact : 0 < factor a b c h v := by unfold factor;positivity
  have base : 0 < J a b c h v := by unfold J B;positivity
  have d0 := prime_free xp vl (by omega) a b c h
  have room0 := Nat.mul_le_mul_left T (show 1 ≤ factor a b c h v by exact Nat.succ_le_of_lt (by positivity))
  have c0 := cover_mul_fresh_pow (by positivity) xp.pos (by decide : 1 ≤ 36) (xp.coprime_iff_not_dvd.mp d0) lead
    (by simp only [T] at room0 ⊢;omega) i
  have d1 := (prime_free gp vl (by omega) a b c h).mul_right (((Nat.coprime_primes gp xp).mpr (by omega)).pow_right i)
  have room1 := Nat.mul_le_mul_left T (show 1 ≤ factor a b c h v*x^i by exact Nat.succ_le_of_lt (by positivity))
  have c1 := cover_mul_fresh_pow (by positivity) gp.pos (by decide : 1 ≤ 36) (gp.coprime_iff_not_dvd.mp d1) c0
    (by simp only [T,mul_assoc] at room1 ⊢;omega) j
  have d2 := ((prime_free mp vl (by omega) a b c h).mul_right (((Nat.coprime_primes mp xp).mpr (by omega)).pow_right i)).mul_right (((Nat.coprime_primes mp gp).mpr (by omega)).pow_right j)
  have room2 := Nat.mul_le_mul_left T (show 1 ≤ factor a b c h v*x^i*g^j by exact Nat.succ_le_of_lt (by positivity))
  have c2 := cover_mul_fresh_pow (by positivity) mp.pos (by decide : 1 ≤ 36) (mp.coprime_iff_not_dvd.mp d2) c1
    (by simp only [T,mul_assoc] at room2 ⊢;omega) k
  have d3 := (((prime_free pp vl (by omega) a b c h).mul_right (((Nat.coprime_primes pp xp).mpr (by omega)).pow_right i)).mul_right (((Nat.coprime_primes pp gp).mpr (by omega)).pow_right j)).mul_right (((Nat.coprime_primes pp mp).mpr (by omega)).pow_right k)
  have room3 := Nat.mul_le_mul_left T (show 1 ≤ factor a b c h v*x^i*g^j*m^k by exact Nat.succ_le_of_lt (by positivity))
  have c3 := cover_mul_fresh_pow (by positivity) pp.pos (by decide : 1 ≤ 36) (pp.coprime_iff_not_dvd.mp d3) c2
    (by simp only [T,mul_assoc] at room3 ⊢;omega) t
  simpa only [mul_assoc] using c3

private lemma step_sound {N U E lo cap x i z s : ℕ} {f : ℕ → ℕ → ℕ → ℕ → Bool}
    (ok : step f cap N U E lo = true) (xp : x.Prime) (xl : 37 ≤ x) (xb : lo ≤ x) (xu : x < cap)
    (hi : 0 < i) (zx : x ≤ z) (large : 111969*37^3 ≤ N*z)
    (size : N * (x^i*z) < 10^21) (eq : U*(sigma 1 (x^i)*s) = 2*(N*(x^i*z))+E) :
    f (N*x^i) (U*powerSum x i) E (x+2) = true := by
  have Np : 0 < N := Nat.pos_of_mul_pos_right (show 0 < N*z by omega)
  rw [step,Bool.or_eq_true] at ok
  rcases ok with no|rows
  · exact (quick_ok no Np size (by rw [mul_assoc 2];exact eq)).elim
  have mem : x ∈ List.range' lo (cap-lo) := by rw [List.mem_range'];exact ⟨x-lo,by omega,by omega⟩
  have row := List.all_eq_true.mp rows x mem
  rw [Bool.or_eq_true,decide_eq_true_eq] at row
  have cop : x.Coprime F := by rw [F,xp.coprime_iff_not_dvd,xp.dvd_factorial];omega
  have r := row.resolve_left (not_not.mpr cop)
  have il : i < 8 := by
    by_contra! bad
    have no := Nat.mul_le_mul large ((Nat.pow_le_pow_left xl 8).trans (Nat.pow_le_pow_right xp.pos bad))
    rw [show N*z*x^i = N*(x^i*z) by ring] at no
    exact absurd (no.trans_lt size) (by decide)
  have entry := List.all_eq_true.mp r i (show i ∈ List.range' 1 7 by
    rw [List.mem_range'];exact ⟨i-1,by omega,by omega⟩)
  rw [Bool.or_eq_true,decide_eq_true_eq] at entry
  exact entry.resolve_left (not_le_of_gt ((Nat.mul_le_mul_left _ zx).trans_lt (by rw [mul_assoc];exact size)))

private lemma last_sound {N U E lo p t : ℕ} (ok : last N U E lo = true) (pp : p.Prime)
    (lp : 1 < lo) (pl : lo ≤ p) (np : 0 < N) (size : N*p^t < 10^21)
    (eq : U*sigma 1 (p^t) = 2*(N*p^t)+E) (ep : 0 < E) : False := by
  rw [last,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with no | low
  · exact quick_ok no np size (by rw [mul_assoc 2];exact eq)
  have h := bound_mul low (sigma_bound p t lo pp lp.le pl)
  have ab : 2*(N*p^t) < U*sigma 1 (p^t) := by omega
  rw [mul_comm (lo-1) lo, mul_assoc 2] at h
  exact not_lt_of_ge h (Nat.mul_lt_mul_of_pos_right ab (Nat.mul_pos (by omega) (by omega)))

private def divisors : List ℕ := [1,3,9,11,13,27,33]

private lemma small_sum (E : ℕ) (sm : E < 36) (left : E ∉ [2,5,6,7,8,18,19,29,32,35]) :
    ∃ t ⊆ (3861 : ℕ).properDivisors, ∑ d ∈ t, d = E := by
  have test : ∀ e : Fin 36, e.val ∉ [2,5,6,7,8,18,19,29,32,35] →
      (subsetMask divisors).testBit e.val = true := by decide +kernel
  obtain ⟨t,ht,hs⟩ := subsetSum_of_testBit (strictlyInc_nodup (by decide : strictlyInc divisors = true))
    (test ⟨E,sm⟩ left)
  refine ⟨t,?_,hs⟩
  intro d hd
  have valid : ∀ v ∈ divisors, 3861 % v = 0 ∧ v < 3861 := by decide
  have dv := valid d (List.mem_toFinset.mp (ht hd))
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero dv.1,dv.2⟩
set_option maxHeartbeats 900000 in
private lemma exclude {a b c h v x g m p i j k t E : ℕ}
    (vp : v.Prime) (vl : 29 ≤ v) (xp : x.Prime) (xl : v+2 ≤ x)
    (gp : g.Prime) (gl : x+2 ≤ g) (mp : m.Prime) (ml : g+2 ≤ m)
    (pp : p.Prime) (pl : m+2 ≤ p)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (ht : 0 < t)
    (x37 : 37 ≤ x) (xu : x < 53) (gu : g < 61) (mu : m < 81)
    (size : J a b c h v * (x^i*(g^j*(m^k*p^t))) < 10^21)
    (eq : S a b c h v * (sigma 1 (x^i)*(sigma 1 (g^j)*(sigma 1 (m^k)*sigma 1 (p^t)))) = 2*(J a b c h v * (x^i*(g^j*(m^k*p^t))))+E) (ep : 0 < E)
    (ok : step (step (step last 81) 61) 53 (J a b c h v) (S a b c h v) E (max 37 (v+2)) = true) : False := by
  have vp0 := vp.pos
  have xp0 := xp.pos
  have gp0 := gp.pos
  have mp0 := mp.pos
  have pp0 := pp.pos
  have posf : 0 < factor a b c h v := by unfold factor;positivity
  have base : 111969 ≤ J a b c h v := (show 111969 ≤ B v by unfold B;omega).trans (Nat.le_mul_of_pos_right _ posf)
  have Lx : 37 ≤ x^i := (show 37 ≤ x by omega).trans (Nat.le_self_pow hi.ne' _)
  have Lg : 37 ≤ g^j := (show 37 ≤ g by omega).trans (Nat.le_self_pow hj.ne' _)
  have Lm : 37 ≤ m^k := (show 37 ≤ m by omega).trans (Nat.le_self_pow hk.ne' _)
  have Lp : 37 ≤ p^t := (show 37 ≤ p by omega).trans (Nat.le_self_pow ht.ne' _)
  have q1 := step_sound (z := (g^j*(m^k*p^t))) (s := (sigma 1 (g^j)*(sigma 1 (m^k)*sigma 1 (p^t)))) ok xp (by omega) (by omega) xu hi
    (by apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity));exact (show x ≤ g by omega).trans (Nat.le_self_pow hj.ne' _))
    (by have l := (Nat.mul_le_mul base (Nat.mul_le_mul Lg (Nat.mul_le_mul Lm Lp)))
        exact l)
    (by simpa only [mul_assoc] using size)
    (by simpa only [mul_assoc] using eq)
  have q2 := step_sound (z := (m^k*p^t)) (s := (sigma 1 (m^k)*sigma 1 (p^t))) q1 gp (by omega) (by omega) gu hj
    (by apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity));exact (show g ≤ m by omega).trans (Nat.le_self_pow hk.ne' _))
    (by have l := (Nat.mul_le_mul (Nat.mul_le_mul base Lx) (Nat.mul_le_mul Lm Lp))
        exact l)
    (by simpa only [mul_assoc] using size)
    (by simpa only [mul_assoc,powerSum_eq_sigma xp] using eq)
  have q3 := step_sound (z := p^t) (s := sigma 1 (p^t)) q2 mp (by omega) (by omega) mu hk
    (by exact (show m ≤ p by omega).trans (Nat.le_self_pow ht.ne' _))
    (by have l := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul base Lx) Lg) Lp)
        exact l)
    (by simpa only [mul_assoc] using size)
    (by simpa only [mul_assoc,powerSum_eq_sigma xp,powerSum_eq_sigma gp] using eq)
  have j0 : 0 < J a b c h v := by omega
  apply last_sound (t := t) q3 pp (by omega) pl (by positivity) _ _ ep
  · simpa only [mul_assoc] using size
  · simpa only [mul_assoc,powerSum_eq_sigma xp,powerSum_eq_sigma gp,powerSum_eq_sigma mp] using eq

set_option maxRecDepth 4096 in
private lemma exponents {a b c h v : ℕ} (vl : 29 ≤ v) (size : J a b c h v * 37^4 < 10^21) :
    a < 21 ∧ b < 10 ∧ c < 9 ∧ h < 7 ∧ 111969 * (3^a*11^b*13^c) * 37^4 < 10^21 := by
  have cap : B v * factor a b c h v * 37^4 < 10^21 := size
  have small := (Nat.mul_le_mul_right (37^4) (Nat.mul_le_mul_right (factor a b c h v)
    (show 111969 ≤ B v by unfold B;omega))).trans_lt cap
  unfold factor at small
  have pa : 0 < 3^a := by positivity
  have pb : 0 < 11^b := by positivity
  have pc : 0 < 13^c := by positivity
  have pv : 0 < v^h := pow_pos (by omega) _
  have s : 3^a*11^b*13^c*v^h < 4765355492 := by omega
  have s3 := (Nat.le_mul_of_pos_right _ pv).trans_lt s
  have s2 := (Nat.le_mul_of_pos_right _ pc).trans_lt s3
  refine ⟨?_,?_,?_,?_,?_⟩
  · have u := (Nat.le_mul_of_pos_right _ pb).trans_lt s2
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 3) bad
    omega
  · have u := (Nat.le_mul_of_pos_left _ pa).trans_lt s2
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 11) bad
    omega
  · have u := (Nat.le_mul_of_pos_left _ (Nat.mul_pos pa pb)).trans_lt s3
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 13) bad
    omega
  · have u := (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos pa pb) pc)).trans_lt s
    by_contra! bad
    have := (Nat.pow_le_pow_left vl 7).trans (Nat.pow_le_pow_right (by omega : 0 < v) bad)
    omega

  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ pv))).trans_lt small

private lemma abundant {n : ℕ} (hw : n.Weird) : 2*n < sigma 1 n := by
  have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  have ab := hw.1
  rw [sigma_one_apply]
  unfold Nat.Abundant at ab
  omega

private lemma no_square {b c h v x g m p i j k t : ℕ}
    (vp : v.Prime) (vl : 29 ≤ v) (xp : x.Prime) (xl : v+2 ≤ x)
    (gp : g.Prime) (gl : x+2 ≤ g) (mp : m.Prime) (ml : g+2 ≤ m)
    (pp : p.Prime) (pl : m+2 ≤ p) (hw : (3^2*(11^(b+1)*(13^(c+1)*(v^(h+1)*(x^i*(g^j*(m^k*p^t))))))).Weird) : False := by
  have ab := abundant hw
  rw [total vp vl xp xl gp gl mp ml pp pl] at ab
  have xg := gaps xp (by omega)
  have gg := gaps gp (by omega)
  have mg := gaps mp (by omega)
  exact ab_limit ab (bound_mul (show sigma 1 (3^2)*9 ≤ 3^2*13 by rw [powerSum_eq_sigma (by decide : Nat.Prime 3)];decide)
      (bound_mul (sigma_bound 11 (b+1) 11 (by decide) (by decide) (by omega))
      (bound_mul (sigma_bound 13 (c+1) 13 (by decide) (by decide) (by omega))
      (bound_mul (sigma_bound v (h+1) 29 vp (by decide) (by omega))
      (bound_mul (sigma_bound x i 31 xp (by decide) (by omega))
      (bound_mul (sigma_bound g j 37 gp (by decide) (by omega))
      (bound_mul (sigma_bound m k 41 mp (by decide) (by omega))
      (sigma_bound p t 43 pp (by decide) (by omega))))))))) (by decide) (by decide)

set_option maxHeartbeats 1800000 in
private lemma certify {a b c h v x g m p i j k t : ℕ}
    (vp : v.Prime) (vl : 29 ≤ v) (xp : x.Prime) (xl : v+2 ≤ x)
    (gp : g.Prime) (gl : x+2 ≤ g) (mp : m.Prime) (ml : g+2 ≤ m)
    (pp : p.Prime) (pl : m+2 ≤ p)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (ht : 0 < t)
    (x37 : 37 ≤ x)
    (size : J a b c h v * (x^i*(g^j*(m^k*p^t))) < 10^21)
    (hw : (J a b c h v * (x^i*(g^j*(m^k*p^t)))).Weird) (ok : Verified) : False := by
  let n := J a b c h v * (x^i*(g^j*(m^k*p^t)))
  have ab := abundant hw
  have form : n = 3^(a+3)*(11^(b+1)*(13^(c+1)*(v^(h+1)*(x^i*(g^j*(m^k*p^t)))))) := by
    unfold n;rw [prefix_eq];simp only [mul_assoc]
  have aw : 2*n < sigma 1 n := ab
  rw [form,total vp vl xp xl gp gl mp ml pp pl] at aw
  obtain ⟨vu,xu,gu,mu,pu⟩ := caps vp vl xp xl gp gl mp ml pp pl x37 aw
  have vals : v ∈ [29,31,37] := by
    have vg := gap vp 59 (by decide) (by omega) (by omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at vg ⊢
    omega
  have eq : sigma 1 n = S a b c h v * (sigma 1 (x^i)*(sigma 1 (g^j)*(sigma 1 (m^k)*sigma 1 (p^t)))) := by
    rw [form,total vp vl xp xl gp gl mp ml pp pl]
    simp only [powerSum_eq_sigma (by decide : Nat.Prime 3),powerSum_eq_sigma (by decide : Nat.Prime 11),
      powerSum_eq_sigma (by decide : Nat.Prime 13),powerSum_eq_sigma vp,S,mul_assoc]
  let E := sigma 1 n - 2*n
  have ep : 0 < E := Nat.sub_pos_of_lt ab
  apply hw.2
  apply pp_of_sum hw.1
  have top : E ≤ T*(factor a b c h v*(x^i*(g^j*(m^k*p^t)))) := by
    have bound := (bound_mul (sigma_bound 3 (a+3) 3 (by decide) (by decide) (by omega))
      (bound_mul (sigma_bound 11 (b+1) 11 (by decide) (by decide) (by omega))
      (bound_mul (sigma_bound 13 (c+1) 13 (by decide) (by decide) (by omega))
      (bound_mul (sigma_bound v (h+1) 29 vp (by decide) (by omega))
      (bound_mul (sigma_bound x i 37 xp (by decide) (by omega))
      (bound_mul (sigma_bound g j 37 gp (by decide) (by omega))
      (bound_mul (sigma_bound m k 37 mp (by decide) (by omega))
      (sigma_bound p t 37 pp (by decide) (by omega)))))))))
    have b' : sigma 1 n * (2*(10*(12*(28*(36*(36*(36*36))))))) ≤
        n * (3*(11*(13*(29*(37*(37*(37*37))))))) := by
      rw [form,total vp vl xp xl gp gl mp ml pp pl]
      exact bound
    have up : n ≤ 142857 * (factor a b c h v*(x^i*(g^j*(m^k*p^t)))) := by
      unfold n J
      rw [mul_assoc (B v)]
      exact Nat.mul_le_mul_right _ (by unfold B;omega)
    unfold E T
    norm_num at b'
    omega
  by_cases L : 36 ≤ E
  · exact coverage vp vl xp xl gp gl mp ml pp pl vals pu E L top
  by_cases mem : E ∈ [2,5,6,7,8,18,19,29,32,35]
  case neg =>
    obtain ⟨D,hD,hs⟩ := small_sum E (by omega) mem
    have dv : 3861 ∣ n := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    exact ⟨D,Finset.Subset.trans hD (properDivisors_mono dv hw.1.pos),hs⟩
  have vp0 := vp.pos
  have xp0 := xp.pos
  have gp0 := gp.pos
  have mp0 := mp.pos
  have pp0 := pp.pos
  have posf : 0 < factor a b c h v := by unfold factor;positivity
  have base : 111969 ≤ J a b c h v := (show 111969 ≤ B v by unfold B;omega).trans (Nat.le_mul_of_pos_right _ posf)
  have Lx : 37 ≤ x^i := (show 37 ≤ x by omega).trans (Nat.le_self_pow hi.ne' _)
  have Lg : 37 ≤ g^j := (show 37 ≤ g by omega).trans (Nat.le_self_pow hj.ne' _)
  have Lm : 37 ≤ m^k := (show 37 ≤ m by omega).trans (Nat.le_self_pow hk.ne' _)
  have Lp : 37 ≤ p^t := (show 37 ≤ p by omega).trans (Nat.le_self_pow ht.ne' _)
  have small := (Nat.mul_le_mul_left (J a b c h v) (Nat.mul_le_mul Lx (Nat.mul_le_mul Lg
    (Nat.mul_le_mul Lm Lp)))).trans_lt size
  obtain ⟨aa,bb,cc,hh,lb⟩ := exponents vl small
  have good := ok ⟨a,aa⟩ ⟨b,bb⟩ ⟨c,cc⟩
  rw [fixed,Bool.or_eq_true,decide_eq_true_eq] at good
  have hv := List.all_eq_true.mp (good.resolve_left (not_le_of_gt lb)) v vals
  have yes := List.all_eq_true.mp hv h (List.mem_range.mpr hh)
  rw [test,Bool.or_eq_true,decide_eq_true_eq] at yes
  have done := List.all_eq_true.mp (yes.resolve_left (not_le_of_gt small)) E mem
  exfalso
  apply exclude vp vl xp xl gp gl mp ml pp pl hi hj hk ht x37 xu gu mu size _ ep done
  rw [← eq]
  change sigma 1 n = 2*n+E
  unfold E;omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked : Verified := by decide +kernel

end OddWeirdElevenThirteen25

open OddWeirdElevenThirteen25

set_option maxHeartbeats 2100000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1
  have pe (w : ℕ × ℕ) {p : ℕ} (hw : p = w.1) {u : ℕ} (he : u ≤ w.2) : ∃ e, w = (p,e+u) :=
    ⟨w.2-u, Prod.ext hw.symm (by dsimp; omega)⟩
  intro closes prem xs ys hs ordered
  rcases hs with ⟨hs,ht,hl⟩
  match ys with
  | [(v,w),(x,i),(g,j),(m,k),(p,t)] =>
    have hy := ht
    obtain ⟨vlo,_,vp,_,hw,xl,_,xp,_,hi,gl,_,gp,_,hj,ml,_,mp,_,hk,pl,_,pp,_,ht,_⟩ := ht
    have vl := (gaps vp vlo).1
    cases hs with | cons h3 hs =>
    cases hs with | cons h11 hs =>
    cases hs with | cons h13 hs =>
    cases hs
    obtain ⟨A,rfl⟩ := pe _ h3.2.1 h3.2.2.1
    obtain ⟨b,rfl⟩ := pe _ h11.2.1 h11.2.2.1
    obtain ⟨c,rfl⟩ := pe _ h13.2.1 h13.2.2.1
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
    cases A with
    | zero =>
      simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
      intro _ weird _
      exact no_square vp vl xp xl gp gl mp ml pp pl weird
    | succ a =>
      by_cases x37 : 37 ≤ x
      · simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
        have pack : 3^(a.succ+2)*(11^(b+1)*(13^(c+1)*(v^(h+1)*(x^i*(g^j*(m^k*p^t)))))) = J a b c h v*(x^i*(g^j*(m^k*p^t))) := by
          rw [prefix_eq];simp only [mul_assoc,show a.succ+2 = a+3 by omega]
        rw [pack]
        intro size weird _
        exact certify vp vl xp xl gp gl mp ml pp pl hi hj hk ht x37 size weird checked
      have xg := gaps xp (by omega)
      have x31 : x = 31 := by omega
      have v29 : v = 29 := by omega
      subst x v
      apply prem [(3,a.succ+2),(11,b+1),(13,c+1),(29,h+1),(31,i)] [(g,j),(m,k),(p,t)] _ ordered
      refine ⟨?_,hy.2.2.2.2.2.2.2.2.2.2,rfl⟩
      exact .cons ⟨by exact (by decide : Nat.Prime 3),rfl,by dsimp;omega,by simp⟩ (.cons h11 (.cons h13
        (.cons ⟨vp,rfl,hw,by simp⟩ (.cons ⟨xp,rfl,hi,by simp⟩ .nil))))
  | [] => cases hl
  | [_] => cases hl
  | [_,_] => cases hl
  | [_,_,_] => cases hl
  | [_,_,_,_] => cases hl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hl

