import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Credit: @para1lel
/-
# Six further primes from 21 after 3, 5 and 19

Abundancy forces the next prime v to lie in {23,29,31,37}. With a single
factor of 5 it forces v = 23, the following prime 29 or 31, and the last
prime below 216. Otherwise the two cutoff premises constrain the v = 23
case. The remaining proof lifts subset sums of proper divisors starting
at 129. If the last prime p is too large for a full lift, its exponent is
one. The divisor sum of the prefix Q is even and Q is deficient, so the
excess is at most 2Q − 2p. Adding p, or p, 3p and 5p, then suffices.

For smaller excesses the only missing sums are 30 with a single 5, or
2, 10, 14 and possibly 54 otherwise. Project the divisor sum equation
modulo successive prefix divisor sums, pruning by the geometric upper
bound on the abundancy of the remaining prime powers.

The interval and sigma lemmas below are adapted from OMA.Erdos470S15T2:
https://github.com/lefttosolve2/open-math-agents/blob/f011eb41c82c7c2ed1fba6e7105375ad6babd1ee/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1.lean
-/



namespace OddSixAfter19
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

private def B (v a : ℕ) := if a = 0 then 285*v else 1425*v
private def T (a v : ℕ) := if a = 0 then 4800 else if v = 23 then 26450 else 1110*v
private def factor (a b h v : ℕ) := 5^(a-1)*19^b*v^h
private def J (a b h v : ℕ) := B v a * factor a b h v
private def S (a b h v : ℕ) := 4*(powerSum 5 (a+1)*(powerSum 19 (b+1)*powerSum v (h+1)))
private def F := Nat.factorial 28
private def last (N U E lo : ℕ) : Bool :=
  quick N U E || decide (U*lo ≤ 2*N*(lo-1))

private def step (next : ℕ → ℕ → ℕ → ℕ → Bool) (r cap N U E lo : ℕ) : Bool :=
  quick N U E || decide (0 < r ∧ U*lo^r ≤ 2*N*(lo-1)^r) ||
    ((decide (r = 0) || decide (U*cap^r ≤ 2*N*(cap-1)^r)) &&
      (List.range' lo (cap-lo)).all fun x =>
        decide (Nat.gcd x F ≠ 1) || (List.range' 1 7).all fun i =>
          decide (10^21 ≤ N*x^i*x) || next (N*x^i) (U*powerSum x i) E (x+2))

private def scan (a v : ℕ) :=
  step (step (step (step last 2 90) 3 81) (if a ≠ 0 ∧ v = 23 then 0 else 4)
    (if a ≠ 0 ∧ v = 23 then 43 else 70)) (if v = 23 then 0 else 5)
    (if a = 0 then 32 else if v = 23 then 30 else 64)

private def holes (a v : ℕ) := if a = 0 then [30] else if v = 37 then [2,10,14,54] else [2,10,14]
private def lower (a v : ℕ) := if a = 0 then 31 else max 29 (v+2)

private def test (a b h v : ℕ) :=
  decide (10^21 ≤ J a b h v * 29^5) ||
    (holes a v).all fun E => scan a v (J a b h v) (S a b h v) E (lower a v)

private abbrev Verified : Prop :=
  ∀ a : Fin 15, ∀ b : Fin 8, ∀ h : Fin 8,
    ((if a.val = 0 then [23] else [23,29,31,37]).all (test a.val b.val h.val)) = true

private lemma prefix_eq (a b h v : ℕ) : J a b h v = 3^1*(5^(a+1)*(19^(b+1)*v^(h+1))) := by
  cases a with
  | zero => simp only [J, B, factor, if_true, Nat.zero_sub];ring
  | succ a => simp only [J, B, factor, Nat.succ_ne_zero, if_false, Nat.succ_sub_one];ring

private lemma total {a b h v x g k m p i j f e t : ℕ}
    (vp : v.Prime) (vl : 23 ≤ v) (xp : x.Prime) (xl : v+2 ≤ x)
    (gp : g.Prime) (gl : x+2 ≤ g) (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m) (pp : p.Prime) (pl : m+2 ≤ p) :
    sigma 1 (3^1*(5^(a+1)*(19^(b+1)*(v^(h+1)*(x^i*(g^j*(k^f*(m^e*(p^t))))))))) = sigma 1 (3^1)*(sigma 1 (5^(a+1))*(sigma 1 (19^(b+1))*(sigma 1 (v^(h+1))*(sigma 1 (x^i)*(sigma 1 (g^j)*(sigma 1 (k^f)*(sigma 1 (m^e)*(sigma 1 (p^t))))))))) := by
  let l : List (ℕ × ℕ) := [(3,1),(5,a+1),(19,b+1),(v,h+1),(x,i),(g,j),(k,f),(m,e),(p,t)]
  have pr : ∀ w ∈ l, w.1.Prime := by
    simp only [l, List.forall_mem_cons]
    exact ⟨by decide,by decide,by decide,vp,xp,gp,kp,mp,pp,by simp⟩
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
private lemma caps {a b h v x g k m p i j f e t : ℕ}
    (vp : v.Prime) (vl : 23 ≤ v) (xp : x.Prime) (xl : v+2 ≤ x)
    (gp : g.Prime) (gl : x+2 ≤ g) (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m) (pp : p.Prime) (pl : m+2 ≤ p)
    (ab : 2*(3^1*(5^(a+1)*(19^(b+1)*(v^(h+1)*(x^i*(g^j*(k^f*(m^e*(p^t))))))))) < sigma 1 (3^1)*(sigma 1 (5^(a+1))*(sigma 1 (19^(b+1))*(sigma 1 (v^(h+1))*(sigma 1 (x^i)*(sigma 1 (g^j)*(sigma 1 (k^f)*(sigma 1 (m^e)*(sigma 1 (p^t)))))))))) :
    v ≤ 37 ∧ x < 180 ∧ (a = 0 → v = 23 ∧ x ≤ 31 ∧ p < 216) := by
  have xg := gaps xp (by omega)
  have gg := gaps gp (by omega)
  have kg := gaps kp (by omega)
  have mg := gaps mp (by omega)
  have pg := gaps pp (by omega)
  have vg : v = 23 ∨ 25 ≤ v := by
    by_cases hv : v = 24
    · subst v;exact False.elim ((by decide : ¬ Nat.Prime 24) vp)
    omega
  have vg' : v = 23 ∨ v ≥ 29 ∧ (v > 37 → 41 ≤ v) := by
    rcases vg with h|h
    · exact .inl h
    · have := gaps vp h;omega
  refine ⟨?_,?_,?_⟩
  · by_contra! bad
    exact ab_limit ab (bound_mul (show sigma 1 (3^1) * 3 ≤ 3^1 * 4 by rw [powerSum_eq_sigma (by decide : Nat.Prime 3)];decide)
      (bound_mul (sigma_bound 5 (a+1) 5 (by decide) (by decide) (by omega))
      (bound_mul (sigma_bound 19 (b+1) 19 (by decide) (by decide) (by omega))
      (bound_mul (sigma_bound v (h+1) 41 vp (by decide) (by omega))
      (bound_mul (sigma_bound x (i) 43 xp (by decide) (by omega))
      (bound_mul (sigma_bound g (j) 47 gp (by decide) (by omega))
      (bound_mul (sigma_bound k (f) 53 kp (by decide) (by omega))
      (bound_mul (sigma_bound m (e) 59 mp (by decide) (by omega))
      (sigma_bound p (t) 61 pp (by decide) (by omega)))))))))) (by decide) (by decide)
  · by_contra! bad
    exact ab_limit ab (bound_mul (show sigma 1 (3^1) * 3 ≤ 3^1 * 4 by rw [powerSum_eq_sigma (by decide : Nat.Prime 3)];decide)
      (bound_mul (sigma_bound 5 (a+1) 5 (by decide) (by decide) (by omega))
      (bound_mul (sigma_bound 19 (b+1) 19 (by decide) (by decide) (by omega))
      (bound_mul (sigma_bound v (h+1) 23 vp (by decide) (by omega))
      (bound_mul (sigma_bound x (i) 180 xp (by decide) (by omega))
      (bound_mul (sigma_bound g (j) 180 gp (by decide) (by omega))
      (bound_mul (sigma_bound k (f) 180 kp (by decide) (by omega))
      (bound_mul (sigma_bound m (e) 180 mp (by decide) (by omega))
      (sigma_bound p (t) 180 pp (by decide) (by omega)))))))))) (by decide) (by decide)
  · intro ha
    subst a
    refine ⟨?_,?_,?_⟩
    · by_contra! bad
      exact ab_limit ab (bound_mul (show sigma 1 (3^1) * 3 ≤ 3^1 * 4 by rw [powerSum_eq_sigma (by decide : Nat.Prime 3)];decide)
      (bound_mul (show sigma 1 (5^(0+1)) * 5 ≤ 5^(0+1) * 6 by rw [powerSum_eq_sigma (by decide : Nat.Prime 5)];decide)
      (bound_mul (sigma_bound 19 (b+1) 19 (by decide) (by decide) (by omega))
      (bound_mul (sigma_bound v (h+1) 29 vp (by decide) (by omega))
      (bound_mul (sigma_bound x (i) 31 xp (by decide) (by omega))
      (bound_mul (sigma_bound g (j) 37 gp (by decide) (by omega))
      (bound_mul (sigma_bound k (f) 41 kp (by decide) (by omega))
      (bound_mul (sigma_bound m (e) 43 mp (by decide) (by omega))
      (sigma_bound p (t) 47 pp (by decide) (by omega)))))))))) (by decide) (by decide)
    · by_contra! bad
      exact ab_limit ab (bound_mul (show sigma 1 (3^1) * 3 ≤ 3^1 * 4 by rw [powerSum_eq_sigma (by decide : Nat.Prime 3)];decide)
      (bound_mul (show sigma 1 (5^(0+1)) * 5 ≤ 5^(0+1) * 6 by rw [powerSum_eq_sigma (by decide : Nat.Prime 5)];decide)
      (bound_mul (sigma_bound 19 (b+1) 19 (by decide) (by decide) (by omega))
      (bound_mul (sigma_bound v (h+1) 23 vp (by decide) (by omega))
      (bound_mul (sigma_bound x (i) 37 xp (by decide) (by omega))
      (bound_mul (sigma_bound g (j) 41 gp (by decide) (by omega))
      (bound_mul (sigma_bound k (f) 43 kp (by decide) (by omega))
      (bound_mul (sigma_bound m (e) 47 mp (by decide) (by omega))
      (sigma_bound p (t) 53 pp (by decide) (by omega)))))))))) (by decide) (by decide)
    · by_contra! bad
      exact ab_limit ab (bound_mul (show sigma 1 (3^1) * 3 ≤ 3^1 * 4 by rw [powerSum_eq_sigma (by decide : Nat.Prime 3)];decide)
      (bound_mul (show sigma 1 (5^(0+1)) * 5 ≤ 5^(0+1) * 6 by rw [powerSum_eq_sigma (by decide : Nat.Prime 5)];decide)
      (bound_mul (sigma_bound 19 (b+1) 19 (by decide) (by decide) (by omega))
      (bound_mul (sigma_bound v (h+1) 23 vp (by decide) (by omega))
      (bound_mul (sigma_bound x (i) 29 xp (by decide) (by omega))
      (bound_mul (sigma_bound g (j) 31 gp (by decide) (by omega))
      (bound_mul (sigma_bound k (f) 37 kp (by decide) (by omega))
      (bound_mul (sigma_bound m (e) 41 mp (by decide) (by omega))
      (sigma_bound p (t) 216 pp (by decide) (by omega)))))))))) (by decide) (by decide)

private lemma start_one {x : ℕ} (hx : x = 29 ∨ x = 31) (b h i : ℕ) (hi : 0 < i) :
    Covered (J 0 b h 23*x^i).properDivisors 129 (T 0 23*factor 0 b h 23*x^i) := by
  have seed : Covered (6555*x).properDivisors 129 (4800*x) := by
    rcases hx with rfl|rfl
    · exact fun n l u => checkDivSet_sound (specs := [(3,1),(5,1),(19,1),(23,1),(29,1)]) (m := 190095)
        (C := 129) (prefLen := 11) (targetSum := 155505) (by decide +kernel) n l (by omega)
    · exact fun n l u => checkDivSet_sound (specs := [(3,1),(5,1),(19,1),(23,1),(31,1)]) (m := 203205)
        (C := 129) (prefLen := 11) (targetSum := 165435) (by decide +kernel) n l (by omega)
  have bp : 0 < 6555*x := by omega
  have r19 := residues_mono (dvd_mul_right 6555 x) bp (show Residues 6555 19 120 from
    checkResidues_sound (ds := [1,3,5,15,23,69]) (by decide +kernel))
  have r23 := residues_mono (dvd_mul_right 6555 x) bp (show Residues 6555 23 120 from
    checkResidues_sound (ds := [1,3,5,15,19,57]) (by decide +kernel))
  have rx : Residues (6555*x) x 120 := by
    rcases hx with rfl|rfl <;>
      exact checkResidues_sound (ds := [1,3,5,15,19,23,57]) (by decide +kernel)
  have c1 := cover_mul_pow bp (by decide) r19 seed (by omega) b
  have p1 := Nat.mul_pos bp (show 0 < 19^b by positivity)
  have p2 := Nat.mul_pos p1 (show 0 < 23^h by positivity)
  have y := Nat.le_mul_of_pos_right (4800*x) (show 0 < 19^b by positivity)
  have c2 := cover_mul_pow p1 (by decide) (residues_mono (dvd_mul_right _ _) p1 r23) c1 (by omega) h
  have z := Nat.le_mul_of_pos_right (4800*x*19^b) (show 0 < 23^h by positivity)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have c3 := cover_mul_pow p2 (by omega) (residues_mono (dvd_mul_right _ _) p2
    (residues_mono (dvd_mul_right _ _) p1 rx)) c2 (by omega) u
  simp only [J,B,T,factor,if_true,Nat.zero_sub]
  rw [show 285*23*(5^0*19^b*23^h)*x^(u+1) = 6555*x*19^b*23^h*x^u by ring,
    show 4800*(5^0*19^b*23^h)*x^(u+1) = 4800*x*19^b*23^h*x^u by ring]
  exact c3

private lemma start {v a : ℕ} (vl : v ∈ [23,29,31,37]) (ha : a ≠ 0) (b h : ℕ) :
    Covered (J a b h v).properDivisors 129 (T a v*factor a b h v) := by
  have seed : Covered (B v a).properDivisors 129 (T a v) := by
    cases a with
    | zero => contradiction
    | succ a =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at vl
      rcases vl with rfl|rfl|rfl|rfl
      · exact fun n l u => checkDivSet_sound (specs := [(3,1),(5,2),(19,1),(23,1)]) (m := 32775)
          (C := 56) (prefLen := 9) (targetSum := 26745) (by decide +kernel) n (by omega) (by simp [T] at u;omega)
      · exact fun n l u => checkDivSet_sound (specs := [(3,1),(5,2),(19,1),(29,1)]) (m := 41325)
          (C := 37) (prefLen := 8) (targetSum := 33075) (by decide +kernel) n (by omega) (by simp [T] at u;omega)
      · exact fun n l u => checkDivSet_sound (specs := [(3,1),(5,2),(19,1),(31,1)]) (m := 44175)
          (C := 18) (prefLen := 7) (targetSum := 35185) (by decide +kernel) n (by omega) (by simp [T] at u;omega)
      · exact fun n l u => checkDivSet_sound (specs := [(3,1),(5,2),(19,1),(37,1)]) (m := 52725)
          (C := 70) (prefLen := 10) (targetSum := 41515) (by decide +kernel) n (by omega) (by simp [T] at u;omega)
  have base : Covered (B v a*1).properDivisors 129 (T a v*1) := by simpa using seed
  have vl' : v ∈ [23,29,31,37] := vl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at vl'
  have bp : 0 < B v a := by unfold B;split <;> omega
  have bv : 285 ∣ B v a := by unfold B;split <;> exact dvd_mul_of_dvd_left (by decide) _
  have r5 := residues_mono bv bp (show Residues 285 5 120 from checkResidues_sound (ds := [1,3,19]) (by decide +kernel))
  have r19 : Residues (B v a) 19 120 := by
    cases a with
    | zero => contradiction
    | succ a =>
      simp only [B,Nat.succ_ne_zero,if_false]
      rcases vl' with rfl|rfl|rfl|rfl
      · exact checkResidues_sound (ds := [1,3,5,15,23,25,69]) (by decide +kernel)
      · exact checkResidues_sound (ds := [1,3,5,15,25,29]) (by decide +kernel)
      · exact checkResidues_sound (ds := [1,3,5,15,25,31]) (by decide +kernel)
      · exact checkResidues_sound (ds := [1,3,5,15,25,37]) (by decide +kernel)
  have rv : Residues (B v a) v 120 := by
    cases a with
    | zero => contradiction
    | succ a =>
      simp only [B,Nat.succ_ne_zero,if_false]
      rcases vl' with rfl|rfl|rfl|rfl
      · exact checkResidues_sound (ds := [1,3,5,15,19,25]) (by decide +kernel)
      · exact checkResidues_sound (ds := [1,3,5,15,19,25]) (by decide +kernel)
      · exact checkResidues_sound (ds := [1,3,5,15,19,25]) (by decide +kernel)
      · exact checkResidues_sound (ds := [1,3,5,15,19,25,57]) (by decide +kernel)
  have grow {X p : ℕ} (xp : 0 < X) (hp : 0 < p) (r : Residues (B v a) p 120)
      (size : p*129 + 120 ≤ T a v+1) (cov : Covered (B v a*X).properDivisors 129 (T a v*X)) (e : ℕ) :
      Covered (B v a*(X*p^e)).properDivisors 129 (T a v*(X*p^e)) := by
    have pos : 0 < B v a*X := Nat.mul_pos bp xp
    rw [← mul_assoc, ← mul_assoc]
    exact cover_mul_pow pos hp (residues_mono (dvd_mul_right (B v a) X) pos r) cov
      (size.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right (T a v) xp) 1)) e
  have c1 := grow (by decide) (by decide) r5 (by unfold T;split_ifs <;> omega) base (a-1)
  have c2 := grow (by positivity) (by decide) r19 (by unfold T;split_ifs <;> omega) c1 b
  have lim : v*129 + 120 ≤ T a v+1 := by rw [T, if_neg ha];split <;> omega
  simpa only [J,factor,one_mul] using grow (by positivity) (by omega) rv lim c2 h

private lemma prime_free {p v : ℕ} (pp : p.Prime) (vl : 23 ≤ v) (lo : v+2 ≤ p)
    (a b h : ℕ) : p.Coprime (J a b h v) := by
  have f (q : ℕ) (pos : 0 < q) (hq : q ≤ v) : p.Coprime q :=
    pp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd pos d;omega)
  rw [prefix_eq]
  exact ((f 3 (by decide) (by omega)).pow_right _).mul_right
    (((f 5 (by decide) (by omega)).pow_right _).mul_right
      (((f 19 (by decide) (by omega)).pow_right _).mul_right ((f v (by omega) le_rfl).pow_right _)))

private lemma step_sound {N U E lo r cap x i z s : ℕ} {f : ℕ → ℕ → ℕ → ℕ → Bool}
    (ok : step f r cap N U E lo = true) (xp : x.Prime) (xl : 29 ≤ x) (xb : lo ≤ x) (lp : 1 < lo) (hc : 1 < cap)
    (fixed : r = 0 → x < cap)
    (geo : ∀ d, 1 < d → d ≤ x → 0 < r → 2*N*(d-1)^r < U*d^r)
    (hi : 0 < i) (zx : x ≤ z) (large : 6555*29^4 ≤ N*z)
    (size : N * (x^i*z) < 10^21) (eq : U*(sigma 1 (x^i)*s) = 2*(N*(x^i*z))+E) :
    f (N*x^i) (U*powerSum x i) E (x+2) = true := by
  have Np : 0 < N := Nat.pos_of_mul_pos_right (show 0 < N*z by omega)
  rw [step,Bool.or_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,
    Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  rcases ok with (no|low) | ⟨high,rows⟩
  · exact (quick_ok no Np size (by rw [mul_assoc 2];exact eq)).elim
  · exact False.elim ((not_le_of_gt (geo lo lp xb low.1)) low.2)
  have xu : x < cap := by
    by_contra! hu
    have rpos : 0 < r := Nat.pos_of_ne_zero (fun h => not_lt_of_ge hu (fixed h))
    exact (not_le_of_gt (geo cap hc hu rpos)) (high.resolve_left rpos.ne')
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

private lemma geo_mul {N U z s E d r : ℕ} (dp : 1 < d) (_nz : 0 < z)
    (eq : U*s = 2*(N*z)+E) (ep : 0 < E)
    (bound : s*(d-1)^r ≤ z*d^r) : 2*N*(d-1)^r < U*d^r := by
  have big : 2*(N*z) < U*s := by omega
  have h : 2*(N*z)*(d-1)^r < U*(z*d^r) := (Nat.mul_lt_mul_of_pos_right big (pow_pos (show 0 < d-1 by omega) r)).trans_le
    (by rw [mul_assoc U];exact Nat.mul_le_mul_left U bound)
  rw [show 2*(N*z)*(d-1)^r = 2*N*(d-1)^r*z by ring,show U*(z*d^r) = U*d^r*z by ring] at h
  exact Nat.lt_of_mul_lt_mul_right h

set_option maxHeartbeats 2200000 in
private lemma exclude {a b h v x g k m p i j f e t E : ℕ}
    (vp : v.Prime) (vl : 23 ≤ v) (xp : x.Prime) (xl : v+2 ≤ x)
    (gp : g.Prime) (gl : x+2 ≤ g) (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m) (pp : p.Prime) (pl : m+2 ≤ p)
    (hi : 0 < i) (hj : 0 < j) (hf : 0 < f) (he : 0 < e) (ht : 0 < t)
    (xe : a = 0 → x = 31) (x23 : a ≠ 0 → v = 23 → x < 31) (g23 : a ≠ 0 → v = 23 → g < 43)
    (size : J a b h v*(x^i*(g^j*(k^f*(m^e*(p^t))))) < 10^21)
    (eq : S a b h v*(sigma 1 (x^i)*(sigma 1 (g^j)*(sigma 1 (k^f)*(sigma 1 (m^e)*(sigma 1 (p^t)))))) = 2*(J a b h v*(x^i*(g^j*(k^f*(m^e*(p^t))))))+E) (ep : 0 < E)
    (ok : scan a v (J a b h v) (S a b h v) E (lower a v) = true) : False := by
  have v0 := vp.pos
  have x0 := xp.pos
  have g0 := gp.pos
  have k0 := kp.pos
  have m0 := mp.pos
  have p0 := pp.pos
  have x29 := (gaps xp (by omega)).1
  have posf : 0 < factor a b h v := by unfold factor;positivity
  have base : 6555 ≤ J a b h v := (show 6555 ≤ B v a by unfold B;split <;> omega).trans
    (Nat.le_mul_of_pos_right _ posf)
  have Lx : 29 ≤ x^i := (show 29 ≤ x by omega).trans (Nat.le_self_pow hi.ne' _)
  have Lg : 29 ≤ g^j := (show 29 ≤ g by omega).trans (Nat.le_self_pow hj.ne' _)
  have Lk : 29 ≤ k^f := (show 29 ≤ k by omega).trans (Nat.le_self_pow hf.ne' _)
  have Lm : 29 ≤ m^e := (show 29 ≤ m by omega).trans (Nat.le_self_pow he.ne' _)
  have Lp : 29 ≤ p^t := (show 29 ≤ p by omega).trans (Nat.le_self_pow ht.ne' _)
  have x29or : x = 29 ∨ 31 ≤ x := by
    by_cases ex : x = 30
    · subst x;exact False.elim ((by decide : ¬ Nat.Prime 30) xp)
    omega
  unfold scan lower at ok
  have eq0 : (S a b h v)*(sigma 1 (x^i)*(sigma 1 (g^j)*(sigma 1 (k^f)*(sigma 1 (m^e)*(sigma 1 (p^t)))))) = 2*((J a b h v)*(x^i*(g^j*(k^f*(m^e*(p^t))))))+E := by
    simpa only [mul_assoc] using eq
  have q1 := step_sound (z := g^j*(k^f*(m^e*(p^t)))) (s := sigma 1 (g^j)*(sigma 1 (k^f)*(sigma 1 (m^e)*(sigma 1 (p^t))))) ok xp (by omega)
    (by split <;> omega) (by split <;> omega) (by split_ifs <;> decide)
    (by intro f0; split_ifs at f0 ⊢ <;> omega)
    (by intro d dp dl rp
        split_ifs at rp ⊢ <;> try omega
        apply geo_mul dp (by positivity) eq0 ep
        simpa only [show (d-1)^5 = (d-1)*((d-1)*((d-1)*((d-1)*((d-1))))) by ring,show d^5 = d*(d*(d*(d*(d)))) by ring] using
          (bound_mul (sigma_bound x i d xp dp.le (by omega)) (bound_mul (sigma_bound g j d gp dp.le (by omega)) (bound_mul (sigma_bound k f d kp dp.le (by omega)) (bound_mul (sigma_bound m e d mp dp.le (by omega)) (sigma_bound p t d pp dp.le (by omega)))))))
    hi (by apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity));exact (show x ≤ g by omega).trans (Nat.le_self_pow hj.ne' _))
    (by have h := Nat.mul_le_mul base (Nat.mul_le_mul Lg (Nat.mul_le_mul Lk (Nat.mul_le_mul Lm Lp)));exact h)
    (by simpa only [mul_assoc] using size) eq0
  have eq1 : (S a b h v*powerSum x i)*(sigma 1 (g^j)*(sigma 1 (k^f)*(sigma 1 (m^e)*(sigma 1 (p^t))))) = 2*((J a b h v*x^i)*(g^j*(k^f*(m^e*(p^t)))))+E := by
    simpa only [mul_assoc,powerSum_eq_sigma xp] using eq
  have q2 := step_sound (z := k^f*(m^e*(p^t))) (s := sigma 1 (k^f)*(sigma 1 (m^e)*(sigma 1 (p^t)))) q1 gp (by omega)
    (by omega) (by omega) (by split_ifs <;> decide)
    (by intro f0; split_ifs at f0 ⊢; omega)
    (by intro d dp dl rp
        split_ifs at rp ⊢ <;> try omega
        apply geo_mul dp (by positivity) eq1 ep
        simpa only [show (d-1)^4 = (d-1)*((d-1)*((d-1)*((d-1)))) by ring,show d^4 = d*(d*(d*(d))) by ring] using
          (bound_mul (sigma_bound g j d gp dp.le (by omega)) (bound_mul (sigma_bound k f d kp dp.le (by omega)) (bound_mul (sigma_bound m e d mp dp.le (by omega)) (sigma_bound p t d pp dp.le (by omega))))))
    hj (by apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity));exact (show g ≤ k by omega).trans (Nat.le_self_pow hf.ne' _))
    (by have h := Nat.mul_le_mul (Nat.mul_le_mul base Lx) (Nat.mul_le_mul Lk (Nat.mul_le_mul Lm Lp));exact h)
    (by simpa only [mul_assoc] using size) eq1
  have eq2 : (S a b h v*powerSum x i*powerSum g j)*(sigma 1 (k^f)*(sigma 1 (m^e)*(sigma 1 (p^t)))) = 2*((J a b h v*x^i*g^j)*(k^f*(m^e*(p^t))))+E := by
    simpa only [mul_assoc,powerSum_eq_sigma xp,powerSum_eq_sigma gp] using eq
  have q3 := step_sound (z := m^e*(p^t)) (s := sigma 1 (m^e)*(sigma 1 (p^t))) q2 kp (by omega)
    (by omega) (by omega) (by decide)
    (by omega)
    (by intro d dp dl rp
        apply geo_mul dp (by positivity) eq2 ep
        simpa only [show (d-1)^3 = (d-1)*((d-1)*((d-1))) by ring,show d^3 = d*(d*(d)) by ring] using
          (bound_mul (sigma_bound k f d kp dp.le (by omega)) (bound_mul (sigma_bound m e d mp dp.le (by omega)) (sigma_bound p t d pp dp.le (by omega)))))
    hf (by apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity));exact (show k ≤ m by omega).trans (Nat.le_self_pow he.ne' _))
    (by have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul base Lx) Lg) (Nat.mul_le_mul Lm Lp);exact h)
    (by simpa only [mul_assoc] using size) eq2
  have eq3 : (S a b h v*powerSum x i*powerSum g j*powerSum k f)*(sigma 1 (m^e)*(sigma 1 (p^t))) = 2*((J a b h v*x^i*g^j*k^f)*(m^e*(p^t)))+E := by
    simpa only [mul_assoc,powerSum_eq_sigma xp,powerSum_eq_sigma gp,powerSum_eq_sigma kp] using eq
  have q4 := step_sound (z := p^t) (s := sigma 1 (p^t)) q3 mp (by omega)
    (by omega) (by omega) (by decide)
    (by omega)
    (by intro d dp dl rp
        apply geo_mul dp (by positivity) eq3 ep
        simpa only [show (d-1)^2 = (d-1)*((d-1)) by ring,show d^2 = d*(d) by ring] using
          (bound_mul (sigma_bound m e d mp dp.le (by omega)) (sigma_bound p t d pp dp.le (by omega))))
    he (by exact (show m ≤ p by omega).trans (Nat.le_self_pow ht.ne' _))
    (by have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul base Lx) Lg) Lk) Lp;exact h)
    (by simpa only [mul_assoc] using size) eq3
  have j0 : 0 < J a b h v := by omega
  apply last_sound (t := t) q4 pp (by omega) pl (by positivity) _ _ ep
  · simpa only [mul_assoc] using size
  · simpa only [mul_assoc,powerSum_eq_sigma xp,powerSum_eq_sigma gp,powerSum_eq_sigma kp,powerSum_eq_sigma mp] using eq

set_option maxHeartbeats 1300000 in
private lemma bridge {m p T : ℕ} (hm : 1425 < m) (dv : 1425 ∣ m)
    (hp : 29 ≤ p) (hnd : ¬ p ∣ m) (hcov : Covered m.properDivisors 129 T)
    (step : 6*p + 129 ≤ T) (e : ℕ) :
    Covered (m*p^e).properDivisors 129 (T*p^e) := by
  have mp : 0 < m := by omega
  have pp : 0 < p := by omega
  have hres := residues_of_cover pp hnd (by omega : 129+p-1 ≤ T) hcov
  have first : Covered (m*p).properDivisors 129 (T*p) := by
    apply cover_mul mp pp hres hcov
    intro x hx high
    have fresh (v : ℕ) : v*p ∉ m.properDivisors := fun h =>
      hnd (dvd_trans (dvd_mul_left p v) (Nat.mem_properDivisors.mp h).1)
    have ins (v : ℕ) (div : v ∣ 1425) (lt : v ≤ 1425) : v*p ∈ (m*p).properDivisors :=
      Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right (div.trans dv) p,Nat.mul_lt_mul_of_pos_right (lt.trans_lt hm) pp⟩
    have c1 := subsetSumIntervalInsert (fresh 1) hcov (by omega)
    have c3 := subsetSumIntervalInsert (v:=3*p) (by
      have := fresh 3;simp only [Finset.mem_insert,not_or];repeat' first | constructor | assumption | omega) c1 (by omega)
    have c5 := subsetSumIntervalInsert (v:=5*p) (by
      have := fresh 5;simp only [Finset.mem_insert,not_or];repeat' first | constructor | assumption | omega) c3 (by omega)
    have c15 := subsetSumIntervalInsert (v:=15*p) (by
      have := fresh 15;simp only [Finset.mem_insert,not_or];repeat' first | constructor | assumption | omega) c5 (by omega)
    have c19 := subsetSumIntervalInsert (v:=19*p) (by
      have := fresh 19;simp only [Finset.mem_insert,not_or];repeat' first | constructor | assumption | omega) c15 (by omega)
    have c25 := subsetSumIntervalInsert (v:=25*p) (by
      have := fresh 25;simp only [Finset.mem_insert,not_or];repeat' first | constructor | assumption | omega) c19 (by omega)
    have c57 := subsetSumIntervalInsert (v:=57*p) (by
      have := fresh 57;simp only [Finset.mem_insert,not_or];repeat' first | constructor | assumption | omega) c25 (by omega)
    have c75 := subsetSumIntervalInsert (v:=75*p) (by
      have := fresh 75;simp only [Finset.mem_insert,not_or];repeat' first | constructor | assumption | omega) c57 (by omega)
    obtain ⟨u,hu,hs⟩ := c75 x (by omega) (by omega)
    exact ⟨u,hu.trans (Finset.insert_subset (ins 75 (by decide) (by decide))
        (Finset.insert_subset (ins 57 (by decide) (by decide))
        (Finset.insert_subset (ins 25 (by decide) (by decide))
        (Finset.insert_subset (ins 19 (by decide) (by decide))
        (Finset.insert_subset (ins 15 (by decide) (by decide))
        (Finset.insert_subset (ins 5 (by decide) (by decide))
        (Finset.insert_subset (ins 3 (by decide) (by decide))
        (Finset.insert_subset (ins 1 (by decide) (by decide))
        (properDivisors_mono (dvd_mul_right m p) (Nat.mul_pos mp pp)))))))))),hs⟩
  cases e with
  | zero => simpa using hcov
  | succ e =>
    rw [pow_succ', ← mul_assoc, ← mul_assoc]
    apply cover_mul_pow (Nat.mul_pos mp pp) pp
      (residues_mono (dvd_mul_right m p) (Nat.mul_pos mp pp) hres) first
    have := Nat.mul_le_mul_right p (show 175 ≤ T by omega)
    omega

set_option maxHeartbeats 1100000 in
private lemma large_last {Q T p t E : ℕ} (pp : p.Prime) (ht : 0 < t)
    (big : 40000000000 ≤ Q) (room : 129+p ≤ T)
    (ratio : 3*Q ≤ 4*T) (short : T < 2*p+129 → 100*Q ≤ 124*T)
    (large : T < 6*p+129) (sz : Q*p^t < 10^21)
    (df : ∀ d ∈ (Q*p^t).properDivisors, d.Deficient)
    (balance : sigma 1 (Q*p^t) = 2*(Q*p^t)+E)
    (cp : p.Coprime Q) (d4 : 4 ∣ sigma 1 Q) (dv : 1425 ∣ Q)
    (cov : Covered Q.properDivisors 129 T) (el : 129 ≤ E) :
    ∃ u ⊆ (Q*p^t).properDivisors, ∑ d ∈ u, d = E := by
  have one : t = 1 := by
    by_contra! h
    have bound := (Nat.pow_le_pow_left (by omega : 4000000000 ≤ p) 2).trans
      (Nat.pow_le_pow_right pp.pos (by omega : 2 ≤ t))
    have := (Nat.mul_le_mul big bound).trans_lt sz
    exact absurd this (by decide)
  have da := df Q (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _,
    lt_mul_of_one_lt_right (by omega) (one_lt_pow₀ pp.one_lt ht.ne')⟩)
  have ds : sigma 1 Q < 2*Q := by
    rw [sigma_one_apply]
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n:=Q)
    unfold Nat.Deficient at da
    omega
  have gap := Nat.mul_le_mul_right p (show sigma 1 Q+2 ≤ 2*Q by omega)
  subst t
  rw [pow_one, isMultiplicative_sigma.map_mul_of_coprime cp.symm,
    show sigma 1 p = p+1 by simpa [powerSum] using powerSum_eq_sigma pp 1] at balance
  rw [add_mul,mul_assoc 2] at gap
  rw [mul_add,mul_one] at balance
  have pos : 0 < Q*p := Nat.mul_pos (by omega) pp.pos
  have mono := properDivisors_mono (dvd_mul_right Q p) pos
  rw [pow_one]
  have fresh (v : ℕ) : v*p ∉ Q.properDivisors := fun h =>
    pp.coprime_iff_not_dvd.mp cp (dvd_trans (dvd_mul_left p v) (Nat.mem_properDivisors.mp h).1)
  have ins (v : ℕ) (div : v ∣ 1425) (lt : v ≤ 1425) : v*p ∈ (Q*p).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right (div.trans dv) p,Nat.mul_lt_mul_of_pos_right (by omega) pp.pos⟩
  have c1 := subsetSumIntervalInsert (fresh 1) cov (by omega)
  have m1 := Finset.insert_subset (ins 1 (by decide) (by decide)) mono
  by_cases small : T < 2*p+129
  · have := short small
    obtain ⟨u,h,h'⟩ := c1 E el (by omega)
    exact ⟨u,h.trans m1,h'⟩
  have c3 := subsetSumIntervalInsert (v:=3*p) (by
    have := fresh 3;simp only [Finset.mem_insert,not_or];exact ⟨by omega,this⟩) c1 (by omega)
  have c5 := subsetSumIntervalInsert (v:=5*p) (by
    have := fresh 5;simp only [Finset.mem_insert,not_or];exact ⟨by omega,by omega,this⟩) c3 (by omega)
  obtain ⟨u,h,h'⟩ := c5 E el (by omega)
  exact ⟨u,h.trans (Finset.insert_subset (ins 5 (by decide) (by decide))
    (Finset.insert_subset (ins 3 (by decide) (by decide)) m1)),h'⟩

set_option maxHeartbeats 1400000 in
private lemma room {a b h v x g k m p i j f e t : ℕ}
    (vp : v.Prime) (vl : 23 ≤ v) (xp : x.Prime) (xl : v+2 ≤ x)
    (gp : g.Prime) (gl : x+2 ≤ g) (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m) (pp : p.Prime) (pl : m+2 ≤ p)
    (hi : 0 < i) (hj : 0 < j) (hf : 0 < f) (he : 0 < e) (ht : 0 < t)
    (xu : x < 180) (one : a = 0 → v = 23 ∧ x ≤ 31 ∧ p < 216)
    (size : J a b h v*(x^i*(g^j*(k^f*(m^e*(p^t))))) < 10^21) :
    (a ≠ 0 → x*130+129 ≤ T a v*factor a b h v+2) ∧
    (g*130+129 ≤ T a v*factor a b h v*x^i+2) ∧
    (k*130+129 ≤ T a v*factor a b h v*x^i*g^j+2) ∧
    (m*130+129 ≤ T a v*factor a b h v*x^i*g^j*k^f+2) ∧
    (a = 0 → p*130+129 ≤ T a v*factor a b h v*x^i*g^j*k^f*m^e+2) ∧
    (a ≠ 0 → 40000000000 ≤ J a b h v*x^i*g^j*k^f*m^e ∧ p+129 ≤ T a v*factor a b h v*x^i*g^j*k^f*m^e ∧
      (v ≠ 23 → 2*p+129 ≤ T a v*factor a b h v*x^i*g^j*k^f*m^e)) := by
  have v0 := vp.pos
  have x0 := xp.pos
  have g0 := gp.pos
  have k0 := kp.pos
  have m0 := mp.pos
  have p0 := pp.pos
  have x29 := (gaps xp (by omega)).1
  have posf : 0 < factor a b h v := by unfold factor;positivity
  have base : 6555 ≤ J a b h v := (show 6555 ≤ B v a by unfold B;split <;> omega).trans
    (Nat.le_mul_of_pos_right _ posf)
  have Lx : 29 ≤ x^i := (show 29 ≤ x by omega).trans (Nat.le_self_pow hi.ne' _)
  have Lg : 29 ≤ g^j := (show 29 ≤ g by omega).trans (Nat.le_self_pow hj.ne' _)
  have Lk : 29 ≤ k^f := (show 29 ≤ k by omega).trans (Nat.le_self_pow hf.ne' _)
  have Lm : 29 ≤ m^e := (show 29 ≤ m by omega).trans (Nat.le_self_pow he.ne' _)
  have Lp : 29 ≤ p^t := (show 29 ≤ p by omega).trans (Nat.le_self_pow ht.ne' _)
  by_cases ha : a = 0
  · obtain ⟨_,_,pu⟩ := one ha
    have t : T a v = 4800 := by simp [T,ha]
    have b1 := Nat.mul_le_mul_left 4800 (show 29 ≤ factor a b h v*x^i by
      exact le_trans Lx (Nat.le_mul_of_pos_left _ (by positivity)))
    have b2 := Nat.mul_le_mul_left 4800 (show 29 ≤ factor a b h v*x^i*g^j by
      exact le_trans Lg (Nat.le_mul_of_pos_left _ (by positivity)))
    have b3 := Nat.mul_le_mul_left 4800 (show 29 ≤ factor a b h v*x^i*g^j*k^f by
      exact le_trans Lk (Nat.le_mul_of_pos_left _ (by positivity)))
    have b4 := Nat.mul_le_mul_left 4800 (show 29 ≤ factor a b h v*x^i*g^j*k^f*m^e by
      exact le_trans Lm (Nat.le_mul_of_pos_left _ (by positivity)))
    rw [t]
    simp only [← mul_assoc] at b1 b2 b3 b4
    omega
  have bb : 32775 ≤ J a b h v := (show 32775 ≤ B v a by rw [B,if_neg ha];omega).trans
    (Nat.le_mul_of_pos_right _ posf)
  have tl : 26450 ≤ T a v := by rw [T, if_neg ha];split <;> omega
  have room0 := Nat.mul_le_mul tl posf
  have room1 := Nat.mul_le_mul (Nat.mul_le_mul tl posf) Lx
  have room2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul tl posf) Lx) Lg
  have room3 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul tl posf) Lx) Lg) Lk
  have u1 : g < 5800 := by
    by_contra! bad
    have no := (Nat.mul_le_mul bb (Nat.mul_le_mul Lx (Nat.mul_le_mul ((show 5800 ≤ g by omega).trans (Nat.le_self_pow hj.ne' _)) (Nat.mul_le_mul ((show 5800 ≤ k by omega).trans (Nat.le_self_pow hf.ne' _)) (Nat.mul_le_mul ((show 5800 ≤ m by omega).trans (Nat.le_self_pow he.ne' _)) ((show 5800 ≤ p by omega).trans (Nat.le_self_pow ht.ne' _))))))).trans_lt size
    exact absurd no (by decide)
  have u2 : k < 34000 := by
    by_contra! bad
    have no := (Nat.mul_le_mul bb (Nat.mul_le_mul Lx (Nat.mul_le_mul Lg (Nat.mul_le_mul ((show 34000 ≤ k by omega).trans (Nat.le_self_pow hf.ne' _)) (Nat.mul_le_mul ((show 34000 ≤ m by omega).trans (Nat.le_self_pow he.ne' _)) ((show 34000 ≤ p by omega).trans (Nat.le_self_pow ht.ne' _))))))).trans_lt size
    exact absurd no (by decide)
  have u3 : m < 1200000 := by
    by_contra! bad
    have no := (Nat.mul_le_mul bb (Nat.mul_le_mul Lx (Nat.mul_le_mul Lg (Nat.mul_le_mul Lk (Nat.mul_le_mul ((show 1200000 ≤ m by omega).trans (Nat.le_self_pow he.ne' _)) ((show 1200000 ≤ p by omega).trans (Nat.le_self_pow ht.ne' _))))))).trans_lt size
    exact absurd no (by decide)
  have gg := gaps gp (by omega)
  have kg := gaps kp (by omega)
  have mg := gaps mp (by omega)
  have xl' : x = 29 ∨ x ≥ 31 := by
    by_cases h : x = 30
    · subst x;exact False.elim ((by decide : ¬ Nat.Prime 30) xp)
    omega
  have yl : 29*31*37*41 ≤ factor a b h v*x^i*g^j*k^f*m^e := by
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Lx.trans (Nat.le_mul_of_pos_left _ posf))
      ((show 31 ≤ g by omega).trans (Nat.le_self_pow hj.ne' _)))
      ((show 37 ≤ k by omega).trans (Nat.le_self_pow hf.ne' _)))
      ((show 41 ≤ m by omega).trans (Nat.le_self_pow he.ne' _))
  have pr := Nat.mul_le_mul tl yl
  have q : J a b h v*x^i*g^j*k^f*m^e = B v a * (factor a b h v*x^i*g^j*k^f*m^e) := by simp only [J,mul_assoc]
  have low : 40000000000 ≤ J a b h v*x^i*g^j*k^f*m^e := by
    rw [q];have := Nat.mul_le_mul (show 32775 ≤ B v a by rw [B,if_neg ha];omega) yl;omega
  have ps := (Nat.mul_le_mul low (Nat.le_self_pow ht.ne' p)).trans_lt (by simpa only [mul_assoc] using size)
  simp only [← mul_assoc] at pr
  refine ⟨by omega,by omega,by omega,by omega,by omega,fun _ => ⟨low,by omega,?_⟩⟩
  intro nv
  have v29 : 29 ≤ v := by
    apply (gaps vp _).1
    by_cases hv : v = 24
    · subst v;exact False.elim ((by decide : ¬ Nat.Prime 24) vp)
    omega
  have yl' : 31*37*41*43 ≤ factor a b h v*x^i*g^j*k^f*m^e := by
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (((show 31 ≤ x by omega).trans
      (Nat.le_self_pow hi.ne' _)).trans (Nat.le_mul_of_pos_left _ posf))
      ((show 37 ≤ g by omega).trans (Nat.le_self_pow hj.ne' _)))
      ((show 41 ≤ k by omega).trans (Nat.le_self_pow hf.ne' _)))
      ((show 43 ≤ m by omega).trans (Nat.le_self_pow he.ne' _))
  have L := Nat.mul_le_mul tl yl'
  simp only [← mul_assoc] at L
  omega

set_option maxHeartbeats 2000000 in
private lemma coverage {a b h v x g k m p i j f e t E : ℕ}
    (vp : v.Prime) (vl : 23 ≤ v) (xp : x.Prime) (xl : v+2 ≤ x)
    (gp : g.Prime) (gl : x+2 ≤ g) (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m) (pp : p.Prime) (pl : m+2 ≤ p)
    (hi : 0 < i) (hj : 0 < j) (hf : 0 < f) (he : 0 < e) (ht : 0 < t)
    (vals : v ∈ [23,29,31,37]) (xu : x < 180) (one : a = 0 → v = 23 ∧ x ≤ 31 ∧ p < 216)
    (size : J a b h v*(x^i*(g^j*(k^f*(m^e*(p^t))))) < 10^21)
    (eq : sigma 1 (J a b h v*(x^i*(g^j*(k^f*(m^e*(p^t)))))) = 2*(J a b h v*(x^i*(g^j*(k^f*(m^e*(p^t))))))+E)
    (df : ∀ d ∈ (J a b h v*(x^i*(g^j*(k^f*(m^e*(p^t)))))).properDivisors, d.Deficient)
    (top : E ≤ T a v*factor a b h v*x^i*g^j*k^f*m^e*p^t) (el : 129 ≤ E) :
    ∃ u ⊆ (J a b h v*(x^i*(g^j*(k^f*(m^e*(p^t)))))).properDivisors, ∑ d ∈ u, d = E := by
  have v0 := vp.pos
  have x0 := xp.pos
  have g0 := gp.pos
  have k0 := kp.pos
  have m0 := mp.pos
  have p0 := pp.pos
  have x29 := (gaps xp (by omega)).1
  have posf : 0 < factor a b h v := by unfold factor;positivity
  have base : 6555 ≤ J a b h v := (show 6555 ≤ B v a by unfold B;split <;> omega).trans
    (Nat.le_mul_of_pos_right _ posf)
  have Lx : 29 ≤ x^i := (show 29 ≤ x by omega).trans (Nat.le_self_pow hi.ne' _)
  have Lg : 29 ≤ g^j := (show 29 ≤ g by omega).trans (Nat.le_self_pow hj.ne' _)
  have Lk : 29 ≤ k^f := (show 29 ≤ k by omega).trans (Nat.le_self_pow hf.ne' _)
  have Lm : 29 ≤ m^e := (show 29 ≤ m by omega).trans (Nat.le_self_pow he.ne' _)
  have Lp : 29 ≤ p^t := (show 29 ≤ p by omega).trans (Nat.le_self_pow ht.ne' _)
  have j0 : 0 < J a b h v := by omega
  obtain ⟨r0,r1,r2,r3,r4,r5⟩ := room vp vl xp xl gp gl kp kl mp ml pp pl hi hj hf he ht xu one size
  have d0 := prime_free xp vl (by omega) a b h
  have c0 : Covered (J a b h v*x^i).properDivisors 129 (T a v*factor a b h v*x^i) := by
    by_cases ha : a = 0
    · obtain ⟨rfl,xu',_⟩ := one ha
      subst a
      have xx : x = 29 ∨ x = 31 := by
        by_cases h : x = 30
        · subst x;exact False.elim ((by decide : ¬ Nat.Prime 30) xp)
        omega
      exact start_one xx b h i hi
    exact cover_mul_fresh_pow j0 xp.pos (by decide : 1 ≤ 129) (xp.coprime_iff_not_dvd.mp d0)
      (start vals ha b h) (r0 ha) i
  have d1 := (prime_free gp vl (by omega) a b h).mul_right (((Nat.coprime_primes gp xp).mpr (by omega)).pow_right i)
  have c1 := cover_mul_fresh_pow (by positivity) gp.pos (by decide : 1 ≤ 129)
    (gp.coprime_iff_not_dvd.mp d1) c0 r1 j
  have d2 := ((prime_free kp vl (by omega) a b h).mul_right (((Nat.coprime_primes kp xp).mpr (by omega)).pow_right i)).mul_right (((Nat.coprime_primes kp gp).mpr (by omega)).pow_right j)
  have c2 := cover_mul_fresh_pow (by positivity) kp.pos (by decide : 1 ≤ 129)
    (kp.coprime_iff_not_dvd.mp d2) c1 r2 f
  have d3 := (((prime_free mp vl (by omega) a b h).mul_right (((Nat.coprime_primes mp xp).mpr (by omega)).pow_right i)).mul_right (((Nat.coprime_primes mp gp).mpr (by omega)).pow_right j)).mul_right (((Nat.coprime_primes mp kp).mpr (by omega)).pow_right f)
  have c3 := cover_mul_fresh_pow (by positivity) mp.pos (by decide : 1 ≤ 129)
    (mp.coprime_iff_not_dvd.mp d3) c2 r3 e
  have d4 := ((((prime_free pp vl (by omega) a b h).mul_right (((Nat.coprime_primes pp xp).mpr (by omega)).pow_right i)).mul_right (((Nat.coprime_primes pp gp).mpr (by omega)).pow_right j)).mul_right (((Nat.coprime_primes pp kp).mpr (by omega)).pow_right f)).mul_right (((Nat.coprime_primes pp mp).mpr (by omega)).pow_right e)
  have pack : J a b h v*(x^i*(g^j*(k^f*(m^e*(p^t))))) = J a b h v*x^i*g^j*k^f*m^e*p^t := by simp only [mul_assoc]
  rw [pack] at size eq df ⊢
  by_cases ha : a = 0
  · exact cover_mul_fresh_pow (by positivity) pp.pos (by decide : 1 ≤ 129)
      (pp.coprime_iff_not_dvd.mp d4) c3 (r4 ha) t E el top
  obtain ⟨big,pr,short⟩ := r5 ha
  have packed : J a b h v*x^i*g^j*k^f*m^e = 1425*v*(factor a b h v*x^i*g^j*k^f*m^e) := by simp only [J,B,if_neg ha,mul_assoc]
  have dv : 1425 ∣ J a b h v*x^i*g^j*k^f*m^e := by rw [packed,mul_assoc];exact dvd_mul_right _ _
  by_cases step : 6*p+129 ≤ T a v*factor a b h v*x^i*g^j*k^f*m^e
  · exact bridge (by omega) dv (by omega) (pp.coprime_iff_not_dvd.mp d4) c3 step t E el top
  have four : 4 ∣ sigma 1 (J a b h v*x^i*g^j*k^f*m^e) := by
    have calcP := total (a:=a) (b:=b) (h:=h) (i:=i) (j:=j) (f:=f) (e:=e) (t:=0) vp vl xp xl gp gl kp kl mp ml pp pl
    simp only [pow_zero,mul_one,show sigma 1 (3^1) = 4 by rw [powerSum_eq_sigma (by decide : Nat.Prime 3)];decide,
      show sigma 1 1 = 1 by simp] at calcP
    rw [prefix_eq]
    simp only [mul_assoc]
    rw [calcP]
    exact dvd_mul_right _ _
  have tp : 3*(J a b h v*x^i*g^j*k^f*m^e) ≤ 4*(T a v*factor a b h v*x^i*g^j*k^f*m^e) := by
    have rat : 3*(1425*v) ≤ 4*T a v := by rw [T,if_neg ha];split <;> omega
    rw [packed];simpa only [mul_assoc] using Nat.mul_le_mul_right (factor a b h v*x^i*g^j*k^f*m^e) rat
  refine large_last pp ht big (by omega) tp ?_ (by omega) size df eq d4 four dv c3 el
  intro lt
  have ev : v = 23 := by by_contra bad;specialize short bad;omega
  have rat : 100*(1425*v) ≤ 124*T a v := by rw [T,if_neg ha,if_pos ev,ev];decide
  rw [packed];simpa only [mul_assoc] using Nat.mul_le_mul_right (factor a b h v*x^i*g^j*k^f*m^e) rat

private lemma exponents {a b h v : ℕ} (vl : 23 ≤ v) (size : J a b h v * 29^5 < 10^21) :
    a < 15 ∧ b < 8 ∧ h < 8 := by
  have bound : 6555*5^a*19^b*v^h*29^5 < 10^21 := by
    have eq : J a b h v = 285*v*5^a*19^b*v^h := by rw [prefix_eq];ring
    rw [eq] at size
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (show 6555 ≤ 285*v by omega))))).trans_lt size
  have pv : 0 < v^h := pow_pos (by omega) _
  have pa : 0 < 5^a := by positivity
  have pb : 0 < 19^b := by positivity
  have uv : 6555*5^a*19^b*v^h < 48760000000000 := by omega
  have ub := (Nat.le_mul_of_pos_right _ pv).trans_lt uv
  have ua := (Nat.le_mul_of_pos_right _ pb).trans_lt ub
  refine ⟨?_,?_,?_⟩
  · by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 5) bad;omega
  · by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 19) bad
    have := Nat.mul_le_mul_right (19^b) (show 6555 ≤ 6555*5^a by omega);omega
  · by_contra! bad
    have := (Nat.pow_le_pow_left vl 8).trans (Nat.pow_le_pow_right (by omega : 0 < v) bad)
    have := Nat.mul_le_mul_right (v^h) (show 6555 ≤ 6555*5^a*19^b by
      exact (Nat.le_mul_of_pos_right _ pa).trans (Nat.le_mul_of_pos_right _ pb));omega

private lemma small_check {B E : ℕ} (ds : List ℕ) (sm : E < 129)
    (cond : ℕ → Prop) (hc : cond E)
    (valid : ∀ d ∈ ds, B % d = 0 ∧ d < B) (sorted : strictlyInc ds = true)
    (complete : ∀ e : Fin 129, cond e.val → (subsetMask ds).testBit e.val = true) :
    ∃ u ⊆ B.properDivisors, ∑ d ∈ u, d = E := by
  obtain ⟨u,hu,hs⟩ := subsetSum_of_testBit (strictlyInc_nodup sorted) (complete ⟨E,sm⟩ hc)
  refine ⟨u,?_,hs⟩
  intro d hd
  have dv := valid d (List.mem_toFinset.mp (hu hd))
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero dv.1,dv.2⟩

set_option maxHeartbeats 1400000 in
private lemma small {a v x E : ℕ} (sm : E < 129) (vals : v ∈ [23,29,31,37])
    (one : a = 0 → v = 23 ∧ (x = 29 ∨ x = 31))
    (em : E%4 = 2) (em' : a = 0 → E%12 = 6)
    (left : ¬(E ∈ holes a v ∧ (a = 0 → x = 31))) :
    ∃ u ⊆ (if a = 0 then (6555:ℕ)*x else 1425*v).properDivisors, ∑ d ∈ u, d = E := by
  by_cases ha : a = 0
  · rw [if_pos ha]
    obtain ⟨rfl,hx⟩ := one ha
    specialize em' ha
    simp only [holes,if_pos ha, List.mem_singleton] at left
    rcases hx with rfl|rfl
    · exact small_check [1,3,5,15,19,23,29,57,69,87,95,115] sm (fun e => e%12 = 6)
        (by omega) (by decide +kernel) (by decide) (by decide +kernel)
    · exact small_check [1,3,5,15,19,23,31,57,69,93,95,115] sm (fun e => e%12 = 6 ∧ e ≠ 30)
        (by omega) (by decide +kernel) (by decide) (by decide +kernel)
  rw [if_neg ha]
  simp [holes,ha] at left
  simp only [List.mem_cons,List.not_mem_nil,or_false] at vals
  rcases vals with rfl|rfl|rfl|rfl
  · exact small_check [1,3,5,15,19,23,25,57,69,75,95,115] sm
      (fun e => e%4 = 2 ∧ e ≠ 2 ∧ e ≠ 10 ∧ e ≠ 14) (by simp at left;omega)
      (by decide +kernel) (by decide) (by decide +kernel)
  · exact small_check [1,3,5,15,19,25,29,57,75,87,95] sm
      (fun e => e%4 = 2 ∧ e ≠ 2 ∧ e ≠ 10 ∧ e ≠ 14) (by simp at left;omega)
      (by decide +kernel) (by decide) (by decide +kernel)
  · exact small_check [1,3,5,15,19,25,31,57,75,93,95] sm
      (fun e => e%4 = 2 ∧ e ≠ 2 ∧ e ≠ 10 ∧ e ≠ 14) (by simp at left;omega)
      (by decide +kernel) (by decide) (by decide +kernel)
  · exact small_check [1,3,5,15,19,25,37,57,75,95,111] sm
      (fun e => e%4 = 2 ∧ e ≠ 2 ∧ e ≠ 10 ∧ e ≠ 14 ∧ e ≠ 54) (by simp at left;omega)
      (by decide +kernel) (by decide) (by decide +kernel)

private lemma abundant {n : ℕ} (hw : n.Weird) : 2*n < sigma 1 n := by
  have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  have ab := hw.1
  rw [sigma_one_apply]
  unfold Nat.Abundant at ab
  omega

set_option maxHeartbeats 1000000 in
private lemma control {a b h v x g k m p i j f e t : ℕ}
    (vp : v.Prime) (vl : 23 ≤ v) (xp : x.Prime) (xl : v+2 ≤ x)
    (gp : g.Prime) (gl : x+2 ≤ g) (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m) (pp : p.Prime) (pl : m+2 ≤ p)
    (vu : v ≤ 37) (one : a = 0 → v = 23)
    (form : sigma 1 (J a b h v*(x^i*(g^j*(k^f*(m^e*(p^t)))))) = sigma 1 (3^1)*(sigma 1 (5^(a+1))*(sigma 1 (19^(b+1))*(sigma 1 (v^(h+1))*(sigma 1 (x^i)*(sigma 1 (g^j)*(sigma 1 (k^f)*(sigma 1 (m^e)*(sigma 1 (p^t)))))))))) :
    sigma 1 (J a b h v*(x^i*(g^j*(k^f*(m^e*(p^t)))))) - 2*(J a b h v*(x^i*(g^j*(k^f*(m^e*(p^t)))))) ≤ T a v*factor a b h v*x^i*g^j*k^f*m^e*p^t := by
  have xg := gaps xp (by omega)
  have gg := gaps gp (by omega)
  have kg := gaps kp (by omega)
  have mg := gaps mp (by omega)
  have bound := (bound_mul (show sigma 1 (3^1) * 3 ≤ 3^1 * 4 by rw [powerSum_eq_sigma (by decide : Nat.Prime 3)];decide)
      (bound_mul (sigma_bound 5 (a+1) 5 (by decide) (by decide) (by omega))
      (bound_mul (sigma_bound 19 (b+1) 19 (by decide) (by decide) (by omega))
      (bound_mul (sigma_bound v (h+1) 23 vp (by decide) (by omega))
      (bound_mul (sigma_bound x (i) 29 xp (by decide) (by omega))
      (bound_mul (sigma_bound g (j) 31 gp (by decide) (by omega))
      (bound_mul (sigma_bound k (f) 37 kp (by decide) (by omega))
      (bound_mul (sigma_bound m (e) 41 mp (by decide) (by omega))
      (sigma_bound p (t) 43 pp (by decide) (by omega))))))))))
  have l : J a b h v*(x^i*(g^j*(k^f*(m^e*(p^t))))) = 3^1*(5^(a+1)*(19^(b+1)*(v^(h+1)*(x^i*(g^j*(k^f*(m^e*(p^t)))))))) := by rw [prefix_eq];simp only [mul_assoc]
  rw [← form,← l] at bound
  have aux : B v a ≤ 4*T a v := by
    rw [B,T];by_cases z : a = 0
    · specialize one z;rw [if_pos z,if_pos z];omega
    · rw [if_neg z,if_neg z];split <;> omega
  have ub : J a b h v*(x^i*(g^j*(k^f*(m^e*(p^t))))) ≤ 4*(T a v*factor a b h v*x^i*g^j*k^f*m^e*p^t) := by
    simpa only [J,mul_assoc] using Nat.mul_le_mul_right (factor a b h v*x^i*g^j*k^f*m^e*p^t) aux
  norm_num only [Nat.reduceSub,Nat.reduceMul] at bound
  omega

set_option maxHeartbeats 2500000 in
private lemma certify {a b h v x g k m p i j f e t : ℕ}
    (vp : v.Prime) (vl : 23 ≤ v) (xp : x.Prime) (xl : v+2 ≤ x)
    (gp : g.Prime) (gl : x+2 ≤ g) (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m) (pp : p.Prime) (pl : m+2 ≤ p)
    (hi : 0 < i) (hj : 0 < j) (hf : 0 < f) (he : 0 < e) (ht : 0 < t)
    (x23 : a ≠ 0 → v = 23 → x < 31) (g23 : a ≠ 0 → v = 23 → g < 43)
    (size : J a b h v*(x^i*(g^j*(k^f*(m^e*(p^t))))) < 10^21) (hw : (J a b h v*(x^i*(g^j*(k^f*(m^e*(p^t)))))).Weird)
    (df : ∀ d ∈ (J a b h v*(x^i*(g^j*(k^f*(m^e*(p^t)))))).properDivisors, d.Deficient) (ok : Verified) : False := by
  let n := J a b h v*(x^i*(g^j*(k^f*(m^e*(p^t)))))
  have form : n = 3^1*(5^(a+1)*(19^(b+1)*(v^(h+1)*(x^i*(g^j*(k^f*(m^e*(p^t)))))))) := by unfold n;rw [prefix_eq];simp only [mul_assoc]
  have sig : sigma 1 n = sigma 1 (3^1)*(sigma 1 (5^(a+1))*(sigma 1 (19^(b+1))*(sigma 1 (v^(h+1))*(sigma 1 (x^i)*(sigma 1 (g^j)*(sigma 1 (k^f)*(sigma 1 (m^e)*(sigma 1 (p^t))))))))) := by rw [form,total vp vl xp xl gp gl kp kl mp ml pp pl]
  have ab : 2*n < sigma 1 n := abundant hw
  have aw := ab
  rw [sig, form] at aw
  obtain ⟨vu,xu,one⟩ := caps vp vl xp xl gp gl kp kl mp ml pp pl aw
  have vals : v ∈ [23,29,31,37] := by
    by_cases u : v < 25
    · by_cases h : v = 24
      · subst v;exact False.elim ((by decide : ¬ Nat.Prime 24) vp)
      simp;omega
    have vg := gap vp 59 (by decide) (by omega) (by omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at vg ⊢
    omega
  have eq : sigma 1 n = S a b h v*(sigma 1 (x^i)*(sigma 1 (g^j)*(sigma 1 (k^f)*(sigma 1 (m^e)*(sigma 1 (p^t)))))) := by
    rw [sig]
    simp only [powerSum_eq_sigma (by decide : Nat.Prime 3),powerSum_eq_sigma (by decide : Nat.Prime 5),
      powerSum_eq_sigma (by decide : Nat.Prime 19),powerSum_eq_sigma vp,S,mul_assoc]
    rfl
  let E := sigma 1 n - 2*n
  have ep : 0 < E := Nat.sub_pos_of_lt ab
  have bal : sigma 1 n = 2*n+E := by unfold E;omega
  apply hw.2
  apply pp_of_sum hw.1
  by_cases el : 129 ≤ E
  · exact coverage vp vl xp xl gp gl kp kl mp ml pp pl hi hj hf he ht vals xu one size bal df
      (control vp vl xp xl gp gl kp kl mp ml pp pl vu (fun z => (one z).1) sig) el
  have v0 := vp.pos
  have x0 := xp.pos
  have g0 := gp.pos
  have k0 := kp.pos
  have m0 := mp.pos
  have p0 := pp.pos
  have x29 := (gaps xp (by omega)).1
  have posf : 0 < factor a b h v := by unfold factor;positivity
  have base : 6555 ≤ J a b h v := (show 6555 ≤ B v a by unfold B;split <;> omega).trans
    (Nat.le_mul_of_pos_right _ posf)
  have Lx : 29 ≤ x^i := (show 29 ≤ x by omega).trans (Nat.le_self_pow hi.ne' _)
  have Lg : 29 ≤ g^j := (show 29 ≤ g by omega).trans (Nat.le_self_pow hj.ne' _)
  have Lk : 29 ≤ k^f := (show 29 ≤ k by omega).trans (Nat.le_self_pow hf.ne' _)
  have Lm : 29 ≤ m^e := (show 29 ≤ m by omega).trans (Nat.le_self_pow he.ne' _)
  have Lp : 29 ≤ p^t := (show 29 ≤ p by omega).trans (Nat.le_self_pow ht.ne' _)
  by_cases left : E ∈ holes a v ∧ (a = 0 → x = 31)
  · have lower5 := (Nat.mul_le_mul Lx (Nat.mul_le_mul Lg (Nat.mul_le_mul Lk (Nat.mul_le_mul Lm Lp))))
    have sm : J a b h v * 29^5 < 10^21 := (Nat.mul_le_mul_left _ lower5).trans_lt size
    obtain ⟨aa,bb,hh⟩ := exponents vl sm
    have good := ok ⟨a,aa⟩ ⟨b,bb⟩ ⟨h,hh⟩
    have hv : v ∈ if a = 0 then [23] else [23,29,31,37] := by
      split
      · rename_i ha;rw [(one ha).1];simp
      · exact vals
    have testv := List.all_eq_true.mp good v hv
    rw [test,Bool.or_eq_true,decide_eq_true_eq] at testv
    have ok' := List.all_eq_true.mp (testv.resolve_left (not_le_of_gt sm)) E left.1
    exfalso
    exact exclude vp vl xp xl gp gl kp kl mp ml pp pl hi hj hf he ht left.2 x23 g23 size (eq.symm.trans bal) ep ok'
  have no : Odd n := by
    rw [form]
    exact (((by decide : Odd (3:ℕ)).pow).mul (((by decide : Odd (5:ℕ)).pow).mul (((by decide : Odd (19:ℕ)).pow).mul (((vp.odd_of_ne_two (by omega)).pow).mul (((xp.odd_of_ne_two (by omega)).pow).mul (((gp.odd_of_ne_two (by omega)).pow).mul (((kp.odd_of_ne_two (by omega)).pow).mul (((mp.odd_of_ne_two (by omega)).pow).mul ((pp.odd_of_ne_two (by omega)).pow)))))))))
  have d3 : 3 ∣ n := by rw [form,pow_one];exact dvd_mul_right _ _
  have d4 : 4 ∣ sigma 1 n := by rw [eq,S,mul_assoc 4];exact dvd_mul_right _ _
  obtain ⟨w,hw'⟩ := no
  have mod4 : E%4 = 2 := by omega
  have mod12 : a = 0 → E%12 = 6 := by
    intro ha
    have d12 : 12 ∣ sigma 1 n := by
      rw [eq,S,ha,show powerSum 5 (0+1) = 6 by decide,← mul_assoc 4]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
    omega
  have once : a = 0 → v = 23 ∧ (x = 29 ∨ x = 31) := by
    intro ha
    obtain ⟨v23,x31,_⟩ := one ha
    by_cases h : x = 30
    · subst x;exact False.elim ((by decide : ¬ Nat.Prime 30) xp)
    omega
  obtain ⟨u,hu,hs⟩ := small (by omega : E < 129) vals once mod4 mod12 left
  have dv : (if a = 0 then 6555*x else 1425*v) ∣ n := by
    unfold n J B
    split
    · rename_i ha
      rw [(one ha).1]
      have dx : x ∣ x^i := dvd_pow_self _ hi.ne'
      exact Nat.mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_of_dvd_left dx _)
    · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  exact ⟨u,hu.trans (properDivisors_mono dv hw.1.pos),hs⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked : Verified := by decide +kernel

end OddSixAfter19

open OddSixAfter19

set_option maxHeartbeats 2100000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1
  have pe (w : ℕ × ℕ) {p : ℕ} (hw : p = w.1) {u : ℕ} (he : u ≤ w.2) : ∃ e, w = (p,e+u) :=
    ⟨w.2-u, Prod.ext hw.symm (by dsimp; omega)⟩
  intro closes prem xs ys hs ordered
  rcases hs with ⟨hs,ht,hl⟩
  match ys with
  | [(v,w),(x,i),(g,j),(k,f),(m,e),(p,t)] =>
    have hy := ht
    obtain ⟨vlo,_,vp,_,hw,xl,_,xp,_,hi,gl,_,gp,_,hj,kl,_,kp,_,hf,ml,_,mp,_,he,pl,_,pp,_,ht,_⟩ := ht
    have vl : 23 ≤ v := by
      have ok : ∀ v : Fin 23, 21 ≤ v.val → ¬v.val.Prime := by decide
      by_contra! bad
      exact ok ⟨v,bad⟩ vlo vp
    cases hs with | cons h3 hs =>
    cases hs with | cons h5 hs =>
    cases hs with | cons h19 hs =>
    cases hs
    obtain ⟨w3,rfl⟩ := pe _ h3.2.1 h3.2.2.1
    have eq3 : w3 = 0 := by have t3 : 1 = w3+1 := h3.2.2.2 rfl;omega
    subst w3
    obtain ⟨a,rfl⟩ := pe _ h5.2.1 h5.2.2.1
    obtain ⟨b,rfl⟩ := pe _ h19.2.1 h19.2.2.1
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
    by_cases cut : a ≠ 0 ∧ v = 23 ∧ 31 ≤ x
    · obtain ⟨ha,rfl,lo⟩ := cut
      apply prem.2.2.2.1 [(3,1),(5,a+1),(19,b+1),(23,h+1)] [(x,i),(g,j),(k,f),(m,e),(p,t)] _ ordered
      refine ⟨?_,⟨lo,hy.2.2.2.2.2.2⟩,rfl⟩
      exact .cons h3 (.cons ⟨by exact (by decide : Nat.Prime 5),rfl,by dsimp;omega,by simp⟩ (.cons h19
        (.cons ⟨vp,rfl,hw,by simp⟩ .nil)))
    have x23 : a ≠ 0 → v = 23 → x < 31 := by omega
    by_cases cut2 : a ≠ 0 ∧ v = 23 ∧ 43 ≤ g
    · obtain ⟨ha,rfl,lo⟩ := cut2
      have x29 := (gaps xp (by omega)).1
      have xeq : x = 29 := by
        specialize x23 ha rfl
        by_cases h : x = 30
        · subst x;exact False.elim ((by decide : ¬ Nat.Prime 30) xp)
        omega
      subst x
      apply prem.2.2.2.2 [(3,1),(5,a+1),(19,b+1),(23,h+1),(29,i)] [(g,j),(k,f),(m,e),(p,t)] _ ordered
      refine ⟨?_,⟨lo,hy.2.2.2.2.2.2.2.2.2.2.2⟩,rfl⟩
      exact .cons h3 (.cons ⟨by exact (by decide : Nat.Prime 5),rfl,by dsimp;omega,by simp⟩ (.cons h19
        (.cons ⟨vp,rfl,hw,by simp⟩ (.cons ⟨xp,rfl,hi,by simp⟩ .nil))))
    have g23 : a ≠ 0 → v = 23 → g < 43 := by omega
    simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    have pack : 3^1*(5^(a+1)*(19^(b+1)*(v^(h+1)*(x^i*(g^j*(k^f*(m^e*(p^t)))))))) = J a b h v*(x^i*(g^j*(k^f*(m^e*(p^t))))) := by rw [prefix_eq];simp only [mul_assoc]
    rw [pack]
    intro size weird df
    exact certify vp vl xp xl gp gl kp kl mp ml pp pl hi hj hf he ht x23 g23 size weird df checked
  | [] => cases hl
  | [_] => cases hl
  | [_,_] => cases hl
  | [_,_,_] => cases hl
  | [_,_,_,_] => cases hl
  | [_,_,_,_,_] => cases hl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hl

