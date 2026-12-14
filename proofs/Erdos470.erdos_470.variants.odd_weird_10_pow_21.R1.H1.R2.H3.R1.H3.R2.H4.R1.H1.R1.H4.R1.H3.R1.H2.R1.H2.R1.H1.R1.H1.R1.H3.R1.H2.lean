import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1

-- Credit: @para1lel
/-
# A prime tail after 3²·5·7·349ʲ

The proper-divisor sums of 315·349 have gaps. Include the following prime g
before establishing an interval. Abundancy bounds g and the total excess.
For 351 ≤ g < 600 the proper divisors of 315·349·g span [1050,108000g].
Residue representatives lift the interval through powers of both 349 and g.
For the last three primes, n < 10²¹ ensures overlap directly.

The excess is 6 modulo 12. Below 1050, the only missing pairs (g,E) are
(353,666), (353,1014), (359,666), (367,1026), (379,1038). A congruence
σ(J) ∣ 2Jz+E with Jz < 10²¹ rules them out after at most one more prime.

The interval and sigma lemmas below are adapted from OMA.Erdos470S15T2:
https://github.com/lefttosolve2/open-math-agents/blob/f011eb41c82c7c2ed1fba6e7105375ad6babd1ee/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1.lean
-/



namespace OddTail349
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


private def candidates (l h : ℕ) : List ℕ :=
  (List.range' l (h-l)).filter (fun g => Nat.gcd g (Nat.factorial 32) == 1)

private def exceptions (g : ℕ) : List ℕ :=
  if g = 353 then [666,1014] else if g = 359 then [666] else if g = 367 then [1026]
    else if g = 379 then [1038] else []

private def ds (g : ℕ) := [1,3,5,7,9,15,21,35,45,63,105,315,g,3*g]

private def checkDs (m : ℕ) (l : List ℕ) : Bool :=
  strictlyInc l && l.all (fun d => m % d == 0 && decide (d < m))

private def checkResidues (m p : ℕ) (l : List ℕ) : Bool :=
  let mask := subsetMask l
  checkDs m l && l.all (fun d => decide (¬ p ∣ d)) &&
   (List.range p).all fun r => (List.range 5).any fun i => mask.testBit (r + p*i)

private def checkSmall (g : ℕ) : Bool :=
  let l := [1,3,5,7,9,15,21,35,45,63,105,315,349,g,1047,3*g]
  let mask := subsetMask l
  checkDs (109935*g) l && (List.range 87).all fun i =>
    let E := 6 + 12*i
    mask.testBit E || (exceptions g).contains E

private def checkEx (g E : ℕ) : Bool :=
  [1,2,3].all fun j => [1,2,3].all fun c =>
    let n := 315*349^j*g^c
    let s := 624*powerSum 349 j*powerSum g c
    quick n s E || (decide (10^21 ≤ n*4200^3) &&
      (candidates 351 4200).all fun k => decide (10^21 ≤ n*k^3) ||
        ([1,2,3].all fun f => quick (n*k^f) (s*powerSum k f) E || decide (10^21 ≤ n*k^f*k^2)))

private def checkAll (g : ℕ) : Bool :=
  checkDivSet [(3,2),(5,1),(7,1),(349,1),(g,1)] (109935*g) 18 1050 (108465*g+218400) &&
    checkSmall g && checkResidues (109935*g) 349 (ds g) && checkResidues (109935*g) g (ds 349) &&
    (exceptions g).all (checkEx g)

private abbrev Verified := ∀ g ∈ candidates 351 600, checkAll g = true

private lemma mem_candidates {p h : ℕ} (hp : p.Prime) (lo : 351 ≤ p) (hi : p < h) :
    p ∈ candidates 351 h := by
  have cp : p.Coprime (Nat.factorial 32) := hp.coprime_iff_not_dvd.mpr
    (fun hd => not_le_of_gt (show 32 < p by omega) (hp.dvd_factorial.mp hd))
  rw [candidates, List.mem_filter, List.mem_range']
  exact ⟨⟨p-351,by omega,by omega⟩,beq_iff_eq.mpr cp⟩

private lemma useDs {m r : ℕ} {l : List ℕ} (h : checkDs m l = true)
    (bit : (subsetMask l).testBit r = true) :
    ∃ u ⊆ m.properDivisors, u ⊆ l.toFinset ∧ ∑ d ∈ u, d = r := by
  simp only [checkDs, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨t, ht, hsum⟩ := subsetSum_of_testBit (strictlyInc_nodup h.1) bit
  refine ⟨t, fun d hd => ?_, ht, hsum⟩
  have hd' := h.2 d (List.mem_toFinset.mp (ht hd))
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hd'.1, hd'.2⟩

private lemma checkResidues_sound {m p : ℕ} {l : List ℕ} (hp : p ≤ 600)
    (ok : checkResidues m p l = true) : Residues m p 3000 := by
  unfold checkResidues at ok
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  intro r hr
  obtain ⟨i,hi,hbit⟩ := List.any_eq_true.mp (ok.2 r (List.mem_range.mpr hr))
  obtain ⟨t, ht, sub, hsum⟩ := useDs ok.1.1 hbit
  have := Nat.mul_le_mul hp (show i ≤ 4 by have := List.mem_range.mp hi;omega)
  refine ⟨r+p*i,by omega,?_,t,ht,?_,hsum⟩
  · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  · intro d hd
    exact ok.1.2 d (List.mem_toFinset.mp (sub hd))

private lemma checkSmall_sound {g E : ℕ} (ok : checkSmall g = true)
    (he : E < 1050) (h6 : E % 12 = 6) :
    (∃ u ⊆ (109935*g).properDivisors, ∑ d ∈ u, d = E) ∨ E ∈ exceptions g := by
  unfold checkSmall at ok
  simp only [Bool.and_eq_true,List.all_eq_true] at ok
  have h := ok.2 (E/12) (List.mem_range.mpr (by omega))
  simp only [show 6 + 12*(E/12) = E by omega, Bool.or_eq_true,List.contains_iff_mem] at h
  rcases h with bit | em
  · obtain ⟨t,ht,_,hs⟩ := useDs ok.1 bit
    exact Or.inl ⟨t,ht,hs⟩
  exact Or.inr em

private abbrev R (g a b : ℕ) := g*349^a*g^b
private abbrev N (g j c : ℕ) := 315*349^j*g^c
private abbrev S (g j c : ℕ) := 624*powerSum 349 j*powerSum g c

private lemma factor (g a b : ℕ) : N g (a+1) (b+1) = 109935*R g a b := by
  unfold N R
  rw [pow_succ,pow_succ];ring

private lemma base_interval {g : ℕ} (gl : 351 ≤ g) (gu : g < 600) (ok : checkAll g = true)
    (a b : ℕ) : Covered (109935*R g a b).properDivisors 1050 (108000*R g a b) := by
  simp only [checkAll, Bool.and_eq_true] at ok
  have cov : Covered (109935*g).properDivisors 1050 (108000*g) := by
    intro x lo hi
    exact checkDivSet_sound ok.1.1.1.1 x lo (by omega)
  have pos : 0 < 109935*g := by omega
  have c1 := cover_mul_pow pos (by decide : 0 < 349)
    (checkResidues_sound (by decide) ok.1.1.2) cov (by omega) a
  have pos2 := Nat.mul_pos pos (show 0 < 349^a by positivity)
  have step : g*1050+3000 ≤ 108000*g*349^a+1 := by
    have := Nat.le_mul_of_pos_right (108000*g) (show 0 < 349^a by positivity)
    omega
  have c2 := cover_mul_pow pos2 (by omega : 0 < g)
    (residues_mono (dvd_mul_right _ _) pos2 (checkResidues_sound gu.le ok.1.2)) c1 step b
  simpa only [R,mul_assoc] using c2

private lemma fresh {Y q h : ℕ} (yl : 351 ≤ Y) (qp : q.Prime)
    (qu : q ≤ 100*Y) (cop : q.Coprime (109935*Y))
    (cov : Covered (109935*Y).properDivisors 1050 (108000*Y)) :
    Covered (109935*(Y*q^h)).properDivisors 1050 (108000*(Y*q^h)) := by
  rw [← mul_assoc,← mul_assoc]
  have hres := residues_of_cover qp.pos (qp.coprime_iff_not_dvd.mp cop) (by omega) cov
  exact cover_mul_pow (by omega) qp.pos hres cov (by omega) h

private lemma coprime_base {g q : ℕ} (a b : ℕ) (gl : 351 ≤ g)
    (qp : q.Prime) (ql : g+2 ≤ q) : q.Coprime (109935*R g a b) := by
  have ok (d : ℕ) (hd : 0 < d) (u : d < q) : q.Coprime d :=
    qp.coprime_iff_not_dvd.mpr (fun h => not_le_of_gt u (Nat.le_of_dvd hd h))
  have qg := ok g (by omega) (by omega)
  have q349 := ok 349 (by decide) (by omega)
  exact ((ok 315 (by decide) (by omega)).mul_right q349).mul_right
    ((qg.mul_right (q349.pow_right a)).mul_right (qg.pow_right b))

private lemma project {g j c k f E u v : ℕ} (gl : 351 ≤ g) (hj : 0 < j) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f) (ul : k^2 ≤ u)
    (sz : N g j c*(k^f*u) < 10^21) (bal : S g j c*(sigma 1 (k^f)*v) = 2*(N g j c*(k^f*u))+E)
    (ok : checkEx g E = true) : False := by
  have gp : 0 < g := by omega
  have h := Nat.mul_le_mul (show 349 ≤ 349^j from Nat.le_self_pow hj.ne' 349)
    (gl.trans (Nat.le_self_pow hc.ne' g))
  have full := Nat.mul_le_mul (show 351 ≤ k by omega) (show 351 ≤ k by omega)
  have tail := full.trans (by simpa [pow_two] using ul : k*k ≤ u)
  have kw := (show 351 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)
  have low := Nat.mul_le_mul kw tail
  have jl : j ∈ [1,2,3] := by
    have h4 : j < 4 := by
      by_contra! h4
      have bad := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 315
        (Nat.pow_le_pow_right (by decide : 0 < 349) h4)) (gl.trans (Nat.le_self_pow hc.ne' g))) low).trans_lt sz
      exact absurd bad (by decide)
    simp;omega
  have cl : c ∈ [1,2,3] := by
    have h4 : c < 4 := by
      by_contra! h4
      have bad := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 315
        (Nat.le_self_pow hj.ne' 349)) ((Nat.pow_le_pow_left gl 4).trans (Nat.pow_le_pow_right gp h4))) low).trans_lt sz
      exact absurd bad (by decide)
    simp;omega
  have fl : f ∈ [1,2,3] := by
    have h4 : f < 4 := by
      by_contra! h4
      have lowN : 315*(349*351) ≤ N g j c := by rw [N,mul_assoc];exact Nat.mul_le_mul_left 315 h
      have bad := (Nat.mul_le_mul lowN (Nat.mul_le_mul
        ((Nat.pow_le_pow_left (show 351 ≤ k by omega) 4).trans (Nat.pow_le_pow_right kp.pos h4)) tail)).trans_lt sz
      exact absurd bad (by decide)
    simp;omega
  have pos : 0 < N g j c := by unfold N;positivity
  unfold checkEx at ok
  have test := List.all_eq_true.mp (List.all_eq_true.mp ok j jl) c cl
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at test
  rcases test with q | ⟨hi,more⟩
  · exact quick_ok q pos sz (by rw [mul_assoc 2];exact bal)
  have ku : k < 4200 := by
    by_contra! hu
    have h3 : 4200^3 ≤ k^f*u := by
      rw [show 4200^3=4200*4200^2 by decide]
      exact Nat.mul_le_mul (hu.trans (Nat.le_self_pow hf.ne' k)) ((Nat.pow_le_pow_left hu _).trans ul)
    exact not_lt_of_ge (hi.trans (Nat.mul_le_mul_left _ h3)) sz
  have bound : N g j c*k^f*u < 10^21 := by rw [mul_assoc]; exact sz
  have t := List.all_eq_true.mp more k (mem_candidates kp (by omega) ku)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at t
  rcases t with too | t
  · have h3 : k^3 ≤ k^f*u := by rw [pow_succ'];exact Nat.mul_le_mul (Nat.le_self_pow hf.ne' k) ul
    exact not_lt_of_ge (too.trans (Nat.mul_le_mul_left _ h3)) sz
  have q := List.all_eq_true.mp t f fl
  simp only [Bool.or_eq_true,decide_eq_true_eq,← powerSum_eq_sigma kp] at q
  rcases q with q | too
  · exact quick_ok q (Nat.mul_pos pos (pow_pos kp.pos f)) bound (by simpa only [mul_assoc] using bal)
  exact not_lt_of_ge (too.trans (Nat.mul_le_mul_left _ ul)) bound

private lemma coverage {g k m p a b f e t : ℕ}
    (gl : 351 ≤ g) (gu : g < 600) (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (size : N g (a+1) (b+1)*(k^f*(m^e*p^t)) < 10^21) (ok : checkAll g = true) :
    Covered (N g (a+1) (b+1)*(k^f*(m^e*p^t))).properDivisors 1050
      (108000*R g a b*(k^f*(m^e*p^t))) := by
  rw [factor] at size ⊢
  have rp : 351 ≤ R g a b :=
    (gl.trans (Nat.le_mul_of_pos_right _ (show 0 < 349^a by positivity))).trans
      (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < g) b))
  have bk := (show 351 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)
  have bm := (show 351 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)
  have vk := Nat.mul_le_mul rp bk
  have vm := Nat.mul_le_mul vk bm
  have ku : k ≤ 100*R g a b := by
    by_contra! h
    have kg := (show 35100 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)
    have mg := (show 35100 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)
    have pg := (show 35100 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)
    exact absurd ((Nat.mul_le_mul (Nat.mul_le_mul_left 109935 rp) (Nat.mul_le_mul kg (Nat.mul_le_mul mg pg))).trans_lt size) (by decide)
  have mu : m ≤ 100*(R g a b*k^f) := by
    by_contra! h
    have mg := (show 12000000 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)
    have pg := (show 12000000 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)
    rw [← mul_assoc, mul_assoc 109935] at size
    exact absurd ((Nat.mul_le_mul (Nat.mul_le_mul_left 109935 vk) (Nat.mul_le_mul mg pg)).trans_lt size) (by decide)
  have pu : p ≤ 100*(R g a b*k^f*m^e) := by
    by_contra! h
    have pg := (show 4000000000 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)
    rw [← mul_assoc (k^f), ← mul_assoc (109935*R g a b), mul_assoc 109935,
      ← mul_assoc (R g a b)] at size
    exact absurd ((Nat.mul_le_mul (Nat.mul_le_mul_left 109935 vm) pg).trans_lt size) (by decide)
  have c1 := fresh (h:=f) rp kp ku (coprime_base a b gl kp kl) (base_interval gl gu ok a b)
  have c2 := fresh (h:=e) (by omega : 351 ≤ R g a b*k^f) mp mu
    (by rw [← mul_assoc]; exact (coprime_base a b gl mp (by omega)).mul_right (((Nat.coprime_primes mp kp).mpr (by omega)).pow_right f)) c1
  have cp : p.Coprime (109935*(R g a b*k^f*m^e)) := by
    rw [← mul_assoc,← mul_assoc]
    exact ((coprime_base a b gl pp (by omega)).mul_right (((Nat.coprime_primes pp kp).mpr (by omega)).pow_right f)).mul_right (((Nat.coprime_primes pp mp).mpr (by omega)).pow_right e)
  have c3 := fresh (h:=t) (by omega : 351 ≤ R g a b*k^f*m^e) pp pu cp c2
  simpa only [mul_assoc] using c3

private lemma prime349 : Nat.Prime 349 := by norm_num

private lemma geometric {g k m p j c f e t E : ℕ} (gp : g.Prime) (gl : 351 ≤ g)
    (kp : k.Prime) (kl : g+2 ≤ k) (mp : m.Prime) (ml : k+2 ≤ m)
    (pp : p.Prime) (pl : m+2 ≤ p) (el : 0 < E)
    (bal : S g j c*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))) =
      2*(N g j c*(k^f*(m^e*p^t))) + E) :
    g < 600 ∧ 10*E ≤ N g j c*(k^f*(m^e*p^t)) := by
  have bound (h : ℕ) (hp : 1 ≤ h) (lo : h ≤ g) :=
    bound_mul (bound_mul (bound_mul (show 624*315 ≤ 315*624 by decide)
        (sigma_bound 349 j 349 prime349 (by decide) (by decide)))
        (sigma_bound g c h gp hp lo))
      (bound_mul (sigma_bound k f h kp hp (by omega))
        (bound_mul (sigma_bound m e h mp hp (by omega)) (sigma_bound p t h pp hp (by omega))))
  unfold S N at bal
  unfold N
  rw [← powerSum_eq_sigma prime349, ← powerSum_eq_sigma gp] at bal
  constructor
  · by_contra! h
    have hb := bound 600 (by decide) h
    rw [bal] at hb
    norm_num at hb
    omega
  have hb := bound 351 (by decide) gl
  rw [bal] at hb
  norm_num at hb
  omega

set_option maxHeartbeats 1200000 in
private lemma certify {g k m p a b f e t : ℕ} (gp : g.Prime) (gl : 351 ≤ g)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (size : N g (a+1) (b+1)*(k^f*(m^e*p^t)) < 10^21)
    (hw : (N g (a+1) (b+1)*(k^f*(m^e*p^t))).Weird)
    (sig : sigma 1 (N g (a+1) (b+1)*(k^f*(m^e*p^t))) =
      S g (a+1) (b+1)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))))
    (ok : Verified) : False := by
  let n := N g (a+1) (b+1)*(k^f*(m^e*p^t))
  have ha : n.Abundant := hw.1
  have gt : 2*n < sigma 1 n := by
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    rw [sigma_one_apply]
    unfold Nat.Abundant at ha
    omega
  apply hw.2
  apply pp_of_sum ha
  let E := sigma 1 n - 2*n
  have ep : 0 < E := by unfold E;omega
  have eq : sigma 1 n = 2*n + E := by unfold E;omega
  have bal := sig.symm.trans eq
  obtain ⟨gu,upper⟩ := geometric gp gl kp kl mp ml pp pl ep bal
  have test := ok g (mem_candidates gp gl gu)
  by_cases el : 1050 ≤ E
  · apply coverage gl gu kp kl hf mp ml he pp pl ht size test E el
    rw [factor] at upper
    simp only [mul_assoc] at upper ⊢
    omega
  have d12 : 12 ∣ 2*n+E := by
    rw [← bal]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 12 ∣ 624) _) _) _
  have d3 : 3 ∣ n := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (by decide : 3 ∣ 315) _) _) _
  have odd : Odd n := ((((by decide : Odd 315).mul ((by decide : Odd 349).pow)).mul
    ((gp.odd_of_ne_two (by omega)).pow))).mul
    (((kp.odd_of_ne_two (by omega)).pow).mul (((mp.odd_of_ne_two (by omega)).pow).mul ((pp.odd_of_ne_two (by omega)).pow)))
  have mod : E % 12 = 6 := by obtain ⟨_,ho⟩ := odd; omega
  simp only [checkAll,Bool.and_eq_true] at test
  rcases checkSmall_sound test.1.1.1.2 (by omega : E < 1050) mod with ⟨u,hu,hs⟩ | hexc
  · have dv : 109935*g ∣ n := by
      apply dvd_mul_of_dvd_left
      rw [factor]
      exact mul_dvd_mul_left _ (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))
    exact ⟨u,hu.trans (properDivisors_mono dv ha.pos),hs⟩
  exfalso
  have low : k^2 ≤ m^e*p^t := by
    rw [pow_two]
    exact Nat.mul_le_mul ((show k ≤ m by omega).trans (Nat.le_self_pow he.ne' m))
      ((show k ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))
  exact project gl (Nat.succ_pos _) (Nat.succ_pos _) kp kl hf low size bal (List.all_eq_true.mp test.2 E hexc)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked : Verified := by decide +kernel

end OddTail349

open OddTail349

set_option maxHeartbeats 2100000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2
  have fixed (w : ℕ × ℕ) {p e : ℕ} (hw : p = w.1) (he : (true : Bool) = true → e = w.2) : w = (p,e) :=
    Prod.ext hw.symm (he rfl).symm
  have variablePower (w : ℕ × ℕ) (p l : ℕ) (hw : p = w.1) (he : l ≤ w.2) : ∃ a, w = (p,a+l) := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le he
    exact ⟨a,Prod.ext hw.symm (ha.trans (add_comm _ _))⟩
  intro closes xs ys hs pair
  rcases hs with ⟨hs,ht,hl⟩
  match ys with
  | [(g,c),(k,f),(m,e),(p,t)] =>
    obtain ⟨gl,gt,gp,go,hc,kl,kg,kp,ko,hf,ml,mg,mp,mo,he,pl,pg,pp,po,ht,_⟩ := ht
    cases hs with | cons h3 hs =>
    cases hs with | cons h5 hs =>
    cases hs with | cons h7 hs =>
    cases hs with | cons hx hs =>
    cases hs
    cases fixed _ h3.2.1 h3.2.2.2
    cases fixed _ h5.2.1 h5.2.2.2
    cases fixed _ h7.2.1 h7.2.2.2
    obtain ⟨a,rfl⟩ := variablePower _ 349 1 hx.2.1 hx.2.2.1
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ c by omega)
    have sig := sigma_list _ pair.1 pair.2
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one] at sig ⊢
    have pack : 3^2*(5^1*(7^1*(349^(a+1)*(g^(1+b)*(k^f*(m^e*p^t)))))) =
        N g (a+1) (b+1)*(k^f*(m^e*p^t)) := by
      rw [add_comm 1 b];unfold N
      simp only [← mul_assoc]
      rfl
    rw [pack] at sig ⊢
    intro size weird _
    apply certify gp gl kp kl hf mp ml he pp pl ht size weird _ checked
    rw [powerSum_eq_sigma (by decide : Nat.Prime 3), powerSum_eq_sigma (by decide : Nat.Prime 5),
      powerSum_eq_sigma (by decide : Nat.Prime 7),powerSum_eq_sigma prime349,
      powerSum_eq_sigma gp,add_comm 1 b] at sig
    rw [show powerSum 3 2 = 13 by decide, show powerSum 5 1 = 6 by decide,
      show powerSum 7 1 = 8 by decide] at sig
    unfold S
    simp only [← mul_assoc] at sig ⊢
    exact sig
  | [] => cases hl
  | [_] => cases hl
  | [_,_] => cases hl
  | [_,_,_] => cases hl
  | _ :: _ :: _ :: _ :: _ :: _ => simp at hl

