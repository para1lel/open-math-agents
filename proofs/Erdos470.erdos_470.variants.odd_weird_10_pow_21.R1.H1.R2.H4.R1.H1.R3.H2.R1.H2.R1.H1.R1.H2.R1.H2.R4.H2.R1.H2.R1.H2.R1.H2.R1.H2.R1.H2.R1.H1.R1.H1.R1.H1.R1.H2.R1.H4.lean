import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @para1lel
/-
# Five further primes starting at 653

Both clauses have the same prefix B = 3·5²·11·17·23. The size bound
puts all five new primes between 653 and 17050. The proper divisors
of B cover [14,320227] by subset sums. They can therefore represent
every residue modulo each new prime without using its multiples.
This lifts the interval through arbitrary positive powers of the primes.

The geometric bound places the excess σ(n)−2n below its upper endpoint.
Since 12 divides σ(B) and n is an odd multiple of 3, the only positive
excess below the interval is 6, represented by 1 and 5.

The interval and sigma lemmas below are adapted from OMA.Erdos470S15T2:
https://github.com/lefttosolve2/open-math-agents/blob/f011eb41c82c7c2ed1fba6e7105375ad6babd1ee/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1.lean
-/


namespace FiveFrom653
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

private abbrev B : ℕ := 322575
private abbrev T : ℕ := 320227

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private lemma base_interval : Covered B.properDivisors 14 T :=
  checkDivSet_sound (specs := [(3,1),(5,2),(11,1),(17,1),(23,1)])
    (prefLen := 13) (targetSum := 320241) (by decide +kernel)

private lemma new_prime {p : ℕ} (hp : p.Prime) (lo : 653 ≤ p) : p.Coprime B := by
  have h : p.Coprime 3 ∧ p.Coprime 5 ∧ p.Coprime 11 ∧ p.Coprime 17 ∧ p.Coprime 23 := by
    repeat' first | constructor | exact (Nat.coprime_primes hp (by decide)).mpr (by omega)
  obtain ⟨h3,h5,h11,h17,h23⟩ := h
  exact (((h3.mul_right (h5.pow_right 2)).mul_right h11).mul_right h17).mul_right h23

private lemma grow {X p : ℕ} (xp : 0 < X) (hp : p.Prime) (pl : 653 ≤ p) (pu : p ≤ 17050)
    (cov : Covered (B*X).properDivisors 14 (T*X)) (e : ℕ) :
    Covered (B*(X*p^e)).properDivisors 14 (T*(X*p^e)) := by
  have pos : 0 < B*X := Nat.mul_pos (by decide) xp
  have res : Residues B p (14+p-1) := residues_of_cover hp.pos
      (hp.coprime_iff_not_dvd.mp (new_prime hp pl)) (by unfold T;omega) base_interval
  rw [← mul_assoc, ← mul_assoc]
  exact cover_mul_pow pos hp.pos (residues_mono (dvd_mul_right B X) pos res) cov
    (by have := Nat.le_mul_of_pos_right T xp;unfold T at *;omega) e


private lemma coverage {k f m e p t q u r v : ℕ}
    (kp : k.Prime) (mp : m.Prime) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (cut : 653 ≤ k) (km : k < m) (mm : m < p) (pq : p < q) (qr : q < r)
    (hf : 0 < f) (he : 0 < e) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (size : B*(k^f*(m^e*(p^t*(q^u*r^v)))) < 10^21) :
    Covered (B*(k^f*(m^e*(p^t*(q^u*r^v))))).properDivisors 14 (T*(k^f*(m^e*(p^t*(q^u*r^v))))) := by
  have low (x a : ℕ) (h : 653 ≤ x) (ha : 0 < a) : 653 ≤ x^a := h.trans (Nat.le_self_pow ha.ne' _)
  have sub : B * (653 * (653 * (653 * (653 * r)))) < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left B (Nat.mul_le_mul (low _ _ cut hf)
      (Nat.mul_le_mul (low _ _ (by omega) he) (Nat.mul_le_mul (low _ _ (by omega) ht)
      (Nat.mul_le_mul (low _ _ (by omega) hu) (Nat.le_self_pow hv.ne' _)))))) size
  have ru : r ≤ 17050 := by unfold B at sub;omega
  have h0 : Covered (B*1).properDivisors 14 (T*1) := by simpa using base_interval
  have h1 := grow (by decide) kp cut (by omega) h0 f
  rw [one_mul] at h1
  have mp0 := mp.pos
  have pp0 := pp.pos
  have qp0 := qp.pos
  have h2 := grow (by positivity) mp (by omega) (by omega) h1 e
  have h3 := grow (by positivity) pp (by omega) (by omega) h2 t
  have h4 := grow (by positivity) qp (by omega) (by omega) h3 u
  have h5 := grow (by positivity) rp (by omega) ru h4 v
  simpa only [mul_assoc] using h5

private lemma sig {k f m e p t q u r v : ℕ}
    (kp : k.Prime) (mp : m.Prime) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (cut : 653 ≤ k) (km : k < m) (mm : m < p) (pq : p < q) (qr : q < r) :
    sigma 1 (B*(k^f*(m^e*(p^t*(q^u*r^v))))) =
    642816 * (sigma 1 (k^f)*(sigma 1 (m^e)*(sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v))))) := by
  let l : List (ℕ × ℕ) := [(3,1),(5,2),(11,1),(17,1),(23,1),(k,f),(m,e),(p,t),(q,u),(r,v)]
  have pr : ∀ w ∈ l, w.1.Prime := by
    simp only [l,List.forall_mem_cons]
    exact ⟨by decide,by decide,by decide,by decide,by decide,kp,mp,pp,qp,rp,by simp⟩
  have pw : l.Pairwise (fun w z => w.1 < z.1) := by
    simp [l,List.pairwise_cons];omega
  have eq := sigma_list l pr pw
  simp only [l, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    powerSum_eq_sigma (by decide : Nat.Prime 3), powerSum_eq_sigma (by decide : Nat.Prime 5),
    powerSum_eq_sigma (by decide : Nat.Prime 11), powerSum_eq_sigma (by decide : Nat.Prime 17),
    powerSum_eq_sigma (by decide : Nat.Prime 23)] at eq
  have pack (a b c d e s : ℕ) : a*(b*(c*(d*(e*s)))) = (a*b*c*d*e)*s := by ring
  rw [pack,pack (powerSum 3 1)] at eq
  exact eq

private lemma rule_out {k f m e p t q u r v : ℕ}
    (kp : k.Prime) (mp : m.Prime) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (cut : 653 ≤ k) (km : k < m) (mm : m < p) (pq : p < q) (qr : q < r)
    (hf : 0 < f) (he : 0 < e) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (size : B*(k^f*(m^e*(p^t*(q^u*r^v)))) < 10^21) (hw : (B*(k^f*(m^e*(p^t*(q^u*r^v))))).Weird) : False := by
  let x := k^f*(m^e*(p^t*(q^u*r^v)))
  let n := B*x
  have eq := sig (f := f) (e := e) (t := t) (u := u) (v := v) kp mp pp qp rp cut km mm pq qr
  have div : 12 ∣ sigma 1 n := by
    unfold n x; rw [eq];exact dvd_mul_of_dvd_left (by decide : 12 ∣ 642816) _
  have ab : 2*n < sigma 1 n := by
    simpa only [sigma_one_apply] using Nat.abundant_iff_sum_divisors.mp hw.1
  apply hw.2
  apply pp_of_sum hw.1
  by_cases low : 14 ≤ sigma 1 n - 2*n
  · apply coverage kp mp pp qp rp cut km mm pq qr hf he ht hu hv size _ low
    have h := bound_mul (sigma_bound k f 653 kp (by decide) cut)
      (bound_mul (sigma_bound m e 653 mp (by decide) (by omega))
      (bound_mul (sigma_bound p t 653 pp (by decide) (by omega))
      (bound_mul (sigma_bound q u 653 qp (by decide) (by omega)) (sigma_bound r v 653 rp (by decide) (by omega)))))
    simp only [Nat.reduceSub,Nat.reduceMul] at h
    rw [eq];unfold T n B x;omega
  have odd : Odd n := (by decide : Odd B).mul ((kp.odd_of_ne_two (by omega)).pow.mul
    ((mp.odd_of_ne_two (by omega)).pow.mul ((pp.odd_of_ne_two (by omega)).pow.mul
    ((qp.odd_of_ne_two (by omega)).pow.mul (rp.odd_of_ne_two (by omega)).pow))))
  obtain ⟨w,wh⟩ := odd
  have dv : 3 ∣ n := dvd_mul_of_dvd_left (by decide : 3 ∣ B) x
  have h : sigma 1 n - 2*n = 6 := by omega
  have sub := properDivisors_mono (dvd_mul_right B x) hw.1.pos
  refine ⟨{1,5}, ?_, ?_⟩
  · exact Finset.insert_subset (sub (by rw [Nat.mem_properDivisors];decide))
      (Finset.singleton_subset_iff.mpr (sub (by rw [Nat.mem_properDivisors];decide)))
  · rw [h];decide

end FiveFrom653

open FiveFrom653

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4
  intro closes
  constructor
  · intro xs ys hs _
    rcases hs with ⟨hs,ht,hl⟩
    match ys with
    | [(m,e),(p,t),(q,u),(r,v)] =>
      obtain ⟨large,_,mp,_,he,mm,_,pp,_,htp,pq,_,qp,_,hu,qr,_,rp,_,hv,_⟩ := ht
      cases hs with | cons h3 hs =>
      cases hs with | cons h5 hs =>
      cases hs with | cons h11 hs =>
      cases hs with | cons h17 hs =>
      cases hs with | cons h23 hs =>
      cases hs with | cons h653 hs =>
      cases hs
      have one (w : ℕ × ℕ) {p e : ℕ} (hw : p = w.1) (he : (true : Bool) = true → e = w.2) : w = (p,e) :=
        Prod.ext hw.symm (he rfl).symm
      cases one _ h3.2.1 h3.2.2.2
      cases one _ h5.2.1 h5.2.2.2
      cases one _ h11.2.1 h11.2.2.2
      cases one _ h17.2.1 h17.2.2.2
      cases one _ h23.2.1 h23.2.2.2
      have pe (w : ℕ × ℕ) (hw : 653 = w.1) (he : 1 ≤ w.2) : ∃ f, w = (653,f) ∧ 0 < f :=
        ⟨w.2,Prod.ext hw.symm rfl,he⟩
      obtain ⟨f,rfl,hf⟩ := pe _ h653.2.1 h653.2.2.1
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one]
      have pack (z : ℕ) : 3^1 * (5^2 * (11^1 * (17^1 * (23^1*z)))) = B*z := by unfold B;ring
      rw [pack]
      intro size weird _
      exact rule_out (by norm_num : Nat.Prime 653) mp pp qp rp le_rfl (by omega) (by omega) (by omega) (by omega)
        hf he htp hu hv size weird
    | [] => cases hl
    | [_] => cases hl
    | [_,_] => cases hl
    | [_,_,_] => cases hl
    | _ :: _ :: _ :: _ :: _ :: _ => simp at hl
  · intro xs ys hs _
    rcases hs with ⟨hs,ht,hl⟩
    match ys with
    | [(k,f),(m,e),(p,t),(q,u),(r,v)] =>
      obtain ⟨large,_,kp,_,hf,gap,_,mp,_,he,mm,_,pp,_,htp,pq,_,qp,_,hu,qr,_,rp,_,hv,_⟩ := ht
      cases hs with | cons h3 hs =>
      cases hs with | cons h5 hs =>
      cases hs with | cons h11 hs =>
      cases hs with | cons h17 hs =>
      cases hs with | cons h23 hs =>
      cases hs
      have one (w : ℕ × ℕ) {p e : ℕ} (hw : p = w.1) (he : (true : Bool) = true → e = w.2) : w = (p,e) :=
        Prod.ext hw.symm (he rfl).symm
      cases one _ h3.2.1 h3.2.2.2
      cases one _ h5.2.1 h5.2.2.2
      cases one _ h11.2.1 h11.2.2.2
      cases one _ h17.2.1 h17.2.2.2
      cases one _ h23.2.1 h23.2.2.2
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one]
      have pack (z : ℕ) : 3^1 * (5^2 * (11^1 * (17^1 * (23^1*z)))) = B*z := by unfold B;ring
      rw [pack]
      intro size weird _
      exact rule_out kp mp pp qp rp (by omega) (by omega) (by omega) (by omega) (by omega)
        hf he htp hu hv size weird
    | [] => cases hl
    | [_] => cases hl
    | [_,_] => cases hl
    | [_,_,_] => cases hl
    | [_,_,_,_] => cases hl
    | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hl
