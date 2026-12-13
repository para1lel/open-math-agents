import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @para1lel
/-!
# The fixed prime factors 3, 5, 13, 19, 23, 31, 83, 107 and two larger primes

The squarefree core B covers a long interval of subset sums of its proper
divisors, starting at 31. The coverage lifts to all allowed multiples.
The primes 13 and 19 cannot repeat, by deficiency of proper divisors.
Consequently the excess of the divisor sum over twice the number is a
positive multiple of 30. A short modular certificate excludes 30 itself.

The interval and sigma lemmas below are adapted from OMA.Erdos470S15T2:
https://github.com/lefttosolve2/open-math-agents/blob/f011eb41c82c7c2ed1fba6e7105375ad6babd1ee/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1.lean
-/
namespace Weird107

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
    (hstep : p * C + A ≤ T + 1) : Covered (m * p).properDivisors C (T * p) := by
  intro x hx hxt
  have hmp : 0 < m * p := Nat.mul_pos hm hp
  have hsub := properDivisors_mono (dvd_mul_right m p) hmp
  by_cases hsmall : x ≤ T
  · obtain ⟨t, ht, ht'⟩ := hcov x hx hsmall
    exact ⟨t, ht.trans hsub, ht'⟩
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
    exact cover_mul hm' hp (residues_mono (dvd_mul_right m _) hm' hres) ih hstep'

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

private lemma deficient_sigma_lt {d : ℕ} (hdef : d.Deficient) : sigma 1 d < 2 * d := by
  have hsum : ∑ x ∈ d.properDivisors, x < d := hdef
  have hdiv := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := d)
  rw [sigma_one_apply]
  omega

private lemma dvd_excess {d n s : ℕ} (hdn : d ∣ n) (hds : d ∣ s) (h2n : 2 * n ≤ s) :
    d ∣ s - 2 * n := by
  rcases hdn with ⟨a, rfl⟩
  rcases hds with ⟨b, rfl⟩
  refine ⟨b - 2 * a, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  have : d * (2 * a) = 2 * (d * a) := by ring
  rw [this]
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

private abbrev B : ℕ := 23460626865
private abbrev T : ℕ := 23359602224

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private lemma covered_base : Covered B.properDivisors 31 T := by
  exact checkDivSet_sound (specs := [(3,1),(5,1),(13,1),(19,1),(23,1),(31,1),(83,1),(107,1)])
    (prefLen := 10) (targetSum := 23359602255) (by decide +kernel)

private lemma res23 : Residues B 23 160 :=
  checkResidues_sound (ds := [1,3,5,13,15,19]) (by decide +kernel)

private lemma res31 : Residues B 31 160 :=
  checkResidues_sound (ds := [1,3,5,13,15,19,23]) (by decide +kernel)

private lemma res83 : Residues B 83 160 :=
  checkResidues_sound (ds := [1,3,5,13,15,19,23,31,39]) (by decide +kernel)

private lemma res107 : Residues B 107 160 :=
  checkResidues_sound (ds := [1,3,5,13,15,19,23,31,39,57]) (by decide +kernel)

private lemma grow {X p A : ℕ} (xp : 0 < X) (hp : 0 < p)
    (res : Residues B p A) (size : p*31 + A ≤ T+1)
    (cov : Covered (B*X).properDivisors 31 (T*X)) (e : ℕ) :
    Covered (B*(X*p^e)).properDivisors 31 (T*(X*p^e)) := by
  have pos : 0 < B*X := Nat.mul_pos (by decide) xp
  rw [← mul_assoc, ← mul_assoc]
  exact cover_mul_pow pos hp (residues_mono (dvd_mul_right B X) pos res) cov
    (size.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right T xp) 1)) e

private def mult (a b c d : ℕ) : ℕ := 23^a * 31^b * 83^c * 107^d

private lemma coverage (a b c d u v : ℕ) {q r : ℕ}
    (qp : q.Prime) (rp : r.Prime) (qB : ¬q ∣ B) (rB : ¬r ∣ B)
    (qs : q ≤ 400000000) (rs : r ≤ 400000000) :
    Covered (B * mult a b c d * (q^u * r^v)).properDivisors 31
      (T * (mult a b c d * (q^u * r^v))) := by
  have h0 : Covered (B*1).properDivisors 31 (T*1) := by simpa using covered_base
  have h1 := grow (by positivity) (by decide) res23 (by decide) h0 a
  have h2 := grow (by positivity) (by decide) res31 (by decide) h1 b
  have h3 := grow (by positivity) (by decide) res83 (by decide) h2 c
  have h4 := grow (by positivity) (by decide) res107 (by decide) h3 d
  have qr := residues_of_cover qp.pos qB (by unfold T; omega) covered_base
  have rr := residues_of_cover rp.pos rB (by unfold T; omega) covered_base
  have h5 := grow (by positivity) qp.pos qr (by unfold T; omega) h4 u
  have h6 := grow (by have := qp.pos; positivity) rp.pos rr (by unfold T; omega) h5 v
  simpa only [mult, one_mul, mul_assoc] using h6

private def sCore (a b c d : ℕ) : ℕ :=
  6720 * powerSum 23 (a+1) * powerSum 31 (b+1) * powerSum 83 (c+1) * powerSum 107 (d+1)

private lemma sigma_core (x y a b c d : ℕ) :
    sigma 1 (B * (13^x * 19^y) * mult a b c d) =
      24 * powerSum 13 (x+1) * powerSum 19 (y+1) * powerSum 23 (a+1) *
        powerSum 31 (b+1) * powerSum 83 (c+1) * powerSum 107 (d+1) := by
  let l : List (ℕ × ℕ) := [(3,1),(5,1),(13,x+1),(19,y+1),(23,a+1),(31,b+1),(83,c+1),(107,d+1)]
  have pr : ∀ w ∈ l, w.1.Prime := by
    simp only [l, List.forall_mem_cons]
    decide
  have pw : l.Pairwise (fun w z => w.1 < z.1) := by
    simp only [l, List.pairwise_cons, List.forall_mem_cons]
    decide
  have eq := sigma_list l pr pw
  simp only [l, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    powerSum_eq_sigma (by decide : Nat.Prime 3),
    powerSum_eq_sigma (by decide : Nat.Prime 5),
    powerSum_eq_sigma (by decide : Nat.Prime 13),
    powerSum_eq_sigma (by decide : Nat.Prime 19),
    powerSum_eq_sigma (by decide : Nat.Prime 23),
    powerSum_eq_sigma (by decide : Nat.Prime 31),
    powerSum_eq_sigma (by decide : Nat.Prime 83),
    powerSum_eq_sigma (by decide : Nat.Prime 107)] at eq
  have prod : B * (13^x * 19^y) * mult a b c d =
      3^1 * (5^1 * (13^(x+1) * (19^(y+1) * (23^(a+1) * (31^(b+1) * (83^(c+1) * 107^(d+1))))))) := by
    unfold B mult
    ring
  rw [prod, eq]
  change 4 * (6 * _) = _
  ring

-- If S*s = 2*J*z + 30, multiply by w and reduce modulo S. A positive
-- residue which stays below S for the full range of z is impossible.
private def separates (J S w : ℕ) : Bool :=
  decide (0 < w*30 % S ∧ (w*(2*J) % S) * (10^21 / J) + w*30 % S < S)

private lemma separated {J S w z s : ℕ} (ok : separates J S w = true)
    (pos : 0 < J) (bound : J*z < 10^21) (eq : S*s = 2*J*z+30) : False := by
  unfold separates at ok
  obtain ⟨lo, hi⟩ := of_decide_eq_true ok
  have hz : z ≤ 10^21 / J := (Nat.le_div_iff_mul_le pos).mpr (by rw [mul_comm]; exact bound.le)
  have reduced : (w*(2*J) % S * z + w*30 % S) % S = 0 := by
    rw [Nat.add_mod_mod, Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]
    rw [mul_assoc, ← Nat.mul_add, ← eq, mul_left_comm, Nat.mul_mod_right]
  have hs := lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left (w*(2*J)%S) hz) (w*30%S)) hi
  rw [Nat.mod_eq_of_lt hs] at reduced
  omega

private def multiplier (m : ℕ) : ℕ :=
  if m = 107 then 12846661632 else
  if m = 11449 then 4485029200439 else
  if m = 1225043 then 655833988794469 else
  if m = 83 then 6818660352 else
  if m = 8881 then 56127676416 else
  if m = 950267 then 78073661030400 else
  if m = 6889 then 827157381120 else
  if m = 737123 then 88513498644480 else
  if m = 571787 then 192731578579741 else
  if m = 31 then 31128809057 else
  if m = 3317 then 398647968768 else
  if m = 354919 then 357575121640169 else
  if m = 2573 then 211591554048 else
  if m = 275311 then 1741711958784 else
  if m = 213559 then 25667727482880 else
  if m = 961 then 115489898496 else
  if m = 102827 then 12358488489984 else
  if m = 79763 then 504580866048 else
  if m = 29791 then 37843877552801 else
  if m = 3187637 then 383113544647680 else
  if m = 2472653 then 203346302100480 else
  if m = 923521 then 75937729609728 else
  if m = 23 then 9534767257 else
  if m = 2461 then 296008495104 else
  if m = 263327 then 157785220039393 else
  if m = 1909 then 157113298944 else
  if m = 204263 then 1293275210752 else
  if m = 158447 then 19059084656640 else
  if m = 529 then 341925151439 else
  if m = 56603 then 6808730664960 else
  if m = 43907 then 3613889986560 else
  if m = 12167 then 11488406605321 else
  if m = 1301869 then 156601340571648 else
  if m = 1009861 then 83119753801728 else
  if m = 279841 then 33659062714368 else
  0

set_option maxHeartbeats 0 in
private lemma modular_table : ∀ a b : Fin 5, ∀ c d : Fin 4,
    let m := mult a.val b.val c.val d.val
    let S := sCore a.val b.val c.val d.val
    m ≤ 3522985 → 1 < m → S < 2*(B*m) → separates (B*m) S (multiplier m) = true := by
  decide +kernel

private lemma modular_exclusion {a b c d z s : ℕ} (small : mult a b c d ≤ 3522985)
    (nontriv : 1 < mult a b c d) (deficit : sCore a b c d < 2*(B*mult a b c d))
    (bound : B*mult a b c d * z < 10^21)
    (eq : sCore a b c d * s = 2*(B*mult a b c d)*z+30) : False := by
  have aa : a < 5 := by
    by_contra! h
    have lo := Nat.pow_le_pow_right (by decide : 0 < 23) h
    unfold mult at small
    have := Nat.le_mul_of_pos_right (23^a) (by positivity : 0 < 31^b * (83^c * 107^d))
    simp only [mul_assoc] at small
    omega
  have bb : b < 5 := by
    by_contra! h
    have lo := Nat.pow_le_pow_right (by decide : 0 < 31) h
    have := Nat.le_mul_of_pos_right (31^b) (by positivity : 0 < 23^a * 83^c * 107^d)
    have e : 31^b * (23^a * 83^c * 107^d) = mult a b c d := by unfold mult; ac_rfl
    omega
  have cc : c < 4 := by
    by_contra! h
    have lo := Nat.pow_le_pow_right (by decide : 0 < 83) h
    have := Nat.le_mul_of_pos_right (83^c) (by positivity : 0 < 23^a * 31^b * 107^d)
    have e : 83^c * (23^a * 31^b * 107^d) = mult a b c d := by unfold mult; ac_rfl
    omega
  have dd : d < 4 := by
    by_contra! h
    have lo := Nat.pow_le_pow_right (by decide : 0 < 107) h
    have := Nat.le_mul_of_pos_left (107^d) (by positivity : 0 < 23^a * 31^b * 83^c)
    unfold mult at small
    omega
  exact separated (modular_table ⟨a, aa⟩ ⟨b, bb⟩ ⟨c, cc⟩ ⟨d, dd⟩ small nontriv deficit)
    (by unfold B mult; positivity) bound eq

private lemma sigma_lower (p e : ℕ) (hp : p.Prime) : p^e ≤ sigma 1 (p^e) := by
  rw [sigma_one_apply_prime_pow hp]
  exact Finset.single_le_sum (f := fun k : ℕ => p ^ k) (fun _ _ => Nat.zero_le _) (by simp)

private lemma sigma_extra {p e : ℕ} (hp : p.Prime) (he : 0 < e) (le : p ≤ 400) :
    p^e * 401 ≤ sigma 1 (p^e) * 400 := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [Nat.succ_eq_add_one]
  have lo : p^e ≤ sigma 1 (p^e) := sigma_lower p e hp
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ]
  rw [sigma_one_apply_prime_pow hp] at lo
  have hi : p^(e+1) ≤ p^e * 400 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ le
  omega

-- For the squarefree core, the possible tail products form one progression.
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private lemma forbidden : ∀ i : Fin 27,
    let z := 625373761 + 1560674304*i.val
    B.gcd z = 1 → ∀ j : Fin 600, z % (j.val+401) ≠ 0 := by
  decide +kernel

private lemma progression {z s q : ℕ} (eq : 46820229120*s = 2*B*z+30)
    (size : B*z < 10^21) (cop : B.Coprime z) (lo : 401 ≤ q) (hi : q ≤ 1000)
    (dvd : q ∣ z) : False := by
  have mod : (z+935300543) % 1560674304 = 0 := by
    have hint : 1560674304*s = 1564041791*z+1 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 30)
      rw [Nat.mul_add, ← mul_assoc, ← mul_assoc, mul_one]
      exact eq
    have e := congrArg (fun w : ℕ => 935300543*w % 1560674304) hint
    rw [mul_left_comm, Nat.mul_mod_right, Nat.mul_add, ← mul_assoc, mul_one] at e
    have h : 935300543 * 1564041791 % 1560674304 = 1 := by decide
    rw [Nat.add_mod, ← Nat.mod_mul_mod, h, one_mul, ← Nat.add_mod] at e
    exact e.symm
  have quot := Nat.mod_add_div (z+935300543) 1560674304
  let i := (z+935300543)/1560674304 - 1
  have hi' : i < 27 := by unfold B at size; dsimp [i]; omega
  have e : 625373761 + 1560674304*i = z := by dsimp [i]; omega
  have miss := forbidden ⟨i,hi'⟩
  dsimp only at miss
  rw [e] at miss
  have ne := miss cop.gcd_eq_one ⟨q-401, by omega⟩
  dsimp only at ne
  rw [Nat.sub_add_cancel lo] at ne
  exact ne (Nat.mod_eq_zero_of_dvd dvd)

private lemma squarefree_case {q r u v : ℕ} (qp : q.Prime) (rp : r.Prime)
    (hu : 0 < u) (qr : q < r) (cop : B.Coprime (q^u*r^v))
    (size : B * (q^u*r^v) < 10^21)
    (eq : 46820229120 * (sigma 1 (q^u)*sigma 1 (r^v)) = 2*B*(q^u*r^v)+30) : False := by
  have lo : 401 ≤ q := by
    by_contra! h
    have hh := Nat.mul_le_mul (sigma_extra qp hu (by omega)) (sigma_lower r v rp)
    rw [mul_right_comm _ 401, mul_right_comm _ 400] at hh
    have pos : 0 < q^u*r^v := Nat.mul_pos (pow_pos qp.pos _) (pow_pos rp.pos _)
    unfold B at eq
    linarith only [eq, hh, pos]
  have hi : q ≤ 1000 := by
    by_contra! h
    have hh := bound_mul (sigma_bound q u 1001 qp (by decide) h)
      (sigma_bound r v 1001 rp (by decide) (by omega))
    unfold B at eq
    norm_num at hh
    linarith only [eq, hh, Nat.zero_le (q^u*r^v)]
  exact progression eq size cop lo hi (dvd_mul_of_dvd_left (dvd_pow_self _ hu.ne') _)

private lemma singleton_exponents {x y m z : ℕ} (hm : 0 < m) (hz : 100 ≤ z)
    (hdef : ∀ d ∈ (B * (13^x * 19^y) * m * z).properDivisors, d.Deficient) :
    x = 0 ∧ y = 0 := by
  have big : B*100 ≤ B * (13^x * 19^y) * m * z := by
    exact Nat.mul_le_mul ((Nat.le_mul_of_pos_right B (by positivity : 0 < 13^x * 19^y)).trans
      (Nat.le_mul_of_pos_right _ hm)) hz
  constructor
  · by_contra h
    have dvd : B*13 ∣ B*(13^x*19^y)*m*z :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (Nat.mul_dvd_mul_left B (dvd_mul_of_dvd_left (dvd_pow_self _ h) _)) _) _
    have bad := deficient_sigma_lt (hdef _ (Nat.mem_properDivisors.mpr
      ⟨dvd, lt_of_lt_of_le (by decide : B*13 < B*100) big⟩))
    have val : sigma 1 (B*13) = 612007280640 := sigma_core 1 0 0 0 0 0
    rw [val] at bad
    exact absurd bad (by decide)
  · by_contra h
    have dvd : B*19 ∣ B*(13^x*19^y)*m*z :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (Nat.mul_dvd_mul_left B (dvd_mul_of_dvd_right (dvd_pow_self _ h) _)) _) _
    have bad := deficient_sigma_lt (hdef _ (Nat.mem_properDivisors.mpr
      ⟨dvd, lt_of_lt_of_le (by decide : B*19 < B*100) big⟩))
    have val : sigma 1 (B*19) = 891925364736 := sigma_core 0 1 0 0 0 0
    rw [val] at bad
    exact absurd bad (by decide)

private lemma small_factors (a b c d : ℕ) {p : ℕ} (hp : p.Prime) (large : 107 < p) :
    p.Coprime (B * mult a b c d) := by
  have h : p.Coprime 3 ∧ p.Coprime 5 ∧ p.Coprime 13 ∧ p.Coprime 19 ∧
      p.Coprime 23 ∧ p.Coprime 31 ∧ p.Coprime 83 ∧ p.Coprime 107 := by
    repeat' first | constructor | exact (Nat.coprime_primes hp (by decide)).mpr (by omega)
  obtain ⟨h3,h5,h13,h19,h23,h31,h83,h107⟩ := h
  have fixed : p.Coprime B :=
    ((((((h3.mul_right h5).mul_right h13).mul_right h19).mul_right h23).mul_right h31).mul_right h83).mul_right h107
  exact fixed.mul_right ((((h23.pow_right a).mul_right (h31.pow_right b)).mul_right
    (h83.pow_right c)).mul_right (h107.pow_right d))

private lemma upper_excess {m z S s : ℕ} (deficit : S < 2*(B*m))
    (ratio : s * (108*108) ≤ z*(109*109)) :
    S*s - 2*(B*m*z) ≤ T*(m*z) := by
  have h := bound_mul (show S*1 ≤ m*(2*B) by rw [mul_one, mul_comm m, mul_assoc]; exact deficit.le) ratio
  rw [mul_assoc B m z]
  unfold B T at *
  norm_num at h
  omega

private lemma no_thirty {a b c d q r u v : ℕ} (qp : q.Prime) (rp : r.Prime)
    (hu : 0 < u) (qr : q < r) (cop : B.Coprime (q^u*r^v))
    (size : B * mult a b c d * (q^u*r^v) < 10^21)
    (small : mult a b c d ≤ 3522985) (deficit : sCore a b c d < 2*(B*mult a b c d))
    (ab : 2*(B*mult a b c d*(q^u*r^v)) < sCore a b c d * (sigma 1 (q^u)*sigma 1 (r^v))) :
    31 ≤ sCore a b c d * (sigma 1 (q^u)*sigma 1 (r^v)) - 2*(B*mult a b c d*(q^u*r^v)) := by
  have dm : 30 ∣ B*mult a b c d*(q^u*r^v)*2 := by
    rw [mul_comm _ 2, ← mul_assoc 2, ← mul_assoc 2]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 30 ∣ 2*B) _) _
  rw [mul_comm _ 2] at dm
  have ds : 30 ∣ sCore a b c d * (sigma 1 (q^u)*sigma 1 (r^v)) := by
    unfold sCore
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 30 ∣ 6720) _) _) _) _) _
  by_contra! low
  have eq : sCore a b c d * (sigma 1 (q^u)*sigma 1 (r^v)) = 2*(B*mult a b c d)*(q^u*r^v)+30 := by
    rw [mul_assoc 2]; omega
  by_cases h : 1 < mult a b c d
  · exact modular_exclusion small h deficit size eq
  · have me : mult a b c d = 1 := by
      have pos : 0 < mult a b c d := by unfold mult; positivity
      omega
    have all : a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
      have h₁ (w x : ℕ) (hw : w*x = 1) : w = 1 ∧ x = 1 := by
        have l := Nat.le_of_dvd (by decide : 0 < 1) (show w ∣ 1 from hw ▸ dvd_mul_right w x)
        have r := Nat.le_of_dvd (by decide : 0 < 1) (show x ∣ 1 from hw ▸ dvd_mul_left x w)
        have h : w ≠ 0 ∧ x ≠ 0 := by rw [← mul_ne_zero_iff]; omega
        omega
      have h₂ {p e : ℕ} (h : 1 < p) (he : p^e = 1) : e = 0 := by
        by_contra hh
        have := Nat.le_of_dvd (by omega : 0 < p^e) (dvd_pow_self p hh)
        omega
      unfold mult at me
      obtain ⟨h3, hd⟩ := h₁ _ _ me
      obtain ⟨h2, hc⟩ := h₁ _ _ h3
      obtain ⟨ha, hb⟩ := h₁ _ _ h2
      exact ⟨h₂ (by decide) ha, h₂ (by decide) hb, h₂ (by decide) hc, h₂ (by decide) hd⟩
    rw [me, mul_one] at eq size
    obtain ⟨rfl,rfl,rfl,rfl⟩ := all
    exact squarefree_case qp rp hu qr cop size eq

private lemma conclude (x y a b c d : ℕ) {q r u v : ℕ} (qp : q.Prime) (rp : r.Prime)
    (large : 109 ≤ q) (gap : q+2 ≤ r) (hu : 0 < u) (hv : 0 < v) :
    let n := B * (13^x * 19^y) * mult a b c d * (q^u*r^v)
    n < 10^21 → n.Weird → (∀ w ∈ n.properDivisors, w.Deficient) → False := by
  have mp : 0 < mult a b c d := by unfold mult; positivity
  have qle : q ≤ q^u := Nat.le_self_pow hu.ne' _
  have rle : r ≤ r^v := Nat.le_self_pow hv.ne' _
  have big : 109*111 ≤ q^u*r^v := Nat.mul_le_mul (by omega) (by omega)
  dsimp only
  intro size weird deficient
  obtain ⟨rfl,rfl⟩ := singleton_exponents mp (by omega : 100 ≤ q^u*r^v) deficient
  simp only [pow_zero, mul_one] at size weird deficient
  have pos : 0 < B * mult a b c d := Nat.mul_pos (by decide) mp
  have rs : r ≤ 400000000 := by
    have hh := (Nat.mul_le_mul (Nat.le_mul_of_pos_right B mp)
      (Nat.mul_le_mul (by omega : 109 ≤ q^u) rle)).trans_lt size
    unfold B at hh
    omega
  have small : mult a b c d ≤ 3522985 := by
    have hh := (Nat.mul_le_mul_left (B*mult a b c d) big).trans_lt size
    unfold B at hh
    omega
  have core : sigma 1 (B * mult a b c d) = sCore a b c d := sigma_core 0 0 a b c d
  have deficit : sCore a b c d < 2 * (B * mult a b c d) := by
    rw [← core]
    exact deficient_sigma_lt (deficient _ (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _,
      lt_mul_of_one_lt_right pos (by omega)⟩))
  have cq := small_factors a b c d qp (by omega)
  have cr := small_factors a b c d rp (by omega)
  have qB := cq.of_dvd_right (dvd_mul_right B _)
  have rB := cr.of_dvd_right (dvd_mul_right B _)
  have eq : sigma 1 (B*mult a b c d * (q^u*r^v)) =
      sCore a b c d * (sigma 1 (q^u)*sigma 1 (r^v)) := by
    have cp := ((Nat.coprime_primes qp rp).mpr (by omega)).pow_left u
    rw [isMultiplicative_sigma.map_mul_of_coprime
        ((cq.symm.pow_right u).mul_right (cr.symm.pow_right v)), core,
        isMultiplicative_sigma.map_mul_of_coprime (cp.pow_right v)]
  have ab : 2*(B*mult a b c d*(q^u*r^v)) < sigma 1 (B*mult a b c d*(q^u*r^v)) := by
    simpa only [sigma_one_apply] using Nat.abundant_iff_sum_divisors.mp weird.1
  rw [eq] at ab
  have lo := no_thirty qp rp hu (by omega) ((qB.symm.pow_right u).mul_right (rB.symm.pow_right v))
    size small deficit ab
  have hi := upper_excess deficit (bound_mul (sigma_bound q u 109 qp (by decide) large)
    (sigma_bound r v 109 rp (by decide) (by omega)))
  apply weird.2
  apply pp_of_sum weird.1
  rw [eq]
  exact coverage a b c d u v qp rp (qp.coprime_iff_not_dvd.mp qB)
    (rp.coprime_iff_not_dvd.mp rB) (by omega) rs _ lo hi

end Weird107

open Weird107 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro xs ys hs _
  rcases hs with ⟨hs,ht,hl⟩
  match ys with
  | [(q,u),(r,v)] =>
    obtain ⟨large,_,qp,_,hu,gap,_,rp,_,hv,_⟩ := ht
    cases hs with | cons h3 hs =>
    cases hs with | cons h5 hs =>
    cases hs with | cons h13 hs =>
    cases hs with | cons h19 hs =>
    cases hs with | cons h23 hs =>
    cases hs with | cons h31 hs =>
    cases hs with | cons h83 hs =>
    cases hs with | cons h107 hs =>
    cases hs
    obtain ⟨_,hp3,_,he3⟩ := h3
    obtain ⟨_,hp5,_,he5⟩ := h5
    obtain ⟨_,hp13,he13,_⟩ := h13
    obtain ⟨_,hp19,he19,_⟩ := h19
    obtain ⟨_,hp23,he23,_⟩ := h23
    obtain ⟨_,hp31,he31,_⟩ := h31
    obtain ⟨_,hp83,he83,_⟩ := h83
    obtain ⟨_,hp107,he107,_⟩ := h107
    have pe (w : ℕ × ℕ) {p : ℕ} (hw : p = w.1) (he : 1 ≤ w.2) : ∃ e, w = (p,e+1) :=
      ⟨w.2-1, Prod.ext hw.symm (by dsimp; omega)⟩
    have one (w : ℕ × ℕ) {p : ℕ} (hw : p = w.1) (he : (true : Bool) = true → 1 = w.2) : w = (p,1) :=
      Prod.ext hw.symm (he rfl).symm
    cases one _ hp3 he3
    cases one _ hp5 he5
    obtain ⟨x,rfl⟩ := pe _ hp13 he13
    obtain ⟨y,rfl⟩ := pe _ hp19 he19
    obtain ⟨a,rfl⟩ := pe _ hp23 he23
    obtain ⟨b,rfl⟩ := pe _ hp31 he31
    obtain ⟨c,rfl⟩ := pe _ hp83 he83
    obtain ⟨d,rfl⟩ := pe _ hp107 he107
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    have prod : 3^1 * (5^1 * (13^(x+1) * (19^(y+1) * (23^(a+1) *
        (31^(b+1) * (83^(c+1) * (107^(d+1) * (q^u*r^v)))))))) =
        B * (13^x * 19^y) * mult a b c d * (q^u*r^v) := by unfold B mult; ring
    rw [prod]
    exact conclude x y a b c d qp rp large gap hu hv
  | [] => cases hl
  | [_] => cases hl
  | _ :: _ :: _ :: _ => simp at hl

