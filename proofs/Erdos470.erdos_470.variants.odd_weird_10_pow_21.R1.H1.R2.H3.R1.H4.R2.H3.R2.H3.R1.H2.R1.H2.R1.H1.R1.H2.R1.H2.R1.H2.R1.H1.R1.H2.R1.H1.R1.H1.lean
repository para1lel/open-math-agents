import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @para1lel
/-
# Six large primes after 3, 5 and 17

A single factor of 5 forces the next three primes to be 29, 31 and 37
and all six primes to be below 55. The proper divisors of their common
prefix 8482065 cover [29,7277266] by subset sums. Lifting this interval
suffices, since the excess is at most n/100 and is 6 modulo 12.

With a higher power of 5, the given hypothesis handles the prime 29.
The geometric bound leaves 31, 37 or 41. In all three cases, lift the
interval [65,31834] from the base 1275g, filling the last gap by shifts
using multiples of r from the divisors of 1275. Below the interval the
excess is 2 modulo 4, and only 2, 10 and 14 need further analysis.
Exclude these using progressively longer prefixes of the factorization,
first projecting the excess equation modulo the prefix divisor sum and
finally bounding the last prime by geometric and two-term inequalities.

The interval and sigma lemmas below are adapted from OMA.Erdos470S15T2:
https://github.com/lefttosolve2/open-math-agents/blob/f011eb41c82c7c2ed1fba6e7105375ad6babd1ee/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1.lean
-/


namespace SixAfter17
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


private abbrev base (g : ℕ) : ℕ := 1275*g
private abbrev T : ℕ := 31834

private lemma ginfo {g : ℕ} (hg : g = 31 ∨ g = 37 ∨ g = 41) : g.Prime ∧ 31 ≤ g ∧ 39525 ≤ base g := by
  rcases hg with rfl|rfl|rfl <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private lemma covered_base {g : ℕ} (hg : g = 31 ∨ g = 37 ∨ g = 41) : Covered (base g).properDivisors 65 T := by
  rcases hg with rfl|rfl|rfl
  · have h : Covered (base 31).properDivisors 65 31834 :=
      checkDivSet_sound (specs := [(3,1),(5,2),(17,1),(31,1)])
        (prefLen := 12) (targetSum := 31899) (by decide +kernel)
    exact fun x lo hi => h x lo (hi.trans (by decide))
  · have h : Covered (base 37).properDivisors 65 37576 :=
      checkDivSet_sound (specs := [(3,1),(5,2),(17,1),(37,1)])
        (prefLen := 12) (targetSum := 37641) (by decide +kernel)
    exact fun x lo hi => h x lo (hi.trans (by decide))
  · have h : Covered (base 41).properDivisors 65 41404 :=
      checkDivSet_sound (specs := [(3,1),(5,2),(17,1),(41,1)])
        (prefLen := 12) (targetSum := 41469) (by decide +kernel)
    exact fun x lo hi => h x lo (hi.trans (by decide))
private lemma res5 : Residues 1275 5 250 :=
  checkResidues_sound (ds := [1,3,17]) (by decide +kernel)
private lemma res17 : Residues 1275 17 250 :=
  checkResidues_sound (ds := [1,3,5,15,25]) (by decide +kernel)
private lemma resG {g : ℕ} (hg : g = 31 ∨ g = 37 ∨ g = 41) : Residues 1275 g 250 := by
  rcases hg with rfl|rfl|rfl <;>
    exact checkResidues_sound (ds := [1,3,5,15,17,25,51]) (by decide +kernel)
private lemma grow {g X p A : ℕ} (gp : 0 < g) (xp : 0 < X) (hp : 0 < p)
    (res : Residues 1275 p A) (size : p*65 + A ≤ T+1)
    (cov : Covered ((base g)*X).properDivisors 65 (T*X)) (e : ℕ) :
    Covered ((base g)*(X*p^e)).properDivisors 65 (T*(X*p^e)) := by
  have pos : 0 < (base g)*X := Nat.mul_pos (Nat.mul_pos (by decide) gp) xp
  rw [← mul_assoc, ← mul_assoc]
  exact cover_mul_pow pos hp (residues_mono (dvd_mul_of_dvd_left (dvd_mul_right 1275 g) X) pos res) cov
    (size.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right T xp) 1)) e


private def valu (g a b c : ℕ) : ℕ := 5^a * 17^b * g^c

private def palette : Finset ℕ := {1,3,5,15,17,25,51}
private abbrev hit (x : ℕ) := ∃ s ∈ palette.powerset, ∑ d ∈ s, d = x
private lemma pal_valid {m : ℕ} (hm : 51 < m) (dvd : 1275 ∣ m) : palette ⊆ m.properDivisors := by
  intro x hx
  have bounds : ∀ z ∈ palette, z ∣ 1275 ∧ z ≤ 51 := by decide
  have h := bounds x hx
  exact Nat.mem_properDivisors.mpr ⟨h.1.trans dvd, h.2.trans_lt hm⟩


private lemma cover_last {m p T : ℕ} (hm : 51 < m) (h5 : 1275 ∣ m) (hp : 25 < p)
    (hnd : ¬ p ∣ m) (hcov : Covered m.properDivisors 65 T)
    (step : 10*p + 65 ≤ T) (e : ℕ) :
    Covered (m * p ^ e).properDivisors 65 (T * p ^ e) := by
  have mp : 0 < m := by omega
  have pp : 0 < p := by omega
  have hres := residues_of_cover pp hnd (by omega : 65+p-1 ≤ T) hcov
  have first : Covered (m*p).properDivisors 65 (T*p) := by
    apply cover_mul mp pp hres hcov
    intro x hx high
    have add (d : ℕ) (dv : hit d) (lo : 65 ≤ x-d*p) (hi : x-d*p ≤ T) :
        ∃ u ⊆ (m*p).properDivisors, ∑ z ∈ u, z = x := by
      obtain ⟨u,hu,hs⟩ := hcov (x-d*p) lo hi
      obtain ⟨s,hs',sd⟩ := dv
      have sub := (Finset.mem_powerset.mp hs').trans (pal_valid hm h5)
      have dis : Disjoint u (s.image (p * ·)) := by
        rw [Finset.disjoint_left]
        intro z hz hz'
        obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hz'
        exact hnd (dvd_trans (dvd_mul_right _ _) (Nat.mem_properDivisors.mp (hu hz)).1)
      refine ⟨u ∪ s.image (p * ·), Finset.union_subset
        (hu.trans (properDivisors_mono (dvd_mul_right m p) (Nat.mul_pos mp pp))) ?_, ?_⟩
      · intro z hz
        obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
        have h := Nat.mem_properDivisors.mp (sub ht)
        rw [mul_comm p]
        exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right h.1 p,
          Nat.mul_lt_mul_of_pos_right h.2 pp⟩
      · rw [Finset.sum_union dis,hs,
          Finset.sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left pp he),
          ← Finset.mul_sum,sd,mul_comm p d];omega
    by_cases m0 : x ≤ T+6*p
    · exact add 6 (by unfold hit; decide +kernel) (by omega) (by omega)
    by_cases m1 : x ≤ T+15*p
    · exact add 15 (by unfold hit; decide +kernel) (by omega) (by omega)
    by_cases m2 : x ≤ T+22*p
    · exact add 22 (by unfold hit; decide +kernel) (by omega) (by omega)
    by_cases m3 : x ≤ T+30*p
    · exact add 30 (by unfold hit; decide +kernel) (by omega) (by omega)
    by_cases m4 : x ≤ T+38*p
    · exact add 38 (by unfold hit; decide +kernel) (by omega) (by omega)
    by_cases m5 : x ≤ T+46*p
    · exact add 46 (by unfold hit; decide +kernel) (by omega) (by omega)
    by_cases m6 : x ≤ T+54*p
    · exact add 54 (by unfold hit; decide +kernel) (by omega) (by omega)
    exact add 62 (by unfold hit; decide +kernel) (by omega) (by omega)
  cases e with
  | zero => simpa using hcov
  | succ e =>
    rw [pow_succ', ← mul_assoc, ← mul_assoc]
    apply cover_mul_pow (Nat.mul_pos mp pp) pp
      (residues_mono (dvd_mul_right m p) (Nat.mul_pos mp pp) hres) first
    have := Nat.mul_le_mul_left T (show 7 ≤ p by omega)
    omega


private lemma coverage {g : ℕ} (hg : g = 31 ∨ g = 37 ∨ g = 41) (a b c f e t u v : ℕ) {k m p q r : ℕ}
    (kp : k.Prime) (mp : m.Prime) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (g1 : k+2 ≤ m) (g2 : m+2 ≤ p) (g3 : p+2 ≤ q) (qr : q < r)
    (ck : k.Coprime ((base g)*valu g a b c))
    (cm : m.Coprime ((base g)*valu g a b c)) (cp : p.Coprime ((base g)*valu g a b c))
    (cq : q.Coprime ((base g)*valu g a b c)) (cr : r.Coprime ((base g)*valu g a b c))
    (cut : 37 ≤ k) (ks : k ≤ 60) (hf : 0 < f)
    (he : 0 < e) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (size : (base g)*valu g a b c*(k^f*(m^e*(p^t*(q^u*r^v)))) < 10^21) :
    Covered ((base g)*valu g a b c*(k^f*(m^e*(p^t*(q^u*r^v))))).properDivisors 65
      (T * (valu g a b c * (k^f*(m^e*(p^t*(q^u*r^v)))))) := by
  obtain ⟨gp,gl,bl⟩ := ginfo hg
  have gp0 := gp.pos
  have bp : 0 < base g := by omega
  have vp : 0 < valu g a b c := by unfold valu; positivity
  have kf := Nat.le_self_pow hf.ne' k
  have me := Nat.le_self_pow he.ne' m
  have pt := Nat.le_self_pow ht.ne' p
  have qu := Nat.le_self_pow hu.ne' q
  have rv := Nat.le_self_pow hv.ne' r
  have small := (Nat.mul_le_mul (bl.trans (Nat.le_mul_of_pos_right (base g) vp))
    (Nat.mul_le_mul kf (Nat.mul_le_mul me (Nat.mul_le_mul pt (Nat.mul_le_mul qu rv))))).trans_lt size
  have ml : 41 ≤ m := by
    have low : 39 ≤ m := by omega
    by_contra! bad; interval_cases m <;> revert mp <;> decide
  have pl : 43 ≤ p := by omega
  have ql : 45 ≤ q := by omega
  have km : k < m := by omega
  have mm : m < p := by omega
  have pq : p < q := by omega
  have ms : m ≤ 6000 := by
    by_contra! h
    have no := (Nat.mul_le_mul_left 39525 (Nat.mul_le_mul cut (Nat.mul_le_mul h.le
      (Nat.mul_le_mul (h.trans mm).le (Nat.mul_le_mul (h.trans (mm.trans pq)).le
        (h.trans (mm.trans (pq.trans qr))).le))))).trans_lt small
    exact absurd no (by decide)
  have ps : p ≤ 30000 := by
    by_contra! h
    have no := (Nat.mul_le_mul_left 39525 (Nat.mul_le_mul cut (Nat.mul_le_mul ml
      (Nat.mul_le_mul h.le (Nat.mul_le_mul (h.trans pq).le (h.trans (pq.trans qr)).le))))).trans_lt small
    exact absurd no (by decide)
  have qs : q ≤ 650000 := by
    by_contra! h
    have no := (Nat.mul_le_mul_left 39525 (Nat.mul_le_mul cut (Nat.mul_le_mul ml
      (Nat.mul_le_mul pl (Nat.mul_le_mul h.le (h.trans qr).le))))).trans_lt small
    exact absurd no (by decide)
  have rs : r ≤ 9000000000 := by
    have no := (Nat.mul_le_mul_left 39525 (Nat.mul_le_mul cut (Nat.mul_le_mul ml
      (Nat.mul_le_mul pl (Nat.mul_le_mul_right r ql))))).trans_lt small
    omega
  have h0 : Covered ((base g)*1).properDivisors 65 (T*1) := by simpa using covered_base hg
  have h1 := grow gp0 (by positivity) (by decide) res5 (by decide) h0 a
  have h2 := grow gp0 (by positivity) (by decide) res17 (by decide) h1 b
  have h3 := grow gp0 (by positivity) gp0 (resG hg) (by rcases hg with rfl|rfl|rfl <;> decide) h2 c
  rw [one_mul] at h3
  have pos : 0 < (base g)*valu g a b c := Nat.mul_pos bp vp
  have lo : T ≤ T*valu g a b c := Nat.le_mul_of_pos_right _ vp
  have h4 := cover_mul_fresh_pow pos kp.pos (by decide : 1 ≤ 65)
    (kp.coprime_iff_not_dvd.mp ck) h3 (by unfold T valu at *;omega) f
  have lo0 := Nat.mul_le_mul lo (cut.trans kf)
  have pos0 := Nat.mul_pos pos (pow_pos kp.pos f)
  have mk := cm.mul_right (((Nat.coprime_primes mp kp).mpr km.ne').pow_right f)
  have pk := cp.mul_right (((Nat.coprime_primes pp kp).mpr (km.trans mm).ne').pow_right f)
  have qk := cq.mul_right (((Nat.coprime_primes qp kp).mpr (km.trans (mm.trans pq)).ne').pow_right f)
  have rk := cr.mul_right (((Nat.coprime_primes rp kp).mpr (km.trans (mm.trans (pq.trans qr))).ne').pow_right f)
  have h5 := cover_mul_fresh_pow pos0 mp.pos (by decide : 1 ≤ 65)
    (mp.coprime_iff_not_dvd.mp mk) h4 (by unfold T valu at *;omega) e
  have lo1 := Nat.mul_le_mul lo0 (ml.trans me)
  have pm := pk.mul_right (((Nat.coprime_primes pp mp).mpr mm.ne').pow_right e)
  have pos1 := Nat.mul_pos pos0 (pow_pos mp.pos e)
  have h6 := cover_mul_fresh_pow pos1 pp.pos (by decide : 1 ≤ 65)
    (pp.coprime_iff_not_dvd.mp pm) h5 (by unfold T valu at *;omega) t
  have lo2 := Nat.mul_le_mul lo1 (pl.trans pt)
  have qm := qk.mul_right (((Nat.coprime_primes qp mp).mpr (mm.trans pq).ne').pow_right e)
  have qt := qm.mul_right (((Nat.coprime_primes qp pp).mpr pq.ne').pow_right t)
  have pos2 := Nat.mul_pos pos1 (pow_pos pp.pos t)
  have h7 := cover_mul_fresh_pow pos2 qp.pos (by decide : 1 ≤ 65)
    (qp.coprime_iff_not_dvd.mp qt) h6 (by unfold T valu at *;omega) u
  have lo3 := Nat.mul_le_mul lo2 (ql.trans qu)
  have rm := rk.mul_right (((Nat.coprime_primes rp mp).mpr (mm.trans (pq.trans qr)).ne').pow_right e)
  have rt := rm.mul_right (((Nat.coprime_primes rp pp).mpr (pq.trans qr).ne').pow_right t)
  have ru := rt.mul_right (((Nat.coprime_primes rp qp).mpr qr.ne').pow_right u)
  have pos3 := Nat.mul_pos pos2 (pow_pos qp.pos u)
  have dv : 1275 ∣ (base g)*valu g a b c*k^f*m^e*p^t*q^u :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 1275 g) _) _) _) _) _
  have big : 51 < (base g)*valu g a b c*k^f*m^e*p^t*q^u := by
    have h := Nat.mul_le_mul (bl.trans (Nat.le_mul_of_pos_right (base g) vp)) (Nat.mul_le_mul (cut.trans kf)
      (Nat.mul_le_mul (ml.trans me) (Nat.mul_le_mul (pl.trans pt) (ql.trans qu))))
    simp only [mul_assoc] at h ⊢
    omega
  have h8 := cover_last big dv (by omega : 25 < r)
    (rp.coprime_iff_not_dvd.mp ru) h7 (by unfold T valu at *;omega) v
  simpa only [valu,mul_assoc] using h8

private lemma power_bound {p a k m : ℕ} (hp : 0 < p) (mp : 0 < m)
    (small : m ≤ 364854326) (dv : p^a ∣ m) (lim : 364854326 < p^k) : a < k := by
  by_contra! h
  exact (not_lt_of_ge ((Nat.pow_le_pow_right hp h).trans ((Nat.le_of_dvd mp dv).trans small))) lim

private lemma prefix_bounds {g : ℕ} (hg : g = 31 ∨ g = 37 ∨ g = 41) {a b c k f m e p t q u r v : ℕ}
    (cut : 37 ≤ k) (km : k < m) (mm : m < p) (pq : p < q) (qr : q < r)
    (hf : 0 < f) (he : 0 < e) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (size : (base g)*valu g a b c*(k^f*(m^e*(p^t*(q^u*r^v)))) < 10^21) :
    a < 13 ∧ b < 8 ∧ c < 7 ∧ f ≤ 6 ∧ e ≤ 6 ∧ t ≤ 6 ∧ u ≤ 6 ∧ v ≤ 6 := by
  obtain ⟨gp,gl,bl⟩ := ginfo hg
  have gp0 := gp.pos
  have mp : 0 < valu g a b c := by unfold valu; positivity
  have kf := cut.trans (Nat.le_self_pow hf.ne' k)
  have ml := cut.trans km.le
  have me := ml.trans (Nat.le_self_pow he.ne' _)
  have pt : 37 ≤ p^t := le_trans (by omega : 37 ≤ p) (Nat.le_self_pow ht.ne' _)
  have qu : 37 ≤ q^u := le_trans (by omega : 37 ≤ q) (Nat.le_self_pow hu.ne' _)
  have rv : 37 ≤ r^v := le_trans (by omega : 37 ≤ r) (Nat.le_self_pow hv.ne' _)
  have sz := (Nat.mul_le_mul_left ((base g)*valu g a b c)
    (Nat.mul_le_mul kf (Nat.mul_le_mul me (Nat.mul_le_mul pt (Nat.mul_le_mul qu rv))))).trans_lt size
  have small : valu g a b c ≤ 364854326 := by
    have hn := Nat.mul_le_mul_right (valu g a b c) bl
    omega
  have fs : f ≤ 6 := by
    by_contra! h
    have lo : 37^7 ≤ k^f := (Nat.pow_le_pow_left cut 7).trans (Nat.pow_le_pow_right (by omega : 0 < k) h)
    have no := (Nat.mul_le_mul (bl.trans (Nat.le_mul_of_pos_right (base g) mp))
      (Nat.mul_le_mul lo (Nat.mul_le_mul me (Nat.mul_le_mul pt (Nat.mul_le_mul qu rv))))).trans_lt size
    exact absurd no (by decide)
  have es : e ≤ 6 := by
    by_contra! h
    have lo : 37^7 ≤ m^e := (Nat.pow_le_pow_left ml 7).trans (Nat.pow_le_pow_right (by omega : 0 < m) h)
    have no := (Nat.mul_le_mul (bl.trans (Nat.le_mul_of_pos_right (base g) mp))
      (Nat.mul_le_mul kf (Nat.mul_le_mul lo (Nat.mul_le_mul pt (Nat.mul_le_mul qu rv))))).trans_lt size
    exact absurd no (by decide)
  have ts : t ≤ 6 := by
    by_contra! h
    have lo : 37^7 ≤ p^t := (Nat.pow_le_pow_left (by omega : 37 ≤ p) 7).trans (Nat.pow_le_pow_right (by omega : 0 < p) h)
    have no := (Nat.mul_le_mul (bl.trans (Nat.le_mul_of_pos_right (base g) mp))
      (Nat.mul_le_mul kf (Nat.mul_le_mul me (Nat.mul_le_mul lo (Nat.mul_le_mul qu rv))))).trans_lt size
    exact absurd no (by decide)
  have us : u ≤ 6 := by
    by_contra! h
    have lo : 37^7 ≤ q^u := (Nat.pow_le_pow_left (by omega : 37 ≤ q) 7).trans (Nat.pow_le_pow_right (by omega : 0 < q) h)
    have no := (Nat.mul_le_mul (bl.trans (Nat.le_mul_of_pos_right (base g) mp))
      (Nat.mul_le_mul kf (Nat.mul_le_mul me (Nat.mul_le_mul pt (Nat.mul_le_mul lo rv))))).trans_lt size
    exact absurd no (by decide)
  have vs : v ≤ 6 := by
    by_contra! h
    have lo : 37^7 ≤ r^v := (Nat.pow_le_pow_left (by omega : 37 ≤ r) 7).trans (Nat.pow_le_pow_right (by omega : 0 < r) h)
    have no := (Nat.mul_le_mul (bl.trans (Nat.le_mul_of_pos_right (base g) mp))
      (Nat.mul_le_mul kf (Nat.mul_le_mul me (Nat.mul_le_mul pt (Nat.mul_le_mul qu lo))))).trans_lt size
    exact absurd no (by decide)
  exact ⟨power_bound (by decide : 0 < 5) mp small
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (by decide),
    power_bound (by decide : 0 < 17) mp small
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (by decide),
    power_bound gp0 mp small (dvd_mul_left _ _) (by rcases hg with rfl|rfl|rfl <;> decide),fs,es,ts,us,vs⟩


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
private lemma upper_five {g : ℕ} (hg : g = 31 ∨ g = 37 ∨ g = 41) {m z S s : ℕ} (deficit : S < 2*(base g*m))
    (ratio : s * (36*(36*(36*(36*36)))) ≤ z*(37*(37*(37*(37*37))))) :
    S*s - 2*(base g*m*z) ≤ T*(m*z) := by
  have h := bound_mul (show S*1 ≤ m*(2*base g) by rw [mul_one, mul_comm m, mul_assoc]; exact deficit.le) ratio
  rw [mul_assoc (base g) m z]
  rcases hg with rfl|rfl|rfl <;> unfold base T at * <;> norm_num at h <;> omega

private lemma tiny {g a : ℕ} (hg : g = 31 ∨ g = 37 ∨ g = 41) (dvd : base g ∣ a) (pos : 0 < a)
    (ha : a.Abundant) (sm : 4 ∣ sigma 1 a) (no : Odd a)
    (lo : ¬65 ≤ sigma 1 a - 2*a) (posE : 0 < sigma 1 a - 2*a)
    (exc : sigma 1 a - 2*a ∉ ([2,10,14] : List ℕ)) : a.Pseudoperfect := by
  have bl := (ginfo hg).2.2
  have sub := pal_valid (show 51 < a by have := Nat.le_of_dvd pos dvd;omega)
    (dvd_trans (dvd_mul_right 1275 g) dvd)
  have small : ∀ x ∈ ([6,18,22,26,30,34,38,42,46,50,54,58,62] : List ℕ), hit x := by
    simp only [List.forall_mem_cons,hit]
    decide +kernel
  obtain ⟨w,hw⟩ := no
  obtain ⟨s,hs,sd⟩ := small (sigma 1 a - 2*a) (by simp at exc ⊢;omega)
  exact pp_of_sum ha ⟨s,(Finset.mem_powerset.mp hs).trans sub,sd⟩

private lemma bound_five {J S E k f m e p q r t u v : ℕ}
    (Epos : 0 < E) (defi : S < 2*J)
    (kp : k.Prime) (mp : m.Prime) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (cut : 37 ≤ k) (km : k < m) (mm : m < p) (pq : p < q) (qr : q < r)
    (eq : S * (sigma 1 (k^f)*(sigma 1 (m^e)*(sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v))))) =
        2*J*(k^f*(m^e*(p^t*(q^u*r^v))))+E) : k ≤ (54*S)/(10*(2*J-S))+1 := by
  let D := 2*J-S
  have dp : 0 < D := Nat.sub_pos_of_lt defi
  have de : S + D = 2*J := Nat.add_sub_of_le defi.le
  have hh := bound_mul (sigma_bound k f k kp kp.one_lt.le le_rfl)
    (bound_mul (sigma_bound m e k mp kp.one_lt.le km.le)
      (bound_mul (sigma_bound p t k pp kp.one_lt.le (by omega))
        (bound_mul (sigma_bound q u k qp kp.one_lt.le (by omega))
          (sigma_bound r v k rp kp.one_lt.le (by omega)))))
  have h := Nat.mul_le_mul_left S hh
  rw [← mul_assoc, eq, Nat.add_mul] at h
  let z := k-1
  have zp : 1 ≤ z := by unfold z;omega
  have lt : 2*J*(k^f*(m^e*(p^t*(q^u*r^v))))*(z*(z*(z*(z*z)))) <
      S*((k^f*(m^e*(p^t*(q^u*r^v))))*(k*(k*(k*(k*k))))) :=
    lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.mul_pos Epos (by positivity : 0 < z*(z*(z*(z*z)))))) h
  rw [mul_right_comm (2*J), mul_comm _ (k^f*(m^e*(p^t*(q^u*r^v)))), mul_left_comm S] at lt
  have bound := Nat.lt_of_mul_lt_mul_left lt
  have hzz : D*(z*(z*(z*(z*z)))) < S*(5*(z*(z*(z*z)))+10*(z*(z*z))+10*(z*z)+5*z+1) := by
    have keq : k = z+1 := (Nat.sub_add_cancel kp.one_lt.le).symm
    rw [← de, keq] at bound
    linarith only [bound]
  have zbound : 10*D*z ≤ 54*S := by
    by_contra! h
    have h3 := Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos zp (Nat.mul_pos zp (Nat.mul_pos zp zp)))
    have zl : 36 ≤ z := by unfold z;omega
    have zz : 36*z ≤ z*z := Nat.mul_le_mul_right _ zl
    have zzz : 36*(z*z) ≤ z*(z*z) := Nat.mul_le_mul_right _ zl
    have zzzz : 36*(z*(z*z)) ≤ z*(z*(z*z)) := Nat.mul_le_mul_right _ zl
    have h4 := Nat.mul_le_mul_left S (show 10*(5*(z*(z*(z*z)))+10*(z*(z*z))+10*(z*z)+5*z+1) ≤
      54*(z*(z*(z*z))) by omega)
    linarith only [h3,h4,hzz]
  have zd : z ≤ (54*S)/(10*D) := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 10) dp)).mpr (by rwa [mul_comm])
  exact le_trans (show k ≤ z+1 by unfold z;omega) (Nat.add_le_add_right zd _)

private def multiplier (J S : ℕ) : ℕ :=
  let g := Nat.gcd (2*J) S
  let modulus := S/g
  if 30 < g then modulus else
    (Nat.gcdA (2*J/g) modulus % (modulus : ℤ)).toNat

private def quick (J S E : ℕ) : Bool :=
  let w := multiplier J S
  let a := w*(2*J)%S
  let b := w*E%S
  decide (0 < b ∧ a*(10^21/J)+b < S)

private lemma quick_ok {J S E s z : ℕ} (ok : quick J S E = true)
    (pos : 0 < J) (bound : J*z < 10^21) (eq : S*s = 2*J*z+E) : False := by
  let w := multiplier J S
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


private lemma deficient_sigma_lt {d : ℕ} (hdef : d.Deficient) : sigma 1 d < 2 * d := by
  have hsum : ∑ x ∈ d.properDivisors, x < d := hdef
  have hdiv := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := d)
  rw [sigma_one_apply]
  omega

private lemma tail_bounds {J S E q r u v : ℕ}
    (Epos : 0 < E) (defi : S < 2*J) (qp : q.Prime) (rp : r.Prime)
    (qr : q < r)
    (eq : S * (sigma 1 (q^u)*sigma 1 (r^v)) = 2*J*(q^u*r^v)+E)
    (defq : S*(q+1) < 2*J*q) :
    S/(2*J-S) < q ∧ q ≤ (3*S)/(2*J-S)+1 := by
  let D := 2*J-S
  have dp : 0 < D := Nat.sub_pos_of_lt defi
  have de : S + D = 2*J := Nat.add_sub_of_le defi.le
  have lo : S < D*q := by rw [← de, Nat.add_mul, Nat.mul_add] at defq;omega
  refine ⟨(Nat.div_lt_iff_lt_mul dp).mpr (by rw [mul_comm];exact lo), ?_⟩
  have hh := bound_mul (sigma_bound q u q qp qp.one_lt.le le_rfl)
    (sigma_bound r v q rp qp.one_lt.le qr.le)
  have t := Nat.mul_le_mul_left S hh
  rw [← mul_assoc, eq, Nat.add_mul] at t
  have pos : 0 < (q-1)*(q-1) := Nat.mul_pos (by have := qp.one_lt;omega) (by have := qp.one_lt;omega)
  have lt : 2*J*(q^u*r^v)*((q-1)*(q-1)) < S*(q^u*r^v*(q*q)) :=
    lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.mul_pos Epos pos)) t
  rw [mul_right_comm (2*J), mul_comm _ (q^u*r^v), mul_left_comm S] at lt
  have bound := Nat.lt_of_mul_lt_mul_left lt
  let z := q-1
  have zp : 1 ≤ z := by unfold z;have := qp.one_lt;omega
  have hzz : D*(z*z) < S*(2*z+1) := by
    have qeq : q = z+1 := (Nat.sub_add_cancel qp.one_lt.le).symm
    change 2*J*(z*z) < S*(q*q) at bound
    rw [← de, qeq] at bound
    linarith only [bound]
  have zbound : D*z ≤ 3*S := by
    by_contra! h
    have h3 := Nat.mul_lt_mul_of_pos_right h zp
    have h4 := Nat.mul_le_mul_left S (show 2*z+1 ≤ 3*z by omega)
    linarith only [h3,h4,hzz]
  have zd : z ≤ (3*S)/D := (Nat.le_div_iff_mul_le dp).mpr (by rwa [mul_comm])
  exact le_trans (show q ≤ z+1 by unfold z;omega) (Nat.add_le_add_right zd _)

private def checkLast (J S E Q : ℕ) : Bool :=
  let lo := max (Q+1) ((S-E)/(2*J-S))
  let hi := 2*J/(2*J-S)
  (List.range' lo (hi+1-lo)).all fun r =>
    (List.range' 1 6).all fun v => S*powerSum r v != 2*J*r^v+E

private lemma checkLast_ok {J S E Q r v : ℕ} (Epos : 0 < E) (defi : S < 2*J)
    (rp : r.Prime) (qr : Q < r) (hv : 0 < v) (vs : v ≤ 6)
    (eq : S*sigma 1 (r^v) = 2*J*r^v+E) (ok : checkLast J S E Q) : False := by
  let D := 2*J-S
  have dp : 0 < D := Nat.sub_pos_of_lt defi
  have de : S + D = 2*J := Nat.add_sub_of_le defi.le
  have pos := pow_pos rp.pos v
  have hi : r ≤ 2*J/D := by
    have h := Nat.mul_le_mul_left S (sigma_bound r v r rp rp.one_lt.le le_rfl)
    rw [← mul_assoc,eq,Nat.add_mul] at h
    have lt := lt_of_lt_of_le (Nat.lt_add_of_pos_right
      (Nat.mul_pos Epos (by have := rp.one_lt;omega : 0 < r-1))) h
    rw [mul_right_comm (2*J), mul_comm _ (r^v), mul_left_comm S] at lt
    have bound := Nat.lt_of_mul_lt_mul_left lt
    have he : 2*J*(r-1) + 2*J = 2*J*r := by
      rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel rp.one_lt.le]
    apply (Nat.le_div_iff_mul_le dp).mpr
    rw [← de] at he bound ⊢
    linarith only [he,bound]
  have lo : (S-E)/D ≤ r := by
    have hs := geom_sum_mul_of_one_le rp.one_lt.le (v+1)
    rw [← sigma_one_apply_prime_pow rp,pow_succ] at hs
    have geom : sigma 1 (r^v) * (r-1) + 1 = r^v*r := by
      have := Nat.mul_pos pos rp.pos
      omega
    have base : r^v+1 ≤ sigma 1 (r^v) := by
      rw [sigma_one_apply_prime_pow rp,Finset.sum_range_succ]
      have h : (1 : ℕ) ≤ ∑ k ∈ Finset.range v, r^k := by
        exact le_trans (by simp : 1 ≤ r^0) (Finset.single_le_sum (f := fun k => r^k)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hv))
      omega
    have add : (r-1)+1 = r := Nat.sub_add_cancel rp.one_lt.le
    have hh : (r+1)*r^v ≤ r*sigma 1 (r^v) := by
      have hs : sigma 1 (r^v) * (r-1)+sigma 1 (r^v) = sigma 1 (r^v)*r := by
        rw [← Nat.mul_succ,Nat.succ_eq_add_one,add]
      linarith only [hs,geom,base]
    have h := Nat.mul_le_mul_left S hh
    rw [mul_left_comm S r,eq] at h
    have bound : S*r^v ≤ (r*D+E)*r^v := by
      rw [← de] at h
      linarith only [h,Nat.mul_le_mul_right E (Nat.le_self_pow hv.ne' r)]
    have h₆ := Nat.le_of_mul_le_mul_right bound pos
    exact le_trans (Nat.div_le_div_right (by omega : S-E ≤ r*D)) (by rw [Nat.mul_div_cancel _ dp])
  have mem : r ∈ List.range' (max (Q+1) ((S-E)/D)) (2*J/D+1-max (Q+1) ((S-E)/D)) := by
    rw [List.mem_range']
    refine ⟨r-max (Q+1) ((S-E)/D),by omega,?_⟩
    simp only [one_mul]
    omega
  have vm : v ∈ List.range' 1 6 := by
    rw [List.mem_range']; exact ⟨v-1,by omega,by omega⟩
  have chk := List.all_eq_true.mp (List.all_eq_true.mp ok r mem) v vm
  rw [powerSum_eq_sigma rp] at eq
  exact (bne_iff_ne.mp chk) eq

private def rejectTail (J S E R : ℕ) : Bool :=
  let lo := max R (S/(2*J-S)+1)
  let hi := (3*S)/(2*J-S)+1
  quick J S E || (List.range' lo (hi+1-lo)).all fun q =>
    Nat.gcd q 30030 != 1 || (List.range' 1 6).all fun u =>
      let n := J*q^u
      let s := S*powerSum q u
      decide (10^21 ≤ n*q ∨ 2*n ≤ s) || checkLast n s E q
private lemma tail_contradiction {J S E R q r u v : ℕ} (cut : R ≤ q) (large : 40 < R)
    (jp : 0 < J) (sj : sigma 1 J = S)
    (Epos : 0 < E) (defi : S < 2*J) (qp : q.Prime) (rp : r.Prime)
    (qr : q < r) (hu : 0 < u) (hv : 0 < v) (cq : q.Coprime J)
    (size : J*(q^u*r^v) < 10^21)
    (us : u ≤ 6) (vs : v ≤ 6)
    (deficient : ∀ w ∈ (J*(q^u*r^v)).properDivisors, w.Deficient)
    (eq : S * (sigma 1 (q^u)*sigma 1 (r^v)) = 2*J*(q^u*r^v)+E)
    (ok : rejectTail J S E R) : False := by
  have less : q < q^u*r^v := lt_of_le_of_lt (Nat.le_self_pow hu.ne' _)
    (lt_mul_of_one_lt_right (pow_pos qp.pos _) (Nat.one_lt_pow hv.ne' rp.one_lt))
  have defq := deficient_sigma_lt (deficient (J*q) (Nat.mem_properDivisors.mpr
    ⟨Nat.mul_dvd_mul_left J (dvd_mul_of_dvd_left (dvd_pow_self _ hu.ne') _),
      Nat.mul_lt_mul_of_pos_left less jp⟩))
  have qsum : sigma 1 q = q+1 := by
    have hs := powerSum_eq_sigma qp 1
    simpa only [pow_one, powerSum, one_mul] using hs
  rw [isMultiplicative_sigma.map_mul_of_coprime cq.symm, qsum, sj, ← mul_assoc 2] at defq
  obtain ⟨lo,hi⟩ := tail_bounds Epos defi qp rp qr eq defq
  have cf : q.Coprime 30030 := by
    have h : q.Coprime 2 ∧ q.Coprime 3 ∧ q.Coprime 5 ∧ q.Coprime 7 ∧
        q.Coprime 11 ∧ q.Coprime 13 := by
      repeat' first | constructor | exact (Nat.coprime_primes qp (by decide)).mpr (by omega)
    obtain ⟨h2,h3,h5,h7,h11,h13⟩ := h
    exact ((((h2.mul_right h3).mul_right h5).mul_right h7).mul_right h11).mul_right h13
  unfold rejectTail at ok
  dsimp only at ok
  simp only [Bool.or_eq_true] at ok
  rcases ok with short|full
  · exact quick_ok short jp size eq
  have mem : q ∈ List.range' (max R (S/(2*J-S)+1))
      ((3*S)/(2*J-S)+1+1-max R (S/(2*J-S)+1)) := by
    rw [List.mem_range']
    refine ⟨q-max R (S/(2*J-S)+1), by omega, ?_⟩
    simp only [one_mul]
    omega
  have op := List.all_eq_true.mp full q mem
  simp only [cf.gcd_eq_one, bne_self_eq_false, Bool.false_or] at op
  have um : u ∈ List.range' 1 6 := by
    rw [List.mem_range']; exact ⟨u-1,by omega,by omega⟩
  have term := List.all_eq_true.mp op u um
  have sjq : sigma 1 (J*q^u) = S * powerSum q u := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right _),sj,powerSum_eq_sigma qp]
  have jqp : 0 < J*q^u := Nat.mul_pos jp (pow_pos qp.pos _)
  rw [← mul_assoc J] at size deficient
  rw [← mul_assoc S,powerSum_eq_sigma qp,← mul_assoc (2*J),mul_assoc 2 J] at eq
  have d := deficient_sigma_lt (deficient (J*q^u) (Nat.mem_properDivisors.mpr
    ⟨dvd_mul_right _ _,lt_mul_of_one_lt_right jqp (Nat.one_lt_pow hv.ne' rp.one_lt)⟩))
  rw [sjq] at d
  have nsmall : J*q^u*q < 10^21 :=
    (Nat.mul_le_mul_left _ (qr.le.trans (Nat.le_self_pow hv.ne' _))).trans_lt size
  simp only [not_le_of_gt nsmall,not_le_of_gt d,or_self,decide_false,Bool.false_or] at term
  exact checkLast_ok Epos d rp qr hv vs eq term

private lemma bound_three {J S E p q r t u v : ℕ}
    (Epos : 0 < E) (defi : S < 2*J) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (cut : 40 < p) (pq : p < q) (qr : q < r)
    (eq : S * (sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v))) = 2*J*(p^t*(q^u*r^v))+E)
    (defp : S*(p+1) < 2*J*p) :
    S/(2*J-S) < p ∧ p ≤ (31*S)/(10*(2*J-S))+1 := by
  let D := 2*J-S
  have dp : 0 < D := Nat.sub_pos_of_lt defi
  have de : S + D = 2*J := Nat.add_sub_of_le defi.le
  have lo : S < D*p := by rw [← de, Nat.add_mul, Nat.mul_add] at defp;omega
  refine ⟨(Nat.div_lt_iff_lt_mul dp).mpr (by rw [mul_comm];exact lo), ?_⟩
  have hh := bound_mul (sigma_bound p t p pp pp.one_lt.le le_rfl)
    (bound_mul (sigma_bound q u p qp pp.one_lt.le pq.le)
      (sigma_bound r v p rp pp.one_lt.le (pq.trans qr).le))
  have h := Nat.mul_le_mul_left S hh
  rw [← mul_assoc, eq, Nat.add_mul] at h
  let z := p-1
  have zp : 1 ≤ z := by unfold z;have := pp.one_lt;omega
  have lt : 2*J*(p^t*(q^u*r^v))*(z*(z*z)) < S*(p^t*(q^u*r^v)*(p*(p*p))) :=
    lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.mul_pos Epos (by positivity : 0 < z*(z*z)))) h
  rw [mul_right_comm (2*J), mul_comm _ (p^t*(q^u*r^v)), mul_left_comm S] at lt
  have bound := Nat.lt_of_mul_lt_mul_left lt
  have hzz : D*(z*(z*z)) < S*(3*(z*z)+3*z+1) := by
    have peq : p = z+1 := (Nat.sub_add_cancel pp.one_lt.le).symm
    rw [← de, peq] at bound
    linarith only [bound]
  have zbound : 10*D*z ≤ 31*S := by
    by_contra! h
    have h3 := Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos zp zp)
    have zl : 36 ≤ z := by unfold z;omega
    have zz : 36*z ≤ z*z := Nat.mul_le_mul_right _ zl
    have h4 := Nat.mul_le_mul_left S (show 10*(3*(z*z)+3*z+1) ≤ 31*(z*z) by omega)
    linarith only [h3,h4,hzz]
  have zd : z ≤ (31*S)/(10*D) := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 10) dp)).mpr (by rwa [mul_comm])
  exact le_trans (show p ≤ z+1 by unfold z;omega) (Nat.add_le_add_right zd _)
private def checkFirst (J S E R : ℕ) : Bool :=
  let lo := max R (S/(2*J-S)+1)
  let hi := (31*S)/(10*(2*J-S))+1
  (List.range' lo (hi+1-lo)).all fun p =>
    Nat.gcd p 30030 != 1 || (List.range' 1 6).all fun e =>
      let n := J*p^e
      let s := S*powerSum p e
      decide (10^21 ≤ n*p*p ∨ 2*n ≤ s) ||
        rejectTail n s E (p+2)

private lemma rejectFirst_ok {J S E R p q r t u v : ℕ}
    (jp : 0 < J) (sj : sigma 1 J = S)
    (Epos : 0 < E) (defi : S < 2*J) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (cut : 40 < R) (ple : R ≤ p) (pq : p+2 ≤ q) (qr : q < r)
    (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (cp : p.Coprime J) (cq : q.Coprime J)
    (size : J*(p^t*(q^u*r^v)) < 10^21)
    (deficient : ∀ w ∈ (J*(p^t*(q^u*r^v))).properDivisors, w.Deficient)
    (eq : S * (sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v))) = 2*J*(p^t*(q^u*r^v))+E)
    (ok : checkFirst J S E R) (ts : t ≤ 6) (us : u ≤ 6) (vs : v ≤ 6) : False := by
  have qp' : p ≤ q^u := le_trans (by omega : p ≤ q) (Nat.le_self_pow hu.ne' _)
  have rp' : p ≤ r^v := le_trans (by omega : p ≤ r) (Nat.le_self_pow hv.ne' _)
  have qrp : 1 < q^u*r^v := lt_of_lt_of_le pp.one_lt
    (le_trans qp' (Nat.le_mul_of_pos_right _ (pow_pos rp.pos _)))
  have less : p < p^t*(q^u*r^v) := lt_of_le_of_lt (Nat.le_self_pow ht.ne' _)
    (lt_mul_of_one_lt_right (pow_pos pp.pos _) qrp)
  have defp := deficient_sigma_lt (deficient (J*p) (Nat.mem_properDivisors.mpr
    ⟨Nat.mul_dvd_mul_left J (dvd_mul_of_dvd_left (dvd_pow_self _ ht.ne') _),
      Nat.mul_lt_mul_of_pos_left less jp⟩))
  have psum : sigma 1 p = p+1 := by
    have hs := powerSum_eq_sigma pp 1
    simpa only [pow_one, powerSum, one_mul] using hs
  rw [isMultiplicative_sigma.map_mul_of_coprime cp.symm, psum, sj, ← mul_assoc 2] at defp
  obtain ⟨lo,hi⟩ := bound_three Epos defi pp qp rp (by omega) (by omega) qr eq defp
  have cf : p.Coprime 30030 := by
    have h : p.Coprime 2 ∧ p.Coprime 3 ∧ p.Coprime 5 ∧ p.Coprime 7 ∧
        p.Coprime 11 ∧ p.Coprime 13 := by
      repeat' first | constructor | exact (Nat.coprime_primes pp (by decide)).mpr (by omega)
    obtain ⟨h2,h3,h5,h7,h11,h13⟩ := h
    exact ((((h2.mul_right h3).mul_right h5).mul_right h7).mul_right h11).mul_right h13
  unfold checkFirst at ok
  dsimp only at ok
  have mem : p ∈ List.range' (max R (S/(2*J-S)+1))
      ((31*S)/(10*(2*J-S))+1+1-max R (S/(2*J-S)+1)) := by
    rw [List.mem_range']
    refine ⟨p-max R (S/(2*J-S)+1), by omega, ?_⟩
    simp only [one_mul]
    omega
  have op := List.all_eq_true.mp ok p mem
  simp only [cf.gcd_eq_one, bne_self_eq_false, Bool.false_or] at op
  have tm : t ∈ List.range' 1 6 := by
    rw [List.mem_range'];exact ⟨t-1, by omega, by omega⟩
  have term := List.all_eq_true.mp op t tm
  have sjp : sigma 1 (J*p^t) = S * powerSum p t := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right _),sj,powerSum_eq_sigma pp]
  have jpp : 0 < J*p^t := Nat.mul_pos jp (pow_pos pp.pos _)
  rw [← mul_assoc J] at size deficient
  rw [← mul_assoc S,powerSum_eq_sigma pp,← mul_assoc (2*J),mul_assoc 2 J] at eq
  have d := deficient_sigma_lt (deficient (J*p^t) (Nat.mem_properDivisors.mpr
    ⟨dvd_mul_right _ _,lt_mul_of_one_lt_right jpp qrp⟩))
  rw [sjp] at d
  have nsmall : J*p^t*p*p < 10^21 := by
    rw [mul_assoc (J*p^t)]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul qp' rp')).trans_lt size
  simp only [not_le_of_gt nsmall,not_le_of_gt d,or_self,decide_false,Bool.false_or] at term
  exact tail_contradiction pq (by omega) jpp sjp Epos d qp rp qr hu hv
    (cq.mul_right (((Nat.coprime_primes qp pp).mpr (by omega)).pow_right _))
    size us vs deficient eq term
private lemma bound_four {J S E m e p q r t u v : ℕ}
    (Epos : 0 < E) (defi : S < 2*J) (mp : m.Prime) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (cut : 39 ≤ m) (mm : m < p) (pq : p < q) (qr : q < r)
    (eq : S * (sigma 1 (m^e)*(sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v)))) =
        2*J*(m^e*(p^t*(q^u*r^v)))+E) : m ≤ (42*S)/(10*(2*J-S))+1 := by
  let D := 2*J-S
  have dp : 0 < D := Nat.sub_pos_of_lt defi
  have de : S + D = 2*J := Nat.add_sub_of_le defi.le
  have hh := bound_mul (sigma_bound m e m mp mp.one_lt.le le_rfl)
    (bound_mul (sigma_bound p t m pp mp.one_lt.le mm.le)
      (bound_mul (sigma_bound q u m qp mp.one_lt.le (mm.trans pq).le)
        (sigma_bound r v m rp mp.one_lt.le (mm.trans (pq.trans qr)).le)))
  have h := Nat.mul_le_mul_left S hh
  rw [← mul_assoc, eq, Nat.add_mul] at h
  let z := m-1
  have zp : 1 ≤ z := by unfold z;omega
  have lt : 2*J*(m^e*(p^t*(q^u*r^v)))*(z*(z*(z*z))) < S*(m^e*(p^t*(q^u*r^v))*(m*(m*(m*m)))) :=
    lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.mul_pos Epos (by positivity : 0 < z*(z*(z*z))))) h
  rw [mul_right_comm (2*J), mul_comm _ (m^e*(p^t*(q^u*r^v))), mul_left_comm S] at lt
  have bound := Nat.lt_of_mul_lt_mul_left lt
  have hzz : D*(z*(z*(z*z))) < S*(4*(z*(z*z))+6*(z*z)+4*z+1) := by
    have meq : m = z+1 := (Nat.sub_add_cancel mp.one_lt.le).symm
    rw [← de, meq] at bound
    linarith only [bound]
  have zbound : 10*D*z ≤ 42*S := by
    by_contra! h
    have h3 := Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos zp (Nat.mul_pos zp zp))
    have zl : 38 ≤ z := by unfold z;omega
    have zz : 38*z ≤ z*z := Nat.mul_le_mul_right _ zl
    have zzz : 38*(z*z) ≤ z*(z*z) := Nat.mul_le_mul_right _ zl
    have h4 := Nat.mul_le_mul_left S (show 10*(4*(z*(z*z))+6*(z*z)+4*z+1) ≤ 42*(z*(z*z)) by omega)
    linarith only [h3,h4,hzz]
  have zd : z ≤ (42*S)/(10*D) := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 10) dp)).mpr (by rwa [mul_comm])
  exact le_trans (show m ≤ z+1 by unfold z;omega) (Nat.add_le_add_right zd _)

private def checkFour (J S E R : ℕ) : Bool :=
  (List.range' R ((42*S)/(10*(2*J-S))+2-R)).all fun m =>
    Nat.gcd m 30030 != 1 || (List.range' 1 6).all fun e =>
      let n := J*m^e
      let s := S*powerSum m e
      decide (10^21 ≤ n*m^3 ∨ 2*n ≤ s) ||
        (quick n s E || checkFirst n s E (m+2))

private lemma checkFour_ok {J S m e p q r t u v E R : ℕ}
    (jp : 0 < J) (sj : sigma 1 J = S) (defi : S < 2*J)
    (mp : m.Prime) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (rl : R ≤ m) (cut : 39 ≤ m) (mm : m+2 ≤ p) (pq : p+2 ≤ q) (qr : q < r)
    (he : 0 < e) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (cm : m.Coprime J) (cp : p.Coprime J) (cq : q.Coprime J)
    (size : J*(m^e*(p^t*(q^u*r^v))) < 10^21)
    (deficient : ∀ w ∈ (J*(m^e*(p^t*(q^u*r^v)))).properDivisors, w.Deficient)
    (eq : S * (sigma 1 (m^e)*(sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v)))) =
        2*J*(m^e*(p^t*(q^u*r^v)))+E)
    (ok : checkFour J S E R) (es : e ≤ 6) (ts : t ≤ 6)
    (us : u ≤ 6) (vs : v ≤ 6) (Epos : 0 < E) : False := by
  have pt : m ≤ p^t := le_trans (by omega : m ≤ p) (Nat.le_self_pow ht.ne' _)
  have qu : m ≤ q^u := le_trans (by omega : m ≤ q) (Nat.le_self_pow hu.ne' _)
  have rv : m ≤ r^v := le_trans (by omega : m ≤ r) (Nat.le_self_pow hv.ne' _)
  have hi := bound_four (by omega) defi mp pp qp rp cut (by omega) (by omega) qr eq
  have cf : m.Coprime 30030 := by
    have h : m.Coprime 2 ∧ m.Coprime 3 ∧ m.Coprime 5 ∧ m.Coprime 7 ∧
        m.Coprime 11 ∧ m.Coprime 13 := by
      repeat' first | constructor | exact (Nat.coprime_primes mp (by decide)).mpr (by omega)
    obtain ⟨h2,h3,h5,h7,h11,h13⟩ := h
    exact ((((h2.mul_right h3).mul_right h5).mul_right h7).mul_right h11).mul_right h13
  unfold checkFour at ok
  have mem : m ∈ List.range' R ((42*S)/(10*(2*J-S))+2-R) := by
    rw [List.mem_range']; exact ⟨m-R, by omega, by omega⟩
  have op := List.all_eq_true.mp ok m mem
  simp only [cf.gcd_eq_one,bne_self_eq_false,Bool.false_or] at op
  have em : e ∈ List.range' 1 6 := by
    rw [List.mem_range']; exact ⟨e-1, by omega, by omega⟩
  have term := List.all_eq_true.mp op e em
  have sjm : sigma 1 (J*m^e) = S * powerSum m e := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (cm.symm.pow_right _),sj,powerSum_eq_sigma mp]
  have jmp : 0 < J*m^e := Nat.mul_pos jp (pow_pos mp.pos _)
  rw [← mul_assoc J] at size deficient
  rw [← mul_assoc S,powerSum_eq_sigma mp,← mul_assoc (2*J),mul_assoc 2 J] at eq
  have zbig : 1 < p^t*(q^u*r^v) := lt_of_lt_of_le (Nat.one_lt_pow ht.ne' pp.one_lt)
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos qp.pos _) (pow_pos rp.pos _)))
  have d := deficient_sigma_lt (deficient (J*m^e) (Nat.mem_properDivisors.mpr
    ⟨dvd_mul_right _ _,lt_mul_of_one_lt_right jmp zbig⟩))
  rw [sjm] at d
  have nsmall : J*m^e*m^3 < 10^21 := by
    rw [show m^3 = m*(m*m) by ring]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul pt (Nat.mul_le_mul qu rv))).trans_lt size
  simp only [not_le_of_gt nsmall,not_le_of_gt d,or_self,decide_false,Bool.false_or,Bool.or_eq_true] at term
  rcases term with short|full
  · exact quick_ok short jmp size eq
  · exact rejectFirst_ok jmp sjm (by omega) d pp qp rp (by omega) mm pq qr ht hu hv
      (cp.mul_right (((Nat.coprime_primes pp mp).mpr (by omega)).pow_right _))
      (cq.mul_right (((Nat.coprime_primes qp mp).mpr (by omega)).pow_right _))
      size deficient eq full ts us vs
private def checkFive (J S : ℕ) : Bool :=
  decide (10^21 ≤ J*37^5 ∨ 2*J ≤ S) ||
  (List.range' 37 ((54*S)/(10*(2*J-S))+2-37)).all fun k =>
    Nat.gcd k 30030 != 1 || (List.range' 1 6).all fun f =>
      let n := J*k^f
      let s := S*powerSum k f
      decide (10^21 ≤ n*k^4 ∨ 2*n ≤ s) ||
        ([2,10,14] : List ℕ).all fun E => quick n s E || checkFour n s E (k+2)

private lemma checkFive_ok {J S k f m e p q r t u v E : ℕ}
    (jp : 0 < J) (sj : sigma 1 J = S) (defi : S < 2*J)
    (kp : k.Prime) (mp : m.Prime) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (cut : 37 ≤ k) (km : k+2 ≤ m) (mm : m+2 ≤ p) (pq : p+2 ≤ q) (qr : q < r)
    (hf : 0 < f) (he : 0 < e) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (ck : k.Coprime J) (cm : m.Coprime J) (cp : p.Coprime J) (cq : q.Coprime J)
    (size : J*(k^f*(m^e*(p^t*(q^u*r^v)))) < 10^21)
    (deficient : ∀ w ∈ (J*(k^f*(m^e*(p^t*(q^u*r^v))))).properDivisors, w.Deficient)
    (eq : S * (sigma 1 (k^f)*(sigma 1 (m^e)*(sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v))))) =
        2*J*(k^f*(m^e*(p^t*(q^u*r^v))))+E)
    (ok : checkFive J S) (fs : f ≤ 6) (es : e ≤ 6) (ts : t ≤ 6)
    (us : u ≤ 6) (vs : v ≤ 6) (exc : E ∈ ([2,10,14] : List ℕ)) : False := by
  have kf := Nat.le_self_pow hf.ne' k
  have me : k ≤ m^e := le_trans (by omega : k ≤ m) (Nat.le_self_pow he.ne' _)
  have pt : k ≤ p^t := le_trans (by omega : k ≤ p) (Nat.le_self_pow ht.ne' _)
  have qu : k ≤ q^u := le_trans (by omega : k ≤ q) (Nat.le_self_pow hu.ne' _)
  have rv : k ≤ r^v := le_trans (by omega : k ≤ r) (Nat.le_self_pow hv.ne' _)
  have small : J*37^5 < 10^21 := (Nat.mul_le_mul_left _ (Nat.mul_le_mul (cut.trans kf)
    (Nat.mul_le_mul (cut.trans me) (Nat.mul_le_mul (cut.trans pt)
      (Nat.mul_le_mul (cut.trans qu) (cut.trans rv)))))).trans_lt size
  have Epos : 0 < E := by simp at exc; omega
  have hi := bound_five Epos defi kp mp pp qp rp (by omega) (by omega) (by omega) (by omega) qr eq
  have cf : k.Coprime 30030 := by
    have h : k.Coprime 2 ∧ k.Coprime 3 ∧ k.Coprime 5 ∧ k.Coprime 7 ∧
        k.Coprime 11 ∧ k.Coprime 13 := by
      repeat' first | constructor | exact (Nat.coprime_primes kp (by decide)).mpr (by omega)
    obtain ⟨h2,h3,h5,h7,h11,h13⟩ := h
    exact ((((h2.mul_right h3).mul_right h5).mul_right h7).mul_right h11).mul_right h13
  simp only [checkFive,not_le_of_gt small,not_le_of_gt defi,or_self,decide_false,Bool.false_or] at ok
  have mem : k ∈ List.range' 37 ((54*S)/(10*(2*J-S))+2-37) := by
    rw [List.mem_range']; exact ⟨k-37, by omega, by omega⟩
  have op := List.all_eq_true.mp ok k mem
  simp only [cf.gcd_eq_one,bne_self_eq_false,Bool.false_or] at op
  have fm : f ∈ List.range' 1 6 := by
    rw [List.mem_range']; exact ⟨f-1, by omega, by omega⟩
  have term := List.all_eq_true.mp op f fm
  have sjk : sigma 1 (J*k^f) = S * powerSum k f := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (ck.symm.pow_right _),sj,powerSum_eq_sigma kp]
  have jkp : 0 < J*k^f := Nat.mul_pos jp (pow_pos kp.pos _)
  rw [← mul_assoc J] at size deficient
  rw [← mul_assoc S,powerSum_eq_sigma kp,← mul_assoc (2*J),mul_assoc 2 J] at eq
  have zbig : 1 < m^e*(p^t*(q^u*r^v)) := lt_of_lt_of_le (Nat.one_lt_pow he.ne' mp.one_lt)
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos pp.pos _) (Nat.mul_pos (pow_pos qp.pos _) (pow_pos rp.pos _))))
  have d := deficient_sigma_lt (deficient (J*k^f) (Nat.mem_properDivisors.mpr
    ⟨dvd_mul_right _ _,lt_mul_of_one_lt_right jkp zbig⟩))
  rw [sjk] at d
  have nsmall : J*k^f*k^4 < 10^21 := by
    rw [show k^4 = k*(k*(k*k)) by ring]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul me (Nat.mul_le_mul pt (Nat.mul_le_mul qu rv)))).trans_lt size
  simp only [not_le_of_gt nsmall,not_le_of_gt d,or_self,decide_false,Bool.false_or] at term
  have test : quick (J*k^f) (S*powerSum k f) E || checkFour (J*k^f) (S*powerSum k f) E (k+2) := by
    exact List.all_eq_true.mp term E exc
  simp only [Bool.or_eq_true] at test
  rcases test with short|full
  · exact quick_ok short jkp size eq
  · exact checkFour_ok jkp sjk d mp pp qp rp km (by omega) mm pq qr he ht hu hv
      (cm.mul_right (((Nat.coprime_primes mp kp).mpr (by omega)).pow_right _))
      (cp.mul_right (((Nat.coprime_primes pp kp).mpr (by omega)).pow_right _))
      (cq.mul_right (((Nat.coprime_primes qp kp).mpr (by omega)).pow_right _))
      size deficient eq full es ts us vs Epos


private def prefixN (g a b c : ℕ) : ℕ := (base g) * valu g a b c
private def prefixS (g a b c : ℕ) : ℕ :=
  4*powerSum 5 (a+2)*powerSum 17 (b+1)*powerSum g (c+1)
private lemma small_factors {g : ℕ} (hg : g = 31 ∨ g = 37 ∨ g = 41) (a b c : ℕ) {p : ℕ} (hp : p.Prime) (large : g < p) :
    p.Coprime (prefixN g a b c) := by
  obtain ⟨gp,gl,_⟩ := ginfo hg
  have h : p.Coprime 3 ∧ p.Coprime 5 ∧ p.Coprime 17 ∧ p.Coprime g := by
    exact ⟨(Nat.coprime_primes hp (by decide)).mpr (by omega),(Nat.coprime_primes hp (by decide)).mpr (by omega),
      (Nat.coprime_primes hp (by decide)).mpr (by omega),(Nat.coprime_primes hp gp).mpr large.ne'⟩
  obtain ⟨h3,h5,h17,h31⟩ := h
  have fixed : p.Coprime (base g) :=
    ((h3.mul_right (h5.pow_right 2)).mul_right h17).mul_right h31
  exact fixed.mul_right (((h5.pow_right a).mul_right (h17.pow_right b)).mul_right (h31.pow_right c))

private lemma sigma_prefix {g : ℕ} (hg : g = 31 ∨ g = 37 ∨ g = 41) (a b c : ℕ) :
    sigma 1 (prefixN g a b c) = prefixS g a b c := by
  obtain ⟨gp,gl,_⟩ := ginfo hg
  let l : List (ℕ × ℕ) := [(3,1),(5,a+2),(17,b+1),(g,c+1)]
  have pr : ∀ w ∈ l, w.1.Prime := by
    simp only [l, List.forall_mem_cons]
    exact ⟨by decide,by decide,by decide,gp,by simp⟩
  have pw : l.Pairwise (fun w z => w.1 < z.1) := by
    simp only [l, List.pairwise_cons, List.forall_mem_cons]
    simp; omega
  have eq := sigma_list l pr pw
  simp only [l, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    powerSum_eq_sigma (by decide : Nat.Prime 3),
    powerSum_eq_sigma (by decide : Nat.Prime 5),
    powerSum_eq_sigma (by decide : Nat.Prime 17),
    powerSum_eq_sigma gp] at eq
  have prod : prefixN g a b c =
      3^1 * (5^(a+2) * (17^(b+1) * g^(c+1))) := by
    unfold prefixN base valu;ring
  rw [prod, eq]
  change 4 * (_ * _) = _
  unfold prefixS
  ring

private lemma sigma_prime5 {g : ℕ} (hg : g = 31 ∨ g = 37 ∨ g = 41) {a b c k f m e p q r t u v : ℕ}
    (kp : k.Prime) (mp : m.Prime) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (cut : g < k) (km : k < m) (mm : m < p) (pq : p < q) (qr : q < r) :
    sigma 1 (prefixN g a b c * (k^f*(m^e*(p^t*(q^u*r^v))))) =
      prefixS g a b c * (sigma 1 (k^f)*(sigma 1 (m^e)*(sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v))))) := by
  have ck := small_factors hg a b c kp (by omega)
  have cm := small_factors hg a b c mp (by omega)
  have cp := small_factors hg a b c pp (by omega)
  have cq := small_factors hg a b c qp (by omega)
  have cr := small_factors hg a b c rp (by omega)
  have hkm := ((Nat.coprime_primes kp mp).mpr km.ne).pow_right e
  have hkp := ((Nat.coprime_primes kp pp).mpr (km.trans mm).ne).pow_right t
  have hkq := ((Nat.coprime_primes kp qp).mpr (km.trans (mm.trans pq)).ne).pow_right u
  have hkr := ((Nat.coprime_primes kp rp).mpr (km.trans (mm.trans (pq.trans qr))).ne).pow_right v
  have hmp := ((Nat.coprime_primes mp pp).mpr mm.ne).pow_right t
  have hmq := ((Nat.coprime_primes mp qp).mpr (mm.trans pq).ne).pow_right u
  have hmr := ((Nat.coprime_primes mp rp).mpr (mm.trans (pq.trans qr)).ne).pow_right v
  have hpq := ((Nat.coprime_primes pp qp).mpr pq.ne).pow_right u
  have hpr := ((Nat.coprime_primes pp rp).mpr (pq.trans qr).ne).pow_right v
  have hqr := ((Nat.coprime_primes qp rp).mpr qr.ne).pow_right v
  rw [isMultiplicative_sigma.map_mul_of_coprime ((ck.symm.pow_right f).mul_right
      ((cm.symm.pow_right e).mul_right
      ((cp.symm.pow_right t).mul_right ((cq.symm.pow_right u).mul_right (cr.symm.pow_right v))))),sigma_prefix hg,
    isMultiplicative_sigma.map_mul_of_coprime ((hkm.mul_right (hkp.mul_right (hkq.mul_right hkr))).pow_left f),
    isMultiplicative_sigma.map_mul_of_coprime ((hmp.mul_right (hmq.mul_right hmr)).pow_left e),
    isMultiplicative_sigma.map_mul_of_coprime ((hpq.mul_right hpr).pow_left t),
    isMultiplicative_sigma.map_mul_of_coprime (hqr.pow_left u)]

private lemma prefix_ratio {g : ℕ} (hg : g = 31 ∨ g = 37 ∨ g = 41) (a b c : ℕ) : 100 * prefixS g a b c ≤ 183 * prefixN g a b c := by
  have h5 := sigma_bound 5 (a+2) 5 (by decide) (by decide) le_rfl
  have h17 := sigma_bound 17 (b+1) 17 (by decide) (by decide) le_rfl
  obtain ⟨gp,gl,_⟩ := ginfo hg
  have h31 := sigma_bound g (c+1) 31 gp (by decide) gl
  have h := bound_mul h5 (bound_mul h17 h31)
  rw [powerSum_eq_sigma (by decide : Nat.Prime 5),powerSum_eq_sigma (by decide : Nat.Prime 17),
    powerSum_eq_sigma gp] at h
  simp only [prefixN, prefixS, valu, base, pow_add] at h ⊢
  have h0 : 0 ≤ 5^a * 17^b * g^c := by positivity
  rcases hg with rfl|rfl|rfl <;> linarith only [h,h0]



private def branchTest (g a b c : ℕ) : Bool := decide (3 ∣ prefixS g a b c) || checkFive (prefixN g a b c) (prefixS g a b c)
set_option maxHeartbeats 950000 in
private theorem certify {g : ℕ} (hg : g = 31 ∨ g = 37 ∨ g = 41) (a b c : ℕ) {k f m e p q r t u v : ℕ}
    (kp : k.Prime) (mp : m.Prime) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (gk : g < k) (cut : 37 ≤ k) (km : k+2 ≤ m) (mm : m+2 ≤ p) (pq : p+2 ≤ q) (qr : q < r)
    (hf : 0 < f) (he : 0 < e) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (size : prefixN g a b c*(k^f*(m^e*(p^t*(q^u*r^v)))) < 10^21)
    (hw : (prefixN g a b c*(k^f*(m^e*(p^t*(q^u*r^v))))).Weird)
    (deficient : ∀ w ∈ (prefixN g a b c*(k^f*(m^e*(p^t*(q^u*r^v))))).properDivisors, w.Deficient)
    (ok : ∀ x : Fin 13, ∀ y : Fin 8, ∀ z : Fin 7, branchTest g x.val y.val z.val) : False := by
  obtain ⟨gp,gl,_⟩ := ginfo hg
  have gp0 := gp.pos
  let J := prefixN g a b c
  let V := k^f*(m^e*(p^t*(q^u*r^v)))
  let n := J*V
  have jp : 0 < J := by unfold J prefixN base valu;positivity
  have Vbig : 1 < V := by
    have he' := Nat.one_lt_pow hf.ne' kp.one_lt
    exact lt_of_lt_of_le he' (Nat.le_mul_of_pos_right _
       (Nat.mul_pos (pow_pos mp.pos _) (Nat.mul_pos (pow_pos pp.pos _)
         (Nat.mul_pos (pow_pos qp.pos _) (pow_pos rp.pos _)))))
  have np : 0 < n := Nat.mul_pos jp (by omega : 0 < V)
  have sj := sigma_prefix hg a b c
  have se : sigma 1 n = prefixS g a b c *
      (sigma 1 (k^f)*(sigma 1 (m^e)*(sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v))))) :=
    sigma_prime5 hg kp mp pp qp rp gk (by omega) (by omega) (by omega) qr
  have defj := deficient_sigma_lt (deficient J (Nat.mem_properDivisors.mpr
    ⟨dvd_mul_right J V,lt_mul_of_one_lt_right jp Vbig⟩))
  unfold J at defj
  rw [sj] at defj
  have ck := small_factors hg a b c kp (by omega)
  have cm := small_factors hg a b c mp (by omega)
  have cp := small_factors hg a b c pp (by omega)
  have cq := small_factors hg a b c qp (by omega)
  have cr := small_factors hg a b c rp (by omega)
  have ab : 2*n < sigma 1 n := by
    simpa only [sigma_one_apply] using Nat.abundant_iff_sum_divisors.mp hw.1
  have dvd : (base g) ∣ n := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  let E := sigma 1 n - 2*n
  have Epos : 0 < E := Nat.sub_pos_of_lt ab
  have eq : sigma 1 n = 2*J*V+E := by
    rw [mul_assoc 2]; exact (Nat.add_sub_of_le ab.le).symm
  rw [se] at eq
  by_cases lo : 65 ≤ sigma 1 n - 2*n
  · have ks : k ≤ 60 := by
      have h := bound_five Epos defj kp mp pp qp rp (by omega) (by omega) (by omega) (by omega) qr eq
      have ratio := prefix_ratio hg a b c
      have dp : 0 < 10 * (2 * prefixN g a b c - prefixS g a b c) := by omega
      have lt : 54 * prefixS g a b c / (10 * (2 * prefixN g a b c - prefixS g a b c)) < 60 := by
        rw [Nat.div_lt_iff_lt_mul dp]; omega
      omega
    have ratio := bound_mul (sigma_bound k f 37 kp (by decide) cut)
      (bound_mul (sigma_bound m e 37 mp (by decide) (by omega))
        (bound_mul (sigma_bound p t 37 pp (by decide) (by omega))
          (bound_mul (sigma_bound q u 37 qp (by decide) (by omega))
            (sigma_bound r v 37 rp (by decide) (by omega)))))
    have hi := upper_five hg (m := valu g a b c) defj ratio
    rw [se] at lo
    apply hw.2
    apply pp_of_sum hw.1
    change ∃ z ⊆ n.properDivisors, ∑ d ∈ z, d = sigma 1 n - 2*n
    rw [se]
    exact coverage hg a b c f e t u v kp mp pp qp rp km mm pq qr
      ck cm cp cq cr cut ks hf he ht hu hv size _ lo hi
  have sm : 4 ∣ sigma 1 n := by
    rw [se]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _
  have no : Odd n := by
    have om := mp.odd_of_ne_two (by omega)
    have op := pp.odd_of_ne_two (by omega)
    have oq := qp.odd_of_ne_two (by omega)
    have or' := rp.odd_of_ne_two (by omega)
    have ok' := kp.odd_of_ne_two (by omega)
    have og := gp.odd_of_ne_two (by omega)
    have oj : Odd J := ((by decide : Odd 1275).mul og).mul
       ((((by decide : Odd 5).pow).mul (by decide : Odd 17).pow).mul og.pow)
    exact oj.mul (ok'.pow.mul (om.pow.mul (op.pow.mul (oq.pow.mul or'.pow))))
  by_cases exc : E ∈ ([2,10,14] : List ℕ)
  case neg => exact hw.2 (tiny hg dvd np hw.1 sm no lo Epos exc)
  obtain ⟨ha,hb,hc,fs,es,ts,us,vs⟩ := prefix_bounds hg (a := a) (b := b) (c := c)
    cut (by omega) (by omega) (by omega) qr hf he ht hu hv size
  have test : checkFive J (prefixS g a b c) := by
    have h := ok ⟨_,ha⟩ ⟨_,hb⟩ ⟨_,hc⟩
    simp only [branchTest, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with three|test
    · have ds := dvd_mul_of_dvd_left three
        (sigma 1 (k^f)*(sigma 1 (m^e)*(sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v)))))
      rw [eq] at ds
      have dj : 3 ∣ J := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 1275) g) _
      have de := (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dj 2) _)).mp ds
      simp at exc; omega
    · exact test
  exact checkFive_ok jp sj defj kp mp pp qp rp cut km mm pq qr hf he ht hu hv ck cm cp cq size deficient eq
    test fs es ts us vs exc

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private lemma all_checks {g : ℕ} (hg : g = 31 ∨ g = 37 ∨ g = 41) : ∀ x : Fin 13, ∀ y : Fin 8, ∀ z : Fin 7, branchTest g x.val y.val z.val := by
  rcases hg with rfl|rfl|rfl <;> decide +kernel

private abbrev D : ℕ := 8482065
private abbrev U : ℕ := 7277266
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private lemma seed : Covered D.properDivisors 29 U :=
  checkDivSet_sound (specs := [(3,1),(5,1),(17,1),(29,1),(31,1),(37,1)])
    (prefLen := 15) (targetSum := 7277295) (by decide +kernel)
private lemma sr17 : Residues D 17 250 :=
  checkResidues_sound (ds := [1,3,5,15,29,31,37,87]) (by decide +kernel)
private lemma sr29 : Residues D 29 250 :=
  checkResidues_sound (ds := [1,3,5,15,17,31,37,51,85]) (by decide +kernel)
private lemma sr31 : Residues D 31 250 :=
  checkResidues_sound (ds := [1,3,5,15,17,29,37,51,85,87]) (by decide +kernel)
private lemma sr37 : Residues D 37 250 :=
  checkResidues_sound (ds := [1,3,5,15,17,29,31,51,85,87]) (by decide +kernel)
private lemma fresh_res {p : ℕ} (hp : p.Prime) (lo : 41 ≤ p) (hi : p ≤ 54) :
    Residues D p (29+p-1) := by
  have h : p.Coprime 3 ∧ p.Coprime 5 ∧ p.Coprime 17 ∧ p.Coprime 29 ∧ p.Coprime 31 ∧ p.Coprime 37 := by
    repeat' first | constructor | exact (Nat.coprime_primes hp (by decide)).mpr (by omega)
  obtain ⟨h3,h5,h17,h29,h31,h37⟩ := h
  have dc : p.Coprime D := ((((h3.mul_right h5).mul_right h17).mul_right h29).mul_right h31).mul_right h37
  exact residues_of_cover hp.pos (hp.coprime_iff_not_dvd.mp dc) (by unfold U; omega) seed
private lemma extend_seed {X p A : ℕ} (xp : 0 < X) (hp : 0 < p)
    (res : Residues D p A) (size : p*29 + A ≤ U+1)
    (cov : Covered (D*X).properDivisors 29 (U*X)) (e : ℕ) :
    Covered (D*(X*p^e)).properDivisors 29 (U*(X*p^e)) := by
  have pos : 0 < D*X := Nat.mul_pos (by decide) xp
  rw [← mul_assoc, ← mul_assoc]
  exact cover_mul_pow pos hp (residues_mono (dvd_mul_right D X) pos res) cov
    (size.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right U xp) 1)) e


private lemma seed_complete {p q r : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (pl : 41 ≤ p) (pq : p < q) (qr : q < r) (rh : r ≤ 54) (b c f e t u v : ℕ) :
    Covered (D * (17^b*29^c*31^f*37^e*p^t*q^u*r^v)).properDivisors 29
      (U * (17^b*29^c*31^f*37^e*p^t*q^u*r^v)) := by
  have h0 : Covered (D*1).properDivisors 29 (U*1) := by simpa using seed
  have h1 := extend_seed (by decide) (by decide) sr17 (by decide) h0 b
  rw [one_mul] at h1
  have h2 := extend_seed (by positivity) (by decide) sr29 (by decide) h1 c
  have h3 := extend_seed (by positivity) (by decide) sr31 (by decide) h2 f
  have h4 := extend_seed (by positivity) (by decide) sr37 (by decide) h3 e
  have pp0 := pp.pos
  have qp0 := qp.pos
  have h5 := extend_seed (by positivity) pp.pos (fresh_res pp pl (by omega)) (by unfold U;omega) h4 t
  have h6 := extend_seed (by positivity) qp.pos (fresh_res qp (by omega) (by omega)) (by unfold U;omega) h5 u
  exact extend_seed (by positivity) rp.pos (fresh_res rp (by omega) rh) (by unfold U;omega) h6 v

private lemma use_seed {p q r : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (pl : 41 ≤ p) (pq : p < q) (qr : q < r) (rh : r ≤ 54) (b c f e t u v : ℕ) :
    let n := D * (17^b*29^c*31^f*37^e*p^t*q^u*r^v)
    n.Weird → 12 ∣ sigma 1 n → 100 * sigma 1 n ≤ 201*n → False := by
  intro n hw ds mx
  have sub := properDivisors_mono (show D ∣ n from dvd_mul_right D _) hw.1.pos
  have ab : 2*n < sigma 1 n := by
    simpa only [sigma_one_apply] using Nat.abundant_iff_sum_divisors.mp hw.1
  apply hw.2
  apply pp_of_sum hw.1
  by_cases hl : 29 ≤ sigma 1 n - 2*n
  · apply seed_complete pp qp rp pl pq qr rh b c f e t u v _ hl
    unfold n D U at *
    omega
  have no : Odd n := (by decide : Odd D).mul
      (((((((by decide : Odd 17).pow.mul (by decide : Odd 29).pow).mul (by decide : Odd 31).pow).mul
        (by decide : Odd 37).pow).mul (pp.odd_of_ne_two (by omega)).pow).mul
         (qp.odd_of_ne_two (by omega)).pow).mul (rp.odd_of_ne_two (by omega)).pow)
  obtain ⟨w,hw'⟩ := no
  have dv : 3 ∣ n := dvd_mul_of_dvd_left (by decide : 3 ∣ D) _
  have h : sigma 1 n - 2*n = 6 ∨ sigma 1 n - 2*n = 18 := by omega
  rcases h with h|h
  · refine ⟨{1,5}, ?_, ?_⟩
    · exact Finset.insert_subset (sub (by rw [Nat.mem_properDivisors];decide))
        (Finset.singleton_subset_iff.mpr (sub (by rw [Nat.mem_properDivisors];decide)))
    · rw [h];decide
  · refine ⟨{1,17}, ?_, ?_⟩
    · exact Finset.insert_subset (sub (by rw [Nat.mem_properDivisors];decide))
        (Finset.singleton_subset_iff.mpr (sub (by rw [Nat.mem_properDivisors];decide)))
    · rw [h];decide


private lemma sigma_six {g k m p q r : ℕ} (gp : g.Prime) (kp : k.Prime) (mp : m.Prime)
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (gl : 29 ≤ g) (gk : g+2 ≤ k) (km : k+2 ≤ m) (mm : m+2 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r)
    (a b c f e t u v : ℕ) : sigma 1 (3^1 * (5^a * (17^b * (g^c * (k^f * (m^e * (p^t * (q^u * r^v)))))))) =
      4 * (sigma 1 (5^a) * (sigma 1 (17^b) * (sigma 1 (g^c) * (sigma 1 (k^f) * (sigma 1 (m^e) * (sigma 1 (p^t) * (sigma 1 (q^u) * sigma 1 (r^v)))))))) := by
  let l : List (ℕ × ℕ) := [(3,1),(5,a),(17,b),(g,c),(k,f),(m,e),(p,t),(q,u),(r,v)]
  have pr : ∀ w ∈ l, w.1.Prime := by
    simp only [l,List.forall_mem_cons]
    exact ⟨by decide,by decide,by decide,gp,kp,mp,pp,qp,rp,by simp⟩
  have pw : l.Pairwise (fun w z => w.1 < z.1) := by
    simp [l,List.pairwise_cons]
    omega
  have eq := sigma_list l pr pw
  simp only [l, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    powerSum_eq_sigma (by decide : Nat.Prime 3)] at eq
  exact eq

private lemma ratio_six {g k m p q r : ℕ} (gp : g.Prime) (kp : k.Prime) (mp : m.Prime)
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (gl : 29 ≤ g) (gk : g+2 ≤ k) (km : k+2 ≤ m) (mm : m+2 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r)
    {a b c f e t u v : ℕ} (A L K M P Q R : ℕ) (d : ℕ)
    (h5 : sigma 1 (5^a) * d ≤ 5^a * A)
    (hL : 1 ≤ L) (hK : 1 ≤ K) (hM : 1 ≤ M) (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hR : 1 ≤ R)
    (hl : L ≤ g) (hk : K ≤ k) (hm : M ≤ m) (hp : P ≤ p) (hq : Q ≤ q) (hr : R ≤ r) :
    let n := 3^1 * (5^a * (17^b * (g^c * (k^f * (m^e * (p^t * (q^u * r^v)))))))
    sigma 1 n * (3*(d*(16*((L-1)*((K-1)*((M-1)*((P-1)*((Q-1)*(R-1))))))))) ≤
      n * (4*(A*(17*(L*(K*(M*(P*(Q*R)))))))) := by
  dsimp only
  rw [sigma_six gp kp mp pp qp rp gl gk km mm pq qr]
  exact bound_mul (by decide : 4*3 ≤ 3^1 * 4) (bound_mul h5
    (bound_mul (sigma_bound 17 b 17 (by decide) (by decide) le_rfl)
    (bound_mul (sigma_bound g c L gp hL hl) (bound_mul (sigma_bound k f K kp hK hk)
      (bound_mul (sigma_bound m e M mp hM hm) (bound_mul (sigma_bound p t P pp hP hp)
        (bound_mul (sigma_bound q u Q qp hQ hq) (sigma_bound r v R rp hR hr))))))))

private lemma primes_lower {p a b : ℕ} (hp : p.Prime) (ha : a ≤ p)
    (gap : ∀ x : Fin b, a ≤ x.val → ¬ x.val.Prime) : b ≤ p := by
  by_contra! s
  exact gap ⟨p,s⟩ ha hp

private lemma first_small {g k m p q r : ℕ} (gp : g.Prime) (kp : k.Prime) (mp : m.Prime)
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (gl : 29 ≤ g) (gk : g+2 ≤ k) (km : k+2 ≤ m) (mm : m+2 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r)
    (a b c f e t u v : ℕ) (hw : (3^1 * (5^a * (17^b * (g^c * (k^f * (m^e * (p^t * (q^u * r^v)))))))).Weird) : g < 43 := by
  by_contra! large
  have k47 : 47 ≤ k := primes_lower kp (by omega : 45 ≤ k) (by decide +kernel)
  have m53 : 53 ≤ m := primes_lower mp (by omega : 49 ≤ m) (by decide +kernel)
  have h5 := sigma_bound 5 a 5 (by decide) (by decide) le_rfl
  have h := ratio_six gp kp mp pp qp rp gl gk km mm pq qr
      (a:=a) (b:=b) (c:=c) (f:=f) (e:=e) (t:=t) (u:=u) (v:=v)
      5 43 47 53 55 57 59 4 h5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have ab : 2*(3^1 * (5^a * (17^b * (g^c * (k^f * (m^e * (p^t * (q^u * r^v)))))))) < sigma 1 (3^1 * (5^a * (17^b * (g^c * (k^f * (m^e * (p^t * (q^u * r^v)))))))) := by
    simpa only [sigma_one_apply] using Nat.abundant_iff_sum_divisors.mp hw.1
  dsimp only at h
  simp only [Nat.reduceSub,Nat.reduceMul] at h
  omega

set_option maxHeartbeats 1100000 in
private lemma single {g k m p q r : ℕ} (gp : g.Prime) (kp : k.Prime) (mp : m.Prime)
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (gl : 29 ≤ g) (gk : g+2 ≤ k) (km : k+2 ≤ m) (mm : m+2 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r)
    (b c f e t u v : ℕ) (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (he : 0 < e)
    (hw : (3^1 * (5^1 * (17^b * (g^c * (k^f * (m^e * (p^t * (q^u * r^v)))))))).Weird) : False := by
  have m37 : 37 ≤ m := primes_lower mp (by omega : 33 ≤ m) (by decide +kernel)
  have p41 : 41 ≤ p := primes_lower pp (by omega : 39 ≤ p) (by decide +kernel)
  have r47 : 47 ≤ r := primes_lower rp (by omega : 45 ≤ r) (by decide +kernel)
  have h5 : sigma 1 (5^1) * 5 ≤ 5^1 * 6 := by
    rw [powerSum_eq_sigma (by decide : Nat.Prime 5)];decide
  let n := 3^1 * (5^1 * (17^b * (g^c * (k^f * (m^e * (p^t * (q^u * r^v)))))))
  have ab : 2*n < sigma 1 n := by
    simpa only [sigma_one_apply] using Nat.abundant_iff_sum_divisors.mp hw.1
  have m37' : m = 37 := by
    by_contra bad
    have m41 : 41 ≤ m := primes_lower mp (by omega : 38 ≤ m) (by decide +kernel)
    have h := ratio_six gp kp mp pp qp rp gl gk km mm pq qr
      (a:=1) (b:=b) (c:=c) (f:=f) (e:=e) (t:=t) (u:=u) (v:=v)
      6 29 31 41 41 43 47 5 h5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only at h
    simp only [Nat.reduceSub,Nat.reduceMul] at h
    unfold n at ab
    omega
  have k31 : k = 31 := by
    by_contra bad
    have := primes_lower kp (by omega : 32 ≤ k) (b := 37) (by decide +kernel)
    omega
  have g29 : g = 29 := by omega
  have rh : r ≤ 54 := by
    by_contra! bad
    have h := ratio_six gp kp mp pp qp rp gl gk km mm pq qr
      (a:=1) (b:=b) (c:=c) (f:=f) (e:=e) (t:=t) (u:=u) (v:=v)
      6 29 31 37 41 43 55 5 h5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only at h
    simp only [Nat.reduceSub,Nat.reduceMul] at h
    unfold n at ab
    omega
  have mx : 100 * sigma 1 n ≤ 201 * n := by
    have h := ratio_six gp kp mp pp qp rp gl gk km mm pq qr
      (a:=1) (b:=b) (c:=c) (f:=f) (e:=e) (t:=t) (u:=u) (v:=v)
      6 29 31 37 41 43 47 5 h5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only at h
    simp only [Nat.reduceSub,Nat.reduceMul] at h
    unfold n
    omega
  have ds : 12 ∣ sigma 1 n := by
    unfold n
    rw [sigma_six gp kp mp pp qp rp gl gk km mm pq qr, powerSum_eq_sigma (by decide : Nat.Prime 5), ← mul_assoc]
    exact dvd_mul_of_dvd_left (by decide : 12 ∣ 4*powerSum 5 1) _
  subst g k m
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have hn : n = D * (17^b*29^c*31^f*37^e*p^t*q^u*r^v) := by unfold n D; simp only [pow_succ]; ring
  change n.Weird at hw
  rw [hn] at hw ds mx
  exact use_seed pp qp rp p41 (by omega) (by omega) rh b c f e t u v hw ds mx

end SixAfter17

open SixAfter17

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1
  intro closes prem xs ys hs sort
  rcases hs with ⟨hs,ht,hl⟩
  match ys with
  | [(g,c),(k,f),(m,e),(p,t),(q,u),(r,v)] =>
    obtain ⟨gl0,_,gp,_,hc,gk,_,kp,ko,hf,km,_,mp,mo,he,mm,_,pp,po,htp,pq,_,qp,qo,hu,qr,_,rp,ro,hv,_⟩ := ht
    have gl : 29 ≤ g := primes_lower gp gl0 (by decide +kernel)
    cases hs with | cons h3 hs =>
    cases hs with | cons h5 hs =>
    cases hs with | cons h17 hs =>
    cases hs
    obtain ⟨_,hp3,_,he3⟩ := h3
    obtain ⟨_,hp5,he5,_⟩ := h5
    obtain ⟨_,hp17,he17,_⟩ := h17
    have pe (w : ℕ × ℕ) {p : ℕ} (hw : p = w.1) (he : 1 ≤ w.2) : ∃ e, w = (p,e+1) :=
      ⟨w.2-1, Prod.ext hw.symm (by dsimp; omega)⟩
    have one (w : ℕ × ℕ) {p : ℕ} (hw : p = w.1) (he : (true : Bool) = true → 1 = w.2) : w = (p,1) :=
      Prod.ext hw.symm (he rfl).symm
    cases one _ hp3 he3
    obtain ⟨a,rfl⟩ := pe _ hp5 he5
    obtain ⟨b,rfl⟩ := pe _ hp17 he17
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    intro bound weird deficient
    cases a with
    | zero => exact single gp kp mp pp qp rp gl gk km mm pq qr (b+1) c f e t u v (by omega) hc hf he weird
    | succ a =>
      have gu := first_small gp kp mp pp qp rp gl gk km mm pq qr (a+2) (b+1) c f e t u v weird
      by_cases eq : g = 29
      · subst g
        have h := prem.1 [(3,1),(5,a+2),(17,b+1),(29,c)] [(k,f),(m,e),(p,t),(q,u),(r,v)]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one] at h
        apply h _ sort bound weird deficient
        refine ⟨.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))), ?_, rfl⟩
        · exact ⟨by decide,rfl,le_rfl,fun _ => rfl⟩
        · exact ⟨(by decide : Nat.Prime 5),rfl,by simp,by simp⟩
        · exact ⟨(by decide : Nat.Prime 17),rfl,by simp,by simp⟩
        · exact ⟨gp,rfl,hc,by simp⟩
        · exact ⟨gk,by omega,kp,ko,hf,km,by omega,mp,mo,he,mm,by omega,pp,po,htp,
            pq,by omega,qp,qo,hu,qr,by omega,rp,ro,hv,trivial⟩
      have poss : g = 31 ∨ g = 37 ∨ g = 41 := by
        have all : ∀ x : Fin 43, 29 < x.val → x.val.Prime → x.val = 31 ∨ x.val = 37 ∨ x.val = 41 := by
          decide +kernel
        exact all ⟨g,gu⟩ (by dsimp;omega) gp
      have cut : 37 ≤ k := primes_lower kp (by omega : 33 ≤ k) (by decide +kernel)
      obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
      have prod : 3^1 * (5^(a.succ+1) * (17^(b+1) * (g^c.succ *
          (k^f*(m^e*(p^t*(q^u*r^v))))))) =
          prefixN g a b c * (k^f*(m^e*(p^t*(q^u*r^v)))) := by
        unfold prefixN base valu; simp only [Nat.succ_eq_add_one]; ring
      rw [prod] at bound weird deficient
      exact certify poss a b c kp mp pp qp rp (by omega) cut km mm pq (by omega)
        hf he htp hu hv bound weird deficient (all_checks poss)
  | [] => cases hl
  | [_] => cases hl
  | [_,_] => cases hl
  | [_,_,_] => cases hl
  | [_,_,_,_] => cases hl
  | [_,_,_,_,_] => cases hl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hl
