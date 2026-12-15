import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise

/-!
Orient a hypothetical 21+20 set with the denser half first.  We prove
that its first eight sites must contain exactly four or five points.
Removing those sites leaves an 82-site board with additional forbidden
singletons, pairs and triples extending the occupied prefix.  The four
conditions at the end ask for upper bounds on this smaller board,
distinguishing whether its immediate predecessor is occupied.

A kernel search proves the two-sided density restriction.  At every
cut within the next 30 sites we upper-bound the remaining population
by counting unblocked sites up to the cut and using the AP capacity
of the interval thereafter.  We only have to test decreases of that
capacity.  Prefixes live in 256-bit lanes.  The two tracks retain
chosen positions and their parity classes.  A parallel prefix sum
compacts the surviving lanes.

OEIS A003003 reports r₄(90) = 40, see https://oeis.org/A003003/b003003.txt.
The elementary AP and reflection lemmas adapt @geopi1, #250149. The
interval proof follows sibling #296220. The parallel compaction
argument is shared with the sibling for a half of size 22.
-/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2_H1_R1
open Finset

private def no_ap4 (A : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → ¬ (a ∈ A ∧ a + d ∈ A ∧ a + 2 * d ∈ A ∧ a + 3 * d ∈ A)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma isAPOfLengthFree_to_no_ap4 {A : Finset ℕ} (h : (A : Set ℕ).IsAPOfLengthFree 4) :
    no_ap4 A := by
  intro a d hd ⟨h0, h1, h2, h3⟩
  let S : Finset ℕ := {a, a + d, a + 2 * d, a + 3 * d}
  have hSsub : (S : Set ℕ) ⊆ (A : Set ℕ) := by
    intro x hx
    simp only [Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hScard : S.card = 4 := by
    have h12 : a ∉ ({a + d, a + 2 * d, a + 3 * d} : Finset ℕ) := by simp; omega
    have h23 : a + d ∉ ({a + 2 * d, a + 3 * d} : Finset ℕ) := by simp; omega
    have h34 : a + 2 * d ∉ ({a + 3 * d} : Finset ℕ) := by simp; omega
    simp [S, Finset.card_insert_of_notMem h12, Finset.card_insert_of_notMem h23,
      Finset.card_insert_of_notMem h34]
  have hENat : ENat.card (S : Set ℕ) = (4 : ℕ∞) := by
    rw [ENat.card_coe_set_eq]
    simp [Set.encard_coe_eq_coe_finsetCard, hScard]
  have hEq : (S : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (4 : ℕ∞))} := by
    ext x
    simp only [Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq,
      smul_eq_mul]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by simp, by ring⟩
      · exact ⟨1, by exact_mod_cast (by decide : 1 < 4), by ring⟩
      · exact ⟨2, by exact_mod_cast (by decide : 2 < 4), by ring⟩
      · exact ⟨3, by exact_mod_cast (by decide : 3 < 4), by ring⟩
    · rintro ⟨n, hn, rfl⟩
      have hn' : n < 4 := by exact_mod_cast hn
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl
      · left; ring
      · right; left; ring
      · right; right; left; ring
      · right; right; right; ring
  have hle : (4 : ℕ∞) ≤ 1 := h (S : Set ℕ) hSsub ⟨a, d, hENat, hEq⟩
  exact absurd hle (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma no_ap4_subset {B A : Finset ℕ} (hBA : B ⊆ A) (hA : no_ap4 A) : no_ap4 B := by
  intro a d hd ⟨h0, h1, h2, h3⟩
  exact hA a d hd ⟨hBA h0, hBA h1, hBA h2, hBA h3⟩

private def revN (n : ℕ) (A : Finset ℕ) : Finset ℕ := A.image (fun x => n + 1 - x)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma revN_subset {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) : revN n A ⊆ Icc 1 n := by
  intro y hy
  rw [revN, mem_image] at hy
  rcases hy with ⟨x, hx, rfl⟩
  have hx' := mem_Icc.mp (hA hx)
  exact mem_Icc.mpr ⟨by omega, by omega⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma revN_card {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) : (revN n A).card = A.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have hx' := mem_Icc.mp (hA hx)
  have hy' := mem_Icc.mp (hA hy)
  dsimp only at hxy
  omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma revN_no_ap4 {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) (hfree : no_ap4 A) :
    no_ap4 (revN n A) := by
  intro a d hd ⟨h0, h1, h2, h3⟩
  rw [revN, mem_image] at h0 h1 h2 h3
  rcases h0 with ⟨x0, hx0, hx0e⟩
  rcases h1 with ⟨x1, hx1, hx1e⟩
  rcases h2 with ⟨x2, hx2, hx2e⟩
  rcases h3 with ⟨x3, hx3, hx3e⟩
  have h0b := mem_Icc.mp (hA hx0)
  have h1b := mem_Icc.mp (hA hx1)
  have h2b := mem_Icc.mp (hA hx2)
  have h3b := mem_Icc.mp (hA hx3)
  exact hfree x3 d hd ⟨hx3,
    by rw [show x3 + d = x2 by omega]; exact hx2,
    by rw [show x3 + 2 * d = x1 by omega]; exact hx1,
    by rw [show x3 + 3 * d = x0 by omega]; exact hx0⟩


/- The low track records position j at 89-j. Two further tracks record
its parity class at half speed, so a single intersection finds all d for
which j-d and j-2d were both chosen. Positions are zero-based here. -/
private def flag (j : Nat) := (1 <<< (89-j)) ||| (1 <<< (192 + j%2 * 128 + (89-j)/2))

private def ban (x j : Nat) := (x >>> (89-j)) &&& (x >>> (192 + j%2 * 128 + (89-j)/2))

private def nibble (x : ℕ) := (0x98878776877676658776766576656554877676657665655476656554655454438776766576656554766565546554544376656554655454436554544354434332877676657665655476656554655454437665655465545443655454435443433276656554655454436554544354434332655454435443433254434332433232218776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> ((x &&& 511) * 4)) &&& 15

private def census (x : ℕ) :=
  nibble x + nibble (x >>> 9) + nibble (x >>> 18) + nibble (x >>> 27) + nibble (x >>> 36)

private def blocked (b w : ℕ) := census (b &&& ((1 <<< w)-1))

private def run (finish : ℕ → Bool) (last : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (fun _ _ _ _ _ => false)
    (fun _ step k d j x b =>
      cond (k == 0) (finish x) (Nat.ble (d &&& 255) j ||
        ((b &&& 1 == 1 || Nat.ble (last-j+1) (blocked b (last-j) + k) ||
          step (k-1) (d >>> 8) (j+1) (x ||| flag j) ((b ||| ban x j) >>> 1)) &&
          step k d (j+1) x (b >>> 1))))

private def reject (_ : ℕ) : Bool := false

private def Seen (A : Finset ℕ) (x : ℕ) : Prop := ∀ i, x.testBit i = true →
  ∃ k < 90, k + 1 ∈ A ∧ (i = 89-k ∨ i = 192 + k%2 * 128 + (89-k)/2)

private def Safe (A : Finset ℕ) (j b : ℕ) : Prop :=
  ∀ d, j+d < 90 → j+d+1 ∈ A → b.testBit d = false

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma seen_zero (A : Finset ℕ) : Seen A 0 := by simp [Seen]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma safe_zero (A : Finset ℕ) (j : ℕ) : Safe A j 0 := by simp [Safe]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma Seen.add {A : Finset ℕ} {x j : ℕ} (mark : Seen A x) (hj : j < 90)
    (ha : j+1 ∈ A) : Seen A (x ||| flag j) := by
  intro i hi
  simp only [flag, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
    Bool.or_eq_true, decide_eq_true_eq] at hi
  rcases hi with h | h | h
  · exact mark i h
  · exact ⟨j,hj,ha,Or.inl h.symm⟩
  · exact ⟨j,hj,ha,Or.inr h.symm⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma Safe.skip {A : Finset ℕ} {j b : ℕ} (safe : Safe A j b) : Safe A (j+1) (b >>> 1) := by
  intro d hd h
  rw [Nat.testBit_shiftRight]
  exact safe (1+d) (by omega) (by rwa [← Nat.add_assoc])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma Safe.add {A : Finset ℕ} {x j b : ℕ} (safe : Safe A j b) (mark : Seen A x)
    (free : no_ap4 A) (ha : j+1 ∈ A) : Safe A (j+1) ((b ||| ban x j) >>> 1) := by
  intro d hd h
  have sb := safe.skip d hd h
  rw [Nat.testBit_shiftRight] at sb
  rw [Nat.testBit_shiftRight, Nat.testBit_or, sb, Bool.false_or]
  by_contra! e
  simp only [Bool.not_eq_false, ban, Nat.testBit_and, Nat.testBit_shiftRight,
    Bool.and_eq_true] at e
  obtain ⟨u,hu,ua,eu⟩ := mark _ e.1
  obtain ⟨v,hv,va,ev⟩ := mark _ e.2
  have ueq : u+(1+d) = j := by omega
  have veq : v+2*(1+d) = j := by
    have rj : j%2 = 0 ∨ j%2 = 1 := by omega
    have rv : v%2 = 0 ∨ v%2 = 1 := by omega
    rcases rj with h | h <;> rcases rv with g | g <;> rw [h,g] at ev <;> omega
  apply free (v+1) (d+1) (by omega)
  exact ⟨va, by rwa [show v+1+(d+1) = u+1 by omega],
    by rwa [show v+1+2*(d+1) = j+1 by omega],
    by rwa [show v+1+3*(d+1) = j+1+d+1 by omega]⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma nibble_count : ∀ x < 512,
    nibble x = ((range 9).filter fun i => x.testBit i).card := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma nibble_at (x t : ℕ) : nibble (x >>> t) =
    ∑ i ∈ range 9, if x.testBit (t+i) then (1:ℕ) else 0 := by
  let u := x >>> t
  have hs : u &&& 511 < 512 := by
    rw [show 511 = (2:ℕ)^9-1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have he : nibble u = nibble (u &&& 511) := by
    simp only [nibble, Nat.and_assoc, Nat.and_self]
  rw [he,nibble_count _ hs,Finset.sum_boole,Nat.cast_id]
  congr 1
  apply filter_congr
  intro i hi
  have lt := mem_range.mp hi
  rw [Nat.testBit_and, show 511 = (2:ℕ)^9-1 by decide, Nat.testBit_two_pow_sub_one]
  simp [u,lt,Nat.testBit_shiftRight]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma census_count (x : ℕ) : census x = ((range 45).filter fun i => x.testBit i).card := by
  have h : ∑ i ∈ range 45, (if x.testBit i then (1:ℕ) else 0) = census x := by
    rw [show 45=36+9 by decide, sum_range_add,show 36=27+9 by decide,sum_range_add,
        show 27=18+9 by decide,sum_range_add,show 18=9+9 by decide,sum_range_add]
    unfold census
    rw [← nibble_at x 9, ← nibble_at x 18, ← nibble_at x 27, ← nibble_at x 36]
    simpa using (nibble_at x 0).symm
  simpa only [sum_boole, Nat.cast_id] using h.symm

private def part (A : Finset ℕ) (j m : ℕ) := A.filter (fun i => j < i ∧ i ≤ m)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma Safe.room {A : Finset ℕ} {m j b : ℕ} (safe : Safe A j b) (hm : m ≤ 90) :
    blocked b (m-j) + (part A j m).card ≤ m-j := by
  rw [blocked,census_count]
  let U := (range 45).filter fun i => (b &&& ((1 <<< (m-j))-1)).testBit i
  have sub : U ⊆ range (m-j) := by
    intro i hi
    simp only [U, mem_filter, Nat.one_shiftLeft, Nat.testBit_and,
      Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq] at hi
    exact mem_range.mpr hi.2.2
  have hle : (part A j m).card ≤ (range (m-j) \ U).card := by
    apply card_le_card_of_injOn (fun t => t - (j+1))
    · intro t ht
      obtain ⟨ht,htj,htm⟩ := mem_filter.mp ht
      have h := safe (t-(j+1)) (by omega) (by rwa [show j+(t-(j+1))+1=t by omega])
      exact mem_sdiff.mpr ⟨mem_range.mpr (by dsimp; omega), by simp [U,Nat.testBit_and,h]⟩
    · intro s hs t ht hst
      have := (mem_filter.mp hs).2
      have := (mem_filter.mp ht).2
      dsimp at hst
      omega
  have eq := card_sdiff_add_card_eq_card sub
  rw [card_range] at eq
  exact le_trans (Nat.add_le_add_left hle U.card) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma part_mono {A : Finset ℕ} {j m n : ℕ} (h : m ≤ n) : part A j m ⊆ part A j n := by
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1,(mem_filter.mp hi).2.2.trans h⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma part_shift {A : Finset ℕ} {j m : ℕ} : part A j m ⊆ insert (j+1) (part A (j+1) m) := by
  intro i hi
  obtain ⟨ha,hle,hh⟩ := mem_filter.mp hi
  by_cases eq : i = j+1
  · exact mem_insert.mpr (.inl eq)
  · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨ha,by omega,hh⟩))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma part_le (A : Finset ℕ) (j m : ℕ) : (part A j m).card ≤ (part A (j+1) m).card+1 :=
  (card_le_card part_shift).trans (card_insert_le _ _)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma part_absent {A : Finset ℕ} {j : ℕ} (h : j+1 ∉ A) (m : ℕ) :
    part A j m ⊆ part A (j+1) m := by
  intro i hi
  have hne : i ≠ j+1 := by rintro rfl; exact h (mem_filter.mp hi).1
  exact (mem_insert.mp (part_shift hi)).resolve_left hne

/- Deadline bytes are read from the low end.  At demand k, the next
position must precede the corresponding byte.  H = 11 handles the
extra initial-23 quota and H = 99 makes that quota vacuous. -/
private def Ends (A : Finset ℕ) (m H : ℕ) : ℕ → ℕ → Prop
  | 0, _ => True
  | k+1, d => Ends A m H k (d >>> 8) ∧ ∀ j, k+1 ≤ (part A j m).card →
      k+1 ≤ (part A j 23).card + H → j < (d &&& 255)

private def Marked (A : Finset ℕ) (j x : ℕ) := ∀ u < j, u+1 ∈ A → x.testBit (89-u) = true

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma Marked.skip {A : Finset ℕ} {j x : ℕ} (h : Marked A j x) (a : j+1 ∉ A) :
    Marked A (j+1) x := by
  intro u hu ha
  exact h u (by have : u ≠ j := fun e => a (e ▸ ha); omega) ha

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma Marked.add {A : Finset ℕ} {j x : ℕ} (h : Marked A j x) : Marked A (j+1) (x ||| flag j) := by
  intro u hu ha
  by_cases e : u = j
  · simp [e,flag,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow]
  · simp [Nat.testBit_or,h u (by omega) ha]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma run_step (f : ℕ → Bool) (m t k d j x b : ℕ) :
    run f m (t+1) k d j x b =
    cond (k == 0) (f x) (Nat.ble (d &&& 255) j ||
      ((b &&& 1 == 1 || Nat.ble (m-j+1) (blocked b (m-j) + k) ||
        run f m t (k-1) (d >>> 8) (j+1) (x ||| flag j) ((b ||| ban x j) >>> 1)) &&
        run f m t k d (j+1) x (b >>> 1))) := rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma run_sound {A : Finset ℕ} {f : ℕ → Bool} {m H t k d j x b : ℕ}
    (free : no_ap4 A) (hm : m ≤ 90)
    (last : ∀ j x, j ≤ m → (part A j m).card = 0 → Seen A x → Marked A j x → f x = false)
    (limit : Ends A m H k d) (num : (part A j m).card = k)
    (quota : k ≤ (part A j 23).card + H) (hj : j ≤ m)
    (seen : Seen A x) (marked : Marked A j x) (safe : Safe A j b) :
    run f m t k d j x b = false := by
  induction t generalizing k d j x b with
  | zero => rfl
  | succ t ih =>
    rw [run_step]
    cases k with
    | zero => exact last j x hj num seen marked
    | succ k =>
      have hlt : j < m := by have := safe.room hm; omega
      have hj' : j < 90 := by omega
      have cut := (show (Ends A m H k (d >>> 8)) ∧ _ from limit).2 j (le_of_eq num.symm) quota
      have cut' : Nat.ble (d &&& 255) j = false := by
        exact Bool.eq_false_iff.mpr (fun h => (Nat.not_le.mpr cut) (Nat.ble_eq.mp h))
      rw [show (k+1 == 0) = false by simp, cond_false, cut', Bool.false_or]
      by_cases ha : j+1 ∈ A
      · have low : b &&& 1 ≠ 1 := by
          have h := safe 0 hj' ha
          intro e
          have he := congrArg (fun y : ℕ => y.testBit 0) e
          rw [Nat.testBit_and,h,Bool.false_and] at he
          exact (by decide : false ≠ Nat.testBit 1 0) he
        have room := safe.room hm
        have pass : Nat.ble (m-j+1) (blocked b (m-j) + (k+1)) = false := by
          apply Bool.eq_false_iff.mpr
          intro h
          have := Nat.ble_eq.mp h
          omega
        have eq : part A j m = insert (j+1) (part A (j+1) m) := by
          apply Subset.antisymm part_shift
          intro i hi
          rcases mem_insert.mp hi with rfl | h
          · exact mem_filter.mpr ⟨ha,by omega,by omega⟩
          · exact mem_filter.mpr ⟨(mem_filter.mp h).1,by have := (mem_filter.mp h).2; omega⟩
        rw [eq,card_insert_of_notMem (by simp [part])] at num
        have next := ih (show Ends A m H k (d >>> 8) from limit.1) (Nat.succ.inj num)
          (by have := part_le A j 23; omega) hlt (seen.add hj' ha) marked.add (safe.add seen free ha)
        simp only [beq_eq_false_iff_ne.mpr low, pass, Bool.false_or, Nat.add_sub_cancel,
          next, Bool.false_and]
      · have rem : (part A (j+1) m).card = k+1 := by
          have h := card_le_card (part_absent ha m)
          refine le_antisymm (LE.le.trans (card_le_card ?_) (le_of_eq num)) (by omega)
          intro i hi
          exact mem_filter.mpr ⟨(mem_filter.mp hi).1,by have := (mem_filter.mp hi).2; omega⟩
        rw [ih limit rem (by have := card_le_card (part_absent ha 23); omega) hlt
            seen (marked.skip ha) safe.skip, Bool.and_false]

private def Span (k n : ℕ) := ∀ (A : Finset ℕ), no_ap4 A → ∀ j m,
  k ≤ (part A j m).card → j+n ≤ m

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma span1 : Span 1 1 := by
  intro A _ j m h
  obtain ⟨t,ht⟩ := card_pos.mp h
  obtain ⟨_,hj,hm⟩ := mem_filter.mp ht
  omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma span_add {k n : ℕ} (h : Span k n) : Span (k+1) (n+1) := by
  intro A hf j m hk
  have := h A hf (j+1) m (by have := part_le A j m; omega)
  omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma early {A : Finset ℕ} {m d k n : ℕ} (hf : no_ap4 A)
    (span : Span k n) (ok : m < (d &&& 255) + n) :
    ∀ j, k ≤ (part A j m).card → k ≤ (part A j 23).card + 99 → j < (d &&& 255) := by
  intro j count _
  have := span A hf j m count
  omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma from_search {n k d : ℕ}
    (hk : k ≤ 99) (hn : n ≤ 90)
    (deadline : ∀ A, no_ap4 A → Ends A n 99 k d)
    (cert : run reject n (n+1) k d 0 0 0 = true) : Span k (n+1) := by
  intro A free j m suit
  by_contra! short
  obtain ⟨B,hB⟩ := Finset.powersetCard_nonempty.mpr suit
  obtain ⟨hBA,hcard⟩ := mem_powersetCard.mp hB
  let C := B.image (fun i => i-j)
  have bounds : ∀ i ∈ B, j < i ∧ i ≤ m := fun i hi => (mem_filter.mp (hBA hi)).2
  have sub : C ⊆ Icc 1 n := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    have := bounds a ha
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have ccard : (part C 0 n).card = k := by
    have ceq : part C 0 n = C := by
      ext i
      simp only [part,mem_filter,and_iff_left_iff_imp]
      intro h
      have := mem_Icc.mp (sub h)
      omega
    rw [ceq,card_image_of_injOn,hcard]
    intro a ha b hb hab
    have := bounds a ha
    have := bounds b hb
    dsimp only at hab
    omega
  have liftC : ∀ i ∈ C, j+i ∈ A := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    rw [Nat.add_sub_of_le (bounds a ha).1.le]
    exact (mem_filter.mp (hBA ha)).1
  have cfree : no_ap4 C := by
    intro a d hd hap
    apply free (j+a) d hd
    simpa only [Nat.add_assoc] using
      And.intro (liftC _ hap.1) (And.intro (liftC _ hap.2.1) (And.intro (liftC _ hap.2.2.1) (liftC _ hap.2.2.2)))
  have eq := run_sound (f:=reject) (t:=n+1) cfree hn (by intros; rfl) (deadline _ cfree)
    ccard (by omega) (Nat.zero_le _) (seen_zero _) (by simp [Marked]) (safe_zero _ _)
  rw [cert] at eq
  contradiction

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma span2 : Span 2 2 := span_add span1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma span3 : Span 3 3 := span_add span2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma span4 : Span 4 5 := by
  refine from_search (d:=0x04030201) (by decide) (by decide) ?_ (by decide +kernel)
  intro A hf
  exact ⟨⟨⟨⟨trivial,
      early (d:=0x04) hf span1 (by decide)⟩,
      early (d:=0x0403) hf span2 (by decide)⟩,
      early (d:=0x040302) hf span3 (by decide)⟩,
      early (d:=0x04030201) hf (span_add span3) (by decide)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma span5 : Span 5 6 := span_add span4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma span6 : Span 6 8 := by
  refine from_search (d:=0x070605030201) (by decide) (by decide) ?_ (by decide +kernel)
  intro A hf
  exact ⟨⟨⟨⟨⟨⟨trivial,
      early (d:=0x07) hf span1 (by decide)⟩,
      early (d:=0x0706) hf span2 (by decide)⟩,
      early (d:=0x070605) hf span3 (by decide)⟩,
      early (d:=0x07060503) hf span4 (by decide)⟩,
      early (d:=0x0706050302) hf span5 (by decide)⟩,
      early (d:=0x070605030201) hf (span_add span5) (by decide)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma span7 : Span 7 9 := span_add span6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma span8 : Span 8 10 := span_add span7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma span9 : Span 9 13 := by
  refine from_search (d:=0x0c0b0a080705040302) (by decide) (by decide) ?_ (by decide +kernel)
  intro A hf
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,
      early (d:=0x0c) hf span1 (by decide)⟩,
      early (d:=0x0c0b) hf span2 (by decide)⟩,
      early (d:=0x0c0b0a) hf span3 (by decide)⟩,
      early (d:=0x0c0b0a08) hf span4 (by decide)⟩,
      early (d:=0x0c0b0a0807) hf span5 (by decide)⟩,
      early (d:=0x0c0b0a080705) hf span6 (by decide)⟩,
      early (d:=0x0c0b0a08070504) hf span7 (by decide)⟩,
      early (d:=0x0c0b0a0807050403) hf span8 (by decide)⟩,
      early (d:=0x0c0b0a080705040302) hf (span_add span8) (by decide)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma span10 : Span 10 15 := by
  refine from_search (d:=0x0e0d0c0a090706050201) (by decide) (by decide) ?_ (by decide +kernel)
  intro A hf
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,
      early (d:=0x0e) hf span1 (by decide)⟩,
      early (d:=0x0e0d) hf span2 (by decide)⟩,
      early (d:=0x0e0d0c) hf span3 (by decide)⟩,
      early (d:=0x0e0d0c0a) hf span4 (by decide)⟩,
      early (d:=0x0e0d0c0a09) hf span5 (by decide)⟩,
      early (d:=0x0e0d0c0a0907) hf span6 (by decide)⟩,
      early (d:=0x0e0d0c0a090706) hf span7 (by decide)⟩,
      early (d:=0x0e0d0c0a09070605) hf span8 (by decide)⟩,
      early (d:=0x0e0d0c0a0907060502) hf span9 (by decide)⟩,
      early (d:=0x0e0d0c0a090706050201) hf (span_add span9) (by decide)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma span11 : Span 11 17 := by
  refine from_search (d:=0x100f0e0c0b090807040201) (by decide) (by decide) ?_ (by decide +kernel)
  intro A hf
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,
      early (d:=0x10) hf span1 (by decide)⟩,
      early (d:=0x100f) hf span2 (by decide)⟩,
      early (d:=0x100f0e) hf span3 (by decide)⟩,
      early (d:=0x100f0e0c) hf span4 (by decide)⟩,
      early (d:=0x100f0e0c0b) hf span5 (by decide)⟩,
      early (d:=0x100f0e0c0b09) hf span6 (by decide)⟩,
      early (d:=0x100f0e0c0b0908) hf span7 (by decide)⟩,
      early (d:=0x100f0e0c0b090807) hf span8 (by decide)⟩,
      early (d:=0x100f0e0c0b09080704) hf span9 (by decide)⟩,
      early (d:=0x100f0e0c0b0908070402) hf span10 (by decide)⟩,
      early (d:=0x100f0e0c0b090807040201) hf (span_add span10) (by decide)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma span12 : Span 12 19 := by
  refine from_search (d:=0x1211100e0d0b0a0906040201) (by decide) (by decide) ?_ (by decide +kernel)
  intro A hf
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,
      early (d:=0x12) hf span1 (by decide)⟩,
      early (d:=0x1211) hf span2 (by decide)⟩,
      early (d:=0x121110) hf span3 (by decide)⟩,
      early (d:=0x1211100e) hf span4 (by decide)⟩,
      early (d:=0x1211100e0d) hf span5 (by decide)⟩,
      early (d:=0x1211100e0d0b) hf span6 (by decide)⟩,
      early (d:=0x1211100e0d0b0a) hf span7 (by decide)⟩,
      early (d:=0x1211100e0d0b0a09) hf span8 (by decide)⟩,
      early (d:=0x1211100e0d0b0a0906) hf span9 (by decide)⟩,
      early (d:=0x1211100e0d0b0a090604) hf span10 (by decide)⟩,
      early (d:=0x1211100e0d0b0a09060402) hf span11 (by decide)⟩,
      early (d:=0x1211100e0d0b0a0906040201) hf (span_add span11) (by decide)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma span13 : Span 13 21 := by
  refine from_search (d:=0x141312100f0d0c0b0806040201) (by decide) (by decide) ?_ (by decide +kernel)
  intro A hf
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,
      early (d:=0x14) hf span1 (by decide)⟩,
      early (d:=0x1413) hf span2 (by decide)⟩,
      early (d:=0x141312) hf span3 (by decide)⟩,
      early (d:=0x14131210) hf span4 (by decide)⟩,
      early (d:=0x141312100f) hf span5 (by decide)⟩,
      early (d:=0x141312100f0d) hf span6 (by decide)⟩,
      early (d:=0x141312100f0d0c) hf span7 (by decide)⟩,
      early (d:=0x141312100f0d0c0b) hf span8 (by decide)⟩,
      early (d:=0x141312100f0d0c0b08) hf span9 (by decide)⟩,
      early (d:=0x141312100f0d0c0b0806) hf span10 (by decide)⟩,
      early (d:=0x141312100f0d0c0b080604) hf span11 (by decide)⟩,
      early (d:=0x141312100f0d0c0b08060402) hf span12 (by decide)⟩,
      early (d:=0x141312100f0d0c0b0806040201) hf (span_add span12) (by decide)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma span14 : Span 14 23 := by
  refine from_search (d:=0x16151412110f0e0d0a0806040201) (by decide) (by decide) ?_ (by decide +kernel)
  intro A hf
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,
      early (d:=0x16) hf span1 (by decide)⟩,
      early (d:=0x1615) hf span2 (by decide)⟩,
      early (d:=0x161514) hf span3 (by decide)⟩,
      early (d:=0x16151412) hf span4 (by decide)⟩,
      early (d:=0x1615141211) hf span5 (by decide)⟩,
      early (d:=0x16151412110f) hf span6 (by decide)⟩,
      early (d:=0x16151412110f0e) hf span7 (by decide)⟩,
      early (d:=0x16151412110f0e0d) hf span8 (by decide)⟩,
      early (d:=0x16151412110f0e0d0a) hf span9 (by decide)⟩,
      early (d:=0x16151412110f0e0d0a08) hf span10 (by decide)⟩,
      early (d:=0x16151412110f0e0d0a0806) hf span11 (by decide)⟩,
      early (d:=0x16151412110f0e0d0a080604) hf span12 (by decide)⟩,
      early (d:=0x16151412110f0e0d0a08060402) hf span13 (by decide)⟩,
      early (d:=0x16151412110f0e0d0a0806040201) hf (span_add span13) (by decide)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma span15 : Span 15 25 := by
  refine from_search (d:=0x181716141311100f0c0a0806040201) (by decide) (by decide) ?_ (by decide +kernel)
  intro A hf
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,
      early (d:=0x18) hf span1 (by decide)⟩,
      early (d:=0x1817) hf span2 (by decide)⟩,
      early (d:=0x181716) hf span3 (by decide)⟩,
      early (d:=0x18171614) hf span4 (by decide)⟩,
      early (d:=0x1817161413) hf span5 (by decide)⟩,
      early (d:=0x181716141311) hf span6 (by decide)⟩,
      early (d:=0x18171614131110) hf span7 (by decide)⟩,
      early (d:=0x181716141311100f) hf span8 (by decide)⟩,
      early (d:=0x181716141311100f0c) hf span9 (by decide)⟩,
      early (d:=0x181716141311100f0c0a) hf span10 (by decide)⟩,
      early (d:=0x181716141311100f0c0a08) hf span11 (by decide)⟩,
      early (d:=0x181716141311100f0c0a0806) hf span12 (by decide)⟩,
      early (d:=0x181716141311100f0c0a080604) hf span13 (by decide)⟩,
      early (d:=0x181716141311100f0c0a08060402) hf span14 (by decide)⟩,
      early (d:=0x181716141311100f0c0a0806040201) hf (span_add span14) (by decide)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma span16 : Span 16 27 := by
  refine from_search (d:=0x1a191816151312110e0c0a0806040201) (by decide) (by decide) ?_ (by decide +kernel)
  intro A hf
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,
      early (d:=0x1a) hf span1 (by decide)⟩,
      early (d:=0x1a19) hf span2 (by decide)⟩,
      early (d:=0x1a1918) hf span3 (by decide)⟩,
      early (d:=0x1a191816) hf span4 (by decide)⟩,
      early (d:=0x1a19181615) hf span5 (by decide)⟩,
      early (d:=0x1a1918161513) hf span6 (by decide)⟩,
      early (d:=0x1a191816151312) hf span7 (by decide)⟩,
      early (d:=0x1a19181615131211) hf span8 (by decide)⟩,
      early (d:=0x1a191816151312110e) hf span9 (by decide)⟩,
      early (d:=0x1a191816151312110e0c) hf span10 (by decide)⟩,
      early (d:=0x1a191816151312110e0c0a) hf span11 (by decide)⟩,
      early (d:=0x1a191816151312110e0c0a08) hf span12 (by decide)⟩,
      early (d:=0x1a191816151312110e0c0a0806) hf span13 (by decide)⟩,
      early (d:=0x1a191816151312110e0c0a080604) hf span14 (by decide)⟩,
      early (d:=0x1a191816151312110e0c0a08060402) hf span15 (by decide)⟩,
      early (d:=0x1a191816151312110e0c0a0806040201) hf (span_add span15) (by decide)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma span17 : Span 17 28 := span_add span16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma span18 : Span 18 30 := by
  refine from_search (d:=0x1d1c1b1918161514110f0d0b090705030201) (by decide) (by decide) ?_ (by decide +kernel)
  intro A hf
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,
      early (d:=0x1d) hf span1 (by decide)⟩,
      early (d:=0x1d1c) hf span2 (by decide)⟩,
      early (d:=0x1d1c1b) hf span3 (by decide)⟩,
      early (d:=0x1d1c1b19) hf span4 (by decide)⟩,
      early (d:=0x1d1c1b1918) hf span5 (by decide)⟩,
      early (d:=0x1d1c1b191816) hf span6 (by decide)⟩,
      early (d:=0x1d1c1b19181615) hf span7 (by decide)⟩,
      early (d:=0x1d1c1b1918161514) hf span8 (by decide)⟩,
      early (d:=0x1d1c1b191816151411) hf span9 (by decide)⟩,
      early (d:=0x1d1c1b1918161514110f) hf span10 (by decide)⟩,
      early (d:=0x1d1c1b1918161514110f0d) hf span11 (by decide)⟩,
      early (d:=0x1d1c1b1918161514110f0d0b) hf span12 (by decide)⟩,
      early (d:=0x1d1c1b1918161514110f0d0b09) hf span13 (by decide)⟩,
      early (d:=0x1d1c1b1918161514110f0d0b0907) hf span14 (by decide)⟩,
      early (d:=0x1d1c1b1918161514110f0d0b090705) hf span15 (by decide)⟩,
      early (d:=0x1d1c1b1918161514110f0d0b09070503) hf span16 (by decide)⟩,
      early (d:=0x1d1c1b1918161514110f0d0b0907050302) hf span17 (by decide)⟩,
      early (d:=0x1d1c1b1918161514110f0d0b090705030201) hf (span_add span17) (by decide)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma span19 : Span 19 33 := by
  refine from_search (d:=0x201f1e1c1b1918171412100e0c0a0806050302) (by decide) (by decide) ?_ (by decide +kernel)
  intro A hf
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,
      early (d:=0x20) hf span1 (by decide)⟩,
      early (d:=0x201f) hf span2 (by decide)⟩,
      early (d:=0x201f1e) hf span3 (by decide)⟩,
      early (d:=0x201f1e1c) hf span4 (by decide)⟩,
      early (d:=0x201f1e1c1b) hf span5 (by decide)⟩,
      early (d:=0x201f1e1c1b19) hf span6 (by decide)⟩,
      early (d:=0x201f1e1c1b1918) hf span7 (by decide)⟩,
      early (d:=0x201f1e1c1b191817) hf span8 (by decide)⟩,
      early (d:=0x201f1e1c1b19181714) hf span9 (by decide)⟩,
      early (d:=0x201f1e1c1b1918171412) hf span10 (by decide)⟩,
      early (d:=0x201f1e1c1b191817141210) hf span11 (by decide)⟩,
      early (d:=0x201f1e1c1b1918171412100e) hf span12 (by decide)⟩,
      early (d:=0x201f1e1c1b1918171412100e0c) hf span13 (by decide)⟩,
      early (d:=0x201f1e1c1b1918171412100e0c0a) hf span14 (by decide)⟩,
      early (d:=0x201f1e1c1b1918171412100e0c0a08) hf span15 (by decide)⟩,
      early (d:=0x201f1e1c1b1918171412100e0c0a0806) hf span16 (by decide)⟩,
      early (d:=0x201f1e1c1b1918171412100e0c0a080605) hf span17 (by decide)⟩,
      early (d:=0x201f1e1c1b1918171412100e0c0a08060503) hf span18 (by decide)⟩,
      early (d:=0x201f1e1c1b1918171412100e0c0a0806050302) hf (span_add span18) (by decide)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma span20 : Span 20 34 := span_add span19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma span21 : Span 21 37 := by
  refine from_search (d:=0x242322201f1d1c1b18161412100e0c0a0907040302) (by decide) (by decide) ?_ (by decide +kernel)
  intro A hf
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,
      early (d:=0x24) hf span1 (by decide)⟩,
      early (d:=0x2423) hf span2 (by decide)⟩,
      early (d:=0x242322) hf span3 (by decide)⟩,
      early (d:=0x24232220) hf span4 (by decide)⟩,
      early (d:=0x242322201f) hf span5 (by decide)⟩,
      early (d:=0x242322201f1d) hf span6 (by decide)⟩,
      early (d:=0x242322201f1d1c) hf span7 (by decide)⟩,
      early (d:=0x242322201f1d1c1b) hf span8 (by decide)⟩,
      early (d:=0x242322201f1d1c1b18) hf span9 (by decide)⟩,
      early (d:=0x242322201f1d1c1b1816) hf span10 (by decide)⟩,
      early (d:=0x242322201f1d1c1b181614) hf span11 (by decide)⟩,
      early (d:=0x242322201f1d1c1b18161412) hf span12 (by decide)⟩,
      early (d:=0x242322201f1d1c1b1816141210) hf span13 (by decide)⟩,
      early (d:=0x242322201f1d1c1b18161412100e) hf span14 (by decide)⟩,
      early (d:=0x242322201f1d1c1b18161412100e0c) hf span15 (by decide)⟩,
      early (d:=0x242322201f1d1c1b18161412100e0c0a) hf span16 (by decide)⟩,
      early (d:=0x242322201f1d1c1b18161412100e0c0a09) hf span17 (by decide)⟩,
      early (d:=0x242322201f1d1c1b18161412100e0c0a0907) hf span18 (by decide)⟩,
      early (d:=0x242322201f1d1c1b18161412100e0c0a090704) hf span19 (by decide)⟩,
      early (d:=0x242322201f1d1c1b18161412100e0c0a09070403) hf span20 (by decide)⟩,
      early (d:=0x242322201f1d1c1b18161412100e0c0a0907040302) hf (span_add span20) (by decide)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma span22 : Span 22 40 := by
  refine from_search (d:=0x2726252322201f1e1b19171513110f0d0c0a07060302) (by decide) (by decide) ?_ (by decide +kernel)
  intro A hf
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,
      early (d:=0x27) hf span1 (by decide)⟩,
      early (d:=0x2726) hf span2 (by decide)⟩,
      early (d:=0x272625) hf span3 (by decide)⟩,
      early (d:=0x27262523) hf span4 (by decide)⟩,
      early (d:=0x2726252322) hf span5 (by decide)⟩,
      early (d:=0x272625232220) hf span6 (by decide)⟩,
      early (d:=0x2726252322201f) hf span7 (by decide)⟩,
      early (d:=0x2726252322201f1e) hf span8 (by decide)⟩,
      early (d:=0x2726252322201f1e1b) hf span9 (by decide)⟩,
      early (d:=0x2726252322201f1e1b19) hf span10 (by decide)⟩,
      early (d:=0x2726252322201f1e1b1917) hf span11 (by decide)⟩,
      early (d:=0x2726252322201f1e1b191715) hf span12 (by decide)⟩,
      early (d:=0x2726252322201f1e1b19171513) hf span13 (by decide)⟩,
      early (d:=0x2726252322201f1e1b1917151311) hf span14 (by decide)⟩,
      early (d:=0x2726252322201f1e1b19171513110f) hf span15 (by decide)⟩,
      early (d:=0x2726252322201f1e1b19171513110f0d) hf span16 (by decide)⟩,
      early (d:=0x2726252322201f1e1b19171513110f0d0c) hf span17 (by decide)⟩,
      early (d:=0x2726252322201f1e1b19171513110f0d0c0a) hf span18 (by decide)⟩,
      early (d:=0x2726252322201f1e1b19171513110f0d0c0a07) hf span19 (by decide)⟩,
      early (d:=0x2726252322201f1e1b19171513110f0d0c0a0706) hf span20 (by decide)⟩,
      early (d:=0x2726252322201f1e1b19171513110f0d0c0a070603) hf span21 (by decide)⟩,
      early (d:=0x2726252322201f1e1b19171513110f0d0c0a07060302) hf (span_add span21) (by decide)⟩

private def rev90 (T : Finset ℕ) : Finset ℕ := revN 90 T

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private lemma rev90_card_filter (T : Finset ℕ) (hT : T ⊆ Icc 1 90) :
    ((rev90 T).filter (fun i => i ≤ 45)).card = (T.filter (fun i => ¬ i ≤ 45)).card ∧
    ((rev90 T).filter (fun i => ¬ i ≤ 45)).card = (T.filter (fun i => i ≤ 45)).card := by
  constructor
  · apply Finset.card_bij (fun x _ => 91 - x)
    · intro x hx
      rw [mem_filter, rev90, revN, mem_image] at hx
      rcases hx with ⟨⟨y, hy, rfl⟩, hle⟩
      have hyb := mem_Icc.mp (hT hy)
      rw [mem_filter]
      exact ⟨by rwa [show 91 - (90 + 1 - y) = y by omega], by omega⟩
    · intro x hx y hy hxy
      rw [mem_filter] at hx hy
      have hx' := mem_Icc.mp (revN_subset hT hx.1)
      have hy' := mem_Icc.mp (revN_subset hT hy.1)
      omega
    · intro y hy
      rw [mem_filter] at hy
      have hyb := mem_Icc.mp (hT hy.1)
      refine ⟨90 + 1 - y, mem_filter.mpr ⟨mem_image.mpr ⟨y, hy.1, rfl⟩, by omega⟩, by omega⟩
  · apply Finset.card_bij (fun x _ => 91 - x)
    · intro x hx
      rw [mem_filter, rev90, revN, mem_image] at hx
      rcases hx with ⟨⟨y, hy, rfl⟩, hgt⟩
      have hyb := mem_Icc.mp (hT hy)
      rw [mem_filter]
      exact ⟨by rwa [show 91 - (90 + 1 - y) = y by omega], by omega⟩
    · intro x hx y hy hxy
      rw [mem_filter] at hx hy
      have hx' := mem_Icc.mp (revN_subset hT hx.1)
      have hy' := mem_Icc.mp (revN_subset hT hy.1)
      omega
    · intro y hy
      rw [mem_filter] at hy
      have hyb := mem_Icc.mp (hT hy.1)
      refine ⟨90 + 1 - y, mem_filter.mpr ⟨mem_image.mpr ⟨y, hy.1, rfl⟩, by omega⟩, by omega⟩


namespace Wide

private def B : ℕ := 2^256
private lemma pos : 0 < B := by decide
private lemma large : 1 < B := by decide

private def dig (x i : ℕ) := x / B^i % B

private theorem dig_lt (x i : ℕ) : dig x i < B := Nat.mod_lt _ pos

private theorem dig_zero (x : ℕ) : dig x 0 = x % B := by simp [dig]
private theorem dig_succ (x i : ℕ) : dig x (i+1) = dig (x/B) i := by
  rw [dig,dig,Nat.pow_succ',Nat.div_div_eq_div_mul]
@[simp] private theorem dig_nil (i : ℕ) : dig 0 i = 0 := by simp [dig]

private theorem dig_bit (x i k : ℕ) (hk : k < 256) :
    (dig x i).testBit k = x.testBit (256*i+k) := by
  rw [dig,B,← Nat.pow_mul,← Nat.shiftRight_eq_div_pow,Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight,decide_eq_true hk,Bool.true_and]

private theorem small_ext {x y : ℕ} (hx : x < B) (hy : y < B)
    (h : ∀ k < 256, x.testBit k = y.testBit k) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 256
  · exact h k hk
  have hk' : B ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ k)
  rw [Nat.testBit_lt_two_pow (hx.trans_le hk'),Nat.testBit_lt_two_pow (hy.trans_le hk')]

@[simp] private theorem dig_and (x y i : ℕ) : dig (x &&& y) i = dig x i &&& dig y i := by
  refine small_ext (dig_lt ..) (Nat.and_le_left.trans_lt (dig_lt ..)) ?_
  intro k hk
  rw [dig_bit _ _ _ hk,Nat.testBit_and,Nat.testBit_and,dig_bit _ _ _ hk,dig_bit _ _ _ hk]
@[simp] private theorem dig_or (x y i : ℕ) : dig (x ||| y) i = dig x i ||| dig y i := by
  refine small_ext (dig_lt ..) (Nat.or_lt_two_pow (dig_lt ..) (dig_lt ..)) ?_
  intro k hk
  rw [dig_bit _ _ _ hk,Nat.testBit_or,Nat.testBit_or,dig_bit _ _ _ hk,dig_bit _ _ _ hk]
@[simp] private theorem dig_xor (x y i : ℕ) : dig (x ^^^ y) i = dig x i ^^^ dig y i := by
  refine small_ext (dig_lt ..) (Nat.xor_lt_two_pow (dig_lt ..) (dig_lt ..)) ?_
  intro k hk
  rw [dig_bit _ _ _ hk,Nat.testBit_xor,Nat.testBit_xor,dig_bit _ _ _ hk,dig_bit _ _ _ hk]

private theorem dig_shr (x k i : ℕ) : dig (x >>> (256*k)) i = dig x (i+k) := by
  refine small_ext (dig_lt ..) (dig_lt ..) ?_
  intro j hj
  rw [dig_bit _ _ _ hj,dig_bit _ _ _ hj,Nat.testBit_shiftRight]
  congr 1; omega

private theorem dig_shl (x k i : ℕ) : dig (x <<< (256*k)) i = if k ≤ i then dig x (i-k) else 0 := by
  split
  · refine small_ext (dig_lt ..) (dig_lt ..) ?_
    intro j hj
    rw [dig_bit _ _ _ hj,dig_bit _ _ _ hj,Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and]
    congr 1; omega
  · refine small_ext (dig_lt ..) pos ?_
    intro j hj
    rw [dig_bit _ _ _ hj,Nat.testBit_shiftLeft,decide_eq_false (by omega),Bool.false_and]
    simp

private theorem dig_add {x y : ℕ} (h : ∀ i, dig x i + dig y i < B) (i : ℕ) :
    dig (x+y) i = dig x i + dig y i := by
  induction i generalizing x y with
  | zero =>
    rw [dig_zero,Nat.add_mod,← dig_zero x,← dig_zero y]
    exact Nat.mod_eq_of_lt (h 0)
  | succ i ih =>
    have hd : (x+y)/B = x/B+y/B := by
      apply ((Nat.div_mod_unique (a:=x+y) (d:=x/B+y/B) (c:=x%B+y%B) pos).mpr ?_).1
      refine ⟨?_,by simpa only [dig_zero] using h 0⟩
      rw [Nat.mul_add]
      have := Nat.mod_add_div x B
      have := Nat.mod_add_div y B
      omega
    rw [dig_succ,dig_succ x,dig_succ y,hd]
    exact ih fun j => by simpa only [dig_succ] using h (j+1)

private theorem dig_mul {x f : ℕ} (h : ∀ i, dig x i * f < B) (i : ℕ) :
    dig (x*f) i = dig x i * f := by
  induction i generalizing x with
  | zero =>
    rw [dig_zero,Nat.mul_mod,Nat.mul_mod_mod,← dig_zero x]
    exact Nat.mod_eq_of_lt (h 0)
  | succ i ih =>
    have hd : (x*f)/B = x/B*f := by
      apply ((Nat.div_mod_unique (a:=x*f) (d:=x/B*f) (c:=x%B*f) pos).mpr ?_).1
      refine ⟨?_,by simpa only [dig_zero] using h 0⟩
      rw [← Nat.mul_assoc,← Nat.add_mul,Nat.mod_add_div]
    rw [dig_succ,dig_succ x,hd]
    exact ih fun j => by simpa only [dig_succ] using h (j+1)

private def mask (k : ℕ) := (1 <<< k)-1
private lemma mask_eq (k : ℕ) : mask k = 2^k-1 := by rw [mask,Nat.shiftLeft_eq,Nat.one_mul]
private lemma mask_lt (k : ℕ) : mask k < 2^k := by rw [mask_eq]; have := Nat.two_pow_pos k; omega
private lemma mask_bit (k i : ℕ) : (mask k).testBit i = decide (i<k) := by
  rw [mask_eq,Nat.testBit_two_pow_sub_one]

private def pat (n : ℕ) := mask (256*n) / mask 256
private lemma pat_spec (n : ℕ) : pat n * (B-1) = B^n-1 := by
  rw [pat,mask_eq,mask_eq,Nat.pow_mul]
  change (B^n-1)/(B-1)*(B-1)=B^n-1
  apply Nat.div_mul_cancel
  induction n with
  | zero => simp
  | succ n ih =>
    have h : B^n*B - 1 = (B^n-1)*B + (B-1) := by
      rw [Nat.sub_mul,Nat.one_mul]
      have := Nat.mul_le_mul_right B (show 1 ≤ B^n from Nat.pow_pos pos)
      rw [Nat.one_mul] at this
      have := pos
      omega
    rw [Nat.pow_succ,h]
    exact Nat.dvd_add (dvd_mul_of_dvd_left ih _) (dvd_refl _)
private lemma pat_succ (n : ℕ) : pat (n+1) = 1+B*pat n := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < B-1 by have := large; omega)
  rw [pat_spec,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,pat_spec,Nat.mul_sub,Nat.mul_one,
    Nat.pow_succ']
  have := Nat.mul_le_mul_left B (show 1 ≤ B^n from Nat.pow_pos pos)
  rw [Nat.mul_one] at this
  have := pos
  omega
private lemma dig_pat (n i : ℕ) : dig (pat n) i = if i < n then 1 else 0 := by
  induction n generalizing i with
  | zero => simp [pat,mask]
  | succ n ih =>
    rw [pat_succ]
    cases i with
    | zero => rw [dig_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt large,if_pos (by omega)]
    | succ i =>
      rw [dig_succ,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt large,Nat.zero_add,ih]
      simp
private lemma dig_pat_mul {f : ℕ} (hf : f < B) (n i : ℕ) :
    dig (pat n * f) i = if i < n then f else 0 := by
  have h : ∀ j, dig (pat n) j * f < B := by
    intro j
    rw [dig_pat]
    split <;> simp [hf,pos]
  rw [dig_mul h,dig_pat]
  split <;> simp

private lemma dig_mask (n i : ℕ) : dig (mask (256*n)) i = if i < n then B-1 else 0 := by
  have h : B-1 < B := by have := pos; omega
  rw [mask_eq,Nat.pow_mul,show 2^256 = B from rfl,← pat_spec,dig_pat_mul h]

private lemma dig_pick (x s i : ℕ) (hs : s < 256) :
    dig ((x >>> s) &&& pat i.succ) i = if (dig x i).testBit s then 1 else 0 := by
  rw [dig_and,dig_pat,if_pos (by omega)]
  rw [show 1=2^1-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  have he : (dig (x >>> s) i).testBit 0 = (dig x i).testBit s := by
    rw [dig_bit _ _ _ (by decide),dig_bit _ _ _ hs,Nat.testBit_shiftRight]
    congr 1;omega
  rw [Nat.testBit_zero] at he
  rw [← he]
  have := Nat.mod_two_eq_zero_or_one (dig (x >>> s) i)
  rcases this with h|h <;> simp [h]

private def pick (n s x : ℕ) := (x >>> s) &&& pat n
private lemma pick_digit (n s x i : ℕ) (hs : s < 256) :
    dig (pick n s x) i = if i < n ∧ (dig x i).testBit s then 1 else 0 := by
  by_cases hi : i < n
  · simp only [hi,true_and]
    unfold pick
    simpa only [dig_and,dig_pat,if_pos hi,if_pos (show i < i+1 by omega)] using dig_pick x s i hs
  · simp [pick,dig_pat,hi]

private def BoolVec (x : ℕ) : Prop := ∀ i, dig x i ≤ 1

private def miss (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => miss x i + (1 - dig x i)

private lemma miss_mono {x i j : ℕ} (h : i ≤ j) : miss x i ≤ miss x j := by
  induction j with
  | zero => simp [show i=0 by omega]
  | succ j ih =>
    by_cases he : i = j+1
    · rw [he]
    have := ih (by omega)
    rw [miss];omega

private lemma miss_le (x i : ℕ) : miss x i ≤ i := by
  induction i with
  | zero => simp [miss]
  | succ i ih => rw [miss];omega

private lemma miss_upper {x i j : ℕ} (h : i ≤ j) : miss x j + i ≤ miss x i + j := by
  induction j with
  | zero => simp [show i=0 by omega]
  | succ j ih =>
    by_cases he : i = j+1
    · rw [he]
    have := ih (by omega)
    rw [miss];omega

private lemma miss_strict {x i j : ℕ} (h : i < j) (hi : dig x i = 1) : miss x j + i < miss x i + j := by
  have hm := miss_upper (x:=x) (i:=i+1) h
  rw [show miss x (i+1) = miss x i + (1-dig x i) from rfl,hi] at hm
  omega

private def scan (n live : ℕ) : ℕ → ℕ
  | 0 => pat n ^^^ live
  | h+1 =>
    let v := scan n live h
    (v + (v <<< (256 * 2^h))) &&& mask (256*n)

private lemma scan_ok {n live : ℕ} (hn : n+n < B) (hb : BoolVec live)
    (hz : ∀ i ≥ n, dig live i = 0) (h i : ℕ) :
    dig (scan n live h) i = if i < n then miss live (i+1) - miss live (i+1-2^h) else 0 := by
  induction h generalizing i with
  | zero =>
    rw [scan,dig_xor,dig_pat]
    by_cases hi : i < n
    · rw [if_pos hi,if_pos hi,miss,Nat.pow_zero,Nat.add_sub_cancel]
      have := hb i
      rcases show dig live i=0 ∨ dig live i=1 by omega with he|he <;> rw [he] <;> simp
    · rw [if_neg hi,if_neg hi,hz i (by omega)];rfl
  | succ h ih =>
    let v := scan n live h
    have small : ∀ i, dig v i ≤ n := by
      intro i
      dsimp only [v]
      rw [ih]
      have := miss_le live (i+1)
      split <;> omega
    have sum : ∀ j, dig v j + dig (v <<< (256*2^h)) j < B := by
      intro j
      rw [dig_shl]
      have := small j
      have := small (j-2^h)
      split <;> omega
    change dig ((v+(v <<< (256*2^h))) &&& mask (256*n)) i = _
    rw [dig_and,dig_mask]
    by_cases hi : i < n
    · rw [if_pos hi,if_pos hi,show B - 1 = 2^256 - 1 from rfl,Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (show dig _ _ < 2^256 from dig_lt ..),dig_add sum,dig_shl]
      dsimp only [v]
      rw [ih,if_pos hi,Nat.pow_succ]
      have hp := Nat.two_pow_pos h
      by_cases ht : 2^h ≤ i
      · rw [if_pos ht,ih,if_pos (by omega),show i-2^h+1=i+1-2^h by omega,
          show i+1-2^h-2^h=i+1-2^h*2 by omega]
        have := miss_mono (x:=live) (show i+1-2^h ≤ i+1 by omega)
        have := miss_mono (x:=live) (show i+1-2^h*2 ≤ i+1-2^h by omega)
        omega
      · rw [if_neg ht,show i+1-2^h=0 by omega,show i+1-2^h*2=0 by omega,Nat.add_zero]
    · simp [hi]

/- Stable compaction.  The deleted count is carried in a 32-bit header.
After h rounds each survivor has moved left by the low h bits of its
count.  This preserves strict order at every intermediate round. -/
private def slot (v k i : ℕ) := i - miss v i % 2^k

private lemma slot_lt {v i j : ℕ} (hi : dig v i = 1) (h : i < j) (k : ℕ) : slot v k i < slot v k j := by
  have hp := Nat.two_pow_pos k
  have a := miss_strict h hi
  have b := Nat.mul_le_mul_left (2^k) (Nat.div_le_div_right (c:=2^k) (miss_mono (x:=v) h.le))
  have c := Nat.mod_add_div (miss v i) (2^k)
  have d := Nat.mod_add_div (miss v j) (2^k)
  have e := miss_le v i
  unfold slot
  omega

private lemma slot_eq {v i j : ℕ} (hi : dig v i = 1) (hj : dig v j = 1) {k : ℕ}
    (h : slot v k i = slot v k j) : i = j := by
  rcases Nat.lt_trichotomy i j with ht|ht|ht
  · exact False.elim ((slot_lt hi ht k).ne h)
  · exact ht
  · exact False.elim ((slot_lt hj ht k).ne h.symm)

private lemma slot_next (v k i : ℕ) :
    slot v k i = slot v (k+1) i + (if (miss v i).testBit k then 2^k else 0) := by
  have hd := miss_le v i
  have hm := Nat.mod_le (miss v i) (2^k*2)
  rw [Nat.mod_mul] at hm
  unfold slot
  rw [Nat.pow_succ,Nat.mod_mul,Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (miss v i / 2^k) with h|h <;> rw [h] at hm ⊢ <;>
    simp only [Nat.mul_zero,Nat.mul_one] at hm ⊢ <;> simp
  omega

private def expand (x : ℕ) := (x <<< 256)-x
private lemma dig_expand {x : ℕ} (hx : BoolVec x) (i : ℕ) :
    dig (expand x) i = dig x i * (B-1) := by
  rw [expand,Nat.shiftLeft_eq,show x*2^256-x=x*(B-1) by rw [Nat.mul_sub,Nat.mul_one];rfl]
  apply dig_mul
  intro j
  have := hx j
  have := pos
  rcases show dig x j=0 ∨ dig x j=1 by omega with h|h <;> rw [h] <;> simp <;> omega

private lemma keep_all (x i : ℕ) : dig x i &&& (B-1) = dig x i := by
  rw [B,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (dig_lt ..)

private def moves (n k x : ℕ) := x &&& expand (pick n (224+k) x)
private lemma dig_moves (n k x i : ℕ) (hk : k < 32) :
    dig (moves n k x) i = if i<n ∧ (dig x i).testBit (224+k) then dig x i else 0 := by
  have hb : BoolVec (pick n (224+k) x) := by
    intro j
    rw [pick_digit _ _ _ _ (by omega)]
    split <;> omega
  rw [moves,dig_and,dig_expand hb,pick_digit _ _ _ _ (by omega)]
  split <;> simp [keep_all]

private def step (n k x : ℕ) :=
  let m := moves n k x
  (x ^^^ m) ||| (m >>> (256 * 2^k))

private structure Track (n v a k x : ℕ) : Prop where
  val : ∀ i < n, dig v i = 1 → dig x (slot v k i) = dig a i
  support : ∀ j, dig x j ≠ 0 → ∃ i < n, dig v i = 1 ∧ slot v k i = j

private def Header (n v a : ℕ) := ∀ i < n, dig v i = 1 → ∀ k < 32, (dig a i).testBit (224+k) = (miss v i).testBit k

private theorem advance {n v a k x : ℕ} (h : Track n v a k x) (hd : Header n v a)
    (hk : k < 32) : Track n v a (k+1) (step n k x) := by
  let m := moves n k x
  have travel : ∀ i < n, dig v i = 1 →
      dig m (slot v k i) = if (miss v i).testBit k then dig a i else 0 := by
    intro i hi hl
    have sl : slot v k i < n := by unfold slot;omega
    rw [show m = moves n k x from rfl,dig_moves n k x _ hk,h.val i hi hl,hd i hi hl k hk]
    simp [sl]
  have stay : ∀ i < n, dig v i = 1 →
      dig (x ^^^ m) (slot v k i) = if (miss v i).testBit k then 0 else dig a i := by
    intro i hi hl
    rw [dig_xor,travel i hi hl,h.val i hi hl]
    split <;> simp
  have origin : ∀ j, dig m j ≠ 0 → ∃ i < n, dig v i = 1 ∧ slot v (k+1) i + 2^k = j ∧ (miss v i).testBit k = true := by
    intro j hn
    have nz : dig x j ≠ 0 := by
      intro e
      apply hn
      simp [m,moves,e]
    obtain ⟨i,hi,hl,rfl⟩ := h.support j nz
    rw [travel i hi hl] at hn
    split at hn
    · exact ⟨i,hi,hl,by rw [slot_next v k i,if_pos (by assumption)],by assumption⟩
    · contradiction
  have fixed : ∀ j, dig (x ^^^ m) j ≠ 0 → ∃ i < n, dig v i = 1 ∧
      slot v (k+1) i = j ∧ (miss v i).testBit k = false := by
    intro j hn
    have nz : dig x j ≠ 0 := by
      intro e
      apply hn
      simp [m,moves,e]
    obtain ⟨i,hi,hl,rfl⟩ := h.support j nz
    rw [stay i hi hl] at hn
    split at hn
    · contradiction
    · refine ⟨i,hi,hl,?_,by simpa using ‹¬ (miss v i).testBit k = true›⟩
      rw [slot_next v k i,if_neg (by assumption)]
      rfl
  constructor
  · intro i hi hl
    change dig ((x ^^^ m) ||| (m >>> (256 * 2^k))) (slot v (k+1) i) = _
    rw [dig_or,dig_shr]
    have sn := slot_next v k i
    by_cases hb : (miss v i).testBit k = true
    · rw [if_pos hb] at sn
      have hs : dig (x ^^^ m) (slot v (k+1) i) = 0 := by
        by_contra he
        obtain ⟨r,_,hr,hq,hb'⟩ := fixed _ he
        have := slot_eq hr hl hq
        subst r
        rw [hb] at hb'
        contradiction
      rw [hs,← sn,travel i hi hl,if_pos hb,Nat.zero_or]
    · rw [if_neg hb,Nat.add_zero] at sn
      have hm : dig m (slot v (k+1) i+2^k) = 0 := by
        by_contra he
        obtain ⟨r,hr,hl',hq,hb'⟩ := origin _ he
        have := slot_eq hl' hl (Nat.add_right_cancel hq)
        subst r
        contradiction
      rw [hm,← sn,stay i hi hl,if_neg hb,Nat.or_zero]
  · intro j hn
    change dig ((x ^^^ m) ||| (m >>> (256 * 2^k))) j ≠ 0 at hn
    rw [dig_or,dig_shr] at hn
    by_cases hs : dig (x ^^^ m) j = 0
    · rw [hs,Nat.zero_or] at hn
      obtain ⟨i,hi,hl,eq,_⟩ := origin _ hn
      exact ⟨i,hi,hl,Nat.add_right_cancel eq⟩
    obtain ⟨i,hi,hl,eq,_⟩ := fixed j hs
    exact ⟨i,hi,hl,eq⟩

private lemma mask_small {n : ℕ} (h : n ≤ 256) : mask n < B :=
  (mask_lt n).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) h)

private def scatter (n x : ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 => step n k (scatter n x k)

private def low (n x : ℕ) := x &&& (pat n * mask 224)

private def pack (n v x : ℕ) : ℕ × ℕ :=
  let h := Nat.log2 n + 1
  let p := scan n v h
  let z := (low n x ||| (p <<< 224)) &&& expand v
  (n - ((p >>> (256*(n-1))) &&& mask 256), low n (scatter n z h))

private lemma dig_low {n i : ℕ} (hi : i < n) (x : ℕ) : dig (low n x) i = dig x i % 2^224 := by
  rw [low,dig_and,dig_pat_mul (mask_small (by decide)),if_pos hi,mask_eq,
    Nat.and_two_pow_sub_one_eq_mod]

private lemma small_live (n : ℕ) (v x i : ℕ) (hi : i<n) (hl : dig v i = 1)
    (hv : BoolVec v) (hz : ∀ j ≥ n, dig v j = 0) (hn : n < 2^32) (hx : dig x i < 2^224) :
    ∃ j < (pack n v x).1, dig (pack n v x).2 j = dig x i := by
  let h := Nat.log2 n + 1
  let p := scan n v h
  let a := low n x ||| (p <<< 224)
  let z := a &&& expand v
  have hh : n < 2^h := Nat.lt_log2_self
  have h32 : h ≤ 32 := (Nat.log2_lt (by omega : n ≠ 0)).mpr hn
  have hp : ∀ j, dig p j = if j < n then miss v (j+1) else 0 := by
    intro j
    unfold p
    rw [scan_ok (by unfold B; omega) hv hz]
    split
    · rw [show j+1-2^h = 0 by omega,miss,Nat.sub_zero]
    · rfl
  have psmall : ∀ j, dig p j < 2^32 := by
    intro j
    rw [hp]
    have := miss_le v (j+1)
    split <;> omega
  have pshift : ∀ j, dig (p <<< 224) j = dig p j * 2^224 := by
    intro j
    rw [Nat.shiftLeft_eq]
    apply dig_mul
    intro l
    have := psmall l
    unfold B
    omega
  have top : ((p >>> (256*(n-1))) &&& mask 256) = miss v n := by
    rw [mask_eq,Nat.and_two_pow_sub_one_eq_mod,← show B = 2^256 from rfl,
      ← dig_zero,dig_shr,Nat.zero_add,hp,if_pos (by omega),show n-1+1=n by omega]
  have hdr : Header n v a := by
    intro j hj hbj k hk
    rw [show a = low n x ||| (p <<< 224) by rfl,dig_or,dig_low hj,pshift,hp,if_pos hj,
      show miss v (j+1) = miss v j by rw [miss,hbj];simp,
      Nat.testBit_or,Nat.testBit_mod_two_pow,decide_eq_false (by omega),Bool.false_and,Bool.false_or,
      ← Nat.shiftLeft_eq,Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,Nat.add_sub_cancel_left]
  have init : Track n v a 0 z := by
    constructor
    · intro j hj hbj
      simp [slot,Nat.mod_one,z,dig_expand hv,hbj,keep_all]
    · intro j hne
      have hl : dig v j = 1 := by
        by_contra hn
        have := hv j
        have hz' : dig v j = 0 := by omega
        simp [z,dig_expand hv,hz'] at hne
      have hj : j < n := by by_contra q; rw [hz j (by omega)] at hl; contradiction
      exact ⟨j,hj,hl,by simp [slot,Nat.mod_one]⟩
  have iter : ∀ k ≤ 32, Track n v a k (scatter n z k) := by
    intro k
    induction k with
    | zero => exact fun _ => init
    | succ k ih => exact fun hk => advance (ih (by omega)) hdr hk
  have sl : slot v h i < n - miss v n := by
    unfold slot
    have := miss_le v i
    have := miss_strict hi hl
    rw [Nat.mod_eq_of_lt (by omega : miss v i < 2^h)]
    omega
  change ∃ j < n - ((p >>> (256*(n-1))) &&& mask 256), dig (low n (scatter n z h)) j = dig x i
  rw [top]
  refine ⟨slot v h i,sl,?_⟩
  rw [dig_low (by omega : slot v h i < n),(iter h h32).val i hi hl]
  unfold a
  rw [dig_or,dig_low hi,pshift,Nat.mod_eq_of_lt hx]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow,Nat.testBit_or,← Nat.shiftLeft_eq,Nat.testBit_shiftLeft]
  by_cases hk : k < 224
  · simp [hk,show ¬ k ≥ 224 by omega]
  · rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (show 224 ≤ k by omega)))]
    simp [hk]

private def cut (n x o w : ℕ) := (x >>> o) &&& (pat n * mask w)
private def field (x o w : ℕ) := (x >>> o) &&& mask w

private lemma field_bit {x o w t : ℕ} : (field x o w).testBit t =
    (x.testBit (o+t) && decide (t<w)) := by
  rw [field,Nat.testBit_and,mask_bit,Nat.testBit_shiftRight]
private lemma field_lt (x o w : ℕ) : field x o w < 2^w := Nat.and_le_right.trans_lt (mask_lt w)
private lemma dig_cut {n x o w i : ℕ} (hw : o+w ≤ 256) : dig (cut n x o w) i =
    if i < n then field (dig x i) o w else 0 := by
  rw [cut,dig_and,dig_pat_mul (mask_small (by omega))]
  split
  · apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_and,mask_bit,field_bit]
    by_cases ht : t<w
    · rw [dig_bit _ _ _ (by omega),dig_bit _ _ _ (by omega),Nat.testBit_shiftRight,
        show o+(256*i+t)=256*i+(o+t) by omega]
    · simp [ht]
  · rw [Nat.and_zero]
private lemma cut_lt {n x o w i : ℕ} (hw : o+w ≤ 256) : dig (cut n x o w) i < 2^w := by
  rw [dig_cut hw]
  split
  · exact field_lt ..
  · exact Nat.two_pow_pos _
private lemma field_one (x o : ℕ) : field x o 1 = if x.testBit o then 1 else 0 := by
  have h := field_lt x o 1
  have ht := field_bit (x:=x) (o:=o) (w:=1) (t:=0)
  simp at ht
  rw [← ht]
  rcases show field x o 1 = 0 ∨ field x o 1 = 1 by omega with h|h <;> rw [h] <;> decide
private lemma field_one_hi {x : ℕ} (lo : 64 ≤ x) (hi : x < 128) : field x 6 1 = 1 := by
  rw [field_one,Nat.testBit_eq_decide_div_mod_eq]
  have : x/2^6 = 1 := by omega
  rw [this];decide
private lemma dig_up {x o : ℕ} (h : ∀ i, dig x i * 2^o < B) (i : ℕ) :
    dig (x <<< o) i = dig x i <<< o := by rw [Nat.shiftLeft_eq,dig_mul h,Nat.shiftLeft_eq]
private lemma dig_up_cut {n x o w p : ℕ} (hw : o+w ≤ 256) (hp : p+w ≤ 256) (i : ℕ) :
    dig (cut n x o w <<< p) i = dig (cut n x o w) i <<< p := by
  apply dig_up
  intro j
  have h := Nat.mul_lt_mul_of_pos_right (cut_lt (n:=n) (x:=x) (i:=j) hw) (Nat.two_pow_pos p)
  rw [← Nat.pow_add] at h
  exact h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

private def ones (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => ones x k + (if x.testBit k then 1 else 0)

private def tally (n x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => tally n x k + pick n k x
private lemma ones_le (x k : ℕ) : ones x k ≤ k := by
  induction k with
  | zero => simp [ones]
  | succ k ih => rw [ones];split <;> omega
private lemma dig_tally {n x w : ℕ} (hw : w ≤ 30) (i : ℕ) :
    dig (tally n x w) i = if i < n then ones (dig x i) w else 0 := by
  induction w generalizing i with
  | zero => simp [tally,ones]
  | succ k ih =>
    have h : ∀ j, dig (tally n x k) j + dig (pick n k x) j < B := by
      intro j
      rw [ih (by omega) j,pick_digit _ _ _ _ (by omega)]
      have := ones_le (dig x j) k
      unfold B
      split <;> split <;> omega
    rw [tally,dig_add h,ih (by omega) i,pick_digit _ _ _ _ (by omega),ones]
    by_cases hi : i < n <;> simp [hi]

private def enough (n x y b : ℕ) := cut n (x+y+pat n*b) 6 1
private lemma dig_enough {n x y b : ℕ} (hx : ∀ i, dig x i < 64) (hy : ∀ i, dig y i < 64)
    (hb : b < 128) {i : ℕ} (hi : i < n)
    (lo : 64 ≤ dig x i + dig y i + b) (up : dig x i + dig y i + b < 128) :
    dig (enough n x y b) i = 1 := by
  have s : ∀ j, dig x j + dig y j < B := by intro j; have := hx j;have := hy j;unfold B;omega
  have hb' : b < B := by unfold B;omega
  have t : ∀ j, dig (x+y) j + dig (pat n*b) j < B := by
    intro j
    rw [dig_add s,dig_pat_mul hb']
    have := hx j
    have := hy j
    unfold B
    split <;> omega
  rw [enough,dig_cut (by decide),if_pos hi,dig_add t,dig_add s,dig_pat_mul hb',if_pos hi]
  exact field_one_hi lo up

private def cell (j : ℕ) := 89-j
private def side (j : ℕ) := 90+(j%2)*45+(89-j)/2
private def token (j : ℕ) := (1 <<< cell j) ||| (1 <<< side j)
private def width (j : ℕ) := min (j/2) (89-j)
private def bump (j x : ℕ) := field ((x >>> cell j) &&& (x >>> side j)) 1 (width j)
private def stamp (a b c : ℕ) := (a ||| (b <<< 180)) ||| (c <<< 216)
private def L (x : ℕ) := field x 0 180
private def Q (x : ℕ) := field x 181 29
private def C (x : ℕ) := field x 216 6
private def no (x : ℕ) := stamp (L x) (Q x) (C x)
private def yes (j x : ℕ) := stamp (L x ||| token j) (Q x ||| bump j x) (C x+1)

private lemma side_lt (j : ℕ) : side j < 180 := by unfold side;omega
private lemma width_le (j : ℕ) : width j ≤ 29 := by unfold width;omega
private lemma token_lt (j : ℕ) : token j < 2^180 := by
  rw [token,Nat.one_shiftLeft,Nat.one_shiftLeft]
  apply Nat.or_lt_two_pow
  · apply Nat.pow_lt_pow_right (by decide); unfold cell;omega
  · exact Nat.pow_lt_pow_right (by decide) (side_lt j)

private def upd (n x j : ℕ) := cut n ((x >>> cell j) &&& (x >>> side j)) 1 (width j)
private lemma dig_upd {n x j i : ℕ} (hi : i<n) : dig (upd n x j) i = bump j (dig x i) := by
  have hw := width_le j
  have hs := side_lt j
  have hc : cell j ≤ 89 := by unfold cell;omega
  rw [upd,dig_cut (by omega),if_pos hi,bump]
  apply Nat.eq_of_testBit_eq
  intro t
  rw [field_bit,field_bit]
  by_cases ht : t < width j
  · rw [dig_bit _ _ _ (by omega),Nat.testBit_and,Nat.testBit_and,
      Nat.testBit_shiftRight,Nat.testBit_shiftRight,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
      dig_bit _ _ _ (by omega),dig_bit _ _ _ (by omega)]
    rw [show cell j+(256*i+(1+t))=256*i+(cell j+(1+t)) by omega,
      show side j+(256*i+(1+t))=256*i+(side j+(1+t)) by omega]
  · simp [ht]

private def off (n x : ℕ) := stamp (cut n x 0 180) (cut n x 181 29) (cut n x 216 6)
private def on (n x j : ℕ) := stamp (cut n x 0 180 ||| (pat n * token j))
   (cut n x 181 29 ||| upd n x j) (cut n x 216 6 + pat n)

private def widen (n j x : ℕ) := off n x ||| (on n x j <<< (256*n))
private lemma dig_stamp {a b c : ℕ} (hb : ∀ i, dig b i < 2^29) (hc : ∀ i, dig c i < 2^7) (i : ℕ) :
    dig (stamp a b c) i = stamp (dig a i) (dig b i) (dig c i) := by
  have bb : ∀ l, dig b l * 2^180 < B := by intro l;have := hb l;unfold B;omega
  have cc : ∀ l, dig c l * 2^216 < B := by intro l;have := hc l;unfold B;omega
  rw [stamp,dig_or,dig_or,dig_up bb,dig_up cc];rfl
private lemma dig_off (n x i : ℕ) : dig (off n x) i = if i<n then no (dig x i) else 0 := by
  have hc : ∀ l, dig (cut n x 216 6) l < 2^7 := by
    intro l
    have := cut_lt (i:=l) (x:=x) (n:=n) (o:=216) (w:=6) (by decide)
    omega
  rw [off,dig_stamp (fun l => cut_lt (by decide)) hc,dig_cut (by decide),dig_cut (by decide),dig_cut (by decide)]
  split <;> rfl
private lemma dig_on (n x j i : ℕ) (hi : i<n) : dig (on n x j) i = yes j (dig x i) := by
  have hw := width_le j
  have hb : ∀ l, dig (cut n x 181 29 ||| upd n x j) l < 2^29 := by
    intro l
    rw [dig_or]
    refine Nat.or_lt_two_pow (cut_lt (by decide)) ?_
    exact (cut_lt (by omega : 1+width j ≤ 256)).trans_le (Nat.pow_le_pow_right (by decide) hw)
  have hb' : ∀ l, dig (cut n x 216 6) l + dig (pat n) l < 2^7 := by
    intro l
    have := cut_lt (i:=l) (x:=x) (n:=n) (o:=216) (w:=6) (by decide)
    rw [dig_pat]
    split <;> omega
  have hh : ∀ l, dig (cut n x 216 6) l + dig (pat n) l < B := fun l => (hb' l).trans (by decide)
  have hc : ∀ l, dig (cut n x 216 6 + pat n) l < 2^7 := by intro l;rw [dig_add hh];exact hb' l
  rw [on,dig_stamp hb hc,dig_or,dig_or,dig_add hh,dig_pat_mul ((token_lt j).trans (by decide)),
    dig_upd hi,dig_pat,dig_cut (by decide),dig_cut (by decide),dig_cut (by decide),if_pos hi,if_pos hi,if_pos hi,if_pos hi,if_pos hi]
  rfl
private lemma dig_widen_no {n x j i : ℕ} (hi : i<n) : dig (widen n j x) i = no (dig x i) := by
  rw [widen,dig_or,dig_off,if_pos hi,dig_shl,if_neg (by omega),Nat.or_zero]
private lemma dig_widen_yes {n x j i : ℕ} (hi : i<n) : dig (widen n j x) (n+i) = yes j (dig x i) := by
  rw [widen,dig_or,dig_off,if_neg (by omega),dig_shl,if_pos (by omega),Nat.add_sub_cancel_left,
    dig_on _ _ _ _ hi,Nat.zero_or]

private def guard (n k x : ℕ) :=
  let blocked := cut n x 180 1
  let full := enough n (cut n x 216 6) 0 (64-k)
  pat n ||| ((pat n ^^^ (blocked ||| full)) <<< (256*n))
private lemma dig_guard_no {n k x i : ℕ} (hi : i < n) : dig (guard n k x) i = 1 := by
  simp only [guard,dig_or,dig_pat,if_pos hi,dig_shl,if_neg (Nat.not_le.mpr hi),Nat.or_zero]
private lemma dig_guard_yes {n k x i : ℕ} (hi : i < n) (hk : k ≤ 41)
    (hc : C (dig x i) < k) (hf : (dig x i).testBit 180 = false) : dig (guard n k x) (n+i) = 1 := by
  have hh : ∀ l, dig (cut n x 216 6 + 0) l + dig (pat n * (64-k)) l < B := by
    intro l
    rw [Nat.add_zero,dig_pat_mul (by unfold B;omega)]
    have := cut_lt (i:=l) (x:=x) (n:=n) (o:=216) (w:=6) (by decide)
    unfold B
    split <;> omega
  unfold C at hc
  have hm : (field (dig x i) 216 6 + (64-k)).testBit 6 = false :=
    Nat.testBit_lt_two_pow (by omega)
  simp only [guard,dig_or,dig_pat,if_neg (show ¬n+i<n by omega),dig_shl,if_pos (show n≤n+i by omega),
    Nat.add_sub_cancel_left,Nat.zero_or,dig_xor,if_pos hi,enough]
  rw [dig_cut (by decide),dig_cut (by decide),if_pos hi,if_pos hi,field_one,hf,if_neg (by decide),
    dig_add hh,Nat.add_zero,dig_pat_mul (by unfold B;omega),if_pos hi,dig_cut (by decide),if_pos hi,field_one,hm]
  rfl

private def vacancy (x : ℕ) := field x 180 30 ^^^ mask 30

private def cap (w : ℕ) := (0x181717161616151515141414131212121111100f0f0e0e0d0d0c0c0b0b0a0a090908080807060505040303020100 >>> (w*8)) &&& 255


/- For every prefix length r of the unprocessed interval, even taking
all unblocked entries there and an optimal AP-free tail must still
meet the quota.  Test only where the tail capacity drops. -/
private def cuts (n z c w k : ℕ) : ℕ → ℕ
  | 0 => pat n
  | r+1 =>
    let h := cuts n z c w k r
    if Nat.ble (cap (w-r)) (cap (w-(r+1))) then h
    else h &&& enough n c (tally n z (r+1)) (64-k+cap (w-(r+1)))

private def gate (n w u k x : ℕ) :=
  let c := cut n x 216 6
  let z := cut n x 180 30 ^^^ (pat n * mask 30)
  enough n c 0 (64-k+u) &&& cuts n z c w k (min w 30)

private def survive (n j w u k x : ℕ) := gate (n+n) w u k (widen n j x) &&& guard n k x

private def stage (n j w u k x : ℕ) := pack (n+n) (survive n j w u k x) (widen n j x)


private lemma cap_len : ∀ w < 45, cap w ≤ w := by decide +kernel

private lemma pass {n w k x i : ℕ} (hi : i < n) (hw : w < 45) (hk : k ≤ 41)
    (hc : C (dig x i) ≤ k)
    (hr : ∀ r ≤ min w 30, k ≤ C (dig x i) + ones (vacancy (dig x i)) r + cap (w-r)) :
    dig (gate n w (cap w) k x) i = 1 := by
  let z := cut n x 180 30 ^^^ (pat n * mask 30)
  let c := cut n x 216 6
  have nx : ∀ j, dig c j < 64 := fun _ => cut_lt (by decide)
  have ec : dig c i = C (dig x i) := by unfold c;rw [dig_cut (by decide),if_pos hi];rfl
  have valid : ∀ r ≤ min w 30, dig (enough n c (tally n z r) (64-k+cap (w-r))) i = 1 := by
    intro r hrs
    have hlen := cap_len (w-r) (by omega)
    have ny : ∀ j, dig (tally n z r) j < 64 := by
      intro j
      rw [dig_tally (by omega)]
      have := ones_le (dig z j) r
      split <;> omega
    have ey : dig (tally n z r) i = ones (vacancy (dig x i)) r := by
      unfold z
      rw [dig_tally (by omega),if_pos hi,dig_xor,dig_cut (by decide),if_pos hi,
        dig_pat_mul (mask_small (by decide)),if_pos hi]
      rfl
    have := ones_le (vacancy (dig x i)) r
    have := hr r hrs
    apply dig_enough nx ny (by omega) hi <;> omega
  have all : ∀ r ≤ min w 30, dig (cuts n z c w k r) i = 1 := by
    intro r
    induction r with
    | zero => intro;rw [cuts,dig_pat,if_pos hi]
    | succ r ih =>
      intro hd
      rw [cuts]
      split
      · exact ih (by omega)
      · rw [dig_and,ih (by omega),valid _ hd];rfl
  have ea : dig (enough n c 0 (64-k+cap w)) i = 1 := valid 0 (Nat.zero_le _)
  change dig (enough n c 0 (64-k+cap w) &&& cuts n z c w k (min w 30)) i = 1
  rw [dig_and,ea,all _ (le_refl _)];rfl

private lemma survives_vec (n j w u k x : ℕ) : BoolVec (survive n j w u k x) := by
  intro i
  rw [survive,dig_and,gate,dig_and]
  apply Nat.and_le_left.trans
  apply Nat.and_le_left.trans
  unfold enough
  have : ∀ y, dig (cut (n+n) y 6 1) i ≤ 1 := by
    intro y
    have := cut_lt (i:=i) (n:=n+n) (x:=y) (o:=6) (w:=1) (by decide)
    omega
  exact this _
private lemma survives_zero (n j w u k x i : ℕ) (hi : i ≥ n+n) : dig (survive n j w u k x) i = 0 := by
  simp only [survive,gate,enough,dig_and]
  rw [dig_cut (by decide),if_neg (by omega),Nat.zero_and,Nat.zero_and]

private def stopAt (j : ℕ) := if j < 45 then 45 else 90
private def quota (j : ℕ) := if j < 45 then 21 else 41

private def walk : ℕ → ℕ → ℕ × ℕ → Bool
  | 0,_,s => s.1 == 0
  | t+1,j,s => if s.1 == 0 then true else
    if Nat.ble (2^31) s.1 then false else
    let w := stopAt j - (j+1)
    walk t (j+1) (stage s.1 j w (cap w) (quota j) s.2)

private lemma bit_stamp_l {a b c t : ℕ} (h : t < 180) :
    (stamp a b c).testBit t = a.testBit t := by
  simp only [stamp,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_false (by omega : ¬ t ≥ 180),
    decide_eq_false (by omega : ¬ t ≥ 216),Bool.false_and,Bool.or_false]
private lemma bit_stamp_q {a b c d : ℕ} (ha : a < 2^180) (h : d < 30) :
    (stamp a b c).testBit (180+d) = b.testBit d := by
  have ht : a.testBit (180+d) = false := Nat.testBit_lt_two_pow (ha.trans_le
    (Nat.pow_le_pow_right (by decide) (by omega : 180 ≤ 180+d)))
  rw [stamp,Nat.testBit_or,Nat.testBit_or,ht,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,
    decide_eq_true (by omega),decide_eq_false (by omega),Nat.add_sub_cancel_left]
  simp
private lemma C_stamp {a b c : ℕ} (ha : a < 2^180) (hb : b < 2^29) (hc : c < 64) :
    C (stamp a b c) = c := by
  apply Nat.eq_of_testBit_eq
  intro t
  have ht : a.testBit (216+t) = false := Nat.testBit_lt_two_pow (ha.trans_le
    (Nat.pow_le_pow_right (by decide) (by omega : 180 ≤ 216+t)))
  have hm : b.testBit (216+t-180) = false := Nat.testBit_lt_two_pow (hb.trans_le
    (Nat.pow_le_pow_right (by decide) (by omega : 29 ≤ 216+t-180)))
  rw [C,field_bit,stamp,Nat.testBit_or,Nat.testBit_or,ht,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,
    hm,Bool.and_false,decide_eq_true (by omega),Nat.add_sub_cancel_left,Bool.true_and,
    Bool.false_or,Bool.false_or]
  by_cases h : t < 6
  · simp [h]
  · rw [Nat.testBit_lt_two_pow (show c < 2^t from hc.trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ t)))]
    simp
private lemma stamp_small {a b c : ℕ} (ha : a < 2^180) (hb : b < 2^29) (hc : c < 64) :
    stamp a b c < 2^224 := by
  unfold stamp
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq]
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (by omega) (by omega)) (by omega)

private lemma bump_lt (j x : ℕ) : bump j x < 2^29 :=
  (field_lt ..).trans_le (Nat.pow_le_pow_right (by decide) (width_le j))
private lemma L_bit {x t : ℕ} (h : t < 180) : (L x).testBit t = x.testBit t := by
  rw [L,field_bit,Nat.zero_add,decide_eq_true h,Bool.and_true]
private lemma token_cell {j u : ℕ} (hu : u < 90) (hj : j < 90) :
    (token j).testBit (cell u) = decide (u=j) := by
  rw [token,Nat.testBit_or,Nat.one_shiftLeft,Nat.one_shiftLeft,Nat.testBit_two_pow,Nat.testBit_two_pow,
    decide_eq_false (by unfold side cell;omega : ¬ side j = cell u),Bool.or_false]
  exact decide_eq_decide.mpr (by unfold cell;omega)
private lemma token_side {j u : ℕ} (hu : u < 90) (hj : j < 90) :
    (token j).testBit (side u) = decide (u=j) := by
  rw [token,Nat.testBit_or,Nat.one_shiftLeft,Nat.one_shiftLeft,Nat.testBit_two_pow,Nat.testBit_two_pow,
    decide_eq_false (by unfold side cell;omega : ¬ cell j = side u),Bool.false_or]
  apply decide_eq_decide.mpr
  unfold side
  rcases show j%2=0 ∨ j%2=1 by omega with hj'|hj' <;>
    rcases show u%2=0 ∨ u%2=1 by omega with hu'|hu' <;> rw [hj',hu'] <;> omega

private lemma count_no (x : ℕ) : C (no x) = C x := C_stamp (field_lt ..) (field_lt ..) (field_lt ..)
private lemma count_yes {j x : ℕ} (hx : C x < 41) : C (yes j x) = C x+1 := C_stamp
  (Nat.or_lt_two_pow (field_lt ..) (token_lt _)) (Nat.or_lt_two_pow (field_lt ..) (bump_lt ..)) (by omega)
private lemma no_small (x : ℕ) : no x < 2^224 := stamp_small (field_lt ..) (field_lt ..) (field_lt ..)
private lemma yes_small {j x : ℕ} (hx : C x < 41) : yes j x < 2^224 := stamp_small
  (Nat.or_lt_two_pow (field_lt ..) (token_lt _)) (Nat.or_lt_two_pow (field_lt ..) (bump_lt ..)) (by omega)

private structure State (A : Finset ℕ) (j x : ℕ) : Prop where
  small : x < 2^224
  count : C x = (part A 0 j).card
  marked : ∀ u < 90, x.testBit (cell u) = true → u+1 ∈ A
  parity : ∀ u < 90, x.testBit (side u) = true → u+1 ∈ A
  safe : ∀ d < 30, j+d+1 ∈ A → x.testBit (180+d) = false

private lemma part_join (A : Finset ℕ) {a b c : ℕ} (h : a ≤ b) (g : b ≤ c) :
    (part A a c).card = (part A a b).card + (part A b c).card := by
  have eq : part A a c = part A a b ∪ part A b c := by
    ext i
    simp only [part,mem_filter,mem_union]
    constructor
    · rintro ⟨ha,he,hf⟩
      by_cases ht : i≤b
      · exact .inl ⟨ha,he,ht⟩
      · exact .inr ⟨ha,by omega,hf⟩
    · rintro (⟨ha,he,hf⟩|⟨ha,he,hf⟩) <;> exact ⟨ha,by omega,by omega⟩
  rw [eq,card_union_of_disjoint]
  exact disjoint_left.mpr fun i hi hj =>
    (not_lt.mpr (mem_filter.mp hi).2.2) (mem_filter.mp hj).2.1
private lemma unit_card (A : Finset ℕ) (a : ℕ) :
    (part A a (a+1)).card = if a+1 ∈ A then 1 else 0 := by
  by_cases h : a+1 ∈ A
  · have e : part A a (a+1) = {a+1} := by
      ext i
      simp only [part,mem_filter,mem_singleton]
      constructor
      · rintro ⟨_,hu,hv⟩;omega
      · rintro rfl;exact ⟨h,by omega,by omega⟩
    rw [e,card_singleton,if_pos h]
  · have e : part A a (a+1) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨ht,hu,hv⟩ := mem_filter.mp hi
      exact h (by rwa [show a+1=i by omega])
    rw [e,card_empty,if_neg h]
private lemma State.no {A : Finset ℕ} {j x : ℕ} (s : State A j x)
    (h : j+1 ∉ A) : State A (j+1) (Wide.no x) := by
  refine ⟨no_small x,?_,?_,?_,?_⟩
  · rw [count_no,s.count,part_join A (Nat.zero_le j) (by omega : j ≤ j+1),unit_card,if_neg h,Nat.add_zero]
  · intro u hu hm
    have lo : cell u < 180 := by unfold cell;omega
    rw [Wide.no,bit_stamp_l lo,L_bit lo] at hm
    exact s.marked u hu hm
  · intro u hu hm
    rw [Wide.no,bit_stamp_l (side_lt _),L_bit (side_lt _)] at hm
    exact s.parity u hu hm
  · intro d hd ha
    rw [Wide.no,bit_stamp_q (show L x < 2^180 from field_lt ..) hd,Q,field_bit]
    by_cases hq : d<29
    · have se := s.safe (d+1) (by omega) (by rwa [show j+(d+1)+1=j+1+d+1 by omega])
      rw [show 181+d=180+(d+1) by omega,se,Bool.false_and]
    · simp [hq]

private lemma State.yes {A : Finset ℕ} {j x : ℕ} (s : State A j x) (hj : j < 90)
    (hf : no_ap4 A) (h : j+1 ∈ A) (hc : C x < 41) : State A (j+1) (Wide.yes j x) := by
  refine ⟨yes_small hc,?_,?_,?_,?_⟩
  · rw [count_yes hc,s.count,part_join A (Nat.zero_le j) (by omega : j ≤ j+1),unit_card,if_pos h]
  · intro u hu hm
    have lo : cell u < 180 := by unfold cell;omega
    rw [Wide.yes,bit_stamp_l lo,Nat.testBit_or,L_bit lo,token_cell hu hj,Bool.or_eq_true,
      decide_eq_true_eq] at hm
    exact hm.elim (s.marked u hu) fun e => by rwa [e]
  · intro u hu hm
    rw [Wide.yes,bit_stamp_l (side_lt _),Nat.testBit_or,L_bit (side_lt _),token_side hu hj,
      Bool.or_eq_true,decide_eq_true_eq] at hm
    exact hm.elim (s.parity u hu) fun e => by rwa [e]
  · intro d hd ha
    have lo : L x ||| token j < 2^180 := Nat.or_lt_two_pow (field_lt ..) (token_lt j)
    rw [Wide.yes,bit_stamp_q lo hd,Nat.testBit_or]
    have rq : (Q x).testBit d = false := by
      rw [Q,field_bit]
      by_cases hq : d<29
      · have se := s.safe (d+1) (by omega) (by rwa [show j+(d+1)+1=j+1+d+1 by omega])
        rw [show 181+d=180+(d+1) by omega,se,Bool.false_and]
      · simp [hq]
    rw [rq,Bool.false_or]
    by_contra! he
    simp only [Bool.not_eq_false,bump,field_bit,Nat.testBit_and,Nat.testBit_shiftRight,
      Bool.and_eq_true,decide_eq_true_eq,width] at he
    obtain ⟨⟨e1,e2⟩,hh⟩ := he
    have eq1 : cell j+(1+d) = cell (j-(d+1)) := by unfold cell;omega
    have eq2 : side j+(1+d) = side (j-2*(d+1)) := by unfold side;omega
    rw [eq1] at e1
    rw [eq2] at e2
    have h1 := s.marked _ (by omega) e1
    have h2 := s.parity _ (by omega) e2
    apply hf (j-2*(d+1)+1) (d+1) (by omega)
    exact ⟨h2,by rwa [show j-2*(d+1)+1+(d+1)=j-(d+1)+1 by omega],
      by rwa [show j-2*(d+1)+1+2*(d+1)=j+1 by omega],
      by rwa [show j-2*(d+1)+1+3*(d+1)=j+1+d+1 by omega]⟩

private lemma State.free {A : Finset ℕ} {j x : ℕ} (s : State A j x) {w : ℕ} (hw : w ≤ 30) :
    (part A j (j+w)).card ≤ ones (vacancy x) w := by
  induction w with
  | zero =>
    have : part A j j = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      exact (not_lt.mpr (mem_filter.mp hi).2.2) (mem_filter.mp hi).2.1
    simp [this]
  | succ w ih =>
    rw [← Nat.add_assoc,part_join A (show j ≤ j+w by omega) (show j+w ≤ j+w+1 by omega),
      unit_card,ones]
    apply Nat.add_le_add (ih (by omega))
    split
    · have safe := s.safe w hw (by assumption)
      rw [vacancy,Nat.testBit_xor,field_bit,safe,mask_bit,decide_eq_true (show w<30 from hw)]
      decide
    · exact Nat.zero_le _

private def SpanCaps : Prop := ∀ A, no_ap4 A → ∀ j m, m-j < 45 →
    (part A j m).card ≤ 22 → (part A j m).card ≤ cap (m-j)

private structure Target (A : Finset ℕ) : Prop where
  free : no_ap4 A
  left : (part A 0 45).card = 21
  right : (part A 45 90).card = 20

private lemma part_len (A : Finset ℕ) (a b : ℕ) : (part A a b).card ≤ b-a := by
  rw [← card_range (b-a)]
  apply card_le_card_of_injOn (fun i => i-(a+1))
  · intro i hi
    have := (mem_filter.mp hi).2
    exact mem_range.mpr (by dsimp;omega)
  · intro i hi j hj he
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    dsimp at he
    omega
private lemma Target.tot {A : Finset ℕ} (h : Target A) {j : ℕ} (_hj : j < 90) :
    (part A 0 (stopAt j)).card = quota j := by
  unfold stopAt quota
  split
  · exact h.left
  · rw [part_join A (by decide : 0 ≤ 45) (by decide : 45 ≤ 90),h.left,h.right]

private lemma Target.rest {A : Finset ℕ} (h : Target A) {j : ℕ} (hj : j < 90) :
    (part A (j+1) (stopAt j)).card ≤ 22 := by
  unfold stopAt
  split
  · apply le_trans _ (show (part A 0 45).card ≤ 22 by rw [h.left];decide)
    apply card_le_card
    intro i hi
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h1,by omega,h3⟩
  · apply le_trans _ (show (part A 45 90).card ≤ 22 by rw [h.right];decide)
    apply card_le_card
    intro i hi
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h1,by omega,h3⟩

private lemma need {j : ℕ} (hj : j < 90) : j+1 ≤ stopAt j ∧ stopAt j - (j+1) < 45 ∧ quota j ≤ 41 := by
  unfold stopAt quota
  split <;> omega

private lemma present {A : Finset ℕ} {j x : ℕ} (h : Target A) (s : State A j x) (hj : j < 90)
    (hit : j+1 ∈ A) : C x < quota j := by
  have := h.tot hj
  rw [part_join A (Nat.zero_le (j+1)) (need hj).1,part_join A (Nat.zero_le j) (by omega : j ≤ j+1),
    unit_card,if_pos hit,← s.count] at this
  omega

private lemma State.passes {A : Finset ℕ} {n j x i : ℕ} (h : Target A) (hj : j < 90) (hi : i<n)
    (s : State A (j+1) (dig x i)) (caps : SpanCaps) :
    dig (gate n (stopAt j-(j+1)) (cap (stopAt j-(j+1))) (quota j) x) i = 1 := by
  obtain ⟨hm,hw,hk⟩ := need hj
  have ht := h.tot hj
  rw [part_join A (Nat.zero_le (j+1)) hm,← s.count] at ht
  apply pass hi hw hk (by omega)
  intro r hr
  have hf := s.free (show r ≤ 30 by omega)
  have hrest := h.rest hj
  rw [part_join A (show j+1 ≤ j+1+r by omega) (by omega : j+1+r ≤ stopAt j)] at ht hrest
  have hc := caps A h.free (j+1+r) (stopAt j) (by omega) (by omega)
  rw [show stopAt j-(j+1+r)=stopAt j-(j+1)-r by omega] at hc
  omega

private def Carries (A : Finset ℕ) (j : ℕ) (s : ℕ × ℕ) := ∃ i < s.1, State A j (dig s.2 i)
private lemma move {A : Finset ℕ} {n j x i : ℕ} (h : Target A) (hj : j < 90) (hi : i<n)
    (s : State A j (dig x i)) (caps : SpanCaps) (hn : n < 2^31) :
    Carries A (j+1) (stage n j (stopAt j-(j+1)) (cap (stopAt j-(j+1))) (quota j) x) := by
  let w := stopAt j-(j+1)
  let v := survive n j w (cap w) (quota j) x
  let y := widen n j x
  have hk := (need hj).2.2
  have shift : ∃ l < n+n, State A (j+1) (dig y l) ∧ dig (guard n (quota j) x) l = 1 := by
    by_cases ht : j+1 ∈ A
    · have hc := present h s hj ht
      refine ⟨n+i,by omega,?_,dig_guard_yes hi hk hc (s.safe 0 (by decide) ht)⟩
      unfold y
      rw [dig_widen_yes hi]
      exact s.yes hj h.free ht (by omega)
    · refine ⟨i,by omega,?_,dig_guard_no hi⟩
      unfold y
      rw [dig_widen_no hi]
      exact s.no ht
  obtain ⟨l,hl,t,g⟩ := shift
  have live : dig v l = 1 := by
    have good := t.passes h hj hl caps
    change dig (gate (n+n) w (cap w) (quota j) y) l = 1 at good
    change dig (gate (n+n) w (cap w) (quota j) y &&& guard n (quota j) x) l = 1
    rw [dig_and,good,g];rfl
  obtain ⟨r,hr,e⟩ := small_live (n+n) v y l hl live (survives_vec n j w (cap w) (quota j) x) (survives_zero n j w (cap w) (quota j) x) (by omega) t.small
  exact ⟨r,hr,by change State A (j+1) (dig (pack (n+n) v y).2 r);rwa [e]⟩

private lemma walk_bad {A : Finset ℕ} (h : Target A) (caps : SpanCaps)
    {t j : ℕ} {s : ℕ × ℕ} (hj : j+t=90) (c : Carries A j s) : walk t j s = false := by
  induction t generalizing j s with
  | zero =>
    obtain ⟨i,hi,_⟩ := c
    have : s.1 ≠ 0 := by omega
    simp [walk,this]
  | succ t ih =>
    obtain ⟨i,hi,f⟩ := c
    have : s.1 ≠ 0 := by omega
    rw [walk,if_neg (by simpa using this)]
    split
    · rfl
    · rename_i hh
      have hn : s.1 < 2^31 := by simp only [Nat.ble_eq] at hh;omega
      exact ih (by omega) (move h (by omega) hi f caps hn)

private def Closed (j x : ℕ) := ∀ A, Target A → State A j x → SpanCaps →
  (part A 0 8).card = 4 ∨ (part A 0 8).card = 5

private lemma leaf (j x : ℕ) (hj : j ≤ 90) (h : walk (90-j) j (1,x) = true) : Closed j x := by
  intro A a s caps
  have lt : x < B := s.small.trans (by decide)
  have c : Carries A j (1,x) := by
    refine ⟨0,show 0 < 1 by decide,?_⟩
    change State A j (dig x 0)
    rwa [dig_zero,Nat.mod_eq_of_lt lt]
  rw [walk_bad a caps (by omega : j+(90-j)=90) c] at h
  contradiction

private lemma branch (j x : ℕ) (hj : j < 90) (l : Closed (j+1) (no x)) (r : Closed (j+1) (yes j x)) :
    Closed j x := by
  intro A h s caps
  by_cases hit : j+1 ∈ A
  · exact r A h (s.yes hj h.free hit ((present h s hj hit).trans_le (need hj).2.2)) caps
  · exact l A h (s.no hit) caps
private lemma forced (j x : ℕ) (hx : x.testBit 180 = true) (l : Closed (j+1) (no x)) : Closed j x := by
  intro A h s caps
  have miss : j+1 ∉ A := by
    intro ha
    have := s.safe 0 (by decide) ha
    rw [hx] at this
    contradiction
  exact l A h (s.no miss) caps

private lemma central (x : ℕ) (hx : C x = 4 ∨ C x = 5) : Closed 8 x := by
  intro A _ s _
  rwa [← s.count]

private lemma start (A : Finset ℕ) : State A 0 0 := by
  have h : part A 0 0 = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    have := (mem_filter.mp hi).2
    omega
  refine ⟨by decide,?_,?_,?_,?_⟩ <;> simp [h,C,field]

private lemma cap_from_spans (h1 : Span 1 1)
    (h2 : Span 2 2)
    (h3 : Span 3 3)
    (h4 : Span 4 5)
    (h5 : Span 5 6)
    (h6 : Span 6 8)
    (h7 : Span 7 9)
    (h8 : Span 8 10)
    (h9 : Span 9 13)
    (h10 : Span 10 15)
    (h11 : Span 11 17)
    (h12 : Span 12 19)
    (h13 : Span 13 21)
    (h14 : Span 14 23)
    (h15 : Span 15 25)
    (h16 : Span 16 27)
    (h17 : Span 17 28)
    (h18 : Span 18 30)
    (h19 : Span 19 33)
    (h20 : Span 20 34)
    (h21 : Span 21 37)
    (h22 : Span 22 40) : SpanCaps := by
  intro A free j m hw hc
  by_cases h : (part A j m).card = 0
  · rw [h];exact Nat.zero_le _
  by_cases h : (part A j m).card = 1
  · have t := h1 A free j m (le_of_eq h.symm)
    have bound : ∀ w < 45, 1 ≤ w → 1 ≤ cap w := by decide +kernel
    rw [h]
    exact bound _ hw (by omega)
  by_cases h : (part A j m).card = 2
  · have t := h2 A free j m (le_of_eq h.symm)
    have bound : ∀ w < 45, 2 ≤ w → 2 ≤ cap w := by decide +kernel
    rw [h]
    exact bound _ hw (by omega)
  by_cases h : (part A j m).card = 3
  · have t := h3 A free j m (le_of_eq h.symm)
    have bound : ∀ w < 45, 3 ≤ w → 3 ≤ cap w := by decide +kernel
    rw [h]
    exact bound _ hw (by omega)
  by_cases h : (part A j m).card = 4
  · have t := h4 A free j m (le_of_eq h.symm)
    have bound : ∀ w < 45, 5 ≤ w → 4 ≤ cap w := by decide +kernel
    rw [h]
    exact bound _ hw (by omega)
  by_cases h : (part A j m).card = 5
  · have t := h5 A free j m (le_of_eq h.symm)
    have bound : ∀ w < 45, 6 ≤ w → 5 ≤ cap w := by decide +kernel
    rw [h]
    exact bound _ hw (by omega)
  by_cases h : (part A j m).card = 6
  · have t := h6 A free j m (le_of_eq h.symm)
    have bound : ∀ w < 45, 8 ≤ w → 6 ≤ cap w := by decide +kernel
    rw [h]
    exact bound _ hw (by omega)
  by_cases h : (part A j m).card = 7
  · have t := h7 A free j m (le_of_eq h.symm)
    have bound : ∀ w < 45, 9 ≤ w → 7 ≤ cap w := by decide +kernel
    rw [h]
    exact bound _ hw (by omega)
  by_cases h : (part A j m).card = 8
  · have t := h8 A free j m (le_of_eq h.symm)
    have bound : ∀ w < 45, 10 ≤ w → 8 ≤ cap w := by decide +kernel
    rw [h]
    exact bound _ hw (by omega)
  by_cases h : (part A j m).card = 9
  · have t := h9 A free j m (le_of_eq h.symm)
    have bound : ∀ w < 45, 13 ≤ w → 9 ≤ cap w := by decide +kernel
    rw [h]
    exact bound _ hw (by omega)
  by_cases h : (part A j m).card = 10
  · have t := h10 A free j m (le_of_eq h.symm)
    have bound : ∀ w < 45, 15 ≤ w → 10 ≤ cap w := by decide +kernel
    rw [h]
    exact bound _ hw (by omega)
  by_cases h : (part A j m).card = 11
  · have t := h11 A free j m (le_of_eq h.symm)
    have bound : ∀ w < 45, 17 ≤ w → 11 ≤ cap w := by decide +kernel
    rw [h]
    exact bound _ hw (by omega)
  by_cases h : (part A j m).card = 12
  · have t := h12 A free j m (le_of_eq h.symm)
    have bound : ∀ w < 45, 19 ≤ w → 12 ≤ cap w := by decide +kernel
    rw [h]
    exact bound _ hw (by omega)
  by_cases h : (part A j m).card = 13
  · have t := h13 A free j m (le_of_eq h.symm)
    have bound : ∀ w < 45, 21 ≤ w → 13 ≤ cap w := by decide +kernel
    rw [h]
    exact bound _ hw (by omega)
  by_cases h : (part A j m).card = 14
  · have t := h14 A free j m (le_of_eq h.symm)
    have bound : ∀ w < 45, 23 ≤ w → 14 ≤ cap w := by decide +kernel
    rw [h]
    exact bound _ hw (by omega)
  by_cases h : (part A j m).card = 15
  · have t := h15 A free j m (le_of_eq h.symm)
    have bound : ∀ w < 45, 25 ≤ w → 15 ≤ cap w := by decide +kernel
    rw [h]
    exact bound _ hw (by omega)
  by_cases h : (part A j m).card = 16
  · have t := h16 A free j m (le_of_eq h.symm)
    have bound : ∀ w < 45, 27 ≤ w → 16 ≤ cap w := by decide +kernel
    rw [h]
    exact bound _ hw (by omega)
  by_cases h : (part A j m).card = 17
  · have t := h17 A free j m (le_of_eq h.symm)
    have bound : ∀ w < 45, 28 ≤ w → 17 ≤ cap w := by decide +kernel
    rw [h]
    exact bound _ hw (by omega)
  by_cases h : (part A j m).card = 18
  · have t := h18 A free j m (le_of_eq h.symm)
    have bound : ∀ w < 45, 30 ≤ w → 18 ≤ cap w := by decide +kernel
    rw [h]
    exact bound _ hw (by omega)
  by_cases h : (part A j m).card = 19
  · have t := h19 A free j m (le_of_eq h.symm)
    have bound : ∀ w < 45, 33 ≤ w → 19 ≤ cap w := by decide +kernel
    rw [h]
    exact bound _ hw (by omega)
  by_cases h : (part A j m).card = 20
  · have t := h20 A free j m (le_of_eq h.symm)
    have bound : ∀ w < 45, 34 ≤ w → 20 ≤ cap w := by decide +kernel
    rw [h]
    exact bound _ hw (by omega)
  by_cases h : (part A j m).card = 21
  · have t := h21 A free j m (le_of_eq h.symm)
    have bound : ∀ w < 45, 37 ≤ w → 21 ≤ cap w := by decide +kernel
    rw [h]
    exact bound _ hw (by omega)
  by_cases h : (part A j m).card = 22
  · have t := h22 A free j m (le_of_eq h.symm)
    have bound : ∀ w < 45, 40 ≤ w → 22 ≤ cap w := by decide +kernel
    rw [h]
    exact bound _ hw (by omega)
  omega

private lemma oriented (contra : ∀ A, Target A → False)
    {T : Finset ℕ} (free : no_ap4 T) (hl : 21 ≤ (part T 0 45).card)
    (hr : 20 ≤ (part T 45 90).card) : False := by
  obtain ⟨L,hL⟩ := powersetCard_nonempty.mpr hl
  obtain ⟨R,hR⟩ := powersetCard_nonempty.mpr hr
  obtain ⟨subL,nL⟩ := mem_powersetCard.mp hL
  obtain ⟨subR,nR⟩ := mem_powersetCard.mp hR
  have inL : ∀ i ∈ L, 0 < i ∧ i ≤ 45 := fun i hi => (mem_filter.mp (subL hi)).2
  have inR : ∀ i ∈ R, 45 < i ∧ i ≤ 90 := fun i hi => (mem_filter.mp (subR hi)).2
  apply contra (L ∪ R)
  constructor
  · refine no_ap4_subset ?_ free
    intro i hi
    exact (mem_union.mp hi).elim (fun h => (mem_filter.mp (subL h)).1) (fun h => (mem_filter.mp (subR h)).1)
  · have eq : part (L ∪ R) 0 45 = L := by
      ext i
      constructor
      · intro hi
        obtain ⟨ha,_,hh⟩ := mem_filter.mp hi
        exact (mem_union.mp ha).resolve_right fun b => (not_lt.mpr hh) (inR i b).1
      · exact fun h => mem_filter.mpr ⟨mem_union_left _ h,inL _ h⟩
    rwa [eq]
  · have eq : part (L ∪ R) 45 90 = R := by
      ext i
      constructor
      · intro hi
        obtain ⟨ha,hh,_⟩ := mem_filter.mp hi
        exact (mem_union.mp ha).resolve_left fun b => (not_lt.mpr (inL i b).2) hh
      · exact fun h => mem_filter.mpr ⟨mem_union_right _ h,inR _ h⟩
    rwa [eq]

private lemma limits {T : Finset ℕ} (inside : T ⊆ Icc 1 90) (hf : no_ap4 T)
    (contra : ∀ A, Target A → False) :
    let a := (T.filter (fun i => i ≤ 45)).card
    let b := (T.filter (fun i => ¬ i ≤ 45)).card
    21 ≤ max a b → min a b ≤ 19 := by
  have aux : ∀ S : Finset ℕ, S ⊆ Icc 1 90 → no_ap4 S →
      21 ≤ (S.filter (fun i => i ≤ 45)).card →
      20 ≤ (S.filter (fun i => ¬ i ≤ 45)).card → False := by
    intro S sub free hleft hright
    have l : S.filter (fun i => i ≤ 45) ⊆ part S 0 45 := by
      intro i hi
      obtain ⟨h,g⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨h,(mem_Icc.mp (sub h)).1,g⟩
    have r : S.filter (fun i => ¬ i ≤ 45) ⊆ part S 45 90 := by
      intro i hi
      obtain ⟨h,g⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨h,by omega,(mem_Icc.mp (sub h)).2⟩
    exact oriented contra free (hleft.trans (card_le_card l)) (hright.trans (card_le_card r))
  intro a b hx
  by_contra! hmin
  by_cases h : 21 ≤ a
  · exact aux T inside hf h (show 20 ≤ b by omega)
  · obtain ⟨L,R⟩ := rev90_card_filter T inside
    apply aux (rev90 T) (revN_subset inside) (revN_no_ap4 inside hf)
    · rw [L]; exact (show 21 ≤ b by omega)
    · rw [R]; exact (show 20 ≤ a by omega)


set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private lemma root : Closed 0 0 :=
  (branch 0 0x0 (by decide)
    (branch 1 0x0 (by decide)
    (branch 2 0x0 (by decide)
    (branch 3 0x0 (by decide)
    (branch 4 0x0 (by decide)
    (branch 5 0x0 (by decide)
    (branch 6 0x0 (by decide)
    (branch 7 0x0 (by decide)
    (leaf 8 0x0 (by decide) (by decide +kernel))
    (leaf 8 0x1000000000100000000000000000000000400000000000000000000 (by decide) (by decide +kernel)))
    (branch 7 0x1000000000000000000000800000000000800000000000000000000 (by decide)
    (leaf 8 0x1000000000000000000000800000000000800000000000000000000 (by decide) (by decide +kernel))
    (leaf 8 0x2000000000100000000000800000000000c00000000000000000000 (by decide) (by decide +kernel))))
    (branch 6 0x1000000000200000000000000000000001000000000000000000000 (by decide)
    (branch 7 0x1000000000200000000000000000000001000000000000000000000 (by decide)
    (leaf 8 0x1000000000200000000000000000000001000000000000000000000 (by decide) (by decide +kernel))
    (branch 8 0x2000000000300000000000000000000001400000000000000000000 (by decide)
    (leaf 9 0x2000000000300000000000000000000001400000000000000000000 (by decide) (by decide +kernel))
    (leaf 9 0x3000000000300000000000400000000001600000000000000000000 (by decide) (by decide +kernel))))
    (branch 7 0x2000000000200000000000800000000001800000000000000000000 (by decide)
    (branch 8 0x2000000000200000000000800000000001800000000000000000000 (by decide)
    (leaf 9 0x2000000000200000000000800000000001800000000000000000000 (by decide) (by decide +kernel))
    (branch 9 0x3000000000200000000000c00000000001a00000000000000000000 (by decide)
    (leaf 10 0x3000000000200000000000c00000000001a00000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x4000000000280000000000c00000000001b00000000000000000000 (by decide) (by decide +kernel))))
    (forced 8 0x3000000001300000000000800000000001c00000000000000000000 (by decide)
    (branch 9 0x3000000000300000000000800000000001c00000000000000000000 (by decide)
    (leaf 10 0x3000000000300000000000800000000001c00000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x4000000002380000000000800000000001d00000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 5 0x1000000000000000000001000000000002000000000000000000000 (by decide)
    (branch 6 0x1000000000000000000001000000000002000000000000000000000 (by decide)
    (branch 7 0x1000000000000000000001000000000002000000000000000000000 (by decide)
    (leaf 8 0x1000000000000000000001000000000002000000000000000000000 (by decide) (by decide +kernel))
    (branch 8 0x2000000000100000000001000000000002400000000000000000000 (by decide)
    (leaf 9 0x2000000000100000000001000000000002400000000000000000000 (by decide) (by decide +kernel))
    (leaf 9 0x3000000000100000000001400000000002600000000000000000000 (by decide) (by decide +kernel))))
    (branch 7 0x2000000000000000000001800000000002800000000000000000000 (by decide)
    (branch 8 0x2000000000000000000001800000000002800000000000000000000 (by decide)
    (leaf 9 0x2000000000000000000001800000000002800000000000000000000 (by decide) (by decide +kernel))
    (leaf 9 0x3000000002000000000001c00000000002a00000000000000000000 (by decide) (by decide +kernel)))
    (branch 8 0x3000000000100000000001800000000002c00000000000000000000 (by decide)
    (branch 9 0x3000000000100000000001800000000002c00000000000000000000 (by decide)
    (leaf 10 0x3000000000100000000001800000000002c00000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x4000000000180000000001800000000002d00000000000000000000 (by decide)
    (leaf 11 0x4000000000180000000001800000000002d00000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000004180000000001a00000000002d80000000000000000000 (by decide) (by decide +kernel))))
    (leaf 9 0x4000000003100000000001c00000000002e00000000000000000000 (by decide) (by decide +kernel)))))
    (branch 6 0x2000000000200000000001000000000003000000000000000000000 (by decide)
    (branch 7 0x2000000000200000000001000000000003000000000000000000000 (by decide)
    (branch 8 0x2000000000200000000001000000000003000000000000000000000 (by decide)
    (leaf 9 0x2000000000200000000001000000000003000000000000000000000 (by decide) (by decide +kernel))
    (branch 9 0x3000000000200000000001400000000003200000000000000000000 (by decide)
    (leaf 10 0x3000000000200000000001400000000003200000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x4000000000280000000001400000000003300000000000000000000 (by decide) (by decide +kernel))))
    (branch 8 0x3000000000300000000001000000000003400000000000000000000 (by decide)
    (branch 9 0x3000000000300000000001000000000003400000000000000000000 (by decide)
    (leaf 10 0x3000000000300000000001000000000003400000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x4000000002380000000001000000000003500000000000000000000 (by decide) (by decide +kernel)))
    (branch 9 0x4000000000300000000001400000000003600000000000000000000 (by decide)
    (branch 10 0x4000000000300000000001400000000003600000000000000000000 (by decide)
    (leaf 11 0x4000000000300000000001400000000003600000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000004300000000001600000000003680000000000000000000 (by decide) (by decide +kernel)))
    (forced 10 0x5000000003380000000001400000000003700000000000000000000 (by decide)
    (forced 11 0x5000000001380000000001400000000003700000000000000000000 (by decide)
    (branch 12 0x5000000000380000000001400000000003700000000000000000000 (by decide)
    (leaf 13 0x5000000000380000000001400000000003700000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x6000000008380000000001500000000003720000000000000000000 (by decide) (by decide +kernel))))))))
    (forced 7 0x3000000001200000000001800000000003800000000000000000000 (by decide)
    (branch 8 0x3000000000200000000001800000000003800000000000000000000 (by decide)
    (branch 9 0x3000000000200000000001800000000003800000000000000000000 (by decide)
    (leaf 10 0x3000000000200000000001800000000003800000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x4000000000280000000001800000000003900000000000000000000 (by decide)
    (leaf 11 0x4000000000280000000001800000000003900000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x5000000000280000000001a00000000003980000000000000000000 (by decide)
    (leaf 12 0x5000000000280000000001a00000000003980000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x60000000012c0000000001a000000000039c0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 9 0x4000000002200000000001c00000000003a00000000000000000000 (by decide)
    (leaf 10 0x4000000001200000000001c00000000003a00000000000000000000 (by decide) (by decide +kernel))
    (forced 10 0x5000000001280000000001c00000000003b00000000000000000000 (by decide)
    (branch 11 0x5000000000280000000001c00000000003b00000000000000000000 (by decide)
    (leaf 12 0x5000000000280000000001c00000000003b00000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x60000000042c0000000001c00000000003b40000000000000000000 (by decide)
    (leaf 13 0x60000000022c0000000001c00000000003b40000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x700000000e2c0000000001d00000000003b60000000000000000000 (by decide) (by decide +kernel)))))))))))
    (branch 4 0x1000000000400000000000000000000004000000000000000000000 (by decide)
    (branch 5 0x1000000000400000000000000000000004000000000000000000000 (by decide)
    (branch 6 0x1000000000400000000000000000000004000000000000000000000 (by decide)
    (branch 7 0x1000000000400000000000000000000004000000000000000000000 (by decide)
    (leaf 8 0x1000000000400000000000000000000004000000000000000000000 (by decide) (by decide +kernel))
    (branch 8 0x2000000000500000000000000000000004400000000000000000000 (by decide)
    (leaf 9 0x2000000000500000000000000000000004400000000000000000000 (by decide) (by decide +kernel))
    (leaf 9 0x3000000000500000000000400000000004600000000000000000000 (by decide) (by decide +kernel))))
    (branch 7 0x2000000000400000000000800000000004800000000000000000000 (by decide)
    (branch 8 0x2000000000400000000000800000000004800000000000000000000 (by decide)
    (leaf 9 0x2000000000400000000000800000000004800000000000000000000 (by decide) (by decide +kernel))
    (branch 9 0x3000000000400000000000c00000000004a00000000000000000000 (by decide)
    (leaf 10 0x3000000000400000000000c00000000004a00000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x4000000004480000000000c00000000004b00000000000000000000 (by decide) (by decide +kernel))))
    (branch 8 0x3000000000500000000000800000000004c00000000000000000000 (by decide)
    (branch 9 0x3000000000500000000000800000000004c00000000000000000000 (by decide)
    (leaf 10 0x3000000000500000000000800000000004c00000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x4000000004580000000000800000000004d00000000000000000000 (by decide) (by decide +kernel)))
    (forced 9 0x4000000001500000000000c00000000004e00000000000000000000 (by decide)
    (branch 10 0x4000000000500000000000c00000000004e00000000000000000000 (by decide)
    (leaf 11 0x4000000000500000000000c00000000004e00000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000002500000000000e00000000004e80000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 6 0x2000000000600000000000000000000005000000000000000000000 (by decide)
    (branch 7 0x2000000000600000000000000000000005000000000000000000000 (by decide)
    (branch 8 0x2000000000600000000000000000000005000000000000000000000 (by decide)
    (leaf 9 0x2000000000600000000000000000000005000000000000000000000 (by decide) (by decide +kernel))
    (branch 9 0x3000000000600000000000400000000005200000000000000000000 (by decide)
    (leaf 10 0x3000000000600000000000400000000005200000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x4000000000680000000000400000000005300000000000000000000 (by decide)
    (leaf 11 0x4000000000680000000000400000000005300000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000001680000000000600000000005380000000000000000000 (by decide) (by decide +kernel)))))
    (branch 8 0x3000000002700000000000000000000005400000000000000000000 (by decide)
    (leaf 9 0x3000000001700000000000000000000005400000000000000000000 (by decide) (by decide +kernel))
    (forced 9 0x4000000001700000000000400000000005600000000000000000000 (by decide)
    (branch 10 0x4000000000700000000000400000000005600000000000000000000 (by decide)
    (leaf 11 0x4000000000700000000000400000000005600000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x5000000000700000000000600000000005680000000000000000000 (by decide)
    (leaf 12 0x5000000000700000000000600000000005680000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x600000000c7400000000006000000000056c0000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 7 0x3000000000600000000000800000000005800000000000000000000 (by decide)
    (branch 8 0x3000000000600000000000800000000005800000000000000000000 (by decide)
    (branch 9 0x3000000000600000000000800000000005800000000000000000000 (by decide)
    (leaf 10 0x3000000000600000000000800000000005800000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x4000000004680000000000800000000005900000000000000000000 (by decide)
    (leaf 11 0x4000000002680000000000800000000005900000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000002680000000000a00000000005980000000000000000000 (by decide) (by decide +kernel))))
    (branch 9 0x4000000000600000000000c00000000005a00000000000000000000 (by decide)
    (branch 10 0x4000000000600000000000c00000000005a00000000000000000000 (by decide)
    (branch 11 0x4000000000600000000000c00000000005a00000000000000000000 (by decide)
    (leaf 12 0x4000000000600000000000c00000000005a00000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x5000000004640000000000c00000000005a40000000000000000000 (by decide) (by decide +kernel)))
    (leaf 11 0x5000000002600000000000e00000000005a80000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x5000000004680000000000c00000000005b00000000000000000000 (by decide)
    (leaf 11 0x5000000002680000000000c00000000005b00000000000000000000 (by decide) (by decide +kernel))
    (forced 11 0x6000000003680000000000e00000000005b80000000000000000000 (by decide)
    (forced 12 0x6000000001680000000000e00000000005b80000000000000000000 (by decide)
    (branch 13 0x6000000000680000000000e00000000005b80000000000000000000 (by decide)
    (leaf 14 0x6000000000680000000000e00000000005b80000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x70000000186a0000000000e00000000005b90000000000000000000 (by decide) (by decide +kernel))))))))
    (central 0x4000000003700000000000800000000005c00000000000000000000 (by decide)))))
    (branch 5 0x2000000000400000000001000000000006000000000000000000000 (by decide)
    (branch 6 0x2000000000400000000001000000000006000000000000000000000 (by decide)
    (branch 7 0x2000000000400000000001000000000006000000000000000000000 (by decide)
    (branch 8 0x2000000000400000000001000000000006000000000000000000000 (by decide)
    (leaf 9 0x2000000000400000000001000000000006000000000000000000000 (by decide) (by decide +kernel))
    (branch 9 0x3000000000400000000001400000000006200000000000000000000 (by decide)
    (leaf 10 0x3000000000400000000001400000000006200000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x4000000000480000000001400000000006300000000000000000000 (by decide)
    (leaf 11 0x4000000000480000000001400000000006300000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000001480000000001600000000006380000000000000000000 (by decide) (by decide +kernel)))))
    (branch 8 0x3000000000500000000001000000000006400000000000000000000 (by decide)
    (branch 9 0x3000000000500000000001000000000006400000000000000000000 (by decide)
    (leaf 10 0x3000000000500000000001000000000006400000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x4000000000580000000001000000000006500000000000000000000 (by decide)
    (leaf 11 0x4000000000580000000001000000000006500000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000004580000000001200000000006580000000000000000000 (by decide) (by decide +kernel))))
    (branch 9 0x4000000000500000000001400000000006600000000000000000000 (by decide)
    (branch 10 0x4000000000500000000001400000000006600000000000000000000 (by decide)
    (leaf 11 0x4000000000500000000001400000000006600000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000004500000000001600000000006680000000000000000000 (by decide) (by decide +kernel)))
    (forced 10 0x5000000001580000000001400000000006700000000000000000000 (by decide)
    (branch 11 0x5000000000580000000001400000000006700000000000000000000 (by decide)
    (leaf 12 0x5000000000580000000001400000000006700000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x600000000a5c0000000001400000000006740000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 7 0x3000000000400000000001800000000006800000000000000000000 (by decide)
    (branch 8 0x3000000000400000000001800000000006800000000000000000000 (by decide)
    (branch 9 0x3000000000400000000001800000000006800000000000000000000 (by decide)
    (branch 10 0x3000000000400000000001800000000006800000000000000000000 (by decide)
    (leaf 11 0x3000000000400000000001800000000006800000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x4000000000400000000001a00000000006880000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x4000000004480000000001800000000006900000000000000000000 (by decide)
    (leaf 11 0x4000000002480000000001800000000006900000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000002480000000001a00000000006980000000000000000000 (by decide) (by decide +kernel))))
    (branch 9 0x4000000002400000000001c00000000006a00000000000000000000 (by decide)
    (forced 10 0x4000000001400000000001c00000000006a00000000000000000000 (by decide)
    (branch 11 0x4000000000400000000001c00000000006a00000000000000000000 (by decide)
    (leaf 12 0x4000000000400000000001c00000000006a00000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x5000000000440000000001c00000000006a40000000000000000000 (by decide) (by decide +kernel))))
    (forced 10 0x5000000005480000000001c00000000006b00000000000000000000 (by decide)
    (branch 11 0x5000000002480000000001c00000000006b00000000000000000000 (by decide)
    (leaf 12 0x5000000001480000000001c00000000006b00000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x60000000014c0000000001c00000000006b40000000000000000000 (by decide) (by decide +kernel))))))
    (central 0x4000000000500000000001800000000006c00000000000000000000 (by decide))))
    (forced 6 0x3000000001600000000001000000000007000000000000000000000 (by decide)
    (branch 7 0x3000000000600000000001000000000007000000000000000000000 (by decide)
    (branch 8 0x3000000000600000000001000000000007000000000000000000000 (by decide)
    (branch 9 0x3000000000600000000001000000000007000000000000000000000 (by decide)
    (branch 10 0x3000000000600000000001000000000007000000000000000000000 (by decide)
    (leaf 11 0x3000000000600000000001000000000007000000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x4000000000600000000001200000000007080000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x4000000000680000000001000000000007100000000000000000000 (by decide)
    (leaf 11 0x4000000000680000000001000000000007100000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x5000000000680000000001200000000007180000000000000000000 (by decide)
    (leaf 12 0x5000000000680000000001200000000007180000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x60000000016c00000000012000000000071c0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 9 0x4000000000600000000001400000000007200000000000000000000 (by decide)
    (branch 10 0x4000000000600000000001400000000007200000000000000000000 (by decide)
    (leaf 11 0x4000000000600000000001400000000007200000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x5000000000600000000001600000000007280000000000000000000 (by decide)
    (leaf 12 0x5000000000600000000001600000000007280000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x60000000046400000000016000000000072c0000000000000000000 (by decide) (by decide +kernel))))
    (branch 10 0x5000000000680000000001400000000007300000000000000000000 (by decide)
    (branch 11 0x5000000000680000000001400000000007300000000000000000000 (by decide)
    (leaf 12 0x5000000000680000000001400000000007300000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x60000000046c0000000001400000000007340000000000000000000 (by decide)
    (leaf 13 0x60000000026c0000000001400000000007340000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x700000000a6c0000000001500000000007360000000000000000000 (by decide) (by decide +kernel))))
    (forced 11 0x6000000001680000000001600000000007380000000000000000000 (by decide)
    (branch 12 0x6000000000680000000001600000000007380000000000000000000 (by decide)
    (leaf 13 0x6000000000680000000001600000000007380000000000000000000 (by decide) (by decide +kernel))
    (branch 13 0x700000000a6800000000017000000000073a0000000000000000000 (by decide)
    (leaf 14 0x70000000056800000000017000000000073a0000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x800000001d6a00000000017000000000073b0000000000000000000 (by decide) (by decide +kernel))))))))
    (central 0x4000000002700000000001000000000007400000000000000000000 (by decide)))))))
    (branch 3 0x1000000000000000000002000000000008000000000000000000000 (by decide)
    (branch 4 0x1000000000000000000002000000000008000000000000000000000 (by decide)
    (branch 5 0x1000000000000000000002000000000008000000000000000000000 (by decide)
    (branch 6 0x1000000000000000000002000000000008000000000000000000000 (by decide)
    (branch 7 0x1000000000000000000002000000000008000000000000000000000 (by decide)
    (leaf 8 0x1000000000000000000002000000000008000000000000000000000 (by decide) (by decide +kernel))
    (branch 8 0x2000000000100000000002000000000008400000000000000000000 (by decide)
    (leaf 9 0x2000000000100000000002000000000008400000000000000000000 (by decide) (by decide +kernel))
    (branch 9 0x3000000000100000000002400000000008600000000000000000000 (by decide)
    (leaf 10 0x3000000000100000000002400000000008600000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x4000000001180000000002400000000008700000000000000000000 (by decide) (by decide +kernel)))))
    (branch 7 0x2000000000000000000002800000000008800000000000000000000 (by decide)
    (branch 8 0x2000000000000000000002800000000008800000000000000000000 (by decide)
    (leaf 9 0x2000000000000000000002800000000008800000000000000000000 (by decide) (by decide +kernel))
    (branch 9 0x3000000000000000000002c00000000008a00000000000000000000 (by decide)
    (leaf 10 0x3000000000000000000002c00000000008a00000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x4000000000080000000002c00000000008b00000000000000000000 (by decide) (by decide +kernel))))
    (branch 8 0x3000000000100000000002800000000008c00000000000000000000 (by decide)
    (branch 9 0x3000000000100000000002800000000008c00000000000000000000 (by decide)
    (leaf 10 0x3000000000100000000002800000000008c00000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x4000000000180000000002800000000008d00000000000000000000 (by decide) (by decide +kernel)))
    (forced 9 0x4000000001100000000002c00000000008e00000000000000000000 (by decide)
    (branch 10 0x4000000000100000000002c00000000008e00000000000000000000 (by decide)
    (leaf 11 0x4000000000100000000002c00000000008e00000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x500000000a100000000002e00000000008e80000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 6 0x2000000000200000000002000000000009000000000000000000000 (by decide)
    (branch 7 0x2000000000200000000002000000000009000000000000000000000 (by decide)
    (branch 8 0x2000000000200000000002000000000009000000000000000000000 (by decide)
    (leaf 9 0x2000000000200000000002000000000009000000000000000000000 (by decide) (by decide +kernel))
    (branch 9 0x3000000004200000000002400000000009200000000000000000000 (by decide)
    (leaf 10 0x3000000002200000000002400000000009200000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x4000000002280000000002400000000009300000000000000000000 (by decide) (by decide +kernel))))
    (branch 8 0x3000000000300000000002000000000009400000000000000000000 (by decide)
    (branch 9 0x3000000000300000000002000000000009400000000000000000000 (by decide)
    (leaf 10 0x3000000000300000000002000000000009400000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x4000000002380000000002000000000009500000000000000000000 (by decide) (by decide +kernel)))
    (branch 9 0x4000000004300000000002400000000009600000000000000000000 (by decide)
    (leaf 10 0x4000000002300000000002400000000009600000000000000000000 (by decide) (by decide +kernel))
    (forced 10 0x5000000003380000000002400000000009700000000000000000000 (by decide)
    (forced 11 0x5000000001380000000002400000000009700000000000000000000 (by decide)
    (branch 12 0x5000000000380000000002400000000009700000000000000000000 (by decide)
    (leaf 13 0x5000000000380000000002400000000009700000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x6000000010380000000002500000000009720000000000000000000 (by decide) (by decide +kernel))))))))
    (branch 7 0x3000000000200000000002800000000009800000000000000000000 (by decide)
    (branch 8 0x3000000000200000000002800000000009800000000000000000000 (by decide)
    (branch 9 0x3000000000200000000002800000000009800000000000000000000 (by decide)
    (leaf 10 0x3000000000200000000002800000000009800000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x4000000000280000000002800000000009900000000000000000000 (by decide)
    (leaf 11 0x4000000000280000000002800000000009900000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000008280000000002a00000000009980000000000000000000 (by decide) (by decide +kernel))))
    (branch 9 0x4000000004200000000002c00000000009a00000000000000000000 (by decide)
    (leaf 10 0x4000000002200000000002c00000000009a00000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x5000000002280000000002c00000000009b00000000000000000000 (by decide)
    (forced 11 0x5000000001280000000002c00000000009b00000000000000000000 (by decide)
    (branch 12 0x5000000000280000000002c00000000009b00000000000000000000 (by decide)
    (leaf 13 0x5000000000280000000002c00000000009b00000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x6000000004280000000002d00000000009b20000000000000000000 (by decide) (by decide +kernel))))
    (leaf 11 0x600000000b280000000002e00000000009b80000000000000000000 (by decide) (by decide +kernel)))))
    (central 0x4000000001300000000002800000000009c00000000000000000000 (by decide)))))
    (branch 5 0x200000000000000000000300000000000a000000000000000000000 (by decide)
    (branch 6 0x200000000000000000000300000000000a000000000000000000000 (by decide)
    (branch 7 0x200000000000000000000300000000000a000000000000000000000 (by decide)
    (branch 8 0x200000000000000000000300000000000a000000000000000000000 (by decide)
    (leaf 9 0x200000000000000000000300000000000a000000000000000000000 (by decide) (by decide +kernel))
    (branch 9 0x300000000000000000000340000000000a200000000000000000000 (by decide)
    (leaf 10 0x300000000000000000000340000000000a200000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x400000000008000000000340000000000a300000000000000000000 (by decide)
    (leaf 11 0x400000000008000000000340000000000a300000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x500000000108000000000360000000000a380000000000000000000 (by decide) (by decide +kernel)))))
    (branch 8 0x300000000010000000000300000000000a400000000000000000000 (by decide)
    (branch 9 0x300000000010000000000300000000000a400000000000000000000 (by decide)
    (leaf 10 0x300000000010000000000300000000000a400000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x400000000018000000000300000000000a500000000000000000000 (by decide)
    (leaf 11 0x400000000018000000000300000000000a500000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x500000000418000000000320000000000a580000000000000000000 (by decide) (by decide +kernel))))
    (branch 9 0x400000000010000000000340000000000a600000000000000000000 (by decide)
    (branch 10 0x400000000010000000000340000000000a600000000000000000000 (by decide)
    (leaf 11 0x400000000010000000000340000000000a600000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x500000000410000000000360000000000a680000000000000000000 (by decide) (by decide +kernel)))
    (forced 10 0x500000000118000000000340000000000a700000000000000000000 (by decide)
    (branch 11 0x500000000018000000000340000000000a700000000000000000000 (by decide)
    (leaf 12 0x500000000018000000000340000000000a700000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x60000000021c000000000340000000000a740000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 7 0x300000000200000000000380000000000a800000000000000000000 (by decide)
    (forced 8 0x300000000100000000000380000000000a800000000000000000000 (by decide)
    (branch 9 0x300000000000000000000380000000000a800000000000000000000 (by decide)
    (leaf 10 0x300000000000000000000380000000000a800000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x400000000008000000000380000000000a900000000000000000000 (by decide)
    (leaf 11 0x400000000008000000000380000000000a900000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000008080000000003a0000000000a980000000000000000000 (by decide) (by decide +kernel)))))
    (central 0x400000000110000000000380000000000ac00000000000000000000 (by decide))))
    (branch 6 0x300000000020000000000300000000000b000000000000000000000 (by decide)
    (branch 7 0x300000000020000000000300000000000b000000000000000000000 (by decide)
    (branch 8 0x300000000020000000000300000000000b000000000000000000000 (by decide)
    (branch 9 0x300000000020000000000300000000000b000000000000000000000 (by decide)
    (branch 10 0x300000000020000000000300000000000b000000000000000000000 (by decide)
    (leaf 11 0x300000000020000000000300000000000b000000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x400000000020000000000320000000000b080000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x400000000028000000000300000000000b100000000000000000000 (by decide)
    (leaf 11 0x400000000028000000000300000000000b100000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x500000000028000000000320000000000b180000000000000000000 (by decide)
    (leaf 12 0x500000000028000000000320000000000b180000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x60000000012c000000000320000000000b1c0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 9 0x400000000420000000000340000000000b200000000000000000000 (by decide)
    (branch 10 0x400000000220000000000340000000000b200000000000000000000 (by decide)
    (leaf 11 0x400000000120000000000340000000000b200000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x500000000120000000000360000000000b280000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x500000000228000000000340000000000b300000000000000000000 (by decide)
    (leaf 11 0x500000000128000000000340000000000b300000000000000000000 (by decide) (by decide +kernel))
    (forced 11 0x600000000128000000000360000000000b380000000000000000000 (by decide)
    (branch 12 0x600000000028000000000360000000000b380000000000000000000 (by decide)
    (branch 13 0x600000000028000000000360000000000b380000000000000000000 (by decide)
    (leaf 14 0x600000000028000000000360000000000b380000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x70000000082a000000000360000000000b390000000000000000000 (by decide) (by decide +kernel)))
    (branch 13 0x700000000a28000000000370000000000b3a0000000000000000000 (by decide)
    (leaf 14 0x700000000528000000000370000000000b3a0000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x800000000d2a000000000370000000000b3b0000000000000000000 (by decide) (by decide +kernel))))))))
    (central 0x400000000030000000000300000000000b400000000000000000000 (by decide)))
    (forced 7 0x400000000320000000000380000000000b800000000000000000000 (by decide)
    (central 0x400000000120000000000380000000000b800000000000000000000 (by decide))))))
    (branch 4 0x200000000040000000000200000000000c000000000000000000000 (by decide)
    (branch 5 0x200000000040000000000200000000000c000000000000000000000 (by decide)
    (branch 6 0x200000000040000000000200000000000c000000000000000000000 (by decide)
    (branch 7 0x200000000040000000000200000000000c000000000000000000000 (by decide)
    (branch 8 0x200000000040000000000200000000000c000000000000000000000 (by decide)
    (leaf 9 0x200000000040000000000200000000000c000000000000000000000 (by decide) (by decide +kernel))
    (branch 9 0x300000000040000000000240000000000c200000000000000000000 (by decide)
    (leaf 10 0x300000000040000000000240000000000c200000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x400000000048000000000240000000000c300000000000000000000 (by decide)
    (leaf 11 0x400000000048000000000240000000000c300000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x500000000148000000000260000000000c380000000000000000000 (by decide) (by decide +kernel)))))
    (branch 8 0x300000000050000000000200000000000c400000000000000000000 (by decide)
    (branch 9 0x300000000050000000000200000000000c400000000000000000000 (by decide)
    (leaf 10 0x300000000050000000000200000000000c400000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x400000000058000000000200000000000c500000000000000000000 (by decide)
    (leaf 11 0x400000000058000000000200000000000c500000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x500000000058000000000220000000000c580000000000000000000 (by decide) (by decide +kernel))))
    (branch 9 0x400000000050000000000240000000000c600000000000000000000 (by decide)
    (branch 10 0x400000000050000000000240000000000c600000000000000000000 (by decide)
    (leaf 11 0x400000000050000000000240000000000c600000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x500000000050000000000260000000000c680000000000000000000 (by decide)
    (leaf 12 0x500000000050000000000260000000000c680000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x600000000854000000000260000000000c6c0000000000000000000 (by decide) (by decide +kernel))))
    (forced 10 0x500000000158000000000240000000000c700000000000000000000 (by decide)
    (branch 11 0x500000000058000000000240000000000c700000000000000000000 (by decide)
    (leaf 12 0x500000000058000000000240000000000c700000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x600000000a5c000000000240000000000c740000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 7 0x300000000040000000000280000000000c800000000000000000000 (by decide)
    (branch 8 0x300000000040000000000280000000000c800000000000000000000 (by decide)
    (branch 9 0x300000000040000000000280000000000c800000000000000000000 (by decide)
    (branch 10 0x300000000040000000000280000000000c800000000000000000000 (by decide)
    (leaf 11 0x300000000040000000000280000000000c800000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x4000000008400000000002a0000000000c880000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x400000000448000000000280000000000c900000000000000000000 (by decide)
    (leaf 11 0x400000000248000000000280000000000c900000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x500000000a480000000002a0000000000c980000000000000000000 (by decide) (by decide +kernel))))
    (branch 9 0x4000000000400000000002c0000000000ca00000000000000000000 (by decide)
    (branch 10 0x4000000000400000000002c0000000000ca00000000000000000000 (by decide)
    (branch 11 0x4000000000400000000002c0000000000ca00000000000000000000 (by decide)
    (leaf 12 0x4000000000400000000002c0000000000ca00000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x5000000000440000000002c0000000000ca40000000000000000000 (by decide) (by decide +kernel)))
    (leaf 11 0x500000000a400000000002e0000000000ca80000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x5000000004480000000002c0000000000cb00000000000000000000 (by decide)
    (branch 11 0x5000000002480000000002c0000000000cb00000000000000000000 (by decide)
    (leaf 12 0x5000000001480000000002c0000000000cb00000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x60000000014c0000000002c0000000000cb40000000000000000000 (by decide) (by decide +kernel)))
    (leaf 11 0x600000000b480000000002e0000000000cb80000000000000000000 (by decide) (by decide +kernel)))))
    (central 0x400000000050000000000280000000000cc00000000000000000000 (by decide))))
    (branch 6 0x300000000060000000000200000000000d000000000000000000000 (by decide)
    (branch 7 0x300000000060000000000200000000000d000000000000000000000 (by decide)
    (branch 8 0x300000000060000000000200000000000d000000000000000000000 (by decide)
    (branch 9 0x300000000060000000000200000000000d000000000000000000000 (by decide)
    (branch 10 0x300000000060000000000200000000000d000000000000000000000 (by decide)
    (leaf 11 0x300000000060000000000200000000000d000000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x400000000060000000000220000000000d080000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x400000000068000000000200000000000d100000000000000000000 (by decide)
    (branch 11 0x400000000068000000000200000000000d100000000000000000000 (by decide)
    (leaf 12 0x400000000068000000000200000000000d100000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x50000000006c000000000200000000000d140000000000000000000 (by decide) (by decide +kernel)))
    (branch 11 0x500000000068000000000220000000000d180000000000000000000 (by decide)
    (leaf 12 0x500000000068000000000220000000000d180000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x60000000016c000000000220000000000d1c0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 9 0x400000000460000000000240000000000d200000000000000000000 (by decide)
    (branch 10 0x400000000260000000000240000000000d200000000000000000000 (by decide)
    (leaf 11 0x400000000160000000000240000000000d200000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x500000000160000000000260000000000d280000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x500000000268000000000240000000000d300000000000000000000 (by decide)
    (forced 11 0x500000000168000000000240000000000d300000000000000000000 (by decide)
    (branch 12 0x500000000068000000000240000000000d300000000000000000000 (by decide)
    (leaf 13 0x500000000068000000000240000000000d300000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x600000000068000000000250000000000d320000000000000000000 (by decide) (by decide +kernel))))
    (forced 11 0x600000000168000000000260000000000d380000000000000000000 (by decide)
    (branch 12 0x600000000068000000000260000000000d380000000000000000000 (by decide)
    (branch 13 0x600000000068000000000260000000000d380000000000000000000 (by decide)
    (leaf 14 0x600000000068000000000260000000000d380000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x70000000186a000000000260000000000d390000000000000000000 (by decide) (by decide +kernel)))
    (branch 13 0x700000000268000000000270000000000d3a0000000000000000000 (by decide)
    (leaf 14 0x700000000168000000000270000000000d3a0000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x80000000196a000000000270000000000d3b0000000000000000000 (by decide) (by decide +kernel))))))))
    (central 0x400000000270000000000200000000000d400000000000000000000 (by decide)))
    (branch 7 0x400000000060000000000280000000000d800000000000000000000 (by decide)
    (central 0x400000000060000000000280000000000d800000000000000000000 (by decide))
    (central 0x500000000370000000000280000000000dc00000000000000000000 (by decide)))))
    (forced 5 0x300000000140000000000300000000000e000000000000000000000 (by decide)
    (branch 6 0x300000000040000000000300000000000e000000000000000000000 (by decide)
    (branch 7 0x300000000040000000000300000000000e000000000000000000000 (by decide)
    (branch 8 0x300000000040000000000300000000000e000000000000000000000 (by decide)
    (branch 9 0x300000000040000000000300000000000e000000000000000000000 (by decide)
    (branch 10 0x300000000040000000000300000000000e000000000000000000000 (by decide)
    (leaf 11 0x300000000040000000000300000000000e000000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x400000000040000000000320000000000e080000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x400000000048000000000300000000000e100000000000000000000 (by decide)
    (branch 11 0x400000000048000000000300000000000e100000000000000000000 (by decide)
    (leaf 12 0x400000000048000000000300000000000e100000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x50000000004c000000000300000000000e140000000000000000000 (by decide) (by decide +kernel)))
    (branch 11 0x500000000048000000000320000000000e180000000000000000000 (by decide)
    (leaf 12 0x500000000048000000000320000000000e180000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x60000000014c000000000320000000000e1c0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 9 0x400000000040000000000340000000000e200000000000000000000 (by decide)
    (branch 10 0x400000000040000000000340000000000e200000000000000000000 (by decide)
    (branch 11 0x400000000040000000000340000000000e200000000000000000000 (by decide)
    (leaf 12 0x400000000040000000000340000000000e200000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x500000000044000000000340000000000e240000000000000000000 (by decide) (by decide +kernel)))
    (branch 11 0x500000000040000000000360000000000e280000000000000000000 (by decide)
    (leaf 12 0x500000000040000000000360000000000e280000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x600000000044000000000360000000000e2c0000000000000000000 (by decide)
    (leaf 13 0x600000000044000000000360000000000e2c0000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x700000000b44000000000370000000000e2e0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 10 0x500000000048000000000340000000000e300000000000000000000 (by decide)
    (branch 11 0x500000000048000000000340000000000e300000000000000000000 (by decide)
    (leaf 12 0x500000000048000000000340000000000e300000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x60000000004c000000000340000000000e340000000000000000000 (by decide)
    (leaf 13 0x60000000004c000000000340000000000e340000000000000000000 (by decide) (by decide +kernel))
    (branch 13 0x70000000084c000000000350000000000e360000000000000000000 (by decide)
    (leaf 14 0x70000000044c000000000350000000000e360000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x80000000174e000000000350000000000e370000000000000000000 (by decide) (by decide +kernel)))))
    (forced 11 0x600000000148000000000360000000000e380000000000000000000 (by decide)
    (branch 12 0x600000000048000000000360000000000e380000000000000000000 (by decide)
    (leaf 13 0x600000000048000000000360000000000e380000000000000000000 (by decide) (by decide +kernel))
    (branch 13 0x700000000a48000000000370000000000e3a0000000000000000000 (by decide)
    (leaf 14 0x700000000548000000000370000000000e3a0000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x80000000154a000000000370000000000e3b0000000000000000000 (by decide) (by decide +kernel))))))))
    (central 0x400000000050000000000300000000000e400000000000000000000 (by decide)))
    (branch 7 0x400000000240000000000380000000000e800000000000000000000 (by decide)
    (central 0x400000000140000000000380000000000e800000000000000000000 (by decide))
    (central 0x500000000150000000000380000000000ec00000000000000000000 (by decide))))))))
    (branch 2 0x1000000000800000000000000000000010000000000000000000000 (by decide)
    (branch 3 0x1000000000800000000000000000000010000000000000000000000 (by decide)
    (branch 4 0x1000000000800000000000000000000010000000000000000000000 (by decide)
    (branch 5 0x1000000000800000000000000000000010000000000000000000000 (by decide)
    (branch 6 0x1000000000800000000000000000000010000000000000000000000 (by decide)
    (branch 7 0x1000000000800000000000000000000010000000000000000000000 (by decide)
    (leaf 8 0x1000000000800000000000000000000010000000000000000000000 (by decide) (by decide +kernel))
    (branch 8 0x2000000000900000000000000000000010400000000000000000000 (by decide)
    (leaf 9 0x2000000000900000000000000000000010400000000000000000000 (by decide) (by decide +kernel))
    (branch 9 0x3000000000900000000000400000000010600000000000000000000 (by decide)
    (leaf 10 0x3000000000900000000000400000000010600000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x4000000001980000000000400000000010700000000000000000000 (by decide) (by decide +kernel)))))
    (branch 7 0x2000000000800000000000800000000010800000000000000000000 (by decide)
    (branch 8 0x2000000000800000000000800000000010800000000000000000000 (by decide)
    (leaf 9 0x2000000000800000000000800000000010800000000000000000000 (by decide) (by decide +kernel))
    (branch 9 0x3000000000800000000000c00000000010a00000000000000000000 (by decide)
    (leaf 10 0x3000000000800000000000c00000000010a00000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x4000000000880000000000c00000000010b00000000000000000000 (by decide) (by decide +kernel))))
    (branch 8 0x3000000000900000000000800000000010c00000000000000000000 (by decide)
    (branch 9 0x3000000000900000000000800000000010c00000000000000000000 (by decide)
    (leaf 10 0x3000000000900000000000800000000010c00000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x4000000000980000000000800000000010d00000000000000000000 (by decide)
    (leaf 11 0x4000000000980000000000800000000010d00000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000000980000000000a00000000010d80000000000000000000 (by decide) (by decide +kernel))))
    (forced 9 0x4000000001900000000000c00000000010e00000000000000000000 (by decide)
    (branch 10 0x4000000000900000000000c00000000010e00000000000000000000 (by decide)
    (leaf 11 0x4000000000900000000000c00000000010e00000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000002900000000000e00000000010e80000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 6 0x2000000000a00000000000000000000011000000000000000000000 (by decide)
    (branch 7 0x2000000000a00000000000000000000011000000000000000000000 (by decide)
    (branch 8 0x2000000000a00000000000000000000011000000000000000000000 (by decide)
    (leaf 9 0x2000000000a00000000000000000000011000000000000000000000 (by decide) (by decide +kernel))
    (branch 9 0x3000000000a00000000000400000000011200000000000000000000 (by decide)
    (leaf 10 0x3000000000a00000000000400000000011200000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x4000000008a80000000000400000000011300000000000000000000 (by decide) (by decide +kernel))))
    (branch 8 0x3000000000b00000000000000000000011400000000000000000000 (by decide)
    (branch 9 0x3000000000b00000000000000000000011400000000000000000000 (by decide)
    (branch 10 0x3000000000b00000000000000000000011400000000000000000000 (by decide)
    (leaf 11 0x3000000000b00000000000000000000011400000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x4000000000b00000000000200000000011480000000000000000000 (by decide) (by decide +kernel)))
    (leaf 10 0x400000000ab80000000000000000000011500000000000000000000 (by decide) (by decide +kernel)))
    (branch 9 0x4000000000b00000000000400000000011600000000000000000000 (by decide)
    (branch 10 0x4000000000b00000000000400000000011600000000000000000000 (by decide)
    (leaf 11 0x4000000000b00000000000400000000011600000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x5000000000b00000000000600000000011680000000000000000000 (by decide)
    (leaf 12 0x5000000000b00000000000600000000011680000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x6000000004b400000000006000000000116c0000000000000000000 (by decide)
    (leaf 13 0x6000000002b400000000006000000000116c0000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000003b400000000007000000000116e0000000000000000000 (by decide) (by decide +kernel)))))
    (leaf 10 0x500000000bb80000000000400000000011700000000000000000000 (by decide) (by decide +kernel)))))
    (branch 7 0x3000000000a00000000000800000000011800000000000000000000 (by decide)
    (branch 8 0x3000000000a00000000000800000000011800000000000000000000 (by decide)
    (branch 9 0x3000000000a00000000000800000000011800000000000000000000 (by decide)
    (leaf 10 0x3000000000a00000000000800000000011800000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x4000000008a80000000000800000000011900000000000000000000 (by decide) (by decide +kernel)))
    (branch 9 0x4000000000a00000000000c00000000011a00000000000000000000 (by decide)
    (branch 10 0x4000000000a00000000000c00000000011a00000000000000000000 (by decide)
    (leaf 11 0x4000000000a00000000000c00000000011a00000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000002a00000000000e00000000011a80000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x5000000008a80000000000c00000000011b00000000000000000000 (by decide)
    (leaf 11 0x5000000004a80000000000c00000000011b00000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x6000000007a80000000000e00000000011b80000000000000000000 (by decide) (by decide +kernel)))))
    (central 0x4000000001b00000000000800000000011c00000000000000000000 (by decide)))))
    (branch 5 0x2000000000800000000001000000000012000000000000000000000 (by decide)
    (branch 6 0x2000000000800000000001000000000012000000000000000000000 (by decide)
    (branch 7 0x2000000000800000000001000000000012000000000000000000000 (by decide)
    (branch 8 0x2000000000800000000001000000000012000000000000000000000 (by decide)
    (branch 9 0x2000000000800000000001000000000012000000000000000000000 (by decide)
    (leaf 10 0x2000000000800000000001000000000012000000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x3000000000880000000001000000000012100000000000000000000 (by decide) (by decide +kernel)))
    (branch 9 0x3000000000800000000001400000000012200000000000000000000 (by decide)
    (leaf 10 0x3000000000800000000001400000000012200000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x4000000000880000000001400000000012300000000000000000000 (by decide)
    (leaf 11 0x4000000000880000000001400000000012300000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000001880000000001600000000012380000000000000000000 (by decide) (by decide +kernel)))))
    (branch 8 0x3000000004900000000001000000000012400000000000000000000 (by decide)
    (branch 9 0x3000000002900000000001000000000012400000000000000000000 (by decide)
    (leaf 10 0x3000000001900000000001000000000012400000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x4000000001980000000001000000000012500000000000000000000 (by decide) (by decide +kernel)))
    (branch 9 0x4000000002900000000001400000000012600000000000000000000 (by decide)
    (leaf 10 0x4000000001900000000001400000000012600000000000000000000 (by decide) (by decide +kernel))
    (forced 10 0x5000000001980000000001400000000012700000000000000000000 (by decide)
    (branch 11 0x5000000000980000000001400000000012700000000000000000000 (by decide)
    (leaf 12 0x5000000000980000000001400000000012700000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x60000000029c0000000001400000000012740000000000000000000 (by decide)
    (leaf 13 0x60000000019c0000000001400000000012740000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x70000000099c0000000001500000000012760000000000000000000 (by decide) (by decide +kernel))))))))
    (branch 7 0x3000000000800000000001800000000012800000000000000000000 (by decide)
    (branch 8 0x3000000000800000000001800000000012800000000000000000000 (by decide)
    (branch 9 0x3000000000800000000001800000000012800000000000000000000 (by decide)
    (branch 10 0x3000000000800000000001800000000012800000000000000000000 (by decide)
    (leaf 11 0x3000000000800000000001800000000012800000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x4000000000800000000001a00000000012880000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x4000000000880000000001800000000012900000000000000000000 (by decide)
    (leaf 11 0x4000000000880000000001800000000012900000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x5000000000880000000001a00000000012980000000000000000000 (by decide)
    (leaf 12 0x5000000000880000000001a00000000012980000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x60000000118c0000000001a000000000129c0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 9 0x4000000002800000000001c00000000012a00000000000000000000 (by decide)
    (leaf 10 0x4000000001800000000001c00000000012a00000000000000000000 (by decide) (by decide +kernel))
    (forced 10 0x5000000001880000000001c00000000012b00000000000000000000 (by decide)
    (branch 11 0x5000000000880000000001c00000000012b00000000000000000000 (by decide)
    (leaf 12 0x5000000000880000000001c00000000012b00000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x60000000108c0000000001c00000000012b40000000000000000000 (by decide)
    (leaf 13 0x60000000088c0000000001c00000000012b40000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x700000000c8c0000000001d00000000012b60000000000000000000 (by decide) (by decide +kernel)))))))
    (central 0x4000000004900000000001800000000012c00000000000000000000 (by decide))))
    (branch 6 0x3000000000a00000000001000000000013000000000000000000000 (by decide)
    (branch 7 0x3000000000a00000000001000000000013000000000000000000000 (by decide)
    (branch 8 0x3000000000a00000000001000000000013000000000000000000000 (by decide)
    (branch 9 0x3000000000a00000000001000000000013000000000000000000000 (by decide)
    (branch 10 0x3000000000a00000000001000000000013000000000000000000000 (by decide)
    (leaf 11 0x3000000000a00000000001000000000013000000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x4000000000a00000000001200000000013080000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x4000000008a80000000001000000000013100000000000000000000 (by decide)
    (leaf 11 0x4000000004a80000000001000000000013100000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000004a80000000001200000000013180000000000000000000 (by decide) (by decide +kernel))))
    (branch 9 0x4000000000a00000000001400000000013200000000000000000000 (by decide)
    (branch 10 0x4000000000a00000000001400000000013200000000000000000000 (by decide)
    (leaf 11 0x4000000000a00000000001400000000013200000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x5000000000a00000000001600000000013280000000000000000000 (by decide)
    (leaf 12 0x5000000000a00000000001600000000013280000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x6000000004a400000000016000000000132c0000000000000000000 (by decide) (by decide +kernel))))
    (branch 10 0x5000000008a80000000001400000000013300000000000000000000 (by decide)
    (leaf 11 0x5000000004a80000000001400000000013300000000000000000000 (by decide) (by decide +kernel))
    (forced 11 0x6000000005a80000000001600000000013380000000000000000000 (by decide)
    (branch 12 0x6000000002a80000000001600000000013380000000000000000000 (by decide)
    (leaf 13 0x6000000001a80000000001600000000013380000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x700000000ba800000000017000000000133a0000000000000000000 (by decide) (by decide +kernel)))))))
    (central 0x4000000004b00000000001000000000013400000000000000000000 (by decide)))
    (forced 7 0x4000000001a00000000001800000000013800000000000000000000 (by decide)
    (central 0x4000000000a00000000001800000000013800000000000000000000 (by decide))))))
    (branch 4 0x2000000000c00000000000000000000014000000000000000000000 (by decide)
    (branch 5 0x2000000000c00000000000000000000014000000000000000000000 (by decide)
    (branch 6 0x2000000000c00000000000000000000014000000000000000000000 (by decide)
    (branch 7 0x2000000000c00000000000000000000014000000000000000000000 (by decide)
    (branch 8 0x2000000000c00000000000000000000014000000000000000000000 (by decide)
    (branch 9 0x2000000000c00000000000000000000014000000000000000000000 (by decide)
    (leaf 10 0x2000000000c00000000000000000000014000000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x3000000000c80000000000000000000014100000000000000000000 (by decide) (by decide +kernel)))
    (branch 9 0x3000000000c00000000000400000000014200000000000000000000 (by decide)
    (leaf 10 0x3000000000c00000000000400000000014200000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x4000000000c80000000000400000000014300000000000000000000 (by decide)
    (leaf 11 0x4000000000c80000000000400000000014300000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000001c80000000000600000000014380000000000000000000 (by decide) (by decide +kernel)))))
    (branch 8 0x3000000000d00000000000000000000014400000000000000000000 (by decide)
    (branch 9 0x3000000000d00000000000000000000014400000000000000000000 (by decide)
    (leaf 10 0x3000000000d00000000000000000000014400000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x4000000000d80000000000000000000014500000000000000000000 (by decide)
    (leaf 11 0x4000000000d80000000000000000000014500000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x5000000000d80000000000200000000014580000000000000000000 (by decide)
    (leaf 12 0x5000000000d80000000000200000000014580000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x600000000bdc00000000002000000000145c0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 9 0x4000000000d00000000000400000000014600000000000000000000 (by decide)
    (branch 10 0x4000000000d00000000000400000000014600000000000000000000 (by decide)
    (leaf 11 0x4000000000d00000000000400000000014600000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x5000000000d00000000000600000000014680000000000000000000 (by decide)
    (leaf 12 0x5000000000d00000000000600000000014680000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x6000000008d400000000006000000000146c0000000000000000000 (by decide) (by decide +kernel))))
    (forced 10 0x5000000001d80000000000400000000014700000000000000000000 (by decide)
    (branch 11 0x5000000000d80000000000400000000014700000000000000000000 (by decide)
    (branch 12 0x5000000000d80000000000400000000014700000000000000000000 (by decide)
    (leaf 13 0x5000000000d80000000000400000000014700000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x6000000000d80000000000500000000014720000000000000000000 (by decide) (by decide +kernel)))
    (branch 12 0x600000000adc0000000000400000000014740000000000000000000 (by decide)
    (leaf 13 0x6000000005dc0000000000400000000014740000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000005dc0000000000500000000014760000000000000000000 (by decide) (by decide +kernel))))))))
    (branch 7 0x3000000000c00000000000800000000014800000000000000000000 (by decide)
    (branch 8 0x3000000000c00000000000800000000014800000000000000000000 (by decide)
    (branch 9 0x3000000000c00000000000800000000014800000000000000000000 (by decide)
    (branch 10 0x3000000000c00000000000800000000014800000000000000000000 (by decide)
    (leaf 11 0x3000000000c00000000000800000000014800000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x4000000000c00000000000a00000000014880000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x4000000004c80000000000800000000014900000000000000000000 (by decide)
    (leaf 11 0x4000000002c80000000000800000000014900000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000002c80000000000a00000000014980000000000000000000 (by decide) (by decide +kernel))))
    (branch 9 0x4000000000c00000000000c00000000014a00000000000000000000 (by decide)
    (branch 10 0x4000000000c00000000000c00000000014a00000000000000000000 (by decide)
    (leaf 11 0x4000000000c00000000000c00000000014a00000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000002c00000000000e00000000014a80000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x5000000004c80000000000c00000000014b00000000000000000000 (by decide)
    (leaf 11 0x5000000002c80000000000c00000000014b00000000000000000000 (by decide) (by decide +kernel))
    (forced 11 0x6000000003c80000000000e00000000014b80000000000000000000 (by decide)
    (forced 12 0x6000000001c80000000000e00000000014b80000000000000000000 (by decide)
    (branch 13 0x6000000000c80000000000e00000000014b80000000000000000000 (by decide)
    (leaf 14 0x6000000000c80000000000e00000000014b80000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x7000000010ca0000000000e00000000014b90000000000000000000 (by decide) (by decide +kernel))))))))
    (central 0x4000000000d00000000000800000000014c00000000000000000000 (by decide))))
    (branch 6 0x3000000002e00000000000000000000015000000000000000000000 (by decide)
    (forced 7 0x3000000001e00000000000000000000015000000000000000000000 (by decide)
    (branch 8 0x3000000000e00000000000000000000015000000000000000000000 (by decide)
    (branch 9 0x3000000000e00000000000000000000015000000000000000000000 (by decide)
    (branch 10 0x3000000000e00000000000000000000015000000000000000000000 (by decide)
    (leaf 11 0x3000000000e00000000000000000000015000000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x4000000000e00000000000200000000015080000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x4000000008e80000000000000000000015100000000000000000000 (by decide)
    (leaf 11 0x4000000004e80000000000000000000015100000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000004e80000000000200000000015180000000000000000000 (by decide) (by decide +kernel))))
    (branch 9 0x4000000000e00000000000400000000015200000000000000000000 (by decide)
    (branch 10 0x4000000000e00000000000400000000015200000000000000000000 (by decide)
    (leaf 11 0x4000000000e00000000000400000000015200000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x5000000000e00000000000600000000015280000000000000000000 (by decide)
    (leaf 12 0x5000000000e00000000000600000000015280000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x6000000004e400000000006000000000152c0000000000000000000 (by decide) (by decide +kernel))))
    (branch 10 0x5000000008e80000000000400000000015300000000000000000000 (by decide)
    (branch 11 0x5000000004e80000000000400000000015300000000000000000000 (by decide)
    (leaf 12 0x5000000002e80000000000400000000015300000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x6000000006ec0000000000400000000015340000000000000000000 (by decide)
    (leaf 13 0x6000000003ec0000000000400000000015340000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000003ec0000000000500000000015360000000000000000000 (by decide) (by decide +kernel))))
    (forced 11 0x6000000005e80000000000600000000015380000000000000000000 (by decide)
    (branch 12 0x6000000002e80000000000600000000015380000000000000000000 (by decide)
    (leaf 13 0x6000000001e80000000000600000000015380000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000003e800000000007000000000153a0000000000000000000 (by decide) (by decide +kernel))))))))
    (forced 7 0x4000000001e00000000000800000000015800000000000000000000 (by decide)
    (central 0x4000000000e00000000000800000000015800000000000000000000 (by decide)))))
    (branch 5 0x3000000000c00000000001000000000016000000000000000000000 (by decide)
    (branch 6 0x3000000000c00000000001000000000016000000000000000000000 (by decide)
    (branch 7 0x3000000000c00000000001000000000016000000000000000000000 (by decide)
    (branch 8 0x3000000000c00000000001000000000016000000000000000000000 (by decide)
    (branch 9 0x3000000000c00000000001000000000016000000000000000000000 (by decide)
    (branch 10 0x3000000000c00000000001000000000016000000000000000000000 (by decide)
    (leaf 11 0x3000000000c00000000001000000000016000000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x4000000000c00000000001200000000016080000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x4000000000c80000000001000000000016100000000000000000000 (by decide)
    (branch 11 0x4000000000c80000000001000000000016100000000000000000000 (by decide)
    (leaf 12 0x4000000000c80000000001000000000016100000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x5000000000cc0000000001000000000016140000000000000000000 (by decide) (by decide +kernel)))
    (branch 11 0x5000000000c80000000001200000000016180000000000000000000 (by decide)
    (branch 12 0x5000000000c80000000001200000000016180000000000000000000 (by decide)
    (leaf 13 0x5000000000c80000000001200000000016180000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x6000000000c800000000013000000000161a0000000000000000000 (by decide) (by decide +kernel)))
    (forced 12 0x6000000001cc00000000012000000000161c0000000000000000000 (by decide)
    (branch 13 0x6000000000cc00000000012000000000161c0000000000000000000 (by decide)
    (leaf 14 0x6000000000cc00000000012000000000161c0000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x7000000002ce00000000012000000000161d0000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 9 0x4000000000c00000000001400000000016200000000000000000000 (by decide)
    (branch 10 0x4000000000c00000000001400000000016200000000000000000000 (by decide)
    (leaf 11 0x4000000000c00000000001400000000016200000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x5000000000c00000000001600000000016280000000000000000000 (by decide)
    (leaf 12 0x5000000000c00000000001600000000016280000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x6000000000c400000000016000000000162c0000000000000000000 (by decide)
    (leaf 13 0x6000000000c400000000016000000000162c0000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x700000000bc400000000017000000000162e0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 10 0x5000000000c80000000001400000000016300000000000000000000 (by decide)
    (branch 11 0x5000000000c80000000001400000000016300000000000000000000 (by decide)
    (leaf 12 0x5000000000c80000000001400000000016300000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x6000000000cc0000000001400000000016340000000000000000000 (by decide)
    (leaf 13 0x6000000000cc0000000001400000000016340000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000008cc0000000001500000000016360000000000000000000 (by decide) (by decide +kernel))))
    (forced 11 0x6000000001c80000000001600000000016380000000000000000000 (by decide)
    (branch 12 0x6000000000c80000000001600000000016380000000000000000000 (by decide)
    (branch 13 0x6000000000c80000000001600000000016380000000000000000000 (by decide)
    (leaf 14 0x6000000000c80000000001600000000016380000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x7000000010ca0000000001600000000016390000000000000000000 (by decide) (by decide +kernel)))
    (branch 13 0x700000000ac800000000017000000000163a0000000000000000000 (by decide)
    (leaf 14 0x7000000005c800000000017000000000163a0000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x8000000015ca00000000017000000000163b0000000000000000000 (by decide) (by decide +kernel))))))))
    (central 0x4000000004d00000000001000000000016400000000000000000000 (by decide)))
    (branch 7 0x4000000000c00000000001800000000016800000000000000000000 (by decide)
    (central 0x4000000000c00000000001800000000016800000000000000000000 (by decide))
    (central 0x5000000004d00000000001800000000016c00000000000000000000 (by decide))))
    (forced 6 0x4000000003e00000000001000000000017000000000000000000000 (by decide)
    (forced 7 0x4000000001e00000000001000000000017000000000000000000000 (by decide)
    (central 0x4000000000e00000000001000000000017000000000000000000000 (by decide)))))))
    (branch 3 0x2000000000800000000002000000000018000000000000000000000 (by decide)
    (branch 4 0x2000000000800000000002000000000018000000000000000000000 (by decide)
    (branch 5 0x2000000000800000000002000000000018000000000000000000000 (by decide)
    (branch 6 0x2000000000800000000002000000000018000000000000000000000 (by decide)
    (branch 7 0x2000000000800000000002000000000018000000000000000000000 (by decide)
    (branch 8 0x2000000000800000000002000000000018000000000000000000000 (by decide)
    (leaf 9 0x2000000000800000000002000000000018000000000000000000000 (by decide) (by decide +kernel))
    (branch 9 0x3000000000800000000002400000000018200000000000000000000 (by decide)
    (leaf 10 0x3000000000800000000002400000000018200000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x4000000000880000000002400000000018300000000000000000000 (by decide)
    (leaf 11 0x4000000000880000000002400000000018300000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000001880000000002600000000018380000000000000000000 (by decide) (by decide +kernel)))))
    (branch 8 0x3000000000900000000002000000000018400000000000000000000 (by decide)
    (branch 9 0x3000000000900000000002000000000018400000000000000000000 (by decide)
    (leaf 10 0x3000000000900000000002000000000018400000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x4000000000980000000002000000000018500000000000000000000 (by decide)
    (leaf 11 0x4000000000980000000002000000000018500000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x5000000000980000000002200000000018580000000000000000000 (by decide)
    (leaf 12 0x5000000000980000000002200000000018580000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x60000000039c00000000022000000000185c0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 9 0x4000000000900000000002400000000018600000000000000000000 (by decide)
    (branch 10 0x4000000000900000000002400000000018600000000000000000000 (by decide)
    (leaf 11 0x4000000000900000000002400000000018600000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x5000000000900000000002600000000018680000000000000000000 (by decide)
    (leaf 12 0x5000000000900000000002600000000018680000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x60000000009400000000026000000000186c0000000000000000000 (by decide)
    (leaf 13 0x60000000009400000000026000000000186c0000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x70000000139400000000027000000000186e0000000000000000000 (by decide) (by decide +kernel)))))
    (forced 10 0x5000000001980000000002400000000018700000000000000000000 (by decide)
    (branch 11 0x5000000000980000000002400000000018700000000000000000000 (by decide)
    (leaf 12 0x5000000000980000000002400000000018700000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x60000000029c0000000002400000000018740000000000000000000 (by decide)
    (leaf 13 0x60000000019c0000000002400000000018740000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x70000000119c0000000002500000000018760000000000000000000 (by decide) (by decide +kernel))))))))
    (branch 7 0x3000000000800000000002800000000018800000000000000000000 (by decide)
    (branch 8 0x3000000000800000000002800000000018800000000000000000000 (by decide)
    (branch 9 0x3000000000800000000002800000000018800000000000000000000 (by decide)
    (leaf 10 0x3000000000800000000002800000000018800000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x4000000000880000000002800000000018900000000000000000000 (by decide)
    (leaf 11 0x4000000000880000000002800000000018900000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000008880000000002a00000000018980000000000000000000 (by decide) (by decide +kernel))))
    (branch 9 0x4000000000800000000002c00000000018a00000000000000000000 (by decide)
    (branch 10 0x4000000000800000000002c00000000018a00000000000000000000 (by decide)
    (branch 11 0x4000000000800000000002c00000000018a00000000000000000000 (by decide)
    (leaf 12 0x4000000000800000000002c00000000018a00000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x5000000010840000000002c00000000018a40000000000000000000 (by decide) (by decide +kernel)))
    (leaf 11 0x500000000a800000000002e00000000018a80000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x5000000000880000000002c00000000018b00000000000000000000 (by decide)
    (branch 11 0x5000000000880000000002c00000000018b00000000000000000000 (by decide)
    (branch 12 0x5000000000880000000002c00000000018b00000000000000000000 (by decide)
    (leaf 13 0x5000000000880000000002c00000000018b00000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x6000000004880000000002d00000000018b20000000000000000000 (by decide) (by decide +kernel)))
    (branch 12 0x60000000108c0000000002c00000000018b40000000000000000000 (by decide)
    (leaf 13 0x60000000088c0000000002c00000000018b40000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x700000000c8c0000000002d00000000018b60000000000000000000 (by decide) (by decide +kernel))))
    (leaf 11 0x600000000b880000000002e00000000018b80000000000000000000 (by decide) (by decide +kernel)))))
    (central 0x4000000000900000000002800000000018c00000000000000000000 (by decide))))
    (branch 6 0x3000000000a00000000002000000000019000000000000000000000 (by decide)
    (branch 7 0x3000000000a00000000002000000000019000000000000000000000 (by decide)
    (branch 8 0x3000000000a00000000002000000000019000000000000000000000 (by decide)
    (branch 9 0x3000000000a00000000002000000000019000000000000000000000 (by decide)
    (branch 10 0x3000000000a00000000002000000000019000000000000000000000 (by decide)
    (leaf 11 0x3000000000a00000000002000000000019000000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x4000000000a00000000002200000000019080000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x4000000008a80000000002000000000019100000000000000000000 (by decide)
    (leaf 11 0x4000000004a80000000002000000000019100000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000004a80000000002200000000019180000000000000000000 (by decide) (by decide +kernel))))
    (branch 9 0x4000000004a00000000002400000000019200000000000000000000 (by decide)
    (branch 10 0x4000000002a00000000002400000000019200000000000000000000 (by decide)
    (leaf 11 0x4000000001a00000000002400000000019200000000000000000000 (by decide) (by decide +kernel))
    (forced 11 0x5000000001a00000000002600000000019280000000000000000000 (by decide)
    (branch 12 0x5000000000a00000000002600000000019280000000000000000000 (by decide)
    (leaf 13 0x5000000000a00000000002600000000019280000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x6000000002a000000000027000000000192a0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 10 0x500000000aa80000000002400000000019300000000000000000000 (by decide)
    (leaf 11 0x5000000005a80000000002400000000019300000000000000000000 (by decide) (by decide +kernel))
    (forced 11 0x6000000005a80000000002600000000019380000000000000000000 (by decide)
    (branch 12 0x6000000002a80000000002600000000019380000000000000000000 (by decide)
    (leaf 13 0x6000000001a80000000002600000000019380000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000003a800000000027000000000193a0000000000000000000 (by decide) (by decide +kernel)))))))
    (central 0x4000000000b00000000002000000000019400000000000000000000 (by decide)))
    (branch 7 0x4000000000a00000000002800000000019800000000000000000000 (by decide)
    (central 0x4000000000a00000000002800000000019800000000000000000000 (by decide))
    (central 0x5000000001b00000000002800000000019c00000000000000000000 (by decide)))))
    (branch 5 0x300000000080000000000300000000001a000000000000000000000 (by decide)
    (branch 6 0x300000000080000000000300000000001a000000000000000000000 (by decide)
    (branch 7 0x300000000080000000000300000000001a000000000000000000000 (by decide)
    (branch 8 0x300000000080000000000300000000001a000000000000000000000 (by decide)
    (branch 9 0x300000000080000000000300000000001a000000000000000000000 (by decide)
    (branch 10 0x300000000080000000000300000000001a000000000000000000000 (by decide)
    (leaf 11 0x300000000080000000000300000000001a000000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x400000000080000000000320000000001a080000000000000000000 (by decide)
    (leaf 12 0x400000000080000000000320000000001a080000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x500000000084000000000320000000001a0c0000000000000000000 (by decide) (by decide +kernel))))
    (branch 10 0x400000000088000000000300000000001a100000000000000000000 (by decide)
    (branch 11 0x400000000088000000000300000000001a100000000000000000000 (by decide)
    (leaf 12 0x400000000088000000000300000000001a100000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x50000000008c000000000300000000001a140000000000000000000 (by decide) (by decide +kernel)))
    (branch 11 0x500000000088000000000320000000001a180000000000000000000 (by decide)
    (leaf 12 0x500000000088000000000320000000001a180000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x60000000018c000000000320000000001a1c0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 9 0x400000000080000000000340000000001a200000000000000000000 (by decide)
    (branch 10 0x400000000080000000000340000000001a200000000000000000000 (by decide)
    (branch 11 0x400000000080000000000340000000001a200000000000000000000 (by decide)
    (leaf 12 0x400000000080000000000340000000001a200000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x500000000084000000000340000000001a240000000000000000000 (by decide) (by decide +kernel)))
    (branch 11 0x500000000080000000000360000000001a280000000000000000000 (by decide)
    (leaf 12 0x500000000080000000000360000000001a280000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x600000000084000000000360000000001a2c0000000000000000000 (by decide)
    (branch 13 0x600000000084000000000360000000001a2c0000000000000000000 (by decide)
    (leaf 14 0x600000000084000000000360000000001a2c0000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x700000000086000000000360000000001a2d0000000000000000000 (by decide) (by decide +kernel)))
    (leaf 13 0x700000000b84000000000370000000001a2e0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 10 0x500000000088000000000340000000001a300000000000000000000 (by decide)
    (branch 11 0x500000000088000000000340000000001a300000000000000000000 (by decide)
    (leaf 12 0x500000000088000000000340000000001a300000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x60000000008c000000000340000000001a340000000000000000000 (by decide)
    (leaf 13 0x60000000008c000000000340000000001a340000000000000000000 (by decide) (by decide +kernel))
    (branch 13 0x70000000088c000000000350000000001a360000000000000000000 (by decide)
    (leaf 14 0x70000000048c000000000350000000001a360000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x80000000078e000000000350000000001a370000000000000000000 (by decide) (by decide +kernel)))))
    (forced 11 0x600000000188000000000360000000001a380000000000000000000 (by decide)
    (branch 12 0x600000000088000000000360000000001a380000000000000000000 (by decide)
    (branch 13 0x600000000088000000000360000000001a380000000000000000000 (by decide)
    (leaf 14 0x600000000088000000000360000000001a380000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x70000000008a000000000360000000001a390000000000000000000 (by decide) (by decide +kernel)))
    (branch 13 0x700000000a88000000000370000000001a3a0000000000000000000 (by decide)
    (leaf 14 0x700000000588000000000370000000001a3a0000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x80000000058a000000000370000000001a3b0000000000000000000 (by decide) (by decide +kernel))))))))
    (central 0x400000000490000000000300000000001a400000000000000000000 (by decide)))
    (branch 7 0x400000000280000000000380000000001a800000000000000000000 (by decide)
    (central 0x400000000180000000000380000000001a800000000000000000000 (by decide))
    (central 0x500000000590000000000380000000001ac00000000000000000000 (by decide))))
    (branch 6 0x4000000000a0000000000300000000001b000000000000000000000 (by decide)
    (branch 7 0x4000000000a0000000000300000000001b000000000000000000000 (by decide)
    (central 0x4000000000a0000000000300000000001b000000000000000000000 (by decide))
    (central 0x5000000004b0000000000300000000001b400000000000000000000 (by decide)))
    (forced 7 0x5000000003a0000000000380000000001b800000000000000000000 (by decide)
    (central 0x5000000001a0000000000380000000001b800000000000000000000 (by decide))))))
    (forced 4 0x3000000001c0000000000200000000001c000000000000000000000 (by decide)
    (branch 5 0x3000000000c0000000000200000000001c000000000000000000000 (by decide)
    (branch 6 0x3000000000c0000000000200000000001c000000000000000000000 (by decide)
    (branch 7 0x3000000000c0000000000200000000001c000000000000000000000 (by decide)
    (branch 8 0x3000000000c0000000000200000000001c000000000000000000000 (by decide)
    (branch 9 0x3000000000c0000000000200000000001c000000000000000000000 (by decide)
    (branch 10 0x3000000000c0000000000200000000001c000000000000000000000 (by decide)
    (leaf 11 0x3000000000c0000000000200000000001c000000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x4000000000c0000000000220000000001c080000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x4000000000c8000000000200000000001c100000000000000000000 (by decide)
    (branch 11 0x4000000000c8000000000200000000001c100000000000000000000 (by decide)
    (leaf 12 0x4000000000c8000000000200000000001c100000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x5000000000cc000000000200000000001c140000000000000000000 (by decide)
    (leaf 13 0x5000000000cc000000000200000000001c140000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x6000000000cc000000000210000000001c160000000000000000000 (by decide) (by decide +kernel))))
    (branch 11 0x5000000000c8000000000220000000001c180000000000000000000 (by decide)
    (branch 12 0x5000000000c8000000000220000000001c180000000000000000000 (by decide)
    (leaf 13 0x5000000000c8000000000220000000001c180000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x6000000000c8000000000230000000001c1a0000000000000000000 (by decide) (by decide +kernel)))
    (leaf 12 0x6000000001cc000000000220000000001c1c0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 9 0x4000000000c0000000000240000000001c200000000000000000000 (by decide)
    (branch 10 0x4000000000c0000000000240000000001c200000000000000000000 (by decide)
    (branch 11 0x4000000000c0000000000240000000001c200000000000000000000 (by decide)
    (leaf 12 0x4000000000c0000000000240000000001c200000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x5000000000c4000000000240000000001c240000000000000000000 (by decide) (by decide +kernel)))
    (branch 11 0x5000000000c0000000000260000000001c280000000000000000000 (by decide)
    (leaf 12 0x5000000000c0000000000260000000001c280000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x6000000000c4000000000260000000001c2c0000000000000000000 (by decide)
    (leaf 13 0x6000000000c4000000000260000000001c2c0000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000003c4000000000270000000001c2e0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 10 0x5000000000c8000000000240000000001c300000000000000000000 (by decide)
    (branch 11 0x5000000000c8000000000240000000001c300000000000000000000 (by decide)
    (branch 12 0x5000000000c8000000000240000000001c300000000000000000000 (by decide)
    (leaf 13 0x5000000000c8000000000240000000001c300000000000000000000 (by decide) (by decide +kernel))
    (branch 13 0x6000000000c8000000000250000000001c320000000000000000000 (by decide)
    (leaf 14 0x6000000000c8000000000250000000001c320000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x7000000010ca000000000250000000001c330000000000000000000 (by decide) (by decide +kernel))))
    (branch 12 0x6000000000cc000000000240000000001c340000000000000000000 (by decide)
    (leaf 13 0x6000000000cc000000000240000000001c340000000000000000000 (by decide) (by decide +kernel))
    (branch 13 0x7000000000cc000000000250000000001c360000000000000000000 (by decide)
    (branch 14 0x7000000000cc000000000250000000001c360000000000000000000 (by decide)
    (leaf 15 0x7000000000cc000000000250000000001c360000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x8000000024cc000000000258000000001c368000000000000000000 (by decide) (by decide +kernel)))
    (leaf 14 0x8000000013ce000000000250000000001c370000000000000000000 (by decide) (by decide +kernel)))))
    (forced 11 0x6000000001c8000000000260000000001c380000000000000000000 (by decide)
    (branch 12 0x6000000000c8000000000260000000001c380000000000000000000 (by decide)
    (leaf 13 0x6000000000c8000000000260000000001c380000000000000000000 (by decide) (by decide +kernel))
    (branch 13 0x7000000002c8000000000270000000001c3a0000000000000000000 (by decide)
    (leaf 14 0x7000000001c8000000000270000000001c3a0000000000000000000 (by decide) (by decide +kernel))
    (forced 14 0x8000000011ca000000000270000000001c3b0000000000000000000 (by decide)
    (branch 15 0x8000000008ca000000000270000000001c3b0000000000000000000 (by decide)
    (leaf 16 0x8000000004ca000000000270000000001c3b0000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0x9000000064cb000000000270000000001c3b4000000000000000000 (by decide) (by decide +kernel))))))))))
    (central 0x4000000000d0000000000200000000001c400000000000000000000 (by decide)))
    (branch 7 0x4000000000c0000000000280000000001c800000000000000000000 (by decide)
    (central 0x4000000000c0000000000280000000001c800000000000000000000 (by decide))
    (central 0x5000000000d0000000000280000000001cc00000000000000000000 (by decide))))
    (branch 6 0x4000000002e0000000000200000000001d000000000000000000000 (by decide)
    (forced 7 0x4000000001e0000000000200000000001d000000000000000000000 (by decide)
    (central 0x4000000000e0000000000200000000001d000000000000000000000 (by decide)))
    (forced 7 0x5000000001e0000000000280000000001d800000000000000000000 (by decide)
    (central 0x5000000000e0000000000280000000001d800000000000000000000 (by decide)))))))))
    (branch 1 0x1000000000000000000004000000000020000000000000000000000 (by decide)
    (branch 2 0x1000000000000000000004000000000020000000000000000000000 (by decide)
    (branch 3 0x1000000000000000000004000000000020000000000000000000000 (by decide)
    (branch 4 0x1000000000000000000004000000000020000000000000000000000 (by decide)
    (branch 5 0x1000000000000000000004000000000020000000000000000000000 (by decide)
    (branch 6 0x1000000000000000000004000000000020000000000000000000000 (by decide)
    (branch 7 0x1000000000000000000004000000000020000000000000000000000 (by decide)
    (leaf 8 0x1000000000000000000004000000000020000000000000000000000 (by decide) (by decide +kernel))
    (branch 8 0x2000000000100000000004000000000020400000000000000000000 (by decide)
    (leaf 9 0x2000000000100000000004000000000020400000000000000000000 (by decide) (by decide +kernel))
    (branch 9 0x3000000000100000000004400000000020600000000000000000000 (by decide)
    (leaf 10 0x3000000000100000000004400000000020600000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x4000000001180000000004400000000020700000000000000000000 (by decide) (by decide +kernel)))))
    (branch 7 0x2000000000000000000004800000000020800000000000000000000 (by decide)
    (branch 8 0x2000000000000000000004800000000020800000000000000000000 (by decide)
    (leaf 9 0x2000000000000000000004800000000020800000000000000000000 (by decide) (by decide +kernel))
    (branch 9 0x3000000000000000000004c00000000020a00000000000000000000 (by decide)
    (leaf 10 0x3000000000000000000004c00000000020a00000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x4000000000080000000004c00000000020b00000000000000000000 (by decide)
    (leaf 11 0x4000000000080000000004c00000000020b00000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000003080000000004e00000000020b80000000000000000000 (by decide) (by decide +kernel)))))
    (branch 8 0x3000000000100000000004800000000020c00000000000000000000 (by decide)
    (branch 9 0x3000000000100000000004800000000020c00000000000000000000 (by decide)
    (leaf 10 0x3000000000100000000004800000000020c00000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x4000000000180000000004800000000020d00000000000000000000 (by decide)
    (leaf 11 0x4000000000180000000004800000000020d00000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x5000000000180000000004a00000000020d80000000000000000000 (by decide)
    (leaf 12 0x5000000000180000000004a00000000020d80000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x60000000031c0000000004a00000000020dc0000000000000000000 (by decide) (by decide +kernel)))))
    (forced 9 0x4000000001100000000004c00000000020e00000000000000000000 (by decide)
    (branch 10 0x4000000000100000000004c00000000020e00000000000000000000 (by decide)
    (leaf 11 0x4000000000100000000004c00000000020e00000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x5000000002100000000004e00000000020e80000000000000000000 (by decide)
    (leaf 12 0x5000000001100000000004e00000000020e80000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x6000000001140000000004e00000000020ec0000000000000000000 (by decide) (by decide +kernel))))))))
    (branch 6 0x2000000000200000000004000000000021000000000000000000000 (by decide)
    (branch 7 0x2000000000200000000004000000000021000000000000000000000 (by decide)
    (branch 8 0x2000000000200000000004000000000021000000000000000000000 (by decide)
    (leaf 9 0x2000000000200000000004000000000021000000000000000000000 (by decide) (by decide +kernel))
    (branch 9 0x3000000000200000000004400000000021200000000000000000000 (by decide)
    (leaf 10 0x3000000000200000000004400000000021200000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x4000000000280000000004400000000021300000000000000000000 (by decide) (by decide +kernel))))
    (branch 8 0x3000000000300000000004000000000021400000000000000000000 (by decide)
    (branch 9 0x3000000000300000000004000000000021400000000000000000000 (by decide)
    (leaf 10 0x3000000000300000000004000000000021400000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x4000000002380000000004000000000021500000000000000000000 (by decide) (by decide +kernel)))
    (branch 9 0x4000000000300000000004400000000021600000000000000000000 (by decide)
    (branch 10 0x4000000000300000000004400000000021600000000000000000000 (by decide)
    (leaf 11 0x4000000000300000000004400000000021600000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000010300000000004600000000021680000000000000000000 (by decide) (by decide +kernel)))
    (forced 10 0x5000000003380000000004400000000021700000000000000000000 (by decide)
    (forced 11 0x5000000001380000000004400000000021700000000000000000000 (by decide)
    (branch 12 0x5000000000380000000004400000000021700000000000000000000 (by decide)
    (leaf 13 0x5000000000380000000004400000000021700000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x6000000000380000000004500000000021720000000000000000000 (by decide) (by decide +kernel))))))))
    (branch 7 0x3000000000200000000004800000000021800000000000000000000 (by decide)
    (branch 8 0x3000000000200000000004800000000021800000000000000000000 (by decide)
    (branch 9 0x3000000000200000000004800000000021800000000000000000000 (by decide)
    (leaf 10 0x3000000000200000000004800000000021800000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x4000000000280000000004800000000021900000000000000000000 (by decide)
    (leaf 11 0x4000000000280000000004800000000021900000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x5000000010280000000004a00000000021980000000000000000000 (by decide)
    (leaf 12 0x5000000008280000000004a00000000021980000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x60000000092c0000000004a000000000219c0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 9 0x4000000000200000000004c00000000021a00000000000000000000 (by decide)
    (branch 10 0x4000000000200000000004c00000000021a00000000000000000000 (by decide)
    (branch 11 0x4000000000200000000004c00000000021a00000000000000000000 (by decide)
    (leaf 12 0x4000000000200000000004c00000000021a00000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x5000000004240000000004c00000000021a40000000000000000000 (by decide) (by decide +kernel)))
    (leaf 11 0x5000000012200000000004e00000000021a80000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x5000000000280000000004c00000000021b00000000000000000000 (by decide)
    (branch 11 0x5000000000280000000004c00000000021b00000000000000000000 (by decide)
    (branch 12 0x5000000000280000000004c00000000021b00000000000000000000 (by decide)
    (leaf 13 0x5000000000280000000004c00000000021b00000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x6000000024280000000004d00000000021b20000000000000000000 (by decide) (by decide +kernel)))
    (branch 12 0x60000000042c0000000004c00000000021b40000000000000000000 (by decide)
    (leaf 13 0x60000000022c0000000004c00000000021b40000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x70000000262c0000000004d00000000021b60000000000000000000 (by decide) (by decide +kernel))))
    (leaf 11 0x6000000013280000000004e00000000021b80000000000000000000 (by decide) (by decide +kernel)))))
    (central 0x4000000001300000000004800000000021c00000000000000000000 (by decide)))))
    (branch 5 0x2000000000000000000005000000000022000000000000000000000 (by decide)
    (branch 6 0x2000000000000000000005000000000022000000000000000000000 (by decide)
    (branch 7 0x2000000000000000000005000000000022000000000000000000000 (by decide)
    (branch 8 0x2000000000000000000005000000000022000000000000000000000 (by decide)
    (branch 9 0x2000000000000000000005000000000022000000000000000000000 (by decide)
    (leaf 10 0x2000000000000000000005000000000022000000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x3000000000080000000005000000000022100000000000000000000 (by decide) (by decide +kernel)))
    (branch 9 0x3000000008000000000005400000000022200000000000000000000 (by decide)
    (leaf 10 0x3000000004000000000005400000000022200000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x4000000004080000000005400000000022300000000000000000000 (by decide) (by decide +kernel))))
    (branch 8 0x3000000000100000000005000000000022400000000000000000000 (by decide)
    (branch 9 0x3000000000100000000005000000000022400000000000000000000 (by decide)
    (leaf 10 0x3000000000100000000005000000000022400000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x4000000000180000000005000000000022500000000000000000000 (by decide)
    (leaf 11 0x4000000000180000000005000000000022500000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000004180000000005200000000022580000000000000000000 (by decide) (by decide +kernel))))
    (branch 9 0x4000000008100000000005400000000022600000000000000000000 (by decide)
    (branch 10 0x4000000004100000000005400000000022600000000000000000000 (by decide)
    (leaf 11 0x4000000002100000000005400000000022600000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000006100000000005600000000022680000000000000000000 (by decide) (by decide +kernel)))
    (leaf 10 0x5000000005180000000005400000000022700000000000000000000 (by decide) (by decide +kernel)))))
    (branch 7 0x3000000000000000000005800000000022800000000000000000000 (by decide)
    (branch 8 0x3000000000000000000005800000000022800000000000000000000 (by decide)
    (branch 9 0x3000000000000000000005800000000022800000000000000000000 (by decide)
    (branch 10 0x3000000000000000000005800000000022800000000000000000000 (by decide)
    (leaf 11 0x3000000000000000000005800000000022800000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x4000000000000000000005a00000000022880000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x4000000000080000000005800000000022900000000000000000000 (by decide)
    (leaf 11 0x4000000000080000000005800000000022900000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x5000000000080000000005a00000000022980000000000000000000 (by decide)
    (leaf 12 0x5000000000080000000005a00000000022980000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x60000000010c0000000005a000000000229c0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 9 0x400000000a000000000005c00000000022a00000000000000000000 (by decide)
    (leaf 10 0x4000000005000000000005c00000000022a00000000000000000000 (by decide) (by decide +kernel))
    (forced 10 0x5000000005080000000005c00000000022b00000000000000000000 (by decide)
    (branch 11 0x5000000002080000000005c00000000022b00000000000000000000 (by decide)
    (leaf 12 0x5000000001080000000005c00000000022b00000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x60000000010c0000000005c00000000022b40000000000000000000 (by decide) (by decide +kernel))))))
    (central 0x4000000000100000000005800000000022c00000000000000000000 (by decide))))
    (branch 6 0x3000000000200000000005000000000023000000000000000000000 (by decide)
    (branch 7 0x3000000000200000000005000000000023000000000000000000000 (by decide)
    (branch 8 0x3000000000200000000005000000000023000000000000000000000 (by decide)
    (branch 9 0x3000000000200000000005000000000023000000000000000000000 (by decide)
    (branch 10 0x3000000000200000000005000000000023000000000000000000000 (by decide)
    (leaf 11 0x3000000000200000000005000000000023000000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x4000000010200000000005200000000023080000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x4000000000280000000005000000000023100000000000000000000 (by decide)
    (branch 11 0x4000000000280000000005000000000023100000000000000000000 (by decide)
    (leaf 12 0x4000000000280000000005000000000023100000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x50000000002c0000000005000000000023140000000000000000000 (by decide) (by decide +kernel)))
    (branch 11 0x5000000010280000000005200000000023180000000000000000000 (by decide)
    (leaf 12 0x5000000008280000000005200000000023180000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x60000000092c00000000052000000000231c0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 9 0x4000000008200000000005400000000023200000000000000000000 (by decide)
    (branch 10 0x4000000004200000000005400000000023200000000000000000000 (by decide)
    (leaf 11 0x4000000002200000000005400000000023200000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000012200000000005600000000023280000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x5000000004280000000005400000000023300000000000000000000 (by decide)
    (leaf 11 0x5000000002280000000005400000000023300000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x6000000013280000000005600000000023380000000000000000000 (by decide) (by decide +kernel)))))
    (central 0x4000000000300000000005000000000023400000000000000000000 (by decide)))
    (forced 7 0x4000000001200000000005800000000023800000000000000000000 (by decide)
    (central 0x4000000000200000000005800000000023800000000000000000000 (by decide))))))
    (branch 4 0x2000000000400000000004000000000024000000000000000000000 (by decide)
    (branch 5 0x2000000000400000000004000000000024000000000000000000000 (by decide)
    (branch 6 0x2000000000400000000004000000000024000000000000000000000 (by decide)
    (branch 7 0x2000000000400000000004000000000024000000000000000000000 (by decide)
    (branch 8 0x2000000000400000000004000000000024000000000000000000000 (by decide)
    (branch 9 0x2000000000400000000004000000000024000000000000000000000 (by decide)
    (leaf 10 0x2000000000400000000004000000000024000000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x3000000000480000000004000000000024100000000000000000000 (by decide) (by decide +kernel)))
    (branch 9 0x3000000000400000000004400000000024200000000000000000000 (by decide)
    (leaf 10 0x3000000000400000000004400000000024200000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x4000000000480000000004400000000024300000000000000000000 (by decide)
    (branch 11 0x4000000000480000000004400000000024300000000000000000000 (by decide)
    (leaf 12 0x4000000000480000000004400000000024300000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x50000000004c0000000004400000000024340000000000000000000 (by decide) (by decide +kernel)))
    (leaf 11 0x5000000001480000000004600000000024380000000000000000000 (by decide) (by decide +kernel)))))
    (branch 8 0x3000000000500000000004000000000024400000000000000000000 (by decide)
    (branch 9 0x3000000000500000000004000000000024400000000000000000000 (by decide)
    (leaf 10 0x3000000000500000000004000000000024400000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x4000000000580000000004000000000024500000000000000000000 (by decide)
    (leaf 11 0x4000000000580000000004000000000024500000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x5000000000580000000004200000000024580000000000000000000 (by decide)
    (leaf 12 0x5000000000580000000004200000000024580000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x600000000b5c00000000042000000000245c0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 9 0x4000000000500000000004400000000024600000000000000000000 (by decide)
    (branch 10 0x4000000000500000000004400000000024600000000000000000000 (by decide)
    (leaf 11 0x4000000000500000000004400000000024600000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x5000000000500000000004600000000024680000000000000000000 (by decide)
    (leaf 12 0x5000000000500000000004600000000024680000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x60000000085400000000046000000000246c0000000000000000000 (by decide) (by decide +kernel))))
    (forced 10 0x5000000001580000000004400000000024700000000000000000000 (by decide)
    (branch 11 0x5000000000580000000004400000000024700000000000000000000 (by decide)
    (branch 12 0x5000000000580000000004400000000024700000000000000000000 (by decide)
    (leaf 13 0x5000000000580000000004400000000024700000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x6000000000580000000004500000000024720000000000000000000 (by decide) (by decide +kernel)))
    (leaf 12 0x600000000a5c0000000004400000000024740000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 7 0x3000000004400000000004800000000024800000000000000000000 (by decide)
    (branch 8 0x3000000002400000000004800000000024800000000000000000000 (by decide)
    (forced 9 0x3000000001400000000004800000000024800000000000000000000 (by decide)
    (branch 10 0x3000000000400000000004800000000024800000000000000000000 (by decide)
    (leaf 11 0x3000000000400000000004800000000024800000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x4000000000400000000004a00000000024880000000000000000000 (by decide) (by decide +kernel))))
    (forced 9 0x4000000001400000000004c00000000024a00000000000000000000 (by decide)
    (branch 10 0x4000000000400000000004c00000000024a00000000000000000000 (by decide)
    (branch 11 0x4000000000400000000004c00000000024a00000000000000000000 (by decide)
    (leaf 12 0x4000000000400000000004c00000000024a00000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x5000000000440000000004c00000000024a40000000000000000000 (by decide) (by decide +kernel)))
    (branch 11 0x5000000002400000000004e00000000024a80000000000000000000 (by decide)
    (leaf 12 0x5000000001400000000004e00000000024a80000000000000000000 (by decide) (by decide +kernel))
    (forced 12 0x6000000001440000000004e00000000024ac0000000000000000000 (by decide)
    (branch 13 0x6000000000440000000004e00000000024ac0000000000000000000 (by decide)
    (leaf 14 0x6000000000440000000004e00000000024ac0000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x7000000010460000000004e00000000024ad0000000000000000000 (by decide) (by decide +kernel))))))))
    (central 0x4000000002500000000004800000000024c00000000000000000000 (by decide))))
    (branch 6 0x3000000000600000000004000000000025000000000000000000000 (by decide)
    (branch 7 0x3000000000600000000004000000000025000000000000000000000 (by decide)
    (branch 8 0x3000000000600000000004000000000025000000000000000000000 (by decide)
    (branch 9 0x3000000000600000000004000000000025000000000000000000000 (by decide)
    (branch 10 0x3000000000600000000004000000000025000000000000000000000 (by decide)
    (leaf 11 0x3000000000600000000004000000000025000000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x4000000010600000000004200000000025080000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x4000000000680000000004000000000025100000000000000000000 (by decide)
    (branch 11 0x4000000000680000000004000000000025100000000000000000000 (by decide)
    (leaf 12 0x4000000000680000000004000000000025100000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x50000000006c0000000004000000000025140000000000000000000 (by decide)
    (leaf 13 0x50000000006c0000000004000000000025140000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x60000000006c0000000004100000000025160000000000000000000 (by decide) (by decide +kernel))))
    (branch 11 0x5000000010680000000004200000000025180000000000000000000 (by decide)
    (leaf 12 0x5000000008680000000004200000000025180000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x60000000096c00000000042000000000251c0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 9 0x4000000000600000000004400000000025200000000000000000000 (by decide)
    (branch 10 0x4000000000600000000004400000000025200000000000000000000 (by decide)
    (branch 11 0x4000000000600000000004400000000025200000000000000000000 (by decide)
    (leaf 12 0x4000000000600000000004400000000025200000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x5000000004640000000004400000000025240000000000000000000 (by decide) (by decide +kernel)))
    (leaf 11 0x5000000010600000000004600000000025280000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x5000000000680000000004400000000025300000000000000000000 (by decide)
    (branch 11 0x5000000000680000000004400000000025300000000000000000000 (by decide)
    (branch 12 0x5000000000680000000004400000000025300000000000000000000 (by decide)
    (leaf 13 0x5000000000680000000004400000000025300000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x6000000000680000000004500000000025320000000000000000000 (by decide) (by decide +kernel)))
    (branch 12 0x60000000046c0000000004400000000025340000000000000000000 (by decide)
    (leaf 13 0x60000000026c0000000004400000000025340000000000000000000 (by decide) (by decide +kernel))
    (branch 13 0x70000000026c0000000004500000000025360000000000000000000 (by decide)
    (leaf 14 0x70000000016c0000000004500000000025360000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x800000001b6e0000000004500000000025370000000000000000000 (by decide) (by decide +kernel)))))
    (forced 11 0x6000000011680000000004600000000025380000000000000000000 (by decide)
    (branch 12 0x6000000008680000000004600000000025380000000000000000000 (by decide)
    (leaf 13 0x6000000004680000000004600000000025380000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x70000000066800000000047000000000253a0000000000000000000 (by decide) (by decide +kernel)))))))
    (central 0x4000000002700000000004000000000025400000000000000000000 (by decide)))
    (branch 7 0x4000000004600000000004800000000025800000000000000000000 (by decide)
    (central 0x4000000002600000000004800000000025800000000000000000000 (by decide))
    (central 0x5000000003700000000004800000000025c00000000000000000000 (by decide)))))
    (branch 5 0x3000000000400000000005000000000026000000000000000000000 (by decide)
    (branch 6 0x3000000000400000000005000000000026000000000000000000000 (by decide)
    (branch 7 0x3000000000400000000005000000000026000000000000000000000 (by decide)
    (branch 8 0x3000000000400000000005000000000026000000000000000000000 (by decide)
    (branch 9 0x3000000000400000000005000000000026000000000000000000000 (by decide)
    (branch 10 0x3000000000400000000005000000000026000000000000000000000 (by decide)
    (leaf 11 0x3000000000400000000005000000000026000000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x4000000000400000000005200000000026080000000000000000000 (by decide)
    (leaf 12 0x4000000000400000000005200000000026080000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x50000000004400000000052000000000260c0000000000000000000 (by decide) (by decide +kernel))))
    (branch 10 0x4000000000480000000005000000000026100000000000000000000 (by decide)
    (branch 11 0x4000000000480000000005000000000026100000000000000000000 (by decide)
    (leaf 12 0x4000000000480000000005000000000026100000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x50000000004c0000000005000000000026140000000000000000000 (by decide)
    (leaf 13 0x50000000004c0000000005000000000026140000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x60000000004c0000000005100000000026160000000000000000000 (by decide) (by decide +kernel))))
    (branch 11 0x5000000000480000000005200000000026180000000000000000000 (by decide)
    (branch 12 0x5000000000480000000005200000000026180000000000000000000 (by decide)
    (leaf 13 0x5000000000480000000005200000000026180000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x60000000004800000000053000000000261a0000000000000000000 (by decide) (by decide +kernel)))
    (leaf 12 0x60000000014c00000000052000000000261c0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 9 0x4000000008400000000005400000000026200000000000000000000 (by decide)
    (branch 10 0x4000000004400000000005400000000026200000000000000000000 (by decide)
    (leaf 11 0x4000000002400000000005400000000026200000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x5000000002400000000005600000000026280000000000000000000 (by decide)
    (leaf 12 0x5000000001400000000005600000000026280000000000000000000 (by decide) (by decide +kernel))
    (forced 12 0x60000000014400000000056000000000262c0000000000000000000 (by decide)
    (branch 13 0x60000000004400000000056000000000262c0000000000000000000 (by decide)
    (leaf 14 0x60000000004400000000056000000000262c0000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x70000000104600000000056000000000262d0000000000000000000 (by decide) (by decide +kernel))))))
    (branch 10 0x5000000004480000000005400000000026300000000000000000000 (by decide)
    (branch 11 0x5000000002480000000005400000000026300000000000000000000 (by decide)
    (leaf 12 0x5000000001480000000005400000000026300000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x60000000014c0000000005400000000026340000000000000000000 (by decide) (by decide +kernel)))
    (forced 11 0x6000000003480000000005600000000026380000000000000000000 (by decide)
    (forced 12 0x6000000001480000000005600000000026380000000000000000000 (by decide)
    (branch 13 0x6000000000480000000005600000000026380000000000000000000 (by decide)
    (leaf 14 0x6000000000480000000005600000000026380000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x70000000104a0000000005600000000026390000000000000000000 (by decide) (by decide +kernel))))))))
    (central 0x4000000000500000000005000000000026400000000000000000000 (by decide)))
    (branch 7 0x4000000004400000000005800000000026800000000000000000000 (by decide)
    (central 0x4000000002400000000005800000000026800000000000000000000 (by decide))
    (central 0x5000000002500000000005800000000026c00000000000000000000 (by decide))))
    (forced 6 0x4000000001600000000005000000000027000000000000000000000 (by decide)
    (branch 7 0x4000000000600000000005000000000027000000000000000000000 (by decide)
    (central 0x4000000000600000000005000000000027000000000000000000000 (by decide))
    (central 0x5000000002700000000005000000000027400000000000000000000 (by decide)))))))
    (branch 3 0x2000000000000000000006000000000028000000000000000000000 (by decide)
    (branch 4 0x2000000000000000000006000000000028000000000000000000000 (by decide)
    (branch 5 0x2000000000000000000006000000000028000000000000000000000 (by decide)
    (branch 6 0x2000000000000000000006000000000028000000000000000000000 (by decide)
    (branch 7 0x2000000000000000000006000000000028000000000000000000000 (by decide)
    (branch 8 0x2000000000000000000006000000000028000000000000000000000 (by decide)
    (branch 9 0x2000000000000000000006000000000028000000000000000000000 (by decide)
    (leaf 10 0x2000000000000000000006000000000028000000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x3000000000080000000006000000000028100000000000000000000 (by decide) (by decide +kernel)))
    (branch 9 0x3000000000000000000006400000000028200000000000000000000 (by decide)
    (branch 10 0x3000000000000000000006400000000028200000000000000000000 (by decide)
    (leaf 11 0x3000000000000000000006400000000028200000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x4000000000000000000006600000000028280000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x4000000000080000000006400000000028300000000000000000000 (by decide)
    (leaf 11 0x4000000000080000000006400000000028300000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000001080000000006600000000028380000000000000000000 (by decide) (by decide +kernel)))))
    (branch 8 0x3000000000100000000006000000000028400000000000000000000 (by decide)
    (branch 9 0x3000000000100000000006000000000028400000000000000000000 (by decide)
    (leaf 10 0x3000000000100000000006000000000028400000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x4000000000180000000006000000000028500000000000000000000 (by decide)
    (leaf 11 0x4000000000180000000006000000000028500000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x5000000000180000000006200000000028580000000000000000000 (by decide)
    (leaf 12 0x5000000000180000000006200000000028580000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x60000000031c00000000062000000000285c0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 9 0x4000000000100000000006400000000028600000000000000000000 (by decide)
    (branch 10 0x4000000000100000000006400000000028600000000000000000000 (by decide)
    (leaf 11 0x4000000000100000000006400000000028600000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x5000000000100000000006600000000028680000000000000000000 (by decide)
    (leaf 12 0x5000000000100000000006600000000028680000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x60000000001400000000066000000000286c0000000000000000000 (by decide)
    (leaf 13 0x60000000001400000000066000000000286c0000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x70000000131400000000067000000000286e0000000000000000000 (by decide) (by decide +kernel)))))
    (forced 10 0x5000000001180000000006400000000028700000000000000000000 (by decide)
    (branch 11 0x5000000000180000000006400000000028700000000000000000000 (by decide)
    (leaf 12 0x5000000000180000000006400000000028700000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x60000000021c0000000006400000000028740000000000000000000 (by decide)
    (leaf 13 0x60000000011c0000000006400000000028740000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x70000000111c0000000006500000000028760000000000000000000 (by decide) (by decide +kernel))))))))
    (branch 7 0x3000000000000000000006800000000028800000000000000000000 (by decide)
    (branch 8 0x3000000000000000000006800000000028800000000000000000000 (by decide)
    (branch 9 0x3000000000000000000006800000000028800000000000000000000 (by decide)
    (branch 10 0x3000000000000000000006800000000028800000000000000000000 (by decide)
    (leaf 11 0x3000000000000000000006800000000028800000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x4000000008000000000006a00000000028880000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x4000000000080000000006800000000028900000000000000000000 (by decide)
    (leaf 11 0x4000000000080000000006800000000028900000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000008080000000006a00000000028980000000000000000000 (by decide) (by decide +kernel))))
    (branch 9 0x4000000000000000000006c00000000028a00000000000000000000 (by decide)
    (branch 10 0x4000000000000000000006c00000000028a00000000000000000000 (by decide)
    (branch 11 0x4000000000000000000006c00000000028a00000000000000000000 (by decide)
    (leaf 12 0x4000000000000000000006c00000000028a00000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x5000000000040000000006c00000000028a40000000000000000000 (by decide) (by decide +kernel)))
    (branch 11 0x500000000a000000000006e00000000028a80000000000000000000 (by decide)
    (leaf 12 0x5000000005000000000006e00000000028a80000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x6000000005040000000006e00000000028ac0000000000000000000 (by decide) (by decide +kernel))))
    (branch 10 0x5000000000080000000006c00000000028b00000000000000000000 (by decide)
    (branch 11 0x5000000000080000000006c00000000028b00000000000000000000 (by decide)
    (branch 12 0x5000000000080000000006c00000000028b00000000000000000000 (by decide)
    (leaf 13 0x5000000000080000000006c00000000028b00000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x6000000024080000000006d00000000028b20000000000000000000 (by decide) (by decide +kernel)))
    (branch 12 0x60000000000c0000000006c00000000028b40000000000000000000 (by decide)
    (leaf 13 0x60000000000c0000000006c00000000028b40000000000000000000 (by decide) (by decide +kernel))
    (branch 13 0x70000000240c0000000006d00000000028b60000000000000000000 (by decide)
    (leaf 14 0x70000000120c0000000006d00000000028b60000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x80000000130e0000000006d00000000028b70000000000000000000 (by decide) (by decide +kernel)))))
    (forced 11 0x600000000b080000000006e00000000028b80000000000000000000 (by decide)
    (forced 12 0x6000000005080000000006e00000000028b80000000000000000000 (by decide)
    (branch 13 0x6000000002080000000006e00000000028b80000000000000000000 (by decide)
    (leaf 14 0x6000000001080000000006e00000000028b80000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x70000000010a0000000006e00000000028b90000000000000000000 (by decide) (by decide +kernel))))))))
    (central 0x4000000000100000000006800000000028c00000000000000000000 (by decide))))
    (branch 6 0x3000000000200000000006000000000029000000000000000000000 (by decide)
    (branch 7 0x3000000000200000000006000000000029000000000000000000000 (by decide)
    (branch 8 0x3000000000200000000006000000000029000000000000000000000 (by decide)
    (branch 9 0x3000000000200000000006000000000029000000000000000000000 (by decide)
    (branch 10 0x3000000000200000000006000000000029000000000000000000000 (by decide)
    (leaf 11 0x3000000000200000000006000000000029000000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x4000000010200000000006200000000029080000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x4000000000280000000006000000000029100000000000000000000 (by decide)
    (branch 11 0x4000000000280000000006000000000029100000000000000000000 (by decide)
    (leaf 12 0x4000000000280000000006000000000029100000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x50000000002c0000000006000000000029140000000000000000000 (by decide) (by decide +kernel)))
    (branch 11 0x5000000010280000000006200000000029180000000000000000000 (by decide)
    (leaf 12 0x5000000008280000000006200000000029180000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x60000000092c00000000062000000000291c0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 9 0x4000000004200000000006400000000029200000000000000000000 (by decide)
    (branch 10 0x4000000002200000000006400000000029200000000000000000000 (by decide)
    (leaf 11 0x4000000001200000000006400000000029200000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000011200000000006600000000029280000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x5000000002280000000006400000000029300000000000000000000 (by decide)
    (forced 11 0x5000000001280000000006400000000029300000000000000000000 (by decide)
    (branch 12 0x5000000000280000000006400000000029300000000000000000000 (by decide)
    (leaf 13 0x5000000000280000000006400000000029300000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x6000000000280000000006500000000029320000000000000000000 (by decide) (by decide +kernel))))
    (forced 11 0x6000000011280000000006600000000029380000000000000000000 (by decide)
    (branch 12 0x6000000008280000000006600000000029380000000000000000000 (by decide)
    (leaf 13 0x6000000004280000000006600000000029380000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x70000000062800000000067000000000293a0000000000000000000 (by decide) (by decide +kernel)))))))
    (central 0x4000000000300000000006000000000029400000000000000000000 (by decide)))
    (branch 7 0x4000000000200000000006800000000029800000000000000000000 (by decide)
    (central 0x4000000000200000000006800000000029800000000000000000000 (by decide))
    (central 0x5000000001300000000006800000000029c00000000000000000000 (by decide)))))
    (branch 5 0x300000000200000000000700000000002a000000000000000000000 (by decide)
    (forced 6 0x300000000100000000000700000000002a000000000000000000000 (by decide)
    (branch 7 0x300000000000000000000700000000002a000000000000000000000 (by decide)
    (branch 8 0x300000000000000000000700000000002a000000000000000000000 (by decide)
    (branch 9 0x300000000000000000000700000000002a000000000000000000000 (by decide)
    (branch 10 0x300000000000000000000700000000002a000000000000000000000 (by decide)
    (leaf 11 0x300000000000000000000700000000002a000000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x400000000000000000000720000000002a080000000000000000000 (by decide)
    (leaf 12 0x400000000000000000000720000000002a080000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x500000000004000000000720000000002a0c0000000000000000000 (by decide) (by decide +kernel))))
    (branch 10 0x400000000008000000000700000000002a100000000000000000000 (by decide)
    (branch 11 0x400000000008000000000700000000002a100000000000000000000 (by decide)
    (leaf 12 0x400000000008000000000700000000002a100000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x50000000000c000000000700000000002a140000000000000000000 (by decide) (by decide +kernel)))
    (branch 11 0x500000000008000000000720000000002a180000000000000000000 (by decide)
    (branch 12 0x500000000008000000000720000000002a180000000000000000000 (by decide)
    (leaf 13 0x500000000008000000000720000000002a180000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x600000000008000000000730000000002a1a0000000000000000000 (by decide) (by decide +kernel)))
    (leaf 12 0x60000000010c000000000720000000002a1c0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 9 0x400000000800000000000740000000002a200000000000000000000 (by decide)
    (branch 10 0x400000000400000000000740000000002a200000000000000000000 (by decide)
    (leaf 11 0x400000000200000000000740000000002a200000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x500000000200000000000760000000002a280000000000000000000 (by decide)
    (leaf 12 0x500000000100000000000760000000002a280000000000000000000 (by decide) (by decide +kernel))
    (forced 12 0x600000000104000000000760000000002a2c0000000000000000000 (by decide)
    (branch 13 0x600000000004000000000760000000002a2c0000000000000000000 (by decide)
    (leaf 14 0x600000000004000000000760000000002a2c0000000000000000000 (by decide) (by decide +kernel))
    (branch 14 0x700000000006000000000760000000002a2d0000000000000000000 (by decide)
    (leaf 15 0x700000000006000000000760000000002a2d0000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x800000002406000000000768000000002a2d8000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 10 0x500000000408000000000740000000002a300000000000000000000 (by decide)
    (branch 11 0x500000000208000000000740000000002a300000000000000000000 (by decide)
    (leaf 12 0x500000000108000000000740000000002a300000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x60000000010c000000000740000000002a340000000000000000000 (by decide) (by decide +kernel)))
    (forced 11 0x600000000308000000000760000000002a380000000000000000000 (by decide)
    (forced 12 0x600000000108000000000760000000002a380000000000000000000 (by decide)
    (branch 13 0x600000000008000000000760000000002a380000000000000000000 (by decide)
    (leaf 14 0x600000000008000000000760000000002a380000000000000000000 (by decide) (by decide +kernel))
    (branch 14 0x70000000000a000000000760000000002a390000000000000000000 (by decide)
    (leaf 15 0x70000000000a000000000760000000002a390000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x80000000300a000000000768000000002a398000000000000000000 (by decide) (by decide +kernel)))))))))
    (central 0x400000000010000000000700000000002a400000000000000000000 (by decide))))
    (forced 6 0x400000000120000000000700000000002b000000000000000000000 (by decide)
    (branch 7 0x400000000020000000000700000000002b000000000000000000000 (by decide)
    (central 0x400000000020000000000700000000002b000000000000000000000 (by decide))
    (central 0x500000000030000000000700000000002b400000000000000000000 (by decide))))))
    (branch 4 0x300000000040000000000600000000002c000000000000000000000 (by decide)
    (branch 5 0x300000000040000000000600000000002c000000000000000000000 (by decide)
    (branch 6 0x300000000040000000000600000000002c000000000000000000000 (by decide)
    (branch 7 0x300000000040000000000600000000002c000000000000000000000 (by decide)
    (branch 8 0x300000000040000000000600000000002c000000000000000000000 (by decide)
    (branch 9 0x300000000040000000000600000000002c000000000000000000000 (by decide)
    (branch 10 0x300000000040000000000600000000002c000000000000000000000 (by decide)
    (leaf 11 0x300000000040000000000600000000002c000000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x400000000040000000000620000000002c080000000000000000000 (by decide)
    (leaf 12 0x400000000040000000000620000000002c080000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x500000000044000000000620000000002c0c0000000000000000000 (by decide) (by decide +kernel))))
    (branch 10 0x400000000048000000000600000000002c100000000000000000000 (by decide)
    (branch 11 0x400000000048000000000600000000002c100000000000000000000 (by decide)
    (leaf 12 0x400000000048000000000600000000002c100000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x50000000004c000000000600000000002c140000000000000000000 (by decide)
    (leaf 13 0x50000000004c000000000600000000002c140000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x60000000004c000000000610000000002c160000000000000000000 (by decide) (by decide +kernel))))
    (branch 11 0x500000000048000000000620000000002c180000000000000000000 (by decide)
    (branch 12 0x500000000048000000000620000000002c180000000000000000000 (by decide)
    (leaf 13 0x500000000048000000000620000000002c180000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x600000000048000000000630000000002c1a0000000000000000000 (by decide) (by decide +kernel)))
    (leaf 12 0x60000000014c000000000620000000002c1c0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 9 0x400000000040000000000640000000002c200000000000000000000 (by decide)
    (branch 10 0x400000000040000000000640000000002c200000000000000000000 (by decide)
    (branch 11 0x400000000040000000000640000000002c200000000000000000000 (by decide)
    (leaf 12 0x400000000040000000000640000000002c200000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x500000000044000000000640000000002c240000000000000000000 (by decide) (by decide +kernel)))
    (branch 11 0x500000000040000000000660000000002c280000000000000000000 (by decide)
    (branch 12 0x500000000040000000000660000000002c280000000000000000000 (by decide)
    (leaf 13 0x500000000040000000000660000000002c280000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x600000000240000000000670000000002c2a0000000000000000000 (by decide) (by decide +kernel)))
    (branch 12 0x600000000044000000000660000000002c2c0000000000000000000 (by decide)
    (leaf 13 0x600000000044000000000660000000002c2c0000000000000000000 (by decide) (by decide +kernel))
    (forced 13 0x700000000344000000000670000000002c2e0000000000000000000 (by decide)
    (forced 14 0x700000000144000000000670000000002c2e0000000000000000000 (by decide)
    (branch 15 0x700000000044000000000670000000002c2e0000000000000000000 (by decide)
    (leaf 16 0x700000000044000000000670000000002c2e0000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0x800000000045000000000670000000002c2e4000000000000000000 (by decide) (by decide +kernel))))))))
    (branch 10 0x500000000048000000000640000000002c300000000000000000000 (by decide)
    (branch 11 0x500000000048000000000640000000002c300000000000000000000 (by decide)
    (branch 12 0x500000000048000000000640000000002c300000000000000000000 (by decide)
    (leaf 13 0x500000000048000000000640000000002c300000000000000000000 (by decide) (by decide +kernel))
    (branch 13 0x600000000048000000000650000000002c320000000000000000000 (by decide)
    (leaf 14 0x600000000048000000000650000000002c320000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x70000000104a000000000650000000002c330000000000000000000 (by decide) (by decide +kernel))))
    (branch 12 0x60000000004c000000000640000000002c340000000000000000000 (by decide)
    (leaf 13 0x60000000004c000000000640000000002c340000000000000000000 (by decide) (by decide +kernel))
    (branch 13 0x70000000004c000000000650000000002c360000000000000000000 (by decide)
    (branch 14 0x70000000004c000000000650000000002c360000000000000000000 (by decide)
    (branch 15 0x70000000004c000000000650000000002c360000000000000000000 (by decide)
    (leaf 16 0x70000000004c000000000650000000002c360000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0x80000000244d000000000650000000002c364000000000000000000 (by decide) (by decide +kernel)))
    (leaf 15 0x80000000244c000000000658000000002c368000000000000000000 (by decide) (by decide +kernel)))
    (leaf 14 0x80000000134e000000000650000000002c370000000000000000000 (by decide) (by decide +kernel)))))
    (forced 11 0x600000000148000000000660000000002c380000000000000000000 (by decide)
    (branch 12 0x600000000048000000000660000000002c380000000000000000000 (by decide)
    (branch 13 0x600000000048000000000660000000002c380000000000000000000 (by decide)
    (leaf 14 0x600000000048000000000660000000002c380000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x70000000104a000000000660000000002c390000000000000000000 (by decide) (by decide +kernel)))
    (branch 13 0x700000000248000000000670000000002c3a0000000000000000000 (by decide)
    (leaf 14 0x700000000148000000000670000000002c3a0000000000000000000 (by decide) (by decide +kernel))
    (forced 14 0x80000000114a000000000670000000002c3b0000000000000000000 (by decide)
    (branch 15 0x80000000084a000000000670000000002c3b0000000000000000000 (by decide)
    (leaf 16 0x80000000044a000000000670000000002c3b0000000000000000000 (by decide) (by decide +kernel))
    (branch 16 0x90000000244b000000000670000000002c3b4000000000000000000 (by decide)
    (leaf 17 0x90000000124b000000000670000000002c3b4000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0xa0000000de4b000000000674000000002c3b6000000000000000000 (by decide) (by decide +kernel)))))))))))
    (central 0x400000000050000000000600000000002c400000000000000000000 (by decide)))
    (branch 7 0x400000000440000000000680000000002c800000000000000000000 (by decide)
    (central 0x400000000240000000000680000000002c800000000000000000000 (by decide))
    (central 0x500000000250000000000680000000002cc00000000000000000000 (by decide))))
    (branch 6 0x400000000060000000000600000000002d000000000000000000000 (by decide)
    (branch 7 0x400000000060000000000600000000002d000000000000000000000 (by decide)
    (central 0x400000000060000000000600000000002d000000000000000000000 (by decide))
    (central 0x500000000270000000000600000000002d400000000000000000000 (by decide)))
    (branch 7 0x500000000460000000000680000000002d800000000000000000000 (by decide)
    (central 0x500000000260000000000680000000002d800000000000000000000 (by decide))
    (forced 8 0x600000000370000000000680000000002dc00000000000000000000 (by decide)
    (forced 9 0x600000000170000000000680000000002dc00000000000000000000 (by decide)
    (branch 10 0x600000000070000000000680000000002dc00000000000000000000 (by decide)
    (branch 11 0x600000000070000000000680000000002dc00000000000000000000 (by decide)
    (branch 12 0x600000000070000000000680000000002dc00000000000000000000 (by decide)
    (branch 13 0x600000000070000000000680000000002dc00000000000000000000 (by decide)
    (branch 14 0x600000000070000000000680000000002dc00000000000000000000 (by decide)
    (branch 15 0x600000000070000000000680000000002dc00000000000000000000 (by decide)
    (leaf 16 0x600000000070000000000680000000002dc00000000000000000000 (by decide) (by decide +kernel))
    (branch 16 0x700000000071000000000680000000002dc04000000000000000000 (by decide)
    (leaf 17 0x700000000071000000000680000000002dc04000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x800000000071000000000684000000002dc06000000000000000000 (by decide) (by decide +kernel))))
    (branch 15 0x700000004070000000000688000000002dc08000000000000000000 (by decide)
    (leaf 16 0x700000002070000000000688000000002dc08000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0x800000002071000000000688000000002dc0c000000000000000000 (by decide) (by decide +kernel))))
    (branch 14 0x700000000072000000000680000000002dc10000000000000000000 (by decide)
    (branch 15 0x700000000072000000000680000000002dc10000000000000000000 (by decide)
    (branch 16 0x700000000072000000000680000000002dc10000000000000000000 (by decide)
    (leaf 17 0x700000000072000000000680000000002dc10000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x800000000072000000000684000000002dc12000000000000000000 (by decide) (by decide +kernel)))
    (branch 16 0x800000000073000000000680000000002dc14000000000000000000 (by decide)
    (branch 17 0x800000000073000000000680000000002dc14000000000000000000 (by decide)
    (leaf 18 0x800000000073000000000680000000002dc14000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0x900000000273800000000680000000002dc15000000000000000000 (by decide) (by decide +kernel)))
    (branch 17 0x900000000073000000000684000000002dc16000000000000000000 (by decide)
    (leaf 18 0x900000000073000000000684000000002dc16000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0xa00000000373800000000684000000002dc17000000000000000000 (by decide) (by decide +kernel)))))
    (branch 15 0x800000004072000000000688000000002dc18000000000000000000 (by decide)
    (leaf 16 0x800000002072000000000688000000002dc18000000000000000000 (by decide) (by decide +kernel))
    (forced 16 0x900000002173000000000688000000002dc1c000000000000000000 (by decide)
    (branch 17 0x900000001073000000000688000000002dc1c000000000000000000 (by decide)
    (leaf 18 0x900000000873000000000688000000002dc1c000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0xa00000000a73800000000688000000002dc1d000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 13 0x700000003070000000000690000000002dc20000000000000000000 (by decide)
    (branch 14 0x700000001870000000000690000000002dc20000000000000000000 (by decide)
    (branch 15 0x700000000c70000000000690000000002dc20000000000000000000 (by decide)
    (leaf 16 0x700000000670000000000690000000002dc20000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0x800000000671000000000690000000002dc24000000000000000000 (by decide) (by decide +kernel)))
    (branch 15 0x800000004c70000000000698000000002dc28000000000000000000 (by decide)
    (leaf 16 0x800000002670000000000698000000002dc28000000000000000000 (by decide) (by decide +kernel))
    (branch 16 0x900000002671000000000698000000002dc2c000000000000000000 (by decide)
    (leaf 17 0x900000001371000000000698000000002dc2c000000000000000000 (by decide) (by decide +kernel))
    (forced 17 0xa0000000137100000000069c000000002dc2e000000000000000000 (by decide)
    (forced 18 0xa0000000097100000000069c000000002dc2e000000000000000000 (by decide)
    (branch 19 0xa0000000047100000000069c000000002dc2e000000000000000000 (by decide)
    (leaf 20 0xa0000000027100000000069c000000002dc2e000000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xb0000000427140000000069c000000002dc2e400000000000000000 (by decide) (by decide +kernel))))))))
    (branch 14 0x800000001872000000000690000000002dc30000000000000000000 (by decide)
    (branch 15 0x800000000c72000000000690000000002dc30000000000000000000 (by decide)
    (leaf 16 0x800000000672000000000690000000002dc30000000000000000000 (by decide) (by decide +kernel))
    (branch 16 0x900000000673000000000690000000002dc34000000000000000000 (by decide)
    (leaf 17 0x900000000373000000000690000000002dc34000000000000000000 (by decide) (by decide +kernel))
    (forced 17 0xa00000000373000000000694000000002dc36000000000000000000 (by decide)
    (forced 18 0xa00000000173000000000694000000002dc36000000000000000000 (by decide)
    (branch 19 0xa00000000073000000000694000000002dc36000000000000000000 (by decide)
    (leaf 20 0xa00000000073000000000694000000002dc36000000000000000000 (by decide) (by decide +kernel))
    (branch 20 0xb00000006473400000000694000000002dc36400000000000000000 (by decide)
    (leaf 21 0xb00000003273400000000694000000002dc36400000000000000000 (by decide) (by decide +kernel))
    (branch 21 0xc00000007a73400000000695000000002dc36600000000000000000 (by decide)
    (leaf 22 0xc00000003d73400000000695000000002dc36600000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xd0000001bd73600000000695000000002dc36700000000000000000 (by decide) (by decide +kernel)))))))))
    (forced 15 0x900000004d72000000000698000000002dc38000000000000000000 (by decide)
    (branch 16 0x900000002672000000000698000000002dc38000000000000000000 (by decide)
    (leaf 17 0x900000001372000000000698000000002dc38000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0xa0000000137200000000069c000000002dc3a000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 12 0x700000000874000000000680000000002dc40000000000000000000 (by decide)
    (branch 13 0x700000000474000000000680000000002dc40000000000000000000 (by decide)
    (branch 14 0x700000000274000000000680000000002dc40000000000000000000 (by decide)
    (forced 15 0x700000000174000000000680000000002dc40000000000000000000 (by decide)
    (branch 16 0x700000000074000000000680000000002dc40000000000000000000 (by decide)
    (branch 17 0x700000000074000000000680000000002dc40000000000000000000 (by decide)
    (leaf 18 0x700000000074000000000680000000002dc40000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0x800000002074800000000680000000002dc41000000000000000000 (by decide) (by decide +kernel)))
    (leaf 17 0x800000001074000000000684000000002dc42000000000000000000 (by decide) (by decide +kernel))))
    (forced 15 0x800000004174000000000688000000002dc48000000000000000000 (by decide)
    (branch 16 0x800000002074000000000688000000002dc48000000000000000000 (by decide)
    (leaf 17 0x800000001074000000000688000000002dc48000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x90000000107400000000068c000000002dc4a000000000000000000 (by decide) (by decide +kernel)))))
    (branch 14 0x800000000276000000000680000000002dc50000000000000000000 (by decide)
    (forced 15 0x800000000176000000000680000000002dc50000000000000000000 (by decide)
    (branch 16 0x800000000076000000000680000000002dc50000000000000000000 (by decide)
    (branch 17 0x800000000076000000000680000000002dc50000000000000000000 (by decide)
    (leaf 18 0x800000000076000000000680000000002dc50000000000000000000 (by decide) (by decide +kernel))
    (branch 18 0x900000002076800000000680000000002dc51000000000000000000 (by decide)
    (leaf 19 0x900000001076800000000680000000002dc51000000000000000000 (by decide) (by decide +kernel))
    (branch 19 0xa00000001076800000000682000000002dc51800000000000000000 (by decide)
    (leaf 20 0xa00000000876800000000682000000002dc51800000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xb0000000a976c00000000682000000002dc51c00000000000000000 (by decide) (by decide +kernel)))))
    (branch 17 0x900000001076000000000684000000002dc52000000000000000000 (by decide)
    (leaf 18 0x900000000876000000000684000000002dc52000000000000000000 (by decide) (by decide +kernel))
    (branch 18 0xa00000002876800000000684000000002dc53000000000000000000 (by decide)
    (leaf 19 0xa00000001476800000000684000000002dc53000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xb00000001576800000000686000000002dc53800000000000000000 (by decide) (by decide +kernel))))))
    (forced 15 0x900000004176000000000688000000002dc58000000000000000000 (by decide)
    (branch 16 0x900000002076000000000688000000002dc58000000000000000000 (by decide)
    (branch 17 0x900000001076000000000688000000002dc58000000000000000000 (by decide)
    (leaf 18 0x900000000876000000000688000000002dc58000000000000000000 (by decide) (by decide +kernel))
    (branch 18 0xa00000002c76800000000688000000002dc59000000000000000000 (by decide)
    (leaf 19 0xa00000001676800000000688000000002dc59000000000000000000 (by decide) (by decide +kernel))
    (branch 19 0xb0000000167680000000068a000000002dc59800000000000000000 (by decide)
    (leaf 20 0xb00000000b7680000000068a000000002dc59800000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xc0000000ab76c0000000068a000000002dc59c00000000000000000 (by decide) (by decide +kernel)))))
    (branch 17 0xa0000000107600000000068c000000002dc5a000000000000000000 (by decide)
    (branch 18 0xa0000000087600000000068c000000002dc5a000000000000000000 (by decide)
    (leaf 19 0xa0000000047600000000068c000000002dc5a000000000000000000 (by decide) (by decide +kernel))
    (branch 19 0xb0000000067600000000068e000000002dc5a800000000000000000 (by decide)
    (leaf 20 0xb0000000037600000000068e000000002dc5a800000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xc0000000a77640000000068e000000002dc5ac00000000000000000 (by decide) (by decide +kernel))))
    (branch 18 0xb00000002c7680000000068c000000002dc5b000000000000000000 (by decide)
    (leaf 19 0xb0000000167680000000068c000000002dc5b000000000000000000 (by decide) (by decide +kernel))
    (forced 19 0xc0000000177680000000068e000000002dc5b800000000000000000 (by decide)
    (forced 20 0xc00000000b7680000000068e000000002dc5b800000000000000000 (by decide)
    (forced 21 0xc0000000057680000000068e000000002dc5b800000000000000000 (by decide)
    (branch 22 0xc0000000027680000000068e000000002dc5b800000000000000000 (by decide)
    (forced 23 0xc0000000017680000000068e000000002dc5b800000000000000000 (by decide)
    (branch 24 0xc0000000007680000000068e000000002dc5b800000000000000000 (by decide)
    (leaf 25 0xc0000000007680000000068e000000002dc5b800000000000000000 (by decide) (by decide +kernel))
    (leaf 25 0xd0000004007680000000068e400000002dc5b820000000000000000 (by decide) (by decide +kernel))))
    (leaf 23 0xd0000004897680000000068e800000002dc5b880000000000000000 (by decide) (by decide +kernel))))))))))))
    (branch 13 0x800000003474000000000690000000002dc60000000000000000000 (by decide)
    (branch 14 0x800000001a74000000000690000000002dc60000000000000000000 (by decide)
    (forced 15 0x800000000d74000000000690000000002dc60000000000000000000 (by decide)
    (branch 16 0x800000000674000000000690000000002dc60000000000000000000 (by decide)
    (leaf 17 0x800000000374000000000690000000002dc60000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x900000001374000000000694000000002dc62000000000000000000 (by decide) (by decide +kernel))))
    (forced 15 0x900000004d74000000000698000000002dc68000000000000000000 (by decide)
    (branch 16 0x900000002674000000000698000000002dc68000000000000000000 (by decide)
    (leaf 17 0x900000001374000000000698000000002dc68000000000000000000 (by decide) (by decide +kernel))
    (forced 17 0xa0000000137400000000069c000000002dc6a000000000000000000 (by decide)
    (forced 18 0xa0000000097400000000069c000000002dc6a000000000000000000 (by decide)
    (branch 19 0xa0000000047400000000069c000000002dc6a000000000000000000 (by decide)
    (branch 20 0xa0000000027400000000069c000000002dc6a000000000000000000 (by decide)
    (leaf 21 0xa0000000017400000000069c000000002dc6a000000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xb0000001097400000000069d000000002dc6a200000000000000000 (by decide) (by decide +kernel)))
    (leaf 20 0xb0000000c27440000000069c000000002dc6a400000000000000000 (by decide) (by decide +kernel))))))))
    (forced 14 0x900000001b76000000000690000000002dc70000000000000000000 (by decide)
    (forced 15 0x900000000d76000000000690000000002dc70000000000000000000 (by decide)
    (branch 16 0x900000000676000000000690000000002dc70000000000000000000 (by decide)
    (forced 17 0x900000000376000000000690000000002dc70000000000000000000 (by decide)
    (forced 18 0x900000000176000000000690000000002dc70000000000000000000 (by decide)
    (branch 19 0x900000000076000000000690000000002dc70000000000000000000 (by decide)
    (leaf 20 0x900000000076000000000690000000002dc70000000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xa0000000e076400000000690000000002dc70400000000000000000 (by decide) (by decide +kernel)))))
    (forced 17 0xa00000001376000000000694000000002dc72000000000000000000 (by decide)
    (forced 18 0xa00000000976000000000694000000002dc72000000000000000000 (by decide)
    (branch 19 0xa00000000476000000000694000000002dc72000000000000000000 (by decide)
    (leaf 20 0xa00000000276000000000694000000002dc72000000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xb0000000e676400000000694000000002dc72400000000000000000 (by decide) (by decide +kernel)))))))))))
    (branch 11 0x7000000018700000000006a0000000002dc80000000000000000000 (by decide)
    (branch 12 0x700000000c700000000006a0000000002dc80000000000000000000 (by decide)
    (branch 13 0x7000000006700000000006a0000000002dc80000000000000000000 (by decide)
    (forced 14 0x7000000003700000000006a0000000002dc80000000000000000000 (by decide)
    (forced 15 0x7000000001700000000006a0000000002dc80000000000000000000 (by decide)
    (branch 16 0x7000000000700000000006a0000000002dc80000000000000000000 (by decide)
    (branch 17 0x7000000000700000000006a0000000002dc80000000000000000000 (by decide)
    (leaf 18 0x7000000000700000000006a0000000002dc80000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0x8000000040708000000006a0000000002dc81000000000000000000 (by decide) (by decide +kernel)))
    (branch 17 0x8000000000700000000006a4000000002dc82000000000000000000 (by decide)
    (leaf 18 0x8000000000700000000006a4000000002dc82000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0x9000000040708000000006a4000000002dc83000000000000000000 (by decide) (by decide +kernel))))))
    (forced 14 0x8000000007720000000006a0000000002dc90000000000000000000 (by decide)
    (forced 15 0x8000000003720000000006a0000000002dc90000000000000000000 (by decide)
    (forced 16 0x8000000001720000000006a0000000002dc90000000000000000000 (by decide)
    (branch 17 0x8000000000720000000006a0000000002dc90000000000000000000 (by decide)
    (leaf 18 0x8000000000720000000006a0000000002dc90000000000000000000 (by decide) (by decide +kernel))
    (branch 18 0x9000000040728000000006a0000000002dc91000000000000000000 (by decide)
    (leaf 19 0x9000000020728000000006a0000000002dc91000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xa0000000a0728000000006a2000000002dc91800000000000000000 (by decide) (by decide +kernel))))))))
    (branch 13 0x8000000036700000000006b0000000002dca0000000000000000000 (by decide)
    (forced 14 0x800000001b700000000006b0000000002dca0000000000000000000 (by decide)
    (forced 15 0x800000000d700000000006b0000000002dca0000000000000000000 (by decide)
    (branch 16 0x8000000006700000000006b0000000002dca0000000000000000000 (by decide)
    (forced 17 0x8000000003700000000006b0000000002dca0000000000000000000 (by decide)
    (forced 18 0x8000000001700000000006b0000000002dca0000000000000000000 (by decide)
    (branch 19 0x8000000000700000000006b0000000002dca0000000000000000000 (by decide)
    (leaf 20 0x8000000000700000000006b0000000002dca0000000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0x9000000040704000000006b0000000002dca0400000000000000000 (by decide) (by decide +kernel)))))
    (forced 17 0x9000000003700000000006b4000000002dca2000000000000000000 (by decide)
    (forced 18 0x9000000001700000000006b4000000002dca2000000000000000000 (by decide)
    (branch 19 0x9000000000700000000006b4000000002dca2000000000000000000 (by decide)
    (leaf 20 0x9000000000700000000006b4000000002dca2000000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xa000000040704000000006b4000000002dca2400000000000000000 (by decide) (by decide +kernel))))))))
    (forced 14 0x900000001f720000000006b0000000002dcb0000000000000000000 (by decide)
    (forced 15 0x900000000f720000000006b0000000002dcb0000000000000000000 (by decide)
    (forced 16 0x9000000007720000000006b0000000002dcb0000000000000000000 (by decide)
    (forced 17 0x9000000003720000000006b0000000002dcb0000000000000000000 (by decide)
    (forced 18 0x9000000001720000000006b0000000002dcb0000000000000000000 (by decide)
    (branch 19 0x9000000000720000000006b0000000002dcb0000000000000000000 (by decide)
    (branch 20 0x9000000000720000000006b0000000002dcb0000000000000000000 (by decide)
    (leaf 21 0x9000000000720000000006b0000000002dcb0000000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xa000000240720000000006b1000000002dcb0200000000000000000 (by decide) (by decide +kernel)))
    (leaf 20 0xa000000060724000000006b0000000002dcb0400000000000000000 (by decide) (by decide +kernel))))))))))
    (branch 12 0x800000000c740000000006a0000000002dcc0000000000000000000 (by decide)
    (branch 13 0x8000000006740000000006a0000000002dcc0000000000000000000 (by decide)
    (forced 14 0x8000000003740000000006a0000000002dcc0000000000000000000 (by decide)
    (forced 15 0x8000000001740000000006a0000000002dcc0000000000000000000 (by decide)
    (branch 16 0x8000000000740000000006a0000000002dcc0000000000000000000 (by decide)
    (branch 17 0x8000000000740000000006a0000000002dcc0000000000000000000 (by decide)
    (branch 18 0x8000000000740000000006a0000000002dcc0000000000000000000 (by decide)
    (branch 19 0x8000000000740000000006a0000000002dcc0000000000000000000 (by decide)
    (leaf 20 0x8000000000740000000006a0000000002dcc0000000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0x9000000080744000000006a0000000002dcc0400000000000000000 (by decide) (by decide +kernel)))
    (branch 19 0x9000000080740000000006a2000000002dcc0800000000000000000 (by decide)
    (leaf 20 0x9000000040740000000006a2000000002dcc0800000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xa0000000c0744000000006a2000000002dcc0c00000000000000000 (by decide) (by decide +kernel))))
    (branch 18 0x9000000060748000000006a0000000002dcc1000000000000000000 (by decide)
    (leaf 19 0x9000000030748000000006a0000000002dcc1000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xa0000000b0748000000006a2000000002dcc1800000000000000000 (by decide) (by decide +kernel))))
    (branch 17 0x9000000010740000000006a4000000002dcc2000000000000000000 (by decide)
    (branch 18 0x9000000008740000000006a4000000002dcc2000000000000000000 (by decide)
    (branch 19 0x9000000004740000000006a4000000002dcc2000000000000000000 (by decide)
    (leaf 20 0x9000000002740000000006a4000000002dcc2000000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xa000000082744000000006a4000000002dcc2400000000000000000 (by decide) (by decide +kernel)))
    (branch 19 0xa000000084740000000006a6000000002dcc2800000000000000000 (by decide)
    (leaf 20 0xa000000042740000000006a6000000002dcc2800000000000000000 (by decide) (by decide +kernel))
    (branch 20 0xb0000000c2744000000006a6000000002dcc2c00000000000000000 (by decide)
    (leaf 21 0xb000000061744000000006a6000000002dcc2c00000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xc000000363744000000006a7000000002dcc2e00000000000000000 (by decide) (by decide +kernel)))))
    (leaf 18 0xa000000068748000000006a4000000002dcc3000000000000000000 (by decide) (by decide +kernel))))))
    (forced 14 0x9000000007760000000006a0000000002dcd0000000000000000000 (by decide)
    (forced 15 0x9000000003760000000006a0000000002dcd0000000000000000000 (by decide)
    (forced 16 0x9000000001760000000006a0000000002dcd0000000000000000000 (by decide)
    (branch 17 0x9000000000760000000006a0000000002dcd0000000000000000000 (by decide)
    (branch 18 0x9000000000760000000006a0000000002dcd0000000000000000000 (by decide)
    (branch 19 0x9000000000760000000006a0000000002dcd0000000000000000000 (by decide)
    (branch 20 0x9000000000760000000006a0000000002dcd0000000000000000000 (by decide)
    (branch 21 0x9000000000760000000006a0000000002dcd0000000000000000000 (by decide)
    (leaf 22 0x9000000000760000000006a0000000002dcd0000000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xa000000080762000000006a0000000002dcd0100000000000000000 (by decide) (by decide +kernel)))
    (leaf 21 0xa000000340760000000006a1000000002dcd0200000000000000000 (by decide) (by decide +kernel)))
    (leaf 20 0xa0000000a0764000000006a0000000002dcd0400000000000000000 (by decide) (by decide +kernel)))
    (branch 19 0xa000000080760000000006a2000000002dcd0800000000000000000 (by decide)
    (branch 20 0xa000000040760000000006a2000000002dcd0800000000000000000 (by decide)
    (branch 21 0xa000000020760000000006a2000000002dcd0800000000000000000 (by decide)
    (leaf 22 0xa000000010760000000006a2000000002dcd0800000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xb000000090762000000006a2000000002dcd0900000000000000000 (by decide) (by decide +kernel)))
    (leaf 21 0xb000000360760000000006a3000000002dcd0a00000000000000000 (by decide) (by decide +kernel)))
    (branch 20 0xb0000000e0764000000006a2000000002dcd0c00000000000000000 (by decide)
    (leaf 21 0xb000000070764000000006a2000000002dcd0c00000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xc000000371764000000006a3000000002dcd0e00000000000000000 (by decide) (by decide +kernel)))))
    (branch 18 0xa000000060768000000006a0000000002dcd1000000000000000000 (by decide)
    (branch 19 0xa000000030768000000006a0000000002dcd1000000000000000000 (by decide)
    (branch 20 0xa000000018768000000006a0000000002dcd1000000000000000000 (by decide)
    (leaf 21 0xa00000000c768000000006a0000000002dcd1000000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xb00000034c768000000006a1000000002dcd1200000000000000000 (by decide) (by decide +kernel)))
    (branch 20 0xb0000000b876c000000006a0000000002dcd1400000000000000000 (by decide)
    (leaf 21 0xb00000005c76c000000006a0000000002dcd1400000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xc00000035c76c000000006a1000000002dcd1600000000000000000 (by decide) (by decide +kernel))))
    (branch 19 0xb0000000b0768000000006a2000000002dcd1800000000000000000 (by decide)
    (branch 20 0xb000000058768000000006a2000000002dcd1800000000000000000 (by decide)
    (leaf 21 0xb00000002c768000000006a2000000002dcd1800000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xc00000036c768000000006a3000000002dcd1a00000000000000000 (by decide) (by decide +kernel)))
    (forced 20 0xc0000000f976c000000006a2000000002dcd1c00000000000000000 (by decide)
    (branch 21 0xc00000007c76c000000006a2000000002dcd1c00000000000000000 (by decide)
    (leaf 22 0xc00000003e76c000000006a2000000002dcd1c00000000000000000 (by decide) (by decide +kernel))
    (branch 22 0xd0000000be76e000000006a2000000002dcd1d00000000000000000 (by decide)
    (leaf 23 0xd00000005f76e000000006a2000000002dcd1d00000000000000000 (by decide) (by decide +kernel))
    (leaf 23 0xe00000045f76e000000006a2800000002dcd1d80000000000000000 (by decide) (by decide +kernel))))))))))))
    (forced 13 0x9000000037740000000006b0000000002dce0000000000000000000 (by decide)
    (forced 14 0x900000001b740000000006b0000000002dce0000000000000000000 (by decide)
    (forced 15 0x900000000d740000000006b0000000002dce0000000000000000000 (by decide)
    (branch 16 0x9000000006740000000006b0000000002dce0000000000000000000 (by decide)
    (forced 17 0x9000000003740000000006b0000000002dce0000000000000000000 (by decide)
    (forced 18 0x9000000001740000000006b0000000002dce0000000000000000000 (by decide)
    (branch 19 0x9000000000740000000006b0000000002dce0000000000000000000 (by decide)
    (branch 20 0x9000000000740000000006b0000000002dce0000000000000000000 (by decide)
    (branch 21 0x9000000000740000000006b0000000002dce0000000000000000000 (by decide)
    (branch 22 0x9000000000740000000006b0000000002dce0000000000000000000 (by decide)
    (leaf 23 0x9000000000740000000006b0000000002dce0000000000000000000 (by decide) (by decide +kernel))
    (leaf 23 0xa000000600740000000006b0800000002dce0080000000000000000 (by decide) (by decide +kernel)))
    (branch 22 0xa000000100742000000006b0000000002dce0100000000000000000 (by decide)
    (leaf 23 0xa000000080742000000006b0000000002dce0100000000000000000 (by decide) (by decide +kernel))
    (leaf 23 0xb000000680742000000006b0800000002dce0180000000000000000 (by decide) (by decide +kernel))))
    (branch 21 0xa000000300740000000006b1000000002dce0200000000000000000 (by decide)
    (leaf 22 0xa000000180740000000006b1000000002dce0200000000000000000 (by decide) (by decide +kernel))
    (branch 22 0xb000000180742000000006b1000000002dce0300000000000000000 (by decide)
    (leaf 23 0xb0000000c0742000000006b1000000002dce0300000000000000000 (by decide) (by decide +kernel))
    (leaf 23 0xc0000006c1742000000006b1800000002dce0380000000000000000 (by decide) (by decide +kernel)))))
    (branch 20 0xa0000000c0744000000006b0000000002dce0400000000000000000 (by decide)
    (branch 21 0xa000000060744000000006b0000000002dce0400000000000000000 (by decide)
    (leaf 22 0xa000000030744000000006b0000000002dce0400000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xb000000130746000000006b0000000002dce0500000000000000000 (by decide) (by decide +kernel)))
    (leaf 21 0xb000000360744000000006b1000000002dce0600000000000000000 (by decide) (by decide +kernel))))))
    (forced 17 0xa000000013740000000006b4000000002dce2000000000000000000 (by decide)
    (forced 18 0xa000000009740000000006b4000000002dce2000000000000000000 (by decide)
    (branch 19 0xa000000004740000000006b4000000002dce2000000000000000000 (by decide)
    (branch 20 0xa000000002740000000006b4000000002dce2000000000000000000 (by decide)
    (forced 21 0xa000000001740000000006b4000000002dce2000000000000000000 (by decide)
    (branch 22 0xa000000000740000000006b4000000002dce2000000000000000000 (by decide)
    (branch 23 0xa000000000740000000006b4000000002dce2000000000000000000 (by decide)
    (leaf 24 0xa000000000740000000006b4000000002dce2000000000000000000 (by decide) (by decide +kernel))
    (branch 24 0xb000000000741000000006b4000000002dce2040000000000000000 (by decide)
    (leaf 25 0xb000000000741000000006b4000000002dce2040000000000000000 (by decide) (by decide +kernel))
    (leaf 25 0xc000000800741000000006b4400000002dce2060000000000000000 (by decide) (by decide +kernel))))
    (leaf 23 0xb000000620740000000006b4800000002dce2080000000000000000 (by decide) (by decide +kernel))))
    (forced 21 0xb000000309740000000006b5000000002dce2200000000000000000 (by decide)
    (branch 22 0xb000000184740000000006b5000000002dce2200000000000000000 (by decide)
    (branch 23 0xb0000000c2740000000006b5000000002dce2200000000000000000 (by decide)
    (leaf 24 0xb000000061740000000006b5000000002dce2200000000000000000 (by decide) (by decide +kernel))
    (forced 24 0xc000000061741000000006b5000000002dce2240000000000000000 (by decide)
    (leaf 25 0xc000000030741000000006b5000000002dce2240000000000000000 (by decide) (by decide +kernel))))
    (leaf 23 0xc0000006e2740000000006b5800000002dce2280000000000000000 (by decide) (by decide +kernel)))))
    (branch 20 0xb0000000c2744000000006b4000000002dce2400000000000000000 (by decide)
    (forced 21 0xb000000061744000000006b4000000002dce2400000000000000000 (by decide)
    (branch 22 0xb000000030744000000006b4000000002dce2400000000000000000 (by decide)
    (branch 23 0xb000000018744000000006b4000000002dce2400000000000000000 (by decide)
    (leaf 24 0xb00000000c744000000006b4000000002dce2400000000000000000 (by decide) (by decide +kernel))
    (branch 24 0xc00000000c745000000006b4000000002dce2440000000000000000 (by decide)
    (leaf 25 0xc000000006745000000006b4000000002dce2440000000000000000 (by decide) (by decide +kernel))
    (leaf 25 0xd000000806745000000006b4400000002dce2460000000000000000 (by decide) (by decide +kernel))))
    (leaf 23 0xc00000063c744000000006b4800000002dce2480000000000000000 (by decide) (by decide +kernel))))
    (leaf 21 0xc000000369744000000006b5000000002dce2600000000000000000 (by decide) (by decide +kernel))))))))))))))))))
    (forced 5 0x400000000340000000000700000000002e000000000000000000000 (by decide)
    (forced 6 0x400000000140000000000700000000002e000000000000000000000 (by decide)
    (branch 7 0x400000000040000000000700000000002e000000000000000000000 (by decide)
    (central 0x400000000040000000000700000000002e000000000000000000000 (by decide))
    (central 0x500000000050000000000700000000002e400000000000000000000 (by decide))))))))
    (branch 2 0x2000000000800000000004000000000030000000000000000000000 (by decide)
    (branch 3 0x2000000000800000000004000000000030000000000000000000000 (by decide)
    (branch 4 0x2000000000800000000004000000000030000000000000000000000 (by decide)
    (branch 5 0x2000000000800000000004000000000030000000000000000000000 (by decide)
    (branch 6 0x2000000000800000000004000000000030000000000000000000000 (by decide)
    (branch 7 0x2000000000800000000004000000000030000000000000000000000 (by decide)
    (branch 8 0x2000000000800000000004000000000030000000000000000000000 (by decide)
    (branch 9 0x2000000000800000000004000000000030000000000000000000000 (by decide)
    (leaf 10 0x2000000000800000000004000000000030000000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x3000000000880000000004000000000030100000000000000000000 (by decide) (by decide +kernel)))
    (branch 9 0x3000000000800000000004400000000030200000000000000000000 (by decide)
    (leaf 10 0x3000000000800000000004400000000030200000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x4000000000880000000004400000000030300000000000000000000 (by decide)
    (leaf 11 0x4000000000880000000004400000000030300000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000001880000000004600000000030380000000000000000000 (by decide) (by decide +kernel)))))
    (branch 8 0x3000000000900000000004000000000030400000000000000000000 (by decide)
    (branch 9 0x3000000000900000000004000000000030400000000000000000000 (by decide)
    (branch 10 0x3000000000900000000004000000000030400000000000000000000 (by decide)
    (leaf 11 0x3000000000900000000004000000000030400000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x4000000000900000000004200000000030480000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x4000000000980000000004000000000030500000000000000000000 (by decide)
    (leaf 11 0x4000000000980000000004000000000030500000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x5000000000980000000004200000000030580000000000000000000 (by decide)
    (leaf 12 0x5000000000980000000004200000000030580000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x60000000039c00000000042000000000305c0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 9 0x4000000000900000000004400000000030600000000000000000000 (by decide)
    (branch 10 0x4000000000900000000004400000000030600000000000000000000 (by decide)
    (leaf 11 0x4000000000900000000004400000000030600000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x5000000000900000000004600000000030680000000000000000000 (by decide)
    (leaf 12 0x5000000000900000000004600000000030680000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x60000000009400000000046000000000306c0000000000000000000 (by decide)
    (leaf 13 0x60000000009400000000046000000000306c0000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x70000000039400000000047000000000306e0000000000000000000 (by decide) (by decide +kernel)))))
    (forced 10 0x5000000001980000000004400000000030700000000000000000000 (by decide)
    (branch 11 0x5000000000980000000004400000000030700000000000000000000 (by decide)
    (leaf 12 0x5000000000980000000004400000000030700000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x60000000029c0000000004400000000030740000000000000000000 (by decide)
    (leaf 13 0x60000000019c0000000004400000000030740000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x70000000019c0000000004500000000030760000000000000000000 (by decide) (by decide +kernel))))))))
    (branch 7 0x3000000000800000000004800000000030800000000000000000000 (by decide)
    (branch 8 0x3000000000800000000004800000000030800000000000000000000 (by decide)
    (branch 9 0x3000000000800000000004800000000030800000000000000000000 (by decide)
    (branch 10 0x3000000000800000000004800000000030800000000000000000000 (by decide)
    (leaf 11 0x3000000000800000000004800000000030800000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x4000000000800000000004a00000000030880000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x4000000000880000000004800000000030900000000000000000000 (by decide)
    (leaf 11 0x4000000000880000000004800000000030900000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x5000000000880000000004a00000000030980000000000000000000 (by decide)
    (leaf 12 0x5000000000880000000004a00000000030980000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x60000000118c0000000004a000000000309c0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 9 0x4000000000800000000004c00000000030a00000000000000000000 (by decide)
    (branch 10 0x4000000000800000000004c00000000030a00000000000000000000 (by decide)
    (leaf 11 0x4000000000800000000004c00000000030a00000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x5000000002800000000004e00000000030a80000000000000000000 (by decide)
    (leaf 12 0x5000000001800000000004e00000000030a80000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x6000000011840000000004e00000000030ac0000000000000000000 (by decide) (by decide +kernel))))
    (branch 10 0x5000000000880000000004c00000000030b00000000000000000000 (by decide)
    (branch 11 0x5000000000880000000004c00000000030b00000000000000000000 (by decide)
    (branch 12 0x5000000000880000000004c00000000030b00000000000000000000 (by decide)
    (leaf 13 0x5000000000880000000004c00000000030b00000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x6000000024880000000004d00000000030b20000000000000000000 (by decide) (by decide +kernel)))
    (branch 12 0x60000000108c0000000004c00000000030b40000000000000000000 (by decide)
    (leaf 13 0x60000000088c0000000004c00000000030b40000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x700000002c8c0000000004d00000000030b60000000000000000000 (by decide) (by decide +kernel))))
    (forced 11 0x6000000003880000000004e00000000030b80000000000000000000 (by decide)
    (forced 12 0x6000000001880000000004e00000000030b80000000000000000000 (by decide)
    (branch 13 0x6000000000880000000004e00000000030b80000000000000000000 (by decide)
    (leaf 14 0x6000000000880000000004e00000000030b80000000000000000000 (by decide) (by decide +kernel))
    (branch 14 0x70000000008a0000000004e00000000030b90000000000000000000 (by decide)
    (leaf 15 0x70000000008a0000000004e00000000030b90000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x80000000088a0000000004e80000000030b98000000000000000000 (by decide) (by decide +kernel)))))))))
    (central 0x4000000000900000000004800000000030c00000000000000000000 (by decide))))
    (branch 6 0x3000000000a00000000004000000000031000000000000000000000 (by decide)
    (branch 7 0x3000000000a00000000004000000000031000000000000000000000 (by decide)
    (branch 8 0x3000000000a00000000004000000000031000000000000000000000 (by decide)
    (branch 9 0x3000000000a00000000004000000000031000000000000000000000 (by decide)
    (branch 10 0x3000000000a00000000004000000000031000000000000000000000 (by decide)
    (leaf 11 0x3000000000a00000000004000000000031000000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x4000000010a00000000004200000000031080000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x4000000008a80000000004000000000031100000000000000000000 (by decide)
    (branch 11 0x4000000004a80000000004000000000031100000000000000000000 (by decide)
    (leaf 12 0x4000000002a80000000004000000000031100000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x5000000002ac0000000004000000000031140000000000000000000 (by decide) (by decide +kernel)))
    (leaf 11 0x5000000014a80000000004200000000031180000000000000000000 (by decide) (by decide +kernel))))
    (branch 9 0x4000000000a00000000004400000000031200000000000000000000 (by decide)
    (branch 10 0x4000000000a00000000004400000000031200000000000000000000 (by decide)
    (branch 11 0x4000000000a00000000004400000000031200000000000000000000 (by decide)
    (leaf 12 0x4000000000a00000000004400000000031200000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x5000000004a40000000004400000000031240000000000000000000 (by decide) (by decide +kernel)))
    (branch 11 0x5000000010a00000000004600000000031280000000000000000000 (by decide)
    (leaf 12 0x5000000008a00000000004600000000031280000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x600000000ca400000000046000000000312c0000000000000000000 (by decide) (by decide +kernel))))
    (branch 10 0x5000000008a80000000004400000000031300000000000000000000 (by decide)
    (branch 11 0x5000000004a80000000004400000000031300000000000000000000 (by decide)
    (leaf 12 0x5000000002a80000000004400000000031300000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x6000000006ac0000000004400000000031340000000000000000000 (by decide) (by decide +kernel)))
    (forced 11 0x6000000015a80000000004600000000031380000000000000000000 (by decide)
    (branch 12 0x600000000aa80000000004600000000031380000000000000000000 (by decide)
    (leaf 13 0x6000000005a80000000004600000000031380000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000007a800000000047000000000313a0000000000000000000 (by decide) (by decide +kernel)))))))
    (central 0x4000000000b00000000004000000000031400000000000000000000 (by decide)))
    (branch 7 0x4000000000a00000000004800000000031800000000000000000000 (by decide)
    (central 0x4000000000a00000000004800000000031800000000000000000000 (by decide))
    (central 0x5000000001b00000000004800000000031c00000000000000000000 (by decide)))))
    (branch 5 0x3000000000800000000005000000000032000000000000000000000 (by decide)
    (branch 6 0x3000000000800000000005000000000032000000000000000000000 (by decide)
    (branch 7 0x3000000000800000000005000000000032000000000000000000000 (by decide)
    (branch 8 0x3000000000800000000005000000000032000000000000000000000 (by decide)
    (branch 9 0x3000000000800000000005000000000032000000000000000000000 (by decide)
    (branch 10 0x3000000000800000000005000000000032000000000000000000000 (by decide)
    (leaf 11 0x3000000000800000000005000000000032000000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x4000000000800000000005200000000032080000000000000000000 (by decide)
    (leaf 12 0x4000000000800000000005200000000032080000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x50000000008400000000052000000000320c0000000000000000000 (by decide) (by decide +kernel))))
    (branch 10 0x4000000000880000000005000000000032100000000000000000000 (by decide)
    (branch 11 0x4000000000880000000005000000000032100000000000000000000 (by decide)
    (leaf 12 0x4000000000880000000005000000000032100000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x50000000008c0000000005000000000032140000000000000000000 (by decide) (by decide +kernel)))
    (branch 11 0x5000000000880000000005200000000032180000000000000000000 (by decide)
    (branch 12 0x5000000000880000000005200000000032180000000000000000000 (by decide)
    (leaf 13 0x5000000000880000000005200000000032180000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x60000000008800000000053000000000321a0000000000000000000 (by decide) (by decide +kernel)))
    (forced 12 0x60000000018c00000000052000000000321c0000000000000000000 (by decide)
    (branch 13 0x60000000008c00000000052000000000321c0000000000000000000 (by decide)
    (leaf 14 0x60000000008c00000000052000000000321c0000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x70000000028e00000000052000000000321d0000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 9 0x4000000008800000000005400000000032200000000000000000000 (by decide)
    (branch 10 0x4000000004800000000005400000000032200000000000000000000 (by decide)
    (leaf 11 0x4000000002800000000005400000000032200000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x5000000002800000000005600000000032280000000000000000000 (by decide)
    (leaf 12 0x5000000001800000000005600000000032280000000000000000000 (by decide) (by decide +kernel))
    (forced 12 0x60000000018400000000056000000000322c0000000000000000000 (by decide)
    (branch 13 0x60000000008400000000056000000000322c0000000000000000000 (by decide)
    (leaf 14 0x60000000008400000000056000000000322c0000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x70000000008600000000056000000000322d0000000000000000000 (by decide) (by decide +kernel))))))
    (branch 10 0x5000000004880000000005400000000032300000000000000000000 (by decide)
    (branch 11 0x5000000002880000000005400000000032300000000000000000000 (by decide)
    (leaf 12 0x5000000001880000000005400000000032300000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x60000000018c0000000005400000000032340000000000000000000 (by decide) (by decide +kernel)))
    (forced 11 0x6000000003880000000005600000000032380000000000000000000 (by decide)
    (forced 12 0x6000000001880000000005600000000032380000000000000000000 (by decide)
    (branch 13 0x6000000000880000000005600000000032380000000000000000000 (by decide)
    (leaf 14 0x6000000000880000000005600000000032380000000000000000000 (by decide) (by decide +kernel))
    (branch 14 0x70000000008a0000000005600000000032390000000000000000000 (by decide)
    (leaf 15 0x70000000008a0000000005600000000032390000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x80000000108a0000000005680000000032398000000000000000000 (by decide) (by decide +kernel)))))))))
    (central 0x4000000004900000000005000000000032400000000000000000000 (by decide)))
    (branch 7 0x4000000000800000000005800000000032800000000000000000000 (by decide)
    (central 0x4000000000800000000005800000000032800000000000000000000 (by decide))
    (central 0x5000000004900000000005800000000032c00000000000000000000 (by decide))))
    (branch 6 0x4000000000a00000000005000000000033000000000000000000000 (by decide)
    (branch 7 0x4000000000a00000000005000000000033000000000000000000000 (by decide)
    (central 0x4000000000a00000000005000000000033000000000000000000000 (by decide))
    (central 0x5000000004b00000000005000000000033400000000000000000000 (by decide)))
    (forced 7 0x5000000001a00000000005800000000033800000000000000000000 (by decide)
    (central 0x5000000000a00000000005800000000033800000000000000000000 (by decide))))))
    (branch 4 0x3000000000c00000000004000000000034000000000000000000000 (by decide)
    (branch 5 0x3000000000c00000000004000000000034000000000000000000000 (by decide)
    (branch 6 0x3000000000c00000000004000000000034000000000000000000000 (by decide)
    (branch 7 0x3000000000c00000000004000000000034000000000000000000000 (by decide)
    (branch 8 0x3000000000c00000000004000000000034000000000000000000000 (by decide)
    (branch 9 0x3000000000c00000000004000000000034000000000000000000000 (by decide)
    (branch 10 0x3000000000c00000000004000000000034000000000000000000000 (by decide)
    (leaf 11 0x3000000000c00000000004000000000034000000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x4000000000c00000000004200000000034080000000000000000000 (by decide)
    (leaf 12 0x4000000000c00000000004200000000034080000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x5000000000c400000000042000000000340c0000000000000000000 (by decide) (by decide +kernel))))
    (branch 10 0x4000000000c80000000004000000000034100000000000000000000 (by decide)
    (branch 11 0x4000000000c80000000004000000000034100000000000000000000 (by decide)
    (leaf 12 0x4000000000c80000000004000000000034100000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x5000000000cc0000000004000000000034140000000000000000000 (by decide)
    (leaf 13 0x5000000000cc0000000004000000000034140000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x6000000000cc0000000004100000000034160000000000000000000 (by decide) (by decide +kernel))))
    (branch 11 0x5000000000c80000000004200000000034180000000000000000000 (by decide)
    (branch 12 0x5000000000c80000000004200000000034180000000000000000000 (by decide)
    (leaf 13 0x5000000000c80000000004200000000034180000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x6000000000c800000000043000000000341a0000000000000000000 (by decide) (by decide +kernel)))
    (forced 12 0x6000000001cc00000000042000000000341c0000000000000000000 (by decide)
    (branch 13 0x6000000000cc00000000042000000000341c0000000000000000000 (by decide)
    (leaf 14 0x6000000000cc00000000042000000000341c0000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x7000000002ce00000000042000000000341d0000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 9 0x4000000000c00000000004400000000034200000000000000000000 (by decide)
    (branch 10 0x4000000000c00000000004400000000034200000000000000000000 (by decide)
    (branch 11 0x4000000000c00000000004400000000034200000000000000000000 (by decide)
    (leaf 12 0x4000000000c00000000004400000000034200000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x5000000000c40000000004400000000034240000000000000000000 (by decide) (by decide +kernel)))
    (branch 11 0x5000000000c00000000004600000000034280000000000000000000 (by decide)
    (leaf 12 0x5000000000c00000000004600000000034280000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x6000000000c400000000046000000000342c0000000000000000000 (by decide)
    (leaf 13 0x6000000000c400000000046000000000342c0000000000000000000 (by decide) (by decide +kernel))
    (forced 13 0x7000000003c400000000047000000000342e0000000000000000000 (by decide)
    (forced 14 0x7000000001c400000000047000000000342e0000000000000000000 (by decide)
    (branch 15 0x7000000000c400000000047000000000342e0000000000000000000 (by decide)
    (leaf 16 0x7000000000c400000000047000000000342e0000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0x8000000040c500000000047000000000342e4000000000000000000 (by decide) (by decide +kernel))))))))
    (branch 10 0x5000000000c80000000004400000000034300000000000000000000 (by decide)
    (branch 11 0x5000000000c80000000004400000000034300000000000000000000 (by decide)
    (branch 12 0x5000000000c80000000004400000000034300000000000000000000 (by decide)
    (leaf 13 0x5000000000c80000000004400000000034300000000000000000000 (by decide) (by decide +kernel))
    (branch 13 0x6000000000c80000000004500000000034320000000000000000000 (by decide)
    (leaf 14 0x6000000000c80000000004500000000034320000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x7000000010ca0000000004500000000034330000000000000000000 (by decide) (by decide +kernel))))
    (branch 12 0x6000000000cc0000000004400000000034340000000000000000000 (by decide)
    (leaf 13 0x6000000000cc0000000004400000000034340000000000000000000 (by decide) (by decide +kernel))
    (branch 13 0x7000000000cc0000000004500000000034360000000000000000000 (by decide)
    (branch 14 0x7000000000cc0000000004500000000034360000000000000000000 (by decide)
    (leaf 15 0x7000000000cc0000000004500000000034360000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x8000000004cc0000000004580000000034368000000000000000000 (by decide) (by decide +kernel)))
    (leaf 14 0x8000000013ce0000000004500000000034370000000000000000000 (by decide) (by decide +kernel)))))
    (forced 11 0x6000000001c80000000004600000000034380000000000000000000 (by decide)
    (branch 12 0x6000000000c80000000004600000000034380000000000000000000 (by decide)
    (branch 13 0x6000000000c80000000004600000000034380000000000000000000 (by decide)
    (leaf 14 0x6000000000c80000000004600000000034380000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x7000000010ca0000000004600000000034390000000000000000000 (by decide) (by decide +kernel)))
    (branch 13 0x7000000002c800000000047000000000343a0000000000000000000 (by decide)
    (leaf 14 0x7000000001c800000000047000000000343a0000000000000000000 (by decide) (by decide +kernel))
    (forced 14 0x8000000011ca00000000047000000000343b0000000000000000000 (by decide)
    (branch 15 0x8000000008ca00000000047000000000343b0000000000000000000 (by decide)
    (leaf 16 0x8000000004ca00000000047000000000343b0000000000000000000 (by decide) (by decide +kernel))
    (branch 16 0x9000000064cb00000000047000000000343b4000000000000000000 (by decide)
    (leaf 17 0x9000000032cb00000000047000000000343b4000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0xa0000000becb00000000047400000000343b6000000000000000000 (by decide) (by decide +kernel)))))))))))
    (central 0x4000000000d00000000004000000000034400000000000000000000 (by decide)))
    (branch 7 0x4000000004c00000000004800000000034800000000000000000000 (by decide)
    (central 0x4000000002c00000000004800000000034800000000000000000000 (by decide))
    (central 0x5000000002d00000000004800000000034c00000000000000000000 (by decide))))
    (branch 6 0x4000000002e00000000004000000000035000000000000000000000 (by decide)
    (forced 7 0x4000000001e00000000004000000000035000000000000000000000 (by decide)
    (central 0x4000000000e00000000004000000000035000000000000000000000 (by decide)))
    (forced 7 0x5000000005e00000000004800000000035800000000000000000000 (by decide)
    (central 0x5000000002e00000000004800000000035800000000000000000000 (by decide)))))
    (branch 5 0x4000000000c00000000005000000000036000000000000000000000 (by decide)
    (branch 6 0x4000000000c00000000005000000000036000000000000000000000 (by decide)
    (branch 7 0x4000000000c00000000005000000000036000000000000000000000 (by decide)
    (central 0x4000000000c00000000005000000000036000000000000000000000 (by decide))
    (central 0x5000000004d00000000005000000000036400000000000000000000 (by decide)))
    (branch 7 0x5000000004c00000000005800000000036800000000000000000000 (by decide)
    (central 0x5000000002c00000000005800000000036800000000000000000000 (by decide))
    (branch 8 0x6000000006d00000000005800000000036c00000000000000000000 (by decide)
    (forced 9 0x6000000003d00000000005800000000036c00000000000000000000 (by decide)
    (forced 10 0x6000000001d00000000005800000000036c00000000000000000000 (by decide)
    (branch 11 0x6000000000d00000000005800000000036c00000000000000000000 (by decide)
    (branch 12 0x6000000000d00000000005800000000036c00000000000000000000 (by decide)
    (branch 13 0x6000000000d00000000005800000000036c00000000000000000000 (by decide)
    (branch 14 0x6000000000d00000000005800000000036c00000000000000000000 (by decide)
    (branch 15 0x6000000000d00000000005800000000036c00000000000000000000 (by decide)
    (branch 16 0x6000000000d00000000005800000000036c00000000000000000000 (by decide)
    (leaf 17 0x6000000000d00000000005800000000036c00000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x7000000000d00000000005840000000036c02000000000000000000 (by decide) (by decide +kernel)))
    (branch 16 0x7000000000d10000000005800000000036c04000000000000000000 (by decide)
    (branch 17 0x7000000000d10000000005800000000036c04000000000000000000 (by decide)
    (leaf 18 0x7000000000d10000000005800000000036c04000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0x8000000000d18000000005800000000036c05000000000000000000 (by decide) (by decide +kernel)))
    (branch 17 0x8000000000d10000000005840000000036c06000000000000000000 (by decide)
    (leaf 18 0x8000000000d10000000005840000000036c06000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0x9000000001d18000000005840000000036c07000000000000000000 (by decide) (by decide +kernel)))))
    (branch 15 0x7000000040d00000000005880000000036c08000000000000000000 (by decide)
    (leaf 16 0x7000000020d00000000005880000000036c08000000000000000000 (by decide) (by decide +kernel))
    (branch 16 0x8000000020d10000000005880000000036c0c000000000000000000 (by decide)
    (leaf 17 0x8000000010d10000000005880000000036c0c000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x9000000011d100000000058c0000000036c0e000000000000000000 (by decide) (by decide +kernel)))))
    (branch 14 0x7000000020d20000000005800000000036c10000000000000000000 (by decide)
    (branch 15 0x7000000010d20000000005800000000036c10000000000000000000 (by decide)
    (branch 16 0x7000000008d20000000005800000000036c10000000000000000000 (by decide)
    (leaf 17 0x7000000004d20000000005800000000036c10000000000000000000 (by decide) (by decide +kernel))
    (branch 17 0x8000000004d20000000005840000000036c12000000000000000000 (by decide)
    (leaf 18 0x8000000002d20000000005840000000036c12000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0x9000000002d28000000005840000000036c13000000000000000000 (by decide) (by decide +kernel))))
    (branch 16 0x8000000008d30000000005800000000036c14000000000000000000 (by decide)
    (branch 17 0x8000000004d30000000005800000000036c14000000000000000000 (by decide)
    (leaf 18 0x8000000002d30000000005800000000036c14000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0x9000000002d38000000005800000000036c15000000000000000000 (by decide) (by decide +kernel)))
    (branch 17 0x9000000004d30000000005840000000036c16000000000000000000 (by decide)
    (leaf 18 0x9000000002d30000000005840000000036c16000000000000000000 (by decide) (by decide +kernel))
    (forced 18 0xa000000003d38000000005840000000036c17000000000000000000 (by decide)
    (forced 19 0xa000000001d38000000005840000000036c17000000000000000000 (by decide)
    (branch 20 0xa000000000d38000000005840000000036c17000000000000000000 (by decide)
    (leaf 21 0xa000000000d38000000005840000000036c17000000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xb000000040d38000000005850000000036c17200000000000000000 (by decide) (by decide +kernel))))))))
    (branch 15 0x8000000050d20000000005880000000036c18000000000000000000 (by decide)
    (leaf 16 0x8000000028d20000000005880000000036c18000000000000000000 (by decide) (by decide +kernel))
    (forced 16 0x9000000029d30000000005880000000036c1c000000000000000000 (by decide)
    (branch 17 0x9000000014d30000000005880000000036c1c000000000000000000 (by decide)
    (leaf 18 0x900000000ad30000000005880000000036c1c000000000000000000 (by decide) (by decide +kernel))
    (branch 18 0xa00000000ad38000000005880000000036c1d000000000000000000 (by decide)
    (leaf 19 0xa000000005d38000000005880000000036c1d000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xb000000005d380000000058a0000000036c1d800000000000000000 (by decide) (by decide +kernel))))))))
    (branch 13 0x7000000020d00000000005900000000036c20000000000000000000 (by decide)
    (branch 14 0x7000000010d00000000005900000000036c20000000000000000000 (by decide)
    (branch 15 0x7000000008d00000000005900000000036c20000000000000000000 (by decide)
    (leaf 16 0x7000000004d00000000005900000000036c20000000000000000000 (by decide) (by decide +kernel))
    (branch 16 0x8000000004d10000000005900000000036c24000000000000000000 (by decide)
    (leaf 17 0x8000000002d10000000005900000000036c24000000000000000000 (by decide) (by decide +kernel))
    (branch 17 0x9000000002d10000000005940000000036c26000000000000000000 (by decide)
    (leaf 18 0x9000000001d10000000005940000000036c26000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0xa000000011d18000000005940000000036c27000000000000000000 (by decide) (by decide +kernel)))))
    (branch 15 0x8000000048d00000000005980000000036c28000000000000000000 (by decide)
    (branch 16 0x8000000024d00000000005980000000036c28000000000000000000 (by decide)
    (leaf 17 0x8000000012d00000000005980000000036c28000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x9000000012d000000000059c0000000036c2a000000000000000000 (by decide) (by decide +kernel)))
    (branch 16 0x9000000024d10000000005980000000036c2c000000000000000000 (by decide)
    (branch 17 0x9000000012d10000000005980000000036c2c000000000000000000 (by decide)
    (leaf 18 0x9000000009d10000000005980000000036c2c000000000000000000 (by decide) (by decide +kernel))
    (forced 18 0xa000000019d18000000005980000000036c2d000000000000000000 (by decide)
    (branch 19 0xa00000000cd18000000005980000000036c2d000000000000000000 (by decide)
    (leaf 20 0xa000000006d18000000005980000000036c2d000000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xb000000006d1c000000005980000000036c2d400000000000000000 (by decide) (by decide +kernel)))))
    (forced 17 0xa000000013d100000000059c0000000036c2e000000000000000000 (by decide)
    (forced 18 0xa000000009d100000000059c0000000036c2e000000000000000000 (by decide)
    (branch 19 0xa000000004d100000000059c0000000036c2e000000000000000000 (by decide)
    (leaf 20 0xa000000002d100000000059c0000000036c2e000000000000000000 (by decide) (by decide +kernel))
    (branch 20 0xb000000002d140000000059c0000000036c2e400000000000000000 (by decide)
    (leaf 21 0xb000000001d140000000059c0000000036c2e400000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xc000000089d140000000059d0000000036c2e600000000000000000 (by decide) (by decide +kernel)))))))))
    (branch 14 0x8000000030d20000000005900000000036c30000000000000000000 (by decide)
    (branch 15 0x8000000018d20000000005900000000036c30000000000000000000 (by decide)
    (leaf 16 0x800000000cd20000000005900000000036c30000000000000000000 (by decide) (by decide +kernel))
    (branch 16 0x900000000cd30000000005900000000036c34000000000000000000 (by decide)
    (leaf 17 0x9000000006d30000000005900000000036c34000000000000000000 (by decide) (by decide +kernel))
    (branch 17 0xa000000006d30000000005940000000036c36000000000000000000 (by decide)
    (leaf 18 0xa000000003d30000000005940000000036c36000000000000000000 (by decide) (by decide +kernel))
    (forced 18 0xb000000013d38000000005940000000036c37000000000000000000 (by decide)
    (forced 19 0xb000000009d38000000005940000000036c37000000000000000000 (by decide)
    (branch 20 0xb000000004d38000000005940000000036c37000000000000000000 (by decide)
    (branch 21 0xb000000002d38000000005940000000036c37000000000000000000 (by decide)
    (leaf 22 0xb000000001d38000000005940000000036c37000000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xc000000109d3a000000005940000000036c37100000000000000000 (by decide) (by decide +kernel)))
    (branch 21 0xc0000000cad38000000005950000000036c37200000000000000000 (by decide)
    (leaf 22 0xc000000065d38000000005950000000036c37200000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xd00000016dd3a000000005950000000036c37300000000000000000 (by decide) (by decide +kernel)))))))))
    (forced 15 0x9000000059d20000000005980000000036c38000000000000000000 (by decide)
    (branch 16 0x900000002cd20000000005980000000036c38000000000000000000 (by decide)
    (leaf 17 0x9000000016d20000000005980000000036c38000000000000000000 (by decide) (by decide +kernel))
    (branch 17 0xa000000016d200000000059c0000000036c3a000000000000000000 (by decide)
    (leaf 18 0xa00000000bd200000000059c0000000036c3a000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0xb00000001bd280000000059c0000000036c3b000000000000000000 (by decide) (by decide +kernel))))))))
    (branch 12 0x7000000018d40000000005800000000036c40000000000000000000 (by decide)
    (branch 13 0x700000000cd40000000005800000000036c40000000000000000000 (by decide)
    (branch 14 0x7000000006d40000000005800000000036c40000000000000000000 (by decide)
    (forced 15 0x7000000003d40000000005800000000036c40000000000000000000 (by decide)
    (forced 16 0x7000000001d40000000005800000000036c40000000000000000000 (by decide)
    (branch 17 0x7000000000d40000000005800000000036c40000000000000000000 (by decide)
    (leaf 18 0x7000000000d40000000005800000000036c40000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0x8000000000d48000000005800000000036c41000000000000000000 (by decide) (by decide +kernel)))))
    (leaf 15 0x8000000043d40000000005880000000036c48000000000000000000 (by decide) (by decide +kernel)))
    (branch 14 0x8000000026d60000000005800000000036c50000000000000000000 (by decide)
    (forced 15 0x8000000013d60000000005800000000036c50000000000000000000 (by decide)
    (forced 16 0x8000000009d60000000005800000000036c50000000000000000000 (by decide)
    (branch 17 0x8000000004d60000000005800000000036c50000000000000000000 (by decide)
    (leaf 18 0x8000000002d60000000005800000000036c50000000000000000000 (by decide) (by decide +kernel))
    (branch 18 0x9000000002d68000000005800000000036c51000000000000000000 (by decide)
    (leaf 19 0x9000000001d68000000005800000000036c51000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xa000000041d68000000005820000000036c51800000000000000000 (by decide) (by decide +kernel))))))
    (forced 15 0x9000000053d60000000005880000000036c58000000000000000000 (by decide)
    (forced 16 0x9000000029d60000000005880000000036c58000000000000000000 (by decide)
    (branch 17 0x9000000014d60000000005880000000036c58000000000000000000 (by decide)
    (leaf 18 0x900000000ad60000000005880000000036c58000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0xa00000000ed68000000005880000000036c59000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 13 0x800000002cd40000000005900000000036c60000000000000000000 (by decide)
    (branch 14 0x8000000016d40000000005900000000036c60000000000000000000 (by decide)
    (forced 15 0x800000000bd40000000005900000000036c60000000000000000000 (by decide)
    (forced 16 0x8000000005d40000000005900000000036c60000000000000000000 (by decide)
    (branch 17 0x8000000002d40000000005900000000036c60000000000000000000 (by decide)
    (leaf 18 0x8000000001d40000000005900000000036c60000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0x9000000011d48000000005900000000036c61000000000000000000 (by decide) (by decide +kernel)))))
    (forced 15 0x900000004bd40000000005980000000036c68000000000000000000 (by decide)
    (forced 16 0x9000000025d40000000005980000000036c68000000000000000000 (by decide)
    (branch 17 0x9000000012d40000000005980000000036c68000000000000000000 (by decide)
    (leaf 18 0x9000000009d40000000005980000000036c68000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0xa00000001dd48000000005980000000036c69000000000000000000 (by decide) (by decide +kernel))))))
    (forced 14 0x9000000037d60000000005900000000036c70000000000000000000 (by decide)
    (forced 15 0x900000001bd60000000005900000000036c70000000000000000000 (by decide)
    (forced 16 0x900000000dd60000000005900000000036c70000000000000000000 (by decide)
    (branch 17 0x9000000006d60000000005900000000036c70000000000000000000 (by decide)
    (leaf 18 0x9000000003d60000000005900000000036c70000000000000000000 (by decide) (by decide +kernel))
    (forced 18 0xa000000013d68000000005900000000036c71000000000000000000 (by decide)
    (forced 19 0xa000000009d68000000005900000000036c71000000000000000000 (by decide)
    (branch 20 0xa000000004d68000000005900000000036c71000000000000000000 (by decide)
    (leaf 21 0xa000000002d68000000005900000000036c71000000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xb0000000c2d68000000005910000000036c71200000000000000000 (by decide) (by decide +kernel))))))))))))))
    (forced 9 0x700000000bd00000000005c00000000036e00000000000000000000 (by decide)
    (forced 10 0x7000000005d00000000005c00000000036e00000000000000000000 (by decide)
    (branch 11 0x7000000002d00000000005c00000000036e00000000000000000000 (by decide)
    (forced 12 0x7000000001d00000000005c00000000036e00000000000000000000 (by decide)
    (branch 13 0x7000000000d00000000005c00000000036e00000000000000000000 (by decide)
    (branch 14 0x7000000000d00000000005c00000000036e00000000000000000000 (by decide)
    (branch 15 0x7000000000d00000000005c00000000036e00000000000000000000 (by decide)
    (branch 16 0x7000000000d00000000005c00000000036e00000000000000000000 (by decide)
    (branch 17 0x7000000000d00000000005c00000000036e00000000000000000000 (by decide)
    (branch 18 0x7000000000d00000000005c00000000036e00000000000000000000 (by decide)
    (leaf 19 0x7000000000d00000000005c00000000036e00000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0x8000000000d00000000005c20000000036e00800000000000000000 (by decide) (by decide +kernel)))
    (branch 18 0x8000000000d08000000005c00000000036e01000000000000000000 (by decide)
    (leaf 19 0x8000000000d08000000005c00000000036e01000000000000000000 (by decide) (by decide +kernel))
    (branch 19 0x9000000000d08000000005c20000000036e01800000000000000000 (by decide)
    (leaf 20 0x9000000000d08000000005c20000000036e01800000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xa000000001d0c000000005c20000000036e01c00000000000000000 (by decide) (by decide +kernel)))))
    (branch 17 0x8000000080d00000000005c40000000036e02000000000000000000 (by decide)
    (branch 18 0x8000000040d00000000005c40000000036e02000000000000000000 (by decide)
    (leaf 19 0x8000000020d00000000005c40000000036e02000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0x9000000020d00000000005c60000000036e02800000000000000000 (by decide) (by decide +kernel)))
    (branch 18 0x9000000040d08000000005c40000000036e03000000000000000000 (by decide)
    (leaf 19 0x9000000020d08000000005c40000000036e03000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xa000000021d08000000005c60000000036e03800000000000000000 (by decide) (by decide +kernel)))))
    (branch 16 0x8000000040d10000000005c00000000036e04000000000000000000 (by decide)
    (branch 17 0x8000000020d10000000005c00000000036e04000000000000000000 (by decide)
    (leaf 18 0x8000000010d10000000005c00000000036e04000000000000000000 (by decide) (by decide +kernel))
    (branch 18 0x9000000010d18000000005c00000000036e05000000000000000000 (by decide)
    (leaf 19 0x9000000008d18000000005c00000000036e05000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xa000000008d18000000005c20000000036e05800000000000000000 (by decide) (by decide +kernel))))
    (branch 17 0x90000000a0d10000000005c40000000036e06000000000000000000 (by decide)
    (branch 18 0x9000000050d10000000005c40000000036e06000000000000000000 (by decide)
    (leaf 19 0x9000000028d10000000005c40000000036e06000000000000000000 (by decide) (by decide +kernel))
    (branch 19 0xa000000028d10000000005c60000000036e06800000000000000000 (by decide)
    (leaf 20 0xa000000014d10000000005c60000000036e06800000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xb000000014d14000000005c60000000036e06c00000000000000000 (by decide) (by decide +kernel))))
    (leaf 18 0xa000000051d18000000005c40000000036e07000000000000000000 (by decide) (by decide +kernel)))))
    (branch 15 0x8000000040d00000000005c80000000036e08000000000000000000 (by decide)
    (branch 16 0x8000000020d00000000005c80000000036e08000000000000000000 (by decide)
    (branch 17 0x8000000010d00000000005c80000000036e08000000000000000000 (by decide)
    (leaf 18 0x8000000008d00000000005c80000000036e08000000000000000000 (by decide) (by decide +kernel))
    (branch 18 0x9000000008d08000000005c80000000036e09000000000000000000 (by decide)
    (leaf 19 0x9000000004d08000000005c80000000036e09000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xa000000004d08000000005ca0000000036e09800000000000000000 (by decide) (by decide +kernel))))
    (branch 17 0x9000000090d00000000005cc0000000036e0a000000000000000000 (by decide)
    (branch 18 0x9000000048d00000000005cc0000000036e0a000000000000000000 (by decide)
    (leaf 19 0x9000000024d00000000005cc0000000036e0a000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xa000000026d00000000005ce0000000036e0a800000000000000000 (by decide) (by decide +kernel)))
    (branch 18 0xa000000048d08000000005cc0000000036e0b000000000000000000 (by decide)
    (leaf 19 0xa000000024d08000000005cc0000000036e0b000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xb000000027d08000000005ce0000000036e0b800000000000000000 (by decide) (by decide +kernel)))))
    (branch 16 0x9000000060d10000000005c80000000036e0c000000000000000000 (by decide)
    (branch 17 0x9000000030d10000000005c80000000036e0c000000000000000000 (by decide)
    (leaf 18 0x9000000018d10000000005c80000000036e0c000000000000000000 (by decide) (by decide +kernel))
    (branch 18 0xa000000018d18000000005c80000000036e0d000000000000000000 (by decide)
    (leaf 19 0xa00000000cd18000000005c80000000036e0d000000000000000000 (by decide) (by decide +kernel))
    (branch 19 0xb00000000cd18000000005ca0000000036e0d800000000000000000 (by decide)
    (leaf 20 0xb000000006d18000000005ca0000000036e0d800000000000000000 (by decide) (by decide +kernel))
    (forced 20 0xc000000007d1c000000005ca0000000036e0dc00000000000000000 (by decide)
    (forced 21 0xc000000003d1c000000005ca0000000036e0dc00000000000000000 (by decide)
    (forced 22 0xc000000001d1c000000005ca0000000036e0dc00000000000000000 (by decide)
    (branch 23 0xc000000000d1c000000005ca0000000036e0dc00000000000000000 (by decide)
    (leaf 24 0xc000000000d1c000000005ca0000000036e0dc00000000000000000 (by decide) (by decide +kernel))
    (leaf 24 0xd000000088d1d000000005ca0000000036e0dc40000000000000000 (by decide) (by decide +kernel)))))))))
    (forced 17 0xa0000000b1d10000000005cc0000000036e0e000000000000000000 (by decide)
    (branch 18 0xa000000058d10000000005cc0000000036e0e000000000000000000 (by decide)
    (leaf 19 0xa00000002cd10000000005cc0000000036e0e000000000000000000 (by decide) (by decide +kernel))
    (branch 19 0xb00000002ed10000000005ce0000000036e0e800000000000000000 (by decide)
    (leaf 20 0xb000000017d10000000005ce0000000036e0e800000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xc000000017d14000000005ce0000000036e0ec00000000000000000 (by decide) (by decide +kernel))))))))
    (branch 14 0x8000000030d20000000005c00000000036e10000000000000000000 (by decide)
    (branch 15 0x8000000018d20000000005c00000000036e10000000000000000000 (by decide)
    (branch 16 0x800000000cd20000000005c00000000036e10000000000000000000 (by decide)
    (branch 17 0x8000000006d20000000005c00000000036e10000000000000000000 (by decide)
    (leaf 18 0x8000000003d20000000005c00000000036e10000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0x9000000003d28000000005c00000000036e11000000000000000000 (by decide) (by decide +kernel)))
    (branch 17 0x9000000086d20000000005c40000000036e12000000000000000000 (by decide)
    (leaf 18 0x9000000043d20000000005c40000000036e12000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0xa000000043d28000000005c40000000036e13000000000000000000 (by decide) (by decide +kernel))))
    (branch 16 0x900000004cd30000000005c00000000036e14000000000000000000 (by decide)
    (branch 17 0x9000000026d30000000005c00000000036e14000000000000000000 (by decide)
    (leaf 18 0x9000000013d30000000005c00000000036e14000000000000000000 (by decide) (by decide +kernel))
    (forced 18 0xa000000013d38000000005c00000000036e15000000000000000000 (by decide)
    (forced 19 0xa000000009d38000000005c00000000036e15000000000000000000 (by decide)
    (branch 20 0xa000000004d38000000005c00000000036e15000000000000000000 (by decide)
    (leaf 21 0xa000000002d38000000005c00000000036e15000000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xb000000042d38000000005c10000000036e15200000000000000000 (by decide) (by decide +kernel))))))
    (branch 17 0xa0000000a6d30000000005c40000000036e16000000000000000000 (by decide)
    (leaf 18 0xa000000053d30000000005c40000000036e16000000000000000000 (by decide) (by decide +kernel))
    (forced 18 0xb000000053d38000000005c40000000036e17000000000000000000 (by decide)
    (forced 19 0xb000000029d38000000005c40000000036e17000000000000000000 (by decide)
    (branch 20 0xb000000014d38000000005c40000000036e17000000000000000000 (by decide)
    (branch 21 0xb00000000ad38000000005c40000000036e17000000000000000000 (by decide)
    (leaf 22 0xb000000005d38000000005c40000000036e17000000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xc00000000dd3a000000005c40000000036e17100000000000000000 (by decide) (by decide +kernel)))
    (branch 21 0xc00000004ad38000000005c50000000036e17200000000000000000 (by decide)
    (leaf 22 0xc000000025d38000000005c50000000036e17200000000000000000 (by decide) (by decide +kernel))
    (forced 22 0xd00000002dd3a000000005c50000000036e17300000000000000000 (by decide)
    (branch 23 0xd000000016d3a000000005c50000000036e17300000000000000000 (by decide)
    (leaf 24 0xd00000000bd3a000000005c50000000036e17300000000000000000 (by decide) (by decide +kernel))
    (leaf 24 0xe00000028fd3b000000005c50000000036e17340000000000000000 (by decide) (by decide +kernel)))))))))))
    (branch 15 0x9000000058d20000000005c80000000036e18000000000000000000 (by decide)
    (branch 16 0x900000002cd20000000005c80000000036e18000000000000000000 (by decide)
    (leaf 17 0x9000000016d20000000005c80000000036e18000000000000000000 (by decide) (by decide +kernel))
    (branch 17 0xa000000096d20000000005cc0000000036e1a000000000000000000 (by decide)
    (leaf 18 0xa00000004bd20000000005cc0000000036e1a000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0xb00000004bd28000000005cc0000000036e1b000000000000000000 (by decide) (by decide +kernel))))
    (forced 16 0xa00000006dd30000000005c80000000036e1c000000000000000000 (by decide)
    (branch 17 0xa000000036d30000000005c80000000036e1c000000000000000000 (by decide)
    (leaf 18 0xa00000001bd30000000005c80000000036e1c000000000000000000 (by decide) (by decide +kernel))
    (forced 18 0xb00000001bd38000000005c80000000036e1d000000000000000000 (by decide)
    (forced 19 0xb00000000dd38000000005c80000000036e1d000000000000000000 (by decide)
    (branch 20 0xb000000006d38000000005c80000000036e1d000000000000000000 (by decide)
    (leaf 21 0xb000000003d38000000005c80000000036e1d000000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xc000000067d38000000005c90000000036e1d200000000000000000 (by decide) (by decide +kernel)))))))))))
    (forced 12 0x8000000019d40000000005c00000000036e40000000000000000000 (by decide)
    (branch 13 0x800000000cd40000000005c00000000036e40000000000000000000 (by decide)
    (branch 14 0x8000000006d40000000005c00000000036e40000000000000000000 (by decide)
    (forced 15 0x8000000003d40000000005c00000000036e40000000000000000000 (by decide)
    (forced 16 0x8000000001d40000000005c00000000036e40000000000000000000 (by decide)
    (branch 17 0x8000000000d40000000005c00000000036e40000000000000000000 (by decide)
    (branch 18 0x8000000000d40000000005c00000000036e40000000000000000000 (by decide)
    (branch 19 0x8000000000d40000000005c00000000036e40000000000000000000 (by decide)
    (leaf 20 0x8000000000d40000000005c00000000036e40000000000000000000 (by decide) (by decide +kernel))
    (branch 20 0x9000000080d44000000005c00000000036e40400000000000000000 (by decide)
    (leaf 21 0x9000000040d44000000005c00000000036e40400000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xa000000040d44000000005c10000000036e40600000000000000000 (by decide) (by decide +kernel))))
    (branch 19 0x9000000040d40000000005c20000000036e40800000000000000000 (by decide)
    (leaf 20 0x9000000020d40000000005c20000000036e40800000000000000000 (by decide) (by decide +kernel))
    (branch 20 0xa0000000a0d44000000005c20000000036e40c00000000000000000 (by decide)
    (leaf 21 0xa000000050d44000000005c20000000036e40c00000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xb000000051d44000000005c30000000036e40e00000000000000000 (by decide) (by decide +kernel)))))
    (branch 18 0x9000000000d48000000005c00000000036e41000000000000000000 (by decide)
    (branch 19 0x9000000000d48000000005c00000000036e41000000000000000000 (by decide)
    (branch 20 0x9000000000d48000000005c00000000036e41000000000000000000 (by decide)
    (leaf 21 0x9000000000d48000000005c00000000036e41000000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xa000000000d48000000005c10000000036e41200000000000000000 (by decide) (by decide +kernel)))
    (branch 20 0xa000000080d4c000000005c00000000036e41400000000000000000 (by decide)
    (leaf 21 0xa000000040d4c000000005c00000000036e41400000000000000000 (by decide) (by decide +kernel))
    (branch 21 0xb000000040d4c000000005c10000000036e41600000000000000000 (by decide)
    (leaf 22 0xb000000020d4c000000005c10000000036e41600000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xc000000223d4e000000005c10000000036e41700000000000000000 (by decide) (by decide +kernel)))))
    (branch 19 0xa000000040d48000000005c20000000036e41800000000000000000 (by decide)
    (branch 20 0xa000000020d48000000005c20000000036e41800000000000000000 (by decide)
    (leaf 21 0xa000000010d48000000005c20000000036e41800000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xb000000010d48000000005c30000000036e41a00000000000000000 (by decide) (by decide +kernel)))
    (forced 20 0xb0000000a1d4c000000005c20000000036e41c00000000000000000 (by decide)
    (branch 21 0xb000000050d4c000000005c20000000036e41c00000000000000000 (by decide)
    (leaf 22 0xb000000028d4c000000005c20000000036e41c00000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xc00000022ad4e000000005c20000000036e41d00000000000000000 (by decide) (by decide +kernel)))))))))
    (forced 15 0x9000000047d40000000005c80000000036e48000000000000000000 (by decide)
    (forced 16 0x9000000023d40000000005c80000000036e48000000000000000000 (by decide)
    (forced 17 0x9000000011d40000000005c80000000036e48000000000000000000 (by decide)
    (branch 18 0x9000000008d40000000005c80000000036e48000000000000000000 (by decide)
    (branch 19 0x9000000004d40000000005c80000000036e48000000000000000000 (by decide)
    (leaf 20 0x9000000002d40000000005c80000000036e48000000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xa000000082d44000000005c80000000036e48400000000000000000 (by decide) (by decide +kernel)))
    (branch 19 0xa000000044d40000000005ca0000000036e48800000000000000000 (by decide)
    (branch 20 0xa000000022d40000000005ca0000000036e48800000000000000000 (by decide)
    (leaf 21 0xa000000011d40000000005ca0000000036e48800000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xb000000031d40000000005cb0000000036e48a00000000000000000 (by decide) (by decide +kernel)))
    (branch 20 0xb0000000a2d44000000005ca0000000036e48c00000000000000000 (by decide)
    (leaf 21 0xb000000051d44000000005ca0000000036e48c00000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xc000000071d44000000005cb0000000036e48e00000000000000000 (by decide) (by decide +kernel)))))))))
    (branch 14 0x9000000036d60000000005c00000000036e50000000000000000000 (by decide)
    (forced 15 0x900000001bd60000000005c00000000036e50000000000000000000 (by decide)
    (forced 16 0x900000000dd60000000005c00000000036e50000000000000000000 (by decide)
    (branch 17 0x9000000006d60000000005c00000000036e50000000000000000000 (by decide)
    (forced 18 0x9000000003d60000000005c00000000036e50000000000000000000 (by decide)
    (forced 19 0x9000000001d60000000005c00000000036e50000000000000000000 (by decide)
    (branch 20 0x9000000000d60000000005c00000000036e50000000000000000000 (by decide)
    (branch 21 0x9000000000d60000000005c00000000036e50000000000000000000 (by decide)
    (leaf 22 0x9000000000d60000000005c00000000036e50000000000000000000 (by decide) (by decide +kernel))
    (branch 22 0xa000000200d62000000005c00000000036e50100000000000000000 (by decide)
    (leaf 23 0xa000000100d62000000005c00000000036e50100000000000000000 (by decide) (by decide +kernel))
    (leaf 23 0xb000000500d62000000005c08000000036e50180000000000000000 (by decide) (by decide +kernel))))
    (branch 21 0xa000000040d60000000005c10000000036e50200000000000000000 (by decide)
    (leaf 22 0xa000000020d60000000005c10000000036e50200000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xb000000220d62000000005c10000000036e50300000000000000000 (by decide) (by decide +kernel))))))
    (forced 18 0xa000000003d68000000005c00000000036e51000000000000000000 (by decide)
    (forced 19 0xa000000001d68000000005c00000000036e51000000000000000000 (by decide)
    (branch 20 0xa000000000d68000000005c00000000036e51000000000000000000 (by decide)
    (branch 21 0xa000000000d68000000005c00000000036e51000000000000000000 (by decide)
    (branch 22 0xa000000000d68000000005c00000000036e51000000000000000000 (by decide)
    (leaf 23 0xa000000000d68000000005c00000000036e51000000000000000000 (by decide) (by decide +kernel))
    (leaf 23 0xb000000500d68000000005c08000000036e51080000000000000000 (by decide) (by decide +kernel)))
    (branch 22 0xb000000208d6a000000005c00000000036e51100000000000000000 (by decide)
    (leaf 23 0xb000000104d6a000000005c00000000036e51100000000000000000 (by decide) (by decide +kernel))
    (leaf 23 0xc000000504d6a000000005c08000000036e51180000000000000000 (by decide) (by decide +kernel))))
    (branch 21 0xb000000040d68000000005c10000000036e51200000000000000000 (by decide)
    (branch 22 0xb000000020d68000000005c10000000036e51200000000000000000 (by decide)
    (leaf 23 0xb000000010d68000000005c10000000036e51200000000000000000 (by decide) (by decide +kernel))
    (leaf 23 0xc000000510d68000000005c18000000036e51280000000000000000 (by decide) (by decide +kernel)))
    (leaf 22 0xc000000228d6a000000005c10000000036e51300000000000000000 (by decide) (by decide +kernel)))))))))
    (forced 15 0xa00000005fd60000000005c80000000036e58000000000000000000 (by decide)
    (forced 16 0xa00000002fd60000000005c80000000036e58000000000000000000 (by decide)
    (forced 17 0xa000000017d60000000005c80000000036e58000000000000000000 (by decide)
    (forced 18 0xa00000000bd60000000005c80000000036e58000000000000000000 (by decide)
    (forced 19 0xa000000005d60000000005c80000000036e58000000000000000000 (by decide)
    (branch 20 0xa000000002d60000000005c80000000036e58000000000000000000 (by decide)
    (forced 21 0xa000000001d60000000005c80000000036e58000000000000000000 (by decide)
    (branch 22 0xa000000000d60000000005c80000000036e58000000000000000000 (by decide)
    (branch 23 0xa000000000d60000000005c80000000036e58000000000000000000 (by decide)
    (leaf 24 0xa000000000d60000000005c80000000036e58000000000000000000 (by decide) (by decide +kernel))
    (leaf 24 0xb000000200d61000000005c80000000036e58040000000000000000 (by decide) (by decide +kernel)))
    (leaf 23 0xb000000580d60000000005c88000000036e58080000000000000000 (by decide) (by decide +kernel))))
    (leaf 21 0xb000000061d60000000005c90000000036e58200000000000000000 (by decide) (by decide +kernel)))))))))))))))))
    (forced 6 0x5000000003e00000000005000000000037000000000000000000000 (by decide)
    (forced 7 0x5000000001e00000000005000000000037000000000000000000000 (by decide)
    (central 0x5000000000e00000000005000000000037000000000000000000000 (by decide)))))))
    (forced 3 0x3000000001800000000006000000000038000000000000000000000 (by decide)
    (branch 4 0x3000000000800000000006000000000038000000000000000000000 (by decide)
    (branch 5 0x3000000000800000000006000000000038000000000000000000000 (by decide)
    (branch 6 0x3000000000800000000006000000000038000000000000000000000 (by decide)
    (branch 7 0x3000000000800000000006000000000038000000000000000000000 (by decide)
    (branch 8 0x3000000000800000000006000000000038000000000000000000000 (by decide)
    (branch 9 0x3000000000800000000006000000000038000000000000000000000 (by decide)
    (branch 10 0x3000000000800000000006000000000038000000000000000000000 (by decide)
    (leaf 11 0x3000000000800000000006000000000038000000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x4000000000800000000006200000000038080000000000000000000 (by decide)
    (leaf 12 0x4000000000800000000006200000000038080000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x50000000008400000000062000000000380c0000000000000000000 (by decide) (by decide +kernel))))
    (branch 10 0x4000000000880000000006000000000038100000000000000000000 (by decide)
    (branch 11 0x4000000000880000000006000000000038100000000000000000000 (by decide)
    (leaf 12 0x4000000000880000000006000000000038100000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x50000000008c0000000006000000000038140000000000000000000 (by decide) (by decide +kernel)))
    (branch 11 0x5000000000880000000006200000000038180000000000000000000 (by decide)
    (branch 12 0x5000000000880000000006200000000038180000000000000000000 (by decide)
    (leaf 13 0x5000000000880000000006200000000038180000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x60000000008800000000063000000000381a0000000000000000000 (by decide) (by decide +kernel)))
    (leaf 12 0x60000000018c00000000062000000000381c0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 9 0x4000000000800000000006400000000038200000000000000000000 (by decide)
    (branch 10 0x4000000000800000000006400000000038200000000000000000000 (by decide)
    (branch 11 0x4000000000800000000006400000000038200000000000000000000 (by decide)
    (leaf 12 0x4000000000800000000006400000000038200000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x5000000000840000000006400000000038240000000000000000000 (by decide)
    (leaf 13 0x5000000000840000000006400000000038240000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x6000000000840000000006500000000038260000000000000000000 (by decide) (by decide +kernel))))
    (branch 11 0x5000000000800000000006600000000038280000000000000000000 (by decide)
    (branch 12 0x5000000000800000000006600000000038280000000000000000000 (by decide)
    (leaf 13 0x5000000000800000000006600000000038280000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x60000000028000000000067000000000382a0000000000000000000 (by decide) (by decide +kernel)))
    (branch 12 0x60000000008400000000066000000000382c0000000000000000000 (by decide)
    (branch 13 0x60000000008400000000066000000000382c0000000000000000000 (by decide)
    (leaf 14 0x60000000008400000000066000000000382c0000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x70000000008600000000066000000000382d0000000000000000000 (by decide) (by decide +kernel)))
    (forced 13 0x70000000038400000000067000000000382e0000000000000000000 (by decide)
    (forced 14 0x70000000018400000000067000000000382e0000000000000000000 (by decide)
    (branch 15 0x70000000008400000000067000000000382e0000000000000000000 (by decide)
    (leaf 16 0x70000000008400000000067000000000382e0000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0x80000000408500000000067000000000382e4000000000000000000 (by decide) (by decide +kernel))))))))
    (branch 10 0x5000000000880000000006400000000038300000000000000000000 (by decide)
    (branch 11 0x5000000000880000000006400000000038300000000000000000000 (by decide)
    (branch 12 0x5000000000880000000006400000000038300000000000000000000 (by decide)
    (leaf 13 0x5000000000880000000006400000000038300000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x6000000000880000000006500000000038320000000000000000000 (by decide) (by decide +kernel)))
    (branch 12 0x60000000008c0000000006400000000038340000000000000000000 (by decide)
    (leaf 13 0x60000000008c0000000006400000000038340000000000000000000 (by decide) (by decide +kernel))
    (branch 13 0x70000000008c0000000006500000000038360000000000000000000 (by decide)
    (branch 14 0x70000000008c0000000006500000000038360000000000000000000 (by decide)
    (leaf 15 0x70000000008c0000000006500000000038360000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x80000000248c0000000006580000000038368000000000000000000 (by decide) (by decide +kernel)))
    (forced 14 0x80000000038e0000000006500000000038370000000000000000000 (by decide)
    (forced 15 0x80000000018e0000000006500000000038370000000000000000000 (by decide)
    (branch 16 0x80000000008e0000000006500000000038370000000000000000000 (by decide)
    (leaf 17 0x80000000008e0000000006500000000038370000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x90000000c88e0000000006540000000038372000000000000000000 (by decide) (by decide +kernel))))))))
    (forced 11 0x6000000001880000000006600000000038380000000000000000000 (by decide)
    (branch 12 0x6000000000880000000006600000000038380000000000000000000 (by decide)
    (branch 13 0x6000000000880000000006600000000038380000000000000000000 (by decide)
    (leaf 14 0x6000000000880000000006600000000038380000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x70000000008a0000000006600000000038390000000000000000000 (by decide) (by decide +kernel)))
    (branch 13 0x70000000028800000000067000000000383a0000000000000000000 (by decide)
    (leaf 14 0x70000000018800000000067000000000383a0000000000000000000 (by decide) (by decide +kernel))
    (forced 14 0x80000000018a00000000067000000000383b0000000000000000000 (by decide)
    (branch 15 0x80000000008a00000000067000000000383b0000000000000000000 (by decide)
    (leaf 16 0x80000000008a00000000067000000000383b0000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0x90000000448b00000000067000000000383b4000000000000000000 (by decide) (by decide +kernel))))))))))
    (central 0x4000000000900000000006000000000038400000000000000000000 (by decide)))
    (branch 7 0x4000000000800000000006800000000038800000000000000000000 (by decide)
    (central 0x4000000000800000000006800000000038800000000000000000000 (by decide))
    (central 0x5000000000900000000006800000000038c00000000000000000000 (by decide))))
    (branch 6 0x4000000000a00000000006000000000039000000000000000000000 (by decide)
    (branch 7 0x4000000000a00000000006000000000039000000000000000000000 (by decide)
    (central 0x4000000000a00000000006000000000039000000000000000000000 (by decide))
    (central 0x5000000000b00000000006000000000039400000000000000000000 (by decide)))
    (branch 7 0x5000000000a00000000006800000000039800000000000000000000 (by decide)
    (central 0x5000000000a00000000006800000000039800000000000000000000 (by decide))
    (forced 8 0x6000000001b00000000006800000000039c00000000000000000000 (by decide)
    (branch 9 0x6000000000b00000000006800000000039c00000000000000000000 (by decide)
    (branch 10 0x6000000000b00000000006800000000039c00000000000000000000 (by decide)
    (branch 11 0x6000000000b00000000006800000000039c00000000000000000000 (by decide)
    (branch 12 0x6000000000b00000000006800000000039c00000000000000000000 (by decide)
    (branch 13 0x6000000000b00000000006800000000039c00000000000000000000 (by decide)
    (branch 14 0x6000000000b00000000006800000000039c00000000000000000000 (by decide)
    (branch 15 0x6000000000b00000000006800000000039c00000000000000000000 (by decide)
    (branch 16 0x6000000000b00000000006800000000039c00000000000000000000 (by decide)
    (leaf 17 0x6000000000b00000000006800000000039c00000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x7000000000b00000000006840000000039c02000000000000000000 (by decide) (by decide +kernel)))
    (branch 16 0x7000000000b10000000006800000000039c04000000000000000000 (by decide)
    (leaf 17 0x7000000000b10000000006800000000039c04000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x8000000000b10000000006840000000039c06000000000000000000 (by decide) (by decide +kernel))))
    (branch 15 0x7000000040b00000000006880000000039c08000000000000000000 (by decide)
    (leaf 16 0x7000000020b00000000006880000000039c08000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0x8000000020b10000000006880000000039c0c000000000000000000 (by decide) (by decide +kernel))))
    (branch 14 0x7000000020b20000000006800000000039c10000000000000000000 (by decide)
    (branch 15 0x7000000010b20000000006800000000039c10000000000000000000 (by decide)
    (leaf 16 0x7000000008b20000000006800000000039c10000000000000000000 (by decide) (by decide +kernel))
    (branch 16 0x8000000008b30000000006800000000039c14000000000000000000 (by decide)
    (leaf 17 0x8000000004b30000000006800000000039c14000000000000000000 (by decide) (by decide +kernel))
    (branch 17 0x9000000004b30000000006840000000039c16000000000000000000 (by decide)
    (leaf 18 0x9000000002b30000000006840000000039c16000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0xa000000003b38000000006840000000039c17000000000000000000 (by decide) (by decide +kernel)))))
    (branch 15 0x8000000050b20000000006880000000039c18000000000000000000 (by decide)
    (leaf 16 0x8000000028b20000000006880000000039c18000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0x9000000029b30000000006880000000039c1c000000000000000000 (by decide) (by decide +kernel)))))
    (branch 13 0x7000000030b00000000006900000000039c20000000000000000000 (by decide)
    (branch 14 0x7000000018b00000000006900000000039c20000000000000000000 (by decide)
    (branch 15 0x700000000cb00000000006900000000039c20000000000000000000 (by decide)
    (leaf 16 0x7000000006b00000000006900000000039c20000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0x8000000006b10000000006900000000039c24000000000000000000 (by decide) (by decide +kernel)))
    (branch 15 0x800000004cb00000000006980000000039c28000000000000000000 (by decide)
    (leaf 16 0x8000000026b00000000006980000000039c28000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0x9000000026b10000000006980000000039c2c000000000000000000 (by decide) (by decide +kernel))))
    (branch 14 0x8000000038b20000000006900000000039c30000000000000000000 (by decide)
    (branch 15 0x800000001cb20000000006900000000039c30000000000000000000 (by decide)
    (leaf 16 0x800000000eb20000000006900000000039c30000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0x900000000eb30000000006900000000039c34000000000000000000 (by decide) (by decide +kernel)))
    (leaf 15 0x900000005db20000000006980000000039c38000000000000000000 (by decide) (by decide +kernel)))))
    (branch 12 0x7000000010b40000000006800000000039c40000000000000000000 (by decide)
    (branch 13 0x7000000008b40000000006800000000039c40000000000000000000 (by decide)
    (branch 14 0x7000000004b40000000006800000000039c40000000000000000000 (by decide)
    (branch 15 0x7000000002b40000000006800000000039c40000000000000000000 (by decide)
    (forced 16 0x7000000001b40000000006800000000039c40000000000000000000 (by decide)
    (branch 17 0x7000000000b40000000006800000000039c40000000000000000000 (by decide)
    (leaf 18 0x7000000000b40000000006800000000039c40000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0x8000000020b48000000006800000000039c41000000000000000000 (by decide) (by decide +kernel))))
    (forced 16 0x8000000009b50000000006800000000039c44000000000000000000 (by decide)
    (branch 17 0x8000000004b50000000006800000000039c44000000000000000000 (by decide)
    (leaf 18 0x8000000002b50000000006800000000039c44000000000000000000 (by decide) (by decide +kernel))
    (branch 18 0x9000000022b58000000006800000000039c45000000000000000000 (by decide)
    (leaf 19 0x9000000011b58000000006800000000039c45000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xa000000011b58000000006820000000039c45800000000000000000 (by decide) (by decide +kernel))))))
    (branch 15 0x8000000042b40000000006880000000039c48000000000000000000 (by decide)
    (forced 16 0x8000000021b40000000006880000000039c48000000000000000000 (by decide)
    (branch 17 0x8000000010b40000000006880000000039c48000000000000000000 (by decide)
    (leaf 18 0x8000000008b40000000006880000000039c48000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0x900000002cb48000000006880000000039c49000000000000000000 (by decide) (by decide +kernel))))
    (leaf 16 0x9000000029b50000000006880000000039c4c000000000000000000 (by decide) (by decide +kernel))))
    (branch 14 0x8000000024b60000000006800000000039c50000000000000000000 (by decide)
    (branch 15 0x8000000012b60000000006800000000039c50000000000000000000 (by decide)
    (leaf 16 0x8000000009b60000000006800000000039c50000000000000000000 (by decide) (by decide +kernel))
    (forced 16 0x900000000bb70000000006800000000039c54000000000000000000 (by decide)
    (forced 17 0x9000000005b70000000006800000000039c54000000000000000000 (by decide)
    (branch 18 0x9000000002b70000000006800000000039c54000000000000000000 (by decide)
    (leaf 19 0x9000000001b70000000006800000000039c54000000000000000000 (by decide) (by decide +kernel))
    (forced 19 0xa000000001b70000000006820000000039c54800000000000000000 (by decide)
    (branch 20 0xa000000000b70000000006820000000039c54800000000000000000 (by decide)
    (leaf 21 0xa000000000b70000000006820000000039c54800000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xb000000140b70000000006830000000039c54a00000000000000000 (by decide) (by decide +kernel))))))))
    (branch 15 0x9000000052b60000000006880000000039c58000000000000000000 (by decide)
    (leaf 16 0x9000000029b60000000006880000000039c58000000000000000000 (by decide) (by decide +kernel))
    (forced 16 0xa00000002bb70000000006880000000039c5c000000000000000000 (by decide)
    (forced 17 0xa000000015b70000000006880000000039c5c000000000000000000 (by decide)
    (branch 18 0xa00000000ab70000000006880000000039c5c000000000000000000 (by decide)
    (leaf 19 0xa000000005b70000000006880000000039c5c000000000000000000 (by decide) (by decide +kernel))
    (forced 19 0xb000000005b700000000068a0000000039c5c800000000000000000 (by decide)
    (branch 20 0xb000000002b700000000068a0000000039c5c800000000000000000 (by decide)
    (leaf 21 0xb000000001b700000000068a0000000039c5c800000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xc000000141b700000000068b0000000039c5ca00000000000000000 (by decide) (by decide +kernel))))))))))
    (branch 13 0x8000000038b40000000006900000000039c60000000000000000000 (by decide)
    (branch 14 0x800000001cb40000000006900000000039c60000000000000000000 (by decide)
    (branch 15 0x800000000eb40000000006900000000039c60000000000000000000 (by decide)
    (leaf 16 0x8000000007b40000000006900000000039c60000000000000000000 (by decide) (by decide +kernel))
    (forced 16 0x900000000fb50000000006900000000039c64000000000000000000 (by decide)
    (forced 17 0x9000000007b50000000006900000000039c64000000000000000000 (by decide)
    (forced 18 0x9000000003b50000000006900000000039c64000000000000000000 (by decide)
    (forced 19 0x9000000001b50000000006900000000039c64000000000000000000 (by decide)
    (branch 20 0x9000000000b50000000006900000000039c64000000000000000000 (by decide)
    (leaf 21 0x9000000000b50000000006900000000039c64000000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xa000000100b50000000006910000000039c64200000000000000000 (by decide) (by decide +kernel))))))))
    (branch 15 0x900000004eb40000000006980000000039c68000000000000000000 (by decide)
    (leaf 16 0x9000000027b40000000006980000000039c68000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0xa00000002fb50000000006980000000039c6c000000000000000000 (by decide) (by decide +kernel))))
    (forced 14 0x900000003db60000000006900000000039c70000000000000000000 (by decide)
    (branch 15 0x900000001eb60000000006900000000039c70000000000000000000 (by decide)
    (leaf 16 0x900000000fb60000000006900000000039c70000000000000000000 (by decide) (by decide +kernel))
    (forced 16 0xa00000000fb70000000006900000000039c74000000000000000000 (by decide)
    (forced 17 0xa000000007b70000000006900000000039c74000000000000000000 (by decide)
    (forced 18 0xa000000003b70000000006900000000039c74000000000000000000 (by decide)
    (forced 19 0xa000000001b70000000006900000000039c74000000000000000000 (by decide)
    (branch 20 0xa000000000b70000000006900000000039c74000000000000000000 (by decide)
    (branch 21 0xa000000000b70000000006900000000039c74000000000000000000 (by decide)
    (leaf 22 0xa000000000b70000000006900000000039c74000000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xb000000280b72000000006900000000039c74100000000000000000 (by decide) (by decide +kernel)))
    (branch 21 0xb000000140b70000000006910000000039c74200000000000000000 (by decide)
    (leaf 22 0xb0000000a0b70000000006910000000039c74200000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xc0000002a0b72000000006910000000039c74300000000000000000 (by decide) (by decide +kernel)))))))))))))
    (branch 11 0x7000000018b00000000006a00000000039c80000000000000000000 (by decide)
    (branch 12 0x700000000cb00000000006a00000000039c80000000000000000000 (by decide)
    (branch 13 0x7000000006b00000000006a00000000039c80000000000000000000 (by decide)
    (forced 14 0x7000000003b00000000006a00000000039c80000000000000000000 (by decide)
    (forced 15 0x7000000001b00000000006a00000000039c80000000000000000000 (by decide)
    (branch 16 0x7000000000b00000000006a00000000039c80000000000000000000 (by decide)
    (branch 17 0x7000000000b00000000006a00000000039c80000000000000000000 (by decide)
    (leaf 18 0x7000000000b00000000006a00000000039c80000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0x8000000000b08000000006a00000000039c81000000000000000000 (by decide) (by decide +kernel)))
    (branch 17 0x8000000000b00000000006a40000000039c82000000000000000000 (by decide)
    (branch 18 0x8000000000b00000000006a40000000039c82000000000000000000 (by decide)
    (leaf 19 0x8000000000b00000000006a40000000039c82000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0x9000000080b00000000006a60000000039c82800000000000000000 (by decide) (by decide +kernel)))
    (branch 18 0x9000000000b08000000006a40000000039c83000000000000000000 (by decide)
    (leaf 19 0x9000000000b08000000006a40000000039c83000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xa000000081b08000000006a60000000039c83800000000000000000 (by decide) (by decide +kernel)))))))
    (forced 14 0x8000000027b20000000006a00000000039c90000000000000000000 (by decide)
    (forced 15 0x8000000013b20000000006a00000000039c90000000000000000000 (by decide)
    (forced 16 0x8000000009b20000000006a00000000039c90000000000000000000 (by decide)
    (branch 17 0x8000000004b20000000006a00000000039c90000000000000000000 (by decide)
    (leaf 18 0x8000000002b20000000006a00000000039c90000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0x9000000002b28000000006a00000000039c91000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 13 0x8000000036b00000000006b00000000039ca0000000000000000000 (by decide)
    (forced 14 0x800000001bb00000000006b00000000039ca0000000000000000000 (by decide)
    (forced 15 0x800000000db00000000006b00000000039ca0000000000000000000 (by decide)
    (branch 16 0x8000000006b00000000006b00000000039ca0000000000000000000 (by decide)
    (leaf 17 0x8000000003b00000000006b00000000039ca0000000000000000000 (by decide) (by decide +kernel))
    (forced 17 0x9000000003b00000000006b40000000039ca2000000000000000000 (by decide)
    (forced 18 0x9000000001b00000000006b40000000039ca2000000000000000000 (by decide)
    (branch 19 0x9000000000b00000000006b40000000039ca2000000000000000000 (by decide)
    (branch 20 0x9000000000b00000000006b40000000039ca2000000000000000000 (by decide)
    (leaf 21 0x9000000000b00000000006b40000000039ca2000000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xa000000208b00000000006b50000000039ca2200000000000000000 (by decide) (by decide +kernel)))
    (leaf 20 0xa000000140b04000000006b40000000039ca2400000000000000000 (by decide) (by decide +kernel))))))))
    (leaf 14 0x900000003fb20000000006b00000000039cb0000000000000000000 (by decide) (by decide +kernel))))
    (branch 12 0x800000001cb40000000006a00000000039cc0000000000000000000 (by decide)
    (branch 13 0x800000000eb40000000006a00000000039cc0000000000000000000 (by decide)
    (forced 14 0x8000000007b40000000006a00000000039cc0000000000000000000 (by decide)
    (forced 15 0x8000000003b40000000006a00000000039cc0000000000000000000 (by decide)
    (forced 16 0x8000000001b40000000006a00000000039cc0000000000000000000 (by decide)
    (branch 17 0x8000000000b40000000006a00000000039cc0000000000000000000 (by decide)
    (branch 18 0x8000000000b40000000006a00000000039cc0000000000000000000 (by decide)
    (branch 19 0x8000000000b40000000006a00000000039cc0000000000000000000 (by decide)
    (leaf 20 0x8000000000b40000000006a00000000039cc0000000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0x9000000100b44000000006a00000000039cc0400000000000000000 (by decide) (by decide +kernel)))
    (branch 19 0x9000000080b40000000006a20000000039cc0800000000000000000 (by decide)
    (leaf 20 0x9000000040b40000000006a20000000039cc0800000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xa000000140b44000000006a20000000039cc0c00000000000000000 (by decide) (by decide +kernel))))
    (branch 18 0x9000000020b48000000006a00000000039cc1000000000000000000 (by decide)
    (branch 19 0x9000000010b48000000006a00000000039cc1000000000000000000 (by decide)
    (leaf 20 0x9000000008b48000000006a00000000039cc1000000000000000000 (by decide) (by decide +kernel))
    (branch 20 0xa000000108b4c000000006a00000000039cc1400000000000000000 (by decide)
    (leaf 21 0xa000000084b4c000000006a00000000039cc1400000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xb000000384b4c000000006a10000000039cc1600000000000000000 (by decide) (by decide +kernel))))
    (branch 19 0xa000000090b48000000006a20000000039cc1800000000000000000 (by decide)
    (leaf 20 0xa000000048b48000000006a20000000039cc1800000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xb000000149b4c000000006a20000000039cc1c00000000000000000 (by decide) (by decide +kernel))))))))
    (forced 14 0x9000000027b60000000006a00000000039cd0000000000000000000 (by decide)
    (forced 15 0x9000000013b60000000006a00000000039cd0000000000000000000 (by decide)
    (forced 16 0x9000000009b60000000006a00000000039cd0000000000000000000 (by decide)
    (branch 17 0x9000000004b60000000006a00000000039cd0000000000000000000 (by decide)
    (branch 18 0x9000000002b60000000006a00000000039cd0000000000000000000 (by decide)
    (forced 19 0x9000000001b60000000006a00000000039cd0000000000000000000 (by decide)
    (branch 20 0x9000000000b60000000006a00000000039cd0000000000000000000 (by decide)
    (branch 21 0x9000000000b60000000006a00000000039cd0000000000000000000 (by decide)
    (leaf 22 0x9000000000b60000000006a00000000039cd0000000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xa000000280b62000000006a00000000039cd0100000000000000000 (by decide) (by decide +kernel)))
    (leaf 21 0xa000000340b60000000006a10000000039cd0200000000000000000 (by decide) (by decide +kernel))))
    (forced 19 0xa000000081b60000000006a20000000039cd0800000000000000000 (by decide)
    (branch 20 0xa000000040b60000000006a20000000039cd0800000000000000000 (by decide)
    (branch 21 0xa000000020b60000000006a20000000039cd0800000000000000000 (by decide)
    (leaf 22 0xa000000010b60000000006a20000000039cd0800000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xb000000290b62000000006a20000000039cd0900000000000000000 (by decide) (by decide +kernel)))
    (leaf 21 0xb000000360b60000000006a30000000039cd0a00000000000000000 (by decide) (by decide +kernel)))))
    (branch 18 0xa000000022b68000000006a00000000039cd1000000000000000000 (by decide)
    (forced 19 0xa000000011b68000000006a00000000039cd1000000000000000000 (by decide)
    (branch 20 0xa000000008b68000000006a00000000039cd1000000000000000000 (by decide)
    (leaf 21 0xa000000004b68000000006a00000000039cd1000000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xb000000344b68000000006a10000000039cd1200000000000000000 (by decide) (by decide +kernel))))
    (forced 19 0xb000000091b68000000006a20000000039cd1800000000000000000 (by decide)
    (branch 20 0xb000000048b68000000006a20000000039cd1800000000000000000 (by decide)
    (branch 21 0xb000000024b68000000006a20000000039cd1800000000000000000 (by decide)
    (leaf 22 0xb000000012b68000000006a20000000039cd1800000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xc00000029ab6a000000006a20000000039cd1900000000000000000 (by decide) (by decide +kernel)))
    (branch 21 0xc000000364b68000000006a30000000039cd1a00000000000000000 (by decide)
    (leaf 22 0xc0000001b2b68000000006a30000000039cd1a00000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xd0000003bab6a000000006a30000000039cd1b00000000000000000 (by decide) (by decide +kernel)))))))))))
    (forced 13 0x900000003fb40000000006b00000000039ce0000000000000000000 (by decide)
    (forced 14 0x900000001fb40000000006b00000000039ce0000000000000000000 (by decide)
    (forced 15 0x900000000fb40000000006b00000000039ce0000000000000000000 (by decide)
    (forced 16 0x9000000007b40000000006b00000000039ce0000000000000000000 (by decide)
    (forced 17 0x9000000003b40000000006b00000000039ce0000000000000000000 (by decide)
    (forced 18 0x9000000001b40000000006b00000000039ce0000000000000000000 (by decide)
    (branch 19 0x9000000000b40000000006b00000000039ce0000000000000000000 (by decide)
    (branch 20 0x9000000000b40000000006b00000000039ce0000000000000000000 (by decide)
    (branch 21 0x9000000000b40000000006b00000000039ce0000000000000000000 (by decide)
    (leaf 22 0x9000000000b40000000006b00000000039ce0000000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xa000000200b42000000006b00000000039ce0100000000000000000 (by decide) (by decide +kernel)))
    (branch 21 0xa000000300b40000000006b10000000039ce0200000000000000000 (by decide)
    (leaf 22 0xa000000180b40000000006b10000000039ce0200000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xb000000380b42000000006b10000000039ce0300000000000000000 (by decide) (by decide +kernel))))
    (leaf 20 0xa000000140b44000000006b00000000039ce0400000000000000000 (by decide) (by decide +kernel))))))))))))
    (branch 10 0x700000000ab80000000006800000000039d00000000000000000000 (by decide)
    (forced 11 0x7000000005b80000000006800000000039d00000000000000000000 (by decide)
    (branch 12 0x7000000002b80000000006800000000039d00000000000000000000 (by decide)
    (forced 13 0x7000000001b80000000006800000000039d00000000000000000000 (by decide)
    (branch 14 0x7000000000b80000000006800000000039d00000000000000000000 (by decide)
    (branch 15 0x7000000000b80000000006800000000039d00000000000000000000 (by decide)
    (branch 16 0x7000000000b80000000006800000000039d00000000000000000000 (by decide)
    (branch 17 0x7000000000b80000000006800000000039d00000000000000000000 (by decide)
    (leaf 18 0x7000000000b80000000006800000000039d00000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0x8000000080b88000000006800000000039d01000000000000000000 (by decide) (by decide +kernel)))
    (branch 17 0x8000000040b80000000006840000000039d02000000000000000000 (by decide)
    (leaf 18 0x8000000020b80000000006840000000039d02000000000000000000 (by decide) (by decide +kernel))
    (branch 18 0x90000000a0b88000000006840000000039d03000000000000000000 (by decide)
    (leaf 19 0x9000000050b88000000006840000000039d03000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xa000000151b88000000006860000000039d03800000000000000000 (by decide) (by decide +kernel)))))
    (branch 16 0x8000000000b90000000006800000000039d04000000000000000000 (by decide)
    (branch 17 0x8000000000b90000000006800000000039d04000000000000000000 (by decide)
    (branch 18 0x8000000000b90000000006800000000039d04000000000000000000 (by decide)
    (leaf 19 0x8000000000b90000000006800000000039d04000000000000000000 (by decide) (by decide +kernel))
    (branch 19 0x9000000100b90000000006820000000039d04800000000000000000 (by decide)
    (leaf 20 0x9000000080b90000000006820000000039d04800000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xa000000080b94000000006820000000039d04c00000000000000000 (by decide) (by decide +kernel))))
    (branch 18 0x9000000080b98000000006800000000039d05000000000000000000 (by decide)
    (branch 19 0x9000000040b98000000006800000000039d05000000000000000000 (by decide)
    (leaf 20 0x9000000020b98000000006800000000039d05000000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xa000000022b9c000000006800000000039d05400000000000000000 (by decide) (by decide +kernel)))
    (branch 19 0xa000000140b98000000006820000000039d05800000000000000000 (by decide)
    (leaf 20 0xa0000000a0b98000000006820000000039d05800000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xb0000000a3b9c000000006820000000039d05c00000000000000000 (by decide) (by decide +kernel)))))
    (branch 17 0x9000000040b90000000006840000000039d06000000000000000000 (by decide)
    (branch 18 0x9000000020b90000000006840000000039d06000000000000000000 (by decide)
    (leaf 19 0x9000000010b90000000006840000000039d06000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xa000000110b90000000006860000000039d06800000000000000000 (by decide) (by decide +kernel)))
    (forced 18 0xa0000000a1b98000000006840000000039d07000000000000000000 (by decide)
    (branch 19 0xa000000050b98000000006840000000039d07000000000000000000 (by decide)
    (branch 20 0xa000000028b98000000006840000000039d07000000000000000000 (by decide)
    (leaf 21 0xa000000014b98000000006840000000039d07000000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xb000000014b98000000006850000000039d07200000000000000000 (by decide) (by decide +kernel)))
    (branch 20 0xb00000002ab9c000000006840000000039d07400000000000000000 (by decide)
    (leaf 21 0xb000000015b9c000000006840000000039d07400000000000000000 (by decide) (by decide +kernel))
    (forced 21 0xc000000015b9c000000006850000000039d07600000000000000000 (by decide)
    (branch 22 0xc00000000ab9c000000006850000000039d07600000000000000000 (by decide)
    (leaf 23 0xc000000005b9c000000006850000000039d07600000000000000000 (by decide) (by decide +kernel))
    (leaf 23 0xd000000005b9c000000006858000000039d07680000000000000000 (by decide) (by decide +kernel))))))))))
    (branch 15 0x8000000040b80000000006880000000039d08000000000000000000 (by decide)
    (branch 16 0x8000000020b80000000006880000000039d08000000000000000000 (by decide)
    (leaf 17 0x8000000010b80000000006880000000039d08000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x9000000050b800000000068c0000000039d0a000000000000000000 (by decide) (by decide +kernel)))
    (branch 16 0x9000000020b90000000006880000000039d0c000000000000000000 (by decide)
    (branch 17 0x9000000010b90000000006880000000039d0c000000000000000000 (by decide)
    (branch 18 0x9000000008b90000000006880000000039d0c000000000000000000 (by decide)
    (leaf 19 0x9000000004b90000000006880000000039d0c000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xa000000104b900000000068a0000000039d0c800000000000000000 (by decide) (by decide +kernel)))
    (branch 18 0xa000000088b98000000006880000000039d0d000000000000000000 (by decide)
    (leaf 19 0xa000000044b98000000006880000000039d0d000000000000000000 (by decide) (by decide +kernel))
    (branch 19 0xb000000144b980000000068a0000000039d0d800000000000000000 (by decide)
    (leaf 20 0xb0000000a2b980000000068a0000000039d0d800000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xc0000000b3b9c0000000068a0000000039d0dc00000000000000000 (by decide) (by decide +kernel)))))
    (forced 17 0xa000000051b900000000068c0000000039d0e000000000000000000 (by decide)
    (branch 18 0xa000000028b900000000068c0000000039d0e000000000000000000 (by decide)
    (branch 19 0xa000000014b900000000068c0000000039d0e000000000000000000 (by decide)
    (leaf 20 0xa00000000ab900000000068c0000000039d0e000000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xb00000001ab940000000068c0000000039d0e400000000000000000 (by decide) (by decide +kernel)))
    (leaf 19 0xb000000116b900000000068e0000000039d0e800000000000000000 (by decide) (by decide +kernel))))))))
    (forced 13 0x8000000035b80000000006900000000039d20000000000000000000 (by decide)
    (branch 14 0x800000001ab80000000006900000000039d20000000000000000000 (by decide)
    (forced 15 0x800000000db80000000006900000000039d20000000000000000000 (by decide)
    (branch 16 0x8000000006b80000000006900000000039d20000000000000000000 (by decide)
    (forced 17 0x8000000003b80000000006900000000039d20000000000000000000 (by decide)
    (forced 18 0x8000000001b80000000006900000000039d20000000000000000000 (by decide)
    (branch 19 0x8000000000b80000000006900000000039d20000000000000000000 (by decide)
    (leaf 20 0x8000000000b80000000006900000000039d20000000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0x9000000040b84000000006900000000039d20400000000000000000 (by decide) (by decide +kernel)))))
    (forced 17 0x9000000043b80000000006940000000039d22000000000000000000 (by decide)
    (forced 18 0x9000000021b80000000006940000000039d22000000000000000000 (by decide)
    (branch 19 0x9000000010b80000000006940000000039d22000000000000000000 (by decide)
    (leaf 20 0x9000000008b80000000006940000000039d22000000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xa000000048b84000000006940000000039d22400000000000000000 (by decide) (by decide +kernel)))))))
    (forced 15 0x900000004db80000000006980000000039d28000000000000000000 (by decide)
    (branch 16 0x9000000026b80000000006980000000039d28000000000000000000 (by decide)
    (leaf 17 0x9000000013b80000000006980000000039d28000000000000000000 (by decide) (by decide +kernel))
    (forced 17 0xa000000053b800000000069c0000000039d2a000000000000000000 (by decide)
    (forced 18 0xa000000029b800000000069c0000000039d2a000000000000000000 (by decide)
    (branch 19 0xa000000014b800000000069c0000000039d2a000000000000000000 (by decide)
    (leaf 20 0xa00000000ab800000000069c0000000039d2a000000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xb00000005ab840000000069c0000000039d2a400000000000000000 (by decide) (by decide +kernel)))))))))))
    (forced 11 0x800000001db80000000006a00000000039d80000000000000000000 (by decide)
    (branch 12 0x800000000eb80000000006a00000000039d80000000000000000000 (by decide)
    (forced 13 0x8000000007b80000000006a00000000039d80000000000000000000 (by decide)
    (forced 14 0x8000000003b80000000006a00000000039d80000000000000000000 (by decide)
    (forced 15 0x8000000001b80000000006a00000000039d80000000000000000000 (by decide)
    (branch 16 0x8000000000b80000000006a00000000039d80000000000000000000 (by decide)
    (branch 17 0x8000000000b80000000006a00000000039d80000000000000000000 (by decide)
    (branch 18 0x8000000000b80000000006a00000000039d80000000000000000000 (by decide)
    (branch 19 0x8000000000b80000000006a00000000039d80000000000000000000 (by decide)
    (branch 20 0x8000000000b80000000006a00000000039d80000000000000000000 (by decide)
    (leaf 21 0x8000000000b80000000006a00000000039d80000000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0x9000000200b80000000006a10000000039d80200000000000000000 (by decide) (by decide +kernel)))
    (branch 20 0x9000000100b84000000006a00000000039d80400000000000000000 (by decide)
    (leaf 21 0x9000000080b84000000006a00000000039d80400000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xa000000280b84000000006a10000000039d80600000000000000000 (by decide) (by decide +kernel))))
    (branch 19 0x9000000180b80000000006a20000000039d80800000000000000000 (by decide)
    (leaf 20 0x90000000c0b80000000006a20000000039d80800000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xa0000001c0b84000000006a20000000039d80c00000000000000000 (by decide) (by decide +kernel))))
    (branch 18 0x9000000080b88000000006a00000000039d81000000000000000000 (by decide)
    (branch 19 0x9000000040b88000000006a00000000039d81000000000000000000 (by decide)
    (branch 20 0x9000000020b88000000006a00000000039d81000000000000000000 (by decide)
    (leaf 21 0x9000000010b88000000006a00000000039d81000000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xa000000210b88000000006a10000000039d81200000000000000000 (by decide) (by decide +kernel)))
    (leaf 20 0xa000000120b8c000000006a00000000039d81400000000000000000 (by decide) (by decide +kernel)))
    (branch 19 0xa0000001c0b88000000006a20000000039d81800000000000000000 (by decide)
    (branch 20 0xa0000000e0b88000000006a20000000039d81800000000000000000 (by decide)
    (leaf 21 0xa000000070b88000000006a20000000039d81800000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xb000000270b88000000006a30000000039d81a00000000000000000 (by decide) (by decide +kernel)))
    (leaf 20 0xb0000001e1b8c000000006a20000000039d81c00000000000000000 (by decide) (by decide +kernel)))))
    (branch 17 0x9000000040b80000000006a40000000039d82000000000000000000 (by decide)
    (branch 18 0x9000000020b80000000006a40000000039d82000000000000000000 (by decide)
    (branch 19 0x9000000010b80000000006a40000000039d82000000000000000000 (by decide)
    (branch 20 0x9000000008b80000000006a40000000039d82000000000000000000 (by decide)
    (leaf 21 0x9000000004b80000000006a40000000039d82000000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xa000000204b80000000006a50000000039d82200000000000000000 (by decide) (by decide +kernel)))
    (branch 20 0xa000000108b84000000006a40000000039d82400000000000000000 (by decide)
    (leaf 21 0xa000000084b84000000006a40000000039d82400000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xb000000284b84000000006a50000000039d82600000000000000000 (by decide) (by decide +kernel))))
    (branch 19 0xa000000190b80000000006a60000000039d82800000000000000000 (by decide)
    (leaf 20 0xa0000000c8b80000000006a60000000039d82800000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xb0000001c8b84000000006a60000000039d82c00000000000000000 (by decide) (by decide +kernel))))
    (branch 18 0xa0000000a0b88000000006a40000000039d83000000000000000000 (by decide)
    (branch 19 0xa000000050b88000000006a40000000039d83000000000000000000 (by decide)
    (branch 20 0xa000000028b88000000006a40000000039d83000000000000000000 (by decide)
    (leaf 21 0xa000000014b88000000006a40000000039d83000000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xb000000214b88000000006a50000000039d83200000000000000000 (by decide) (by decide +kernel)))
    (branch 20 0xb000000128b8c000000006a40000000039d83400000000000000000 (by decide)
    (branch 21 0xb000000094b8c000000006a40000000039d83400000000000000000 (by decide)
    (leaf 22 0xb00000004ab8c000000006a40000000039d83400000000000000000 (by decide) (by decide +kernel))
    (branch 22 0xc00000004ab8e000000006a40000000039d83500000000000000000 (by decide)
    (leaf 23 0xc000000025b8e000000006a40000000039d83500000000000000000 (by decide) (by decide +kernel))
    (leaf 23 0xd000000025b8e000000006a48000000039d83580000000000000000 (by decide) (by decide +kernel))))
    (branch 21 0xc000000294b8c000000006a50000000039d83600000000000000000 (by decide)
    (leaf 22 0xc00000014ab8c000000006a50000000039d83600000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xd00000014bb8e000000006a50000000039d83700000000000000000 (by decide) (by decide +kernel)))))
    (forced 19 0xb0000001d1b88000000006a60000000039d83800000000000000000 (by decide)
    (branch 20 0xb0000000e8b88000000006a60000000039d83800000000000000000 (by decide)
    (leaf 21 0xb000000074b88000000006a60000000039d83800000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xc000000276b88000000006a70000000039d83a00000000000000000 (by decide) (by decide +kernel))))))))))
    (forced 13 0x9000000037b80000000006b00000000039da0000000000000000000 (by decide)
    (forced 14 0x900000001bb80000000006b00000000039da0000000000000000000 (by decide)
    (forced 15 0x900000000db80000000006b00000000039da0000000000000000000 (by decide)
    (branch 16 0x9000000006b80000000006b00000000039da0000000000000000000 (by decide)
    (forced 17 0x9000000003b80000000006b00000000039da0000000000000000000 (by decide)
    (forced 18 0x9000000001b80000000006b00000000039da0000000000000000000 (by decide)
    (branch 19 0x9000000000b80000000006b00000000039da0000000000000000000 (by decide)
    (branch 20 0x9000000000b80000000006b00000000039da0000000000000000000 (by decide)
    (branch 21 0x9000000000b80000000006b00000000039da0000000000000000000 (by decide)
    (branch 22 0x9000000000b80000000006b00000000039da0000000000000000000 (by decide)
    (leaf 23 0x9000000000b80000000006b00000000039da0000000000000000000 (by decide) (by decide +kernel))
    (leaf 23 0xa000000200b80000000006b08000000039da0080000000000000000 (by decide) (by decide +kernel)))
    (branch 22 0xa000000000b82000000006b00000000039da0100000000000000000 (by decide)
    (branch 23 0xa000000000b82000000006b00000000039da0100000000000000000 (by decide)
    (leaf 24 0xa000000000b82000000006b00000000039da0100000000000000000 (by decide) (by decide +kernel))
    (leaf 24 0xb000000400b83000000006b00000000039da0140000000000000000 (by decide) (by decide +kernel)))
    (branch 23 0xb000000200b82000000006b08000000039da0180000000000000000 (by decide)
    (leaf 24 0xb000000100b82000000006b08000000039da0180000000000000000 (by decide) (by decide +kernel))
    (leaf 24 0xc000000501b83000000006b08000000039da01c0000000000000000 (by decide) (by decide +kernel)))))
    (branch 21 0xa000000200b80000000006b10000000039da0200000000000000000 (by decide)
    (branch 22 0xa000000100b80000000006b10000000039da0200000000000000000 (by decide)
    (leaf 23 0xa000000080b80000000006b10000000039da0200000000000000000 (by decide) (by decide +kernel))
    (leaf 23 0xb000000280b80000000006b18000000039da0280000000000000000 (by decide) (by decide +kernel)))
    (branch 22 0xb000000100b82000000006b10000000039da0300000000000000000 (by decide)
    (branch 23 0xb000000080b82000000006b10000000039da0300000000000000000 (by decide)
    (leaf 24 0xb000000040b82000000006b10000000039da0300000000000000000 (by decide) (by decide +kernel))
    (leaf 24 0xc000000440b83000000006b10000000039da0340000000000000000 (by decide) (by decide +kernel)))
    (leaf 23 0xc000000281b82000000006b18000000039da0380000000000000000 (by decide) (by decide +kernel)))))
    (branch 20 0xa000000140b84000000006b00000000039da0400000000000000000 (by decide)
    (branch 21 0xa0000000a0b84000000006b00000000039da0400000000000000000 (by decide)
    (leaf 22 0xa000000050b84000000006b00000000039da0400000000000000000 (by decide) (by decide +kernel))
    (branch 22 0xb000000050b86000000006b00000000039da0500000000000000000 (by decide)
    (leaf 23 0xb000000028b86000000006b00000000039da0500000000000000000 (by decide) (by decide +kernel))
    (leaf 23 0xc000000228b86000000006b08000000039da0580000000000000000 (by decide) (by decide +kernel))))
    (branch 21 0xb0000002a0b84000000006b10000000039da0600000000000000000 (by decide)
    (leaf 22 0xb000000150b84000000006b10000000039da0600000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xc000000151b86000000006b10000000039da0700000000000000000 (by decide) (by decide +kernel)))))))
    (forced 17 0xa000000043b80000000006b40000000039da2000000000000000000 (by decide)
    (forced 18 0xa000000021b80000000006b40000000039da2000000000000000000 (by decide)
    (branch 19 0xa000000010b80000000006b40000000039da2000000000000000000 (by decide)
    (branch 20 0xa000000008b80000000006b40000000039da2000000000000000000 (by decide)
    (branch 21 0xa000000004b80000000006b40000000039da2000000000000000000 (by decide)
    (branch 22 0xa000000002b80000000006b40000000039da2000000000000000000 (by decide)
    (forced 23 0xa000000001b80000000006b40000000039da2000000000000000000 (by decide)
    (branch 24 0xa000000000b80000000006b40000000039da2000000000000000000 (by decide)
    (leaf 25 0xa000000000b80000000006b40000000039da2000000000000000000 (by decide) (by decide +kernel))
    (leaf 25 0xb000000800b80000000006b44000000039da2020000000000000000 (by decide) (by decide +kernel))))
    (leaf 23 0xb000000221b80000000006b48000000039da2080000000000000000 (by decide) (by decide +kernel)))
    (branch 22 0xb000000002b82000000006b40000000039da2100000000000000000 (by decide)
    (forced 23 0xb000000001b82000000006b40000000039da2100000000000000000 (by decide)
    (branch 24 0xb000000000b82000000006b40000000039da2100000000000000000 (by decide)
    (leaf 25 0xb000000000b82000000006b40000000039da2100000000000000000 (by decide) (by decide +kernel))
    (leaf 25 0xc000000800b82000000006b44000000039da2120000000000000000 (by decide) (by decide +kernel))))
    (forced 23 0xc000000221b82000000006b48000000039da2180000000000000000 (by decide)
    (branch 24 0xc000000110b82000000006b48000000039da2180000000000000000 (by decide)
    (leaf 25 0xc000000088b82000000006b48000000039da2180000000000000000 (by decide) (by decide +kernel))
    (leaf 25 0xd000000888b82000000006b4c000000039da21a0000000000000000 (by decide) (by decide +kernel))))))
    (branch 21 0xb00000020cb80000000006b50000000039da2200000000000000000 (by decide)
    (branch 22 0xb000000106b80000000006b50000000039da2200000000000000000 (by decide)
    (leaf 23 0xb000000083b80000000006b50000000039da2200000000000000000 (by decide) (by decide +kernel))
    (leaf 23 0xc0000002a3b80000000006b58000000039da2280000000000000000 (by decide) (by decide +kernel)))
    (branch 22 0xc000000106b82000000006b50000000039da2300000000000000000 (by decide)
    (forced 23 0xc000000083b82000000006b50000000039da2300000000000000000 (by decide)
    (forced 24 0xc000000041b82000000006b50000000039da2300000000000000000 (by decide)
    (leaf 25 0xc000000020b82000000006b50000000039da2300000000000000000 (by decide) (by decide +kernel))))
    (leaf 23 0xd0000002a3b82000000006b58000000039da2380000000000000000 (by decide) (by decide +kernel)))))
    (branch 20 0xb000000148b84000000006b40000000039da2400000000000000000 (by decide)
    (branch 21 0xb0000000a4b84000000006b40000000039da2400000000000000000 (by decide)
    (leaf 22 0xb000000052b84000000006b40000000039da2400000000000000000 (by decide) (by decide +kernel))
    (branch 22 0xc000000052b86000000006b40000000039da2500000000000000000 (by decide)
    (leaf 23 0xc000000029b86000000006b40000000039da2500000000000000000 (by decide) (by decide +kernel))
    (forced 23 0xd00000022db86000000006b48000000039da2580000000000000000 (by decide)
    (branch 24 0xd000000116b86000000006b48000000039da2580000000000000000 (by decide)
    (leaf 25 0xd00000008bb86000000006b48000000039da2580000000000000000 (by decide) (by decide +kernel))
    (leaf 25 0xe00000088bb86000000006b4c000000039da25a0000000000000000 (by decide) (by decide +kernel))))))
    (branch 21 0xc0000002acb84000000006b50000000039da2600000000000000000 (by decide)
    (leaf 22 0xc000000156b84000000006b50000000039da2600000000000000000 (by decide) (by decide +kernel))
    (forced 22 0xd000000157b86000000006b50000000039da2700000000000000000 (by decide)
    (forced 23 0xd0000000abb86000000006b50000000039da2700000000000000000 (by decide)
    (forced 24 0xd000000055b86000000006b50000000039da2700000000000000000 (by decide)
    (leaf 25 0xd00000002ab86000000006b50000000039da2700000000000000000 (by decide) (by decide +kernel))))))))))))))))))))))
    (branch 5 0x400000000280000000000700000000003a000000000000000000000 (by decide)
    (forced 6 0x400000000180000000000700000000003a000000000000000000000 (by decide)
    (branch 7 0x400000000080000000000700000000003a000000000000000000000 (by decide)
    (central 0x400000000080000000000700000000003a000000000000000000000 (by decide))
    (central 0x500000000490000000000700000000003a400000000000000000000 (by decide))))
    (forced 6 0x5000000001a0000000000700000000003b000000000000000000000 (by decide)
    (branch 7 0x5000000000a0000000000700000000003b000000000000000000000 (by decide)
    (central 0x5000000000a0000000000700000000003b000000000000000000000 (by decide))
    (branch 8 0x6000000004b0000000000700000000003b400000000000000000000 (by decide)
    (branch 9 0x6000000002b0000000000700000000003b400000000000000000000 (by decide)
    (forced 10 0x6000000001b0000000000700000000003b400000000000000000000 (by decide)
    (branch 11 0x6000000000b0000000000700000000003b400000000000000000000 (by decide)
    (branch 12 0x6000000000b0000000000700000000003b400000000000000000000 (by decide)
    (branch 13 0x6000000000b0000000000700000000003b400000000000000000000 (by decide)
    (branch 14 0x6000000000b0000000000700000000003b400000000000000000000 (by decide)
    (branch 15 0x6000000000b0000000000700000000003b400000000000000000000 (by decide)
    (branch 16 0x6000000000b0000000000700000000003b400000000000000000000 (by decide)
    (leaf 17 0x6000000000b0000000000700000000003b400000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x7000000000b0000000000704000000003b402000000000000000000 (by decide) (by decide +kernel)))
    (branch 16 0x7000000000b1000000000700000000003b404000000000000000000 (by decide)
    (leaf 17 0x7000000000b1000000000700000000003b404000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x8000000000b1000000000704000000003b406000000000000000000 (by decide) (by decide +kernel))))
    (branch 15 0x7000000040b0000000000708000000003b408000000000000000000 (by decide)
    (leaf 16 0x7000000020b0000000000708000000003b408000000000000000000 (by decide) (by decide +kernel))
    (branch 16 0x8000000020b1000000000708000000003b40c000000000000000000 (by decide)
    (leaf 17 0x8000000010b1000000000708000000003b40c000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x9000000011b100000000070c000000003b40e000000000000000000 (by decide) (by decide +kernel)))))
    (branch 14 0x7000000020b2000000000700000000003b410000000000000000000 (by decide)
    (branch 15 0x7000000010b2000000000700000000003b410000000000000000000 (by decide)
    (leaf 16 0x7000000008b2000000000700000000003b410000000000000000000 (by decide) (by decide +kernel))
    (branch 16 0x8000000008b3000000000700000000003b414000000000000000000 (by decide)
    (leaf 17 0x8000000004b3000000000700000000003b414000000000000000000 (by decide) (by decide +kernel))
    (branch 17 0x9000000004b3000000000704000000003b416000000000000000000 (by decide)
    (leaf 18 0x9000000002b3000000000704000000003b416000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0xa000000003b3800000000704000000003b417000000000000000000 (by decide) (by decide +kernel)))))
    (branch 15 0x8000000050b2000000000708000000003b418000000000000000000 (by decide)
    (leaf 16 0x8000000028b2000000000708000000003b418000000000000000000 (by decide) (by decide +kernel))
    (forced 16 0x9000000029b3000000000708000000003b41c000000000000000000 (by decide)
    (branch 17 0x9000000014b3000000000708000000003b41c000000000000000000 (by decide)
    (leaf 18 0x900000000ab3000000000708000000003b41c000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0xa00000000ab3800000000708000000003b41d000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 13 0x7000000010b0000000000710000000003b420000000000000000000 (by decide)
    (branch 14 0x7000000008b0000000000710000000003b420000000000000000000 (by decide)
    (branch 15 0x7000000004b0000000000710000000003b420000000000000000000 (by decide)
    (branch 16 0x7000000002b0000000000710000000003b420000000000000000000 (by decide)
    (leaf 17 0x7000000001b0000000000710000000003b420000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x8000000001b0000000000714000000003b422000000000000000000 (by decide) (by decide +kernel)))
    (branch 16 0x8000000002b1000000000710000000003b424000000000000000000 (by decide)
    (leaf 17 0x8000000001b1000000000710000000003b424000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x9000000001b1000000000714000000003b426000000000000000000 (by decide) (by decide +kernel))))
    (branch 15 0x8000000044b0000000000718000000003b428000000000000000000 (by decide)
    (leaf 16 0x8000000022b0000000000718000000003b428000000000000000000 (by decide) (by decide +kernel))
    (branch 16 0x9000000022b1000000000718000000003b42c000000000000000000 (by decide)
    (forced 17 0x9000000011b1000000000718000000003b42c000000000000000000 (by decide)
    (branch 18 0x9000000008b1000000000718000000003b42c000000000000000000 (by decide)
    (leaf 19 0x9000000004b1000000000718000000003b42c000000000000000000 (by decide) (by decide +kernel))
    (branch 19 0xa000000004b100000000071a000000003b42c800000000000000000 (by decide)
    (leaf 20 0xa000000002b100000000071a000000003b42c800000000000000000 (by decide) (by decide +kernel))
    (branch 20 0xb000000042b140000000071a000000003b42cc00000000000000000 (by decide)
    (leaf 21 0xb000000021b140000000071a000000003b42cc00000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xc0000000a1b140000000071b000000003b42ce00000000000000000 (by decide) (by decide +kernel))))))
    (leaf 17 0xa000000013b100000000071c000000003b42e000000000000000000 (by decide) (by decide +kernel)))))
    (branch 14 0x8000000028b2000000000710000000003b430000000000000000000 (by decide)
    (branch 15 0x8000000014b2000000000710000000003b430000000000000000000 (by decide)
    (branch 16 0x800000000ab2000000000710000000003b430000000000000000000 (by decide)
    (leaf 17 0x8000000005b2000000000710000000003b430000000000000000000 (by decide) (by decide +kernel))
    (forced 17 0x9000000005b2000000000714000000003b432000000000000000000 (by decide)
    (branch 18 0x9000000002b2000000000714000000003b432000000000000000000 (by decide)
    (leaf 19 0x9000000001b2000000000714000000003b432000000000000000000 (by decide) (by decide +kernel))
    (forced 19 0xa000000001b2000000000716000000003b432800000000000000000 (by decide)
    (branch 20 0xa000000000b2000000000716000000003b432800000000000000000 (by decide)
    (leaf 21 0xa000000000b2000000000716000000003b432800000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xb00000008ab2000000000717000000003b432a00000000000000000 (by decide) (by decide +kernel)))))))
    (branch 16 0x900000000ab3000000000710000000003b434000000000000000000 (by decide)
    (leaf 17 0x9000000005b3000000000710000000003b434000000000000000000 (by decide) (by decide +kernel))
    (forced 17 0xa000000005b3000000000714000000003b436000000000000000000 (by decide)
    (branch 18 0xa000000002b3000000000714000000003b436000000000000000000 (by decide)
    (leaf 19 0xa000000001b3000000000714000000003b436000000000000000000 (by decide) (by decide +kernel))
    (forced 19 0xb000000005b3000000000716000000003b436800000000000000000 (by decide)
    (branch 20 0xb000000002b3000000000716000000003b436800000000000000000 (by decide)
    (leaf 21 0xb000000001b3000000000716000000003b436800000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xc00000008bb3000000000717000000003b436a00000000000000000 (by decide) (by decide +kernel))))))))
    (forced 15 0x9000000055b2000000000718000000003b438000000000000000000 (by decide)
    (branch 16 0x900000002ab2000000000718000000003b438000000000000000000 (by decide)
    (leaf 17 0x9000000015b2000000000718000000003b438000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0xa000000017b200000000071c000000003b43a000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 12 0x7000000000b4000000000700000000003b440000000000000000000 (by decide)
    (branch 13 0x7000000000b4000000000700000000003b440000000000000000000 (by decide)
    (branch 14 0x7000000000b4000000000700000000003b440000000000000000000 (by decide)
    (branch 15 0x7000000000b4000000000700000000003b440000000000000000000 (by decide)
    (branch 16 0x7000000000b4000000000700000000003b440000000000000000000 (by decide)
    (branch 17 0x7000000000b4000000000700000000003b440000000000000000000 (by decide)
    (leaf 18 0x7000000000b4000000000700000000003b440000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0x8000000020b4800000000700000000003b441000000000000000000 (by decide) (by decide +kernel)))
    (branch 17 0x8000000000b4000000000704000000003b442000000000000000000 (by decide)
    (branch 18 0x8000000000b4000000000704000000003b442000000000000000000 (by decide)
    (leaf 19 0x8000000000b4000000000704000000003b442000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0x9000000040b4000000000706000000003b442800000000000000000 (by decide) (by decide +kernel)))
    (leaf 18 0x9000000020b4800000000704000000003b443000000000000000000 (by decide) (by decide +kernel))))
    (branch 16 0x8000000008b5000000000700000000003b444000000000000000000 (by decide)
    (branch 17 0x8000000004b5000000000700000000003b444000000000000000000 (by decide)
    (leaf 18 0x8000000002b5000000000700000000003b444000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0x9000000022b5800000000700000000003b445000000000000000000 (by decide) (by decide +kernel)))
    (branch 17 0x9000000004b5000000000704000000003b446000000000000000000 (by decide)
    (leaf 18 0x9000000002b5000000000704000000003b446000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0xa000000023b5800000000704000000003b447000000000000000000 (by decide) (by decide +kernel)))))
    (branch 15 0x8000000040b4000000000708000000003b448000000000000000000 (by decide)
    (branch 16 0x8000000020b4000000000708000000003b448000000000000000000 (by decide)
    (leaf 17 0x8000000010b4000000000708000000003b448000000000000000000 (by decide) (by decide +kernel))
    (branch 17 0x9000000010b400000000070c000000003b44a000000000000000000 (by decide)
    (leaf 18 0x9000000008b400000000070c000000003b44a000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0xa00000002cb480000000070c000000003b44b000000000000000000 (by decide) (by decide +kernel))))
    (branch 16 0x9000000028b5000000000708000000003b44c000000000000000000 (by decide)
    (leaf 17 0x9000000014b5000000000708000000003b44c000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0xa000000015b500000000070c000000003b44e000000000000000000 (by decide) (by decide +kernel)))))
    (branch 14 0x8000000020b6000000000700000000003b450000000000000000000 (by decide)
    (branch 15 0x8000000010b6000000000700000000003b450000000000000000000 (by decide)
    (branch 16 0x8000000008b6000000000700000000003b450000000000000000000 (by decide)
    (branch 17 0x8000000004b6000000000700000000003b450000000000000000000 (by decide)
    (leaf 18 0x8000000002b6000000000700000000003b450000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0x9000000022b6800000000700000000003b451000000000000000000 (by decide) (by decide +kernel)))
    (branch 17 0x9000000004b6000000000704000000003b452000000000000000000 (by decide)
    (leaf 18 0x9000000002b6000000000704000000003b452000000000000000000 (by decide) (by decide +kernel))
    (branch 18 0xa000000022b6800000000704000000003b453000000000000000000 (by decide)
    (leaf 19 0xa000000011b6800000000704000000003b453000000000000000000 (by decide) (by decide +kernel))
    (forced 19 0xb000000051b6800000000706000000003b453800000000000000000 (by decide)
    (branch 20 0xb000000028b6800000000706000000003b453800000000000000000 (by decide)
    (leaf 21 0xb000000014b6800000000706000000003b453800000000000000000 (by decide) (by decide +kernel))
    (branch 21 0xc000000116b6800000000707000000003b453a00000000000000000 (by decide)
    (leaf 22 0xc00000008bb6800000000707000000003b453a00000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xd00000029bb6a00000000707000000003b453b00000000000000000 (by decide) (by decide +kernel))))))))
    (branch 16 0x900000000ab7000000000700000000003b454000000000000000000 (by decide)
    (forced 17 0x9000000005b7000000000700000000003b454000000000000000000 (by decide)
    (branch 18 0x9000000002b7000000000700000000003b454000000000000000000 (by decide)
    (leaf 19 0x9000000001b7000000000700000000003b454000000000000000000 (by decide) (by decide +kernel))
    (forced 19 0xa000000041b7000000000702000000003b454800000000000000000 (by decide)
    (branch 20 0xa000000020b7000000000702000000003b454800000000000000000 (by decide)
    (leaf 21 0xa000000010b7000000000702000000003b454800000000000000000 (by decide) (by decide +kernel))
    (branch 21 0xb000000110b7000000000703000000003b454a00000000000000000 (by decide)
    (leaf 22 0xb000000088b7000000000703000000003b454a00000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xc00000028cb7200000000703000000003b454b00000000000000000 (by decide) (by decide +kernel)))))))
    (forced 17 0xa000000005b7000000000704000000003b456000000000000000000 (by decide)
    (branch 18 0xa000000002b7000000000704000000003b456000000000000000000 (by decide)
    (forced 19 0xa000000001b7000000000704000000003b456000000000000000000 (by decide)
    (branch 20 0xa000000000b7000000000704000000003b456000000000000000000 (by decide)
    (leaf 21 0xa000000000b7000000000704000000003b456000000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xb000000100b7000000000705000000003b456200000000000000000 (by decide) (by decide +kernel))))
    (forced 19 0xb000000041b7000000000706000000003b456800000000000000000 (by decide)
    (branch 20 0xb000000020b7000000000706000000003b456800000000000000000 (by decide)
    (branch 21 0xb000000010b7000000000706000000003b456800000000000000000 (by decide)
    (leaf 22 0xb000000008b7000000000706000000003b456800000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xc00000029cb7200000000706000000003b456900000000000000000 (by decide) (by decide +kernel)))
    (branch 21 0xc000000112b7000000000707000000003b456a00000000000000000 (by decide)
    (forced 22 0xc000000089b7000000000707000000003b456a00000000000000000 (by decide)
    (branch 23 0xc000000044b7000000000707000000003b456a00000000000000000 (by decide)
    (leaf 24 0xc000000022b7000000000707000000003b456a00000000000000000 (by decide) (by decide +kernel))
    (leaf 24 0xd0000000b2b7100000000707000000003b456a40000000000000000 (by decide) (by decide +kernel))))
    (forced 22 0xd00000029db7200000000707000000003b456b00000000000000000 (by decide)
    (branch 23 0xd00000014eb7200000000707000000003b456b00000000000000000 (by decide)
    (leaf 24 0xd0000000a7b7200000000707000000003b456b00000000000000000 (by decide) (by decide +kernel))
    (leaf 24 0xe0000000b7b7300000000707000000003b456b40000000000000000 (by decide) (by decide +kernel)))))))))))
    (branch 15 0x9000000050b6000000000708000000003b458000000000000000000 (by decide)
    (branch 16 0x9000000028b6000000000708000000003b458000000000000000000 (by decide)
    (leaf 17 0x9000000014b6000000000708000000003b458000000000000000000 (by decide) (by decide +kernel))
    (branch 17 0xa000000014b600000000070c000000003b45a000000000000000000 (by decide)
    (branch 18 0xa00000000ab600000000070c000000003b45a000000000000000000 (by decide)
    (leaf 19 0xa000000005b600000000070c000000003b45a000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xb000000047b600000000070e000000003b45a800000000000000000 (by decide) (by decide +kernel)))
    (branch 18 0xb00000002eb680000000070c000000003b45b000000000000000000 (by decide)
    (leaf 19 0xb000000017b680000000070c000000003b45b000000000000000000 (by decide) (by decide +kernel))
    (forced 19 0xc000000057b680000000070e000000003b45b800000000000000000 (by decide)
    (forced 20 0xc00000002bb680000000070e000000003b45b800000000000000000 (by decide)
    (forced 21 0xc000000015b680000000070e000000003b45b800000000000000000 (by decide)
    (branch 22 0xc00000000ab680000000070e000000003b45b800000000000000000 (by decide)
    (leaf 23 0xc000000005b680000000070e000000003b45b800000000000000000 (by decide) (by decide +kernel))
    (leaf 23 0xd00000050db680000000070e800000003b45b880000000000000000 (by decide) (by decide +kernel)))))))))
    (forced 16 0xa00000002bb7000000000708000000003b45c000000000000000000 (by decide)
    (forced 17 0xa000000015b7000000000708000000003b45c000000000000000000 (by decide)
    (branch 18 0xa00000000ab7000000000708000000003b45c000000000000000000 (by decide)
    (leaf 19 0xa000000005b7000000000708000000003b45c000000000000000000 (by decide) (by decide +kernel))
    (forced 19 0xb000000045b700000000070a000000003b45c800000000000000000 (by decide)
    (branch 20 0xb000000022b700000000070a000000003b45c800000000000000000 (by decide)
    (leaf 21 0xb000000011b700000000070a000000003b45c800000000000000000 (by decide) (by decide +kernel))
    (forced 21 0xc000000111b700000000070b000000003b45ca00000000000000000 (by decide)
    (branch 22 0xc000000088b700000000070b000000003b45ca00000000000000000 (by decide)
    (leaf 23 0xc000000044b700000000070b000000003b45ca00000000000000000 (by decide) (by decide +kernel))
    (leaf 23 0xd00000054eb700000000070b800000003b45ca80000000000000000 (by decide) (by decide +kernel))))))))))))
    (branch 13 0x8000000010b4000000000710000000003b460000000000000000000 (by decide)
    (branch 14 0x8000000008b4000000000710000000003b460000000000000000000 (by decide)
    (branch 15 0x8000000004b4000000000710000000003b460000000000000000000 (by decide)
    (branch 16 0x8000000002b4000000000710000000003b460000000000000000000 (by decide)
    (leaf 17 0x8000000001b4000000000710000000003b460000000000000000000 (by decide) (by decide +kernel))
    (forced 17 0x9000000001b4000000000714000000003b462000000000000000000 (by decide)
    (branch 18 0x9000000000b4000000000714000000003b462000000000000000000 (by decide)
    (leaf 19 0x9000000000b4000000000714000000003b462000000000000000000 (by decide) (by decide +kernel))
    (branch 19 0xa000000040b4000000000716000000003b462800000000000000000 (by decide)
    (leaf 20 0xa000000020b4000000000716000000003b462800000000000000000 (by decide) (by decide +kernel))
    (branch 20 0xb000000060b4400000000716000000003b462c00000000000000000 (by decide)
    (leaf 21 0xb000000030b4400000000716000000003b462c00000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xc0000001bbb4400000000717000000003b462e00000000000000000 (by decide) (by decide +kernel)))))))
    (branch 16 0x900000000ab5000000000710000000003b464000000000000000000 (by decide)
    (leaf 17 0x9000000005b5000000000710000000003b464000000000000000000 (by decide) (by decide +kernel))
    (forced 17 0xa000000005b5000000000714000000003b466000000000000000000 (by decide)
    (branch 18 0xa000000002b5000000000714000000003b466000000000000000000 (by decide)
    (leaf 19 0xa000000001b5000000000714000000003b466000000000000000000 (by decide) (by decide +kernel))
    (forced 19 0xb000000045b5000000000716000000003b466800000000000000000 (by decide)
    (branch 20 0xb000000022b5000000000716000000003b466800000000000000000 (by decide)
    (leaf 21 0xb000000011b5000000000716000000003b466800000000000000000 (by decide) (by decide +kernel))
    (forced 21 0xc00000019bb5000000000717000000003b466a00000000000000000 (by decide)
    (forced 22 0xc0000000cdb5000000000717000000003b466a00000000000000000 (by decide)
    (branch 23 0xc000000066b5000000000717000000003b466a00000000000000000 (by decide)
    (leaf 24 0xc000000033b5000000000717000000003b466a00000000000000000 (by decide) (by decide +kernel))
    (leaf 24 0xd0000004b3b5100000000717000000003b466a40000000000000000 (by decide) (by decide +kernel)))))))))))
    (branch 15 0x9000000044b4000000000718000000003b468000000000000000000 (by decide)
    (branch 16 0x9000000022b4000000000718000000003b468000000000000000000 (by decide)
    (forced 17 0x9000000011b4000000000718000000003b468000000000000000000 (by decide)
    (branch 18 0x9000000008b4000000000718000000003b468000000000000000000 (by decide)
    (leaf 19 0x9000000004b4000000000718000000003b468000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xa000000044b400000000071a000000003b468800000000000000000 (by decide) (by decide +kernel))))
    (forced 17 0xa000000013b400000000071c000000003b46a000000000000000000 (by decide)
    (forced 18 0xa000000009b400000000071c000000003b46a000000000000000000 (by decide)
    (branch 19 0xa000000004b400000000071c000000003b46a000000000000000000 (by decide)
    (branch 20 0xa000000002b400000000071c000000003b46a000000000000000000 (by decide)
    (leaf 21 0xa000000001b400000000071c000000003b46a000000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xb000000189b400000000071d000000003b46a200000000000000000 (by decide) (by decide +kernel)))
    (branch 20 0xb000000042b440000000071c000000003b46a400000000000000000 (by decide)
    (leaf 21 0xb000000021b440000000071c000000003b46a400000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xc0000001a9b440000000071d000000003b46a600000000000000000 (by decide) (by decide +kernel)))))))
    (branch 16 0xa00000002ab5000000000718000000003b46c000000000000000000 (by decide)
    (forced 17 0xa000000015b5000000000718000000003b46c000000000000000000 (by decide)
    (branch 18 0xa00000000ab5000000000718000000003b46c000000000000000000 (by decide)
    (leaf 19 0xa000000005b5000000000718000000003b46c000000000000000000 (by decide) (by decide +kernel))
    (forced 19 0xb000000045b500000000071a000000003b46c800000000000000000 (by decide)
    (branch 20 0xb000000022b500000000071a000000003b46c800000000000000000 (by decide)
    (leaf 21 0xb000000011b500000000071a000000003b46c800000000000000000 (by decide) (by decide +kernel))
    (forced 21 0xc000000191b500000000071b000000003b46ca00000000000000000 (by decide)
    (branch 22 0xc0000000c8b500000000071b000000003b46ca00000000000000000 (by decide)
    (leaf 23 0xc000000064b500000000071b000000003b46ca00000000000000000 (by decide) (by decide +kernel))
    (leaf 23 0xd00000066eb500000000071b800000003b46ca80000000000000000 (by decide) (by decide +kernel))))))))
    (forced 17 0xb000000017b500000000071c000000003b46e000000000000000000 (by decide)
    (forced 18 0xb00000000bb500000000071c000000003b46e000000000000000000 (by decide)
    (forced 19 0xb000000005b500000000071c000000003b46e000000000000000000 (by decide)
    (branch 20 0xb000000002b500000000071c000000003b46e000000000000000000 (by decide)
    (leaf 21 0xb000000001b500000000071c000000003b46e000000000000000000 (by decide) (by decide +kernel))
    (forced 21 0xc000000189b500000000071d000000003b46e200000000000000000 (by decide)
    (branch 22 0xc0000000c4b500000000071d000000003b46e200000000000000000 (by decide)
    (branch 23 0xc000000062b500000000071d000000003b46e200000000000000000 (by decide)
    (leaf 24 0xc000000031b500000000071d000000003b46e200000000000000000 (by decide) (by decide +kernel))
    (leaf 24 0xd0000005b1b510000000071d000000003b46e240000000000000000 (by decide) (by decide +kernel)))
    (branch 23 0xd000000662b500000000071d800000003b46e280000000000000000 (by decide)
    (leaf 24 0xd000000331b500000000071d800000003b46e280000000000000000 (by decide) (by decide +kernel))
    (leaf 24 0xe0000007b1b510000000071d800000003b46e2c0000000000000000 (by decide) (by decide +kernel))))))))))))
    (forced 14 0x9000000029b6000000000710000000003b470000000000000000000 (by decide)
    (branch 15 0x9000000014b6000000000710000000003b470000000000000000000 (by decide)
    (branch 16 0x900000000ab6000000000710000000003b470000000000000000000 (by decide)
    (forced 17 0x9000000005b6000000000710000000003b470000000000000000000 (by decide)
    (branch 18 0x9000000002b6000000000710000000003b470000000000000000000 (by decide)
    (leaf 19 0x9000000001b6000000000710000000003b470000000000000000000 (by decide) (by decide +kernel))
    (forced 19 0xa000000041b6000000000712000000003b470800000000000000000 (by decide)
    (branch 20 0xa000000020b6000000000712000000003b470800000000000000000 (by decide)
    (leaf 21 0xa000000010b6000000000712000000003b470800000000000000000 (by decide) (by decide +kernel))
    (branch 21 0xb000000190b6000000000713000000003b470a00000000000000000 (by decide)
    (leaf 22 0xb0000000c8b6000000000713000000003b470a00000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xc0000002c8b6200000000713000000003b470b00000000000000000 (by decide) (by decide +kernel)))))))
    (forced 17 0xa000000005b6000000000714000000003b472000000000000000000 (by decide)
    (branch 18 0xa000000002b6000000000714000000003b472000000000000000000 (by decide)
    (forced 19 0xa000000001b6000000000714000000003b472000000000000000000 (by decide)
    (branch 20 0xa000000000b6000000000714000000003b472000000000000000000 (by decide)
    (leaf 21 0xa000000000b6000000000714000000003b472000000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xb000000188b6000000000715000000003b472200000000000000000 (by decide) (by decide +kernel))))
    (forced 19 0xb000000041b6000000000716000000003b472800000000000000000 (by decide)
    (branch 20 0xb000000020b6000000000716000000003b472800000000000000000 (by decide)
    (branch 21 0xb000000010b6000000000716000000003b472800000000000000000 (by decide)
    (leaf 22 0xb000000008b6000000000716000000003b472800000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xc000000298b6200000000716000000003b472900000000000000000 (by decide) (by decide +kernel)))
    (branch 21 0xc00000019ab6000000000717000000003b472a00000000000000000 (by decide)
    (forced 22 0xc0000000cdb6000000000717000000003b472a00000000000000000 (by decide)
    (branch 23 0xc000000066b6000000000717000000003b472a00000000000000000 (by decide)
    (leaf 24 0xc000000033b6000000000717000000003b472a00000000000000000 (by decide) (by decide +kernel))
    (leaf 24 0xd000000433b6100000000717000000003b472a40000000000000000 (by decide) (by decide +kernel))))
    (leaf 22 0xd0000002ddb6200000000717000000003b472b00000000000000000 (by decide) (by decide +kernel))))))))
    (branch 16 0xa00000000ab7000000000710000000003b474000000000000000000 (by decide)
    (forced 17 0xa000000005b7000000000710000000003b474000000000000000000 (by decide)
    (branch 18 0xa000000002b7000000000710000000003b474000000000000000000 (by decide)
    (forced 19 0xa000000001b7000000000710000000003b474000000000000000000 (by decide)
    (branch 20 0xa000000000b7000000000710000000003b474000000000000000000 (by decide)
    (branch 21 0xa000000000b7000000000710000000003b474000000000000000000 (by decide)
    (leaf 22 0xa000000000b7000000000710000000003b474000000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xb000000280b7200000000710000000003b474100000000000000000 (by decide) (by decide +kernel)))
    (branch 21 0xb000000180b7000000000711000000003b474200000000000000000 (by decide)
    (leaf 22 0xb0000000c0b7000000000711000000003b474200000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xc0000002c0b7200000000711000000003b474300000000000000000 (by decide) (by decide +kernel)))))
    (forced 19 0xb000000045b7000000000712000000003b474800000000000000000 (by decide)
    (branch 20 0xb000000022b7000000000712000000003b474800000000000000000 (by decide)
    (leaf 21 0xb000000011b7000000000712000000003b474800000000000000000 (by decide) (by decide +kernel))
    (forced 21 0xc000000191b7000000000713000000003b474a00000000000000000 (by decide)
    (branch 22 0xc0000000c8b7000000000713000000003b474a00000000000000000 (by decide)
    (branch 23 0xc000000064b7000000000713000000003b474a00000000000000000 (by decide)
    (leaf 24 0xc000000032b7000000000713000000003b474a00000000000000000 (by decide) (by decide +kernel))
    (leaf 24 0xd0000004b2b7100000000713000000003b474a40000000000000000 (by decide) (by decide +kernel)))
    (leaf 23 0xd000000766b7000000000713800000003b474a80000000000000000 (by decide) (by decide +kernel))))))))
    (forced 17 0xb000000005b7000000000714000000003b476000000000000000000 (by decide)
    (branch 18 0xb000000002b7000000000714000000003b476000000000000000000 (by decide)
    (forced 19 0xb000000001b7000000000714000000003b476000000000000000000 (by decide)
    (branch 20 0xb000000000b7000000000714000000003b476000000000000000000 (by decide)
    (branch 21 0xb000000000b7000000000714000000003b476000000000000000000 (by decide)
    (branch 22 0xb000000000b7000000000714000000003b476000000000000000000 (by decide)
    (leaf 23 0xb000000000b7000000000714000000003b476000000000000000000 (by decide) (by decide +kernel))
    (leaf 23 0xc000000700b7000000000714800000003b476080000000000000000 (by decide) (by decide +kernel)))
    (leaf 22 0xc000000290b7200000000714000000003b476100000000000000000 (by decide) (by decide +kernel)))
    (branch 21 0xc000000188b7000000000715000000003b476200000000000000000 (by decide)
    (branch 22 0xc0000000c4b7000000000715000000003b476200000000000000000 (by decide)
    (branch 23 0xc000000062b7000000000715000000003b476200000000000000000 (by decide)
    (forced 24 0xc000000031b7000000000715000000003b476200000000000000000 (by decide)
    (leaf 25 0xc000000018b7000000000715000000003b476200000000000000000 (by decide) (by decide +kernel)))
    (leaf 24 0xd0000004b1b7100000000715000000003b476240000000000000000 (by decide) (by decide +kernel)))
    (leaf 23 0xd000000762b7000000000715800000003b476280000000000000000 (by decide) (by decide +kernel)))
    (branch 22 0xd0000002d4b7200000000715000000003b476300000000000000000 (by decide)
    (branch 23 0xd00000016ab7200000000715000000003b476300000000000000000 (by decide)
    (leaf 24 0xd0000000b5b7200000000715000000003b476300000000000000000 (by decide) (by decide +kernel))
    (leaf 24 0xe0000004b5b7300000000715000000003b476340000000000000000 (by decide) (by decide +kernel)))
    (leaf 23 0xe00000076bb7200000000715800000003b476380000000000000000 (by decide) (by decide +kernel))))))
    (forced 19 0xc000000045b7000000000716000000003b476800000000000000000 (by decide)
    (branch 20 0xc000000022b7000000000716000000003b476800000000000000000 (by decide)
    (forced 21 0xc000000011b7000000000716000000003b476800000000000000000 (by decide)
    (branch 22 0xc000000008b7000000000716000000003b476800000000000000000 (by decide)
    (branch 23 0xc000000004b7000000000716000000003b476800000000000000000 (by decide)
    (branch 24 0xc000000002b7000000000716000000003b476800000000000000000 (by decide)
    (leaf 25 0xc000000001b7000000000716000000003b476800000000000000000 (by decide) (by decide +kernel))
    (leaf 25 0xd000000c21b7000000000716400000003b476820000000000000000 (by decide) (by decide +kernel)))
    (leaf 24 0xd000000492b7100000000716000000003b476840000000000000000 (by decide) (by decide +kernel)))
    (leaf 23 0xd000000704b7000000000716800000003b476880000000000000000 (by decide) (by decide +kernel))))
    (forced 21 0xd00000019bb7000000000717000000003b476a00000000000000000 (by decide)
    (forced 22 0xd0000000cdb7000000000717000000003b476a00000000000000000 (by decide)
    (branch 23 0xd000000066b7000000000717000000003b476a00000000000000000 (by decide)
    (forced 24 0xd000000033b7000000000717000000003b476a00000000000000000 (by decide)
    (leaf 25 0xd000000019b7000000000717000000003b476a00000000000000000 (by decide) (by decide +kernel)))
    (forced 24 0xe0000004b3b7100000000717000000003b476a40000000000000000 (by decide)
    (leaf 25 0xe000000259b7100000000717000000003b476a40000000000000000 (by decide) (by decide +kernel)))))))))))))))))
    (forced 10 0x700000000bb8000000000700000000003b500000000000000000000 (by decide)
    (forced 11 0x7000000005b8000000000700000000003b500000000000000000000 (by decide)
    (branch 12 0x7000000002b8000000000700000000003b500000000000000000000 (by decide)
    (forced 13 0x7000000001b8000000000700000000003b500000000000000000000 (by decide)
    (branch 14 0x7000000000b8000000000700000000003b500000000000000000000 (by decide)
    (branch 15 0x7000000000b8000000000700000000003b500000000000000000000 (by decide)
    (branch 16 0x7000000000b8000000000700000000003b500000000000000000000 (by decide)
    (branch 17 0x7000000000b8000000000700000000003b500000000000000000000 (by decide)
    (branch 18 0x7000000000b8000000000700000000003b500000000000000000000 (by decide)
    (leaf 19 0x7000000000b8000000000700000000003b500000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0x8000000100b8000000000702000000003b500800000000000000000 (by decide) (by decide +kernel)))
    (branch 18 0x8000000080b8800000000700000000003b501000000000000000000 (by decide)
    (leaf 19 0x8000000040b8800000000700000000003b501000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0x9000000140b8800000000702000000003b501800000000000000000 (by decide) (by decide +kernel))))
    (branch 17 0x8000000040b8000000000704000000003b502000000000000000000 (by decide)
    (branch 18 0x8000000020b8000000000704000000003b502000000000000000000 (by decide)
    (leaf 19 0x8000000010b8000000000704000000003b502000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0x9000000110b8000000000706000000003b502800000000000000000 (by decide) (by decide +kernel)))
    (branch 18 0x90000000a0b8800000000704000000003b503000000000000000000 (by decide)
    (leaf 19 0x9000000050b8800000000704000000003b503000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xa000000151b8800000000706000000003b503800000000000000000 (by decide) (by decide +kernel)))))
    (branch 16 0x8000000000b9000000000700000000003b504000000000000000000 (by decide)
    (branch 17 0x8000000000b9000000000700000000003b504000000000000000000 (by decide)
    (branch 18 0x8000000000b9000000000700000000003b504000000000000000000 (by decide)
    (leaf 19 0x8000000000b9000000000700000000003b504000000000000000000 (by decide) (by decide +kernel))
    (branch 19 0x9000000100b9000000000702000000003b504800000000000000000 (by decide)
    (leaf 20 0x9000000080b9000000000702000000003b504800000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xa000000080b9400000000702000000003b504c00000000000000000 (by decide) (by decide +kernel))))
    (branch 18 0x9000000080b9800000000700000000003b505000000000000000000 (by decide)
    (branch 19 0x9000000040b9800000000700000000003b505000000000000000000 (by decide)
    (leaf 20 0x9000000020b9800000000700000000003b505000000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xa000000022b9c00000000700000000003b505400000000000000000 (by decide) (by decide +kernel)))
    (branch 19 0xa000000140b9800000000702000000003b505800000000000000000 (by decide)
    (leaf 20 0xa0000000a0b9800000000702000000003b505800000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xb0000000a3b9c00000000702000000003b505c00000000000000000 (by decide) (by decide +kernel)))))
    (branch 17 0x9000000040b9000000000704000000003b506000000000000000000 (by decide)
    (branch 18 0x9000000020b9000000000704000000003b506000000000000000000 (by decide)
    (leaf 19 0x9000000010b9000000000704000000003b506000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xa000000110b9000000000706000000003b506800000000000000000 (by decide) (by decide +kernel)))
    (forced 18 0xa0000000a1b9800000000704000000003b507000000000000000000 (by decide)
    (branch 19 0xa000000050b9800000000704000000003b507000000000000000000 (by decide)
    (leaf 20 0xa000000028b9800000000704000000003b507000000000000000000 (by decide) (by decide +kernel))
    (branch 20 0xb00000002ab9c00000000704000000003b507400000000000000000 (by decide)
    (leaf 21 0xb000000015b9c00000000704000000003b507400000000000000000 (by decide) (by decide +kernel))
    (forced 21 0xc000000015b9c00000000705000000003b507600000000000000000 (by decide)
    (branch 22 0xc00000000ab9c00000000705000000003b507600000000000000000 (by decide)
    (leaf 23 0xc000000005b9c00000000705000000003b507600000000000000000 (by decide) (by decide +kernel))
    (leaf 23 0xd000000005b9c00000000705800000003b507680000000000000000 (by decide) (by decide +kernel))))))))))
    (branch 15 0x8000000050b8000000000708000000003b508000000000000000000 (by decide)
    (branch 16 0x8000000028b8000000000708000000003b508000000000000000000 (by decide)
    (leaf 17 0x8000000014b8000000000708000000003b508000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x9000000054b800000000070c000000003b50a000000000000000000 (by decide) (by decide +kernel)))
    (branch 16 0x9000000028b9000000000708000000003b50c000000000000000000 (by decide)
    (branch 17 0x9000000014b9000000000708000000003b50c000000000000000000 (by decide)
    (leaf 18 0x900000000ab9000000000708000000003b50c000000000000000000 (by decide) (by decide +kernel))
    (branch 18 0xa00000008ab9800000000708000000003b50d000000000000000000 (by decide)
    (leaf 19 0xa000000045b9800000000708000000003b50d000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xb000000145b980000000070a000000003b50d800000000000000000 (by decide) (by decide +kernel))))
    (leaf 17 0xa000000055b900000000070c000000003b50e000000000000000000 (by decide) (by decide +kernel))))))
    (forced 13 0x8000000011b8000000000710000000003b520000000000000000000 (by decide)
    (branch 14 0x8000000008b8000000000710000000003b520000000000000000000 (by decide)
    (branch 15 0x8000000004b8000000000710000000003b520000000000000000000 (by decide)
    (branch 16 0x8000000002b8000000000710000000003b520000000000000000000 (by decide)
    (forced 17 0x8000000001b8000000000710000000003b520000000000000000000 (by decide)
    (branch 18 0x8000000000b8000000000710000000003b520000000000000000000 (by decide)
    (branch 19 0x8000000000b8000000000710000000003b520000000000000000000 (by decide)
    (leaf 20 0x8000000000b8000000000710000000003b520000000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0x9000000040b8400000000710000000003b520400000000000000000 (by decide) (by decide +kernel)))
    (leaf 19 0x9000000100b8000000000712000000003b520800000000000000000 (by decide) (by decide +kernel))))
    (forced 17 0x9000000041b8000000000714000000003b522000000000000000000 (by decide)
    (branch 18 0x9000000020b8000000000714000000003b522000000000000000000 (by decide)
    (leaf 19 0x9000000010b8000000000714000000003b522000000000000000000 (by decide) (by decide +kernel))
    (branch 19 0xa000000110b8000000000716000000003b522800000000000000000 (by decide)
    (branch 20 0xa000000088b8000000000716000000003b522800000000000000000 (by decide)
    (leaf 21 0xa000000044b8000000000716000000003b522800000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xb0000000ceb8000000000717000000003b522a00000000000000000 (by decide) (by decide +kernel)))
    (leaf 20 0xb0000000c8b8400000000716000000003b522c00000000000000000 (by decide) (by decide +kernel))))))
    (branch 16 0x9000000006b9000000000710000000003b524000000000000000000 (by decide)
    (forced 17 0x9000000003b9000000000710000000003b524000000000000000000 (by decide)
    (forced 18 0x9000000001b9000000000710000000003b524000000000000000000 (by decide)
    (branch 19 0x9000000000b9000000000710000000003b524000000000000000000 (by decide)
    (leaf 20 0x9000000000b9000000000710000000003b524000000000000000000 (by decide) (by decide +kernel))
    (branch 20 0xa000000040b9400000000710000000003b524400000000000000000 (by decide)
    (leaf 21 0xa000000020b9400000000710000000003b524400000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xb0000000a0b9400000000711000000003b524600000000000000000 (by decide) (by decide +kernel))))))
    (forced 17 0xa000000043b9000000000714000000003b526000000000000000000 (by decide)
    (forced 18 0xa000000021b9000000000714000000003b526000000000000000000 (by decide)
    (branch 19 0xa000000010b9000000000714000000003b526000000000000000000 (by decide)
    (leaf 20 0xa000000008b9000000000714000000003b526000000000000000000 (by decide) (by decide +kernel))
    (branch 20 0xb000000048b9400000000714000000003b526400000000000000000 (by decide)
    (leaf 21 0xb000000024b9400000000714000000003b526400000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xc0000000acb9400000000715000000003b526600000000000000000 (by decide) (by decide +kernel))))))))
    (branch 15 0x9000000054b8000000000718000000003b528000000000000000000 (by decide)
    (branch 16 0x900000002ab8000000000718000000003b528000000000000000000 (by decide)
    (leaf 17 0x9000000015b8000000000718000000003b528000000000000000000 (by decide) (by decide +kernel))
    (forced 17 0xa000000057b800000000071c000000003b52a000000000000000000 (by decide)
    (forced 18 0xa00000002bb800000000071c000000003b52a000000000000000000 (by decide)
    (forced 19 0xa000000015b800000000071c000000003b52a000000000000000000 (by decide)
    (branch 20 0xa00000000ab800000000071c000000003b52a000000000000000000 (by decide)
    (leaf 21 0xa000000005b800000000071c000000003b52a000000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xb00000008db800000000071d000000003b52a200000000000000000 (by decide) (by decide +kernel)))))))
    (branch 16 0xa00000002eb9000000000718000000003b52c000000000000000000 (by decide)
    (forced 17 0xa000000017b9000000000718000000003b52c000000000000000000 (by decide)
    (forced 18 0xa00000000bb9000000000718000000003b52c000000000000000000 (by decide)
    (forced 19 0xa000000005b9000000000718000000003b52c000000000000000000 (by decide)
    (branch 20 0xa000000002b9000000000718000000003b52c000000000000000000 (by decide)
    (leaf 21 0xa000000001b9000000000718000000003b52c000000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xb000000081b9000000000719000000003b52c200000000000000000 (by decide) (by decide +kernel))))))
    (forced 17 0xb000000057b900000000071c000000003b52e000000000000000000 (by decide)
    (forced 18 0xb00000002bb900000000071c000000003b52e000000000000000000 (by decide)
    (forced 19 0xb000000015b900000000071c000000003b52e000000000000000000 (by decide)
    (branch 20 0xb00000000ab900000000071c000000003b52e000000000000000000 (by decide)
    (forced 21 0xb000000005b900000000071c000000003b52e000000000000000000 (by decide)
    (branch 22 0xb000000002b900000000071c000000003b52e000000000000000000 (by decide)
    (leaf 23 0xb000000001b900000000071c000000003b52e000000000000000000 (by decide) (by decide +kernel))
    (leaf 23 0xc000000201b900000000071c800000003b52e080000000000000000 (by decide) (by decide +kernel))))
    (forced 21 0xc00000008db900000000071d000000003b52e200000000000000000 (by decide)
    (branch 22 0xc000000046b900000000071d000000003b52e200000000000000000 (by decide)
    (leaf 23 0xc000000023b900000000071d000000003b52e200000000000000000 (by decide) (by decide +kernel))
    (forced 23 0xd000000223b900000000071d800000003b52e280000000000000000 (by decide)
    (forced 24 0xd000000111b900000000071d800000003b52e280000000000000000 (by decide)
    (leaf 25 0xd000000088b900000000071d800000003b52e280000000000000000 (by decide) (by decide +kernel))))))))))))))))))
    (branch 9 0x700000000eb0000000000740000000003b600000000000000000000 (by decide)
    (forced 10 0x7000000007b0000000000740000000003b600000000000000000000 (by decide)
    (forced 11 0x7000000003b0000000000740000000003b600000000000000000000 (by decide)
    (forced 12 0x7000000001b0000000000740000000003b600000000000000000000 (by decide)
    (branch 13 0x7000000000b0000000000740000000003b600000000000000000000 (by decide)
    (branch 14 0x7000000000b0000000000740000000003b600000000000000000000 (by decide)
    (branch 15 0x7000000000b0000000000740000000003b600000000000000000000 (by decide)
    (branch 16 0x7000000000b0000000000740000000003b600000000000000000000 (by decide)
    (branch 17 0x7000000000b0000000000740000000003b600000000000000000000 (by decide)
    (branch 18 0x7000000000b0000000000740000000003b600000000000000000000 (by decide)
    (leaf 19 0x7000000000b0000000000740000000003b600000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0x8000000000b0000000000742000000003b600800000000000000000 (by decide) (by decide +kernel)))
    (branch 18 0x8000000000b0800000000740000000003b601000000000000000000 (by decide)
    (leaf 19 0x8000000000b0800000000740000000003b601000000000000000000 (by decide) (by decide +kernel))
    (branch 19 0x9000000000b0800000000742000000003b601800000000000000000 (by decide)
    (leaf 20 0x9000000000b0800000000742000000003b601800000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xa000000001b0c00000000742000000003b601c00000000000000000 (by decide) (by decide +kernel)))))
    (branch 17 0x8000000080b0000000000744000000003b602000000000000000000 (by decide)
    (branch 18 0x8000000040b0000000000744000000003b602000000000000000000 (by decide)
    (leaf 19 0x8000000020b0000000000744000000003b602000000000000000000 (by decide) (by decide +kernel))
    (branch 19 0x9000000020b0000000000746000000003b602800000000000000000 (by decide)
    (leaf 20 0x9000000010b0000000000746000000003b602800000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xa000000010b0400000000746000000003b602c00000000000000000 (by decide) (by decide +kernel))))
    (branch 18 0x9000000040b0800000000744000000003b603000000000000000000 (by decide)
    (leaf 19 0x9000000020b0800000000744000000003b603000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xa000000021b0800000000746000000003b603800000000000000000 (by decide) (by decide +kernel)))))
    (branch 16 0x8000000040b1000000000740000000003b604000000000000000000 (by decide)
    (branch 17 0x8000000020b1000000000740000000003b604000000000000000000 (by decide)
    (leaf 18 0x8000000010b1000000000740000000003b604000000000000000000 (by decide) (by decide +kernel))
    (branch 18 0x9000000010b1800000000740000000003b605000000000000000000 (by decide)
    (leaf 19 0x9000000008b1800000000740000000003b605000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xa000000008b1800000000742000000003b605800000000000000000 (by decide) (by decide +kernel))))
    (branch 17 0x90000000a0b1000000000744000000003b606000000000000000000 (by decide)
    (branch 18 0x9000000050b1000000000744000000003b606000000000000000000 (by decide)
    (leaf 19 0x9000000028b1000000000744000000003b606000000000000000000 (by decide) (by decide +kernel))
    (branch 19 0xa000000028b1000000000746000000003b606800000000000000000 (by decide)
    (leaf 20 0xa000000014b1000000000746000000003b606800000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xb000000014b1400000000746000000003b606c00000000000000000 (by decide) (by decide +kernel))))
    (leaf 18 0xa000000051b1800000000744000000003b607000000000000000000 (by decide) (by decide +kernel)))))
    (branch 15 0x8000000060b0000000000748000000003b608000000000000000000 (by decide)
    (branch 16 0x8000000030b0000000000748000000003b608000000000000000000 (by decide)
    (branch 17 0x8000000018b0000000000748000000003b608000000000000000000 (by decide)
    (leaf 18 0x800000000cb0000000000748000000003b608000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0x900000000cb0800000000748000000003b609000000000000000000 (by decide) (by decide +kernel)))
    (branch 17 0x9000000098b000000000074c000000003b60a000000000000000000 (by decide)
    (leaf 18 0x900000004cb000000000074c000000003b60a000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0xa00000004cb080000000074c000000003b60b000000000000000000 (by decide) (by decide +kernel))))
    (branch 16 0x9000000070b1000000000748000000003b60c000000000000000000 (by decide)
    (branch 17 0x9000000038b1000000000748000000003b60c000000000000000000 (by decide)
    (leaf 18 0x900000001cb1000000000748000000003b60c000000000000000000 (by decide) (by decide +kernel))
    (branch 18 0xa00000001cb1800000000748000000003b60d000000000000000000 (by decide)
    (leaf 19 0xa00000000eb1800000000748000000003b60d000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xb00000000eb180000000074a000000003b60d800000000000000000 (by decide) (by decide +kernel))))
    (leaf 17 0xa0000000b9b100000000074c000000003b60e000000000000000000 (by decide) (by decide +kernel)))))
    (branch 14 0x8000000020b2000000000740000000003b610000000000000000000 (by decide)
    (branch 15 0x8000000010b2000000000740000000003b610000000000000000000 (by decide)
    (branch 16 0x8000000008b2000000000740000000003b610000000000000000000 (by decide)
    (branch 17 0x8000000004b2000000000740000000003b610000000000000000000 (by decide)
    (leaf 18 0x8000000002b2000000000740000000003b610000000000000000000 (by decide) (by decide +kernel))
    (branch 18 0x9000000002b2800000000740000000003b611000000000000000000 (by decide)
    (leaf 19 0x9000000001b2800000000740000000003b611000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xa000000011b2800000000742000000003b611800000000000000000 (by decide) (by decide +kernel))))
    (branch 17 0x9000000084b2000000000744000000003b612000000000000000000 (by decide)
    (branch 18 0x9000000042b2000000000744000000003b612000000000000000000 (by decide)
    (leaf 19 0x9000000021b2000000000744000000003b612000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xa000000031b2000000000746000000003b612800000000000000000 (by decide) (by decide +kernel)))
    (branch 18 0xa000000042b2800000000744000000003b613000000000000000000 (by decide)
    (forced 19 0xa000000021b2800000000744000000003b613000000000000000000 (by decide)
    (branch 20 0xa000000010b2800000000744000000003b613000000000000000000 (by decide)
    (leaf 21 0xa000000008b2800000000744000000003b613000000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xb000000008b2800000000745000000003b613200000000000000000 (by decide) (by decide +kernel))))
    (forced 19 0xb000000031b2800000000746000000003b613800000000000000000 (by decide)
    (branch 20 0xb000000018b2800000000746000000003b613800000000000000000 (by decide)
    (leaf 21 0xb00000000cb2800000000746000000003b613800000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xc00000000eb2800000000747000000003b613a00000000000000000 (by decide) (by decide +kernel)))))))
    (branch 16 0x9000000048b3000000000740000000003b614000000000000000000 (by decide)
    (branch 17 0x9000000024b3000000000740000000003b614000000000000000000 (by decide)
    (leaf 18 0x9000000012b3000000000740000000003b614000000000000000000 (by decide) (by decide +kernel))
    (branch 18 0xa000000012b3800000000740000000003b615000000000000000000 (by decide)
    (leaf 19 0xa000000009b3800000000740000000003b615000000000000000000 (by decide) (by decide +kernel))
    (forced 19 0xb000000019b3800000000742000000003b615800000000000000000 (by decide)
    (branch 20 0xb00000000cb3800000000742000000003b615800000000000000000 (by decide)
    (leaf 21 0xb000000006b3800000000742000000003b615800000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xc000000006b3800000000743000000003b615a00000000000000000 (by decide) (by decide +kernel))))))
    (branch 17 0xa0000000a4b3000000000744000000003b616000000000000000000 (by decide)
    (branch 18 0xa000000052b3000000000744000000003b616000000000000000000 (by decide)
    (leaf 19 0xa000000029b3000000000744000000003b616000000000000000000 (by decide) (by decide +kernel))
    (forced 19 0xb000000039b3000000000746000000003b616800000000000000000 (by decide)
    (branch 20 0xb00000001cb3000000000746000000003b616800000000000000000 (by decide)
    (leaf 21 0xb00000000eb3000000000746000000003b616800000000000000000 (by decide) (by decide +kernel))
    (branch 21 0xc00000000eb3000000000747000000003b616a00000000000000000 (by decide)
    (leaf 22 0xc000000007b3000000000747000000003b616a00000000000000000 (by decide) (by decide +kernel))
    (forced 22 0xd000000087b3200000000747000000003b616b00000000000000000 (by decide)
    (forced 23 0xd000000043b3200000000747000000003b616b00000000000000000 (by decide)
    (forced 24 0xd000000021b3200000000747000000003b616b00000000000000000 (by decide)
    (leaf 25 0xd000000010b3200000000747000000003b616b00000000000000000 (by decide) (by decide +kernel)))))))))
    (forced 18 0xb000000053b3800000000744000000003b617000000000000000000 (by decide)
    (forced 19 0xb000000029b3800000000744000000003b617000000000000000000 (by decide)
    (branch 20 0xb000000014b3800000000744000000003b617000000000000000000 (by decide)
    (leaf 21 0xb00000000ab3800000000744000000003b617000000000000000000 (by decide) (by decide +kernel))
    (branch 21 0xc00000000ab3800000000745000000003b617200000000000000000 (by decide)
    (leaf 22 0xc000000005b3800000000745000000003b617200000000000000000 (by decide) (by decide +kernel))
    (forced 22 0xd00000008db3a00000000745000000003b617300000000000000000 (by decide)
    (branch 23 0xd000000046b3a00000000745000000003b617300000000000000000 (by decide)
    (leaf 24 0xd000000023b3a00000000745000000003b617300000000000000000 (by decide) (by decide +kernel))
    (leaf 24 0xe0000000a7b3b00000000745000000003b617340000000000000000 (by decide) (by decide +kernel)))))))))))
    (branch 15 0x9000000070b2000000000748000000003b618000000000000000000 (by decide)
    (branch 16 0x9000000038b2000000000748000000003b618000000000000000000 (by decide)
    (branch 17 0x900000001cb2000000000748000000003b618000000000000000000 (by decide)
    (leaf 18 0x900000000eb2000000000748000000003b618000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0xa00000000eb2800000000748000000003b619000000000000000000 (by decide) (by decide +kernel)))
    (branch 17 0xa00000009cb200000000074c000000003b61a000000000000000000 (by decide)
    (leaf 18 0xa00000004eb200000000074c000000003b61a000000000000000000 (by decide) (by decide +kernel))
    (branch 18 0xb00000004eb280000000074c000000003b61b000000000000000000 (by decide)
    (leaf 19 0xb000000027b280000000074c000000003b61b000000000000000000 (by decide) (by decide +kernel))
    (forced 19 0xc000000037b280000000074e000000003b61b800000000000000000 (by decide)
    (forced 20 0xc00000001bb280000000074e000000003b61b800000000000000000 (by decide)
    (forced 21 0xc00000000db280000000074e000000003b61b800000000000000000 (by decide)
    (branch 22 0xc000000006b280000000074e000000003b61b800000000000000000 (by decide)
    (leaf 23 0xc000000003b280000000074e000000003b61b800000000000000000 (by decide) (by decide +kernel))
    (leaf 23 0xd00000010bb280000000074e800000003b61b880000000000000000 (by decide) (by decide +kernel)))))))))
    (forced 16 0xa000000079b3000000000748000000003b61c000000000000000000 (by decide)
    (branch 17 0xa00000003cb3000000000748000000003b61c000000000000000000 (by decide)
    (leaf 18 0xa00000001eb3000000000748000000003b61c000000000000000000 (by decide) (by decide +kernel))
    (branch 18 0xb00000001eb3800000000748000000003b61d000000000000000000 (by decide)
    (leaf 19 0xb00000000fb3800000000748000000003b61d000000000000000000 (by decide) (by decide +kernel))
    (forced 19 0xc00000001fb380000000074a000000003b61d800000000000000000 (by decide)
    (forced 20 0xc00000000fb380000000074a000000003b61d800000000000000000 (by decide)
    (forced 21 0xc000000007b380000000074a000000003b61d800000000000000000 (by decide)
    (forced 22 0xc000000003b380000000074a000000003b61d800000000000000000 (by decide)
    (forced 23 0xc000000001b380000000074a000000003b61d800000000000000000 (by decide)
    (branch 24 0xc000000000b380000000074a000000003b61d800000000000000000 (by decide)
    (leaf 25 0xc000000000b380000000074a000000003b61d800000000000000000 (by decide) (by decide +kernel))
    (leaf 25 0xd000000600b380000000074a400000003b61d820000000000000000 (by decide) (by decide +kernel)))))))))))))))))
    (forced 10 0x800000000fb8000000000740000000003b700000000000000000000 (by decide)
    (forced 11 0x8000000007b8000000000740000000003b700000000000000000000 (by decide)
    (forced 12 0x8000000003b8000000000740000000003b700000000000000000000 (by decide)
    (forced 13 0x8000000001b8000000000740000000003b700000000000000000000 (by decide)
    (branch 14 0x8000000000b8000000000740000000003b700000000000000000000 (by decide)
    (branch 15 0x8000000000b8000000000740000000003b700000000000000000000 (by decide)
    (branch 16 0x8000000000b8000000000740000000003b700000000000000000000 (by decide)
    (branch 17 0x8000000000b8000000000740000000003b700000000000000000000 (by decide)
    (branch 18 0x8000000000b8000000000740000000003b700000000000000000000 (by decide)
    (branch 19 0x8000000000b8000000000740000000003b700000000000000000000 (by decide)
    (branch 20 0x8000000000b8000000000740000000003b700000000000000000000 (by decide)
    (leaf 21 0x8000000000b8000000000740000000003b700000000000000000000 (by decide) (by decide +kernel))
    (branch 21 0x9000000000b8000000000741000000003b700200000000000000000 (by decide)
    (leaf 22 0x9000000000b8000000000741000000003b700200000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xa000000000b8200000000741000000003b700300000000000000000 (by decide) (by decide +kernel))))
    (branch 20 0x9000000000b8400000000740000000003b700400000000000000000 (by decide)
    (branch 21 0x9000000000b8400000000740000000003b700400000000000000000 (by decide)
    (leaf 22 0x9000000000b8400000000740000000003b700400000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xa000000000b8600000000740000000003b700500000000000000000 (by decide) (by decide +kernel)))
    (branch 21 0xa000000000b8400000000741000000003b700600000000000000000 (by decide)
    (leaf 22 0xa000000000b8400000000741000000003b700600000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xb000000001b8600000000741000000003b700700000000000000000 (by decide) (by decide +kernel)))))
    (branch 19 0x9000000100b8000000000742000000003b700800000000000000000 (by decide)
    (branch 20 0x9000000080b8000000000742000000003b700800000000000000000 (by decide)
    (leaf 21 0x9000000040b8000000000742000000003b700800000000000000000 (by decide) (by decide +kernel))
    (branch 21 0xa000000040b8000000000743000000003b700a00000000000000000 (by decide)
    (leaf 22 0xa000000020b8000000000743000000003b700a00000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xb000000020b8200000000743000000003b700b00000000000000000 (by decide) (by decide +kernel))))
    (branch 20 0xa000000080b8400000000742000000003b700c00000000000000000 (by decide)
    (branch 21 0xa000000040b8400000000742000000003b700c00000000000000000 (by decide)
    (leaf 22 0xa000000020b8400000000742000000003b700c00000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xb000000020b8600000000742000000003b700d00000000000000000 (by decide) (by decide +kernel)))
    (leaf 21 0xb000000041b8400000000743000000003b700e00000000000000000 (by decide) (by decide +kernel)))))
    (branch 18 0x9000000080b8800000000740000000003b701000000000000000000 (by decide)
    (branch 19 0x9000000040b8800000000740000000003b701000000000000000000 (by decide)
    (branch 20 0x9000000020b8800000000740000000003b701000000000000000000 (by decide)
    (branch 21 0x9000000010b8800000000740000000003b701000000000000000000 (by decide)
    (leaf 22 0x9000000008b8800000000740000000003b701000000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xa000000008b8a00000000740000000003b701100000000000000000 (by decide) (by decide +kernel)))
    (leaf 21 0xa000000010b8800000000741000000003b701200000000000000000 (by decide) (by decide +kernel)))
    (branch 20 0xa000000020b8c00000000740000000003b701400000000000000000 (by decide)
    (branch 21 0xa000000010b8c00000000740000000003b701400000000000000000 (by decide)
    (leaf 22 0xa000000008b8c00000000740000000003b701400000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xb00000000ab8e00000000740000000003b701500000000000000000 (by decide) (by decide +kernel)))
    (branch 21 0xb000000010b8c00000000741000000003b701600000000000000000 (by decide)
    (leaf 22 0xb000000008b8c00000000741000000003b701600000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xc00000000bb8e00000000741000000003b701700000000000000000 (by decide) (by decide +kernel)))))
    (branch 19 0xa000000140b8800000000742000000003b701800000000000000000 (by decide)
    (branch 20 0xa0000000a0b8800000000742000000003b701800000000000000000 (by decide)
    (leaf 21 0xa000000050b8800000000742000000003b701800000000000000000 (by decide) (by decide +kernel))
    (branch 21 0xb000000050b8800000000743000000003b701a00000000000000000 (by decide)
    (leaf 22 0xb000000028b8800000000743000000003b701a00000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xc000000028b8a00000000743000000003b701b00000000000000000 (by decide) (by decide +kernel))))
    (forced 20 0xb0000000a1b8c00000000742000000003b701c00000000000000000 (by decide)
    (branch 21 0xb000000050b8c00000000742000000003b701c00000000000000000 (by decide)
    (branch 22 0xb000000028b8c00000000742000000003b701c00000000000000000 (by decide)
    (leaf 23 0xb000000014b8c00000000742000000003b701c00000000000000000 (by decide) (by decide +kernel))
    (leaf 23 0xc000000014b8c00000000742800000003b701c80000000000000000 (by decide) (by decide +kernel)))
    (branch 22 0xc00000002ab8e00000000742000000003b701d00000000000000000 (by decide)
    (leaf 23 0xc000000015b8e00000000742000000003b701d00000000000000000 (by decide) (by decide +kernel))
    (leaf 23 0xd000000015b8e00000000742800000003b701d80000000000000000 (by decide) (by decide +kernel))))))))
    (branch 17 0x90000000c0b8000000000744000000003b702000000000000000000 (by decide)
    (branch 18 0x9000000060b8000000000744000000003b702000000000000000000 (by decide)
    (branch 19 0x9000000030b8000000000744000000003b702000000000000000000 (by decide)
    (branch 20 0x9000000018b8000000000744000000003b702000000000000000000 (by decide)
    (leaf 21 0x900000000cb8000000000744000000003b702000000000000000000 (by decide) (by decide +kernel))
    (branch 21 0xa00000000cb8000000000745000000003b702200000000000000000 (by decide)
    (leaf 22 0xa000000006b8000000000745000000003b702200000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xb000000006b8200000000745000000003b702300000000000000000 (by decide) (by decide +kernel))))
    (branch 20 0xa000000018b8400000000744000000003b702400000000000000000 (by decide)
    (leaf 21 0xa00000000cb8400000000744000000003b702400000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xb00000000cb8400000000745000000003b702600000000000000000 (by decide) (by decide +kernel))))
    (branch 19 0xa000000130b8000000000746000000003b702800000000000000000 (by decide)
    (branch 20 0xa000000098b8000000000746000000003b702800000000000000000 (by decide)
    (leaf 21 0xa00000004cb8000000000746000000003b702800000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xb00000004eb8000000000747000000003b702a00000000000000000 (by decide) (by decide +kernel)))
    (branch 20 0xb000000098b8400000000746000000003b702c00000000000000000 (by decide)
    (leaf 21 0xb00000004cb8400000000746000000003b702c00000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xc00000004fb8400000000747000000003b702e00000000000000000 (by decide) (by decide +kernel)))))
    (branch 18 0xa0000000e0b8800000000744000000003b703000000000000000000 (by decide)
    (branch 19 0xa000000070b8800000000744000000003b703000000000000000000 (by decide)
    (branch 20 0xa000000038b8800000000744000000003b703000000000000000000 (by decide)
    (leaf 21 0xa00000001cb8800000000744000000003b703000000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xb00000001cb8800000000745000000003b703200000000000000000 (by decide) (by decide +kernel)))
    (branch 20 0xb000000038b8c00000000744000000003b703400000000000000000 (by decide)
    (branch 21 0xb00000001cb8c00000000744000000003b703400000000000000000 (by decide)
    (leaf 22 0xb00000000eb8c00000000744000000003b703400000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xc00000000eb8e00000000744000000003b703500000000000000000 (by decide) (by decide +kernel)))
    (branch 21 0xc00000001cb8c00000000745000000003b703600000000000000000 (by decide)
    (leaf 22 0xc00000000eb8c00000000745000000003b703600000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xd00000000fb8e00000000745000000003b703700000000000000000 (by decide) (by decide +kernel)))))
    (forced 19 0xb000000171b8800000000746000000003b703800000000000000000 (by decide)
    (branch 20 0xb0000000b8b8800000000746000000003b703800000000000000000 (by decide)
    (leaf 21 0xb00000005cb8800000000746000000003b703800000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xc00000005eb8800000000747000000003b703a00000000000000000 (by decide) (by decide +kernel)))))))
    (branch 16 0x9000000040b9000000000740000000003b704000000000000000000 (by decide)
    (branch 17 0x9000000020b9000000000740000000003b704000000000000000000 (by decide)
    (branch 18 0x9000000010b9000000000740000000003b704000000000000000000 (by decide)
    (branch 19 0x9000000008b9000000000740000000003b704000000000000000000 (by decide)
    (leaf 20 0x9000000004b9000000000740000000003b704000000000000000000 (by decide) (by decide +kernel))
    (branch 20 0xa000000004b9400000000740000000003b704400000000000000000 (by decide)
    (branch 21 0xa000000002b9400000000740000000003b704400000000000000000 (by decide)
    (leaf 22 0xa000000001b9400000000740000000003b704400000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xb000000021b9600000000740000000003b704500000000000000000 (by decide) (by decide +kernel)))
    (branch 21 0xb000000002b9400000000741000000003b704600000000000000000 (by decide)
    (leaf 22 0xb000000001b9400000000741000000003b704600000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xc000000021b9600000000741000000003b704700000000000000000 (by decide) (by decide +kernel)))))
    (branch 19 0xa000000108b9000000000742000000003b704800000000000000000 (by decide)
    (branch 20 0xa000000084b9000000000742000000003b704800000000000000000 (by decide)
    (leaf 21 0xa000000042b9000000000742000000003b704800000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xb000000042b9000000000743000000003b704a00000000000000000 (by decide) (by decide +kernel)))
    (branch 20 0xb000000084b9400000000742000000003b704c00000000000000000 (by decide)
    (branch 21 0xb000000042b9400000000742000000003b704c00000000000000000 (by decide)
    (leaf 22 0xb000000021b9400000000742000000003b704c00000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xc000000025b9600000000742000000003b704d00000000000000000 (by decide) (by decide +kernel)))
    (forced 21 0xc000000043b9400000000743000000003b704e00000000000000000 (by decide)
    (forced 22 0xc000000021b9400000000743000000003b704e00000000000000000 (by decide)
    (branch 23 0xc000000010b9400000000743000000003b704e00000000000000000 (by decide)
    (leaf 24 0xc000000008b9400000000743000000003b704e00000000000000000 (by decide) (by decide +kernel))
    (leaf 24 0xd000000088b9500000000743000000003b704e40000000000000000 (by decide) (by decide +kernel))))))))
    (branch 18 0xa000000090b9800000000740000000003b705000000000000000000 (by decide)
    (branch 19 0xa000000048b9800000000740000000003b705000000000000000000 (by decide)
    (branch 20 0xa000000024b9800000000740000000003b705000000000000000000 (by decide)
    (leaf 21 0xa000000012b9800000000740000000003b705000000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xb000000012b9800000000741000000003b705200000000000000000 (by decide) (by decide +kernel)))
    (branch 20 0xb000000026b9c00000000740000000003b705400000000000000000 (by decide)
    (leaf 21 0xb000000013b9c00000000740000000003b705400000000000000000 (by decide) (by decide +kernel))
    (forced 21 0xc000000013b9c00000000741000000003b705600000000000000000 (by decide)
    (forced 22 0xc000000009b9c00000000741000000003b705600000000000000000 (by decide)
    (branch 23 0xc000000004b9c00000000741000000003b705600000000000000000 (by decide)
    (leaf 24 0xc000000002b9c00000000741000000003b705600000000000000000 (by decide) (by decide +kernel))
    (leaf 24 0xd00000008eb9d00000000741000000003b705640000000000000000 (by decide) (by decide +kernel)))))))
    (branch 19 0xb000000148b9800000000742000000003b705800000000000000000 (by decide)
    (branch 20 0xb0000000a4b9800000000742000000003b705800000000000000000 (by decide)
    (leaf 21 0xb000000052b9800000000742000000003b705800000000000000000 (by decide) (by decide +kernel))
    (branch 21 0xc000000052b9800000000743000000003b705a00000000000000000 (by decide)
    (leaf 22 0xc000000029b9800000000743000000003b705a00000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xd00000002db9a00000000743000000003b705b00000000000000000 (by decide) (by decide +kernel))))
    (forced 20 0xc0000000a7b9c00000000742000000003b705c00000000000000000 (by decide)
    (forced 21 0xc000000053b9c00000000742000000003b705c00000000000000000 (by decide)
    (forced 22 0xc000000029b9c00000000742000000003b705c00000000000000000 (by decide)
    (branch 23 0xc000000014b9c00000000742000000003b705c00000000000000000 (by decide)
    (leaf 24 0xc00000000ab9c00000000742000000003b705c00000000000000000 (by decide) (by decide +kernel))
    (branch 24 0xd00000008ab9d00000000742000000003b705c40000000000000000 (by decide)
    (leaf 25 0xd000000045b9d00000000742000000003b705c40000000000000000 (by decide) (by decide +kernel))
    (leaf 25 0xe000000045b9d00000000742400000003b705c60000000000000000 (by decide) (by decide +kernel))))))))))
    (branch 17 0xa0000000e0b9000000000744000000003b706000000000000000000 (by decide)
    (branch 18 0xa000000070b9000000000744000000003b706000000000000000000 (by decide)
    (branch 19 0xa000000038b9000000000744000000003b706000000000000000000 (by decide)
    (leaf 20 0xa00000001cb9000000000744000000003b706000000000000000000 (by decide) (by decide +kernel))
    (branch 20 0xb00000001cb9400000000744000000003b706400000000000000000 (by decide)
    (leaf 21 0xb00000000eb9400000000744000000003b706400000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xc00000000eb9400000000745000000003b706600000000000000000 (by decide) (by decide +kernel))))
    (branch 19 0xb000000138b9000000000746000000003b706800000000000000000 (by decide)
    (branch 20 0xb00000009cb9000000000746000000003b706800000000000000000 (by decide)
    (leaf 21 0xb00000004eb9000000000746000000003b706800000000000000000 (by decide) (by decide +kernel))
    (branch 21 0xc00000004eb9000000000747000000003b706a00000000000000000 (by decide)
    (leaf 22 0xc000000027b9000000000747000000003b706a00000000000000000 (by decide) (by decide +kernel))
    (forced 22 0xd000000027b9200000000747000000003b706b00000000000000000 (by decide)
    (forced 23 0xd000000013b9200000000747000000003b706b00000000000000000 (by decide)
    (forced 24 0xd000000009b9200000000747000000003b706b00000000000000000 (by decide)
    (leaf 25 0xd000000004b9200000000747000000003b706b00000000000000000 (by decide) (by decide +kernel)))))))
    (branch 20 0xc00000009cb9400000000746000000003b706c00000000000000000 (by decide)
    (branch 21 0xc00000004eb9400000000746000000003b706c00000000000000000 (by decide)
    (leaf 22 0xc000000027b9400000000746000000003b706c00000000000000000 (by decide) (by decide +kernel))
    (forced 22 0xd000000027b9600000000746000000003b706d00000000000000000 (by decide)
    (forced 23 0xd000000013b9600000000746000000003b706d00000000000000000 (by decide)
    (forced 24 0xd000000009b9600000000746000000003b706d00000000000000000 (by decide)
    (leaf 25 0xd000000004b9600000000746000000003b706d00000000000000000 (by decide) (by decide +kernel))))))
    (leaf 21 0xd00000004fb9400000000747000000003b706e00000000000000000 (by decide) (by decide +kernel)))))
    (forced 18 0xb0000000f1b9800000000744000000003b707000000000000000000 (by decide)
    (branch 19 0xb000000078b9800000000744000000003b707000000000000000000 (by decide)
    (branch 20 0xb00000003cb9800000000744000000003b707000000000000000000 (by decide)
    (leaf 21 0xb00000001eb9800000000744000000003b707000000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xc00000001eb9800000000745000000003b707200000000000000000 (by decide) (by decide +kernel)))
    (branch 20 0xc00000003eb9c00000000744000000003b707400000000000000000 (by decide)
    (forced 21 0xc00000001fb9c00000000744000000003b707400000000000000000 (by decide)
    (forced 22 0xc00000000fb9c00000000744000000003b707400000000000000000 (by decide)
    (forced 23 0xc000000007b9c00000000744000000003b707400000000000000000 (by decide)
    (forced 24 0xc000000003b9c00000000744000000003b707400000000000000000 (by decide)
    (leaf 25 0xc000000001b9c00000000744000000003b707400000000000000000 (by decide) (by decide +kernel))))))
    (forced 21 0xd00000001fb9c00000000745000000003b707600000000000000000 (by decide)
    (forced 22 0xd00000000fb9c00000000745000000003b707600000000000000000 (by decide)
    (forced 23 0xd000000007b9c00000000745000000003b707600000000000000000 (by decide)
    (forced 24 0xd000000003b9c00000000745000000003b707600000000000000000 (by decide)
    (leaf 25 0xd000000001b9c00000000745000000003b707600000000000000000 (by decide) (by decide +kernel))))))))))))
    (branch 15 0x9000000070b8000000000748000000003b708000000000000000000 (by decide)
    (branch 16 0x9000000038b8000000000748000000003b708000000000000000000 (by decide)
    (branch 17 0x900000001cb8000000000748000000003b708000000000000000000 (by decide)
    (branch 18 0x900000000eb8000000000748000000003b708000000000000000000 (by decide)
    (leaf 19 0x9000000007b8000000000748000000003b708000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xa000000107b800000000074a000000003b708800000000000000000 (by decide) (by decide +kernel)))
    (branch 18 0xa00000008eb8800000000748000000003b709000000000000000000 (by decide)
    (leaf 19 0xa000000047b8800000000748000000003b709000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xb000000147b880000000074a000000003b709800000000000000000 (by decide) (by decide +kernel))))
    (branch 17 0xa0000000dcb800000000074c000000003b70a000000000000000000 (by decide)
    (branch 18 0xa00000006eb800000000074c000000003b70a000000000000000000 (by decide)
    (leaf 19 0xa000000037b800000000074c000000003b70a000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xb000000137b800000000074e000000003b70a800000000000000000 (by decide) (by decide +kernel)))
    (branch 18 0xb0000000eeb880000000074c000000003b70b000000000000000000 (by decide)
    (leaf 19 0xb000000077b880000000074c000000003b70b000000000000000000 (by decide) (by decide +kernel))
    (forced 19 0xc000000177b880000000074e000000003b70b800000000000000000 (by decide)
    (forced 20 0xc0000000bbb880000000074e000000003b70b800000000000000000 (by decide)
    (forced 21 0xc00000005db880000000074e000000003b70b800000000000000000 (by decide)
    (branch 22 0xc00000002eb880000000074e000000003b70b800000000000000000 (by decide)
    (leaf 23 0xc000000017b880000000074e000000003b70b800000000000000000 (by decide) (by decide +kernel))
    (forced 23 0xd00000001fb880000000074e800000003b70b880000000000000000 (by decide)
    (forced 24 0xd00000000fb880000000074e800000003b70b880000000000000000 (by decide)
    (leaf 25 0xd000000007b880000000074e800000003b70b880000000000000000 (by decide) (by decide +kernel)))))))))))
    (branch 16 0xa000000078b9000000000748000000003b70c000000000000000000 (by decide)
    (branch 17 0xa00000003cb9000000000748000000003b70c000000000000000000 (by decide)
    (leaf 18 0xa00000001eb9000000000748000000003b70c000000000000000000 (by decide) (by decide +kernel))
    (branch 18 0xb00000009eb9800000000748000000003b70d000000000000000000 (by decide)
    (leaf 19 0xb00000004fb9800000000748000000003b70d000000000000000000 (by decide) (by decide +kernel))
    (forced 19 0xc00000014fb980000000074a000000003b70d800000000000000000 (by decide)
    (forced 20 0xc0000000a7b980000000074a000000003b70d800000000000000000 (by decide)
    (forced 21 0xc000000053b980000000074a000000003b70d800000000000000000 (by decide)
    (forced 22 0xc000000029b980000000074a000000003b70d800000000000000000 (by decide)
    (branch 23 0xc000000014b980000000074a000000003b70d800000000000000000 (by decide)
    (leaf 24 0xc00000000ab980000000074a000000003b70d800000000000000000 (by decide) (by decide +kernel))
    (leaf 24 0xd00000018ab990000000074a000000003b70d840000000000000000 (by decide) (by decide +kernel)))))))))
    (forced 17 0xb0000000fdb900000000074c000000003b70e000000000000000000 (by decide)
    (branch 18 0xb00000007eb900000000074c000000003b70e000000000000000000 (by decide)
    (leaf 19 0xb00000003fb900000000074c000000003b70e000000000000000000 (by decide) (by decide +kernel))
    (forced 19 0xc00000013fb900000000074e000000003b70e800000000000000000 (by decide)
    (forced 20 0xc00000009fb900000000074e000000003b70e800000000000000000 (by decide)
    (forced 21 0xc00000004fb900000000074e000000003b70e800000000000000000 (by decide)
    (forced 22 0xc000000027b900000000074e000000003b70e800000000000000000 (by decide)
    (forced 23 0xc000000013b900000000074e000000003b70e800000000000000000 (by decide)
    (forced 24 0xc000000009b900000000074e000000003b70e800000000000000000 (by decide)
    (leaf 25 0xc000000004b900000000074e000000003b70e800000000000000000 (by decide) (by decide +kernel)))))))))))))))))))))))))))

end Wide

def H1 : Prop :=
  ∀ P X : Finset ℕ, P ⊆ Icc 1 8 → X ⊆ Icc 9 90 → P.card = 4 → 8 ∉ P →
    (∀ a d : ℕ, 0 < d → a ∈ P → a+d ∈ P → a+2*d ∈ P → a+3*d ∉ P) →
    (∀ a d : ℕ, 0 < d → a ∈ X → a+d ∈ X → a+2*d ∈ X → a+3*d ∉ X) →
    (∀ a ∈ P, ∀ d : ℕ, 0 < d → d ≤ 3 → a+d ∈ P → a+2*d ∈ P → a+3*d ∉ X) →
    (∀ a ∈ P, ∀ d : ℕ, 0 < d → d ≤ 7 → a+d ∈ P → a+2*d ∈ X → a+3*d ∉ X) →
    (∀ a ∈ P, ∀ d : ℕ, 0 < d → d ≤ 29 → a+d ∈ X → a+2*d ∈ X → a+3*d ∉ X) →
    (X.filter (fun i => i ≤ 45)).card = 17 → (X.filter (fun i => 45 < i)).card ≠ 20

def H2 : Prop :=
  ∀ P X : Finset ℕ, P ⊆ Icc 1 8 → X ⊆ Icc 9 90 → P.card = 4 → 8 ∈ P →
    (∀ a d : ℕ, 0 < d → a ∈ P → a+d ∈ P → a+2*d ∈ P → a+3*d ∉ P) →
    (∀ a d : ℕ, 0 < d → a ∈ X → a+d ∈ X → a+2*d ∈ X → a+3*d ∉ X) →
    (∀ a ∈ P, ∀ d : ℕ, 0 < d → d ≤ 3 → a+d ∈ P → a+2*d ∈ P → a+3*d ∉ X) →
    (∀ a ∈ P, ∀ d : ℕ, 0 < d → d ≤ 7 → a+d ∈ P → a+2*d ∈ X → a+3*d ∉ X) →
    (∀ a ∈ P, ∀ d : ℕ, 0 < d → d ≤ 29 → a+d ∈ X → a+2*d ∈ X → a+3*d ∉ X) →
    (X.filter (fun i => i ≤ 45)).card = 17 → (X.filter (fun i => 45 < i)).card ≠ 20

def H3 : Prop :=
  ∀ P X : Finset ℕ, P ⊆ Icc 1 8 → X ⊆ Icc 9 90 → P.card = 5 → 8 ∉ P →
    (∀ a d : ℕ, 0 < d → a ∈ P → a+d ∈ P → a+2*d ∈ P → a+3*d ∉ P) →
    (∀ a d : ℕ, 0 < d → a ∈ X → a+d ∈ X → a+2*d ∈ X → a+3*d ∉ X) →
    (∀ a ∈ P, ∀ d : ℕ, 0 < d → d ≤ 3 → a+d ∈ P → a+2*d ∈ P → a+3*d ∉ X) →
    (∀ a ∈ P, ∀ d : ℕ, 0 < d → d ≤ 7 → a+d ∈ P → a+2*d ∈ X → a+3*d ∉ X) →
    (∀ a ∈ P, ∀ d : ℕ, 0 < d → d ≤ 29 → a+d ∈ X → a+2*d ∈ X → a+3*d ∉ X) →
    (X.filter (fun i => i ≤ 45)).card = 16 → (X.filter (fun i => 45 < i)).card ≠ 20

def H4 : Prop :=
  ∀ P X : Finset ℕ, P ⊆ Icc 1 8 → X ⊆ Icc 9 90 → P.card = 5 → 8 ∈ P →
    (∀ a d : ℕ, 0 < d → a ∈ P → a+d ∈ P → a+2*d ∈ P → a+3*d ∉ P) →
    (∀ a d : ℕ, 0 < d → a ∈ X → a+d ∈ X → a+2*d ∈ X → a+3*d ∉ X) →
    (∀ a ∈ P, ∀ d : ℕ, 0 < d → d ≤ 3 → a+d ∈ P → a+2*d ∈ P → a+3*d ∉ X) →
    (∀ a ∈ P, ∀ d : ℕ, 0 < d → d ≤ 7 → a+d ∈ P → a+2*d ∈ X → a+3*d ∉ X) →
    (∀ a ∈ P, ∀ d : ℕ, 0 < d → d ≤ 29 → a+d ∈ X → a+2*d ∈ X → a+3*d ∉ X) →
    (X.filter (fun i => i ≤ 45)).card = 16 → (X.filter (fun i => 45 < i)).card ≠ 20

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2.H1 := by
  intro h1 h2 h3 h4 T inside free a b large
  refine Wide.limits inside (isAPOfLengthFree_to_no_ap4 free) ?_ (le_of_eq large.symm)
  intro A h
  have caps := Wide.cap_from_spans span1 span2 span3 span4 span5 span6 span7 span8 span9 span10 span11 span12 span13 span14 span15 span16 span17 span18 span19 span20 span21 span22
  let P := part A 0 8
  let X := part A 8 90
  have pin : P ⊆ Icc 1 8 := fun _ hi => mem_Icc.mpr (mem_filter.mp hi).2
  have xin : X ⊆ Icc 9 90 := fun _ hi => mem_Icc.mpr (mem_filter.mp hi).2
  have ps : P ⊆ A := fun _ hi => (mem_filter.mp hi).1
  have xs : X ⊆ A := fun _ hi => (mem_filter.mp hi).1
  have pf : ∀ a d : ℕ, 0 < d → a ∈ P → a+d ∈ P → a+2*d ∈ P → a+3*d ∉ P :=
    fun a d hd u v w z => h.free a d hd ⟨ps u,ps v,ps w,ps z⟩
  have xf : ∀ a d : ℕ, 0 < d → a ∈ X → a+d ∈ X → a+2*d ∈ X → a+3*d ∉ X :=
    fun a d hd u v w z => h.free a d hd ⟨xs u,xs v,xs w,xs z⟩
  have one : ∀ a ∈ P, ∀ d : ℕ, 0 < d → d ≤ 3 → a+d ∈ P → a+2*d ∈ P → a+3*d ∉ X :=
    fun a u d hd _ v w z => h.free a d hd ⟨ps u,ps v,ps w,xs z⟩
  have two : ∀ a ∈ P, ∀ d : ℕ, 0 < d → d ≤ 7 → a+d ∈ P → a+2*d ∈ X → a+3*d ∉ X :=
    fun a u d hd _ v w z => h.free a d hd ⟨ps u,ps v,xs w,xs z⟩
  have three : ∀ a ∈ P, ∀ d : ℕ, 0 < d → d ≤ 29 → a+d ∈ X → a+2*d ∈ X → a+3*d ∉ X :=
    fun a u d hd _ v w z => h.free a d hd ⟨ps u,xs v,xs w,xs z⟩
  have xl : P.card + (X.filter (fun i => i ≤ 45)).card = 21 := by
    have eq : X.filter (fun i => i ≤ 45) = part A 8 45 := by
      ext i
      simp only [X,part,mem_filter]
      constructor
      · rintro ⟨⟨hi,hj,_⟩,hk⟩; exact ⟨hi,hj,hk⟩
      · rintro ⟨hi,hj,hk⟩; exact ⟨⟨hi,hj,by omega⟩,hk⟩
    rw [eq,← Wide.part_join A (by decide : 0 ≤ 8) (by decide : 8 ≤ 45),h.left]
  have xr : (X.filter (fun i => 45 < i)).card = 20 := by
    have eq : X.filter (fun i => 45 < i) = part A 45 90 := by
      ext i
      simp only [X,part,mem_filter]
      constructor
      · rintro ⟨⟨hi,_,hh⟩,hj⟩; exact ⟨hi,hj,hh⟩
      · rintro ⟨hi,hj,hk⟩; exact ⟨⟨hi,by omega,hk⟩,hj⟩
    rw [eq,h.right]
  have pop : P.card = 4 ∨ P.card = 5 := Wide.root A h (Wide.start _) caps
  rcases pop with four | five
  · by_cases endpt : 8 ∈ P
    · exact h2 P X pin xin four endpt pf xf one two three (by omega) xr
    · exact h1 P X pin xin four endpt pf xf one two three (by omega) xr
  · by_cases endpt : 8 ∈ P
    · exact h4 P X pin xin five endpt pf xf one two three (by omega) xr
    · exact h3 P X pin xin five endpt pf xf one two three (by omega) xr

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2_H1_R1
