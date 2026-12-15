import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise

/-!
A 4-AP-free set in [1,90] cannot contain 22 points in one half and
19 points in the other.  Reflect and take subsets to fix those sizes.
An interval argument gives the remaining cardinality deadlines.  In a
second check the chosen points force vacant sites across the midpoint.

The kernel works on many prefixes at a time, stored in 256-bit lanes.
Bits 0 through 179 hold the full and parity tracks.  Bits 180 through
209 mark blocked sites and 216 through 221 hold the population.  A
prefix sum in the high 32 bits allows parallel deletion of dead lanes.
All search and compaction steps preserve a representative of any target.

OEIS A003003 reports r₄(90) = 40, see https://oeis.org/A003003/b003003.txt.
The elementary AP and reflection lemmas adapt @geopi1, #250149.  The
small interval bounds use the scalar search from the sibling #296220.
-/
namespace Half22
open Finset

def no_ap4 (A : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → ¬ (a ∈ A ∧ a + d ∈ A ∧ a + 2 * d ∈ A ∧ a + 3 * d ∈ A)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma isAPOfLengthFree_to_no_ap4 {A : Finset ℕ} (h : (A : Set ℕ).IsAPOfLengthFree 4) :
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
lemma no_ap4_subset {B A : Finset ℕ} (hBA : B ⊆ A) (hA : no_ap4 A) : no_ap4 B := by
  intro a d hd ⟨h0, h1, h2, h3⟩
  exact hA a d hd ⟨hBA h0, hBA h1, hBA h2, hBA h3⟩

def revN (n : ℕ) (A : Finset ℕ) : Finset ℕ := A.image (fun x => n + 1 - x)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma revN_subset {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) : revN n A ⊆ Icc 1 n := by
  intro y hy
  rw [revN, mem_image] at hy
  rcases hy with ⟨x, hx, rfl⟩
  have hx' := mem_Icc.mp (hA hx)
  exact mem_Icc.mpr ⟨by omega, by omega⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma revN_card {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) : (revN n A).card = A.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have hx' := mem_Icc.mp (hA hx)
  have hy' := mem_Icc.mp (hA hy)
  dsimp only at hxy
  omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma revN_no_ap4 {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) (hfree : no_ap4 A) :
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
def flag (j : Nat) := (1 <<< (89-j)) ||| (1 <<< (192 + j%2 * 128 + (89-j)/2))

def ban (x j : Nat) := (x >>> (89-j)) &&& (x >>> (192 + j%2 * 128 + (89-j)/2))

def nibble (x : ℕ) := (0x98878776877676658776766576656554877676657665655476656554655454438776766576656554766565546554544376656554655454436554544354434332877676657665655476656554655454437665655465545443655454435443433276656554655454436554544354434332655454435443433254434332433232218776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> ((x &&& 511) * 4)) &&& 15

def census (x : ℕ) :=
  nibble x + nibble (x >>> 9) + nibble (x >>> 18) + nibble (x >>> 27) + nibble (x >>> 36)

def blocked (b w : ℕ) := census (b &&& ((1 <<< w)-1))

def run (finish : ℕ → Bool) (last : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (fun _ _ _ _ _ => false)
    (fun _ step k d j x b =>
      cond (k == 0) (finish x) (Nat.ble (d &&& 255) j ||
        ((b &&& 1 == 1 || Nat.ble (last-j+1) (blocked b (last-j) + k) ||
          step (k-1) (d >>> 8) (j+1) (x ||| flag j) ((b ||| ban x j) >>> 1)) &&
          step k d (j+1) x (b >>> 1))))

def reject (_ : ℕ) : Bool := false

def Seen (A : Finset ℕ) (x : ℕ) : Prop := ∀ i, x.testBit i = true →
  ∃ k < 90, k + 1 ∈ A ∧ (i = 89-k ∨ i = 192 + k%2 * 128 + (89-k)/2)

def Safe (A : Finset ℕ) (j b : ℕ) : Prop :=
  ∀ d, j+d < 90 → j+d+1 ∈ A → b.testBit d = false

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma seen_zero (A : Finset ℕ) : Seen A 0 := by simp [Seen]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma safe_zero (A : Finset ℕ) (j : ℕ) : Safe A j 0 := by simp [Safe]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma Seen.add {A : Finset ℕ} {x j : ℕ} (mark : Seen A x) (hj : j < 90)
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
lemma Safe.skip {A : Finset ℕ} {j b : ℕ} (safe : Safe A j b) : Safe A (j+1) (b >>> 1) := by
  intro d hd h
  rw [Nat.testBit_shiftRight]
  exact safe (1+d) (by omega) (by rwa [← Nat.add_assoc])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma Safe.add {A : Finset ℕ} {x j b : ℕ} (safe : Safe A j b) (mark : Seen A x)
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
lemma nibble_count : ∀ x < 512,
    nibble x = ((range 9).filter fun i => x.testBit i).card := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma nibble_at (x t : ℕ) : nibble (x >>> t) =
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
lemma census_count (x : ℕ) : census x = ((range 45).filter fun i => x.testBit i).card := by
  have h : ∑ i ∈ range 45, (if x.testBit i then (1:ℕ) else 0) = census x := by
    rw [show 45=36+9 by decide, sum_range_add,show 36=27+9 by decide,sum_range_add,
        show 27=18+9 by decide,sum_range_add,show 18=9+9 by decide,sum_range_add]
    unfold census
    rw [← nibble_at x 9, ← nibble_at x 18, ← nibble_at x 27, ← nibble_at x 36]
    simpa using (nibble_at x 0).symm
  simpa only [sum_boole, Nat.cast_id] using h.symm

def part (A : Finset ℕ) (j m : ℕ) := A.filter (fun i => j < i ∧ i ≤ m)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma Safe.room {A : Finset ℕ} {m j b : ℕ} (safe : Safe A j b) (hm : m ≤ 90) :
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
lemma part_mono {A : Finset ℕ} {j m n : ℕ} (h : m ≤ n) : part A j m ⊆ part A j n := by
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1,(mem_filter.mp hi).2.2.trans h⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma part_shift {A : Finset ℕ} {j m : ℕ} : part A j m ⊆ insert (j+1) (part A (j+1) m) := by
  intro i hi
  obtain ⟨ha,hle,hh⟩ := mem_filter.mp hi
  by_cases eq : i = j+1
  · exact mem_insert.mpr (.inl eq)
  · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨ha,by omega,hh⟩))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma part_le (A : Finset ℕ) (j m : ℕ) : (part A j m).card ≤ (part A (j+1) m).card+1 :=
  (card_le_card part_shift).trans (card_insert_le _ _)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma part_absent {A : Finset ℕ} {j : ℕ} (h : j+1 ∉ A) (m : ℕ) :
    part A j m ⊆ part A (j+1) m := by
  intro i hi
  have hne : i ≠ j+1 := by rintro rfl; exact h (mem_filter.mp hi).1
  exact (mem_insert.mp (part_shift hi)).resolve_left hne

/- Deadline bytes are read from the low end.  At demand k, the next
position must precede the corresponding byte.  H = 11 handles the
extra initial-23 quota and H = 99 makes that quota vacuous. -/
def Ends (A : Finset ℕ) (m H : ℕ) : ℕ → ℕ → Prop
  | 0, _ => True
  | k+1, d => Ends A m H k (d >>> 8) ∧ ∀ j, k+1 ≤ (part A j m).card →
      k+1 ≤ (part A j 23).card + H → j < (d &&& 255)

def Marked (A : Finset ℕ) (j x : ℕ) := ∀ u < j, u+1 ∈ A → x.testBit (89-u) = true

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma Marked.skip {A : Finset ℕ} {j x : ℕ} (h : Marked A j x) (a : j+1 ∉ A) :
    Marked A (j+1) x := by
  intro u hu ha
  exact h u (by have : u ≠ j := fun e => a (e ▸ ha); omega) ha

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma Marked.add {A : Finset ℕ} {j x : ℕ} (h : Marked A j x) : Marked A (j+1) (x ||| flag j) := by
  intro u hu ha
  by_cases e : u = j
  · simp [e,flag,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow]
  · simp [Nat.testBit_or,h u (by omega) ha]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma run_step (f : ℕ → Bool) (m t k d j x b : ℕ) :
    run f m (t+1) k d j x b =
    cond (k == 0) (f x) (Nat.ble (d &&& 255) j ||
      ((b &&& 1 == 1 || Nat.ble (m-j+1) (blocked b (m-j) + k) ||
        run f m t (k-1) (d >>> 8) (j+1) (x ||| flag j) ((b ||| ban x j) >>> 1)) &&
        run f m t k d (j+1) x (b >>> 1))) := rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma run_sound {A : Finset ℕ} {f : ℕ → Bool} {m H t k d j x b : ℕ}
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

def Span (k n : ℕ) := ∀ (A : Finset ℕ), no_ap4 A → ∀ j m,
  k ≤ (part A j m).card → j+n ≤ m

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma span1 : Span 1 1 := by
  intro A _ j m h
  obtain ⟨t,ht⟩ := card_pos.mp h
  obtain ⟨_,hj,hm⟩ := mem_filter.mp ht
  omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma span_add {k n : ℕ} (h : Span k n) : Span (k+1) (n+1) := by
  intro A hf j m hk
  have := h A hf (j+1) m (by have := part_le A j m; omega)
  omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma early {A : Finset ℕ} {m d k n : ℕ} (hf : no_ap4 A)
    (span : Span k n) (ok : m < (d &&& 255) + n) :
    ∀ j, k ≤ (part A j m).card → k ≤ (part A j 23).card + 99 → j < (d &&& 255) := by
  intro j count _
  have := span A hf j m count
  omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma from_search {n k d : ℕ}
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
lemma span2 : Span 2 2 := span_add span1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma span3 : Span 3 3 := span_add span2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma span4 : Span 4 5 := by
  refine from_search (d:=0x04030201) (by decide) (by decide) ?_ (by decide +kernel)
  intro A hf
  exact ⟨⟨⟨⟨trivial,
      early (d:=0x04) hf span1 (by decide)⟩,
      early (d:=0x0403) hf span2 (by decide)⟩,
      early (d:=0x040302) hf span3 (by decide)⟩,
      early (d:=0x04030201) hf (span_add span3) (by decide)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma span5 : Span 5 6 := span_add span4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma span6 : Span 6 8 := by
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
lemma span7 : Span 7 9 := span_add span6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma span8 : Span 8 10 := span_add span7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma span9 : Span 9 13 := by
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
lemma span10 : Span 10 15 := by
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
lemma span11 : Span 11 17 := by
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
lemma span12 : Span 12 19 := by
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
lemma span13 : Span 13 21 := by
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
lemma span14 : Span 14 23 := by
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
lemma span15 : Span 15 25 := by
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
lemma span16 : Span 16 27 := by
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
lemma span17 : Span 17 28 := span_add span16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma span18 : Span 18 30 := by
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
lemma span19 : Span 19 33 := by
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
lemma span20 : Span 20 34 := span_add span19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma span21 : Span 21 37 := by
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
lemma span22 : Span 22 40 := by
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

def rev90 (T : Finset ℕ) : Finset ℕ := revN 90 T

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma rev90_card_filter (T : Finset ℕ) (hT : T ⊆ Icc 1 90) :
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

def B : ℕ := 2^256
lemma pos : 0 < B := by decide
lemma large : 1 < B := by decide

def dig (x i : ℕ) := x / B^i % B

theorem dig_lt (x i : ℕ) : dig x i < B := Nat.mod_lt _ pos

theorem dig_zero (x : ℕ) : dig x 0 = x % B := by simp [dig]
theorem dig_succ (x i : ℕ) : dig x (i+1) = dig (x/B) i := by
  rw [dig,dig,Nat.pow_succ',Nat.div_div_eq_div_mul]
@[simp] theorem dig_nil (i : ℕ) : dig 0 i = 0 := by simp [dig]

theorem dig_bit (x i k : ℕ) (hk : k < 256) :
    (dig x i).testBit k = x.testBit (256*i+k) := by
  rw [dig,B,← Nat.pow_mul,← Nat.shiftRight_eq_div_pow,Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight,decide_eq_true hk,Bool.true_and]

theorem small_ext {x y : ℕ} (hx : x < B) (hy : y < B)
    (h : ∀ k < 256, x.testBit k = y.testBit k) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 256
  · exact h k hk
  have hk' : B ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ k)
  rw [Nat.testBit_lt_two_pow (hx.trans_le hk'),Nat.testBit_lt_two_pow (hy.trans_le hk')]

@[simp] theorem dig_and (x y i : ℕ) : dig (x &&& y) i = dig x i &&& dig y i := by
  refine small_ext (dig_lt ..) (Nat.and_le_left.trans_lt (dig_lt ..)) ?_
  intro k hk
  rw [dig_bit _ _ _ hk,Nat.testBit_and,Nat.testBit_and,dig_bit _ _ _ hk,dig_bit _ _ _ hk]
@[simp] theorem dig_or (x y i : ℕ) : dig (x ||| y) i = dig x i ||| dig y i := by
  refine small_ext (dig_lt ..) (Nat.or_lt_two_pow (dig_lt ..) (dig_lt ..)) ?_
  intro k hk
  rw [dig_bit _ _ _ hk,Nat.testBit_or,Nat.testBit_or,dig_bit _ _ _ hk,dig_bit _ _ _ hk]
@[simp] theorem dig_xor (x y i : ℕ) : dig (x ^^^ y) i = dig x i ^^^ dig y i := by
  refine small_ext (dig_lt ..) (Nat.xor_lt_two_pow (dig_lt ..) (dig_lt ..)) ?_
  intro k hk
  rw [dig_bit _ _ _ hk,Nat.testBit_xor,Nat.testBit_xor,dig_bit _ _ _ hk,dig_bit _ _ _ hk]

theorem dig_shr (x k i : ℕ) : dig (x >>> (256*k)) i = dig x (i+k) := by
  refine small_ext (dig_lt ..) (dig_lt ..) ?_
  intro j hj
  rw [dig_bit _ _ _ hj,dig_bit _ _ _ hj,Nat.testBit_shiftRight]
  congr 1; omega

theorem dig_shl (x k i : ℕ) : dig (x <<< (256*k)) i = if k ≤ i then dig x (i-k) else 0 := by
  split
  · refine small_ext (dig_lt ..) (dig_lt ..) ?_
    intro j hj
    rw [dig_bit _ _ _ hj,dig_bit _ _ _ hj,Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and]
    congr 1; omega
  · refine small_ext (dig_lt ..) pos ?_
    intro j hj
    rw [dig_bit _ _ _ hj,Nat.testBit_shiftLeft,decide_eq_false (by omega),Bool.false_and]
    simp

theorem dig_add {x y : ℕ} (h : ∀ i, dig x i + dig y i < B) (i : ℕ) :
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

theorem dig_mul {x f : ℕ} (h : ∀ i, dig x i * f < B) (i : ℕ) :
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

def mask (k : ℕ) := (1 <<< k)-1
lemma mask_eq (k : ℕ) : mask k = 2^k-1 := by rw [mask,Nat.shiftLeft_eq,Nat.one_mul]
lemma mask_lt (k : ℕ) : mask k < 2^k := by rw [mask_eq]; have := Nat.two_pow_pos k; omega
lemma mask_bit (k i : ℕ) : (mask k).testBit i = decide (i<k) := by
  rw [mask_eq,Nat.testBit_two_pow_sub_one]

def pat (n : ℕ) := mask (256*n) / mask 256
lemma pat_spec (n : ℕ) : pat n * (B-1) = B^n-1 := by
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
lemma pat_succ (n : ℕ) : pat (n+1) = 1+B*pat n := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < B-1 by have := large; omega)
  rw [pat_spec,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,pat_spec,Nat.mul_sub,Nat.mul_one,
    Nat.pow_succ']
  have := Nat.mul_le_mul_left B (show 1 ≤ B^n from Nat.pow_pos pos)
  rw [Nat.mul_one] at this
  have := pos
  omega
lemma dig_pat (n i : ℕ) : dig (pat n) i = if i < n then 1 else 0 := by
  induction n generalizing i with
  | zero => simp [pat,mask]
  | succ n ih =>
    rw [pat_succ]
    cases i with
    | zero => rw [dig_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt large,if_pos (by omega)]
    | succ i =>
      rw [dig_succ,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt large,Nat.zero_add,ih]
      simp
lemma dig_pat_mul {f : ℕ} (hf : f < B) (n i : ℕ) :
    dig (pat n * f) i = if i < n then f else 0 := by
  have h : ∀ j, dig (pat n) j * f < B := by
    intro j
    rw [dig_pat]
    split <;> simp [hf,pos]
  rw [dig_mul h,dig_pat]
  split <;> simp

lemma dig_mask (n i : ℕ) : dig (mask (256*n)) i = if i < n then B-1 else 0 := by
  have h : B-1 < B := by have := pos; omega
  rw [mask_eq,Nat.pow_mul,show 2^256 = B from rfl,← pat_spec,dig_pat_mul h]

lemma dig_pick (x s i : ℕ) (hs : s < 256) :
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

def pick (n s x : ℕ) := (x >>> s) &&& pat n
lemma pick_digit (n s x i : ℕ) (hs : s < 256) :
    dig (pick n s x) i = if i < n ∧ (dig x i).testBit s then 1 else 0 := by
  by_cases hi : i < n
  · simp only [hi,true_and]
    unfold pick
    simpa only [dig_and,dig_pat,if_pos hi,if_pos (show i < i+1 by omega)] using dig_pick x s i hs
  · simp [pick,dig_pat,hi]

def BoolVec (x : ℕ) : Prop := ∀ i, dig x i ≤ 1

def miss (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => miss x i + (1 - dig x i)

lemma miss_mono {x i j : ℕ} (h : i ≤ j) : miss x i ≤ miss x j := by
  induction j with
  | zero => simp [show i=0 by omega]
  | succ j ih =>
    by_cases he : i = j+1
    · rw [he]
    have := ih (by omega)
    rw [miss];omega

lemma miss_le (x i : ℕ) : miss x i ≤ i := by
  induction i with
  | zero => simp [miss]
  | succ i ih => rw [miss];omega

lemma miss_upper {x i j : ℕ} (h : i ≤ j) : miss x j + i ≤ miss x i + j := by
  induction j with
  | zero => simp [show i=0 by omega]
  | succ j ih =>
    by_cases he : i = j+1
    · rw [he]
    have := ih (by omega)
    rw [miss];omega

lemma miss_strict {x i j : ℕ} (h : i < j) (hi : dig x i = 1) : miss x j + i < miss x i + j := by
  have hm := miss_upper (x:=x) (i:=i+1) h
  rw [show miss x (i+1) = miss x i + (1-dig x i) from rfl,hi] at hm
  omega

def scan (n live : ℕ) : ℕ → ℕ
  | 0 => pat n ^^^ live
  | h+1 =>
    let v := scan n live h
    (v + (v <<< (256 * 2^h))) &&& mask (256*n)

lemma scan_ok {n live : ℕ} (hn : n+n < B) (hb : BoolVec live)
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
def slot (v k i : ℕ) := i - miss v i % 2^k

lemma slot_lt {v i j : ℕ} (hi : dig v i = 1) (h : i < j) (k : ℕ) : slot v k i < slot v k j := by
  have hp := Nat.two_pow_pos k
  have a := miss_strict h hi
  have b := Nat.mul_le_mul_left (2^k) (Nat.div_le_div_right (c:=2^k) (miss_mono (x:=v) h.le))
  have c := Nat.mod_add_div (miss v i) (2^k)
  have d := Nat.mod_add_div (miss v j) (2^k)
  have e := miss_le v i
  unfold slot
  omega

lemma slot_eq {v i j : ℕ} (hi : dig v i = 1) (hj : dig v j = 1) {k : ℕ}
    (h : slot v k i = slot v k j) : i = j := by
  rcases Nat.lt_trichotomy i j with ht|ht|ht
  · exact False.elim ((slot_lt hi ht k).ne h)
  · exact ht
  · exact False.elim ((slot_lt hj ht k).ne h.symm)

lemma slot_next (v k i : ℕ) :
    slot v k i = slot v (k+1) i + (if (miss v i).testBit k then 2^k else 0) := by
  have hd := miss_le v i
  have hm := Nat.mod_le (miss v i) (2^k*2)
  rw [Nat.mod_mul] at hm
  unfold slot
  rw [Nat.pow_succ,Nat.mod_mul,Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (miss v i / 2^k) with h|h <;> rw [h] at hm ⊢ <;>
    simp only [Nat.mul_zero,Nat.mul_one] at hm ⊢ <;> simp
  omega

def expand (x : ℕ) := (x <<< 256)-x
lemma dig_expand {x : ℕ} (hx : BoolVec x) (i : ℕ) :
    dig (expand x) i = dig x i * (B-1) := by
  rw [expand,Nat.shiftLeft_eq,show x*2^256-x=x*(B-1) by rw [Nat.mul_sub,Nat.mul_one];rfl]
  apply dig_mul
  intro j
  have := hx j
  have := pos
  rcases show dig x j=0 ∨ dig x j=1 by omega with h|h <;> rw [h] <;> simp <;> omega

lemma keep_all (x i : ℕ) : dig x i &&& (B-1) = dig x i := by
  rw [B,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (dig_lt ..)

def moves (n k x : ℕ) := x &&& expand (pick n (224+k) x)
lemma dig_moves (n k x i : ℕ) (hk : k < 32) :
    dig (moves n k x) i = if i<n ∧ (dig x i).testBit (224+k) then dig x i else 0 := by
  have hb : BoolVec (pick n (224+k) x) := by
    intro j
    rw [pick_digit _ _ _ _ (by omega)]
    split <;> omega
  rw [moves,dig_and,dig_expand hb,pick_digit _ _ _ _ (by omega)]
  split <;> simp [keep_all]

def step (n k x : ℕ) :=
  let m := moves n k x
  (x ^^^ m) ||| (m >>> (256 * 2^k))

structure Track (n v a k x : ℕ) : Prop where
  val : ∀ i < n, dig v i = 1 → dig x (slot v k i) = dig a i
  support : ∀ j, dig x j ≠ 0 → ∃ i < n, dig v i = 1 ∧ slot v k i = j

def Header (n v a : ℕ) := ∀ i < n, dig v i = 1 → ∀ k < 32, (dig a i).testBit (224+k) = (miss v i).testBit k

theorem advance {n v a k x : ℕ} (h : Track n v a k x) (hd : Header n v a)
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

lemma mask_small {n : ℕ} (h : n ≤ 256) : mask n < B :=
  (mask_lt n).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) h)

def scatter (n x : ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 => step n k (scatter n x k)

def low (n x : ℕ) := x &&& (pat n * mask 224)

def pack (n v x : ℕ) : ℕ × ℕ :=
  let h := Nat.log2 n + 1
  let p := scan n v h
  let z := (low n x ||| (p <<< 224)) &&& expand v
  (n - ((p >>> (256*(n-1))) &&& mask 256), low n (scatter n z h))

lemma dig_low {n i : ℕ} (hi : i < n) (x : ℕ) : dig (low n x) i = dig x i % 2^224 := by
  rw [low,dig_and,dig_pat_mul (mask_small (by decide)),if_pos hi,mask_eq,
    Nat.and_two_pow_sub_one_eq_mod]

lemma small_live (n : ℕ) (v x i : ℕ) (hi : i<n) (hl : dig v i = 1)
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

def cut (n x o w : ℕ) := (x >>> o) &&& (pat n * mask w)
def field (x o w : ℕ) := (x >>> o) &&& mask w

lemma field_bit {x o w t : ℕ} : (field x o w).testBit t =
    (x.testBit (o+t) && decide (t<w)) := by
  rw [field,Nat.testBit_and,mask_bit,Nat.testBit_shiftRight]
lemma field_lt (x o w : ℕ) : field x o w < 2^w := Nat.and_le_right.trans_lt (mask_lt w)
lemma dig_cut {n x o w i : ℕ} (hw : o+w ≤ 256) : dig (cut n x o w) i =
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
lemma cut_lt {n x o w i : ℕ} (hw : o+w ≤ 256) : dig (cut n x o w) i < 2^w := by
  rw [dig_cut hw]
  split
  · exact field_lt ..
  · exact Nat.two_pow_pos _
lemma field_one (x o : ℕ) : field x o 1 = if x.testBit o then 1 else 0 := by
  have h := field_lt x o 1
  have ht := field_bit (x:=x) (o:=o) (w:=1) (t:=0)
  simp at ht
  rw [← ht]
  rcases show field x o 1 = 0 ∨ field x o 1 = 1 by omega with h|h <;> rw [h] <;> decide
lemma field_one_hi {x : ℕ} (lo : 64 ≤ x) (hi : x < 128) : field x 6 1 = 1 := by
  rw [field_one,Nat.testBit_eq_decide_div_mod_eq]
  have : x/2^6 = 1 := by omega
  rw [this];decide
lemma dig_up {x o : ℕ} (h : ∀ i, dig x i * 2^o < B) (i : ℕ) :
    dig (x <<< o) i = dig x i <<< o := by rw [Nat.shiftLeft_eq,dig_mul h,Nat.shiftLeft_eq]
def ones (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => ones x k + (if x.testBit k then 1 else 0)

def tally (n x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => tally n x k + pick n k x
lemma ones_le (x k : ℕ) : ones x k ≤ k := by
  induction k with
  | zero => simp [ones]
  | succ k ih => rw [ones];split <;> omega
lemma dig_tally {n x w : ℕ} (hw : w ≤ 30) (i : ℕ) :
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

def enough (n x y b : ℕ) := cut n (x+y+pat n*b) 6 1
lemma dig_enough {n x y b : ℕ} (hx : ∀ i, dig x i < 64) (hy : ∀ i, dig y i < 64)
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

def cell (j : ℕ) := 89-j
def side (j : ℕ) := 90+(j%2)*45+(89-j)/2
def token (j : ℕ) := (1 <<< cell j) ||| (1 <<< side j)
def width (j : ℕ) := min (j/2) (89-j)
def bump (j x : ℕ) := field ((x >>> cell j) &&& (x >>> side j)) 1 (width j)
def stamp (a b c : ℕ) := (a ||| (b <<< 180)) ||| (c <<< 216)
def L (x : ℕ) := field x 0 180
def Q (x : ℕ) := field x 181 29
def C (x : ℕ) := field x 216 6
def no (x : ℕ) := stamp (L x) (Q x) (C x)
def yes (j x : ℕ) := stamp (L x ||| token j) (Q x ||| bump j x) (C x+1)

lemma side_lt (j : ℕ) : side j < 180 := by unfold side;omega
lemma width_le (j : ℕ) : width j ≤ 29 := by unfold width;omega
lemma token_lt (j : ℕ) : token j < 2^180 := by
  rw [token,Nat.one_shiftLeft,Nat.one_shiftLeft]
  apply Nat.or_lt_two_pow
  · apply Nat.pow_lt_pow_right (by decide); unfold cell;omega
  · exact Nat.pow_lt_pow_right (by decide) (side_lt j)

def upd (n x j : ℕ) := cut n ((x >>> cell j) &&& (x >>> side j)) 1 (width j)
lemma dig_upd {n x j i : ℕ} (hi : i<n) : dig (upd n x j) i = bump j (dig x i) := by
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

def off (n x : ℕ) := stamp (cut n x 0 180) (cut n x 181 29) (cut n x 216 6)
def on (n x j : ℕ) := stamp (cut n x 0 180 ||| (pat n * token j))
   (cut n x 181 29 ||| upd n x j) (cut n x 216 6 + pat n)

def widen (n j x : ℕ) := off n x ||| (on n x j <<< (256*n))
lemma dig_stamp {a b c : ℕ} (hb : ∀ i, dig b i < 2^29) (hc : ∀ i, dig c i < 2^7) (i : ℕ) :
    dig (stamp a b c) i = stamp (dig a i) (dig b i) (dig c i) := by
  have bb : ∀ l, dig b l * 2^180 < B := by intro l;have := hb l;unfold B;omega
  have cc : ∀ l, dig c l * 2^216 < B := by intro l;have := hc l;unfold B;omega
  rw [stamp,dig_or,dig_or,dig_up bb,dig_up cc];rfl
lemma dig_off (n x i : ℕ) : dig (off n x) i = if i<n then no (dig x i) else 0 := by
  have hc : ∀ l, dig (cut n x 216 6) l < 2^7 := by
    intro l
    have := cut_lt (i:=l) (x:=x) (n:=n) (o:=216) (w:=6) (by decide)
    omega
  rw [off,dig_stamp (fun l => cut_lt (by decide)) hc,dig_cut (by decide),dig_cut (by decide),dig_cut (by decide)]
  split <;> rfl
lemma dig_on (n x j i : ℕ) (hi : i<n) : dig (on n x j) i = yes j (dig x i) := by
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
lemma dig_widen_no {n x j i : ℕ} (hi : i<n) : dig (widen n j x) i = no (dig x i) := by
  rw [widen,dig_or,dig_off,if_pos hi,dig_shl,if_neg (by omega),Nat.or_zero]
lemma dig_widen_yes {n x j i : ℕ} (hi : i<n) : dig (widen n j x) (n+i) = yes j (dig x i) := by
  rw [widen,dig_or,dig_off,if_neg (by omega),dig_shl,if_pos (by omega),Nat.add_sub_cancel_left,
    dig_on _ _ _ _ hi,Nat.zero_or]

def guard (n k x : ℕ) :=
  let blocked := cut n x 180 1
  let full := enough n (cut n x 216 6) 0 (64-k)
  pat n ||| ((pat n ^^^ (blocked ||| full)) <<< (256*n))
lemma dig_guard_no {n k x i : ℕ} (hi : i < n) : dig (guard n k x) i = 1 := by
  simp only [guard,dig_or,dig_pat,if_pos hi,dig_shl,if_neg (Nat.not_le.mpr hi),Nat.or_zero]
lemma dig_guard_yes {n k x i : ℕ} (hi : i < n) (hk : k ≤ 41)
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

def vacancy (x : ℕ) := field x 180 30 ^^^ mask 30

def gate (n w u k x : ℕ) :=
  let c := cut n x 216 6
  let s := min w 30
  let free := cut n x 180 30 ^^^ (pat n * mask 30)
  let room := enough n c (tally n free s) (64-k+(w-s))
  enough n c 0 (64-k+u) &&& room

def survive (n j w u k x : ℕ) := gate (n+n) w u k (widen n j x) &&& guard n k x

def stage (n j w u k x : ℕ) := pack (n+n) (survive n j w u k x) (widen n j x)

lemma pass {n w u k x i : ℕ} (hi : i < n) (hw : w ≤ 45) (hu : u ≤ 45) (hk : k ≤ 41)
    (hc : C (dig x i) ≤ k) (ha : k ≤ C (dig x i) + u)
    (hr : k ≤ C (dig x i) + ones (vacancy (dig x i)) (min w 30) + (w-min w 30)) :
    dig (gate n w u k x) i = 1 := by
  let z := cut n x 180 30 ^^^ (pat n * mask 30)
  let c := cut n x 216 6
  let y := tally n z (min w 30)
  have nx : ∀ j, dig c j < 64 := fun _ => cut_lt (by decide)
  have ny : ∀ j, dig y j < 64 := by
    intro j
    unfold y
    rw [dig_tally (by omega)]
    have := ones_le (dig z j) (min w 30)
    split <;> omega
  have ec : dig c i = C (dig x i) := by unfold c;rw [dig_cut (by decide),if_pos hi];rfl
  have ey : dig y i = ones (vacancy (dig x i)) (min w 30) := by
    unfold y z
    rw [dig_tally (by omega),if_pos hi,dig_xor,dig_cut (by decide),if_pos hi,
      dig_pat_mul (mask_small (by decide)),if_pos hi]
    rfl
  have := ones_le (vacancy (dig x i)) (min w 30)
  have ea : dig (enough n c 0 (64-k+u)) i = 1 := by
    apply dig_enough nx (by simp) (by omega) hi <;> rw [dig_nil] <;> omega
  have eb : dig (enough n c y (64-k+(w-min w 30))) i = 1 := by
    apply dig_enough nx ny (by omega) hi <;> omega
  change dig (enough n c 0 (64-k+u) &&& enough n c y (64-k+(w-min w 30))) i = 1
  rw [dig_and,ea,eb];rfl

lemma survives_vec (n j w u k x : ℕ) : BoolVec (survive n j w u k x) := by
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
lemma survives_zero (n j w u k x i : ℕ) (hi : i ≥ n+n) : dig (survive n j w u k x) i = 0 := by
  simp only [survive,gate,enough,dig_and]
  rw [dig_cut (by decide),if_neg (by omega),Nat.zero_and,Nat.zero_and]

def cap (w : ℕ) := (0x181717161616151515141414131212121111100f0f0e0e0d0d0c0c0b0b0a0a090908080807060505040303020100 >>> (w*8)) &&& 255

def stopAt (j : ℕ) := if j < 45 then 45 else 90
def quota (j : ℕ) := if j < 45 then 22 else 41

def walk : ℕ → ℕ → ℕ × ℕ → Bool
  | 0,_,s => s.1 == 0
  | t+1,j,s => if s.1 == 0 then true else
    if Nat.ble (2^31) s.1 then false else
    let w := stopAt j - (j+1)
    walk t (j+1) (stage s.1 j w (cap w) (quota j) s.2)

lemma bit_stamp_l {a b c t : ℕ} (h : t < 180) :
    (stamp a b c).testBit t = a.testBit t := by
  simp only [stamp,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_false (by omega : ¬ t ≥ 180),
    decide_eq_false (by omega : ¬ t ≥ 216),Bool.false_and,Bool.or_false]
lemma bit_stamp_q {a b c d : ℕ} (ha : a < 2^180) (h : d < 30) :
    (stamp a b c).testBit (180+d) = b.testBit d := by
  have ht : a.testBit (180+d) = false := Nat.testBit_lt_two_pow (ha.trans_le
    (Nat.pow_le_pow_right (by decide) (by omega : 180 ≤ 180+d)))
  rw [stamp,Nat.testBit_or,Nat.testBit_or,ht,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,
    decide_eq_true (by omega),decide_eq_false (by omega),Nat.add_sub_cancel_left]
  simp
lemma C_stamp {a b c : ℕ} (ha : a < 2^180) (hb : b < 2^29) (hc : c < 64) :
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
lemma stamp_small {a b c : ℕ} (ha : a < 2^180) (hb : b < 2^29) (hc : c < 64) :
    stamp a b c < 2^224 := by
  unfold stamp
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq]
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (by omega) (by omega)) (by omega)

lemma bump_lt (j x : ℕ) : bump j x < 2^29 :=
  (field_lt ..).trans_le (Nat.pow_le_pow_right (by decide) (width_le j))
lemma L_bit {x t : ℕ} (h : t < 180) : (L x).testBit t = x.testBit t := by
  rw [L,field_bit,Nat.zero_add,decide_eq_true h,Bool.and_true]
lemma token_cell {j u : ℕ} (hu : u < 90) (hj : j < 90) :
    (token j).testBit (cell u) = decide (u=j) := by
  rw [token,Nat.testBit_or,Nat.one_shiftLeft,Nat.one_shiftLeft,Nat.testBit_two_pow,Nat.testBit_two_pow,
    decide_eq_false (by unfold side cell;omega : ¬ side j = cell u),Bool.or_false]
  exact decide_eq_decide.mpr (by unfold cell;omega)
lemma token_side {j u : ℕ} (hu : u < 90) (hj : j < 90) :
    (token j).testBit (side u) = decide (u=j) := by
  rw [token,Nat.testBit_or,Nat.one_shiftLeft,Nat.one_shiftLeft,Nat.testBit_two_pow,Nat.testBit_two_pow,
    decide_eq_false (by unfold side cell;omega : ¬ cell j = side u),Bool.false_or]
  apply decide_eq_decide.mpr
  unfold side
  rcases show j%2=0 ∨ j%2=1 by omega with hj'|hj' <;>
    rcases show u%2=0 ∨ u%2=1 by omega with hu'|hu' <;> rw [hj',hu'] <;> omega

lemma count_no (x : ℕ) : C (no x) = C x := C_stamp (field_lt ..) (field_lt ..) (field_lt ..)
lemma count_yes {j x : ℕ} (hx : C x < 41) : C (yes j x) = C x+1 := C_stamp
  (Nat.or_lt_two_pow (field_lt ..) (token_lt _)) (Nat.or_lt_two_pow (field_lt ..) (bump_lt ..)) (by omega)
lemma no_small (x : ℕ) : no x < 2^224 := stamp_small (field_lt ..) (field_lt ..) (field_lt ..)
lemma yes_small {j x : ℕ} (hx : C x < 41) : yes j x < 2^224 := stamp_small
  (Nat.or_lt_two_pow (field_lt ..) (token_lt _)) (Nat.or_lt_two_pow (field_lt ..) (bump_lt ..)) (by omega)

structure State (A : Finset ℕ) (j x : ℕ) : Prop where
  small : x < 2^224
  count : C x = (part A 0 j).card
  marked : ∀ u < 90, x.testBit (cell u) = true → u+1 ∈ A
  parity : ∀ u < 90, x.testBit (side u) = true → u+1 ∈ A
  safe : ∀ d < 30, j+d+1 ∈ A → x.testBit (180+d) = false

lemma part_join (A : Finset ℕ) {a b c : ℕ} (h : a ≤ b) (g : b ≤ c) :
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
lemma unit_card (A : Finset ℕ) (a : ℕ) :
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
lemma State.no {A : Finset ℕ} {j x : ℕ} (s : State A j x)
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

lemma State.yes {A : Finset ℕ} {j x : ℕ} (s : State A j x) (hj : j < 90)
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

lemma State.free {A : Finset ℕ} {j x : ℕ} (s : State A j x) {w : ℕ} (hw : w ≤ 30) :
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

def SpanCaps : Prop := ∀ A, no_ap4 A → ∀ j m, m-j < 45 →
    (part A j m).card ≤ 22 → (part A j m).card ≤ cap (m-j)

structure Target (A : Finset ℕ) : Prop where
  free : no_ap4 A
  left : (part A 0 45).card = 22
  right : (part A 45 90).card = 19

lemma part_len (A : Finset ℕ) (a b : ℕ) : (part A a b).card ≤ b-a := by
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
lemma Target.tot {A : Finset ℕ} (h : Target A) {j : ℕ} (_hj : j < 90) :
    (part A 0 (stopAt j)).card = quota j := by
  unfold stopAt quota
  split
  · exact h.left
  · rw [part_join A (by decide : 0 ≤ 45) (by decide : 45 ≤ 90),h.left,h.right]

lemma Target.rest {A : Finset ℕ} (h : Target A) {j : ℕ} (hj : j < 90) :
    (part A (j+1) (stopAt j)).card ≤ 22 := by
  unfold stopAt
  split
  · rw [← h.left]
    apply card_le_card
    intro i hi
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h1,by omega,h3⟩
  · apply le_trans _ (show (part A 45 90).card ≤ 22 by rw [h.right];decide)
    apply card_le_card
    intro i hi
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h1,by omega,h3⟩

lemma need {j : ℕ} (hj : j < 90) : j+1 ≤ stopAt j ∧ stopAt j - (j+1) < 45 ∧ quota j ≤ 41 := by
  unfold stopAt quota
  split <;> omega

lemma present {A : Finset ℕ} {j x : ℕ} (h : Target A) (s : State A j x) (hj : j < 90)
    (hit : j+1 ∈ A) : C x < quota j := by
  have := h.tot hj
  rw [part_join A (Nat.zero_le (j+1)) (need hj).1,part_join A (Nat.zero_le j) (by omega : j ≤ j+1),
    unit_card,if_pos hit,← s.count] at this
  omega

lemma cap_max : ∀ w < 45, cap w ≤ 45 := by decide +kernel

lemma State.passes {A : Finset ℕ} {n j x i : ℕ} (h : Target A) (hj : j < 90) (hi : i<n)
    (s : State A (j+1) (dig x i)) (caps : SpanCaps) :
    dig (gate n (stopAt j-(j+1)) (cap (stopAt j-(j+1))) (quota j) x) i = 1 := by
  obtain ⟨hm,hw,hk⟩ := need hj
  have ht := h.tot hj
  rw [part_join A (Nat.zero_le (j+1)) hm,← s.count] at ht
  apply pass hi hw.le (cap_max _ hw) hk (by omega)
  · have := caps A h.free (j+1) (stopAt j) hw (h.rest hj)
    omega
  let a := min (stopAt j-(j+1)) 30
  have ha : a ≤ stopAt j-(j+1) := min_le_left ..
  have hb : a ≤ 30 := min_le_right ..
  have hf := s.free hb
  have hp := part_len A (j+1+a) (stopAt j)
  rw [part_join A (show j+1 ≤ j+1+a by omega) (by omega : j+1+a ≤ stopAt j)] at ht
  dsimp only [a] at ht hp hf
  omega

def Carries (A : Finset ℕ) (j : ℕ) (s : ℕ × ℕ) := ∃ i < s.1, State A j (dig s.2 i)
lemma move {A : Finset ℕ} {n j x i : ℕ} (h : Target A) (hj : j < 90) (hi : i<n)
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

lemma walk_bad {A : Finset ℕ} (h : Target A) (caps : SpanCaps)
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

def Closed (j x : ℕ) := ∀ A, Target A → State A j x → SpanCaps → False

lemma leaf (j x : ℕ) (hj : j ≤ 90) (h : walk (90-j) j (1,x) = true) : Closed j x := by
  intro A a s caps
  have lt : x < B := s.small.trans (by decide)
  have c : Carries A j (1,x) := by
    refine ⟨0,show 0 < 1 by decide,?_⟩
    change State A j (dig x 0)
    rwa [dig_zero,Nat.mod_eq_of_lt lt]
  rw [walk_bad a caps (by omega : j+(90-j)=90) c] at h
  contradiction

lemma branch (j x : ℕ) (hj : j < 90) (l : Closed (j+1) (no x)) (r : Closed (j+1) (yes j x)) :
    Closed j x := by
  intro A h s caps
  by_cases hit : j+1 ∈ A
  · exact r A h (s.yes hj h.free hit ((present h s hj hit).trans_le (need hj).2.2)) caps
  · exact l A h (s.no hit) caps
lemma forced (j x : ℕ) (hx : x.testBit 180 = true) (l : Closed (j+1) (no x)) : Closed j x := by
  intro A h s caps
  have miss : j+1 ∉ A := by
    intro ha
    have := s.safe 0 (by decide) ha
    rw [hx] at this
    contradiction
  exact l A h (s.no miss) caps

lemma start (A : Finset ℕ) : State A 0 0 := by
  have h : part A 0 0 = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    have := (mem_filter.mp hi).2
    omega
  refine ⟨by decide,?_,?_,?_,?_⟩ <;> simp [h,C,field]

lemma cap_from_spans (h1 : Span 1 1)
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

lemma oriented (base : Closed 0 0) (caps : SpanCaps)
    {T : Finset ℕ} (free : no_ap4 T) (hl : 22 ≤ (part T 0 45).card)
    (hr : 19 ≤ (part T 45 90).card) : False := by
  obtain ⟨L,hL⟩ := powersetCard_nonempty.mpr hl
  obtain ⟨R,hR⟩ := powersetCard_nonempty.mpr hr
  obtain ⟨subL,nL⟩ := mem_powersetCard.mp hL
  obtain ⟨subR,nR⟩ := mem_powersetCard.mp hR
  have inL : ∀ i ∈ L, 0 < i ∧ i ≤ 45 := fun i hi => (mem_filter.mp (subL hi)).2
  have inR : ∀ i ∈ R, 45 < i ∧ i ≤ 90 := fun i hi => (mem_filter.mp (subR hi)).2
  apply base (L ∪ R) _ (start _) caps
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

lemma limits {T : Finset ℕ} (inside : T ⊆ Icc 1 90) (hf : no_ap4 T)
    (base : Closed 0 0) (caps : SpanCaps) :
    let a := (T.filter (fun i => i ≤ 45)).card
    let b := (T.filter (fun i => ¬ i ≤ 45)).card
    22 ≤ max a b → min a b ≤ 18 := by
  have aux : ∀ S : Finset ℕ, S ⊆ Icc 1 90 → no_ap4 S →
      22 ≤ (S.filter (fun i => i ≤ 45)).card →
      19 ≤ (S.filter (fun i => ¬ i ≤ 45)).card → False := by
    intro S sub free hleft hright
    have l : S.filter (fun i => i ≤ 45) ⊆ part S 0 45 := by
      intro i hi
      obtain ⟨h,g⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨h,(mem_Icc.mp (sub h)).1,g⟩
    have r : S.filter (fun i => ¬ i ≤ 45) ⊆ part S 45 90 := by
      intro i hi
      obtain ⟨h,g⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨h,by omega,(mem_Icc.mp (sub h)).2⟩
    exact oriented base caps free (hleft.trans (card_le_card l)) (hright.trans (card_le_card r))
  intro a b hx
  by_contra! hmin
  by_cases h : 22 ≤ a
  · exact aux T inside hf h (show 19 ≤ b by omega)
  · obtain ⟨L,R⟩ := rev90_card_filter T inside
    apply aux (rev90 T) (revN_subset inside) (revN_no_ap4 inside hf)
    · rw [L]; exact (show 22 ≤ b by omega)
    · rw [R]; exact (show 19 ≤ a by omega)


set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
lemma root : Closed 0 0x0 :=
  (branch 0 0x0 (by decide)
    (branch 1 0x0 (by decide)
    (branch 2 0x0 (by decide)
    (branch 3 0x0 (by decide)
    (branch 4 0x0 (by decide)
    (leaf 5 0x0 (by decide) (by decide +kernel))
    (branch 5 0x1000000000000000000001000000000002000000000000000000000 (by decide)
    (leaf 6 0x1000000000000000000001000000000002000000000000000000000 (by decide) (by decide +kernel))
    (branch 6 0x2000000000200000000001000000000003000000000000000000000 (by decide)
    (leaf 7 0x2000000000200000000001000000000003000000000000000000000 (by decide) (by decide +kernel))
    (leaf 7 0x3000000001200000000001800000000003800000000000000000000 (by decide) (by decide +kernel)))))
    (branch 4 0x1000000000400000000000000000000004000000000000000000000 (by decide)
    (branch 5 0x1000000000400000000000000000000004000000000000000000000 (by decide)
    (leaf 6 0x1000000000400000000000000000000004000000000000000000000 (by decide) (by decide +kernel))
    (branch 6 0x2000000000600000000000000000000005000000000000000000000 (by decide)
    (leaf 7 0x2000000000600000000000000000000005000000000000000000000 (by decide) (by decide +kernel))
    (branch 7 0x3000000000600000000000800000000005800000000000000000000 (by decide)
    (branch 8 0x3000000000600000000000800000000005800000000000000000000 (by decide)
    (leaf 9 0x3000000000600000000000800000000005800000000000000000000 (by decide) (by decide +kernel))
    (leaf 9 0x4000000000600000000000c00000000005a00000000000000000000 (by decide) (by decide +kernel)))
    (leaf 8 0x4000000003700000000000800000000005c00000000000000000000 (by decide) (by decide +kernel)))))
    (branch 5 0x2000000000400000000001000000000006000000000000000000000 (by decide)
    (branch 6 0x2000000000400000000001000000000006000000000000000000000 (by decide)
    (branch 7 0x2000000000400000000001000000000006000000000000000000000 (by decide)
    (leaf 8 0x2000000000400000000001000000000006000000000000000000000 (by decide) (by decide +kernel))
    (leaf 8 0x3000000000500000000001000000000006400000000000000000000 (by decide) (by decide +kernel)))
    (branch 7 0x3000000000400000000001800000000006800000000000000000000 (by decide)
    (leaf 8 0x3000000000400000000001800000000006800000000000000000000 (by decide) (by decide +kernel))
    (branch 8 0x4000000000500000000001800000000006c00000000000000000000 (by decide)
    (branch 9 0x4000000000500000000001800000000006c00000000000000000000 (by decide)
    (leaf 10 0x4000000000500000000001800000000006c00000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x5000000004580000000001800000000006d00000000000000000000 (by decide) (by decide +kernel)))
    (leaf 9 0x5000000003500000000001c00000000006e00000000000000000000 (by decide) (by decide +kernel)))))
    (forced 6 0x3000000001600000000001000000000007000000000000000000000 (by decide)
    (branch 7 0x3000000000600000000001000000000007000000000000000000000 (by decide)
    (branch 8 0x3000000000600000000001000000000007000000000000000000000 (by decide)
    (leaf 9 0x3000000000600000000001000000000007000000000000000000000 (by decide) (by decide +kernel))
    (leaf 9 0x4000000000600000000001400000000007200000000000000000000 (by decide) (by decide +kernel)))
    (branch 8 0x4000000002700000000001000000000007400000000000000000000 (by decide)
    (leaf 9 0x4000000001700000000001000000000007400000000000000000000 (by decide) (by decide +kernel))
    (forced 9 0x5000000001700000000001400000000007600000000000000000000 (by decide)
    (branch 10 0x5000000000700000000001400000000007600000000000000000000 (by decide)
    (leaf 11 0x5000000000700000000001400000000007600000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x6000000004700000000001600000000007680000000000000000000 (by decide) (by decide +kernel))))))))))
    (branch 3 0x1000000000000000000002000000000008000000000000000000000 (by decide)
    (branch 4 0x1000000000000000000002000000000008000000000000000000000 (by decide)
    (branch 5 0x1000000000000000000002000000000008000000000000000000000 (by decide)
    (branch 6 0x1000000000000000000002000000000008000000000000000000000 (by decide)
    (leaf 7 0x1000000000000000000002000000000008000000000000000000000 (by decide) (by decide +kernel))
    (leaf 7 0x2000000000000000000002800000000008800000000000000000000 (by decide) (by decide +kernel)))
    (branch 6 0x2000000000200000000002000000000009000000000000000000000 (by decide)
    (leaf 7 0x2000000000200000000002000000000009000000000000000000000 (by decide) (by decide +kernel))
    (branch 7 0x3000000000200000000002800000000009800000000000000000000 (by decide)
    (leaf 8 0x3000000000200000000002800000000009800000000000000000000 (by decide) (by decide +kernel))
    (leaf 8 0x4000000001300000000002800000000009c00000000000000000000 (by decide) (by decide +kernel)))))
    (branch 5 0x200000000000000000000300000000000a000000000000000000000 (by decide)
    (branch 6 0x200000000000000000000300000000000a000000000000000000000 (by decide)
    (branch 7 0x200000000000000000000300000000000a000000000000000000000 (by decide)
    (leaf 8 0x200000000000000000000300000000000a000000000000000000000 (by decide) (by decide +kernel))
    (leaf 8 0x300000000010000000000300000000000a400000000000000000000 (by decide) (by decide +kernel)))
    (branch 7 0x300000000200000000000380000000000a800000000000000000000 (by decide)
    (leaf 8 0x300000000100000000000380000000000a800000000000000000000 (by decide) (by decide +kernel))
    (forced 8 0x400000000110000000000380000000000ac00000000000000000000 (by decide)
    (branch 9 0x400000000010000000000380000000000ac00000000000000000000 (by decide)
    (leaf 10 0x400000000010000000000380000000000ac00000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x500000000018000000000380000000000ad00000000000000000000 (by decide) (by decide +kernel))))))
    (branch 6 0x300000000020000000000300000000000b000000000000000000000 (by decide)
    (branch 7 0x300000000020000000000300000000000b000000000000000000000 (by decide)
    (branch 8 0x300000000020000000000300000000000b000000000000000000000 (by decide)
    (leaf 9 0x300000000020000000000300000000000b000000000000000000000 (by decide) (by decide +kernel))
    (leaf 9 0x400000000420000000000340000000000b200000000000000000000 (by decide) (by decide +kernel)))
    (branch 8 0x400000000030000000000300000000000b400000000000000000000 (by decide)
    (branch 9 0x400000000030000000000300000000000b400000000000000000000 (by decide)
    (leaf 10 0x400000000030000000000300000000000b400000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x500000000238000000000300000000000b500000000000000000000 (by decide) (by decide +kernel)))
    (branch 9 0x500000000430000000000340000000000b600000000000000000000 (by decide)
    (leaf 10 0x500000000230000000000340000000000b600000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x600000000338000000000340000000000b700000000000000000000 (by decide) (by decide +kernel)))))
    (forced 7 0x400000000320000000000380000000000b800000000000000000000 (by decide)
    (forced 8 0x400000000120000000000380000000000b800000000000000000000 (by decide)
    (branch 9 0x400000000020000000000380000000000b800000000000000000000 (by decide)
    (leaf 10 0x400000000020000000000380000000000b800000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x500000000028000000000380000000000b900000000000000000000 (by decide)
    (leaf 11 0x500000000028000000000380000000000b900000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x6000000008280000000003a0000000000b980000000000000000000 (by decide) (by decide +kernel)))))))))
    (branch 4 0x200000000040000000000200000000000c000000000000000000000 (by decide)
    (branch 5 0x200000000040000000000200000000000c000000000000000000000 (by decide)
    (branch 6 0x200000000040000000000200000000000c000000000000000000000 (by decide)
    (branch 7 0x200000000040000000000200000000000c000000000000000000000 (by decide)
    (leaf 8 0x200000000040000000000200000000000c000000000000000000000 (by decide) (by decide +kernel))
    (leaf 8 0x300000000050000000000200000000000c400000000000000000000 (by decide) (by decide +kernel)))
    (branch 7 0x300000000040000000000280000000000c800000000000000000000 (by decide)
    (branch 8 0x300000000040000000000280000000000c800000000000000000000 (by decide)
    (leaf 9 0x300000000040000000000280000000000c800000000000000000000 (by decide) (by decide +kernel))
    (leaf 9 0x4000000000400000000002c0000000000ca00000000000000000000 (by decide) (by decide +kernel)))
    (branch 8 0x400000000050000000000280000000000cc00000000000000000000 (by decide)
    (leaf 9 0x400000000050000000000280000000000cc00000000000000000000 (by decide) (by decide +kernel))
    (forced 9 0x5000000001500000000002c0000000000ce00000000000000000000 (by decide)
    (branch 10 0x5000000000500000000002c0000000000ce00000000000000000000 (by decide)
    (leaf 11 0x5000000000500000000002c0000000000ce00000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x600000000a500000000002e0000000000ce80000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 6 0x300000000060000000000200000000000d000000000000000000000 (by decide)
    (branch 7 0x300000000060000000000200000000000d000000000000000000000 (by decide)
    (branch 8 0x300000000060000000000200000000000d000000000000000000000 (by decide)
    (leaf 9 0x300000000060000000000200000000000d000000000000000000000 (by decide) (by decide +kernel))
    (leaf 9 0x400000000460000000000240000000000d200000000000000000000 (by decide) (by decide +kernel)))
    (branch 8 0x400000000270000000000200000000000d400000000000000000000 (by decide)
    (leaf 9 0x400000000170000000000200000000000d400000000000000000000 (by decide) (by decide +kernel))
    (leaf 9 0x500000000570000000000240000000000d600000000000000000000 (by decide) (by decide +kernel))))
    (branch 7 0x400000000060000000000280000000000d800000000000000000000 (by decide)
    (branch 8 0x400000000060000000000280000000000d800000000000000000000 (by decide)
    (branch 9 0x400000000060000000000280000000000d800000000000000000000 (by decide)
    (leaf 10 0x400000000060000000000280000000000d800000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x500000000468000000000280000000000d900000000000000000000 (by decide) (by decide +kernel)))
    (branch 9 0x5000000004600000000002c0000000000da00000000000000000000 (by decide)
    (leaf 10 0x5000000002600000000002c0000000000da00000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x6000000006680000000002c0000000000db00000000000000000000 (by decide)
    (leaf 11 0x6000000003680000000002c0000000000db00000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x700000000b680000000002e0000000000db80000000000000000000 (by decide) (by decide +kernel)))))
    (forced 8 0x500000000370000000000280000000000dc00000000000000000000 (by decide)
    (forced 9 0x500000000170000000000280000000000dc00000000000000000000 (by decide)
    (branch 10 0x500000000070000000000280000000000dc00000000000000000000 (by decide)
    (branch 11 0x500000000070000000000280000000000dc00000000000000000000 (by decide)
    (leaf 12 0x500000000070000000000280000000000dc00000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x600000000874000000000280000000000dc40000000000000000000 (by decide) (by decide +kernel)))
    (branch 11 0x6000000008700000000002a0000000000dc80000000000000000000 (by decide)
    (leaf 12 0x6000000004700000000002a0000000000dc80000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x700000000c740000000002a0000000000dcc0000000000000000000 (by decide) (by decide +kernel)))))))))
    (forced 5 0x300000000140000000000300000000000e000000000000000000000 (by decide)
    (branch 6 0x300000000040000000000300000000000e000000000000000000000 (by decide)
    (branch 7 0x300000000040000000000300000000000e000000000000000000000 (by decide)
    (branch 8 0x300000000040000000000300000000000e000000000000000000000 (by decide)
    (leaf 9 0x300000000040000000000300000000000e000000000000000000000 (by decide) (by decide +kernel))
    (branch 9 0x400000000040000000000340000000000e200000000000000000000 (by decide)
    (leaf 10 0x400000000040000000000340000000000e200000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x500000000048000000000340000000000e300000000000000000000 (by decide)
    (leaf 11 0x500000000048000000000340000000000e300000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x600000000148000000000360000000000e380000000000000000000 (by decide) (by decide +kernel)))))
    (branch 8 0x400000000050000000000300000000000e400000000000000000000 (by decide)
    (branch 9 0x400000000050000000000300000000000e400000000000000000000 (by decide)
    (leaf 10 0x400000000050000000000300000000000e400000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x500000000058000000000300000000000e500000000000000000000 (by decide) (by decide +kernel)))
    (branch 9 0x500000000050000000000340000000000e600000000000000000000 (by decide)
    (branch 10 0x500000000050000000000340000000000e600000000000000000000 (by decide)
    (leaf 11 0x500000000050000000000340000000000e600000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x600000000450000000000360000000000e680000000000000000000 (by decide) (by decide +kernel)))
    (forced 10 0x600000000158000000000340000000000e700000000000000000000 (by decide)
    (branch 11 0x600000000058000000000340000000000e700000000000000000000 (by decide)
    (leaf 12 0x600000000058000000000340000000000e700000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x700000000a5c000000000340000000000e740000000000000000000 (by decide)
    (leaf 13 0x70000000055c000000000340000000000e740000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x800000001d5c000000000350000000000e760000000000000000000 (by decide) (by decide +kernel))))))))
    (branch 7 0x400000000240000000000380000000000e800000000000000000000 (by decide)
    (forced 8 0x400000000140000000000380000000000e800000000000000000000 (by decide)
    (branch 9 0x400000000040000000000380000000000e800000000000000000000 (by decide)
    (leaf 10 0x400000000040000000000380000000000e800000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x500000000448000000000380000000000e900000000000000000000 (by decide)
    (leaf 11 0x500000000248000000000380000000000e900000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x600000000a480000000003a0000000000e980000000000000000000 (by decide) (by decide +kernel)))))
    (forced 8 0x500000000150000000000380000000000ec00000000000000000000 (by decide)
    (branch 9 0x500000000050000000000380000000000ec00000000000000000000 (by decide)
    (branch 10 0x500000000050000000000380000000000ec00000000000000000000 (by decide)
    (branch 11 0x500000000050000000000380000000000ec00000000000000000000 (by decide)
    (leaf 12 0x500000000050000000000380000000000ec00000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x600000000854000000000380000000000ec40000000000000000000 (by decide) (by decide +kernel)))
    (leaf 11 0x600000000c500000000003a0000000000ec80000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x600000000458000000000380000000000ed00000000000000000000 (by decide)
    (branch 11 0x600000000258000000000380000000000ed00000000000000000000 (by decide)
    (forced 12 0x600000000158000000000380000000000ed00000000000000000000 (by decide)
    (branch 13 0x600000000058000000000380000000000ed00000000000000000000 (by decide)
    (leaf 14 0x600000000058000000000380000000000ed00000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x70000000005a000000000380000000000ed10000000000000000000 (by decide) (by decide +kernel))))
    (leaf 12 0x700000000b5c000000000380000000000ed40000000000000000000 (by decide) (by decide +kernel)))
    (branch 11 0x700000000e580000000003a0000000000ed80000000000000000000 (by decide)
    (leaf 12 0x7000000007580000000003a0000000000ed80000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x800000000f5c0000000003a0000000000edc0000000000000000000 (by decide) (by decide +kernel))))))))))))
    (branch 2 0x1000000000800000000000000000000010000000000000000000000 (by decide)
    (branch 3 0x1000000000800000000000000000000010000000000000000000000 (by decide)
    (branch 4 0x1000000000800000000000000000000010000000000000000000000 (by decide)
    (branch 5 0x1000000000800000000000000000000010000000000000000000000 (by decide)
    (branch 6 0x1000000000800000000000000000000010000000000000000000000 (by decide)
    (leaf 7 0x1000000000800000000000000000000010000000000000000000000 (by decide) (by decide +kernel))
    (leaf 7 0x2000000000800000000000800000000010800000000000000000000 (by decide) (by decide +kernel)))
    (branch 6 0x2000000000a00000000000000000000011000000000000000000000 (by decide)
    (branch 7 0x2000000000a00000000000000000000011000000000000000000000 (by decide)
    (leaf 8 0x2000000000a00000000000000000000011000000000000000000000 (by decide) (by decide +kernel))
    (leaf 8 0x3000000000b00000000000000000000011400000000000000000000 (by decide) (by decide +kernel)))
    (branch 7 0x3000000000a00000000000800000000011800000000000000000000 (by decide)
    (leaf 8 0x3000000000a00000000000800000000011800000000000000000000 (by decide) (by decide +kernel))
    (forced 8 0x4000000001b00000000000800000000011c00000000000000000000 (by decide)
    (branch 9 0x4000000000b00000000000800000000011c00000000000000000000 (by decide)
    (leaf 10 0x4000000000b00000000000800000000011c00000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x500000000ab80000000000800000000011d00000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 5 0x2000000000800000000001000000000012000000000000000000000 (by decide)
    (branch 6 0x2000000000800000000001000000000012000000000000000000000 (by decide)
    (branch 7 0x2000000000800000000001000000000012000000000000000000000 (by decide)
    (leaf 8 0x2000000000800000000001000000000012000000000000000000000 (by decide) (by decide +kernel))
    (leaf 8 0x3000000004900000000001000000000012400000000000000000000 (by decide) (by decide +kernel)))
    (branch 7 0x3000000000800000000001800000000012800000000000000000000 (by decide)
    (branch 8 0x3000000000800000000001800000000012800000000000000000000 (by decide)
    (leaf 9 0x3000000000800000000001800000000012800000000000000000000 (by decide) (by decide +kernel))
    (leaf 9 0x4000000002800000000001c00000000012a00000000000000000000 (by decide) (by decide +kernel)))
    (branch 8 0x4000000004900000000001800000000012c00000000000000000000 (by decide)
    (leaf 9 0x4000000002900000000001800000000012c00000000000000000000 (by decide) (by decide +kernel))
    (leaf 9 0x5000000003900000000001c00000000012e00000000000000000000 (by decide) (by decide +kernel)))))
    (branch 6 0x3000000000a00000000001000000000013000000000000000000000 (by decide)
    (branch 7 0x3000000000a00000000001000000000013000000000000000000000 (by decide)
    (branch 8 0x3000000000a00000000001000000000013000000000000000000000 (by decide)
    (leaf 9 0x3000000000a00000000001000000000013000000000000000000000 (by decide) (by decide +kernel))
    (leaf 9 0x4000000000a00000000001400000000013200000000000000000000 (by decide) (by decide +kernel)))
    (branch 8 0x4000000004b00000000001000000000013400000000000000000000 (by decide)
    (leaf 9 0x4000000002b00000000001000000000013400000000000000000000 (by decide) (by decide +kernel))
    (branch 9 0x5000000002b00000000001400000000013600000000000000000000 (by decide)
    (leaf 10 0x5000000001b00000000001400000000013600000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x600000000bb80000000001400000000013700000000000000000000 (by decide) (by decide +kernel)))))
    (forced 7 0x4000000001a00000000001800000000013800000000000000000000 (by decide)
    (branch 8 0x4000000000a00000000001800000000013800000000000000000000 (by decide)
    (branch 9 0x4000000000a00000000001800000000013800000000000000000000 (by decide)
    (leaf 10 0x4000000000a00000000001800000000013800000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x5000000008a80000000001800000000013900000000000000000000 (by decide) (by decide +kernel)))
    (branch 9 0x5000000002a00000000001c00000000013a00000000000000000000 (by decide)
    (leaf 10 0x5000000001a00000000001c00000000013a00000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x6000000009a80000000001c00000000013b00000000000000000000 (by decide) (by decide +kernel))))))))
    (branch 4 0x2000000000c00000000000000000000014000000000000000000000 (by decide)
    (branch 5 0x2000000000c00000000000000000000014000000000000000000000 (by decide)
    (branch 6 0x2000000000c00000000000000000000014000000000000000000000 (by decide)
    (branch 7 0x2000000000c00000000000000000000014000000000000000000000 (by decide)
    (leaf 8 0x2000000000c00000000000000000000014000000000000000000000 (by decide) (by decide +kernel))
    (branch 8 0x3000000000d00000000000000000000014400000000000000000000 (by decide)
    (leaf 9 0x3000000000d00000000000000000000014400000000000000000000 (by decide) (by decide +kernel))
    (leaf 9 0x4000000000d00000000000400000000014600000000000000000000 (by decide) (by decide +kernel))))
    (branch 7 0x3000000000c00000000000800000000014800000000000000000000 (by decide)
    (branch 8 0x3000000000c00000000000800000000014800000000000000000000 (by decide)
    (leaf 9 0x3000000000c00000000000800000000014800000000000000000000 (by decide) (by decide +kernel))
    (leaf 9 0x4000000000c00000000000c00000000014a00000000000000000000 (by decide) (by decide +kernel)))
    (branch 8 0x4000000000d00000000000800000000014c00000000000000000000 (by decide)
    (branch 9 0x4000000000d00000000000800000000014c00000000000000000000 (by decide)
    (leaf 10 0x4000000000d00000000000800000000014c00000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x5000000004d80000000000800000000014d00000000000000000000 (by decide) (by decide +kernel)))
    (forced 9 0x5000000001d00000000000c00000000014e00000000000000000000 (by decide)
    (branch 10 0x5000000000d00000000000c00000000014e00000000000000000000 (by decide)
    (leaf 11 0x5000000000d00000000000c00000000014e00000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x6000000002d00000000000e00000000014e80000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 6 0x3000000002e00000000000000000000015000000000000000000000 (by decide)
    (forced 7 0x3000000001e00000000000000000000015000000000000000000000 (by decide)
    (branch 8 0x3000000000e00000000000000000000015000000000000000000000 (by decide)
    (leaf 9 0x3000000000e00000000000000000000015000000000000000000000 (by decide) (by decide +kernel))
    (leaf 9 0x4000000000e00000000000400000000015200000000000000000000 (by decide) (by decide +kernel))))
    (forced 7 0x4000000001e00000000000800000000015800000000000000000000 (by decide)
    (branch 8 0x4000000000e00000000000800000000015800000000000000000000 (by decide)
    (branch 9 0x4000000000e00000000000800000000015800000000000000000000 (by decide)
    (leaf 10 0x4000000000e00000000000800000000015800000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x500000000ce80000000000800000000015900000000000000000000 (by decide) (by decide +kernel)))
    (branch 9 0x5000000000e00000000000c00000000015a00000000000000000000 (by decide)
    (branch 10 0x5000000000e00000000000c00000000015a00000000000000000000 (by decide)
    (leaf 11 0x5000000000e00000000000c00000000015a00000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x6000000002e00000000000e00000000015a80000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x600000000ce80000000000c00000000015b00000000000000000000 (by decide)
    (leaf 11 0x6000000006e80000000000c00000000015b00000000000000000000 (by decide) (by decide +kernel))
    (forced 11 0x7000000007e80000000000e00000000015b80000000000000000000 (by decide)
    (forced 12 0x7000000003e80000000000e00000000015b80000000000000000000 (by decide)
    (forced 13 0x7000000001e80000000000e00000000015b80000000000000000000 (by decide)
    (branch 14 0x7000000000e80000000000e00000000015b80000000000000000000 (by decide)
    (leaf 15 0x7000000000e80000000000e00000000015b80000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x8000000008e80000000000e80000000015b88000000000000000000 (by decide) (by decide +kernel))))))))))))
    (branch 5 0x3000000000c00000000001000000000016000000000000000000000 (by decide)
    (branch 6 0x3000000000c00000000001000000000016000000000000000000000 (by decide)
    (branch 7 0x3000000000c00000000001000000000016000000000000000000000 (by decide)
    (branch 8 0x3000000000c00000000001000000000016000000000000000000000 (by decide)
    (leaf 9 0x3000000000c00000000001000000000016000000000000000000000 (by decide) (by decide +kernel))
    (branch 9 0x4000000000c00000000001400000000016200000000000000000000 (by decide)
    (leaf 10 0x4000000000c00000000001400000000016200000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x5000000000c80000000001400000000016300000000000000000000 (by decide) (by decide +kernel))))
    (branch 8 0x4000000004d00000000001000000000016400000000000000000000 (by decide)
    (leaf 9 0x4000000002d00000000001000000000016400000000000000000000 (by decide) (by decide +kernel))
    (branch 9 0x5000000002d00000000001400000000016600000000000000000000 (by decide)
    (leaf 10 0x5000000001d00000000001400000000016600000000000000000000 (by decide) (by decide +kernel))
    (forced 10 0x6000000001d80000000001400000000016700000000000000000000 (by decide)
    (branch 11 0x6000000000d80000000001400000000016700000000000000000000 (by decide)
    (leaf 12 0x6000000000d80000000001400000000016700000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x700000000adc0000000001400000000016740000000000000000000 (by decide)
    (leaf 13 0x7000000005dc0000000001400000000016740000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x800000000ddc0000000001500000000016760000000000000000000 (by decide) (by decide +kernel))))))))
    (branch 7 0x4000000000c00000000001800000000016800000000000000000000 (by decide)
    (branch 8 0x4000000000c00000000001800000000016800000000000000000000 (by decide)
    (branch 9 0x4000000000c00000000001800000000016800000000000000000000 (by decide)
    (branch 10 0x4000000000c00000000001800000000016800000000000000000000 (by decide)
    (leaf 11 0x4000000000c00000000001800000000016800000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000000c00000000001a00000000016880000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x5000000004c80000000001800000000016900000000000000000000 (by decide)
    (leaf 11 0x5000000002c80000000001800000000016900000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x6000000002c80000000001a00000000016980000000000000000000 (by decide) (by decide +kernel))))
    (branch 9 0x5000000002c00000000001c00000000016a00000000000000000000 (by decide)
    (leaf 10 0x5000000001c00000000001c00000000016a00000000000000000000 (by decide) (by decide +kernel))
    (forced 10 0x6000000005c80000000001c00000000016b00000000000000000000 (by decide)
    (branch 11 0x6000000002c80000000001c00000000016b00000000000000000000 (by decide)
    (leaf 12 0x6000000001c80000000001c00000000016b00000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x7000000011cc0000000001c00000000016b40000000000000000000 (by decide) (by decide +kernel))))))
    (branch 8 0x5000000004d00000000001800000000016c00000000000000000000 (by decide)
    (branch 9 0x5000000002d00000000001800000000016c00000000000000000000 (by decide)
    (leaf 10 0x5000000001d00000000001800000000016c00000000000000000000 (by decide) (by decide +kernel))
    (forced 10 0x6000000005d80000000001800000000016d00000000000000000000 (by decide)
    (branch 11 0x6000000002d80000000001800000000016d00000000000000000000 (by decide)
    (forced 12 0x6000000001d80000000001800000000016d00000000000000000000 (by decide)
    (branch 13 0x6000000000d80000000001800000000016d00000000000000000000 (by decide)
    (leaf 14 0x6000000000d80000000001800000000016d00000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x7000000020da0000000001800000000016d10000000000000000000 (by decide) (by decide +kernel))))
    (leaf 12 0x700000001bdc0000000001800000000016d40000000000000000000 (by decide) (by decide +kernel)))))
    (forced 9 0x6000000003d00000000001c00000000016e00000000000000000000 (by decide)
    (forced 10 0x6000000001d00000000001c00000000016e00000000000000000000 (by decide)
    (branch 11 0x6000000000d00000000001c00000000016e00000000000000000000 (by decide)
    (branch 12 0x6000000000d00000000001c00000000016e00000000000000000000 (by decide)
    (leaf 13 0x6000000000d00000000001c00000000016e00000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000008d00000000001d00000000016e20000000000000000000 (by decide) (by decide +kernel)))
    (branch 12 0x7000000018d40000000001c00000000016e40000000000000000000 (by decide)
    (leaf 13 0x700000000cd40000000001c00000000016e40000000000000000000 (by decide) (by decide +kernel))
    (branch 13 0x800000000cd40000000001d00000000016e60000000000000000000 (by decide)
    (leaf 14 0x8000000006d40000000001d00000000016e60000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x9000000037d60000000001d00000000016e70000000000000000000 (by decide) (by decide +kernel))))))))))
    (forced 6 0x4000000003e00000000001000000000017000000000000000000000 (by decide)
    (forced 7 0x4000000001e00000000001000000000017000000000000000000000 (by decide)
    (branch 8 0x4000000000e00000000001000000000017000000000000000000000 (by decide)
    (branch 9 0x4000000000e00000000001000000000017000000000000000000000 (by decide)
    (branch 10 0x4000000000e00000000001000000000017000000000000000000000 (by decide)
    (leaf 11 0x4000000000e00000000001000000000017000000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000000e00000000001200000000017080000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x5000000008e80000000001000000000017100000000000000000000 (by decide)
    (leaf 11 0x5000000004e80000000001000000000017100000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x6000000004e80000000001200000000017180000000000000000000 (by decide) (by decide +kernel))))
    (branch 9 0x5000000000e00000000001400000000017200000000000000000000 (by decide)
    (branch 10 0x5000000000e00000000001400000000017200000000000000000000 (by decide)
    (leaf 11 0x5000000000e00000000001400000000017200000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x6000000000e00000000001600000000017280000000000000000000 (by decide)
    (leaf 12 0x6000000000e00000000001600000000017280000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x7000000004e400000000016000000000172c0000000000000000000 (by decide) (by decide +kernel))))
    (branch 10 0x6000000008e80000000001400000000017300000000000000000000 (by decide)
    (branch 11 0x6000000004e80000000001400000000017300000000000000000000 (by decide)
    (leaf 12 0x6000000002e80000000001400000000017300000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x7000000006ec0000000001400000000017340000000000000000000 (by decide) (by decide +kernel)))
    (forced 11 0x7000000005e80000000001600000000017380000000000000000000 (by decide)
    (branch 12 0x7000000002e80000000001600000000017380000000000000000000 (by decide)
    (leaf 13 0x7000000001e80000000001600000000017380000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x800000000be800000000017000000000173a0000000000000000000 (by decide) (by decide +kernel))))))))))))
    (branch 3 0x2000000000800000000002000000000018000000000000000000000 (by decide)
    (branch 4 0x2000000000800000000002000000000018000000000000000000000 (by decide)
    (branch 5 0x2000000000800000000002000000000018000000000000000000000 (by decide)
    (branch 6 0x2000000000800000000002000000000018000000000000000000000 (by decide)
    (branch 7 0x2000000000800000000002000000000018000000000000000000000 (by decide)
    (leaf 8 0x2000000000800000000002000000000018000000000000000000000 (by decide) (by decide +kernel))
    (branch 8 0x3000000000900000000002000000000018400000000000000000000 (by decide)
    (leaf 9 0x3000000000900000000002000000000018400000000000000000000 (by decide) (by decide +kernel))
    (leaf 9 0x4000000000900000000002400000000018600000000000000000000 (by decide) (by decide +kernel))))
    (branch 7 0x3000000000800000000002800000000018800000000000000000000 (by decide)
    (branch 8 0x3000000000800000000002800000000018800000000000000000000 (by decide)
    (leaf 9 0x3000000000800000000002800000000018800000000000000000000 (by decide) (by decide +kernel))
    (leaf 9 0x4000000000800000000002c00000000018a00000000000000000000 (by decide) (by decide +kernel)))
    (branch 8 0x4000000000900000000002800000000018c00000000000000000000 (by decide)
    (branch 9 0x4000000000900000000002800000000018c00000000000000000000 (by decide)
    (leaf 10 0x4000000000900000000002800000000018c00000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x5000000000980000000002800000000018d00000000000000000000 (by decide) (by decide +kernel)))
    (forced 9 0x5000000001900000000002c00000000018e00000000000000000000 (by decide)
    (branch 10 0x5000000000900000000002c00000000018e00000000000000000000 (by decide)
    (leaf 11 0x5000000000900000000002c00000000018e00000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x600000000a900000000002e00000000018e80000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 6 0x3000000000a00000000002000000000019000000000000000000000 (by decide)
    (branch 7 0x3000000000a00000000002000000000019000000000000000000000 (by decide)
    (branch 8 0x3000000000a00000000002000000000019000000000000000000000 (by decide)
    (leaf 9 0x3000000000a00000000002000000000019000000000000000000000 (by decide) (by decide +kernel))
    (leaf 9 0x4000000004a00000000002400000000019200000000000000000000 (by decide) (by decide +kernel)))
    (branch 8 0x4000000000b00000000002000000000019400000000000000000000 (by decide)
    (branch 9 0x4000000000b00000000002000000000019400000000000000000000 (by decide)
    (leaf 10 0x4000000000b00000000002000000000019400000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x500000000ab80000000002000000000019500000000000000000000 (by decide) (by decide +kernel)))
    (branch 9 0x5000000004b00000000002400000000019600000000000000000000 (by decide)
    (leaf 10 0x5000000002b00000000002400000000019600000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x600000000bb80000000002400000000019700000000000000000000 (by decide) (by decide +kernel)))))
    (branch 7 0x4000000000a00000000002800000000019800000000000000000000 (by decide)
    (branch 8 0x4000000000a00000000002800000000019800000000000000000000 (by decide)
    (branch 9 0x4000000000a00000000002800000000019800000000000000000000 (by decide)
    (leaf 10 0x4000000000a00000000002800000000019800000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x5000000008a80000000002800000000019900000000000000000000 (by decide) (by decide +kernel)))
    (branch 9 0x5000000004a00000000002c00000000019a00000000000000000000 (by decide)
    (leaf 10 0x5000000002a00000000002c00000000019a00000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x600000000aa80000000002c00000000019b00000000000000000000 (by decide) (by decide +kernel))))
    (forced 8 0x5000000001b00000000002800000000019c00000000000000000000 (by decide)
    (branch 9 0x5000000000b00000000002800000000019c00000000000000000000 (by decide)
    (branch 10 0x5000000000b00000000002800000000019c00000000000000000000 (by decide)
    (branch 11 0x5000000000b00000000002800000000019c00000000000000000000 (by decide)
    (leaf 12 0x5000000000b00000000002800000000019c00000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x6000000010b40000000002800000000019c40000000000000000000 (by decide) (by decide +kernel)))
    (branch 11 0x6000000008b00000000002a00000000019c80000000000000000000 (by decide)
    (leaf 12 0x6000000004b00000000002a00000000019c80000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x7000000014b40000000002a00000000019cc0000000000000000000 (by decide) (by decide +kernel))))
    (branch 10 0x600000000ab80000000002800000000019d00000000000000000000 (by decide)
    (leaf 11 0x6000000005b80000000002800000000019d00000000000000000000 (by decide) (by decide +kernel))
    (forced 11 0x700000000db80000000002a00000000019d80000000000000000000 (by decide)
    (branch 12 0x7000000006b80000000002a00000000019d80000000000000000000 (by decide)
    (leaf 13 0x7000000003b80000000002a00000000019d80000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x8000000017b80000000002b00000000019da0000000000000000000 (by decide) (by decide +kernel))))))))))
    (branch 5 0x300000000080000000000300000000001a000000000000000000000 (by decide)
    (branch 6 0x300000000080000000000300000000001a000000000000000000000 (by decide)
    (branch 7 0x300000000080000000000300000000001a000000000000000000000 (by decide)
    (branch 8 0x300000000080000000000300000000001a000000000000000000000 (by decide)
    (leaf 9 0x300000000080000000000300000000001a000000000000000000000 (by decide) (by decide +kernel))
    (branch 9 0x400000000080000000000340000000001a200000000000000000000 (by decide)
    (leaf 10 0x400000000080000000000340000000001a200000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x500000000088000000000340000000001a300000000000000000000 (by decide)
    (leaf 11 0x500000000088000000000340000000001a300000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x600000000188000000000360000000001a380000000000000000000 (by decide) (by decide +kernel)))))
    (branch 8 0x400000000490000000000300000000001a400000000000000000000 (by decide)
    (leaf 9 0x400000000290000000000300000000001a400000000000000000000 (by decide) (by decide +kernel))
    (branch 9 0x500000000290000000000340000000001a600000000000000000000 (by decide)
    (leaf 10 0x500000000190000000000340000000001a600000000000000000000 (by decide) (by decide +kernel))
    (forced 10 0x600000000198000000000340000000001a700000000000000000000 (by decide)
    (branch 11 0x600000000098000000000340000000001a700000000000000000000 (by decide)
    (leaf 12 0x600000000098000000000340000000001a700000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x70000000029c000000000340000000001a740000000000000000000 (by decide)
    (leaf 13 0x70000000019c000000000340000000001a740000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x80000000199c000000000350000000001a760000000000000000000 (by decide) (by decide +kernel))))))))
    (branch 7 0x400000000280000000000380000000001a800000000000000000000 (by decide)
    (forced 8 0x400000000180000000000380000000001a800000000000000000000 (by decide)
    (branch 9 0x400000000080000000000380000000001a800000000000000000000 (by decide)
    (leaf 10 0x400000000080000000000380000000001a800000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x500000000088000000000380000000001a900000000000000000000 (by decide)
    (leaf 11 0x500000000088000000000380000000001a900000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x6000000008880000000003a0000000001a980000000000000000000 (by decide) (by decide +kernel)))))
    (forced 8 0x500000000590000000000380000000001ac00000000000000000000 (by decide)
    (branch 9 0x500000000290000000000380000000001ac00000000000000000000 (by decide)
    (forced 10 0x500000000190000000000380000000001ac00000000000000000000 (by decide)
    (branch 11 0x500000000090000000000380000000001ac00000000000000000000 (by decide)
    (leaf 12 0x500000000090000000000380000000001ac00000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x600000001094000000000380000000001ac40000000000000000000 (by decide) (by decide +kernel))))
    (forced 10 0x600000000198000000000380000000001ad00000000000000000000 (by decide)
    (branch 11 0x600000000098000000000380000000001ad00000000000000000000 (by decide)
    (branch 12 0x600000000098000000000380000000001ad00000000000000000000 (by decide)
    (branch 13 0x600000000098000000000380000000001ad00000000000000000000 (by decide)
    (leaf 14 0x600000000098000000000380000000001ad00000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x70000000209a000000000380000000001ad10000000000000000000 (by decide) (by decide +kernel)))
    (leaf 13 0x700000001498000000000390000000001ad20000000000000000000 (by decide) (by decide +kernel)))
    (branch 12 0x70000000129c000000000380000000001ad40000000000000000000 (by decide)
    (leaf 13 0x70000000099c000000000380000000001ad40000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x800000001d9c000000000390000000001ad60000000000000000000 (by decide) (by decide +kernel)))))))))
    (branch 6 0x4000000000a0000000000300000000001b000000000000000000000 (by decide)
    (branch 7 0x4000000000a0000000000300000000001b000000000000000000000 (by decide)
    (branch 8 0x4000000000a0000000000300000000001b000000000000000000000 (by decide)
    (branch 9 0x4000000000a0000000000300000000001b000000000000000000000 (by decide)
    (branch 10 0x4000000000a0000000000300000000001b000000000000000000000 (by decide)
    (leaf 11 0x4000000000a0000000000300000000001b000000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000000a0000000000320000000001b080000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x5000000008a8000000000300000000001b100000000000000000000 (by decide)
    (leaf 11 0x5000000004a8000000000300000000001b100000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x6000000004a8000000000320000000001b180000000000000000000 (by decide) (by decide +kernel))))
    (branch 9 0x5000000004a0000000000340000000001b200000000000000000000 (by decide)
    (branch 10 0x5000000002a0000000000340000000001b200000000000000000000 (by decide)
    (leaf 11 0x5000000001a0000000000340000000001b200000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x6000000001a0000000000360000000001b280000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x600000000aa8000000000340000000001b300000000000000000000 (by decide)
    (leaf 11 0x6000000005a8000000000340000000001b300000000000000000000 (by decide) (by decide +kernel))
    (forced 11 0x7000000005a8000000000360000000001b380000000000000000000 (by decide)
    (branch 12 0x7000000002a8000000000360000000001b380000000000000000000 (by decide)
    (leaf 13 0x7000000001a8000000000360000000001b380000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x800000000ba8000000000370000000001b3a0000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 8 0x5000000004b0000000000300000000001b400000000000000000000 (by decide)
    (branch 9 0x5000000002b0000000000300000000001b400000000000000000000 (by decide)
    (forced 10 0x5000000001b0000000000300000000001b400000000000000000000 (by decide)
    (branch 11 0x5000000000b0000000000300000000001b400000000000000000000 (by decide)
    (leaf 12 0x5000000000b0000000000300000000001b400000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x6000000000b4000000000300000000001b440000000000000000000 (by decide)
    (leaf 13 0x6000000000b4000000000300000000001b440000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000010b4000000000310000000001b460000000000000000000 (by decide) (by decide +kernel)))))
    (leaf 10 0x600000000bb8000000000300000000001b500000000000000000000 (by decide) (by decide +kernel)))
    (branch 9 0x6000000006b0000000000340000000001b600000000000000000000 (by decide)
    (forced 10 0x6000000003b0000000000340000000001b600000000000000000000 (by decide)
    (forced 11 0x6000000001b0000000000340000000001b600000000000000000000 (by decide)
    (branch 12 0x6000000000b0000000000340000000001b600000000000000000000 (by decide)
    (leaf 13 0x6000000000b0000000000340000000001b600000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000018b0000000000350000000001b620000000000000000000 (by decide) (by decide +kernel)))))
    (forced 10 0x700000000bb8000000000340000000001b700000000000000000000 (by decide)
    (forced 11 0x7000000005b8000000000340000000001b700000000000000000000 (by decide)
    (branch 12 0x7000000002b8000000000340000000001b700000000000000000000 (by decide)
    (forced 13 0x7000000001b8000000000340000000001b700000000000000000000 (by decide)
    (branch 14 0x7000000000b8000000000340000000001b700000000000000000000 (by decide)
    (leaf 15 0x7000000000b8000000000340000000001b700000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x8000000030b8000000000348000000001b708000000000000000000 (by decide) (by decide +kernel))))
    (forced 13 0x8000000019b8000000000350000000001b720000000000000000000 (by decide)
    (branch 14 0x800000000cb8000000000350000000001b720000000000000000000 (by decide)
    (leaf 15 0x8000000006b8000000000350000000001b720000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x9000000036b8000000000358000000001b728000000000000000000 (by decide) (by decide +kernel))))))))))
    (forced 7 0x5000000003a0000000000380000000001b800000000000000000000 (by decide)
    (forced 8 0x5000000001a0000000000380000000001b800000000000000000000 (by decide)
    (branch 9 0x5000000000a0000000000380000000001b800000000000000000000 (by decide)
    (branch 10 0x5000000000a0000000000380000000001b800000000000000000000 (by decide)
    (branch 11 0x5000000000a0000000000380000000001b800000000000000000000 (by decide)
    (branch 12 0x5000000000a0000000000380000000001b800000000000000000000 (by decide)
    (leaf 13 0x5000000000a0000000000380000000001b800000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x6000000000a0000000000390000000001b820000000000000000000 (by decide) (by decide +kernel)))
    (branch 12 0x6000000010a4000000000380000000001b840000000000000000000 (by decide)
    (leaf 13 0x6000000008a4000000000380000000001b840000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000008a4000000000390000000001b860000000000000000000 (by decide) (by decide +kernel))))
    (branch 11 0x6000000008a00000000003a0000000001b880000000000000000000 (by decide)
    (branch 12 0x6000000004a00000000003a0000000001b880000000000000000000 (by decide)
    (leaf 13 0x6000000002a00000000003a0000000001b880000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000002a00000000003b0000000001b8a0000000000000000000 (by decide) (by decide +kernel)))
    (branch 12 0x7000000014a40000000003a0000000001b8c0000000000000000000 (by decide)
    (leaf 13 0x700000000aa40000000003a0000000001b8c0000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x800000000ba40000000003b0000000001b8e0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 10 0x6000000008a8000000000380000000001b900000000000000000000 (by decide)
    (branch 11 0x6000000004a8000000000380000000001b900000000000000000000 (by decide)
    (leaf 12 0x6000000002a8000000000380000000001b900000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x7000000012ac000000000380000000001b940000000000000000000 (by decide)
    (leaf 13 0x7000000009ac000000000380000000001b940000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x800000000dac000000000390000000001b960000000000000000000 (by decide) (by decide +kernel))))
    (branch 11 0x700000000ca80000000003a0000000001b980000000000000000000 (by decide)
    (branch 12 0x7000000006a80000000003a0000000001b980000000000000000000 (by decide)
    (leaf 13 0x7000000003a80000000003a0000000001b980000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x8000000007a80000000003b0000000001b9a0000000000000000000 (by decide) (by decide +kernel)))
    (forced 12 0x8000000017ac0000000003a0000000001b9c0000000000000000000 (by decide)
    (forced 13 0x800000000bac0000000003a0000000001b9c0000000000000000000 (by decide)
    (forced 14 0x8000000005ac0000000003a0000000001b9c0000000000000000000 (by decide)
    (branch 15 0x8000000002ac0000000003a0000000001b9c0000000000000000000 (by decide)
    (leaf 16 0x8000000001ac0000000003a0000000001b9c0000000000000000000 (by decide) (by decide +kernel))
    (forced 16 0x9000000011ad0000000003a0000000001b9c4000000000000000000 (by decide)
    (branch 17 0x9000000008ad0000000003a0000000001b9c4000000000000000000 (by decide)
    (leaf 18 0x9000000004ad0000000003a0000000001b9c4000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0xa0000000a4ad8000000003a0000000001b9c5000000000000000000 (by decide) (by decide +kernel))))))))))))))))
    (forced 4 0x3000000001c0000000000200000000001c000000000000000000000 (by decide)
    (branch 5 0x3000000000c0000000000200000000001c000000000000000000000 (by decide)
    (branch 6 0x3000000000c0000000000200000000001c000000000000000000000 (by decide)
    (branch 7 0x3000000000c0000000000200000000001c000000000000000000000 (by decide)
    (branch 8 0x3000000000c0000000000200000000001c000000000000000000000 (by decide)
    (leaf 9 0x3000000000c0000000000200000000001c000000000000000000000 (by decide) (by decide +kernel))
    (branch 9 0x4000000000c0000000000240000000001c200000000000000000000 (by decide)
    (leaf 10 0x4000000000c0000000000240000000001c200000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x5000000000c8000000000240000000001c300000000000000000000 (by decide)
    (leaf 11 0x5000000000c8000000000240000000001c300000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x6000000001c8000000000260000000001c380000000000000000000 (by decide) (by decide +kernel)))))
    (branch 8 0x4000000000d0000000000200000000001c400000000000000000000 (by decide)
    (branch 9 0x4000000000d0000000000200000000001c400000000000000000000 (by decide)
    (leaf 10 0x4000000000d0000000000200000000001c400000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x5000000000d8000000000200000000001c500000000000000000000 (by decide)
    (leaf 11 0x5000000000d8000000000200000000001c500000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x6000000000d8000000000220000000001c580000000000000000000 (by decide) (by decide +kernel))))
    (branch 9 0x5000000000d0000000000240000000001c600000000000000000000 (by decide)
    (branch 10 0x5000000000d0000000000240000000001c600000000000000000000 (by decide)
    (leaf 11 0x5000000000d0000000000240000000001c600000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x6000000000d0000000000260000000001c680000000000000000000 (by decide)
    (leaf 12 0x6000000000d0000000000260000000001c680000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x7000000008d4000000000260000000001c6c0000000000000000000 (by decide)
    (leaf 13 0x7000000004d4000000000260000000001c6c0000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x8000000017d4000000000270000000001c6e0000000000000000000 (by decide) (by decide +kernel)))))
    (forced 10 0x6000000001d8000000000240000000001c700000000000000000000 (by decide)
    (branch 11 0x6000000000d8000000000240000000001c700000000000000000000 (by decide)
    (leaf 12 0x6000000000d8000000000240000000001c700000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x700000000adc000000000240000000001c740000000000000000000 (by decide)
    (leaf 13 0x7000000005dc000000000240000000001c740000000000000000000 (by decide) (by decide +kernel))
    (forced 13 0x8000000015dc000000000250000000001c760000000000000000000 (by decide)
    (branch 14 0x800000000adc000000000250000000001c760000000000000000000 (by decide)
    (leaf 15 0x8000000005dc000000000250000000001c760000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x9000000025dc000000000258000000001c768000000000000000000 (by decide) (by decide +kernel))))))))))
    (branch 7 0x4000000000c0000000000280000000001c800000000000000000000 (by decide)
    (branch 8 0x4000000000c0000000000280000000001c800000000000000000000 (by decide)
    (branch 9 0x4000000000c0000000000280000000001c800000000000000000000 (by decide)
    (leaf 10 0x4000000000c0000000000280000000001c800000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x5000000004c8000000000280000000001c900000000000000000000 (by decide) (by decide +kernel)))
    (branch 9 0x5000000000c00000000002c0000000001ca00000000000000000000 (by decide)
    (branch 10 0x5000000000c00000000002c0000000001ca00000000000000000000 (by decide)
    (branch 11 0x5000000000c00000000002c0000000001ca00000000000000000000 (by decide)
    (leaf 12 0x5000000000c00000000002c0000000001ca00000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x6000000010c40000000002c0000000001ca40000000000000000000 (by decide) (by decide +kernel)))
    (leaf 11 0x600000000ac00000000002e0000000001ca80000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x6000000004c80000000002c0000000001cb00000000000000000000 (by decide)
    (branch 11 0x6000000002c80000000002c0000000001cb00000000000000000000 (by decide)
    (leaf 12 0x6000000001c80000000002c0000000001cb00000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x7000000011cc0000000002c0000000001cb40000000000000000000 (by decide) (by decide +kernel)))
    (leaf 11 0x700000000bc80000000002e0000000001cb80000000000000000000 (by decide) (by decide +kernel)))))
    (branch 8 0x5000000000d0000000000280000000001cc00000000000000000000 (by decide)
    (branch 9 0x5000000000d0000000000280000000001cc00000000000000000000 (by decide)
    (branch 10 0x5000000000d0000000000280000000001cc00000000000000000000 (by decide)
    (leaf 11 0x5000000000d0000000000280000000001cc00000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x6000000008d00000000002a0000000001cc80000000000000000000 (by decide)
    (leaf 12 0x6000000004d00000000002a0000000001cc80000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x700000001cd40000000002a0000000001ccc0000000000000000000 (by decide) (by decide +kernel))))
    (branch 10 0x6000000004d8000000000280000000001cd00000000000000000000 (by decide)
    (branch 11 0x6000000002d8000000000280000000001cd00000000000000000000 (by decide)
    (leaf 12 0x6000000001d8000000000280000000001cd00000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x700000001bdc000000000280000000001cd40000000000000000000 (by decide) (by decide +kernel)))
    (branch 11 0x700000000ad80000000002a0000000001cd80000000000000000000 (by decide)
    (forced 12 0x7000000005d80000000002a0000000001cd80000000000000000000 (by decide)
    (branch 13 0x7000000002d80000000002a0000000001cd80000000000000000000 (by decide)
    (leaf 14 0x7000000001d80000000002a0000000001cd80000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x8000000025da0000000002a0000000001cd90000000000000000000 (by decide) (by decide +kernel))))
    (leaf 12 0x800000001fdc0000000002a0000000001cdc0000000000000000000 (by decide) (by decide +kernel)))))
    (forced 9 0x6000000001d00000000002c0000000001ce00000000000000000000 (by decide)
    (branch 10 0x6000000000d00000000002c0000000001ce00000000000000000000 (by decide)
    (branch 11 0x6000000000d00000000002c0000000001ce00000000000000000000 (by decide)
    (branch 12 0x6000000000d00000000002c0000000001ce00000000000000000000 (by decide)
    (leaf 13 0x6000000000d00000000002c0000000001ce00000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000010d00000000002d0000000001ce20000000000000000000 (by decide) (by decide +kernel)))
    (branch 12 0x7000000018d40000000002c0000000001ce40000000000000000000 (by decide)
    (leaf 13 0x700000000cd40000000002c0000000001ce40000000000000000000 (by decide) (by decide +kernel))
    (branch 13 0x800000001cd40000000002d0000000001ce60000000000000000000 (by decide)
    (leaf 14 0x800000000ed40000000002d0000000001ce60000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x900000003fd60000000002d0000000001ce70000000000000000000 (by decide) (by decide +kernel)))))
    (branch 11 0x700000000ad00000000002e0000000001ce80000000000000000000 (by decide)
    (forced 12 0x7000000005d00000000002e0000000001ce80000000000000000000 (by decide)
    (branch 13 0x7000000002d00000000002e0000000001ce80000000000000000000 (by decide)
    (forced 14 0x7000000001d00000000002e0000000001ce80000000000000000000 (by decide)
    (branch 15 0x7000000000d00000000002e0000000001ce80000000000000000000 (by decide)
    (leaf 16 0x7000000000d00000000002e0000000001ce80000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0x8000000040d10000000002e0000000001ce84000000000000000000 (by decide) (by decide +kernel))))
    (leaf 14 0x8000000035d20000000002e0000000001ce90000000000000000000 (by decide) (by decide +kernel))))
    (forced 12 0x800000001dd40000000002e0000000001cec0000000000000000000 (by decide)
    (branch 13 0x800000000ed40000000002e0000000001cec0000000000000000000 (by decide)
    (forced 14 0x8000000007d40000000002e0000000001cec0000000000000000000 (by decide)
    (forced 15 0x8000000003d40000000002e0000000001cec0000000000000000000 (by decide)
    (forced 16 0x8000000001d40000000002e0000000001cec0000000000000000000 (by decide)
    (branch 17 0x8000000000d40000000002e0000000001cec0000000000000000000 (by decide)
    (leaf 18 0x8000000000d40000000002e0000000001cec0000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0x9000000040d48000000002e0000000001cec1000000000000000000 (by decide) (by decide +kernel))))))
    (forced 14 0x9000000037d60000000002e0000000001ced0000000000000000000 (by decide)
    (forced 15 0x900000001bd60000000002e0000000001ced0000000000000000000 (by decide)
    (forced 16 0x900000000dd60000000002e0000000001ced0000000000000000000 (by decide)
    (branch 17 0x9000000006d60000000002e0000000001ced0000000000000000000 (by decide)
    (forced 18 0x9000000003d60000000002e0000000001ced0000000000000000000 (by decide)
    (forced 19 0x9000000001d60000000002e0000000001ced0000000000000000000 (by decide)
    (branch 20 0x9000000000d60000000002e0000000001ced0000000000000000000 (by decide)
    (leaf 21 0x9000000000d60000000002e0000000001ced0000000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xa000000140d60000000002e1000000001ced0200000000000000000 (by decide) (by decide +kernel)))))
    (leaf 18 0xa000000043d68000000002e0000000001ced1000000000000000000 (by decide) (by decide +kernel))))))))))))))
    (branch 6 0x4000000002e0000000000200000000001d000000000000000000000 (by decide)
    (forced 7 0x4000000001e0000000000200000000001d000000000000000000000 (by decide)
    (branch 8 0x4000000000e0000000000200000000001d000000000000000000000 (by decide)
    (branch 9 0x4000000000e0000000000200000000001d000000000000000000000 (by decide)
    (branch 10 0x4000000000e0000000000200000000001d000000000000000000000 (by decide)
    (leaf 11 0x4000000000e0000000000200000000001d000000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000000e0000000000220000000001d080000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x5000000008e8000000000200000000001d100000000000000000000 (by decide)
    (leaf 11 0x5000000004e8000000000200000000001d100000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x6000000004e8000000000220000000001d180000000000000000000 (by decide) (by decide +kernel))))
    (branch 9 0x5000000004e0000000000240000000001d200000000000000000000 (by decide)
    (branch 10 0x5000000002e0000000000240000000001d200000000000000000000 (by decide)
    (leaf 11 0x5000000001e0000000000240000000001d200000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x6000000001e0000000000260000000001d280000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x600000000ae8000000000240000000001d300000000000000000000 (by decide)
    (leaf 11 0x6000000005e8000000000240000000001d300000000000000000000 (by decide) (by decide +kernel))
    (forced 11 0x7000000005e8000000000260000000001d380000000000000000000 (by decide)
    (branch 12 0x7000000002e8000000000260000000001d380000000000000000000 (by decide)
    (leaf 13 0x7000000001e8000000000260000000001d380000000000000000000 (by decide) (by decide +kernel))
    (forced 13 0x8000000003e8000000000270000000001d3a0000000000000000000 (by decide)
    (forced 14 0x8000000001e8000000000270000000001d3a0000000000000000000 (by decide)
    (branch 15 0x8000000000e8000000000270000000001d3a0000000000000000000 (by decide)
    (branch 16 0x8000000000e8000000000270000000001d3a0000000000000000000 (by decide)
    (leaf 17 0x8000000000e8000000000270000000001d3a0000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x9000000048e8000000000274000000001d3a2000000000000000000 (by decide) (by decide +kernel)))
    (leaf 16 0x9000000074e9000000000270000000001d3a4000000000000000000 (by decide) (by decide +kernel)))))))))))
    (forced 7 0x5000000001e0000000000280000000001d800000000000000000000 (by decide)
    (branch 8 0x5000000000e0000000000280000000001d800000000000000000000 (by decide)
    (branch 9 0x5000000000e0000000000280000000001d800000000000000000000 (by decide)
    (branch 10 0x5000000000e0000000000280000000001d800000000000000000000 (by decide)
    (branch 11 0x5000000000e0000000000280000000001d800000000000000000000 (by decide)
    (branch 12 0x5000000000e0000000000280000000001d800000000000000000000 (by decide)
    (leaf 13 0x5000000000e0000000000280000000001d800000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x6000000000e0000000000290000000001d820000000000000000000 (by decide) (by decide +kernel)))
    (branch 12 0x6000000010e4000000000280000000001d840000000000000000000 (by decide)
    (leaf 13 0x6000000008e4000000000280000000001d840000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000008e4000000000290000000001d860000000000000000000 (by decide) (by decide +kernel))))
    (branch 11 0x6000000008e00000000002a0000000001d880000000000000000000 (by decide)
    (leaf 12 0x6000000004e00000000002a0000000001d880000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x7000000014e40000000002a0000000001d8c0000000000000000000 (by decide) (by decide +kernel))))
    (branch 10 0x600000000ce8000000000280000000001d900000000000000000000 (by decide)
    (branch 11 0x6000000006e8000000000280000000001d900000000000000000000 (by decide)
    (leaf 12 0x6000000003e8000000000280000000001d900000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x7000000013ec000000000280000000001d940000000000000000000 (by decide) (by decide +kernel)))
    (branch 11 0x700000000ee80000000002a0000000001d980000000000000000000 (by decide)
    (leaf 12 0x7000000007e80000000002a0000000001d980000000000000000000 (by decide) (by decide +kernel))
    (forced 12 0x8000000017ec0000000002a0000000001d9c0000000000000000000 (by decide)
    (forced 13 0x800000000bec0000000002a0000000001d9c0000000000000000000 (by decide)
    (forced 14 0x8000000005ec0000000002a0000000001d9c0000000000000000000 (by decide)
    (branch 15 0x8000000002ec0000000002a0000000001d9c0000000000000000000 (by decide)
    (leaf 16 0x8000000001ec0000000002a0000000001d9c0000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0x9000000031ed0000000002a0000000001d9c4000000000000000000 (by decide) (by decide +kernel)))))))))
    (branch 9 0x6000000004e00000000002c0000000001da00000000000000000000 (by decide)
    (branch 10 0x6000000002e00000000002c0000000001da00000000000000000000 (by decide)
    (forced 11 0x6000000001e00000000002c0000000001da00000000000000000000 (by decide)
    (branch 12 0x6000000000e00000000002c0000000001da00000000000000000000 (by decide)
    (branch 13 0x6000000000e00000000002c0000000001da00000000000000000000 (by decide)
    (leaf 14 0x6000000000e00000000002c0000000001da00000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x7000000010e20000000002c0000000001da10000000000000000000 (by decide) (by decide +kernel)))
    (branch 13 0x7000000000e00000000002d0000000001da20000000000000000000 (by decide)
    (branch 14 0x7000000000e00000000002d0000000001da20000000000000000000 (by decide)
    (leaf 15 0x7000000000e00000000002d0000000001da20000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x8000000020e00000000002d8000000001da28000000000000000000 (by decide) (by decide +kernel)))
    (branch 14 0x8000000010e20000000002d0000000001da30000000000000000000 (by decide)
    (leaf 15 0x8000000008e20000000002d0000000001da30000000000000000000 (by decide) (by decide +kernel))
    (forced 15 0x9000000029e20000000002d8000000001da38000000000000000000 (by decide)
    (branch 16 0x9000000014e20000000002d8000000001da38000000000000000000 (by decide)
    (leaf 17 0x900000000ae20000000002d8000000001da38000000000000000000 (by decide) (by decide +kernel))
    (branch 17 0xa00000000ae20000000002dc000000001da3a000000000000000000 (by decide)
    (leaf 18 0xa000000005e20000000002dc000000001da3a000000000000000000 (by decide) (by decide +kernel))
    (forced 18 0xb000000005e28000000002dc000000001da3b000000000000000000 (by decide)
    (branch 19 0xb000000002e28000000002dc000000001da3b000000000000000000 (by decide)
    (leaf 20 0xb000000001e28000000002dc000000001da3b000000000000000000 (by decide) (by decide +kernel))
    (forced 20 0xc000000045e2c000000002dc000000001da3b400000000000000000 (by decide)
    (branch 21 0xc000000022e2c000000002dc000000001da3b400000000000000000 (by decide)
    (leaf 22 0xc000000011e2c000000002dc000000001da3b400000000000000000 (by decide) (by decide +kernel))
    (forced 22 0xd00000019be2e000000002dc000000001da3b500000000000000000 (by decide)
    (forced 23 0xd0000000cde2e000000002dc000000001da3b500000000000000000 (by decide)
    (branch 24 0xd000000066e2e000000002dc000000001da3b500000000000000000 (by decide)
    (leaf 25 0xd000000033e2e000000002dc000000001da3b500000000000000000 (by decide) (by decide +kernel))
    (leaf 25 0xe0000004b3e2e000000002dc400000001da3b520000000000000000 (by decide) (by decide +kernel))))))))))))))))
    (forced 11 0x700000000be00000000002e0000000001da80000000000000000000 (by decide)
    (forced 12 0x7000000005e00000000002e0000000001da80000000000000000000 (by decide)
    (branch 13 0x7000000002e00000000002e0000000001da80000000000000000000 (by decide)
    (leaf 14 0x7000000001e00000000002e0000000001da80000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x8000000011e20000000002e0000000001da90000000000000000000 (by decide) (by decide +kernel))))))
    (branch 10 0x700000000ee80000000002c0000000001db00000000000000000000 (by decide)
    (forced 11 0x7000000007e80000000002c0000000001db00000000000000000000 (by decide)
    (forced 12 0x7000000003e80000000002c0000000001db00000000000000000000 (by decide)
    (forced 13 0x7000000001e80000000002c0000000001db00000000000000000000 (by decide)
    (branch 14 0x7000000000e80000000002c0000000001db00000000000000000000 (by decide)
    (leaf 15 0x7000000000e80000000002c0000000001db00000000000000000000 (by decide) (by decide +kernel))
    (branch 15 0x8000000020e80000000002c8000000001db08000000000000000000 (by decide)
    (leaf 16 0x8000000010e80000000002c8000000001db08000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0x9000000070e90000000002c8000000001db0c000000000000000000 (by decide) (by decide +kernel)))))))
    (forced 11 0x800000000fe80000000002e0000000001db80000000000000000000 (by decide)
    (forced 12 0x8000000007e80000000002e0000000001db80000000000000000000 (by decide)
    (forced 13 0x8000000003e80000000002e0000000001db80000000000000000000 (by decide)
    (forced 14 0x8000000001e80000000002e0000000001db80000000000000000000 (by decide)
    (branch 15 0x8000000000e80000000002e0000000001db80000000000000000000 (by decide)
    (branch 16 0x8000000000e80000000002e0000000001db80000000000000000000 (by decide)
    (branch 17 0x8000000000e80000000002e0000000001db80000000000000000000 (by decide)
    (branch 18 0x8000000000e80000000002e0000000001db80000000000000000000 (by decide)
    (leaf 19 0x8000000000e80000000002e0000000001db80000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0x9000000080e80000000002e2000000001db80800000000000000000 (by decide) (by decide +kernel)))
    (leaf 18 0x90000000c0e88000000002e0000000001db81000000000000000000 (by decide) (by decide +kernel)))
    (branch 17 0x9000000040e80000000002e4000000001db82000000000000000000 (by decide)
    (leaf 18 0x9000000020e80000000002e4000000001db82000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0xa0000000e0e88000000002e4000000001db83000000000000000000 (by decide) (by decide +kernel))))
    (leaf 16 0x9000000070e90000000002e0000000001db84000000000000000000 (by decide) (by decide +kernel)))))))))))))))))
    (branch 1 0x1000000000000000000004000000000020000000000000000000000 (by decide)
    (branch 2 0x1000000000000000000004000000000020000000000000000000000 (by decide)
    (branch 3 0x1000000000000000000004000000000020000000000000000000000 (by decide)
    (branch 4 0x1000000000000000000004000000000020000000000000000000000 (by decide)
    (branch 5 0x1000000000000000000004000000000020000000000000000000000 (by decide)
    (branch 6 0x1000000000000000000004000000000020000000000000000000000 (by decide)
    (leaf 7 0x1000000000000000000004000000000020000000000000000000000 (by decide) (by decide +kernel))
    (branch 7 0x2000000000000000000004800000000020800000000000000000000 (by decide)
    (leaf 8 0x2000000000000000000004800000000020800000000000000000000 (by decide) (by decide +kernel))
    (leaf 8 0x3000000000100000000004800000000020c00000000000000000000 (by decide) (by decide +kernel))))
    (branch 6 0x2000000000200000000004000000000021000000000000000000000 (by decide)
    (branch 7 0x2000000000200000000004000000000021000000000000000000000 (by decide)
    (leaf 8 0x2000000000200000000004000000000021000000000000000000000 (by decide) (by decide +kernel))
    (leaf 8 0x3000000000300000000004000000000021400000000000000000000 (by decide) (by decide +kernel)))
    (branch 7 0x3000000000200000000004800000000021800000000000000000000 (by decide)
    (branch 8 0x3000000000200000000004800000000021800000000000000000000 (by decide)
    (leaf 9 0x3000000000200000000004800000000021800000000000000000000 (by decide) (by decide +kernel))
    (leaf 9 0x4000000000200000000004c00000000021a00000000000000000000 (by decide) (by decide +kernel)))
    (forced 8 0x4000000001300000000004800000000021c00000000000000000000 (by decide)
    (branch 9 0x4000000000300000000004800000000021c00000000000000000000 (by decide)
    (leaf 10 0x4000000000300000000004800000000021c00000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x5000000002380000000004800000000021d00000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 5 0x2000000000000000000005000000000022000000000000000000000 (by decide)
    (branch 6 0x2000000000000000000005000000000022000000000000000000000 (by decide)
    (branch 7 0x2000000000000000000005000000000022000000000000000000000 (by decide)
    (leaf 8 0x2000000000000000000005000000000022000000000000000000000 (by decide) (by decide +kernel))
    (leaf 8 0x3000000000100000000005000000000022400000000000000000000 (by decide) (by decide +kernel)))
    (branch 7 0x3000000000000000000005800000000022800000000000000000000 (by decide)
    (branch 8 0x3000000000000000000005800000000022800000000000000000000 (by decide)
    (leaf 9 0x3000000000000000000005800000000022800000000000000000000 (by decide) (by decide +kernel))
    (leaf 9 0x400000000a000000000005c00000000022a00000000000000000000 (by decide) (by decide +kernel)))
    (branch 8 0x4000000000100000000005800000000022c00000000000000000000 (by decide)
    (branch 9 0x4000000000100000000005800000000022c00000000000000000000 (by decide)
    (leaf 10 0x4000000000100000000005800000000022c00000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x5000000000180000000005800000000022d00000000000000000000 (by decide)
    (leaf 11 0x5000000000180000000005800000000022d00000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x6000000004180000000005a00000000022d80000000000000000000 (by decide) (by decide +kernel))))
    (leaf 9 0x500000000b100000000005c00000000022e00000000000000000000 (by decide) (by decide +kernel)))))
    (branch 6 0x3000000000200000000005000000000023000000000000000000000 (by decide)
    (branch 7 0x3000000000200000000005000000000023000000000000000000000 (by decide)
    (branch 8 0x3000000000200000000005000000000023000000000000000000000 (by decide)
    (leaf 9 0x3000000000200000000005000000000023000000000000000000000 (by decide) (by decide +kernel))
    (leaf 9 0x4000000008200000000005400000000023200000000000000000000 (by decide) (by decide +kernel)))
    (branch 8 0x4000000000300000000005000000000023400000000000000000000 (by decide)
    (branch 9 0x4000000000300000000005000000000023400000000000000000000 (by decide)
    (leaf 10 0x4000000000300000000005000000000023400000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x5000000002380000000005000000000023500000000000000000000 (by decide) (by decide +kernel)))
    (branch 9 0x5000000008300000000005400000000023600000000000000000000 (by decide)
    (leaf 10 0x5000000004300000000005400000000023600000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x6000000007380000000005400000000023700000000000000000000 (by decide) (by decide +kernel)))))
    (forced 7 0x4000000001200000000005800000000023800000000000000000000 (by decide)
    (branch 8 0x4000000000200000000005800000000023800000000000000000000 (by decide)
    (branch 9 0x4000000000200000000005800000000023800000000000000000000 (by decide)
    (leaf 10 0x4000000000200000000005800000000023800000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x5000000000280000000005800000000023900000000000000000000 (by decide)
    (leaf 11 0x5000000000280000000005800000000023900000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x6000000010280000000005a00000000023980000000000000000000 (by decide)
    (leaf 12 0x6000000008280000000005a00000000023980000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x70000000092c0000000005a000000000239c0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 9 0x500000000a200000000005c00000000023a00000000000000000000 (by decide)
    (leaf 10 0x5000000005200000000005c00000000023a00000000000000000000 (by decide) (by decide +kernel))
    (forced 10 0x6000000005280000000005c00000000023b00000000000000000000 (by decide)
    (branch 11 0x6000000002280000000005c00000000023b00000000000000000000 (by decide)
    (leaf 12 0x6000000001280000000005c00000000023b00000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x70000000052c0000000005c00000000023b40000000000000000000 (by decide) (by decide +kernel))))))))))
    (branch 4 0x2000000000400000000004000000000024000000000000000000000 (by decide)
    (branch 5 0x2000000000400000000004000000000024000000000000000000000 (by decide)
    (branch 6 0x2000000000400000000004000000000024000000000000000000000 (by decide)
    (branch 7 0x2000000000400000000004000000000024000000000000000000000 (by decide)
    (leaf 8 0x2000000000400000000004000000000024000000000000000000000 (by decide) (by decide +kernel))
    (branch 8 0x3000000000500000000004000000000024400000000000000000000 (by decide)
    (leaf 9 0x3000000000500000000004000000000024400000000000000000000 (by decide) (by decide +kernel))
    (leaf 9 0x4000000000500000000004400000000024600000000000000000000 (by decide) (by decide +kernel))))
    (branch 7 0x3000000004400000000004800000000024800000000000000000000 (by decide)
    (leaf 8 0x3000000002400000000004800000000024800000000000000000000 (by decide) (by decide +kernel))
    (branch 8 0x4000000002500000000004800000000024c00000000000000000000 (by decide)
    (leaf 9 0x4000000001500000000004800000000024c00000000000000000000 (by decide) (by decide +kernel))
    (forced 9 0x5000000001500000000004c00000000024e00000000000000000000 (by decide)
    (branch 10 0x5000000000500000000004c00000000024e00000000000000000000 (by decide)
    (leaf 11 0x5000000000500000000004c00000000024e00000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x6000000002500000000004e00000000024e80000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 6 0x3000000000600000000004000000000025000000000000000000000 (by decide)
    (branch 7 0x3000000000600000000004000000000025000000000000000000000 (by decide)
    (branch 8 0x3000000000600000000004000000000025000000000000000000000 (by decide)
    (leaf 9 0x3000000000600000000004000000000025000000000000000000000 (by decide) (by decide +kernel))
    (branch 9 0x4000000000600000000004400000000025200000000000000000000 (by decide)
    (leaf 10 0x4000000000600000000004400000000025200000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x5000000000680000000004400000000025300000000000000000000 (by decide) (by decide +kernel))))
    (branch 8 0x4000000002700000000004000000000025400000000000000000000 (by decide)
    (leaf 9 0x4000000001700000000004000000000025400000000000000000000 (by decide) (by decide +kernel))
    (forced 9 0x5000000001700000000004400000000025600000000000000000000 (by decide)
    (branch 10 0x5000000000700000000004400000000025600000000000000000000 (by decide)
    (leaf 11 0x5000000000700000000004400000000025600000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x6000000010700000000004600000000025680000000000000000000 (by decide)
    (leaf 12 0x6000000008700000000004600000000025680000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x700000000c7400000000046000000000256c0000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 7 0x4000000004600000000004800000000025800000000000000000000 (by decide)
    (branch 8 0x4000000002600000000004800000000025800000000000000000000 (by decide)
    (leaf 9 0x4000000001600000000004800000000025800000000000000000000 (by decide) (by decide +kernel))
    (forced 9 0x5000000001600000000004c00000000025a00000000000000000000 (by decide)
    (branch 10 0x5000000000600000000004c00000000025a00000000000000000000 (by decide)
    (branch 11 0x5000000000600000000004c00000000025a00000000000000000000 (by decide)
    (leaf 12 0x5000000000600000000004c00000000025a00000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x6000000004640000000004c00000000025a40000000000000000000 (by decide) (by decide +kernel)))
    (leaf 11 0x6000000012600000000004e00000000025a80000000000000000000 (by decide) (by decide +kernel)))))
    (forced 8 0x5000000003700000000004800000000025c00000000000000000000 (by decide)
    (forced 9 0x5000000001700000000004800000000025c00000000000000000000 (by decide)
    (branch 10 0x5000000000700000000004800000000025c00000000000000000000 (by decide)
    (branch 11 0x5000000000700000000004800000000025c00000000000000000000 (by decide)
    (leaf 12 0x5000000000700000000004800000000025c00000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x6000000008740000000004800000000025c40000000000000000000 (by decide) (by decide +kernel)))
    (branch 11 0x6000000010700000000004a00000000025c80000000000000000000 (by decide)
    (leaf 12 0x6000000008700000000004a00000000025c80000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x7000000008740000000004a00000000025cc0000000000000000000 (by decide)
    (leaf 13 0x7000000004740000000004a00000000025cc0000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x8000000025740000000004b00000000025ce0000000000000000000 (by decide) (by decide +kernel))))))))))
    (branch 5 0x3000000000400000000005000000000026000000000000000000000 (by decide)
    (branch 6 0x3000000000400000000005000000000026000000000000000000000 (by decide)
    (branch 7 0x3000000000400000000005000000000026000000000000000000000 (by decide)
    (branch 8 0x3000000000400000000005000000000026000000000000000000000 (by decide)
    (leaf 9 0x3000000000400000000005000000000026000000000000000000000 (by decide) (by decide +kernel))
    (leaf 9 0x4000000008400000000005400000000026200000000000000000000 (by decide) (by decide +kernel)))
    (branch 8 0x4000000000500000000005000000000026400000000000000000000 (by decide)
    (branch 9 0x4000000000500000000005000000000026400000000000000000000 (by decide)
    (leaf 10 0x4000000000500000000005000000000026400000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x5000000000580000000005000000000026500000000000000000000 (by decide)
    (leaf 11 0x5000000000580000000005000000000026500000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x6000000004580000000005200000000026580000000000000000000 (by decide) (by decide +kernel))))
    (branch 9 0x5000000008500000000005400000000026600000000000000000000 (by decide)
    (leaf 10 0x5000000004500000000005400000000026600000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x6000000005580000000005400000000026700000000000000000000 (by decide) (by decide +kernel)))))
    (branch 7 0x4000000004400000000005800000000026800000000000000000000 (by decide)
    (branch 8 0x4000000002400000000005800000000026800000000000000000000 (by decide)
    (forced 9 0x4000000001400000000005800000000026800000000000000000000 (by decide)
    (branch 10 0x4000000000400000000005800000000026800000000000000000000 (by decide)
    (leaf 11 0x4000000000400000000005800000000026800000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000000400000000005a00000000026880000000000000000000 (by decide) (by decide +kernel))))
    (leaf 9 0x500000000b400000000005c00000000026a00000000000000000000 (by decide) (by decide +kernel)))
    (branch 8 0x5000000002500000000005800000000026c00000000000000000000 (by decide)
    (forced 9 0x5000000001500000000005800000000026c00000000000000000000 (by decide)
    (branch 10 0x5000000000500000000005800000000026c00000000000000000000 (by decide)
    (branch 11 0x5000000000500000000005800000000026c00000000000000000000 (by decide)
    (leaf 12 0x5000000000500000000005800000000026c00000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x6000000008540000000005800000000026c40000000000000000000 (by decide) (by decide +kernel)))
    (branch 11 0x6000000004500000000005a00000000026c80000000000000000000 (by decide)
    (leaf 12 0x6000000002500000000005a00000000026c80000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x700000000a540000000005a00000000026cc0000000000000000000 (by decide)
    (leaf 13 0x7000000005540000000005a00000000026cc0000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x8000000025540000000005b00000000026ce0000000000000000000 (by decide) (by decide +kernel))))))
    (forced 9 0x600000000b500000000005c00000000026e00000000000000000000 (by decide)
    (forced 10 0x6000000005500000000005c00000000026e00000000000000000000 (by decide)
    (branch 11 0x6000000002500000000005c00000000026e00000000000000000000 (by decide)
    (leaf 12 0x6000000001500000000005c00000000026e00000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x7000000009540000000005c00000000026e40000000000000000000 (by decide) (by decide +kernel))))))))
    (forced 6 0x4000000001600000000005000000000027000000000000000000000 (by decide)
    (branch 7 0x4000000000600000000005000000000027000000000000000000000 (by decide)
    (branch 8 0x4000000000600000000005000000000027000000000000000000000 (by decide)
    (branch 9 0x4000000000600000000005000000000027000000000000000000000 (by decide)
    (leaf 10 0x4000000000600000000005000000000027000000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x5000000000680000000005000000000027100000000000000000000 (by decide)
    (branch 11 0x5000000000680000000005000000000027100000000000000000000 (by decide)
    (leaf 12 0x5000000000680000000005000000000027100000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x60000000006c0000000005000000000027140000000000000000000 (by decide) (by decide +kernel)))
    (branch 11 0x6000000010680000000005200000000027180000000000000000000 (by decide)
    (leaf 12 0x6000000008680000000005200000000027180000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x70000000096c00000000052000000000271c0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 9 0x5000000008600000000005400000000027200000000000000000000 (by decide)
    (leaf 10 0x5000000004600000000005400000000027200000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x6000000004680000000005400000000027300000000000000000000 (by decide)
    (leaf 11 0x6000000002680000000005400000000027300000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x7000000013680000000005600000000027380000000000000000000 (by decide) (by decide +kernel)))))
    (branch 8 0x5000000002700000000005000000000027400000000000000000000 (by decide)
    (forced 9 0x5000000001700000000005000000000027400000000000000000000 (by decide)
    (branch 10 0x5000000000700000000005000000000027400000000000000000000 (by decide)
    (branch 11 0x5000000000700000000005000000000027400000000000000000000 (by decide)
    (leaf 12 0x5000000000700000000005000000000027400000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x6000000008740000000005000000000027440000000000000000000 (by decide)
    (leaf 13 0x6000000004740000000005000000000027440000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000004740000000005100000000027460000000000000000000 (by decide) (by decide +kernel))))
    (branch 11 0x6000000014700000000005200000000027480000000000000000000 (by decide)
    (leaf 12 0x600000000a700000000005200000000027480000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x700000000a7400000000052000000000274c0000000000000000000 (by decide) (by decide +kernel)))))
    (forced 9 0x6000000009700000000005400000000027600000000000000000000 (by decide)
    (branch 10 0x6000000004700000000005400000000027600000000000000000000 (by decide)
    (branch 11 0x6000000002700000000005400000000027600000000000000000000 (by decide)
    (leaf 12 0x6000000001700000000005400000000027600000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x700000000d740000000005400000000027640000000000000000000 (by decide) (by decide +kernel)))
    (branch 11 0x7000000016700000000005600000000027680000000000000000000 (by decide)
    (leaf 12 0x700000000b700000000005600000000027680000000000000000000 (by decide) (by decide +kernel))
    (forced 12 0x800000000f7400000000056000000000276c0000000000000000000 (by decide)
    (forced 13 0x80000000077400000000056000000000276c0000000000000000000 (by decide)
    (forced 14 0x80000000037400000000056000000000276c0000000000000000000 (by decide)
    (forced 15 0x80000000017400000000056000000000276c0000000000000000000 (by decide)
    (branch 16 0x80000000007400000000056000000000276c0000000000000000000 (by decide)
    (leaf 17 0x80000000007400000000056000000000276c0000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x90000000a07400000000056400000000276c2000000000000000000 (by decide) (by decide +kernel))))))))))))))))
    (branch 3 0x2000000000000000000006000000000028000000000000000000000 (by decide)
    (branch 4 0x2000000000000000000006000000000028000000000000000000000 (by decide)
    (branch 5 0x2000000000000000000006000000000028000000000000000000000 (by decide)
    (branch 6 0x2000000000000000000006000000000028000000000000000000000 (by decide)
    (branch 7 0x2000000000000000000006000000000028000000000000000000000 (by decide)
    (leaf 8 0x2000000000000000000006000000000028000000000000000000000 (by decide) (by decide +kernel))
    (branch 8 0x3000000000100000000006000000000028400000000000000000000 (by decide)
    (leaf 9 0x3000000000100000000006000000000028400000000000000000000 (by decide) (by decide +kernel))
    (leaf 9 0x4000000000100000000006400000000028600000000000000000000 (by decide) (by decide +kernel))))
    (branch 7 0x3000000000000000000006800000000028800000000000000000000 (by decide)
    (branch 8 0x3000000000000000000006800000000028800000000000000000000 (by decide)
    (leaf 9 0x3000000000000000000006800000000028800000000000000000000 (by decide) (by decide +kernel))
    (branch 9 0x4000000000000000000006c00000000028a00000000000000000000 (by decide)
    (leaf 10 0x4000000000000000000006c00000000028a00000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x5000000000080000000006c00000000028b00000000000000000000 (by decide) (by decide +kernel))))
    (branch 8 0x4000000000100000000006800000000028c00000000000000000000 (by decide)
    (branch 9 0x4000000000100000000006800000000028c00000000000000000000 (by decide)
    (leaf 10 0x4000000000100000000006800000000028c00000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x5000000000180000000006800000000028d00000000000000000000 (by decide) (by decide +kernel)))
    (forced 9 0x5000000001100000000006c00000000028e00000000000000000000 (by decide)
    (branch 10 0x5000000000100000000006c00000000028e00000000000000000000 (by decide)
    (leaf 11 0x5000000000100000000006c00000000028e00000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x600000000a100000000006e00000000028e80000000000000000000 (by decide)
    (leaf 12 0x6000000005100000000006e00000000028e80000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x7000000005140000000006e00000000028ec0000000000000000000 (by decide) (by decide +kernel))))))))
    (branch 6 0x3000000000200000000006000000000029000000000000000000000 (by decide)
    (branch 7 0x3000000000200000000006000000000029000000000000000000000 (by decide)
    (branch 8 0x3000000000200000000006000000000029000000000000000000000 (by decide)
    (leaf 9 0x3000000000200000000006000000000029000000000000000000000 (by decide) (by decide +kernel))
    (leaf 9 0x4000000004200000000006400000000029200000000000000000000 (by decide) (by decide +kernel)))
    (branch 8 0x4000000000300000000006000000000029400000000000000000000 (by decide)
    (branch 9 0x4000000000300000000006000000000029400000000000000000000 (by decide)
    (leaf 10 0x4000000000300000000006000000000029400000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x5000000002380000000006000000000029500000000000000000000 (by decide) (by decide +kernel)))
    (branch 9 0x5000000004300000000006400000000029600000000000000000000 (by decide)
    (leaf 10 0x5000000002300000000006400000000029600000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x6000000003380000000006400000000029700000000000000000000 (by decide) (by decide +kernel)))))
    (branch 7 0x4000000000200000000006800000000029800000000000000000000 (by decide)
    (branch 8 0x4000000000200000000006800000000029800000000000000000000 (by decide)
    (branch 9 0x4000000000200000000006800000000029800000000000000000000 (by decide)
    (leaf 10 0x4000000000200000000006800000000029800000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x5000000000280000000006800000000029900000000000000000000 (by decide)
    (leaf 11 0x5000000000280000000006800000000029900000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x6000000018280000000006a00000000029980000000000000000000 (by decide) (by decide +kernel))))
    (branch 9 0x5000000004200000000006c00000000029a00000000000000000000 (by decide)
    (leaf 10 0x5000000002200000000006c00000000029a00000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x6000000002280000000006c00000000029b00000000000000000000 (by decide)
    (forced 11 0x6000000001280000000006c00000000029b00000000000000000000 (by decide)
    (branch 12 0x6000000000280000000006c00000000029b00000000000000000000 (by decide)
    (leaf 13 0x6000000000280000000006c00000000029b00000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000024280000000006d00000000029b20000000000000000000 (by decide) (by decide +kernel))))
    (leaf 11 0x700000001b280000000006e00000000029b80000000000000000000 (by decide) (by decide +kernel)))))
    (forced 8 0x5000000001300000000006800000000029c00000000000000000000 (by decide)
    (branch 9 0x5000000000300000000006800000000029c00000000000000000000 (by decide)
    (branch 10 0x5000000000300000000006800000000029c00000000000000000000 (by decide)
    (branch 11 0x5000000000300000000006800000000029c00000000000000000000 (by decide)
    (leaf 12 0x5000000000300000000006800000000029c00000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x6000000000340000000006800000000029c40000000000000000000 (by decide) (by decide +kernel)))
    (leaf 11 0x6000000018300000000006a00000000029c80000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x6000000002380000000006800000000029d00000000000000000000 (by decide)
    (leaf 11 0x6000000001380000000006800000000029d00000000000000000000 (by decide) (by decide +kernel))
    (forced 11 0x7000000019380000000006a00000000029d80000000000000000000 (by decide)
    (branch 12 0x700000000c380000000006a00000000029d80000000000000000000 (by decide)
    (leaf 13 0x7000000006380000000006a00000000029d80000000000000000000 (by decide) (by decide +kernel))
    (branch 13 0x8000000036380000000006b00000000029da0000000000000000000 (by decide)
    (leaf 14 0x800000001b380000000006b00000000029da0000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x900000001f3a0000000006b00000000029db0000000000000000000 (by decide) (by decide +kernel)))))))))))
    (branch 5 0x300000000200000000000700000000002a000000000000000000000 (by decide)
    (forced 6 0x300000000100000000000700000000002a000000000000000000000 (by decide)
    (branch 7 0x300000000000000000000700000000002a000000000000000000000 (by decide)
    (branch 8 0x300000000000000000000700000000002a000000000000000000000 (by decide)
    (leaf 9 0x300000000000000000000700000000002a000000000000000000000 (by decide) (by decide +kernel))
    (leaf 9 0x400000000800000000000740000000002a200000000000000000000 (by decide) (by decide +kernel)))
    (branch 8 0x400000000010000000000700000000002a400000000000000000000 (by decide)
    (branch 9 0x400000000010000000000700000000002a400000000000000000000 (by decide)
    (leaf 10 0x400000000010000000000700000000002a400000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x500000000018000000000700000000002a500000000000000000000 (by decide)
    (leaf 11 0x500000000018000000000700000000002a500000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x600000000418000000000720000000002a580000000000000000000 (by decide) (by decide +kernel))))
    (branch 9 0x500000000810000000000740000000002a600000000000000000000 (by decide)
    (branch 10 0x500000000410000000000740000000002a600000000000000000000 (by decide)
    (leaf 11 0x500000000210000000000740000000002a600000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x600000000610000000000760000000002a680000000000000000000 (by decide) (by decide +kernel)))
    (leaf 10 0x600000000518000000000740000000002a700000000000000000000 (by decide) (by decide +kernel))))))
    (forced 6 0x400000000120000000000700000000002b000000000000000000000 (by decide)
    (branch 7 0x400000000020000000000700000000002b000000000000000000000 (by decide)
    (branch 8 0x400000000020000000000700000000002b000000000000000000000 (by decide)
    (branch 9 0x400000000020000000000700000000002b000000000000000000000 (by decide)
    (branch 10 0x400000000020000000000700000000002b000000000000000000000 (by decide)
    (leaf 11 0x400000000020000000000700000000002b000000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x500000001020000000000720000000002b080000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x500000000028000000000700000000002b100000000000000000000 (by decide)
    (leaf 11 0x500000000028000000000700000000002b100000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x600000001028000000000720000000002b180000000000000000000 (by decide)
    (leaf 12 0x600000000828000000000720000000002b180000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x70000000092c000000000720000000002b1c0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 9 0x500000000c20000000000740000000002b200000000000000000000 (by decide)
    (leaf 10 0x500000000620000000000740000000002b200000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x600000000628000000000740000000002b300000000000000000000 (by decide)
    (leaf 11 0x600000000328000000000740000000002b300000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x700000001328000000000760000000002b380000000000000000000 (by decide) (by decide +kernel)))))
    (branch 8 0x500000000030000000000700000000002b400000000000000000000 (by decide)
    (branch 9 0x500000000030000000000700000000002b400000000000000000000 (by decide)
    (branch 10 0x500000000030000000000700000000002b400000000000000000000 (by decide)
    (branch 11 0x500000000030000000000700000000002b400000000000000000000 (by decide)
    (leaf 12 0x500000000030000000000700000000002b400000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x600000000034000000000700000000002b440000000000000000000 (by decide)
    (leaf 13 0x600000000034000000000700000000002b440000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x700000001034000000000710000000002b460000000000000000000 (by decide) (by decide +kernel))))
    (branch 11 0x600000001430000000000720000000002b480000000000000000000 (by decide)
    (leaf 12 0x600000000a30000000000720000000002b480000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x700000000a34000000000720000000002b4c0000000000000000000 (by decide)
    (leaf 13 0x700000000534000000000720000000002b4c0000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x800000001534000000000730000000002b4e0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 10 0x600000000238000000000700000000002b500000000000000000000 (by decide)
    (forced 11 0x600000000138000000000700000000002b500000000000000000000 (by decide)
    (branch 12 0x600000000038000000000700000000002b500000000000000000000 (by decide)
    (leaf 13 0x600000000038000000000700000000002b500000000000000000000 (by decide) (by decide +kernel))
    (branch 13 0x700000001038000000000710000000002b520000000000000000000 (by decide)
    (leaf 14 0x700000000838000000000710000000002b520000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x80000000083a000000000710000000002b530000000000000000000 (by decide) (by decide +kernel)))))
    (forced 11 0x700000001538000000000720000000002b580000000000000000000 (by decide)
    (branch 12 0x700000000a38000000000720000000002b580000000000000000000 (by decide)
    (leaf 13 0x700000000538000000000720000000002b580000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x800000001538000000000730000000002b5a0000000000000000000 (by decide) (by decide +kernel))))))
    (branch 9 0x600000000c30000000000740000000002b600000000000000000000 (by decide)
    (branch 10 0x600000000630000000000740000000002b600000000000000000000 (by decide)
    (leaf 11 0x600000000330000000000740000000002b600000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x700000001730000000000760000000002b680000000000000000000 (by decide) (by decide +kernel)))
    (forced 10 0x700000000738000000000740000000002b700000000000000000000 (by decide)
    (forced 11 0x700000000338000000000740000000002b700000000000000000000 (by decide)
    (forced 12 0x700000000138000000000740000000002b700000000000000000000 (by decide)
    (branch 13 0x700000000038000000000740000000002b700000000000000000000 (by decide)
    (branch 14 0x700000000038000000000740000000002b700000000000000000000 (by decide)
    (branch 15 0x700000000038000000000740000000002b700000000000000000000 (by decide)
    (leaf 16 0x700000000038000000000740000000002b700000000000000000000 (by decide) (by decide +kernel))
    (branch 16 0x800000000039000000000740000000002b704000000000000000000 (by decide)
    (leaf 17 0x800000000039000000000740000000002b704000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x90000000c039000000000744000000002b706000000000000000000 (by decide) (by decide +kernel))))
    (leaf 15 0x800000007038000000000748000000002b708000000000000000000 (by decide) (by decide +kernel)))
    (branch 14 0x80000000083a000000000740000000002b710000000000000000000 (by decide)
    (branch 15 0x80000000043a000000000740000000002b710000000000000000000 (by decide)
    (leaf 16 0x80000000023a000000000740000000002b710000000000000000000 (by decide) (by decide +kernel))
    (branch 16 0x90000000023b000000000740000000002b714000000000000000000 (by decide)
    (leaf 17 0x90000000013b000000000740000000002b714000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0xa0000000c13b000000000744000000002b716000000000000000000 (by decide) (by decide +kernel))))
    (leaf 15 0x90000000743a000000000748000000002b718000000000000000000 (by decide) (by decide +kernel)))))))))))))
    (branch 4 0x300000000040000000000600000000002c000000000000000000000 (by decide)
    (branch 5 0x300000000040000000000600000000002c000000000000000000000 (by decide)
    (branch 6 0x300000000040000000000600000000002c000000000000000000000 (by decide)
    (branch 7 0x300000000040000000000600000000002c000000000000000000000 (by decide)
    (branch 8 0x300000000040000000000600000000002c000000000000000000000 (by decide)
    (branch 9 0x300000000040000000000600000000002c000000000000000000000 (by decide)
    (leaf 10 0x300000000040000000000600000000002c000000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x400000000048000000000600000000002c100000000000000000000 (by decide) (by decide +kernel)))
    (branch 9 0x400000000040000000000640000000002c200000000000000000000 (by decide)
    (leaf 10 0x400000000040000000000640000000002c200000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x500000000048000000000640000000002c300000000000000000000 (by decide)
    (leaf 11 0x500000000048000000000640000000002c300000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x600000000148000000000660000000002c380000000000000000000 (by decide) (by decide +kernel)))))
    (branch 8 0x400000000050000000000600000000002c400000000000000000000 (by decide)
    (branch 9 0x400000000050000000000600000000002c400000000000000000000 (by decide)
    (leaf 10 0x400000000050000000000600000000002c400000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x500000000058000000000600000000002c500000000000000000000 (by decide)
    (leaf 11 0x500000000058000000000600000000002c500000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x600000000058000000000620000000002c580000000000000000000 (by decide) (by decide +kernel))))
    (branch 9 0x500000000050000000000640000000002c600000000000000000000 (by decide)
    (branch 10 0x500000000050000000000640000000002c600000000000000000000 (by decide)
    (leaf 11 0x500000000050000000000640000000002c600000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x600000000050000000000660000000002c680000000000000000000 (by decide)
    (leaf 12 0x600000000050000000000660000000002c680000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x700000000854000000000660000000002c6c0000000000000000000 (by decide) (by decide +kernel))))
    (forced 10 0x600000000158000000000640000000002c700000000000000000000 (by decide)
    (branch 11 0x600000000058000000000640000000002c700000000000000000000 (by decide)
    (leaf 12 0x600000000058000000000640000000002c700000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x700000000a5c000000000640000000002c740000000000000000000 (by decide)
    (leaf 13 0x70000000055c000000000640000000002c740000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x80000000155c000000000650000000002c760000000000000000000 (by decide) (by decide +kernel))))))))
    (branch 7 0x400000000440000000000680000000002c800000000000000000000 (by decide)
    (branch 8 0x400000000240000000000680000000002c800000000000000000000 (by decide)
    (forced 9 0x400000000140000000000680000000002c800000000000000000000 (by decide)
    (branch 10 0x400000000040000000000680000000002c800000000000000000000 (by decide)
    (leaf 11 0x400000000040000000000680000000002c800000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000008400000000006a0000000002c880000000000000000000 (by decide) (by decide +kernel))))
    (forced 9 0x5000000001400000000006c0000000002ca00000000000000000000 (by decide)
    (branch 10 0x5000000000400000000006c0000000002ca00000000000000000000 (by decide)
    (branch 11 0x5000000000400000000006c0000000002ca00000000000000000000 (by decide)
    (leaf 12 0x5000000000400000000006c0000000002ca00000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x6000000000440000000006c0000000002ca40000000000000000000 (by decide) (by decide +kernel)))
    (branch 11 0x600000000a400000000006e0000000002ca80000000000000000000 (by decide)
    (leaf 12 0x6000000005400000000006e0000000002ca80000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x7000000005440000000006e0000000002cac0000000000000000000 (by decide) (by decide +kernel))))))
    (branch 8 0x500000000250000000000680000000002cc00000000000000000000 (by decide)
    (forced 9 0x500000000150000000000680000000002cc00000000000000000000 (by decide)
    (branch 10 0x500000000050000000000680000000002cc00000000000000000000 (by decide)
    (leaf 11 0x500000000050000000000680000000002cc00000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x6000000008500000000006a0000000002cc80000000000000000000 (by decide)
    (leaf 12 0x6000000004500000000006a0000000002cc80000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x700000000c540000000006a0000000002ccc0000000000000000000 (by decide) (by decide +kernel)))))
    (forced 9 0x6000000001500000000006c0000000002ce00000000000000000000 (by decide)
    (branch 10 0x6000000000500000000006c0000000002ce00000000000000000000 (by decide)
    (branch 11 0x6000000000500000000006c0000000002ce00000000000000000000 (by decide)
    (branch 12 0x6000000000500000000006c0000000002ce00000000000000000000 (by decide)
    (leaf 13 0x6000000000500000000006c0000000002ce00000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000030500000000006d0000000002ce20000000000000000000 (by decide) (by decide +kernel)))
    (branch 12 0x7000000008540000000006c0000000002ce40000000000000000000 (by decide)
    (leaf 13 0x7000000004540000000006c0000000002ce40000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x8000000034540000000006d0000000002ce60000000000000000000 (by decide) (by decide +kernel))))
    (branch 11 0x700000000a500000000006e0000000002ce80000000000000000000 (by decide)
    (forced 12 0x7000000005500000000006e0000000002ce80000000000000000000 (by decide)
    (branch 13 0x7000000002500000000006e0000000002ce80000000000000000000 (by decide)
    (forced 14 0x7000000001500000000006e0000000002ce80000000000000000000 (by decide)
    (branch 15 0x7000000000500000000006e0000000002ce80000000000000000000 (by decide)
    (leaf 16 0x7000000000500000000006e0000000002ce80000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0x8000000000510000000006e0000000002ce84000000000000000000 (by decide) (by decide +kernel))))
    (leaf 14 0x8000000015520000000006e0000000002ce90000000000000000000 (by decide) (by decide +kernel))))
    (forced 12 0x800000000d540000000006e0000000002cec0000000000000000000 (by decide)
    (branch 13 0x8000000006540000000006e0000000002cec0000000000000000000 (by decide)
    (forced 14 0x8000000003540000000006e0000000002cec0000000000000000000 (by decide)
    (forced 15 0x8000000001540000000006e0000000002cec0000000000000000000 (by decide)
    (branch 16 0x8000000000540000000006e0000000002cec0000000000000000000 (by decide)
    (branch 17 0x8000000000540000000006e0000000002cec0000000000000000000 (by decide)
    (leaf 18 0x8000000000540000000006e0000000002cec0000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0x9000000040548000000006e0000000002cec1000000000000000000 (by decide) (by decide +kernel)))
    (leaf 17 0x9000000090540000000006e4000000002cec2000000000000000000 (by decide) (by decide +kernel)))))
    (forced 14 0x9000000017560000000006e0000000002ced0000000000000000000 (by decide)
    (forced 15 0x900000000b560000000006e0000000002ced0000000000000000000 (by decide)
    (forced 16 0x9000000005560000000006e0000000002ced0000000000000000000 (by decide)
    (branch 17 0x9000000002560000000006e0000000002ced0000000000000000000 (by decide)
    (leaf 18 0x9000000001560000000006e0000000002ced0000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0xa000000041568000000006e0000000002ced1000000000000000000 (by decide) (by decide +kernel))))))))))))))
    (branch 6 0x400000000060000000000600000000002d000000000000000000000 (by decide)
    (branch 7 0x400000000060000000000600000000002d000000000000000000000 (by decide)
    (branch 8 0x400000000060000000000600000000002d000000000000000000000 (by decide)
    (branch 9 0x400000000060000000000600000000002d000000000000000000000 (by decide)
    (branch 10 0x400000000060000000000600000000002d000000000000000000000 (by decide)
    (leaf 11 0x400000000060000000000600000000002d000000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x500000001060000000000620000000002d080000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x500000000068000000000600000000002d100000000000000000000 (by decide)
    (branch 11 0x500000000068000000000600000000002d100000000000000000000 (by decide)
    (leaf 12 0x500000000068000000000600000000002d100000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x60000000006c000000000600000000002d140000000000000000000 (by decide)
    (leaf 13 0x60000000006c000000000600000000002d140000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x70000000006c000000000610000000002d160000000000000000000 (by decide) (by decide +kernel))))
    (branch 11 0x600000001068000000000620000000002d180000000000000000000 (by decide)
    (leaf 12 0x600000000868000000000620000000002d180000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x70000000096c000000000620000000002d1c0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 9 0x500000000460000000000640000000002d200000000000000000000 (by decide)
    (branch 10 0x500000000260000000000640000000002d200000000000000000000 (by decide)
    (leaf 11 0x500000000160000000000640000000002d200000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x600000001160000000000660000000002d280000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x600000000268000000000640000000002d300000000000000000000 (by decide)
    (forced 11 0x600000000168000000000640000000002d300000000000000000000 (by decide)
    (branch 12 0x600000000068000000000640000000002d300000000000000000000 (by decide)
    (leaf 13 0x600000000068000000000640000000002d300000000000000000000 (by decide) (by decide +kernel))
    (branch 13 0x700000000068000000000650000000002d320000000000000000000 (by decide)
    (leaf 14 0x700000000068000000000650000000002d320000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x80000000186a000000000650000000002d330000000000000000000 (by decide) (by decide +kernel)))))
    (forced 11 0x700000001168000000000660000000002d380000000000000000000 (by decide)
    (branch 12 0x700000000868000000000660000000002d380000000000000000000 (by decide)
    (branch 13 0x700000000468000000000660000000002d380000000000000000000 (by decide)
    (leaf 14 0x700000000268000000000660000000002d380000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x800000001a6a000000000660000000002d390000000000000000000 (by decide) (by decide +kernel)))
    (branch 13 0x800000000668000000000670000000002d3a0000000000000000000 (by decide)
    (leaf 14 0x800000000368000000000670000000002d3a0000000000000000000 (by decide) (by decide +kernel))
    (forced 14 0x900000001b6a000000000670000000002d3b0000000000000000000 (by decide)
    (forced 15 0x900000000d6a000000000670000000002d3b0000000000000000000 (by decide)
    (branch 16 0x90000000066a000000000670000000002d3b0000000000000000000 (by decide)
    (leaf 17 0x90000000036a000000000670000000002d3b0000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0xa0000000cf6a000000000674000000002d3b2000000000000000000 (by decide) (by decide +kernel)))))))))))
    (branch 8 0x500000000270000000000600000000002d400000000000000000000 (by decide)
    (forced 9 0x500000000170000000000600000000002d400000000000000000000 (by decide)
    (branch 10 0x500000000070000000000600000000002d400000000000000000000 (by decide)
    (branch 11 0x500000000070000000000600000000002d400000000000000000000 (by decide)
    (leaf 12 0x500000000070000000000600000000002d400000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x600000000874000000000600000000002d440000000000000000000 (by decide) (by decide +kernel)))
    (branch 11 0x600000001070000000000620000000002d480000000000000000000 (by decide)
    (leaf 12 0x600000000870000000000620000000002d480000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x700000000874000000000620000000002d4c0000000000000000000 (by decide)
    (leaf 13 0x700000000474000000000620000000002d4c0000000000000000000 (by decide) (by decide +kernel))
    (forced 13 0x800000001574000000000630000000002d4e0000000000000000000 (by decide)
    (branch 14 0x800000000a74000000000630000000002d4e0000000000000000000 (by decide)
    (leaf 15 0x800000000574000000000630000000002d4e0000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x900000004774000000000638000000002d4e8000000000000000000 (by decide) (by decide +kernel))))))))
    (forced 9 0x600000000570000000000640000000002d600000000000000000000 (by decide)
    (branch 10 0x600000000270000000000640000000002d600000000000000000000 (by decide)
    (forced 11 0x600000000170000000000640000000002d600000000000000000000 (by decide)
    (branch 12 0x600000000070000000000640000000002d600000000000000000000 (by decide)
    (leaf 13 0x600000000070000000000640000000002d600000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x700000001070000000000650000000002d620000000000000000000 (by decide) (by decide +kernel))))
    (forced 11 0x700000001170000000000660000000002d680000000000000000000 (by decide)
    (branch 12 0x700000000870000000000660000000002d680000000000000000000 (by decide)
    (leaf 13 0x700000000470000000000660000000002d680000000000000000000 (by decide) (by decide +kernel))
    (branch 13 0x800000001670000000000670000000002d6a0000000000000000000 (by decide)
    (forced 14 0x800000000b70000000000670000000002d6a0000000000000000000 (by decide)
    (forced 15 0x800000000570000000000670000000002d6a0000000000000000000 (by decide)
    (branch 16 0x800000000270000000000670000000002d6a0000000000000000000 (by decide)
    (leaf 17 0x800000000170000000000670000000002d6a0000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x900000008970000000000674000000002d6a2000000000000000000 (by decide) (by decide +kernel)))))
    (forced 14 0x900000001f72000000000670000000002d6b0000000000000000000 (by decide)
    (forced 15 0x900000000f72000000000670000000002d6b0000000000000000000 (by decide)
    (forced 16 0x900000000772000000000670000000002d6b0000000000000000000 (by decide)
    (forced 17 0x900000000372000000000670000000002d6b0000000000000000000 (by decide)
    (forced 18 0x900000000172000000000670000000002d6b0000000000000000000 (by decide)
    (branch 19 0x900000000072000000000670000000002d6b0000000000000000000 (by decide)
    (leaf 20 0x900000000072000000000670000000002d6b0000000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xa00000006072400000000670000000002d6b0400000000000000000 (by decide) (by decide +kernel)))))))))))))))
    (branch 7 0x500000000460000000000680000000002d800000000000000000000 (by decide)
    (branch 8 0x500000000260000000000680000000002d800000000000000000000 (by decide)
    (forced 9 0x500000000160000000000680000000002d800000000000000000000 (by decide)
    (branch 10 0x500000000060000000000680000000002d800000000000000000000 (by decide)
    (branch 11 0x500000000060000000000680000000002d800000000000000000000 (by decide)
    (branch 12 0x500000000060000000000680000000002d800000000000000000000 (by decide)
    (leaf 13 0x500000000060000000000680000000002d800000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x600000002060000000000690000000002d820000000000000000000 (by decide) (by decide +kernel)))
    (branch 12 0x600000000064000000000680000000002d840000000000000000000 (by decide)
    (leaf 13 0x600000000064000000000680000000002d840000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x700000002064000000000690000000002d860000000000000000000 (by decide) (by decide +kernel))))
    (branch 11 0x6000000018600000000006a0000000002d880000000000000000000 (by decide)
    (leaf 12 0x600000000c600000000006a0000000002d880000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x700000000c640000000006a0000000002d8c0000000000000000000 (by decide) (by decide +kernel)))))
    (forced 9 0x6000000005600000000006c0000000002da00000000000000000000 (by decide)
    (branch 10 0x6000000002600000000006c0000000002da00000000000000000000 (by decide)
    (forced 11 0x6000000001600000000006c0000000002da00000000000000000000 (by decide)
    (branch 12 0x6000000000600000000006c0000000002da00000000000000000000 (by decide)
    (branch 13 0x6000000000600000000006c0000000002da00000000000000000000 (by decide)
    (leaf 14 0x6000000000600000000006c0000000002da00000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x7000000010620000000006c0000000002da10000000000000000000 (by decide) (by decide +kernel)))
    (branch 13 0x7000000020600000000006d0000000002da20000000000000000000 (by decide)
    (branch 14 0x7000000010600000000006d0000000002da20000000000000000000 (by decide)
    (leaf 15 0x7000000008600000000006d0000000002da20000000000000000000 (by decide) (by decide +kernel))
    (branch 15 0x8000000028600000000006d8000000002da28000000000000000000 (by decide)
    (leaf 16 0x8000000014600000000006d8000000002da28000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0x9000000014610000000006d8000000002da2c000000000000000000 (by decide) (by decide +kernel))))
    (branch 14 0x8000000010620000000006d0000000002da30000000000000000000 (by decide)
    (branch 15 0x8000000008620000000006d0000000002da30000000000000000000 (by decide)
    (leaf 16 0x8000000004620000000006d0000000002da30000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0x9000000004630000000006d0000000002da34000000000000000000 (by decide) (by decide +kernel)))
    (forced 15 0x9000000029620000000006d8000000002da38000000000000000000 (by decide)
    (branch 16 0x9000000014620000000006d8000000002da38000000000000000000 (by decide)
    (leaf 17 0x900000000a620000000006d8000000002da38000000000000000000 (by decide) (by decide +kernel))
    (branch 17 0xa00000008a620000000006dc000000002da3a000000000000000000 (by decide)
    (leaf 18 0xa000000045620000000006dc000000002da3a000000000000000000 (by decide) (by decide +kernel))
    (forced 18 0xb000000045628000000006dc000000002da3b000000000000000000 (by decide)
    (branch 19 0xb000000022628000000006dc000000002da3b000000000000000000 (by decide)
    (leaf 20 0xb000000011628000000006dc000000002da3b000000000000000000 (by decide) (by decide +kernel))
    (forced 20 0xc00000005562c000000006dc000000002da3b400000000000000000 (by decide)
    (branch 21 0xc00000002a62c000000006dc000000002da3b400000000000000000 (by decide)
    (leaf 22 0xc00000001562c000000006dc000000002da3b400000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xd00000019f62e000000006dc000000002da3b500000000000000000 (by decide) (by decide +kernel)))))))))))))
    (leaf 11 0x700000001b600000000006e0000000002da80000000000000000000 (by decide) (by decide +kernel)))))
    (forced 8 0x600000000370000000000680000000002dc00000000000000000000 (by decide)
    (forced 9 0x600000000170000000000680000000002dc00000000000000000000 (by decide)
    (branch 10 0x600000000070000000000680000000002dc00000000000000000000 (by decide)
    (branch 11 0x600000000070000000000680000000002dc00000000000000000000 (by decide)
    (branch 12 0x600000000070000000000680000000002dc00000000000000000000 (by decide)
    (branch 13 0x600000000070000000000680000000002dc00000000000000000000 (by decide)
    (leaf 14 0x600000000070000000000680000000002dc00000000000000000000 (by decide) (by decide +kernel))
    (branch 14 0x700000000072000000000680000000002dc10000000000000000000 (by decide)
    (leaf 15 0x700000000072000000000680000000002dc10000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x800000004072000000000688000000002dc18000000000000000000 (by decide) (by decide +kernel))))
    (branch 13 0x700000003070000000000690000000002dc20000000000000000000 (by decide)
    (leaf 14 0x700000001870000000000690000000002dc20000000000000000000 (by decide) (by decide +kernel))
    (branch 14 0x800000001872000000000690000000002dc30000000000000000000 (by decide)
    (leaf 15 0x800000000c72000000000690000000002dc30000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x900000004d72000000000698000000002dc38000000000000000000 (by decide) (by decide +kernel)))))
    (branch 12 0x700000000874000000000680000000002dc40000000000000000000 (by decide)
    (branch 13 0x700000000474000000000680000000002dc40000000000000000000 (by decide)
    (leaf 14 0x700000000274000000000680000000002dc40000000000000000000 (by decide) (by decide +kernel))
    (branch 14 0x800000000276000000000680000000002dc50000000000000000000 (by decide)
    (leaf 15 0x800000000176000000000680000000002dc50000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x900000004176000000000688000000002dc58000000000000000000 (by decide) (by decide +kernel))))
    (branch 13 0x800000003474000000000690000000002dc60000000000000000000 (by decide)
    (branch 14 0x800000001a74000000000690000000002dc60000000000000000000 (by decide)
    (leaf 15 0x800000000d74000000000690000000002dc60000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x900000004d74000000000698000000002dc68000000000000000000 (by decide) (by decide +kernel)))
    (leaf 14 0x900000001b76000000000690000000002dc70000000000000000000 (by decide) (by decide +kernel)))))
    (branch 11 0x7000000018700000000006a0000000002dc80000000000000000000 (by decide)
    (branch 12 0x700000000c700000000006a0000000002dc80000000000000000000 (by decide)
    (branch 13 0x7000000006700000000006a0000000002dc80000000000000000000 (by decide)
    (leaf 14 0x7000000003700000000006a0000000002dc80000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x8000000007720000000006a0000000002dc90000000000000000000 (by decide) (by decide +kernel)))
    (branch 13 0x8000000036700000000006b0000000002dca0000000000000000000 (by decide)
    (leaf 14 0x800000001b700000000006b0000000002dca0000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x900000001f720000000006b0000000002dcb0000000000000000000 (by decide) (by decide +kernel))))
    (branch 12 0x800000000c740000000006a0000000002dcc0000000000000000000 (by decide)
    (branch 13 0x8000000006740000000006a0000000002dcc0000000000000000000 (by decide)
    (forced 14 0x8000000003740000000006a0000000002dcc0000000000000000000 (by decide)
    (forced 15 0x8000000001740000000006a0000000002dcc0000000000000000000 (by decide)
    (branch 16 0x8000000000740000000006a0000000002dcc0000000000000000000 (by decide)
    (leaf 17 0x8000000000740000000006a0000000002dcc0000000000000000000 (by decide) (by decide +kernel))
    (branch 17 0x9000000010740000000006a4000000002dcc2000000000000000000 (by decide)
    (branch 18 0x9000000008740000000006a4000000002dcc2000000000000000000 (by decide)
    (leaf 19 0x9000000004740000000006a4000000002dcc2000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xa000000084740000000006a6000000002dcc2800000000000000000 (by decide) (by decide +kernel)))
    (leaf 18 0xa000000068748000000006a4000000002dcc3000000000000000000 (by decide) (by decide +kernel))))))
    (forced 14 0x9000000007760000000006a0000000002dcd0000000000000000000 (by decide)
    (forced 15 0x9000000003760000000006a0000000002dcd0000000000000000000 (by decide)
    (forced 16 0x9000000001760000000006a0000000002dcd0000000000000000000 (by decide)
    (branch 17 0x9000000000760000000006a0000000002dcd0000000000000000000 (by decide)
    (branch 18 0x9000000000760000000006a0000000002dcd0000000000000000000 (by decide)
    (leaf 19 0x9000000000760000000006a0000000002dcd0000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xa000000080760000000006a2000000002dcd0800000000000000000 (by decide) (by decide +kernel)))
    (leaf 18 0xa000000060768000000006a0000000002dcd1000000000000000000 (by decide) (by decide +kernel)))))))
    (forced 13 0x9000000037740000000006b0000000002dce0000000000000000000 (by decide)
    (forced 14 0x900000001b740000000006b0000000002dce0000000000000000000 (by decide)
    (forced 15 0x900000000d740000000006b0000000002dce0000000000000000000 (by decide)
    (branch 16 0x9000000006740000000006b0000000002dce0000000000000000000 (by decide)
    (forced 17 0x9000000003740000000006b0000000002dce0000000000000000000 (by decide)
    (forced 18 0x9000000001740000000006b0000000002dce0000000000000000000 (by decide)
    (branch 19 0x9000000000740000000006b0000000002dce0000000000000000000 (by decide)
    (branch 20 0x9000000000740000000006b0000000002dce0000000000000000000 (by decide)
    (branch 21 0x9000000000740000000006b0000000002dce0000000000000000000 (by decide)
    (leaf 22 0x9000000000740000000006b0000000002dce0000000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xa000000100742000000006b0000000002dce0100000000000000000 (by decide) (by decide +kernel)))
    (branch 21 0xa000000300740000000006b1000000002dce0200000000000000000 (by decide)
    (leaf 22 0xa000000180740000000006b1000000002dce0200000000000000000 (by decide) (by decide +kernel))
    (branch 22 0xb000000180742000000006b1000000002dce0300000000000000000 (by decide)
    (branch 23 0xb0000000c0742000000006b1000000002dce0300000000000000000 (by decide)
    (leaf 24 0xb000000060742000000006b1000000002dce0300000000000000000 (by decide) (by decide +kernel))
    (leaf 24 0xc000000060743000000006b1000000002dce0340000000000000000 (by decide) (by decide +kernel)))
    (leaf 23 0xc0000006c1742000000006b1800000002dce0380000000000000000 (by decide) (by decide +kernel)))))
    (leaf 20 0xa0000000c0744000000006b0000000002dce0400000000000000000 (by decide) (by decide +kernel)))))
    (forced 17 0xa000000013740000000006b4000000002dce2000000000000000000 (by decide)
    (forced 18 0xa000000009740000000006b4000000002dce2000000000000000000 (by decide)
    (branch 19 0xa000000004740000000006b4000000002dce2000000000000000000 (by decide)
    (branch 20 0xa000000002740000000006b4000000002dce2000000000000000000 (by decide)
    (leaf 21 0xa000000001740000000006b4000000002dce2000000000000000000 (by decide) (by decide +kernel))
    (forced 21 0xb000000309740000000006b5000000002dce2200000000000000000 (by decide)
    (branch 22 0xb000000184740000000006b5000000002dce2200000000000000000 (by decide)
    (branch 23 0xb0000000c2740000000006b5000000002dce2200000000000000000 (by decide)
    (leaf 24 0xb000000061740000000006b5000000002dce2200000000000000000 (by decide) (by decide +kernel))
    (forced 24 0xc000000061741000000006b5000000002dce2240000000000000000 (by decide)
    (leaf 25 0xc000000030741000000006b5000000002dce2240000000000000000 (by decide) (by decide +kernel))))
    (leaf 23 0xc0000006e2740000000006b5800000002dce2280000000000000000 (by decide) (by decide +kernel)))))
    (leaf 20 0xb0000000c2744000000006b4000000002dce2400000000000000000 (by decide) (by decide +kernel)))))))))))))))))
    (forced 5 0x400000000340000000000700000000002e000000000000000000000 (by decide)
    (forced 6 0x400000000140000000000700000000002e000000000000000000000 (by decide)
    (branch 7 0x400000000040000000000700000000002e000000000000000000000 (by decide)
    (branch 8 0x400000000040000000000700000000002e000000000000000000000 (by decide)
    (branch 9 0x400000000040000000000700000000002e000000000000000000000 (by decide)
    (branch 10 0x400000000040000000000700000000002e000000000000000000000 (by decide)
    (leaf 11 0x400000000040000000000700000000002e000000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x500000000040000000000720000000002e080000000000000000000 (by decide)
    (leaf 12 0x500000000040000000000720000000002e080000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x600000000044000000000720000000002e0c0000000000000000000 (by decide) (by decide +kernel))))
    (branch 10 0x500000000048000000000700000000002e100000000000000000000 (by decide)
    (branch 11 0x500000000048000000000700000000002e100000000000000000000 (by decide)
    (leaf 12 0x500000000048000000000700000000002e100000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x60000000004c000000000700000000002e140000000000000000000 (by decide)
    (leaf 13 0x60000000004c000000000700000000002e140000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x70000000004c000000000710000000002e160000000000000000000 (by decide) (by decide +kernel))))
    (branch 11 0x600000000048000000000720000000002e180000000000000000000 (by decide)
    (branch 12 0x600000000048000000000720000000002e180000000000000000000 (by decide)
    (leaf 13 0x600000000048000000000720000000002e180000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x700000000048000000000730000000002e1a0000000000000000000 (by decide) (by decide +kernel)))
    (leaf 12 0x70000000014c000000000720000000002e1c0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 9 0x500000000840000000000740000000002e200000000000000000000 (by decide)
    (branch 10 0x500000000440000000000740000000002e200000000000000000000 (by decide)
    (leaf 11 0x500000000240000000000740000000002e200000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x600000000240000000000760000000002e280000000000000000000 (by decide)
    (leaf 12 0x600000000140000000000760000000002e280000000000000000000 (by decide) (by decide +kernel))
    (forced 12 0x700000000144000000000760000000002e2c0000000000000000000 (by decide)
    (branch 13 0x700000000044000000000760000000002e2c0000000000000000000 (by decide)
    (leaf 14 0x700000000044000000000760000000002e2c0000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x800000001046000000000760000000002e2d0000000000000000000 (by decide) (by decide +kernel))))))
    (branch 10 0x600000000448000000000740000000002e300000000000000000000 (by decide)
    (branch 11 0x600000000248000000000740000000002e300000000000000000000 (by decide)
    (leaf 12 0x600000000148000000000740000000002e300000000000000000000 (by decide) (by decide +kernel))
    (forced 12 0x70000000014c000000000740000000002e340000000000000000000 (by decide)
    (branch 13 0x70000000004c000000000740000000002e340000000000000000000 (by decide)
    (leaf 14 0x70000000004c000000000740000000002e340000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x80000000124e000000000740000000002e350000000000000000000 (by decide) (by decide +kernel)))))
    (forced 11 0x700000000348000000000760000000002e380000000000000000000 (by decide)
    (forced 12 0x700000000148000000000760000000002e380000000000000000000 (by decide)
    (branch 13 0x700000000048000000000760000000002e380000000000000000000 (by decide)
    (leaf 14 0x700000000048000000000760000000002e380000000000000000000 (by decide) (by decide +kernel))
    (branch 14 0x80000000104a000000000760000000002e390000000000000000000 (by decide)
    (leaf 15 0x80000000084a000000000760000000002e390000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x90000000384a000000000768000000002e398000000000000000000 (by decide) (by decide +kernel)))))))))
    (branch 8 0x500000000050000000000700000000002e400000000000000000000 (by decide)
    (branch 9 0x500000000050000000000700000000002e400000000000000000000 (by decide)
    (branch 10 0x500000000050000000000700000000002e400000000000000000000 (by decide)
    (branch 11 0x500000000050000000000700000000002e400000000000000000000 (by decide)
    (leaf 12 0x500000000050000000000700000000002e400000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x600000000854000000000700000000002e440000000000000000000 (by decide) (by decide +kernel)))
    (branch 11 0x600000000450000000000720000000002e480000000000000000000 (by decide)
    (leaf 12 0x600000000250000000000720000000002e480000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x700000000a54000000000720000000002e4c0000000000000000000 (by decide)
    (leaf 13 0x700000000554000000000720000000002e4c0000000000000000000 (by decide) (by decide +kernel))
    (forced 13 0x800000001554000000000730000000002e4e0000000000000000000 (by decide)
    (branch 14 0x800000000a54000000000730000000002e4e0000000000000000000 (by decide)
    (leaf 15 0x800000000554000000000730000000002e4e0000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x900000004754000000000738000000002e4e8000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 10 0x600000000058000000000700000000002e500000000000000000000 (by decide)
    (branch 11 0x600000000058000000000700000000002e500000000000000000000 (by decide)
    (branch 12 0x600000000058000000000700000000002e500000000000000000000 (by decide)
    (branch 13 0x600000000058000000000700000000002e500000000000000000000 (by decide)
    (leaf 14 0x600000000058000000000700000000002e500000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x70000000005a000000000700000000002e510000000000000000000 (by decide) (by decide +kernel)))
    (branch 13 0x700000001058000000000710000000002e520000000000000000000 (by decide)
    (leaf 14 0x700000000858000000000710000000002e520000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x80000000085a000000000710000000002e530000000000000000000 (by decide) (by decide +kernel))))
    (branch 12 0x700000000a5c000000000700000000002e540000000000000000000 (by decide)
    (leaf 13 0x70000000055c000000000700000000002e540000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x80000000155c000000000710000000002e560000000000000000000 (by decide) (by decide +kernel))))
    (branch 11 0x700000000458000000000720000000002e580000000000000000000 (by decide)
    (branch 12 0x700000000258000000000720000000002e580000000000000000000 (by decide)
    (leaf 13 0x700000000158000000000720000000002e580000000000000000000 (by decide) (by decide +kernel))
    (forced 13 0x800000001158000000000730000000002e5a0000000000000000000 (by decide)
    (branch 14 0x800000000858000000000730000000002e5a0000000000000000000 (by decide)
    (leaf 15 0x800000000458000000000730000000002e5a0000000000000000000 (by decide) (by decide +kernel))
    (branch 15 0x900000005658000000000738000000002e5a8000000000000000000 (by decide)
    (leaf 16 0x900000002b58000000000738000000002e5a8000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0xa00000002f59000000000738000000002e5ac000000000000000000 (by decide) (by decide +kernel))))))
    (forced 12 0x800000000b5c000000000720000000002e5c0000000000000000000 (by decide)
    (forced 13 0x80000000055c000000000720000000002e5c0000000000000000000 (by decide)
    (branch 14 0x80000000025c000000000720000000002e5c0000000000000000000 (by decide)
    (forced 15 0x80000000015c000000000720000000002e5c0000000000000000000 (by decide)
    (branch 16 0x80000000005c000000000720000000002e5c0000000000000000000 (by decide)
    (branch 17 0x80000000005c000000000720000000002e5c0000000000000000000 (by decide)
    (leaf 18 0x80000000005c000000000720000000002e5c0000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0x90000000405c800000000720000000002e5c1000000000000000000 (by decide) (by decide +kernel)))
    (leaf 17 0x90000000605c000000000724000000002e5c2000000000000000000 (by decide) (by decide +kernel))))
    (leaf 15 0x90000000515c000000000728000000002e5c8000000000000000000 (by decide) (by decide +kernel))))))))
    (branch 9 0x600000000850000000000740000000002e600000000000000000000 (by decide)
    (branch 10 0x600000000450000000000740000000002e600000000000000000000 (by decide)
    (branch 11 0x600000000250000000000740000000002e600000000000000000000 (by decide)
    (leaf 12 0x600000000150000000000740000000002e600000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x700000000954000000000740000000002e640000000000000000000 (by decide) (by decide +kernel)))
    (branch 11 0x700000000650000000000760000000002e680000000000000000000 (by decide)
    (forced 12 0x700000000350000000000760000000002e680000000000000000000 (by decide)
    (forced 13 0x700000000150000000000760000000002e680000000000000000000 (by decide)
    (branch 14 0x700000000050000000000760000000002e680000000000000000000 (by decide)
    (leaf 15 0x700000000050000000000760000000002e680000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x800000006050000000000768000000002e688000000000000000000 (by decide) (by decide +kernel)))))
    (forced 12 0x800000000b54000000000760000000002e6c0000000000000000000 (by decide)
    (forced 13 0x800000000554000000000760000000002e6c0000000000000000000 (by decide)
    (branch 14 0x800000000254000000000760000000002e6c0000000000000000000 (by decide)
    (forced 15 0x800000000154000000000760000000002e6c0000000000000000000 (by decide)
    (branch 16 0x800000000054000000000760000000002e6c0000000000000000000 (by decide)
    (leaf 17 0x800000000054000000000760000000002e6c0000000000000000000 (by decide) (by decide +kernel))
    (branch 17 0x90000000a054000000000764000000002e6c2000000000000000000 (by decide)
    (leaf 18 0x900000005054000000000764000000002e6c2000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0xa00000005054800000000764000000002e6c3000000000000000000 (by decide) (by decide +kernel)))))
    (leaf 15 0x900000006554000000000768000000002e6c8000000000000000000 (by decide) (by decide +kernel)))))))
    (forced 10 0x700000000558000000000740000000002e700000000000000000000 (by decide)
    (branch 11 0x700000000258000000000740000000002e700000000000000000000 (by decide)
    (forced 12 0x700000000158000000000740000000002e700000000000000000000 (by decide)
    (branch 13 0x700000000058000000000740000000002e700000000000000000000 (by decide)
    (branch 14 0x700000000058000000000740000000002e700000000000000000000 (by decide)
    (branch 15 0x700000000058000000000740000000002e700000000000000000000 (by decide)
    (leaf 16 0x700000000058000000000740000000002e700000000000000000000 (by decide) (by decide +kernel))
    (branch 16 0x800000002059000000000740000000002e704000000000000000000 (by decide)
    (branch 17 0x800000001059000000000740000000002e704000000000000000000 (by decide)
    (leaf 18 0x800000000859000000000740000000002e704000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0x900000000859800000000740000000002e705000000000000000000 (by decide) (by decide +kernel)))
    (leaf 17 0x90000000d059000000000744000000002e706000000000000000000 (by decide) (by decide +kernel))))
    (leaf 15 0x800000007058000000000748000000002e708000000000000000000 (by decide) (by decide +kernel)))
    (branch 14 0x80000000105a000000000740000000002e710000000000000000000 (by decide)
    (leaf 15 0x80000000085a000000000740000000002e710000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x90000000785a000000000748000000002e718000000000000000000 (by decide) (by decide +kernel)))))
    (forced 12 0x800000000b5c000000000740000000002e740000000000000000000 (by decide)
    (forced 13 0x80000000055c000000000740000000002e740000000000000000000 (by decide)
    (branch 14 0x80000000025c000000000740000000002e740000000000000000000 (by decide)
    (forced 15 0x80000000015c000000000740000000002e740000000000000000000 (by decide)
    (branch 16 0x80000000005c000000000740000000002e740000000000000000000 (by decide)
    (branch 17 0x80000000005c000000000740000000002e740000000000000000000 (by decide)
    (branch 18 0x80000000005c000000000740000000002e740000000000000000000 (by decide)
    (leaf 19 0x80000000005c000000000740000000002e740000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0x90000001405c000000000742000000002e740800000000000000000 (by decide) (by decide +kernel)))
    (branch 18 0x90000000005c800000000740000000002e741000000000000000000 (by decide)
    (branch 19 0x90000000005c800000000740000000002e741000000000000000000 (by decide)
    (leaf 20 0x90000000005c800000000740000000002e741000000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xa0000000805cc00000000740000000002e741400000000000000000 (by decide) (by decide +kernel)))
    (branch 19 0xa0000001405c800000000742000000002e741800000000000000000 (by decide)
    (leaf 20 0xa0000000a05c800000000742000000002e741800000000000000000 (by decide) (by decide +kernel))
    (forced 20 0xb0000000a15cc00000000742000000002e741c00000000000000000 (by decide)
    (branch 21 0xb0000000505cc00000000742000000002e741c00000000000000000 (by decide)
    (leaf 22 0xb0000000285cc00000000742000000002e741c00000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xc00000002a5ce00000000742000000002e741d00000000000000000 (by decide) (by decide +kernel)))))))
    (leaf 17 0x90000000c05c000000000744000000002e742000000000000000000 (by decide) (by decide +kernel))))
    (leaf 15 0x90000000755c000000000748000000002e748000000000000000000 (by decide) (by decide +kernel)))))))))))))))
    (branch 2 0x2000000000800000000004000000000030000000000000000000000 (by decide)
    (branch 3 0x2000000000800000000004000000000030000000000000000000000 (by decide)
    (branch 4 0x2000000000800000000004000000000030000000000000000000000 (by decide)
    (branch 5 0x2000000000800000000004000000000030000000000000000000000 (by decide)
    (branch 6 0x2000000000800000000004000000000030000000000000000000000 (by decide)
    (branch 7 0x2000000000800000000004000000000030000000000000000000000 (by decide)
    (leaf 8 0x2000000000800000000004000000000030000000000000000000000 (by decide) (by decide +kernel))
    (branch 8 0x3000000000900000000004000000000030400000000000000000000 (by decide)
    (leaf 9 0x3000000000900000000004000000000030400000000000000000000 (by decide) (by decide +kernel))
    (leaf 9 0x4000000000900000000004400000000030600000000000000000000 (by decide) (by decide +kernel))))
    (branch 7 0x3000000000800000000004800000000030800000000000000000000 (by decide)
    (branch 8 0x3000000000800000000004800000000030800000000000000000000 (by decide)
    (leaf 9 0x3000000000800000000004800000000030800000000000000000000 (by decide) (by decide +kernel))
    (branch 9 0x4000000000800000000004c00000000030a00000000000000000000 (by decide)
    (leaf 10 0x4000000000800000000004c00000000030a00000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x5000000000880000000004c00000000030b00000000000000000000 (by decide) (by decide +kernel))))
    (branch 8 0x4000000000900000000004800000000030c00000000000000000000 (by decide)
    (branch 9 0x4000000000900000000004800000000030c00000000000000000000 (by decide)
    (leaf 10 0x4000000000900000000004800000000030c00000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x5000000000980000000004800000000030d00000000000000000000 (by decide)
    (leaf 11 0x5000000000980000000004800000000030d00000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x6000000000980000000004a00000000030d80000000000000000000 (by decide) (by decide +kernel))))
    (forced 9 0x5000000001900000000004c00000000030e00000000000000000000 (by decide)
    (branch 10 0x5000000000900000000004c00000000030e00000000000000000000 (by decide)
    (leaf 11 0x5000000000900000000004c00000000030e00000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x6000000002900000000004e00000000030e80000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 6 0x3000000000a00000000004000000000031000000000000000000000 (by decide)
    (branch 7 0x3000000000a00000000004000000000031000000000000000000000 (by decide)
    (branch 8 0x3000000000a00000000004000000000031000000000000000000000 (by decide)
    (leaf 9 0x3000000000a00000000004000000000031000000000000000000000 (by decide) (by decide +kernel))
    (leaf 9 0x4000000000a00000000004400000000031200000000000000000000 (by decide) (by decide +kernel)))
    (branch 8 0x4000000000b00000000004000000000031400000000000000000000 (by decide)
    (branch 9 0x4000000000b00000000004000000000031400000000000000000000 (by decide)
    (leaf 10 0x4000000000b00000000004000000000031400000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x500000000ab80000000004000000000031500000000000000000000 (by decide) (by decide +kernel)))
    (branch 9 0x5000000000b00000000004400000000031600000000000000000000 (by decide)
    (branch 10 0x5000000000b00000000004400000000031600000000000000000000 (by decide)
    (leaf 11 0x5000000000b00000000004400000000031600000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x6000000010b00000000004600000000031680000000000000000000 (by decide)
    (leaf 12 0x6000000008b00000000004600000000031680000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x700000000cb400000000046000000000316c0000000000000000000 (by decide) (by decide +kernel))))
    (leaf 10 0x600000000bb80000000004400000000031700000000000000000000 (by decide) (by decide +kernel)))))
    (branch 7 0x4000000000a00000000004800000000031800000000000000000000 (by decide)
    (branch 8 0x4000000000a00000000004800000000031800000000000000000000 (by decide)
    (branch 9 0x4000000000a00000000004800000000031800000000000000000000 (by decide)
    (leaf 10 0x4000000000a00000000004800000000031800000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x5000000008a80000000004800000000031900000000000000000000 (by decide) (by decide +kernel)))
    (branch 9 0x5000000000a00000000004c00000000031a00000000000000000000 (by decide)
    (branch 10 0x5000000000a00000000004c00000000031a00000000000000000000 (by decide)
    (leaf 11 0x5000000000a00000000004c00000000031a00000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x6000000012a00000000004e00000000031a80000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x6000000008a80000000004c00000000031b00000000000000000000 (by decide)
    (branch 11 0x6000000004a80000000004c00000000031b00000000000000000000 (by decide)
    (leaf 12 0x6000000002a80000000004c00000000031b00000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x7000000016ac0000000004c00000000031b40000000000000000000 (by decide) (by decide +kernel)))
    (forced 11 0x7000000017a80000000004e00000000031b80000000000000000000 (by decide)
    (forced 12 0x700000000ba80000000004e00000000031b80000000000000000000 (by decide)
    (forced 13 0x7000000005a80000000004e00000000031b80000000000000000000 (by decide)
    (branch 14 0x7000000002a80000000004e00000000031b80000000000000000000 (by decide)
    (leaf 15 0x7000000001a80000000004e00000000031b80000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x8000000009a80000000004e80000000031b88000000000000000000 (by decide) (by decide +kernel)))))))))
    (forced 8 0x5000000001b00000000004800000000031c00000000000000000000 (by decide)
    (branch 9 0x5000000000b00000000004800000000031c00000000000000000000 (by decide)
    (branch 10 0x5000000000b00000000004800000000031c00000000000000000000 (by decide)
    (leaf 11 0x5000000000b00000000004800000000031c00000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x6000000010b00000000004a00000000031c80000000000000000000 (by decide)
    (leaf 12 0x6000000008b00000000004a00000000031c80000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x7000000018b40000000004a00000000031cc0000000000000000000 (by decide) (by decide +kernel))))
    (branch 10 0x600000000ab80000000004800000000031d00000000000000000000 (by decide)
    (leaf 11 0x6000000005b80000000004800000000031d00000000000000000000 (by decide) (by decide +kernel))
    (forced 11 0x7000000015b80000000004a00000000031d80000000000000000000 (by decide)
    (branch 12 0x700000000ab80000000004a00000000031d80000000000000000000 (by decide)
    (forced 13 0x7000000005b80000000004a00000000031d80000000000000000000 (by decide)
    (branch 14 0x7000000002b80000000004a00000000031d80000000000000000000 (by decide)
    (leaf 15 0x7000000001b80000000004a00000000031d80000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x8000000049b80000000004a80000000031d88000000000000000000 (by decide) (by decide +kernel))))
    (forced 13 0x8000000025b80000000004b00000000031da0000000000000000000 (by decide)
    (branch 14 0x8000000012b80000000004b00000000031da0000000000000000000 (by decide)
    (forced 15 0x8000000009b80000000004b00000000031da0000000000000000000 (by decide)
    (branch 16 0x8000000004b80000000004b00000000031da0000000000000000000 (by decide)
    (leaf 17 0x8000000002b80000000004b00000000031da0000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x9000000002b80000000004b40000000031da2000000000000000000 (by decide) (by decide +kernel))))
    (leaf 15 0x900000004bb80000000004b80000000031da8000000000000000000 (by decide) (by decide +kernel))))))))))))
    (branch 5 0x3000000000800000000005000000000032000000000000000000000 (by decide)
    (branch 6 0x3000000000800000000005000000000032000000000000000000000 (by decide)
    (branch 7 0x3000000000800000000005000000000032000000000000000000000 (by decide)
    (branch 8 0x3000000000800000000005000000000032000000000000000000000 (by decide)
    (branch 9 0x3000000000800000000005000000000032000000000000000000000 (by decide)
    (leaf 10 0x3000000000800000000005000000000032000000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x4000000000880000000005000000000032100000000000000000000 (by decide) (by decide +kernel)))
    (leaf 9 0x4000000008800000000005400000000032200000000000000000000 (by decide) (by decide +kernel)))
    (branch 8 0x4000000004900000000005000000000032400000000000000000000 (by decide)
    (branch 9 0x4000000002900000000005000000000032400000000000000000000 (by decide)
    (leaf 10 0x4000000001900000000005000000000032400000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x5000000001980000000005000000000032500000000000000000000 (by decide) (by decide +kernel)))
    (leaf 9 0x500000000a900000000005400000000032600000000000000000000 (by decide) (by decide +kernel))))
    (branch 7 0x4000000000800000000005800000000032800000000000000000000 (by decide)
    (branch 8 0x4000000000800000000005800000000032800000000000000000000 (by decide)
    (branch 9 0x4000000000800000000005800000000032800000000000000000000 (by decide)
    (branch 10 0x4000000000800000000005800000000032800000000000000000000 (by decide)
    (leaf 11 0x4000000000800000000005800000000032800000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000000800000000005a00000000032880000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x5000000000880000000005800000000032900000000000000000000 (by decide)
    (leaf 11 0x5000000000880000000005800000000032900000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x6000000000880000000005a00000000032980000000000000000000 (by decide)
    (leaf 12 0x6000000000880000000005a00000000032980000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x70000000118c0000000005a000000000329c0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 9 0x500000000a800000000005c00000000032a00000000000000000000 (by decide)
    (leaf 10 0x5000000005800000000005c00000000032a00000000000000000000 (by decide) (by decide +kernel))
    (forced 10 0x6000000005880000000005c00000000032b00000000000000000000 (by decide)
    (branch 11 0x6000000002880000000005c00000000032b00000000000000000000 (by decide)
    (leaf 12 0x6000000001880000000005c00000000032b00000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x70000000118c0000000005c00000000032b40000000000000000000 (by decide) (by decide +kernel))))))
    (branch 8 0x5000000004900000000005800000000032c00000000000000000000 (by decide)
    (branch 9 0x5000000002900000000005800000000032c00000000000000000000 (by decide)
    (forced 10 0x5000000001900000000005800000000032c00000000000000000000 (by decide)
    (branch 11 0x5000000000900000000005800000000032c00000000000000000000 (by decide)
    (leaf 12 0x5000000000900000000005800000000032c00000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x6000000010940000000005800000000032c40000000000000000000 (by decide) (by decide +kernel))))
    (forced 10 0x6000000001980000000005800000000032d00000000000000000000 (by decide)
    (branch 11 0x6000000000980000000005800000000032d00000000000000000000 (by decide)
    (branch 12 0x6000000000980000000005800000000032d00000000000000000000 (by decide)
    (branch 13 0x6000000000980000000005800000000032d00000000000000000000 (by decide)
    (leaf 14 0x6000000000980000000005800000000032d00000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x70000000209a0000000005800000000032d10000000000000000000 (by decide) (by decide +kernel)))
    (leaf 13 0x7000000024980000000005900000000032d20000000000000000000 (by decide) (by decide +kernel)))
    (branch 12 0x70000000129c0000000005800000000032d40000000000000000000 (by decide)
    (leaf 13 0x70000000099c0000000005800000000032d40000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x800000002d9c0000000005900000000032d60000000000000000000 (by decide) (by decide +kernel))))))
    (forced 9 0x600000000b900000000005c00000000032e00000000000000000000 (by decide)
    (forced 10 0x6000000005900000000005c00000000032e00000000000000000000 (by decide)
    (branch 11 0x6000000002900000000005c00000000032e00000000000000000000 (by decide)
    (leaf 12 0x6000000001900000000005c00000000032e00000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x7000000011940000000005c00000000032e40000000000000000000 (by decide) (by decide +kernel))))))))
    (branch 6 0x4000000000a00000000005000000000033000000000000000000000 (by decide)
    (branch 7 0x4000000000a00000000005000000000033000000000000000000000 (by decide)
    (branch 8 0x4000000000a00000000005000000000033000000000000000000000 (by decide)
    (branch 9 0x4000000000a00000000005000000000033000000000000000000000 (by decide)
    (branch 10 0x4000000000a00000000005000000000033000000000000000000000 (by decide)
    (leaf 11 0x4000000000a00000000005000000000033000000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000010a00000000005200000000033080000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x5000000008a80000000005000000000033100000000000000000000 (by decide)
    (leaf 11 0x5000000004a80000000005000000000033100000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x6000000014a80000000005200000000033180000000000000000000 (by decide) (by decide +kernel))))
    (branch 9 0x5000000008a00000000005400000000033200000000000000000000 (by decide)
    (branch 10 0x5000000004a00000000005400000000033200000000000000000000 (by decide)
    (leaf 11 0x5000000002a00000000005400000000033200000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x6000000012a00000000005600000000033280000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x600000000ca80000000005400000000033300000000000000000000 (by decide)
    (leaf 11 0x6000000006a80000000005400000000033300000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x7000000017a80000000005600000000033380000000000000000000 (by decide) (by decide +kernel)))))
    (branch 8 0x5000000004b00000000005000000000033400000000000000000000 (by decide)
    (branch 9 0x5000000002b00000000005000000000033400000000000000000000 (by decide)
    (forced 10 0x5000000001b00000000005000000000033400000000000000000000 (by decide)
    (branch 11 0x5000000000b00000000005000000000033400000000000000000000 (by decide)
    (leaf 12 0x5000000000b00000000005000000000033400000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x6000000000b40000000005000000000033440000000000000000000 (by decide)
    (leaf 13 0x6000000000b40000000005000000000033440000000000000000000 (by decide) (by decide +kernel))
    (branch 13 0x7000000000b40000000005100000000033460000000000000000000 (by decide)
    (leaf 14 0x7000000000b40000000005100000000033460000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x8000000021b60000000005100000000033470000000000000000000 (by decide) (by decide +kernel))))))
    (forced 10 0x600000000bb80000000005000000000033500000000000000000000 (by decide)
    (forced 11 0x6000000005b80000000005000000000033500000000000000000000 (by decide)
    (branch 12 0x6000000002b80000000005000000000033500000000000000000000 (by decide)
    (leaf 13 0x6000000001b80000000005000000000033500000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000001b80000000005100000000033520000000000000000000 (by decide) (by decide +kernel))))))
    (branch 9 0x600000000ab00000000005400000000033600000000000000000000 (by decide)
    (forced 10 0x6000000005b00000000005400000000033600000000000000000000 (by decide)
    (branch 11 0x6000000002b00000000005400000000033600000000000000000000 (by decide)
    (leaf 12 0x6000000001b00000000005400000000033600000000000000000000 (by decide) (by decide +kernel))
    (forced 12 0x7000000005b40000000005400000000033640000000000000000000 (by decide)
    (branch 13 0x7000000002b40000000005400000000033640000000000000000000 (by decide)
    (leaf 14 0x7000000001b40000000005400000000033640000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x8000000021b60000000005400000000033650000000000000000000 (by decide) (by decide +kernel))))))
    (forced 10 0x700000000fb80000000005400000000033700000000000000000000 (by decide)
    (forced 11 0x7000000007b80000000005400000000033700000000000000000000 (by decide)
    (forced 12 0x7000000003b80000000005400000000033700000000000000000000 (by decide)
    (forced 13 0x7000000001b80000000005400000000033700000000000000000000 (by decide)
    (branch 14 0x7000000000b80000000005400000000033700000000000000000000 (by decide)
    (branch 15 0x7000000000b80000000005400000000033700000000000000000000 (by decide)
    (leaf 16 0x7000000000b80000000005400000000033700000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0x8000000040b90000000005400000000033704000000000000000000 (by decide) (by decide +kernel)))
    (leaf 15 0x8000000050b80000000005480000000033708000000000000000000 (by decide) (by decide +kernel))))))))))
    (forced 7 0x5000000001a00000000005800000000033800000000000000000000 (by decide)
    (branch 8 0x5000000000a00000000005800000000033800000000000000000000 (by decide)
    (branch 9 0x5000000000a00000000005800000000033800000000000000000000 (by decide)
    (branch 10 0x5000000000a00000000005800000000033800000000000000000000 (by decide)
    (branch 11 0x5000000000a00000000005800000000033800000000000000000000 (by decide)
    (branch 12 0x5000000000a00000000005800000000033800000000000000000000 (by decide)
    (leaf 13 0x5000000000a00000000005800000000033800000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x6000000020a00000000005900000000033820000000000000000000 (by decide) (by decide +kernel)))
    (leaf 12 0x6000000010a40000000005800000000033840000000000000000000 (by decide) (by decide +kernel)))
    (branch 11 0x6000000010a00000000005a00000000033880000000000000000000 (by decide)
    (branch 12 0x6000000008a00000000005a00000000033880000000000000000000 (by decide)
    (leaf 13 0x6000000004a00000000005a00000000033880000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000024a00000000005b000000000338a0000000000000000000 (by decide) (by decide +kernel)))
    (branch 12 0x7000000018a40000000005a000000000338c0000000000000000000 (by decide)
    (leaf 13 0x700000000ca40000000005a000000000338c0000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x800000002da40000000005b000000000338e0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 10 0x6000000008a80000000005800000000033900000000000000000000 (by decide)
    (branch 11 0x6000000004a80000000005800000000033900000000000000000000 (by decide)
    (leaf 12 0x6000000002a80000000005800000000033900000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x7000000012ac0000000005800000000033940000000000000000000 (by decide)
    (leaf 13 0x7000000009ac0000000005800000000033940000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x800000002dac0000000005900000000033960000000000000000000 (by decide) (by decide +kernel))))
    (branch 11 0x7000000014a80000000005a00000000033980000000000000000000 (by decide)
    (branch 12 0x700000000aa80000000005a00000000033980000000000000000000 (by decide)
    (leaf 13 0x7000000005a80000000005a00000000033980000000000000000000 (by decide) (by decide +kernel))
    (forced 13 0x8000000025a80000000005b000000000339a0000000000000000000 (by decide)
    (branch 14 0x8000000012a80000000005b000000000339a0000000000000000000 (by decide)
    (leaf 15 0x8000000009a80000000005b000000000339a0000000000000000000 (by decide) (by decide +kernel))
    (forced 15 0x900000001ba80000000005b800000000339a8000000000000000000 (by decide)
    (forced 16 0x900000000da80000000005b800000000339a8000000000000000000 (by decide)
    (branch 17 0x9000000006a80000000005b800000000339a8000000000000000000 (by decide)
    (leaf 18 0x9000000003a80000000005b800000000339a8000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0xa000000083a88000000005b800000000339a9000000000000000000 (by decide) (by decide +kernel))))))))
    (forced 12 0x800000001bac0000000005a000000000339c0000000000000000000 (by decide)
    (forced 13 0x800000000dac0000000005a000000000339c0000000000000000000 (by decide)
    (branch 14 0x8000000006ac0000000005a000000000339c0000000000000000000 (by decide)
    (leaf 15 0x8000000003ac0000000005a000000000339c0000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x900000001bac0000000005a800000000339c8000000000000000000 (by decide) (by decide +kernel))))))))
    (branch 9 0x600000000aa00000000005c00000000033a00000000000000000000 (by decide)
    (forced 10 0x6000000005a00000000005c00000000033a00000000000000000000 (by decide)
    (branch 11 0x6000000002a00000000005c00000000033a00000000000000000000 (by decide)
    (forced 12 0x6000000001a00000000005c00000000033a00000000000000000000 (by decide)
    (branch 13 0x6000000000a00000000005c00000000033a00000000000000000000 (by decide)
    (leaf 14 0x6000000000a00000000005c00000000033a00000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x7000000000a20000000005c00000000033a10000000000000000000 (by decide) (by decide +kernel))))
    (leaf 12 0x7000000015a40000000005c00000000033a40000000000000000000 (by decide) (by decide +kernel))))
    (forced 10 0x700000000da80000000005c00000000033b00000000000000000000 (by decide)
    (branch 11 0x7000000006a80000000005c00000000033b00000000000000000000 (by decide)
    (forced 12 0x7000000003a80000000005c00000000033b00000000000000000000 (by decide)
    (forced 13 0x7000000001a80000000005c00000000033b00000000000000000000 (by decide)
    (branch 14 0x7000000000a80000000005c00000000033b00000000000000000000 (by decide)
    (leaf 15 0x7000000000a80000000005c00000000033b00000000000000000000 (by decide) (by decide +kernel))
    (branch 15 0x8000000010a80000000005c80000000033b08000000000000000000 (by decide)
    (leaf 16 0x8000000008a80000000005c80000000033b08000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0x9000000048a90000000005c80000000033b0c000000000000000000 (by decide) (by decide +kernel))))))
    (forced 12 0x8000000017ac0000000005c00000000033b40000000000000000000 (by decide)
    (forced 13 0x800000000bac0000000005c00000000033b40000000000000000000 (by decide)
    (forced 14 0x8000000005ac0000000005c00000000033b40000000000000000000 (by decide)
    (branch 15 0x8000000002ac0000000005c00000000033b40000000000000000000 (by decide)
    (forced 16 0x8000000001ac0000000005c00000000033b40000000000000000000 (by decide)
    (branch 17 0x8000000000ac0000000005c00000000033b40000000000000000000 (by decide)
    (branch 18 0x8000000000ac0000000005c00000000033b40000000000000000000 (by decide)
    (leaf 19 0x8000000000ac0000000005c00000000033b40000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0x9000000140ac0000000005c20000000033b40800000000000000000 (by decide) (by decide +kernel)))
    (leaf 18 0x90000000a0ac8000000005c00000000033b41000000000000000000 (by decide) (by decide +kernel))))
    (forced 16 0x9000000041ad0000000005c00000000033b44000000000000000000 (by decide)
    (branch 17 0x9000000020ad0000000005c00000000033b44000000000000000000 (by decide)
    (branch 18 0x9000000010ad0000000005c00000000033b44000000000000000000 (by decide)
    (leaf 19 0x9000000008ad0000000005c00000000033b44000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xa000000148ad0000000005c20000000033b44800000000000000000 (by decide) (by decide +kernel)))
    (leaf 18 0xa0000000b0ad8000000005c00000000033b45000000000000000000 (by decide) (by decide +kernel))))))))))))))))
    (branch 4 0x3000000000c00000000004000000000034000000000000000000000 (by decide)
    (branch 5 0x3000000000c00000000004000000000034000000000000000000000 (by decide)
    (branch 6 0x3000000000c00000000004000000000034000000000000000000000 (by decide)
    (branch 7 0x3000000000c00000000004000000000034000000000000000000000 (by decide)
    (branch 8 0x3000000000c00000000004000000000034000000000000000000000 (by decide)
    (branch 9 0x3000000000c00000000004000000000034000000000000000000000 (by decide)
    (leaf 10 0x3000000000c00000000004000000000034000000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x4000000000c80000000004000000000034100000000000000000000 (by decide) (by decide +kernel)))
    (branch 9 0x4000000000c00000000004400000000034200000000000000000000 (by decide)
    (leaf 10 0x4000000000c00000000004400000000034200000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x5000000000c80000000004400000000034300000000000000000000 (by decide)
    (leaf 11 0x5000000000c80000000004400000000034300000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x6000000001c80000000004600000000034380000000000000000000 (by decide) (by decide +kernel)))))
    (branch 8 0x4000000000d00000000004000000000034400000000000000000000 (by decide)
    (branch 9 0x4000000000d00000000004000000000034400000000000000000000 (by decide)
    (leaf 10 0x4000000000d00000000004000000000034400000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x5000000000d80000000004000000000034500000000000000000000 (by decide)
    (leaf 11 0x5000000000d80000000004000000000034500000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x6000000000d80000000004200000000034580000000000000000000 (by decide)
    (leaf 12 0x6000000000d80000000004200000000034580000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x700000000bdc00000000042000000000345c0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 9 0x5000000000d00000000004400000000034600000000000000000000 (by decide)
    (branch 10 0x5000000000d00000000004400000000034600000000000000000000 (by decide)
    (leaf 11 0x5000000000d00000000004400000000034600000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x6000000000d00000000004600000000034680000000000000000000 (by decide)
    (leaf 12 0x6000000000d00000000004600000000034680000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x7000000008d400000000046000000000346c0000000000000000000 (by decide)
    (leaf 13 0x7000000004d400000000046000000000346c0000000000000000000 (by decide) (by decide +kernel))
    (forced 13 0x8000000007d400000000047000000000346e0000000000000000000 (by decide)
    (forced 14 0x8000000003d400000000047000000000346e0000000000000000000 (by decide)
    (forced 15 0x8000000001d400000000047000000000346e0000000000000000000 (by decide)
    (branch 16 0x8000000000d400000000047000000000346e0000000000000000000 (by decide)
    (leaf 17 0x8000000000d400000000047000000000346e0000000000000000000 (by decide) (by decide +kernel))
    (branch 17 0x9000000088d400000000047400000000346e2000000000000000000 (by decide)
    (leaf 18 0x9000000044d400000000047400000000346e2000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0xa000000054d480000000047400000000346e3000000000000000000 (by decide) (by decide +kernel))))))))))
    (forced 10 0x6000000001d80000000004400000000034700000000000000000000 (by decide)
    (branch 11 0x6000000000d80000000004400000000034700000000000000000000 (by decide)
    (branch 12 0x6000000000d80000000004400000000034700000000000000000000 (by decide)
    (leaf 13 0x6000000000d80000000004400000000034700000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000000d80000000004500000000034720000000000000000000 (by decide) (by decide +kernel)))
    (branch 12 0x700000000adc0000000004400000000034740000000000000000000 (by decide)
    (leaf 13 0x7000000005dc0000000004400000000034740000000000000000000 (by decide) (by decide +kernel))
    (forced 13 0x8000000005dc0000000004500000000034760000000000000000000 (by decide)
    (branch 14 0x8000000002dc0000000004500000000034760000000000000000000 (by decide)
    (leaf 15 0x8000000001dc0000000004500000000034760000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x9000000045dc0000000004580000000034768000000000000000000 (by decide) (by decide +kernel))))))))))
    (branch 7 0x4000000004c00000000004800000000034800000000000000000000 (by decide)
    (branch 8 0x4000000002c00000000004800000000034800000000000000000000 (by decide)
    (forced 9 0x4000000001c00000000004800000000034800000000000000000000 (by decide)
    (branch 10 0x4000000000c00000000004800000000034800000000000000000000 (by decide)
    (leaf 11 0x4000000000c00000000004800000000034800000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000000c00000000004a00000000034880000000000000000000 (by decide) (by decide +kernel))))
    (forced 9 0x5000000001c00000000004c00000000034a00000000000000000000 (by decide)
    (branch 10 0x5000000000c00000000004c00000000034a00000000000000000000 (by decide)
    (leaf 11 0x5000000000c00000000004c00000000034a00000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x6000000002c00000000004e00000000034a80000000000000000000 (by decide)
    (leaf 12 0x6000000001c00000000004e00000000034a80000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x7000000011c40000000004e00000000034ac0000000000000000000 (by decide) (by decide +kernel))))))
    (branch 8 0x5000000002d00000000004800000000034c00000000000000000000 (by decide)
    (forced 9 0x5000000001d00000000004800000000034c00000000000000000000 (by decide)
    (branch 10 0x5000000000d00000000004800000000034c00000000000000000000 (by decide)
    (leaf 11 0x5000000000d00000000004800000000034c00000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x6000000000d00000000004a00000000034c80000000000000000000 (by decide)
    (branch 12 0x6000000000d00000000004a00000000034c80000000000000000000 (by decide)
    (leaf 13 0x6000000000d00000000004a00000000034c80000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000020d00000000004b00000000034ca0000000000000000000 (by decide) (by decide +kernel)))
    (leaf 12 0x7000000018d40000000004a00000000034cc0000000000000000000 (by decide) (by decide +kernel)))))
    (forced 9 0x6000000001d00000000004c00000000034e00000000000000000000 (by decide)
    (branch 10 0x6000000000d00000000004c00000000034e00000000000000000000 (by decide)
    (branch 11 0x6000000000d00000000004c00000000034e00000000000000000000 (by decide)
    (branch 12 0x6000000000d00000000004c00000000034e00000000000000000000 (by decide)
    (leaf 13 0x6000000000d00000000004c00000000034e00000000000000000000 (by decide) (by decide +kernel))
    (branch 13 0x7000000020d00000000004d00000000034e20000000000000000000 (by decide)
    (leaf 14 0x7000000010d00000000004d00000000034e20000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x8000000030d20000000004d00000000034e30000000000000000000 (by decide) (by decide +kernel))))
    (branch 12 0x7000000018d40000000004c00000000034e40000000000000000000 (by decide)
    (leaf 13 0x700000000cd40000000004c00000000034e40000000000000000000 (by decide) (by decide +kernel))
    (branch 13 0x800000002cd40000000004d00000000034e60000000000000000000 (by decide)
    (leaf 14 0x8000000016d40000000004d00000000034e60000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x9000000037d60000000004d00000000034e70000000000000000000 (by decide) (by decide +kernel)))))
    (branch 11 0x7000000002d00000000004e00000000034e80000000000000000000 (by decide)
    (forced 12 0x7000000001d00000000004e00000000034e80000000000000000000 (by decide)
    (branch 13 0x7000000000d00000000004e00000000034e80000000000000000000 (by decide)
    (branch 14 0x7000000000d00000000004e00000000034e80000000000000000000 (by decide)
    (branch 15 0x7000000000d00000000004e00000000034e80000000000000000000 (by decide)
    (leaf 16 0x7000000000d00000000004e00000000034e80000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0x8000000040d10000000004e00000000034e84000000000000000000 (by decide) (by decide +kernel)))
    (leaf 15 0x8000000048d00000000004e80000000034e88000000000000000000 (by decide) (by decide +kernel)))
    (leaf 14 0x8000000034d20000000004e00000000034e90000000000000000000 (by decide) (by decide +kernel))))
    (forced 12 0x8000000019d40000000004e00000000034ec0000000000000000000 (by decide)
    (branch 13 0x800000000cd40000000004e00000000034ec0000000000000000000 (by decide)
    (branch 14 0x8000000006d40000000004e00000000034ec0000000000000000000 (by decide)
    (forced 15 0x8000000003d40000000004e00000000034ec0000000000000000000 (by decide)
    (forced 16 0x8000000001d40000000004e00000000034ec0000000000000000000 (by decide)
    (branch 17 0x8000000000d40000000004e00000000034ec0000000000000000000 (by decide)
    (leaf 18 0x8000000000d40000000004e00000000034ec0000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0x9000000040d48000000004e00000000034ec1000000000000000000 (by decide) (by decide +kernel)))))
    (leaf 15 0x900000004fd40000000004e80000000034ec8000000000000000000 (by decide) (by decide +kernel)))
    (branch 14 0x9000000036d60000000004e00000000034ed0000000000000000000 (by decide)
    (forced 15 0x900000001bd60000000004e00000000034ed0000000000000000000 (by decide)
    (forced 16 0x900000000dd60000000004e00000000034ed0000000000000000000 (by decide)
    (branch 17 0x9000000006d60000000004e00000000034ed0000000000000000000 (by decide)
    (leaf 18 0x9000000003d60000000004e00000000034ed0000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0xa000000043d68000000004e00000000034ed1000000000000000000 (by decide) (by decide +kernel)))))
    (leaf 15 0xa00000005fd60000000004e80000000034ed8000000000000000000 (by decide) (by decide +kernel)))))))))))
    (branch 6 0x4000000002e00000000004000000000035000000000000000000000 (by decide)
    (forced 7 0x4000000001e00000000004000000000035000000000000000000000 (by decide)
    (branch 8 0x4000000000e00000000004000000000035000000000000000000000 (by decide)
    (branch 9 0x4000000000e00000000004000000000035000000000000000000000 (by decide)
    (branch 10 0x4000000000e00000000004000000000035000000000000000000000 (by decide)
    (leaf 11 0x4000000000e00000000004000000000035000000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000010e00000000004200000000035080000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x5000000008e80000000004000000000035100000000000000000000 (by decide)
    (branch 11 0x5000000004e80000000004000000000035100000000000000000000 (by decide)
    (leaf 12 0x5000000002e80000000004000000000035100000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x6000000002ec0000000004000000000035140000000000000000000 (by decide)
    (leaf 13 0x6000000001ec0000000004000000000035140000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000001ec0000000004100000000035160000000000000000000 (by decide) (by decide +kernel))))
    (leaf 11 0x6000000014e80000000004200000000035180000000000000000000 (by decide) (by decide +kernel))))
    (branch 9 0x5000000000e00000000004400000000035200000000000000000000 (by decide)
    (branch 10 0x5000000000e00000000004400000000035200000000000000000000 (by decide)
    (branch 11 0x5000000000e00000000004400000000035200000000000000000000 (by decide)
    (leaf 12 0x5000000000e00000000004400000000035200000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x6000000004e40000000004400000000035240000000000000000000 (by decide) (by decide +kernel)))
    (branch 11 0x6000000010e00000000004600000000035280000000000000000000 (by decide)
    (leaf 12 0x6000000008e00000000004600000000035280000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x700000000ce400000000046000000000352c0000000000000000000 (by decide)
    (leaf 13 0x7000000006e400000000046000000000352c0000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x8000000007e400000000047000000000352e0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 10 0x6000000008e80000000004400000000035300000000000000000000 (by decide)
    (branch 11 0x6000000004e80000000004400000000035300000000000000000000 (by decide)
    (leaf 12 0x6000000002e80000000004400000000035300000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x7000000006ec0000000004400000000035340000000000000000000 (by decide)
    (leaf 13 0x7000000003ec0000000004400000000035340000000000000000000 (by decide) (by decide +kernel))
    (forced 13 0x8000000003ec0000000004500000000035360000000000000000000 (by decide)
    (forced 14 0x8000000001ec0000000004500000000035360000000000000000000 (by decide)
    (branch 15 0x8000000000ec0000000004500000000035360000000000000000000 (by decide)
    (leaf 16 0x8000000000ec0000000004500000000035360000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0x9000000064ed0000000004500000000035364000000000000000000 (by decide) (by decide +kernel)))))))
    (forced 11 0x7000000015e80000000004600000000035380000000000000000000 (by decide)
    (branch 12 0x700000000ae80000000004600000000035380000000000000000000 (by decide)
    (forced 13 0x7000000005e80000000004600000000035380000000000000000000 (by decide)
    (branch 14 0x7000000002e80000000004600000000035380000000000000000000 (by decide)
    (leaf 15 0x7000000001e80000000004600000000035380000000000000000000 (by decide) (by decide +kernel))
    (forced 15 0x8000000001e80000000004680000000035388000000000000000000 (by decide)
    (branch 16 0x8000000000e80000000004680000000035388000000000000000000 (by decide)
    (leaf 17 0x8000000000e80000000004680000000035388000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x9000000080e800000000046c000000003538a000000000000000000 (by decide) (by decide +kernel))))))
    (forced 13 0x8000000007e800000000047000000000353a0000000000000000000 (by decide)
    (forced 14 0x8000000003e800000000047000000000353a0000000000000000000 (by decide)
    (forced 15 0x8000000001e800000000047000000000353a0000000000000000000 (by decide)
    (branch 16 0x8000000000e800000000047000000000353a0000000000000000000 (by decide)
    (leaf 17 0x8000000000e800000000047000000000353a0000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x9000000088e800000000047400000000353a2000000000000000000 (by decide) (by decide +kernel))))))))))))
    (forced 7 0x5000000005e00000000004800000000035800000000000000000000 (by decide)
    (branch 8 0x5000000002e00000000004800000000035800000000000000000000 (by decide)
    (forced 9 0x5000000001e00000000004800000000035800000000000000000000 (by decide)
    (branch 10 0x5000000000e00000000004800000000035800000000000000000000 (by decide)
    (branch 11 0x5000000000e00000000004800000000035800000000000000000000 (by decide)
    (branch 12 0x5000000000e00000000004800000000035800000000000000000000 (by decide)
    (leaf 13 0x5000000000e00000000004800000000035800000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x6000000020e00000000004900000000035820000000000000000000 (by decide) (by decide +kernel)))
    (branch 12 0x6000000010e40000000004800000000035840000000000000000000 (by decide)
    (leaf 13 0x6000000008e40000000004800000000035840000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000028e40000000004900000000035860000000000000000000 (by decide) (by decide +kernel))))
    (branch 11 0x6000000010e00000000004a00000000035880000000000000000000 (by decide)
    (branch 12 0x6000000008e00000000004a00000000035880000000000000000000 (by decide)
    (leaf 13 0x6000000004e00000000004a00000000035880000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000024e00000000004b000000000358a0000000000000000000 (by decide) (by decide +kernel)))
    (leaf 12 0x7000000018e40000000004a000000000358c0000000000000000000 (by decide) (by decide +kernel)))))
    (forced 9 0x6000000001e00000000004c00000000035a00000000000000000000 (by decide)
    (branch 10 0x6000000000e00000000004c00000000035a00000000000000000000 (by decide)
    (branch 11 0x6000000000e00000000004c00000000035a00000000000000000000 (by decide)
    (branch 12 0x6000000000e00000000004c00000000035a00000000000000000000 (by decide)
    (branch 13 0x6000000000e00000000004c00000000035a00000000000000000000 (by decide)
    (leaf 14 0x6000000000e00000000004c00000000035a00000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x7000000010e20000000004c00000000035a10000000000000000000 (by decide) (by decide +kernel)))
    (branch 13 0x7000000020e00000000004d00000000035a20000000000000000000 (by decide)
    (leaf 14 0x7000000010e00000000004d00000000035a20000000000000000000 (by decide) (by decide +kernel))
    (branch 14 0x8000000010e20000000004d00000000035a30000000000000000000 (by decide)
    (branch 15 0x8000000008e20000000004d00000000035a30000000000000000000 (by decide)
    (leaf 16 0x8000000004e20000000004d00000000035a30000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0x9000000044e30000000004d00000000035a34000000000000000000 (by decide) (by decide +kernel)))
    (forced 15 0x9000000009e20000000004d80000000035a38000000000000000000 (by decide)
    (branch 16 0x9000000004e20000000004d80000000035a38000000000000000000 (by decide)
    (leaf 17 0x9000000002e20000000004d80000000035a38000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0xa00000008ae20000000004dc0000000035a3a000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 12 0x7000000014e40000000004c00000000035a40000000000000000000 (by decide)
    (leaf 13 0x700000000ae40000000004c00000000035a40000000000000000000 (by decide) (by decide +kernel))
    (branch 13 0x800000002ae40000000004d00000000035a60000000000000000000 (by decide)
    (leaf 14 0x8000000015e40000000004d00000000035a60000000000000000000 (by decide) (by decide +kernel))
    (forced 14 0x9000000015e60000000004d00000000035a70000000000000000000 (by decide)
    (branch 15 0x900000000ae60000000004d00000000035a70000000000000000000 (by decide)
    (forced 16 0x9000000005e60000000004d00000000035a70000000000000000000 (by decide)
    (branch 17 0x9000000002e60000000004d00000000035a70000000000000000000 (by decide)
    (leaf 18 0x9000000001e60000000004d00000000035a70000000000000000000 (by decide) (by decide +kernel))
    (forced 18 0xa000000021e68000000004d00000000035a71000000000000000000 (by decide)
    (branch 19 0xa000000010e68000000004d00000000035a71000000000000000000 (by decide)
    (leaf 20 0xa000000008e68000000004d00000000035a71000000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xb0000000c8e6c000000004d00000000035a71400000000000000000 (by decide) (by decide +kernel))))))
    (forced 16 0xa000000047e70000000004d00000000035a74000000000000000000 (by decide)
    (forced 17 0xa000000023e70000000004d00000000035a74000000000000000000 (by decide)
    (forced 18 0xa000000011e70000000004d00000000035a74000000000000000000 (by decide)
    (branch 19 0xa000000008e70000000004d00000000035a74000000000000000000 (by decide)
    (leaf 20 0xa000000004e70000000004d00000000035a74000000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xb0000000cce74000000004d00000000035a74400000000000000000 (by decide) (by decide +kernel)))))))))))
    (branch 11 0x7000000012e00000000004e00000000035a80000000000000000000 (by decide)
    (forced 12 0x7000000009e00000000004e00000000035a80000000000000000000 (by decide)
    (branch 13 0x7000000004e00000000004e00000000035a80000000000000000000 (by decide)
    (branch 14 0x7000000002e00000000004e00000000035a80000000000000000000 (by decide)
    (leaf 15 0x7000000001e00000000004e00000000035a80000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x8000000009e00000000004e80000000035a88000000000000000000 (by decide) (by decide +kernel)))
    (branch 14 0x8000000012e20000000004e00000000035a90000000000000000000 (by decide)
    (leaf 15 0x8000000009e20000000004e00000000035a90000000000000000000 (by decide) (by decide +kernel))
    (forced 15 0x9000000009e20000000004e80000000035a98000000000000000000 (by decide)
    (branch 16 0x9000000004e20000000004e80000000035a98000000000000000000 (by decide)
    (branch 17 0x9000000002e20000000004e80000000035a98000000000000000000 (by decide)
    (leaf 18 0x9000000001e20000000004e80000000035a98000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0xa000000041e28000000004e80000000035a99000000000000000000 (by decide) (by decide +kernel)))
    (branch 17 0xa000000086e20000000004ec0000000035a9a000000000000000000 (by decide)
    (leaf 18 0xa000000043e20000000004ec0000000035a9a000000000000000000 (by decide) (by decide +kernel))
    (forced 18 0xb000000043e28000000004ec0000000035a9b000000000000000000 (by decide)
    (forced 19 0xb000000021e28000000004ec0000000035a9b000000000000000000 (by decide)
    (branch 20 0xb000000010e28000000004ec0000000035a9b000000000000000000 (by decide)
    (leaf 21 0xb000000008e28000000004ec0000000035a9b000000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xc00000026ce28000000004ed0000000035a9b200000000000000000 (by decide) (by decide +kernel)))))))))))
    (forced 12 0x800000001de40000000004e00000000035ac0000000000000000000 (by decide)
    (branch 13 0x800000000ee40000000004e00000000035ac0000000000000000000 (by decide)
    (forced 14 0x8000000007e40000000004e00000000035ac0000000000000000000 (by decide)
    (forced 15 0x8000000003e40000000004e00000000035ac0000000000000000000 (by decide)
    (forced 16 0x8000000001e40000000004e00000000035ac0000000000000000000 (by decide)
    (branch 17 0x8000000000e40000000004e00000000035ac0000000000000000000 (by decide)
    (branch 18 0x8000000000e40000000004e00000000035ac0000000000000000000 (by decide)
    (leaf 19 0x8000000000e40000000004e00000000035ac0000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0x9000000000e40000000004e20000000035ac0800000000000000000 (by decide) (by decide +kernel)))
    (leaf 18 0x9000000060e48000000004e00000000035ac1000000000000000000 (by decide) (by decide +kernel))))))
    (forced 14 0x9000000017e60000000004e00000000035ad0000000000000000000 (by decide)
    (forced 15 0x900000000be60000000004e00000000035ad0000000000000000000 (by decide)
    (forced 16 0x9000000005e60000000004e00000000035ad0000000000000000000 (by decide)
    (branch 17 0x9000000002e60000000004e00000000035ad0000000000000000000 (by decide)
    (leaf 18 0x9000000001e60000000004e00000000035ad0000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0xa000000061e68000000004e00000000035ad1000000000000000000 (by decide) (by decide +kernel)))))))))))))))
    (branch 5 0x4000000000c00000000005000000000036000000000000000000000 (by decide)
    (branch 6 0x4000000000c00000000005000000000036000000000000000000000 (by decide)
    (branch 7 0x4000000000c00000000005000000000036000000000000000000000 (by decide)
    (branch 8 0x4000000000c00000000005000000000036000000000000000000000 (by decide)
    (branch 9 0x4000000000c00000000005000000000036000000000000000000000 (by decide)
    (branch 10 0x4000000000c00000000005000000000036000000000000000000000 (by decide)
    (leaf 11 0x4000000000c00000000005000000000036000000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x5000000000c00000000005200000000036080000000000000000000 (by decide)
    (leaf 12 0x5000000000c00000000005200000000036080000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x6000000000c400000000052000000000360c0000000000000000000 (by decide) (by decide +kernel))))
    (branch 10 0x5000000000c80000000005000000000036100000000000000000000 (by decide)
    (branch 11 0x5000000000c80000000005000000000036100000000000000000000 (by decide)
    (leaf 12 0x5000000000c80000000005000000000036100000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x6000000000cc0000000005000000000036140000000000000000000 (by decide)
    (leaf 13 0x6000000000cc0000000005000000000036140000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000000cc0000000005100000000036160000000000000000000 (by decide) (by decide +kernel))))
    (branch 11 0x6000000000c80000000005200000000036180000000000000000000 (by decide)
    (branch 12 0x6000000000c80000000005200000000036180000000000000000000 (by decide)
    (leaf 13 0x6000000000c80000000005200000000036180000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000000c800000000053000000000361a0000000000000000000 (by decide) (by decide +kernel)))
    (forced 12 0x7000000001cc00000000052000000000361c0000000000000000000 (by decide)
    (branch 13 0x7000000000cc00000000052000000000361c0000000000000000000 (by decide)
    (leaf 14 0x7000000000cc00000000052000000000361c0000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x8000000002ce00000000052000000000361d0000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 9 0x5000000008c00000000005400000000036200000000000000000000 (by decide)
    (branch 10 0x5000000004c00000000005400000000036200000000000000000000 (by decide)
    (leaf 11 0x5000000002c00000000005400000000036200000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x6000000002c00000000005600000000036280000000000000000000 (by decide)
    (leaf 12 0x6000000001c00000000005600000000036280000000000000000000 (by decide) (by decide +kernel))
    (forced 12 0x7000000001c400000000056000000000362c0000000000000000000 (by decide)
    (branch 13 0x7000000000c400000000056000000000362c0000000000000000000 (by decide)
    (leaf 14 0x7000000000c400000000056000000000362c0000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x8000000010c600000000056000000000362d0000000000000000000 (by decide) (by decide +kernel))))))
    (branch 10 0x6000000004c80000000005400000000036300000000000000000000 (by decide)
    (branch 11 0x6000000002c80000000005400000000036300000000000000000000 (by decide)
    (leaf 12 0x6000000001c80000000005400000000036300000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x7000000001cc0000000005400000000036340000000000000000000 (by decide) (by decide +kernel)))
    (forced 11 0x7000000003c80000000005600000000036380000000000000000000 (by decide)
    (forced 12 0x7000000001c80000000005600000000036380000000000000000000 (by decide)
    (branch 13 0x7000000000c80000000005600000000036380000000000000000000 (by decide)
    (leaf 14 0x7000000000c80000000005600000000036380000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x8000000010ca0000000005600000000036390000000000000000000 (by decide) (by decide +kernel))))))))
    (branch 8 0x5000000004d00000000005000000000036400000000000000000000 (by decide)
    (branch 9 0x5000000002d00000000005000000000036400000000000000000000 (by decide)
    (forced 10 0x5000000001d00000000005000000000036400000000000000000000 (by decide)
    (branch 11 0x5000000000d00000000005000000000036400000000000000000000 (by decide)
    (leaf 12 0x5000000000d00000000005000000000036400000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x6000000008d40000000005000000000036440000000000000000000 (by decide)
    (leaf 13 0x6000000004d40000000005000000000036440000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000004d40000000005100000000036460000000000000000000 (by decide) (by decide +kernel)))))
    (forced 10 0x6000000001d80000000005000000000036500000000000000000000 (by decide)
    (branch 11 0x6000000000d80000000005000000000036500000000000000000000 (by decide)
    (branch 12 0x6000000000d80000000005000000000036500000000000000000000 (by decide)
    (branch 13 0x6000000000d80000000005000000000036500000000000000000000 (by decide)
    (leaf 14 0x6000000000d80000000005000000000036500000000000000000000 (by decide) (by decide +kernel))
    (branch 14 0x7000000020da0000000005000000000036510000000000000000000 (by decide)
    (leaf 15 0x7000000010da0000000005000000000036510000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x8000000050da0000000005080000000036518000000000000000000 (by decide) (by decide +kernel))))
    (branch 13 0x7000000000d80000000005100000000036520000000000000000000 (by decide)
    (leaf 14 0x7000000000d80000000005100000000036520000000000000000000 (by decide) (by decide +kernel))
    (branch 14 0x8000000020da0000000005100000000036530000000000000000000 (by decide)
    (leaf 15 0x8000000010da0000000005100000000036530000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x9000000051da0000000005180000000036538000000000000000000 (by decide) (by decide +kernel)))))
    (branch 12 0x700000000adc0000000005000000000036540000000000000000000 (by decide)
    (forced 13 0x7000000005dc0000000005000000000036540000000000000000000 (by decide)
    (branch 14 0x7000000002dc0000000005000000000036540000000000000000000 (by decide)
    (leaf 15 0x7000000001dc0000000005000000000036540000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x8000000051dc0000000005080000000036548000000000000000000 (by decide) (by decide +kernel))))
    (forced 13 0x8000000005dc0000000005100000000036560000000000000000000 (by decide)
    (branch 14 0x8000000002dc0000000005100000000036560000000000000000000 (by decide)
    (forced 15 0x8000000001dc0000000005100000000036560000000000000000000 (by decide)
    (branch 16 0x8000000000dc0000000005100000000036560000000000000000000 (by decide)
    (leaf 17 0x8000000000dc0000000005100000000036560000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x9000000000dc0000000005140000000036562000000000000000000 (by decide) (by decide +kernel))))
    (leaf 15 0x9000000051dc0000000005180000000036568000000000000000000 (by decide) (by decide +kernel))))))))
    (branch 9 0x600000000ad00000000005400000000036600000000000000000000 (by decide)
    (forced 10 0x6000000005d00000000005400000000036600000000000000000000 (by decide)
    (branch 11 0x6000000002d00000000005400000000036600000000000000000000 (by decide)
    (leaf 12 0x6000000001d00000000005400000000036600000000000000000000 (by decide) (by decide +kernel))
    (forced 12 0x7000000009d40000000005400000000036640000000000000000000 (by decide)
    (branch 13 0x7000000004d40000000005400000000036640000000000000000000 (by decide)
    (leaf 14 0x7000000002d40000000005400000000036640000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x8000000032d60000000005400000000036650000000000000000000 (by decide) (by decide +kernel))))))
    (forced 10 0x7000000005d80000000005400000000036700000000000000000000 (by decide)
    (branch 11 0x7000000002d80000000005400000000036700000000000000000000 (by decide)
    (forced 12 0x7000000001d80000000005400000000036700000000000000000000 (by decide)
    (branch 13 0x7000000000d80000000005400000000036700000000000000000000 (by decide)
    (branch 14 0x7000000000d80000000005400000000036700000000000000000000 (by decide)
    (branch 15 0x7000000000d80000000005400000000036700000000000000000000 (by decide)
    (leaf 16 0x7000000000d80000000005400000000036700000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0x8000000060d90000000005400000000036704000000000000000000 (by decide) (by decide +kernel)))
    (leaf 15 0x8000000050d80000000005480000000036708000000000000000000 (by decide) (by decide +kernel)))
    (leaf 14 0x8000000030da0000000005400000000036710000000000000000000 (by decide) (by decide +kernel))))
    (forced 12 0x800000000bdc0000000005400000000036740000000000000000000 (by decide)
    (forced 13 0x8000000005dc0000000005400000000036740000000000000000000 (by decide)
    (branch 14 0x8000000002dc0000000005400000000036740000000000000000000 (by decide)
    (forced 15 0x8000000001dc0000000005400000000036740000000000000000000 (by decide)
    (branch 16 0x8000000000dc0000000005400000000036740000000000000000000 (by decide)
    (branch 17 0x8000000000dc0000000005400000000036740000000000000000000 (by decide)
    (leaf 18 0x8000000000dc0000000005400000000036740000000000000000000 (by decide) (by decide +kernel))
    (branch 18 0x9000000080dc8000000005400000000036741000000000000000000 (by decide)
    (leaf 19 0x9000000040dc8000000005400000000036741000000000000000000 (by decide) (by decide +kernel))
    (branch 19 0xa000000140dc8000000005420000000036741800000000000000000 (by decide)
    (leaf 20 0xa0000000a0dc8000000005420000000036741800000000000000000 (by decide) (by decide +kernel))
    (forced 20 0xb0000000a1dcc000000005420000000036741c00000000000000000 (by decide)
    (branch 21 0xb000000050dcc000000005420000000036741c00000000000000000 (by decide)
    (leaf 22 0xb000000028dcc000000005420000000036741c00000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xc00000022adce000000005420000000036741d00000000000000000 (by decide) (by decide +kernel)))))))
    (branch 17 0x9000000080dc0000000005440000000036742000000000000000000 (by decide)
    (leaf 18 0x9000000040dc0000000005440000000036742000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0xa0000000c0dc8000000005440000000036743000000000000000000 (by decide) (by decide +kernel)))))
    (leaf 15 0x9000000055dc0000000005480000000036748000000000000000000 (by decide) (by decide +kernel))))))))))
    (branch 7 0x5000000004c00000000005800000000036800000000000000000000 (by decide)
    (branch 8 0x5000000002c00000000005800000000036800000000000000000000 (by decide)
    (forced 9 0x5000000001c00000000005800000000036800000000000000000000 (by decide)
    (branch 10 0x5000000000c00000000005800000000036800000000000000000000 (by decide)
    (branch 11 0x5000000000c00000000005800000000036800000000000000000000 (by decide)
    (branch 12 0x5000000000c00000000005800000000036800000000000000000000 (by decide)
    (leaf 13 0x5000000000c00000000005800000000036800000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x6000000020c00000000005900000000036820000000000000000000 (by decide) (by decide +kernel)))
    (branch 12 0x6000000010c40000000005800000000036840000000000000000000 (by decide)
    (leaf 13 0x6000000008c40000000005800000000036840000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000028c40000000005900000000036860000000000000000000 (by decide) (by decide +kernel))))
    (branch 11 0x6000000000c00000000005a00000000036880000000000000000000 (by decide)
    (branch 12 0x6000000000c00000000005a00000000036880000000000000000000 (by decide)
    (leaf 13 0x6000000000c00000000005a00000000036880000000000000000000 (by decide) (by decide +kernel))
    (branch 13 0x7000000020c00000000005b000000000368a0000000000000000000 (by decide)
    (leaf 14 0x7000000010c00000000005b000000000368a0000000000000000000 (by decide) (by decide +kernel))
    (branch 14 0x8000000010c20000000005b000000000368b0000000000000000000 (by decide)
    (leaf 15 0x8000000008c20000000005b000000000368b0000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x900000000bc20000000005b800000000368b8000000000000000000 (by decide) (by decide +kernel)))))
    (branch 12 0x7000000010c40000000005a000000000368c0000000000000000000 (by decide)
    (branch 13 0x7000000008c40000000005a000000000368c0000000000000000000 (by decide)
    (leaf 14 0x7000000004c40000000005a000000000368c0000000000000000000 (by decide) (by decide +kernel))
    (branch 14 0x8000000004c60000000005a000000000368d0000000000000000000 (by decide)
    (leaf 15 0x8000000002c60000000005a000000000368d0000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x900000000ac60000000005a800000000368d8000000000000000000 (by decide) (by decide +kernel))))
    (forced 13 0x8000000029c40000000005b000000000368e0000000000000000000 (by decide)
    (branch 14 0x8000000014c40000000005b000000000368e0000000000000000000 (by decide)
    (leaf 15 0x800000000ac40000000005b000000000368e0000000000000000000 (by decide) (by decide +kernel))
    (branch 15 0x900000000ac40000000005b800000000368e8000000000000000000 (by decide)
    (leaf 16 0x9000000005c40000000005b800000000368e8000000000000000000 (by decide) (by decide +kernel))
    (forced 16 0xa000000005c50000000005b800000000368ec000000000000000000 (by decide)
    (branch 17 0xa000000002c50000000005b800000000368ec000000000000000000 (by decide)
    (leaf 18 0xa000000001c50000000005b800000000368ec000000000000000000 (by decide) (by decide +kernel))
    (forced 18 0xb000000045c58000000005b800000000368ed000000000000000000 (by decide)
    (branch 19 0xb000000022c58000000005b800000000368ed000000000000000000 (by decide)
    (leaf 20 0xb000000011c58000000005b800000000368ed000000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xc00000019bc5c000000005b800000000368ed400000000000000000 (by decide) (by decide +kernel)))))))))))))
    (forced 9 0x600000000bc00000000005c00000000036a00000000000000000000 (by decide)
    (forced 10 0x6000000005c00000000005c00000000036a00000000000000000000 (by decide)
    (branch 11 0x6000000002c00000000005c00000000036a00000000000000000000 (by decide)
    (forced 12 0x6000000001c00000000005c00000000036a00000000000000000000 (by decide)
    (branch 13 0x6000000000c00000000005c00000000036a00000000000000000000 (by decide)
    (branch 14 0x6000000000c00000000005c00000000036a00000000000000000000 (by decide)
    (leaf 15 0x6000000000c00000000005c00000000036a00000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x7000000000c00000000005c80000000036a08000000000000000000 (by decide) (by decide +kernel)))
    (leaf 14 0x7000000010c20000000005c00000000036a10000000000000000000 (by decide) (by decide +kernel))))
    (forced 12 0x7000000011c40000000005c00000000036a40000000000000000000 (by decide)
    (branch 13 0x7000000008c40000000005c00000000036a40000000000000000000 (by decide)
    (leaf 14 0x7000000004c40000000005c00000000036a40000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x8000000014c60000000005c00000000036a50000000000000000000 (by decide) (by decide +kernel))))))))
    (branch 8 0x6000000006d00000000005800000000036c00000000000000000000 (by decide)
    (forced 9 0x6000000003d00000000005800000000036c00000000000000000000 (by decide)
    (forced 10 0x6000000001d00000000005800000000036c00000000000000000000 (by decide)
    (branch 11 0x6000000000d00000000005800000000036c00000000000000000000 (by decide)
    (branch 12 0x6000000000d00000000005800000000036c00000000000000000000 (by decide)
    (branch 13 0x6000000000d00000000005800000000036c00000000000000000000 (by decide)
    (branch 14 0x6000000000d00000000005800000000036c00000000000000000000 (by decide)
    (leaf 15 0x6000000000d00000000005800000000036c00000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x7000000040d00000000005880000000036c08000000000000000000 (by decide) (by decide +kernel)))
    (branch 14 0x7000000020d20000000005800000000036c10000000000000000000 (by decide)
    (branch 15 0x7000000010d20000000005800000000036c10000000000000000000 (by decide)
    (leaf 16 0x7000000008d20000000005800000000036c10000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0x8000000008d30000000005800000000036c14000000000000000000 (by decide) (by decide +kernel)))
    (leaf 15 0x8000000050d20000000005880000000036c18000000000000000000 (by decide) (by decide +kernel))))
    (branch 13 0x7000000020d00000000005900000000036c20000000000000000000 (by decide)
    (branch 14 0x7000000010d00000000005900000000036c20000000000000000000 (by decide)
    (leaf 15 0x7000000008d00000000005900000000036c20000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x8000000048d00000000005980000000036c28000000000000000000 (by decide) (by decide +kernel)))
    (branch 14 0x8000000030d20000000005900000000036c30000000000000000000 (by decide)
    (branch 15 0x8000000018d20000000005900000000036c30000000000000000000 (by decide)
    (leaf 16 0x800000000cd20000000005900000000036c30000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0x900000000cd30000000005900000000036c34000000000000000000 (by decide) (by decide +kernel)))
    (leaf 15 0x9000000059d20000000005980000000036c38000000000000000000 (by decide) (by decide +kernel)))))
    (branch 12 0x7000000018d40000000005800000000036c40000000000000000000 (by decide)
    (leaf 13 0x700000000cd40000000005800000000036c40000000000000000000 (by decide) (by decide +kernel))
    (branch 13 0x800000002cd40000000005900000000036c60000000000000000000 (by decide)
    (leaf 14 0x8000000016d40000000005900000000036c60000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x9000000037d60000000005900000000036c70000000000000000000 (by decide) (by decide +kernel)))))))
    (forced 9 0x700000000bd00000000005c00000000036e00000000000000000000 (by decide)
    (forced 10 0x7000000005d00000000005c00000000036e00000000000000000000 (by decide)
    (branch 11 0x7000000002d00000000005c00000000036e00000000000000000000 (by decide)
    (forced 12 0x7000000001d00000000005c00000000036e00000000000000000000 (by decide)
    (branch 13 0x7000000000d00000000005c00000000036e00000000000000000000 (by decide)
    (branch 14 0x7000000000d00000000005c00000000036e00000000000000000000 (by decide)
    (branch 15 0x7000000000d00000000005c00000000036e00000000000000000000 (by decide)
    (branch 16 0x7000000000d00000000005c00000000036e00000000000000000000 (by decide)
    (leaf 17 0x7000000000d00000000005c00000000036e00000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x8000000080d00000000005c40000000036e02000000000000000000 (by decide) (by decide +kernel)))
    (branch 16 0x8000000040d10000000005c00000000036e04000000000000000000 (by decide)
    (leaf 17 0x8000000020d10000000005c00000000036e04000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x90000000a0d10000000005c40000000036e06000000000000000000 (by decide) (by decide +kernel))))
    (branch 15 0x8000000040d00000000005c80000000036e08000000000000000000 (by decide)
    (branch 16 0x8000000020d00000000005c80000000036e08000000000000000000 (by decide)
    (leaf 17 0x8000000010d00000000005c80000000036e08000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x9000000090d00000000005cc0000000036e0a000000000000000000 (by decide) (by decide +kernel)))
    (leaf 16 0x9000000060d10000000005c80000000036e0c000000000000000000 (by decide) (by decide +kernel))))
    (branch 14 0x8000000030d20000000005c00000000036e10000000000000000000 (by decide)
    (branch 15 0x8000000018d20000000005c00000000036e10000000000000000000 (by decide)
    (leaf 16 0x800000000cd20000000005c00000000036e10000000000000000000 (by decide) (by decide +kernel))
    (branch 16 0x900000004cd30000000005c00000000036e14000000000000000000 (by decide)
    (leaf 17 0x9000000026d30000000005c00000000036e14000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0xa0000000a6d30000000005c40000000036e16000000000000000000 (by decide) (by decide +kernel))))
    (leaf 15 0x9000000058d20000000005c80000000036e18000000000000000000 (by decide) (by decide +kernel)))))
    (forced 12 0x8000000019d40000000005c00000000036e40000000000000000000 (by decide)
    (branch 13 0x800000000cd40000000005c00000000036e40000000000000000000 (by decide)
    (branch 14 0x8000000006d40000000005c00000000036e40000000000000000000 (by decide)
    (forced 15 0x8000000003d40000000005c00000000036e40000000000000000000 (by decide)
    (forced 16 0x8000000001d40000000005c00000000036e40000000000000000000 (by decide)
    (branch 17 0x8000000000d40000000005c00000000036e40000000000000000000 (by decide)
    (branch 18 0x8000000000d40000000005c00000000036e40000000000000000000 (by decide)
    (leaf 19 0x8000000000d40000000005c00000000036e40000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0x9000000040d40000000005c20000000036e40800000000000000000 (by decide) (by decide +kernel)))
    (branch 18 0x9000000000d48000000005c00000000036e41000000000000000000 (by decide)
    (branch 19 0x9000000000d48000000005c00000000036e41000000000000000000 (by decide)
    (leaf 20 0x9000000000d48000000005c00000000036e41000000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xa000000080d4c000000005c00000000036e41400000000000000000 (by decide) (by decide +kernel)))
    (branch 19 0xa000000040d48000000005c20000000036e41800000000000000000 (by decide)
    (leaf 20 0xa000000020d48000000005c20000000036e41800000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xb0000000a1d4c000000005c20000000036e41c00000000000000000 (by decide) (by decide +kernel)))))))
    (leaf 15 0x9000000047d40000000005c80000000036e48000000000000000000 (by decide) (by decide +kernel)))
    (branch 14 0x9000000036d60000000005c00000000036e50000000000000000000 (by decide)
    (forced 15 0x900000001bd60000000005c00000000036e50000000000000000000 (by decide)
    (forced 16 0x900000000dd60000000005c00000000036e50000000000000000000 (by decide)
    (branch 17 0x9000000006d60000000005c00000000036e50000000000000000000 (by decide)
    (forced 18 0x9000000003d60000000005c00000000036e50000000000000000000 (by decide)
    (forced 19 0x9000000001d60000000005c00000000036e50000000000000000000 (by decide)
    (branch 20 0x9000000000d60000000005c00000000036e50000000000000000000 (by decide)
    (branch 21 0x9000000000d60000000005c00000000036e50000000000000000000 (by decide)
    (leaf 22 0x9000000000d60000000005c00000000036e50000000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xa000000200d62000000005c00000000036e50100000000000000000 (by decide) (by decide +kernel)))
    (leaf 21 0xa000000040d60000000005c10000000036e50200000000000000000 (by decide) (by decide +kernel)))))
    (forced 18 0xa000000003d68000000005c00000000036e51000000000000000000 (by decide)
    (forced 19 0xa000000001d68000000005c00000000036e51000000000000000000 (by decide)
    (branch 20 0xa000000000d68000000005c00000000036e51000000000000000000 (by decide)
    (leaf 21 0xa000000000d68000000005c00000000036e51000000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xb000000040d68000000005c10000000036e51200000000000000000 (by decide) (by decide +kernel))))))))
    (leaf 15 0xa00000005fd60000000005c80000000036e58000000000000000000 (by decide) (by decide +kernel)))))))))))
    (forced 6 0x5000000003e00000000005000000000037000000000000000000000 (by decide)
    (forced 7 0x5000000001e00000000005000000000037000000000000000000000 (by decide)
    (branch 8 0x5000000000e00000000005000000000037000000000000000000000 (by decide)
    (branch 9 0x5000000000e00000000005000000000037000000000000000000000 (by decide)
    (branch 10 0x5000000000e00000000005000000000037000000000000000000000 (by decide)
    (branch 11 0x5000000000e00000000005000000000037000000000000000000000 (by decide)
    (branch 12 0x5000000000e00000000005000000000037000000000000000000000 (by decide)
    (leaf 13 0x5000000000e00000000005000000000037000000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x6000000000e00000000005100000000037020000000000000000000 (by decide) (by decide +kernel)))
    (branch 12 0x6000000000e40000000005000000000037040000000000000000000 (by decide)
    (branch 13 0x6000000000e40000000005000000000037040000000000000000000 (by decide)
    (leaf 14 0x6000000000e40000000005000000000037040000000000000000000 (by decide) (by decide +kernel))
    (branch 14 0x7000000000e60000000005000000000037050000000000000000000 (by decide)
    (leaf 15 0x7000000000e60000000005000000000037050000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x8000000000e60000000005080000000037058000000000000000000 (by decide) (by decide +kernel))))
    (branch 13 0x7000000000e40000000005100000000037060000000000000000000 (by decide)
    (leaf 14 0x7000000000e40000000005100000000037060000000000000000000 (by decide) (by decide +kernel))
    (forced 14 0x8000000001e60000000005100000000037070000000000000000000 (by decide)
    (branch 15 0x8000000000e60000000005100000000037070000000000000000000 (by decide)
    (leaf 16 0x8000000000e60000000005100000000037070000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0x9000000002e70000000005100000000037074000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 11 0x6000000010e00000000005200000000037080000000000000000000 (by decide)
    (branch 12 0x6000000008e00000000005200000000037080000000000000000000 (by decide)
    (leaf 13 0x6000000004e00000000005200000000037080000000000000000000 (by decide) (by decide +kernel))
    (branch 13 0x7000000004e000000000053000000000370a0000000000000000000 (by decide)
    (leaf 14 0x7000000002e000000000053000000000370a0000000000000000000 (by decide) (by decide +kernel))
    (branch 14 0x8000000002e200000000053000000000370b0000000000000000000 (by decide)
    (leaf 15 0x8000000001e200000000053000000000370b0000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x9000000003e200000000053800000000370b8000000000000000000 (by decide) (by decide +kernel)))))
    (branch 12 0x7000000008e400000000052000000000370c0000000000000000000 (by decide)
    (branch 13 0x7000000004e400000000052000000000370c0000000000000000000 (by decide)
    (leaf 14 0x7000000002e400000000052000000000370c0000000000000000000 (by decide) (by decide +kernel))
    (branch 14 0x8000000002e600000000052000000000370d0000000000000000000 (by decide)
    (leaf 15 0x8000000001e600000000052000000000370d0000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x9000000001e600000000052800000000370d8000000000000000000 (by decide) (by decide +kernel))))
    (leaf 13 0x8000000005e400000000053000000000370e0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 10 0x6000000008e80000000005000000000037100000000000000000000 (by decide)
    (branch 11 0x6000000004e80000000005000000000037100000000000000000000 (by decide)
    (branch 12 0x6000000002e80000000005000000000037100000000000000000000 (by decide)
    (leaf 13 0x6000000001e80000000005000000000037100000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000001e80000000005100000000037120000000000000000000 (by decide) (by decide +kernel)))
    (branch 12 0x7000000002ec0000000005000000000037140000000000000000000 (by decide)
    (forced 13 0x7000000001ec0000000005000000000037140000000000000000000 (by decide)
    (branch 14 0x7000000000ec0000000005000000000037140000000000000000000 (by decide)
    (branch 15 0x7000000000ec0000000005000000000037140000000000000000000 (by decide)
    (leaf 16 0x7000000000ec0000000005000000000037140000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0x8000000020ed0000000005000000000037144000000000000000000 (by decide) (by decide +kernel)))
    (leaf 15 0x8000000010ec0000000005080000000037148000000000000000000 (by decide) (by decide +kernel))))
    (forced 13 0x8000000001ec0000000005100000000037160000000000000000000 (by decide)
    (branch 14 0x8000000000ec0000000005100000000037160000000000000000000 (by decide)
    (branch 15 0x8000000000ec0000000005100000000037160000000000000000000 (by decide)
    (leaf 16 0x8000000000ec0000000005100000000037160000000000000000000 (by decide) (by decide +kernel))
    (branch 16 0x9000000024ed0000000005100000000037164000000000000000000 (by decide)
    (leaf 17 0x9000000012ed0000000005100000000037164000000000000000000 (by decide) (by decide +kernel))
    (branch 17 0xa000000012ed0000000005140000000037166000000000000000000 (by decide)
    (leaf 18 0xa000000009ed0000000005140000000037166000000000000000000 (by decide) (by decide +kernel))
    (forced 18 0xb0000000a9ed8000000005140000000037167000000000000000000 (by decide)
    (branch 19 0xb000000054ed8000000005140000000037167000000000000000000 (by decide)
    (leaf 20 0xb00000002aed8000000005140000000037167000000000000000000 (by decide) (by decide +kernel))
    (branch 20 0xc0000000eaedc000000005140000000037167400000000000000000 (by decide)
    (leaf 21 0xc000000075edc000000005140000000037167400000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xd0000000fdedc000000005150000000037167600000000000000000 (by decide) (by decide +kernel))))))))
    (branch 15 0x9000000010ec0000000005180000000037168000000000000000000 (by decide)
    (leaf 16 0x9000000008ec0000000005180000000037168000000000000000000 (by decide) (by decide +kernel))
    (branch 16 0xa00000002ced000000000518000000003716c000000000000000000 (by decide)
    (leaf 17 0xa000000016ed000000000518000000003716c000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0xb000000017ed00000000051c000000003716e000000000000000000 (by decide) (by decide +kernel))))))))
    (branch 11 0x7000000014e80000000005200000000037180000000000000000000 (by decide)
    (branch 12 0x700000000ae80000000005200000000037180000000000000000000 (by decide)
    (leaf 13 0x7000000005e80000000005200000000037180000000000000000000 (by decide) (by decide +kernel))
    (forced 13 0x8000000005e800000000053000000000371a0000000000000000000 (by decide)
    (branch 14 0x8000000002e800000000053000000000371a0000000000000000000 (by decide)
    (forced 15 0x8000000001e800000000053000000000371a0000000000000000000 (by decide)
    (branch 16 0x8000000000e800000000053000000000371a0000000000000000000 (by decide)
    (leaf 17 0x8000000000e800000000053000000000371a0000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x9000000020e800000000053400000000371a2000000000000000000 (by decide) (by decide +kernel))))
    (forced 15 0x9000000013e800000000053800000000371a8000000000000000000 (by decide)
    (forced 16 0x9000000009e800000000053800000000371a8000000000000000000 (by decide)
    (branch 17 0x9000000004e800000000053800000000371a8000000000000000000 (by decide)
    (branch 18 0x9000000002e800000000053800000000371a8000000000000000000 (by decide)
    (leaf 19 0x9000000001e800000000053800000000371a8000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xa000000109e800000000053a00000000371a8800000000000000000 (by decide) (by decide +kernel)))
    (leaf 18 0xa0000000c2e880000000053800000000371a9000000000000000000 (by decide) (by decide +kernel))))))))
    (forced 12 0x800000000bec00000000052000000000371c0000000000000000000 (by decide)
    (forced 13 0x8000000005ec00000000052000000000371c0000000000000000000 (by decide)
    (branch 14 0x8000000002ec00000000052000000000371c0000000000000000000 (by decide)
    (forced 15 0x8000000001ec00000000052000000000371c0000000000000000000 (by decide)
    (branch 16 0x8000000000ec00000000052000000000371c0000000000000000000 (by decide)
    (leaf 17 0x8000000000ec00000000052000000000371c0000000000000000000 (by decide) (by decide +kernel))
    (branch 17 0x9000000020ec00000000052400000000371c2000000000000000000 (by decide)
    (branch 18 0x9000000010ec00000000052400000000371c2000000000000000000 (by decide)
    (leaf 19 0x9000000008ec00000000052400000000371c2000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xa000000148ec00000000052600000000371c2800000000000000000 (by decide) (by decide +kernel)))
    (leaf 18 0xa0000000f0ec80000000052400000000371c3000000000000000000 (by decide) (by decide +kernel)))))
    (forced 15 0x9000000011ec00000000052800000000371c8000000000000000000 (by decide)
    (branch 16 0x9000000008ec00000000052800000000371c8000000000000000000 (by decide)
    (branch 17 0x9000000004ec00000000052800000000371c8000000000000000000 (by decide)
    (branch 18 0x9000000002ec00000000052800000000371c8000000000000000000 (by decide)
    (leaf 19 0x9000000001ec00000000052800000000371c8000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xa000000149ec00000000052a00000000371c8800000000000000000 (by decide) (by decide +kernel)))
    (leaf 18 0xa0000000e6ec80000000052800000000371c9000000000000000000 (by decide) (by decide +kernel)))
    (branch 17 0xa000000024ec00000000052c00000000371ca000000000000000000 (by decide)
    (leaf 18 0xa000000012ec00000000052c00000000371ca000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0xb0000000f6ec80000000052c00000000371cb000000000000000000 (by decide) (by decide +kernel)))))))))))
    (branch 9 0x6000000008e00000000005400000000037200000000000000000000 (by decide)
    (branch 10 0x6000000004e00000000005400000000037200000000000000000000 (by decide)
    (branch 11 0x6000000002e00000000005400000000037200000000000000000000 (by decide)
    (forced 12 0x6000000001e00000000005400000000037200000000000000000000 (by decide)
    (branch 13 0x6000000000e00000000005400000000037200000000000000000000 (by decide)
    (leaf 14 0x6000000000e00000000005400000000037200000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x7000000010e20000000005400000000037210000000000000000000 (by decide) (by decide +kernel))))
    (forced 12 0x7000000005e40000000005400000000037240000000000000000000 (by decide)
    (branch 13 0x7000000002e40000000005400000000037240000000000000000000 (by decide)
    (leaf 14 0x7000000001e40000000005400000000037240000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x8000000011e60000000005400000000037250000000000000000000 (by decide) (by decide +kernel)))))
    (branch 11 0x7000000012e00000000005600000000037280000000000000000000 (by decide)
    (forced 12 0x7000000009e00000000005600000000037280000000000000000000 (by decide)
    (branch 13 0x7000000004e00000000005600000000037280000000000000000000 (by decide)
    (branch 14 0x7000000002e00000000005600000000037280000000000000000000 (by decide)
    (leaf 15 0x7000000001e00000000005600000000037280000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x8000000001e00000000005680000000037288000000000000000000 (by decide) (by decide +kernel)))
    (branch 14 0x8000000012e20000000005600000000037290000000000000000000 (by decide)
    (leaf 15 0x8000000009e20000000005600000000037290000000000000000000 (by decide) (by decide +kernel))
    (forced 15 0x9000000009e20000000005680000000037298000000000000000000 (by decide)
    (branch 16 0x9000000004e20000000005680000000037298000000000000000000 (by decide)
    (leaf 17 0x9000000002e20000000005680000000037298000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0xa0000000a6e200000000056c000000003729a000000000000000000 (by decide) (by decide +kernel)))))))
    (forced 12 0x800000000de400000000056000000000372c0000000000000000000 (by decide)
    (branch 13 0x8000000006e400000000056000000000372c0000000000000000000 (by decide)
    (forced 14 0x8000000003e400000000056000000000372c0000000000000000000 (by decide)
    (forced 15 0x8000000001e400000000056000000000372c0000000000000000000 (by decide)
    (branch 16 0x8000000000e400000000056000000000372c0000000000000000000 (by decide)
    (leaf 17 0x8000000000e400000000056000000000372c0000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x90000000a0e400000000056400000000372c2000000000000000000 (by decide) (by decide +kernel)))))
    (forced 14 0x9000000013e600000000056000000000372d0000000000000000000 (by decide)
    (forced 15 0x9000000009e600000000056000000000372d0000000000000000000 (by decide)
    (branch 16 0x9000000004e600000000056000000000372d0000000000000000000 (by decide)
    (branch 17 0x9000000002e600000000056000000000372d0000000000000000000 (by decide)
    (forced 18 0x9000000001e600000000056000000000372d0000000000000000000 (by decide)
    (branch 19 0x9000000000e600000000056000000000372d0000000000000000000 (by decide)
    (leaf 20 0x9000000000e600000000056000000000372d0000000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xa000000180e640000000056000000000372d0400000000000000000 (by decide) (by decide +kernel))))
    (leaf 18 0xa000000061e680000000056000000000372d1000000000000000000 (by decide) (by decide +kernel)))
    (leaf 17 0xa0000000a6e600000000056400000000372d2000000000000000000 (by decide) (by decide +kernel)))))))))
    (branch 10 0x700000000ce80000000005400000000037300000000000000000000 (by decide)
    (branch 11 0x7000000006e80000000005400000000037300000000000000000000 (by decide)
    (forced 12 0x7000000003e80000000005400000000037300000000000000000000 (by decide)
    (forced 13 0x7000000001e80000000005400000000037300000000000000000000 (by decide)
    (branch 14 0x7000000000e80000000005400000000037300000000000000000000 (by decide)
    (leaf 15 0x7000000000e80000000005400000000037300000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x8000000010e80000000005480000000037308000000000000000000 (by decide) (by decide +kernel)))))
    (forced 12 0x8000000007ec0000000005400000000037340000000000000000000 (by decide)
    (forced 13 0x8000000003ec0000000005400000000037340000000000000000000 (by decide)
    (forced 14 0x8000000001ec0000000005400000000037340000000000000000000 (by decide)
    (branch 15 0x8000000000ec0000000005400000000037340000000000000000000 (by decide)
    (branch 16 0x8000000000ec0000000005400000000037340000000000000000000 (by decide)
    (branch 17 0x8000000000ec0000000005400000000037340000000000000000000 (by decide)
    (branch 18 0x8000000000ec0000000005400000000037340000000000000000000 (by decide)
    (leaf 19 0x8000000000ec0000000005400000000037340000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0x9000000140ec0000000005420000000037340800000000000000000 (by decide) (by decide +kernel)))
    (leaf 18 0x90000000a0ec8000000005400000000037341000000000000000000 (by decide) (by decide +kernel)))
    (leaf 17 0x9000000080ec0000000005440000000037342000000000000000000 (by decide) (by decide +kernel)))
    (branch 16 0x9000000060ed0000000005400000000037344000000000000000000 (by decide)
    (leaf 17 0x9000000030ed0000000005400000000037344000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0xa0000000b0ed0000000005440000000037346000000000000000000 (by decide) (by decide +kernel))))))))
    (forced 11 0x8000000017e80000000005600000000037380000000000000000000 (by decide)
    (forced 12 0x800000000be80000000005600000000037380000000000000000000 (by decide)
    (forced 13 0x8000000005e80000000005600000000037380000000000000000000 (by decide)
    (branch 14 0x8000000002e80000000005600000000037380000000000000000000 (by decide)
    (forced 15 0x8000000001e80000000005600000000037380000000000000000000 (by decide)
    (branch 16 0x8000000000e80000000005600000000037380000000000000000000 (by decide)
    (branch 17 0x8000000000e80000000005600000000037380000000000000000000 (by decide)
    (branch 18 0x8000000000e80000000005600000000037380000000000000000000 (by decide)
    (leaf 19 0x8000000000e80000000005600000000037380000000000000000000 (by decide) (by decide +kernel))
    (branch 19 0x9000000100e80000000005620000000037380800000000000000000 (by decide)
    (leaf 20 0x9000000080e80000000005620000000037380800000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xa000000180e84000000005620000000037380c00000000000000000 (by decide) (by decide +kernel))))
    (leaf 18 0x90000000c0e88000000005600000000037381000000000000000000 (by decide) (by decide +kernel)))
    (branch 17 0x90000000a0e80000000005640000000037382000000000000000000 (by decide)
    (leaf 18 0x9000000050e80000000005640000000037382000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0xa0000000d0e88000000005640000000037383000000000000000000 (by decide) (by decide +kernel)))))
    (forced 15 0x9000000011e80000000005680000000037388000000000000000000 (by decide)
    (branch 16 0x9000000008e80000000005680000000037388000000000000000000 (by decide)
    (branch 17 0x9000000004e80000000005680000000037388000000000000000000 (by decide)
    (branch 18 0x9000000002e80000000005680000000037388000000000000000000 (by decide)
    (forced 19 0x9000000001e80000000005680000000037388000000000000000000 (by decide)
    (branch 20 0x9000000000e80000000005680000000037388000000000000000000 (by decide)
    (leaf 21 0x9000000000e80000000005680000000037388000000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xa000000220e80000000005690000000037388200000000000000000 (by decide) (by decide +kernel))))
    (leaf 19 0xa000000109e800000000056a0000000037388800000000000000000 (by decide) (by decide +kernel)))
    (branch 18 0xa0000000c2e88000000005680000000037389000000000000000000 (by decide)
    (forced 19 0xa000000061e88000000005680000000037389000000000000000000 (by decide)
    (branch 20 0xa000000030e88000000005680000000037389000000000000000000 (by decide)
    (branch 21 0xa000000018e88000000005680000000037389000000000000000000 (by decide)
    (leaf 22 0xa00000000ce88000000005680000000037389000000000000000000 (by decide) (by decide +kernel))
    (branch 22 0xb00000000ce8a000000005680000000037389100000000000000000 (by decide)
    (leaf 23 0xb000000006e8a000000005680000000037389100000000000000000 (by decide) (by decide +kernel))
    (branch 23 0xc000000006e8a000000005688000000037389180000000000000000 (by decide)
    (leaf 24 0xc000000003e8a000000005688000000037389180000000000000000 (by decide) (by decide +kernel))
    (forced 24 0xd000000103e8b0000000056880000000373891c0000000000000000 (by decide)
    (leaf 25 0xd000000081e8b0000000056880000000373891c0000000000000000 (by decide) (by decide +kernel))))))
    (leaf 21 0xb00000023ce88000000005690000000037389200000000000000000 (by decide) (by decide +kernel))))
    (leaf 19 0xb000000169e880000000056a0000000037389800000000000000000 (by decide) (by decide +kernel))))
    (branch 17 0xa0000000a4e800000000056c000000003738a000000000000000000 (by decide)
    (leaf 18 0xa000000052e800000000056c000000003738a000000000000000000 (by decide) (by decide +kernel))
    (branch 18 0xb0000000d2e880000000056c000000003738b000000000000000000 (by decide)
    (leaf 19 0xb000000069e880000000056c000000003738b000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xc00000016be880000000056e000000003738b800000000000000000 (by decide) (by decide +kernel))))))))))))))))))
    (forced 3 0x3000000001800000000006000000000038000000000000000000000 (by decide)
    (branch 4 0x3000000000800000000006000000000038000000000000000000000 (by decide)
    (branch 5 0x3000000000800000000006000000000038000000000000000000000 (by decide)
    (branch 6 0x3000000000800000000006000000000038000000000000000000000 (by decide)
    (branch 7 0x3000000000800000000006000000000038000000000000000000000 (by decide)
    (branch 8 0x3000000000800000000006000000000038000000000000000000000 (by decide)
    (branch 9 0x3000000000800000000006000000000038000000000000000000000 (by decide)
    (leaf 10 0x3000000000800000000006000000000038000000000000000000000 (by decide) (by decide +kernel))
    (leaf 10 0x4000000000880000000006000000000038100000000000000000000 (by decide) (by decide +kernel)))
    (branch 9 0x4000000000800000000006400000000038200000000000000000000 (by decide)
    (leaf 10 0x4000000000800000000006400000000038200000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x5000000000880000000006400000000038300000000000000000000 (by decide)
    (leaf 11 0x5000000000880000000006400000000038300000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x6000000001880000000006600000000038380000000000000000000 (by decide) (by decide +kernel)))))
    (branch 8 0x4000000000900000000006000000000038400000000000000000000 (by decide)
    (branch 9 0x4000000000900000000006000000000038400000000000000000000 (by decide)
    (leaf 10 0x4000000000900000000006000000000038400000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x5000000000980000000006000000000038500000000000000000000 (by decide)
    (leaf 11 0x5000000000980000000006000000000038500000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x6000000000980000000006200000000038580000000000000000000 (by decide)
    (leaf 12 0x6000000000980000000006200000000038580000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x70000000039c00000000062000000000385c0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 9 0x5000000000900000000006400000000038600000000000000000000 (by decide)
    (branch 10 0x5000000000900000000006400000000038600000000000000000000 (by decide)
    (leaf 11 0x5000000000900000000006400000000038600000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x6000000000900000000006600000000038680000000000000000000 (by decide)
    (leaf 12 0x6000000000900000000006600000000038680000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x70000000009400000000066000000000386c0000000000000000000 (by decide)
    (leaf 13 0x70000000009400000000066000000000386c0000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x80000000139400000000067000000000386e0000000000000000000 (by decide) (by decide +kernel)))))
    (forced 10 0x6000000001980000000006400000000038700000000000000000000 (by decide)
    (branch 11 0x6000000000980000000006400000000038700000000000000000000 (by decide)
    (leaf 12 0x6000000000980000000006400000000038700000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x70000000029c0000000006400000000038740000000000000000000 (by decide)
    (leaf 13 0x70000000019c0000000006400000000038740000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x80000000119c0000000006500000000038760000000000000000000 (by decide) (by decide +kernel))))))))
    (branch 7 0x4000000000800000000006800000000038800000000000000000000 (by decide)
    (branch 8 0x4000000000800000000006800000000038800000000000000000000 (by decide)
    (branch 9 0x4000000000800000000006800000000038800000000000000000000 (by decide)
    (leaf 10 0x4000000000800000000006800000000038800000000000000000000 (by decide) (by decide +kernel))
    (branch 10 0x5000000000880000000006800000000038900000000000000000000 (by decide)
    (leaf 11 0x5000000000880000000006800000000038900000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x6000000008880000000006a00000000038980000000000000000000 (by decide) (by decide +kernel))))
    (branch 9 0x5000000000800000000006c00000000038a00000000000000000000 (by decide)
    (branch 10 0x5000000000800000000006c00000000038a00000000000000000000 (by decide)
    (leaf 11 0x5000000000800000000006c00000000038a00000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x600000000a800000000006e00000000038a80000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x6000000000880000000006c00000000038b00000000000000000000 (by decide)
    (branch 11 0x6000000000880000000006c00000000038b00000000000000000000 (by decide)
    (branch 12 0x6000000000880000000006c00000000038b00000000000000000000 (by decide)
    (leaf 13 0x6000000000880000000006c00000000038b00000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000024880000000006d00000000038b20000000000000000000 (by decide) (by decide +kernel)))
    (branch 12 0x70000000108c0000000006c00000000038b40000000000000000000 (by decide)
    (leaf 13 0x70000000088c0000000006c00000000038b40000000000000000000 (by decide) (by decide +kernel))
    (branch 13 0x800000002c8c0000000006d00000000038b60000000000000000000 (by decide)
    (leaf 14 0x80000000168c0000000006d00000000038b60000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x90000000178e0000000006d00000000038b70000000000000000000 (by decide) (by decide +kernel)))))
    (leaf 11 0x700000000b880000000006e00000000038b80000000000000000000 (by decide) (by decide +kernel)))))
    (branch 8 0x5000000000900000000006800000000038c00000000000000000000 (by decide)
    (branch 9 0x5000000000900000000006800000000038c00000000000000000000 (by decide)
    (branch 10 0x5000000000900000000006800000000038c00000000000000000000 (by decide)
    (leaf 11 0x5000000000900000000006800000000038c00000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x6000000008900000000006a00000000038c80000000000000000000 (by decide)
    (leaf 12 0x6000000004900000000006a00000000038c80000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x7000000014940000000006a00000000038cc0000000000000000000 (by decide)
    (leaf 13 0x700000000a940000000006a00000000038cc0000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x800000003b940000000006b00000000038ce0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 10 0x6000000000980000000006800000000038d00000000000000000000 (by decide)
    (branch 11 0x6000000000980000000006800000000038d00000000000000000000 (by decide)
    (leaf 12 0x6000000000980000000006800000000038d00000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x70000000129c0000000006800000000038d40000000000000000000 (by decide)
    (leaf 13 0x70000000099c0000000006800000000038d40000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x800000003d9c0000000006900000000038d60000000000000000000 (by decide) (by decide +kernel))))
    (branch 11 0x7000000008980000000006a00000000038d80000000000000000000 (by decide)
    (branch 12 0x7000000004980000000006a00000000038d80000000000000000000 (by decide)
    (branch 13 0x7000000002980000000006a00000000038d80000000000000000000 (by decide)
    (forced 14 0x7000000001980000000006a00000000038d80000000000000000000 (by decide)
    (branch 15 0x7000000000980000000006a00000000038d80000000000000000000 (by decide)
    (leaf 16 0x7000000000980000000006a00000000038d80000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0x8000000000990000000006a00000000038d84000000000000000000 (by decide) (by decide +kernel))))
    (leaf 14 0x80000000259a0000000006a00000000038d90000000000000000000 (by decide) (by decide +kernel)))
    (branch 13 0x8000000036980000000006b00000000038da0000000000000000000 (by decide)
    (leaf 14 0x800000001b980000000006b00000000038da0000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x900000003f9a0000000006b00000000038db0000000000000000000 (by decide) (by decide +kernel))))
    (forced 12 0x80000000179c0000000006a00000000038dc0000000000000000000 (by decide)
    (forced 13 0x800000000b9c0000000006a00000000038dc0000000000000000000 (by decide)
    (forced 14 0x80000000059c0000000006a00000000038dc0000000000000000000 (by decide)
    (branch 15 0x80000000029c0000000006a00000000038dc0000000000000000000 (by decide)
    (forced 16 0x80000000019c0000000006a00000000038dc0000000000000000000 (by decide)
    (branch 17 0x80000000009c0000000006a00000000038dc0000000000000000000 (by decide)
    (leaf 18 0x80000000009c0000000006a00000000038dc0000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0x90000000809c8000000006a00000000038dc1000000000000000000 (by decide) (by decide +kernel))))
    (forced 16 0x90000000099d0000000006a00000000038dc4000000000000000000 (by decide)
    (branch 17 0x90000000049d0000000006a00000000038dc4000000000000000000 (by decide)
    (leaf 18 0x90000000029d0000000006a00000000038dc4000000000000000000 (by decide) (by decide +kernel))
    (branch 18 0xa0000000829d8000000006a00000000038dc5000000000000000000 (by decide)
    (leaf 19 0xa0000000419d8000000006a00000000038dc5000000000000000000 (by decide) (by decide +kernel))
    (forced 19 0xb0000001c19d8000000006a20000000038dc5800000000000000000 (by decide)
    (branch 20 0xb0000000e09d8000000006a20000000038dc5800000000000000000 (by decide)
    (leaf 21 0xb0000000709d8000000006a20000000038dc5800000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xc0000003709d8000000006a30000000038dc5a00000000000000000 (by decide) (by decide +kernel))))))))))))))
    (forced 9 0x6000000001900000000006c00000000038e00000000000000000000 (by decide)
    (branch 10 0x6000000000900000000006c00000000038e00000000000000000000 (by decide)
    (branch 11 0x6000000000900000000006c00000000038e00000000000000000000 (by decide)
    (leaf 12 0x6000000000900000000006c00000000038e00000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x7000000010940000000006c00000000038e40000000000000000000 (by decide)
    (leaf 13 0x7000000008940000000006c00000000038e40000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x8000000038940000000006d00000000038e60000000000000000000 (by decide) (by decide +kernel))))
    (branch 11 0x700000000a900000000006e00000000038e80000000000000000000 (by decide)
    (forced 12 0x7000000005900000000006e00000000038e80000000000000000000 (by decide)
    (branch 13 0x7000000002900000000006e00000000038e80000000000000000000 (by decide)
    (forced 14 0x7000000001900000000006e00000000038e80000000000000000000 (by decide)
    (branch 15 0x7000000000900000000006e00000000038e80000000000000000000 (by decide)
    (leaf 16 0x7000000000900000000006e00000000038e80000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0x8000000040910000000006e00000000038e84000000000000000000 (by decide) (by decide +kernel))))
    (leaf 14 0x8000000025920000000006e00000000038e90000000000000000000 (by decide) (by decide +kernel))))
    (forced 12 0x8000000015940000000006e00000000038ec0000000000000000000 (by decide)
    (branch 13 0x800000000a940000000006e00000000038ec0000000000000000000 (by decide)
    (forced 14 0x8000000005940000000006e00000000038ec0000000000000000000 (by decide)
    (branch 15 0x8000000002940000000006e00000000038ec0000000000000000000 (by decide)
    (forced 16 0x8000000001940000000006e00000000038ec0000000000000000000 (by decide)
    (branch 17 0x8000000000940000000006e00000000038ec0000000000000000000 (by decide)
    (leaf 18 0x8000000000940000000006e00000000038ec0000000000000000000 (by decide) (by decide +kernel))
    (branch 18 0x9000000000948000000006e00000000038ec1000000000000000000 (by decide)
    (leaf 19 0x9000000000948000000006e00000000038ec1000000000000000000 (by decide) (by decide +kernel))
    (branch 19 0xa000000080948000000006e20000000038ec1800000000000000000 (by decide)
    (leaf 20 0xa000000040948000000006e20000000038ec1800000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xb00000014194c000000006e20000000038ec1c00000000000000000 (by decide) (by decide +kernel))))))
    (forced 16 0x9000000049950000000006e00000000038ec4000000000000000000 (by decide)
    (branch 17 0x9000000024950000000006e00000000038ec4000000000000000000 (by decide)
    (leaf 18 0x9000000012950000000006e00000000038ec4000000000000000000 (by decide) (by decide +kernel))
    (branch 18 0xa000000012958000000006e00000000038ec5000000000000000000 (by decide)
    (leaf 19 0xa000000009958000000006e00000000038ec5000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xb000000089958000000006e20000000038ec5800000000000000000 (by decide) (by decide +kernel)))))))
    (forced 14 0x9000000025960000000006e00000000038ed0000000000000000000 (by decide)
    (branch 15 0x9000000012960000000006e00000000038ed0000000000000000000 (by decide)
    (forced 16 0x9000000009960000000006e00000000038ed0000000000000000000 (by decide)
    (branch 17 0x9000000004960000000006e00000000038ed0000000000000000000 (by decide)
    (leaf 18 0x9000000002960000000006e00000000038ed0000000000000000000 (by decide) (by decide +kernel))
    (branch 18 0xa000000002968000000006e00000000038ed1000000000000000000 (by decide)
    (forced 19 0xa000000001968000000006e00000000038ed1000000000000000000 (by decide)
    (branch 20 0xa000000000968000000006e00000000038ed1000000000000000000 (by decide)
    (branch 21 0xa000000000968000000006e00000000038ed1000000000000000000 (by decide)
    (leaf 22 0xa000000000968000000006e00000000038ed1000000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xb00000020896a000000006e00000000038ed1100000000000000000 (by decide) (by decide +kernel)))
    (leaf 21 0xb000000340968000000006e10000000038ed1200000000000000000 (by decide) (by decide +kernel))))
    (leaf 19 0xb000000091968000000006e20000000038ed1800000000000000000 (by decide) (by decide +kernel)))))
    (leaf 16 0xa00000004b970000000006e00000000038ed4000000000000000000 (by decide) (by decide +kernel))))))))))))
    (branch 6 0x4000000000a00000000006000000000039000000000000000000000 (by decide)
    (branch 7 0x4000000000a00000000006000000000039000000000000000000000 (by decide)
    (branch 8 0x4000000000a00000000006000000000039000000000000000000000 (by decide)
    (branch 9 0x4000000000a00000000006000000000039000000000000000000000 (by decide)
    (branch 10 0x4000000000a00000000006000000000039000000000000000000000 (by decide)
    (leaf 11 0x4000000000a00000000006000000000039000000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x5000000010a00000000006200000000039080000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x5000000008a80000000006000000000039100000000000000000000 (by decide)
    (leaf 11 0x5000000004a80000000006000000000039100000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x6000000014a80000000006200000000039180000000000000000000 (by decide) (by decide +kernel))))
    (branch 9 0x5000000004a00000000006400000000039200000000000000000000 (by decide)
    (branch 10 0x5000000002a00000000006400000000039200000000000000000000 (by decide)
    (leaf 11 0x5000000001a00000000006400000000039200000000000000000000 (by decide) (by decide +kernel))
    (leaf 11 0x6000000011a00000000006600000000039280000000000000000000 (by decide) (by decide +kernel)))
    (branch 10 0x600000000aa80000000006400000000039300000000000000000000 (by decide)
    (leaf 11 0x6000000005a80000000006400000000039300000000000000000000 (by decide) (by decide +kernel))
    (forced 11 0x7000000015a80000000006600000000039380000000000000000000 (by decide)
    (branch 12 0x700000000aa80000000006600000000039380000000000000000000 (by decide)
    (leaf 13 0x7000000005a80000000006600000000039380000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x8000000007a800000000067000000000393a0000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 8 0x5000000000b00000000006000000000039400000000000000000000 (by decide)
    (branch 9 0x5000000000b00000000006000000000039400000000000000000000 (by decide)
    (branch 10 0x5000000000b00000000006000000000039400000000000000000000 (by decide)
    (branch 11 0x5000000000b00000000006000000000039400000000000000000000 (by decide)
    (leaf 12 0x5000000000b00000000006000000000039400000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x6000000000b40000000006000000000039440000000000000000000 (by decide)
    (leaf 13 0x6000000000b40000000006000000000039440000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000010b40000000006100000000039460000000000000000000 (by decide) (by decide +kernel))))
    (branch 11 0x6000000010b00000000006200000000039480000000000000000000 (by decide)
    (leaf 12 0x6000000008b00000000006200000000039480000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x7000000008b400000000062000000000394c0000000000000000000 (by decide)
    (leaf 13 0x7000000004b400000000062000000000394c0000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x8000000015b400000000063000000000394e0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 10 0x600000000ab80000000006000000000039500000000000000000000 (by decide)
    (leaf 11 0x6000000005b80000000006000000000039500000000000000000000 (by decide) (by decide +kernel))
    (forced 11 0x7000000015b80000000006200000000039580000000000000000000 (by decide)
    (branch 12 0x700000000ab80000000006200000000039580000000000000000000 (by decide)
    (leaf 13 0x7000000005b80000000006200000000039580000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x8000000015b800000000063000000000395a0000000000000000000 (by decide) (by decide +kernel))))))
    (branch 9 0x6000000004b00000000006400000000039600000000000000000000 (by decide)
    (branch 10 0x6000000002b00000000006400000000039600000000000000000000 (by decide)
    (forced 11 0x6000000001b00000000006400000000039600000000000000000000 (by decide)
    (branch 12 0x6000000000b00000000006400000000039600000000000000000000 (by decide)
    (leaf 13 0x6000000000b00000000006400000000039600000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000010b00000000006500000000039620000000000000000000 (by decide) (by decide +kernel))))
    (forced 11 0x7000000011b00000000006600000000039680000000000000000000 (by decide)
    (branch 12 0x7000000008b00000000006600000000039680000000000000000000 (by decide)
    (branch 13 0x7000000004b00000000006600000000039680000000000000000000 (by decide)
    (leaf 14 0x7000000002b00000000006600000000039680000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x8000000026b20000000006600000000039690000000000000000000 (by decide) (by decide +kernel)))
    (branch 13 0x8000000016b000000000067000000000396a0000000000000000000 (by decide)
    (leaf 14 0x800000000bb000000000067000000000396a0000000000000000000 (by decide) (by decide +kernel))
    (forced 14 0x900000002fb200000000067000000000396b0000000000000000000 (by decide)
    (forced 15 0x9000000017b200000000067000000000396b0000000000000000000 (by decide)
    (forced 16 0x900000000bb200000000067000000000396b0000000000000000000 (by decide)
    (forced 17 0x9000000005b200000000067000000000396b0000000000000000000 (by decide)
    (branch 18 0x9000000002b200000000067000000000396b0000000000000000000 (by decide)
    (leaf 19 0x9000000001b200000000067000000000396b0000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xa000000091b200000000067200000000396b0800000000000000000 (by decide) (by decide +kernel)))))))))))
    (forced 10 0x700000000bb80000000006400000000039700000000000000000000 (by decide)
    (forced 11 0x7000000005b80000000006400000000039700000000000000000000 (by decide)
    (branch 12 0x7000000002b80000000006400000000039700000000000000000000 (by decide)
    (forced 13 0x7000000001b80000000006400000000039700000000000000000000 (by decide)
    (branch 14 0x7000000000b80000000006400000000039700000000000000000000 (by decide)
    (leaf 15 0x7000000000b80000000006400000000039700000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x8000000060b80000000006480000000039708000000000000000000 (by decide) (by decide +kernel))))
    (forced 13 0x8000000011b80000000006500000000039720000000000000000000 (by decide)
    (branch 14 0x8000000008b80000000006500000000039720000000000000000000 (by decide)
    (leaf 15 0x8000000004b80000000006500000000039720000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x9000000064b80000000006580000000039728000000000000000000 (by decide) (by decide +kernel))))))))))
    (branch 7 0x5000000000a00000000006800000000039800000000000000000000 (by decide)
    (branch 8 0x5000000000a00000000006800000000039800000000000000000000 (by decide)
    (branch 9 0x5000000000a00000000006800000000039800000000000000000000 (by decide)
    (branch 10 0x5000000000a00000000006800000000039800000000000000000000 (by decide)
    (branch 11 0x5000000000a00000000006800000000039800000000000000000000 (by decide)
    (branch 12 0x5000000000a00000000006800000000039800000000000000000000 (by decide)
    (leaf 13 0x5000000000a00000000006800000000039800000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x6000000020a00000000006900000000039820000000000000000000 (by decide) (by decide +kernel)))
    (leaf 12 0x6000000010a40000000006800000000039840000000000000000000 (by decide) (by decide +kernel)))
    (branch 11 0x6000000018a00000000006a00000000039880000000000000000000 (by decide)
    (leaf 12 0x600000000ca00000000006a00000000039880000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x700000001ca40000000006a000000000398c0000000000000000000 (by decide) (by decide +kernel))))
    (branch 10 0x6000000008a80000000006800000000039900000000000000000000 (by decide)
    (branch 11 0x6000000004a80000000006800000000039900000000000000000000 (by decide)
    (branch 12 0x6000000002a80000000006800000000039900000000000000000000 (by decide)
    (leaf 13 0x6000000001a80000000006800000000039900000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000025a80000000006900000000039920000000000000000000 (by decide) (by decide +kernel)))
    (branch 12 0x7000000012ac0000000006800000000039940000000000000000000 (by decide)
    (forced 13 0x7000000009ac0000000006800000000039940000000000000000000 (by decide)
    (branch 14 0x7000000004ac0000000006800000000039940000000000000000000 (by decide)
    (leaf 15 0x7000000002ac0000000006800000000039940000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x8000000002ac0000000006880000000039948000000000000000000 (by decide) (by decide +kernel))))
    (leaf 13 0x800000002dac0000000006900000000039960000000000000000000 (by decide) (by decide +kernel))))
    (branch 11 0x700000001ca80000000006a00000000039980000000000000000000 (by decide)
    (branch 12 0x700000000ea80000000006a00000000039980000000000000000000 (by decide)
    (leaf 13 0x7000000007a80000000006a00000000039980000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x8000000027a80000000006b000000000399a0000000000000000000 (by decide) (by decide +kernel)))
    (leaf 12 0x800000001fac0000000006a000000000399c0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 9 0x6000000004a00000000006c00000000039a00000000000000000000 (by decide)
    (branch 10 0x6000000002a00000000006c00000000039a00000000000000000000 (by decide)
    (forced 11 0x6000000001a00000000006c00000000039a00000000000000000000 (by decide)
    (branch 12 0x6000000000a00000000006c00000000039a00000000000000000000 (by decide)
    (branch 13 0x6000000000a00000000006c00000000039a00000000000000000000 (by decide)
    (leaf 14 0x6000000000a00000000006c00000000039a00000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x7000000000a20000000006c00000000039a10000000000000000000 (by decide) (by decide +kernel)))
    (branch 13 0x7000000020a00000000006d00000000039a20000000000000000000 (by decide)
    (leaf 14 0x7000000010a00000000006d00000000039a20000000000000000000 (by decide) (by decide +kernel))
    (branch 14 0x8000000010a20000000006d00000000039a30000000000000000000 (by decide)
    (leaf 15 0x8000000008a20000000006d00000000039a30000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x9000000029a20000000006d80000000039a38000000000000000000 (by decide) (by decide +kernel))))))
    (forced 11 0x700000001ba00000000006e00000000039a80000000000000000000 (by decide)
    (forced 12 0x700000000da00000000006e00000000039a80000000000000000000 (by decide)
    (branch 13 0x7000000006a00000000006e00000000039a80000000000000000000 (by decide)
    (leaf 14 0x7000000003a00000000006e00000000039a80000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x8000000003a20000000006e00000000039a90000000000000000000 (by decide) (by decide +kernel))))))
    (branch 10 0x700000000aa80000000006c00000000039b00000000000000000000 (by decide)
    (forced 11 0x7000000005a80000000006c00000000039b00000000000000000000 (by decide)
    (branch 12 0x7000000002a80000000006c00000000039b00000000000000000000 (by decide)
    (forced 13 0x7000000001a80000000006c00000000039b00000000000000000000 (by decide)
    (branch 14 0x7000000000a80000000006c00000000039b00000000000000000000 (by decide)
    (leaf 15 0x7000000000a80000000006c00000000039b00000000000000000000 (by decide) (by decide +kernel))
    (branch 15 0x8000000020a80000000006c80000000039b08000000000000000000 (by decide)
    (leaf 16 0x8000000010a80000000006c80000000039b08000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0x9000000050a90000000006c80000000039b0c000000000000000000 (by decide) (by decide +kernel)))))
    (forced 13 0x8000000025a80000000006d00000000039b20000000000000000000 (by decide)
    (branch 14 0x8000000012a80000000006d00000000039b20000000000000000000 (by decide)
    (forced 15 0x8000000009a80000000006d00000000039b20000000000000000000 (by decide)
    (branch 16 0x8000000004a80000000006d00000000039b20000000000000000000 (by decide)
    (branch 17 0x8000000002a80000000006d00000000039b20000000000000000000 (by decide)
    (leaf 18 0x8000000001a80000000006d00000000039b20000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0x9000000081a88000000006d00000000039b21000000000000000000 (by decide) (by decide +kernel)))
    (leaf 17 0x90000000caa80000000006d40000000039b22000000000000000000 (by decide) (by decide +kernel))))
    (forced 15 0x9000000029a80000000006d80000000039b28000000000000000000 (by decide)
    (branch 16 0x9000000014a80000000006d80000000039b28000000000000000000 (by decide)
    (leaf 17 0x900000000aa80000000006d80000000039b28000000000000000000 (by decide) (by decide +kernel))
    (branch 17 0xa0000000caa80000000006dc0000000039b2a000000000000000000 (by decide)
    (leaf 18 0xa000000065a80000000006dc0000000039b2a000000000000000000 (by decide) (by decide +kernel))
    (forced 18 0xb0000000e5a88000000006dc0000000039b2b000000000000000000 (by decide)
    (branch 19 0xb000000072a88000000006dc0000000039b2b000000000000000000 (by decide)
    (leaf 20 0xb000000039a88000000006dc0000000039b2b000000000000000000 (by decide) (by decide +kernel))
    (forced 20 0xc000000079a8c000000006dc0000000039b2b400000000000000000 (by decide)
    (branch 21 0xc00000003ca8c000000006dc0000000039b2b400000000000000000 (by decide)
    (leaf 22 0xc00000001ea8c000000006dc0000000039b2b400000000000000000 (by decide) (by decide +kernel))
    (branch 22 0xd00000001ea8e000000006dc0000000039b2b500000000000000000 (by decide)
    (leaf 23 0xd00000000fa8e000000006dc0000000039b2b500000000000000000 (by decide) (by decide +kernel))
    (forced 23 0xe00000029fa8e000000006dc8000000039b2b580000000000000000 (by decide)
    (forced 24 0xe00000014fa8e000000006dc8000000039b2b580000000000000000 (by decide)
    (leaf 25 0xe0000000a7a8e000000006dc8000000039b2b580000000000000000 (by decide) (by decide +kernel))))))))))))))))
    (forced 11 0x800000001fa80000000006e00000000039b80000000000000000000 (by decide)
    (forced 12 0x800000000fa80000000006e00000000039b80000000000000000000 (by decide)
    (forced 13 0x8000000007a80000000006e00000000039b80000000000000000000 (by decide)
    (forced 14 0x8000000003a80000000006e00000000039b80000000000000000000 (by decide)
    (forced 15 0x8000000001a80000000006e00000000039b80000000000000000000 (by decide)
    (branch 16 0x8000000000a80000000006e00000000039b80000000000000000000 (by decide)
    (branch 17 0x8000000000a80000000006e00000000039b80000000000000000000 (by decide)
    (branch 18 0x8000000000a80000000006e00000000039b80000000000000000000 (by decide)
    (leaf 19 0x8000000000a80000000006e00000000039b80000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0x9000000180a80000000006e20000000039b80800000000000000000 (by decide) (by decide +kernel)))
    (branch 18 0x9000000080a88000000006e00000000039b81000000000000000000 (by decide)
    (branch 19 0x9000000040a88000000006e00000000039b81000000000000000000 (by decide)
    (leaf 20 0x9000000020a88000000006e00000000039b81000000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xa000000120a8c000000006e00000000039b81400000000000000000 (by decide) (by decide +kernel)))
    (leaf 19 0xa0000001c0a88000000006e20000000039b81800000000000000000 (by decide) (by decide +kernel))))
    (leaf 17 0x90000000c0a80000000006e40000000039b82000000000000000000 (by decide) (by decide +kernel)))))))))))
    (forced 8 0x6000000001b00000000006800000000039c00000000000000000000 (by decide)
    (branch 9 0x6000000000b00000000006800000000039c00000000000000000000 (by decide)
    (branch 10 0x6000000000b00000000006800000000039c00000000000000000000 (by decide)
    (branch 11 0x6000000000b00000000006800000000039c00000000000000000000 (by decide)
    (branch 12 0x6000000000b00000000006800000000039c00000000000000000000 (by decide)
    (branch 13 0x6000000000b00000000006800000000039c00000000000000000000 (by decide)
    (leaf 14 0x6000000000b00000000006800000000039c00000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x7000000020b20000000006800000000039c10000000000000000000 (by decide) (by decide +kernel)))
    (leaf 13 0x7000000030b00000000006900000000039c20000000000000000000 (by decide) (by decide +kernel)))
    (branch 12 0x7000000010b40000000006800000000039c40000000000000000000 (by decide)
    (branch 13 0x7000000008b40000000006800000000039c40000000000000000000 (by decide)
    (branch 14 0x7000000004b40000000006800000000039c40000000000000000000 (by decide)
    (leaf 15 0x7000000002b40000000006800000000039c40000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x8000000042b40000000006880000000039c48000000000000000000 (by decide) (by decide +kernel)))
    (leaf 14 0x8000000024b60000000006800000000039c50000000000000000000 (by decide) (by decide +kernel)))
    (branch 13 0x8000000038b40000000006900000000039c60000000000000000000 (by decide)
    (leaf 14 0x800000001cb40000000006900000000039c60000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x900000003db60000000006900000000039c70000000000000000000 (by decide) (by decide +kernel)))))
    (branch 11 0x7000000018b00000000006a00000000039c80000000000000000000 (by decide)
    (branch 12 0x700000000cb00000000006a00000000039c80000000000000000000 (by decide)
    (branch 13 0x7000000006b00000000006a00000000039c80000000000000000000 (by decide)
    (forced 14 0x7000000003b00000000006a00000000039c80000000000000000000 (by decide)
    (forced 15 0x7000000001b00000000006a00000000039c80000000000000000000 (by decide)
    (branch 16 0x7000000000b00000000006a00000000039c80000000000000000000 (by decide)
    (leaf 17 0x7000000000b00000000006a00000000039c80000000000000000000 (by decide) (by decide +kernel))
    (branch 17 0x8000000000b00000000006a40000000039c82000000000000000000 (by decide)
    (leaf 18 0x8000000000b00000000006a40000000039c82000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0x9000000000b08000000006a40000000039c83000000000000000000 (by decide) (by decide +kernel))))))
    (leaf 14 0x8000000027b20000000006a00000000039c90000000000000000000 (by decide) (by decide +kernel)))
    (branch 13 0x8000000036b00000000006b00000000039ca0000000000000000000 (by decide)
    (forced 14 0x800000001bb00000000006b00000000039ca0000000000000000000 (by decide)
    (forced 15 0x800000000db00000000006b00000000039ca0000000000000000000 (by decide)
    (branch 16 0x8000000006b00000000006b00000000039ca0000000000000000000 (by decide)
    (leaf 17 0x8000000003b00000000006b00000000039ca0000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x9000000003b00000000006b40000000039ca2000000000000000000 (by decide) (by decide +kernel)))))
    (leaf 14 0x900000003fb20000000006b00000000039cb0000000000000000000 (by decide) (by decide +kernel))))
    (branch 12 0x800000001cb40000000006a00000000039cc0000000000000000000 (by decide)
    (branch 13 0x800000000eb40000000006a00000000039cc0000000000000000000 (by decide)
    (forced 14 0x8000000007b40000000006a00000000039cc0000000000000000000 (by decide)
    (forced 15 0x8000000003b40000000006a00000000039cc0000000000000000000 (by decide)
    (forced 16 0x8000000001b40000000006a00000000039cc0000000000000000000 (by decide)
    (branch 17 0x8000000000b40000000006a00000000039cc0000000000000000000 (by decide)
    (leaf 18 0x8000000000b40000000006a00000000039cc0000000000000000000 (by decide) (by decide +kernel))
    (branch 18 0x9000000020b48000000006a00000000039cc1000000000000000000 (by decide)
    (leaf 19 0x9000000010b48000000006a00000000039cc1000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xa000000090b48000000006a20000000039cc1800000000000000000 (by decide) (by decide +kernel)))))))
    (forced 14 0x9000000027b60000000006a00000000039cd0000000000000000000 (by decide)
    (forced 15 0x9000000013b60000000006a00000000039cd0000000000000000000 (by decide)
    (forced 16 0x9000000009b60000000006a00000000039cd0000000000000000000 (by decide)
    (branch 17 0x9000000004b60000000006a00000000039cd0000000000000000000 (by decide)
    (leaf 18 0x9000000002b60000000006a00000000039cd0000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0xa000000022b68000000006a00000000039cd1000000000000000000 (by decide) (by decide +kernel)))))))
    (forced 13 0x900000003fb40000000006b00000000039ce0000000000000000000 (by decide)
    (forced 14 0x900000001fb40000000006b00000000039ce0000000000000000000 (by decide)
    (forced 15 0x900000000fb40000000006b00000000039ce0000000000000000000 (by decide)
    (forced 16 0x9000000007b40000000006b00000000039ce0000000000000000000 (by decide)
    (forced 17 0x9000000003b40000000006b00000000039ce0000000000000000000 (by decide)
    (forced 18 0x9000000001b40000000006b00000000039ce0000000000000000000 (by decide)
    (branch 19 0x9000000000b40000000006b00000000039ce0000000000000000000 (by decide)
    (branch 20 0x9000000000b40000000006b00000000039ce0000000000000000000 (by decide)
    (leaf 21 0x9000000000b40000000006b00000000039ce0000000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xa000000300b40000000006b10000000039ce0200000000000000000 (by decide) (by decide +kernel)))
    (leaf 20 0xa000000140b44000000006b00000000039ce0400000000000000000 (by decide) (by decide +kernel))))))))))))
    (branch 10 0x700000000ab80000000006800000000039d00000000000000000000 (by decide)
    (forced 11 0x7000000005b80000000006800000000039d00000000000000000000 (by decide)
    (branch 12 0x7000000002b80000000006800000000039d00000000000000000000 (by decide)
    (forced 13 0x7000000001b80000000006800000000039d00000000000000000000 (by decide)
    (branch 14 0x7000000000b80000000006800000000039d00000000000000000000 (by decide)
    (branch 15 0x7000000000b80000000006800000000039d00000000000000000000 (by decide)
    (leaf 16 0x7000000000b80000000006800000000039d00000000000000000000 (by decide) (by decide +kernel))
    (branch 16 0x8000000000b90000000006800000000039d04000000000000000000 (by decide)
    (branch 17 0x8000000000b90000000006800000000039d04000000000000000000 (by decide)
    (leaf 18 0x8000000000b90000000006800000000039d04000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0x9000000080b98000000006800000000039d05000000000000000000 (by decide) (by decide +kernel)))
    (leaf 17 0x9000000040b90000000006840000000039d06000000000000000000 (by decide) (by decide +kernel))))
    (branch 15 0x8000000040b80000000006880000000039d08000000000000000000 (by decide)
    (leaf 16 0x8000000020b80000000006880000000039d08000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0x9000000020b90000000006880000000039d0c000000000000000000 (by decide) (by decide +kernel)))))
    (forced 13 0x8000000035b80000000006900000000039d20000000000000000000 (by decide)
    (branch 14 0x800000001ab80000000006900000000039d20000000000000000000 (by decide)
    (leaf 15 0x800000000db80000000006900000000039d20000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x900000004db80000000006980000000039d28000000000000000000 (by decide) (by decide +kernel))))))
    (forced 11 0x800000001db80000000006a00000000039d80000000000000000000 (by decide)
    (branch 12 0x800000000eb80000000006a00000000039d80000000000000000000 (by decide)
    (forced 13 0x8000000007b80000000006a00000000039d80000000000000000000 (by decide)
    (forced 14 0x8000000003b80000000006a00000000039d80000000000000000000 (by decide)
    (forced 15 0x8000000001b80000000006a00000000039d80000000000000000000 (by decide)
    (branch 16 0x8000000000b80000000006a00000000039d80000000000000000000 (by decide)
    (branch 17 0x8000000000b80000000006a00000000039d80000000000000000000 (by decide)
    (branch 18 0x8000000000b80000000006a00000000039d80000000000000000000 (by decide)
    (branch 19 0x8000000000b80000000006a00000000039d80000000000000000000 (by decide)
    (leaf 20 0x8000000000b80000000006a00000000039d80000000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0x9000000100b84000000006a00000000039d80400000000000000000 (by decide) (by decide +kernel)))
    (leaf 19 0x9000000180b80000000006a20000000039d80800000000000000000 (by decide) (by decide +kernel)))
    (branch 18 0x9000000080b88000000006a00000000039d81000000000000000000 (by decide)
    (leaf 19 0x9000000040b88000000006a00000000039d81000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xa0000001c0b88000000006a20000000039d81800000000000000000 (by decide) (by decide +kernel))))
    (branch 17 0x9000000040b80000000006a40000000039d82000000000000000000 (by decide)
    (branch 18 0x9000000020b80000000006a40000000039d82000000000000000000 (by decide)
    (branch 19 0x9000000010b80000000006a40000000039d82000000000000000000 (by decide)
    (leaf 20 0x9000000008b80000000006a40000000039d82000000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xa000000108b84000000006a40000000039d82400000000000000000 (by decide) (by decide +kernel)))
    (leaf 19 0xa000000190b80000000006a60000000039d82800000000000000000 (by decide) (by decide +kernel)))
    (branch 18 0xa0000000a0b88000000006a40000000039d83000000000000000000 (by decide)
    (branch 19 0xa000000050b88000000006a40000000039d83000000000000000000 (by decide)
    (leaf 20 0xa000000028b88000000006a40000000039d83000000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xb000000128b8c000000006a40000000039d83400000000000000000 (by decide) (by decide +kernel)))
    (leaf 19 0xb0000001d1b88000000006a60000000039d83800000000000000000 (by decide) (by decide +kernel))))))))
    (forced 13 0x9000000037b80000000006b00000000039da0000000000000000000 (by decide)
    (forced 14 0x900000001bb80000000006b00000000039da0000000000000000000 (by decide)
    (forced 15 0x900000000db80000000006b00000000039da0000000000000000000 (by decide)
    (branch 16 0x9000000006b80000000006b00000000039da0000000000000000000 (by decide)
    (forced 17 0x9000000003b80000000006b00000000039da0000000000000000000 (by decide)
    (forced 18 0x9000000001b80000000006b00000000039da0000000000000000000 (by decide)
    (branch 19 0x9000000000b80000000006b00000000039da0000000000000000000 (by decide)
    (branch 20 0x9000000000b80000000006b00000000039da0000000000000000000 (by decide)
    (branch 21 0x9000000000b80000000006b00000000039da0000000000000000000 (by decide)
    (leaf 22 0x9000000000b80000000006b00000000039da0000000000000000000 (by decide) (by decide +kernel))
    (branch 22 0xa000000000b82000000006b00000000039da0100000000000000000 (by decide)
    (leaf 23 0xa000000000b82000000006b00000000039da0100000000000000000 (by decide) (by decide +kernel))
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
    (forced 23 0xc000000281b82000000006b18000000039da0380000000000000000 (by decide)
    (branch 24 0xc000000140b82000000006b18000000039da0380000000000000000 (by decide)
    (leaf 25 0xc0000000a0b82000000006b18000000039da0380000000000000000 (by decide) (by decide +kernel))
    (leaf 25 0xd0000008a2b82000000006b1c000000039da03a0000000000000000 (by decide) (by decide +kernel)))))))
    (branch 20 0xa000000140b84000000006b00000000039da0400000000000000000 (by decide)
    (leaf 21 0xa0000000a0b84000000006b00000000039da0400000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xb0000002a0b84000000006b10000000039da0600000000000000000 (by decide) (by decide +kernel))))))
    (forced 17 0xa000000043b80000000006b40000000039da2000000000000000000 (by decide)
    (forced 18 0xa000000021b80000000006b40000000039da2000000000000000000 (by decide)
    (branch 19 0xa000000010b80000000006b40000000039da2000000000000000000 (by decide)
    (branch 20 0xa000000008b80000000006b40000000039da2000000000000000000 (by decide)
    (branch 21 0xa000000004b80000000006b40000000039da2000000000000000000 (by decide)
    (leaf 22 0xa000000002b80000000006b40000000039da2000000000000000000 (by decide) (by decide +kernel))
    (branch 22 0xb000000002b82000000006b40000000039da2100000000000000000 (by decide)
    (leaf 23 0xb000000001b82000000006b40000000039da2100000000000000000 (by decide) (by decide +kernel))
    (leaf 23 0xc000000221b82000000006b48000000039da2180000000000000000 (by decide) (by decide +kernel))))
    (branch 21 0xb00000020cb80000000006b50000000039da2200000000000000000 (by decide)
    (leaf 22 0xb000000106b80000000006b50000000039da2200000000000000000 (by decide) (by decide +kernel))
    (branch 22 0xc000000106b82000000006b50000000039da2300000000000000000 (by decide)
    (leaf 23 0xc000000083b82000000006b50000000039da2300000000000000000 (by decide) (by decide +kernel))
    (leaf 23 0xd0000002a3b82000000006b58000000039da2380000000000000000 (by decide) (by decide +kernel)))))
    (branch 20 0xb000000148b84000000006b40000000039da2400000000000000000 (by decide)
    (leaf 21 0xb0000000a4b84000000006b40000000039da2400000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xc0000002acb84000000006b50000000039da2600000000000000000 (by decide) (by decide +kernel))))))))))))))))))
    (branch 5 0x400000000280000000000700000000003a000000000000000000000 (by decide)
    (forced 6 0x400000000180000000000700000000003a000000000000000000000 (by decide)
    (branch 7 0x400000000080000000000700000000003a000000000000000000000 (by decide)
    (branch 8 0x400000000080000000000700000000003a000000000000000000000 (by decide)
    (branch 9 0x400000000080000000000700000000003a000000000000000000000 (by decide)
    (branch 10 0x400000000080000000000700000000003a000000000000000000000 (by decide)
    (leaf 11 0x400000000080000000000700000000003a000000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x500000000080000000000720000000003a080000000000000000000 (by decide)
    (leaf 12 0x500000000080000000000720000000003a080000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x600000000084000000000720000000003a0c0000000000000000000 (by decide)
    (leaf 13 0x600000000084000000000720000000003a0c0000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x700000000184000000000730000000003a0e0000000000000000000 (by decide) (by decide +kernel)))))
    (branch 10 0x500000000088000000000700000000003a100000000000000000000 (by decide)
    (branch 11 0x500000000088000000000700000000003a100000000000000000000 (by decide)
    (leaf 12 0x500000000088000000000700000000003a100000000000000000000 (by decide) (by decide +kernel))
    (leaf 12 0x60000000008c000000000700000000003a140000000000000000000 (by decide) (by decide +kernel)))
    (branch 11 0x600000000088000000000720000000003a180000000000000000000 (by decide)
    (branch 12 0x600000000088000000000720000000003a180000000000000000000 (by decide)
    (leaf 13 0x600000000088000000000720000000003a180000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x700000000088000000000730000000003a1a0000000000000000000 (by decide) (by decide +kernel)))
    (forced 12 0x70000000018c000000000720000000003a1c0000000000000000000 (by decide)
    (branch 13 0x70000000008c000000000720000000003a1c0000000000000000000 (by decide)
    (leaf 14 0x70000000008c000000000720000000003a1c0000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x80000000028e000000000720000000003a1d0000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 9 0x500000000880000000000740000000003a200000000000000000000 (by decide)
    (branch 10 0x500000000480000000000740000000003a200000000000000000000 (by decide)
    (leaf 11 0x500000000280000000000740000000003a200000000000000000000 (by decide) (by decide +kernel))
    (branch 11 0x600000000280000000000760000000003a280000000000000000000 (by decide)
    (leaf 12 0x600000000180000000000760000000003a280000000000000000000 (by decide) (by decide +kernel))
    (forced 12 0x700000000184000000000760000000003a2c0000000000000000000 (by decide)
    (branch 13 0x700000000084000000000760000000003a2c0000000000000000000 (by decide)
    (leaf 14 0x700000000084000000000760000000003a2c0000000000000000000 (by decide) (by decide +kernel))
    (branch 14 0x800000000086000000000760000000003a2d0000000000000000000 (by decide)
    (leaf 15 0x800000000086000000000760000000003a2d0000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x900000002486000000000768000000003a2d8000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 10 0x600000000488000000000740000000003a300000000000000000000 (by decide)
    (branch 11 0x600000000288000000000740000000003a300000000000000000000 (by decide)
    (leaf 12 0x600000000188000000000740000000003a300000000000000000000 (by decide) (by decide +kernel))
    (forced 12 0x70000000018c000000000740000000003a340000000000000000000 (by decide)
    (branch 13 0x70000000008c000000000740000000003a340000000000000000000 (by decide)
    (leaf 14 0x70000000008c000000000740000000003a340000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x80000000028e000000000740000000003a350000000000000000000 (by decide) (by decide +kernel)))))
    (forced 11 0x700000000388000000000760000000003a380000000000000000000 (by decide)
    (forced 12 0x700000000188000000000760000000003a380000000000000000000 (by decide)
    (branch 13 0x700000000088000000000760000000003a380000000000000000000 (by decide)
    (leaf 14 0x700000000088000000000760000000003a380000000000000000000 (by decide) (by decide +kernel))
    (branch 14 0x80000000008a000000000760000000003a390000000000000000000 (by decide)
    (leaf 15 0x80000000008a000000000760000000003a390000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x90000000308a000000000768000000003a398000000000000000000 (by decide) (by decide +kernel)))))))))
    (branch 8 0x500000000490000000000700000000003a400000000000000000000 (by decide)
    (branch 9 0x500000000290000000000700000000003a400000000000000000000 (by decide)
    (forced 10 0x500000000190000000000700000000003a400000000000000000000 (by decide)
    (branch 11 0x500000000090000000000700000000003a400000000000000000000 (by decide)
    (leaf 12 0x500000000090000000000700000000003a400000000000000000000 (by decide) (by decide +kernel))
    (branch 12 0x600000000094000000000700000000003a440000000000000000000 (by decide)
    (leaf 13 0x600000000094000000000700000000003a440000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x700000001094000000000710000000003a460000000000000000000 (by decide) (by decide +kernel)))))
    (forced 10 0x600000000198000000000700000000003a500000000000000000000 (by decide)
    (branch 11 0x600000000098000000000700000000003a500000000000000000000 (by decide)
    (branch 12 0x600000000098000000000700000000003a500000000000000000000 (by decide)
    (leaf 13 0x600000000098000000000700000000003a500000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x700000001098000000000710000000003a520000000000000000000 (by decide) (by decide +kernel)))
    (branch 12 0x70000000029c000000000700000000003a540000000000000000000 (by decide)
    (forced 13 0x70000000019c000000000700000000003a540000000000000000000 (by decide)
    (branch 14 0x70000000009c000000000700000000003a540000000000000000000 (by decide)
    (leaf 15 0x70000000009c000000000700000000003a540000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x80000000509c000000000708000000003a548000000000000000000 (by decide) (by decide +kernel))))
    (forced 13 0x80000000119c000000000710000000003a560000000000000000000 (by decide)
    (branch 14 0x80000000089c000000000710000000003a560000000000000000000 (by decide)
    (leaf 15 0x80000000049c000000000710000000003a560000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x90000000549c000000000718000000003a568000000000000000000 (by decide) (by decide +kernel))))))))
    (branch 9 0x600000000a90000000000740000000003a600000000000000000000 (by decide)
    (forced 10 0x600000000590000000000740000000003a600000000000000000000 (by decide)
    (branch 11 0x600000000290000000000740000000003a600000000000000000000 (by decide)
    (leaf 12 0x600000000190000000000740000000003a600000000000000000000 (by decide) (by decide +kernel))
    (forced 12 0x700000000194000000000740000000003a640000000000000000000 (by decide)
    (branch 13 0x700000000094000000000740000000003a640000000000000000000 (by decide)
    (leaf 14 0x700000000094000000000740000000003a640000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x800000002096000000000740000000003a650000000000000000000 (by decide) (by decide +kernel))))))
    (forced 10 0x700000000598000000000740000000003a700000000000000000000 (by decide)
    (branch 11 0x700000000298000000000740000000003a700000000000000000000 (by decide)
    (forced 12 0x700000000198000000000740000000003a700000000000000000000 (by decide)
    (branch 13 0x700000000098000000000740000000003a700000000000000000000 (by decide)
    (leaf 14 0x700000000098000000000740000000003a700000000000000000000 (by decide) (by decide +kernel))
    (branch 14 0x80000000209a000000000740000000003a710000000000000000000 (by decide)
    (leaf 15 0x80000000109a000000000740000000003a710000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x90000000709a000000000748000000003a718000000000000000000 (by decide) (by decide +kernel)))))
    (forced 12 0x80000000039c000000000740000000003a740000000000000000000 (by decide)
    (forced 13 0x80000000019c000000000740000000003a740000000000000000000 (by decide)
    (branch 14 0x80000000009c000000000740000000003a740000000000000000000 (by decide)
    (branch 15 0x80000000009c000000000740000000003a740000000000000000000 (by decide)
    (branch 16 0x80000000009c000000000740000000003a740000000000000000000 (by decide)
    (branch 17 0x80000000009c000000000740000000003a740000000000000000000 (by decide)
    (branch 18 0x80000000009c000000000740000000003a740000000000000000000 (by decide)
    (leaf 19 0x80000000009c000000000740000000003a740000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0x90000001409c000000000742000000003a740800000000000000000 (by decide) (by decide +kernel)))
    (branch 18 0x90000000809c800000000740000000003a741000000000000000000 (by decide)
    (leaf 19 0x90000000409c800000000740000000003a741000000000000000000 (by decide) (by decide +kernel))
    (branch 19 0xa0000001409c800000000742000000003a741800000000000000000 (by decide)
    (leaf 20 0xa0000000a09c800000000742000000003a741800000000000000000 (by decide) (by decide +kernel))
    (forced 20 0xb0000000a19cc00000000742000000003a741c00000000000000000 (by decide)
    (branch 21 0xb0000000509cc00000000742000000003a741c00000000000000000 (by decide)
    (leaf 22 0xb0000000289cc00000000742000000003a741c00000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xc00000022a9ce00000000742000000003a741d00000000000000000 (by decide) (by decide +kernel)))))))
    (leaf 17 0x90000000c09c000000000744000000003a742000000000000000000 (by decide) (by decide +kernel)))
    (branch 16 0x90000000489d000000000740000000003a744000000000000000000 (by decide)
    (branch 17 0x90000000249d000000000740000000003a744000000000000000000 (by decide)
    (leaf 18 0x90000000129d000000000740000000003a744000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0xa0000000929d800000000740000000003a745000000000000000000 (by decide) (by decide +kernel)))
    (leaf 17 0xa0000000e49d000000000744000000003a746000000000000000000 (by decide) (by decide +kernel))))
    (leaf 15 0x90000000749c000000000748000000003a748000000000000000000 (by decide) (by decide +kernel)))))))))))
    (forced 6 0x5000000001a0000000000700000000003b000000000000000000000 (by decide)
    (branch 7 0x5000000000a0000000000700000000003b000000000000000000000 (by decide)
    (branch 8 0x5000000000a0000000000700000000003b000000000000000000000 (by decide)
    (branch 9 0x5000000000a0000000000700000000003b000000000000000000000 (by decide)
    (branch 10 0x5000000000a0000000000700000000003b000000000000000000000 (by decide)
    (branch 11 0x5000000000a0000000000700000000003b000000000000000000000 (by decide)
    (branch 12 0x5000000000a0000000000700000000003b000000000000000000000 (by decide)
    (leaf 13 0x5000000000a0000000000700000000003b000000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x6000000000a0000000000710000000003b020000000000000000000 (by decide) (by decide +kernel)))
    (branch 12 0x6000000000a4000000000700000000003b040000000000000000000 (by decide)
    (branch 13 0x6000000000a4000000000700000000003b040000000000000000000 (by decide)
    (leaf 14 0x6000000000a4000000000700000000003b040000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x7000000000a6000000000700000000003b050000000000000000000 (by decide) (by decide +kernel)))
    (branch 13 0x7000000000a4000000000710000000003b060000000000000000000 (by decide)
    (leaf 14 0x7000000000a4000000000710000000003b060000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x8000000001a6000000000710000000003b070000000000000000000 (by decide) (by decide +kernel)))))
    (branch 11 0x6000000010a0000000000720000000003b080000000000000000000 (by decide)
    (branch 12 0x6000000008a0000000000720000000003b080000000000000000000 (by decide)
    (leaf 13 0x6000000004a0000000000720000000003b080000000000000000000 (by decide) (by decide +kernel))
    (branch 13 0x7000000004a0000000000730000000003b0a0000000000000000000 (by decide)
    (leaf 14 0x7000000002a0000000000730000000003b0a0000000000000000000 (by decide) (by decide +kernel))
    (branch 14 0x8000000002a2000000000730000000003b0b0000000000000000000 (by decide)
    (leaf 15 0x8000000001a2000000000730000000003b0b0000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x9000000003a2000000000738000000003b0b8000000000000000000 (by decide) (by decide +kernel)))))
    (branch 12 0x7000000008a4000000000720000000003b0c0000000000000000000 (by decide)
    (branch 13 0x7000000004a4000000000720000000003b0c0000000000000000000 (by decide)
    (leaf 14 0x7000000002a4000000000720000000003b0c0000000000000000000 (by decide) (by decide +kernel))
    (branch 14 0x8000000002a6000000000720000000003b0d0000000000000000000 (by decide)
    (leaf 15 0x8000000001a6000000000720000000003b0d0000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x9000000001a6000000000728000000003b0d8000000000000000000 (by decide) (by decide +kernel))))
    (forced 13 0x8000000005a4000000000730000000003b0e0000000000000000000 (by decide)
    (branch 14 0x8000000002a4000000000730000000003b0e0000000000000000000 (by decide)
    (leaf 15 0x8000000001a4000000000730000000003b0e0000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x9000000003a4000000000738000000003b0e8000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 10 0x6000000008a8000000000700000000003b100000000000000000000 (by decide)
    (branch 11 0x6000000004a8000000000700000000003b100000000000000000000 (by decide)
    (branch 12 0x6000000002a8000000000700000000003b100000000000000000000 (by decide)
    (leaf 13 0x6000000001a8000000000700000000003b100000000000000000000 (by decide) (by decide +kernel))
    (leaf 13 0x7000000001a8000000000710000000003b120000000000000000000 (by decide) (by decide +kernel)))
    (branch 12 0x7000000002ac000000000700000000003b140000000000000000000 (by decide)
    (forced 13 0x7000000001ac000000000700000000003b140000000000000000000 (by decide)
    (branch 14 0x7000000000ac000000000700000000003b140000000000000000000 (by decide)
    (leaf 15 0x7000000000ac000000000700000000003b140000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x8000000010ac000000000708000000003b148000000000000000000 (by decide) (by decide +kernel))))
    (forced 13 0x8000000001ac000000000710000000003b160000000000000000000 (by decide)
    (branch 14 0x8000000000ac000000000710000000003b160000000000000000000 (by decide)
    (branch 15 0x8000000000ac000000000710000000003b160000000000000000000 (by decide)
    (leaf 16 0x8000000000ac000000000710000000003b160000000000000000000 (by decide) (by decide +kernel))
    (branch 16 0x9000000004ad000000000710000000003b164000000000000000000 (by decide)
    (leaf 17 0x9000000002ad000000000710000000003b164000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0xa000000042ad000000000714000000003b166000000000000000000 (by decide) (by decide +kernel))))
    (branch 15 0x9000000010ac000000000718000000003b168000000000000000000 (by decide)
    (leaf 16 0x9000000008ac000000000718000000003b168000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0xa00000000cad000000000718000000003b16c000000000000000000 (by decide) (by decide +kernel)))))))
    (branch 11 0x7000000014a8000000000720000000003b180000000000000000000 (by decide)
    (branch 12 0x700000000aa8000000000720000000003b180000000000000000000 (by decide)
    (leaf 13 0x7000000005a8000000000720000000003b180000000000000000000 (by decide) (by decide +kernel))
    (forced 13 0x8000000005a8000000000730000000003b1a0000000000000000000 (by decide)
    (branch 14 0x8000000002a8000000000730000000003b1a0000000000000000000 (by decide)
    (leaf 15 0x8000000001a8000000000730000000003b1a0000000000000000000 (by decide) (by decide +kernel))
    (forced 15 0x9000000013a8000000000738000000003b1a8000000000000000000 (by decide)
    (forced 16 0x9000000009a8000000000738000000003b1a8000000000000000000 (by decide)
    (branch 17 0x9000000004a8000000000738000000003b1a8000000000000000000 (by decide)
    (leaf 18 0x9000000002a8000000000738000000003b1a8000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0xa000000082a8800000000738000000003b1a9000000000000000000 (by decide) (by decide +kernel))))))))
    (forced 12 0x800000000bac000000000720000000003b1c0000000000000000000 (by decide)
    (forced 13 0x8000000005ac000000000720000000003b1c0000000000000000000 (by decide)
    (branch 14 0x8000000002ac000000000720000000003b1c0000000000000000000 (by decide)
    (forced 15 0x8000000001ac000000000720000000003b1c0000000000000000000 (by decide)
    (branch 16 0x8000000000ac000000000720000000003b1c0000000000000000000 (by decide)
    (leaf 17 0x8000000000ac000000000720000000003b1c0000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x9000000060ac000000000724000000003b1c2000000000000000000 (by decide) (by decide +kernel))))
    (forced 15 0x9000000011ac000000000728000000003b1c8000000000000000000 (by decide)
    (branch 16 0x9000000008ac000000000728000000003b1c8000000000000000000 (by decide)
    (leaf 17 0x9000000004ac000000000728000000003b1c8000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0xa000000064ac00000000072c000000003b1ca000000000000000000 (by decide) (by decide +kernel))))))))))
    (branch 9 0x600000000ca0000000000740000000003b200000000000000000000 (by decide)
    (branch 10 0x6000000006a0000000000740000000003b200000000000000000000 (by decide)
    (forced 11 0x6000000003a0000000000740000000003b200000000000000000000 (by decide)
    (forced 12 0x6000000001a0000000000740000000003b200000000000000000000 (by decide)
    (branch 13 0x6000000000a0000000000740000000003b200000000000000000000 (by decide)
    (leaf 14 0x6000000000a0000000000740000000003b200000000000000000000 (by decide) (by decide +kernel))
    (leaf 14 0x7000000000a2000000000740000000003b210000000000000000000 (by decide) (by decide +kernel)))))
    (forced 11 0x7000000013a0000000000760000000003b280000000000000000000 (by decide)
    (forced 12 0x7000000009a0000000000760000000003b280000000000000000000 (by decide)
    (branch 13 0x7000000004a0000000000760000000003b280000000000000000000 (by decide)
    (branch 14 0x7000000002a0000000000760000000003b280000000000000000000 (by decide)
    (leaf 15 0x7000000001a0000000000760000000003b280000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x8000000021a0000000000768000000003b288000000000000000000 (by decide) (by decide +kernel)))
    (branch 14 0x8000000002a2000000000760000000003b290000000000000000000 (by decide)
    (forced 15 0x8000000001a2000000000760000000003b290000000000000000000 (by decide)
    (branch 16 0x8000000000a2000000000760000000003b290000000000000000000 (by decide)
    (leaf 17 0x8000000000a2000000000760000000003b290000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x90000000a4a2000000000764000000003b292000000000000000000 (by decide) (by decide +kernel))))
    (forced 15 0x9000000021a2000000000768000000003b298000000000000000000 (by decide)
    (branch 16 0x9000000010a2000000000768000000003b298000000000000000000 (by decide)
    (leaf 17 0x9000000008a2000000000768000000003b298000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0xa0000000aca200000000076c000000003b29a000000000000000000 (by decide) (by decide +kernel)))))))))
    (branch 10 0x700000000ea8000000000740000000003b300000000000000000000 (by decide)
    (forced 11 0x7000000007a8000000000740000000003b300000000000000000000 (by decide)
    (forced 12 0x7000000003a8000000000740000000003b300000000000000000000 (by decide)
    (forced 13 0x7000000001a8000000000740000000003b300000000000000000000 (by decide)
    (branch 14 0x7000000000a8000000000740000000003b300000000000000000000 (by decide)
    (leaf 15 0x7000000000a8000000000740000000003b300000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x8000000030a8000000000748000000003b308000000000000000000 (by decide) (by decide +kernel))))))
    (forced 11 0x8000000017a8000000000760000000003b380000000000000000000 (by decide)
    (forced 12 0x800000000ba8000000000760000000003b380000000000000000000 (by decide)
    (forced 13 0x8000000005a8000000000760000000003b380000000000000000000 (by decide)
    (branch 14 0x8000000002a8000000000760000000003b380000000000000000000 (by decide)
    (forced 15 0x8000000001a8000000000760000000003b380000000000000000000 (by decide)
    (branch 16 0x8000000000a8000000000760000000003b380000000000000000000 (by decide)
    (branch 17 0x8000000000a8000000000760000000003b380000000000000000000 (by decide)
    (branch 18 0x8000000000a8000000000760000000003b380000000000000000000 (by decide)
    (leaf 19 0x8000000000a8000000000760000000003b380000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0x9000000180a8000000000762000000003b380800000000000000000 (by decide) (by decide +kernel)))
    (branch 18 0x9000000080a8800000000760000000003b381000000000000000000 (by decide)
    (branch 19 0x9000000040a8800000000760000000003b381000000000000000000 (by decide)
    (branch 20 0x9000000020a8800000000760000000003b381000000000000000000 (by decide)
    (leaf 21 0x9000000010a8800000000760000000003b381000000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xa000000210a8800000000761000000003b381200000000000000000 (by decide) (by decide +kernel)))
    (leaf 20 0xa000000120a8c00000000760000000003b381400000000000000000 (by decide) (by decide +kernel)))
    (leaf 19 0xa0000001c0a8800000000762000000003b381800000000000000000 (by decide) (by decide +kernel))))
    (leaf 17 0x90000000e0a8000000000764000000003b382000000000000000000 (by decide) (by decide +kernel))))
    (forced 15 0x9000000031a8000000000768000000003b388000000000000000000 (by decide)
    (branch 16 0x9000000018a8000000000768000000003b388000000000000000000 (by decide)
    (branch 17 0x900000000ca8000000000768000000003b388000000000000000000 (by decide)
    (branch 18 0x9000000006a8000000000768000000003b388000000000000000000 (by decide)
    (forced 19 0x9000000003a8000000000768000000003b388000000000000000000 (by decide)
    (forced 20 0x9000000001a8000000000768000000003b388000000000000000000 (by decide)
    (branch 21 0x9000000000a8000000000768000000003b388000000000000000000 (by decide)
    (leaf 22 0x9000000000a8000000000768000000003b388000000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xa000000000a8200000000768000000003b388100000000000000000 (by decide) (by decide +kernel)))))
    (leaf 19 0xa00000018ba800000000076a000000003b388800000000000000000 (by decide) (by decide +kernel)))
    (branch 18 0xa000000086a8800000000768000000003b389000000000000000000 (by decide)
    (forced 19 0xa000000043a8800000000768000000003b389000000000000000000 (by decide)
    (forced 20 0xa000000021a8800000000768000000003b389000000000000000000 (by decide)
    (branch 21 0xa000000010a8800000000768000000003b389000000000000000000 (by decide)
    (leaf 22 0xa000000008a8800000000768000000003b389000000000000000000 (by decide) (by decide +kernel))
    (branch 22 0xb000000008a8a00000000768000000003b389100000000000000000 (by decide)
    (leaf 23 0xb000000004a8a00000000768000000003b389100000000000000000 (by decide) (by decide +kernel))
    (leaf 23 0xc000000004a8a00000000768800000003b389180000000000000000 (by decide) (by decide +kernel))))))
    (leaf 19 0xb0000001cba880000000076a000000003b389800000000000000000 (by decide) (by decide +kernel))))
    (leaf 17 0xa0000000eca800000000076c000000003b38a000000000000000000 (by decide) (by decide +kernel)))))))))))
    (branch 8 0x6000000004b0000000000700000000003b400000000000000000000 (by decide)
    (branch 9 0x6000000002b0000000000700000000003b400000000000000000000 (by decide)
    (forced 10 0x6000000001b0000000000700000000003b400000000000000000000 (by decide)
    (branch 11 0x6000000000b0000000000700000000003b400000000000000000000 (by decide)
    (branch 12 0x6000000000b0000000000700000000003b400000000000000000000 (by decide)
    (branch 13 0x6000000000b0000000000700000000003b400000000000000000000 (by decide)
    (branch 14 0x6000000000b0000000000700000000003b400000000000000000000 (by decide)
    (leaf 15 0x6000000000b0000000000700000000003b400000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x7000000040b0000000000708000000003b408000000000000000000 (by decide) (by decide +kernel)))
    (leaf 14 0x7000000020b2000000000700000000003b410000000000000000000 (by decide) (by decide +kernel)))
    (branch 13 0x7000000010b0000000000710000000003b420000000000000000000 (by decide)
    (branch 14 0x7000000008b0000000000710000000003b420000000000000000000 (by decide)
    (leaf 15 0x7000000004b0000000000710000000003b420000000000000000000 (by decide) (by decide +kernel))
    (leaf 15 0x8000000044b0000000000718000000003b428000000000000000000 (by decide) (by decide +kernel)))
    (leaf 14 0x8000000028b2000000000710000000003b430000000000000000000 (by decide) (by decide +kernel))))
    (branch 12 0x7000000000b4000000000700000000003b440000000000000000000 (by decide)
    (branch 13 0x7000000000b4000000000700000000003b440000000000000000000 (by decide)
    (branch 14 0x7000000000b4000000000700000000003b440000000000000000000 (by decide)
    (branch 15 0x7000000000b4000000000700000000003b440000000000000000000 (by decide)
    (leaf 16 0x7000000000b4000000000700000000003b440000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0x8000000008b5000000000700000000003b444000000000000000000 (by decide) (by decide +kernel)))
    (leaf 15 0x8000000040b4000000000708000000003b448000000000000000000 (by decide) (by decide +kernel)))
    (branch 14 0x8000000020b6000000000700000000003b450000000000000000000 (by decide)
    (branch 15 0x8000000010b6000000000700000000003b450000000000000000000 (by decide)
    (leaf 16 0x8000000008b6000000000700000000003b450000000000000000000 (by decide) (by decide +kernel))
    (branch 16 0x900000000ab7000000000700000000003b454000000000000000000 (by decide)
    (leaf 17 0x9000000005b7000000000700000000003b454000000000000000000 (by decide) (by decide +kernel))
    (forced 17 0xa000000005b7000000000704000000003b456000000000000000000 (by decide)
    (branch 18 0xa000000002b7000000000704000000003b456000000000000000000 (by decide)
    (leaf 19 0xa000000001b7000000000704000000003b456000000000000000000 (by decide) (by decide +kernel))
    (forced 19 0xb000000041b7000000000706000000003b456800000000000000000 (by decide)
    (branch 20 0xb000000020b7000000000706000000003b456800000000000000000 (by decide)
    (leaf 21 0xb000000010b7000000000706000000003b456800000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xc000000112b7000000000707000000003b456a00000000000000000 (by decide) (by decide +kernel))))))))
    (leaf 15 0x9000000050b6000000000708000000003b458000000000000000000 (by decide) (by decide +kernel))))
    (branch 13 0x8000000010b4000000000710000000003b460000000000000000000 (by decide)
    (branch 14 0x8000000008b4000000000710000000003b460000000000000000000 (by decide)
    (branch 15 0x8000000004b4000000000710000000003b460000000000000000000 (by decide)
    (branch 16 0x8000000002b4000000000710000000003b460000000000000000000 (by decide)
    (leaf 17 0x8000000001b4000000000710000000003b460000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x9000000001b4000000000714000000003b462000000000000000000 (by decide) (by decide +kernel)))
    (leaf 16 0x900000000ab5000000000710000000003b464000000000000000000 (by decide) (by decide +kernel)))
    (branch 15 0x9000000044b4000000000718000000003b468000000000000000000 (by decide)
    (leaf 16 0x9000000022b4000000000718000000003b468000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0xa00000002ab5000000000718000000003b46c000000000000000000 (by decide) (by decide +kernel))))
    (forced 14 0x9000000029b6000000000710000000003b470000000000000000000 (by decide)
    (branch 15 0x9000000014b6000000000710000000003b470000000000000000000 (by decide)
    (branch 16 0x900000000ab6000000000710000000003b470000000000000000000 (by decide)
    (leaf 17 0x9000000005b6000000000710000000003b470000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0xa000000005b6000000000714000000003b472000000000000000000 (by decide) (by decide +kernel)))
    (branch 16 0xa00000000ab7000000000710000000003b474000000000000000000 (by decide)
    (forced 17 0xa000000005b7000000000710000000003b474000000000000000000 (by decide)
    (branch 18 0xa000000002b7000000000710000000003b474000000000000000000 (by decide)
    (leaf 19 0xa000000001b7000000000710000000003b474000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xb000000045b7000000000712000000003b474800000000000000000 (by decide) (by decide +kernel))))
    (forced 17 0xb000000005b7000000000714000000003b476000000000000000000 (by decide)
    (branch 18 0xb000000002b7000000000714000000003b476000000000000000000 (by decide)
    (forced 19 0xb000000001b7000000000714000000003b476000000000000000000 (by decide)
    (branch 20 0xb000000000b7000000000714000000003b476000000000000000000 (by decide)
    (leaf 21 0xb000000000b7000000000714000000003b476000000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xc000000188b7000000000715000000003b476200000000000000000 (by decide) (by decide +kernel))))
    (forced 19 0xc000000045b7000000000716000000003b476800000000000000000 (by decide)
    (branch 20 0xc000000022b7000000000716000000003b476800000000000000000 (by decide)
    (leaf 21 0xc000000011b7000000000716000000003b476800000000000000000 (by decide) (by decide +kernel))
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
    (leaf 17 0x7000000000b8000000000700000000003b500000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x8000000040b8000000000704000000003b502000000000000000000 (by decide) (by decide +kernel)))
    (branch 16 0x8000000000b9000000000700000000003b504000000000000000000 (by decide)
    (branch 17 0x8000000000b9000000000700000000003b504000000000000000000 (by decide)
    (leaf 18 0x8000000000b9000000000700000000003b504000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0x9000000080b9800000000700000000003b505000000000000000000 (by decide) (by decide +kernel)))
    (leaf 17 0x9000000040b9000000000704000000003b506000000000000000000 (by decide) (by decide +kernel))))
    (leaf 15 0x8000000050b8000000000708000000003b508000000000000000000 (by decide) (by decide +kernel))))
    (forced 13 0x8000000011b8000000000710000000003b520000000000000000000 (by decide)
    (branch 14 0x8000000008b8000000000710000000003b520000000000000000000 (by decide)
    (branch 15 0x8000000004b8000000000710000000003b520000000000000000000 (by decide)
    (branch 16 0x8000000002b8000000000710000000003b520000000000000000000 (by decide)
    (leaf 17 0x8000000001b8000000000710000000003b520000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0x9000000041b8000000000714000000003b522000000000000000000 (by decide) (by decide +kernel)))
    (leaf 16 0x9000000006b9000000000710000000003b524000000000000000000 (by decide) (by decide +kernel)))
    (branch 15 0x9000000054b8000000000718000000003b528000000000000000000 (by decide)
    (leaf 16 0x900000002ab8000000000718000000003b528000000000000000000 (by decide) (by decide +kernel))
    (leaf 16 0xa00000002eb9000000000718000000003b52c000000000000000000 (by decide) (by decide +kernel)))))))))
    (branch 9 0x700000000eb0000000000740000000003b600000000000000000000 (by decide)
    (forced 10 0x7000000007b0000000000740000000003b600000000000000000000 (by decide)
    (forced 11 0x7000000003b0000000000740000000003b600000000000000000000 (by decide)
    (forced 12 0x7000000001b0000000000740000000003b600000000000000000000 (by decide)
    (branch 13 0x7000000000b0000000000740000000003b600000000000000000000 (by decide)
    (branch 14 0x7000000000b0000000000740000000003b600000000000000000000 (by decide)
    (branch 15 0x7000000000b0000000000740000000003b600000000000000000000 (by decide)
    (branch 16 0x7000000000b0000000000740000000003b600000000000000000000 (by decide)
    (leaf 17 0x7000000000b0000000000740000000003b600000000000000000000 (by decide) (by decide +kernel))
    (branch 17 0x8000000080b0000000000744000000003b602000000000000000000 (by decide)
    (leaf 18 0x8000000040b0000000000744000000003b602000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0x9000000040b0800000000744000000003b603000000000000000000 (by decide) (by decide +kernel))))
    (leaf 16 0x8000000040b1000000000740000000003b604000000000000000000 (by decide) (by decide +kernel)))
    (leaf 15 0x8000000060b0000000000748000000003b608000000000000000000 (by decide) (by decide +kernel)))
    (branch 14 0x8000000020b2000000000740000000003b610000000000000000000 (by decide)
    (branch 15 0x8000000010b2000000000740000000003b610000000000000000000 (by decide)
    (leaf 16 0x8000000008b2000000000740000000003b610000000000000000000 (by decide) (by decide +kernel))
    (branch 16 0x9000000048b3000000000740000000003b614000000000000000000 (by decide)
    (leaf 17 0x9000000024b3000000000740000000003b614000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0xa0000000a4b3000000000744000000003b616000000000000000000 (by decide) (by decide +kernel))))
    (leaf 15 0x9000000070b2000000000748000000003b618000000000000000000 (by decide) (by decide +kernel)))))))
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
    (leaf 20 0x8000000000b8000000000740000000003b700000000000000000000 (by decide) (by decide +kernel))
    (branch 20 0x9000000000b8400000000740000000003b700400000000000000000 (by decide)
    (leaf 21 0x9000000000b8400000000740000000003b700400000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xa000000000b8400000000741000000003b700600000000000000000 (by decide) (by decide +kernel))))
    (branch 19 0x9000000100b8000000000742000000003b700800000000000000000 (by decide)
    (leaf 20 0x9000000080b8000000000742000000003b700800000000000000000 (by decide) (by decide +kernel))
    (branch 20 0xa000000080b8400000000742000000003b700c00000000000000000 (by decide)
    (leaf 21 0xa000000040b8400000000742000000003b700c00000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xb000000041b8400000000743000000003b700e00000000000000000 (by decide) (by decide +kernel)))))
    (branch 18 0x9000000080b8800000000740000000003b701000000000000000000 (by decide)
    (branch 19 0x9000000040b8800000000740000000003b701000000000000000000 (by decide)
    (leaf 20 0x9000000020b8800000000740000000003b701000000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xa000000020b8c00000000740000000003b701400000000000000000 (by decide) (by decide +kernel)))
    (branch 19 0xa000000140b8800000000742000000003b701800000000000000000 (by decide)
    (leaf 20 0xa0000000a0b8800000000742000000003b701800000000000000000 (by decide) (by decide +kernel))
    (forced 20 0xb0000000a1b8c00000000742000000003b701c00000000000000000 (by decide)
    (branch 21 0xb000000050b8c00000000742000000003b701c00000000000000000 (by decide)
    (leaf 22 0xb000000028b8c00000000742000000003b701c00000000000000000 (by decide) (by decide +kernel))
    (leaf 22 0xc00000002ab8e00000000742000000003b701d00000000000000000 (by decide) (by decide +kernel)))))))
    (branch 17 0x90000000c0b8000000000744000000003b702000000000000000000 (by decide)
    (branch 18 0x9000000060b8000000000744000000003b702000000000000000000 (by decide)
    (leaf 19 0x9000000030b8000000000744000000003b702000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xa000000130b8000000000746000000003b702800000000000000000 (by decide) (by decide +kernel)))
    (branch 18 0xa0000000e0b8800000000744000000003b703000000000000000000 (by decide)
    (leaf 19 0xa000000070b8800000000744000000003b703000000000000000000 (by decide) (by decide +kernel))
    (leaf 19 0xb000000171b8800000000746000000003b703800000000000000000 (by decide) (by decide +kernel)))))
    (branch 16 0x9000000040b9000000000740000000003b704000000000000000000 (by decide)
    (branch 17 0x9000000020b9000000000740000000003b704000000000000000000 (by decide)
    (branch 18 0x9000000010b9000000000740000000003b704000000000000000000 (by decide)
    (branch 19 0x9000000008b9000000000740000000003b704000000000000000000 (by decide)
    (leaf 20 0x9000000004b9000000000740000000003b704000000000000000000 (by decide) (by decide +kernel))
    (branch 20 0xa000000004b9400000000740000000003b704400000000000000000 (by decide)
    (leaf 21 0xa000000002b9400000000740000000003b704400000000000000000 (by decide) (by decide +kernel))
    (leaf 21 0xb000000002b9400000000741000000003b704600000000000000000 (by decide) (by decide +kernel))))
    (branch 19 0xa000000108b9000000000742000000003b704800000000000000000 (by decide)
    (leaf 20 0xa000000084b9000000000742000000003b704800000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xb000000084b9400000000742000000003b704c00000000000000000 (by decide) (by decide +kernel))))
    (branch 18 0xa000000090b9800000000740000000003b705000000000000000000 (by decide)
    (leaf 19 0xa000000048b9800000000740000000003b705000000000000000000 (by decide) (by decide +kernel))
    (branch 19 0xb000000148b9800000000742000000003b705800000000000000000 (by decide)
    (leaf 20 0xb0000000a4b9800000000742000000003b705800000000000000000 (by decide) (by decide +kernel))
    (leaf 20 0xc0000000a7b9c00000000742000000003b705c00000000000000000 (by decide) (by decide +kernel)))))
    (branch 17 0xa0000000e0b9000000000744000000003b706000000000000000000 (by decide)
    (leaf 18 0xa000000070b9000000000744000000003b706000000000000000000 (by decide) (by decide +kernel))
    (leaf 18 0xb0000000f1b9800000000744000000003b707000000000000000000 (by decide) (by decide +kernel)))))
    (branch 15 0x9000000070b8000000000748000000003b708000000000000000000 (by decide)
    (branch 16 0x9000000038b8000000000748000000003b708000000000000000000 (by decide)
    (leaf 17 0x900000001cb8000000000748000000003b708000000000000000000 (by decide) (by decide +kernel))
    (leaf 17 0xa0000000dcb800000000074c000000003b70a000000000000000000 (by decide) (by decide +kernel)))
    (leaf 16 0xa000000078b9000000000748000000003b70c000000000000000000 (by decide) (by decide +kernel))))))))))))))))))

end Wide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem imbalance {T : Finset ℕ} (inside : T ⊆ Icc 1 90) (hf : no_ap4 T) :
    let a := (T.filter (fun i => i ≤ 45)).card
    let b := (T.filter (fun i => ¬ i ≤ 45)).card
    22 ≤ max a b → min a b ≤ 18 :=
  Wide.limits inside hf Wide.root (Wide.cap_from_spans span1 span2 span3 span4 span5 span6 span7 span8 span9 span10 span11 span12 span13 span14 span15 span16 span17 span18 span19 span20 span21 span22)

end Half22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2.H2 := by
  intro T inside free a b large
  exact Half22.imbalance inside (Half22.isAPOfLengthFree_to_no_ap4 free) (le_of_eq large.symm)

