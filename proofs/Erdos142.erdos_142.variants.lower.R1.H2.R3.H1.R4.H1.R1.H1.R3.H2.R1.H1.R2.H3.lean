import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise

/-!
A 23-point half of a 4-AP-free set can be normalized to have 12 points in
its first 23 places.  Its reflection is tried as well when checking the
other half.  The b-file of OEIS A003003 reports r₄(90) = 40.
See https://oeis.org/A003003/b003003.txt. All span inequalities and both
extension searches below are proved in the kernel.

The elementary AP and reflection lemmas are adapted from @geopi1, #250149.
-/
namespace Half23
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

def replay (rev : Bool) (y : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
    (fun _ x b => run reject 90 46 18 0x5a595856555352514e4c4a48464442403f3d 45 x b)
    (fun _ step j x b => cond (y.testBit (cond rev (45+j) (89-j)))
      (step (j+1) (x ||| flag j) ((b ||| ban x j) >>> 1))
      (step (j+1) x (b >>> 1)))

def both (x : ℕ) : Bool := replay false x 45 0 0 0 && replay true x 45 0 0 0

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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma span23 : Span 23 43 := by
  refine from_search (d:=0x2a292826252322211e1c1a18161412100f0d0a09060302) (by decide) (by decide) ?_ (by decide +kernel)
  intro A hf
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,
      early (d:=0x2a) hf span1 (by decide)⟩,
      early (d:=0x2a29) hf span2 (by decide)⟩,
      early (d:=0x2a2928) hf span3 (by decide)⟩,
      early (d:=0x2a292826) hf span4 (by decide)⟩,
      early (d:=0x2a29282625) hf span5 (by decide)⟩,
      early (d:=0x2a2928262523) hf span6 (by decide)⟩,
      early (d:=0x2a292826252322) hf span7 (by decide)⟩,
      early (d:=0x2a29282625232221) hf span8 (by decide)⟩,
      early (d:=0x2a292826252322211e) hf span9 (by decide)⟩,
      early (d:=0x2a292826252322211e1c) hf span10 (by decide)⟩,
      early (d:=0x2a292826252322211e1c1a) hf span11 (by decide)⟩,
      early (d:=0x2a292826252322211e1c1a18) hf span12 (by decide)⟩,
      early (d:=0x2a292826252322211e1c1a1816) hf span13 (by decide)⟩,
      early (d:=0x2a292826252322211e1c1a181614) hf span14 (by decide)⟩,
      early (d:=0x2a292826252322211e1c1a18161412) hf span15 (by decide)⟩,
      early (d:=0x2a292826252322211e1c1a1816141210) hf span16 (by decide)⟩,
      early (d:=0x2a292826252322211e1c1a18161412100f) hf span17 (by decide)⟩,
      early (d:=0x2a292826252322211e1c1a18161412100f0d) hf span18 (by decide)⟩,
      early (d:=0x2a292826252322211e1c1a18161412100f0d0a) hf span19 (by decide)⟩,
      early (d:=0x2a292826252322211e1c1a18161412100f0d0a09) hf span20 (by decide)⟩,
      early (d:=0x2a292826252322211e1c1a18161412100f0d0a0906) hf span21 (by decide)⟩,
      early (d:=0x2a292826252322211e1c1a18161412100f0d0a090603) hf span22 (by decide)⟩,
      early (d:=0x2a292826252322211e1c1a18161412100f0d0a09060302) hf (span_add span22) (by decide)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma right_limit {A : Finset ℕ} (hf : no_ap4 A) :
    Ends A 90 99 18 0x5a595856555352514e4c4a48464442403f3d := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,
      early (d:=0x5a) hf span1 (by decide)⟩,
      early (d:=0x5a59) hf span2 (by decide)⟩,
      early (d:=0x5a5958) hf span3 (by decide)⟩,
      early (d:=0x5a595856) hf span4 (by decide)⟩,
      early (d:=0x5a59585655) hf span5 (by decide)⟩,
      early (d:=0x5a5958565553) hf span6 (by decide)⟩,
      early (d:=0x5a595856555352) hf span7 (by decide)⟩,
      early (d:=0x5a59585655535251) hf span8 (by decide)⟩,
      early (d:=0x5a595856555352514e) hf span9 (by decide)⟩,
      early (d:=0x5a595856555352514e4c) hf span10 (by decide)⟩,
      early (d:=0x5a595856555352514e4c4a) hf span11 (by decide)⟩,
      early (d:=0x5a595856555352514e4c4a48) hf span12 (by decide)⟩,
      early (d:=0x5a595856555352514e4c4a4846) hf span13 (by decide)⟩,
      early (d:=0x5a595856555352514e4c4a484644) hf span14 (by decide)⟩,
      early (d:=0x5a595856555352514e4c4a48464442) hf span15 (by decide)⟩,
      early (d:=0x5a595856555352514e4c4a4846444240) hf span16 (by decide)⟩,
      early (d:=0x5a595856555352514e4c4a48464442403f) hf span17 (by decide)⟩,
      early (d:=0x5a595856555352514e4c4a48464442403f3d) hf span18 (by decide)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma left_limit {A : Finset ℕ} (hf : no_ap4 A) :
    Ends A 45 11 23 0x2d2c2b2928262524211f1d1716151312100f0d0b090603 := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,
      by intro j a h; change j < 45; have := span1 A hf j 45 a; omega⟩,
      by intro j a h; change j < 44; have := span2 A hf j 45 a; omega⟩,
      by intro j a h; change j < 43; have := span3 A hf j 45 a; omega⟩,
      by intro j a h; change j < 41; have := span4 A hf j 45 a; omega⟩,
      by intro j a h; change j < 40; have := span5 A hf j 45 a; omega⟩,
      by intro j a h; change j < 38; have := span6 A hf j 45 a; omega⟩,
      by intro j a h; change j < 37; have := span7 A hf j 45 a; omega⟩,
      by intro j a h; change j < 36; have := span8 A hf j 45 a; omega⟩,
      by intro j a h; change j < 33; have := span9 A hf j 45 a; omega⟩,
      by intro j a h; change j < 31; have := span10 A hf j 45 a; omega⟩,
      by intro j a h; change j < 29; have := span11 A hf j 45 a; omega⟩,
      by intro j a h; change j < 23; change 12 ≤ (part A j 23).card + 11 at h;have := span1 A hf j 23 (by omega); omega⟩,
      by intro j a h; change j < 22; change 13 ≤ (part A j 23).card + 11 at h;have := span2 A hf j 23 (by omega); omega⟩,
      by intro j a h; change j < 21; change 14 ≤ (part A j 23).card + 11 at h;have := span3 A hf j 23 (by omega); omega⟩,
      by intro j a h; change j < 19; change 15 ≤ (part A j 23).card + 11 at h;have := span4 A hf j 23 (by omega); omega⟩,
      by intro j a h; change j < 18; change 16 ≤ (part A j 23).card + 11 at h;have := span5 A hf j 23 (by omega); omega⟩,
      by intro j a h; change j < 16; change 17 ≤ (part A j 23).card + 11 at h;have := span6 A hf j 23 (by omega); omega⟩,
      by intro j a h; change j < 15; change 18 ≤ (part A j 23).card + 11 at h;have := span7 A hf j 23 (by omega); omega⟩,
      by intro j a h; change j < 13; have := span19 A hf j 45 a; omega⟩,
      by intro j a h; change j < 11; change 20 ≤ (part A j 23).card + 11 at h;have := span9 A hf j 23 (by omega); omega⟩,
      by intro j a h; change j < 9; have := span21 A hf j 45 a; omega⟩,
      by intro j a h; change j < 6; have := span22 A hf j 45 a; omega⟩,
      by intro j a h; change j < 3; have := span23 A hf j 45 a; omega⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma replay_ok {A : Finset ℕ} {rev : Bool} {y : ℕ} (free : no_ap4 A)
    (count : (part A 45 90).card = 18)
    (bits : ∀ i < 45, y.testBit (cond rev (45+i) (89-i)) = true ↔ i+1 ∈ A)
    {t j x b : ℕ} (endAt : j+t = 45)
    (seen : Seen A x) (marked : Marked A j x) (safe : Safe A j b) :
    replay rev y t j x b = false := by
  induction t generalizing j x b with
  | zero =>
    have : j = 45 := by omega
    subst j
    exact run_sound (f:=reject) (t:=46) free (by decide) (by intros; rfl)
      (right_limit free) count (by omega) (by decide) seen marked safe
  | succ t ih =>
    change cond (y.testBit (cond rev (45+j) (89-j)))
      (replay rev y t (j+1) (x ||| flag j) ((b ||| ban x j) >>> 1))
      (replay rev y t (j+1) x (b >>> 1)) = false
    have ib := bits j (by omega)
    by_cases a : j+1 ∈ A
    · rw [ib.mpr a,cond_true]
      exact ih (by omega) (seen.add (by omega) a) marked.add (safe.add seen free a)
    · rw [Bool.eq_false_iff.mpr (mt ib.mp a),cond_false]
      exact ih (by omega) seen (marked.skip a) safe.skip

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma exact_bits {A : Finset ℕ} {j y : ℕ} (tail : (part A j 45).card = 0)
    (seen : Seen A y) (mark : Marked A j y) (u : ℕ) (hu : u < 45) :
    y.testBit (89-u) = true ↔ u+1 ∈ A := by
  constructor
  · intro hit
    obtain ⟨v,hv,ha,e⟩ := seen _ hit
    rwa [show u=v by omega]
  · intro a
    apply mark u _ a
    by_contra! b
    have mem : u+1 ∈ part A j 45 := mem_filter.mpr ⟨a,by omega,by omega⟩
    rw [card_eq_zero.mp tail] at mem
    exact notMem_empty _ mem

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma normalized {A L : Finset ℕ} (rev : Bool) (free : no_ap4 A)
    (rc : (part A 45 90).card = 18) (lf : no_ap4 L)
    (lc : (part L 0 45).card = 23) (front : 12 ≤ (part L 0 23).card)
    (link : ∀ i < 45, (cond rev (44-i) i)+1 ∈ L ↔ i+1 ∈ A)
    (cert : run both 45 46 23 0x2d2c2b2928262524211f1d1716151312100f0d0b090603 0 0 0 = true) : False := by
  have terminal : ∀ j y, j ≤ 45 → (part L j 45).card = 0 → Seen L y → Marked L j y → both y = false := by
    intro j y _ tail seen mark
    have bits : ∀ i < 45, y.testBit (cond rev (45+i) (89-i)) = true ↔ i+1 ∈ A := by
      intro i hi
      rw [← link i hi, ← exact_bits tail seen mark _ (by cases rev <;> simp <;> omega)]
      have eq : cond rev (45+i) (89-i) = 89-cond rev (44-i) i := by
        cases rev <;> simp
        omega
      rw [eq]
    have no := replay_ok (t:=45) (j:=0) free rc bits rfl (seen_zero _) (by simp [Marked]) (safe_zero _ _)
    unfold both
    cases rev
    · rw [no,Bool.false_and]
    · rw [no,Bool.and_false]
  have eq := run_sound (t:=46) lf (by decide) terminal (left_limit lf) lc (by omega)
    (by decide) (seen_zero _) (by simp [Marked]) (safe_zero _ _)
  exact Bool.false_ne_true (eq.symm.trans cert)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma part_all {L : Finset ℕ} {m : ℕ} (hl : L ⊆ Icc 1 m) : part L 0 m = L := by
  ext i
  exact ⟨fun h => (mem_filter.mp h).1, fun h => mem_filter.mpr ⟨h,mem_Icc.mp (hl h)⟩⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma left_big {T : Finset ℕ} (free : no_ap4 T)
    (hleft : 23 ≤ (part T 0 45).card) (hright : 18 ≤ (part T 45 90).card)
    (cert : run both 45 46 23 0x2d2c2b2928262524211f1d1716151312100f0d0b090603 0 0 0 = true) : False := by
  obtain ⟨L,hL⟩ := powersetCard_nonempty.mpr hleft
  obtain ⟨R,hR⟩ := powersetCard_nonempty.mpr hright
  obtain ⟨subL,nL⟩ := mem_powersetCard.mp hL
  obtain ⟨subR,nR⟩ := mem_powersetCard.mp hR
  have inL : L ⊆ Icc 1 45 := fun i hi => mem_Icc.mpr (mem_filter.mp (subL hi)).2
  have inR : ∀ i ∈ R, 45 < i ∧ i ≤ 90 := fun i hi => (mem_filter.mp (subR hi)).2
  have lf : no_ap4 L := no_ap4_subset (fun _ hi => (mem_filter.mp (subL hi)).1) free
  have f : no_ap4 (L ∪ R) := by
    refine no_ap4_subset ?_ free
    intro i hi
    exact (mem_union.mp hi).elim (fun h => (mem_filter.mp (subL h)).1) (fun h => (mem_filter.mp (subR h)).1)
  have count : (part (L ∪ R) 45 90).card = 18 := by
    have eq : part (L ∪ R) 45 90 = R := by
      ext i
      constructor
      · intro h
        obtain ⟨hm,h1,h2⟩ := mem_filter.mp h
        exact (mem_union.mp hm).resolve_left fun g => (Nat.not_le.mpr h1) (mem_Icc.mp (inL g)).2
      · exact fun h => mem_filter.mpr ⟨mem_union_right _ h,inR i h⟩
    rwa [eq]
  have link : ∀ i < 45, i+1 ∈ L ↔ i+1 ∈ L ∪ R := by
    intro i hi
    exact ⟨mem_union_left _,fun g => (mem_union.mp g).resolve_right fun b => by have := inR _ b; omega⟩
  by_cases h : 12 ≤ (part L 0 23).card
  · exact normalized false f count lf (by rwa [part_all inL]) h link cert
  · have add : (part L 0 23).card + (L.filter (fun i => ¬ (0 < i ∧ i ≤ 23))).card = L.card :=
      L.card_filter_add_card_filter_not _
    have bound : (L.filter (fun i => ¬ (0 < i ∧ i ≤ 23))).card ≤ (part (revN 45 L) 0 23).card := by
      apply card_le_card_of_injOn (fun i => 46-i)
      · intro i hi
        obtain ⟨ha,hb⟩ := mem_filter.mp hi
        have := mem_Icc.mp (inL ha)
        exact mem_filter.mpr ⟨mem_image.mpr ⟨i,ha,rfl⟩,by dsimp; omega⟩
      · intro i hi j hj he
        have := mem_Icc.mp (inL (mem_filter.mp hi).1)
        have := mem_Icc.mp (inL (mem_filter.mp hj).1)
        dsimp only at he
        omega
    refine normalized true f count (revN_no_ap4 inL lf)
      (by rw [part_all (revN_subset inL),revN_card inL,nL]) (by omega) ?_ cert
    intro i hi
    rw [← link _ hi]
    change 44-i+1 ∈ revN 45 L ↔ i+1 ∈ L
    constructor
    · intro x
      obtain ⟨a,ha,eq⟩ := mem_image.mp x
      have := mem_Icc.mp (inL ha)
      rwa [show i+1=a by omega]
    · exact fun x => mem_image.mpr ⟨i+1,x,by omega⟩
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


set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma limits {T : Finset ℕ} (inside : T ⊆ Icc 1 90) (hf : no_ap4 T)
    (cert : run both 45 46 23 0x2d2c2b2928262524211f1d1716151312100f0d0b090603 0 0 0 = true) :
    let a := (T.filter (fun i => i ≤ 45)).card
    let b := (T.filter (fun i => ¬ i ≤ 45)).card
    23 ≤ max a b → min a b ≤ 17 := by
  have aux : ∀ S : Finset ℕ, S ⊆ Icc 1 90 → no_ap4 S →
      23 ≤ (S.filter (fun i => i ≤ 45)).card →
      18 ≤ (S.filter (fun i => ¬ i ≤ 45)).card → False := by
    intro S sub free hleft hright
    have l : S.filter (fun i => i ≤ 45) ⊆ part S 0 45 := by
      intro i hi
      obtain ⟨h,g⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨h,(mem_Icc.mp (sub h)).1,g⟩
    have r : S.filter (fun i => ¬ i ≤ 45) ⊆ part S 45 90 := by
      intro i hi
      obtain ⟨h,g⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨h,by omega,(mem_Icc.mp (sub h)).2⟩
    exact left_big free (hleft.trans (card_le_card l)) (hright.trans (card_le_card r)) cert
  intro a b hx
  by_contra! hmin
  by_cases h : 23 ≤ a
  · exact aux T inside hf h (show 18 ≤ b by omega)
  · obtain ⟨L,R⟩ := rev90_card_filter T inside
    apply aux (rev90 T) (revN_subset inside) (revN_no_ap4 inside hf)
    · rw [L]; exact (show 23 ≤ b by omega)
    · rw [R]; exact (show 18 ≤ a by omega)

/- Split a large kernel computation at a chosen prefix.  The two
continuations are checked at exactly the states dictated by run_step. -/
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma split (k d j x b : ℕ)
    (yes : run both 45 (45-j) k (d >>> 8) (j+1) (x ||| flag j) ((b ||| ban x j) >>> 1) = true)
    (no : run both 45 (45-j) (k+1) d (j+1) x (b >>> 1) = true) :
    run both 45 (45-j+1) (k+1) d j x b = true := by
  rw [run_step]
  simp [yes,no]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma forced (k d j x b : ℕ)
    (full : (b &&& 1 == 1 || Nat.ble (45-j+1) (blocked b (45-j) + (k+1))) = true)
    (no : run both 45 (45-j) (k+1) d (j+1) x (b >>> 1) = true) :
    run both 45 (45-j+1) (k+1) d j x b = true := by
  rw [run_step]
  rw [full,no]
  simp

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2771923 : run both 45 43 23 0x2d2c2b2928262524211f1d1716151312100f0d0b090603 3 0x0 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2754640 : run both 45 42 22 0x2d2c2b2928262524211f1d1716151312100f0d0b0906 4 0x80000000000000000000000000000000000008000000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2729683 : run both 45 41 21 0x2d2c2b2928262524211f1d1716151312100f0d0b09 5 0x800000000000000000000000000000008000000000000000000000000000000000000c000000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2719648 : run both 45 39 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 7 0x80000000000000000000000000000000c000000000000000000000000000000000000e000000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2695720 : run both 45 39 19 0x2d2c2b2928262524211f1d1716151312100f0d 7 0x80000000000000000000000000000000e000000000000000000000000000000000000e800000000000000000000 0x2 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2695719 : run both 45 40 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 6 0x80000000000000000000000000000000c000000000000000000000000000000000000e000000000000000000000 0x0 = true :=
  split 19 0x2d2c2b2928262524211f1d1716151312100f0d0b 6 0x80000000000000000000000000000000c000000000000000000000000000000000000e000000000000000000000 0x0 node2695720 node2719648

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2695718 : run both 45 41 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 5 0x80000000000000000000000000000000c000000000000000000000000000000000000e000000000000000000000 0x1 = true :=
  forced 19 0x2d2c2b2928262524211f1d1716151312100f0d0b 5 0x80000000000000000000000000000000c000000000000000000000000000000000000e000000000000000000000 0x1 (by decide +kernel) node2695719

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2695717 : run both 45 42 21 0x2d2c2b2928262524211f1d1716151312100f0d0b09 4 0x800000000000000000000000000000008000000000000000000000000000000000000c000000000000000000000 0x0 = true :=
  split 20 0x2d2c2b2928262524211f1d1716151312100f0d0b09 4 0x800000000000000000000000000000008000000000000000000000000000000000000c000000000000000000000 0x0 node2695718 node2729683

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2695716 : run both 45 43 22 0x2d2c2b2928262524211f1d1716151312100f0d0b0906 3 0x80000000000000000000000000000000000008000000000000000000000 0x0 = true :=
  split 21 0x2d2c2b2928262524211f1d1716151312100f0d0b0906 3 0x80000000000000000000000000000000000008000000000000000000000 0x0 node2695717 node2754640

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2695715 : run both 45 44 23 0x2d2c2b2928262524211f1d1716151312100f0d0b090603 2 0x0 0x0 = true :=
  split 22 0x2d2c2b2928262524211f1d1716151312100f0d0b090603 2 0x0 0x0 node2695716 node2771923

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2673558 : run both 45 42 22 0x2d2c2b2928262524211f1d1716151312100f0d0b0906 4 0x10000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2651548 : run both 45 41 21 0x2d2c2b2928262524211f1d1716151312100f0d0b09 5 0x18000000000000000000000000000000000000000000000000000000000000000000014000000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2640965 : run both 45 39 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 7 0x18000000000000000000000000000000040000000000000000000000000000000000016000000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2612509 : run both 45 39 19 0x2d2c2b2928262524211f1d1716151312100f0d 7 0x18000000000000000000000000000000060000000000000000000000000000000000016800000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2612508 : run both 45 40 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 6 0x18000000000000000000000000000000040000000000000000000000000000000000016000000000000000000000 0x0 = true :=
  split 19 0x2d2c2b2928262524211f1d1716151312100f0d0b 6 0x18000000000000000000000000000000040000000000000000000000000000000000016000000000000000000000 0x0 node2612509 node2640965

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2590714 : run both 45 40 19 0x2d2c2b2928262524211f1d1716151312100f0d 6 0x1c000000000000000000000000000000040000000000000000000000000000000000017000000000000000000000 0x3 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2590713 : run both 45 41 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 5 0x18000000000000000000000000000000040000000000000000000000000000000000016000000000000000000000 0x0 = true :=
  split 19 0x2d2c2b2928262524211f1d1716151312100f0d0b 5 0x18000000000000000000000000000000040000000000000000000000000000000000016000000000000000000000 0x0 node2590714 node2612508

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2590712 : run both 45 42 21 0x2d2c2b2928262524211f1d1716151312100f0d0b09 4 0x18000000000000000000000000000000000000000000000000000000000000000000014000000000000000000000 0x0 = true :=
  split 20 0x2d2c2b2928262524211f1d1716151312100f0d0b09 4 0x18000000000000000000000000000000000000000000000000000000000000000000014000000000000000000000 0x0 node2590713 node2651548

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2590711 : run both 45 43 22 0x2d2c2b2928262524211f1d1716151312100f0d0b0906 3 0x10000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000 0x0 = true :=
  split 21 0x2d2c2b2928262524211f1d1716151312100f0d0b0906 3 0x10000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000 0x0 node2590712 node2673558

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2582034 : run both 45 40 21 0x2d2c2b2928262524211f1d1716151312100f0d0b09 6 0x10000000000000000000000000000000080000000000000000000000000000000000018000000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2551075 : run both 45 40 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 6 0x14000000000000000000000000000000080000000000000000000000000000000000019000000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2551074 : run both 45 41 21 0x2d2c2b2928262524211f1d1716151312100f0d0b09 5 0x10000000000000000000000000000000080000000000000000000000000000000000018000000000000000000000 0x0 = true :=
  split 20 0x2d2c2b2928262524211f1d1716151312100f0d0b09 5 0x10000000000000000000000000000000080000000000000000000000000000000000018000000000000000000000 0x0 node2551075 node2582034

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2520570 : run both 45 40 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 6 0x100000000000000000000000000000000c000000000000000000000000000000000001a000000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2503223 : run both 45 38 19 0x2d2c2b2928262524211f1d1716151312100f0d 8 0x140000000000000000000000000000000c000000000000000000000000000000000001b000000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2475669 : run both 45 38 18 0x2d2c2b2928262524211f1d1716151312100f 8 0x160000000000000000000000000000000c000000000000000000000000000000000001b400000000000000000000 0x4 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2475668 : run both 45 39 19 0x2d2c2b2928262524211f1d1716151312100f0d 7 0x140000000000000000000000000000000c000000000000000000000000000000000001b000000000000000000000 0x0 = true :=
  split 18 0x2d2c2b2928262524211f1d1716151312100f0d 7 0x140000000000000000000000000000000c000000000000000000000000000000000001b000000000000000000000 0x0 node2475669 node2503223

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2455931 : run both 45 36 18 0x2d2c2b2928262524211f1d1716151312100f 10 0x140000000000000000000000000000000e000000000000000000000000000000000001b800000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2433125 : run both 45 36 17 0x2d2c2b2928262524211f1d171615131210 10 0x150000000000000000000000000000000e000000000000000000000000000000000001b900000000000000000000 0x8 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2433124 : run both 45 37 18 0x2d2c2b2928262524211f1d1716151312100f 9 0x140000000000000000000000000000000e000000000000000000000000000000000001b800000000000000000000 0x0 = true :=
  split 17 0x2d2c2b2928262524211f1d1716151312100f 9 0x140000000000000000000000000000000e000000000000000000000000000000000001b800000000000000000000 0x0 node2433125 node2455931

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2433123 : run both 45 38 18 0x2d2c2b2928262524211f1d1716151312100f 8 0x140000000000000000000000000000000e000000000000000000000000000000000001b800000000000000000000 0x1 = true :=
  forced 17 0x2d2c2b2928262524211f1d1716151312100f 8 0x140000000000000000000000000000000e000000000000000000000000000000000001b800000000000000000000 0x1 (by decide +kernel) node2433124

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2433122 : run both 45 39 18 0x2d2c2b2928262524211f1d1716151312100f 7 0x140000000000000000000000000000000e000000000000000000000000000000000001b800000000000000000000 0x3 = true :=
  forced 17 0x2d2c2b2928262524211f1d1716151312100f 7 0x140000000000000000000000000000000e000000000000000000000000000000000001b800000000000000000000 0x3 (by decide +kernel) node2433123

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2433121 : run both 45 40 19 0x2d2c2b2928262524211f1d1716151312100f0d 6 0x140000000000000000000000000000000c000000000000000000000000000000000001b000000000000000000000 0x0 = true :=
  split 18 0x2d2c2b2928262524211f1d1716151312100f0d 6 0x140000000000000000000000000000000c000000000000000000000000000000000001b000000000000000000000 0x0 node2433122 node2475668

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2433120 : run both 45 41 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 5 0x100000000000000000000000000000000c000000000000000000000000000000000001a000000000000000000000 0x0 = true :=
  split 19 0x2d2c2b2928262524211f1d1716151312100f0d0b 5 0x100000000000000000000000000000000c000000000000000000000000000000000001a000000000000000000000 0x0 node2433121 node2520570

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2433119 : run both 45 42 21 0x2d2c2b2928262524211f1d1716151312100f0d0b09 4 0x10000000000000000000000000000000080000000000000000000000000000000000018000000000000000000000 0x0 = true :=
  split 20 0x2d2c2b2928262524211f1d1716151312100f0d0b09 4 0x10000000000000000000000000000000080000000000000000000000000000000000018000000000000000000000 0x0 node2433120 node2551074

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2415008 : run both 45 39 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 7 0x1800000000000000000000000000000008000000000000000000000000000000000001c000000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2402279 : run both 45 38 19 0x2d2c2b2928262524211f1d1716151312100f0d 8 0x180000000000000000000000000000000a000000000000000000000000000000000001c800000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2381336 : run both 45 37 18 0x2d2c2b2928262524211f1d1716151312100f 9 0x1a0000000000000000000000000000000a000000000000000000000000000000000001cc00000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2362173 : run both 45 37 17 0x2d2c2b2928262524211f1d171615131210 9 0x1a0000000000000000000000000000000b000000000000000000000000000000000001ce00000000000000000000 0x1 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2362172 : run both 45 38 18 0x2d2c2b2928262524211f1d1716151312100f 8 0x1a0000000000000000000000000000000a000000000000000000000000000000000001cc00000000000000000000 0x0 = true :=
  split 17 0x2d2c2b2928262524211f1d1716151312100f 8 0x1a0000000000000000000000000000000a000000000000000000000000000000000001cc00000000000000000000 0x0 node2362173 node2381336

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2362171 : run both 45 39 19 0x2d2c2b2928262524211f1d1716151312100f0d 7 0x180000000000000000000000000000000a000000000000000000000000000000000001c800000000000000000000 0x0 = true :=
  split 18 0x2d2c2b2928262524211f1d1716151312100f0d 7 0x180000000000000000000000000000000a000000000000000000000000000000000001c800000000000000000000 0x0 node2362172 node2402279

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2362170 : run both 45 40 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 6 0x1800000000000000000000000000000008000000000000000000000000000000000001c000000000000000000000 0x0 = true :=
  split 19 0x2d2c2b2928262524211f1d1716151312100f0d0b 6 0x1800000000000000000000000000000008000000000000000000000000000000000001c000000000000000000000 0x0 node2362171 node2415008

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2339468 : run both 45 39 19 0x2d2c2b2928262524211f1d1716151312100f0d 7 0x1c00000000000000000000000000000008000000000000000000000000000000000001d000000000000000000000 0x1 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2305752 : run both 45 37 18 0x2d2c2b2928262524211f1d1716151312100f 9 0x1c0000000000000000000000000000000a000000000000000000000000000000000001d800000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2301904 : run both 45 33 17 0x2d2c2b2928262524211f1d171615131210 13 0x1c0000000000000000000000000000000b000000000000000000000000000000000001da00000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2297418 : run both 45 32 16 0x2d2c2b2928262524211f1d1716151312 14 0x1c0000000000000000000000000000000b400000000000000000000000000000000001da20000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2295211 : run both 45 31 15 0x2d2c2b2928262524211f1d17161513 15 0x1c4000000000000000000000000000000b400000000000000000000000000000000001da30000000000000000000 0x8 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2289879 : run both 45 31 14 0x2d2c2b2928262524211f1d171615 15 0x1c4000000000000000000000000000000b600000000000000000000000000000000001da38000000000000000000 0x29 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2289878 : run both 45 32 15 0x2d2c2b2928262524211f1d17161513 14 0x1c4000000000000000000000000000000b400000000000000000000000000000000001da30000000000000000000 0x10 = true :=
  split 14 0x2d2c2b2928262524211f1d17161513 14 0x1c4000000000000000000000000000000b400000000000000000000000000000000001da30000000000000000000 0x10 node2289879 node2295211

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2289877 : run both 45 33 16 0x2d2c2b2928262524211f1d1716151312 13 0x1c0000000000000000000000000000000b400000000000000000000000000000000001da20000000000000000000 0x0 = true :=
  split 15 0x2d2c2b2928262524211f1d1716151312 13 0x1c0000000000000000000000000000000b400000000000000000000000000000000001da20000000000000000000 0x0 node2289878 node2297418

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2289876 : run both 45 34 17 0x2d2c2b2928262524211f1d171615131210 12 0x1c0000000000000000000000000000000b000000000000000000000000000000000001da00000000000000000000 0x0 = true :=
  split 16 0x2d2c2b2928262524211f1d171615131210 12 0x1c0000000000000000000000000000000b000000000000000000000000000000000001da00000000000000000000 0x0 node2289877 node2301904

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2289875 : run both 45 35 17 0x2d2c2b2928262524211f1d171615131210 11 0x1c0000000000000000000000000000000b000000000000000000000000000000000001da00000000000000000000 0x1 = true :=
  forced 16 0x2d2c2b2928262524211f1d171615131210 11 0x1c0000000000000000000000000000000b000000000000000000000000000000000001da00000000000000000000 0x1 (by decide +kernel) node2289876

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2282912 : run both 45 35 16 0x2d2c2b2928262524211f1d1716151312 11 0x1c0000000000000000000000000000000b800000000000000000000000000000000001da80000000000000000000 0xb = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2282911 : run both 45 36 17 0x2d2c2b2928262524211f1d171615131210 10 0x1c0000000000000000000000000000000b000000000000000000000000000000000001da00000000000000000000 0x2 = true :=
  split 16 0x2d2c2b2928262524211f1d171615131210 10 0x1c0000000000000000000000000000000b000000000000000000000000000000000001da00000000000000000000 0x2 node2282912 node2289875

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2269477 : run both 45 35 16 0x2d2c2b2928262524211f1d1716151312 11 0x1d0000000000000000000000000000000b000000000000000000000000000000000001db00000000000000000000 0x7 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2247887 : run both 45 35 15 0x2d2c2b2928262524211f1d17161513 11 0x1d0000000000000000000000000000000b800000000000000000000000000000000001db80000000000000000000 0xf = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2247886 : run both 45 36 16 0x2d2c2b2928262524211f1d1716151312 10 0x1d0000000000000000000000000000000b000000000000000000000000000000000001db00000000000000000000 0xe = true :=
  split 15 0x2d2c2b2928262524211f1d1716151312 10 0x1d0000000000000000000000000000000b000000000000000000000000000000000001db00000000000000000000 0xe node2247887 node2269477

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2247885 : run both 45 37 17 0x2d2c2b2928262524211f1d171615131210 9 0x1c0000000000000000000000000000000b000000000000000000000000000000000001da00000000000000000000 0x4 = true :=
  split 16 0x2d2c2b2928262524211f1d171615131210 9 0x1c0000000000000000000000000000000b000000000000000000000000000000000001da00000000000000000000 0x4 node2247886 node2282911

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2247884 : run both 45 38 18 0x2d2c2b2928262524211f1d1716151312100f 8 0x1c0000000000000000000000000000000a000000000000000000000000000000000001d800000000000000000000 0x0 = true :=
  split 17 0x2d2c2b2928262524211f1d1716151312100f 8 0x1c0000000000000000000000000000000a000000000000000000000000000000000001d800000000000000000000 0x0 node2247885 node2305752

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2247883 : run both 45 39 18 0x2d2c2b2928262524211f1d1716151312100f 7 0x1c0000000000000000000000000000000a000000000000000000000000000000000001d800000000000000000000 0x1 = true :=
  forced 17 0x2d2c2b2928262524211f1d1716151312100f 7 0x1c0000000000000000000000000000000a000000000000000000000000000000000001d800000000000000000000 0x1 (by decide +kernel) node2247884

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2247882 : run both 45 40 19 0x2d2c2b2928262524211f1d1716151312100f0d 6 0x1c00000000000000000000000000000008000000000000000000000000000000000001d000000000000000000000 0x2 = true :=
  split 18 0x2d2c2b2928262524211f1d1716151312100f0d 6 0x1c00000000000000000000000000000008000000000000000000000000000000000001d000000000000000000000 0x2 node2247883 node2339468

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2247881 : run both 45 41 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 5 0x1800000000000000000000000000000008000000000000000000000000000000000001c000000000000000000000 0x0 = true :=
  split 19 0x2d2c2b2928262524211f1d1716151312100f0d0b 5 0x1800000000000000000000000000000008000000000000000000000000000000000001c000000000000000000000 0x0 node2247882 node2362170

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2247880 : run both 45 42 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 4 0x1800000000000000000000000000000008000000000000000000000000000000000001c000000000000000000000 0x1 = true :=
  forced 19 0x2d2c2b2928262524211f1d1716151312100f0d0b 4 0x1800000000000000000000000000000008000000000000000000000000000000000001c000000000000000000000 0x1 (by decide +kernel) node2247881

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2247879 : run both 45 43 21 0x2d2c2b2928262524211f1d1716151312100f0d0b09 3 0x10000000000000000000000000000000080000000000000000000000000000000000018000000000000000000000 0x0 = true :=
  split 20 0x2d2c2b2928262524211f1d1716151312100f0d0b09 3 0x10000000000000000000000000000000080000000000000000000000000000000000018000000000000000000000 0x0 node2247880 node2433119

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2247878 : run both 45 44 22 0x2d2c2b2928262524211f1d1716151312100f0d0b0906 2 0x10000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000 0x0 = true :=
  split 21 0x2d2c2b2928262524211f1d1716151312100f0d0b0906 2 0x10000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000 0x0 node2247879 node2590711

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2247877 : run both 45 45 23 0x2d2c2b2928262524211f1d1716151312100f0d0b090603 1 0x0 0x0 = true :=
  split 22 0x2d2c2b2928262524211f1d1716151312100f0d0b090603 1 0x0 0x0 node2247878 node2695715

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2221369 : run both 45 42 22 0x2d2c2b2928262524211f1d1716151312100f0d0b0906 4 0x100000000000000000000000000000000000020000000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2196178 : run both 45 41 21 0x2d2c2b2928262524211f1d1716151312100f0d0b09 5 0x8000000000000000000000000000000100000000000000000000000000000000000024000000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2171090 : run both 45 40 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 6 0x8000000000000000000000000000000140000000000000000000000000000000000026000000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2153769 : run both 45 38 19 0x2d2c2b2928262524211f1d1716151312100f0d 8 0xc000000000000000000000000000000140000000000000000000000000000000000027000000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2128184 : run both 45 38 18 0x2d2c2b2928262524211f1d1716151312100f 8 0xe000000000000000000000000000000140000000000000000000000000000000000027400000000000000000000 0x2 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2128183 : run both 45 39 19 0x2d2c2b2928262524211f1d1716151312100f0d 7 0xc000000000000000000000000000000140000000000000000000000000000000000027000000000000000000000 0x0 = true :=
  split 18 0x2d2c2b2928262524211f1d1716151312100f0d 7 0xc000000000000000000000000000000140000000000000000000000000000000000027000000000000000000000 0x0 node2128184 node2153769

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2128182 : run both 45 40 19 0x2d2c2b2928262524211f1d1716151312100f0d 6 0xc000000000000000000000000000000140000000000000000000000000000000000027000000000000000000000 0x1 = true :=
  forced 18 0x2d2c2b2928262524211f1d1716151312100f0d 6 0xc000000000000000000000000000000140000000000000000000000000000000000027000000000000000000000 0x1 (by decide +kernel) node2128183

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2128181 : run both 45 41 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 5 0x8000000000000000000000000000000140000000000000000000000000000000000026000000000000000000000 0x0 = true :=
  split 19 0x2d2c2b2928262524211f1d1716151312100f0d0b 5 0x8000000000000000000000000000000140000000000000000000000000000000000026000000000000000000000 0x0 node2128182 node2171090

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2128180 : run both 45 42 21 0x2d2c2b2928262524211f1d1716151312100f0d0b09 4 0x8000000000000000000000000000000100000000000000000000000000000000000024000000000000000000000 0x0 = true :=
  split 20 0x2d2c2b2928262524211f1d1716151312100f0d0b09 4 0x8000000000000000000000000000000100000000000000000000000000000000000024000000000000000000000 0x0 node2128181 node2196178

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2128179 : run both 45 43 22 0x2d2c2b2928262524211f1d1716151312100f0d0b0906 3 0x100000000000000000000000000000000000020000000000000000000000 0x0 = true :=
  split 21 0x2d2c2b2928262524211f1d1716151312100f0d0b0906 3 0x100000000000000000000000000000000000020000000000000000000000 0x0 node2128180 node2221369

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2115539 : run both 45 40 21 0x2d2c2b2928262524211f1d1716151312100f0d0b09 6 0x180000000000000000000000000000000000028000000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2082228 : run both 45 40 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 6 0x4000000000000000000000000000000180000000000000000000000000000000000029000000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2082227 : run both 45 41 21 0x2d2c2b2928262524211f1d1716151312100f0d0b09 5 0x180000000000000000000000000000000000028000000000000000000000 0x0 = true :=
  split 20 0x2d2c2b2928262524211f1d1716151312100f0d0b09 5 0x180000000000000000000000000000000000028000000000000000000000 0x0 node2082228 node2115539

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2068847 : run both 45 40 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 6 0x1c000000000000000000000000000000000002a000000000000000000000 0x1 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2054678 : run both 45 38 19 0x2d2c2b2928262524211f1d1716151312100f0d 8 0x40000000000000000000000000000001c000000000000000000000000000000000002b000000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2035828 : run both 45 37 18 0x2d2c2b2928262524211f1d1716151312100f 9 0x60000000000000000000000000000001c000000000000000000000000000000000002b400000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2028036 : run both 45 36 17 0x2d2c2b2928262524211f1d171615131210 10 0x60000000000000000000000000000001d000000000000000000000000000000000002b600000000000000000000 0x6 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2004211 : run both 45 36 16 0x2d2c2b2928262524211f1d1716151312 10 0x70000000000000000000000000000001d000000000000000000000000000000000002b700000000000000000000 0x7 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2004210 : run both 45 37 17 0x2d2c2b2928262524211f1d171615131210 9 0x60000000000000000000000000000001d000000000000000000000000000000000002b600000000000000000000 0xc = true :=
  split 16 0x2d2c2b2928262524211f1d171615131210 9 0x60000000000000000000000000000001d000000000000000000000000000000000002b600000000000000000000 0xc node2004211 node2028036

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2004209 : run both 45 38 18 0x2d2c2b2928262524211f1d1716151312100f 8 0x60000000000000000000000000000001c000000000000000000000000000000000002b400000000000000000000 0x0 = true :=
  split 17 0x2d2c2b2928262524211f1d1716151312100f 8 0x60000000000000000000000000000001c000000000000000000000000000000000002b400000000000000000000 0x0 node2004210 node2035828

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2004208 : run both 45 39 19 0x2d2c2b2928262524211f1d1716151312100f0d 7 0x40000000000000000000000000000001c000000000000000000000000000000000002b000000000000000000000 0x0 = true :=
  split 18 0x2d2c2b2928262524211f1d1716151312100f0d 7 0x40000000000000000000000000000001c000000000000000000000000000000000002b000000000000000000000 0x0 node2004209 node2054678

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2004207 : run both 45 40 19 0x2d2c2b2928262524211f1d1716151312100f0d 6 0x40000000000000000000000000000001c000000000000000000000000000000000002b000000000000000000000 0x1 = true :=
  forced 18 0x2d2c2b2928262524211f1d1716151312100f0d 6 0x40000000000000000000000000000001c000000000000000000000000000000000002b000000000000000000000 0x1 (by decide +kernel) node2004208

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2004206 : run both 45 41 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 5 0x1c000000000000000000000000000000000002a000000000000000000000 0x2 = true :=
  split 19 0x2d2c2b2928262524211f1d1716151312100f0d0b 5 0x1c000000000000000000000000000000000002a000000000000000000000 0x2 node2004207 node2068847

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2004205 : run both 45 42 21 0x2d2c2b2928262524211f1d1716151312100f0d0b09 4 0x180000000000000000000000000000000000028000000000000000000000 0x0 = true :=
  split 20 0x2d2c2b2928262524211f1d1716151312100f0d0b09 4 0x180000000000000000000000000000000000028000000000000000000000 0x0 node2004206 node2082227

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1985259 : run both 45 39 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 7 0x800000000000000000000000000000018000000000000000000000000000000000002c000000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1976703 : run both 45 38 19 0x2d2c2b2928262524211f1d1716151312100f0d 8 0x80000000000000000000000000000001a000000000000000000000000000000000002c800000000000000000000 0x2 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1969279 : run both 45 37 18 0x2d2c2b2928262524211f1d1716151312100f 9 0xa0000000000000000000000000000001a000000000000000000000000000000000002cc00000000000000000000 0x1 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1959532 : run both 45 35 17 0x2d2c2b2928262524211f1d171615131210 11 0xa0000000000000000000000000000001b000000000000000000000000000000000002ce00000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1935226 : run both 45 35 16 0x2d2c2b2928262524211f1d1716151312 11 0xa0000000000000000000000000000001b800000000000000000000000000000000002ce80000000000000000000 0xa = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1935225 : run both 45 36 17 0x2d2c2b2928262524211f1d171615131210 10 0xa0000000000000000000000000000001b000000000000000000000000000000000002ce00000000000000000000 0x0 = true :=
  split 16 0x2d2c2b2928262524211f1d171615131210 10 0xa0000000000000000000000000000001b000000000000000000000000000000000002ce00000000000000000000 0x0 node1935226 node1959532

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1935224 : run both 45 37 17 0x2d2c2b2928262524211f1d171615131210 9 0xa0000000000000000000000000000001b000000000000000000000000000000000002ce00000000000000000000 0x1 = true :=
  forced 16 0x2d2c2b2928262524211f1d171615131210 9 0xa0000000000000000000000000000001b000000000000000000000000000000000002ce00000000000000000000 0x1 (by decide +kernel) node1935225

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1935223 : run both 45 38 18 0x2d2c2b2928262524211f1d1716151312100f 8 0xa0000000000000000000000000000001a000000000000000000000000000000000002cc00000000000000000000 0x2 = true :=
  split 17 0x2d2c2b2928262524211f1d1716151312100f 8 0xa0000000000000000000000000000001a000000000000000000000000000000000002cc00000000000000000000 0x2 node1935224 node1969279

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1935222 : run both 45 39 19 0x2d2c2b2928262524211f1d1716151312100f0d 7 0x80000000000000000000000000000001a000000000000000000000000000000000002c800000000000000000000 0x4 = true :=
  split 18 0x2d2c2b2928262524211f1d1716151312100f0d 7 0x80000000000000000000000000000001a000000000000000000000000000000000002c800000000000000000000 0x4 node1935223 node1976703

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1935221 : run both 45 40 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 6 0x800000000000000000000000000000018000000000000000000000000000000000002c000000000000000000000 0x0 = true :=
  split 19 0x2d2c2b2928262524211f1d1716151312100f0d0b 6 0x800000000000000000000000000000018000000000000000000000000000000000002c000000000000000000000 0x0 node1935222 node1985259

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1918587 : run both 45 37 19 0x2d2c2b2928262524211f1d1716151312100f0d 9 0xc00000000000000000000000000000018000000000000000000000000000000000002d000000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1901757 : run both 45 37 18 0x2d2c2b2928262524211f1d1716151312100f 9 0xc00000000000000000000000000000019000000000000000000000000000000000002d200000000000000000000 0x4 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1901756 : run both 45 38 19 0x2d2c2b2928262524211f1d1716151312100f0d 8 0xc00000000000000000000000000000018000000000000000000000000000000000002d000000000000000000000 0x0 = true :=
  split 18 0x2d2c2b2928262524211f1d1716151312100f0d 8 0xc00000000000000000000000000000018000000000000000000000000000000000002d000000000000000000000 0x0 node1901757 node1918587

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1874764 : run both 45 38 18 0x2d2c2b2928262524211f1d1716151312100f 8 0xe00000000000000000000000000000018000000000000000000000000000000000002d400000000000000000000 0x2 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1874763 : run both 45 39 19 0x2d2c2b2928262524211f1d1716151312100f0d 7 0xc00000000000000000000000000000018000000000000000000000000000000000002d000000000000000000000 0x0 = true :=
  split 18 0x2d2c2b2928262524211f1d1716151312100f0d 7 0xc00000000000000000000000000000018000000000000000000000000000000000002d000000000000000000000 0x0 node1874764 node1901756

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1860456 : run both 45 37 18 0x2d2c2b2928262524211f1d1716151312100f 9 0xc0000000000000000000000000000001a000000000000000000000000000000000002d800000000000000000000 0x1 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1842680 : run both 45 35 17 0x2d2c2b2928262524211f1d171615131210 11 0xc0000000000000000000000000000001b000000000000000000000000000000000002da00000000000000000000 0x1 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1837775 : run both 45 35 16 0x2d2c2b2928262524211f1d1716151312 11 0xc0000000000000000000000000000001b800000000000000000000000000000000002da80000000000000000000 0x1b = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1837774 : run both 45 36 17 0x2d2c2b2928262524211f1d171615131210 10 0xc0000000000000000000000000000001b000000000000000000000000000000000002da00000000000000000000 0x2 = true :=
  split 16 0x2d2c2b2928262524211f1d171615131210 10 0xc0000000000000000000000000000001b000000000000000000000000000000000002da00000000000000000000 0x2 node1837775 node1842680

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1837773 : run both 45 37 17 0x2d2c2b2928262524211f1d171615131210 9 0xc0000000000000000000000000000001b000000000000000000000000000000000002da00000000000000000000 0x5 = true :=
  forced 16 0x2d2c2b2928262524211f1d171615131210 9 0xc0000000000000000000000000000001b000000000000000000000000000000000002da00000000000000000000 0x5 (by decide +kernel) node1837774

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1837772 : run both 45 38 18 0x2d2c2b2928262524211f1d1716151312100f 8 0xc0000000000000000000000000000001a000000000000000000000000000000000002d800000000000000000000 0x2 = true :=
  split 17 0x2d2c2b2928262524211f1d1716151312100f 8 0xc0000000000000000000000000000001a000000000000000000000000000000000002d800000000000000000000 0x2 node1837773 node1860456

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1815888 : run both 45 34 17 0x2d2c2b2928262524211f1d171615131210 12 0xe0000000000000000000000000000001a000000000000000000000000000000000002dc00000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1799451 : run both 45 34 16 0x2d2c2b2928262524211f1d1716151312 12 0xe8000000000000000000000000000001a000000000000000000000000000000000002dc40000000000000000000 0x8 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1799450 : run both 45 35 17 0x2d2c2b2928262524211f1d171615131210 11 0xe0000000000000000000000000000001a000000000000000000000000000000000002dc00000000000000000000 0x0 = true :=
  split 16 0x2d2c2b2928262524211f1d171615131210 11 0xe0000000000000000000000000000001a000000000000000000000000000000000002dc00000000000000000000 0x0 node1799451 node1815888

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1791315 : run both 45 34 16 0x2d2c2b2928262524211f1d1716151312 12 0xe0000000000000000000000000000001a800000000000000000000000000000000002dc80000000000000000000 0xc = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1773987 : run both 45 34 15 0x2d2c2b2928262524211f1d17161513 12 0xe8000000000000000000000000000001a800000000000000000000000000000000002dcc0000000000000000000 0xc = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1773986 : run both 45 35 16 0x2d2c2b2928262524211f1d1716151312 11 0xe0000000000000000000000000000001a800000000000000000000000000000000002dc80000000000000000000 0x18 = true :=
  split 15 0x2d2c2b2928262524211f1d1716151312 11 0xe0000000000000000000000000000001a800000000000000000000000000000000002dc80000000000000000000 0x18 node1773987 node1791315

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1773985 : run both 45 36 17 0x2d2c2b2928262524211f1d171615131210 10 0xe0000000000000000000000000000001a000000000000000000000000000000000002dc00000000000000000000 0x0 = true :=
  split 16 0x2d2c2b2928262524211f1d171615131210 10 0xe0000000000000000000000000000001a000000000000000000000000000000000002dc00000000000000000000 0x0 node1773986 node1799450

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1773984 : run both 45 37 17 0x2d2c2b2928262524211f1d171615131210 9 0xe0000000000000000000000000000001a000000000000000000000000000000000002dc00000000000000000000 0x1 = true :=
  forced 16 0x2d2c2b2928262524211f1d171615131210 9 0xe0000000000000000000000000000001a000000000000000000000000000000000002dc00000000000000000000 0x1 (by decide +kernel) node1773985

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1773983 : run both 45 38 17 0x2d2c2b2928262524211f1d171615131210 8 0xe0000000000000000000000000000001a000000000000000000000000000000000002dc00000000000000000000 0x3 = true :=
  forced 16 0x2d2c2b2928262524211f1d171615131210 8 0xe0000000000000000000000000000001a000000000000000000000000000000000002dc00000000000000000000 0x3 (by decide +kernel) node1773984

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1773982 : run both 45 39 18 0x2d2c2b2928262524211f1d1716151312100f 7 0xc0000000000000000000000000000001a000000000000000000000000000000000002d800000000000000000000 0x4 = true :=
  split 17 0x2d2c2b2928262524211f1d1716151312100f 7 0xc0000000000000000000000000000001a000000000000000000000000000000000002d800000000000000000000 0x4 node1773983 node1837772

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1773981 : run both 45 40 19 0x2d2c2b2928262524211f1d1716151312100f0d 6 0xc00000000000000000000000000000018000000000000000000000000000000000002d000000000000000000000 0x0 = true :=
  split 18 0x2d2c2b2928262524211f1d1716151312100f0d 6 0xc00000000000000000000000000000018000000000000000000000000000000000002d000000000000000000000 0x0 node1773982 node1874763

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1773980 : run both 45 41 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 5 0x800000000000000000000000000000018000000000000000000000000000000000002c000000000000000000000 0x0 = true :=
  split 19 0x2d2c2b2928262524211f1d1716151312100f0d0b 5 0x800000000000000000000000000000018000000000000000000000000000000000002c000000000000000000000 0x0 node1773981 node1935221

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1758425 : run both 45 37 19 0x2d2c2b2928262524211f1d1716151312100f0d 9 0x80000000000000000000000000000001c000000000000000000000000000000000002e000000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1740349 : run both 45 37 18 0x2d2c2b2928262524211f1d1716151312100f 9 0x80000000000000000000000000000001d000000000000000000000000000000000002e200000000000000000000 0x8 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1740348 : run both 45 38 19 0x2d2c2b2928262524211f1d1716151312100f0d 8 0x80000000000000000000000000000001c000000000000000000000000000000000002e000000000000000000000 0x0 = true :=
  split 18 0x2d2c2b2928262524211f1d1716151312100f0d 8 0x80000000000000000000000000000001c000000000000000000000000000000000002e000000000000000000000 0x0 node1740349 node1758425

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1732894 : run both 45 36 18 0x2d2c2b2928262524211f1d1716151312100f 10 0xa0000000000000000000000000000001c000000000000000000000000000000000002e400000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1711501 : run both 45 36 17 0x2d2c2b2928262524211f1d171615131210 10 0xb0000000000000000000000000000001c000000000000000000000000000000000002e500000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1711500 : run both 45 37 18 0x2d2c2b2928262524211f1d1716151312100f 9 0xa0000000000000000000000000000001c000000000000000000000000000000000002e400000000000000000000 0x0 = true :=
  split 17 0x2d2c2b2928262524211f1d1716151312100f 9 0xa0000000000000000000000000000001c000000000000000000000000000000000002e400000000000000000000 0x0 node1711501 node1732894

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1687212 : run both 45 36 17 0x2d2c2b2928262524211f1d171615131210 10 0xa0000000000000000000000000000001d000000000000000000000000000000000002e600000000000000000000 0x4 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1670420 : run both 45 34 16 0x2d2c2b2928262524211f1d1716151312 12 0xb0000000000000000000000000000001d000000000000000000000000000000000002e700000000000000000000 0x1 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1653777 : run both 45 34 15 0x2d2c2b2928262524211f1d17161513 12 0xb8000000000000000000000000000001d000000000000000000000000000000000002e740000000000000000000 0xb = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1653776 : run both 45 35 16 0x2d2c2b2928262524211f1d1716151312 11 0xb0000000000000000000000000000001d000000000000000000000000000000000002e700000000000000000000 0x2 = true :=
  split 15 0x2d2c2b2928262524211f1d1716151312 11 0xb0000000000000000000000000000001d000000000000000000000000000000000002e700000000000000000000 0x2 node1653777 node1670420

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1653775 : run both 45 36 16 0x2d2c2b2928262524211f1d1716151312 10 0xb0000000000000000000000000000001d000000000000000000000000000000000002e700000000000000000000 0x5 = true :=
  forced 15 0x2d2c2b2928262524211f1d1716151312 10 0xb0000000000000000000000000000001d000000000000000000000000000000000002e700000000000000000000 0x5 (by decide +kernel) node1653776

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1653774 : run both 45 37 17 0x2d2c2b2928262524211f1d171615131210 9 0xa0000000000000000000000000000001d000000000000000000000000000000000002e600000000000000000000 0x8 = true :=
  split 16 0x2d2c2b2928262524211f1d171615131210 9 0xa0000000000000000000000000000001d000000000000000000000000000000000002e600000000000000000000 0x8 node1653775 node1687212

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1653773 : run both 45 38 18 0x2d2c2b2928262524211f1d1716151312100f 8 0xa0000000000000000000000000000001c000000000000000000000000000000000002e400000000000000000000 0x0 = true :=
  split 17 0x2d2c2b2928262524211f1d1716151312100f 8 0xa0000000000000000000000000000001c000000000000000000000000000000000002e400000000000000000000 0x0 node1653774 node1711500

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1653772 : run both 45 39 19 0x2d2c2b2928262524211f1d1716151312100f0d 7 0x80000000000000000000000000000001c000000000000000000000000000000000002e000000000000000000000 0x0 = true :=
  split 18 0x2d2c2b2928262524211f1d1716151312100f0d 7 0x80000000000000000000000000000001c000000000000000000000000000000000002e000000000000000000000 0x0 node1653773 node1740348

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1653771 : run both 45 40 19 0x2d2c2b2928262524211f1d1716151312100f0d 6 0x80000000000000000000000000000001c000000000000000000000000000000000002e000000000000000000000 0x1 = true :=
  forced 18 0x2d2c2b2928262524211f1d1716151312100f0d 6 0x80000000000000000000000000000001c000000000000000000000000000000000002e000000000000000000000 0x1 (by decide +kernel) node1653772

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1653770 : run both 45 41 19 0x2d2c2b2928262524211f1d1716151312100f0d 5 0x80000000000000000000000000000001c000000000000000000000000000000000002e000000000000000000000 0x3 = true :=
  forced 18 0x2d2c2b2928262524211f1d1716151312100f0d 5 0x80000000000000000000000000000001c000000000000000000000000000000000002e000000000000000000000 0x3 (by decide +kernel) node1653771

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1653769 : run both 45 42 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 4 0x800000000000000000000000000000018000000000000000000000000000000000002c000000000000000000000 0x0 = true :=
  split 19 0x2d2c2b2928262524211f1d1716151312100f0d0b 4 0x800000000000000000000000000000018000000000000000000000000000000000002c000000000000000000000 0x0 node1653770 node1773980

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1653768 : run both 45 43 21 0x2d2c2b2928262524211f1d1716151312100f0d0b09 3 0x180000000000000000000000000000000000028000000000000000000000 0x0 = true :=
  split 20 0x2d2c2b2928262524211f1d1716151312100f0d0b09 3 0x180000000000000000000000000000000000028000000000000000000000 0x0 node1653769 node2004205

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1653767 : run both 45 44 22 0x2d2c2b2928262524211f1d1716151312100f0d0b0906 2 0x100000000000000000000000000000000000020000000000000000000000 0x0 = true :=
  split 21 0x2d2c2b2928262524211f1d1716151312100f0d0b0906 2 0x100000000000000000000000000000000000020000000000000000000000 0x0 node1653768 node2128179

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1643593 : run both 45 40 21 0x2d2c2b2928262524211f1d1716151312100f0d0b09 6 0x10000000000000000000000000000000100000000000000000000000000000000000030000000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1631587 : run both 45 39 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 7 0x14000000000000000000000000000000100000000000000000000000000000000000031000000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1603429 : run both 45 39 19 0x2d2c2b2928262524211f1d1716151312100f0d 7 0x14000000000000000000000000000000120000000000000000000000000000000000031800000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1603428 : run both 45 40 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 6 0x14000000000000000000000000000000100000000000000000000000000000000000031000000000000000000000 0x0 = true :=
  split 19 0x2d2c2b2928262524211f1d1716151312100f0d0b 6 0x14000000000000000000000000000000100000000000000000000000000000000000031000000000000000000000 0x0 node1603429 node1631587

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1603427 : run both 45 41 21 0x2d2c2b2928262524211f1d1716151312100f0d0b09 5 0x10000000000000000000000000000000100000000000000000000000000000000000030000000000000000000000 0x0 = true :=
  split 20 0x2d2c2b2928262524211f1d1716151312100f0d0b09 5 0x10000000000000000000000000000000100000000000000000000000000000000000030000000000000000000000 0x0 node1603428 node1643593

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1567502 : run both 45 40 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 6 0x10000000000000000000000000000000140000000000000000000000000000000000032000000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1550481 : run both 45 38 19 0x2d2c2b2928262524211f1d1716151312100f0d 8 0x14000000000000000000000000000000140000000000000000000000000000000000033000000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1521505 : run both 45 38 18 0x2d2c2b2928262524211f1d1716151312100f 8 0x16000000000000000000000000000000140000000000000000000000000000000000033400000000000000000000 0x4 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1521504 : run both 45 39 19 0x2d2c2b2928262524211f1d1716151312100f0d 7 0x14000000000000000000000000000000140000000000000000000000000000000000033000000000000000000000 0x0 = true :=
  split 18 0x2d2c2b2928262524211f1d1716151312100f0d 7 0x14000000000000000000000000000000140000000000000000000000000000000000033000000000000000000000 0x0 node1521505 node1550481

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1502756 : run both 45 36 18 0x2d2c2b2928262524211f1d1716151312100f 10 0x14000000000000000000000000000000160000000000000000000000000000000000033800000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1484499 : run both 45 36 17 0x2d2c2b2928262524211f1d171615131210 10 0x15000000000000000000000000000000160000000000000000000000000000000000033900000000000000000000 0x8 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1484498 : run both 45 37 18 0x2d2c2b2928262524211f1d1716151312100f 9 0x14000000000000000000000000000000160000000000000000000000000000000000033800000000000000000000 0x0 = true :=
  split 17 0x2d2c2b2928262524211f1d1716151312100f 9 0x14000000000000000000000000000000160000000000000000000000000000000000033800000000000000000000 0x0 node1484499 node1502756

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1470801 : run both 45 36 17 0x2d2c2b2928262524211f1d171615131210 10 0x14000000000000000000000000000000170000000000000000000000000000000000033a00000000000000000000 0x5 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1447335 : run both 45 36 16 0x2d2c2b2928262524211f1d1716151312 10 0x15000000000000000000000000000000170000000000000000000000000000000000033b00000000000000000000 0xd = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1447334 : run both 45 37 17 0x2d2c2b2928262524211f1d171615131210 9 0x14000000000000000000000000000000170000000000000000000000000000000000033a00000000000000000000 0xa = true :=
  split 16 0x2d2c2b2928262524211f1d171615131210 9 0x14000000000000000000000000000000170000000000000000000000000000000000033a00000000000000000000 0xa node1447335 node1470801

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1447333 : run both 45 38 18 0x2d2c2b2928262524211f1d1716151312100f 8 0x14000000000000000000000000000000160000000000000000000000000000000000033800000000000000000000 0x0 = true :=
  split 17 0x2d2c2b2928262524211f1d1716151312100f 8 0x14000000000000000000000000000000160000000000000000000000000000000000033800000000000000000000 0x0 node1447334 node1484498

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1447332 : run both 45 39 18 0x2d2c2b2928262524211f1d1716151312100f 7 0x14000000000000000000000000000000160000000000000000000000000000000000033800000000000000000000 0x1 = true :=
  forced 17 0x2d2c2b2928262524211f1d1716151312100f 7 0x14000000000000000000000000000000160000000000000000000000000000000000033800000000000000000000 0x1 (by decide +kernel) node1447333

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1447331 : run both 45 40 19 0x2d2c2b2928262524211f1d1716151312100f0d 6 0x14000000000000000000000000000000140000000000000000000000000000000000033000000000000000000000 0x0 = true :=
  split 18 0x2d2c2b2928262524211f1d1716151312100f0d 6 0x14000000000000000000000000000000140000000000000000000000000000000000033000000000000000000000 0x0 node1447332 node1521504

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1447330 : run both 45 41 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 5 0x10000000000000000000000000000000140000000000000000000000000000000000032000000000000000000000 0x0 = true :=
  split 19 0x2d2c2b2928262524211f1d1716151312100f0d0b 5 0x10000000000000000000000000000000140000000000000000000000000000000000032000000000000000000000 0x0 node1447331 node1567502

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1447329 : run both 45 42 21 0x2d2c2b2928262524211f1d1716151312100f0d0b09 4 0x10000000000000000000000000000000100000000000000000000000000000000000030000000000000000000000 0x0 = true :=
  split 20 0x2d2c2b2928262524211f1d1716151312100f0d0b09 4 0x10000000000000000000000000000000100000000000000000000000000000000000030000000000000000000000 0x0 node1447330 node1603427

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1423623 : run both 45 39 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 7 0x18000000000000000000000000000000100000000000000000000000000000000000034000000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1414183 : run both 45 38 19 0x2d2c2b2928262524211f1d1716151312100f0d 8 0x18000000000000000000000000000000120000000000000000000000000000000000034800000000000000000000 0x2 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1386938 : run both 45 38 18 0x2d2c2b2928262524211f1d1716151312100f 8 0x1a000000000000000000000000000000120000000000000000000000000000000000034c00000000000000000000 0x2 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1386937 : run both 45 39 19 0x2d2c2b2928262524211f1d1716151312100f0d 7 0x18000000000000000000000000000000120000000000000000000000000000000000034800000000000000000000 0x4 = true :=
  split 18 0x2d2c2b2928262524211f1d1716151312100f0d 7 0x18000000000000000000000000000000120000000000000000000000000000000000034800000000000000000000 0x4 node1386938 node1414183

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1386936 : run both 45 40 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 6 0x18000000000000000000000000000000100000000000000000000000000000000000034000000000000000000000 0x0 = true :=
  split 19 0x2d2c2b2928262524211f1d1716151312100f0d0b 6 0x18000000000000000000000000000000100000000000000000000000000000000000034000000000000000000000 0x0 node1386937 node1423623

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1375452 : run both 45 37 19 0x2d2c2b2928262524211f1d1716151312100f0d 9 0x1c000000000000000000000000000000100000000000000000000000000000000000035000000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1347485 : run both 45 37 18 0x2d2c2b2928262524211f1d1716151312100f 9 0x1c000000000000000000000000000000110000000000000000000000000000000000035200000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1347484 : run both 45 38 19 0x2d2c2b2928262524211f1d1716151312100f0d 8 0x1c000000000000000000000000000000100000000000000000000000000000000000035000000000000000000000 0x0 = true :=
  split 18 0x2d2c2b2928262524211f1d1716151312100f0d 8 0x1c000000000000000000000000000000100000000000000000000000000000000000035000000000000000000000 0x0 node1347485 node1375452

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1347483 : run both 45 39 19 0x2d2c2b2928262524211f1d1716151312100f0d 7 0x1c000000000000000000000000000000100000000000000000000000000000000000035000000000000000000000 0x1 = true :=
  forced 18 0x2d2c2b2928262524211f1d1716151312100f0d 7 0x1c000000000000000000000000000000100000000000000000000000000000000000035000000000000000000000 0x1 (by decide +kernel) node1347484

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1328260 : run both 45 37 18 0x2d2c2b2928262524211f1d1716151312100f 9 0x1c000000000000000000000000000000120000000000000000000000000000000000035800000000000000000000 0x1 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1309898 : run both 45 34 17 0x2d2c2b2928262524211f1d171615131210 12 0x1c000000000000000000000000000000130000000000000000000000000000000000035a00000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1299977 : run both 45 34 16 0x2d2c2b2928262524211f1d1716151312 12 0x1c800000000000000000000000000000130000000000000000000000000000000000035a40000000000000000000 0x14 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1299976 : run both 45 35 17 0x2d2c2b2928262524211f1d171615131210 11 0x1c000000000000000000000000000000130000000000000000000000000000000000035a00000000000000000000 0x0 = true :=
  split 16 0x2d2c2b2928262524211f1d171615131210 11 0x1c000000000000000000000000000000130000000000000000000000000000000000035a00000000000000000000 0x0 node1299977 node1309898

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1285798 : run both 45 34 16 0x2d2c2b2928262524211f1d1716151312 12 0x1c000000000000000000000000000000138000000000000000000000000000000000035a80000000000000000000 0x9 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1279461 : run both 45 34 15 0x2d2c2b2928262524211f1d17161513 12 0x1c800000000000000000000000000000138000000000000000000000000000000000035ac0000000000000000000 0x1d = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1279460 : run both 45 35 16 0x2d2c2b2928262524211f1d1716151312 11 0x1c000000000000000000000000000000138000000000000000000000000000000000035a80000000000000000000 0x12 = true :=
  split 15 0x2d2c2b2928262524211f1d1716151312 11 0x1c000000000000000000000000000000138000000000000000000000000000000000035a80000000000000000000 0x12 node1279461 node1285798

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1279459 : run both 45 36 17 0x2d2c2b2928262524211f1d171615131210 10 0x1c000000000000000000000000000000130000000000000000000000000000000000035a00000000000000000000 0x0 = true :=
  split 16 0x2d2c2b2928262524211f1d171615131210 10 0x1c000000000000000000000000000000130000000000000000000000000000000000035a00000000000000000000 0x0 node1279460 node1299976

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1279458 : run both 45 37 17 0x2d2c2b2928262524211f1d171615131210 9 0x1c000000000000000000000000000000130000000000000000000000000000000000035a00000000000000000000 0x1 = true :=
  forced 16 0x2d2c2b2928262524211f1d171615131210 9 0x1c000000000000000000000000000000130000000000000000000000000000000000035a00000000000000000000 0x1 (by decide +kernel) node1279459

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1279457 : run both 45 38 18 0x2d2c2b2928262524211f1d1716151312100f 8 0x1c000000000000000000000000000000120000000000000000000000000000000000035800000000000000000000 0x2 = true :=
  split 17 0x2d2c2b2928262524211f1d1716151312100f 8 0x1c000000000000000000000000000000120000000000000000000000000000000000035800000000000000000000 0x2 node1279458 node1328260

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1279456 : run both 45 39 18 0x2d2c2b2928262524211f1d1716151312100f 7 0x1c000000000000000000000000000000120000000000000000000000000000000000035800000000000000000000 0x5 = true :=
  forced 17 0x2d2c2b2928262524211f1d1716151312100f 7 0x1c000000000000000000000000000000120000000000000000000000000000000000035800000000000000000000 0x5 (by decide +kernel) node1279457

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1279455 : run both 45 40 19 0x2d2c2b2928262524211f1d1716151312100f0d 6 0x1c000000000000000000000000000000100000000000000000000000000000000000035000000000000000000000 0x2 = true :=
  split 18 0x2d2c2b2928262524211f1d1716151312100f0d 6 0x1c000000000000000000000000000000100000000000000000000000000000000000035000000000000000000000 0x2 node1279456 node1347483

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1279454 : run both 45 41 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 5 0x18000000000000000000000000000000100000000000000000000000000000000000034000000000000000000000 0x0 = true :=
  split 19 0x2d2c2b2928262524211f1d1716151312100f0d0b 5 0x18000000000000000000000000000000100000000000000000000000000000000000034000000000000000000000 0x0 node1279455 node1386936

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1242598 : run both 45 38 19 0x2d2c2b2928262524211f1d1716151312100f0d 8 0x18000000000000000000000000000000140000000000000000000000000000000000036000000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1220656 : run both 45 37 18 0x2d2c2b2928262524211f1d1716151312100f 9 0x1a000000000000000000000000000000140000000000000000000000000000000000036400000000000000000000 0x2 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1215147 : run both 45 36 17 0x2d2c2b2928262524211f1d171615131210 10 0x1a000000000000000000000000000000150000000000000000000000000000000000036600000000000000000000 0x5 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1203842 : run both 45 34 16 0x2d2c2b2928262524211f1d1716151312 12 0x1b000000000000000000000000000000150000000000000000000000000000000000036700000000000000000000 0x1 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1185711 : run both 45 34 15 0x2d2c2b2928262524211f1d17161513 12 0x1b800000000000000000000000000000150000000000000000000000000000000000036740000000000000000000 0xb = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1185710 : run both 45 35 16 0x2d2c2b2928262524211f1d1716151312 11 0x1b000000000000000000000000000000150000000000000000000000000000000000036700000000000000000000 0x2 = true :=
  split 15 0x2d2c2b2928262524211f1d1716151312 11 0x1b000000000000000000000000000000150000000000000000000000000000000000036700000000000000000000 0x2 node1185711 node1203842

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1185709 : run both 45 36 16 0x2d2c2b2928262524211f1d1716151312 10 0x1b000000000000000000000000000000150000000000000000000000000000000000036700000000000000000000 0x5 = true :=
  forced 15 0x2d2c2b2928262524211f1d1716151312 10 0x1b000000000000000000000000000000150000000000000000000000000000000000036700000000000000000000 0x5 (by decide +kernel) node1185710

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1185708 : run both 45 37 17 0x2d2c2b2928262524211f1d171615131210 9 0x1a000000000000000000000000000000150000000000000000000000000000000000036600000000000000000000 0xa = true :=
  split 16 0x2d2c2b2928262524211f1d171615131210 9 0x1a000000000000000000000000000000150000000000000000000000000000000000036600000000000000000000 0xa node1185709 node1215147

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1185707 : run both 45 38 18 0x2d2c2b2928262524211f1d1716151312100f 8 0x1a000000000000000000000000000000140000000000000000000000000000000000036400000000000000000000 0x4 = true :=
  split 17 0x2d2c2b2928262524211f1d1716151312100f 8 0x1a000000000000000000000000000000140000000000000000000000000000000000036400000000000000000000 0x4 node1185708 node1220656

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1185706 : run both 45 39 19 0x2d2c2b2928262524211f1d1716151312100f0d 7 0x18000000000000000000000000000000140000000000000000000000000000000000036000000000000000000000 0x0 = true :=
  split 18 0x2d2c2b2928262524211f1d1716151312100f0d 7 0x18000000000000000000000000000000140000000000000000000000000000000000036000000000000000000000 0x0 node1185707 node1242598

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1173836 : run both 45 35 18 0x2d2c2b2928262524211f1d1716151312100f 11 0x18000000000000000000000000000000160000000000000000000000000000000000036800000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1160746 : run both 45 34 17 0x2d2c2b2928262524211f1d171615131210 12 0x18000000000000000000000000000000168000000000000000000000000000000000036880000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1142146 : run both 45 34 16 0x2d2c2b2928262524211f1d1716151312 12 0x188000000000000000000000000000001680000000000000000000000000000000000368c0000000000000000000 0x10 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1142145 : run both 45 35 17 0x2d2c2b2928262524211f1d171615131210 11 0x18000000000000000000000000000000168000000000000000000000000000000000036880000000000000000000 0x0 = true :=
  split 16 0x2d2c2b2928262524211f1d171615131210 11 0x18000000000000000000000000000000168000000000000000000000000000000000036880000000000000000000 0x0 node1142146 node1160746

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1142144 : run both 45 36 18 0x2d2c2b2928262524211f1d1716151312100f 10 0x18000000000000000000000000000000160000000000000000000000000000000000036800000000000000000000 0x0 = true :=
  split 17 0x2d2c2b2928262524211f1d1716151312100f 10 0x18000000000000000000000000000000160000000000000000000000000000000000036800000000000000000000 0x0 node1142145 node1173836

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1142143 : run both 45 37 18 0x2d2c2b2928262524211f1d1716151312100f 9 0x18000000000000000000000000000000160000000000000000000000000000000000036800000000000000000000 0x1 = true :=
  forced 17 0x2d2c2b2928262524211f1d1716151312100f 9 0x18000000000000000000000000000000160000000000000000000000000000000000036800000000000000000000 0x1 (by decide +kernel) node1142144

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1127038 : run both 45 37 17 0x2d2c2b2928262524211f1d171615131210 9 0x18000000000000000000000000000000170000000000000000000000000000000000036a00000000000000000000 0xb = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1127037 : run both 45 38 18 0x2d2c2b2928262524211f1d1716151312100f 8 0x18000000000000000000000000000000160000000000000000000000000000000000036800000000000000000000 0x2 = true :=
  split 17 0x2d2c2b2928262524211f1d1716151312100f 8 0x18000000000000000000000000000000160000000000000000000000000000000000036800000000000000000000 0x2 node1127038 node1142143

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1100634 : run both 45 37 17 0x2d2c2b2928262524211f1d171615131210 9 0x1a000000000000000000000000000000160000000000000000000000000000000000036c00000000000000000000 0x3 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1066715 : run both 45 34 16 0x2d2c2b2928262524211f1d1716151312 12 0x1a000000000000000000000000000000170000000000000000000000000000000000036e00000000000000000000 0x1 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1047954 : run both 45 34 15 0x2d2c2b2928262524211f1d17161513 12 0x1a800000000000000000000000000000170000000000000000000000000000000000036e40000000000000000000 0x19 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1047953 : run both 45 35 16 0x2d2c2b2928262524211f1d1716151312 11 0x1a000000000000000000000000000000170000000000000000000000000000000000036e00000000000000000000 0x2 = true :=
  split 15 0x2d2c2b2928262524211f1d1716151312 11 0x1a000000000000000000000000000000170000000000000000000000000000000000036e00000000000000000000 0x2 node1047954 node1066715

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1047952 : run both 45 36 16 0x2d2c2b2928262524211f1d1716151312 10 0x1a000000000000000000000000000000170000000000000000000000000000000000036e00000000000000000000 0x5 = true :=
  forced 15 0x2d2c2b2928262524211f1d1716151312 10 0x1a000000000000000000000000000000170000000000000000000000000000000000036e00000000000000000000 0x5 (by decide +kernel) node1047953

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1047951 : run both 45 37 16 0x2d2c2b2928262524211f1d1716151312 9 0x1a000000000000000000000000000000170000000000000000000000000000000000036e00000000000000000000 0xb = true :=
  forced 15 0x2d2c2b2928262524211f1d1716151312 9 0x1a000000000000000000000000000000170000000000000000000000000000000000036e00000000000000000000 0xb (by decide +kernel) node1047952

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1047950 : run both 45 38 17 0x2d2c2b2928262524211f1d171615131210 8 0x1a000000000000000000000000000000160000000000000000000000000000000000036c00000000000000000000 0x6 = true :=
  split 16 0x2d2c2b2928262524211f1d171615131210 8 0x1a000000000000000000000000000000160000000000000000000000000000000000036c00000000000000000000 0x6 node1047951 node1100634

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1047949 : run both 45 39 18 0x2d2c2b2928262524211f1d1716151312100f 7 0x18000000000000000000000000000000160000000000000000000000000000000000036800000000000000000000 0x4 = true :=
  split 17 0x2d2c2b2928262524211f1d1716151312100f 7 0x18000000000000000000000000000000160000000000000000000000000000000000036800000000000000000000 0x4 node1047950 node1127037

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1047948 : run both 45 40 19 0x2d2c2b2928262524211f1d1716151312100f0d 6 0x18000000000000000000000000000000140000000000000000000000000000000000036000000000000000000000 0x0 = true :=
  split 18 0x2d2c2b2928262524211f1d1716151312100f0d 6 0x18000000000000000000000000000000140000000000000000000000000000000000036000000000000000000000 0x0 node1047949 node1185706

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1020810 : run both 45 35 18 0x2d2c2b2928262524211f1d1716151312100f 11 0x1c000000000000000000000000000000140000000000000000000000000000000000037000000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1002523 : run both 45 35 17 0x2d2c2b2928262524211f1d171615131210 11 0x1c000000000000000000000000000000148000000000000000000000000000000000037080000000000000000000 0x10 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1002522 : run both 45 36 18 0x2d2c2b2928262524211f1d1716151312100f 10 0x1c000000000000000000000000000000140000000000000000000000000000000000037000000000000000000000 0x0 = true :=
  split 17 0x2d2c2b2928262524211f1d1716151312100f 10 0x1c000000000000000000000000000000140000000000000000000000000000000000037000000000000000000000 0x0 node1002523 node1020810

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node995907 : run both 45 34 17 0x2d2c2b2928262524211f1d171615131210 12 0x1d000000000000000000000000000000140000000000000000000000000000000000037100000000000000000000 0x2 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node987325 : run both 45 33 16 0x2d2c2b2928262524211f1d1716151312 13 0x1d800000000000000000000000000000140000000000000000000000000000000000037140000000000000000000 0x1 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node970093 : run both 45 33 15 0x2d2c2b2928262524211f1d17161513 13 0x1d800000000000000000000000000000144000000000000000000000000000000000037160000000000000000000 0x1 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node970092 : run both 45 34 16 0x2d2c2b2928262524211f1d1716151312 12 0x1d800000000000000000000000000000140000000000000000000000000000000000037140000000000000000000 0x2 = true :=
  split 15 0x2d2c2b2928262524211f1d1716151312 12 0x1d800000000000000000000000000000140000000000000000000000000000000000037140000000000000000000 0x2 node970093 node987325

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node970091 : run both 45 35 17 0x2d2c2b2928262524211f1d171615131210 11 0x1d000000000000000000000000000000140000000000000000000000000000000000037100000000000000000000 0x4 = true :=
  split 16 0x2d2c2b2928262524211f1d171615131210 11 0x1d000000000000000000000000000000140000000000000000000000000000000000037100000000000000000000 0x4 node970092 node995907

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node952540 : run both 45 35 16 0x2d2c2b2928262524211f1d1716151312 11 0x1d000000000000000000000000000000148000000000000000000000000000000000037180000000000000000000 0x14 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node952539 : run both 45 36 17 0x2d2c2b2928262524211f1d171615131210 10 0x1d000000000000000000000000000000140000000000000000000000000000000000037100000000000000000000 0x8 = true :=
  split 16 0x2d2c2b2928262524211f1d171615131210 10 0x1d000000000000000000000000000000140000000000000000000000000000000000037100000000000000000000 0x8 node952540 node970091

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node952538 : run both 45 37 18 0x2d2c2b2928262524211f1d1716151312100f 9 0x1c000000000000000000000000000000140000000000000000000000000000000000037000000000000000000000 0x0 = true :=
  split 17 0x2d2c2b2928262524211f1d1716151312100f 9 0x1c000000000000000000000000000000140000000000000000000000000000000000037000000000000000000000 0x0 node952539 node1002522

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node918630 : run both 45 36 17 0x2d2c2b2928262524211f1d171615131210 10 0x1c000000000000000000000000000000150000000000000000000000000000000000037200000000000000000000 0x4 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node889185 : run both 45 35 16 0x2d2c2b2928262524211f1d1716151312 11 0x1d000000000000000000000000000000150000000000000000000000000000000000037300000000000000000000 0x6 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node875910 : run both 45 31 15 0x2d2c2b2928262524211f1d17161513 15 0x1d000000000000000000000000000000158000000000000000000000000000000000037380000000000000000000 0x1 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node864835 : run both 45 31 14 0x2d2c2b2928262524211f1d171615 15 0x1d00000000000000000000000000000015a000000000000000000000000000000000037388000000000000000000 0x11 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node864834 : run both 45 32 15 0x2d2c2b2928262524211f1d17161513 14 0x1d000000000000000000000000000000158000000000000000000000000000000000037380000000000000000000 0x2 = true :=
  split 14 0x2d2c2b2928262524211f1d17161513 14 0x1d000000000000000000000000000000158000000000000000000000000000000000037380000000000000000000 0x2 node864835 node875910

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node864833 : run both 45 33 15 0x2d2c2b2928262524211f1d17161513 13 0x1d000000000000000000000000000000158000000000000000000000000000000000037380000000000000000000 0x5 = true :=
  forced 14 0x2d2c2b2928262524211f1d17161513 13 0x1d000000000000000000000000000000158000000000000000000000000000000000037380000000000000000000 0x5 (by decide +kernel) node864834

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node864832 : run both 45 34 15 0x2d2c2b2928262524211f1d17161513 12 0x1d000000000000000000000000000000158000000000000000000000000000000000037380000000000000000000 0xb = true :=
  forced 14 0x2d2c2b2928262524211f1d17161513 12 0x1d000000000000000000000000000000158000000000000000000000000000000000037380000000000000000000 0xb (by decide +kernel) node864833

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node864831 : run both 45 35 15 0x2d2c2b2928262524211f1d17161513 11 0x1d000000000000000000000000000000158000000000000000000000000000000000037380000000000000000000 0x17 = true :=
  forced 14 0x2d2c2b2928262524211f1d17161513 11 0x1d000000000000000000000000000000158000000000000000000000000000000000037380000000000000000000 0x17 (by decide +kernel) node864832

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node864830 : run both 45 36 16 0x2d2c2b2928262524211f1d1716151312 10 0x1d000000000000000000000000000000150000000000000000000000000000000000037300000000000000000000 0xc = true :=
  split 15 0x2d2c2b2928262524211f1d1716151312 10 0x1d000000000000000000000000000000150000000000000000000000000000000000037300000000000000000000 0xc node864831 node889185

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node864829 : run both 45 37 17 0x2d2c2b2928262524211f1d171615131210 9 0x1c000000000000000000000000000000150000000000000000000000000000000000037200000000000000000000 0x8 = true :=
  split 16 0x2d2c2b2928262524211f1d171615131210 9 0x1c000000000000000000000000000000150000000000000000000000000000000000037200000000000000000000 0x8 node864830 node918630

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node864828 : run both 45 38 18 0x2d2c2b2928262524211f1d1716151312100f 8 0x1c000000000000000000000000000000140000000000000000000000000000000000037000000000000000000000 0x0 = true :=
  split 17 0x2d2c2b2928262524211f1d1716151312100f 8 0x1c000000000000000000000000000000140000000000000000000000000000000000037000000000000000000000 0x0 node864829 node952538

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node864827 : run both 45 39 18 0x2d2c2b2928262524211f1d1716151312100f 7 0x1c000000000000000000000000000000140000000000000000000000000000000000037000000000000000000000 0x1 = true :=
  forced 17 0x2d2c2b2928262524211f1d1716151312100f 7 0x1c000000000000000000000000000000140000000000000000000000000000000000037000000000000000000000 0x1 (by decide +kernel) node864828

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node864826 : run both 45 40 18 0x2d2c2b2928262524211f1d1716151312100f 6 0x1c000000000000000000000000000000140000000000000000000000000000000000037000000000000000000000 0x3 = true :=
  forced 17 0x2d2c2b2928262524211f1d1716151312100f 6 0x1c000000000000000000000000000000140000000000000000000000000000000000037000000000000000000000 0x3 (by decide +kernel) node864827

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node864825 : run both 45 41 19 0x2d2c2b2928262524211f1d1716151312100f0d 5 0x18000000000000000000000000000000140000000000000000000000000000000000036000000000000000000000 0x0 = true :=
  split 18 0x2d2c2b2928262524211f1d1716151312100f0d 5 0x18000000000000000000000000000000140000000000000000000000000000000000036000000000000000000000 0x0 node864826 node1047948

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node864824 : run both 45 42 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 4 0x18000000000000000000000000000000100000000000000000000000000000000000034000000000000000000000 0x0 = true :=
  split 19 0x2d2c2b2928262524211f1d1716151312100f0d0b 4 0x18000000000000000000000000000000100000000000000000000000000000000000034000000000000000000000 0x0 node864825 node1279454

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node864823 : run both 45 43 21 0x2d2c2b2928262524211f1d1716151312100f0d0b09 3 0x10000000000000000000000000000000100000000000000000000000000000000000030000000000000000000000 0x0 = true :=
  split 20 0x2d2c2b2928262524211f1d1716151312100f0d0b09 3 0x10000000000000000000000000000000100000000000000000000000000000000000030000000000000000000000 0x0 node864824 node1447329

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node844105 : run both 45 39 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 7 0x10000000000000000000000000000000180000000000000000000000000000000000038000000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node814704 : run both 45 38 19 0x2d2c2b2928262524211f1d1716151312100f0d 8 0x100000000000000000000000000000001a0000000000000000000000000000000000038800000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node808886 : run both 45 36 18 0x2d2c2b2928262524211f1d1716151312100f 10 0x120000000000000000000000000000001a0000000000000000000000000000000000038c00000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node784765 : run both 45 36 17 0x2d2c2b2928262524211f1d171615131210 10 0x130000000000000000000000000000001a0000000000000000000000000000000000038d00000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node784764 : run both 45 37 18 0x2d2c2b2928262524211f1d1716151312100f 9 0x120000000000000000000000000000001a0000000000000000000000000000000000038c00000000000000000000 0x0 = true :=
  split 17 0x2d2c2b2928262524211f1d1716151312100f 9 0x120000000000000000000000000000001a0000000000000000000000000000000000038c00000000000000000000 0x0 node784765 node808886

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node780214 : run both 45 35 17 0x2d2c2b2928262524211f1d171615131210 11 0x120000000000000000000000000000001b0000000000000000000000000000000000038e00000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node760702 : run both 45 35 16 0x2d2c2b2928262524211f1d1716151312 11 0x120000000000000000000000000000001b8000000000000000000000000000000000038e80000000000000000000 0xa = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node760701 : run both 45 36 17 0x2d2c2b2928262524211f1d171615131210 10 0x120000000000000000000000000000001b0000000000000000000000000000000000038e00000000000000000000 0x0 = true :=
  split 16 0x2d2c2b2928262524211f1d171615131210 10 0x120000000000000000000000000000001b0000000000000000000000000000000000038e00000000000000000000 0x0 node760702 node780214

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node760700 : run both 45 37 17 0x2d2c2b2928262524211f1d171615131210 9 0x120000000000000000000000000000001b0000000000000000000000000000000000038e00000000000000000000 0x1 = true :=
  forced 16 0x2d2c2b2928262524211f1d171615131210 9 0x120000000000000000000000000000001b0000000000000000000000000000000000038e00000000000000000000 0x1 (by decide +kernel) node760701

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node760699 : run both 45 38 18 0x2d2c2b2928262524211f1d1716151312100f 8 0x120000000000000000000000000000001a0000000000000000000000000000000000038c00000000000000000000 0x0 = true :=
  split 17 0x2d2c2b2928262524211f1d1716151312100f 8 0x120000000000000000000000000000001a0000000000000000000000000000000000038c00000000000000000000 0x0 node760700 node784764

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node760698 : run both 45 39 19 0x2d2c2b2928262524211f1d1716151312100f0d 7 0x100000000000000000000000000000001a0000000000000000000000000000000000038800000000000000000000 0x0 = true :=
  split 18 0x2d2c2b2928262524211f1d1716151312100f0d 7 0x100000000000000000000000000000001a0000000000000000000000000000000000038800000000000000000000 0x0 node760699 node814704

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node760697 : run both 45 40 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 6 0x10000000000000000000000000000000180000000000000000000000000000000000038000000000000000000000 0x0 = true :=
  split 19 0x2d2c2b2928262524211f1d1716151312100f0d0b 6 0x10000000000000000000000000000000180000000000000000000000000000000000038000000000000000000000 0x0 node760698 node844105

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node735907 : run both 45 38 19 0x2d2c2b2928262524211f1d1716151312100f0d 8 0x14000000000000000000000000000000180000000000000000000000000000000000039000000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node714680 : run both 45 37 18 0x2d2c2b2928262524211f1d1716151312100f 9 0x16000000000000000000000000000000180000000000000000000000000000000000039400000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node691683 : run both 45 37 17 0x2d2c2b2928262524211f1d171615131210 9 0x16000000000000000000000000000000190000000000000000000000000000000000039600000000000000000000 0x4 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node691682 : run both 45 38 18 0x2d2c2b2928262524211f1d1716151312100f 8 0x16000000000000000000000000000000180000000000000000000000000000000000039400000000000000000000 0x0 = true :=
  split 17 0x2d2c2b2928262524211f1d1716151312100f 8 0x16000000000000000000000000000000180000000000000000000000000000000000039400000000000000000000 0x0 node691683 node714680

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node691681 : run both 45 39 19 0x2d2c2b2928262524211f1d1716151312100f0d 7 0x14000000000000000000000000000000180000000000000000000000000000000000039000000000000000000000 0x0 = true :=
  split 18 0x2d2c2b2928262524211f1d1716151312100f0d 7 0x14000000000000000000000000000000180000000000000000000000000000000000039000000000000000000000 0x0 node691682 node735907

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node656514 : run both 45 37 18 0x2d2c2b2928262524211f1d1716151312100f 9 0x140000000000000000000000000000001a0000000000000000000000000000000000039800000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node632757 : run both 45 36 17 0x2d2c2b2928262524211f1d171615131210 10 0x140000000000000000000000000000001b0000000000000000000000000000000000039a00000000000000000000 0x2 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node619801 : run both 45 33 16 0x2d2c2b2928262524211f1d1716151312 13 0x150000000000000000000000000000001b0000000000000000000000000000000000039b00000000000000000000 0x1 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node609365 : run both 45 33 15 0x2d2c2b2928262524211f1d17161513 13 0x150000000000000000000000000000001b4000000000000000000000000000000000039b20000000000000000000 0x25 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node609364 : run both 45 34 16 0x2d2c2b2928262524211f1d1716151312 12 0x150000000000000000000000000000001b0000000000000000000000000000000000039b00000000000000000000 0x2 = true :=
  split 15 0x2d2c2b2928262524211f1d1716151312 12 0x150000000000000000000000000000001b0000000000000000000000000000000000039b00000000000000000000 0x2 node609365 node619801

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node609363 : run both 45 35 16 0x2d2c2b2928262524211f1d1716151312 11 0x150000000000000000000000000000001b0000000000000000000000000000000000039b00000000000000000000 0x5 = true :=
  forced 15 0x2d2c2b2928262524211f1d1716151312 11 0x150000000000000000000000000000001b0000000000000000000000000000000000039b00000000000000000000 0x5 (by decide +kernel) node609364

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node595960 : run both 45 35 15 0x2d2c2b2928262524211f1d17161513 11 0x150000000000000000000000000000001b8000000000000000000000000000000000039b80000000000000000000 0x1f = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node595959 : run both 45 36 16 0x2d2c2b2928262524211f1d1716151312 10 0x150000000000000000000000000000001b0000000000000000000000000000000000039b00000000000000000000 0xa = true :=
  split 15 0x2d2c2b2928262524211f1d1716151312 10 0x150000000000000000000000000000001b0000000000000000000000000000000000039b00000000000000000000 0xa node595960 node609363

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node595958 : run both 45 37 17 0x2d2c2b2928262524211f1d171615131210 9 0x140000000000000000000000000000001b0000000000000000000000000000000000039a00000000000000000000 0x4 = true :=
  split 16 0x2d2c2b2928262524211f1d171615131210 9 0x140000000000000000000000000000001b0000000000000000000000000000000000039a00000000000000000000 0x4 node595959 node632757

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node595957 : run both 45 38 18 0x2d2c2b2928262524211f1d1716151312100f 8 0x140000000000000000000000000000001a0000000000000000000000000000000000039800000000000000000000 0x0 = true :=
  split 17 0x2d2c2b2928262524211f1d1716151312100f 8 0x140000000000000000000000000000001a0000000000000000000000000000000000039800000000000000000000 0x0 node595958 node656514

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node569285 : run both 45 35 17 0x2d2c2b2928262524211f1d171615131210 11 0x160000000000000000000000000000001a0000000000000000000000000000000000039c00000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node552590 : run both 45 35 16 0x2d2c2b2928262524211f1d1716151312 11 0x160000000000000000000000000000001a8000000000000000000000000000000000039c80000000000000000000 0x18 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node552589 : run both 45 36 17 0x2d2c2b2928262524211f1d171615131210 10 0x160000000000000000000000000000001a0000000000000000000000000000000000039c00000000000000000000 0x0 = true :=
  split 16 0x2d2c2b2928262524211f1d171615131210 10 0x160000000000000000000000000000001a0000000000000000000000000000000000039c00000000000000000000 0x0 node552590 node569285

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node521015 : run both 45 33 16 0x2d2c2b2928262524211f1d1716151312 13 0x170000000000000000000000000000001a0000000000000000000000000000000000039d00000000000000000000 0x1 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node516821 : run both 45 33 15 0x2d2c2b2928262524211f1d17161513 13 0x170000000000000000000000000000001a4000000000000000000000000000000000039d20000000000000000000 0x35 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node516820 : run both 45 34 16 0x2d2c2b2928262524211f1d1716151312 12 0x170000000000000000000000000000001a0000000000000000000000000000000000039d00000000000000000000 0x2 = true :=
  split 15 0x2d2c2b2928262524211f1d1716151312 12 0x170000000000000000000000000000001a0000000000000000000000000000000000039d00000000000000000000 0x2 node516821 node521015

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node516819 : run both 45 35 16 0x2d2c2b2928262524211f1d1716151312 11 0x170000000000000000000000000000001a0000000000000000000000000000000000039d00000000000000000000 0x5 = true :=
  forced 15 0x2d2c2b2928262524211f1d1716151312 11 0x170000000000000000000000000000001a0000000000000000000000000000000000039d00000000000000000000 0x5 (by decide +kernel) node516820

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node509365 : run both 45 29 15 0x2d2c2b2928262524211f1d17161513 17 0x170000000000000000000000000000001a8000000000000000000000000000000000039d80000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node495489 : run both 45 29 14 0x2d2c2b2928262524211f1d171615 17 0x170000000000000000000000000000001a9000000000000000000000000000000000039d82000000000000000000 0x40 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node495488 : run both 45 30 15 0x2d2c2b2928262524211f1d17161513 16 0x170000000000000000000000000000001a8000000000000000000000000000000000039d80000000000000000000 0x0 = true :=
  split 14 0x2d2c2b2928262524211f1d17161513 16 0x170000000000000000000000000000001a8000000000000000000000000000000000039d80000000000000000000 0x0 node495489 node509365

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node495487 : run both 45 31 15 0x2d2c2b2928262524211f1d17161513 15 0x170000000000000000000000000000001a8000000000000000000000000000000000039d80000000000000000000 0x1 = true :=
  forced 14 0x2d2c2b2928262524211f1d17161513 15 0x170000000000000000000000000000001a8000000000000000000000000000000000039d80000000000000000000 0x1 (by decide +kernel) node495488

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node495486 : run both 45 32 15 0x2d2c2b2928262524211f1d17161513 14 0x170000000000000000000000000000001a8000000000000000000000000000000000039d80000000000000000000 0x3 = true :=
  forced 14 0x2d2c2b2928262524211f1d17161513 14 0x170000000000000000000000000000001a8000000000000000000000000000000000039d80000000000000000000 0x3 (by decide +kernel) node495487

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node495485 : run both 45 33 15 0x2d2c2b2928262524211f1d17161513 13 0x170000000000000000000000000000001a8000000000000000000000000000000000039d80000000000000000000 0x7 = true :=
  forced 14 0x2d2c2b2928262524211f1d17161513 13 0x170000000000000000000000000000001a8000000000000000000000000000000000039d80000000000000000000 0x7 (by decide +kernel) node495486

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node488176 : run both 45 29 14 0x2d2c2b2928262524211f1d171615 17 0x170000000000000000000000000000001ac000000000000000000000000000000000039da0000000000000000000 0x3 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node483756 : run both 45 26 13 0x2d2c2b2928262524211f1d1716 20 0x170000000000000000000000000000001ad000000000000000000000000000000000039da2000000000000000000 0x8 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node480174 : run both 45 26 12 0x2d2c2b2928262524211f1d17 20 0x170800000000000000000000000000001ad000000000000000000000000000000000039da2400000000000000000 0x148 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node480173 : run both 45 27 13 0x2d2c2b2928262524211f1d1716 19 0x170000000000000000000000000000001ad000000000000000000000000000000000039da2000000000000000000 0x10 = true :=
  split 12 0x2d2c2b2928262524211f1d1716 19 0x170000000000000000000000000000001ad000000000000000000000000000000000039da2000000000000000000 0x10 node480174 node483756

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node480172 : run both 45 28 13 0x2d2c2b2928262524211f1d1716 18 0x170000000000000000000000000000001ad000000000000000000000000000000000039da2000000000000000000 0x21 = true :=
  forced 12 0x2d2c2b2928262524211f1d1716 18 0x170000000000000000000000000000001ad000000000000000000000000000000000039da2000000000000000000 0x21 (by decide +kernel) node480173

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node480171 : run both 45 29 13 0x2d2c2b2928262524211f1d1716 17 0x170000000000000000000000000000001ad000000000000000000000000000000000039da2000000000000000000 0x43 = true :=
  forced 12 0x2d2c2b2928262524211f1d1716 17 0x170000000000000000000000000000001ad000000000000000000000000000000000039da2000000000000000000 0x43 (by decide +kernel) node480172

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node480170 : run both 45 30 14 0x2d2c2b2928262524211f1d171615 16 0x170000000000000000000000000000001ac000000000000000000000000000000000039da0000000000000000000 0x6 = true :=
  split 13 0x2d2c2b2928262524211f1d171615 16 0x170000000000000000000000000000001ac000000000000000000000000000000000039da0000000000000000000 0x6 node480171 node488176

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node480169 : run both 45 31 14 0x2d2c2b2928262524211f1d171615 15 0x170000000000000000000000000000001ac000000000000000000000000000000000039da0000000000000000000 0xd = true :=
  forced 13 0x2d2c2b2928262524211f1d171615 15 0x170000000000000000000000000000001ac000000000000000000000000000000000039da0000000000000000000 0xd (by decide +kernel) node480170

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node480168 : run both 45 32 14 0x2d2c2b2928262524211f1d171615 14 0x170000000000000000000000000000001ac000000000000000000000000000000000039da0000000000000000000 0x1b = true :=
  forced 13 0x2d2c2b2928262524211f1d171615 14 0x170000000000000000000000000000001ac000000000000000000000000000000000039da0000000000000000000 0x1b (by decide +kernel) node480169

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node480167 : run both 45 33 14 0x2d2c2b2928262524211f1d171615 13 0x170000000000000000000000000000001ac000000000000000000000000000000000039da0000000000000000000 0x37 = true :=
  forced 13 0x2d2c2b2928262524211f1d171615 13 0x170000000000000000000000000000001ac000000000000000000000000000000000039da0000000000000000000 0x37 (by decide +kernel) node480168

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node480166 : run both 45 34 15 0x2d2c2b2928262524211f1d17161513 12 0x170000000000000000000000000000001a8000000000000000000000000000000000039d80000000000000000000 0xe = true :=
  split 14 0x2d2c2b2928262524211f1d17161513 12 0x170000000000000000000000000000001a8000000000000000000000000000000000039d80000000000000000000 0xe node480167 node495485

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node480165 : run both 45 35 15 0x2d2c2b2928262524211f1d17161513 11 0x170000000000000000000000000000001a8000000000000000000000000000000000039d80000000000000000000 0x1d = true :=
  forced 14 0x2d2c2b2928262524211f1d17161513 11 0x170000000000000000000000000000001a8000000000000000000000000000000000039d80000000000000000000 0x1d (by decide +kernel) node480166

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node480164 : run both 45 36 16 0x2d2c2b2928262524211f1d1716151312 10 0x170000000000000000000000000000001a0000000000000000000000000000000000039d00000000000000000000 0xa = true :=
  split 15 0x2d2c2b2928262524211f1d1716151312 10 0x170000000000000000000000000000001a0000000000000000000000000000000000039d00000000000000000000 0xa node480165 node516819

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node480163 : run both 45 37 17 0x2d2c2b2928262524211f1d171615131210 9 0x160000000000000000000000000000001a0000000000000000000000000000000000039c00000000000000000000 0x0 = true :=
  split 16 0x2d2c2b2928262524211f1d171615131210 9 0x160000000000000000000000000000001a0000000000000000000000000000000000039c00000000000000000000 0x0 node480164 node552589

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node480162 : run both 45 38 17 0x2d2c2b2928262524211f1d171615131210 8 0x160000000000000000000000000000001a0000000000000000000000000000000000039c00000000000000000000 0x1 = true :=
  forced 16 0x2d2c2b2928262524211f1d171615131210 8 0x160000000000000000000000000000001a0000000000000000000000000000000000039c00000000000000000000 0x1 (by decide +kernel) node480163

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node480161 : run both 45 39 18 0x2d2c2b2928262524211f1d1716151312100f 7 0x140000000000000000000000000000001a0000000000000000000000000000000000039800000000000000000000 0x0 = true :=
  split 17 0x2d2c2b2928262524211f1d1716151312100f 7 0x140000000000000000000000000000001a0000000000000000000000000000000000039800000000000000000000 0x0 node480162 node595957

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node480160 : run both 45 40 19 0x2d2c2b2928262524211f1d1716151312100f0d 6 0x14000000000000000000000000000000180000000000000000000000000000000000039000000000000000000000 0x0 = true :=
  split 18 0x2d2c2b2928262524211f1d1716151312100f0d 6 0x14000000000000000000000000000000180000000000000000000000000000000000039000000000000000000000 0x0 node480161 node691681

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node480159 : run both 45 41 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 5 0x10000000000000000000000000000000180000000000000000000000000000000000038000000000000000000000 0x0 = true :=
  split 19 0x2d2c2b2928262524211f1d1716151312100f0d0b 5 0x10000000000000000000000000000000180000000000000000000000000000000000038000000000000000000000 0x0 node480160 node760697

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node460760 : run both 45 37 19 0x2d2c2b2928262524211f1d1716151312100f0d 9 0x100000000000000000000000000000001c000000000000000000000000000000000003a000000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node437150 : run both 45 37 18 0x2d2c2b2928262524211f1d1716151312100f 9 0x100000000000000000000000000000001d000000000000000000000000000000000003a200000000000000000000 0x8 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node437149 : run both 45 38 19 0x2d2c2b2928262524211f1d1716151312100f0d 8 0x100000000000000000000000000000001c000000000000000000000000000000000003a000000000000000000000 0x0 = true :=
  split 18 0x2d2c2b2928262524211f1d1716151312100f0d 8 0x100000000000000000000000000000001c000000000000000000000000000000000003a000000000000000000000 0x0 node437150 node460760

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node416340 : run both 45 37 18 0x2d2c2b2928262524211f1d1716151312100f 9 0x120000000000000000000000000000001c000000000000000000000000000000000003a400000000000000000000 0x2 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node405848 : run both 45 36 17 0x2d2c2b2928262524211f1d171615131210 10 0x120000000000000000000000000000001d000000000000000000000000000000000003a600000000000000000000 0x5 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node392470 : run both 45 34 16 0x2d2c2b2928262524211f1d1716151312 12 0x130000000000000000000000000000001d000000000000000000000000000000000003a700000000000000000000 0x1 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node375841 : run both 45 34 15 0x2d2c2b2928262524211f1d17161513 12 0x138000000000000000000000000000001d000000000000000000000000000000000003a740000000000000000000 0x3 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node375840 : run both 45 35 16 0x2d2c2b2928262524211f1d1716151312 11 0x130000000000000000000000000000001d000000000000000000000000000000000003a700000000000000000000 0x2 = true :=
  split 15 0x2d2c2b2928262524211f1d1716151312 11 0x130000000000000000000000000000001d000000000000000000000000000000000003a700000000000000000000 0x2 node375841 node392470

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node375839 : run both 45 36 16 0x2d2c2b2928262524211f1d1716151312 10 0x130000000000000000000000000000001d000000000000000000000000000000000003a700000000000000000000 0x5 = true :=
  forced 15 0x2d2c2b2928262524211f1d1716151312 10 0x130000000000000000000000000000001d000000000000000000000000000000000003a700000000000000000000 0x5 (by decide +kernel) node375840

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node375838 : run both 45 37 17 0x2d2c2b2928262524211f1d171615131210 9 0x120000000000000000000000000000001d000000000000000000000000000000000003a600000000000000000000 0xa = true :=
  split 16 0x2d2c2b2928262524211f1d171615131210 9 0x120000000000000000000000000000001d000000000000000000000000000000000003a600000000000000000000 0xa node375839 node405848

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node375837 : run both 45 38 18 0x2d2c2b2928262524211f1d1716151312100f 8 0x120000000000000000000000000000001c000000000000000000000000000000000003a400000000000000000000 0x4 = true :=
  split 17 0x2d2c2b2928262524211f1d1716151312100f 8 0x120000000000000000000000000000001c000000000000000000000000000000000003a400000000000000000000 0x4 node375838 node416340

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node375836 : run both 45 39 19 0x2d2c2b2928262524211f1d1716151312100f0d 7 0x100000000000000000000000000000001c000000000000000000000000000000000003a000000000000000000000 0x0 = true :=
  split 18 0x2d2c2b2928262524211f1d1716151312100f0d 7 0x100000000000000000000000000000001c000000000000000000000000000000000003a000000000000000000000 0x0 node375837 node437149

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node375835 : run both 45 40 19 0x2d2c2b2928262524211f1d1716151312100f0d 6 0x100000000000000000000000000000001c000000000000000000000000000000000003a000000000000000000000 0x1 = true :=
  forced 18 0x2d2c2b2928262524211f1d1716151312100f0d 6 0x100000000000000000000000000000001c000000000000000000000000000000000003a000000000000000000000 0x1 (by decide +kernel) node375836

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node347579 : run both 45 35 18 0x2d2c2b2928262524211f1d1716151312100f 11 0x140000000000000000000000000000001c000000000000000000000000000000000003b000000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node324881 : run both 45 35 17 0x2d2c2b2928262524211f1d171615131210 11 0x140000000000000000000000000000001c800000000000000000000000000000000003b080000000000000000000 0x10 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node324880 : run both 45 36 18 0x2d2c2b2928262524211f1d1716151312100f 10 0x140000000000000000000000000000001c000000000000000000000000000000000003b000000000000000000000 0x0 = true :=
  split 17 0x2d2c2b2928262524211f1d1716151312100f 10 0x140000000000000000000000000000001c000000000000000000000000000000000003b000000000000000000000 0x0 node324881 node347579

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node316896 : run both 45 34 17 0x2d2c2b2928262524211f1d171615131210 12 0x150000000000000000000000000000001c000000000000000000000000000000000003b100000000000000000000 0x2 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node293889 : run both 45 34 16 0x2d2c2b2928262524211f1d1716151312 12 0x158000000000000000000000000000001c000000000000000000000000000000000003b140000000000000000000 0x2 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node293888 : run both 45 35 17 0x2d2c2b2928262524211f1d171615131210 11 0x150000000000000000000000000000001c000000000000000000000000000000000003b100000000000000000000 0x4 = true :=
  split 16 0x2d2c2b2928262524211f1d171615131210 11 0x150000000000000000000000000000001c000000000000000000000000000000000003b100000000000000000000 0x4 node293889 node316896

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node280070 : run both 45 35 16 0x2d2c2b2928262524211f1d1716151312 11 0x150000000000000000000000000000001c800000000000000000000000000000000003b180000000000000000000 0x14 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node280069 : run both 45 36 17 0x2d2c2b2928262524211f1d171615131210 10 0x150000000000000000000000000000001c000000000000000000000000000000000003b100000000000000000000 0x8 = true :=
  split 16 0x2d2c2b2928262524211f1d171615131210 10 0x150000000000000000000000000000001c000000000000000000000000000000000003b100000000000000000000 0x8 node280070 node293888

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node280068 : run both 45 37 18 0x2d2c2b2928262524211f1d1716151312100f 9 0x140000000000000000000000000000001c000000000000000000000000000000000003b000000000000000000000 0x0 = true :=
  split 17 0x2d2c2b2928262524211f1d1716151312100f 9 0x140000000000000000000000000000001c000000000000000000000000000000000003b000000000000000000000 0x0 node280069 node324880

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node256714 : run both 45 36 17 0x2d2c2b2928262524211f1d171615131210 10 0x140000000000000000000000000000001d000000000000000000000000000000000003b200000000000000000000 0x6 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node233302 : run both 45 36 16 0x2d2c2b2928262524211f1d1716151312 10 0x150000000000000000000000000000001d000000000000000000000000000000000003b300000000000000000000 0xe = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node233301 : run both 45 37 17 0x2d2c2b2928262524211f1d171615131210 9 0x140000000000000000000000000000001d000000000000000000000000000000000003b200000000000000000000 0xc = true :=
  split 16 0x2d2c2b2928262524211f1d171615131210 9 0x140000000000000000000000000000001d000000000000000000000000000000000003b200000000000000000000 0xc node233302 node256714

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node233300 : run both 45 38 18 0x2d2c2b2928262524211f1d1716151312100f 8 0x140000000000000000000000000000001c000000000000000000000000000000000003b000000000000000000000 0x0 = true :=
  split 17 0x2d2c2b2928262524211f1d1716151312100f 8 0x140000000000000000000000000000001c000000000000000000000000000000000003b000000000000000000000 0x0 node233301 node280068

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node207542 : run both 45 34 17 0x2d2c2b2928262524211f1d171615131210 12 0x160000000000000000000000000000001c000000000000000000000000000000000003b400000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node199524 : run both 45 32 16 0x2d2c2b2928262524211f1d1716151312 14 0x168000000000000000000000000000001c000000000000000000000000000000000003b440000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node183930 : run both 45 32 15 0x2d2c2b2928262524211f1d17161513 14 0x16c000000000000000000000000000001c000000000000000000000000000000000003b450000000000000000000 0x20 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node183929 : run both 45 33 16 0x2d2c2b2928262524211f1d1716151312 13 0x168000000000000000000000000000001c000000000000000000000000000000000003b440000000000000000000 0x0 = true :=
  split 15 0x2d2c2b2928262524211f1d1716151312 13 0x168000000000000000000000000000001c000000000000000000000000000000000003b440000000000000000000 0x0 node183930 node199524

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node173127 : run both 45 32 15 0x2d2c2b2928262524211f1d17161513 14 0x168000000000000000000000000000001c400000000000000000000000000000000003b460000000000000000000 0x8 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node168915 : run both 45 30 14 0x2d2c2b2928262524211f1d171615 16 0x16c000000000000000000000000000001c400000000000000000000000000000000003b470000000000000000000 0xa = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node165514 : run both 45 29 13 0x2d2c2b2928262524211f1d1716 17 0x16e000000000000000000000000000001c400000000000000000000000000000000003b474000000000000000000 0x5 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node162376 : run both 45 27 12 0x2d2c2b2928262524211f1d17 19 0x16e000000000000000000000000000001c500000000000000000000000000000000003b476000000000000000000 0x1 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node159948 : run both 45 25 11 0x2d2c2b2928262524211f1d 21 0x16e000000000000000000000000000001c580000000000000000000000000000000003b476800000000000000000 0x11 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node158746 : run both 45 22 10 0x2d2c2b2928262524211f 24 0x16e000000000000000000000000000001c5c0000000000000000000000000000000003b476a00000000000000000 0x33 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node157882 : run both 45 22 9 0x2d2c2b292826252421 24 0x16e200000000000000000000000000001c5c0000000000000000000000000000000003b476a40000000000000000 0x4b3 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node157881 : run both 45 23 10 0x2d2c2b2928262524211f 23 0x16e000000000000000000000000000001c5c0000000000000000000000000000000003b476a00000000000000000 0x66 = true :=
  split 9 0x2d2c2b2928262524211f 23 0x16e000000000000000000000000000001c5c0000000000000000000000000000000003b476a00000000000000000 0x66 node157882 node158746

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node157880 : run both 45 24 10 0x2d2c2b2928262524211f 22 0x16e000000000000000000000000000001c5c0000000000000000000000000000000003b476a00000000000000000 0xcd = true :=
  forced 9 0x2d2c2b2928262524211f 22 0x16e000000000000000000000000000001c5c0000000000000000000000000000000003b476a00000000000000000 0xcd (by decide +kernel) node157881

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node157879 : run both 45 25 10 0x2d2c2b2928262524211f 21 0x16e000000000000000000000000000001c5c0000000000000000000000000000000003b476a00000000000000000 0x19b = true :=
  forced 9 0x2d2c2b2928262524211f 21 0x16e000000000000000000000000000001c5c0000000000000000000000000000000003b476a00000000000000000 0x19b (by decide +kernel) node157880

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node157878 : run both 45 26 11 0x2d2c2b2928262524211f1d 20 0x16e000000000000000000000000000001c580000000000000000000000000000000003b476800000000000000000 0x22 = true :=
  split 10 0x2d2c2b2928262524211f1d 20 0x16e000000000000000000000000000001c580000000000000000000000000000000003b476800000000000000000 0x22 node157879 node159948

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node157877 : run both 45 27 11 0x2d2c2b2928262524211f1d 19 0x16e000000000000000000000000000001c580000000000000000000000000000000003b476800000000000000000 0x45 = true :=
  forced 10 0x2d2c2b2928262524211f1d 19 0x16e000000000000000000000000000001c580000000000000000000000000000000003b476800000000000000000 0x45 (by decide +kernel) node157878

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node157876 : run both 45 28 12 0x2d2c2b2928262524211f1d17 18 0x16e000000000000000000000000000001c500000000000000000000000000000000003b476000000000000000000 0x2 = true :=
  split 11 0x2d2c2b2928262524211f1d17 18 0x16e000000000000000000000000000001c500000000000000000000000000000000003b476000000000000000000 0x2 node157877 node162376

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node157875 : run both 45 29 12 0x2d2c2b2928262524211f1d17 17 0x16e000000000000000000000000000001c500000000000000000000000000000000003b476000000000000000000 0x5 = true :=
  forced 11 0x2d2c2b2928262524211f1d17 17 0x16e000000000000000000000000000001c500000000000000000000000000000000003b476000000000000000000 0x5 (by decide +kernel) node157876

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node157874 : run both 45 30 13 0x2d2c2b2928262524211f1d1716 16 0x16e000000000000000000000000000001c400000000000000000000000000000000003b474000000000000000000 0xa = true :=
  split 12 0x2d2c2b2928262524211f1d1716 16 0x16e000000000000000000000000000001c400000000000000000000000000000000003b474000000000000000000 0xa node157875 node165514

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node157873 : run both 45 31 14 0x2d2c2b2928262524211f1d171615 15 0x16c000000000000000000000000000001c400000000000000000000000000000000003b470000000000000000000 0x14 = true :=
  split 13 0x2d2c2b2928262524211f1d171615 15 0x16c000000000000000000000000000001c400000000000000000000000000000000003b470000000000000000000 0x14 node157874 node168915

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node157872 : run both 45 32 14 0x2d2c2b2928262524211f1d171615 14 0x16c000000000000000000000000000001c400000000000000000000000000000000003b470000000000000000000 0x29 = true :=
  forced 13 0x2d2c2b2928262524211f1d171615 14 0x16c000000000000000000000000000001c400000000000000000000000000000000003b470000000000000000000 0x29 (by decide +kernel) node157873

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node157871 : run both 45 33 15 0x2d2c2b2928262524211f1d17161513 13 0x168000000000000000000000000000001c400000000000000000000000000000000003b460000000000000000000 0x10 = true :=
  split 14 0x2d2c2b2928262524211f1d17161513 13 0x168000000000000000000000000000001c400000000000000000000000000000000003b460000000000000000000 0x10 node157872 node173127

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node157870 : run both 45 34 16 0x2d2c2b2928262524211f1d1716151312 12 0x168000000000000000000000000000001c000000000000000000000000000000000003b440000000000000000000 0x0 = true :=
  split 15 0x2d2c2b2928262524211f1d1716151312 12 0x168000000000000000000000000000001c000000000000000000000000000000000003b440000000000000000000 0x0 node157871 node183929

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node157869 : run both 45 35 17 0x2d2c2b2928262524211f1d171615131210 11 0x160000000000000000000000000000001c000000000000000000000000000000000003b400000000000000000000 0x0 = true :=
  split 16 0x2d2c2b2928262524211f1d171615131210 11 0x160000000000000000000000000000001c000000000000000000000000000000000003b400000000000000000000 0x0 node157870 node207542

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node157868 : run both 45 36 17 0x2d2c2b2928262524211f1d171615131210 10 0x160000000000000000000000000000001c000000000000000000000000000000000003b400000000000000000000 0x1 = true :=
  forced 16 0x2d2c2b2928262524211f1d171615131210 10 0x160000000000000000000000000000001c000000000000000000000000000000000003b400000000000000000000 0x1 (by decide +kernel) node157869

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node132514 : run both 45 31 16 0x2d2c2b2928262524211f1d1716151312 15 0x170000000000000000000000000000001c000000000000000000000000000000000003b500000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node128952 : run both 45 31 15 0x2d2c2b2928262524211f1d17161513 15 0x170000000000000000000000000000001c200000000000000000000000000000000003b508000000000000000000 0x50 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node128951 : run both 45 32 16 0x2d2c2b2928262524211f1d1716151312 14 0x170000000000000000000000000000001c000000000000000000000000000000000003b500000000000000000000 0x0 = true :=
  split 15 0x2d2c2b2928262524211f1d1716151312 14 0x170000000000000000000000000000001c000000000000000000000000000000000003b500000000000000000000 0x0 node128952 node132514

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node128950 : run both 45 33 16 0x2d2c2b2928262524211f1d1716151312 13 0x170000000000000000000000000000001c000000000000000000000000000000000003b500000000000000000000 0x1 = true :=
  forced 15 0x2d2c2b2928262524211f1d1716151312 13 0x170000000000000000000000000000001c000000000000000000000000000000000003b500000000000000000000 0x1 (by decide +kernel) node128951

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node115140 : run both 45 33 15 0x2d2c2b2928262524211f1d17161513 13 0x170000000000000000000000000000001c400000000000000000000000000000000003b520000000000000000000 0x11 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node115139 : run both 45 34 16 0x2d2c2b2928262524211f1d1716151312 12 0x170000000000000000000000000000001c000000000000000000000000000000000003b500000000000000000000 0x2 = true :=
  split 15 0x2d2c2b2928262524211f1d1716151312 12 0x170000000000000000000000000000001c000000000000000000000000000000000003b500000000000000000000 0x2 node115140 node128950

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node115138 : run both 45 35 16 0x2d2c2b2928262524211f1d1716151312 11 0x170000000000000000000000000000001c000000000000000000000000000000000003b500000000000000000000 0x5 = true :=
  forced 15 0x2d2c2b2928262524211f1d1716151312 11 0x170000000000000000000000000000001c000000000000000000000000000000000003b500000000000000000000 0x5 (by decide +kernel) node115139

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node115137 : run both 45 36 16 0x2d2c2b2928262524211f1d1716151312 10 0x170000000000000000000000000000001c000000000000000000000000000000000003b500000000000000000000 0xb = true :=
  forced 15 0x2d2c2b2928262524211f1d1716151312 10 0x170000000000000000000000000000001c000000000000000000000000000000000003b500000000000000000000 0xb (by decide +kernel) node115138

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node115136 : run both 45 37 17 0x2d2c2b2928262524211f1d171615131210 9 0x160000000000000000000000000000001c000000000000000000000000000000000003b400000000000000000000 0x2 = true :=
  split 16 0x2d2c2b2928262524211f1d171615131210 9 0x160000000000000000000000000000001c000000000000000000000000000000000003b400000000000000000000 0x2 node115137 node157868

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node94044 : run both 45 32 16 0x2d2c2b2928262524211f1d1716151312 14 0x160000000000000000000000000000001d000000000000000000000000000000000003b600000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node72975 : run both 45 32 15 0x2d2c2b2928262524211f1d17161513 14 0x164000000000000000000000000000001d000000000000000000000000000000000003b610000000000000000000 0x20 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node72974 : run both 45 33 16 0x2d2c2b2928262524211f1d1716151312 13 0x160000000000000000000000000000001d000000000000000000000000000000000003b600000000000000000000 0x0 = true :=
  split 15 0x2d2c2b2928262524211f1d1716151312 13 0x160000000000000000000000000000001d000000000000000000000000000000000003b600000000000000000000 0x0 node72975 node94044

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node72973 : run both 45 34 16 0x2d2c2b2928262524211f1d1716151312 12 0x160000000000000000000000000000001d000000000000000000000000000000000003b600000000000000000000 0x1 = true :=
  forced 15 0x2d2c2b2928262524211f1d1716151312 12 0x160000000000000000000000000000001d000000000000000000000000000000000003b600000000000000000000 0x1 (by decide +kernel) node72974

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node72972 : run both 45 35 16 0x2d2c2b2928262524211f1d1716151312 11 0x160000000000000000000000000000001d000000000000000000000000000000000003b600000000000000000000 0x3 = true :=
  forced 15 0x2d2c2b2928262524211f1d1716151312 11 0x160000000000000000000000000000001d000000000000000000000000000000000003b600000000000000000000 0x3 (by decide +kernel) node72973

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node72971 : run both 45 36 16 0x2d2c2b2928262524211f1d1716151312 10 0x160000000000000000000000000000001d000000000000000000000000000000000003b600000000000000000000 0x7 = true :=
  forced 15 0x2d2c2b2928262524211f1d1716151312 10 0x160000000000000000000000000000001d000000000000000000000000000000000003b600000000000000000000 0x7 (by decide +kernel) node72972

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node67158 : run both 45 28 15 0x2d2c2b2928262524211f1d17161513 18 0x170000000000000000000000000000001d000000000000000000000000000000000003b700000000000000000000 0x0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node47815 : run both 45 28 14 0x2d2c2b2928262524211f1d171615 18 0x171000000000000000000000000000001d000000000000000000000000000000000003b701000000000000000000 0x80 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node47814 : run both 45 29 15 0x2d2c2b2928262524211f1d17161513 17 0x170000000000000000000000000000001d000000000000000000000000000000000003b700000000000000000000 0x0 = true :=
  split 14 0x2d2c2b2928262524211f1d17161513 17 0x170000000000000000000000000000001d000000000000000000000000000000000003b700000000000000000000 0x0 node47815 node67158

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node28662 : run both 45 29 14 0x2d2c2b2928262524211f1d171615 17 0x170000000000000000000000000000001d100000000000000000000000000000000003b702000000000000000000 0xc0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node28661 : run both 45 30 15 0x2d2c2b2928262524211f1d17161513 16 0x170000000000000000000000000000001d000000000000000000000000000000000003b700000000000000000000 0x0 = true :=
  split 14 0x2d2c2b2928262524211f1d17161513 16 0x170000000000000000000000000000001d000000000000000000000000000000000003b700000000000000000000 0x0 node28662 node47814

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node12246 : run both 45 29 14 0x2d2c2b2928262524211f1d171615 17 0x172000000000000000000000000000001d000000000000000000000000000000000003b704000000000000000000 0x20 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2899 : run both 45 29 13 0x2d2c2b2928262524211f1d1716 17 0x172000000000000000000000000000001d100000000000000000000000000000000003b706000000000000000000 0xe0 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2898 : run both 45 30 14 0x2d2c2b2928262524211f1d171615 16 0x172000000000000000000000000000001d000000000000000000000000000000000003b704000000000000000000 0x40 = true :=
  split 13 0x2d2c2b2928262524211f1d171615 16 0x172000000000000000000000000000001d000000000000000000000000000000000003b704000000000000000000 0x40 node2899 node12246

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2897 : run both 45 31 15 0x2d2c2b2928262524211f1d17161513 15 0x170000000000000000000000000000001d000000000000000000000000000000000003b700000000000000000000 0x0 = true :=
  split 14 0x2d2c2b2928262524211f1d17161513 15 0x170000000000000000000000000000001d000000000000000000000000000000000003b700000000000000000000 0x0 node2898 node28661

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node15 : run both 45 31 14 0x2d2c2b2928262524211f1d171615 15 0x170000000000000000000000000000001d200000000000000000000000000000000003b708000000000000000000 0x70 = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node14 : run both 45 32 15 0x2d2c2b2928262524211f1d17161513 14 0x170000000000000000000000000000001d000000000000000000000000000000000003b700000000000000000000 0x0 = true :=
  split 14 0x2d2c2b2928262524211f1d17161513 14 0x170000000000000000000000000000001d000000000000000000000000000000000003b700000000000000000000 0x0 node15 node2897

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node13 : run both 45 33 15 0x2d2c2b2928262524211f1d17161513 13 0x170000000000000000000000000000001d000000000000000000000000000000000003b700000000000000000000 0x1 = true :=
  forced 14 0x2d2c2b2928262524211f1d17161513 13 0x170000000000000000000000000000001d000000000000000000000000000000000003b700000000000000000000 0x1 (by decide +kernel) node14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node12 : run both 45 34 15 0x2d2c2b2928262524211f1d17161513 12 0x170000000000000000000000000000001d000000000000000000000000000000000003b700000000000000000000 0x3 = true :=
  forced 14 0x2d2c2b2928262524211f1d17161513 12 0x170000000000000000000000000000001d000000000000000000000000000000000003b700000000000000000000 0x3 (by decide +kernel) node13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node11 : run both 45 35 15 0x2d2c2b2928262524211f1d17161513 11 0x170000000000000000000000000000001d000000000000000000000000000000000003b700000000000000000000 0x7 = true :=
  forced 14 0x2d2c2b2928262524211f1d17161513 11 0x170000000000000000000000000000001d000000000000000000000000000000000003b700000000000000000000 0x7 (by decide +kernel) node12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node10 : run both 45 36 15 0x2d2c2b2928262524211f1d17161513 10 0x170000000000000000000000000000001d000000000000000000000000000000000003b700000000000000000000 0xf = true :=
  forced 14 0x2d2c2b2928262524211f1d17161513 10 0x170000000000000000000000000000001d000000000000000000000000000000000003b700000000000000000000 0xf (by decide +kernel) node11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node9 : run both 45 37 16 0x2d2c2b2928262524211f1d1716151312 9 0x160000000000000000000000000000001d000000000000000000000000000000000003b600000000000000000000 0xe = true :=
  split 15 0x2d2c2b2928262524211f1d1716151312 9 0x160000000000000000000000000000001d000000000000000000000000000000000003b600000000000000000000 0xe node10 node72971

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node8 : run both 45 38 17 0x2d2c2b2928262524211f1d171615131210 8 0x160000000000000000000000000000001c000000000000000000000000000000000003b400000000000000000000 0x4 = true :=
  split 16 0x2d2c2b2928262524211f1d171615131210 8 0x160000000000000000000000000000001c000000000000000000000000000000000003b400000000000000000000 0x4 node9 node115136

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node7 : run both 45 39 18 0x2d2c2b2928262524211f1d1716151312100f 7 0x140000000000000000000000000000001c000000000000000000000000000000000003b000000000000000000000 0x0 = true :=
  split 17 0x2d2c2b2928262524211f1d1716151312100f 7 0x140000000000000000000000000000001c000000000000000000000000000000000003b000000000000000000000 0x0 node8 node233300

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node6 : run both 45 40 18 0x2d2c2b2928262524211f1d1716151312100f 6 0x140000000000000000000000000000001c000000000000000000000000000000000003b000000000000000000000 0x1 = true :=
  forced 17 0x2d2c2b2928262524211f1d1716151312100f 6 0x140000000000000000000000000000001c000000000000000000000000000000000003b000000000000000000000 0x1 (by decide +kernel) node7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node5 : run both 45 41 19 0x2d2c2b2928262524211f1d1716151312100f0d 5 0x100000000000000000000000000000001c000000000000000000000000000000000003a000000000000000000000 0x2 = true :=
  split 18 0x2d2c2b2928262524211f1d1716151312100f0d 5 0x100000000000000000000000000000001c000000000000000000000000000000000003a000000000000000000000 0x2 node6 node375835

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node4 : run both 45 42 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 4 0x10000000000000000000000000000000180000000000000000000000000000000000038000000000000000000000 0x0 = true :=
  split 19 0x2d2c2b2928262524211f1d1716151312100f0d0b 4 0x10000000000000000000000000000000180000000000000000000000000000000000038000000000000000000000 0x0 node5 node480159

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node3 : run both 45 43 20 0x2d2c2b2928262524211f1d1716151312100f0d0b 3 0x10000000000000000000000000000000180000000000000000000000000000000000038000000000000000000000 0x1 = true :=
  forced 19 0x2d2c2b2928262524211f1d1716151312100f0d0b 3 0x10000000000000000000000000000000180000000000000000000000000000000000038000000000000000000000 0x1 (by decide +kernel) node4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node2 : run both 45 44 21 0x2d2c2b2928262524211f1d1716151312100f0d0b09 2 0x10000000000000000000000000000000100000000000000000000000000000000000030000000000000000000000 0x0 = true :=
  split 20 0x2d2c2b2928262524211f1d1716151312100f0d0b09 2 0x10000000000000000000000000000000100000000000000000000000000000000000030000000000000000000000 0x0 node3 node864823

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node1 : run both 45 45 22 0x2d2c2b2928262524211f1d1716151312100f0d0b0906 1 0x100000000000000000000000000000000000020000000000000000000000 0x0 = true :=
  split 21 0x2d2c2b2928262524211f1d1716151312100f0d0b0906 1 0x100000000000000000000000000000000000020000000000000000000000 0x0 node2 node1653767

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma node0 : run both 45 46 23 0x2d2c2b2928262524211f1d1716151312100f0d0b090603 0 0x0 0x0 = true :=
  split 22 0x2d2c2b2928262524211f1d1716151312100f0d0b090603 0 0x0 0x0 node1 node2247877

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem imbalance {T : Finset ℕ} (inside : T ⊆ Icc 1 90) (hf : no_ap4 T) :
    let a := (T.filter (fun i => i ≤ 45)).card
    let b := (T.filter (fun i => ¬ i ≤ 45)).card
    23 ≤ max a b → min a b ≤ 17 := limits inside hf node0

end Half23

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2.H3 := by
  intro T inside free a b large
  exact Half23.imbalance inside (Half23.isAPOfLengthFree_to_no_ap4 free) (le_of_eq large.symm)

