import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H4_R9
import Mathlib

-- Credit: @para1lel
/-!
# 3 specified red cells in a 216-cell (3,15)-colouring

The propagation lemmas and prefix decoder below are adapted from
`Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H2`.
Source: https://github.com/lefttosolve2/open-math-agents/pull/230059

We start with 103, 104, 129 red.
The remaining colour hypotheses are unnecessary.
Each 338-bit lane has 122 guard bits. We deduce red pairs by comparing
neighbours d apart, and bound 15-term starts by two shifts of length 7d.
No raw shift in a forcing step needs more than the guard width.
The prefix search biases points near the centre.
We choose a branch point by weighting its unsatisfied 15-term progressions
by the number of still uncoloured positions, and favouring points whose
red assignment would force many blues. Each branch has two children. The
packed checker closes the remaining choices by forcing progressions,
then splitting on an uncoloured point and repeating in the surviving lanes.
The new picker favours blue progressions with two, then three open cells.
Within a priority class it gives preference to points in several
progressions of different steps, then to two nested central intervals.
This certificate has 58,786 leaves before the last probing pass (at most
6 adaptive splits per leaf). The kernel replays blocks of at most 280 lanes.
The colours given by `initR` and `initB` are the only hypotheses of this
search in addition to the absence of monochromatic progressions.
-/

namespace AP216Cell104H3

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

def Bit (m i : Nat) : Prop := m.testBit i = true

@[simp] private lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]

private lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]

private lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b

private lemma pow_dbl (n : Nat) : 2 ^ (338 * 2 ^ (n + 1)) = 2 ^ (338 * 2 ^ n) * 2 ^ (338 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]

private lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]

private lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]

private lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]

private lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]

private def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1

@[simp] private lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

private def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)

private lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]

private lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]

private def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 338 n))

private lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 338 n = 338 * 2 ^ n := by
  change 338 <<< n = 338 * 2 ^ n
  rw [Nat.shiftLeft_eq]

private lemma one_lt_338 : (1 : Nat) < 2 ^ 338 := by decide +kernel

private lemma pow_lt_338 : (2 : Nat) ^ 216 < 2 ^ 338 := by decide +kernel

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 338) : tiles n m < 2 ^ (338 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, Nat.pow_zero, Nat.mul_one]
    exact hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (338 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 338 * (2 ^ n * 2) = 338 * 2 ^ n + 338 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 338) (hj : j < 2 ^ n) (hx : x < 338) :
    Bit (tiles n m) (338 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 338 * j + x < 338 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 338 * 2 ^ n ≤ 338 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (338 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 338 * j + x - 338 * 2 ^ n = 338 * (j - 2 ^ n) + x by omega]
      exact ih hh

private lemma bit_xor {a b i} : Bit (Nat.xor a b) i ↔ (Bit a i ↔ ¬ Bit b i) := by
  change Bit (a ^^^ b) i ↔ _
  rcases ha : a.testBit i <;> rcases hb : b.testBit i <;> simp [Bit, ha, hb]

def AtBit (j m x : Nat) : Prop := Bit m (338 * j + x)

def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b

lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 338 → ¬ AtBit j m x

lemma low_lt_338 {N : Nat} (hN : N ≤ 216) : low N < 2 ^ 338 := by
  change (1 <<< N) - 1 < 2 ^ 338
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 216 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 216 < 2 ^ 338 := pow_lt_338
  omega

lemma masked_M (N g : Nat) (hN : N ≤ 216) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_338 hN) hj hhi).mp h)
  omega

lemma masked_and_M {N g m : Nat} (hN : N ≤ 216) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2

lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1

lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)

def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M

lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 216) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN

lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 216) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN

lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 216) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 120)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (338 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 216) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 120)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 338 * j + x - k = 338 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 338 * (j' + 1) + x - k = 338 * j' + (338 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (338 + x - k) (by omega) (by omega) (by omega) hb)

lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 216) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 120)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (338 * j + (x + k)) := by
    simpa [AtBit, Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 216) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 120)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 338 * j + x - k = 338 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 338 * (j' + 1) + x - k = 338 * j' + (338 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (338 + x - k) (by omega) (by omega) (by omega) hb)

def force3Fast (d r : Nat) : Nat :=
  let hi := Nat.shiftRight r d
  let lo := Nat.shiftLeft r d
  Nat.lor (Nat.lor (Nat.shiftRight (Nat.land r hi) d) (Nat.land lo hi))
    (Nat.shiftLeft (Nat.land r lo) d)

lemma force3Fast_sound {N : Nat} (hN : N ≤ 216) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 108)
    (hm : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3Fast d r) := by
  intro x hx hh
  unfold force3Fast at hh
  dsimp only at hh
  have no3 (a : Nat) (hb : a + 2 * d < N) (h0 : c a = true) (h1 : c (a + d) = true) (h2 : c (a + 2 * d) = true) : False := by
    apply hn
    refine ⟨true, a, d, hd, hb, ?_⟩
    intro t ht
    change t.val ≤ 2 at ht
    rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with h | h | h
    · simpa [h] using h0
    · simpa [h] using h1
    · simpa [h] using h2
  rcases bit_or.mp hh with h | h
  · rcases bit_or.mp h with h | h
    · obtain ⟨hx1, hpair⟩ := rawR_at hN hj hx (by omega) (masked_and_left hm) h
      obtain ⟨b1, b2⟩ := bit_and.mp hpair
      obtain ⟨hx2, br2⟩ := rawR_at hN hj hx1 (by omega) hm b2
      rw [show x + d + d = x + 2 * d by omega] at hx2 br2
      cases hc : c x with
      | false => rfl
      | true => exact False.elim (no3 x hx2 hc (fr _ hx1 b1) (fr _ hx2 br2))
    · obtain ⟨lo, hi⟩ := bit_and.mp h
      obtain ⟨hdx, b0⟩ := rawL_at hN hj hx (by omega) hm lo
      obtain ⟨hx2, b2⟩ := rawR_at hN hj hx (by omega) hm hi
      cases hc : c x with
      | false => rfl
      | true =>
        apply False.elim
        refine no3 (x - d) (by omega) (fr _ (by omega) b0) ?_ ?_
        · rwa [Nat.sub_add_cancel hdx]
        · rw [show x - d + 2 * d = x + d by omega]
          exact fr _ hx2 b2
  · obtain ⟨hdx, hpair⟩ := rawL_at hN hj hx (by omega) (masked_and_left hm) h
    obtain ⟨b1, b0⟩ := bit_and.mp hpair
    obtain ⟨hdx2, br0⟩ := rawL_at hN hj (by omega) (by omega) hm b0
    cases hc : c x with
    | false => rfl
    | true =>
      apply False.elim
      refine no3 (x - d - d) (by omega) (fr _ (by omega) br0) ?_ ?_
      · rw [Nat.sub_add_cancel hdx2]
        exact fr _ (by omega) b1
      · rwa [show x - d - d + 2 * d = x by omega]

def Need (N : Nat) (c : Nat → Bool) (j d n m : Nat) : Prop :=
  ∀ a, a < N → AtBit j m a → a + (n - 1) * d < N ∧ ∃ t < n, c (a + t * d) = true

def Run (N : Nat) (c : Nat → Bool) (j d n m : Nat) : Prop :=
  ∀ a, a < N → AtBit j m a → a + (n - 1) * d < N ∧ ∀ t < n, c (a + t * d) = false

lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro a ha h
  refine ⟨by simp; omega, ?_⟩
  intro t ht
  have ht0 : t = 0 := by omega
  subst ht0
  simpa using fb a ha h

lemma run_join {N : Nat} (hN : N ≤ 216) {c j g d p q m1 m2}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 120) (hm2 : Masked N g m2)
    (h1 : Run N c j d p m1) (h2 : Run N c j d q m2) :
    Run N c j d (p + q) (Nat.land m1 (Nat.shiftRight m2 (p * d))) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨ha2, bm2⟩ := rawR_at hN hj ha hpd hm2 b2
  obtain ⟨hb1, hf1⟩ := h1 a ha b1
  obtain ⟨hb2, hf2⟩ := h2 (a + p * d) ha2 bm2
  have hsum : (p + q - 1) * d = p * d + (q - 1) * d := by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨by rw [hsum]; omega, ?_⟩
  intro t ht
  by_cases htp : t < p
  · exact hf1 t htp
  · have hq' := hf2 (t - p) (by omega)
    have heq : a + p * d + (t - p) * d = a + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rwa [heq] at hq'

lemma st15_need {N : Nat} (hN : N ≤ 216) {c j g d} (hj : j < 2 ^ g) (hn : ¬ Goal N c)
    (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (7 * d)
      (shR1 (tiles g (low N)) (7 * d) (tiles g (low N)))) := by
  intro a ha h
  obtain ⟨h7, b7⟩ := shR1_at hN hj ha (by omega) (masked_shR1 hN) h
  obtain ⟨h14, _⟩ := shR1_at hN hj h7 (by omega) (masked_M N g hN) b7
  have hbound : a + 14 * d < N := by omega
  refine ⟨hbound, ?_⟩
  by_contra! hall
  apply hn
  refine ⟨false, a, d, hd, hbound, ?_⟩
  intro t _
  have hne := hall t.val t.isLt
  cases hc : c (a + t.val * d) with
  | false => rfl
  | true => exact False.elim (hne hc)

lemma need_or {N c j d n m1 m2} (h1 : Need N c j d n m1) (h2 : Need N c j d n m2) :
    Need N c j d n (Nat.lor m1 m2) :=
  fun a ha h => (bit_or.mp h).elim (h1 a ha) (h2 a ha)

lemma need_left1 {N : Nat} (hN : N ≤ 216) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (_hq : 0 < q) (hpd : p * d ≤ 120) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (Nat.shiftRight r (p * d))) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨hb, t, ht, hct⟩ := hs a ha b1
  obtain ⟨ha2, br⟩ := rawR_at hN hj ha hpd hmr b2
  obtain ⟨_, hfr⟩ := hr (a + p * d) ha2 br
  have hle : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
  refine ⟨by omega, ?_⟩
  by_cases htp : t < p
  · exact ⟨t, htp, hct⟩
  · have hf := hfr (t - p) (by omega)
    have heq : a + p * d + (t - p) * d = a + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rw [heq, hct] at hf
    exact Bool.noConfusion hf

lemma need_right1 {N : Nat} (hN : N ≤ 216) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 120) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro a ha h
  obtain ⟨hpa, hsr⟩ := shL1_at hN hj ha hpd (masked_and_left hmst) h
  obtain ⟨bst, br⟩ := bit_and.mp hsr
  obtain ⟨hb, t, ht, hct⟩ := hs (a - p * d) (by omega) bst
  obtain ⟨_, hfr⟩ := hr (a - p * d) (by omega) br
  have hsum : (p + q - 1) * d = p * d + (q - 1) * d := by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨by rw [hsum] at hb; omega, ?_⟩
  by_cases htp : t < p
  · have hf := hfr t htp
    rw [hct] at hf
    exact Bool.noConfusion hf
  · refine ⟨t - p, by omega, ?_⟩
    have heq : a + (t - p) * d = a - p * d + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rwa [heq]

lemma force2_ok {N : Nat} (hN : N ≤ 216) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 120) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (Nat.shiftRight b d)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := rawR_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct

lemma force3_need_ok {N : Nat} (hN : N ≤ 216) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 120) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (Nat.shiftRight b d)) (Nat.shiftRight b (2 * d)))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (Nat.shiftRight b (2 * d)))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (Nat.shiftRight b d)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := rawR_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := rawR_at hN hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := rawR_at hN hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := rawR_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · have hc' : c (x - 2 * d + 2 * d) = true := by simpa using hct
      rwa [show x - 2 * d + 2 * d = x by omega] at hc'

def force15 (M d b : Nat) : Nat :=
  let d2 := Nat.mul 2 d
  let d4 := Nat.mul 4 d
  let d8 := Nat.mul 8 d
  let d7 := Nat.mul 7 d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b3 := Nat.land b2 (Nat.shiftRight b d2)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b7 := Nat.land b4 (Nat.shiftRight b3 d4)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let st15 := shR1 M d7 (shR1 M d7 M)
  let st8 := Nat.land st15 (Nat.shiftRight b7 d8)
  let st7 := shL1 M d8 (Nat.land st15 b8)
  let st4 := Nat.lor
    (Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (shL1 M d4 (Nat.land st8 b4)))
    (Nat.land st7 (Nat.shiftRight b3 d4))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (Nat.shiftRight b d)) (Nat.shiftRight b d2))
              (shL1 M d (Nat.land (Nat.land st3 b) (Nat.shiftRight b d2))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (Nat.shiftRight b d)))
  Nat.lor f2 f3

lemma force15_sound {N : Nat} (hN : N ≤ 216) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b3 := Nat.land b2 (Nat.shiftRight b (2 * d))
  let b4 := Nat.land b2 (Nat.shiftRight b2 (2 * d))
  let b7 := Nat.land b4 (Nat.shiftRight b3 (4 * d))
  let b8 := Nat.land b4 (Nat.shiftRight b4 (4 * d))
  let st15 := shR1 M (7 * d) (shR1 M (7 * d) M)
  let st8 := Nat.land st15 (Nat.shiftRight b7 (8 * d))
  let st7 := shL1 M (8 * d) (Nat.land st15 b8)
  let st4 := Nat.lor
    (Nat.lor (Nat.land st8 (Nat.shiftRight b4 (4 * d))) (shL1 M (4 * d) (Nat.land st8 b4)))
    (Nat.land st7 (Nat.shiftRight b3 (4 * d)))
  let st3 := shL1 M (4 * d) (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 (2 * d))) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr3 : Run N c j d 3 b3 :=
    run_join hN (p := 2) (q := 1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3 : Masked N g b3 := masked_and_left hmb2
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr7 : Run N c j d 7 b7 :=
    run_join hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hmb7 : Masked N g b7 := masked_and_left hmb4
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have hm15 : Masked N g st15 := masked_shR1 hN
  have h8 : Need N c j d 8 st8 :=
    need_left1 hN (p := 8) (q := 7) hj (by decide) (by decide) (by omega) hmb7 h15 hr7
  have hm8 : Masked N g st8 := masked_and_left hm15
  have h7 : Need N c j d 7 st7 :=
    need_right1 hN (p := 8) (q := 7) hj (by decide) (by decide) (by omega) hm15 h15 hr8
  have hm7 : Masked N g st7 := masked_shL1 hN
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left1 hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right1 hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4))
    (need_left1 hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left hm8) (masked_shL1 hN)) (masked_and_left hm7)
  have h3 : Need N c j d 3 st3 :=
    need_right1 hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hm7 h7 hr4
  have hm3 : Masked N g st3 := masked_shL1 hN
  have h2 : Need N c j d 2 st2 := need_or
    (need_left1 hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right1 hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) hm3 hmb h3 fb)

def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))

lemma gatherAcc_ok {N c b j n acc f} (hacc : Fact N c b j acc)
    (h : ∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) :
    Fact N c b j (gatherAcc f n acc) := by
  induction n generalizing acc with
  | zero => exact hacc
  | succ n ih =>
    exact ih (fact_or hacc (h (n + 1) (by omega) (by omega))) (fun d hd hb => h d hd (by omega))

abbrev State := Nat × Nat
def Valid (N : Nat) (c : Nat → Bool) (j : Nat) (s : State) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2

def ValidM (N : Nat) (c : Nat → Bool) (g j : Nat) (s : State) : Prop :=
  Valid N c j s ∧ Masked N g s.1 ∧ Masked N g s.2

def step (M : Nat) (s : State) : State :=
  let b1 := gatherAcc (fun d => force3Fast d s.1) 107 s.2
  let b := Nat.land b1 M
  let r1 := gatherAcc (fun d => force15 M d b) 15 s.1
  (Nat.land r1 M, b)

lemma step_sound {N : Nat} (hN : N ≤ 216) {c j g s}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hs : ValidM N c g j s) :
    ValidM N c g j (step (tiles g (low N)) s) := by
  unfold step
  dsimp only
  have fb1 : Fact N c false j (gatherAcc (fun d => force3Fast d s.1) 107 s.2) :=
    gatherAcc_ok hs.1.2 (fun d hd hb => force3Fast_sound hN hj hn hd (by omega) hs.2.1 hs.1.1)
  have fb : Fact N c false j (Nat.land _ (tiles g (low N))) := fact_and_left fb1
  have fr : Fact N c true j
      (Nat.land (gatherAcc (fun d => force15 (tiles g (low N)) d _) 15 s.1) (tiles g (low N))) :=
    fact_and_left (gatherAcc_ok hs.1.1 (fun d hd hb => force15_sound hN hj hn hd hb (masked_and_M hN) fb))
  exact ⟨⟨fr, fb⟩, masked_and_M hN, masked_and_M hN⟩

def advance (M : Nat) : Nat → State → State
  | 0, s => s
  | n + 1, s =>
    let s' := step M s
    match Nat.beq s'.1 s.1 with
    | true => s'
    | false => advance M n s'

lemma advance_sound {N : Nat} (hN : N ≤ 216) {c j g}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (n : Nat) (s : State)
    (hs : ValidM N c g j s) : ValidM N c g j (advance (tiles g (low N)) n s) := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    unfold advance
    dsimp only
    have hs' := step_sound hN hj hn hs
    cases Nat.beq (step (tiles g (low N)) s).1 s.1
    · exact ih _ hs'
    · exact hs'

def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))

lemma diffuse_shift_eq (n : Nat) : Nat.shiftLeft 1 n = 2 ^ n := by
  change 1 <<< n = 2 ^ n
  rw [Nat.shiftLeft_eq, one_mul]


private def spread15 (M d xs : Nat) : Nat :=
  let m2 := Nat.lor xs (shL1 M d xs)
  let m4 := Nat.lor m2 (shL1 M (2*d) m2)
  let m7 := Nat.lor (Nat.lor m4 (shL1 M (4*d) m2)) (shL1 M (6*d) xs)
  let m8 := Nat.lor m4 (shL1 M (4*d) m4)
  Nat.lor m8 (shL1 M (8*d) m7)

-- Count the unassigned positions on a blue-or-free progression by
-- combining adjacent subprogressions. Accumulate the two masks separately.
private def candidateFields (M u b d : Nat) : Nat × Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b3 := Nat.land b2 (Nat.shiftRight b d2)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b7 := Nat.land b4 (Nat.shiftRight b3 d4)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let u1 := Nat.lor (Nat.land u (Nat.shiftRight b d)) (Nat.land b (Nat.shiftRight u d))
  let u2 := Nat.lor (Nat.land u1 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight u1 d2))
  let u3 := Nat.lor (Nat.land u1 (Nat.shiftRight b d2)) (Nat.land b2 (Nat.shiftRight u d2))
  let u4 := Nat.lor (Nat.land u2 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight u2 d4))
  let u7 := Nat.lor (Nat.land u2 (Nat.shiftRight b3 d4)) (Nat.land b4 (Nat.shiftRight u3 d4))
  let t1 := Nat.land u (Nat.shiftRight u d)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight t1 d2))) (Nat.land u1 (Nat.shiftRight u1 d2))
  let t3 := Nat.lor (Nat.land t1 (Nat.shiftRight b d2)) (Nat.land u1 (Nat.shiftRight u d2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight t2 d4))) (Nat.land u2 (Nat.shiftRight u2 d4))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (Nat.shiftRight b3 d4)) (Nat.land b4 (Nat.shiftRight t3 d4))) (Nat.land u2 (Nat.shiftRight u3 d4))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (Nat.shiftRight b7 d8)) (Nat.land b8 (Nat.shiftRight t7 d8))) (Nat.land u4 (Nat.shiftRight u7 d8))
  let q3 := Nat.land t1 (Nat.shiftRight u d2)
  let q4 := Nat.lor (Nat.land t1 (Nat.shiftRight u1 d2)) (Nat.land u1 (Nat.shiftRight t1 d2))
  let q7 := Nat.lor
    (Nat.lor (Nat.land q4 (Nat.shiftRight b3 d4)) (Nat.land b4 (Nat.shiftRight q3 d4)))
    (Nat.lor (Nat.land u2 (Nat.shiftRight t3 d4)) (Nat.land t2 (Nat.shiftRight u3 d4)))
  let q8 := Nat.lor
    (Nat.lor (Nat.land q4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight q4 d4)))
    (Nat.lor (Nat.land u2 (Nat.shiftRight t2 d4)) (Nat.land t2 (Nat.shiftRight u2 d4)))
  let r3 := Nat.lor
    (Nat.lor (Nat.land q8 (Nat.shiftRight b7 d8)) (Nat.land b8 (Nat.shiftRight q7 d8)))
    (Nat.lor (Nat.land u4 (Nat.shiftRight t7 d8)) (Nat.land t4 (Nat.shiftRight u7 d8)))
  (Nat.land u (spread15 M d r2), Nat.land u (spread15 M d r3))

private def gatherFields (M u b : Nat) : Nat → Nat → Nat → Nat → Nat → (Nat × Nat) × Nat × Nat
  | 0, a, c, aa, cc => ((a, c), aa, cc)
  | n + 1, a, c, aa, cc =>
    let w := candidateFields M u b (Nat.add n 1)
    gatherFields M u b n (Nat.lor a w.1) (Nat.lor c w.2)
      (Nat.lor aa (Nat.land a w.1)) (Nat.lor cc (Nat.land c w.2))

private lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]

private lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy

private lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz

private lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]

private lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]

private lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]

private lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]

private lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring

private lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega

private lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 216) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (338 * 2 ^ n) := tiles_bound n one_lt_338
    have h2 : tiles n (Nat.shiftLeft 1 216) < 2 ^ (338 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact pow_lt_338)
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (338 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (338 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 216)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 216)) (338 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 216) + tiles n (Nat.shiftLeft 1 216) * 2 ^ (338 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)

private def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 216)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))

private lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1

private lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (338 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (338 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (338 * 2 ^ n)) * 2 ^ (338 * 2 ^ n) := by
  set S := 338 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 216) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact pow_lt_338)
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n one_lt_338
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 216) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 216)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 216)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 216)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 216)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 216))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 216)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 216))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]

private lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb

private lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 338) (hx : x < 2 ^ (338 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 216) := by
      have : 1 ≤ Nat.shiftLeft 1 216 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 216)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 338 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (338 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 338 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (338 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 338 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 338 * j := Nat.mul_le_mul_left 338 (by omega)
      have hle : S ≤ 338 * j + y := by omega
      have hle2 : S ≤ 338 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 338 * j + y - S = 338 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 338 * j + z - S = 338 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'

-- Within a 338-bit lane choose the preferred set if it is nonempty.
private def prefer (ones M preferred backup : Nat) : Nat :=
  let flags := Nat.land ones (diffuse 8 preferred)
  let nonempty := Nat.sub (Nat.shiftLeft flags 216) flags
  Nat.lor preferred (Nat.land backup (Nat.xor M nonempty))

private def pool (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let both := gatherFields M u s.2 15 0 0 0 0
  let ones := tiles g 1
  let m2 := prefer ones M both.2.1 both.1.1
  let m3 := prefer ones M both.2.2 both.1.2
  let best := prefer ones M m2 (prefer ones M m3 u)
  let middle := Nat.land best (tiles g (Nat.shiftLeft (low 110) 53))
  let centre := Nat.land best (tiles g (Nat.shiftLeft (low 66) 75))
  prefer ones M centre (prefer ones M middle best)

-- Correctness only requires at most one chosen bit per lane. No
-- assumption on the heuristic pool enters the proof of this invariant.
private def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  firstPerLane g M (Nat.land M (pool g M s))

private lemma pickMask_props {N g : Nat} (hN : N ≤ 216) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (338 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let x := Nat.land M (pool g M s)
  have hMlt : M < 2 ^ (338 * 2 ^ g) := tiles_bound g (low_lt_338 hN)
  have hx : x < 2 ^ (338 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  refine ⟨?_, lt_of_le_of_lt Nat.and_le_left hx, ?_⟩
  · intro j w hj hlo hhi h
    exact masked_M N g hN j w hj hlo hhi (bit_and.mp (firstPerLane_sub h)).1
  · intro j y z hj hy hz hby hbz
    exact firstPerLane_uniq (by omega) hx hj hy hz hby hbz

private lemma pickMask_spec {g j : Nat} (hj : j < 2 ^ g) (s : State) :
    let pm := pickMask g (tiles g (low 216)) s
    Masked 216 g pm ∧
    ((∃ p < 216, ∀ x < 338, AtBit j pm x ↔ x = p) ∨ (∀ x < 338, ¬ AtBit j pm x)) := by
  obtain ⟨hm, _, huniq⟩ := pickMask_props (N := 216) (g := g) (by decide) s
  refine ⟨hm, ?_⟩
  by_cases hex : ∃ p < 216, AtBit j (pickMask g (tiles g (low 216)) s) p
  · left
    obtain ⟨p, hp, hbp⟩ := hex
    refine ⟨p, hp, fun x hx => ⟨fun hbx => ?_, fun h => h ▸ hbp⟩⟩
    have hx216 : x < 216 := by
      by_contra hge
      exact hm j x hj (by omega) hx hbx
    exact huniq j x p hj hx216 hp hbx hbp
  · right
    intro x hx hbx
    have hx216 : x < 216 := by
      by_contra hge
      exact hm j x hj (by omega) hx hbx
    exact hex ⟨x, hx216, hbx⟩

def closed (g size M : Nat) (s : State) : Bool :=
  let clashes := Nat.land (Nat.land s.1 s.2) M
  let roots := Nat.land (tiles g 1) (low (Nat.mul 338 size))
  Nat.beq (Nat.land (diffuse 8 clashes) roots) roots

lemma closed_false {N : Nat} (hN : N ≤ 216) {c j g n s}
    (hj : j < 2 ^ g) (hj' : j < n) (hs : Valid N c j s) :
    closed g n (tiles g (low N)) s ≠ true := by
  intro h
  have hh := Nat.eq_of_beq_eq_true h
  have hroot : Bit (Nat.land (tiles g 1) (low (Nat.mul 338 n))) (338 * j) := by
    apply bit_and.mpr
    refine ⟨?_, bit_low.mpr (by change 338 * j < 338 * n; omega)⟩
    exact (tile_bit g (m := 1) (x := 0) one_lt_338 hj (by decide)).mpr (by rfl)
  rw [← hh] at hroot
  obtain ⟨x, hx, hc⟩ := (diffuse_bit 8 _ _).mp (bit_and.mp hroot).1
  obtain ⟨colors, mask⟩ := bit_and.mp hc
  have hx' := bit_low.mp ((tile_bit g (low_lt_338 hN) hj (show x < 338 by omega)).mp mask)
  obtain ⟨hr, hb⟩ := bit_and.mp colors
  exact Bool.noConfusion ((hs.1 x hx' hr).symm.trans (hs.2 x hx' hb))


lemma join_left338 {N c b j n a d} (hN : N ≤ 216) (hj : j < n) (h : Fact N c b j a) :
    Fact N c b j (joinBits (Nat.mul 338 n) a d) :=
  fun x hx hb => h x hx ((join_lo (by change 338 * j + x < 338 * n; omega : 338 * j + x < Nat.mul 338 n)).mp hb)

lemma join_right338 {N c b j n a d} (h : Fact N c b j d) :
    Fact N c b (n + j) (joinBits (Nat.mul 338 n) a d) := by
  intro x hx hb
  have he := (join_hi (by change 338 * n ≤ 338 * (n + j) + x; omega : Nat.mul 338 n ≤ 338 * (n + j) + x)).mp hb
  change Bit d (338 * (n + j) + x - 338 * n) at he
  exact h x hx (by simpa [AtBit, show 338 * (n + j) + x - 338 * n = 338 * j + x by omega] using he)

lemma masked_join_sz {N g sz a b : Nat} (hsz : sz ≤ 2 ^ g) (ha : Masked N g a) (hb : Masked N g b) :
    Masked N (g + 1) (joinBits (Nat.mul 338 sz) a (Nat.land b (low (Nat.mul 338 sz)))) := by
  intro j x _hj hlo hhi h
  by_cases hj0 : j < sz
  · exact ha j x (lt_of_lt_of_le hj0 hsz) hlo hhi ((join_lo (by change 338 * j + x < 338 * sz; omega)).mp h)
  · have he := (join_hi (by change 338 * sz ≤ 338 * j + x; omega)).mp h
    change Bit (Nat.land b (low (Nat.mul 338 sz))) (338 * j + x - 338 * sz) at he
    obtain ⟨hb1, hlow⟩ := bit_and.mp he
    have hlt_cut : 338 * j + x - 338 * sz < 338 * sz := by
      have := bit_low.mp hlow
      simpa using this
    have hj1 : j - sz < sz := by omega
    rw [show 338 * j + x - 338 * sz = 338 * (j - sz) + x by omega] at hb1
    exact hb (j - sz) x (lt_of_lt_of_le hj1 hsz) hlo hhi hb1

structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

def ceilLog2 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, sz =>
    match Nat.ble sz 1 with
    | true => 0
    | false => Nat.add 1 (ceilLog2 k (Nat.shiftRight (Nat.add sz 1) 1))

def compact : Nat → Nat → State → Block
  | _, 0, _ => ⟨0, 0, 0, 0⟩
  | 0, _ + 1, s =>
    let rj := Nat.land s.1 (low 216)
    let bj := Nat.land s.2 (low 216)
    match Nat.beq (Nat.land rj bj) 0 with
    | false => ⟨0, 0, 0, 0⟩
    | true => ⟨1, rj, bj, 0⟩
  | g + 1, sz + 1, s =>
    let n := sz + 1
    let half := Nat.shiftLeft 1 g
    match Nat.ble n half with
    | true => compact g n s
    | false =>
      let cut := Nat.shiftLeft 338 g
      let l := compact g half (Nat.land s.1 (low cut), Nat.land s.2 (low cut))
      let r := compact g (Nat.sub n half) (Nat.shiftRight s.1 cut, Nat.shiftRight s.2 cut)
      let off := Nat.mul 338 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, 0⟩

lemma compact_cover {c : Nat → Bool} :
    ∀ g sz j s, j < sz → sz ≤ 2 ^ g → Valid 216 c j s →
      ∃ j' < (compact g sz s).size,
        Valid 216 c j' ((compact g sz s).red, (compact g sz s).blue) := by
  have hN : 216 ≤ 216 := by decide
  intro g
  induction g with
  | zero =>
    intro sz j s hjsz hsz hs
    cases sz with
    | zero => omega
    | succ sz' =>
      have hj0 : j = 0 := by omega
      subst hj0
      unfold compact
      dsimp only
      let rj := Nat.land s.1 (low 216)
      let bj := Nat.land s.2 (low 216)
      have hvr : Fact 216 c true 0 rj := fact_and_left hs.1
      have hvb : Fact 216 c false 0 bj := fact_and_left hs.2
      cases hcl : Nat.beq (Nat.land (Nat.land s.1 (low 216)) (Nat.land s.2 (low 216))) 0
      · exfalso
        have hne : Nat.land rj bj ≠ 0 := fun hz => by
          change Nat.beq (Nat.land rj bj) 0 = false at hcl
          rw [hz] at hcl
          exact Bool.noConfusion hcl
        have hex : ∃ x, Bit (Nat.land rj bj) x := by
          by_contra! hall
          apply hne
          apply Nat.eq_of_testBit_eq
          intro k
          simp only [Nat.zero_testBit]
          cases hk : (Nat.land rj bj).testBit k
          · rfl
          · exact False.elim (hall k hk)
        obtain ⟨x, hxb⟩ := hex
        obtain ⟨hrx, hbx⟩ := bit_and.mp hxb
        have hx216 : x < 216 := bit_low.mp (bit_and.mp hrx).2
        have hrx0 : AtBit 0 rj x := by unfold AtBit; rwa [Nat.mul_zero, Nat.zero_add]
        have hbx0 : AtBit 0 bj x := by unfold AtBit; rwa [Nat.mul_zero, Nat.zero_add]
        exact Bool.noConfusion ((hvr x hx216 hrx0).symm.trans (hvb x hx216 hbx0))
      · dsimp only
        exact ⟨0, Nat.zero_lt_succ 0, hvr, hvb⟩
  | succ g ih =>
    intro sz j s hjsz hsz hs
    cases sz with
    | zero => omega
    | succ sz' =>
      unfold compact
      dsimp only
      cases hle : Nat.ble (sz' + 1) (Nat.shiftLeft 1 g)
      · dsimp only
        have hgt : 2 ^ g < sz' + 1 := by
          by_contra! hh
          have hb : Nat.ble (sz' + 1) (Nat.shiftLeft 1 g) = true :=
            Nat.ble_eq_true_of_le (by rwa [diffuse_shift_eq])
          rw [hb] at hle
          exact Bool.noConfusion hle
        by_cases hjh : j < 2 ^ g
        · obtain ⟨j', hj', hv'⟩ := ih (Nat.shiftLeft 1 g) j
            (Nat.land s.1 (low (Nat.shiftLeft 338 g)), Nat.land s.2 (low (Nat.shiftLeft 338 g)))
            (by rwa [diffuse_shift_eq]) (by rw [diffuse_shift_eq])
            ⟨fact_and_left hs.1, fact_and_left hs.2⟩
          exact ⟨j', lt_of_lt_of_le hj' (Nat.le_add_right ..),
            join_left338 hN hj' hv'.1, join_left338 hN hj' hv'.2⟩
        · let j2 := j - 2 ^ g
          have hj2 : j2 < Nat.sub (sz' + 1) (Nat.shiftLeft 1 g) := by
            rw [diffuse_shift_eq]
            change j - 2 ^ g < sz' + 1 - 2 ^ g
            omega
          have hsub_le : Nat.sub (sz' + 1) (Nat.shiftLeft 1 g) ≤ 2 ^ g := by
            rw [diffuse_shift_eq]
            change sz' + 1 - 2 ^ g ≤ 2 ^ g
            rw [Nat.pow_succ] at hsz
            omega
          have hv2 : Valid 216 c j2 (Nat.shiftRight s.1 (Nat.shiftLeft 338 g), Nat.shiftRight s.2 (Nat.shiftLeft 338 g)) := by
            constructor
            · intro x hx hb
              have hb' : Bit s.1 (338 * j2 + x + Nat.shiftLeft 338 g) := bit_down.mp hb
              rw [tiles_shift_eq, show 338 * j2 + x + 338 * 2 ^ g = 338 * j + x by omega] at hb'
              exact hs.1 x hx hb'
            · intro x hx hb
              have hb' : Bit s.2 (338 * j2 + x + Nat.shiftLeft 338 g) := bit_down.mp hb
              rw [tiles_shift_eq, show 338 * j2 + x + 338 * 2 ^ g = 338 * j + x by omega] at hb'
              exact hs.2 x hx hb'
          obtain ⟨j', hj', hv'⟩ := ih (Nat.sub (sz' + 1) (Nat.shiftLeft 1 g)) j2 _ hj2 hsub_le hv2
          exact ⟨_ + j', Nat.add_lt_add_left hj' _,
            join_right338 hv'.1, join_right338 hv'.2⟩
      · dsimp only
        have hn : sz' + 1 ≤ 2 ^ g := by
          have := Nat.le_of_ble_eq_true hle
          rwa [diffuse_shift_eq] at this
        exact ih (sz' + 1) j s hjsz hn hs

def probeClose (r2 : Nat) : Nat → Nat → Nat → Nat → State → Bool
  | 0, g, sz, rStep, s =>
    let M := tiles g (low 216)
    closed g sz M (advance M rStep s)
  | d + 1, g, sz, rStep, s =>
    let M := tiles g (low 216)
    let s1 := advance M rStep s
    let f := compact g sz s1
    match Nat.beq f.size 0 with
    | true => true
    | false =>
      let gf := ceilLog2 12 f.size
      let Mf := tiles gf (low 216)
      match Nat.ble f.size (Nat.shiftLeft 1 gf) with
      | false => false
      | true =>
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        let pm := pickMask gf Mf sf
        let cut := Nat.mul 338 f.size
        probeClose r2 d (Nat.add gf 1) (Nat.mul 2 f.size) r2
          (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
           joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut)))

lemma probeClose_false {c : Nat → Bool} (hn : ¬ Goal 216 c) (r2 : Nat) :
    ∀ d g sz rStep j s, j < sz → sz ≤ 2 ^ g → ValidM 216 c g j s →
      probeClose r2 d g sz rStep s ≠ true := by
  intro d
  induction d with
  | zero =>
    intro g sz rStep j s hjsz hsz hs
    have hN : 216 ≤ 216 := by decide
    have hjg : j < 2 ^ g := lt_of_lt_of_le hjsz hsz
    exact closed_false hN hjg hjsz (advance_sound hN hjg hn rStep s hs).1
  | succ d ih =>
    intro g sz rStep j s hjsz hsz hs h
    have hN : 216 ≤ 216 := by decide
    have hjg : j < 2 ^ g := lt_of_lt_of_le hjsz hsz
    let s1 := advance (tiles g (low 216)) rStep s
    have hs1 : ValidM 216 c g j s1 := advance_sound hN hjg hn rStep s hs
    obtain ⟨jf, hjf, hvf⟩ := compact_cover g sz j s1 hjsz hsz hs1.1
    let f := compact g sz s1
    change jf < f.size at hjf
    unfold probeClose at h
    dsimp only at h
    cases hz : Nat.beq f.size 0
    · rw [hz] at h
      let gf := ceilLog2 12 f.size
      cases hle_b : Nat.ble f.size (Nat.shiftLeft 1 gf)
      · rw [hle_b] at h; exact Bool.noConfusion h
      · rw [hle_b] at h
        have hfsz : f.size ≤ 2 ^ gf := by
          have := Nat.le_of_ble_eq_true hle_b
          rwa [diffuse_shift_eq] at this
        let Mf := tiles gf (low 216)
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        have hsf : ValidM 216 c gf jf sf :=
          ⟨⟨fact_and_left hvf.1, fact_and_left hvf.2⟩, masked_and_M hN, masked_and_M hN⟩
        obtain ⟨hmpm, hcases⟩ := pickMask_spec (g := gf) (j := jf) (lt_of_lt_of_le hjf hfsz) sf
        let pm := pickMask gf Mf sf
        let cut := Nat.mul 338 f.size
        have hmL : Masked 216 (gf + 1) (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut))) :=
          masked_join_sz hfsz (masked_or hsf.2.1 hmpm) hsf.2.1
        have hmR : Masked 216 (gf + 1) (joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
          masked_join_sz hfsz hsf.2.2 (masked_or hsf.2.2 hmpm)
        have hsz' : Nat.mul 2 f.size ≤ 2 ^ (gf + 1) := by
          change 2 * f.size ≤ 2 ^ (gf + 1)
          rw [Nat.pow_succ]; omega
        rcases hcases with ⟨p, hp, hpiff⟩ | hemp
        · cases hcp : c p with
          | true =>
            have hfpm : Fact 216 c true jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            have hvL : Valid 216 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                       joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_left338 hN hjf (fact_or hsf.1.1 hfpm), join_left338 hN hjf hsf.1.2⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
          | false =>
            have hfpm : Fact 216 c false jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            let j2 := f.size + jf
            have hvR : Valid 216 c j2 (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                        joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_right338 (fact_and_left hsf.1.1), join_right338 (fact_and_left (fact_or hsf.1.2 hfpm))⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 j2 _ (by change f.size + jf < 2 * f.size; omega) hsz' ⟨hvR, hmL, hmR⟩ h
        · have hfpm : Fact 216 c true jf pm := fun x hx hbx => False.elim (hemp x (by omega) hbx)
          have hvL : Valid 216 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                     joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
            ⟨join_left338 hN hjf (fact_or hsf.1.1 hfpm), join_left338 hN hjf hsf.1.2⟩
          exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
    · have hf0 : f.size = 0 := Nat.eq_of_beq_eq_true hz
      change jf < f.size at hjf
      omega

def leaf (s : State) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩

def decChPt (palCh c : Nat) : Nat × Nat :=
  let t := Nat.land c 3
  match Nat.beq t 0 with
  | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.land (Nat.shiftRight c 2) 3))) 255, 4)
  | false =>
    match Nat.beq t 1 with
    | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.add 4 (Nat.land (Nat.shiftRight c 2) 15)))) 255, 6)
    | false =>
      match Nat.beq t 2 with
      | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.add 20 (Nat.land (Nat.shiftRight c 2) 31)))) 255, 7)
      | false =>
        match Nat.beq (Nat.land (Nat.shiftRight c 2) 1) 0 with
        | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.add 52 (Nat.land (Nat.shiftRight c 3) 63)))) 255, 9)
        | false => (Nat.land (Nat.shiftRight c 3) 255, 11)

def decNcPt (palNc c : Nat) : Nat × Nat :=
  let t := Nat.land c 3
  match Nat.beq t 0 with
  | true => (Nat.land (Nat.shiftRight palNc (Nat.mul 8 (Nat.land (Nat.shiftRight c 2) 15))) 255, 6)
  | false =>
    match Nat.beq t 1 with
    | true => (Nat.land (Nat.shiftRight palNc (Nat.mul 8 (Nat.add 16 (Nat.land (Nat.shiftRight c 2) 31)))) 255, 7)
    | false =>
      match Nat.beq t 2 with
      | true => (Nat.land (Nat.shiftRight palNc (Nat.mul 8 (Nat.add 48 (Nat.land (Nat.shiftRight c 2) 63)))) 255, 8)
      | false => (Nat.land (Nat.shiftRight c 2) 255, 10)

def collect4 (palCh palNc : Nat) : Nat → Nat → State → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true =>
      let ps := decNcPt palNc (Nat.shiftRight code 1)
      let bit := Nat.shiftLeft 1 ps.1
      let r := collect4 palCh palNc h (Nat.shiftRight code (Nat.add 1 ps.2)) (s.1, Nat.lor s.2 bit)
      ⟨Nat.add 1 r.size, joinBits 338 (Nat.lor s.1 bit) r.red, joinBits 338 s.2 r.blue, r.tailCode⟩
    | false =>
      match Nat.beq (Nat.land (Nat.shiftRight code 1) 1) 0 with
      | true =>
        let ps := decChPt palCh (Nat.shiftRight code 2)
        let bit := Nat.shiftLeft 1 ps.1
        ⟨2, joinBits 338 (Nat.lor s.1 bit) s.1, joinBits 338 s.2 (Nat.lor s.2 bit),
         Nat.shiftRight code (Nat.add 2 ps.2)⟩
      | false =>
        let ps := decNcPt palNc (Nat.shiftRight code 3)
        let bit := Nat.shiftLeft 1 ps.1
        let nextCode := Nat.shiftRight code (Nat.add 3 ps.2)
        match Nat.beq (Nat.land (Nat.shiftRight code 2) 1) 0 with
        | true =>
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 bit, s.2)
          let r := collect4 palCh palNc h l.tailCode (s.1, Nat.lor s.2 bit)
          let off := Nat.mul 338 l.size
          ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, r.tailCode⟩
        | false =>
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 bit, s.2)
          let off := Nat.mul 338 l.size
          ⟨Nat.add l.size 1, joinBits off l.red s.1, joinBits off l.blue (Nat.lor s.2 bit), l.tailCode⟩

lemma set_color {N c b p m} (h : Fact N c b 0 m) (hp : c p = b) :
    Fact N c b 0 (Nat.lor m (Nat.shiftLeft 1 p)) := by
  intro x hx he
  rcases bit_or.mp he with h1 | h2
  · exact h x hx h1
  · have e : p = x := by
      change (1 <<< p).testBit (338 * 0 + x) = true at h2
      simpa [Nat.shiftLeft_eq, Nat.testBit_two_pow] using h2
    exact e ▸ hp

lemma collect4_cover {palCh palNc c} (h code : Nat) (s : State) (hs : Valid 216 c 0 s) :
    let z := collect4 palCh palNc h code s
    ∃ j < z.size, Valid 216 c j (z.red, z.blue) := by
  have hN : 216 ≤ 216 := by decide
  induction h generalizing code s with
  | zero => exact ⟨0, Nat.zero_lt_succ _, hs⟩
  | succ h ih =>
    unfold collect4
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · cases hb1 : Nat.beq (Nat.land (Nat.shiftRight code 1) 1) 0
      · dsimp only
        let ps := decNcPt palNc (Nat.shiftRight code 3)
        let nextCode := Nat.shiftRight code (Nat.add 3 ps.2)
        cases hb2 : Nat.beq (Nat.land (Nat.shiftRight code 2) 1) 0
        · -- RIGHT_LEAF
          dsimp only
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2)
          cases hp : c ps.1 with
          | true =>
            obtain ⟨j, hj, hv⟩ := ih nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2) ⟨set_color hs.1 hp, hs.2⟩
            exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..), join_left338 hN hj hv.1, join_left338 hN hj hv.2⟩
          | false =>
            exact ⟨l.size + 0, Nat.add_lt_add_left (Nat.zero_lt_succ _) l.size,
              join_right338 hs.1, join_right338 (set_color hs.2 hp)⟩
        · -- BOTH_INT
          dsimp only
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2)
          cases hp : c ps.1 with
          | true =>
            obtain ⟨j, hj, hv⟩ := ih nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2) ⟨set_color hs.1 hp, hs.2⟩
            exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..), join_left338 hN hj hv.1, join_left338 hN hj hv.2⟩
          | false =>
            obtain ⟨j, hj, hv⟩ := ih l.tailCode (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
            exact ⟨l.size + j, Nat.add_lt_add_left hj l.size, join_right338 hv.1, join_right338 hv.2⟩
      · -- CHERRY
        dsimp only
        let ps := decChPt palCh (Nat.shiftRight code 2)
        cases hp : c ps.1 with
        | true =>
          have h0 : 0 < 1 := Nat.zero_lt_succ 0
          exact ⟨0, by decide,
            join_left338 (n := 1) hN h0 (set_color hs.1 hp),
            join_left338 (n := 1) hN h0 hs.2⟩
        | false =>
          exact ⟨1 + 0, by decide,
            join_right338 (n := 1) hs.1,
            join_right338 (n := 1) (set_color hs.2 hp)⟩
    · -- LEFT_LEAF
      dsimp only
      let ps := decNcPt palNc (Nat.shiftRight code 1)
      cases hp : c ps.1 with
      | true =>
        have h0 : 0 < 1 := Nat.zero_lt_succ 0
        exact ⟨0, by change 0 < 1 + _; omega,
          join_left338 (n := 1) hN h0 (set_color hs.1 hp),
          join_left338 (n := 1) hN h0 hs.2⟩
      | false =>
        obtain ⟨j, hj, hv⟩ := ih (Nat.shiftRight code (Nat.add 1 ps.2)) (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
        exact ⟨1 + j, Nat.add_lt_add_left hj 1,
          join_right338 (n := 1) hv.1,
          join_right338 (n := 1) hv.2⟩

def Impossible (s : State) : Prop :=
  ∀ c, ¬ Goal 216 c → Valid 216 c 0 s → False

def reject4 (palCh palNc d g r1 r2 height code : Nat) (s : State) : Bool :=
  let z := collect4 palCh palNc height code s
  let M := tiles g (low 216)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => probeClose r2 d g z.size r1 (Nat.land z.red M, Nat.land z.blue M)

lemma of_check4 {palCh palNc d g r1 r2 height code : Nat} {s : State}
    (h : reject4 palCh palNc d g r1 r2 height code s = true) : Impossible s := by
  intro c hn hs
  have hN : 216 ≤ 216 := by decide
  obtain ⟨j, hj, hv⟩ := collect4_cover (palCh := palCh) (palNc := palNc) height code s hs
  unfold reject4 at h
  dsimp only at h
  cases hsz : Nat.ble (collect4 palCh palNc height code s).size (Nat.shiftLeft 1 g)
  · rw [hsz] at h; exact Bool.noConfusion h
  · rw [hsz] at h
    have hle : (collect4 palCh palNc height code s).size ≤ 2 ^ g := by
      have := Nat.le_of_ble_eq_true hsz
      rwa [diffuse_shift_eq] at this
    have hvm : ValidM 216 c g j
        (Nat.land (collect4 palCh palNc height code s).red (tiles g (low 216)),
         Nat.land (collect4 palCh palNc height code s).blue (tiles g (low 216))) :=
      ⟨⟨fact_and_left hv.1, fact_and_left hv.2⟩, masked_and_M hN, masked_and_M hN⟩
    exact probeClose_false hn r2 d g _ r1 j _ hj hle hvm h

lemma splitAt (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) :
    Impossible (r, b) := by
  intro c hn hs
  cases hp : c p with
  | true => exact hl c hn ⟨set_color hs.1 hp, hs.2⟩
  | false => exact hr c hn ⟨hs.1, set_color hs.2 hp⟩



def initR : Nat := 0x200000180000000000000000000000000
def initB : Nat := 0x0

def palCh0 : Nat := 0x2529b5ab302f2da63231a85399a757a4a2369ea5a0599c9f9834a3445d337da15f633b5e3a6d613e8b49385b40375035459d6c653d6b6f3f8a719042874b8573513c3983756091968f4c8d957b8997549358887c79774762924152947f435c6e64564e864a80488c7046785a7a84766a727e828e
def palNc0 : Nat := 0x2ca832a62fa436992da23153a7a09e349c9844599fa53aa33e8a57385e428b335d3b40a19037639d50966c5f3c493f6d454c7d92613539875b3d8f956f8d94914b716b97886585517386834a4e7b93478052417c48756258607989548c43466e5c6477567f7a8e5a847678706a727e82

private theorem s (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) : Impossible (r, b) :=
  splitAt p hl hr

private theorem k (d g height code : Nat) {st : State}
    (h : reject4 palCh0 palNc0 d g 4 4 height code st = true) : Impossible st :=
  of_check4 h

private lemma not_goal216 {c : Nat → Bool}
    (noRed : ∀ a d : Nat, 0 < d → a + 2 * d < 216 → ¬ ∀ t ≤ 2, c (a + t * d) = true)
    (noBlue : ∀ a d : Nat, 0 < d → a + 14 * d < 216 → ¬ ∀ t ≤ 14, c (a + t * d) = false) :
    ¬ Goal 216 c := by
  rintro ⟨b, a, d, hd, hlt, hall⟩
  cases b with
  | true =>
    simp only [↓reduceIte] at hlt hall
    exact noRed a d hd hlt (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
    exact noBlue a d hd hlt (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))

private lemma closed_to_case (hclosed : Impossible (initR, initB)) :
    OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H4_R9.H3 := by
  intro c _ _ h104 _ _ _ _ _ _ h129 _ h103 noRed noBlue
  apply hclosed c (not_goal216 noRed noBlue)
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 103 ∨ i.val = 104 ∨ i.val = 129 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with rfl | rfl | rfl
    · exact h103
    · exact h104
    · exact h129
  · intro x _ h
    simp [initB, AtBit, Bit] at h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 85 (s 115 (s 118 (k 6 8 15 0xa9a47a2484d0eb7db37e17e6c84315a97d2b77d19d744855f33aea69b3433354b28add19d7645668bad667290075a364f5299daea949916e5ca65215a3f457e8e53a22b05f2e5ee8dcc069c5680366ccd948ac9ad76a479ad2105e2f455a30b7cca4d845f64f8f415a5434f0a0b4675d4d3668954e10df3a0ebc1aa4ef7db854445d565ce06e9779b47ea5b99b3658a22d1a779125655a65f265ca9eb0ba505cb9932a3ad49a972a135475983e53449cc1ab3f49502a4c2f7db15b64ab46f9d0033ac1538a4a20045f8f52979576a44b90cf135c875e179769849d66ce129555cb3 (by decide +kernel)) (s 86 (k 6 8 14 0x12b34d97075b650ea93638e06a96664b558cb629c1d6eae206cc35acc0cb82e1d6d9704a8381e332a75b4c52c8dc5176264bb3dcf82e6d69cd86a05afa0ca9679b2b22b3449926841c1d6eb42f5a75a94d66ad233754a6d7d70354ca95341bf5b2bd39582ed5b332ae5559aa5cc32a482072985367a199d16cb244105dd7eb463cd6acaf2505c21e07e5a2972ab757055145cd1e164baa435e8cccb99a60b48a592e299159f8c9695c10d0685d4df48ed5a2d729366871b3365b64218ed1bc18e16f2e42e8caf19d61356992837507471595e354e538e0603 (by decide +kernel)) (s 131 (k 6 8 15 0xfce2458ed3afb2f455a8ce07890d6281e28b44d1529c8d6b7dac5e76b77c239aa4e26957fcc123e00275bdea1d691fa08754d33d922e0016e59cd239648b959a22b26598498ceb94ca48b0747030580410b718ad22952bc860b656a47cd3c521a176a850b35a57f9423ee149aa571cd7a502f54f9f971ed25246d97120870341828102a92cb23f1320ce75ca41b24e74503f1a2476d2a5764458ed3acb9865d209916524dc9964c1002f1440ad7cde858d609a2720c98c84041ca539448445acd3e48d3e1d63b6c9164724c6895cb3 (by decide +kernel)) (s 111 (k 6 7 12 0xc9a597bc0989e2a97e9a243c1f158a0e2b53863a2f18650bb543b37f12c6ac49e2e40b6928381d2c9cc965079502fc6eaa4e10bd26892f81ad173fc380acb2e3c11719b3c15ca03d78a66069ddb88424d0764d0696494c6040d90140f8b84a073dd606dcc12cca2c3207d2b831cd10b3492a05ad66a2d1384b9723019b3 (by decide +kernel)) (s 96 (k 6 8 14 0x1f69539e12a5d4e195605e44f5bedf23638c16e861b0445cd372d92e206c9cc8f585e3360a2bd1b059592cd1eb6b47033c833732cc4b97a3598dc81237acf3214f45b2cd8b4adf269967e149d6cf2d8d455bed1268518ad324d3192cb5be38a65f2ecb8ccab4592e95237ac56c2a932a849b37198e172b4b9a74824cb30bb45cf460c25cb6c8d296a4c159419ed32912548d134a15f932ac8773716c2d2ad0b5caf8cc70b5a92bc5aa9f1aa56b818237c97854ad329912795c2b8f1a34c916e5837452e6cd0550956397492ad0db4d9f8d52e45cd52546c7185603 (by decide +kernel)) (s 106 (k 6 8 17 0x3a60785274f861b44d4c34f8d485c2569c78e598264b23da9c7cb8e58f5c0fcb2db0789a95cf92ce26a1d9bdadaa57aa85f8966d5867143ba62b81c1624fb32a54c1223d0d1152b937a7f9e2fc8d7aae4dab41af4d5212c6ad0b9596e45e361a43469e5caa5028a9acda51a056f4e0773538b3659b666b224acab8483aa9c6ade90ec36d9277a72c153cd003d2d6cce95cad83b706df246f901cf3f4e50924ec404c5705c0cd241e90e85b641018ad7ac18222fc7a3d59a7842dc82b5c0fe34222d15bdb2a5ca689e9cb70ccd336c9a9392d332500b5c65eb819b374ca544d773539296be6b43acd0ab6397aa84e36667b43281c3d71a05694f4c1703f4a160d0201a1dc44d1a156ca9482f191764e92647a5bf55c64baae5aa4c854f4e16b21a93 (by decide +kernel)) (s 81 (k 6 7 10 0x4d11ad70e5baa1e4375464b2063b4010c50200ccdaba540a485059e4052d3262d226eae40b659bd703f2c17a6aa52085a0d46f045cd32792182f5c0f466904b95f359bb4aae1cb91da92b96f5a6d248560213b5d2d7a0bd1845a1cb21a93 (by decide +kernel)) (k 6 8 13 0x45b0921e2d2044959ed41bf5c0f16a2a1db98248e55e29ce6b5491cbbf8c4af3640c099945d8d6629e12f5bcda9aa422d58eb35cd33495693169937db37ca599d4d2bd4845b9765ca6696b556a59b2c5390ed5ad598ed0a11605bcd34a1d4a6b056989dadef22d2bd1a43489ebe90a855c6747a374424ab4add6b569342a54a59b5a172995326ea7c223cbd2d7c5d93219d3448656910ac334590d451bf8ec8e5ab37dae7a5296a9dca57b942d48894164cfbee52f42faeb2645ac87b981af91266c0a76a94e921ed645be41d18650450934501b325f14a83548922bdae95ce4ab5f8327034d8a5c0e0b (by decide +kernel))))))))) (s 131 (s 87 (s 118 (k 6 7 12 0x3d47ba0224a21b37b916d21db7957a8bc782279ba8f047a6d9c329fac8d46881a6c4d5fa992dba57859e56934103b4856d11b2d22fc998d4123588464535a8da1d16490572eb4d46c55a88e46d111794fd47b916252baa6f92202cab (by decide +kernel)) (k 6 9 14 0xc4e244717aa21b9e2445168b2772f998afd78a33c742026238cc97b53a709e3e88c6a306069108e2e1a2c86910842cd9c2a4ddae115d2de02362c0b45d5b2c56d121016096ef6a9cc92dc0290b5da6f80490e906735fe4688503a192c0066b62e54c7a4d385a14d72b0306e8e4d5b347a2a79916609b3a2c4683648de3b6ca81834c0d06448a0b15179990dced4aba16230e74b4a83e3e976b55057ac19c6689081344e4a3606f5a8d167124d4a393855a65289ba58988e476a2211e40cc25317e5b0d7a6aa1debe97eb34d5814244404aa1094a11c32a60babb5c291084a9195609a78ee4c11afd5af1e62136cded7db107ea82dba578596729b48116c07e1a8f34a91d287268c745ca4c8f9104405bd5b7a22ae5b614074de982c52010d5a1643 (by decide +kernel))) (s 97 (k 6 8 12 0x256698f365a50a5668c6c423a56af47e082d5a3b2d108d99d2ad09c8b41fa443f106bd0d835dd6c9322cc6c5e812906e93108d12f7c11f96ab454c8bc2d92835e875bf2a6a0d7a59329a4d5a645956cb05c8f526c395c005db6a244307ae13dab461ad6458ed314044a58675a0d8bdd6f17cac4dd681304ad008d5f1234c49b3324ed52709d6956c37e7a304d04a4ce1ee5c32930c52625c71663050660a94c59652a12a4d86a3 (by decide +kernel)) (s 92 (k 6 8 14 0x394c32447e7a8d3c8571485e76b122949f64ab618ab928c56682347e963e8a1b641880951bf17a3495199560ed69c110834e67b68b64d042703354564ade1543360172a8dc2b5315da88d862aa38680138da065ab0f46fce9476c8b2418ed5a12c8f478aa30540232c9841200b75b642bd569e60b4269952744c322cd44229810cb434e7cb0189168684e57b3032205884745a1073 (by decide +kernel)) (s 112 (s 114 (k 6 7 13 0x74dcce7334d93484cc1d2ec4d46a54256b860bd40e8ba4e57a4ed7636f96372824e475b7386926604e46f528b03d093d5a947bd15321bc76ad89e173b4698bed6ad1206d1a8174e1605f39195669c3c7ba5591b2f5031db2b0086b561723cda45856588e1caf1dc7c586d1db2b64794c1b27069266f404d0b (by decide +kernel)) (k 6 8 16 0x13b68f1ee85c2115b64f14470c16694042161cd169d10a178737a2db89c1dbeb23063728ec4c055398ed6014d6b1da7364032f943f496da2d860b173582589c60a75d0836df384d74be9be74588d99eacd7b22591347a02d52632c96de3837daa5bc791d17536e6a71e84ca3f8734d86e9b24177a5ae02322cd66889427a91caf0a5af588cd41bba46b04c3542616b4e6eb7497ddb827e196dc2c0618b9ad12852769adc42939b31db22fbfe50819d0c130c5834585c484f5fa50afb91313d08cf982644d2b6dd04614c13aa0c7a4291cd1c703 (by decide +kernel))) (s 122 (k 6 8 14 0x2b69e5c18df6833b4c842e0bb7803147859278a8976b14802e565569a726a4e4a0ac5d699cd9ac19e8cd33782ad75be6a8ba5bf930b4d39b0d99dabe40bcac8d880b7489d38e01620a5ae6909fa669a6e24ab5ad86e93e272d2b4e6a5669867b4e6ad371340cf46fcd94435fa4ca8534493e6e24992589afd23256992589c63cdd321880bf54274f57be7091e8e06737e817d4d42659240dc9bcd814ba426ec442c461cd12a35cb54881e653457e6170e12621659b4e538787d942e19c8d95e1da786537cd528934f5fa7ea741e7f9804c42fa9c6db4b948de1e172b6077ce46432ce578478941c91e24c81ccce8cc60c8dca787d2d4e1d149d6d2ad860991681c62ceb (by decide +kernel)) (s 132 (k 6 7 11 0x34d428ca100b5db14e96260c15a846cfcb7dbc5c01949e3d486351e678b33c5c3ccf118d4691256d6a352a578bf51e2561749ecd5351a6189a9391a110d16686859e2d0856fa81f9358894b4f8b39aa4d0a478973f13c12bc00cf467969b03658a8005c64a9486319a844ad8b (by decide +kernel)) (s 82 (k 6 8 14 0xb5426ac02202c869f0f6e24eb7afcbe584c002de6ad73e49c8f8074f5e8ed492746562f1484ce6c52932a3ad525482a2425a937526d37b28c526c4ed508a48af5395e95698115645b0f1364c1f6bed6383302714578b6b09526c3b1a63660131351d4d3ef044601426088c2a63b61b8ed9ab66d6c3d4792321a3c6278592d84f0e8b15c3c8918bb4084cd96d87534cab5c8dc3e0845a3276d5704b9326723ecf661254da985a3189ea911d456a4e156f3a75a044de5609917015214579a8cb04f0b4615643 (by decide +kernel)) (k 6 8 15 0x921b07223af2db207cadcafc24e23d1a2700ed10fcc769d70d1e953422d87535a94421aa44a72704cdf64dac36c6d3a22b22d3618223864364a2f011877a5d4c0300ac4c47e5c2d4562c0b81bc4c4e02702d1f2ed7325a6698ed22f861f1b59844ab5569308be1d171b48909b0c54f9eb85d6de3d178340b871783488e68d7135184c6270d4990c17c9ef4593c25f9024e63868c468a05190618d46336d549c00be53a83a1362f976beae0326c906013f7a5a0c2266679e1e9516097ee7484d860f1f56f093a93078716438ad140fd1a8c83829d7e5a2f09389f46095a3f7acda985a76422c76e24c675b0c1566a97e12360432ad6b (by decide +kernel))))))))) (s 83 (s 99 (k 6 8 12 0x15d1ab448352959a3ca963b52b476a05daa7187e9a2519d365b414b55074bb9a66d5c069b2da56a52ed50674f72979d781aa7a0a2d968572943a91726b8262387b25ca0b52ae5ca80f46596ef034ab52e55bba70030cebecb93ad260d0b9ad69e06b9329737c9a746016b61bad264115234da81da60c4e4d9255a9783c5004b6103170a0b459e249bb539352e5655393483a19e6cee5f32a78b311873 (by decide +kernel)) (s 96 (k 6 8 15 0x55b422f1094c704b39590cb22ab5e8c380b584823e38381b94adb6c0c09527e581b5c34df02530ea9a73a56210431d0a1cb64a8d023c6aba1c6835cf90c5434ce5e208fa0b9f168b83cfc573f00824c84ad4b459a2508d1aa7292286097146b90b844cd552e5e5344ad361b73a511e7a2440d10db20cd19276a06c8d4b7ce81e0844ad391ae5c7844d870910698bc48d3138cab3534b967b5d895a9e4af497d011a334a9f23499f834bb1cb61c8d5a59ab4e590d49a8d350e77344537ecb578980b5cae0f466a5cf0e4db56bc0c385ca73df255a096c81af296b91a5cc8603 (by decide +kernel)) (s 90 (k 6 8 14 0x1882d52d022b7f8d3867cbbcca458e4de9060a1296337c5094bd0b106694ef4484a58d311a0d549001b9e09d1e30403132446b5fa5896f13a0dd58953b5d12129705caf842ef9ca0c88fcb954cc9fc6d9719280f46ca0dc02de4375a34aee9b4d2b5ad3858a6b8521c65c76a34266836cb116dcadbd8a8b81a55bad6a426a5e0f1048e4aa3625aec02df511d0c12a118bc46510c99e972aeaf4dd56929b2a53d304d45af79d2a1dcbba89375d3b132c91fd384920841c56a92082c67cdd55281b9bae801c8d056bd39564cc79de5e84e43172d92088fc68de4479346f1210d0799cee24165e4463ca1bae30d6a9a772da4ca2eb2eb5cfb2e4c0684eca176335aae335c82ca2d66b5213eca16a5873 (by decide +kernel)) (s 78 (k 6 7 12 0x1d92e2b14993434166c172828fd30a5590df6ed29674f7369625ac992b41010b269b4e8c495aadc469ca6099739541c311c4d2ee6a81e9bae25cc69c2884194471551933d2d96ad304047649714bc192e5e80471fb29dec9873 (by decide +kernel)) (k 6 9 15 0x54a8d01da8550cc69d00bb4b2e968850f361b2b268b11ca49ba718ec5838c977fc86481a642663ddd728ab82d6a608de3c41944cf4b31a0b00a4e66aa92e7210716ea3414559d3758cd8b2e5c2a3a729320d70c463965066c1042b8cae15c65170078321a65f6f811b2dc1a96eaf4e07699306c902c95059c06ea3ca1fa70f44038012cd26290b311b2a0b2e3c8511c3850190c39c30ba20f45cf1e6e9a211ab374c1fd943c476ab48b963cc8633549cf1c80dd280794365ca02d97b23ca2c46a3782110c399f304be686f961ba746e9f02315d183b572106a002f72f1fa40173852b51fac234d96fa52b423a6e9a497382e1429008d2dd5290b06430ca563b5865b6bd2174a87a56e92188fd2944a42ce35c9885e0d4be5b200e9f0158e54880d659a22181063943f872f8c461cfeb (by decide +kernel)))))) (s 99 (s 119 (s 65 (k 6 7 12 0xd53af2ae3072ab4959acc7193aee6bac654b9e4d66a24eee9cf94e8e698d6b1a64aca07a2e660ac5ec710295719019a952d7a2d6b948026689522403041b875b634e63cd18bcabd20bddda935a0f2695457150e331901b8f0b (by decide +kernel)) (s 53 (k 6 7 11 0xcb7d6ce5c138d359b456c1a49cd4b94ced53bbd6093600fae2a9ccb6ad3a56014d6b31c34984bd7097e74b68f94b5ad375720582d614c1416d0d8364400d2939825c929c785b2d377a155aceb (by decide +kernel)) (k 6 8 18 0x396d84b87cf3e599ab56cf59cacf016d9d10ffe13180e9c9ca539cb45a1053b5009c2a1e7e92482c30200ca9e785b5355b85e79f9303cd6769c2dc98da9a5345b3c4a3af23586d335aacbd66385a147227206956854a21c7171901e0d19dae1cd8e4255bf52e470f5ca5c60f0b94a72dbfa95f3ce52e3063cc99c6457846d5afc28f429a3aa19cd2620d4bd542158dc99aa075a0e189daa100b1c8d9e602e624f9596a95168400d9ca972dbcf0731952ce6973c18eef95f82dc28c495a3c01b335306ac004f3954e4d516c370624fb98d37593bd0579a154a4e675e53c7eab930a531e8c7095ae14713434ed42a52b4e5214dc3ad84e63cf12390a70b0009ce6826a215b8f07caf475bd3 (by decide +kernel)))) (s 125 (k 6 7 12 0x108249a3d1667519aea44602a65996172837351ae7cb21267c17911973951ef43a2cd4b92c01b0c142817dab70aa58e4e5200ce45da977a12c86f6b2c026004605c3b54790d1085ea5ebb9793ea41995689b5b4788e0bdac2d5e01a70ce5277c2d1e546309af41a08c59a97b9714096815325527224d0db9b6546910891d164a0d0d0b2cca853538ef34301873 (by decide +kernel)) (s 89 (k 6 7 12 0x958057802574d8c4073b4e2800e6891e74b642d3d3160b570b499e03d62341ba4022ad4d20f5538e02bf4b864b8b62710a6b31ba66f0a11a2d720a755ac79d0d46da428008c56a7194066351c8d3a051132d4135a8dc0b5b7765e55ac06c3 (by decide +kernel)) (k 6 9 14 0x268e6ae2d659d851828f23691383d08d07835e93b82e0a2c16b7352fd5eb052a73044e3ca2f9406c335b596ec3b5b596ef5a0c56a70170516a5b930511cb018b03c1220e9f36b4370b3659b2db169cb31a8eb26b6258e4c14eb0456cb654c60bd1d645dadacb3b52e62361b2436d1e234192a07511430e654dd43b9d51f526ae22a58635182d29d781860900eaac45560f33a751e18c56d9c39d0f1699d47f91e45e0a893ac794351a8351b6361b5624f523c100a239559f99adf2e3e511c062c0bf56bf8fd5f4cd2d2d331cac01e769308a3cd8bc5caec43dec7237b304a2e4686d7a8251654f132b47994c070e3e06b12d345dd9c38b1e113f5b1bd39da3c62f4489a3cbaf638ad58005945a00e1c5b562341c22ca241705a2f2b5ab727ca239443570f2b56b4f8b52cab (by decide +kernel))))) (s 91 (s 119 (s 127 (k 6 7 13 0x18d2482d1d699f4c9c02536a81a307a508b954a2215c1e54eb95e0408b266cb94e5e78a5ce6d52b975f19e62c4500e4de9a305bad826acf996d2be46e33cf000d39b368ba4b900f05fd62b68689059459a4abd489186d7301bf3 (by decide +kernel)) (s 137 (k 6 6 10 0x4a9deb36072a77caf022c195a0381933a4ad70a5724f8963805ac56bbb57858a8015013cd150741f9dae0d6ed485f947a5601a7ea4cfeb (by decide +kernel)) (k 6 8 16 0x1b37d3bde0bb5012aa4da9f2d45a99af89e2933e7f95249c58fb70a4e88b312749a2669c66162a4e1a200ff2e5c9cd6c9c078c103b8c103a0eb9f2a3035521e3c3bcc9dcb44478d12c3606eb5a9cb8db83719ad3ef030986fd74375ad5077e20f8b25d93f5584b40eb654a01c9f40d1521171901cae3408897a1bf3c5ca4e5b6d98f1011ab41de44943b9ad7a2d0013cee6b5e15b8f0bee75935b0247893638cb2b4779aa081a29822dd683f3fa6e61953fdeeb4424dfac8b35852291a1e060e551df9d168a4057c78dad7a81a0d1482538d39ea488d4f9a936266975b0372fd2d14e9ab6e64b432a7bdb0d5c99ab86af0be50251016bd016b9dabae779a21ae56e4c07ea479572fc666868d776238d49933 (by decide +kernel)))) (s 95 (k 6 8 14 0x195581b5ea098513458b5c64587cdc2b7a1c25cf4ab5a3b92d18d4659a069820a73fb2c42a8aba00f1a2d3a50f36b9276d53939ed127633ad968e7b68e17f8d59d6d91b230a00e79eda20af1f664e156322d8649010956032c9c0cb82ddfc08c44787166362b1272339b1437c664ec48a126f4e596489682a548989ebc5a31589371fac3799bc159237cade0ce8608316fa3ca9119334ccd0a3e624ec643 (by decide +kernel)) (s 125 (k 6 8 15 0x2322c03da9d40f2d096a6751b4d84d16c315b5c1a030e6a110eea185d372da6a2c31522db6d13928c76c64c7642039f8fd2b56a2305c0fccb2888a2ed6f203319172b489c42c81a0e1d5a7c5ac3ba344fcf127c818ad0075d0c5680420b7450944d150e6a03007342716e3b5554230a075965c48d93d0d327dd696b5e939c65c68381fa68908458334316a87f023b5a1b80e6c4c86c1c88b2434c64790dfa81a0ef305fea56bf3a9bc5e8be26198b08b619560b9f4a8142d2ca06aa95c260073c80621144525b9d0cd5c62ad7e6d7231de9913b575b271a3930589b1e19e26d647074a450e79210076be286335008fd7cb88e230c59cb3 (by decide +kernel)) (s 113 (s 87 (k 6 7 12 0x136daa23bf9e7acfae970fa2013dfd33df59dac134a68b5b68b7a2e57593cd14f2b7b71862254076cda9f4d8be15a280154e2ec233bcc124eab4cc83d51f89d37a609862f5b4015624864f2961a2605131794c910e328075ce9480850c9f003e2e26b25a9c64a9b96b95f738ae529ca2a1a2401d8dab (by decide +kernel)) (k 6 8 18 0x25aa1142513d5774e2d2068a75a395c87f923d2c0ff275cab529d1c221dd372e5538203ba37422e1ba1d7e3456e1667985a2602135da2c34993c5732cf8a260371de443d11f0bd40d070a8208af7da90ff3c4a372e960e448325a4509d7e315b848471b13d4c0c26bec95378fa259a75caa528a0644935c6164b87893ee6eae13becda2e0b45b5facb3858b38acd2f53dd6a546ba31a9e95dd68891621d39b25c70395a24e113515ac46f4458ae256f31a53904d819d655fa68ad4878ac041022f16e151d60e3095037321bf455e345c0e548eeb6bb903cb8e07492035e92402b22c0763 (by decide +kernel))) (s 137 (k 6 8 15 0x11c0952b0344e9c06d00e02b808a8b2ce36ad30084e876b2a6303f3b513916c352944d4b35e9c0d0709561d0849b15ea5f96335a752c1678b48b871b689832bb0dc0b7d10d3d4856035db4984f0df915ad3ece12b7f5aeeb44e2defce36c109875cad17f2569138553956a72cdabec9deb3428988c22ed34b45cb3657e6f4ed592d5d18345ae5402b3d2eb6805bf128de552904c8bb26c3 (by decide +kernel)) (s 101 (k 6 7 10 0xe5812c9572a2b5139168395a2954264ab7c0d949606ace868d035a2cd6c4b1c40df379a3e59b8a0635196682d371385901ab791ab56916e9cdb800d5268b3a2e59b0cd6b846eb7da659b0d23d690f2ae34e60a08a870bfdf4349a6ad5bd259d170984a0e92e345b452cc0643 (by decide +kernel)) (k 6 8 14 0x2ca9d87841a980ace3e19433535f0a36268b1c820b50c80e8715daba80ec70982e7c3540fccd612c340842667b4d6c13b1b268217868f41da417aa2d872ce57c29d804da1c6d418ad84c07e51679f0038acf6fd31d058e0b16639c5b611567439596f8b6068ac5a2d8d078b5f360fbbf0131952ce8b8cc521dc584e7d36869118982d90e1184421bc5cb3c2dd516f1ee3259660b62bf5c1e4dab180c87434e6913fc9ad626a715c6db1b0c940ec9b044fc41daad735b179ad223ab180d872b78816f1f447380ed404576a02c64382c49fa40524c8f50af49cf06b81a01ad62b53800d443774e1a8b006b5873b4a2b591cd48303dab4a083001b972b835662bc4eaa08273755149ea10ef224b3b0c0645d93 (by decide +kernel)))))))) (s 147 (s 89 (k 6 7 13 0x217dadc82e63d22c9885071982417964582c4b79f2080f05c08c168305c1c505e5c0dd50a6f7594f0d6bac9e5e80b8b34a16492ace9c2668f2f47cce9aae93e704cc6e9804bc79512406b5e0e5201aa3202320289ed70467a5ba98e24ef095260901a141643d50101c94e63654e99650b068a1416434c90dd2dd223a1ab3 (by decide +kernel)) (s 101 (s 75 (k 6 8 16 0x4db471521eb43fa76b80c9daa2a3a08b0e99f2b4d9e62a54fcbccfaa1369b4400c28e46d160219a9041830cdaf2d56b0dfe4134630da6c9f68037180178b4da1e6508a3612b03001654ecf68a2a304020314361137cb55b4582e82a02798166b3dd1ba6e3c583ab0a19ab8ca9e73c5030f20271058cd406b72bad032a3e1ca03618b307d419ed7ab8e2db6813867bc938f8007a3 (by decide +kernel)) (s 71 (k 6 6 8 0x32848dd5baa8842c2d52a043d1022cb2018f4084173afd20108b3430b2533adfe285846703 (by decide +kernel)) (k 6 9 14 0x15342db853a913c5b6dc29eb7db2c5af01ad1e2b453cc554500ad96b1dd34376704c7247cb1d2e15bc091a09a2e599d50da6f035067956b2703ec6ca6b6385160351eaf2ad2b3e532f4c002dceb91b452cd8723646852d1560214ab39400a8bd524fac8d6b52643fcb7005a95efd64ec006d38856fb1a93d1933d4c08ca1148b58ad420023faa60e7457b52133357047f3540e0af785ba541aab37dafb56b21e341c1d704c545482f315a8535e281851647f15b37b962c00a8b04af0068504e59b57cad9d3a011c2559800633744acb14663fcb2d00acf56986004b3618642f56f2c15524d7430729872caf0f8b6cb05ae34559a83c16b52600872a098539024f0a1e203fe703d55390e55672aaa40e9e20179cb346c1160b0302cd6d1e1a003468582a9f450b137828186f0cc2d78af371a33 (by decide +kernel)))) (s 95 (k 6 9 14 0x25698d537eaab3227e1aa9434183f349ad46a8cd59a4d04b0466459d3a4925c2dec35c4d6431520fccc6835f9c35b99541c1f36aacb9310ae47b267e3654cbc91ab439354d290c29b533af555bd1e54168937a33b26439016a324801216732e4b5c8da91a0fccd5eb45c7a3d4d1dc8b8c3a55ae03789ba32e7b1b5c9953536a52f0b35b472c81f4a74635196613e32e30ed4c9275a7e3d352976ad4cb568c9c25680b7aa04382e36cad8567a94260afdcebf35b642108ce959d0e12079d704e160b100e0233ad5a4ad7aab4e598d46993532f85ed1a64e1962d868b70aceb65f388e931b4a998e1225ca8b9b0cd58254ac17eb4781ad5c58c3154af0ba573e52f4c364c87a4ac568675da56a942b81a54d5c26b8daf545a108d4b3cd0b50a65b3c9ad1e0b588f54c6792af2f40eb21c13 (by decide +kernel)) (s 119 (s 75 (k 6 7 11 0x41a8475dd327066d00319d3a4ce834e9929573ac86eb307c5ca416369d33a2a614d160d47ee754b812b42d4d2a5684fc2a7cbe5e17098d4b86e6d90271c5ccd562738dbe12a8b253a4a7e6170982a22c820fcc0e4db2630301260335c54be541f842e0b (by decide +kernel)) (k 6 9 14 0x11993ed30e08509018276f102b6af6197e393b52a15053c6688958fc02e2e3695735ad5a1674e566912437c68445a0d1600953e78dd20279c0cc7d9457e353d570ddca9388a03424668b97e26af07290ae88ad0057b3e68a2e36ac15bbc0d01b533ac1257af03572b52562a00eb3500c1288b86adf9a24c32d01d0feecb40b44d0e501b8e140802168ccd61a0c144d674e27b91fe36953253ac2e84d5b53c2e3692c0d5515f805a2912d1438f8b456cc1d19e2c00a03f32a68b824fb48a672e35316384e68a7dcd568342c027e74582b45c05074018398a1fcdd5848d498cb8d4c5459b2d02c183a5015071e1709a490c0d416465c70345c23ae550173c70d71d25c8dce83f30182d0e521b2d45b188cd6c02220059ad221ca0818d7098004f180440342e0b (by decide +kernel))) (s 113 (k 6 8 15 0xc4422a118c26e0ceb14499395218384f9d08c61911a0d856e654794a42675c1389b828f0c99ceb73836e709d22e0d09a162e922e590056cb715b04ceb2a6e4d1241134ac5032075ea7c4031ea6060cf6a5047cb07960178b50be2f57019734b97297a9ee6305a86f151044c55c94695e0d92192880a4e44b505b3cdeb7571830495cb40d358b6ae074b07c0c102d1a5cb71c334a1d26cf341b0b572cd0bc2ff2408947a655c393d61675d299d896ff4d129708112bd6838c92bdf85b976207b9214a45ba9e6c70342e0b (by decide +kernel)) (s 71 (k 6 8 12 0xd3e1d7c0d61950a440c9ee483050dc7ad54050d15e90ff96e2968ab4a1a875a0036a62a8281aab7357e64455e1203f18e6820a562e06058e60e87a51bd68a59a90d0b454503e860a208a1c10341cac1ce91f1a8c1c147839585d2a16a5aaab088ea9528b985f280d862ce12c9a103439ad22fcb70ebd4ad335a45e006c3ada6b9545baad10b456aa20190f12ee950113af528973806351893 (by decide +kernel)) (k 6 8 14 0xd4a5726417c7b277a570619ad8074c5853dcad7ca004afc5bafad0f945b9defce0c349afdd2a07052f0b8db02147070a0cd6cb20016c582883aa1a277ea7f9d65a9e2d5611016c365a84636f612a0cd6b8d11014eb000c871b636cb0ce7581c9a2c73bd93038659bf15587d614cd68a8a98d088b057488e598e5f9d6d5a06406c7a10a8ceb8266aa255eb017187858b32a78ab236cb0e9abc7f0948504c471b60be0f168ad02104dc1d7eac781f0a0db3c4c484a5a4d0261e166b5f9047491e0be0c560b9d6ea8ab7a1a8f54a3a61e1624dab (by decide +kernel)))))))) (s 139 (s 133 (k 6 7 12 0x167c46d3a8cab720759cd8943dcf01398c0aa1c2a66a5c5282c599288840bc5a643cc8ce173704304e6de2062d087c287a5cab9e670502d4ff97e1d26d567435270ab7a3c2614764f52d5f87e6d680e0b5b8e33458401cb45223af1e2644d0c859319e487eb8352fcb (by decide +kernel)) (s 98 (k 6 7 12 0xae246b90c66a820e3849d79ec141e4a88763d4ca6c0e48b61fe4e8c5851b978e223d55398f12f4c72075d0f12a42bc8e5ce1307583960b0da4ab4d4028d70aa30f327e59a71c035c6bb4883a31816995613488cf09fa11e015a54759b352cd3f93a21b0157ae2cc54d9cb3 (by decide +kernel)) (s 126 (k 6 8 13 0x1939b4335b18af9cf2f527966997a3211cb9a643bb072e65ec6098a542f850f4b3cbd027c789733cd8d86c106781501566e4e86a4f1347e5fa6316bf110d862c16be2c00869ee582930b04f175a697c53cc13473cd57012bc06b21b072655ca48f63a2a8cf2f485e7b01cc156f37c0a1d9394e27c67364f2cc332c2e28f131b4b9e27c7192bf69eac4e598176990846159c286934a9b88b8319c1712650b52cd9864b8c996760332cb0a364ade57ea6948bf1ea9d58e06e1694b361fac9fce636598730508c70a1dadae711b7b582f1b469f2f0e2de9cabf3021416a58b3 (by decide +kernel)) (s 84 (k 6 7 13 0x3d50b16bd663406607681e790efa56701b81da04f5f97a93cc0c66838464ce806793a01779b21b0c6a34c9502cd3cb1da60d9a96097254abd100966e34f9db614ad6b8d0bcbc48042e1879d214c674c3428f20c5a7b3c5a34e1782d7a5956caca0ad6e09be96743982d4990ea6a90eba265f6bcea505bedc2df68b3c8d854758cd161b0a8c6c3 (by decide +kernel)) (s 140 (k 6 7 11 0x5525a7952f06c93bf4838335419319ac7ad381864a9c79fabb7b852e16d9148a33192d45f2c068b8980c582a8c0b8da75f06a98cd2759a70fe195e4b7f3c3949d7e5a321cf952af95c76b05345ced66a59e97292e38c3f4a0a54eb52643 (by decide +kernel)) (k 6 8 14 0x52d025b64ff380ab3ce0b278f2cd703a4c66cf9555c18c66a80198df27a0ca91b32a619e4c071326cba2b7d2e866a647a355ae00ab21856ab1b7830ff274a755626e5b25446d61f8d92c0ab47cf60a2c60afdc1334acc386360839034c877308b0ceba198d0e010ad03cd9a89666b5930336e07ca967c2b361866c7974a0403cf0e62a0200e40b2c98d471b601d308c22ead930e74319aa42a21e3693672cd19e2944230552009ba62a400989b968b16a558c33c803a51f8f52c7448655ea98d56619b228c96c0e7698d0666421d0cd6a8218a8818a803aec615b93 (by decide +kernel))))))) (s 75 (s 119 (s 101 (k 6 7 11 0x1015ce5a596da64e1953e2ed64e01d6460e5166e38bf5aee24a3e4e0b8a1c5d25c803bbd92eed782df27e523a0c16d646c3c7eb270cf00274305c7ab78e040c89301e73f1a0e736c833d5a947e148eb9fe64e2cc0133 (by decide +kernel)) (k 6 9 14 0x202c3ad2bd38892a68474c328527da006344ebdcb6d5a7a9218d12549c420ca13d38da89219533a68f9e815383af66faa332cf8c506a4f4f07c5c6db3baa5217831ca5e8897e1530ca1674c32e2c0a95675fa509ebe0c2983b4c35203350561e37491d06c4f9441d4f7f5f1b67020cab46889982bb39786c348ee9c198dad4b74a56295b5b0d1671df82315a00eb81a2c4a9e00c1d8c69c6459477059acf13a700134183c42403b8dd3c7812879cdd6838d492a5654c99a2a149dd2eab5d2b21dab6584f37e6c370655b6459b378b0229785f2a1d1284d5dca46ea0b800bc7b5b06cf1e037574e0f1ea68604cd7c200cd0a2dd5c666869cd0989865f9849cccc9f111e670685a9689c7025273454a7e517435c8030488c085d8e0b (by decide +kernel))) (s 101 (k 6 8 13 0x1d9f009800a7966c92ada6f015a03620620d96fc5d0fd50854e1928bc3a192d562861e32e233c498e78cd51e9a200c3f1e4d2650cd4f200ef618a90cab3551990043f4801630cb985633716950379004004324daa1246a30c97258c58d68a205f922811800a36c80b55a91c668804b3b5005cfd7d68b833c48d6d600abcc80d5bc5b8c8645dad94d005044db9160ae52366b041226b545cb3249af2bd7c7e24015604b3de64abe9e28d5d1c855808990d073b7d4ab63f169736b02766585cb1ad42ae475dd26f04249f6b3680f168132261941409b82018156c360bbd1b6e10a98d1a8052cfd3842b45973a260a026e2a5586de007f562ed6462a8009cb375957a6197316623 (by decide +kernel)) (s 113 (k 6 8 13 0x36d1039ea952773f56912538d1507e339cab9ff2835e944c38e5c28b44d065b5d29c101cfc6c4ff38369167bad7811c20c61b4c47595609551724913b52a81b66d70b0e60e1ca79609458aa73f1c2554584f085a97a9b4983a726c34ce75034588c8ae68c842a2623826e9a284882a60039cb3c5d29440e9ca9d25480d3b543fc41311a290c1b4d851ae558ab733ad142a2d4a1782a61cd15d200c9d10141763 (by decide +kernel)) (s 125 (k 6 8 14 0x3ab0139d0e8afd4980e6001c4d151a6277523d42918c321cc3383a2ed2434c74a4dd181cc69b946e34c1a17693a0e604274afc823a46989d128474e36bd32d7e5160108c66b58210eb2cb84541fa6894bc1bd375449d339bc78525874c5a34f16c1311aac294c3a0758a81564690741e0cb3e1c4648a330341d031ea5c5055b0741cad876b39a04fc70c920f2cc399537502517ae0b0b20971825878e846d8083ce619027481673ae42838b74d136277974f16a5a30d16845ce0b (by decide +kernel)) (s 71 (k 6 7 12 0x920e7b25478e18cbde4341cad76025cb4271e09e3d564f44d89d0ec6a171ea59e5d2058264a18347a2763754a04028d150fe18b7561e7775605ce97c6055a64c0f585ba8318a45171b643d6042ed70986a5ba54f4587ca8345080bb18b31cab28e4a5c33a8c951343f4a151002e7608659a05cf161120361893 (by decide +kernel)) (k 6 8 16 0x72a2c3038bb005c66c09cea87cb1b6b30311a0fd64fb4011e2fd6899130f49bc36ac0d3878f3ddd678959d32c8336ac003ac93b50ae0184401d8c190db3094a0a6c348f4a3afd7c4b2bbd8a208d8729f0e25963168641966230e66b42b33604743050511cb7b0a394d83bf53e08bec9579ec5a850692cc46c305a296ec35f9c0139af9e05107325b030683166391381fa935706351b24cf6b0380d25b972c08f020c148fb54ad076507ad8cb6cb32e08d870aadf063c09dcb696d31e0a2d4bc58208c85013e7c50b8260947810d4b1d5e1a0d80d311c27d54b5642806a14085f0219d335a8a83610b8a2eea21c716a590c19ac24430e1219d655bd3 (by decide +kernel))))))) (s 163 (s 59 (s 101 (k 6 6 9 0x1d6c0e47215c1116741942c0a9b3c140dd4088116eb35a33c66f5521a206ea890c8b353add50b2666ac08690cebca53884429af12bee8aa406b868745cb3 (by decide +kernel)) (s 96 (k 6 7 12 0x114c5044910861d2b9752c5bee695c0853ef2e287c580421b30510ca6700c3a0ca432ae52e253631511e36ca701529b9952970f1f2cfcbf4c25dd4a838e2cf68abd7b970d5e07e373c68403552c98fc2ae3692d0b07cc07a3 (by decide +kernel)) (k 6 9 15 0x8953e6f564a4b8099a1041e2a591709412ce1458eac083932a15406cc29b2d4223a265243605c4222d598b05284f967b48f9ad57e7a31a6a9562250bc116a94103752e3f382f6bd51520a445cb19669f996d819a814a64fc14b89a47dacb37e4041b2d23e6a58c31666b1b6020fd6d5f996d81a965c366193ee47cd3f3d48f9a7490ce9c6ddc970f98d3d1eabaa1fe08b0cd9cfb8d781c64e9aa748272cfcb35aebe08b75b10339a5c7e70588dd24a496e3852d2f429ac94f69310f41c4d2e633744a587e3252e7852c8b54f859a14830ca65068cc32334d8833e6a9504099c2d162772a52e070a951f89576a7482f6913f17e5cb3c549815e6aa14859ca66f43d0b552cb86cdf998e1e3a9ee946eacdd5524132834678e8266caa5c0f72578b1d4b84aa59b335ae24e0c40c09407a37e783 (by decide +kernel)))) (s 89 (k 6 6 11 0x869f397490eb591e171a08cf5515ad061cd142e52acb88dd1238d6acdd408120347cb44140e859cc985cb4ad15643055182b0c8b (by decide +kernel)) (s 113 (k 6 6 12 0x4335091708d1d6b457c2529c6e92241ea616045f8e1210a1fe1288b852881d76365e530830c88c944283e4d4a5a8eb4ad4b61a75d6926d16894a60a87110a56d5cb3 (by decide +kernel)) (s 101 (k 6 7 12 0x2d65bd8040011b384eacb71db64008bb1da91f2c11a0e15bfc1715b865cfa6000bc41d7aa8044b3618ad37a2b596e6300a307b28385a3e59b0d2a4117365a204cd7c0ab21ba4d6905aed659da9255885cd709d743 (by decide +kernel)) (k 6 8 14 0x8488fca51f9e340eb04b09eebc2e74b447e78634012b84bf1b260411e74c3a1c36843c3219ab2ea48b61a0c5a1dd06a658c3118b32a70bf784ea866a604029138786a5b64e8c08618aa02ad4a89676049b57094055d5636a0e83937489735ac325f0a344bf0ea879ce1287c6d3a1662b41b2fcd28e90849d8c154f4a435617382fd439e7710d0d01a9de9419a0828b449d2138da1922ce95803b1d9aa04ac612a80c8174015fba0d2b8b0ca511eac3a01e7325aac87ce45b4d3480ceb2670f9c8f2556086bdf9b2b5503acab852b8fd57e225af3acab8da9545a96998495341b05c59ad2acb99b3 (by decide +kernel)))))) (s 59 (s 171 (s 93 (k 6 6 9 0x55607344e8e0ceb4708b7e5367cba341c260ea86fb6326cdf6f168c168f5221059a97a9c083589b678b874ea509d50c59d0db51380e2cd9973 (by decide +kernel)) (k 6 9 16 0x3a6cb82a93f239bebc585346a9300ae305d2a198db19adaa9279b910c1446069a75f008e1aa4429352e6b2cb2da667dcd66b657215720ad020f998d9ae476911a4d5d4d3ae39f023d5d2c89bedb2173488639f08df06acf73e3842d1ca908c698e54832a9f23e6a54ced54f21c1659d3d3152d5ee489aa48663c68fe1c7aef74ca33b1aaa100b4133d2c128b64078dc68c80adecd16010883bcd1e8452f070354a930756104c12614e0ba4392e1f7a67a30c97186a9608385aa452e4639f3d818d41a911304d97dcc1ea4c72a5e596502917347134bbe96437552c6c294650674cf6a92011da68b4be191619442f10614779d2bcf8df6e9038059d8ef25cd8619c09dd1284c5bc64d98a92c9da92b3488d49a960b525e22861952b0e3cb1ca97d2f2a043153500d5c64010d1c1e8ceb (by decide +kernel))) (s 127 (k 6 7 11 0xc65989168a420b35a42a6f90d382dae86c24095c8274358834e76991c9c4d210588cd6c0d8281e0e06a978522bee2cf12ac3690f2ceb9da57d57d4cb2eb830c8e4c66b040a2eb830c95cdd65804f4b (by decide +kernel)) (s 143 (k 6 7 9 0x87029e99c021599e5d60b88c3305cc64596d59a63dce0e0a06eb87d5a3a852319ed82439714846fcd561f3971874010243c5a97b92af2cebb5339d6668f11ea91183a05f89b5eb9a7011f170b1c69cb3 (by decide +kernel)) (s 135 (k 6 7 12 0x216f9156e66f564a48b87cf364b385a55e475c13453a7e15ea52c1a6eb4259ca614b36fa953e1967e5d92122115f8832add4af96217c5ba93236a1c86a5f8c32aea7b693a31838bca52cb3c2b6b0dd2dcf3f6b003350b8b966e4c3389560b40937c03aa1c250703488416616d16e99ad072cf4b (by decide +kernel)) (k 6 8 15 0x752e1f719aac7533e0d281bacd7b94bc41d64fb35a6a814a6b65a47f2c4420c8bdcf91d704c32a5092e78913ac0d59fcd19beddca02af73ca83366fccd7c426021008837da54472e685e334eb0384af363f32cc305d07e08b02f1f513816093af6903c46746cdd34a633a22441d7e590d19aa0811659a29ab521a0f4b9663341da004361882e91179b4eb31b03563970963a8849d797e3d482acdf9a97e10cb9e2c0126ce1f2f551b8cd22c46972cf574f7e0291729d221e3c08f9608f94687b5f905c0d060f9f19367034698911c5957a982526a5d73 (by decide +kernel)))))) (s 127 (k 6 7 11 0x6b5d2459d3a48f8703f33a84aaa10eb7e1531670983e96dd00bf1012c0a82cf5772416b2272623ccf10542f2210942cd56f8323933ad49b26f2c3a0addd48bbc85ec7a075e978b64478474b22cebcb (by decide +kernel)) (k 6 8 14 0x216ea7cbd4e96e923ec996455478dc505264a47a18d932523d04024c131b5066ce1287f2d5581b1cff14216a0c898a8aa872e368a917e35571fa89d2a87e98703f3418b3ee6ab537810d80ad4dd284e57164304e946e58cd050094a331b5378b21b8e369d22a76045f8c100c1f8634868305b5348eac3ae2e879cdd2478658ea281d66b7d528ab916746ce564f093af1aab8e13aa1a93d595222b3058f40eb554045e970ab722b264cd946b29294ec326c2adc811153150582218935270ab7d53e1e56b21e2a1811764f112f8b0ae7a5a35dc13c59b32e619c2421df0b948043f305ae4dab524a64f11acf209d7b4e4ff209d695c67d580105988d49dac2a4ef227e2cd9da926b82cc2d12238b42f2d4b (by decide +kernel))))))))))))) (s 87 (s 125 (s 126 (s 99 (k 6 4 5 0x3b25c74b56cb6c8343a7eaa5e4c26b (by decide +kernel)) (s 107 (k 6 5 8 0xcda14cef5cdbc569a9d78e205a70ceb30c81b55952cd1e0cd50d4e8bc9a84e47936b803 (by decide +kernel)) (k 6 9 16 0xe6b658000257319bc5e4e44d11672a74049d7b2ea6b53f26b4da5c51ea911d1d885e5f16080e2ec40262ed3c6df290ccd361800257381bc4dbd88335cbc8c89ded63f92802067c8062cfd3c1ab6bc6d6a9aec8d28702bcb0fc60b051cafb73e2501364dabcbe2c4b19b2762010569700536be501812b98cddbd840d6248c898aa102fc01dae30021013166d346b86d7a3e7134a7064a9a53a5427ae5cc54abbd1f98ac57020ca16d5f17f5da6885503ac658684da6ecdc6c8e1ebc5815af120c56f130d086942e6b71bc48519a2008483458769008405f8ed6021dd39df680585304e6b91b9acd6a02e2fd6d64684d470cce6e65a6b13866ea1961a8f2166190e5e7cb4ae19a57a67cdf81955f28a684d5f163cf3323328196b0c57ca4745ba81719b236e61934c093f9619e0d50106ebc00be2c96a0f242eab (by decide +kernel)))) (s 91 (k 6 8 15 0x2cb252b8149020244cd36a94e19d0cf6a5169074a45a1a2ad7a1ca037665b51300f9a5029a343c6596ee8557f2b777045c5d9683f4a8951a76a8c1272fc475bf425c5bf39c8678baa16466a859a5faf1f75e3214c03d33e78b2368b02d7b3f4ad78db6c512a894694ed62bf27896b3a0db55a9e2ecbd4ce78802d7e30db6b0cc5688dda62b6e9c8e2d47c992000d022f0caaa2d99b56c375b4bddf76e2c0fbbf162c4a7994dba97114a5af503b2cd7c7c5b561cc86890ad0c01950ab035ae33f58d3a5f6f023244166968b646b0146f4fa8f9a13f4c04640b34715ebd9d2c0f8bb5124274f13d4a85500f5034293d90abd0640684dcf8b6afcb (by decide +kernel)) (s 98 (k 6 8 13 0xcdba40c54ac3c5ebf685cf2c541b045fa5e114d22d9ccd6836034f6becdacabb38cb96d584dacf57747cc5542f7fa155ac69aed19aa3ab19a14bad299d62adde4a57ebd4abbab801a53926c94aea4496195753469f519bbd29bd61378f8621c26b3187e423538542378b0175eaa1d8496d5e0d1909b78b42d51a799066d0059a2c91fa400d359a34e2e950bfae1640ad24957c565e2caa10337ae5704801dd7d91a52ad1f3ccf13572587306a69f128342e373e23da5c92d08b6cdeb47c41ac94e694e49b25430a2eab (by decide +kernel)) (s 84 (k 6 8 13 0x9544aa17d3fc06499ec69b94e8bf5426d77adb6b8f060354bc8c6d54d60f071839a6e902edb76be04991b9f2dae32248359bc3c1ca6490bdbd64eaa83939d2da9fd39765d6d73c96ca69c38cb9e3365a0f96d284f67699a744635cb9183653442c0b79b4de36bd46de0f414e29badacd93a23a72a27865ea99ca409ea29926f8dca2c33b4145db24e4e69e0e962bb94d0eb04f813c76c9619e2c19a61e8baad871b7846de1b5867c866dd05301a95df9e4e4c540bc7971783e543816960e0bbd81d759b2f20e603 (by decide +kernel)) (s 112 (k 6 8 18 0x3a4e88d1769d272f1408060dd2bc3a01f449cd1a01902d80af0f183a5b561866877ccb2bc42f18169c5364f901e9b74fbda0df076b0de48298355b0d36d0c96e001ad62b433ede9825a1033458ad6202c92042e55eddef6811c85374dce1f168442b2f941ae69619c3e936dd3fc0d72e3f1ab8b12cc6850d2191a7c5fd6d3795b9d143315b8792e73b5ed6f9d56c3078f220ad867a7cac9c39820cda16d422e373ccdf3aae873588d5efc911a05cd719aa0200e58a64b6be281533c58a78bc7b969b429e403c1b8d16e240a6b1af898ae14c92d902f55686ba524755c65af5ae0026ad515aa5391873a56259ae32da197a12f9294e46d36e6cdfe712dd8bb64929ad3b5f380f0703 (by decide +kernel)) (k 6 8 14 0x6a63982049d46e4115b0129c5873426ac0baecb5da2b78b0cc1e69b5f266bd2d81a89181719d4872aa465b4f885f4f450e6e90e5560ce86693e2503ba1166dd7d5e403440ad2c30aec991c1800d920a60901b0c926180e2f06aa0912f8f451e2e4bd2f1705007880b149cda2e481e2d875580d6bd08fc29a94c69b78edb260bb7880ba074d5682ede29381623468c3aacd377a2ddef58676f02fb2d5ea94c68fc61867800f071915002b76b8b92f4b7268cdb380e83849da25a8462e075b6b3a41c0260cacded69ac4c39b1734f968896c0e54ea03d7a9d2aa0e38cc6a8e46e9e4870ea3998d6e4921307c9c075a4e5b6419210a0765ea74b06a5669dee30775f95ac064dd60c3980c6b (by decide +kernel))))))) (s 115 (s 131 (k 6 8 15 0x2150130171a84d7a2dc0258d6e9caf348e23349ad483c2ff2d7c289764f948f41e9624ac77eea27d93754a2e624d168bf64b9e8de58145a24ab050fa36cb4a6e694c55cbf2810d6830b0a6e9f20490d4c0212339b65fedd662a8626737cb466e4d66ca97304e1e940a6cb7c84f65b45aad9106aee00b0b4262635e2e0acf9017534c6b34536c5ab264319b494a70341d4d952e773632b5e2b730503140d29a5654d0682817e60f658243926e5c126080912c77022185b706b39bc53402c1594af340281fe78886296e18d068b66956cbad7aab501b8abc5b2582734a695fa454b98295e0a9cc4ac991634c963be1e0ad5c0a8b6e52b842c6fc4c22da283c8ec916d90168365a0ac2c9a11163b6470d459261ca2c17cbc92c9c5b651506f4dcf46a16959f3 (by decide +kernel)) (s 113 (s 133 (k 6 6 10 0x1436c6e722ab904ed4ce7474d2137a1ad96ef9cca9b93d1a4de869f30a7cad44425915ce2a969e70659da919e5ebce61b6b9a4f0b (by decide +kernel)) (k 6 8 14 0x1ca4cd498e26ad568a415aba21ad02330b05c10405c001c9c252b8b44e0449d68a5e80c6aa01092f05c083e2dab05c00b804bb2624e32878ca571993ced9044dc9baa3394e9d4c76bbc9b44e543a3874ad29c1321a4bfd66a456ad4031e0e501a53726434d20a94d2b05c07441f1624f94ebd698c56c05a338a9d78b837262b52f40240a74467c5c0d92ee3688c0d68ce541e16c4ca9da513aca2f5cebfeb15b4de8bda647a4b4c0a2f5ceac9982b4ea8cc1ba7abd26168a30160f158d23e74191425699225e98b514c15a3ad2b7ca28394804ac8b07a44a614d12793a74945a541f538b5d98d56a5111d79b46f454194d8af0b7cea52b058a4041829d117c5a264f4c5ac50145eb9d5e90299f3 (by decide +kernel))) (s 89 (k 6 9 15 0xfc93745a67e28549b24d0616d5c0de51adc6b13b0c6092644258287199cb0903a70c694d169119f14c3330625893fc9d16b48aa41298adb3d41062789d779b83b4a50c78515e2598e616e3439e2b330629149d30c8974a6631aed28a1ccb2bc3a18c52e202d60d07ca1c3095c96ad695953c55062e69d7c0b4439501f2a4d219d75a059afd2a081d7c00966389afd56b92635e2cde43576f81da579499acc60b658341a2dcd81834aeeac9daf0189ade68716b4af1580a904a01b5e2cd0a5680333c1e2800e6b3448c6458d38cbaa562917b5c2a0c2dc6a04a220e6595e0df695e52c0d0695e912004598cf9e389d7454ac9ae26b1a7b5ea9d1e93be372da69726dce06e7712d1680cc7390035f14039712f078bb460c9a455b67e264deb1d26e4c1696b5f24d25974b7859e60c9e73c2f2b (by decide +kernel)) (s 107 (k 6 7 10 0x5aaae4ccf6a75e2e5c6b94c257635c9958d3e5302444a9e0a97953826e421a8014af6e270025634d298282b176e6005682d018d305b8de89b8eb45d164bd73018533e70a599265911b83e196d41a7c8ae95070334b64c860a9c0d1a52f4685342f0b (by decide +kernel)) (s 83 (k 6 8 15 0x18b8a532af8a4000d349a546ac469a96cb70936e1ec4d66893b9a75c0a3983166b1a7aae44302964b4e8f9ca40570298d6d90e601bc1321cbbd64b789c9658676f0e23831268341b870a728739449ea56b0326298534a6b35669d6690e6a5a2d8a72a539a1a7598ae758a00399f34aeb3594a68900c2e6a531a6b379469a97a90e050f9917ca1ce572e34e868770a1f3c5a5b2aef0c7268cd2881bb565e73c2f2b (by decide +kernel)) (k 6 8 16 0x649365e307e99a1bf2ad579348343c56f1e2b6cf51c4a58ade20094d2b59ab5e33182a8f0758ad5a754a52c3996d44eb2da2b788025e812998f033344a266f1ae5ceb249b28c85330978d3054bd4b4a643468152b2491c052e021f44676af356b1af95ea2bc2f14010e50ae248af97c0d68877c0235d99301bd958d8a053f498f526199a5694f962b959b8d6945cca9aad4ac20e10d6268b374bf8f127abe0c0de9434e06a37c4c0d60acc4ad4b6acab (by decide +kernel))))))) (s 131 (s 120 (k 6 8 14 0x34ad21264dc429101e401385f8a1394cb8e5a8d224a11c3858e67944adecc10b4c6a162ab688db998c09a0d1a711661e1c730b84c5932e1a5f9c33c4a5e5b6871c35f206d8135cabf215ab5a6c36c944a3469ab8e663066798caed5a7193273906709027b4c92641efea65c8b249912bac810c8236267b74976b56fc1ef3378869c12bccf108ee9a0d62e1499bc460f9c65af0269715c21b52b8c9165cd860971a600bd488c38adc6ead118e00d76a62047079a2e1f4b6e914c4a2f884673448d5ea8444ad8b (by decide +kernel)) (s 110 (k 6 8 14 0x3196182e18b0619472189be30fc8d696c9c860f9724dc99a98d7e10e4f9b601108fb586d45b81ab3dac46a78971036be0c5d2ed73dafcd25a6cb42b9f1f98ad7e977cd871b68f1b64b2004e2b4562f99dab4d148c87252b356b35ca94e06c58d6f962715eda5917ce33abe2f9cd36182199a60be1b9d0c179b357cf55c6c5d66b2044a6193e725a0e32042ce2f0d0a410e33e5a0d4ae343e3f186459a61b9a58bbf38bcdac4b5c2e2425a6f9165f349ad464d8bf5a5addf890663b2626bc6910b02623 (by decide +kernel)) (s 90 (k 6 7 12 0x524f834c49890c78de6a9582c4c40208c39f0d39be5e6a69acd1e55791f0d0cc8cb6cd743ace5722064fb81311a0ed64e844bb792a0f8213b305081025912824f49b2838210d39ac125e2e48f6a1765c3aa942bc6b8ca138cc64371a7b50ba2ee469aa05348799a6a894e4f634ab9f34b8b04c716250b067f9422a6af0a543e693560a0052b1e55362fcb (by decide +kernel)) (k 6 9 13 0x204d5b291470c98a23efa4234183b5e5a0d1a4268b480be33e6235f9b0cc6cdf4731a2343d4da9a7cd46d1efcd87835d36cc86e93efa5e5c2c58b3430833dba4593085440a54d89f97cb35b7e2cd20f5646599aa23190c6b6ae12943b50679d4ad0c61b52b62f141f2e12632dbb7a0a9be7cd48ed4a8c635baf2cd6d60b35e52322719c242b3dd3359802643752ae34c576183e7997e7438dae48a34e9efc1e64495534abd4d316447a01a709407cf56c9f9913754a3dafc22c09b0d79e2830112fa57ca3fe5b9c423418edb2622dac99004d2d88230e679d58a5f331b1788d1e6b4c33aaccf1f4e55783ccc6cdf1441cd3c4ad257ab144ac3f12559cd7e7162341a95df845b0cb6e946dd2e3e4a46e168565fe5af44e1e24c36c2d58d3cc89f270da8dc8b8b1a6979b443f39ac87c3 (by decide +kernel))))) (s 107 (s 120 (k 6 8 12 0x2cd021456972e12188932003125193c2f1a0bb5cb44c00666b44e502467962e069ed1a256033af160f99062570362928076ae4f981c8c29a28833a53223359a7cb4a52c9c57ab8df570b6e0d6c3586e3395724a2d32db35a57ab53569d4d06633b5919166335008a0dc9263ada60060ac5e33f572b531b13268f7201ad30534b97f921afcd287c6aa2ed60723cc80b2c79a4d15a84e18ad31fe509797ef45c8e768d19372fcb2637166c5d65f82dfd7c1938db74c0623 (by decide +kernel)) (s 123 (k 6 7 11 0x64a577e592930a01f9829f345b0000110994ec14eb00373dafc426d68bc1ab2b053ac003727637d6052406d4e152907d60b5ab1a78a899a5298d06797e1f2c8030a70ad90640c76d950e1d64480339ad5d650804f0b (by decide +kernel)) (s 122 (k 6 7 13 0x116c0c5e1a2e5e2b0f32799ca01679d7692db947c45426ecfd4f203b542e693e703067eb01aacb1e6c9b496d92354d6b544f49cf1204facb68f1d395ad7022f3c1b49322d18bc4ade0ccd2b7b8c066307d39591771aec8182d916485f8623 (by decide +kernel)) (k 6 9 13 0x17f2842274a2ce1eaf8163d40ed43374c06691bdb20a13226db4792781b8d1e41f2bbc86dae21309a14ef39580f13f79272889a8d06ff91e48ed5c87995c0debf2c26b8d4ad531881ae9394641e02d1180d1382fbe27546b7cad048033186dbcdd00623418ed3261cf20349bf5ca799af8623426c582d8ee0b46b0679853ad2b0606e51d47324a57a9c281bd68a898185926380b60675fac0fac1b8ff2d7f2ed7d689ca81d96d9856ad92bcc92e1892f22b5adc421afebd51bcb6e570331b24d23582ed488196dc26a9bc56f8f862352e53840b68b42959a1ac1da3dafca2ed2347661669c21a216bcdb320afdc9f1f945c6d521a217f5f65aac8d91a657a8da2cb24940047672348bb50d3c2c86b50d07869b661685c0ec68d759b8564127498a339d0f0f9ba702f289f9da9d0f092e4f2b85b608c0643 (by decide +kernel))))) (s 113 (s 75 (k 6 8 17 0x2870780a3c4a76a84f7e0f4804a614fe6c1039ca1b4c6ab45c461c6ad4bc61a2ef5a2e0ce6a960b8049829d08c127a533e0066e910dc62f179136b0161c98a826cec0e9d31b2210b64984bd29c138418c4021442535339bb5a51120402c61cd1aee2cb5a8515a24449e131c294c5c285d130a654ed274b344908e853b053a1127d9a45f6bb109801b93860370053774d177ac29c29125080e67cf113e1b541b5372ecb50f349b0972dd83c06609a2f156adc227b5e2476b7168831069503cd869b6568962741d916e3cd8ba4c243c02ddd4d23cf94464544e122603d2f94469d0eb039386142e09ba68b83822b0a61b5b689111b6b52b9b6d93c5654e122035cc18ac99e97ca4dc79a13 (by decide +kernel)) (s 65 (k 6 8 14 0x11221dbaaa5e21299575552dd3a5aaf1e7c1c87036a8e2d4ba1bc5a5a24ce742355caebd969744de9ea4140517c2e9345c39e972e169024069fc5a0d06a96908e33958968a94c789799aec85e90b3c8812d89a2a8caf0f5512c9b95f1719614c72a5451a9be884685b66c0ad5a6181e2aa312f4b8ac96c5207511ac3e6eb0aa046a5c4d71a004577458af0b0e625ea0ea0071795e93dc86d826e9123a4a9e160950c5c48aaa5f16cce17ab1071a95b5c93f128c92838ac1e728b462e0e4b60ec7d81ae322b603833a158c0624d54696fa246cf5c8a454716bcf4b855002bb9670fa28ae96e8f5e0ea00717958f3 (by decide +kernel)) (s 135 (k 6 8 15 0x1035b202c397e23e60bb48a7ce2d4b8ca1381bc47503f8bd2f36893b28b4a9d9209a0d464583e6a4e4e06b646b10832b0ba49f155e8a5e571625dae9ee97552f490985826109cbf11f73daa5a13546f22400a108f4b7a7198c9f3524209744e56e11f781bb424ff3c484e970f45aa2071795c4d05a09816326639d64284f2919b4d3e7a5c57f912f53499080c2f2b666eaa7bad6a48d2672bacf4bfc9d3a74b11a9f4a1697accf988dbaf14d5c4b0fa5838072e4ce1c23e7f9e2b2795e93 (by decide +kernel)) (s 55 (k 6 8 16 0x54a66690158b9561e0072886599a4a306376b288635a0d421f34a10afa544debd288c015f0a2b31a4cc21e6c9100b62b666391be29018db249e76d918b11be72bd27031cba8816627dae9e378a4cfb425d8814056f6e6968331a146208e89ba88d2673508e5da6a1690298a58b852558b9533e2130b8ae18a66605be5bb852b68b344b08e033acc5f87aad3ae56e96736a6c575c1608cc68f391c2fe62ba1b14141608d2a5479b1779870f0a0f22bcad46d374a116f942412cf685048ea234ba27436d74fa263ceb2cceb284d2cad2603 (by decide +kernel)) (s 165 (k 6 7 14 0x8ad33055af028d82ef35198a8020890d3f5992d85d2ca9c66c9897292af647a67c89af43e6b349af384a57bc92dd2b192dbc8d69744ea69534b8b12cc68de2b608b7a719221ad272b7f254e2d998175984f179475c868d6525617f9661d78b001a5a3796190b57291c7079a8d1345e15065693d4e0666d356fa24661131542ba531e703 (by decide +kernel)) (k 6 8 13 0xd34ab4b4988d7a3656e96bdc068356f9a4613348e9760f30b81c65f3c5a5b8d9a8084df3c595a928d46c9c15c878b5e0203b528c101adb6bcd5ac538375a6344b1e3317980da6e94214d2a27d9c24a11fe2b21b844c4a0f341a4c4529b3381b4de3f48e68905883448eba5f1625e261d3c59892b39b74b7a744cc6a111b98d2667c69b838b9569c3d1011a589715c658bacde3c00531233302cc698d21a44232b8b12cc6d274f12e89d672b8f0452c3d2cf28ae5231261715c0d00b378bc266759fc93109a2e963cd475fb (by decide +kernel))))))) (s 89 (s 111 (k 6 7 10 0x214b6c0d93600b1c80f1620144cd5a9081385e8d5c3344d6a99a880267b4490d81a6d5e938595c04006eb4689481c2910167b528098034ea9d24099651023b3624a22978d36ae4b (by decide +kernel)) (s 120 (k 6 7 14 0x3e46a724582476043528c9e174ac715a74c138585305a0c9002d3278562c0b61a5820c01aa65de919a28e44f72f132186e335e6e367874c56cd635da66886af3818ddb984022bbc891ea2f4619da599e56b35c856cd695c6d90dde929cc052692059904b22cc7692233b15e5878dce68b13699e2b39b0cf0ba53ae67bcb0db99e40623 (by decide +kernel)) (s 114 (k 6 8 14 0x126c15fc40a03b4917af2c0c19c3c7d9669446a172889af399ae20663b025a2c240ffcc64e9f0c53a7af38165fac026729c29add65235af7a5a804f8198c5202c744e26a2f06a0269627956a830c7160a59d2c0715c65af2259e634699535da5cb8f000033149500b1e932db953560936563868832c6540d102c928b35d53adb63578bd5b034c7395b56d9c1c58404e4b (by decide +kernel)) (k 6 9 13 0x31baa6346e1995e196d3e1d311eac4de2059ac2d10a715cafa70a6b31b85031adb6c1f036d5adb69d32da147e4d62362cd3cba414ca0d1aac66370b01100df28a35b17f90a7101392df28a05c5e1e595a9ad2cb2745e22d9acc7695e19d2a140a6bd55a0183a533a38381b160b806f34ad6002c17040f1bfaf2c0db998d8498f000ec66b5902ceb9a52a6a96060585d6448f5075ae390a0168ab44403c1c96db5ef3ae44b58212b429c2c1f0e12b58007f9f4a539a5a8188d061903cc6c92f395019a991eb861903d16e14575ae1ca80c88e4d173d78093a7797a5ac1335cae0d07eb15fd56b4ae32143ae0911f82798e57060788d14e0cf686d12cc6bce738bc7990e9acdc1f0c8b94864880769f1595ac88b69f348282ceb3c7b71eb0ce921855f0c46c3 (by decide +kernel))))) (s 83 (s 65 (k 6 7 12 0x39708398e1cea66c862e211b26c0734db8a86a785953c46fc58284ad17007136b330b41bcd502b788a802537502626231a6ea7584db5d98a162364880e67cff38041abd3b7b2518790e86d278bb01cf2b0488a115b243c0e4c48435b270ec93ac3895b6700710619b2662d75db61086b022811c21caef0aa2bbd87278be14673cad4b (by decide +kernel)) (s 135 (k 6 7 12 0x39a242af8a8cae122100d314da50a2ba2a1dd995385155023c57a72fcacc126831a78a8caf0bc5862a30bc56075e2a2f021b050e902c467cd938b471da07d0b20163b5016a8588d06d9e290036ba365c25045650332182000947a58a4a9034ef3e60b4ef1cfdf83a4ed634f14c9b42b94e4d12a3c2d768df8a83c5088bd2d4b (by decide +kernel)) (s 145 (k 6 7 12 0x112218e80d6c073f563a8c2c5409417325aa30fcaff3f911a1ff2c335101ccf9be729f244c3b4e128e127deb38a1cca9e7711a134716c62bd20c47ebea800a2b119543f4e13716b15ea2b10c385ca83fa88c09828f4b89ab3439aae167b70896953ce7134398424f57e90e448a8423d2d4b (by decide +kernel)) (s 75 (k 6 8 13 0x8a73d2ea031a7d923fa8013b0e141b26c073854654e92ea9dd0869973758af89d7735b81cc72003ba060392188cf9aafa8023a8c4a800c38ac1060023a81ad548be58a2728b88b4dcc501a0ed401372a53765ad4dd83411e96ea34c798d8aa1ba9130ed3098ad2d47aa148540e5ec7eaf4a381b67f50251c5d96234268940239528546bb12179c46b4ef263619d81acc6830c11a8d4b (by decide +kernel)) (k 6 8 12 0x20d0a02d2e66a2102229e190d42a8061e96ab8789e8aa0a9a96aa63706b712ed2ede282454d098287a1ab6086c0d581001bad1fb2ecb13443449130f860b6152b294b448d6510c96e16041c0f5599e0c6d0cc6d8d0f8b022c0b69ba7c9c6f150045ea4570b4af538595a8ea9aa882ae14848110450634c5454800f9428341005d64428cb9aae314dd5d9957f54a848604bb50634ef30c23e5785fa801cc2c5d002e46a2ecec818439510c38522b5638011e528f4b75ca838063c120186f9326950d9307648160047597ce160b60e2deb9a5be6b80e539311a8d09a275480d6b34698e170e970359a343bc16e17f916ee411c24111b0d2d46a5b53 (by decide +kernel)))))) (s 101 (s 120 (k 6 8 15 0x46436b93cc88fd4140013b045dac9c050db1bc5a33bc8d7990400105988ef3c5958974922050540596294249cd419800da8cdc9ced162deeb6f20412e6bbcd162324a2cd4345c8d8852bde6a88c6358280c408c007a645d1349bc24e0c000a1369b27621af322dd8ed368859233c8b18b0023b4b4d93d33e061b680c8bfac568e429b973cd93708b24b10d66ae5f178b1265725da80c57a09a2cd876a3960bcfe8c72a799af86278a78812228b09a84ed78b2916d1112c60431f045b4500400c86885a61d33c4d419da80ef347a2bccc77961bb3ec82b00246647f05022267b44809cafd674e2b4516ad30d1238845ac38a6791a5ee630442df6b6c81646bce062a20148a460b2040d73b6860b010278a9f3167458f3 (by decide +kernel)) (s 118 (k 6 7 14 0x95b4378ac097cad52581f2b44b164be18e57bd17801e247227d330805eae12d37386011b5c0299ad680bfcad70c1204f540f6af59a3aab514e181352338af1458b4c4d92f3acced164d7643b6c6058a7170b148b71da42cbe2f15b9f0cb34583c00d076be01579c6641d711a417996d2bcc82c5af87ea9cb678018f30513fce04a5164afd157c3e51cd17e00623 (by decide +kernel)) (s 117 (k 6 7 11 0x4da9dc73c3808a49e19246b027ab1030082cfd6071799b18963b4522cec90e44eb4898ed217911d0e1e2bd01162d0082381d130595a28190054205ce6d5de5068b78116935a8470cfd46b86d6481059de6198d60cd6016ef579225968349a7c054ee34f173234632a645e668bca619e645988feb (by decide +kernel)) (s 114 (k 6 8 14 0xb4f0f580e36bbca2f02a723bce17a3ef36cef24580e170eb9435fadd770340385fa255e7021e1faf28d7cae301ed37668b83d4530314b56e5aade6e4473c10103c1f5d2d1dbc39c801ac171af349af5e287807923ef29004411f5917734896b6694c5e729a6fc3023a765839445c98d51796d6a8676a54f4ed7eb871458831a251621fd44604f284b2da5c1bf6fca92e6b7c8f0b3453435eed5a2c9574db45913faed6d5abfa01e2b9e434eb84d22d6a79fe4868970b9525cd7c304f88c94dd240d75b56a2b9cc56562947eb9cad7443ce060cef2379151fcb3c251ae670b47802264a55d6b8488feb0db6a031a6aed244d9226048480d11609f949b66b1ad79e0d14df32ccd02b583314cd0d68b8e0663 (by decide +kernel)) (s 112 (k 6 7 11 0x251abccd345a599ae1912cb45ae54580077b56b6ac804a8b7ba4d3a5b8c1238c0bb4d16257999c956803074b568e0ce14b005b1613426f0023a78b15f1799b961b40015161340b82d7036e9649dc102113ebb4dd702e6ba1daba5abc4c26cf7ab5a2cc09fd7e9b64df3b45945b2706e922c0b95e5227af966acb1670c1bda44f051e2dc0623 (by decide +kernel)) (k 6 8 12 0x3cc2e1f55a9f5c3b2f95ebc5e3c270b8d32b06031da6401873c8b01955a635de72b81da8e56bacfd62362f32c94dac4b5c0c93211915f93a2d6561356847c30426b970c07432ca14df034962bcc88cc749ba1911bced1182022bb1be489c19df244350cfd704d1c1100e148aeb992123424dd2d7c576392c72625600d759b55a31de6f2b5d8c46c5817ea04035606002420009c049f16206c58d68a00f303d6cbf5c00392f2bc51c816008bf50009e002f2d4da80825de40827d13ccb5433ccb6ddadb6c8d893680feb11873 (by decide +kernel))))))) (s 65 (k 6 8 15 0x7e7f22186393184435db241ce1566fd08c26a568992e73611618f31a7cb3931b244643714c23631e68caf0c46c3051bd18888ec10df9bade2878ffafd48944d17809d2893e286e70c635c335dbc4ccd4bdcba99c396351b92c99d463953e5699d465b43698c861c1af94c117dcd9ff8b64873018a272b6c683ca12c16c29e1cdca8201c1ac1494cea3205b4c580e695fd78e3833a755185c560b40a32ec41a24705ae5f8907833a46c024037008834ac9a07519598e336009941ce4b3505f0c5d8356276e6a4a0792cc765e215c19e800b2b1a0e324405b25a1037fcc900f57085d977b6400e2222325b83192f02501d8c863ccd47324670501430b41acd4bccea36cb9214cf634482a0f8b52d99893 (by decide +kernel)) (s 137 (k 6 8 15 0x2b2435a85cd1457860494c36a4d867ea05258a8f31a69361bb314b5dbd94a457d91a22d4c79a137c8a8f3f50292df9a2d81c013c206e44fa262bf902e2b45e00525d7ec9360c3f21bb4d60422bdcb970e097eb023681725ee599b5304e23591252ed6661688117395b0c6629754c54b8845284b1df8a4848da84118962afdd0915b3089c2592234488618e4870d80e709060fcc73592210c3a08b17857b0c5a13c56ca51878d4bfaca990d1a04c095e1b505489a4dc51a759b1acc99f588d14011079a4dfa1a224248bc245f58d352e56c90aa91823c43531572fc50eab1c8b1a644e16b36435c47f5fab1c79bf345121c296db3fde2302cb9bd3 (by decide +kernel)) (k 6 9 15 0x568972ca87345a3d555586b58f349a44455e0f31a64b4784cd09c642889223ad56c2965052d28434fac4693409b911f58734436ad0851ca9170f1818f33e71909a34c26a1dd5e808030c29973c70e8f00c816a0476ab5b940edd0869f598c12a029bad020a079bf3050e72980e20f160a1483845c6d1196d55a230bf575aa6044a7ca610fb922e36a908de9d135502e3d16a880758aa960d54097900c6b36ab9ed42653530207355458ac0171b4f894e1acd8188c4b59a5cf5c2d66bf214465616d4e10e6101386788de448056d6fd882823b49d467d42988e10e67cdd488cf803819311951812c08d4b55e0aaa4406b1c8114f02202311be713864c639c1a0df9fd60ad35f904e14a3f108e4d66a11f8eaa187d614c16a4d63c0b49a4461e17158ac2058258616aac1042505534a65b61e10129a96ccca98b7 (by decide +kernel)))))))))))) (s 83 (s 99 (s 117 (k 6 8 12 0x81a1c2bd08d440d7044e9ce6a9441d754db2890e6e96be56bd6233254edf8359a5c5a3244b56bcfb32a6494c68b94e15356b96a42e06b4f55b27464e592d3a324ae5566bd66503455c85623652dbf5e0cb6a772a83c3674ad9367c1a260216d58d6937ea0905e970e9819335c8974a70b091a112dcd522742dab026c960cb1463d04a4e6b94488db9924b277c8e161d16a3 (by decide +kernel)) (s 133 (k 6 7 10 0x3341f20951a1c70e841aa540170a1e1779124676af22341b2a83cf16002d738007a32e61b5e9443438ced32c011a0ec9964b6f8db2238907498638ea68d189aa61844267f94c9338afcb (by decide +kernel)) (s 61 (k 6 8 14 0x7359780102606ab0961e82a608cd13e8daf8304e70a170a33447a007e3849d01e00260002668a03c62a2368806aa95c0158003c6897268266658258593b1864142e023c480509586499a3a1c6489eb736c9e19c554c499cf36d4daa624227730480a5819111786e099a2d3393076acd7470c88c4c9688b1a0d52806f358792202b61d250644e9247b1d01285ed4d180e1633b554830daf58046db4100e307a302c46857a42f22618051973 (by decide +kernel)) (k 6 9 14 0x57c866a861a3c6a9e4b0f924416712108d075365294e87615616188d13a0db6bd68c57065ccd40fa9a940e7f913873d5ab3986d2aff2d555a0e3385eb87d56c36dad5c3079669e095f94b9e8d899ac4d6a20d26c1593d4d9dab965f3a3c7c941d8de694d18bd6f454241ca62bc6e933ec6d5b2c1253e9a85cc498a990ae872c12c12802d70c0600403c6994a6f71532aa6b96004cb2d4ec9e1228817c902ef902e9203619730a72be099e98238b18abb38328138d36f042a1a2712022ba1683c2c950e234cf3ab1a2c50e9cb154bf0faa320e1d2d6b95155c46fd6396afc7eac702e4a0eabfd1334a639f0e515c32e494c96812060b588d75c2c72659a880db630e615d93651be920339a2402e92a339a246a70a2a8341900d52200b8cc314754e12805505162a816be49905644cb9953 (by decide +kernel))))) (s 117 (s 95 (k 6 9 14 0x44c172a02db3d2a6f5a6af12e45f8e8f148e45e504d34cd64474f6b15a6e897672af54c218b9344d378264cd13a18baa52809a26859656d59d60b64315a6380cc96f8179d23804ed38d94d056698e6cac5b537ca51162cd056c3ccc2e8be1d0337cb0d8836bd656ecdc683734909ad172f22b2f6bc2f548b55ab4491133cce170b41880444d9f09266e4c89e2b7fd15784a50d1331520e02f451ae552b6aec709ca2ae0b4abc29165353c2d9388d6950358e45933166658ad0db2c18c42ac4e4ec05eab2783cd09243bcd702acb45b18d78c80586cb76bc56163c502715833465b2db68510c8bd2d26b015856bcc809ed50d8a1648f298a6b74e532f71a8404f1a5215cf6bb2ef327ca64c842608b186a36cba409f8f26df31954720b7adbc4e26e9013c609a4e48aec623 (by decide +kernel)) (s 115 (k 6 8 12 0x2aab23f07926e79c2e399e76fc5066d91af2381a12e494c9c773cf8d085307f035c183a1616e4c2b2cfe48735839492433af17c78b810b1af1c16589d6495c87247b503f18f66059685ea7c30c8bd5dbf1b242fc0ed901ddb6bd6d70385da23c8b2c1a0ed5b907eae372a42c182f49961b15ad6e15033b5c628ceb04681063d62b4aacb0e6aac58dd9237c8a2e16c90b32d2b257a25b05c2cd74b07a56e256851c0668ae0cbf8f13214679021e5c9fe50b39ba70b0573b2f2b (by decide +kernel)) (s 120 (k 6 8 12 0x2a72a8ee4f9226188d2215629ac470834364da64745c27922e9bc5186a9caa272ceb3569ae5b17a508c3f1e2b4d326d35cb65a00cd8ad70b55c196db6942bd2e1728eb91b4da6edb4688ad984e4f6b848462c47035ce2da6461933c2b727f904098ccef1c8134ba4bd19715e64b360eb32cac1c49d7a335a5ac47493dd3ccd96db456997e9c23151e74918b309a75ef9e1eb11c73158e3132441d2735c9d04d63c4745fa63b89db992997bcc3328080c8e779106462cb6852adc26b4c3c2d2b (by decide +kernel)) (s 135 (k 6 8 17 0xe76ab6b0dc69d4091b13670f325cf8cd275fe7040f4af2242e66a858650b06a509ab358ee9cc93b484636470392715eaea5cbf4977218239fadd2d5e0f13b7b65ca468449f0b5e68c5c0c6b11aac627aa11dcd482170bca37832cba0c4f50364e1d921ccd58197e33c991ae965cc2b1dae3432b5e06f59260e5c4221eaf8a1e56d9d2c52085e2b0f1cacd10c183b7e2439838381a0d164f34070ee981d9649412369088749f49d6cbe3619160b16562e1f7cf94570b3262b2188eb05b61048757a0661cf158506232d2b (by decide +kernel)) (s 145 (k 6 8 15 0x1ca840e5212562a65c3822d32344e2d8c2e23870b471cd531ddc6953f1e25c61d2a842ccdf04c4e67cbcad311a16d9c2105cfeb4492e0d338355c470952bc2cc98aa112c73259a4accb44b9e93951de9295d964b430e7099abcd9f626a398e6cb1686858ad42f188c2bfc9285f941cccbf265f68b992e1e1c328e6d90e19216e36c98501cc9d825675af3860f0e426582d6bc49972a0f0e19153aa6893bf008a1af7997da1105a0d1609039c265e3371a7c5ce04a745820cc2e0b5d9c3ab23250661582d8e608841e164b70b0192e70bab5c8b34264b8b87c16d63911e2885a3832c3885c0dc6e0d51bd0112f3c51140d50b8639c26cfb1830ac1b21bc111d9f50b1915c0f4b (by decide +kernel)) (s 140 (k 6 8 16 0x1666b14860b9c820624ae143c9364791135c3632e78a23c6934f8b534958568346849ca32766e9dacb6932c629426835522c05a81c7604b1485250abc5c3a13a5d3c38210bde74bd9d212e14da75992edd2f19954285d25e995010ccb0b5ca136a6d91af436a760ed1907369acdf1aedae03359be58222c754e078a0c25a55a6dc2e8ac2120e999ab2938318b96c695b64c873835ce0b2f25ce0b188d0b4489c86d76cd1f35de419d9426424b19732cc01ca5307e3fac5235ccb576f69b830e192e58bda6d9320e033fc880e79629c2425970d5786ab993812d0963d5b293e53112d066b911634acb3e782e565a2a55ad2a72c19b11d78983cd2c8478f9529b23932e068a2342dab (by decide +kernel)) (s 90 (k 6 8 15 0x8617a91d93e45864635a9b5427de13ac8153a5da759a62139e3319b34d5c2f8614a71cd76e53b3874656d6c4830b7c9168412b64fe788cab31a1cc532f176b07cfb1642342df2459480736423426292a14dc034d3693375dac6e6346855c285a1379c0dce431d445138416bd6ea3372b2198d5aeb9a64c992f79961715b5331b822f4ac5f262f02395c083d1f5ba52f06bbd12182340336bbe5699c5f262f8a84f2b0b05a75e0328af4356b4db239918512cd36bb3044a2cb1c8c8ba5b1273570f40cd2b6ce8c107061c2db236b418284d9b6fd49ac1f2dd375ef82dec7e046d94279ff22dc19fe7cbb195d53 (by decide +kernel)) (k 6 7 12 0xa9c3d53359a9042d72b45cd5275bab0764d12d3a066b90659695867062c4e4dc6a16031b802b8aef3b5eca3bde6c8b9d2b16d7b264f9685b2d42dbd89878c461942c0835db0c8d812d06695b8d71b836ff1e8feb (by decide +kernel))))))))) (s 109 (s 120 (k 6 7 12 0x2d6696b4f95b140e9c29976a0cd6b423951222c96d3143272f5617ebb1eabe70b05ebef9a11d0e399a9ed93f012db68549e82d7a7c246a28cb2513d948babc2e54f25b6e9d8f178f4365a649fab11c0d1516296b14c1e38e34572cf6c0c2655e410b16ba188da22249a3424d7770d59a4f9c0fab1e72a8c533cd03cb938aace5735be468cf8182018117e3 (by decide +kernel)) (s 84 (k 6 6 10 0x120256868df63d5b08311d2f1f0f00f2f405a8d42758188f96ce03f2f940e7911815288703901ad6999ab025d288eac10201e332d14a527299703d4803c6c3 (by decide +kernel)) (s 108 (k 6 6 10 0x192797cd0ccb7cca9f079ba446caa360734218b34897861a93351ee2ae9f03ca1c572b404604d932751ab5c0d1e45196791180c736ae582384b0332c6b (by decide +kernel)) (k 6 8 13 0x6aa8d4a5ad46a120f563ba12501702e143452fe5e1f567b70027020db6c9c02de0b7123523a1a03eac56fa6e9954edaafcf9db634188f144e49b22a1e68b6cbc557c9d21e2d649b205ba5a26abc511f0f120dec87be2d811f5743358705011ba423058f09fae0e4d86ac4b862869fac19a4f83cd6b11acbbddab07e362c941b92d964be334cd6f97cb812cd3d5e170c57802fc9f117f5586acf9965c50ea81b15d8faccb81cad28072f178e3503c7935c70ab4c3bae27c703e5800362dd528792ad4978f009a2569aa068be906384ac7803a1bad083e573225cd66bea83b2c478a6409b035abcaf5481f2a0fbd12b59a6bbc0c6b954bf01a6bb8520603b1873 (by decide +kernel))))) (s 101 (s 112 (k 6 6 9 0x15350b07065001b68e004217abc701f5830e70be99bc898045a7b56b8602c9ca8f347eb064351a45c933565c34c88db2c0647f5829accd97e4231da20940be501d8c8b (by decide +kernel)) (s 122 (k 6 6 13 0x1f6ab7f521a874c883a2e65d96149d910959ea586083149c08715bed507b42ba532819ed655ae010c79d2d02f1dc72a2464b4156685e3c311ea8e606aa5981f02210f2b (by decide +kernel)) (s 127 (k 6 7 11 0x43791200dd382162cf68de2016b1703ec91605c203d364226dac427c0ed30991a938e016a385f22226a9345483cf02b37cbed119d6c30da88822e7de868f043932a2899c0f1443a40bec80c8bf2c3682d1a2202dc08d8044038511ab405ba46f819118b81b4404f0ae60d10898adaa74b71974ae01311873 (by decide +kernel)) (s 97 (k 6 7 12 0x1cab4277c8d01e1b4470851100d5b997aa1427b4c885ca62c0b09b1cc028d26e1e0ed7d637b646f8a6c88eb364d4cac0b6ced7b2fc85e0cc8996640336949b2b577628c36b57da720190d571402b37da040074890db6cdeb414a38af33aaa4c052d528c46c3 (by decide +kernel)) (k 6 8 17 0xe3701025aacb55e10cf992d3251237810e06fb48ec3c8554675a2a8e07b498a4e6bd4f9e6b4e986491bdf2035210cab649943e5826028d94e8fb5a9b29d079da5a84c7da25f0c870aa8f361c3e7a6d03e028d94e8fb479bb233d9527c321a8d61c570f9eca0ded215c24643626055ad729839d024901202b6cb283300542983caa93b248c6bec9524907c000888fd7d9d62938ad17db15c81e61b436c579590df2f903e400566f909aa426f23219968a91f275b28f159b0dcb041995ca050078c5f2c00065a32011ae0a40115faad1168bc14800799646b800cac86291e53793a2b168b35c34501c7146e3 (by decide +kernel)))))) (s 133 (s 97 (k 6 6 9 0x564c84027b244d402488a2b2035ac86ea9340f004421a205f1766a3c2d145a028649f007d1a24344828ceba501a70db790af640321e3641b44601078a8c8b (by decide +kernel)) (s 89 (k 6 7 11 0x66a015a0b8a185a8c52271499623608a68908c069967ce10a4576ca77121a7044ccd44906170334dd110955686830becb94d6535c9324cd544b81b28374001c95400f38c80e1ad6e93e58c8653655c7558218e48bf962971e2c28c124200044468329ae3c6de7b4cbbac8b (by decide +kernel)) (s 81 (k 6 7 11 0x37479286cc1d08784344aa91c79e221470e296bc47baaa5fc3c546771638dd1a8d42f2c99e4dbbf4228790d479096e38545a5d885c0874a27b8d1e133d1d0e95dbd268033861c264cf2e0f8e083ecbc90bd5065925683 (by decide +kernel)) (s 69 (k 6 8 17 0x188df1942b047d1e50325be5c7a170db2203805a8de0eb1443c4ebab01a8d5182506a6b303d1ea4782df88872a808e2039a291c39632cf01e436351a2d8eaf2ea98cdd1b50794df3d43a6c623321e41e3297a1223cc86337441c69414d019d7d915b630e6d5c28745848f31c9d7a3843981325b345348e0cc12647344e1cfc60984399e44843b192d71a84f9b103119d7970a8c899290c583ed68a45d7d7029965c62917566596638841cd1ebe9540072cb31c00e33aeeb85469d68f5375a93 (by decide +kernel)) (k 6 7 11 0x18ade8a25c57514d8272a4754c0d53751475933c9a4dd46c9d17c6e04b0e70c0f394d8269351f3b97bacd4899331a6293bc72458e6070929a75c1314f80e71347bade4729b609f40cb317fa7ab123ac96c0736adc6fac7207a920eac51c81a7301aa096c7089c5096eb05d5458e7a9c510e4838ba82e0e091045a164b433d481c40c88064cfcb (by decide +kernel)))))) (s 69 (s 95 (k 6 7 12 0x352aa3cd540ec5f93a1188f351235ac10600d3fe488eaeb4da4c121e10d36f01e28dc6c900a7450204460346db48f1ee1b64f3462014dceb10c3f1e2a12f8ad0f974e8d2aab44e83ad571166946b58bd963cc111d0eb2f9f5b9ce2754c628e4e66856b209e214c473364311d66a8d011a3a491ec3bc89098b4431e763 (by decide +kernel)) (s 115 (k 6 7 10 0x2a60e94748a7447e812e155554eb4add29475a372dc6ba4e86b45181f03a4222c1e0c5c48e85285e8dc7a98e0de8fe4cb6a8685381e8d73b5073a22d927785056ed665593bdb2ec8180d2beae96a26944903daf1424aa4b700f20d9022524703aacb21b569b8012b420e683 (by decide +kernel)) (s 88 (k 6 8 13 0x49b2f219a3374633439aa559e2488022fd18b07003cc86e5b243be845f2fd7b20321b8d53d90610d523c566a37b295873bdb6423a1b8d02a0237321588d144474342b3f1a8d040aab448bc4910010d33e0981cd1400f1160fb2f004c46835ce1712d3f906d13a0cd51548f286659ab508d598a44fa7f28506b902c8b04b64788045536c8527688c073b4c827226436504801ac784482c691008230e763 (by decide +kernel)) (s 124 (k 6 6 10 0x42c508408a3cd28a6825425633e26ae325350517f588da103523ca2ca6a0c2dc6f83a103c4ac666be1071644d46ea7affadd528784dfa9abd4f5e2422603 (by decide +kernel)) (s 130 (k 6 8 13 0x66820aaf79026ea44f52e744e872e141bae8a1ae742e7808fc79ccb3270489f478d52e3451387106eba11479d0c99d2613a0ca81e633439c67419754ff274a9503cc3908f3419604d57ca4fe282022625a2924eb6513f8e57c1de44c3028506991164348f33a21c56eae4101dc884691eac6511f8e10ef1cdb21481b99aa68ccb5cc120f2202381d6788081381a2422743789a115c9e224dab35b004b8b2a98f37c8d52479910815c447a33aec6191e32e1e212b53aa7682839d3d0b1be40a391463cd53e5eae45188cb6fde65c0d46de4cba021599a546a50851a8d254ae870e5744e131a68ceb860e8ad43ceb68d216467590fab (by decide +kernel)) (s 112 (k 6 7 10 0x2a05c9c221a2d0a0e609e0231502101b68eca230e7e3c689ab1a2e18f30dbf9e3d2dda1ae3244c869596d76e9b7cb8b2da47b1b5e341eb1bc6569eed7a918f30408d2197ae876378887558307c66478fc856dd71658c4703 (by decide +kernel)) (s 127 (k 6 7 12 0x51a45f8434206caadc884072121cb266b4d42f101ce399d153c60e040954d3781c8c323c860615c307e1a8d3a61a8d11a90e0f2470e1325a15c734e70a3dc39a972f09d0d30e0af539054498f332227a933c790873027a91af0d03a8065c21ccd4805f0079d5312e10daa0eb870bc7380540d560010d7af2263ce8b (by decide +kernel)) (s 107 (k 6 7 11 0x2a5952f5196516d479856433ca28f3a1b2c1d28d787879aa83af1f5a1dad5028a31e68aa28baa8f34a2af0c47238517468a5b6411321ed6898e501121b317c2ad38313aa35659220a2ae9ca2faccb (by decide +kernel)) (k 6 8 15 0x109b51e674ab1cfd48ea3547a2078837e0a34e9878f941d40153751a95002b51a9474c3c540f75511c21cf87235af18075a9321ad142b11a642aa0ebd18a8714257885f8c0c52a31e6e5b8deca56ac51a048ae43c938d7f951bc5f0c87e9c251b55c4b51ea52a33b7c881a8de1e8f520cdaf2dc6a35523c4a3272e102049971cf56ca11e28e479950f98183351a1348875b0d14cfec91c79aa88f874371a8b84e984b42b6cf0842b843bab2399ad3a2261a738481e085e1dc084740b30c73e0a345453aa1c24cf02c468e1223a619533510c02f87864b4880b51a05cc9468861a8d54cb9265a381897e3 (by decide +kernel)))))))))) (s 61 (s 111 (k 6 7 12 0x42910887863cf247cf2ad46a2499b8e1207c3034a74d904e3c4a2668a742433c4bb1ba64581382b5c02561b60001e7431cc5704cd5299f031ad14088b351e61b643d0e5abe1635886588fc7eb37bb046d10f3424a44c04a70901b35b65d894b103b2683 (by decide +kernel)) (s 75 (k 6 8 13 0x1d3ca75daa140ecee9f3d16f285997ca85ea8445b8dd1a538dd3c342550c99a6d54ed7c15701d47129ba4e911a81a288fcb71a8509d70a220665f56891ca16b36c61f68440d06e3700545207a613000685e5b2d08a114015f6f14a09cd08a6d801997e3b500474546034c945a90c6b01aa1966887794ef44c322fd37434475095ae40995d987a728908010d161fe4028c4719dad5f1642341973 (by decide +kernel)) (s 81 (k 6 8 15 0x1bcac3f2451228e11e1110f406df561e80da0204278643c769870bacabc40fc046a8c0bd63975a3c06f01be4a08bd0891c79896e354901bc54800e1743244605e4d15009424f4557e48976a6a3858f291210d4113c54566c940d62b6445e20de69468eeb2e7936b88e7746b9853121261817d0d0191f428de68a0344265a2edc932000f3e0a3aa6bb4011cc94686ad46ed43e582007bf051913e572e35a9c1a3bafab550dbd7fa90d116f0ce2518f34542565348bf0025023048046428f4743ec88dc165bb11364e1358cd15000514e8b01162911a4cf138009d992f26eba0c535d0d5a4d38f2e0609e1eaecc12c981f09ad1489e586db2c4683 (by decide +kernel)) (k 6 9 15 0x14688d0ebd4abe32eee3813997365a25cd68b48889bad4064b89ce11e096236cfe12b80ceb0ce11d7c00cd466f57e066a51069cd084a061b7828d8003600100b2684837583dd012860cb4c19b8301f8f1e1804b474e1b4720321f248b86d01b0f56c82975fa449465cc8b35eaf05c75a9a65d5aaf8c368106d5627385465ce6b51a856443aaa205a3e4899615f8f15e5242f23b0227886d61b299603152ae01465cc8b4556870f9eaa25ccbeacd2a0078c548f108e8cb99d704c0681706dbc04f4424a35501a078cb6c935ab319ac0ca123e022196264d4c062a8901a8ea6ae6ce858176a94e1a26af0a195d645aa48192e68353b1a254401468b02095759d76b091035c0ab0047bc89d3be345d520d13c941dd7236093b89593f562e4a0d3bc36de0807456b0485f97096af7439a044ccb81933 (by decide +kernel))))) (s 53 (s 97 (k 6 7 11 0x2ac10e4eb9934cd81186d82e4c32c5649c9320ad7240478b00a1a652144235ad59ae62869f6bb01205e0bb211daad211d1321580d22291d990ed29b639a57a42b8a23402f719051e178a824dde4140d62b77cad9fc00d151e8c73e00ea046759ad1ca9713d2407a30daca036552643c440041a2bc84cbce15b2a9361e295134009c2bc57a12526ab61a8c8b (by decide +kernel)) (s 89 (k 6 7 12 0x156b8df0842344d1fc32a508b187385720dd9429a8b043c46fc40056801202ce2365ba00958735ae1654a1114cca5610bfc68039c0c46bb02a8e23494cfa0a08080afab657620c921451595015babb35af0b75eaf16915a66b5da69984428a624394075f091b38730ac8b (by decide +kernel)) (s 81 (k 6 7 12 0x16688d42dd98e275da5542bb4e10298695e3d923b05095f0d6b458e1d2145e4923928170e6a12b4cd92811ea55709acd76133d1d0ed705a592a70ad2b5cd02533f4500279973a8d5221d9c0d734172c4640bd2f51aa88f86f983a519e8a03469b487410beac36f04c856474bce6b8624a41e4cc5c3b38194d83ecb3315c99a1683 (by decide +kernel)) (k 6 8 14 0xfb5296f239662913538e3c613639ab34c9377cf57d703ecf809ac5faba02475f644ac07311be78e19e39ea11c2a8ba5bd2f955264325fa11b695ad49f2ade6a17e81114fc6acdb2034e94210457349044a062ba26705ae6e886283c1c0d150b7e13d40282669784d262081c28744cb6008060a3f19168fdfd7a24450db20cb10b2384c9c064344a25798178549a248806c3e5a53799c029a2351c283d92afa92bbacebac952de8971a297d0d137b4190341a2048e1d58c39a53 (by decide +kernel))))) (s 141 (s 97 (k 6 7 10 0xb96079c3c028d73a961fe5494901a8d5402908715ae55ba86506fb400863584dc2855174a421a568fd293f20584d00c3850200e9526436db144a4ee794ac2d4801462309aa4010acaa4db680c86892001478b829243eca5602eb49a07fca8e96a809dd7d30c8b (by decide +kernel)) (k 6 8 15 0xf4d100caeabe9a2818091a2c5ea60115d64b5f23c11032242d15249d8aea52014903548552362d4ae606a4c276309aac01b25fb377a5675f674f0372d5400107b80d0075f655240397455ea4c8389cd54070315509dc54abba00958374040951ab2b6f1055d28d9190d49ad6ab7515d5b8ae010758a8cdba01916db466a73fa85f6e8c99c0fc694e66c8d91b8dbad8b1ba42d110414ba275a2c080f36523ccd3a0530d2b5ad36c17262a409b2fd7ea3c0bf142f79a67584cbafabc2dd2f4620ab100b094f7ba28113725ab791404a6534cbaa68ae7d8c5419756d4c96a81cb0fa809d93 (by decide +kernel))) (s 149 (k 6 8 14 0x22a48bf521c12c96fd58f9479073a49a77e0fad2992a240456a91e252ac57434dad48355aaeb96ad5409c9d56abbe740f1ab0238d46925468e87e9c241d0625a2a122a13b354ea686a00bb2489897d5e17aa752a44934eb8278c1f093afeb54eae65828d39be46b420766aa05d54898978597325b6114e989a8dc1f447f4f9d483c567c9822521839523d041e44a42c63ce07cb07e5aaf1e2c000f34a22d1803df940680c8b1ca5675a53c532c362f25089d1143ca1c247847f25033540134625a8d424a4ccd7940d06ca844751bc10a86c5eaa3eaf0bc5584475d14282e55075617298aaac555be2c08b1e66982b01cec9ef3 (by decide +kernel)) (s 157 (k 6 8 13 0xc8f148094039d1c0e14a02f49520d12c322df6b1ceb14d9e4cb043ecc1580e62bc921fa91d8156896392486b5c26eff50a4221b8df22096a578a3ce86894cb540d32046a217c91e68351bc10a8e8a7575b2a110fabc2cd6903af09c1b2813a7eb1180d6140476652d4c87abd5e170911a0eb1502bac3f88a9495597329bc9bbd96b0c8b04a0ba81c291024463c56709818567f270a6b49b878f019d82186654784ce0b12258c39d9365203792d75c2dd245817f90e0a48be1a4dc3c46a8d5ad92850593351a21060d094e06e923c29d7eae49429b0a0d0879d881b5729c2850bfad52a93af978ec08bbafcb (by decide +kernel)) (k 6 8 16 0x29ea75baea5ae035c7694221ba685e586fb747740cc998ab8a0831c1a74025b2f573592a4da1a0348966a05fab82d46f0a3fab8d46f0ead472912eac5820bac3c5680f3aa2678a26eb34c1d078b550c06f57059ab075abeebf1d0de251a7420599ab8aad11ee7423ab51c27507c2d0160f3351a2a0e7634a6a925a55b65157923aac3295c4f270657385011375c3e76d57057592405d75699a1a3ce10e76351a27b94edf1a0e2fcb0c8f1ebb5156b9ed41e41763dd5f0a339f24784cfa809c653819cee032aea4a764cd6911d0a837c3c99b6701d0815d104dd5ab813698617c535bab01391e034ebf1a2c04e293af32c30be251ea7182e23b1973 (by decide +kernel))))))))))))) (s 89 (s 125 (s 84 (k 6 9 17 0x120731b67800246e983a40b512304a1ea4626e5824383c608c25b75243c1a7abc785348383c31398225325a8cdcbeca8d0a6cc5acabc590600727680607498eeb7482e001f960aa3f59060140605b8c12db05d19c583b4034c69ce26a30abc59a013092db3a43c01a631003f182c0108adccb24a20c700ab0488c4b9ed69548c418d33034e6096125964410d938831a16a374839b5d9c19ed6da94ee6db30a31acd86e3c11a100d062a80bbe01382b25a14e51924e2882694f96aaef44ce830561a87a6aaf36498689841a332e60b1c5500264783c590996aea45e30f03ac0f6be58a31d0010a81417e1d7c01fcbe2d96b1faba2f8eab6db148019667900c46cb4aa521582bcc97cb04060bac96336580cdbcc464091884192f1e73436df3e2918002c13275198c4b (by decide +kernel)) (s 93 (k 6 6 10 0x116e02531a62862a63c62a558ae012c2b05538d6089e0ad72912e20085e35da04a188d16e0427af1900548544e529c00850ced2eb60b0725829d795c189683 (by decide +kernel)) (s 90 (k 6 7 10 0x3158a400a180154e0b55e5bcd2bfc0731adb21c94b8c1a56ab6af6c8355c166a697a5a6b364600399a5789df552855801231ce402edaa924668c17d912f068305da90194182830623 (by decide +kernel)) (k 6 8 14 0x38c6e2ed3388aa5266a3494496e31d2a86041c966be26b9af84e6eae7af1c769f023250bcb2e0d343349d3c63ccd5c2566be04714cd6d68841f844bad4620c47170a8c40210b07072dd655c2a51aa0e4b9ac95e92f7293d2b14d3250bc0b654a40191e7437551b23118cd8a125c39620869320b06035ac399a8160e5618071b8357059659018d6d960cb681d3d542f008d598cd0230c26f055e62a15c56ab64b8a000398a4a8038318563b6b354e580d0e60db21cc0032525bad418c6b353a10d72d689452e592ad397801f965933a8ed3391272d69863ccd66f21ae5e641975218005ad2b9497046f8cebb2da1e26b11b33 (by decide +kernel))))) (s 93 (s 112 (k 6 8 15 0x214b68940f818df00335e530406b655e6001aad1bcb6e115741e8d5e9998b2068b34f91608d16cd25287aa44c3e592c0b4510cc02e1d7ecc6b28d643469849b60b9ca5381ca8569e741185c375aeb42b5a9ca14169402c7217ad414294c07bcf57022d218de8b703266b5da2722c0b84bcd1057b70e9e170d332922318894b704b06bb6284b0b81a2dc205a2f152933e958d80822d92e056c1178301b5315a04397f220c605a7038cca6199ac572405da4d4840c2f8609818072632035a2d45c2d92e2c60c06d5a3b42b1921d03a63b404029a2443a185be4488fab4346c7a5ded21007203c1fe40213a4058e818c150a2fe2b3c538485438cbd6bb5988a258b311813 (by decide +kernel)) (s 107 (k 6 7 11 0x6524ed126c65352608332969ea98ca653a033b4ed635da701805aac280ad78905f8581374af19706032390d0ac3c86e2cd05755fe416851d305a153598c16d83aea5c730311d0d9589369264056c5858a5a94724c8219d3010a1537d28de1474c56e10911663b4d9c722c6a1d791b2cd3160046a3 (by decide +kernel)) (s 114 (k 6 7 11 0x1600c3000168914cbc2ab71ba548022f6522ca92ec68b5091bb0d0aff2852595ea9d10847438525cac441d950be48559e4b05a26350b9116322c723439e198d3250b0a33a68b9ec60c4b (by decide +kernel)) (k 6 8 13 0x936d2a4e15f6896e365b4cd2937480e861b456c0e12035222445209763b4c3080c8bf192e1e94e566e149a5af57c709d58bd6b75a87cde0b200117e332d9202558f2ad920009c594e34cea91197e392c166916a5119d2d6e389a0ade6f8300b35e560be382108e8605d656f4571a200802d68a01c70903e078ccb45a848dd16a11d32bb4a108e86acc320b687078e2edcaa3c770cb167923f0a4605c275cf245ea9138f54169d3a18a668f2279176331a8f9569f6910abf06ab5617b824060d198e678ab143af804b79af344ba1599a2ac525402c6b58a544d78c2b053af8168528ad6558a4aac7aa03c6233cd3394cbcd298604bd5125a2ad72600f4c8830002bf18adccf05025c91508dc10465c06a4b1916c3 (by decide +kernel))))) (s 84 (s 95 (k 6 8 16 0x450199ca01600be48f3f2c46cc8007cecb2cf0423dbb5f24792351a030a609676b9aeb2cb85b0d8a528563cc19be5c3e479552382cf6888429c573cbd73ee3ce0ac6432cb875a5cec092290d127ab2eb223eacb225600b32e1023ae4932b073448679929429c8f29cb84121f0eb26420c80351a6498596af85b174c8931499f8595c6756c9eb6ba5aacf9dd7c92ae836927c12e467344855c265545cce689111ee7cec6c3 (by decide +kernel)) (s 115 (s 133 (k 6 6 14 0x36469c19c4f9242c200f9a4c8fa9c49385122b09707745c80fa982e0cf8b27ba451960592c519fb581eb44cf31e3 (by decide +kernel)) (k 6 8 15 0x265286407dd765be5d4f582acd0e784558ed61247af05555cab5396529caacc832b41cf7bbd38ca7312e7965c785d2a1705a28110606461e6e0c4b62623698540a6403924e4176a2325de969062c030c0078e0b8ca304ccef34cb0582eccc189624d1c51255013d0963b4009739bc565d5236405e381eb419cde2b3c69d783d74b55b8f1448f5545cf101edc980de26cf101326b8ce1e29c2718314e11324b6b0e597ca87e512cc655e2c1c0995286360b901f8c698cdbae737f30517edee900630e56ed725ddc75493b2f14a3003abea989263582990711dbc5200c61cee6097017ab92624dd4532370670e3e6419605c6513036b459381591961c7ad548f34748918d802971c0a646c249a2c9d83d7559f3 (by decide +kernel))) (s 120 (k 6 8 14 0x8713a60d9d97ab31c205031642e40b72d28725c618e693545ccf6f56635cd539ecb572e5b0d2a925dec427dfab319536e789d79089e18ad31a24aa2e60eab73c6756e0c69cc15db8d567902ba78ab48ac14c81491b97ea7972cf22431b8ed20b964a7c83e6418431015d645bb28936532663eaf0b1520598127b16364e5cb0c33260d8d32ec305c80b3cd5721830332d173243615588d8023c4cf1195d26aa939561c753b5b2770059cd254591d533266312c127906e430494db0433a60b71264aa7495ae64026e5e365c365b8890cbd8d8725ce44b8571ce3712e63104be424ea6088f2b265a646049c93ac9908f1a4d1a0f02b4b65be1c32dadb2372e0064cf155ac2b65a95ccdb3c8706332603 (by decide +kernel)) (s 118 (k 6 8 14 0xea5c3db63ecb326a4ef36a8b98a7c76b5b96351bab55956397af5455cf6897c990830b92026390ae23a9834cf1260b3993f10850ab018561b4ce27d650699c89b0db3c28032add6894a6ab922e79919a03419ed02564f803b1af33ce225a215f0097b2aa7a4196d26e0dd46c9596a36b6d572414cab948092a48d04b4648f9d8f86ebe2c1cd73fc2006c654cb2830b95b0c2afb2cce53289a632a7134a824f13041a6b904c67cc4b3ccaf00a780c806eb9932f632a92c0b (by decide +kernel)) (s 123 (k 6 7 13 0xe4ab85032e0b9634b2491f16684102f305af37c6d60cb082075943f0c32191acc8030c952044cbd8c0bafde2bc4490e1ca7c75381da8381ca7c207005b2d708013e301d533ca54d0a68570658219ad32e2401d65086f1cb8326f43912605813 (by decide +kernel)) (s 121 (k 6 7 13 0x636cfb3f884c6f83190c1a64d223c3e7ea318131c99c40e48644c2b3cd936645821e298d79caf2598e5a67c76126d8d467d586d7020ceab4c96086ac12e0659c571d83cf285652159623abe19cd7aee7b2b948f1badb190d73ec788ac1b3cc78b025816cb6c0b7e530ac126cb6cb92e3945566cb4722598cc9964b9634b2c89450a7eba158c0b65561ad02fc603 (by decide +kernel)) (s 114 (k 6 8 14 0x36714c4d48c9688c6e5563c50665529ede2c4946d50920deaf0b25b210292e751937a42c0982817c59a91ba78a569560cc1cae151a1c326879558c89856536c19c53b5ead8312305b21481341af395400aeb519c595329b610273e4e642feaf0b950a4a582ac1b3c1905492a726487cdd5c0d3ca31d812e0659c5650668371c796595c6830b2ca16493cd97e425e285256c50332ad94421e5563e192c5217aa145ee32b7c8959e2982df214e4729850b12b1817d9064a4c7e44916012c759d2ec9893b831a832a82744f9716c156d7836485b4ab3182f958118972a2527c1ba483c1b24d271d26c63ce9214ca3da14ca2512724eb255d640b3db05a5c5603 (by decide +kernel)) (k 6 7 12 0x46ce89f2ceb5828578c15ea52675a8cbd7800bbdb4dc5334f872ab5d387c654a2d05381de654ab018ed11c7e5b3e6820098ed10e300172bc0c68f049d65c60c076341a28df8a64e18a5080b15a842444e57860221f0480395c1600f05416206d9b044c3360062365e5e1be5c4666ba0c0b2c83729ae387f9c02107037afcb (by decide +kernel))))))))) (s 90 (s 86 (k 6 8 12 0x272890d96ebc6e9720b6eb9189649a51123c6ebc806f92a62d6b5c90f2ba5c901af14ae72b44c0512f2b71e2dc25a40ab25be44006b92025e20525d8c86e5084db35c387896297601d6b01a8b832c849057d590de4c92306992b10876737f26e9ab856435db8e469ad6035d6c35592dd655b71f3740324d86485392d29fe4d203348df54f40525c168347234c739589683 (by decide +kernel)) (s 81 (k 6 9 14 0x4e6e8b6bb0068574bc2a94fe442972fbac99b8c06c92edaa92ba726bb7132aae486b55923239a7cbae2b5cc30f6b52960bbac86c9795b969b4b2ace1564337c852508aadf214958f0cae4ba1d2f3773f92d4cfb9279235e6b30d5e3aa4c30d58cde1f671223cb01a637ac2b85a8d7f021af5bb3edb8c9305af7857396bc06c53d6ece0b41aad408c8592201139a080419233767490a56449d348864920270d0504189be4f2f4358832ca9aabd49cd54380670ae01803ba323e61588daa1111b924bbee1d9c02b6c91e48151990d7e9b601dd9c368467b429d8d4831a7d59248f8c928d92a249568d7badc99aa871542401a7cd574b8ac148e0a65ce5c28c6bc4cea0466925bbdeb91a6750015927a00aa1c665a2ac93d07043cad33899221c971833a531a0c4b (by decide +kernel)) (s 80 (k 6 7 10 0x11aabd7ad090d31ce9623446a37318a519a5c56390ef8371326d454639512460d32cad6225e963588d3da8c661964358bc50225a247eaf1b198d26a33146097a5e570ad454046924850abaad14ae8ca48d01551f36da404b2db54d598db6905aa48d1ab0e683 (by decide +kernel)) (s 78 (k 6 8 15 0x3256f35b4334b1e833cad18f11e32c8519e21c6a01a6eae0c7a46a0dc6a143f8d585db6e6b905350e66519aafa989a4d0ee63a849e265d414d3260cb2b79b75546966f75dcd0ebb5995574b5f26e90fe33586f55744cc15d5a961d823851865f5634d724286969cd948f74eb5a90f0a43ba31bcdaa7a5d073350e12d7a6ea42ab248e507d5a6d43a55d634c86bd34b2adb374a0402485d416bb62aa936f56a729b155443658acabacc603416a33ab32d4992d414ddb2eb55e93ab10736add6ab4838b5b6d0a248d3970a832196597c6e2c1965b4868d0cbeae4b (by decide +kernel)) (k 6 8 14 0x1321c3039ea32d54c8a9a55c0a00d92c8493a1ab95a6424b92647cdd6d53324829e265a5ae4abce429829f35ce96e4c2be4ce429c57c7c8f6dd705f258b837424e7214ccb8c9ed7175a82532e94a9c10cc7394c90d3265e97158cde490e0f551495630866355a49001591f4b21a29aaea6648c29f68918ccb1aeb2abe574424a0b3dae2ef0546292198d2682f5e8ce0b1705364b3e09665ae484969795d2ce429e355c1e535a9e894866301a57b709325800e683 (by decide +kernel)))))) (s 99 (s 133 (k 6 7 12 0x8500449cd05ee8b5c806acf33f9a06179d2568400d1a023868345bcbc38489c203f2fd50fe04ecb7c52a0dc31719c3f54c6228629b1fa89096c60e4b02cd5c9287b995a4478973fd2b45e60d83a663518656899ca15f5d38b412d76c939fe2e9eaedf894e4d18d07899a73fc20627ca658433448020b8aed68083e2f05e26b9c06189b8eeb (by decide +kernel)) (s 141 (k 6 7 11 0x299e2a04e738a643065f9164c20d79fe595cb5e12df26183e54e2cd5e6045ac07f9e22a00c790d15a016f0ad030e5202c6194055695ac16392f9446059640326484017f972002106b37096987c3 (by decide +kernel)) (s 61 (k 6 7 11 0x10a0c4c950dc05e4b410216ab2a034af0f051bc171324c30ac1261070a2951f0752e413755a609b3825069cc460352b3a60963adeca3420b9fa64ac66b7c80ae9c7830cd840d7c26a5cb015913fcbad875a1a739202c97c1cd1beca332424d065cbae6b (by decide +kernel)) (s 53 (k 6 7 13 0x52897668b00ad128046856aa05c1a88ce15c4902aefc380d506365ba32c4b72c146b97132514c2b19b870e197254e634660a835e6ab496984192d31140ad28425335728aee94a72b669b56b5cade22e68850b4b4fd539c9524c8f262ef626e30af0b (by decide +kernel)) (k 6 8 15 0x2acd02545d3b4a5219afc6b34c82f1e2508a1acde6e9c049d742119a644d683354125750c170e552532aed26046082711917311ad5fd314852904d6b4f4d12610f430f95a065bad562aa079b5609fca71d50bbad4417e94cb5694e141649da50b008c668f312e15a4d6ad5a385ccd6dcf92870e5d156b921a8078675e6eab9b19d3e181399ad0e2034c15d7e48580d02e0a1cf5502e14304d1d808aa6bf820d46b5e65819786e3c2f79b1311ad5d56e929aaa4d9bd3975c170b2a9582b01e64b6a87263a137a0dab5cae46be5026062498a8f304f1f74610625a6db612b2d0d0353850a4a05aa9bd06eac079b570a1495c9418f129c286505d6a095cf42c00382e1780002508cf79893 (by decide +kernel)))))) (s 108 (s 126 (k 6 6 12 0x4aa204858aa97ddb14b2950a605eed3230da19a97229a8ce9ba526812ebed592735cb5e8435ba416c9d0a86c149b64d50b65ab4c5816e358451f6993fcc9e86a39af548bca81783 (by decide +kernel)) (s 133 (k 6 7 12 0xc552ea0ebe2a85e7e31542f765b2281d302c06811d7c55e64305c4e40ae941d38e7595eeb90a7801ce7c01774290a0f2b385c9c11ef4300a372d564f0bb4e1880b01bd565b6d3a213910dd245e72db5d88599702d41e549d0e6b3cbe7a9c10f3325d66680b4ccd595d783 (by decide +kernel)) (k 6 8 13 0x7daa000255639e012f556aef951202c0156aa0537f8c06a801d5fa455799a9060a4e56f131c33236202f57c4717699790e5a8c93c4593260345a5929abcc06192a2609017ab1c5cb96a395a1d42494526e4d19b8d3aee5042982c0b5ae749540a0b9adf6dd02c405964078580d511df03266f74e1605ba487f901c933522524280582e7a8f1320ae035501a5a338add31c72c5029ae566b07ca49b2d768100b71ae40392f564f873cc7374e05af0e99adf3211bb9605b8d21ae580ccbd5bdb1cc1321cb51bedda9bf0124023772c8635ce485a5697241399139cb159126ca878a4360bce52e1d24339a7ca1da578c3526e370f1520bcd720a103311be30a396031595f11cf86d1cf2c3010a64163d1f70a48dcb518f3 (by decide +kernel)))) (s 111 (s 115 (k 6 7 11 0x236152a6bd54bcf6856e5a3ab23c40156b59ed73f92f4b59ed9a5ae59a5a62635b8c148396082ec91ceba12f292f564e59f33dac474d5765f91ae55d8d6a0d712735eacd794cdf8246016b41b2ad525d469cd7e3 (by decide +kernel)) (k 6 9 14 0xc5c4eadf39cb73a1a8daa9221aedaa1e1e64b719e6183c0cd5623b4e2e7c2dd7c4d74a978e4472921ad7cb399ad0fcb34e3f1aa55f2adf35636ac6b3535701592d01e7ab80820d468edb2d51cb5743418131da6354868705324df63c56b1ad79967c502cf8078809432a3ce9e04e258d88f4d92f4735c817a550cd6c7811c332cb24094374a73c663499924ab2c9578627559cd120d0d4ab0b89a9c20b5f658960f98f32278c9ec310265618a56c9431c9a3364c8b2957af15ea410c32dce72e30af9669cfab635ca1ec537f8d73624312d635ba4e94774d8dd319423a7e3d5f0c95ae1988c0be55e32e9ee58e502f719b44921e3967cd7696d3e0f375a0e24bc2e720de0bc893e5cb632a739651a41675e634e723cb07cc14160a829ad603 (by decide +kernel))) (s 114 (s 78 (k 6 8 15 0x6d3c9775a4175b6406e5e9408d620e9c288b10a5cdc18e54069330ae179375a0d3996688590aaad95c995c6736af41dd6ea034e9821b419dd056035cb0275785837465066536895527da060d604eb49984c5d668936c8decb42b6ca56736afe2418d3bacab21acb678676094d73545c0a0df59466e5aad117dd390c9f68c0d74ceb2036a8f9856a4db6825414d2e0d674d810d65a8c1af29cbc52a06ecb728cb2bae4198d61580de4e065aa635a0e4b65a0972ed37c938302b04a330da057595be6a8b82301a836502ecb9575b8d0b (by decide +kernel)) (s 72 (k 6 8 15 0x2a3425260f7aa920afb22a23b3cce2834e7215c9547e415aaf9097c31ca1d8128f7a6614a379ba8da6615e4fd581936da1514d79aab5e04a37482bfcd502d32f4b06aaa9019b81e7e4ca6c1057054bc2b56143cef20ddc0d197a559f25155c9355b59aa4664a3cc92e02b24b87acae29b97998479a55523600982d868df0b9575be648ab865370fe22a922bfce479a44cc2b0660b4c80919922ae1c2bd4802c2986d8cd51924fc3040bf2c36f00668200bb198d06ec1e84f851e656167906ec24b51a08d6c353b88d6af2bc66a33a74ae0b2156329c2ce4a86f0aee819c2e092141ad061b6e81bb0e66f57acb8c6b069505ed40cc0783 (by decide +kernel)) (s 81 (k 6 8 15 0x179021afa50a3c10035465605a474d86852f3479bfa8f06b9f04650568582da2328d650977559aad9540f39cd50972749c815ccd0a1ae668f3ba60b46aef34a9140f3c5f20a281a557aeab626e580d3ae036482b21bc9920adcbf506e606b85e0a358812cab14d2955d7eb5585eab5cfc14a158d629bacafd508292b74af0e6895e6a8998563cdc72378e692a42dc59f040b6428c52fb540f36592c19d0f93c90bc6b51b54c3700505330bcee69d7b648d72c2b8629a2e3c9201c66aacf39ad78d3d1cd2acc60c82bad0629751a72342b51b2751a17833da41a140277474c06a90154356ab6d815b96a348b88d6a01dd5640b800ad0b149240815e0fab (by decide +kernel)) (k 6 8 12 0x4360faa05a144649470560cb8cb289684637ca283ec980af4b9c86d43e49ab3480d40f373dd685814c94e5ab1add78f19b604b3592f865985b22e74a678cd96833ced5575775fa546e93d0966b632a4b518e6942b02c16a50e539f1428f32a942b0212d46d9d0b22679a0f4346b6089f01cd002c4674d130345b748b26346629524900608415aaf93e7a829b642963c532008bfaac18f2bb48a429a5a36554346341af3 (by decide +kernel))))) (s 81 (s 126 (k 6 7 9 0x551f3d415096c90117aaf0f52ad86a362ff2d6bb4a9ed285c22f02e860af902f94066a17e0e1a0d55890564cb0bd72c36869b4c6abb464c514ce9b254e35dd588c82b64a9dd9cd69b4cfe3e0fab (by decide +kernel)) (k 6 8 14 0xfb6937ce143f5521560b59200168072e2bbdb34c795688132a868b16538c0b8573bed823ef15ea8de1435cab7cb8caeebe526411666bd00670a04ba2db7df0017358acd0768160029a0c76d96285006881287d58252801e54698c022b5c8d4685015d6500d3ee240a62e56022b448f006cd603596eaab3e72a65c029b13d5653e73b406563c7c8f029c8dcb71b4b4283c3249dcb01eac4012b64c805ae58174ac352b0458649e4d779321cd8a7ac48e598dc62944e5433a5727602f404e2bc49f1c0f305f3259581743ac8f0595932e4ee7966f32218040af127c703ce86592c856032ca3745c0d35165c1937a0acb6852b2e58f331f56a3 (by decide +kernel))) (k 6 8 15 0x218ae954214675e6346f1217329b4086c8f1998d96f3540ba543066534ce0ae58d76c3c9885ca72e1a19d371a0e5397e3b494d2e4865ba54331a736e60a791cb5e7c318d609616b46f65a37c8dc18e1798dc2239e5971ad193927d962e5c714036892c667624acf342b3d599cc992c2ab4660d83ee08531182c5f0c95baf2b526c9b2e4d0f1334e4d0d06cacaa4d866acac351c2d96def93ee34ca1219344990325cb2ccb65ae106560eeb1cb11f71a3e449e51971562417dc48593ccd0e9ad614e15c59d81672bd2f268df95e7859562e2bbda37d8ccb1cb8418302e4b (by decide +kernel))))))))))) (s 91 (s 125 (s 93 (k 6 7 12 0x14a20069e3344c384d1784f16c712c26b525088156b0512ef6b1c02dfa32ae13cb1ce591ca80f46e3948adb2823a6c7a1c250916a648b61a2d42a1a648f318a5aa0bef4c9169993d05e70315a013285c922803055a6d310425e0d069923cce8b606ab4ab076942a182a2d81aed93d16a374aac8c194901e8fab (by decide +kernel)) (s 69 (k 6 8 12 0xaa4b5448dcf84873c64b7438e321de050d52e79de49504ba309a83818204d3865862a220ff0088006341917790e763b69b44e78654217d0e79d6aad7b9e85f43a5d8eb4c6e982d07035483642106aadb649e361daa1c1d198c8b84b93d039b13057ae1ddd546881baa222d69814c3f18a885186d7ae6322c4b353ae0a1701038601124e0da98d060826311a322fab (by decide +kernel)) (s 73 (k 6 7 10 0x5329128a565c492d61cc9457c96bf04b5450ed3d59d629bc84dd19563351d1b8e804d94e0de96b85397e9c7caf54001892d070325153055a3dde72c4d10af6460ab418aeed0aee76b24c4dd58157e3e58033406c1d556478b81c66312f957688d5263eac8b (by decide +kernel)) (s 65 (k 6 8 14 0x59f141c34d5aee249cf62659a05930e312d76d56875e3ea96bb872c970649a3b8d1cb07a0c94c78ae7a8e4b75f250617be264955c6e5a650f83466abe46340a50fe5a169bad02a92c5325c5a1c7f5c0da6809dae3aa86800bcce82aa2e9e1c0ad0caa4b353aed35a6e82afa9cb8260f8714266b9ee10b8658f25e86262ba0abfaceb1551a0006d63c202068c4b44ab45878f92a0e6e1f46e315a1b33468bc904de2cd4d4e9d25140992f16e5f7371a9df9447cae3fbcd4c4113924e16bc4a724a062586419cbb525a2f477b8f58a70b8f1f1655873 (by decide +kernel)) (k 6 7 12 0x254142a2e0e3348b4519a45897a982f944ff252417d6f3604acab8eaa075aaf53adaf57e5c0d79a64e689797f5caf8716a8771d5e99242703c18ac8dba00fa6f8444516f48395a0771a67c940a80f1a1322c69866802c9dc5012c86fd091ab85182e347032504b6f8dc68c1f0a3b5462222c8c7d7048322f4b (by decide +kernel)))))) (s 101 (s 84 (k 6 8 13 0xb969b0730a355315547de6a89ba9321aace415264310aa638af119a03b2449b99efb60f7da4cc87235cbed83c87e515b963b6c8c0006c840032c164086db749003d184d01e58209905e0351f8d57b3a3f254f9397e961b27527d9b5b3cc064395fac1ce5418dc6437ebcf2af1204fbf15e6eb5382026c50460c123d17c33da4c050a415910ed68b7ba08c068346100658ede571d0df53ee04c467b40b80f470b883e2f0c07968b714470e93c3000d0608800791618d4763 (by decide +kernel)) (s 90 (k 6 8 14 0x6a7b6cfa3f28dad7a31cf43429276270416b551af397e3568cb1ce686c9dc28c171a3c4a324e435c665ccd93b821896bcf149ad44cd3a12d48779aee7c5382e8fb2a0c10c4b91ce7b3e5956b921e5a066c56553356b64d9283025a2a732208e8c99b8d126f04ca090e66bb23884c19b4d565972364e0451d0feb0554ad48e72137cb2ac524cfbc156b71ae4d3a321ad5e5d8f0689a5099a41bd91a586b5e0cec2b3a1ded06411ad8ef6832c9099960a140174a1d90a38d13eee2c7a345c1a50f2a7afcb4caad6afac26f6da64164cd4ba65a8f9259249315dd1c00e1418ac702590dcb (by decide +kernel)) (k 6 8 16 0xac0e80b275afc38a1ea8c3a72d6a12261105323b4ed785e66448adcbf54e42d17197a1ad00a4c16625a0c9274a188d9e09f7344803968e0dc6ca34442501fa6890f408689674cf9c3697ae9419f28371ae2f651ac1bc069799d24613538bce034835512923af4345b81c6b590c536141a4f87b409e2913958a28e861b48675d86ad31c170435e68b672d79f06b352044c3686409fd6ca6b61ab068583e6ca0dfc7d60372e54d204d724089820c22137b254c930f1fd783566a9548e5468072995a6a1861b476f0ee6ad351435555a1fa44906433a64a2ab5aa555876311a0723a0d798a64e2a55cafd38c46905ef290512feb09a034196d1254b5763c1bf3 (by decide +kernel)))) (s 113 (s 120 (k 6 7 11 0xe368bf215d0994cb1ca221434284207235ac16a10013705e886162962f8a84df395b56e5a2d2269b03f562c3d2bac99007f9421e406e5b8ed2e477da9024b1256e55901e16ca0dff34523ac80e064922fab858765a9cb15655bc0645c2c007d7e3 (by decide +kernel)) (s 130 (k 6 8 15 0x3adaa148faa53295adcb95c65b6c61cdd7c0d789a9c5a093752af014c1f195ba7c6011d672b9449b8d99d64d38380d34216d422d657b94ad906912783820e76890c9a1c7f9eafd6d75777035cd35dd38e049d8e07f9f55e6b782d06e34e5c9db374bce57531a45067d5e6d160d724a7387de24ec79b6a814ca45ad58049b8c861916f5ce2bcd8fb3e7712b4ab0a6194162524a25e1624e569283c44963ac891c7085fe361ae39507ea4186b812763e5f1fd634e57021325cac8b (by decide +kernel)) (s 100 (k 6 7 11 0x3f20e0d8fe57ad66e1dc60d94d026b8f0f2a9c11b4585fa6298361b331db64eb679828a28268d72aec30c8b9509b6363ff3d7bd789908395fa4a6138e068b70fb1bc56b85ad727149a70b42718a688d24c42ec643 (by decide +kernel)) (s 90 (k 6 8 14 0x1d20a0c736a852321fe5088527a1a9c0a20ce6a158f2846f92aea8507f94274db34e48f29ebe57a1215e82c3172941d561c4287baa733a704189fa4e9c1012649620a62b50a8b0873d4d5e56c942635ca5c205dbd5c20a110cb285277adc465ef41b1394adee5caf483ea0a74ae24ec424dd644ab862d09965c753e7a9abcad698ed90534a6c8c1e24182db188c939560d294c2fa9190c93232ac38cd29426765a907492ac1c194e3b0c5d53 (by decide +kernel)) (k 6 8 14 0x7695eb7893931dc14d8a70c5b2599870548b7cb67abc1b7c9190ef35c7c89f4b85a1313c64ef92af0c362127e94226e14c32c5dd24ce964ee0e6e8c1402cc4b15c0558d32c9de4484feb44aded7d102e072e047d64a216b0e6899570e5b26408d99fe5c91275e95cb6ae96d92f34498b21084facebc565fa318e446459cd2ced6535c819c2b5f5634492b7e989e1723ecb512e179590c6b (by decide +kernel)))))) (s 109 (s 137 (k 6 6 9 0xbdb641340404186d01695e62b5ff59d65b4984586d249100df9b0ed2bcc0021403f3ecaf0eb248502693381b168b4b6441df8b4cb2ade03f00743 (by decide +kernel)) (s 131 (k 6 7 11 0x13962118b2420d6bf2864b652421886b0acd369725672bd4fcff2e475c2c08b2264b6479b292d12c5e25866b732fce86bcd1683650b168b5c98675f658e45a9305cacf95a0c719a5cf34b8d04962312e1dbd94e72b810b284b4c19d0cd2695e744695af031703 (by decide +kernel)) (k 6 8 12 0x118db4751c29a5cff07b686a3626247b4f6bf04b25a74a20133557ee27c2612a3267058b3c5010215788b7080677f28822cd2641616705970332ed6d44699c1bf70da7911a2d019d6c5e257ba2d01bf74db645b5aabbda9f374d1eb4c19a6d5eee381d0e128b40617da686ab70f039edc3e87459ed6a5cc51afc2c89cb91a7c0a384666d3246bccf69e6c9ab72e19045c0d47d5cad2d93966973dc7199143a1a2c468fc5ecc8dcb5192a5e218b0c9a498e5b0ceb71ac419619a4ebaf286accf3642c704bf7f65a9cb51cab862c26930968b12e01ba8b2fadab3e50e067b64f0711790192c1c00832d324de4e2dde98645a93 (by decide +kernel)))) (s 93 (s 107 (k 6 8 13 0x84a3831da02068c270a0623749a70b74d1699b5c2b542f19035a629c21ae977ba1e944512f0896ab0f9db5485b5604cd2844a35d46a5e64bd4c1fa68b0190dd36965c2c89dac1f6179da9a6890b255a037c2e064ad7e1e49b0bcc0743749f1ab08930169fe48f8238e9c2818d749ca83e935cb182d0ac242c00cc07a335849d3088699b611e6314af0970b819a4183852f301d65b9436470c0618dc6ac10044c1696460009dad93b100aff82008981059d16a3 (by decide +kernel)) (s 119 (k 6 8 12 0x42350f0e05ac7780a38c9919046001a2facf711b0de3b0de6bcd5ac0655a663be04cc770ac00371a0c0c84a41bb30073cdc73364ec0e8734af5ef2a74c19ad79c95214aad77057a1033e1bcd15ae108a81980dc6d0d6251f8523ca9501a8e87095e2108d5ef592a6e70d87295ef29e1d0e1706b37e826853c4bb307890a0b81c660f45dae26660341fa805047e0356034a28680d79c2a895e59e6034a70aa3c6caf13124ad7301c167c15a842b50b868a806b519b4493dc07f5ba65285c31a15aa3a1bc401b5763 (by decide +kernel)) (k 6 8 13 0xf9155025e25400a1a28d0041a3198a73d074f1c0802c64314bcd314346c6c374e2c2c2f3c4e982d8c1a0c52e7a1990163238e40ec3c682f774916081c270751a8068382c49a2b8b04714b8ccfd58d46ab47a100a1f281fa9247a41e2e1d34384e05e20de98b30da011806abcd26e0d66d2da3af37a62357bd1cc7e536d8fac72bce060a0306d5a0e728b5abf0d2680d86d92f16989b2b1c3c5b0036ad1e0447a6c32ac55326086b979a14e391186a16bf52231cab5c8a4860b1c51b8f32e9819a6c8e9c79caf361a648660920451d0eab (by decide +kernel)))) (s 69 (s 107 (k 6 8 13 0x1534036ab33490cd740940c934732d16c8382da0accd24301aa5ebc49c32258345c8d01a8d5341432a9750acc3682a3219d34550aa8cf3de76a82d80781c2d6d8a3aa66a419321f3547200d4644c1018a6286c900a35261b6b914aac4e86996b9b3cc284666a4146832826d5e178fa6950644d8689f84d9a2d333c068b7a4182edf596248c172b86abd8f476b5432e06b9d023870da99c1982c045a2e47898acd52461982b65108ec6a399bb7ccda60548c8ea4c8b (by decide +kernel)) (s 119 (k 6 8 14 0x3ed0550e582a77dbf463a1b809aa4f1bed23c183800546e5a64c5a4172d47434ca871fa91e0c1eeb429b0d31c0d079901c1442549f8ec76e9aa22f050d4fd28b45c922f042c09bac3e39e0abdee99199417f59ad06f04598398e72e7a8dab2574d0c57c6a4d89967e8d36cfa81a648b2523d39967e8948b92c16b9e0badaa7944580c948f5264cf76d126d44478cc4f30c9839b0372b51bd3068397ddb4502e9c2679a9312f52c042a90d150e5a24742d19efeb54023d35cfd01d44173b5c88889e6a4c8b4666cf1498922e5f660f7a40d93a9322e069a6e9bad1670563408a46a7a4f342e0763 (by decide +kernel)) (k 6 9 15 0x3d4b2a3c57561e35025c2496900acb2a37581933c40b9ad2274d110c0709e1daa8e058f173dc50416460d6f8c57d78f21a2c96c4dd7c4566b4804d81d8dabc46fc48806b9205921431c83437a41c0e128c965397e01caa19ad8d478fdf8c5426c6033556e3921d2d11120e0624f135a2a459001ba48f6af48381964880e9c358ab145a8c59c162aac3570430bf1316a8381c8da2f0a315563a49b90c2f3543c8e820619a0e146f4e1345692235a2d4705aaf1f448aac92f13a66aadf15cf21a166a82cf50c5e2b0b6aeab45009b5682b0f42653a74371b03f263519aea70bd8fc6102029b8579c116e09900093b1916c399b67a0e094e6d0f0b4cf2499adf2761a14e36db27a492993b2c26eb42bb19164a6922a2b1dad0d0b21a93 (by decide +kernel)))) (s 73 (s 61 (k 6 7 11 0x1aa0b06a82c6341004d83d8dab1278b04047b3096bd31664b558bdc96ce5070325bc3d491407a61343bb5655fab1fd6730341a2d354103e04350d5558e4d6912f31c91ecc01bcd22e19af8b0a379ad586672c4c9889568d8febd19ad3a35b83c4cebdf1d14007c176b11c8a3c2fab (by decide +kernel)) (s 141 (k 6 6 9 0x4543e1eeb25a2a1fd5861c2add6af152ade98e7c22a0e0b651bfb339de70345e1866c28c56d9c098e4abf3243bf267f5e8d555b9adc21cb881e8f9327a4b8c10a5ef6321a93 (by decide +kernel)) (k 6 8 15 0xbb78bc38b1405482971678c951dc784139660935755a277ab092a0f263c2f06245f57d966727aaa990d54b336ac1853189e0b25e9febfc9d2b0838d54c8e06137418d499add4ab1868abc21ae5422dc222c0c3f590e30f22c04345b824b4593d07559ad2513d4925f5aad07082c40fd2e249998e44f4e117a3e514a708b553185f57bcd898ad531e3d8d81e20b25b3009d568a4914d966086fd41ec6431cc1c02b335b3941b0666d5a2479ab2507037583a337560cce0b79a37c259803e0ea5467b0cc81a29cd2ab02504666d59cd4566097096658c09ca5c0374500e766629a063f1881ec7f5e8d52406fc4ce0a47a18785604f520b8580f875639f0c73bd530354b05672a0ae3fcf560c1d6917ebb190d49893 (by decide +kernel)))) (s 81 (s 107 (k 6 8 14 0xab42f4db04c48d740375498f3245d4754d5ba6cfccbde34630506213b36bc8e0a8c74d9eec30d5d0e9683b213a6becb32c532b6281539829d641ab51b13c5141a283ed2183361aa461b6c92190cba165daa322782591d9644f2d827e8e818c49c267e8655210d96d5d9db146885ea92017cf3b662a4c99aae264a4d1985385167bccd99a0cc893b6480c01d168bb011619068c6bcc1862ed220335da036ac861b5d6462e1680ce0649e1929d00e86d9338d5aa77b619c18d403d1b2a2603298c1bc8bcc308803625e71345bd568aafa92276ceb2c44666f0066c522a99128bb1a45e26c335dac4dab518d3 (by decide +kernel)) (s 119 (k 6 7 12 0x12a492199665ab5571cab520cd672559ab82a7670a0434950900d99c26d9004f057b89e834409439cc1cea7ba515663126f3689a8d4cebcc140359aa079ab582b32464a439499d98d580d1e271214634df6aab922a85213391bed0546e345b01075fdae71097455248cab0a6aa695bcd24cc1540972334f713698662812d56035133a1aad5148aad5b8f2b (by decide +kernel)) (k 6 8 14 0xa4ba8534501c0698a872a98285096fac9634da99ab830ccc53531bad0667dccd5c9c165c18c8e1b5878970424906c4cd43b82d76ee9b2c94c643608a8a6341896eb67b322b9ca1c36f06182b1dd58313127390ef394186d33b0c69956d59aa85561a6d45b65a821fac041b171506f8b04165b3049fab1d15064140d3f5639290d16c041853ecaa89739a0a3d5430d369ab8b2d410d36b32c906c4dd7d59bb0c368959e431270c043fab37618a6cf21a81a6d5d560aa16f9382a87188d6a26f433535bdb4a0cec9cbc50638c8649b261ced20e7834370a325539290d55c50cc6c4f15cf63d2d9ec5dcf24b8c860b82398c49ae4b2e1472b5527bc9377190c29ca9a6864acb4356795a93 (by decide +kernel)))) (k 6 7 14 0x96c69c32cc26095568ae5d5ea4b339b1f590d4baaade4774ab3665566b601d12497f63eb3570ccf468a879ad467d5b134cd81cfd6193ac535de4a2a088c39a2515f5dcd462d4e5c919f503b190e14d6cf032cfd59c06acd142a3a2acd833305c5013fd46a7303b18731266b43825d49d46b4ea068f2b (by decide +kernel)))))))))) (s 93 (s 84 (s 125 (k 6 8 12 0x1d4b9bb54187a7bb7c2895f063867b96cb001a365aa50cd99b6700831d58ad560bd7a92015713941a90260475615ba8ed31d5828852d0b82c9597c68ba4c3d39241cad6a49f6bab3e6db628099a700325c52e2f725cea4e60af5e180bd5957b92e02f5745e28132d61ca98e0497299c97301a53157561b4ea044990c300e4f062a01cbde60988d104c9c1801c9a0d82663d5502715a23a6eb7068a55c55401387a663e2c5406d5e446d96000c60826020d49c7160bc525c16aa0816cb6d40a46c3aac4b (by decide +kernel)) (s 95 (k 6 8 14 0x10b0c4475f040ad86ad35315f3d8158a52f7399b04311d5e2886074c73c93211fab29aa5a1705aa5439d72a1c2d6d951d5c2414b65f1ee7c30d19aad5492dedb7c68a820c20bc958d559487d59f36532f07c1d3365ea4468342f0105ece2746ce75e664e79b19e76b010590ed274214713513bc4393c5f1c59e4a8ef1163dcc66478a022b44cbd8e0b61a6714abc30d45574b64c720031aad32f4c7214b65a962a03c7880aa719cd32f8801676332c4b (by decide +kernel)) (s 135 (k 6 7 12 0x79aaa0a658960b2713ccf40a4f4c5ba4d63a33f22bc5c2e40563f167454c4b2dac77a655ee546262f466f93e6192a40a4f4f4b0c8917257c173540f4e7012d860a5dd47559ed138a7094bc590088cc28fab (by decide +kernel)) (s 145 (k 6 8 15 0x3986331180047910014625b2d3047d49851864cb14a96f4d33040ca9ef4d9600141fe2c5a4c8e8428c4b2a629dcd280804345867900a313d558513156664a2b6392e0b1262a616fd5d491ecb93ded23b8d40970c83ced1873931f8c5415465ceabe489e849912c2d794a6443e0f4ce15509703238a4f2f417c1649b23185a96ca2981c9769c223a670a07c985326320bc231a8fab1cbad2a296744225f0822ac1f355409354bc2f4b (by decide +kernel)) (s 55 (k 6 8 14 0x556f457bd06a58a05283bae0d21b001a812629c5422a16b708a8b1a2f404837cc314b82c52e0b90a0ed6b714b7a62ccb6bcd92c2c12624f6661e2454eb2347a6558ac2178d6f364fb485ca834cd8e078b011c3155beb381060582600851b2d06ef9666cb546b93ac0f982ec603d18e53287a26eaa454f4dd6c42a970cc96c497a5c217981bc527c54a1f2505c0f18020c28fab (by decide +kernel)) (s 45 (k 6 8 13 0xea4180e508178d74a20ca94468d03652960869913f419101ac52942399685a703954a2a6a919f244b14bd3e1acd4205f2a25c314a1662f3a106a90cd56540a57a662faac4b61817a91094874ac68493e20cf13a6c35e825c3e4b0e9229b38b3aaea31a8d54c84f14a510879b1c17eaf4d55841e24f10cbd186558650285583ec7a5de6cef459accd16a371ca1416948af4603 (by decide +kernel)) (k 6 8 14 0xaa010817c174551578d3923aa970d16ba9940e53a4f37460329b54a354d570d19c2ba606395196d01c1699e490e4ac1941cb6e10ac161916e6580d72605bf55528d56afe1896b9422020ea5c61828e4464076905e63582ede0a0de9d32721e2236da147990210b5c98c6b7575124221992cdd1ad3819e42f248a7aa470365ae2c030532321826345927a27c91675253a48b2c663a4d530d4629b391d43012eeb44859865058d2c52476055bcd829c9f379af44a7a3019ed463d03305cad93864c60108806982c0079dd6c120d29a0d7a411e6431eab12c52810b02f72839294f928cde9c912f875fb (by decide +kernel)))))))) (s 86 (s 125 (k 6 8 18 0xc8641715425a25cd199ad62f0c93001c615b2df02303c3227864322455c64b9a330ccaf82ac4856837be1730ae525c47c623618ae918e215ac77a627015b2456b0e56c8f89c9aed900a04f686bccb0da908419e2c46a5ce45689496d3adabc93df7f03404c537d2d11b8a662b566956c97025a14945324ba46b62a5625ac53c7a14938cc71959a55b713325c66084b81b2517c69b42904e301a0c56ad049c5b7ca4b935c19c676f34c151394d17525391bac804b9c0d93c1b956c38579ae30604d6db05f8c07a3 (by decide +kernel)) (s 130 (k 6 8 13 0x148af8c32830cc5f61f2c56109b25c0802c72e0864bd4024583febc683166f97391d860df107e2e1ab4189314b9c57c623444290dc20c55058f4b85083b428430d967b97048868a19119070832ac168512668b410c5c2a2f8d8872e3b5be711a0e16d419ced2a71da8519e768882ec75321f56ea6971f532d85ead04e4b9d514e382c9456c5f24b597126854e7ebeac1990d822eeb52ae36672ad5d26a5375ea8a29a4b15b5382dd67905d98d5e27585e78b4e2020faec6f9def07a2a5384cb69858fafc7a3 (by decide +kernel)) (s 110 (k 6 8 12 0xa58ee6295869962c1583cd30c5956a960c52354be7298b7182b1ef359305c8f56488302af17ce5316e312f105a218b1242c7b02adf2f9619908aaf5486b33fcb7109abc17a32e77b604ac010e1d9c2de58bbcb8e6b85164e50b4705dadbe385a52b892cc6839daf5c269532bf57e9282cc86a51aaab64b0926bfe8133dd2c58b315921155c17394aee99282feb47e3 (by decide +kernel)) (s 135 (k 6 6 10 0xbcf5551a4a6a3341ad4d9eac4b0c989ab1f5b2768c3d352dd684dd2c868289755996f362853f4f42ae52d7bd118ca0b649cc4baad860a22b88a61699a5e929facd225cd683 (by decide +kernel)) (s 145 (k 6 7 11 0x10a20abc265b2d7160862952426d378906991a65b6086c0d224837592c49ee629768e609b56f41c85f004b7c99e41954bfcb704907f5e96eb60848164b1485ec321888eab05b270e9c610f192c72e921a0fab (by decide +kernel)) (k 6 8 14 0x18d7c8b3aa33d962b2842974a2346d9eab0430484a5e846835c92d929649d188d41905c82d10a5924860ed68ef2f42453d08c5865c15ec9921262cd0f912927ad07036cb4d0ad9315a9e634cb0521ae4814d62c46b37485b9526458f5a0c141abe129bcdf1b5e8feb5a6d932d124c48080e64f640a644ac6c42369a64cc0a48615b6d0a5c89739767b49931a6425d8ed44a4929bad5c89684e06b9d080834da511a340625224430ae52470747f91241bab14968481b535c90418e8eac4c20da994dd094d5284f34ab75f125ed7b9410455d4e9d1d8c73d7c1213fae72e970ccb0a5eaad249c20f72e1012d8f462943b5770436ac6b (by decide +kernel))))))) (s 88 (s 112 (k 6 8 12 0x1529981816648669a4c17a313a7c58ed09a0421fe615680482e077963e0f07817f98201a208083e066cc29da7ea469d26a46fd7d594dfbde9ea9504d3a42cd7d5b570b0af50301aa05c162356bc070744cc9c69c4d66ccc669366119ff343648ed5e605c281110d90b5f225430261b6c735e960901899a22e05000157691ce65e9fd6ca05e0000282c59eae960b0514adab433c50e98666b36623 (by decide +kernel)) (s 114 (k 6 7 13 0x5fcfd68c26a93c4c164924988252c86e8cabcdd04763c2679da83cc32a934ce11970a551a62bca026998bc2b2969b66d4c78403eaff31932416658a05eab0bdf6b5554145719b08d82ae96dd1e859d508ef3d595896994c85e04dd6eae8d5305817f982a201973 (by decide +kernel)) (s 119 (k 6 7 11 0x211ccd729af58e6862206092d0c46f9e6847c33c98daa3240c16d89a6c36cfaaa5973c08c6b24c779adbdc6c091eaa9fe0b823367ab47860f9a2e6137c60596db5fa32cd6c78d2c76b861b0382db33dcb9d5858e4b9e04603 (by decide +kernel)) (s 117 (k 6 7 11 0x6ce92e6144fd2ecb34e914d6ad2026535ab4969b6453a59b38e65346b8a54b99629d2c93356585d2b89a5942e52d382e069909a24a4f3227d12189902fc22bd2e878909ad444df3950334d17d409abcfdee31ae1712e1199b331e27ef16fab85a5c2ad349abc4b2cd0d78981c17ab17de6ce25e266ac7d6a4ed304995aff5a666b36623 (by decide +kernel)) (k 6 8 12 0x11800483ec06d5a0126bf4ad1f39535b83190d0a8aa2265aa2f02755b2be4e9e106d80000864c36924d9be409d570b40839ca6235668ba7a2866c7d62cd16ab09a2026d0dc12bb04b14d8d4984d7a410b73cda80c422440250f4b45ccd0eab56665bedb3f80cd5e799a5962c0fab92d158b61aa5ece23d5b18982fc26426a3149996fb7560795f17c2378a5a604aac73350423a1a139cce7558b649b24625b0d05a258891a2731e0d629ae87f93211797a68b70a6aab84d4455705a6441b32e77342994465b4ca72c479a19b20b1db404735f8c0b (by decide +kernel)))))) (s 81 (s 107 (k 6 8 15 0x6943b2a9ea10596f9d50668ceb88d9a62c36a8554a6842506fc971158130af3337a0e86ca05d54ebe646858e02b06789ace9d52142cdc28c689409c8d5235b5e666f5e20c87aa1437ea91307698949832a2de8f62d4623b5350bc099a8ad9a41913b4cd0d69b42886a570aa1a93bcb80bc6811608d46636cc26340d930804b5db2094199258944e735799028610013420564b2441408d10a0dd9c0e469054b80af1ac856bcdf26a15a6dd1a6d16e23a2d94f24146810ece112e0603 (by decide +kernel)) (s 112 (k 6 7 12 0x356009f144992c562b80a0cce726361a2981d664f662f3b48ed01413690d79c02a72b7830459aeb4ecd76a6d92cd599986278a6136fd68c334da0931c9634dab2ac7681ebdd26a504a078d05ee0046b813e0624e0b6545808d9e3b70a21af3352060e9a6596098244b9af4b4c91e82f7259af426bc46b259aed99ac0b79a034ccd3b207a3 (by decide +kernel)) (s 119 (k 6 7 11 0x1b209511cdf20315060abb3159ad98f3406559283329c68148c268130d3317c9331b994035aed31cd551890bd99c8d959549a8067396665699c4814d6cc6184d9224c56cc01d0d56d64ea7a2608322b55066d7d6a59aa6586ca358a85f07b6583337601699b5666030728028c12a0041e6b39618050bcda9973 (by decide +kernel)) (s 117 (k 6 7 13 0xf98242a731f5a28d706a7d0a7e889956ca8c1ac58ad76956d5e642fa2f05e32e11b8d08bc857f5ea981bd3688e19ead92298e26bb38afd5440b64307513cdf2200bb5625e970857de0b6922c70158130549a2c3270158d7798628d5688ca76e9367815d262f160970382c5685905e2aedd336415fd70b083ed2d49ad96cb1576715a93 (by decide +kernel)) (s 97 (k 6 6 10 0x846a4a14001110a995f9900c74486a1268d65088686644059c179945a14c3151141470ab960158802eab (by decide +kernel)) (k 6 8 13 0x2a431aadaf059a23c28151791b24166a361a5eac73181c175903c142934a3324ce94355b0f9267f2509ce5068b7aa5231605d2413a5bcd6bc4a0aab61c56b5bedaa0af346912ef69916f92f54c35f74650060a9af1954b9100994400e79e2917e00401af12d8609051ad7680c12006916ac4b21957c97ce51a6084b02c140bbe58b0194ca84e4b45abccb8533805a34e955096a365caf5015504178964371aa9d78e70f55230c12c584d1222433160945568cd73c991c3008999ca9379b0555b13d5306b599957c9c9b8b55b568aac010589615bed0004ccf002f92640decad20c629ad98c334d5e84c36801502c0969526638ad268127225dab5db25159912f4b9cc5293cac10bce9798a86010c6d35447379aa0870c4743 (by decide +kernel))))))) (s 80 (s 112 (k 6 7 13 0xed218a303d08a000b04f02be6bd97ab0c860d0279bc0ab01c53549511ce985354d3328b87446015f3901a3ea1a78b4d9ac16c881aa4d805c17b58ed254ee430488d9a30fd5c59ff790f8b09b35f1235f790cab1da9b6794c0a8a10dc00f4b (by decide +kernel)) (s 133 (k 6 7 14 0x272a5f41a90d1d5ee68297d0234e9d5be74b4678d0024efb904a8a1d8eaa2cd4b9d40392420ad04c96847c973a806d4e938c9757a404c734148d7ab52705caea686a952e73639c9d313af6a727403eadab (by decide +kernel)) (s 119 (k 6 7 11 0x7905464bb46360a4703060f1c9a75b7859eb305626b6bf5e22a5248c86cb60f4c977dad9699605f26d2a38292af067a9b1820c6e290cba1da6287463608c875145ac46d5e65342b64a0ba1bedb1e24d85cd862b5438d71c02da5cdad96be4b8b4c84ad0be38e38065c8d70cb419a67eac6a0eb1ce9603 (by decide +kernel)) (k 6 8 13 0x3edead25cd05244866a05c1609a08f03a10cf9da68ea441a8d59ed6ae4996fb6a9a8eb34e97acd72a182deb979aa00f2aaae862b1c20cc52d568108a757c932a3fa8021da6a87355a599451872971400b4c996e74bea8e7f4ca69a903a66ac00a0bc58556642b8a97a5c568ccd3048d01cd051a64e843c4c9c62a0081d784cd5410702a40eb9e65b62839039d62ba5ad7c9363d013450b40705973252583eaa864b208759553ac07d58578b395085e39b8d90a74ce929665b962e073965a6580e53ebab23da52c1da01d590c6b (by decide +kernel))))) (s 78 (s 119 (k 6 7 13 0x94b1e7bf516d63f8db282060991ce0cf72182646e30e52dc11f0dd5bb83b4273aaa2ae89b395258d60b500ed32371869943f82e6d605dab73d639959a83375bf5c7a2b73a291a8c541bb2ddad322b68847a5237570550a965ce2cd9fad9cd419ed30df0c31c8318056490ced6c38b59ad4d261bf7b50e99930d4af55c8e7395a93 (by decide +kernel)) (s 112 (k 6 8 14 0x26071e941489c5263c606de09e0b4fbc882304910c655bd3b5b8f17b78a64a733ccc78c0dbf12196202f16e844c470a4485224f331956d5badb64a526b81adab09a14e533b5099178023eae32148c9a58740e9acdfa09adcc26f1623609698a7162588c52d97027db32593caa3225bd39492c960ed38e2dab319b3a4b4d16605d9225e82adf02ce0629c64b1ac53991389e841660582449b8ca5c04b812f8b11ac702a061c4966ce0b04b8b07b609e9f5c5da4268d36e66ac06b9570b616c5361bc791bf59b059c2d718ed6eec7a0200b12f4b (by decide +kernel)) (s 133 (k 6 7 10 0xaa0429022139210589314c1d4324c017b95c9812de98b3358be1924eb648f99aa9f17c324a0b3535b06751c0d52c1408cb12d4982482ed8a92b1058e54e40084bd2d92fb589c19730fb446a586d653a197c498eb69d711a938143cc8d10fab (by decide +kernel)) (s 126 (k 6 8 14 0x179aadc9b3952e78054e6ceadb982592aa05058b30da2c55b1aab17d58a917020a8135755e641264c22bb039020b3aad2c543205c59b312c13b91adc6bb2d9c2d63f8ef3557953f56c5d175b60f19f06cd768d61363225f0d4f050ced6199da25b1605b6640de430ccf38ec35affa22619366c32ad72378e46fb6780acf2b368727ccbe6c6a59d31ca9c80e4cb5da64043af43318a48f1952f6bc63227de7eb52f873b56ff007acd16fd5a662fe2148b352d8b61bc9ba09729aa6583cc9b0d7a055d3f1b0d49ee568f37412ed34352f2b69e13ce268d04b2ae54481a1d56e34e92036a85a317d5a13 (by decide +kernel)) (s 140 (k 6 6 12 0x4561b673489ea46e7565c706353ae768c69d3eddaecb9a30d2a34bd3484ba231a973965f3970cb65a79f1b16058295ea40a676b3a18050ac4b59a14ec52e245467eacb843 (by decide +kernel)) (k 6 9 16 0x15302a55b4d53b0b48318a86092ad6b049a6080f221b148c3f186d363d76630df1f5a97699383080ad4ae6706f2146aac5f572942291f6ca5486c339d694a6ab6ae52a4f4d6b5592b3f93435c832cf5cd0d4bf5326202d72a5d8ba95834fd3d0ab61f8cd485b7d3f66db1498ad02060e813a58a8110aadab11afb4cb30746a400a53fdfc27187a5bd33542e691ce96a59e6801751546c6182e0866ae00b82c4b250562d14c28ed24a637db55d0c87570b433d58a54e6c0282cb9856c94530c7ea74b6acb52cc6d519649adb1cda6c8c9284ea0ac36f2549b161b4099952663a19a6af02ec3449afabc89ca426896966912aaf87b909a7c4a32c17e34da6279ecd0a12c533c8a6299e353526c36524e5352e536a8098a679c321bedd23ee0a2bb5a58962ac557e9356db59225b2d0ae0b02e2b (by decide +kernel))))))) (k 6 8 14 0x14d33bed32cd4ab12414bd2f738997eae0b69ac7a8a06441738920a7e965360b29aa4630ad724014c9a9924c9d9ee76b424a48fc3926e4cf3b507a654865ca4494b4b25f1d56148c635d667341b690d4a0bbc9973983f15264aa5d598d722921fad0f152f4b8ac13e7a1611a1d598d524129e84eadc98d6982509d414f142904534c76086231cb64045349b6369b20382ed5b9c7da01a592d0f160cbd182400262bed6237ceb5c85e7a8d814c474a83459a24b25891b331b2b6d0a92c041683 (by decide +kernel)))))))) (s 95 (s 81 (s 117 (k 6 9 15 0x3124a8b272c6fa506e4724812438a198d06ee416ec3d5a1658578b27bc833f551c5a57496aee527dad1b2911254590d6794adc95b4cfbdb6404f15448d952912b4f56910c84344b8c19aab162cd9495cb65723b3654a44ad32cbb3810f12e30670829cd68e147c5964080dd4665d9e8feb24d2b17aa75d881628e759b559a93da72ba4bd316d4cd715eb2b3562dd9b8d900ca3b8d7adc688c09c300931cf6ba4bd3b734b2d1113d6d4e9756462ccd5ef8a6c30686ad0e9ebc4fd649b25104dcb4da0c3cb1ef2239ac1ca51f0e2b3544d96c9da11b271a0e0c819929e41b90ec8f335d00264973d011c30aef327a5a640666b6520cbda72cd6680dccb6989d9f563b49334431be32598e39eb9e66b835b8d8041c98aa88af28c9c28a9168b1c8af29eb81b9c8a34a338b2ac16a31721582d8a7ae06c5651932ab2eeb (by decide +kernel)) (s 107 (k 6 8 15 0xc5650196614c75973cc013658576703428e5d64f817b8c19d640b85e7b42f3094ec68b028e5c8e136a6129bb24691f1472f6b3da240a00c86892179319e4b3c169965d863867ea94bcb97233da891261401a8e868122906d5334a3313054d89c0d0573c56356922d10ac29c2c5117a85600f9dd6ca0759a95c28b0c6c5b2536a8066652f8a31b2820c624aea995381b25cd295b24c2330af5623097926af32180aca9b1365a1463d646c4f97200cf9d0d55cf9a25839570a0578ae7e4d1618c052bb7ac857031af3255e76b5eaa54d89aaf57a2922ad32624db2c4f50bcabe73ae0b029a576980590a326aae7c8ec88b32fd54e601787ac8cc98aa9da42929c3680311f36551434cb0a623 (by decide +kernel)) (s 122 (k 6 8 13 0xbc04e136ab47eb99863262b7660c7cc9d46bb69683189c456632498fbe0698110cd32a2abaa654c161bc9166ab9cd5056ab71c519e324c08a9b93d4b1c82574b215b9a488f4c364c802f8456c4d96a2c40461c20bc560c0d62f8809145c81b1494c4eab7cb101bd299f4e04c04967cdc684d92aac559f4c2b09a4901259248f0cdc9c641802401347998608d1724daadc0982f4c3e115e966b49488f523801faa05d59c572b99d3ab2f9f092f2b (by decide +kernel)) (s 132 (k 6 8 15 0x50194d98e00566cab535000f62c93646028cb4f985f8b7de4707a8aeb2c34c6358215dcf0045c2e4d5bcc9bd65775ecd8ee898eed4c1699c03b304c9de96929c66180c007362f225a91d2e56e5f051b29cd0a001ad122f2994f20493d2b1a3cc9f9598ccba4b9fc026d5053d4a9f24f98560b2cd70c0181afd556ade09b2b67149e397590679724f0c2b22db3c2b20cecf0c2b4ac86e378fc639b5c29b5964292f8e04dba218338c83292a301d241bcd284485f1c720a7239ce57a3 (by decide +kernel)) (s 97 (k 6 8 16 0x2022f118a024be4c2449c24523c51044e12f5b0e9273489fde2b957dc169133cc8cb327005933e5624c152ab2e5bd715d2c33957a92c121b5e98755a8d55185828be720f6bd6248acc69f049558adf77a92f4688ed725abe6ca79d0a322919cd3e38d722a70564f5dd67342824fbe1375d258955c24cbb70abb17c9a14f2a4b32d52a99ad948b4a55a37b9e4495f59274faee8ed69fc4c090aca45a505394b1392d97546b41a7cd19ed0a11775b2da8518d9ac6bacb9e1445884a86643 (by decide +kernel)) (s 82 (k 6 8 14 0x119c83c96264584d9231996736fb92449991267bb525f3342bbcc5675c4d41a0ce958bc16736cb22d86095db54120524689224301355c264b6260a04c5d19024c2915a8d10bfd6686b09a6342925c32a88b9595facc68df0cfb214aae46bb6b3559564348a1254d06c9385866caaa55c8b92fd51b855646b552ae1422eab6264341ba55951f5d644925d518d0a7df59aae4739aa2aeb224559182dddeb8af46a990798acabc64afc5f53271585334a6d0a35382552a725f1e055c2ba520648cd56c82845b13bad73c00f04b1393e76aadd3399a6cf7a6277582a9e96eb8af2b (by decide +kernel)) (k 6 7 13 0x5db557539ba1576180a21b1301b2701b54430a6c98bc558aab64c9624c559487a5aa733c154abaa499a53faeb217a508f0cfd6b21591f5499a3aae1355c299955e1b1345eb2bbad26bb3831e07da5c69800d4d1cbdd982a53e0a30506e9340894919ed1200f460a0559ca01bd5d7158264f65e4a539383001821926400d1c285111862e3b4c100014eeb2ad6b (by decide +kernel)))))))) (s 84 (s 69 (k 6 8 14 0x1b6f529ea2eacfe498ddaa664aa5610b31a15c0f13b991ee6cbf54271faa8d2b148a6461349a04d3c72758e76ba664991143a04efb1856391cc1754859292e97c321dac093f0f50783d38cd812c73277ae1f5a664f95d5a97ebb5aa14f551f891c4d5a7cf12b6b9391f0b1e8dd3c196f56d7c914f5554d7041491de64f137160bc5329857335ebc10490b3cd90b387632188c5327f571b2f8fd610ae142ce96302c52a70cc0db189c734df869675a3259da273ab1de6ce1413973844b21d2487092db2757580e1aa4cb2bd3d488e212fe9b27575a96aa2744cd04905eab2e6290ad4d33f1a0dfad000ef81a65f1e1635448c5988ec6c3 (by decide +kernel)) (s 97 (k 6 6 9 0x36d0aea186e584931512e2b24ccb5ca8523a78a214f5088129b852ad72c87a5e38a74d068aa8366a5942354a810c2ab6c89c80041b7952c48c332c4b (by decide +kernel)) (k 6 8 15 0x545223858103acf2f574a5b280404302a7f465ccda5ba61e384a5165813fe8f315c8ee9cb3c91fa82ba5321085c17d9b12a5971e098f5c33052f7bd408eac126786587558e60bc1e742056ab150211740160cb444300283c5454cbf18a9de0c0600816658851a2200ac654c54ef1cc1711c3275a1510f5f541609610b0815777ac5854ed44e0574c7265c722cc0665be5892763d564cc4b55a532d80e40b1c99e745360bd67134e9d21505c294db064c1ea70f59964cfeb426aa643903e4b5db25392668349915b9e43b4856315a972ad952c1274f73c10815824dccf03d06bd2494c6c9922ad112464cc86834100644cf478a49b22183c4e352dcbfaf4b (by decide +kernel)))) (s 90 (s 73 (k 6 7 14 0xa5a5daeaa92845520c435ce6e880560d0b04795bad2b3af11bfb215be6ef02f3d04660352b82c069021b74797a51c5639538a6a8863592d8ba0adf349dbc015659bbde9f4255523acd8d1f1c2d73debd198da6c95d7d05e13496ab921ac06a57c921a2588dfaf4665831c0a62312370927acd8cce7b629fd623 (by decide +kernel)) (s 69 (k 6 7 14 0x6937829cd8ca6ba6abe4dd473698a9ba1416035dbc2c54cc28eb1c85f88975525a5b2644e6c70b5c6aa23ab31cd6634c2300690ead67178a608e8c0d6234e8c6569b52bd4c507263d1af36ca11d262c6634c3660f3a0498f59dac938af53adc150a498d6db40484231a3dcd8a6f335884b99b6742c46db5d895ee48491855aecd080b630afeb (by decide +kernel)) (s 65 (k 6 8 13 0xa6858ea522124ca8cd157c91cdcaeadd2e7a1e152f5e4ac60b44685493312f4b31aa18b9265a13d4e902de2b107896998ad7223ab52e6b05b27aed92aa1bfb31590fb3a339a3785684655e7346fc4d7119e57560962fd597c9665f25472448cb4270a39caf43d35315ea768cbab52dcb6cc1e2046b24eb427b992fb992b0358e447a0cb46445f0b24d182911965d9a3d2feb (by decide +kernel)) (k 6 8 15 0x35222132c94cffac06fd53709a05da9602b5c8842e142a2ae9cb82c32b4e44c52b06a4219aa90528ac32e28588a92c73545923c56aa6595881cca90329af46ca496264d73b035881ce8e564ef48515a978af725239299735a33951cd3320a932e6f06c29e644010160cb46e593312e112a6626427aad13d4a99ed70ae08e046525d0693148c82b41ad900644cf46e5aaddcd092457a317a3229d927680312a4cb266ecf113df2234153027f5e96aac4778805a8c729aa6e83498b5e966a218aab2c8de20cb842915c1623ac46c90cb054f2b4362357065e97f5a13 (by decide +kernel))))) (s 88 (k 6 8 14 0x1968294d7195aa74b6ac1224e07cc76c8b2dbcd62f3512f4bc5a00360b01a8ccd44b32e145265f0119a8ed8e596d6e3696cb25a199619ccbd7ab2332e00f032b188feb52ce6d8260943f5ea8a7e8cb1ccd08d4b21a220f4cb299623eb2e75921a5de8292adb1c175439706365b43554b09a2563119f321f2441d2d2a583a59aea933a4dde6ca08cf5486d952e93ab23d2f564e84e0b6cd51ae966a841188dd211458edb2e4d0c41d36ac19a6a855960f8b005da80c36c95550cd4d5e986d90259ac9eab11a66a87223219f3ccd8421d77c8d68dacd6f204b19f73621047f5ab3 (by decide +kernel)) (s 80 (k 6 8 13 0x46d56a9978a0181d67914ad75297b95623382d32645360f3ad67f59adb3e2b5a0dd645ea58274ac5490c54ef9521824756704f19a1504871588d9a5a0af1d1a962a0992d2960b85a218a905668cc4b059047524daa7e2604b1af113d69c62c22f52d1992a902953d1fd7a58aab789b37ad2960b74693031a64b4a5e2d000c159896aaa4aaac521ad55492bfacb9ca99cc9322b5691863549d3eb51b0dfad5d3ad7044321aa93a6acda6e28020606bb9a9cfa5a4aee6ad05675a53a4f05aea64c71810d2202d6aeb598f66a503a3fad47693cd1416e36c98696a5e2da6aa862374806cba186accd46816865769ebf08b4958a56b47b971620bad7505675a2296198de1a6749d983a78e4eb0ae55946babb063219f3 (by decide +kernel)) (s 82 (s 96 (k 6 8 15 0x3ad8ac6eb1529aa593109b2c531df2437ca97a5ae42f21a172a109fd70a2b24c2b442c50565213062f0a63c2852970a0c21865c417fa24d8267a3d2c4b05ba1bc28069312bd0c5ca685e940a0cd195301b547364bfa127899002efea92cac92f90a6192837d1e96890db148ad1b232df23594a3426035cef963f8f1128aea0670b952751a24a6857159565a96d582b4d8ad126ff42a0a8c04560ae4c60016410c6b926536a8cfecfd30c178b08a355265d695e2b80067a37586587735688615a53 (by decide +kernel)) (s 114 (k 6 7 14 0x735528c126a9b1f590d0ad09992e35ad6ca8c051bf7b9311924f410d21b24c2988d99b2431fd7595114abef325e286590dd014635ad2990d3390d5be0b05320a7d65cd5315c86928572bf435996a5aad0a2552d1aad1bc2a0b12ecbb0c764c096ab4192e35c16b5828d7ab824b93d5bab4cc8835c930da1b56899ca910a9857b95a71a3faf4b (by decide +kernel)) (k 6 8 13 0x32e85ce5417a7e2b8cbc972f03d9587a34b6ace68901214cd9a12982d39a2446e0358b8906ba4a5739bacadab4494d92e94c4d328de489424f42a52829aa4d9a53ac99237b4c579484da6b4d55a85f8bd074d6688d2e614e16c9380a25785a5ccc679123911b9cd0a2106b32feb519a971139567b5f49557123ea82cc9e2b5f492591c17b5f66efec8966af412ea85cab3eeb6accb89b04f465d025e96aad7924151d005ae332f05c28b24f897ad3294e334d0ccb75acb477025e96b5b2d16f196bcb874f576b046a492a55c2bd1a590da50af146b32d1235b465a4e3fad4b (by decide +kernel)))) (k 6 8 14 0x9989bc0f9ee62faaba6ad56c110d822e6ab4cbcd1d6c9286ab5e9ece287cc5680d1aa33ddb432b1da99a1c9305ac4a788dab3a7b9ecb1f4b69a65adca69913382cc6a1094cbc52cf6053446a5c35524a5436af14098992233cb0cc6d508a19f30ac86a91779cc5417466b7d2cc6a921099b2e521393415ba892d2f15ebe2dd7d4a5b57a952158ad8955899587a1e9f52ab15563961b594c5259f3a676969b1ce1e1b110d3c88d862345446d96db4791d2d6db4246c3d2d59aa6161e9e2a7cd9729099d62580d64816c1b3a33cd03c811e587420b358a6acd32234c940e9b26ab51ce4cb8592051d7ebd47dc286c11a53 (by decide +kernel)))))))) (s 97 (s 84 (s 125 (k 6 8 12 0x159bbeabaa48a6d5729324b6a6aa614ab3544cde982b055f0dcdd406b0cab0575ac3109ce141c96182a8ca98a9892f94c0801c1384c49729b4580d92eac1c3ede4bbd34660d1e94893a6aac0ebf4804255ac7a2c468b5e9e24802564b2db2743cad324ec3a2cc7b9868f008351a5fd76b146380dbdd7141921878a036b46cb8bc1c65483283c4b37f0c3002aa3119245824a4d5ee8683712413e5dbe920c45b2350c31a60f2ed6004287165c598f144288cd14930f12c751c52463aac4b (by decide +kernel)) (s 75 (k 6 7 13 0x210a1823fa586a56a84ab4c78019978857c469956d90a4e4828c2c76a80db84433ad56d111f164b3c89146636cd840a0478a4b6463b511997d5a22dec8ce67da83731b445d94e8e4b4fd204c921430ab6cb0190f1114782a7352f32b423da88c020e12060028f4b (by decide +kernel)) (s 67 (k 6 8 12 0x1992229eca00868b5e6f801b0d2681c17c11332c5bce4368021c2611695322e1901b0e92d91a7759560a2a2009f2980561af3cc8658617acdda33b3179d24cecc6a6038c9d5290dac57686be0d132eeb452698c428f460a4722f8a04cc82f753230bcf538368caebc44524c6a3eac540b8ac298d79ae4338a20c65b4a87c5e60a9cd8644c76d972cdfe2c987759e58f4931a8eab (by decide +kernel)) (s 73 (k 6 7 11 0x2f22b558a907a11a354c97570e9dd6a96406b75aa7a0e5ccede63d1badccd56c35e7895091e6c90d79c9f379a24f4603c4efa498c475f693214d123771a45b2331820047a344888c98e92f4c3aad465b67214cb6bd32be327c0cedf8049e8cf6893ab3db290a624aaeeb (by decide +kernel)) (k 6 8 14 0x1e698d31bcd30d5f72408998d23e882ea96a604e53a2a986159adb25ce83182d920ef359aaf430d798a95ebb48f25a5be4164b65d4b812ed4d99e8c07690a91b1472d940e612a0bd8d466d411a38506c5761d578b280c46db0c7a5a8e26a33af551afa3bad26c5e8b7149a6580de98b71c98023d79205ccc930d79a4db1ad47a71524033c9d3e5e9246346408d468b006f34a2ebd1e66c29d788c8bf15e20d33a8df2038270a0014028de9aa806a497a5d2a1c4ec332c75e62a44e7220cf3961a8e329ca2eef8ac1e9dd755ce41502f375226793382833fcc8c14458d47e9ac99555171351985dd7d59f3 (by decide +kernel)))))) (s 86 (s 81 (k 6 7 12 0xa952402906ebb64b2b21baa97a5862176f54910ca691d49c604ca6de7494b24ad773e8d53248360bcdd4afdcaed21e97494155e3d5913c580b7c58156292392538c3d2d7325e921f573906f898e0a9234ca70ccf460365d3e0b4452a74a084baaa48d32816b8fd2c3e4b16ccc0b4db64f96678bb79a82b20a75754f346be8eeb (by decide +kernel)) (k 6 8 12 0x12a14bb4d9eadd609005b40a6b21aa586e742f31505ba3018a96dcad1816ca029234d1dd64a178d2207b011dad4239a2c6e603466cd99ee483015d0bcc5741b3b54e5d78b085a34cad180ceb7560edd106704898d322a6dcc6a580d0254dd2a501b392d52bdeea174fd06cd4b9ac068a8b301a55d24972b5201a34f46ca342b7df6b460800cb0c466cd99aa5488300bf73a182f329a55545b74775e3744be346196180ceb12eb377812a4ce1401badd06c52e520403552279b352c06aa4d9c9735e2ab405d637a289b3c30d11a21a905689b04675a53 (by decide +kernel))) (s 88 (k 6 8 13 0x39287cc9b34664137ab54aa7484b04ca0b6c99086c88367f5a96b9ea5e44dea3a6534d90b74b9ae15221a0590d01eac172652519dd70a535198836705ae5eba2057505b2ce46b11a5ae6486f11559f375b0bb5d258a8291b20bbc8340075665a64d823fad59c2dd075d5265de741b04779ac88367f5eacd701a6cb2e16d0c26aa4d988e92640382d99826e9e68b37502ba04dd153aad185074952eeb9205fa443d705a308174745068b488a5c96963b409740409900c120047a3c5bbd880666870a040125f57859edbce16d96c853eb09a05c8897e17d582405d1f704dd00c2f47081e8812cfa33eeea578b2f223fade9fe7722294c82169fd74a25f45d60b4169f7d1816cb25e880b40801c1643 (by decide +kernel)) (s 92 (k 6 8 14 0x2d403373a11aade269570075856ab1411aace2685e75a5344ef29ba2a946047ce534a64020b5cc928eacd8cb24d2feb55baabc12a2eb46035408eac56d175494e6af0bf4201104d186ced5525342b92cf9c2a0b511ee543041a5ce5431203211d5fd6eac02f021551dd55e09517465a33cd51908eadb35420d9c4d02ff46c0408c147a5896ca0368b04c4d0ac4b0639b50b0d027382e6b (by decide +kernel)) (s 82 (s 75 (k 6 7 13 0x854aac95788978516ea5ee772415824e8b35a65e8a4825c0705d2ed00b20a52d90032d952a8729014443fc8051c4dc232a55385392fabb592b4a566cf1b58ad14c91c6b927f9a20047b552e4ad402b30af4b (by decide +kernel)) (s 81 (k 6 7 14 0xdcaad219ae9fa20bd5493331a1d581331b55d444d76c92a599a67ab79b24d4c06f3526c56ab53215925aba5755b28d2555755a15bc32e29d5bcdeaaae0b59b81305b20ce64aa6a7a351ca6172b4b82eb95115a0d82666f925667a3354c9970b3de0947a2ab02f1596ab55a990ad728cfab79aa154f9e8eeb (by decide +kernel)) (k 6 8 12 0xdc9055ba362b304a8ba55ba52cd8cce16dd10655a2623159e2179b142ac17265d675c2a4daa28c0b12744ba3bacd8ccca9e24355980d26e7590de62d333a2e5518add06e51b3489875a4d0242dd625cd8ccc06ab752a3588dd56618ef255d453518266cceb15aa792ba9c9b3aac2b75a8ddf05f51b119aacde95ead24a8ccd16c6546a5ea9b3d1a5345a6355805dd3ad35b5585ea9aa51aa6ebe2f72ace4bd02b54dd604a9aa51b73dcab02b102d327575d16995cf57a4b905b05e910ca685f94aba33ac070a0142ad578e8e140697259f3 (by decide +kernel)))) (k 6 8 14 0x2e91942daad2d10b74beb51a64a9a403540d603540562982cae560b46758a7e8db8a62fd2f52b427e8d4b3cb1f32445063003b68805a90e52b99efd5c118c6b99b6c32ec7dcb025ebd466394822c1aead546b4b8582c87393251d7e305e3a580c2bb5d261b45f5ee5819056cb4403e4e928c466a405b9a80442887a5e560b0900260b40156f3261af3154c90eeb35652182d31a8e56d9444970a02b01e8cd6b055af4a304b009a65aed04b578aca98b30486d7a61dd1562369468c739a18053aabd05eab15aa88d4ba58be9446c3d2c36b1c46a55051be4680b552af5982c6fbaeaba502e6a4961b85e6298a9201811240525e809e50a4cf45cc68922b71235192bd28baf471cf0b (by decide +kernel))))))) (s 81 (s 88 (s 107 (k 6 9 16 0x3cad2441dd60e55e961365cd189e2989a19029dd78a897ae160f994adc77df97136503dad12d7c276b857198d4b854a348df0355a6422ecfe5855af65098a3270355a646a4acc38e14f315c1cc2640bad12b7accb05938532b9e4c0d6799a052eb3cd2a7731cd04d820a604f478a3b7863b4c835e2b839af592bd21340b4e94c529939a01392c532795ae527daca68b609c9aa4e0c44916d6b4cf20de46d11341b3b418a5924c8c4ce699029dd679a49a5ebbe62d56833cc1e459a7b3f5d260b4ac1768c9a3a5224ca57a02981321f24c8a932f54f9260c8b4c952fd08941ac5c2b5e5566425318133c982269b71307700cecb87431da64c38ed709586de14362d7260369915840f354ca9ae5d9b5c0699e6868f23c81792d580ae4218933cddf834c925900a603 (by decide +kernel)) (s 119 (k 6 8 14 0x35e6c500d14102ee9e680cab79bf4cad48c34b53face6691bc0974081699063300715e255cab72eb6ae72a401604457003a184d33f94d22ccf3bf2909000ab04d090022b41f2a6486f4655b4f2606bd58498fc80b9cc1f392063256664be580c179a83a004c499a40e0a07ed634d869f3a5b81e8821c120008cc91eac1186650c66b8f2b846f256bdea064a03d2c4b14fd49c86571da601118d78854ad12f54c49f03d4578fd604d4b (by decide +kernel)) (s 101 (k 6 7 11 0x10994b8818cd13c13c92273b40683119ad149560b5c70cd0020d8b2cd2b88e6235cacb0da35c269aedc58ae978350970384c1c89ca3598f320c0f808d4b14c55566569070502c048c12bb62aaa06f5aed862baa2277b41965c3a19a628d6811570bc0038e97850e4b (by decide +kernel)) (s 113 (k 6 7 12 0x889c8992004ed4db2c4004e4014009cf3542328872312db3640156c5e3595074cfd09116f5a217916510dcb44c00069e182ebeccf20ef582de38021b8e969130725af83b170909b553c056905c0deb04912960f6a818011a0e9445511240d2f517c3207834a9aa56c53d7f5ad3a484d91b53d0d60ed126cb20f444d128b2325da21f0d4b (by decide +kernel)) (s 131 (k 6 7 11 0x1374b920034815625b4d6235a65f2c022bad16eb813721b8cd68135e834d6b5665a0d8221a14d590f14abe29f30a5d6e5e2ec728382472268935a23027c136cd410166902327ae084e870b4a04c0aeab28a044cc1365b30a980d92e035eba5c005c166a234466a22079921b5683 (by decide +kernel)) (k 6 8 13 0x1d58a95e6913e14345b038110941bd97d6a5fa8086e59f5020044267f590f1245deb8602c85e80877592c27288ee584d8a6650f324df106799fab2c2698d4b166296235ae24b9c8910c532514cc314389bf4ca25e2c56a5ce48509bec8522992cc66accd064a87ba5db74432aeea24e19203d76c90910cf33435ae5982175bcd92a204d72e72cc6a6836278ce50634df2894023eb05438812c769298c85d6291a6a5956d5825ea96eb20e7c283800badab4838d015d3d6830482d03deb2143c483806b7cc1d146b7af170e41eaeb52c1691c16897278ac5c6b920097ae86ab5e94b166889ee79cab305c0732513c86f95a010050d192e8c9e41ab14c1deb419a44fcc8d2d3eb051bd6915a9624e0b (by decide +kernel))))))) (s 94 (s 132 (k 6 7 12 0x4b496ab0c9bd2aa9f05d13f592d1aca12e29ab04bd0d652ac566a097a51c162ccd68149f4197d52b52c86e1d951914d5dd65588d813932742f6b170a495ed32196a06b04a88ac96a84aeabf55000d694486751c56aa35b2683e648494795e960a2d06794b5c1ace56358394059a9672b45b077291a8e73b5c1829ca82e932146034cd50ab8d010a67976ee595dd7a3 (by decide +kernel)) (s 122 (k 6 7 12 0x5a221b82543578ae1fadf325ea54cab65ca13fe9562b5db1455b5629928604df592d198a7ea19241586d019951aaf0c0a2b7c894929c0b2bf4df176f0c47a5aa82649ccc6c005a2c51be40bbe68a63458a306688131705c2179250bc0d92c089c325c364c1e05a8aad569264ab234e609d593a8ce9a28152d5e05f2bd3352351df346f2048aaa7cd54d724a3067a3 (by decide +kernel)) (s 117 (k 6 8 12 0x14a32940bc17c512c2bc551f7a57ab64a22bf505a2009c178619aab578adf223eb16613616bdea069b418699af8629fa8cb545644fd2b43a21b14346aeeb2ae52296af1486a530de889e2668649dbc7df0c8c31daf5f0c8685657a6c9697dd2ba58bc582351b2aab13d457942207e5fac175512d544f11aa16ba73eb467ab40b8364a3bcb57e0c5a2bd615e2fab0fd603d649bcd17e1230228e2ba502f3b56b027355be6aac59e459c311e96d9067de0b76a43d40c5315f404e940be2419e55ab9126f8b4f56e30cf6b72a8b4e65982e2535c8d47a3 (by decide +kernel)) (s 137 (k 6 7 11 0x2f28968a8a22588fcb95124502d8b21b14948913808d86d9567ab0cf2c781725d65268d04919e5f2cf71dac7b000f4616b2a70a1435f52c4dabbac93cbb58258629fa918ed90c2eb07009007a3 (by decide +kernel)) (k 6 8 14 0xad35bc0c9b1f1347aa52b5498d476a643094f58cdc6f47ed3922cf2326618b8519a44d9347ccd4ad47c04759551262aa1540b2a0b167a006aa2dd56ea0b5db0a2750f515cade175f96c919bc04755c2f013b128d2f33f57554240a696568cc698d0262e960f4500934c7a5a8f9375a2748a8cd237a80023f2d544ba3035547a5e568c4b9180d55225d313553202ba83c06f96aa736eb02aad19ae7c8151a666f62e14abce6f97758d6ab0ac5c2975aa89341a2cd72c294ca0fa5322a6d4a3aac574ba583aad51f971598d93cd2a306eb7c8952dbafcbcaf9327ccd34f96a34ac26d51a44bcaba858004495180ba8aeb2adeb2a391e8dcb (by decide +kernel)))))) (s 96 (s 122 (k 6 7 10 0x113940ac346a94afad1223419d7804de6bcd1662a55a258f55e67326390c5d5e911355b95a1cf05a94c5c0d76e5617700b4e9c205e1989cadc18e66df0e92351a65a8aad5c9599662f59ae495f57e9b638d1a258603 (by decide +kernel)) (s 132 (k 6 8 13 0x22797129582dd103daf95b303766793cc0f336b5469594d53a95d1a707970719aa7a57230af7205d7395c96bfebcf918d7b99232d1033c82d9a67346f4ce57e7c8eeb3cd91a646a372f138765ca819e54e95b168b74a2dbc2f5fe4553ce92534c9a9ee806a80a7ae0b448a66f727614dbbcc82b1ae9395b5663bca2acd4af06271825c6ae8ab2464c2beaf94abe5d2d55af73d36c0cd264895e2d7d415b2837827660f4603 (by decide +kernel)) (s 117 (k 6 8 14 0x18a25860b58bb205c530298a86353320ad7691c479f88332cd965341866636ac6b054c8952c1e2cf1b2d2e1d1e2bd75615e2636cbbce8ea31af3026f9051662b1782b509655cad4dae4d48ac5619ccd5e097e5b6589e996cbead9242cb4b226b348fe4402356660b4cb5327cbd0d4e2f6cc2a565316221982c2f415b93b20babc58588ab6be96c84316974ac98bc49f28b382e1447560ba312e07aa65e88920b41be17919e58b819a58e7962d2b34f5e640449ccd9e48320b305ba3318cdead1635a905a272b4356e5a8c168d0abd73b51483d70b1464fab652223c006f350a44632aeeb (by decide +kernel)) (s 107 (s 121 (k 6 7 10 0x155896bd6669154723045b9a46b8562e161719c87acc65931012816142b4a6aecb3499c6f062858a314853b2062344852f744855b3c08912f24c92dc44893ba516cb75dab0565c00cf4603 (by decide +kernel)) (k 6 8 14 0x24e9d896be2c444f17a62baf122092c464e94c8244248d466b4cbaa893ba00c76d908caf8af4401980d06f0c0218e96e88425472344aa539aa6d980d65c1a3066ac01aadd0062ec37ca95b7bb314a3a73921a066852eb72e945220888724295ee04d1aa469eaeb5db2146634498ac8de2087742933e8d400c0699701873094c5ff305050a06e35c2f9ecb05989191cb28a0cc66c8d1399d198debb4909388d1528c0173cc33c4b111374c199e5ea48342015c88b91a8e768d126e817dd70a9b5c8080cf473b4c80c5180d10bc146bc4990468a84ad8baa7990604d4a3901246ca2068064784096b4199e5ea882f2cc932c9822c448d132401a8ed6a9c08492daec12319654603d1a254e89426c58b3 (by decide +kernel))) (s 137 (k 6 7 12 0x24fde47654afbd8629dbfeb46899389debcf05d1924932330431ad66ce42b7219ba1cbeb5489703041148332196d8aaafa45a2c05b676425b0c8984d34e9096495bf144b61f28373027b334603159a124866194c157d0031da422698e79b0d61a54da9cb84b1754f90d312eeb (by decide +kernel)) (k 6 8 13 0x8910497a3206d4ad863361d198e920a25f46035cb25ebcb1da94c319a6309abc0a1a218a98f3eaaeb4c80c54154642ea0f01b3401b03c521d56cacb838669b290e131f962a42468d6511c028f4b12e462b70bab1948e02e86b6523a8ba22cd2a74ac06e572a64c34488629baca6af478922724cb31a8bf505b522d9e14aac861b6946ba581f97c9f2bac6682d1a55af445c16d4a391e6615ab1532d1e5f59a58e6444e73a0ca0699d26a63996801de64e834898394f59902d6ae64d5a8c16f9e7b429a3bae2ba5bbc5481a54624cd2406f806951c2e272b227beebf2c54805f8c0e95a98e41470a4575d56c4dcb (by decide +kernel))))))) (s 90 (s 107 (s 61 (k 6 8 13 0x8928330689bb0d5c70d08ab85e87ad16aaf542d9e0e5b64f1a82b3506fc1a6f091ed2a897325001c937260bb4a7cad339a406ecda2182c851c922d9e75792191e9a8cb1ac970bc9cd6452b8a065f0eb2a7bc890cb01d64cf21b5a56d37cf5185e4eb991b2331de4cfe1ced239e46ae8dcf2d400f684729aa24bb093b590e76d508d3683287593125a6d06eb47ae1a0f514e96bb891c683 (by decide +kernel)) (s 67 (k 6 7 14 0x10ab95045a3a305aa41888523d09ca8eea14cb4dad7d101ae66788d899246f0522e802991464aa3069906b32c1506999a512340fb46463d189375d1395140c9026d11bd6854dd73ce487cc10aa516e35a66c9448d319160bb7b6409e8c1da11a970db78679e0c592664850a9cb841d0d33c46d5a13 (by decide +kernel)) (k 6 9 16 0x7586191ed521200d0a723b1a2c539958d71d00da24c199e489e455c280a7cd7224c06035a826dd05701ad47cd495449f934cc939aa26996a4cb5313a1a6ab4f926421bad500124c9b8e4b19270632a6c364914fa559cb831953126b9259a326614b25b255af5a0d626b9221a92d064c2981319a65def0406991937192c851aad6a7a33ecbeca8b2a1ae447c3f485269c1372526ff5b0da2466336c944922e36ad099ed99a55feb55b4268c45354cb4667b64a2f22d055c4699233b67735533ce4695746553b9a5446196eaf79a80d1c53b1a6a02e8cb9cc5392705a0d0bc1507a2d8b946fa30988d9c99724dab72d16d142c9117a33dc05681abc5c137d602b57f5c2eb2498af4011a1b80adb24a03d1a334a08382e92b930c4ca88405aa6d37ebc489be50680aeab781533e5d68cc1676a0c14cb85226d73b4c80311bb3 (by decide +kernel)))) (s 67 (s 119 (k 6 7 11 0x155540adb98c167b82dd111676cc1579c8d82c869b5441266d8637af54c097053e79465ee5041e4aecdd66b044be9650ed52cc78305edb07cd283024c171a5d24cfc522c68136a3852f54c12a8c964bcadab (by decide +kernel)) (k 6 8 14 0x31e1826fc445974b80e68d08663751145f562b52df2d35c99102c42364c3237a8532e1221010e79826443141af3d5b2c1d570db7922adb63d70a888cd5171e5643dca872e2cb2845bdb3e1e324c40ac4a5e0f4b5ca9ee06f64b254b8ad54c0578a614656091e838629bc9419e2e248c683dcb246b92051aaab8d8b2b6488f4b64a012f0b13051bc284201a60ac5ab2b5c18ec869a9655b240f64a135c90625035e2c93c496cb5015b2447035789b679bd20eab6add6af01a69c0657555b137c9a873514a4790f1256ad92f5a0c499a703d324c9c35ef424d722cf2b05ad7e0b1b74f5c250577e234c5624f3387166a5aaa931086bcd58a49c3d69b4039f2f1043d2e0b (by decide +kernel))) (s 82 (k 6 8 16 0x26b502f258a633653a5e50ccc6d290f2f132d1fd74be7e264f5a3baf17ad3e9496ea45390acc685ed4d724119d573cfb3a7f9664897454f9324b9a5f2e2be491e488bccd5f25a3ee63357354c489a0dbaeab01ba34676cd56a1e868527cd1c26a961374754ab40b45d72319b0956386a6048be198919a14dc7d60851c2d2ab84e570a30d5fe80925c24f925c971dd6f5ce586f31d80372ad9d2dd493ce6036a89980d52c8779d1f782d92eea3214a991dd55665c17b9518971e5ca494abcf2e9e5ee7ca0b8678c9741a3eb65a39928adaf43790f141e8aac16a4dcbcd681457a5a64c317cbe29009369b17a0aae9395a32a92dab (by decide +kernel)) (s 112 (k 6 8 12 0x26d4a010de090a180d9a3b74a3d74a4ad5c5f4ad5c089b732636ae4b127aa621bd64c4961349803526c96ecf942f319530576437fa4da624b6acab058f4da0a537ad66e5711c5fea0ad5911ea19faad70a3859aece0f5fd72b5284459b2700e3063b7874b4b6f16f5dd7e5a394d5c068139cd67ebe50af75a53d523b512e0c16bd6ecf46235aab3345469bc3cb45b3c9bfc9ab1a7d9f4b811e5cd05693586cd78f772a13321b347c4e3e5c72711e5a53a503c9343a521d2dba08dd9a4d8409eab89204c9de82989082538483b382eab (by decide +kernel)) (k 6 9 16 0x18e17010815d493173931e339badac0680e162cc0d37c88d10e8fadd9d2f9e8fdf5443d1254a34bac06c931615c2b252b6c80d18cd4bc8b2869828d2672bd0ecd937dd162c18cd2ad1e4d320c0124f2b86e518c2ba56220034ab85ca86e499000c317d60b5efe115dd796c976fa5e37417c9f6b1bae1a258baad9768068c99b8f1543e729d99ad6bc8843926582d83d43d66b66fb251233499072724306615be64111f26580d130c04a122b7c8525556c5be74f24d56bb649135590f8743f522011aa0b3307bb3cca53248cdd0f417c8d53b5de697cb2a62f567bc118e52d7f0da9c5fcbc3d4a8d5da8abecb53b1a9a5a6d6bcd2a1c106a7e5acd657610f026d6ae0b8660aece037b24c7011a5264cb0700af448d339a9264985649563b319bc321ca489286b438feba52abad4b (by decide +kernel)))))) (s 86 (s 101 (k 6 7 12 0xeac3586952c9ab49bf514dcbecadf2785839456bb718262b55e2c4c3eb156292cab8488ec90d0633733659852c2b7cf2648ab84820f1d0c524e389aa5bb305bee9c0602d7182b160e50337263621ad36d93acd604d36f94d1802c97cf764d29f25ab6423e1e2466a7313c295f0a8321ded0679187180c4b (by decide +kernel)) (k 6 8 14 0x5400ae5f592857335d7a869b27ebc42b9c85393563584d09ae5e38a94938c2b027885e44c56cd272e394b822e57d3d588c06c96001162602a15de61caf2f544be672bd18972395ac96a6ec54b115224c4b2ae2680dd0b4d537414e53a24b89a1492566e5828df39026098da02cb3e7e8bac06f94644be6de2caf4603bca255d5316e366633696caef62600041563340680d0047f9625b8f92e106b5497c9bac46b8f2dcb15b20057a3e582c2caabe488d069b4d335de66bb1e2b668646188d72ef5de64e6471f96a59e6c8cf040865dcea58edb2a4d900e4b14bb26f53cf265a011f57c3 (by decide +kernel))) (k 6 8 14 0x2364881749aaacf96c4d1609c39a2a0049e52d3f51500b58538ac5626ad028e7d244b82e540fe0c7aad26b9e8b44b12e935cf0512f2b2c853d1c8e938a29e3def02c1244e0c3001b447e58adda638257934c7680d025168b4c7237aa480f478a0cd0abf1d860bd4d00b1155a0d06b102827859380d19cd54853bac06c9655ae4c8a9f203a8bab62a809e6e5aa5532772d0700780900605d260f31b8c5407054c8fd58e2a030da0279956d95531b0d01ae4828f2e1b8d522be59901a3fad73e5c3bcd5796851b960ac17bfa5c28e522b4c8c7f2f87e920e3eb52ed32731f7af332c356bd9396a3c4d90891c3ead2b (by decide +kernel))))))) (s 73 (s 84 (s 92 (s 115 (k 6 7 11 0x29214367a60f81b6d81458393fa5b6c9f06d78990e33192a64d92302ca699edb6060e169518e922549e2eabb2c15ac06705eaca99d2e0a2d8729d0cb05ccb041e24eb383cbd48975ad4c8c538336603 (by decide +kernel)) (k 6 9 15 0xc5106294479e0a21338247a34cbd14be592d3265c0dd692c305118347e4997a1edd199603c573ed6009e4779f2aa61de449a3c806a319ab912d995519b08b05ac49c991c4d92c19957ec0b867349619972f9603e4c929197940d113f264b053c80c1b0cc80b0488a48b3aa4708b7aa618cd01a8ea9a2a8155064a42cdd68943014008ae10a3330592f47390af8a60f98a449d57b951d58136580272cc02ae2df475196ca335cb0075ce42f40c15359f2c07833c95716fb9720b17254f47cbe5fa44a4bab31fd60c379246298ac8dac928369814d9184d928c89603c1e2c81dac30075a2d12893dac9d06c395d6460311dacad01fa649957281febea920797eb6da9cf96062598db6df75a1540c4126ea052321bd982f07098eac13030097559b3 (by decide +kernel))) (s 96 (k 6 8 17 0x8486041ae7d852ea0263b6c873d4a463050a904314a930d79964ab8b72a99a24e5e5e3240a65f57f582e78ad6d9398c415752dc5ac9ec62df7307893dcb8f2f1b21491e8a476ae2d68b31a3218c1447d5c3d7b8aad4749aaf273cb255ca5c67b55449f57492a52eeb9dad35448ca8173cc38c19a592a98c47560aa24f64c01867508d4b3663905cf9da47b1b81662b7507893253678886615603 (by decide +kernel)) (s 99 (k 6 8 13 0x1d51acba8d3a2cb693712b672a24675e7a3954179b1baad5d15615dd469bd354dd28a2012473552c24e24c4ba4b8ed4049d16e800937a41c17aa1473d15aed76aa840041b66e8038fcb39a27caf65c609e00107791258c96484bafdca8949caaf36325a20c55094120ea98e672e1cb129c82b8d6b6a60b24751a7f595354d24abc9564e6707808f469ccb29912e6b25a65052931b8d4b (by decide +kernel)) (s 98 (k 6 7 14 0xc64fb58a63602a0981ad5204febe4f519f2a43eccd0852c17bdc08d192d97972ac3e1b6772b5c319ba2a9e984e0659e49908e1ee6c30cb2a549b1925bbf56e0c6a325a62564655ca1caa30e3050e60fa8629733645a9518fab3676ab5e985b45f5749362965356948abbad730b7449d531582956b5aa541938d530b05ada6851c60e419092c603 (by decide +kernel)) (k 6 8 14 0x3642a7c89bb8e1a6f0c53ecc9d85178be40341ead1ee2c847563b4c827a126ff252d5267a28039ee500204b5ccd4e5304b318287002124a53a2a9a982fd6a9aa3619c4bb67b9e4880e20d56c09745a3e44a6309a8c0af0b4a863451bf968354f958c26a9683426f97a0d84b55933c4abf24d965ccde6530c7604bc1c354875214d65078e836133ac8b3458d4b078a08843a97b32db63dcd8f2c39fa4015494ac8c0dccb282c0731294a96087712366637a68b9e926c038e5c18c4b0506893d7c9ba32d0690c0689736496e5c2d86f140a25dd297c9b9a15452314c9c46242803712583e490e1201ca3c112e49eb41c1703 (by decide +kernel)))))) (s 86 (s 96 (k 6 8 12 0x333f4c98180dcdd65364455de09b329b142b7c6f9f3b16e00724f1caf8801a68a00cf5291832be701dd7ab624e8b5901ad6b9ba524649f8d8b1ad164e794591b8d164e03468c9b170b62bc0b2f93b9bacd8c335b2906634431cf50e56f1ad89c324d885ca69b2eb24dd187e3018572923bd037a59180dc26d62b64fb4e394dde6c6184d94f56a577ee4d9ca67b8d6c58add7500d1adc14d62c0695b24081794df2fac1dadc84df2d8b819adf06cd93e00623 (by decide +kernel)) (s 90 (s 123 (k 6 6 10 0x42df3b8b0c54905622aea832e0d9a339505719ad4278ec056491a23d8d620516995f591264a046001b315a0442ab41baed129b007a3 (by decide +kernel)) (k 6 9 15 0x525d508a42cdd548abdc82ded0188419b37ca52011e58a44ba2872a3662952f46037cb42a64096c95ae1f3d962aebe48973668fc63378e61894b148a7cfe460ab19a84db3e762e0036e4a4594a6cc39a0d6980d52f1678136468c729c4c576a5435a5317b9e3ca508c588c146f24da8d7db7870b6abc72385b7de4eb462ef3c707c6c42341cd64b426f9775a2169ac5be406b584d4cfd45634037c91988d1e301a0371bad026dd5548c4156088a2c26826cc4373c4f244684d76dd4500d06134afd1630a6036542b2bc1bd28d18f73630bed6d97a9483394ccda2c486b41be4a86f1cc50330190d737527da01a837ca568e2dd5d7eb8a8cc33acc5f5941e8bad9742064a5755957c933c1d1a06e6b9338df3364fc3469985b55a0c4b949b7439248775e5a006e3 (by decide +kernel))) (k 6 8 14 0x2a81d6eb6285ae3a91be841c3b9b1419be0460a237c6b4e3255e32558938e16dd0d3885ac4e239c29b2ebc6b5da469c3121026da9b3baf1c64c84fa24270e6b52e1167912a01114c86a004af11cd643429c325c4534588699469c6b584d5a11c738502437bcbd394f97d70d560b9caba13ef7a551b38c955d70b5ceb780d2b0e7b971c7c2eaad5d65590d9426ad0d7d982b00584d5a366cb39fad53f7813c5959a91b2a32d746c3bae92834abaa9c8ed6e39382d18802c76810edd3850a519b0c41b3f1ab3 (by decide +kernel)))) (s 90 (s 126 (k 6 7 13 0x5406c4234dfe77def20a82ab75f2f402eb7ccd99927371a15b99e18ed4aa4635b0d4cd57512394bd75acc9a6d5ed5b170b469c36c9a507c3d5a8c98bf1ee5016d3af195741a35f5439903a2acd54a95a9060a03c66cc96c9d88af759084c12003f2e66db173e3c4850f80229e8feb (by decide +kernel)) (s 119 (k 6 7 13 0x8b370cdd7992af746c6a1cba957920a68997f5c535cb7793f149317e483c427b3392ba127c975667899137bae4829ce448d9c676f52e0b3cad36f9035237ef4e40d823212f1996616897276ca852f8b7593a2d366d759aa1acab957a6a824caf36e6f92a4125bcd921cfd625cf86c018ad7bc17a32fafc663 (by decide +kernel)) (s 112 (k 6 8 13 0x5e7c8d80de486f50580dc64b127addf0c9236635c182f6b21adc4db45a71098c96d341a040ab925e61912a26e494164b14eab01b7dd120366980e1e276f1a0043c4bd6eb6ea6f9195e134abe65e9c10b3356c90eb28491d574ab5e800b530fa716a6f919b30e72904d9f9557a4ab95f2901e5826cc9322ab5e6034afdc8b3ccd5729939b37a7881416db6478e5695ef344984d123662b403812e6c92c9327b72ab6ac26bd663 (by decide +kernel)) (k 6 8 15 0x49b744b4c1b31cf970b653e0d8637a6b90e186acd5c806f8e0b01a4b64f62b2e3f2c17e9982cf5260385592dba923678b8be3902b50925d99adc7ab4325a040abaaf140191aa72f5b9e73499e325b554325b4ac575902ac66c13558dc9856b93adc90ba3bcc157a93209a55cc62cd26dd34dfacef01a63f2c46864c60a8ceab01ae7b331266178cd0cb5749bad198a688294b82e2b0ca96257b8f155de43234aaccb4728e3400d3c7c8caaa460f9ea4c5cab53d190020159d7393615f614839c2df22aaac5e996473f5d53563952448e55af35cf8cc60a01cf39b18a4032c96e5f885a27a97058d66a6b60efe49961cc27a9a649c02d6b9ba0a91b44b786c35724cd8b9ac46f6506a12799d6d34a83901873fad2b (by decide +kernel))))) (s 92 (k 6 8 15 0x6262bb811a534cb51f24c9326554a355e1f41514d99c2dba0246e7b7e8cb21ba02a29ab334fd1a455aff2ea367d724cf69320914c50547b9563d6b901b7309aab00105e4985675aa9b15649826828d180d50ab24c68160c4a7ba69a05c1664d530b64b510b62982a79cb101774eb279b382c29ee501adbbe0b12f0a0455aad1a297960956e3480d980d35a05f0d1ed66ac02f62048ad03662b6575ab3f594b1016046662ac9327414755aac971da35e2b6d6185675aadd0d026ea49a6459e992425d557d415826eb4665e65977264c58d6b93cd0a291f25862344fa262d46eac40588dd39570db2c06b855ac8c56470e2cd988e6b (by decide +kernel)) (k 6 8 13 0x937e9ab15236289384d318d70b696b1de9c5d64969b84dc28c73d5140ddc00d134fd48e26b5ff4631da4066a89180bac6b926134a6fd0135c8d6eb4d304ed5a9a0d427d66ce66bcd7ae52c3bacd344a30616a8c2774034ad1210b543d6d36494625eb55a4301a400635cab5191085b65ce54683798b4dc527ae92546cea06e03c270b5bbee7cae8a9c2d426540b258071e2c0a69b0a806acc2b29ba0144f54fd6a933ad6a3b4aa66968c779ea32d4bd50be5355e48cd95296b0e6aa0052b5d435aab13800159d759aa4487355a7588d0e41237d53a926aaacd1e5355a6982467b950959ad52d1f16aa995664352839aad3ae46e5c73 (by decide +kernel)))))) (s 75 (s 101 (s 84 (k 6 8 15 0x1eb44849382e9fca32433255a47d1e4640342493970f64684324c968f965596d55a55d08e5a0d4253371e2a88c9f3071bf110e32e32aecb45a96335121b2c830b5a4decd3371e255d08d4b5a07e004420568368b176b800d142634da698b2b511c2147003a66837591e971b5a0d02633786a5e0f14832d900dcf45c9c675ba805c98d1500031b5828084c1574e0002615daaa54bc8a98092c50065b97e3 (by decide +kernel)) (s 86 (k 6 8 15 0x1728f8f12ad92e5b5c14b35a8b16d302ac96f930f1b8058b69812f0d4b4678ac401879c3277c069aace46336cf00c5a96186d06ec09203219574ac5e9619052c2b5cc9d9240ab6487732f1a320c38fd6c6c37dac08a58d7882c3f213fd2a7ab081d319aa54cf152b3c29b96084267e3cb09e30aa598d73e4899397c180110815c575914f972764f0155ad160c425956cb27620efe50b4030fc60811836ddac3335c319ac5a96236c80cef9901159ad91924b6f16d720038c17ced60452f464baae246c40354472adccc88c46ad314cd78a61c6a5da890171a221280c8683 (by decide +kernel)) (s 90 (s 119 (k 6 7 12 0xb5553025b71ab8a5b8e5aad35a2d55c065ebe2db9c393866824d7291b832c1f140d7c0668bce7892144a582a7f5bc9948fc625c6718dc8ac0982b958de3d4b709b7c7b5faed7f273e838d9e2d0b32371e278f6b4fbb832fc603 (by decide +kernel)) (k 6 8 14 0xd344bc26de0c5439c902afb2e7892af978cb3c287eb47922490cabbc8372cf091ea9f08716a5c93c52389f27c513c994335922490d88ab8c8951324ab52d26bd0698d1e24009992588c94f6af8993965b62924e1953352a426e4c2b955532161b04b93ce7c941978c1010c71e3e40962cab6512a25da55a96358a432ece99ea3379b931cb45a681716ecfd769a6c8c0533471bd90cd52a1238e016134db4c5c896632ad82f0ecbb305222f3cb09d3119a263178689876789901113c9cb69a7c45ab19a60a9d339278d006f0cf591e203352004cf6930b254ccb5ca130ae2b553027c9f1f219ac59560b10774dbe5f8c18e70a1b268f95b14c91662582c455a9623 (by decide +kernel))) (k 6 7 11 0x4468940e3524f11ac222acc2bc629c5001a35552951ac9692a8c16c943852d1982e155c297a39ca90d4e54b46e5c7394c938d40eba0cb6b60eba0470c69c3a23bf0044ec340259ac173213c0bf0f4b0c2bdcc5faae14f927aa6a02298a991d62368e0159857a95652a97a394d14d79ac58a61c41b97e3 (by decide +kernel))))) (s 109 (s 113 (k 6 7 10 0x8bd36d3a23671a6958244216478aa87a702af4218b06899a0860459d68c80a14d0af14e86d124f0b23aba1a45631a6272c830b6c8d86ad3167582c54dc29110089d06c434f0703 (by decide +kernel)) (k 6 8 13 0x6e488b360eb5573e8428128b1c732cd0848841c2a968592d8ee6b548721cd0b25a4decac60f94381481c258ec47592d850b1c877c1c38106b72281ce062ac475b57b935a85f2c2b4e699214dc40c54eb7a655ae5452a2d92db264214b8e7aa14842914eb30a15c1726a33ac469e6c86a499973952dbd5429aa850475932c69c0df267a9e234ca0685c28a65c2b16ab46f3259496999ab252f0769c08744bd68aa3069b9d1142be0804645f570a494ae14b21dd2b111cc76b01002d2344ac8b851129ea723af166818c495e0dd7a86b88d1a08ca692c9d46c47596d264a46b931e9e2953448d0824a0d89ab0e733698ea34c298b0703043be01087e572c9688a1f2f56859b3 (by decide +kernel))) (s 113 (s 88 (k 6 8 12 0x225eac906240699c4e0dc78a0d92d3060e276bc4d96eab5c69c66352e95c1280c2f1c8e5c6670035a3d971a561ccb3d54a87a572e97ab8a05385000b520dd5eb040584114e331ee6c07381d2870c39fc0941267b2c140763052cd96036b22f72e5c1c12c33e530e2c76930ca941ce47b91ae05b94a225a7094a227b594d0ae5d19100c865b5b235cd92311a428b02d76cc2d8144e46c4a58223688c6d603c68ad441de58855c3686d22e0101a61b48351f38552ec623 (by decide +kernel)) (s 90 (k 6 8 14 0x65308093ca15849198e510836a64a14ac903180d65919d6e5b6d0c8568112206bc9dc75206a7c211af636e7b92a20d3ac432f2b5372e5e19570a78f1cab873d482818846ead5c96f0ca98d32ad923941b244325a9d80ae95883be0e19a412c7a01034dd9d17490582c014cd26cc9692da664a8256857eada9f0722a70983e64b87301c100a54e100288eada9e347bb3e1cb0ae0c61c11631a603 (by decide +kernel)) (k 6 9 13 0x42d3e51e550b48bb30e6c8b0e4c10a26f650583758dc0695614ca9a6442643854fd76980d325a60969298e99fa4a874c54af52a481ec634d2b2dadb44bab71b7da8963b454dcb94b0e184ab8d089d8ceb22f1374342bc94384088a98e64ec18939c24070b86284060b100648071b532daa4e36b95f4a96c341a834038dcb666596bdb32192b4c55e9c5d654d26ed06d2bd87606994d70e46ccebec95068e05384250acab8ad44990ab1c80c69917d925b054c39fa688b69574adccf2e352f8783150bc96896d904d8f85ab0c69c28369b28346963318282c1712e956a8f1a6c322fd58582ae834e9f2d360a91e7454c4b85d441d116d76b4a9876380d3c1d64f6b50704b25b80ea8b11ae0894765c875ea48940532a6e5f2a865139814b658581a78322c07e3 (by decide +kernel)))) (s 69 (s 88 (k 6 8 11 0x25be746878c044468384a003c01ad1aec7891a52c73e24ba51ac26c7e21489294b82c49f67d44ea7ab3c7889e1265d8c330d0f1cc88d078a0b192d35b232e940b88d4b82cd6141f825a40c899c24732b1bd31660af5dd60ba6e098c99e094b15aa42039c8c96bd08986514420f17c4106446a5bd60aa7c97dca564aa7c033a0c3345d4f11b566cd334a40c6e7ae4418a1828a430af898d07abb7a64468902e6c1a31a968a15c12036b04818ef6f30895899819968bc30b8908ec6b910ade152fc7a3 (by decide +kernel)) (s 90 (k 6 8 13 0x1c6ae5cf2a6b92003755cd8e4b55a9459f0a505893d4bac504fd9f125ccb3a2a76b880e0b1662344e6a08051dd1d6292a00923180da205217480072414c1316b75c168b5b3624989f0a0a2d122085d504003ac98da92c6982079c808ad568d68c972a5105739339176b4ab89510011997d5baf542a516d41ed6ab7475c2910a649b6b500d066307894f02040827b710600466cc7229918086d64829c53451a66ec82cb36073b5866c00ceba573da855ca6f80194df125b67af90f4e5f884b31d67c182aff34a8258292e37f1d801997a3 (by decide +kernel)) (k 6 8 11 0xa68e5eb9b3a82b35ba508b0d2b478989c2e67b0dcd59a3d9b07f56a46bb48712b4cf512dea1af73d495af38e62a014e1c7cb5e6cead67a9d4bd3362e7ab0ac96a0cd6a8150075e8ca6ba8d7a2c1e065a7ea12dd60f36756892e6bf1d2c1e89b3d0e7bad8284068ec6e076d92ab831906c9908fab99b334cb3a0e1885ba3a8c0968dab0cc0d389af4857263d1c260d982f5615f8d069b01746e7da5b698d4b01a63ab4ac8b (by decide +kernel)))) (s 65 (s 125 (k 6 8 15 0x8354384bd54c68d543897ea5cfd1888e7393aed960278e66a04a004971a40e5f8c16283e152b5632b5c19f8418d305886f4a9c88d5a60b14d6830e6c91bd2b41d6299200342900497125a0d1d198c13123639eaa0dd4062381c227dd0142889201e3049570a94e364a5e214b253a0920d5227b835a3423c64b0b8667e238a592e120fe107b592a96814a0c09a263203ce2340c34488d52dc2b0e9cbc1aad35a35e84adbd5283d23b66b70a5e0de6baad79a2779a95bc4e352d524a838198c133f84ee199ad4f454188d0b (by decide +kernel)) (k 6 8 15 0x4e4b360a98d272379651bba68b8d6c4c96d12486f12d1518e350a03a64b1aec6396621f8c959f06ab620699158054fc715893854608de317d4a1402a61942860634fab35b1dc96c0d3066b5c10b3e2e04b72ea42c72e970f4c4df2244b63126993054e07a305d023446e8dcb751ae747ca08af6a1ccc193872fc6390cb303363868dfd62bf51ac958b8157058e3130e09cd2b1278a5b7c7eacccabccbcdb1c3d1e0d72e7c7068a9e2ca68d7a2df3d5a04bd50eeea2069957038ce2dd7631c6c61cc919e380ca2b1ce1cc0d69424f1dbd1365832ae14cb32e28e4a3598fab6c8e707991a31e8f1235aa412b8657e385f462342d4b (by decide +kernel))) (s 117 (s 61 (k 6 8 15 0xa90dbc0cbaa8f29bc139f8d06890abaa952f106cf13349c70623909b725d1b33dae530a51b361de7458c724a55d998b7151083ce4c2afa81b1a3e1e0e92aa2cd5747e9a236639c38b72a3c9011a3e1fa4eb988786c12b2533fa587e322f1334420fd53670f56d987ab12d96954116812a1a2ed4da0cf0d69a25038d268b7e0432a7eaeab5e6839c29106507b5ea88cab81a4de163d7c7ebe72ad56b6da2ed5eb0522ef5e3054a110ed7833670b47f8bcbd60e07a36705924cf88d6d665d582c26cd1227e1e8d0b (by decide +kernel)) (k 6 7 11 0xb92aee7f9ed289f0630ca541779ea32c8b1499ca69976a6df54ab0e76b05c0d328b1c2a62dc163805f6b87564ae3539d289779665166cdb3c073c1398e44bd196593c3da601c2af079343be670f990e72b5cac010cb1670dad308863d522fe970f587305c896813dac19b355be288ced9c1dae032fab07a886029a4249f2997510a2f94cbabc7e97041eb82d0b (by decide +kernel))) (k 6 7 10 0x22d1ce6f8ec1aaac061e30cd8c498ad0ecc1e2a54fc7092afe775a47a16e981d8c598e5c1d2367c1c701202ce3912d0b71a62ea1205f01523c07e3d19ad1c803af0e6b66bc66b50b04586bc0f2b4dae4222cdc9d2506c921053620d6734581411c0fab (by decide +kernel)))))))) (s 99 (k 6 8 15 0x4a4b83450be5bbd400f1d26abcee2840ed6169533bc530385ba169e8c88b456cb086311b3c1a2dd529b342c554ed98cb0c4bdd60ac0d991eb92522e06d9838a8a893bad526cf074b07a5c06cd0b1a6a5d28573a3cb8c12f5c58073e0e8a046c120a22d11120173e0ef5a172b4ae5a207bd38d4b0629a2812af445826d4d980c18381e90b2674ab509818a5171a960d14d8010b1a7e5ee456c91b319be9a4896d9d1a96d962366eaede1742012d79c0d1f3e1d06cd72c0d8b5c9e7200dbf8d522b40796885fa0d9b8c95dbaa64e6009c28825d1ed749bbcd8c352f06292639fc50f2ccc012fe599d1a96190510a582b8e81b342dab (by decide +kernel)) (s 88 (k 6 7 11 0x95382292f514cd4d9e911c29a8166c92d940bae46b3629735c208363068605d2641908019a4d9ab37cb8259bec6eb6194a65259a6c66b24647c8adcb05ea1b8e7cf8ac99be648cf0e2e4998970c321572247a5a74a04e2b52e06b985b2345014a67c901715c2d71aa64e2445cc81665d8e940f006c41e660f0c52c8b (by decide +kernel)) (k 6 8 13 0x5ba33215e324d7850d70a15a0d98a8e64033c46b05a14acdc00e26f30f9673bc96ad62be48e8c1687372c5361c2f725366a26b8e66b4169d66b513ac2b5cc9050df2b4968970c6592cd9b8d3532217a291ce4cbb0d4735f8c12075e12015c2d72c95c806ab8a60444d93be648cb01857e322c15f30c8e7d94ef4cfd21582c702b6816c725b8d301c9520654c26625be64b1cbf40704b5db14a5af33dadc8bf1866f405af5f1a0a50cf720970658cdb915953c5ebc30948f1580d18bccf20f952c386af952e94038d1929960b62a984326625ae5aa2f048d7a172b96a79344a2ac35795c96e5ce404e4c67b5b8eb7730cf33159535db14473201a4d36496e5ae694cbc74a64414bb1241591703 (by decide +kernel)))))))))))))))

end AP216Cell104H3

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H4_R9.H3 :=
  AP216Cell104H3.closed_to_case AP216Cell104H3.closed_root
