import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H4_R9
import Mathlib

-- Credit: @para1lel
/-!
# 3 specified red cells in a 216-cell (3,15)-colouring

The propagation lemmas and prefix decoder below are adapted from
`Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H2`.
Source: https://github.com/lefttosolve2/open-math-agents/pull/230059

We start with 87, 104, 129 red.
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
This certificate has 64,241 leaves before the last probing pass (at most
6 adaptive splits per leaf). The kernel replays blocks of at most 280 lanes.
The colours given by `initR` and `initB` are the only hypotheses of this
search in addition to the absence of monochromatic progressions.
-/

namespace AP216Cell104H4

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



def initR : Nat := 0x200000100008000000000000000000000
def initB : Nat := 0x0

def palCh0 : Nat := 0x2bada82f2ca4305b6134a7a66d32a53839a09f319ea299673e334536a173403b8b379d6b695d6f509687657f633fa39c985f423a3c5c7b7589779359713595858d917d83845e4d435351664c4b496044547a8c94928f523d889747869041629b7064724e584a787c56806e5a488e768a746a827e
def palNc0 : Nat := 0xa92f2b34a7a63261a2a05ba59e3938313e9f963640993b3342986d679c9d3c8b37a150453a893fa35c927f448791958c949384635e35695d5f6b528d904c6643867a59734b6f884a4d497b757751837154605365974e9b7d473d8f858a4862648e4178707258566e7c805a6a74767e82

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
    OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H4_R9.H4 := by
  intro c _ _ h104 _ _ _ _ _ _ h129 h87 noRed noBlue
  apply hclosed c (not_goal216 noRed noBlue)
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 87 ∨ i.val = 104 ∨ i.val = 129 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with rfl | rfl | rfl
    · exact h87
    · exact h104
    · exact h129
  · intro x _ h
    simp [initB, AtBit, Bit] at h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 85 (s 99 (s 131 (k 6 8 16 0x18a6547908a3d933582a9ea0c60a54c20605b2b25815321a62a990d3055f1309acc65b2e6fa489615962d0b2e1d16a9a5618568ed593659e5f2b5c114b0a31a0d5214692bc26a9e0c50c381ba418a100518dc6e9a00b7cf8832845384d0e38a6a9daaaa932a62962666b58d788dfe42cc54fa16483ddb64a7a0f2f185e2a7d95074f8c2d460c3e70356f2af76a5126952ac27084654d6b61acd46786015e0e922585085097cba542c26c938e07098e0120df1e2ed73e68ae314a9197861623c1c9309a734c33349b548629a50182769927c339a1992e86298d499cd8668c153c78765e28149f401929e6e3ccc053f59a79bac849530735258cd406312e199bb5e871239ccd0a20d62737cf978ee6b0de69504b3531e1643 (by decide +kernel)) (s 116 (k 6 8 16 0xe513d0f49067ea04e04f518387f2b851a9321ae10f3b5490bc3518a70bf5e3b80676583ca80cbf5029a67975b946782de3cd71783706a9332e39e58b5af06f36c9d6e036313ca419a796e5e65a002c6b34f1f0e3378e83348df999a418174582823bd2d2a4e7eb7782437816e352e537dc6fa24390d1a1185faf1c08520465d13a5c6a58a4cfa27164a4c251d0e161699291c919e64170b52273b505cae13134c94fb24be686b34d17830534d16837c8de64e403c5b271f0c2bc512e5125268953f8f8a05a37df084b9a6835898541eb8f0919bcced8a7e127304ef79a6053c0b19a336f9e13ade3df106258d7090a72f052c49c709be0939643 (by decide +kernel)) (s 117 (k 6 7 11 0x7666878f347bdd5302be6796998258935c341bcda60105649c372de9ae45297cab170bda9e64ab41b648ae829cb7dac42a51a57bd301a9588e89c6d13a072879446d4e968b89cf3640493698c4d06e575825a83b6152b11c285f2472f86aae4a922118f35ae769e442939bf142804a663985405433baed589549270ccb (by decide +kernel)) (s 119 (s 133 (k 6 7 12 0x5e5121a41c224d32a09507ea805943cb31a244300c5c269bc2729dedb2e06813d66997ae13519c0d02424a9a73dc8b74a30d3255c4b92e54685b84d6ee1345982df321a2d7a608a20cd54a4a87966a0384856658aa776e3009a4712dcb (by decide +kernel)) (k 6 8 14 0xf2ac002acde98f5c559bd90930a66a7dc8301487713c8f0341af47c0a0d6f5c560e291215b2c6b94a531268345954b8b715b51ae02961595d244a7696d022a6a5855041a3402b8a473400b52c466582814f2141121c70ae125c1866830caed587176a036552f0912c8654fd287004a24ca24c4c08432aef681057880153b2e4b4c8d5a95253f48b06f4ca2d1ad2883f2c182993171499253a380d5235e9a1ab341b6bc33da348b4a929f8fd2c3a4f9d0190964362d16957a41526c314a9745bc7c2c2b75bec3dac4cd66b8d156430c8acd30cf01ad2965eb364e54242b64e530f32a40a426131c3e002a62590dcb (by decide +kernel))) (s 118 (k 6 8 14 0x2132a5d66e4b933e17212719105b40030cb459bc365d2800611624e1385acd2bada1c0619f499a74a0c1ae93031cb96f4eeb8482a5da805c8330a7c370b8ca2dd60115865d2c937a67b5c11f8b842335c241be5cb2a719a2e390065890b6830170bd677595719100aaa14d66f072de9aa50ee4228986489522392c798a5ef0acc8970a61992c32f574e5c0d04b052775c3f6acdaa72481a042af0bd66eb576a738c9d325c3cabc533e82562342d53045629f858b84145200d1ef0c53c17cb0b8e6dced7d31dcf8a5aae178adc0a78b41b8a4dc78ed7d234a480a5c260617c3b51616d5ca9352d12a7b94334053618ad56156d749b814b853c75b508cb15a835dba2139cd521cc8b51a54e312d8b (by decide +kernel)) (s 112 (k 6 7 12 0xd327a2856b30599a6524f8f41acd6140474a0c448560a83e1a83cb70936ca83011a57c70cd670829c25852a902bd660be4e10609e54bc8b34b0c4775e6555c20e1377eb3c552613d2138454d170aeb11956c342824aaf922f2c4293548dea9119ed81097a1afcb52c14052a9047e4e286f9a4a0df20cdd2a5c2459b0d8b (by decide +kernel)) (k 6 8 14 0x51af9f183e23bd0d821b37a41b2c90802e8680c97281581501600f22249a162b50820af54a14934cd4df252c18a186e304061ea916614a3410a49354b8e06a981a2946724db3e92ae86a3322cd540b1f6c1d2985b0f3365e9c2c2b41e8f86b3755421d2869d7420520d9549290adcb2a6aa01cb16c90b82856f48361b8417eb3e1ae4ca37b920d2bc542f8a15bd21d9759a33e18654565960614c15122e142b61acd5494d86a54c6b41dd7290580c199b2b2c0c69060a44c2136415b96c91a6045258f3c5bafc853c5a0c24b555014e5a4d0aa561eb342f8b (by decide +kernel)))))))) (s 131 (s 103 (s 88 (k 6 6 12 0x126bd0843c171b65ea94ab88f4b74a2b8f16e6e16a047838534b8b9be311a2b0e0b0db4a54e9606e54f41f0f8b15b81e840ad10f50360a5f08aba241c014e998adc0238763 (by decide +kernel)) (s 74 (k 6 7 11 0x958581e2d8d0bba7462e821d83a6cb03412d8c83d60b8be5ba5478d16064b6325e210f07eba257cb25f2b18a5f2e1f9be76ba071d4fc887acc3698d0a58fced90e78605483654aeb5e9f1e0e12f4a7dcdea64334d47ea87b76b90ca9c623156e30b1aa35cad82ae8cc2b (by decide +kernel)) (k 6 8 15 0x459541e0d6015f972eb7c0f4144345c39b38fd06aa30fe5c0dc5c3d3762fd7876349a15dd235804b5103f580230ca8c3e2c1619e2e19aaf90b14bbe6cef981aa88c29c2a042288c67e4f9110702c4bc1af41422cb2a6b5ba749d28a23c192c17a1868570e2d53f4ec43faa8c2a19b0d83c4d16729e5c0204b51851530e68ae04265028650af8b7dbc58b95b65e840578ec66badc26bd674c57ee230a21be456bd08be7ca27be440532a70881513d48142a6f4c56bb381b530515f2c1483b7f55277cb1fabb784e32f9cc0a7039da934a8a4f57410c1c5c316709e2410ad23e810e38669dcf8d9beedf144d8b52db36710e2fba4d3a6b04293d5d021c60e1a8f977395e052f675cb514b90e130ae4e0b0ae4b (by decide +kernel)))) (s 115 (s 113 (k 6 8 13 0x232336f984a42e78e128e172f59a42173f5067c3248b7800b5df580a2ccb9f0d519e68b8560ab421c7387e8809eabf441b9fa8373c9b106d98190e1b14faf86c4c924905c1ad68b4f9866a6db1680cf2b5da7c21a73e1b7dd490eb921c05c8d457c05cfd4aba8d86194e697acc9691a8c4c336bdd66195e6b1460e07aeb02b49ad71902f848b25ea5405073555e03329ac232a206b5bd3acaae93ba699d62de1950bc6a659518596419a4df52a725a4d424d0138a7e3 (by decide +kernel)) (s 118 (k 6 7 9 0xacaf3547b928337a67b6d883628b4cd5c8f99cdc4af3f1cd68346f126ed625b339a0c3e789c21e033c6f598d62f54c5accf1c2b2f566bb5019d4cd4ced4d506695eb3256af34b4b561e120d6163a9b2d84ac2b (by decide +kernel)) (s 98 (k 6 7 12 0x49949d125b9c73058a63f5a092859f3f5cadc233bdae4c1ad49a66783568b7d518875faa045a7cf172b7054d39924720cc2c1b8f196d4c9d594a6b864814b2a70b5c964743ccb6a87ac2df2a2d880ea86c304f514a97c74b83a163 (by decide +kernel)) (k 6 8 14 0x565b395033ca0d69b95a1cd42763952ef83d50759fa515ceb2a107d31345cac9616266cca6b914d36687e1a4cc0a3b2cf9be70557f5aee2cf5caca9fa93268abf0626792ae8a5c62737933052a82e6b352699550af942c14e0c19faa8d5498aa84e68b9966b25c36fc3d66ccf575bb9265080b66b1e7658d6aa0a5cd45654551d6e50d68cc268df59aa69cf53d443b66070a8b67a98077cd701ac15b88147d6c4df26c24b13ac8d763a196dc2c492a9cb925e1509af5355b52f4db2f529d67357cf86d975b35bd0f3d540937cea349a5cd26c0f53433ad561165578a2179a1e69972d76f8c6e4b35ee7c133c0a3f5420de818bae7195cfd4599732a6c3 (by decide +kernel))))) (s 118 (s 101 (k 6 7 14 0x25841686c4d26c02aacd0f894b5299d3c4e2d53c5837d8d54a72592d812c2c1686c90678335a1b5c092b889425b54a6c4e6b848ed12f95c3b31da079299293861cd2ad4b0620df0c47e22d2af0b41aa7a930a86233535d2605d86a4d12da9eabcd12f0b066b3 (by decide +kernel)) (k 6 8 14 0xad7a1149f5e038586444574a1d0ab9511389f2af0788b6dbf8a19cd8aec47a71902ec9f0d4f08784a5543e23d64ab493f0a12fc6a63c7dbe286542345b04f1193e615b264f026150c1d162b568b93a656e1f29df4030f9e2f8f106504af18e582230dae81c78d66836c5a5cb586369d654b86813f1865c6f902e61062b569e28714d923b75be011b4d76a0d76d0fd75815e362705929f129f2e47dfc0f3c685ac1749721e714d28eb6e855c89c4c26a1dca09281378981305e5da40f1d2b50d4c724e47ce964b7698f496cc26a536264bfcbaf734fbdb1e9a552b50c453b9be7a592316cd89a2dd27ace6b (by decide +kernel))) (s 124 (k 6 7 12 0x1570050f1150be063fad0d8b55f2c42b95307cd14d5440d864ced65340f9fa882afd498c3d2c15c888e62b5e6dd3f1a0d2230c5be3d66b92ee993ae6a4cf040d00532b6dd678d46837c08d6b8541d75540a109e00a69be04714e0b (by decide +kernel)) (s 112 (k 6 9 20 0xb214acb1735a9a2c1c3c59cb0319b445cf5300944655a9365a934530189d17348b5698b19a54e26436698b89f48b85e355bc4f2d869841a2da3f88fcc186c3e7e932d55ad86a0d12834be5b145f12a9b2da2a5e26c455a965964f0d527cf04cf1d6e37cd6eb78f45d97bb40b90dd262e2496cb4994413789e17a9662904d2a53d8b5ad26a903361a2d1e0c736dac5348cc17ebc8427354ad324a9f9b6db2d28e986017144d744c4fc6aa806bcb5384236daa30630c86932c743a52a748d58f135b29f704e300f1bd8585af950885e3a2c2baca08af5950216b0639b650f03e84313e3d6714185c5bc6b34fd62139b64f9c35409d6b12c56c573e564b8a179ac1bd6b61c2db2ca3c97706013d483309016718bc51853130caf30f920686590a0338a7d95e28a4af2068b0189e52d65b50610552a8f59f8e0b (by decide +kernel)) (s 106 (k 6 8 16 0xb561b91a05876365749b14f3e7a33cf80bc946b45dae84f3d28f28253619a95709ac452c29986b144a1aeb3b2f15e86a867ce6be52da043093636bd4d313507cf52a38f54e06956a5b278f659a5eba1157c7d3d64aa95ac4644d26bd0862e74c99ae870348b8116609d2d0fa3e649f185745aa4f989c20479a96d945b358861ba6c22d2af35fa44743d2ee69d7ba6b0a689ec1b2dbb136c85357a114e96a56b2968d02b0e29d2d0e3e54a8055b362795a2dcbcd9b950c345319f37ce5ef9b1c6d7a45d6614638da74d630de6955086e141cbd6a95e6235ae0b (by decide +kernel)) (k 6 8 14 0xab4c227c05e449ad333b7ead9e5fc0256bb18541669a0c783f73e76532e84d7835958935d16d3680518d94ab937c5534047a58668b8265cf55d24a37d8d8b0c8d22687e93e68c1440edcacc64cdb2f40b42c6eb4c7e9659db43f188f4b6cbd2a4470342ba1a98037a8b0847acaf56032c0749b146337a68469a8ac32aa02394d08eef5da7183c0afc745b2da8530f19cd63a2da1a53d485791f39ac0b6da0a16d342a0be8cb217885491189e37ce5745da8534d0acacc7a945a15c06502ecb40d8d36840d89f8d94281a1b174a735f13 (by decide +kernel)))))))) (s 115 (s 103 (k 6 7 12 0x14abc61aa543438e4320372f4a194b961932f468710ba242824cce1518ce3215953b4b6429061936397c36a6935ebcad09b65f05ad86e10971f6aca89da853653621e55c056197a1128e66bd086e5cad45c6e4454e88cce125c161952500bf500805355a1eaa3d2c5540a80f0c02b72d0b (by decide +kernel)) (s 113 (s 91 (k 6 8 15 0x8ac7126e18d5dac1009775ced35bee6b4b64d4373fa7658e4b6a8ec9e78cb81a158677c44bba8be29330c258e48b3680c668cb169a335e137331a5c96f848b0cd8675ea540566619d7215c84fbe68bb950778d65972c3385b5b73c27e36e8f68d5dfb4dceb999be744e9224ec3560a4f06a0df08c5a6c0eb654059519b366769860de004f454997761a1582b920fd46fc549b8c2ed22564660b3c45ba0367c3 (by decide +kernel)) (k 6 8 15 0x2bd02d1bf722ce0033c5ab41c0027c3017405699a00cc9519d5c38ca45a8d698ac00531b0331b35c583493606b582d49a749cd698330a6b34d3c3149d6f98552e8982dd5b97904e637acde02cc19c2458e0b99ae373a5198e722cc57a160d66b071a2e7b97adc89707da5e7397ae0b77ad7b9310c3ad4683450698166d92cdf2398d66a85e06835c709706b035e78e2c4c16078c14589cc1996554e98df04d11153852cf9b2033349a8a972a69ce122c1ac1b0370c351c973b64fc1be319a37be459ccd3a6e643254e26786596e60ccd78ecb3475b29dea4cb982c25699e4eba1269b9c0c56b28d654d6392cb0f288b55426297ac0689f7c7a36683dc9de99d0e0d874cb335b2983bc8b5192a72121cc8fa0545863710aa30adcb (by decide +kernel))) (s 133 (s 119 (k 6 7 12 0x99439aa81618c978422589331aa745360b30cae4c28e69e26c538d675ea452dc601dc2b32ce6bd7d5a7b589acd126162e9953d4d0e1c968a73112cf2605ba00a20c5c39c96e6c9c99451eb365b01901ae438438ae290bcd48734f55599b1cb (by decide +kernel)) (k 6 9 17 0x1098ca33f52a16b983aeb2a34b5cf7733d94c5d35ce105289a70e95176a870a8c80c86d8d6681c735b4391ce810f569b3b0b4ca6d1f6bc75e31329a8b6169f73fafd4d9d41cb17152a6e5c2d2145b0ceb7a663712025dad8e3344c30543eb1c8d99dc93624b86c50ed2e40cd16d801d6d92a0c3c57a1a36031c8c7c3aceae5e0dd99896ab051ae50f45dd695ca5cf8666b96f4eb397a64020c326332eb2bcd2e53acf14145eb397a0453199759849928f4bd50628d6775e200325c2da6308028fa9e217a89a6096222f731ac26a9f3b870c22dd4f7301b9740eb46769dce9682126395360b70a4ca0c545459a00aa2649405921b738e6b9fbc5b971320340258ad4cb951412e919566f4e968904de125f73f1a64ce81cb140e4f4d3234e4759246bbbdd34b467a92081c8268b30a618f3 (by decide +kernel))) (s 128 (k 6 8 13 0x195e7ab50abdd28c16d6c6f4435c4051864322cc544f2e7a91628d699d61375601d685342b61799e5556b1e614db2744534e515342d725df8669ca43d334501e99d699422a9d31e76b4583535c978a2507c50a090d6334599aa93172c9add72ccb99a9b2ebaf32c9657935aa8d157a08986775a8d3235a1482b41dad9d004d94d714f426997ac79faa104dcbcc6d06276575a8f4b148f212e0b109ea5012e84055c59a2d1628f19eac020f5ea7527cf291687721cd6735e94056e5cedc20a249b39cb90cac9988596d92849b30be1a2c37c2a5acc7ae852cf46b921251b33ae132dcbb854270b5175ee70f150e72535eb3 (by decide +kernel)) (s 118 (k 6 8 13 0x211c9de64b4cc76da1f5197a81ae4726269d140bade998d8ef8be60625dad8ca6c0e1b1cf86896b9b1dd7598e588759f5d65c9ef0a665031f0d2b94d1745a24e12f793028cb84b17f38ad12f598ad264642b2a62b632f5da857db58bd96b3e1866c050d4c680d4698bd96b3bada9c26ceb5e66f80a63b42f7a72d32e44b031a41aa9d792df3c7318f38c9e44861999e4c5d6891252db272cc3d78eaf872c2ba5be378e757474ff3d430279ed8e7612bd6685f0d0ee0aaa1ce39be6531cc1786a65cb0e6c4f860a89cad69ac1db25d8ff2b9318c731ae36eb78e628bd36261cc4ba494d0a419d2ac976b759f8f15a0b75cdd35c8d7890e1578da1dd89b969ce6b (by decide +kernel)) (s 98 (k 6 8 15 0x26a1565bba2832c775cd22c5d86a9553e1a27c1a708de6892d9d5508cfa9d65e94254d39a19a35b8cad92a703e8849f7f142c6e1699d739c6e654a87d2dd63c3a858e744c26d9312122c6665b6154b7a8506754f532a2cc39f0e36ad511a9c799b75cd265c2379a3ad3998d168a6c1d79944c0df0c0670ec257aba484e102589d95d68b886e0cb1c3466837c70451a62f6575b534c877062846f1cd1be3700b639e06bb08582de09cf160174586264b65cd7acd1375ed5e8b6dd735b5e2bd68167236d619a4d4e296294bd1934d4f0f58d659ba6a51683953e20d1a0c9da83caeb2f54446e0b6abd6439f0d3803d564a1007e3adbe052ecd438dcb (by decide +kernel)) (s 88 (k 6 7 11 0x1572dc1a8198da5ab4cb23597331b4b72acb87348319a77a8e1d26ef77aab773ae6814049eab448331c3627a965b038506759019e4c564ebd21ae468d20d9682b83ad468cf141c31bae151bbd0eb46d27435cd69cf3285343372f5a1d6293a42c13525ce6886906591e2169763 (by decide +kernel)) (k 6 9 16 0x2ab82ae9980e0b9c305be2c1e5465c42db22dcce4a80d9d8a2a4a0ca818f391a43676b968329a3c91b7c72ec749a4bd593a49871be5cb06799e1b197075a3385bbf5bb53c6efc0096a616b342d473914cd2119609cca336cfd181e6853574cf287ea8f3a2eb2b450e352cf9a8dca53bd22933c10b459694e28cad596930c4e6b05b996a60b416b139ac128caa2174bd92e7c3d6613416e1deb87eaa7d3d018bad46a177a1e6d97a42ff28b64b9ad4bd4c013ec566ebd536e5ce1a6019f0c5327a03029d66d4c53740dd419d7215c58f40dcb8a0ebd6233acd8318b412d43662ccd7c3525982dcac79a28977ce568a63a5a946df59a17693ab48f384b982d3bd4735b33ccc678697a2b9528928bbf59b241bb970dc0a33ad19c664a96ea9787acda9e65e9152fd6685964d42b9d5d769122131e68a8bace6bb2c6b (by decide +kernel))))))))) (s 91 (s 119 (s 133 (k 6 7 13 0x18b48e296e58027aa6cc2cc69100ac00d724795bc21899404009e73d5f221a4d732b6c809c0c9e980c54c625a261c9890060cb2da00c533c4e534e66345b82f9d067b4d8acf015bad3dac4c861cc5432c5f56e99578e1365e5a2178b0b86ce4b2dadcb20ca91b8e4cc681391aa4e1c258b85d65331a796060001293a66a3 (by decide +kernel)) (s 93 (k 6 6 12 0x6a6c61c1a52e795d8d05e1992b331b29fa612f9f0a6430b6e16d3a4e1f0cf196d7a1232c87036f85dd0a58b2fabe4dcef85c2ada68b746c53ba78df224a42e19603 (by decide +kernel)) (s 113 (k 6 7 9 0x6432232e229702b060ed7566bb4769a9561cda64331b7c13ec2e44373802d8f6980c72eb5a87cf2817073901a0cf6b172bc15e9d7f4f6b1356233d1a399a714c534cce350a6a3293d5f48d914c070364bba7e3 (by decide +kernel)) (k 6 8 17 0x6a70e0159a9c3a65417006c4f5387562cd448976b528c45678c080655c3940a80e78cf38149b0c73e314bf57c453ba7b35db34cbd76e2d9a63582cd1a9c646bcfde2250453b9ad4e681cc1669e36268b7f9197afdb8486f7c12c09854d0e373da6889e04c0f6a0d10c5bcfc989996f9c28c8d0968344ab30511e32ac874b2b4e9d88a9381a4a6cf0bf66394a427c7092cda39467a0d267901e0d9b13f4b2486894003e513a8f1ab0ab0add215630faa1595dcd5673b44ac2a76980f54b969122ee23d4094655a2b0f72a751ac4018d68a9e1815f8c326af4a9b2694f6a769813de86b41ce4131a25d89a6a97ae9435c6d6a1af0ee990ecb (by decide +kernel))))) (s 113 (s 127 (k 6 7 13 0x42f8ba2a149106f01adcc1438e08bc61643b1acca66e7862ccb20b9911a57191084cb9828c2212a130ae144f6e7866530b688253666300b3171f0d46037c1b1461eb95e6d74a02662c66a8c2261e2c516356cb8a488a4c58b5a2a12188a238f4c526145e265ebe8dba66cfc603 (by decide +kernel)) (s 111 (k 6 7 11 0x1145985e734d2f8d06eb61467a9409582b949268b5e5719164d013174d68a88b2541092e67b7c08cb6e179d46e385520137bc314cd88b5b9ea54b98dc2fc609b192cd16fa9af46cba6694af8603 (by decide +kernel)) (s 143 (k 6 8 15 0xf5c3c8e154a832e0a8245c21dc8e034008d89b7364e005067b702de80074a2c6e0118b805cb1336b137be08e7b4d9353769a0c86992e5cdb61b10602768851b8d32a21441d3361162582b7e1d05cdf59a2d68006bb4008718ad361168cd14c855297350e34ca82e68cd46b43910c769a6e8c401d0d7185c93948dc3fa988e5752e30570438572118138c91c4117e3f5255a01a0a571913 (by decide +kernel)) (k 6 9 14 0x9db8ca2efc66115288f3900ca8c2718022e1b27c1161e02999e7cb8e48fb4e52fce14c41cac0db1883678d8982c93d5c6cacba3eb2489e0347478c59a6580edc16c718041a260b237b938e32c385d1973c46f72c439ea74615c2a970be125ce12e30b7efa9e389767c6dc617588cd65b9ed22d022d14a33018ed71e047008d07b5082af94b7cea6e3f1fab861a8e1a1be37caf06f01e252b2b24a84501917635af53f78896e19d4857d62306690bc4f632b8c865460f5319da518b25983c7fa493f1ce6491902f638cc9058c341e25a9d945ba30e609cad73aaf595c66481cf698e52ad883a5929601039e3218387d297395f39b059b0d41ca8562946306546133c6a371ced3a5dbf5aedda2d38cb89245015174ee6b9ec4f39ea42944d32ca33064fce256459d3 (by decide +kernel))))) (s 101 (k 6 8 13 0xf5ac98fc8d56fb1faa2df0418d338e851e3804655a9386b33b7cf10a4cc7895a00490660accec645ba5174699c1a641bd8d866aa7a4e109796c344a16d3149c059a3e3c95223c2f074a6aec749561683d1d2403cd01be5c3a6617639263910d5c76dd31dbe09669b1765aa6bb472f5d0b0124dd29791704d97dba01dac4e12ccf46dcd9a754c5324cf6dd110625645d2d22bace992bb70a0b0c6e1689dee35435065b4092c226e70a60e9482cf13847e616259566b25cd4ab352bccb54b8e86d64abf18248b56643 (by decide +kernel)) (s 111 (k 6 7 10 0x62c5ea98e235d972970c3a5ae18113a515c6ac9268cdd254091603581561e0b48f852ad46a4c068d308560959559775d2d45b155d6f61b2c2a29f36095d96e900a041b38f24e15f2034ce128f18149296eacb0418c32ad0b (by decide +kernel)) (k 6 9 16 0xd2e159ca449c5a93e122c2db2046c01d8c1c3f0f4925618590cab35761ab00252784cb87d3305382b6d9803502f86d4c334bc7519b16f2511879574b4de94f680a63d3258a704e96a85590d0b69b43488fcd86aa4d8a4d9998d52ec329a2a0daeca44f2e86b02238e14ef4be3604369a6384acd218ab861911d24249b53a662ac088e920f4dd3897352f8fa7cb7044fd3e7b861a3a04f4e3029a27b0da681c46df190cab3add2e1e689fe7b82ad53e7b77619a9d74e52a91c18df081c0965590eeb59ba901a95bfc6a5cab258252d4e70b1dcab21beda5acc5af5240ab61bed5a2aa5a6724d0b966934884a472ad94811212470af2a63010c2caba67ea6006d8e46b7219b5cc9c1110c1488c166f860a34cb21bd369ac08ace8b82231a3365c3ea4468cd4880731a248bc302195675933 (by decide +kernel)))))) (s 139 (s 101 (k 6 8 15 0x12552c9686f9f488d862b44493c5a02b6e843d30c56889263992e74e51192c97e561bd6858347923071c0ed648c08ad77bd0d566bb40030aff1b011e292d0e49735c49187e5e968f92810a3504220680b52e950292cd518ed567908e86636dbb9f03554078982a0d4b7c8840c3dca139569ee40bcb858645d2a921747bb9173b5490370b44896f59abd15765be6239276325410281ac1e8613aca2d2ab278b172a0e78b6018e4e069d2c0a8cb3154e130c5c76b07062a99509775f2c70c097f7c5125e030cb1da835daa5d780a05f8f94af4a718a63bf802614311eab0125cc0dee2048a98e44357316ac362639a511891564cf56a53d3966b98d16f80212f2cf6f82ad811643 (by decide +kernel)) (s 125 (k 6 7 11 0x8cb289ceb92b4b958f06d26319a5c8424da0146365b50a0108e07c4c565215e65e8296b94910805397997acadd361405170c76ad3468d255816d34b9aa5cf33e810c4745826126b0b27a6cacde4b65f075aa582d60989204eba1cb355557ae84557ac29b65e886856e5e6da48014d0c0a071b7ce644311c93 (by decide +kernel)) (s 95 (k 6 7 11 0x16654821dc8402246307cf84b820c6b5ba4418126ca936e9ebcb31997a21dac060233ae59dab65d362eb1165826096c79754cb25461e6508f48b813e13bdc0b60232af520c338822f4b (by decide +kernel)) (s 137 (k 6 7 11 0xd5212a40d255ec614d5596c6404619206326ee954bd0476932b4da88d0153068bf0e322299d8ed281c8410e49e67140e54ced4abbd713b95ad163920cc5130686f96616b96619a2064cb042a4ba1a40894ce13085deb11182e4628bc9057c3549054d516bbae8b (by decide +kernel)) (k 6 9 16 0x54cf091cef96603481de0356ba2e5554cf2198e5602741e7c2430503cc72cd5714a6c0a1b13440acb7498aa6c08b4b552e31d9611044fcb86841c872906c50e1619169675bd3d50bd06a72c11644a102d4461922a0208747da89e59ead1d8697ab5933c86ca8784ef21cb3cdb40efe566f6444b5d178a8b40ac50d102b2f56fb9d30f4bbac54b2b4c441ea4b24372c06c9719f211c2699202df22286097331e2d902c3d2f86958347cb086930c197cb47cb16bc503db32ce4b15263a4818966f4c183824392e2a27304cc550e6259be5c1829af5081e5cde7e40c11e9654c330041001a2080968a1442878e1b511913a3d965483d3420a987ae59b65ead4460916c34b3af187cf30b7c2473075cb3b5302a27f83ac113fc14d02d6ba2d1418c272a702f4bbacab (by decide +kernel)))))) (s 147 (s 101 (s 118 (k 6 8 15 0xcdb24a5b244a6e9fa626ac350aebc0222d73d35e92a04b4d0bc7f400e6830011777b1da0cb9aac26593ac91f82a9a8d9a4ad8527246663b65825e4dda3b34010732cd8299c205b9c73b9ba045d7923978ee6f8404545d993370f6a0736b41ab4f1c4224004c4b45bb42261a4d0223b581655c276928e53b6e6b73c2f67e296a5741d6438012bb9117758e4b3ea7e139625b825c778cf9d8293350a6b90e29e3912c0b81ae50615d786cb88062530549f2ae63bb00252e0743 (by decide +kernel)) (k 6 8 14 0x12bebc4416387cb5543f9e9378ba0b1fa6ce23c8d9030754c951681688003054be0d5855a8d13f92045a048aa4c068b529cdf4a8214a60a93c1824a05e5928121703a1aad819b000b9c8b201a957a094d06abe7d8c541830d20c1678361d28304f8b43cb874789cc9b339ae7e96b0600b19168d288f1566e17439401abd3b9e3a06c9668be7006c81f968a4b8598d0a79e07e9017def6e1683d1aa9b08853b4b59e4f8d4ef6f0f222c2e1385b403b1c93a5da620b354f98395e245b9f15458c75ad572b41aa8330900b3068adcf3889676a27d5ae6c406c20cac5845a67ef4cb903351ebe21324a188cf279da6b40a8a1a2f8e06ace0b (by decide +kernel))) (s 103 (k 6 7 11 0xc22b004744c12024c564b55fcf2c9643b10b0735609c224021c65058ca9b531505ae783e821258ab97c385c83255404f9b438e5a07a7190a20a25080b5a4d2a79c5539890e489868bc30cd1392e0b (by decide +kernel)) (s 113 (k 6 8 14 0x146912d78511a2d966df01c20d16a1d1690dc4227cb30cb85675b4181c22dcb3ca2e1cf3e2599084daed76b03566232506e1c0211d55bbad058a25992cb7062b372cf23921e2629aab1315966837a7ea4575ed6699e60619a2ee3d516383caf78185395112dc895559a2b8dcb6573c58bb5c66ae206811870341ad6aa79a55023c1ee58bd96539e2c34e540d06aac5e2839fe6798c873da6abe31cc041d02183b5fc2d4e6877371934e592ad5081ab335d05dc2904214e5d2d011a8718e4bbe2438e5d2b851d022ceb5584cd201a459e0d66892af8e599e442ab0d0699727eeb3589e0ab80ab43218242ebca909a70b972a2cc8bd4a80ad1b94798a6448ce94580b546d90afc6692261b8e4b (by decide +kernel)) (k 6 8 14 0x8c64410d520b479638c9d10c559489075acb30795061de43127ab3921c011ea9072d0be27494124e54c85c809d25c95982e43973c411c1b06c0afd2c3068675b2b372a55726274c02497c4ff3b415cf24272a45ae20068e51081ce5599d6aa47552e1de035639644e6b548add7f9a671b44935867280f37e846c6cb837153d69bb4fc711c54d121275904c00e79590e56c1170a44a33ac99acd0293e32f4ff30a83722a6c987cb85c9c60b934d4190da9c2e3c8fbba686551911197a643bad531954a0dc78a44a1e953e152844e820fcba5a238cbd709a87721144c863ced6969510a11ce4f25a04b40862394c2f821b9685cb3 (by decide +kernel))))) (s 155 (s 111 (k 6 8 15 0x42e0962ad1e017edfd51bae72c5f09a6270b77a2ac7023c154c113c0f81c228881b4059560e5f2c4199e084e35628d4144e3faab18b9a6267358a6bdbd66e98a69899f3accb101cd4a7734c90656e15954fd501a52805b82ad4b19b743c13cb37544c668f2e80bf5105ddc819c3b2dd377cd02c59cd13a03c9b042b1c3738e70a698a65609de8494ea9eac4d588cc147b235c0d40cd41816336e8e87963a18397ad21dd2210a5994d5140198354a10b20df064c71b0c164e520d1498843c88dc62931bc189b66c60384893f7857270bc3dad4830058a26ace0b (by decide +kernel)) (s 119 (s 127 (k 6 6 9 0x2a4cf6a4414dc8548bed7048bd0da6917037899d703599ca5591110cb49a936088b86a9824522c09a291f054cd8b (by decide +kernel)) (k 6 8 14 0x10d8a793a58f308b78883fcc53c1b2d96267d022705b93ef6982c89fcd92c20a29da4ca1a0c5b1305a0590ad81651bb1313d4c032227c4f2b1cd0ddb40eb92126ed53c1a19531694e181a0472c131037898a489997a95562e1dc73432266a05e18790e740c7133ada6893a9ef11295371698a03582559a81073626c590e0691166d8553021c98b9133ada6c115226039117828a68981ae5c13137a7bb5289980c4e4bd50215e276a5494d14f6982a52705534407086397a507b44743626c580f17235514475890d585edb1c2d4a51fc392e46b971d98c596588b22462ce7194562c06ab479acda21512d4166c663f66596284b1eccd56a7314b0b125c2628bdcb1ea3a67193214c97bb4eb49aa1bbee6cba8e18a897ebe46cb1b1604c8b (by decide +kernel))) (s 95 (k 6 8 12 0xd5310b0aa4a0a4633ca053ec6394a2b10681586676abc8ee0560460b65d98223b82059164362d57ca6690eefc509daf9e41ebc5b2aa5022303da4311cb301af9057a22c8619718a9dea35e980df3e02d614d46965e8acda2e5811643150a71b969901ae14bb10a15970c7ca95cd25781e5c99b435676a5c99a05917335948f3ac86a9a2e834eb7188d32a45c66eb98e3905621cf1b606f0c8b92e8b (by decide +kernel)) (s 127 (k 6 8 14 0x3903c4e61c8a6d17b02772bae66a2be56b85622c18f872906c11640281a1ea90226758345c1a2e034cba6608308902b2d34a8464369a45633ac99ccdc5a14ce52b3687334899d72cd1219a2b526055a917630c91391821c03af899ad833850f26cda1139789a62657345b831c0d0a7aa04a6396b5eaaa833b522708357837c07019a2d6b34d0227a623d4d1ee0c7a9b014e5d1382f14170e62050eb262033355e5c1982aed54f1383172a706083191608de7c0439a3401837ad038cccd4a699507144c085582c6d8eeb4c8b219abf735667c3176b910dee4e2051305bba29cf8533044b801382d8b (by decide +kernel)) (s 143 (k 6 8 16 0x1f9318715c4438ebff1b50e0c0d7a64362689870f02503afb325a537c8508a6e75ca27365d687e56017f288dc7a933a0652222816f411e0d6b85a68108f94c619ddb43cb41f4ca232075d2d08442d7759174590d4260a6ed9c7cab282810debc075be50b85438ab9775cb3cda7780dc388f76830487780d1190c548a9b8a9d6632660b931721ae445a2d238021a6c22de9c2278ef098452e08dc84b070e0a0c01135ad170436686c22e4b82e160f0a6a0423c19a80d4e68a0354b02cc6034020d71c160d2e1cc688e39c3b4704545fd446d603409896db70114e4460590d8b (by decide +kernel)) (k 6 8 12 0x7afae281c641d6e2875ac898a714175838c90d89c67526385a2c2075dd11745c0df57042eb01a44c3b801a433ac99f64d375a2d2390da1910eb9662a0b87cac022f5e4989da6599ed7205bc7a2e436694ce4b21b347a6459ed13cb7ac99c6f3da23c1c64168b41e3341600d6b82fd7d7546f70ccd6b451b1c24154ba1836260a9509668cb206ad70586dd5b633da0c319ed623d3cb22d8b (by decide +kernel))))))) (s 163 (s 119 (s 59 (k 6 7 12 0x99c55283a2dc956c290522e590d41c347a9e630c912808ccb1595b08730e56a23e260a87282c1722267586773030679c040010d9a11705da9159d871392db36be3253e21ed7060139aed0e3a485d509a645a2dc23e1502187ea814bb4870410d1441d4d28694d8b (by decide +kernel)) (s 67 (k 6 8 12 0x1cb47a1c16d8228f31b93d73cea90f8be27941c4ca9ea72f4045c332f578b80de1ea5ca0b92c1581004550397058ad0352a7c4cebb5b505b959f107aa55aa2286c00bd552ea48ac3d5a1e0d5229b2f96870403c4bba0356e00e32134c28ec645e96c965f1a237b085ca0b466ca6a55f8b990821a533551259c150e66001168a21328331a040331ac112258110cabc56c8002b2e2391a9451d0d8b (by decide +kernel)) (k 6 8 14 0x3c80202730e56b45011202321a8330e4f4c76c30050dda142a68dd639238072c32d5ca96b7545a0fd36b958e6810da680c4679004440c665a38dc88560073f4f506a0077e2e8315863a668470e601cbb5f3e50e486d34062301a40c675aa9574384dc1e77f55502c39b252887c0054330a9b2d4a822f540a865953c1603d2d5255e1c004403980d20634ab3be76dd60384faa9640c68ac91bd07e48a03202be420cf453ad29d0ed485d4248653c2d8b (by decide +kernel)))) (s 111 (k 6 8 14 0x6345cabc1be039515ac2c3dad46804037b66050d86ab022ceb7a7eb0e1c45138ea5c3591bc598361966ce20c11739d560a729ac04675d0e488cdb6bd60a531f2a04afcabc9278e96000e9582f08b11a2f44cc063d401108ceb8caf11daeeb2af148a8006ce1d4f61ea849260b4c3022ec76b940b581578c8806b6686634ab0188ed716860fd4449301e5e2d29d50c8808acd8b7ca104497ccbd1e7c08cf27c4268334a30d3f5e649823c61c07cf4142135664368ba6688099160a28968ac4276e64a7c55aa109d8f800e0b (by decide +kernel)) (s 103 (k 6 8 12 0x3e42acf4419218806ce43d4544655953068f212a8cf86e9b0090c4f95b17cc60ae8f2e1a972a42c79616c5ced0ae24f370b0cd970e1c28a6d011f0e0b874f8112272183670486d4ed44f3b50745e0b84069fc9092a136c6f59e7c06d8160074a5790c46f369729c24a9e0d8bdae924370b438ab96a34041e9542b307448e110c47aa15dc906a9074c0c46d4e1d50a014713d28510744e1723dbb5e8e235ae0b041808346c96af090a1538480db385d8c121a6549d2844e617837ce0a552118e559c16c5d33 (by decide +kernel)) (s 127 (k 6 8 11 0x2a86481d62b778ad336a799a61d7a9ed21c011956e91be81df0344ee461a9c0d3a30e455cb355460ad376a7c4c172bbcafa2e06ed5addaa28144e06ce68a05130a71b606ad74431a670b81e60675838dda8bcd5510372e0b5553c8b181431db6a2cc22ad5739af086f91283b9417eb014fc6050d326722cf69f03843051669ad1f03905d3305f52afd4c50d26886ae0956435572557211c171b609192a5591604d8b (by decide +kernel)) (s 143 (k 6 8 14 0x7e513ad1b29de439599b336eba632910ebc1d2d1732653ac8623048fa550031db84433196636c96e51b508f4833485749af5074a20fcbb4b93e5064334b4d01907231cb384800d321513c96d404c4b2957883c10887221bd3a6609884cb85e98303578835aeeba2c86b940b58381f12bdc8644279cd1404180d72e89c3080319eda229a8701037211ad60908ca0f511e339ce1700eb45082a15a24348623a54482f322e4b82e10661009c81e0bf540091739a20100cc7ca0014ae83d1e65ebb2d9731a0ca2333650e689a20964cf96cbb303899c212f07690e1ed063951395009402645b289437656e293306abcd76c700b1190d8b (by decide +kernel)) (k 6 7 12 0x434f69d6345bd3c4d32ce12145b5365c5a1e59a8179293972b02052e161c6d22ec7ea0e700680d38740a5ba46f0669d0cf6bd722cc6ca45a362d56c2618876ad6f4166cb5b4f9a12b6f8cd2d4c8ae99e494860b5741913979b556ea4c70950c54046030706091734c93872522ed2e4438da83a2e0b (by decide +kernel))))))) (s 75 (s 127 (k 6 6 11 0x1651bd0d265d353049beedc68b26533ba3a2ae32f5d66d57463d01c5e9957036e9d1375a8cba6968b00eb82ff20b6e875b4d32e6b (by decide +kernel)) (s 119 (k 6 7 12 0x62971336404830cd9e871da190e70d0c0bf182d00a616444860bcada699e758b4ab86dba64a55b1643449d693100f94ab90fce95971981a658a9d644c26d310e4a75a3a5c1714c3340b30b1d128086c5dae9654ec91d3fd5950640031655a53 (by decide +kernel)) (s 143 (k 6 8 14 0x196b106da241caf949355aab70604082e4f4cc826e963b7d70b62e49f13c7cacb50184274a871628c1a24487415b660757f164042371ccd3a0499e9424098be206df5a2e642372e5d2c1c004c5c9301aaa6507288f07c4ecdd09e14eb2cdd20e8bf5440847ea85f2dd7a5e65eb1706c5ca981007e513e0c99ad6db4d325e949989f079943966e8474582870706c5c2dad119573a62d2d29d295713d10305824cc26c9726197434498347c157f5284cceb4489e9426f4b83254a0011b1643 (by decide +kernel)) (k 6 8 13 0x1aa41abfe5c99446859289e8bc179b50beabd74b8341a04e7ca4a7811b16aa2755b054dabd25cad66699532062342e5755eb74b081b63718362d6b051bd1d80282d5be86c015ce61877746553bac168309252db209b24ee9b2416d8a1b0451055e49ad685f2937c02193cb54d4b748896feab5b0db3aaf5d2e0c449362df397b8004a8017192a9c0774e0bd2c769a50b96e5922f4582546ae79721085c93d5c19b707a9f334a033a161ea9a978b8761cad2807bc458d32a58583926c5c397807af191047ca048f9524e5944cf2230f60759e736f8c101b1705a73 (by decide +kernel))))) (s 67 (s 187 (k 6 8 12 0x1d949a44c5ccd5a1ef88842e6682001691725c0d5ae0b4e71b4791930f5e4a59e3bb56f11a1708a91396f5e14009dc9141ad6d944464525c170a419be30484d10dae3f490c478da5791dc8645c254f1604d202dd00966b85af306c5956cb55f56c2b0ca9b25832d0c388aa644c5dae377a10c0869810c08b1e68bde888ca6b022df2537070bca94c46cabc22ca980dc0c59568be40ee08bb9a24455c17a5aad54e9ea962fc61b5810df265b14f88c47cd070d8f0ab529e0f76a506f65bcac5956a98a4160375a87727afd9e2e65c92a55294d8b21e2e464298292cd51e1b0b1a5eaa35cd116694f490d8b22e6b (by decide +kernel)) (k 6 8 15 0x126bd0885a2f768ed429669348945c0d3a2664a273053506b4379a669c241cba282d39fa901398050fa2ed3ea543ae598277c910d5ae0b452827c511e7c5a26c3d242b9c4322a0969902f06c5956734e8aa36d16592671b68baa68403ac4f0a6334c1dcb82ed480ab33f52ad54023782d8b56659056f1e7d91e597aa0a123156ad7141ac168f18ad6a167ced6c53d56b6195305b6b5c1578501c342db2f42079dae1c431754d17bcd255d8b0669119570b8000d1451b221e919ab382f4b75be74e2ad4a67900ac55a94c6b49acb58902976b52965a3e562867ce1728ca02ae65bad3ae4bd2c590ed6bd2d21358b4a659d2724114d863b5e908aa072f4a29c17084d823ae4b485402b015094d8b2ae6b (by decide +kernel))) (k 6 9 15 0x6a984249b6a446023966ca14448145c202cf6ab798fd3e93e78b54cd29461e0d8fb5ec8d76aa554d8109671b5889986582decde8bcdb448444e368e4876b5067b458e5a49660013da2ca2c190d41805ae0b4e7ea40c7172505049253040f05c680141835ae8b8468c166ebc509fe4c60e59e6da58075c94245e1c145ad705a241284ccab85c84214354ba4174a8772f4e1e232ac1410b95cd21da8720fcac02737a78aa98187a96330703284d02c4ef50382b014e94af09a020b41f6432220b2a72d6bc505e8298a957ea090e0216659280a5c3d53d27aa5349a1b5eb114b83ba7aaa7b370dba2c3d699c252a5b1e0d6b62e498ed3a9671079ea418bddad5d92356b486c5b3305cad6bd128c5c930686d1513f00455dadb5b143ac95e992dd77a317235482c72a24ee9901a2b90881ad705ab3 (by decide +kernel)))))))))))) (s 91 (s 105 (s 113 (s 93 (k 6 7 10 0x9a6465c1cad49cd4b9e0e469edda12cf68733da590aef435ad643b5a8b4ab353a9aeab4e82bbd0d7a9526b580df362e94bc008743582a4c56c5a88d2f2adad59a26911e1f093ac22e6e3 (by decide +kernel)) (s 133 (k 6 7 10 0x31a0476eeb6012ac118533a04c00d4805134dc6e1e63408ecc6b45a52e6a4e94bba871be5bbd0124599a8167c3d480454445d3b26a3668b79ed1a184ac6b151c97350e3406a4f5201151b8ecb (by decide +kernel)) (k 6 8 14 0x49350a3b269d25d988d30b1af52ca4345a3401a93bda8adf8d0e2f862cc56b1015ac923543c5a88c52275af062916f291be46ca5ce52a3e2ed6e8da55e3132ad76f4d1ac72c4c1545d3e2f127499e182cd2cb5ac076b46fb61b1680e89733488d96ad1d146e3466c353314e30b4573d333ada61a8880a7b47594cf243c52f172a7b438944310b59a61859c2dc68b596dd32cad603451143e18a871156b157185d291c428a1aa56ad7c5d37003b2c499e48388a158ae74c96d7c00c5bcd0f315a2a1c6b5f2728d34a5590c06a402871d9685a6640875b0232bbda74c5dd6c6d3f140af2513e8070e9d2810e9334386b590d14445e292392a8d6b71ce4b2c4f12747b786b580d14400e38a8812d1459e3bdbc246acd8b (by decide +kernel)))) (s 118 (s 101 (k 6 7 12 0x8b64111ed6a3062e4422826893af60e44bcf356a6c4f54290a25ca9930b3a6666b5db852144bc23a226e922d6bb5def65d16ce48991096c9d0c5c88454039a64c99d395101c76eeacdc06d330a6296661709702c3212c06f1c06896443ad59d2e1368ea122ca0ec9194cd6bb7dac44b3a32cab (by decide +kernel)) (k 6 8 16 0x9b56bb033d1244e58a35d584531222597d9cb39c98d21dd91911344f108b654cb333db65b11d6bade25650adddab0f2626eb42cb32e530df081940498e41863cb9ed5af12601865d2ed50c89ba6d8f40cb15966659309ccd2b9026604b3da2322f8695da857c21296f09ca116648913e43012e894bf084f90c3c4b3d48033c8b3acabbdb0962ecce1deda512a672ccd6558bf0cd6999966b847405da32e19ad33226d4d12eb599dab83266e443dbccd165c132c99e598aeeb52be1c2a5333222732cdab8e1910b341c59674e1320cf7533dc3332272a97c29165a65c337b5eaf347165ce5c113e1eaf0224d7ea34d719d6b59ab3368d275ca991809fb4095a6075997cac2f98520eacb2ad0b (by decide +kernel))) (s 93 (k 6 7 11 0x5ac24e82b833ecf0ecb860759739cab33687047d95600e478785a480cd4bbe0cb257cb3f2c06b86480f0f2cb25cf8583301b9593706a93bcf9f4039198cb35911e017180df0e0400f0b64ce7c63b469392ac0723e4a172786892be2908eb2e7a3f4993ed2a566d71459560de6514cce5388091e2040077853b576603402b30bb26c342985037850c4763 (by decide +kernel)) (s 133 (k 6 7 12 0x11364934418da163acd0e2d330b65d64429345b0228663e1c242be573244ca4bb8011a3b1ab200e633acab89b9405162de2b6cf648052649114331c278bd2e1a3384ba54b8533a74bb7c44b3a32d32996e78f9293d5a1f0d1e3cc1ad8d16609796fb4a92847658d3348300330c6a2a4f4759100292cce818d8b (by decide +kernel)) (s 128 (k 6 7 12 0x3120cc2a109da42dd6a315285e97e9f1e5d2be70819e1eb39582d3242a1d8c1061720bea41985e3d1f2781d2371cb50cbe2cd6e11ad122e74a0ce538474a371caf17938a4f9e55824a8eb7da945485cb3 (by decide +kernel)) (k 6 9 14 0x1899e8520ef2da04f5e27063767ebc5c429ae346ee378f87126844b8770c5e17034e90896cec585381a84634eb9660b5098996e0e26e7c942f562d39ea54017d944f9e21c60fd72936b8c018d36a3732e2f87f942ac9816e658d3f5562ad01cb32bfa98e272a07f59600f2d408444ff3c417332cab52689d5e3d19ea99ef5e26b846675c4dd0622b74d8708ddd4cb1a72a5df0bca9748c28ec4280d0b89a8de2698b07583c4ea63b115ba99e8f8a591c5b846634f930442c6b446be360eb122367308cfd7479e56098042cabb2c9254f9fbc18a00128d2801a5a168f6419a871a85a5f6659b8ef6d90d7248301680f87c5a6d14d9701f42cf13c1c6dedfae1bb314e1764a331aada6709eea3b385f674b46b98798fb32cc46e365235e53c3466e369929e1996493e12579e3820042ec743 (by decide +kernel))))))) (s 109 (s 90 (k 6 8 15 0x3b4d70869b121125a8c409822710bc497cb1a7a90035fc79e4ba3350398dc156a4e12dc956ef759ab31b8c5c259909318254bf9634c8b953571ba5c35344c6f8cd7cb45ab49c2a71b170b7e8d709687cfcf6480f1a31a72b0b495c68c4bda33e06ade54e4d0b926e971eae0d87dfe90bccc2b16c9fa42d39faddec5c484dcdd2a5dd2614bdd78e17c2c69d0d539942e170c589ec900e18f2a44a1723aaed385753b76b61b7b76b849706aeb6e68c9ea5ec6e166b416f9bcd527758d379bc4f352a99ed61781b39c27096e3f3bac4b85c2efcdaca48e0b (by decide +kernel)) (s 115 (k 6 8 12 0x7523915075bbc61ce595cb156065bd31575aad16dd08bd499291866a47a06a45b04aeeb84e57f025208e936fbfd30cd438c5c8e497a30eb343bada99670892a4d139424a93bdaccc8b29a25848716425985cd874a757487faa4a90eae819d0c69826a8992e48618241639f5af0143897ad1d6534eaa990d12027a2646ea5c61d56e35850e96d51d1956b66685d282b9383acb3236ba55238d6674afce4b71be0d6bcd12c87391a41c8d129182c25f9973bae92ec5e3d3772ced20d9459a654bc26eb3a2e794e0b (by decide +kernel)) (s 75 (k 6 7 15 0x17b4d244ff6d508e6b48f81c7930d6691c450cc6b90c889ba512cb84eab7a675caf9386392745ed749d719760948faf4204ac870e150d96455775c3e422431cd585b701a08689ca49335607b513a723aad8b59ab50463bed3a2d0adaa643cc9d50d1324d1227ea58722ab42ef6c2dc9177e387c8c26eb94ce9925000bdb23aae0b (by decide +kernel)) (s 80 (k 6 8 18 0x1b74e4b44ff09cfac9412d4428212d38340da278d1b893489e160371ad422f0b0b3ce0ba5a188cd21dc425ef34769f70e7d264c6e042568489e21f77a300312e953385a3a542fc6b92bd1394ba6a7bb50b4e7034ea088990c76be639887c88f1f670bd5c113e4c3821a562b246a625da4ca4bd0048822c69a4df4c252ba667444fcb95f26ee6be138437498114335aadb294e79ab8e0b41be654ef9e093d186dc11d52c48555a65c4170a74b93bccb227893292723 (by decide +kernel)) (s 60 (k 6 7 12 0x125906f21038e122ea4318ed252bceb653bd797590c06c9212a93bc8998e123b489c91c6a97562eab1daa93ad8ae8870a57e0d22ba7556b5c2570580cd691e920ceb2ca2369a43c2c12187bd20fd2634cb71230db195e1d65cf479900f90a1d5d3737cb1e7991d13bdef0a033651000968824dc21e164b649245932cb998d829248d0b (by decide +kernel)) (k 6 8 14 0xd59840886b24cafa6e037b691369b54f4f52437bea484d3d4f9709f19567592b1c970f9044e96498d3f4a9248c5a64b98522784a40b92349da52b82d26aa4ef022a580b7667c4d11a3489fe1392087737c4656b61acd60c54c5be499ac86155b93c4caa93659075c24e9eb32d12bcd6caaf0ab21d5234dc0905d2a2bcd999ada1c96859ad12150605384bd65c1db09bac96c918b54c16606985fa4c9c48d66d0d2025c82250da6ed4c54af22aabad66d0d91b16d36415e95550586d23c2bba897435cbe1634c066b0348e27f13d4996a9aaa562c686b4cdc992d665092c5585046b9a0ab95c3c4f6155dd62b552491c2581771500230b9177c1685bf3 (by decide +kernel))))))) (s 101 (s 118 (s 120 (k 6 7 10 0x6b4a6b7313c06b7751b3ccd6f330a7936144fb13cd73e11245e199d8d3ee25886e6eccd4cf6489e148ae113e193c719ad86051b9b5c8de6a17064f976e6d6395ae845524c94884f10e3a1bb5d369f38af0b (by decide +kernel)) (k 6 9 16 0x13b448d5fbe173b40baf32da14d7261c3ab3714d2701822764e123b4f9b8f53189635e26087c13c88936461ce13499c1811f4d0a58c56cd301a4cb88935067dcf6b8cc0974a0e09e644cd4478ec5b37663986e634476278ebb5c8d059db340e73cd76b57301c119240bd8dd9a8d51b3dec2d7e01245853249ad31b7cd59f2648a4e1ccec6df781b7c226cc9cb7341a26fb80d6e6bcc4b02cd21df2a93c4e6f3dd32b7f8c77b8d793e209760f9d2d3198cb9344b0290e4cd3b5d322592d5aa1ccf8624d32ecd51a0a62b629a6ad625d0fad52745a85226e4b532e9458e0ca870ceb9c96d6e393070f12a1c3325e749c2123215b1504c3f8664d0bac8829a99522f16b32c6874a2c5e117c361a5b6860352f421bf68299133da1dc6841ed76e69220a73cc0b2da536790c1acb688e47ca03429af2c603 (by decide +kernel))) (s 113 (k 6 8 13 0xd5eb0b1b2f3c1216699410a23b079c1436f6f08ad07088719a78e45db375057083a59081ce44233c9158d2b76743576a0d32bb506bb647604656ca05e9509f8f7287c4db791aa6292846e3dad94769d0d9243e7437c78a1093e349a55a9b73021070d59d8da5da926bb4f9d8d13c96ad4570e9647d4cd780ed91a56e379b7b52b64c938645a8e97cf49f045baa871e8c16d2d4655743458a1d6c49349bf09514458e41136b2ac96ede2cb5d2fb457cd3452bdc72a200bed70926c4d323534709592bd2964ba9059c74660a2c4ad59cab77c4dd48de6913259a58e1459f583c2b1f334f86b5a2d5a29b279ae9591603 (by decide +kernel)) (s 116 (k 6 8 13 0x3ccace546835dbc753b8d76df04f760167940e2162fea80f9a2b17cae153812d68a69e2616031ade6a7192038645b3325a45e7a65c0128c530a449cc19fab82211acd024ca81ad144116035272342bbd59c06e53805227003c2cf2e0b6853066c99ce16b374007ad0644d3282cbc229b266cfb33b40fc37ad469171f0f11965c975849dc56cd0d997c115844e39680f870902d4743 (by decide +kernel)) (s 114 (k 6 8 11 0xacb0dc214ad60c14a72c8a0400c8b61a0484095a01e25860a65c08b66749950ae04c06a0c2e570f0a033a524a10d8ecfd23414cf68294c69eb019133503f43244f51ba8a44b14b24d8a316614849746ecc09ce541f79cbb15284d06c93da55e3d1e16ea2c6ce16d9363b395a0ed6f580e49d0d3eed94264a8c0a09a4daa217a4816c93a4d14795d6686f5379d0d3a6c9027a5e4d301bcd15bc322eab (by decide +kernel)) (s 119 (k 6 8 12 0x3120cada8a0cc13594e7c1400c8b3cab305654082add22140318753494eb3e2f18bacdf0a008ab01ba542283359bca95f001916a4dd5028cbd16d5714b17466039500f5d89c722eab2514bb332f405a0c52840cf97cbdcbb7865658bc354ea81245f0c08067922566e62bc6294e780201a8c96954656a95674b5880311d0dd5d4280cf0e0e56c340b42b3acf9116a3488c99295a15934d9294ac1add76b01913 (by decide +kernel)) (k 6 8 12 0x31a6b21873954b8cd315d57c9c3fd314f58ed60f48ac489fb455c8c899abd3a628ab0b54e77b6367c6ece49c2a132b2d0fae86d07003166b3686f0dd94aec92e4471b041dae270b6bb52221743488d35eb01817965b403de298650dd8398576f43b52bd08073cd66a1002bd4bf6649f66878588c924942dc6e5e80620d21c7cab0438019133510c391b678e7b7ea8eea14226540359b47a49134cb0d0b06783 (by decide +kernel))))))) (s 93 (s 113 (k 6 8 13 0x6a88a3ee7727cfc20c942f9183b521aa70f25b2371dcdf0b54307a90dc020ab30706391ac0434add9ce7920ed795864b9831482836b567a90ac271a13752e1a42b25b14b595f2495cf8a5ac86a98ad4852d6e342f9209a56bc8c28b8e3d1aedb0297add4b9b5fc021c7a5ae84d361b9934bb34ad08d354278ed5bea829bf351ab555c31af526a202fc2149735af96d310bc74149ae70ad7e4b426baa04eadd356653d7e01096a1e870e29d2facd74b55bad4a56784f6b9cd57ba02c4cafaa750a7ee856340885c35adc603 (by decide +kernel)) (s 119 (k 6 8 16 0x320cb1aa1520b80c3e76a1c062cd42e26192e5802fc7cbcb65ec64b4395c91f640b7ba70b9ce70f61a054311e566a14c2c42982a8f824c41686c98a0734add9bad04f9070eb1cbb7da3e69ce527dea883632f4c499e4f895a16393ee39aaa024c0b21eed12109cf275a1ceb3230f54a49ce0aaaca9302ae7bcc14a98914daea93664d3a523138cc5332c541822865b746ad399f134aed76f44d0c9bc4d2ba9af5ed5ebed6e41cd73e59eddcd8ba6059f301a2edc092fd4a170264a500f8709a6e65c139917ca5cd1a4bb78962272a4324e61c018e5129cc8bd1c25c8ca1b81eb2214b9968e5699017191ce8dd804958e6d43805d2d013a13752e68e3355e286b74c07b58e47247f2b0200b041884c94d5e94865834301826e9a3e1ab3 (by decide +kernel)) (s 107 (k 6 7 12 0x6362d4f2e08a1e198e1a1e5a7305d4c6c9f1430165c7e5da9e4c7637660d26144bdca5f84b4767f952f09b371c3f2e1b609e6b271ae113cd9b90831b0db5e1d8c07a990141de8007da7cc1e28380480fcb46c68592e1ef9f4c8e86f9c73c74a785a0d86e3e986785a264825852954980c320cacc30048d66bb3808c2dc7a3 (by decide +kernel)) (k 6 8 15 0x11b04057460d2419b0d120afd2e246895e74456b31a274e5da827e972da5aec60981a7474e72e514b590d0b75e3a32742d66d378559c3e54e456fb62bf2f9fad6b42c862b5695854c3784576384b8090c2e2fa542f4724f948e2ba374870490feb6109a51b244947665b769f80379a278734775b0dd095c16aedd001286455ed675a3a11d075a3270661d1de58d19be6d8478c91d038d1b53e1cad3a955bf29c4a90f6bd54a72a8734a52c66a07e821f0e2b5db2216856bb7c8b9c277b833c3a3ca0379d8e96cf721d702cc1379a0494d0e19d453d364fd1d31cfd73dae475c52d64342eab (by decide +kernel))))) (s 113 (s 125 (s 77 (k 6 6 9 0x117215f035fe4a8e8e3f53ca57fcd96450cbce9ea02ab8a6eb4f6b83a62a0106b05035a57c592b001a900a2698ab97a90a00cbe751b8d6b (by decide +kernel)) (k 6 9 14 0x6be2c0d1536bb850027a3033198ac2c58a3c69950c3b0b5bcda2717eaca43004b56b8a2999a227d860fcd102714c140557460662bf10670602ab1571c555fd480242874b2543c76bc5c538af72e71bd1127a91197ff30c97081e61449ee7a980f8bf5b9b9580a188738b8a6958a9290718a9738b250686434698e2e299d389a409395e05982a2c4d33cf872c55d4b995e4d122e78e2b072ffac5b878b3c742498acaf9cb98512a8dc7abe1e85b8e669d4d9a78926e006b5f0cd397e0139ad01a9e3e41579b73652dbe3c2c870be197c73315be1c1e587870b5f0cb9d0da1bc3da05e2dc48fd48651e56ba9a7df0717ea5c86fe304ad38c2b349d0aac64b4aa26b84acf692c9370b580d956f2af3b29f7f1c5f24abcf83655a1a34f8dc7134aa156b4a01a8ecb (by decide +kernel))) (s 77 (s 75 (k 6 7 10 0x25469576adc3a70b685ae0e96837384e1e6219405789b9bf3fe6637ebecda1c325b0c45b143ca64b789f9c531da1915c055e17cb65789b9c33456541d8aae158bf829b0c7123b003753198dc787e1858a1e13 (by decide +kernel)) (s 115 (k 6 7 14 0x22fde6176a801d2d0311b56860066ccd64e5c4481a8562a600173b265b77262c9a8e69e24901e02b466bb00efa0866a1c2e76be0b863406a3526192e6a63996df1826e9878d3b4e1551801c799b84867a900a5df989689b0c597c400968a26ccc19391a227826e834f103c8cd3e351bac57455ad86359ad23a3652379a6ba3865cea6929931bf40564ac146e3 (by decide +kernel)) (k 6 8 14 0x7aab31a0ac2e1166b4bbb8c5429058850be3283b084e16418dcbdc6011c2a0e12e04f9043b095bb325055af16eaa5723549c35660a8784d0ed5b9c24c71cb99167b546ad786035e0cb6bf346df2d820b845c3c5be314bf2464a457dd86e351a2c3006bf36c9b0c1170cb680dd2e94a325b15d6889f9daad1170e6996d71be146eb715adf9bad5662b5f0c12458d60368437504b415ac4ff034227e68a635f944b25afc5022e1a9335f12069b97551885da9424d8992c894f0d6bdc8d08b7180c52394acaa12e4b5c2406ea5c4572c549406a4c8b71b87851a8891971d7c28dc7a3 (by decide +kernel)))) (s 133 (k 6 8 15 0x3125b4b698d18cd617dd79c585371afdf4949fe20c8d58202011ae034ac72eb600735bb389a75b0d34e8d478dd5614cdf9eaeae8c032a8d2bbdb446671725b8d4bc33212fd198d61212f518aa00a90a0137401f1765d6d3aeb53588df601487888d2ba1a5c93e818baee352b49a241c56684e10566625143e170cf411697039c22c2e497c5e264827864ebc962b6481cf5275d2846499a1716bd498f470b42184d0c5914c12aded340c1d365a0b59f3b56e75b6688cbae7423e92584d299ad724e1652632e6a305a2df11134dc1ed465d31c885135d6b4c8d626ce686aa040d34ac07c3 (by decide +kernel)) (s 141 (k 6 8 14 0x2d5c429000a4ddbcaea78b85a0030a68a0388eb25b436b854390010a800256edc54038f1a304c28052f94e98a37e24d84d131299b941a7c5c97435c1d1a48fe0038d1c38003ab9f49a528cd48e80c6f8120acc68928f26ee403851c8f8b65b1a0712ef6c8f6bb2c96d087072486e2107060a4305c202e0dc695bb3f564a0f5221c684cd20a23c2d60cd3a47dc12095af4b09f252812b5e0cd2745cdc6a3b9be2322c5acd25c71e8fd629f7f816e793534e706bc1e8f5f037b8c2b05cbcd5ebeb35366831db0cc2957155c8d16b57862e738a4c2e4a852d04ac38431ce1fdb6697cfa92cb9f1669e2a06c34ced76050d12b1af73c7be6862cf69c6f57c638d4af4ae982d62f7405a8b5dcd76e1495b8c07c3 (by decide +kernel)) (s 149 (k 6 9 14 0x312cc7e42a57082eb6cdc64b35dcda18158085ee34af29baded7676ae1d9a4e16172bbb34ad3214a592df980de6c24eb29c66490991a4fd40384aecb51faf8700ab0d237e0d0384ad46e08c8b3c633558834cc9287a951a830ab511b8d0992ad32569060a2c9260d33b910a4fd4d924d59929b18bcd2412fd46e1cb924b2cd35543aba56961371a8e132407c60a9745b020c6bc7a5ac1472a0d8ade49a0c66dd032a0f688d499ad7a16724a182a810b7d538c07c3c4a1dc22d0e1a115f870b4309e287a08ae325bc7b10b89180ecbdad14d6bb30a265c1d7b40ae101ad8639090573991b298c04ae3855200d4765d2970c3e37b0dda164f34cbd70971cb752e4370ce16994120b863751620aae11be122c5e5b30e265eb01be4394325df0f8b (by decide +kernel)) (k 6 8 13 0xb4a28d72b24d86a3e3472951e9395764a54695c25d8c34061f25bf324cd22a6946e00521a04aed72fc18b1741c25c9ad5884d97cf42d4969f35a41ee439e041ed1af074350f4159a8d325cf38e7c10f460a0bf555f902cb0b58cdf18246f41dad523e459d0c07c3c6aa120313d17678805cd562ce32ec050ac680ab4421b0c78c5785f24594345071ddb92b08a3af29c259b927c0016e8312e7c392f8b (by decide +kernel))))))) (s 97 (s 125 (k 6 8 15 0xe4989aace17298cb3c582801135c0d3ab1d0e964128371135d2c8e2ed6c6c379b4a2462c0266ba6709461825997f34cb6b0add6cde9c258af15d2f244bda45bbc3281d60484813130c12f68d64503accb4ae32e2bfe9514a6e8d04bf0981d674cb2b590ed4289404d6cb4113b415e0e069d51e7215d8cd20106e1faae54b1cf999f335a6f246424d12043274addec220412e41a586647590caba5e5faf5703ad821a5f87f33a5e3c12558790cc9e87ca970a64dc2fe99a81fcca67ab6a65ccc56199d6cccd5858dbd954bed0acd09665da4c809a6dd14bf4d99d566a2a0c35a07c304b442dd135856a4f1e513c862a0c11359290000563be65b5959363e6785f2f2799e891babad9711ccc5584333aecb (by decide +kernel)) (k 6 8 13 0xe523f1097e59ee17d53b775b2f8f32cd6458c483b31572e4405c2686820d4e99e242d4ce41d9ea90dac32c081168c544f2da002f2123b0c1d6cf1be14d5396349fab89e615ead0c3362430d19f1675b0d0286401e639481e436521a344fa90dadd68900b84868eab05a24dbc16e53150a32dc9540c909165865852d21d0b23af8b8ac32a4caec3788eb022297a500f0cc8b16b407c5d968dc330990750ced52b96d12c0b7482514a615ba4450c129c21d53b394b0454b9d10d8689057c599709d18d1512e45500d96a82b47937548054823d865d690e81d7c5babe6f98668533749052605b9304a003aedf019867a381a39aa30013994c32424b7677b5c9e9b2c0b22e6b (by decide +kernel))) (s 77 (s 123 (k 6 8 16 0x44d5b921d9e381468ba129c299db289538300233c190e1a278e4742f561dad9394e1584484e17eac6fab8e1ab340a33501bc39161d6c156033c8042f4b5cc9d82e5829365d5b26490025ae5828f52c039ed68345400968f1df86523b134c56864b91cc5455070c544b627e36369f78a42c4ccb7e48d835331aa73ee149c89e0c505ce8425c31aed42e691af063984f53d1ab534cd23580eb3bdc48b27c5628dc66a1c1a50c36c80b2fea004b64a8ec68cd113f521ccd84951d8fc8ed61f5a2c8b0c0eb32753155002c4d375a35a510be2dd6e1d162bb132bec90e96c5052c4c07abe4a286ae576a03ada8b95d8f25e595041a53f4f022e6b (by decide +kernel)) (s 119 (k 6 8 13 0x8b39c2c190c37e58670ca250060c446ac8a322d14b9838958c95e317aa00d155bdcdf064032ae95417018c3aca82e02742f00645a93ac8ed00600b04188219d298060d3022e1a295d0bd3c5c0c210d6c226a538116a3b2cd6830166861cbb2a4f8709e3cb2bc42d13c444038678a979a0165dde5a5b5b9e53c0a36f8dc526ece961860b6e1003154e186ea35061655ed643848796365d0e406b749b344ed0a5d964ec679e521ab219da05a5329a95c062314a30cc19c24d8dde197c223bc151bef64f69075b6f9396ee23f0acd4743 (by decide +kernel)) (s 111 (k 6 8 14 0xecf961032f6ab1475950e785b9432019574a0c508b0df0818dcd87b35f69970b50f5af0f7b6b995f2a178c97f3f46580fe6c241bfdec0c00627c5a3e46bc5a0fe6f2a2502560901d5356615a2f1210207a252f7e28df689f6be2addded06b982d61e4835e31361a0d802e15183b5a1553d5dbd40205c28d7f00560065350b2ae860903e113f9384bd470a8214068a0159f0e12c0d2d4c7224a146e5105134af8b34b25815093ae21765b0d85b0200b85127d205628dc69500d469aa862233e2c8b (by decide +kernel)) (s 107 (k 6 8 12 0x1134a0c0501d8f222e970e4567e593c19b9722201f97e954a5741aa4cf01e8cb683246e168b4148b01f168f95678ba5d1b8c2be57009c22bc07f9039168e13288f068d67086b448b61c58a708c70ac0ab46a4c73a00f234380cf102e46d77414ba3e1d2a0e3cc52e8e19d968b4a0352f080248046764eb2a2b2a309738ce083b2635f1e8a67ee6bbbb751b90a00ec9d8d86a10002448afbe0d526a3f2e1c2b13b4c948a324a9d043f403b266391a6c0bf08f20cdc743 (by decide +kernel)) (s 115 (s 133 (k 6 6 9 0x59a7b559e2c2e9a2e1496a833b4a8a1bad801dab0d2ba50e03116eb80d14186324ab102f2cba8a1a33 (by decide +kernel)) (s 73 (k 6 7 13 0x2b21441848d9182c9c29abc8dc2c3234401982c9e46e1663350bc68800e46d0f86ea6280164ae073e3060a640e0900c2f60534480bc3000438664b8095c60076a1030c611f3a049477bcd3c604669b559946a68435dac3186a3 (by decide +kernel)) (k 6 8 14 0xe4061177c4028c76a2a33420660a0c508df112f102ec6294856fbc5c117d469d3a9a299c0b4aadde3d3787e4c8830b4660b943906213f586feb940cfeb710a034acb683328c0280eb2a1c6d4d89856eaa21be112b779253e129325c0e21b82b8c2c2b61ae4c3052e69624d3e560ac5ca733a56fff2806f067e50073626d4d16c72c16dc26a0012d1060d193050e6959ed703465edd0b21eab0dcacd021af9518a3061085b65ec73b54ec3f672346f0648db182d4e126f805d89dac351d6ed146faca1360f4b9a4960806b6a7b95063050658b2f234181cff6bf3298451a3362743 (by decide +kernel)))) (k 6 7 10 0x2526b0b230ad842a28123c3b2cf281c4a78e030acc6290254a8f9446103149c2a100431d8e970a30acb6812861e0c130a55c65c2735480d5285c2a5e494bf46005680aae85f0cb6b77be2a50a79f2d9181643 (by decide +kernel))))))) (s 69 (s 119 (s 133 (k 6 7 10 0x2578800eebe11867a305a47f848d3a586180140ebe2d1364520176b6b6514c096a77d31b9caa001a8f66d705817a64094690d49a662bf29f3a1f2872d539a654754dce1685f0b549ee70f16287a6e74007c3 (by decide +kernel)) (s 123 (k 6 6 11 0x6ac8dbd0809461f96cf20b22451e57d9fc81643b9b3b5492341d19653686033c81ea393a30501ea8e519f003e851aba01680f79a2e0f97cb4a683 (by decide +kernel)) (k 6 9 13 0xa513e5f829507e388180ab38a26e0ee682d42f1f11900d1705cd05a85e3320181157ea05c4c35268a0d3fa40b452f8529a8e1be4ed51a251f1e28391ed7595187ca44c50952980d0ba59cc8f5469879aa8918d74b2187c5d97b34cb0e8a048a05e4ccb2b45c38178cb6e3b5d4df23e68c0906c91bec0e587ca7cd1e52e794f9e518f8b359cc3008cbf12a7ce2c15c84f4180c2b47ceb340f62c99e5580047aa0cdae2e1010ce7698dc7099d6249da83dcd9d59a8c9583ad11e0021d5954c14008f243b13e192887488bef65bd0174325d5e114e94c508a024c6d05e64b1441c3375b42a9c34e7abb7f001c26cb6ba67c7736878867c094fbdaf83ac9579c5342ed354eaeeb596a98ed9a3130e6b9b3b0905b44be095f16f91233c53b58e7f2ac5e08c494981643 (by decide +kernel)))) (s 107 (k 6 8 13 0x1081d1b18a707e48f960719abd0a5f9babd611b3e2c1c0600fcae3248b7c27ae2fd5c6289f02346e00655a93c5c7901f0ba3e4a174aea35f1765bae9dd363c7ab95ba50b063913fd740b32db65cae17c58380950796097e19e8346d986292cb8b01acd42e20005a1c615eae5fe2d38583a5a95146aeeb439c9724fbe8406cc2f8be5420638d87d914d8fb3e7f2e9697c7a314a101687192882bfeb4ef37879629b1a100e49828a2901d8eb34a05c1400fcb84a7784a8e920582a149649780cc6caca4931803a6ca0139d2a2833a4970c68a034af10097a7119d2832126301c3e2c8b (by decide +kernel)) (s 115 (s 125 (k 6 7 11 0x2959696c6eb844301cce29141696410d87334ac76a2a9790c305526d633b5655380527212bc1b15fd6cb094a2573b7d385fb3c9b5caa6eb46f05a04c149a52ab84c573784b73c659647bc9b5c12aa3cd4449bad6e00faeb95586793f582629fbf33667c3e49b19ba2d9e869378e431cad50618a58073578633aaceb (by decide +kernel)) (k 6 8 15 0x2d4298ba8daa767d3a55189cac2cfec48a755a8dd08199865828daa6cc64b1169598451a94e28e146d9fc0755c2ac22d19be44a2b9248f402989d52d36923dda5f9917234921461fbecd6e00a1b2911b31672a17a9370ccd2bd5e06dd9ba227f044c3891d80add68908629b143b58aec3d590c11e1916ca19a154d32a47147666b9e0c0d598a3198a58073aac56a531281168cceb31ac14b8a850ad8ca61941d5324e84165c3aadce66cced585a906154f069b70a21ab4360cccebc50ecde12cc61bad21c3f7830858a1f0e2b (by decide +kernel))) (k 6 7 10 0x39547280b1ca8029a0590d46fd5afde815963e1eaa9e1529a34585c10d1d3307e89347b190d1c38aca6fe7ea99926b8bce194d5be2a54ab95c3ff2c3a66398aaa74edeb5f0c86858ed0643500b442f60a3649fa5c352ab22e1baa295f3734a57d679abd79b28514da1c2ff74a156790094aac8f6885ec32695724a66cb24f4ad557c342f4b (by decide +kernel))))) (s 73 (s 125 (s 119 (k 6 7 11 0x3add1b34da5005e37535a15b28d28dd6a508f2b25aae8340912f4c49f29f72aea6cd12be50ee7b7c714c86191a2025d93e3a954d181921734f835a57c5c4daaec95e0df5ff467142a058a71256030cf9eb2a187cb63d16a042344f871b4301a53 (by decide +kernel)) (k 6 8 13 0x29ba255ebeb14c8aafc694dd1c3827cbe240922b95c4af32ac3203c940882e2be4a04456534abc1ced45127a908a57ccd19097fd70a4ac149e129cd553e3b0c399ea492a310a5f1aabe605fd33c804a50d710a00b9f4d6b65cbfd3833480dc257c3d2c941be4de5613cf0b269d1ed5e604dcc860b52874dcad7156324f32d7eb6b6491dc12e0c49c6448fbb7305730af5581f76e327c306e293c2d56075a8d2694d32c96e1183ee4b706e0c69b3e1a4db2283ae46536aba305322c292496bafea32a9193bde99d305e3a3015c48d2b01f170b6865fe9c1b864d0708971412980c96861ed406e0e9a222868d7539b88f2ec03234704eb3621685720152f01f165b649d3a30ba1158d3 (by decide +kernel))) (s 133 (k 6 7 11 0x9504ab1eba8d008cf8b51a8ded4f8dc4ac06970e101a70245468a94ed4f8dcacc80a67b52ae803e2e132566af10100b272ac5d581cd112e136451f0e6b19a3358b9d066884af8e03b58510033005b24720c6e61415b194ac07c58d3 (by decide +kernel)) (s 61 (k 6 8 14 0xcb433cacc1291ee40fbef20fb92429b98051f169b516fbaf072196a663e9f1715e324aa0c89725a390015d1159d668864f8b450201a78a85206e00e2da9ca8045f3c42298c2986966a19c00289f1695d0dc78b8af862903faa8f40a5848d51230cd8508b2360f4df2637540781828e46c29851c8d19faa9e2be2ceb957533d00097a35541298164b40189392d306b4d803be7b58a830b68905688948f8bc683a97281d66bf4ed65400566289f0e6b2c8661be8dd4152ebcbe484ad1a121298163b6186019cb7e8754401ead97a1f0f54186a002bc9b65c4a47c58d3 (by decide +kernel)) (s 141 (k 6 7 13 0x2ba3489214424f15c5c2a5f15c92191f689f40088d4280aae8425c61c00568cc324266d0d2bb52115f1609d2f868a4214562be2ceb9502154ad282b57d0dac32438b45150e6d484d934b0b89a4019d8da250e12155f0e6b (by decide +kernel)) (k 6 8 17 0x29d0a45264e2b3db6b15a5ea36cbcd751ba149dac57c335a8a0149c8e16a15ed735daf1c0f8817080d18d3e4c8d524570d140bd500100e198d155bd521d171f1e96ab94d803e3d8e4982a295a514e8a5e9402c97b65d4915c96a755c32529b95e24395540c20ee6f835a54830cd0c0619a0acf6b9ac669819be4600b1a7ea03ef5e20852b84ed385668d97723275900e7a2c871a2a933aeb687287a833753182dd00735bafd783e126460e2b861215c385c8750a3e50018d37c82b80501cf3acc640ac64941bc1ae336008fbe00015d538de143b27aa0c020c8d0d7e67c033622b667397243facf7720ac520cc39c251e3810d6e464f971919f700c91a725222e33ad93822bf50135a8c777c5a33 (by decide +kernel)))))) (s 81 (s 125 (k 6 7 12 0x42f13089a4315a6e334cba1b2de265b8389866b33549cf11d3d68cb0ad9698b14dd96824699974389a43f6619e5b1432019a269b4098a8526da1f0c33434f9ae232ea9a2193eebcd2ed66b99a043244cd6432acf201c4532d08271429aa432e946b81581bc830e1c5b33c4b30669971362bdaa53b57ee65f0eab (by decide +kernel)) (k 6 9 14 0xb67a3b0e3c5740a4c9daf1f8b8af1d1c49358056a98a1cac93e18d3149e4018c924b507c7b5fbeb9e98a1b107c7b1c930cd549129c7d2ef685ee952f44a1c93551f2f95c6ccc69a2a5c95005733496a5387439ad19a2daae3c510e4c93e4b372108062e97c550eab8b45024a00f3c3324d19ad363379daa4ac80e1d0f8b1a6a9154a71eab9ac49b2d9592f15ca8a817ca00afd2e99da8510651da8c0af4b84f17c9aac57d4d6d0b1a33d5d115c93e1b0df571ca25f00ac5343c72f70491619d53a3f201867062961c5a939db2aa4e76a9139caeae8a27c392634e13a7b5aaf5001590766885f4082242a9fa900155f0c554bf1735996cb7727b7c1b34b91a2c52566c00a1a57c305aa5f2b81257e9ee5dbe8514cd10beb3e3c88027400d49e25d26c3e60287c39ac8b (by decide +kernel))) (k 6 9 13 0x113581aa6dc2c2be4e1e794be6bc419c590c66f11928713596f130c962bc130fa9a2464e2c870a64d2e20adc6f150eb763378a26c4d526c32caf01275359a82a922b0b32643c9a8ad69f35c55cf1039930ac545402526b1501638bf57034e8754ed70e01c429d21609c511cc9d642802970ce4d21b01668b8e94cb824eb1ac15d690e2be2d99d2d822227f270ba114c8e19cbd13404b8e62990ed40735fa56b2f7489774d735e60c069663746c5316ff79242bf53bc199246ac74b4e8b5ca647cc7314c871b4ebc6d5ad36d53461a4cb8a00f8baad66c11284b6c7480115ccd69b047d74abcf07e935dccf369d9f5924d8c0457374885e6b5e97b340827e14656ffaf935400f6bed8af1f900c2cc9d2a240825af3218a88f4c565b70a09bedaac722273bce69e16bd1c93 (by decide +kernel)))))))))))) (s 97 (s 131 (s 105 (k 6 8 13 0x10b80ebb26e9953266fc1a1298cd1ce0cc1f34313aca57ba717e909b64b5829f2e9aed5a3e31325623285504a6c9ba7ea63892b2aadd997f36f69d313f52ae94c0e68189ac787565fa9664716d59a5c7961fd27962735b25c18f468d2e05e4a7cc69871654d19de6c98ee7653e68df698cb26283172ab2c1a2d2cd9639126af8b1272a63c9546b7da7c85d1856aa69c19568592e52254f3a71c0d62f9535ea60bd65c7a3ac853831913 (by decide +kernel)) (s 119 (k 6 8 16 0x4a4346240bbc9132fbc913c62a05f4011f31da0c251143bc91c09c535575b83ca20bb43883c4b508e047cf43134e7cb14c386488ede102e0656d34d58b76f6b030221a576b6b144631715026edf44086af0e5002ca9cac01c8af9557400b1c85ed42be4228754ecccb15a00476fa20393e5639061a054362d29de4ab82d628a65375b95d1b9ac572a765ca9aa0dc992a51972b85c9e92af5462c8604c79d2dcae74596ad73e205968dd169f765d094d93e3a9a7cd08ced42a32744339b418714ca9d2dc53aaca578ba8333e7a2b763b418620233dce86ae2a0ccc45332d948657154ac3240f9da950ebd0e4f8b (by decide +kernel)) (s 112 (k 6 8 14 0x26c574639353e0851608318b25afdc1acbd10fcaa9298a8ad1f858ad1ed5925c0862d39c2140cf22089aad2b766d954b527324f908c4a96418bc52e10aaf6b41a6c52a0d9f00cc1714c91cc382341a358a1cfcb1cad0de54095a619654a8745d4d1a2daa7d08e64381dad95afd68354ff2d56b3e3c5a02341a1cf2cab64893e646c97af1ca70fa11cc874b5b8d708a99520d04873b2c2b35118796d801cc1a19a99e49026b5c93359155a16f936170727ca05c91f5a0d5a0e55073432ca96f1870309b5405ad5d4da1833ac873ef41ab783039e30ad954f2cd0c46d1f79466a7a2d6a2e7016b554a04c04661cc32632cb50331af8b04924043735488213cc54730309ac4d4b7de439d529635833c7af2d868acf31ca93248964350aa94b0ac0b (by decide +kernel)) (s 126 (k 6 7 10 0x696391072b524df6beda1bed02cd29441da99166bf249b8e06a91adbf979686d704ed509b7e2bf7da02dd6ad216591e7e3a2ef21541c18fd3e9dad36a735daf95a7e993d6a39e8d7389a0c5ca4c98164b6c9a47315d8f549b627c988e0130b42c9712758485e28118b1e643 (by decide +kernel)) (s 84 (k 6 7 14 0xa1a1444b6e6b57c8d49d20bf595f654ffa3278db23902d39a10745ba9132f25a14444198ef68b790a437ee7c673680b2d42b91f5ded021939019f164b41895d2a133dc89cc1345bb721bb5c33caa091a993c4d0a2c0b24b928aa689093e2fc6a6da4daed02eeb579f34af090bc4b52a8fba2449a9a954b4d36db3d190d4e01181e643 (by decide +kernel)) (k 6 9 15 0x6592110d68929031a6c93470365650292e86896c9aa63b6f3258701865b2d092393052aec9d055d86c9faacc9196d5acd02614395a6524e29ca414f8d5bac931260b424885f16cad5422b9f1572b55826a961e394911074592416476a442e6d3419b4d4198de6c978522e85d0d659230d13c3955a0f474344b9cd2a6e4227a74017921f18b24e2649d70b3e685bad1239088c584c864925ad4440664b488839c8f0090886633a639350e55759b65a746bb44b5da9c59ba392679f07cb647048d52bc242c866a6b1402c79a2d32b0cb2f6b08490b31ee694f9aed5a72c779efa0f990ed76f1e5b74e2137315d0bf1b0d02a531436b74e842e09d16c902e50e6799ee3ce832419aedb58e60c21e2d4df00cdc6b93e1aad7b6353351e6b3419873466aa45b44f32ce6e1430eb9141860b6c46ebb438058acf73be462463e2c2b (by decide +kernel))))))) (s 119 (s 101 (k 6 8 14 0x327b243461cd0154f9454021655f291e41f744eb61a1340b09a3cd4bd094ce691605e125846bca316a23f490dd9fa40b8a873300f950c0b852bb1c8b46c4d32e49dc94f8010bb56041583cd868f008011d93a1030d1a1a533a68ab112ad4ba252bab1868df95a9759f201433c80d15900ecc796a000b22cd61887babb3c5b38f3c51202c8695bab250b1c8f31c81647e54bf2b39a9902c13a2460345ac34092b22eab (by decide +kernel)) (s 71 (s 115 (k 6 6 9 0x5752e4c4c948f5241cb8e72b7d3a4c9642658714ed6cf8b5871901a335a62b566e93049978b529c9a297b1119e561946e2a2582d1be466315a835972b4ad0b (by decide +kernel)) (k 6 9 15 0xf9c88150f838c8d21c06ad3104375639045a459128656637c5e539de48097223297917194bc8980d46f8b49822c0680da6f9c3244567a904d1ee48322c32442201c33d1fae5102251b091684c06e8da6c5118440301b94ac01a4c550f956a2362e791055cc9ab448f32689573a694fd275cc908862689a2222004d39ae6d7cb3047e04003488030cba91644cac06fa91321a56ecc1f000156657fa4f3a46268e5256359e44257f49e5399967956516d5ae41237d8cad468011d0fd20932cf2c5ce894e4fd29c4a8a643258cad086b91003b562e97e5644e06b34540157891c0329132b4ac9772e403048f14c14a674d0b5cde4c82315a45d6ba2dba2507314c46ea443190c16910d6f2749198c400f16a318157c4b174a3219684390044f2b44824e844d59933 (by decide +kernel))) (s 81 (k 6 8 16 0x86f9d26951ab2b209b48bbca77f108960364603f4de7c779aa018650f0973c054733019400219917a325a878529e8d3037ad106f96808b8428448caf7284d04348939d240894fc69b6882520064b2006a7321bb3857283c68b54f32250df8b43cae136541a8065b5484381fa7d27c21a6d4da748e7e364a5190078932557a52bcad0b05a8475cf2012b05a794a516d5cad42aac96c268bd312b22c79a0df079c58e7638cb0cd59397ad2c68c7329398a97187a4d86a9ea4b24dba14bbb0a9eac860d599609aefa1c9e24c856dd12acb41b61815304b3342f8b (by decide +kernel)) (s 61 (k 6 8 15 0x213402b8aa97e94e3578a1597b918c53248f8bd5810952f142bcbf144afb8520f550002063c499298231da04006114a55723750ce5660435605c0d5cc8e521409bc79914b026561369815c49368114b11c4d3521803193395a2dc1344aa32715978931096054c89d9aae805325b2784c802f42ab2b10a5a2ea05a129f2e84e719ca0ae2dabe6609aae20543d4f72d498d49d24483284a5c8d46808c88ca9094dd5c8465273c78b6ae198a89f28f29cd2879204cb54a744fb3d9a2695b6d4a620ca095d33c5a1035088604d46a91e48615c5f2c84a8728aba53150085d56791095cf221399e4c716d5bb3 (by decide +kernel)) (s 51 (k 6 8 14 0x3152e046659352a82c5ce84cd5508adceb8f3550ae192e18dcb8b8ce2d0a4971ab11a04a6a342be5eca6ad5b9680c69351ac43c9872e2cc86b72f51a9411a8d72dab46654d66a50f2996aa57dcc0f1d9e92a604fd2956592e50255d29ab1aba2e06e282c375218260a98133c8a801198c78b6678889165a178c2435c90e63460219ae43bd000600b04d376a09a04dd9de479917035b6b578a979165913 (by decide +kernel)) (k 6 8 12 0x8c89edb4793cec6b5ea37405789a6431882a6ccef3d94a55664b2c86a152654c823e531b91530264b78b4f13559b934db1930259cd9e62b5abd3559938acb6dbd91e1d321ad5f64c9d5713333c883081c8abaac9cc2a88d0bece8021e51604f97d27443e88c9f28f0abd120f94983ca25674ce32204f8ce5089e74b79aa0a69b42bb9293ca749cbd33452345a6411a06669b6a85690d6aea929bad1e6840b50b8bb2d4685712022afca3ca2c894ceff653b (by decide +kernel))))))) (s 101 (s 133 (k 6 7 12 0x5913827cb4187853bc8bcd52cd4adf980e155227c19a98fd2012886eccd7ef750021c74952796e9c1cedfa106349a15c96896a409525276384a902496bf312c8605a8d82255e529c60b41416798802c112cc779248e442b33a755ca9590c79acdba0aad6d7ba53bb136546183a7690e6a896fc1e55769124e257a3 (by decide +kernel)) (s 112 (k 6 8 16 0x625aa0f8942e976becc0023512586d6b5b661fa5281d2ed6c4fd2fc83813a90102ae042081ba80f140bd56004a7d291e41f342c09a0d1512e4236361a4790a405a566a23d241c08818006c016d598dd50a62b610096f439022966344854458f0bdacab654619dac77f18ac3900b04212e06089e0c73f143646ece8682d5b031be185852f6bbcb0d506c216a581704c120edfd283528870306c229790d8017aa2312dc21b0dac94015f4aec55da12e410e82aef7b0c342ce9c25d2a5b0a0c34ea89daf65d865f6729b29d704d564874fb254a7cb0076714415785ed7091bca906ad50d2b7571cb63c5faf2e16a2d3ad4be846d5a73 (by decide +kernel)) (s 126 (k 6 7 13 0x45afb5f68d73982eac03f96cfe32ad4b25d5cad52e3b1aab44dcd5992b8028272a62c00dab8456e562b7c6ab6209b0e555bd2bd25355b195f67478eb6b730f83e871bad8d003927d9627640beab730f41b0c52c0b6b6a005596da4d2a851ccc4e40b3a63b74e040078acc87cae25698d3ad4b0a064a57de559f6609d167350808010c169ad02cc743 (by decide +kernel)) (s 84 (k 6 7 10 0x19772837501928f725be016010bcb748005b25ea907a32587c68e96ab6b4cf9f2879e29ab5679825560592d521ad6ade6b3301d8e55469f12b6592533c5605524dae06ed41364f8ca6ac97ebca8745bed563ed56053d5cad86e8abd07aa0305a84028663 (by decide +kernel)) (k 6 8 15 0x1891530d5e291d2b85810a62c0160942f540655b25c2522d5a7345080baae862724c55c500a41f41a851480b00acd1450bd521200b851e755b2d06a35a256ac019c0d53b7acd2a55566d5daab77095baa08104e8b253e35ec1550493d1ae4fbde649e365926560901b2a91cd028e6b4827634ce1031afa5a198e959419bed0123a50618cf3040163aad09dabed61f2ed2100aaeb32286b031be38188d4a31eaa76f53b249a0e8680f47d97db435a82b8b3c7957901c0cf294c21225ad42cc79de53b896d69354f45ab46ab02ec7cb62afacd800d5a343318e673e902f9640940f401341b07026e66bb7811f31cc720fa2498047474d658665b68473818128d83a5699e5818f3c27ca736b285a93751202e8374373010392333219d3 (by decide +kernel)))))) (s 125 (s 126 (k 6 7 15 0xfc95e6b24da6c913bb292744935ae169a54b3a2ac09aad0a6f25d6f69a9ccb2074a7e56b2af6ba1a14c2819f6ac16b92aeeab6284b0cff5b0043c92f5604b0096b52f146bd6c402268360f4355b0c33ac332434c7187a3a1b9c618731cb0312704d568faa1592957ab4b07a5dafab06c3fcd976512fa36b72219d3e5caa1a03a1ba3f495f45da98cb2a4b370b21993 (by decide +kernel)) (s 116 (k 6 7 12 0x6482a46a874d89a95e10568ce5207f500158e49bbd05604da03218960b2a35e5da51be5962415ca5d8391a12c8605bed548d597591aaac76e13374da4cf03d10e26d9e2a004b0ae470a9352f3a01865ce4295280674d9394b5559134cc2d161f3a0045915a7cd280763 (by decide +kernel)) (s 96 (k 6 6 8 0x196a88969122d10e26c059b63c66cb55436a9871649a2ec2139565259003e2ec6af97d517092db65ed10deb (by decide +kernel)) (s 136 (k 6 7 11 0x18a0019c7baa95168831824d91a32cc9345b4d9eecb64ecc29190deb59a641bd841d66990864cf52ea5c804019cce86d53a90e79f291056460359ac326bde6c91e17839ca5554a796af52cd6bb3c2dac18e59867ca59923e2c2b (by decide +kernel)) (s 141 (k 6 8 14 0x2b6089b6084df46ef1cf6a44f1803a703a5abdd41264c99ce52906d5615a0d02650292cc6c77c3e80316801d70b233a65b70a3b811ad96148deb21baaa76b74adeea04034aea6851ac8c2d52eb9cc800e97942b01259d32569be58002a9ac38266a44748002d82323aaf06aa1441928cc9685096f92381688f344fad96cc0a66be00a4b05a566e433ad12f36cbc9b436011ed999d48f8b (by decide +kernel)) (k 6 8 12 0x1f6aaf1641960e9360ec3088674c9361098ae0c5704102b154ee2a05cabf495e95fab2c0ec4b216a6c0c8674c86c91b6bd10cc9fafac0fd459638269b73b866c998d4e58136c99925fab1cebe2d938085572345a6d530b3c03a64b7cf01137ebd5d1bd6e9004cf5682915e44925530c1da9001542ac2a8e98ab0c56675583c5fa4ad1ab5585725ead9e54aa44fd6c680ac13c47411af590d54ebee40b06435eb89b67856c389a430409272b85e94afd58755c8d6b (by decide +kernel))))))) (s 95 (s 123 (k 6 6 10 0x65b197ba45690e72e40ac8832259e60963318659855dc8448365b114e56161c98a81e45c97ca25c7aedfa844b31893 (by decide +kernel)) (s 117 (k 6 7 12 0xbcc2864b845a57c4d97a22c542ea352f64f1615e2851022cebbcf291e95dad4271725ad3a48ac9056f42352f22d6b51aa3569ebbc91795be54bb65eac50f97c8b8979170aa9dbd598566b61ab31da7d27582dda53f42d6692bf6f6a56623 (by decide +kernel)) (s 115 (k 6 7 14 0x1f27460d9653a79b518ca74c158504266b618157725a973c02e83e601c2330aceb5a7aa048c6cbd053654632a13650acebcaf956bb02aee41509ac33a7793e0d302aee4427258ad23ca5c81581e1912ed468b215a3331ca4d5ab42ec92c98452f42635b33b5c59b8d6d4f592894f0d4c615893 (by decide +kernel)) (k 6 8 13 0x25426911d72a15d6b2c91cb363cadd2193e1130d189305a247dba305b6301a431182832142b00211b9e41680ec6034f89901b812cc78b60b96454c5133a7491061ab0cb569c569de82f223b1ce42fa0634662a275bed481d6e4c14a9a832d5a394d00a6a3189335023390153531a578b5645ab355d48b2000126c960b4db2c72241d27c3026f493a40fb599d508ba4bd7e59e59449acd2a01a959d6d904916a93a68371aa569289b911de0923e94e9a0c86f901b29419add0342cc0b6481c6900966331a24d7f298aa6b36f2b5c106bbcc13cfd498dc116694e10df6c3a0a9f4aa75ad6c311cb3 (by decide +kernel))))) (s 89 (s 117 (k 6 7 11 0x465065032941e7386ea378839c4d2a0276b6a88c4a56f0431864ce97ed4176c8511273f50ae2e89bed562734e79c10dc09032da636b1ce00ae2ceb04ed3a519392ad68c014d8c2c104ac0bc5c3ce447037c8511273f50ae2d6b (by decide +kernel)) (s 115 (k 6 7 12 0x5972f142cb1d198edaa93c7751a0b689e2eaa963332ef200eb5a66b6c29657a990634262baa0083972b5469900f0c0219795badfbd819ee424d8008cd6b7520637ad186e3b416ad602cf44b256b726752335ae4c5c57259332ce838032b7ca374c8172b4ea462a004b31857ab03542b54cf52f2bc4b2ad75402466a5c0cc8cc783 (by decide +kernel)) (k 6 8 13 0x1f942e74100f978a8787cb7cbb1554b11e0ef30b0c1245e8c13a7f581be4480b2183294183241a81e4331ba586bd08129003844981db90dd6c7aa85f54e9e2893a429ee4494a4783c544b904814c4847036cad18625199921c7200498ae770e0011e8e4982dfca302b22953af59d084e96ad19ee4125e51988e06891205e690499739126f5a6d6ada11ca81352511643acb50568881de56f02c56a502d6ac068ed76344891afd4e9c08005688110e5409288b31ab395a4527727da446304a50cb7512127a77501a43359183766eab79adb3e566972191118c3381d48624c0b34b289093daeab (by decide +kernel)))) (s 83 (s 117 (k 6 7 14 0x25701121028574367040eb6be659c971723d1b2aec22f57cbc107adcb9504a338b2552adba7dcf172380c9b1a1361a2b0ce4490564a1420f5b0d22d69e2fd3059a8cf0eeb8b03653e58d09acd22f2b748b1f6ab36b0c8b24173466395b5aac552adf9a8d46eaa55a537da540b559ed623 (by decide +kernel)) (s 133 (k 6 7 12 0x1d5d2b5e542c9047493a92f3f56a5556e9064800e315ae158239666b55275a0d863d48c9b8e4ef721124ecd52ea9580ed3200b21ccd3a04ad6209b832405d8c1200d439044a7512e74559330c92459c802cc7aa4b7ebf27da74318ad4e55493b9c65684862492b8c885a467a3 (by decide +kernel)) (s 109 (k 6 8 16 0x2a8162fcc76f16496127655a79409126a95638cf22492e50123aaff2eab4f46992e02809198d09ca5bbe281624c196cb8948e54c4132c850b32086ea632ac99a32a03c82992d2195a243448d12120c6f5e2795aaacd32775319578361bf445c136424c96b8d014c96aa90d57468e871c8d19c8021972418d561602569492ce9caf712bfe4c1d6d6aa494a7f35a9b59d379a3b76b56623 (by decide +kernel)) (s 93 (k 6 6 10 0x5983fe7cb5ce55256bb18e53877acd9190f43ed34e1cab11c2802a31b674014e5f29580c768ad7a4ac872a080ec6ace73a00856a33dc49eb21ca8100b19e4c2d60eab (by decide +kernel)) (s 141 (k 6 7 11 0xfb456a11d2e0999e680070042381824eba3a368082b8cf2c8deb9ca50466b55275dedb29193321b6d238013d115004ce4619900598dd409b2f41465a26c6993324a46eb008050162495a4db245ef0a32da9d0d42f59900099baa26585759fbc03d68cf8b (by decide +kernel)) (s 61 (k 6 7 14 0x2ba115640c16adeb4e2cc4ada64e051dd469573a762d335a032be2f956ba324aacaec6eb60c684de6816d6a8309323e2d86ed654821eac831bd76991952a056346cba91d49c26e2d560c0e00caf8b440b8b68c615f2bb029540a464932253a956ebc7a335ac96b2f735502b15bf4af542a471e8cf2be59063c1bad51a8cc574404a729527e72baaaccc6d623 (by decide +kernel)) (k 6 8 15 0xd926086dba3a1a1910acec67910f356bc19adc4c8dcb1327725af54d2009985603af8b9515b039251b5494f572f3075f13bcab266c9baf19312474c4f8bd5218288751364b95b0438aa9698678f51a9cb190aacad36b6d2ad6b7cb962a27c4d0123b09902cc7a4d36d0daad264b5298ed4e6498eeb43085c28d26307c5c5305c49286992522756703550234933b1a6d5649346db7972b955648dc966ab16beac8cadc8eb8cd902e1cb215b0d6be2d19953 (by decide +kernel)))))))) (s 71 (s 149 (k 6 7 10 0x63449b4ce0932516ecc324497ab73a00d327a3b54440566706c7e95af488caf0c8856745ed7394e4ab4d442b22319d3953064c9990dc0e1b6bae0ecb3ef88042e936c936d9e54c999e54f2e6160c6bc573f582e0c058a1a2e04be8db53e78006576b67d00255c6b4d7224099198c2bb50bc596a5cd6bd2d0b3856574b290270c91b930f8b (by decide +kernel)) (s 143 (k 6 7 13 0x1ea4006e0965127301a0923c284516d34c6034410c1a4fe15665b8ad1695e0dd982494038326a360887716109fe55b9d3a9a4350609a3d6b0499049e0fd347ab04703c6c6a91384c6284e950e63062aacb54a623a2f6b654be5bfe40688f0609958d006427b2646c049a2d4a9669b63ba2d0e6208b2184d221158dd48ed34062b48b31933 (by decide +kernel)) (k 6 8 14 0xb6e9e15590344c33f303155af45b0e2ff345c7c4da2b0a5bad96434c4774e50e568ac6a56be5716c395b105e5559913426eb5d48ec049ea9133a78a73f26464e15a31458289732a261c5e0e729c75b18913c68b566eac1cbe30c2dba4ccb35126b9a2f8b0ad96c71e4158b5f572b5a1593d831ba851ac821b01278a6a9c21c4d61b2d972cd548ee94e72b61724356644c99ba68f2003369800647490a3cc90cf46434c8435d4c7890d59bb335b66775a23e8b12c304cc8b (by decide +kernel)))) (s 59 (k 6 8 14 0x2a27c82226708d2642a24c4b927e6437010110c908f1e380324580862a2312e8685110652b155a723070f446089bb37521a833021d432833020cb7cc347856eb834da45885ac56c11432259b242f1145c9605d2632804884da6c95a802024ce9baa0151278345c013f128ac11c0da6a1cc51ed37d44516b5a354192218e81968e1e07a89ec086a3480011893dac11533b4d119978b2c8c1ba90c49933b521552475a69927e6d999af5e932a62a25c96ed2b37274367247d0f5daede2332de6ed366548ef5d5644d46a17b58208da6b4d90433a72cdd55bcb088a34ab91289a8d96e44126091f1b104c123ab332c99b53 (by decide +kernel)) (k 6 8 14 0x5699056d519312eb2555bf301fa88151004f12b592d92f13eb55996eced304856f0262b80c1937541ea63aac0b84419eb405cd304d46c91d36c9d300832703c60b990cf4dab593359af9262579b76b9236d94b096704ff32ccdaccc3225df32cecba4d94ed52df2eccd6d9e7990a5bb02b32c55ef756678a2449230adc9f16ea05cb204bc939361a2a0586599c5997f979a65913aac16619351a9ca1b9b539d1345a274eeab24c09da74bc13d58606f361539cb33a6e910cba335900463327091638723292d3be6d215817559a63927e2adf2330c356be2e8322b239ead622b32bb531a13d4c771591b0b15bf759668c3a7cb8a659adb259e24a523e59024630af8b7da69e2cc88b6e9978830b404cf2628804826ad3c98626b5c59964cca9b53 (by decide +kernel))))))))))) (s 103 (s 133 (s 115 (k 6 8 13 0x236a1e36997f972635e33234872f5c0865a26d6e96247264965fabaf047a68a9688db95f5f7392dabd5d50ae8a15ab4d8a599795e28518437cee8914bd30e71b7bb81361a034192d006792403d70272324e5205a3560dfbf5569b0d56ade9c28378f8c6afad06817de8169f7392fabb5b8b7b874ba513a543b9051ab2bdad3c877ee654de9de72bdad72624dd7827373e2e99d106ae64699caf1ae587dcd66dd1ab92e0b (by decide +kernel)) (s 107 (k 6 7 12 0x1a6f515046c1653e0e9ebe3280400da6bb3851145d405c6566804188e1d1359afc22e390155d5f28004ab0dabc2db8483009cea9c9de40e1b5c8a302ca70b92223aae1bd345e6e914e020b09b9422393aaab1270bb73ca8c09d3621a3d46046ad403e53501a8aadf98e5d30ce86a80e589cc86f900824227bb14939d570ccb (by decide +kernel)) (s 83 (k 6 8 13 0x34f54b288abe51d2437cac4128c03a6c017f9725ad1e93b4b146444ac97d4c563957ae67c951769b5a5b543d3ca60c9393b4ad75705a73070e0b12ad967e58325a395a54a2d298327b12a5e88c47ab24acdd18062ec68b2019184e564b7532e59acdd127a2e84e19745a2cd74ee7451a74c266b742700653ea82df99e6408b5e5e5c1e46cae7a24b01638da0e87af74e09dc56517e9017405ab5ab34b99ba90022eba29d392f4976b053e800b5c17c3 (by decide +kernel)) (k 6 8 13 0x15b2a824fd2aad16d274e08434c9b2dcda4482664a6655eaa173480d52b5a30736f97b92a538100b1ded842925c2d564b12804f868ce9faf95885c163c9f9b2d65420100b1f0e09baa9c0127c80b2481e4951ba80f4be5f3ec71b4e9e7fd23347035ebf7118fcd46fde0397cfb1e8e1d56c5a65e8c88c1354a3181d3751620f276e199005c22244928d56be50720400f178f27851191d5783454e00d0ab73bad003a62b4fba2a97a15955d8fab3481d5682b5e8d396961bc18b056b4ee2914b8d849e2962d69466375429aad925aae72c1668ce988dca495a4e9ca8050b588dca02024b4e664e0b (by decide +kernel))))) (s 126 (s 125 (k 6 9 18 0xb5aeb54f2f0db55cabc6cb629a503680cd5484685369bc2b992736a966586da1ad64a02abc5128bb668bca1978ed3da3590c0252e9d2dcbe281b5ebf8d398aaf7d105e729b04032ac53bdd48538780a921af355fac94868cd79bb92c957abe105ad604c36f9e289415fcd0cadd40694ba679211b629e34e62b6541a680d56d04a655e6d33d66b0727334a714d2a7658a95785b4299913159ef00a6d0f86b5ed6bb7391c8a3ad8e78da694de6fd5f05ae53c0739c32d88a6d911382d74594d45ce6d37ab82d65340729c2f0639c2b3f0e143481602078bcb4be3d1cb314a9ebc1250e09d2d12777ba65fa9b6e248274b2c824abcdc2e59dcc49e3d5b74018d3f4f8f5202bb4c3690f1e17ebb44aecb60bc61ce527b487caa307016b65b820a8715dede04b438e64a5a27a829993 (by decide +kernel)) (s 65 (s 88 (k 6 6 9 0x113676ca9f85b545e2e1e898b45c3f2d8e2b459e00e4df02b0b6c8ad56ec5d1297b50586dd582726bb50894a2dab (by decide +kernel)) (k 6 8 15 0x35486926deae66c90d3f4ed7f0e1ab7db0a538acd38992e06da4c99a409c1729125bf0857441192049715d2c90d3c4ed353d74dad4b5b8d6a325777e4970a5c0202208aca9c539ce2812569904cd264fabb5a2ac4f56068826ac4dab5b56aad5ecf1592d6a2bd5c1a172031a6cb1407a2a100ac782f31503e4e8e2999739a5012434cc6b2d5a715cdab95205deb915b9345b9aa7af00b7da84cd264f12c4da32416a3608798278716cc95c213d0946adb205e2d6b8db304c69d17ca88110d1b1c2c0c56c13ab6ca734001a7aa42170fd1c08ac8992a053d15009613409b7a9673876a13252c39c2e2bbecdc1944257c681c01392ee6faf9331afcf1b662906d95a41296c56e3c2c568130f0dbb580d8b (by decide +kernel))) (s 75 (s 101 (k 6 7 12 0x3f3a3ea9616598072e2b83e895c00d1c2e5107c80e0b74a8c1af5a0ca9be4abc31e6e510c2e95448d57ac08068f89dae396794db986d5e65e53608c68168fc65340928a9d190dd60fd0bc018aa0c76b17ba4aaf10156e30268b9313850b2cf9406d594eb98e659e724af106572a81c7cba0870af3400ccb (by decide +kernel)) (k 6 8 14 0x5aab7a2a5f501d022639ce005a71ea24cd3a5ca24dc994d4069d1a515945caca89189bf0a6e802d292aacc8995385d2b043f3f4ac966ab608113855ef45bcd24997f956613ca517e7e8cf2274cda98ed006792578ac12682a66b70e40c68130d2d46d8dc9bae330b9ad7268b23ef8daace66e8ca9a8dd11b56ffaccb9672b476d96a9b6e84566832e8b6ad12436c20cac76e14acb3f1d2b52d6d1732966e33db8795b2c2268ec00c69ca689169d1584ac5d58f4cf2acd2e2bb8d257002cf0a313a024ca9e26814fe53e7566a8d006f4c9511a624f49c9d292bd71228d668529689cf2872ce0b (by decide +kernel))) (s 145 (k 6 7 12 0xb4d1e69d2a6ee4c26ade44e16e8b9be3b85565aae93937cb072fca54fbbcb345a2dab1cad157b58a1575512725caa8b581b93958044e2bc4c9fa515737c526c90769d28a71454f9224d54ebb545393c4805a8a227d5aae1f79529677901b7745cda0580b48041d732580537cea3cda27aa6294b756ac0bbc80c09a2e1f8952e76a924b2489158d5d0d8b (by decide +kernel)) (s 135 (k 6 8 14 0x1cb42d3d5e24a917b50d3132a54fab8a7c91a7a9081a15629b57aba0846d6a0d22a29f5665c0d15b4c8db24b404e0bc49d3ab25700069a2f9ed5c6b515c6d3256fc971f801cb430dab5b57791a4ac08ae29b931db15800fa500b5a31dbd515032264ae1abc2d92c9503885ae785da612d5cab885ae78580ee6ab116ae0f79b095286783a1b174952208b4e96902705e2d318bc10c6d03a6c5d2890514a48c869cb3 (by decide +kernel)) (s 55 (k 6 8 14 0x637283697365b14340cb348ac1ea6820f3b8dcad95ab076ccc6f9cb941021331a3b44b91793a4b371aad8ad569ac443d2a26a7c962d5ead56e0b0d5c96a923d1690737dac78ad1a6d52ced2a4d54302f939b488c5d504ed6c5268746acad536b05b13a817579b4ca8356acd76f24e9ad156b54d3359004442afa9c703c4c1298a954b8f125587f8e0b87c381a64a1dc08fb64beaff2644a57dd1e945929d7ba4b36ad5205df30be30b626a973f86ad8b8485a5c715e8dc6b8d726a96aea821a0930dad4349668b6088b60985bd35317291222603 (by decide +kernel)) (k 6 8 15 0x19b446d1314b089a3f55642da0c584da2dc6cb35188dc51262ed345aad1a354b381a44c0b09b15faf32725ad62cd32cc894b476ad1092be3ba6c7aae882c96ebb4d83ad7d5aaa8020055813e5510154080855e9855ca8162547015409450d130b9c8e0132ad8b45ae05284ac002705b1369b2c6ae4b00d324a382d140b462607d5929e6064aa354c93d00c0946c1d40150d8b3a72994d16aaa00416893489375028a7d5993253cf85190d960176b4e854031a75fb (by decide +kernel)))))))) (s 84 (s 130 (k 6 8 11 0x35596b9396111181351364472272c6a72a9b4cb4609233a4e4c5744b36ae26926c640d6893f5212912b1f148e26b979531ae446fc5d9683fc993934beaff36a0b409d920e7255e5805e26d9723fcb934b82f97948995c4d8229b04f4e5224d557904b5c8e56cb08397f975fae0b4b42e1d06798da1aba1f9e16990db03b0a4d55f96742a6e746aaa7273b45b86d9dba36e70a72cfa0cbdad8b (by decide +kernel)) (s 118 (k 6 8 13 0x9484d73dc9cb394abf299f45aaa7259f2c30344a73226d4f97976b88cbe5e21272a67d17197272c6ae56e8a4a09103c4bb375724024daff2e4e2e0b65255a1205395a4a9c22013419acf247f941a335b8991cadd59eedc026837669b56f124a64605bab5733dc9c5f569b5bb8532c4d320939e7037f3d5e105325e28ef297a6236c849b4dea5ad5582f0cb91ded22392cb68352a645e196e5a17cbc567f54a657ab2a729ea42c268edaaeaccb79b0c72789324ee694a68444e2b (by decide +kernel)) (s 120 (k 6 7 11 0x125f6f53c53e6acb3bedb9a94d59030aeb9122e6d9f4e5b256b8a2b167c955b1563e4ad317d605de56f126a8b1cb5509b63a4e16c5f8d532b6ca94898d309ae422456135726c54e1fe36e6a34cb62c336df39014bc07725b3e19aaad22809f5683 (by decide +kernel)) (s 110 (k 6 7 12 0x2950fb06b79235de7aa2b8b65f1f5c91ad0b95a495262f162bb1816b9c2b0a36c7d66b22c54d9a01635e8d026182e121f63c614c93e1805795bd5a586d72456694a78563162cfb289ebc4814d94d9239cc110f05566c59258781a8af072b656c57a4a36af0542d8b89a9961d85641743dcfd2cdfa1a364172b62f94b920b9482d0272902196e4eaf8b95a4424ab0d8c5d5683 (by decide +kernel)) (k 6 9 14 0xab68fe221b0539c186deae2e26aada2cd685272c5c560d4b1ac36d1217894c175716cb78a880b89b9790de2f1c4da202cd98e659cde5204da43f89d8dce5287f16178391f678b2f6ee2378f0a66b5b90dc0983ecf150e26e90172959a850592e5516395a9e013072944813abe2e464b683f36996817297232d8aeaf8b167f588d65fa42cb6d9f797274296459ee461f16c9f0054192c3648b287d745c4d3e7678b2bdcd0e0b0ad66aadfbd3bc1789fbf1264ece06c10d0926c2aec5ed745b8d6255aeceab94b906bcad8ae52e482e52041da0432cb6811c9f57c5a0fd2c7aad12e321440e5e15a31b85b518b4e70c832f495762e8bc5fa6efe146fd60f124b4cb41bb321b67f25a8cbe4b53931db0813aaeaf8b1db899e756d5037a9a8d414e56e978a448af149254cd68935364d56c581763 (by decide +kernel)))))) (s 98 (s 125 (k 6 8 13 0x44dc0e194875360b01045da762912d53f0640cbcaef6d29ad73348b3e1ce7f234f89c98ae8da1512ccb7da1b740d30da24e2ecb72ef6e29966bd59a76a09558735219ac2a97c59a60be19a486c1334c2b536480f8b1a5972347c42d5ae8197a4f994025255e33294992d6cb43dadb3e072b5f59a7ef3e30c9643244b01f166aca24e4fd2b5c3aaf4b11ae4b2320eeb52b6aba08953c49c90b0decbc670a43282ae4c56cbc2e2b (by decide +kernel)) (s 117 (k 6 8 14 0x1390da3472739e2b2dd3f4d982d18d40dad489b67a33a26c971b14d58f4e7264e26a412d7c31cc4d1a2332aa0d432ef3854b5ce26ad0b3e3d287169c9caa81db45f8b09b05c16bb2cd657e958ece16b5665b970b9de1020e64ae1a9a6d6a412d7c745e1b57921c581197cbc481ab87076c12d765c8e7255e99e95a566dfc4d4e1a2a120b2514f11f314a536cab36af4be5d0a982729438a459b2740170d0d66e802718d324a9686ae4b (by decide +kernel)) (s 69 (k 6 8 12 0xe35a89269e3e0b71bc424e798ad11b558ad8d0d5eaf9687034c568d20b92d171e479f163fc8d7256af8bbc95e433cf821c4e20b72c72b7f1f0a89350e093e2d1d1a3e58d36ca70023d5f18c344839f1705c0d3a717568381aa982daf55ab11b559abf2a680b2e1c126afab8bd2c5576c294d38ecd9289218aad1f106e34679c1e283851c2b06586eb5e0dd2c2cf28b83601cef343e2e2b (by decide +kernel)) (s 61 (k 6 7 13 0x5716ce84ef31567e4e0d46e9b0400be4e8ef234bc8716a2b1571a5cfba9090b6a9feb2da836a7c59af1ed5f822b5713740d30184d1515d1c568a000b40d36ae49576a7e60b6af324ab572a34f8725c28955f6053798ab2c4b0f614779b21202e122403fcc520d1c8d8629e46a891d9ec94229218e14b4db27958ac4be2fab (by decide +kernel)) (s 141 (k 6 7 11 0x8a8d1c499dae554716d6530dba3945986da1c97ea88110d176a0be4b568cd678e48c8dd7e88b74bc2cf345a64ca9b53a50e3522b4590250b3cdabe2ecb31b64a71502e15068fab (by decide +kernel)) (k 6 8 15 0x5a5e6d94576ae14e84d029e2e0b2daf364bead2686d7e6cb6c688ca0a24942e5c7ad7a505f0fd6c0ad326d4170ba069b54650488644171b469b57172b0c81dfb571715d96f3626d96cb78faae1f568cdd24340b715e4e8cb99adf3c5363a18af2d8dc6865bc5ea907572d240644dae7c840c941a5e93e2da9eae89573e44cd5a41f168ce1f3ec4345f8b3543e8c69a2c295c55b28371a4f472a834b927420467c5c5765da54becd6e32dae625c2dfae3e4f8b78f8ae16fd71fa5caa0ecbead86d776e5adb2e49e9a4b44ae226e850b5c570aa765a84f93a33543c88ae2e29e2d95b3e8b993869c149aa1d164765f16eaa35c20f6bd246705953 (by decide +kernel))))))) (s 112 (s 131 (k 6 8 14 0x9234821b1eae2a0a16721e494dd9c2e2f976084ad627670aad52c84334e78a83556a9f3c1ac866b3cf2c936934b162993ea8cb52ec605b644fdee6b54a39d2bad92e9204b5d52f280d6536a839c2d51b3819e5081c361e5086c0e40dd47283f182d0ee6cfaf16802d53fab1aed24934a0d4baba163e2e16c9fd429eab2f135cc4f570f15968ce16c9f0b4c882cb058af0595311b25136cb1264b54f85a25ba6bbc964b78e39e2ecb32f5507570dabc41e3857903726a37481156e1629ea325aea906d0d4f15f2f02594d0279b3ca0a7aad03e80b3faca6c0ca6a268297e587375167de99819b33ce28961012852d97e3253efe5a8d0b (by decide +kernel)) (s 125 (k 6 8 16 0xe9e553fc7f4aaaaa5aed5ef07200279aa8ac052ccbcad54598415c924394073cc49a644b0894096f64a7352c54015ecb3dcd8246a4bf4059138296b58131ca3f53cc48d8296e2de9c52f6b1ccf157c84b1c91fcbc29704d8b34ee459fdf4a0305b1cc5f18704bcbd2c9300066d33c08aa41556b02f2caae55e400e7ccc925348701b9e1296cae3e9068110c04f325bbdcfb8708f93659bdf0bc6004bada1c248b75aeaa1689208066ce46c3576c052ccf5db3dc499a78fe400d70acbc7a5c29b336c2a9ebdc09d7226b8b2cd5876cd1253409d978e957b80e46a3 (by decide +kernel)) (s 101 (k 6 8 14 0x2ed43c6d9a29fe5d24d2a5fd68b4e90405f16317cbc5fad39f0db2a78deebb952feb6c8178202ab35dae341aed21aa4d98953d09ee40bfd76376649248b32591a0db60d07073f5b02192416fd496a9a48b052a5fd6b5d8e93499e62449167e58164b8913d6bfca0db60d0720b1ca24ab52f1429f590d06db038872da149aea5f96d9123542f951cd0695eb3669a506b41a8cce1b3567f98ee27c36cdd4d9b8e066b6f32308581ced4d6bb385c2c5835b0d1648366ead9fa40ecdb385d8c064be92ae6457a0d529cfae8f1ccd71cfd6836d94a3580750e6559ab0c8649ce48d120264a810be16d9fab2e9c01d8f1714f9af236a6448a9a0d768702b9ad5e7f5f970e11a9b207b991b8f6b (by decide +kernel)) (s 113 (k 6 7 11 0x1105ae4e2d695402334fae2c49e2fdf1346b218a2435030a60b8429166b34860b3cc2165081d28b2800e17c09052b5a8e4b81a8e166c60eb518ac5ae1aacada66e3786a3a50a1ad1ca8ecb5e70b78fb3d4e2c760e429c4d52fab41e2db03800d40907e23501f570a6c85a55fa986014723 (by decide +kernel)) (s 89 (k 6 8 11 0x30d61aa35585bc5a9669e2e521a916d520512e25c0cd3630a7f913c2961e6c0e1c42cc52fc46091546ff2b065a96c974b0ae68952c48a392c17ca268b3a4892971ea35d9d8d320305bc744896a344965a8f4b85b0b6cb53e278f810b719c316789e0a731b637666360f0dec05361b0389124489a8cfcb86a5a0f73697658ed2a302fb946c68d7751d97aa14e16c9e1c44c1eab52c530215828f8bf2ac0189723 (by decide +kernel)) (k 6 8 13 0x89b134cbc49d2a8c9259a588ac02e69a3d5864d152801d955d2bb14a8ebce2d068b55805ce9c4397aeb555c8d140bb1734ab12955f1696aa2b4576b32281268abdecf9c91341b0dc25e28d2f36d128ddbc89c8ff3a48b2396ff9d27278a24879cc8c89d332ae95466d46296cbf48a8cd6b93d12adf5509fd1adb0a1868a67c9233caf17c62fd66992a163f4f976a0374ca688ab463051e97692af6932f9615472cd76f853d17236ac96c7942d5192d8d5f001e9c8d16c78907c4590bcf57ebcad86e122787640b582f1c994d91b7f029b20480644d07094d1ac04ade2c498d3 (by decide +kernel))))))) (s 147 (s 101 (k 6 8 14 0x3ed6c9b159ee4068edf2cf17d283455992f516a3895f6a59f9629da4cad6540c9546494efb951de50be51b206ace0b51ae902cf9caaa14e9659899628db9f8f95b80309a27b70295c1ca9f8414125668a35ceb6ab70a69ccc6e32b9b5a5107a3e5dee9cf2f4b55b4d04ac2d1628c08f9c3b7a640b8704db2b4fa6a8a45b0e562cc2d558be73f1b27686c539e6064ba3e9a14bc9f34e72b706f0d9805ad70b593858a459aa4d8a7dad66b5603a5873992581b16b0094ec789839ae8f12e402f9713034a74b439646a09a25ed6635332b07026b5ca8178d102d1e4f878913f4e0186894802f03b489017cb3df960694cd6e28940f8784d129ba361a253c02e07066643 (by decide +kernel)) (s 109 (k 6 6 9 0x119909c550119909c21f935324ae4064901e346eae3b4f9634cd640d25605a54721f9da56939c6d45127b5c16ea6a05224ba4c8dadd294dab (by decide +kernel)) (s 93 (k 6 6 9 0x8ca08a74b854f520c96c8e162b81c65036600142037a6b449de204af15d8c52cc14bb00a045643 (by decide +kernel)) (s 69 (k 6 7 10 0x354af9cc92d44d12705fe60ac06df2d161066992e2fab25ca8ca001bd774c3c5c978340fc78931a78345718e58ac96d5c2c1c8756ae8804387aae0d2434e62361d3d540c84342c694e2b (by decide +kernel)) (k 6 8 14 0x95e255d163486e378b92cf32226c9749b29241f56492afa24f1af0c9f695a24c32186f4f8b84abc9fa38dab563eae26bae52b36fe22a6b911afcc9234e1b8de2de6b8de1f115392c46951d60fa387c4b5c172a424fb29583c36c0ec5a5c8861b647c3ea1581a38e9c4a1538ae29a8dc26dfc4f5cf20357439f23c6e2728399ae35e9f1765c4d711372b478f91c4d2a3b759bc42ce26d9683eac46c562350ee783a2a07380d1aaa050fdd72a386e782e4b4670b79d1fa62f6a21924d8006bf17c96a238ac82afc5d97695aa107b5f3ad4a5c6a3b4a2ad7a3bdaea3492e191b970a3b2f8b4ca9cabd0dae0b25b05a129d5893 (by decide +kernel)))))) (s 140 (s 114 (k 6 8 12 0x725552bf144d167b4f15c9178a46eab4dd69929c29a59f39da236d9c8b4d57d6ebe5dd4cbe23e6abb5e0b25bb5cc6850cbe252f2b61acb70bf2f8976f2a25e254b9563f4b0b6e7835cf0daa515e254baa298b1672b144455b1404cd76f63f4b0da7c12d1d5a9053f1e0dd289bd5a4dae29e1489b65b5365aa4c354829d5c96835d6b524e7cf164656ebd7f1679f0b378714538ac09b4d45b048ac5766c5956168364e9763e2a16fd1a9f3bca9725c2d2552d727cda9b2dca64b171555816c35c846c8e9543942d63e47a5d4d823e6572994ed48d56bb325c2d0603 (by decide +kernel)) (s 120 (k 6 7 10 0x9b5cf92f38b7249f1c5a4c6b17e351da42969a4e1317e3fcc52d1c70345122cd50e5d2c57e3dc5b781159739cb1388c83902530abadb241c1a7e975a34b2c8915a2e2459a278eece76c00a63952fab9cd6d56fe189c531683 (by decide +kernel)) (s 117 (k 6 7 11 0x4aab4d98b729a64e5f06cc171558645a6e391f2d0759262f1fa4f943c30ea69e7a96cc69f6ab1d8b4dc6a33cc88cb10b33cd70f2dced22ce828febb55da05dcbadae36d9e2646a375b6ea5ce60f1a630368d3876abcd8beb0552727551b8ed364fb469c7e252ed76b36683 (by decide +kernel)) (s 115 (k 6 8 13 0xfc9b2324a6cc59828922968b983c48e586d5e09eeb4f8e5b0ed2e46ccb9aed5a26d1aca699187a9f06ce476903eb853429d0b56e7b9b4a965ced22cef327d548feb9482de1a26282472457693272357f98a1a977a125e285382d3224145244a948fab81d2af287552aab08661cff28c0dbd514c6b05a6489ead4badb4ac372e5304e4ea3668384481c65b204b65a80486ce56baa169b519b9603 (by decide +kernel)) (k 6 8 11 0x99512233210b45c290c582805a49c9756db363ca909d5ab51b8ed2a35280246835696a8cd5b8062e2a1e4ad04b11a8752ed2c463647695241a8dc7034551bf582d56e9481ea4d988d01c0d62014351bbc1bc144bb4f5ea5ea402072d52d4eb6ca2b64af186ab362cd6cbab51b8c964fb92e6eaa5f5b2d0f1c971a8d170a16460342f4be4dad75b15bad8bd46c3861a0a3639f3c5d4a072f2b006b0705e4896e45cc1586b9683258bc688c1221297792a55ae48189c2c5e2b51b8e56c511887a9a1ca4c1cb8004b51a5ea504ad51b96aa01431759ad5b16ace0b (by decide +kernel)))))) (s 63 (s 168 (k 6 8 14 0x3a792c44355a2340988d626270465b1e4e069eab82115a7365a3f5321c6ab62bcb7574b0aa62f138b25d5456435cb162c576302dd28787cfe4d8fc6535a90469625531773506f8d6a2b21fe5022daa36316acc9556b5305b54641264a6c8adc7037dab5495a6236086824d73d7a0e924aac5a026cbe7127d313844bfd556c58ac1213e6aae38af461b4683b6086925b8d8241eac148c96bb7c4d5616c580c26baf0dab82d348938546e248a1b24e80a9b920b5c890a6a0ed2024634dd6049e49b3d79cada1c57c5aaa300d690c498ac000b7a2b555b1649f2255a819a6ab088715928102b8e16074be7a53e6a7d2b52269f7aac6b25a1cc86c9706c0201c8d0b (by decide +kernel)) (k 6 8 14 0x18b5394c81b04325570c96da5a6c8d03cd4e19643b4b2a0f468b6aac7d58a5392a43742d6ac027ab0343f38271898ae8812ccdba349d9f7b8fccc6d0e1d56c5aae8564ada24e6b36999920be550c7454e58ed283cb74d801b27c005ca0f4634d924b0481f9ebb74807c041b0db34e6435514816694e763458105bed20d350e40f9e8e2b81b0432550d0cb2f05faf220fb60614e06990534c8104cd26447aac6923348a803cad755b161b5f6ad40c970fd5b55ad10e2b42d96458a205bc3e55127b3f8217f98a4a50b3dbe1962995382c544b99127412b0e29d90aa17f942652a705c56cba2c7640634f8b (by decide +kernel))) (s 130 (k 6 7 12 0x6af144d46fc36a05a34e26f044d8d0d58d24b45e3f4226c7d5c0d6ad5f21a6e4e53248de72d43472729e3c499ae8512179c16e98264d8ed2d44b85e8d8b25be4395a68e598a5c965a7cb253c58d2090b (by decide +kernel)) (k 6 8 16 0x14d3e5ac73a3eabef0dac355b452c1a7964b478ef630dac764b2559959e559e3b194df3ab259e5e9324ab751bf7b0a2dc6f964b95634e649a264f863e5b8d3cb3c9f026c950f192d92a1f5d8c0b34f85602b0aad46a08787143962fcb51aab64a2a3bf8c36ab32bb1c0d72871cad209ab1d36086a9e83749733e66a9ca27da8ad58d24b64af14ee5a0d5e377550a604c596d55a14c5234ea62507cd07e3d1a2f9f410d251ca8b25af4b967d6fb4a6a9c6b2b59a8ab5ed410154457e3819a633a515e344b925bb1e8ba5dae94567cfcb42c72a106c0dd436a9fc70232a106c3b52e54d44a147352f52a423780b30e6235d40a4b51fd6eb68befb4b978dc6c57520f4629462e5d69f394f8ca9b26a6e5769f18119689e145d8f8b (by decide +kernel))))))))))) (s 109 (s 93 (s 113 (k 6 7 11 0x366d6b8a4bb301c2d45c5564ae0ab5ad192d3a354ad3aa181206aa8282d5ad3302256d94ad4d081b65982346a34aae8a344e9580df9b8d3a255015acce980415a954c5ad168d00875a7399ae4a5410a9784e36d1009baa8d702320080d00536ca1c84015aac11d0f6b (by decide +kernel)) (s 95 (k 6 8 13 0x85bcade4352f22dc18e568beb8cb9c07cb4343881c8d52a4d03ae53425365c8f7014c4980d03c038a063f2df2db489e8ebb57044b5cf6fd3506f1cb31ab5ac2980dc4bd6e582b94f704a70e844a5bd18c87393382bed81b86672ae109d2681b36f8094c5a1b798d7687149c8878a24e33a7e9200a63d02b468e38cbd322d066aa46af4a4dce137cdbd94eb15a87726cc85f9ba68a7985399a89125ef4c269d604cd234840b288004ae098907074ecb2c893e906deb7ab266ede754c4af1502b0e9c128623 (by decide +kernel)) (s 107 (k 6 7 11 0x42ea4c7e94a05723618e93e5c2e374b80af0b2712c10ae24d5bf301ae4198b801c2d77118343cb7678c3e5b83af0bb9a1579738541a13c53c982e68c8f0679f0e3d52f0188f6b64a1fc5283103332571277541a1374f88ca5106f592825899c5200d16b8c47a3 (by decide +kernel)) (s 83 (k 6 7 11 0x1b683b5c023d2644e5290047a344ede944aa2ff223cb9c8575591b8fcf96c340a176b8023e574c82662a5cdacd443d1b006633a70a59a2d0e169ba5c09364f82e00d3b891ca81025f803449998cabe575d1807efa942e0b53dacb2b4ea201865a56ace1681312692270fcf6829d26b8043ad57cbad382291faa5fb41dc06bd59332eab (by decide +kernel)) (k 6 8 14 0x5293785a21d3754104e9321e6a50cbaae32820e04fc0272b458971c9c15c29f8520018e16b96ab878ad2212d074cd66ccd325a4af6a724c12f39262d674d529c2628d4e1300990d523f72641379a9c261d351b0434bcd2e5012674f6b2a6d93573e24018ce99a4e939826236642da004322674cda9cafaedf55e2430007c80d7a2cdc33474913e051a004eeb8332f6b85aecfd70688c15cf6f764f305db98d3213ed74325a85f12877db4300f5da88f12b36a8cb06aacbc1c0d54cf5cf9eacc99a56e9f54bcc6e2a80e937d2874270804be0845bd68d16a5557a609b65eb038027037db54ecf14aa61332aceb (by decide +kernel)))))) (s 107 (s 126 (k 6 7 11 0x3edf0e11408b9ca5c527a90270a58240eea97816843cb2c6b4502327097ecdf0e0cb6b04e71f9b564b4ae39cbb1060be1869ed0a6030670903a8d147c2160ae4a45197382ff3ea5c02827591e011732b3ca0f976a33ddd0b1e78d87a979a03acbb30504d16e00b04bd7123cd4e25196a3c5850a65c2cd963cc8b (by decide +kernel)) (s 112 (k 6 6 9 0x18893f3f58b7fc9852c94d680e4649018b3c03e46bce73cbb485959ad1291aedf203f68c65ced225fb39598dae1948f170b68bb8b0c9768d50cc6a3 (by decide +kernel)) (s 84 (k 6 6 8 0x3125d060599e7c0500a476bd961833dc92dd1ee77345d52a6ab4605af1076a77da91053b53192a0fcb (by decide +kernel)) (s 133 (k 6 8 14 0x6319f27061d614c396fcc065b4042c3c50e18e1306cd73f523d2648300bccd42965b9605cc592252a401b97f97a01e326ce9395833e2d3280023e40cdd992df212f94991aaaf4f9679f2a2f16d8e341cedfa2e02a9663c6aa8b15c72302e12e1b7d4a061fd6ad4a7a00cf29972e8b2c95791a77d962dc726c2e6b91aba05b2d4b31e668be299d03d3049d624f2e152a2f294bceb718f379b79c278f93937af4a25792a74b94e12e42c72624cf3f7a0d5a652e4d9d171b5fba5114aeab4693f8c5a355e52b31824cfe5996a3 (by decide +kernel)) (s 147 (k 6 8 12 0x2113cd9a1140e5c678f067b9d1e4993ee638568e352d1f1090398ed280078f2f141873652fce89c938cab95daf89b3e901f37572402c2e78e1900c2e656b993a071c17194a6a72b8cc6dfe60374ea5cf01ed30481dcf3c9f1fb897dad28838572030638eab45fbd26489647a3f2648045da66329a0c71b5769aa42fbd164f406cff239dbd07e5ba418e38553cd899526d28cc743 (by decide +kernel)) (s 140 (k 6 7 13 0x1726049f5f931643ce530554e5c6579a1c31d32e4bcb2d3214762f20bdc8d416e4c65368ba1a0ca6828170a07b567900e2ab919ad43b931e87e5ab35a250c7282c369ad6ae818d7295f2bf394e4b401d565cfb2eca48b19365a65ab1a3cd0f8b0481dd955d2459a33cb8c19e3a1afc6864a020b64bab92d007a9a195d56a3 (by decide +kernel)) (s 77 (k 6 8 15 0x14a34a0052f2c8d94d85cf534147e51cc128e839ae32ae26e374afaf16aa87970a3dc9529c5e8c57005b0d06c903dad367b91acb25dd87c7c6592a78314197a3248d1b185174992d49d7e5a2a2a5304a2c925301d574a82d207a9721c6b4f95c90f199186d9cd565cd186fc4ec0664b54795c2a007952df284b8a001578ccf695617a9b3e0a832608e14b5a78a5c50d598c36d64b880d9ea50fe202619e51569aa608831a31a2831f6a0e1f1e8f14104f1e582954106dd0d5ea5caab01bd3 (by decide +kernel)) (k 6 8 13 0x728f3884bea78fd48f302d480d69f2b1feb8fa2aaf201a1c20ec68b7018a05f2802e663ecf10131fb304a744f1e83366b945f1ca507a394a1d1478043598d14e6a1413f1e5e2578d59ed4534b8a20becf907779a55ce569d5603e5d001d2a702d00a03afda2f8958278d500f4982a92f265d13f395a489107968d9e631e61b5120c2e20367950970c7798201b0e2d172f42d99bd3 (by decide +kernel))))))))) (s 128 (s 95 (k 6 8 14 0x128b74cf8819a4b9e6508448324a9e492a0b33cad40cf25ce8b2cc174a2abbd3204b7f82cd0debb9be099de6089445f96594bcb304da9caefbcc11d277a5645d24e899d25c8268173adeb21a6500df0896134a81275a970e10b1cb719e749ca16a0eabe6943ddf0a13222a6cb6ef22fae180b92e777d2d43a541d725cd09a65eba5bddd288b3af8b0553df22cf324c7a219e4b9a1603717c682eb9e489289cea6a0d024a9a834090a992f9770eb428261342bd024a02e157b2dae1ee15709bdc3ad0a09fe753a3fa6ad6b15a0837bea68ba4972879603693a5d17d76b6475a5623 (by decide +kernel)) (s 115 (k 6 7 12 0xcb729048558dbf52375b4a9683baed22c804991b57497a16294842f32b922de88eb94aeb9a2dc48fd2835e6991a8db751b416eb92d6b3490d2aed4b56ce383523dcbd7048e4d8f4dab2582c7315fc46d36675ad3557aeeb43bad250e76f1c9b206f4eeb55251ae0b6a20cb9c255de8f499252e685e36916f505ea75295a98af05a13152e487ae9445bd1d6d97a42dcb (by decide +kernel)) (s 123 (k 6 7 12 0xd96a2cdd6d972db2c5d65c9d7c829d6459a6529b4e45cd26b17a5caeb41e8f32d454c505eb26cd4b33d4d0badeb02d7996a2a4a6a94238e06ea2ca0ea2cfad3382840db2f4799183348b3a00ce3395eab597342f72ab53303c9ab5542d99aed1a36213c5426a918305f27ac0b (by decide +kernel)) (s 111 (k 6 6 12 0x3658f4cc88642938f17eb6fc5fa41b7dd6495dab452d8b86ef4ac12a4d588c0bcc9d352512f9779aca56e3266698585aa1f2e9be4ab0276b56b6b249e56819884ad0b (by decide +kernel)) (k 6 8 15 0x316dcdaa67c4a5ac1e0fc3ad6bb4f9978843ee69f08a0b026696af0ba18b8cc378105b132c9a5a9a1413e4402fd08c1b17b5d2d64c1645994232fb3044525b6dc10888a6c4223afd7d60b225ad2be542f83d24ce9280b9a78da847ac103a48918a42002c5641336262a81d25cf4ef9c10381b5364e83caeb7ac005ba93334a1695ae5c903169e16281c2c405aa832a6c8f0ec7a1604eb22cf49736ce02eec50374b802dd499b5655825afe54a316aa759658b6f44cf0292099e658f728190d56d66d428f4c5c0f72f4200bf2e1a62f1ca19124e455aa56f81abc7a6a992eeb04bbb9737866d1d7f95a1aef2462249abd1d4d1a0665f591a92d52692a64a3565c8ed4125cc0846d955f00cc1aaf87aea688d8bd48b27365b9685c13 (by decide +kernel)))))) (s 100 (s 123 (k 6 8 13 0xd327e90ad41b64e982470fabd48f4955f99a52995345f57120af1ad325c7c95f2301a8d8a1b31ba28b24213753a71b51295917f59a46f000a024b6cc8e0669d4c092fcb6ae11a7c80c1515f32301a13dcb327224a79084d33b474c145845fd6895f3466e89d3dc807acd5f203823842703648decc3a1aa908bdcdf77afcb62c15d56ffbd56f9600e99a4d2018b05cad99925d57803426ab200e837cbc182f9007ad0b (by decide +kernel)) (s 83 (k 6 8 14 0x8829705923eb0563f2a440d32a0b8db5e8a73eedb46bd5a894ac8bfae96b65e86b81f160a0a27fd7236d98900a5c069d059fd6a31c96d5228cb9aed500396d92bb8d7234cfde8916112d389b0b4caeb262a7064435a966351adb508742a225182b6d225a6a5ee4494a060a03546a52371e2a82e265c48f536951233e64aea600699fac8bd1fe5f2b5917e5592345980d04ed1d351b160370524b9c092d7680dfaec8a7952e663f2d171456fd67901047095a252f56754ce6adfa9def8326a9453a03c4af182609c0e3c9598d6495a7911623 (by decide +kernel)) (s 133 (k 6 7 10 0x65a610485e410922ded2a3404bf4b452e45336cad3e9f692569c5bd387ca090c2c9674cab24c2ad395fa4180f27488d2bbad26b2da6fc454c14145c14bd6bd2bae06a5fc4e4c182e95c5658f3c7e8abca54c791d39535f2c4509552d489583e504d8b (by decide +kernel)) (s 88 (k 6 7 14 0x10a6214c781664350876a1152d189c6b9b618d46b96a0ed2aa2f46ad1736cf323598d070c254ec91acc7f5ca47bdd496664b2a8bc571e2bd0d2170315b3dcd68d6fb4e86cf32ab4e9a8e76bd7e5ce6086b54913b5d33556eea10bb53e9688a63f2bad16a51d208c5a8d821addbf14ae08358f3048d21623 (by decide +kernel)) (k 6 9 15 0x10b34fa855a662169b89deb17175b53dcfd2e4c6434c08c79fa9862fd7ea26c0fd3004685f67ce3b507992619db6bd333466c5a78a17a6ef421e717f5b65d4e9bd628a838b04d1775a2fdefb7cb0085a280d6f963cecb3e73956f8c13d4c00689c71297136cb4acd29c4a2653765a277062eb09b8a14a662765a62eb52765097524a0cc5d7c5b53073263c7cb0f8a23526f3538ccd8bc5ea14c08f32b9fa3023526aab7c131fae2d99c4d74a5f0411d963cf129dc152b2d3d2b94a5f77a11eb8bc44493d18a09a163594d02f8b13138223e3ea933c92f2ed275c98a365a60b9c6d3a028718fc1c0d4982fd665e8dbb2d9183a2d550b8533f5bed1af3274262d331c30b178fe856931e969e8d72dcbbd76f8b4ad33a6e352db69579587cb30e2eb3498d242c13043a0f3b2cab (by decide +kernel)))))) (s 86 (s 83 (k 6 8 15 0x1551aacf28464fd6036abd2508f4f93e764e4807c5a22c0a68cc680c12a002988d55f90c10e379a5b448c82bc28802703a4996d70a89715cc722414f46c5929000e34e6b5b814f50270364f8ca20e21407c5ca9335e7b340ee304f754e1ccb951053741f3ca000e0dc3739511e7cac1ba7100301a21c70a630604c06d5415144d820180d421f0068c4222306a9c2e85c14011780438eb9a8e36912106f6cf10029a8481cf36c9d1122e1992a175592f06c3039c6d2bcc11f45e8e54576b11973 (by decide +kernel)) (s 113 (k 6 8 13 0x4ac0554e763732fcfd5595df2980d70e4ea6e0565977b649550acba2695c65c1715429825cea742b2e56012ad3842e899d3957cc0d0a5616064ae10b3a688ad7a8511c0d59828b018184d72d39813456285501340bb1674cc68b1c28567b59272b130b95f58ce33b501c6133a6c9050a6bc500a5ceeb59a25335f925a367a8c8bc49ad96f5f1679012b94e0e9ea501f32a2682a0c072971dd679d001eb45c60eab (by decide +kernel)) (s 123 (k 6 7 12 0x89b270a348b94bd6ab8379b5dd14cb79a398198d7e4381c196a3b2de6ed0e5688481973bae13270ecacbf303c2e1eb470a85ce981ea068b885c1a8cab85a6577824f2036b3a60a07ca327084d1740044a56097e645c201eb62cf2019395c5a95accaeb64fde4001d3f49f328a680d099e4814d01bd6794214d01e0d0b (by decide +kernel)) (k 6 8 13 0x10d514c04caf1675ea545d70a201d1b179922f52bd0809c0d8542eb9f670ec90a68e9303057183395e24201ae300135e62b5e9138343e1688e10a1f346c5a96aa4c6da45c58ad8229c1499bed81d65170379128f8bbad55402bf37cc2953dae15c8fb8d631e8f6b8538d5d7c5b5379ba7f5710315a44fb6ebc0a31c8969cc1332ac95c1d7824678b6daa33ef134182635e27d6099d0ab42ecb01a03442375d731da5455c09ce78a0596136c9556862eb04cd09b91603a156db4fb986a79964933c0210b2e72a034070dfd5e8e804818ed2db75f162b703d216bcc06e0350e61c88441304a520028584d02e14dace9b1643 (by decide +kernel))))) (s 135 (s 113 (k 6 8 13 0xc99a6973c9f0055304f6e0d6b55aab5c9aadbad33424b4cd02e6a606759ed5239437d4c0e899a5c8c20b511d33626ab95ed6eba2e03728f80e0c031603406092df245a911e664b06b5a5749a05caca82e4d38540aa00a7692e6e5faab7855bad650533cd26ef925acb9c0e56b1f25694580b5b153316674cf6aa857caf5263d4af106e4137298dd744d26bd526eb5aed4fba4d7e3648a89853cc91173012582cd2017701af4e59d7c5c668875080160518bdacf26042084c6bd64421cbbdb93768a9d13041bc27d606bcc068872e4b8c82c5e0675813 (by decide +kernel)) (s 88 (k 6 7 11 0x845698c415620986a74cd73948ab492d1446895398eeb54b65eb030d8023224aceb3c9a42b9d00d4190cf2e334be4eb84b944cc733568e8463cdf6a9d69f3958a8d18cb3f4942342cf68dff485d9fa11e1c92342b608a3106305554313551095b8d8b (by decide +kernel)) (k 6 8 15 0x260a878fb50ba4b16db6eb16a63c628542c86be5880fa3c0e352632ad49ea46f62550ef4bf141a911b5395710ea50553851acc620799a61606560a63d488d0b4c850cfa192358362d72c52a8384c70b8cab52c93a95a6895a7daf9118099ecd89543ad2b349a5eae9cb7ca0f526385cf2e08da9be498745ae897bdcbd498ca6bde832ac12b42333978adba31aed11973ccbd0872cd3997acadc979a1789770a5df636e9cf49a5483314b56b3a64ab5cef3005c28f5964298916e632665902e3b4b988c7990d7253654b99de95bed3a6652b1e62a2ab4d12063455e3174a3a20cab0415000106304b8c9442001a362c8b (by decide +kernel)))) (s 72 (s 94 (k 6 7 12 0x4525a747e64c1579a4cdae22a6d4e26a1c429c148464abe285172eab7e60a0daeeb6daabc5c24560695b648b0130ab86ee9c084abf6b3ac94d26cabeef24e3372e5285c99834b1511a160985ca4b8b428ca010a3a4aac968bf79072d00ad11bf382c1489d3c424c06e8f241b66524cc8b4b0522118f3 (by decide +kernel)) (s 95 (k 6 7 12 0x188882fc4cdc6fc1b49ae0119993217015c4655ee94b89ae970c5927c9c00d2e14268b300638509b75f5be49974e3cb748d3881800a75b4680380ae236ad56d3774c13748840e009ba402855a6059b5649e2e1010853bae9281c991739f3e000df3c2b8938572d170a926fe5e969345b82b8d268b75003318adba66027888b418291784001c08ecb (by decide +kernel)) (k 6 9 14 0x25202dfd2e1070986af32c171e8fd4c829494183d486e12b1582e5494e140bb5525af5670474a020e2ab7e703048a95e04e06928133a7ea208ea504c14fb90aad0b09ad783993a64344e3774a07aeeaab25b05ed6cb428e9800292435541f33150088af1683866bcc9436edeecfad86f120cc68537307d520e072954a15d5560355b85cd6a0017590e10dbc5966e8064580d9cc04282fb200862372ef304e93e7798201b64997922dc6ab07e0d57ebb3e300035c6e5c2d161f7bcf8e16f96e9f18374f87180d256ac07a580d3ee3469e2223e7d60b6cc182e26d9b8e5329023572982c066324f9577c7c8eb92d82426e922c59ba50bc6bb50b9138d8b0dbea01ab4265ad7b1210130dad55cc470358a0b149355d95d64b4ab72e20b3a7884d2ad8a26c164582914108d06a3 (by decide +kernel)))) (s 142 (s 115 (k 6 7 10 0x6a48f5521c2bde52a32e5d62a8a45ad701bf5ca5098f385486a17221b53456ee535725cceb4ca829af4a1b9e97a992dab451b2c082c552e68abc41e65080b00b99d729927aeec3af694268a45b97059a514b925ca549eb4b15a847a72d0b (by decide +kernel)) (k 6 8 15 0x1b52e0354ecb6b7c886ad1479ab40982e2aba9e735e8d4a1d96d7994562d899cd50d9719654846f945b9f96d5daca76f5ad0bd2db381569cd7a68455a3c22d1555d9d952d8bc1b2d7240f58139550ab74f196281a8d2769a25094c98c4db6c2cac0a2725c28f72669789d3b16d59576afdf483c47406d62d26cb44133626ab556e9355afcc983c0263b47905b5966560281e3168a8d2e54780046d5ab3749df19d3be701df035055caa893dab62d5b192ada8d42ac5bf3ccb51a8558bdac126719453ee44bc7af2e17221dad37118f37cb1ee40a2342e09aa65472431e73982ef22a3ce0846aa9492ce69cd2ad55422ed705b96e91ce87210431ef7904878982f6b62cd33983c47a91641e41cb31b5c1629f891610e8316859d3 (by decide +kernel))) (s 58 (s 156 (k 6 8 16 0x93e48080ad260f203595d0cca0e07137485bfde9905a23e6b790d0ae45b8f2e26e5e43686e2077926713824af3411615e26c4d22ceb21e2e12f08e037cbd003598e3418f384e6a168f2ce6a168fae9691ecc1ee9350bd043f5a0e97182a9b0d0a506670362d54d8d79cdd16b0382553671673499b9e2d699d6db4d691e0a0795c4d260f34b29aaa6cfcb420cb990db221cb923439450339a47bd10dcb95c0e0160ff59580d70e5c280de3d0bebd2fb3a1c3171373345e801ae3b5bbcd9af106a3eca9f0bb37a15b0483a150c148806e5603568860342ba0cf6b8e150a863cc06c274fa282a180d82418ed9a38c36a160d468ba2ef6dba0eb956acf6f90f3822e623 (by decide +kernel)) (k 6 8 17 0x5555066aaf5c13135e9b56db4079e4340ac0dc1570bc4d4c725c82e15af82518931cc1f8a26e643b9b207a0b9aa67305b27ef00848dab46cdc5d6a341b649897b6d06ea2eb6daa0ab85451ac022fd6db7cb6af4b460217152ac15f2436a70c02105b976b0352a2eb0520db686d4d54990aa395421736adb21c3a4162305727a108b6446ecc17e80211b223daeb2e47b509871ac440d2688d186d3eff78011a0171a8d8b (by decide +kernel))) (k 6 8 14 0x626b90d730b7a9c8ab8818b37dbeaacdc50c93ebe5fa90d42e2829ee14e840f12147a7ca17a38887490dbc5a0d79a6436a0e9282067b68886e5aa78b17088b23e2b8f15062b87a4d52eb982692270d7f970ad7c0cd245c4e006f138c26a5aa5af707b7c88be221aa4aba0c29e248f7075ef2b5ab006f1655f294b4c23b31ab098b355a284c6493055e9225a6435571d2cf1008e863ce5341b68af16f4df6ab15499a12be2bacb375ea77c0cb24ccab0486f92b20769a8fbd0e8842211a36ae138e8e252f1a1e24349b7493709b57896a2af099e5d645daba46b20e922c463cd46e82cf1705973 (by decide +kernel))))))))))) (s 115 (s 88 (s 117 (k 6 8 13 0xd51580c9b18a67b8d1732491ea31dbaa85ad725da49300858653bd4775aaa13d5fa20f58290b08bf591795c6d92fbec6d9353f50a7a467c7248a492dce39815834bd2c919dd6bb5eba7192f5feb24c0b0958a49254ea853618a2cb46675d6dcbdb26cc52a0ef92fac69a0d15005171b3038ee8b70bdde8cf336cecdd0d6d91a818160b8a750364db70ad87a58afd1b0b28318393e496f4e181f484db21c83ee6c634c9faf072b6c9eb24b0b0409242cb0ae2b (by decide +kernel)) (s 125 (k 6 7 11 0x9300142b8613515b8e4d26a8bad16cb47281401d71463868ce928a75e67809314d9456495034024b1a6595da1c1a0a6991a64ad6528e4b551a0ad2d868a1429ba52d164ffac72f4350305059e64302d93eab5c9e89b06b4bdc8d45763 (by decide +kernel)) (s 69 (k 6 8 16 0xc42f2c833e4a030a37ce5e093bda8498ed823a9a41e92afd4573b4780a2b6688b028d06f48cf737c2ee148202a9de5941a8e39b73b1a02a6924860001cc499267bc560b48aabf2439c2c04cc56ccceb91a3796d3cc559346e1ce46c737a3620d06cf7363d18cd68b35203410c7392f878c2d5e09a96b14b55e6694725a2ea60073d4b8818cf52408b3ad76a81c85602e715a735521f42b48b04f73617301b352780d9abee83553af358088eb8a51965b339866832db6c5115c30decbe9615b0e46a7028735061922aaeaa44ccd38aaa5cd8a33ad16efc13445258648acbc9696f99ac0eb7005715d8d4689126913d71d868f345be40bae76c020249ad0723678a0c69981c7ba6a92e1bcd970ae46d8df303d2c0b (by decide +kernel)) (s 77 (k 6 8 16 0x57a839099ac06f2e68d170dab7ad139ae469fa448ab95b73066aac3569d8d5756b242c301adc6b071b2c0d99fa46b6a0300e679c5225a69cc16a234f7295d598de18ca446c563735a6fb403721709e56a33ad54185c5aee3566f0605cc086b3ca771a00e12e126d97520d33cdf75230c09470b78597816392d158e40d82b0dd49eac337c57a0e724935bbc3196f9a8c6b44d961820d1a23372c3b0a129ccd12490d7fabe4cde0c02b1aec9ced4622b73c529b0cdeb86636f805a2b0e063914d72c9a8dad073342fb2f397034a5a3c7b2f7c0bdebd49b3855a4ed524ed3ad39c8d3a05be68b729f8a4c69ced02d4663554014a23b82832cbaa873856e28d19c214a2001739524a558bc52f5cb2702c71b6f88a758530f4b (by decide +kernel)) (s 133 (k 6 7 12 0x149caf8f0cd68504be93574941b9506371b599acabd1384003078d53424c520a011982801a6c2c283aef23cd2ecba4c374dc6e556400533074a4c2689136ee58157519d62ce0bacd8b2ea4ac8b3049d7cac2c3560ab4009dd858acf0e6b478ec1482c82e4b (by decide +kernel)) (s 53 (s 113 (k 6 7 14 0x726b6cf7301419419d450931ca812f1481b98ac0c52e68306cf70e0570a8e398cdc0590ad39a66298bdd04b924018711514c69fa93268725df92a38a6c3d4a085865b39cc00e6a54903ad32819e28214eb51a33 (by decide +kernel)) (k 6 8 14 0x1d6b1c5bb2d881b64529c616199f2b9e03f3e5b184da9b66cbb880d5a2a00075d320c4278069b24b8eb5f9e11ebd64b884f5606afd7838ad32a48024d1b80f800b84bbe4c0d561a4c4984e6b8418748a55b00cc67aaa01935b8d8ac1b2d0286580642cba5fac5764cc8a02b652cd9d80d2c6c122b0af9383d27798a19a17c2e00bf871cd9285c76d970e280ae680b1278b6019085600100181cc66e01cd83efc9c1800ac1964fd46f06003263342b028d19d969991bb58ed4662aa5358d1aa469927204d4e69a86824eb2e340642c053e5b2fcb3cd48d9ca345198e73aa0c6af4b5cdb14e150b548b9ee419d864fd715933 (by decide +kernel))) (k 6 9 15 0x66f1f4b1f59ae3c56298a3ae0b871626c2c2abd18e75faf1d8bea78ecce2b41a85f01658705f254e0c3bd26f0c69c9619cbd5458834531a65c1d65929a837c98f8739458bf29b258814c245ecce92620b6a24c5ef90bcc7c326649b00c7001c6d80a688b75265e19ae4d005a6e0eb4ca36b403d30cad744b2629dae020d1fa527a99a747356bc502c6b5063d51aa9aa3eb8049a8d8cd5a6e093838aecb4666b6c9c90e6e35474a35f69162ecc1ae8b05e53b1ad593345ac370b152d99b50a800a7a9ee6102667b984075bcd5628399920be186d0c9d619508319bcea89a3347ebd5c0573dd328b8e01d62a6b5e82b0063dc9f001242b0683e19ad23c04015c71e4d35017658cd3a19a99c1a2cc4ca5f051583627c3441b8cd3bc56cd6066784518d3c1bc71a3501725893 (by decide +kernel)))))))) (s 94 (s 133 (k 6 9 18 0x3f3a55b5068357959ae69402f192da5438730621325a3c11b0de56f50f311b558975b5968f3a2c46d120d1ad069ed1ad89a50522cc140b92c52bc8dad5fe529ab058041cff3a5240cff3a4a5cf85941a5251cc0947f5a6486e77aa92adb54f4e46891609345f3db1cb64a371ca1341e8cd6a8167d2edce4724643528834598107142d31ca2f5f5ce57568735094d06b94aeb9f02cdcb619ad63cd20d1a918cd60e59ed0e41f3424e92192da25cd239aed062f339ad5d527816b4c8719a4af0f88441c66bb90162d3a4af0f91942624ce6b5696030c9f1321cd4677206b500a43b8b3e551fd7598e28d9a2734ca334c8d34502d6986d6a66494d784b96e35460331baaedf119d2120d6800213ccbd7d5b744ceac46bd3c7997afd5238dbd40590deabaaee94021a6b4d168b24f9ad3321cad2993ad698e4788361a0d1a48319b3 (by decide +kernel)) (s 117 (k 6 7 11 0x956bd76f8fa50b461ae47bb549e3b572d58d2468372d57993d877993e43262b21bd36662ac05582d3ec91d85e4822b0e39e2b53085aa4435a725a25af85a9461ae487230541dd64bf5a7a0249f78af330a33ea11aa7c563592a334f900b15b568364327cf15b0f061376f7212743254b6a32cb6a9ed585e72dbf5e962a35f51c60e176e734723e496dfac727cd1a0c2b (by decide +kernel)) (s 125 (k 6 7 16 0x337d204d99a1ae14d862a9a96093e39f8b2789157aa5b7360714392d6c3c7964b725a66be512f207263bac87cac24fea3af89b1800426d9363ab0f066a25cc3cd91dd755da643a80cc308da4a1c5ac4860e992439e3068897314b45314fc45684c956f1218bae0b850564a104b9192b244ffac0696891cb938add6db8a4083998c2b (by decide +kernel)) (s 77 (s 116 (k 6 6 11 0x42408cf5cd73e5b250b46bf0919cdab3daa4ea4eef3469c8855270e0b1dab49155c2d02b6fcab5d08a5acdd18702be58e0a40839f2ad752c1843 (by decide +kernel)) (s 106 (k 6 7 13 0x3b6698bd71580a0a6cd4bf4d707be158d324aefcdcc9f5cd4b44b3335f2e4bf3262f6941a1cd42d25311a355cd12f411ab5bf32a6c36ce9d99640e32e800258564979b5c61a2c1d572dccd9c0d926c560d70b63b850f8cb22b86cccb048531d29d56cb3dd944b510745eac6a0b (by decide +kernel)) (k 6 8 15 0xcd54102b6429c61b5a8078ad46cd89ce6b9a25afaa4a6aa3b47835805663970251c218a8a9531e016ab3437850cd21e0d5e40aad560bc5122ae2a1ccd58556cb3dd4ab9b36b8258f31c9b0060c6525a94d58a35a67582de6093986da261b485509605cb8434c30db544004cd020da258d624dc6b0020e02872c986daa20c04b062d30a61b436b130583d5ef360b12c17c6499a0de400b0dbe139c0768de05f2e10d2861ad70a1b7d2c3213ce16de669831319a94c86281635ced63a8e3992d35527e75cbcd5253bca90de0588d4ef1cc59e01643f490029ef85caa361ad392fd35c02b4c734428852b0d121900fceab12ff2941db3400fbc71c10db20159810d6196ae2b04c0a9c90ae16f36ab8501e8f94d6e1006ae958739328dafceab36723 (by decide +kernel)))) (s 69 (k 6 8 16 0x2da3c02c5010ec36c3c31e0d1f9f2ad7e51268207098900434606cd55d468046cce68700631554cf8ea0525aab2d62fe0d9b771a2a9b2479cdab65acb448259cdea6a02ef26c91d56aae78a4686340aa7592f01292ed6b112a2b31a341212705a0ddcad395729e1b1072a6c66f04d515b0d09ba82d3acd40879da56bab85804b25ad4ab881841270596609d5a98f087e93621d687788d82fa20816925ad30ce9f2548236ab14c77553bc49a03069707cf115c882dd416e966396b779115b56ebb941ee46a2b61e0f943965c72eba4e95f9c335cf085ad4d86deb3468c30bf4d7083573ce1758ac38cc862939e8f92d97ef0c9192d1e7de034b2da8312c2b (by decide +kernel)) (s 61 (k 6 7 12 0x5e54b9255d8eca01abaabca9213c6659520e54296cb5425e0cb229601dec8a596d12c2be492d52c6f8354fc1f578b8ca5ac307c3e561cb2326a861e31e982b081cc00cacc9e684c52a7c8ae32cf3c1b56ca55c52c1ab9ae4b95a49659988d9a52c6b1c8968e4b8c00563b43917c861d26432e70eb21933 (by decide +kernel)) (s 53 (s 105 (k 6 6 9 0x494571e891a1c51499074ccc6b35758ad1807015a64e8d429c2f8124560b2382e92746b2321ba9aa80e1d456c3 (by decide +kernel)) (s 113 (k 6 8 16 0x12681072e7c87a78985cb86b5c6618a31be12d2b6b91d097467098138735197034a186d91a501c819d6236bbfb132e2039753f392c170f8a7415e8db1afcc66a5d484db3e184d6cb378138aed6ad7271be13cef4f9237f27c7c90e7832553f0b9225f24eb0ac1584d7a4e32d90e18d05afe16b115944e130e44991bd31cbd766f80296b95723dae5cce15c897f84e1c3097b84519d68cd26a8c3ce94814a579aa38096a449a14c5300eb159afa9a2977cd5431345ae629502ce932424fcf199a9d41dca2839e2849a16e343362b5ca1029c6a5893 (by decide +kernel)) (k 6 7 11 0x96908cc061c2a9eea05559075b8461b53056c8155641b2693a6c31e7197aeaae484d5706d58abad61e2e2c571add6b0d09bad1bd860e2b25526a218b70bb0e6b25ad48b14803915d864b636ad4930ce9ee5f927af196a37aad7327da50714c3c74a2a49ab4270c518aefb404527244bc19ad6e6df8a06114a5f244b0afab (by decide +kernel)))) (k 6 8 12 0x14a75098354cb333af1c13515f0d9693335dac643d3d28a39ac7218c302b5ce3203082cebeace6a2daa456297e75642aa369de3c2ce01bd8108ad9992aafde74f12758bc311afcd0996793c3c192965872199c1725a6708ce81ca15c8eb8ca0c531ad62e1c8ebe19659b8df2ae00056eb14c3a4c882c999cd6396d1e1852c527415e2572c0eb82c3380ef2c813aafab4670953d14698585066c025f9d78a9f65e94d68b3667c90e639004bf5e097c39c9d38d3a82ca61920c5d98ea7505f0c998ed1e453aa5f1475cd1278f347437a96598a9a21966ab251235acde478a75a4d5216f8b5cc56a2d8a81837e7c382ec6cd35725893 (by decide +kernel))))))))) (s 100 (s 118 (s 131 (k 6 5 8 0x2ad92130d9145badf144f4e72ec12c44f9165857f99ac4699e84c9a2deb (by decide +kernel)) (k 6 9 15 0x9cc853d3531da7b439cd67b4690b15a89b1d7bd64c651a6eecb3ceebccbd21779056a73553438348589319a135b84ddabc9ae5c798e44f865851a4c9ae256279dd7aa4c22ead6985321bc77bcd6ca8f0adabcad1e7f9227cb939ad96697337a52ad13d30e6b960b58e60e391ad72b4f4a2da9aa9a46b1e77580d0a24b51ebead071b636b566b50bec9d3355cb064fd68467b2fa5c512d3ae6a5a25abd24c969a1309e775c2c0e6b5752d322e4b5cae7c0ed6adaeb5fe981f379926690a39a961356f92bbcd35524d5da6abab9c9975272483345b53d196d026f78e7de7cf0f5e652f6da44f5d580d7a926ac86de64b263d353ccbd21635c8c76d509e7dcd68542a96b4cd7ebdee093eff423616856804f8552d69c7319b74b5d0667a96bcf30ab67085757eaa9b3dc2a69873ecbad4234b5353dd6ef75af349e722eb1daa78ed9a48c9982668458d663 (by decide +kernel))) (s 133 (k 6 7 13 0xca8a346aeafadc6b5752d39a2482cf30a665ab4b71b7534495a3094bd3ead061cc1417e829b2fd6960b640ae4e9365d5a0c79cadd5fae1aedb1f521ab75eaeabd5fa84a9c14dbad761f4a5b299f23badd6ab5549f562350ecbf42cc799246f5cd8c13045aea35c9246b91b5725c20b6d295a96e36692375a378b169baa0f5167798ae7c51fd663 (by decide +kernel)) (s 123 (k 6 8 12 0x76b519e2b5e9abaa8f36a127f9308126bd6091a331db15e18024ccb8eeb492eb60624c79baa8b0891240dab92dd4e8f4eb42b0cc8fcc51a9b2d30824233e1eac00a1e68b6196980ae0067048dab726ea6aa46c14bd62cd468d8a0578b210bbabd61435b2508341492b192472c3b4c8366350342f5516c2242bcac92a76cd8e15096a07259254ebb42b31ee6d834f9fae7215c8fab (by decide +kernel)) (s 98 (k 6 8 16 0x253db83ebd0b97541e361bac538c950b8591b5453d44f32b0564b0dd6d463e5b346799a470f9f5c8c946b169f7fad9314b6e34c3d2d1345391232eaf56cb8acd63be530c55af6cd1a0da9a2a92edcbe798a54f43fb363d51af28c6e035507cfeb4561e972946e897204db2da9a259bc371dac0a9dd70b55929fafab85a6577b92c9abc551f485c8c46b27eb41960b6890acb8af93f4b9d1e6586835ad938193832b95613cc95822d60f9123e7f5e96c9d3b061a2c12fad061ce5584f7ccb92c993f5be54987a5fe6cf11a342575b91063cd926a1dfa9a654825d5df6a1fc744dd764a5c35c918d68984cfbacb6d96a7ad3ccb9218af043e5733cf50569f38260b2f32a4d515cf93b54ea452caccbb6663 (by decide +kernel)) (s 128 (k 6 8 12 0x16905bbdf4bb4ad339b9790dd2e2b3399c1c9635aed4bcc9eaf4a5da54f325a747e3f593f4beb16699050a60b95a654b32a7b53d7a5ca6494f8ae07eb0df33816b6a19edb704f31915fade4999ad2af0cbaf4bc1af36eb3a12e0e4b51b6d8db75b93a8950becf5013e4b55e636f70a9dd7292a7564981bdd4216b5928d2ed518addeea0d2f4eac58355345835d4feb6a7990543d99d9366eb04ac5654e36fd35725c8e93b4334c87285e68a9d968975a85ca9c96ea75d993b54489adc994d09acc86f234da1c9252e52b79579244c3351dd683 (by decide +kernel)) (s 138 (s 84 (k 6 5 7 0x1571283c4c8f3321998e5a9c72db75a978b49818ed91b567912450f3 (by decide +kernel)) (s 105 (k 6 6 9 0x1c9d20a4f246fd18d66b32c7c9324ee3b4c9a2439a978b64d58dd6a3dcaded4a9b990a0b199c2d6aec8c723 (by decide +kernel)) (k 6 8 15 0x39a34461cd9221b246ce04570a94831eac0c646859a8574daac9e70731a27853ef35b65a0fb33c348716bb51063b68b4bdcb53e90b08e356bee5d8d4c727c367d73350b32f72b5da885f4fce4b79a6515ed2d4cb6d7379a26cab889c262598d4b49ad45b518cdec9a96bdc957fa42b26a6a649aee89ae3336a92e16b32c9a8c723fca00e2e6690fd6b5c2d4c9281f925de548cfb231a8eeb7580e379234a5a85f0ea69b04aeb52ecb72a7c86add486bb3423585b25a15d6a7e2c86ada9d260e82522cd9689229926b4abf0664537125a963ce1c581873248b7cca1593548ea69f714b56f0485927a26eb8a6a598d09de56f9271bc3a9a859c264f1ae3975b17c96eb52f4618f864993cc5d7c993dab52c46e2d5a8cf209462d60b449da54f8ae0783 (by decide +kernel)))) (k 6 8 12 0x1c6a32162a0217e4e0e4f2a78f1ccbf58bc76e5e3b6c7c31a0f28b1cd8dcc9dc78d0b5cc9fd66946135c98af465c0c26b91b38b95e29b332ec6d5caaf31fa12deb130e93531e4958cd698bbc998146495bc92a1a9c92298e47c9e4a9fc68a6dcc2d31c9b392dcf324c8a362d344c8ccc96a3fac86a2628c79992a2d190d5a451b341e8da26afd95ac78736e9b37485c976352ed3a7362d793e309b2ea84dd6f4f726099e051e29a429c8dd2f154964ea92ec6d59f3 (by decide +kernel)))))))) (s 106 (s 98 (k 6 9 13 0x6a37b94662b299ab93ad8aca9bab958d6e60311901896e4f1b2096de4913f425391a2435dd65b6ef93bad82638352fabe9ba076c731db8484e8b85b7c6665318af82973945f0eb6e571f1699cebeade6ecd423d188a66b837262ccd3e255298cd1a6d6e3559e049cb1dab545fa7c654578b21c876e13d62b4abb5078604b3e66b618e43986096f46ba36e74b3c52c44b1cf8618897850cf06eac91bc4b25ebc946b7ac52f78939603b2db2a7cf1c9728cd1cd4aae7c30d06907542fa3c5c1e73866c363bca89e4a24eccf9a6549d884cd4d7070cc16c54d3d61ceb6d6d3e6834f9f59a8773e10d92c341b14a7bd39656d4c7234b4facaf4e530eefaaf3345f96e560d8660e5459bd70d76ef302171aca3e48d727c12cc65b46fd12714ca7cbc8c66f8deb91b221bbd0298cf82580ccb (by decide +kernel)) (s 113 (k 6 8 13 0x3ad12653ad619d764d24398d65309ae568ed0e2331245109aedce0e486391292619160b942921bd62b5d6a13b4916f46cc268170a0a6cb73fd44bdd1a953be59e1481fe6cf51a4009957badae5225e2b5e6eb65254e568e519c50e9cad1c80467393a0246d928a2a714d09bad2af293a466eae4f068d9e0446f2902371c9bd6eb64faef3361bd9775e20113bd39a2da2e75ab538f4c39bad27f73275a695498630d7925917d5924c6061ea446cdd7c1a58644ca6c226e799223e60ac0b6f8f065923faf01d960bf453489862346a93e0315b808801b3ae6a3 (by decide +kernel)) (s 123 (k 6 7 11 0x4a5c875de912448a8cdd691496e43add68911864f92272d544b9159ebcf86cacdc26a67864582d15a24c528c22ecb15a44e4c79fa6bbae60f6582d90c21bf032d869ab00a694650af031e66b8ae4d98ed3e7232da7c308cec6e618c32da0b580d6948165a8d952b98db3e06bceeb (by decide +kernel)) (s 118 (k 6 7 12 0x2699114a68b7cf0c26fe48acb9aca3a631e1ae65294e53035cd170ceeb654a23de8ef7cb538a2cf0be09524abc9735b974919b6595715b34e4d96c995c9f022e95d84ac029dd63cc869d11224b3e6b2ccd0f08b94bd739863d4a5b90df684bbad79b0d906b74580a6bce9b1c39b241c0a6b5c73e186bc1c98c8bc4fdf148b643535da637afab (by decide +kernel)) (s 128 (k 6 8 14 0x44fa5f9e9ae693704d0b319a659534c9de4b3584d1e6459cd9bf00ad39a8c42780954fc94673595349b345b64b0665c654709a8c8d32ce90f322ecb44d24a984d86597e909aa58b23199978a650b7922cca9c5339a55c5b8ed0e29721788cd0984d8af4902450aba333a60b4ca7214adb65810a9e0ed274eba78637029c2d2da65a968b0dc083c45a1cecb22fab2daddfd4598ed361d301148cd52bc02ae0366acb66610f34c92c03a62346845ced9adcb49b65345b7afc19648b51b9311b0de476d364900d6efea95ca9b3219a8d26c3791b20a9af339afdc26a530a72347b84d93c8d323edc125a97d588d2aecc5e75ce96930dfaba50a090f35e1a95755c260866a3b2eeb (by decide +kernel)) (s 133 (k 6 8 14 0xb289bbf825689162f069a654ebc9ac14522cc798cd93ee886e375a8c14282c93c799678050b68f015692598ae65b64816ad039a28df947c0e665699b0c665f56a5fa6b6a2af0398032e323c72609e15b43975d6d1a745ee56be27d5790cd4673f5427d2f1681cc78c35e685314af1eb01f56dcc123901d58d0946834ac1e68873af4618bcc46a8c79f5824efba248f345f3d891d59cd1a719ea01ad3c496d32ea339e2ae429bd75ee4a116af30e72b2a758f3b5b2b2178a1ebab2c8d1cbf51a0d6034668af0788a8e6b45a4a2f58e54ba5b2351d598ecb (by decide +kernel)) (k 6 8 13 0x19b8b17ca565d6a74c8f3f5a62c4831a014777a65191b9213250ae649db20e801851cd7236c0b3af11a6147832c96d3187da900b407d5a6d72deb44d148dc21e7abcb6c9231db8991ed02d01bd7d5ce62babd508f545af344d87425be2139c807adcb15a534869812eebe4e0d467cecbc1a849ac055e93072af258a6b9ea8cf13663785a14b24270b6cb0654fab453cd8306cc6f8e5fe039c936783c5ebeaccb14a87c8a707d5d16335b26c7a31c3c6eb2da6c3177cd28f562b8910bcd594a6eb1e63b4db9885b15c2884c7699ef58271467694271583eac6bdc8d250f28dda9458ed31778131bbda91565a8e920b648ab2c7984da2c6f74f46371983b3c72d43618c6e29c63b306f465f567cd4b (by decide +kernel)))))))) (s 76 (s 114 (k 6 8 14 0x2e748abb8d9a32c88d323748a98cd32c8acbbcaab5e349a2a77922e4b2ccd0d1c9b2480d40cbe527dea888681244435a7096ab2d2eeb05d3d690b95a4c1bc8456136d245a15d7679865dd771b34857494e5285b5b67c0081a0d155a6b545b2908ad79b65e8b23422db334f45922dc9de66f256bc8b92df24545b96635922b707d6bc75d195363a25abfac9689c6e8926780a9a96f91da67ae58153266436ce05a2aed97aba6a6f9c004ca68d1001d96eb50b9330157f5a2ed2010bbd6032dab44a250909cad423a6f4d9c1c8d33ddbdd755ae4f2893a5a72009b2ad24b51ab5eab757ae0322fab (by decide +kernel)) (s 86 (k 6 8 14 0xaaf5d9b9d30117259b957266644b4160b6a8580fdc9699644cceeb55aa224c808922427e764db6f65f9b33b2c3686daa7eb344507d9593248def98a82ea88999b9309ab9de3328acb32c9aca41698970be0868e55c400662b6c066801af321b0dc899be12ef2dadcbbe6908cb3261b581d1084f94a1726110d6897e01ecf45b9bd603594a990db2f47336c9f9eb679535cc0c19df2908cb52fab (by decide +kernel)) (s 102 (k 6 8 14 0x2aad7ecc01adb68b325a44b923cf235dd72b4a90584d05666444cd19ca466c5210d7994221fe4abd28d5d66942e0b39b053445b6db3e339485678d679bbc8b94e26c888a9c168ce89d8d26fc926e0b60fa2654c66b5629026665da5af09b45de97992e0b22fd2fcca6bcf2fcc2416417245dd69cd13796a0f1193454ef33445a100d422a41779aa821a201c25b04437b991e68731265b557c07138fcc14c88bcacb6bf2cb8734bbade684db2de8068f3727f9cad2bbc16e5e0b74b2a66445144cdb9ae57203a5aa5fe4a96524334cb8545b87ceeb6aeb6ad3f2b48ad1fd2e40705fe7ef00458d3 (by decide +kernel)) (s 110 (k 6 8 14 0x6d727a11aa58d0cd727af19ad1a7a95b07b96a49cdb2e252cc521ad26cd5d3d10c468de135094b7aecb9705d134caf3066509358366e09e70c1afd7af1e51296d99a72db9e2da50ba677bf8d06ad1c6f901c17534a69d7537149699ad16373eba9b6c5a38ea6b900eab49b7534f400864a02cf1efd48b402179ac125a10d62598dcccf33ce1c6b7accade0b95993cca10e8f43cc950bbd396c3 (by decide +kernel)) (k 6 8 14 0x374e2377905a1c806bd4d19361fa91131e836f5211936ccd113d0f301b34f4e5967d285e698fd9122b10bcd115963cc86c9e84f489266453344886c930f07d5a96359abd3f1d9d982e6eec326035e879b2e1cabb2e1ccb1cc90921769a2d721dc4a8a488b79a5b4cbebcc9b2b372209bd580db2c79ce579a97f5de655ea0baa2294c90f325b044464c06d5353970925b2e0a8bcabd4ad72db994d721a78580f26f662a798b0e6f52d335b35af172a7be45988d53c6866f336daf5342ce55eb0ba27e301b7780d72d12b5c9bbd117578abcd3990d5cc37baf3305cd213e66836916e5be619a3c5dee41e78abccd692d0e0022c98f5d5b7395a75cd6dd6536dbc70392b5cb9acf2834396c5a65916eb472c8b44b53d623499b0cb25b6eb19a44e5f67ab01bcdd7989643 (by decide +kernel)))))) (s 82 (s 133 (k 6 9 17 0x635154b8130c8f23b90c323c50c34501b29cdf1803667341873418dcd9409e011b44ce692d1e7531c8d58506c6e619fa51830db45d404ceb450ef540c25a0cc1827af6a9a02665e562939a65ce6ab3d0e340765a277b93c4a2e104d02675c16e5d66a802174da0411b55c7325cac11b4066ce46135c6c8b2c92038649004247572a038f67927475744f73948b831be12e354f9cc294969fd3ad0241086f9d0e4a0d8033ae36bd75e09d104c57af5004d152f1bfeb068bf5a0066598c52d43414a5e0982006ac9400f39ab2ef2eb35a234dc9d2a2833355115f018dd4070589349aa4728ca8e08af4ceb249841bf7ad38dac3c5d582d30095f57b93bc0803d402731279a5491e2702861e2e5c382cb2cb62cfc000a9fe4db9872e1cd6eb608038e2bf51cc66f8d80f392c86c9230ef95a0b729f0326ad1fbd859f243cf4b (by decide +kernel)) (s 117 (k 6 7 13 0x313d7f02a1904d8a6c744b5719ceed78d1647bb91918684ed23dd99de58726486b853630e48d6a33260ce69cd8ad974b1572deb75d9a848e3d30d76ad347c97cc71cb9043757271bac560c2b (by decide +kernel)) (s 69 (k 6 7 12 0x18c512d0678983c85a6430ce9ae72a164714ea6350ccdd4482b1598158260e5e237ee40416c14735f66af1cb578ee6470596716ad828f16beab1911505b0eaf06598a25ba58a98d9698066ca4209cb7ae5769f8b98a6571a1cb8591e9188a6caf439d1e9373c438258c8067835ce973be442bd3966a63d2c749f980c2b (by decide +kernel)) (s 125 (k 6 8 13 0xcb4c48e4890062cce6879be5cb19b8147f982e496e78092030ac96b015aa6074c96b0426ea3460ccf1003790d1ac39ac96b0c1c978b8363e46b20d936637dce0de999558ae0d7aaad83975952fcb97ea034b85918e50800c615f0f171aad821765a6229eb55abc92c3c1c2785909057d5b2ba891b3304945f180c664960e0c467ce60d99d3e49806e4ae5f27ab4260b6403751833533c8720ac46e5032e5c37ae0b (by decide +kernel)) (s 61 (k 6 7 11 0x65e926bd7e4c9a02b82693646891902bc78ef5cd00c5383548182415991460f93ebc31a23f9e1cd725a2d7bcd50c3c9a6354602abc4055fb9e63f319a1345aa35fc9303582daad15878365b142a637ae46993b6e8e1bad82621cc1807e615f57292cc5333eae48d14664e4c8d3b87da6349a1c123200c2b2ce3d59e4c486a7f9ca90626b21933 (by decide +kernel)) (s 53 (k 6 8 17 0x4a8014833467be50c3092364e2980f3651ee64f92626b959531ca894138c89591b9800aff322b2a0c7158315aa6084451a7da73543f229b0d947bd5603198ab2a8f730079bf199b8d8ac1829061d5f0009ae4b5cca4499df258351667232cee646b5db28df2b2ccf3192049e0dc4b3305b833198d026019a4a84f04538ac19a24adcdcc5188a60319bad9212183a64a6dd8009af7225e28c60d472a6cf38d28c6e2b35b969b748e228ef90e4ea25d5f03a8945300630ae0bfcba981af146e2482c862591af1dcb80075c16a3949df20c9cab831a00eb4646fb4018c2b26629501b499947540df786fcc6e6aa4c1c96a37471fd6cbc1b8009c8db6fd00f51ac84a548241598d9609084c24e0cd42b8afab (by decide +kernel)) (k 6 8 15 0x1c930d933c56215f26ab89397c371b048465aa2cf07e280105e3314e0f1e3a8c479b3392c33c791a44cdb6bd631554d4fc1b824fd28a90c320293a0aef6ba987a8a027b97a308987ae67eaa33ae0beaef2b93bcc39416885f89e5d6811e8c60ccd2e5c17c339b591e564c9a8708ad33ae16b215c8c32f4e58656b8d02813148528c18280cc6335e82b045765c270ef56437f2640171e30e574a471ceb1016585689df893a31c178c8d2aafab466935aa32a20b0cb53e77be3202b7282f86aa40542be386d1a2015e3909349934f414dcce6b50662b8260b4ef1e26d5105b500c726450ebc0482bc1d9693704d166684a40d3d54ff5526e5c382c824d72e3d5725893 (by decide +kernel)))))))) (s 73 (s 130 (s 86 (k 6 8 15 0x372f403646fde7cee982d224212daee6cc36a1115977ae6980d3efb36b86cff284cb284f58d7834dbf91ea06c9718a913e4d87dc81119f34e96896d66b03951271af3053eee01be80506e49229a765deb951a12c2b95d9b8c6e3d6036c16558f5d53dca8dec9b0f9c1113d764c368d0510955a1b2c1d0f9a12e755e991625f570b60816c1215d7cca16650bc9cd31aea11a459f3f505f260a2598ff307891ed1aeaae66cd13b4bcc56e085a15b8d470a6c09a34425e78dca6d5792124278b5f965c482b31a6487af756591eb8da594afa91834c4d8a322dcb (by decide +kernel)) (k 6 8 13 0xe71b26bb46b484b0bc16f8b03491ba02bfc981be0193c2d56496b9ad066570a4b73824420624d798a592678d03746760b33c126493a42adb07eacd42bd2c3240c6f5ae64b4816957fa4212f79cbccb85ca255a675e93730522c05ddbe7d18f324485a5896c9cbc06e976351b27ce6cc3e0033b35440e9aa8327b82d42c2d09ae4c3d74a4dabc3053419a33351a645c8df12354992a8d36d71b89b6c99012c2b35a0357bab1b998d0e66378593149937adcb (by decide +kernel))) (s 112 (k 6 8 14 0xd6f25b9964c6315d58d7854b97d2893ea31a63679af381d2d2bd73c31bd5c8c96a9e4b647698a5e763256e32d31c3b00b7c1650b2bd205e398f0bfce90a4c6f5b26a92495cc6b67ea79b67c7d1b399d8b266b798dc32db26c8198d71c8c1988d4233c96031db960eb19a84596abce56c3b125ee7c67785f12588d32f3bd3d9aaadc5e795c8d13254aa445e76e1d7b964ee7399178e4624d768d7865f085e96cb67653e78e96486b64f9c39c56ea246351c243bc270b060e4168339ef4aa450758932da6a84d812a17a5a2c8d42ee019c8c970fc5fa2daa3c61ce2ba5a2e8de46e116d52f86fb646a90d625aed9198c2b (by decide +kernel)) (s 118 (k 6 8 14 0x41b0c718414f4f90a1212633429e979979961366b0ab2bcc29eab334a7e100d5e6b4df31c7c8578c499d6335e886e13d0905715a4d39b0445eaa96aaf3129ae4bc501a0df0b7ae388d7db934f98562598ff2b9129ee537c2d76e6c2c116c9b396d61eac10b6b735278c304b0aff2f5b96837780379b8979922d18cd22b1bd6247bd3966b89166b44bc8dc7afab95127a5bdf2d4cc05723 (by decide +kernel)) (s 124 (k 6 8 14 0x2b32136c029b2365a6126c8c1998d5ae9344a466356bb042d2cc28eeb355c8d48e03ab278f23c61634cb448dcc19a1365ea5aeeac096c9d82d3f0a371b20969f30b75726e6a0199d371b8a3306e0b46a089586a326759c5e1f2469c67c6c11419a2468ae565ef8a40b23ce3aa9fc7882d1260ccf9bae668982dbaa23ad15c91bb0f18a0c51a246b5d67abc8f024c962bc27c91aec3c56546891c132573f412a8cf224066dcc2b (by decide +kernel)) (s 142 (k 6 8 13 0x136c152d8501584f5543e64604ca6bd14d7ab1be419b2d8ab3c0c2cd5e9c82b01b3527b6d0a22d2d724785396a305c20adca8e47e4d1642e5081bc65466cd17460a156345aca892d174b11b2371a47d9c29cbdcc567cc168a4f05a29190dd2ca6e8363971584e3367b4b96928e320cf269b7d033547230260364fd2728a36229168d16430e09d73c50a01a14a30610d53f082a57b26ce00cd0a52eca45e57b986e040c910f35a6a33af16c40501515be76ba1340e419c06523d46c95629d36b0c2b72f15b2f44563803b50819853258328564c6522d47a5d6632c3c9b5b41884cd9c0d12b1de32c7d07cd7803568080c366a391b73 (by decide +kernel)) (s 136 (k 6 8 12 0x33590aa274a536060c0ae1d642869ae63235852891be612f534d15497ccd8f90676329b8507a5460d019d2bd58ea6ab2cea472acbd615b249215a8e46d12f1cb54fb8d03391acc0ad469f17814a391f930553d7234e5235c9b719bbdc66df35e30d466b506a973b6428dc82b1480d1bcce6c91828d30678b4a158ed3eea43628c3244e5b24d80cec75cc164e33568a39dabc90536ef3a130a6916a3fadf2e509fbd4615c8d7cc314197f78337c8f029ca327b5eb06709f21b14763c1a8b217975d6509966429e6b81b73 (by decide +kernel)) (k 6 7 11 0x4911ac0d9f435238c893ae77d1b035fac2b8cf1e57e814d9c8f72b5e32631a60cd72db48a4e6cdd7eb01b234a2968c351a294d062892c32b5de8b5d951c8db2e5cadba1ef996a685a5d8f724358f5b5b69148cd9a8e33233bb00ad146be4850649845a7c528cf6af056930d9a9e47f5a264ee4cb5ca40d0d9baa8d3feb0667b4d95972cf6be7799b018a34bb1b73 (by decide +kernel)))))))) (k 6 7 11 0x53711ad4fb4c51e62babb1d2a92f32f8a81964c96682d1be12e30be198c5284d5a58a6c29f25b251324e41ae0a2b066234e9bbd892ece966a6311addc486f8aed3a44b022b61a8ef354456985aac726a3b4af32500bde0b656e4175723 (by decide +kernel))))))))) (s 127 (s 94 (s 117 (k 6 8 13 0x9c8204f1a1b7d8ddbde9dd60b569894e60b7462b03eac5205f13035105e0d5a2f00f8db75d4bcd1a80dbd5032ad55422f2873450581ad7088a1dd71b74b1244b5f56035e8b50a6c51a1071b4726c0ac88c6695e08f4b8695aad9fa4e129bae095ca4131c3027088a063d29544de9b5cd7335e89de56811f8cb786a3a4c872d281c6440263d1b5603669a82be291500a6a31aa408d54b4a889a92b118f3 (by decide +kernel)) (s 111 (k 6 7 11 0x368276bab14e2855955757296ac498a55496ed7c1f9d5a331dbe90101abbca170103ab460416235a9044cca9c2d06becbc3403986d85aac4b42ed902c1ca6872b570423726db7822d26ea20b45026ac8b (by decide +kernel)) (s 113 (k 6 8 13 0x6282669d39c477973dcbe25a889bcd22eac19af79020d60985262ce1a73cc8e5686ae30a68b5a6911d33ad068d0724639229ae03409e6488449588c99c2459d408b1a68d7d404cd314220dea416752560a1c69aa5fa846d59ac8aac066940e2932092838ee25825d6ab6a1ac17c4d32966a0f084dcb81e38807af637811eb5a578acd26703ad68e9c65111cade0636acd5b20119d56a3 (by decide +kernel)) (k 6 8 13 0x55308dcb22494b910625ded72016d90149bc98c0b350e68c89aa5a86b77f52d30aff9cc911c112d33ac12b5c391c41a449a6236482b41ce384523cc95667a8f6c72efea2ac471b52806910ab3acd4386c1123c19642920d225cab851a350af223990e840ce6f52227cf315a758971dab7f82291b666817911a6edfd4559108f464cdd6a308af224ff20922a2775e66d7c6562b44992cd74a092ea2823fcdd5948c99b6d00db400d6a49572c133b5006223c9ca8801e36c80a1ed644e6b (by decide +kernel))))) (s 88 (s 93 (k 6 8 12 0x24884ee0bb3ac80c93e40111198ce68335c692b4a0021d640081da15c42e7e98b219e5528cd311d8c99ea90c1eaab47843b002c9e65eb011c39d568d804dd3454982828809d7b5b65c705836005d2b3e42002930413bcb2cc727062d2b1adb6ccd4accb2ce5090c1ad0af146e0011ed7359249267cab1aad2182d4ef3942739ba02d07ea412f76ec3413b5a13a4a5e090263cf1257bed022560588e8b (by decide +kernel)) (s 117 (k 6 8 12 0x12480e608230abc89ec32d11b5a53842bef0c88c922911c730c88f1a138710ac946812d5f5b169cc9533f5852ad21e36331a14d5e3813118f33c9b33ba0d4e0d679b19e506658bfae16ccd317a5e379b77de4cb8eedddb3e395b64656331a04c104e188d46a9fa42784392a0d4267b58bf87dbeac4e398d6c5b674b451ab195c384fb787e91e5e76946dce3ba2e5ebc46679b188e060cde73419adc998d3e410160101004d8b19a871562c328dd082331c3dca1f48c6ac010dccf904bac0b (by decide +kernel)) (s 113 (k 6 8 14 0x2400580a55a097670352a0689d8b6a4e6ab41223266096a01dd361a274ee2bf42099824a27ba6035262942fabc006cb58899aad4e62cd120888de6d915799a75a575857b5865b690db682d624262371b2db3cad3a5aed9d2e9274e4cac19acda9a9c0664900f5b16d98e21c00a51b833f541ab46e60016f0026c588e060b4c68062c8b2bded254e587e7394e1d775acd0e252ab825d98d63df991393858513a0627e7c3c501d69596a3 (by decide +kernel)) (s 105 (k 6 7 13 0x2b2a0422d62d73e23815e0699ed5d0695623e9ae029e77da040a473cce254b02d8b21a0d2bc4b824a8460b07200041ed1be0e0047d27355202239b178345ad5d28cf221da5414c768f0f6a512aeb3db779564423b184dba5532f2f2502127898a09266dd6835b81461a04d16c53006588f124741adde940988c56a5006c5cd7aa67d925ed95a22d4ad8be5f0136c6d4f4b (by decide +kernel)) (k 6 8 14 0x5b60560587260b6c59629a2625c982d227ae24b2e6b2519aa3251e6735089401c3326093bc96c35723439034e91026ac46e4dd6ede2742e0354440e96871129788c0bbcb77dbccfb225afcd4775e96d95a1b133f5be7cb74ad3380345bfd6a33da03c4c10008eb20a05928100e150bdd1128fd2ddd4e040047a5d66b235f40b6389411bb305f20630d1bc59f596d764d711a7307d28cd39c00783444fe1db82df03cd195adcc08a34da9b4cb4562e4404f86b9f1e48b6cbf8018802e6b2519a2314478c798005aae8102ea581643f5acdee97284cf6a7759b1cf07ebbdf978333f54e6a58a59ba37f15b53983359ab5fc0d4d05355924f6a778e0d7837add2e146834f6b778ee7b5a919e736ca3705c3809a6c4e970f1dc08ab11c0d8b (by decide +kernel)))))) (s 100 (s 111 (k 6 7 11 0x116ef624513b530489dab9a5a86288f9a26efaa6a5c0d21bc3b1afca5b45d2fa6197758560b5888b05af96a68a2c6c8d6f9354270300c5d566aa432026ac09021c998d1a80e0b6a9ccbbadab (by decide +kernel)) (s 117 (k 6 8 14 0x11b5533483ca1562c16253c88ab4af218af1c558bd2604e9349118251939ebee8ab9a418a851101246a99aa260b615a082ac32279accb2540340a54235c90d8b0e6b95cbd3c4ad762da68523395b894afa4076b2a6897e5d6b95e40dbfabc4b1655b2468160ec4c1727abd316099f75e27ab2ac5441135c91695ad6aaf9225ae430ae6b688ddda690220a60922e04c460b004024362c79e2867ab873ca01a0982056034cf51a9eb4f3244a7ad7b1ae4af53c72842263904a130ac884663 (by decide +kernel)) (s 101 (k 6 8 14 0xd11214a92f4a445c7245a0cd4d489077922166035a9466b5408d32b5d122cfac4296630510e9006ad7fd62cd32391ac429608091e0d120a932bd1f2226b9f222e6b3db7966256b7be7cbc4e97bca9007b902eb5b82ae07496dadb4882bbb2c9de56f29a04c03331ae9349667a341be06acba256f0218666a5c8d76f0d9719b808a7985381a0a944004fd29465a961cef2393a3b3b9be1001704a50cb52c463931235c40c26636f8e7b229203f364e01daf370153314cccb559e790d6996e056a0c0989643851ce28b7facf6fd796630512070aa1274e9224378708b219ae295e6dcf6ad3d71ad9992401b0e9d254a177b8d09684dd20126890d6f5c0eab (by decide +kernel)) (k 6 8 12 0x6224a49815a44837262a25f572b35a470af2b0639c8f701af5c341913f552e0b4486555d24c8c3566af933c2990fd6924322c160f495488f06a910b9ae20e416d99a3cc2990c46a90c6a91574a8c1ad62a1cc540779e06332eeb3270939adcc8a8b80d1262be4038250cb1522726085149f90489e89ed6096a15338203daccb22735a28891d7927ca4084af17ea4082acd201a6b535c95350298ed22e4469005588ec6d3548882b8648b14ab11864a88a47a31da234d33de06a5196d4c06dd22659562354a5667a9699a5a98535cf5e0352b9ca265957034cf6a72321e64480a9e6595ff92a2265857f91c88c7267c8c8709da44cb22735933 (by decide +kernel))))) (s 106 (s 93 (k 6 7 13 0x25b4a044be8f822ca5f49021d417b5a13c4996d70461640bf56292c8132ced705824e904e0c5a73050ae60b375c18aab04964098dfd4085702510eb6b82c06b911b9dd0bd6d361df75d4b4d2bf5ac4ce233076f0262739956894bf1409b17397027ce439d57a305c4b8e4689590afd1d2548b0a7558f3 (by decide +kernel)) (s 95 (k 6 7 12 0x1990562e322cea31894a9ac8b95a9b6eb4da15c591dc1f1b1643cc8562b48852256155bba3029dd66a0b44829b93aacd7c7001779abd75a2a68c9522c48035ebce449cd7b946f6016890e9aabd73a125d60b48baaecb (by decide +kernel)) (s 101 (k 6 7 12 0xc446e8f151ee4440c126459b0dc0400a7eae028aa258136cb670734a58d6d99a30edf14e78a8d13d55b5c7a322d168f61aa1c60aec81a0a95929d381800a6c354701660c2f04260b588d94ace98a2423818280c09c16ea1dd288369375e263b9d3819287332745a7a321c2a65c19d46b973e8c56dd3d20dfafd6bd4706b349d1186ce060bb97a8180eab (by decide +kernel)) (s 99 (k 6 7 11 0x206cd62d2bf4009580a12935d971970640216bb344e2db2e068951a2cd23129dd64aaa01b9a2409230c90227e62a94de69508808649cfab11a043511b34a5997f9ebd55a9aad5e8cd134535d97c3 (by decide +kernel)) (k 6 8 14 0x296b6546a794d50aa0145d755b6416a8c8b4488d4a60a131db77f500c2b45bb577cadb28ca80abad7205c8f94af3dcad742364c615f0d2b14a5f29dac2f4661950bc2cd972bb4a2eb2ad33652a9c4a0e6a9dbe0e9c01a95ad6035668566354d9e595a4bc8b5ca77d1008604faba2e320a1ceae33d419726efb582579c3426999cb9772c52bce92fdf68d27404fab4e61370aa9b2f420abb90099a88b2c2690d6608b2c26b2d72604d79ca61bca56b7c839cdeb9d02da25ac09f570305da06cf0409c1c26dd6d6bcdf2ddd38536c78991f560314aded40154d95a19da9542ccd2d40e1800979d11bbeabdab2d4705ce714b365a8dcbd2b9d18571942f2902365683405dcb819a8736f0a01ca5a81c00a382e6b (by decide +kernel)))))) (s 82 (s 101 (k 6 8 12 0xcdc70402adb68f3151b6d1e281adb6a8dce1e0655a96435131a173a56406e401ae7381e0dab5539b84d54060c523c9ac941ba9590d6a9193750e7334ab99efc41ae0098964cc86db538947459a2507b1aa3e14cd66e1735c3e11f9b56093581806cc001c31489133027059cd010116c6f0c7874c5307ba9914428970342673406e44f81bd755fa666c8124ad386a1c42e9ce18af91d7aca566415824a0264cc53899aec6f8e0431e62933c14d28c8b (by decide +kernel)) (k 6 8 14 0x16890d4811767de44bcd68ba2035fe99ac2691090799e4570680a6ab23eacc9967d429ab227c913934501877a0aeaf4b2cf50f268a8329795067860ab94da24e410c28ababac9926b32c568508f34b5f2856f5e543c9a19b3dcc98930cf51924654c469d15e2352b151e64593394b2de1ee4c483ce26466019b6deadc8a9bcd79bc019b958d0180cee4a3726c34529ccd3a4042675924ad0c6a322e0bdce893b0dd2db3a0c6334289746e5ae74e335aa0664db2697e3b3d06981f560366b2f72d201ab5b6566917357942e45f5de4fb91f356331a8ef24922c28cf034c803409f563ce8b (by decide +kernel))) (s 112 (s 73 (k 6 7 10 0x3a8d053a83321b3505b58cd7511a8ce0bfc993019e4441e2368b05a5594a91199381fe4169508d12e38e639a5489cc51789644705a8c52d34eb4bc1908913c8bace8ab0644164cd14efcce668b8695b64018db0679128dab6cba80c12d4a3eaf4b (by decide +kernel)) (k 6 8 14 0x8b614be8181b6068a6401a4426623488bc82c46b35080086a8cc779eaa3d66c00105ce401139182d454357a59aa9e37831d52823351bc86edda6a9ee9c2dd225933dc886efcb5bbf0c2d16f1d4bdc9a46b12c369091c0d86e14801b1649f2100c2089ea0dad445cc8eac5f52ad32df980c546f448b99046236c6ab6688ba2a4cc819bb369a0c8b0428b750105cd6d60a2a4422f2c56c00d2208d191aad220de0ccab1c91cd2541c11830d20382c99e290d1ac3688db692dbacc9ba4009e6a1b44744dce47566ae952de9b31c7cade9ccd2258d6c582b1e4c072956ad70583381853 (by decide +kernel))) (s 73 (k 6 6 10 0x4f5021455d1f192bcc9e9c66ce60b19a64c06f9727cd1749257bdcb3273503cc8570c9104875825533464c46599a22f23266d3568948815c464b6088e5b4d318354758f3 (by decide +kernel)) (k 6 8 16 0x95b044c1ca770107ae499cd1135c8f7a2db6ca8f0991cce6e8262528889b16ab7a936b1751304b5c88309ccd5e8448c76e8d0e2ad3a4ac09d4b4cc4d1135c882668b1f9311a65e33d49dc4680e0416b969bd4959cd4a09de8aba2d55068911245d7e93a6c59ac863d7294d422789eac99ad799ea32510cd4a63358879a0d1be68a94a7b49b40963ab266ab68b57abd1cad6202eab7cb7cf5703f1a6d04af59af4e8b552db75b17348cde881076d3702153eac6691309b0c0200750e6c58cd620664cccb21a64d38f2ef3a06d324ad220f3119ed4aa51a6a6ab639e5b4d1e2d3266e30db35e962ddbccdf09c7212b16b37c756ab4158f4ae68898f355ab982c469567363bad74ac9992872c68c8b (by decide +kernel))))))))) (s 133 (s 100 (s 119 (k 6 7 13 0x99848b329b1f035a8899cd0062eb84c43600696e4e926349d2a18b95ac494d96b10b395af5c5344d16e9745e13848077a0ab748066054cf40025639a06000d395a446ac73400193c5aab52be094aaccb75f3a05a10856963c8850dd506900cf6b2d4a7558a528c6e9abdaa13263cecb (by decide +kernel)) (s 123 (k 6 7 12 0xc944d9357296bcc9c321d5fb89379a1dc4b4b04b5196ea81d46f319274bb2c69b2d157e60a67402424e9765ca82668a7fd18fc8f690e4b1e62bf9312069e24079f567911ad414cd43863f4b841913c45bf51d72480c531e2cf240de008734d969b305b60575da25a917689e43f2d8b (by decide +kernel)) (s 99 (k 6 7 11 0x33364871169467ba811e0d12a49f64b34f6a50ab452bbae932521ab94c2d524f24b1e7699da14d04f2475643b4c6d5a91bacf147908e537549b2ead07a3856994fb4a839aa686091e79904f563c5ae8b (by decide +kernel)) (s 107 (k 6 7 9 0x220ba59cda001c76b6dc2825cd47baed01d04188f2dd502e4db8805861ccf2a9d2c40f305ca4143a2dd3f449401cc92a59ab5f4148a4a34ca8409951f5e659380cbb252f15a8d6a9597231ae52d4346b4b8a14990d1a52c4663 (by decide +kernel)) (k 6 8 13 0x49d0720133e5e0ef2550479a64b5de52a087401d8ef2579ed3dbe43cd2b54b0f2359a704ed6a526874c86a9a4e2909a7812b4ca8526ac5445a8df35d4b8276b669d44916674cc6ab56af2b78011beda4c86acd2559a682576a1c00c590c26aad1003068763443825c72c5a22314b5312d7a354aa52b54f562b1704c529962fa8e986458a132fc0a29721d6cb6acc64ce15e70ba34870c5000c5b2ad0c4d18f85103cce6c9f756455c135c8044a9f206bc5a4ce16324af046ea20b801c6d5e96cb7ab54d3246346390ae83061b66bccabd5bd7da74976f81149b5dabcf16ad32ae09ae5d31df164171698892ed28986e8992eebe02a235569b0ead6b06860f0ea31ba569278298c156815ec6973118f34ae8b (by decide +kernel)))))) (s 94 (s 105 (k 6 7 13 0x3ed11a558d04e8b56835eb214ce68d711f96a999a243a1a60ad2570a74c09059a8278e3cea024f33239bd414c12889e1c3a675d2646431c824e9041274990b5aa52a0823d186d461a8d305a54c5d16950d38208f4b (by decide +kernel)) (s 95 (k 6 7 12 0x1290a6e5062332e4dc8700087afb91075d966305a24235c8b933bd791a75d9634eabbcd5625c983046a851034e368d7aaecbd2ef355779ad5e536e8d5d96097afa404e6b3c98112b74b04c58d16e9492d2b6a65ad49404e8b (by decide +kernel)) (k 6 8 13 0x8d33cd22468896afaa8b2caa45679b93ca10dbcb93ca75013c2417b910671ae0fa6cb1afa59648bcd6eb65e6bb8d1ad4929eadc41603c52f74981a6093e205c98e6b349d10d31ced3a3004e0b35a82cfc51666745a9435e0b71a0c31a5e24d8348529a8699cc19098e6b4270973f7220c78a09ac668d20b05af948704840d3d2c07c31ca25ca6b19ab3459acdeadc812d4b37ab72710cef30a2c3a604e1c16a914e779231358a66f026a93e6933861692b8da20c6335c6d309cdab54a57082745e8e110b9dcb9623cbb1a791619663f49d4d7694ef99c2592562962e294ab2ed2b460599d32c96709d9356098b1a758d382ed33781795b65c046813324ac46dd0278704e36c919357636b6d030658d3a2cb2d52796669aacb71ad505bed94d135634e1e96a3 (by decide +kernel)))) (s 88 (s 105 (k 6 7 12 0x3f2c40b7ea95a8ab11c25150e3a4af148e04705aa566f0856191279aa608299920d5c853c64460c590dc6e5f093211d8d15cebb46bb55e54763c55e413508f4b7cb8d1acd961f68d06f362958666f9151aec38d621bec2969cdc6ad771a3580b00b46837d852fe9460b6f314c12d534c4663 (by decide +kernel)) (s 95 (k 6 7 12 0x19986cb69b578a415c11354f8d32e186c590f7274e3824e88cc56913451a52109ce146112abcca365ecb1a66385aa79b75b91c6b0b2f150625a97988f4b04991a936b55972b49587062c09cd6e9fa33e90d732350248bba4ce238604e8b (by decide +kernel)) (s 90 (k 6 7 11 0x2f22b773043a70d13e204e6c5c2096504a0e181362e6bd502f992bd8a0982db155e2d4a357a5de5fbd958da6e6494bf1ab1678b1690240596a4c16b071c16597e59024aa19ac099652f827293a323261b7eb28c08d26ae8bfca0d23a4ca920bcc9678745fa6cfe4294e18d93f467d5b95d16658d3 (by decide +kernel)) (k 6 8 13 0xe963c68e90a4135c1516347e234f1110583e7cd413a469f688cc6c592dc469c1628de0c413586772bc1af0441d1684f862ae34c989062c6b55a94c368a58b166ab4c834827182608343251779a3c56eaa56d505e2806986d326e374b070fa460855316fcc66bed6aa2f4b548b8668b1a62b05daaa98b32c3686d327592109706047e18b026ecc546f55a94c580b8cc6b1e04dc6829c62ccb4dbe962c69a4cb588150735dad523882c84334c826325b594ae6bc5784363d56a720b44a1cc0d3e1c2606be902a5c58e20b87e8c025390590d2aa62c558f821a1937e603 (by decide +kernel))))) (s 106 (s 95 (k 6 7 13 0x37274d0fb528e84385167508d716592b2d770a49749eae9375b2d9643327b9ccb93a8298b114cf3312b2e922c8da7402cb318d329a6c1bdc3938d2cb91f844c29aade02cc1740d0522ddc18e5519d9755bed948d37da3411ca7e91955e9723469cad374e40a769e02cd323557a6468c9d96097afa564c404e6b (by decide +kernel)) (s 90 (k 6 7 12 0xc6bb771ae5f831096cb66856c1725d6d5a21b3525a97550364f0da77953ca392d2e482c6a98be184c56c1e64c51219c69e955313f31672a615345e90274ac56da2d32b5d28d8a798c69cad119304a51c835d8aab32f7263431f35a58a97954d51604c56d1695532f5e74cba354d1664f12955464c68b9aecb (by decide +kernel)) (k 6 9 15 0x4d1efb74b9ad5a9504a3f3b86d9a0e78af4631a62351215faff3cc0d371bd54590d9adb2bc72ea11a14dd5ebaf02705e2143262d1297b14d410266a0809a6714cb1a7c34e653632230b902360b11af5444c29a6daa624dac535e91963358a0809ba4c0d7d28291b35d9719361ad5e6586d0266abc1af65f0dd44a141227eadc829e10d754c6469e96ebd7c16234c9ea857c27a62df980c10511459a8b321a08d332cc6d50d779adc71a658128b15a344a0481382dcb7da94935b89781359a7479b33409a5705e333448fcf166e658d3eac668cdbadd3d588da2cc9acd7e3cd16192570404c982884262db30004d10219209e34ca50e9b16ecc7223446c136c984adf688d6265922f75d49595745826d2136cb2ae528cd130b65a51d975ba65255baa5729466c3ab326bb5cb3289a2c86a52cb32735a22b429e2528c95465a242804eadc317a3 (by decide +kernel)))) (s 112 (s 90 (k 6 7 11 0x19ac0ef19ac2dbe701995c0d653a707c96334683344b1bfc8d40663bcf0d2cb2d589d782d5345b29d653288cc9d55a64189acb30419b55b5697658262f28c2ad2e6953358884ae8b04c9813 (by decide +kernel)) (k 6 9 14 0x1d220806d06759026336ab4ab3ab23c2026334682cc36826098b0da04d39f0e9556910861b4880cc369811a565813110241aea91a69649b4884e256c5a658f4a4e3a850d382ff222958b326fcc36cd692ad5e4101365b0962e0859f0c074a2b3cd19ef842390895225e74823531fd56315b046a63cc9040ccd5d4d986d066434c9e320cbab0db544e09351918b1666911250786deaeb240d46b6cba9b7ca4afeac69340788ad0188d8b0dbd5240b1664c09bb381a745955b94c89595e153b268880638eb2544dafcd498ad87e756ab7aab295991d4079581a665824e90435c2efc6acb2fc7db88d332fab54c11299865c1a819d24d4abe518b0dab79d6899664c5986de0d4093bf81131cd2aa406235e679f495f8788cc9d960911a0c3182608093262311a97c12d7b913c390434829599362d95a8a6b5233d2c09933 (by decide +kernel))) (s 118 (s 73 (k 6 7 10 0x266a08c8096a2be8f0482e4559934da57bab53f7e074d2a0bd1aa7ce834eb9a4ab4a61964b3c31c913aae368573125358f3acf77fcc13321a4e8799a4cbc177982320f12b2cad0904189055933 (by decide +kernel)) (k 6 8 14 0x6d3266588cbc134db1218f82323f30196438894be6b7503a5112cc22f624256c5d12305bb3ccf519735b85459ed001ce6e257b6eb09d4d5c1649b49904838558ad61b17a32cc334393aaabbcc866862cf69979aa263368939a6d9a4da95ed9a18bf1ae52fb1afb4eb7e024e8ccc08c5cad3a0e556ab68897b54d644d36cd7a54f9e1adb67a18b618f30da135ab0da5464cd274c0a83cd2687048f699362ef389663167444dd2fb4c8fcdd204fab6531e5d7b11964cc368268f820da94354ad8b7662963e08c80311a835c96a8b348300495a409c17a3a49d18ebd94cbd54d497635bb927871dc5695197f18ad2a32ff4c362c799ae2249e7791e3cd34813eac29d8d021d60944c15665a262464b60398c177da04c4ba51e0701204c019362c998b3 (by decide +kernel))) (k 6 7 11 0x5cd658fc50553d4609cee0cc99c6548520cc6998ed23dc98e3406b92a463051e9659327502786b904813abc56897f0c79ae4136cd4745b0d0c93371b6dcd8035cd8d5bed98051c161b40fa3 (by decide +kernel)))))))) (s 139 (s 106 (s 93 (k 6 7 13 0xc4f5f99ea3a4afd2f3606f356f3a324a6d7895bc0b2acd2fdc5265b53e5b1a65c3da8ace6dde4368fc3d5c6f8414ed08d5786d60c098a572414f12818e76b0065babd6a853551502c7825bf362e5479c0d74e6bc332e54797488f0299cd8501896fcc69ca81407afca01f30362f95f375036a6aafde16ed604594a655c6d357e63ceab (by decide +kernel)) (s 101 (k 6 7 13 0x8698c46bd53055e38f96137488d86c0c18136c9b0f89ca3d57cbc4b52c6b36c6dee93670dd8a0c665c2d6d4cc0e40852c1ce71408a3c51e76361aa62983e4441fcb05440e11dc53e3c48169ca2d06a7008c743f4e17f4c2d1e7c1f8aa65dd6c34786b400b1190de6aab50d9e465ddeabb474e72000b73037aeab (by decide +kernel)) (k 6 8 14 0x6ab2c53127e4e6bf72a62932c53833261358e15f9a1e2d0667a74e1599634de695771bc028cbd2ed314042ae24f5f2d04314c665b289765c52688d1a96658d30c9570515861465e97d5967f2fcc3342d5dba84afc0cb49a540062808d727a72be46049bf31a62a15fd2e55cfd307504b786659939c92d1e75dd55c016a9dbc96f0ccb0cd02bc46c0322a6736ab7e7a5dd6c3572551405ea4280481aaf004afd5a94e1bcdbac0be4d50a85317e0c416d3067dd6a3cc9736495756a5f2795abc508c46aa629a865bd7cafdccaeb21c0de38b7ae66673d5ca97735a2405c9714fcd5239924ae2906b5376f696487330c962471a9e8f12be2b6b32c2b09a743471a7525fa768cb54af1a3f3baf923471b14fcc268262989f26a999604e1d0e8b (by decide +kernel)))) (s 94 (s 117 (k 6 7 11 0x3102c7478b94ac97881f001255a351658a76a02815d199775825969567942c52d53dd418c546bc4578359abb4cf67ca64b02dd628736c31a16ea836db98e526515e8c2be569a85a8c6480fb551e285d73f4e67801679519a40f3085a97e934b802c168216bcc52044722728577962e1cf935357855c7354f8f4623 (by decide +kernel)) (k 6 8 13 0x1990a95ec9d7033c9d48c19e4e84967c9183cc94508040f31a163cf93f9ca8a42c7223cc893d7b215c562b6e9cbec8f00847e5a254f14daf2a96fceebe51e00b2cc634da6b0548d3042cf3d98ae4725834d2ac4783fcf658765a995996a92aeca042575e2594ab997d58f02988d39ac36a152ed42c47f95ab2a4c30cb9190d524465126ca442aecd965343b8032e46bb5a6ef38ac3243b2442ad06b0c47a3266234980d961555c9c5eaf1f2e5e183b511ba4405765930a9b6d6db802acb1264b446ed3a787831da34554047393501856e3628413332f4b (by decide +kernel))) (s 100 (s 73 (k 6 8 13 0x571480831da4c090468f04b85089d564a229314220613446b5093ba21e648e22f80aa588dba10a331993c5d48f6015e863bac190ea636af32442aff2448ac14cfc91a11e21421e32342c99e21911a7300f9654eea57c90b1a679a5ad5c3940463b6462350a42ed0bd4a451331e642bf642f31f64aa16ed2562304952148d6b7c88c1b5c1201523c994d13eaa1056b5a6df18214a28715f25083234fd7b21595392e8b71a0e53d498f414a5aa5a9673e654ce68930cb5704c5608d30cf0e8b751101458baf4b (by decide +kernel)) (s 67 (k 6 8 12 0x26997d2152ae4cf1ebe48780ac0813342f560217bcd9e05aef73e62af28f84c8674f1b1795212219336521735520a43b1e352c54c4053e86aad588c180c1932178b7f821aa8b24356aa0ed3151581ad7aa35e352f06c5ba444881d782a4e069a7b3e371c305f1872511b16a58256f8ac39af5ec58ba24b11bd10c1e3e289d8ba1d16db7b2b7d1627ecade47a2b014e554a8fd526715ea906a91b670a6aa25da937104725a027a2fb3836da4a23b1a96c5913 (by decide +kernel)) (k 6 9 14 0x31aa32eeb4482a858247bce0cc9c2a9e55f4b92ef2c084258350d34da85f578e8e489ea2c64228cbd56b15ba99c835624d92354921b02a42c99e38a67202a55a35ad144993711a241a7ab5dcabc2a9e55e977582e21590a1090a21d5e255a575ca85f4076a124d0be2b2a52fd54f21c9745aa882ac5936380d5aab0f1a2814361b3c1291871cd904899bad01190db2f555b178a246da69a14588fb247b1455414dd300d4870b6c6c5913e4b5150268f3352af6a24c69c2d122afa5cac5e55dc68a986af18ac4993355fcc910cc02b81a76ae34bbac18ad23188315d0ed6eb54852a6288743923466725d1643414aac60a6374b861e6549b68531235f1b8218a98702ae0c096d5e2d9c8407155c2d21ac34873cc8698c6abe1d0d8b0495455ac55162a3df3247a1d2406c5d25558baac89e13 (by decide +kernel)))) (s 88 (s 118 (k 6 7 11 0x1d969b29222f10b1e7d904a119609520a6cb5dd4846835386304b52109326688f0e6b29ad2a6d59513359ac1f21467f0d0b327ea4c10aadb4470e39aa49bb6d1085c0f1d8d1ca9e4cd86e0ee841136da855354f81b0d8be4fa529d98a6c02f444d0b4e7abd40e8b (by decide +kernel)) (k 6 8 15 0xe4aed53a6d6211f1d76884e60a34cc64aa742e9965066a099a0df023d2f328451885609422811d16d3733a5964b284d8badac099d6dd26211c0cf6873cfc5dbb2a8c6bc54e8be5b2d1a210568ba7d8f39aa4682c4ca7763c89e582508cfc7c469a8f10aec5b36dbaa14a0cb4dac4fcda6d131313e4e929ecbf1fe496c30d2d8b562b69ac485833e49139345e2a1387ca9796c18b81a2d86db84d558f225134d026c4ff2a5c9326fcdd2c22956910ab424a6a926f0086f1d46856588f06aac7a6d3da6762f86aae911a5f8db6aaaed106362d39b2d425c893cb053628318d3070e597cb16220644db699f293aae69e62eb42222f2c603 (by decide +kernel))) (s 112 (s 73 (k 6 7 13 0x234e8abf3210b11a25c441c130cbe0eb51aa804a12e2112e14e00c7c355c547159936ca165e8a57a2a16235da3421d54663eca81cc0d17c715d162376f0c827ab018a58165e98a582578b4ca8ae8ab07c456a3d2f11007e485e858d3c6ef6acc910ab29a441a6793021122ec049a178b4488515933 (by decide +kernel)) (s 67 (k 6 8 14 0x4533fafd2658bfa8cf2662ac10bacc062fe012bec6098dbc16cd8dd99335412ad0b80a5a2d9163cb9ab6d811cd53639065baf64990239aa6c6b594d3e08d8ade7534ab43c9903c6436c8ad8060842f1499d4d322940d860d8010a27824470335104cdab62d5495dba14052d86d4d4a35a7cd0b804307c5880d5aab1fc0c9aa50a285324d5a8d56428eae8bece5fd92608c5284aa00d285d572335a0c0ae6b579c2d5e48e724c07c8840c5285a96c5913 (by decide +kernel)) (k 6 8 14 0xcb58936d1316d34db44aac72a6a62d6b71a6426515e58b718ab5137a2156a60e18bc276930a747afd2f92379508d21933ecde54745eaf94053da9d4731ccc10fb39de003186c5aa931419332f3213499d136d23b0d86356c18b6da2a4dfab1c988629eeb61ab2dac39cbb03860043086c5b6d25b033265b55691c9983332db6de581371a517560b6356425ed592897d54ac87f961b16235958b326fce72844c867656b7487371a84eac580d142aafb20cc89853 (by decide +kernel)))) (s 118 (s 73 (k 6 7 13 0x3b2757796509ebcc9131c6eb0a42c79864abb2dd6897aec1952b2a8ad19cde177fe5eb81aa44f019937511750b42b9cc31eb43f925485d4d427a5badd506c5683642172415baf87af46eaf7c0e8b8da84ca24fb3979964a446162efecf9c88c079b5053652aac8f10b118a448c6f9304491933 (by decide +kernel)) (k 6 8 14 0x1da84236e8102f5444c79bcd1e09fafecb7733e1b98d1e775993eced0f0d60f84de6fa529d9c069afc1e775b17d985ba1fbdd739a9ad48a5a68f12648588c9569a780f5d169b478737f3ddde8c1a8d59138dab424ead948965c48c9d4d344839b16ca94d7917bdb4c62f0984d4239ad5d444d96c0948d2afd4e089b1604cb6dde3b419913f255c89d5d654812a564c38246462ccb26769b4a16190cbd75664d1804a3df09b176990e4178a5eba2ff213508468930a7d91218ec6c8c1267ebdd5a9e253695306216ea60ab32f554896c987317cf20c9bcd3285026604b62c998b3 (by decide +kernel))) (k 6 5 7 0x291e2a985cd1684d368d0e9ca985c98a2c2bc4fbe235e215933 (by decide +kernel)))))))) (s 145 (s 67 (s 112 (k 6 8 16 0x1e5525942d6b9a05a95795ac43259255c26f5196c38ac998a466c2d053c570a8ddaf8a26654db69970366a29a9c9e2d9508a14af2ab42f4ba5aaa4374a9f20409113d5f210c374886ad1f21143c5a0e96af4b4506d9f46c7087bcf552be979aaa5b5553d541a437025b0d9184bc52a0d4232af269f7ae2a4eb5e11d81ad2a52d1a1cd7aa23caab9529f8a2018431511e54305abc55e30e2b62c16a1352701d23a05abbca9fa3447d67c62cab3c82e96c5358cd63e158f11829b18f5ad2ba2cf220cf14d16334152eb3f400450c9334434cb0e130776156c5993 (by decide +kernel)) (s 118 (k 6 7 13 0x2a6c5e3c322a8069bcdc49a829cab52de05a6da19cd76014f7806474806aa1e1362ce6f64c9c64af42a2deb39a1c00ca579d22a86c7b2b5310f0afa2c86b12a50b32623ecb9229128464dd2679f752227c0531c8002d86f9f83002a1b17358cd0aeb420e8abde7a8269d644e069d1526f32c134902a074e9205426ba4d0326c5933 (by decide +kernel)) (k 6 8 14 0xec9975e09c96b35951e5d4f28431362e6f29a27b1f67cf634b15a4c55a0b6289b94d63d1823d2d5227a2e86e339bc9d04cf935485d92a8a6a1182d8a267a5b6d2aedb4cb4244a100e6b19b45973e492d25a8464c568862e064b446c51336da214fc50a11362ec64b68997f65c94411c86526e65a249bc56082a5caf9fc986b913a9f4362e6bd5a2763d18f942d93358cda9abc11956a9b59ad89aa4f9aa228715c294d72ec4236af92d48cd6f555e960955a3c53f415e8350f621e25664119e442a6460a9fa5bd729253252c16261ba4450e6ba2c0b (by decide +kernel)))) (s 73 (s 99 (k 6 8 12 0x39732e3e52cf0ea0495451962b6a84681282ad6aeb41e8d728dcc911005bad0cf01273b4b69d68f0ccb44890eaeb41cd6090c99f35e5e2919a658a6028bad0609459a1d054d624c97e8969540e2bbcd0acd061a5f145423c188d19b14d433787d424d17bd5315834780564c14cd6659a6aa68d24cc9582d0f3000965f055e8ce68002eeb2182e0133459c22ad06400866f1d0e22862aa902eef5ae8b (by decide +kernel)) (s 117 (k 6 7 10 0x1caf582eb96ef7ce01085a56537b8c413957dac5703573942ecfa8170d2b45c3b57a5ccd95e0a117060495c21943873d48509f4a87b5aaa8c3b5735b6429cf5b439403219867634b9c7a1ed68b42f3e670ab468365a1c750be4b74a1e86058d3 (by decide +kernel)) (s 111 (k 6 8 14 0xe692d9acb315eacd0d3ea9c94fe6f29e8d3b58bea86875a30140cd02dab19a335ab1a455570e15012d5380c1f5665e2d2be102a24d6737d44382aed552839af6b54a1ed4061fcb851c1b2499b8f536a55b7a0c0a6b1a63370e057b4e8f8e36ad528c579aeab8545c18142d802a19cda15419d260d545341c5654ce6c2b57085fe7a570b158a7aa2aab25a870204c55560e6b127cb37f5023df96c089135ed6337aaabf5040b6ace6c56e4c3235c171a079ad11ae1597370836425e8d00bc698e68457a95142abc1fa853d01e85a9f71a038d38a19b81eaab02d0b (by decide +kernel)) (k 6 8 14 0x1660f7796519957af562bf9c1a16f98af9413af144386efe481e82c79921d563cff2b447bbf32d5de56bbad803c82d7ea4332d588cab04d82c88218f3d503dc52872860e2b2668b4744d001a20d0c0b15ad455ee887ca8b9582446e910078931592c568ad2aee4d4957a024f6bb48e7cf452e30c49d568374d8100784d7210c32244632d84639325bb454d07158f39af5568799bcb9ae7438dd321699405c2c906433e4dd4b9b99e05760cbf195e0e7203d4d40e679102b357efc0b23cc0aeb7af2e722901b66e879d8c52134d43865ed6390005cd65b70aa802225e648874641ce4b468369b081056f44cb01903c7283d1f295774d832ed6942b42f07158d3 (by decide +kernel))))) (s 55 (s 106 (k 6 7 12 0x7abd72447d7cada1f241314230ad12f92a6135876ac495f22a6895055dd634c468a99664fd441570486a9f2214362d56a318baad55bb5956ab4af4ac5264d1217d01a745be44829b4a94aa2e544939441ca1990a4a896031e0d32260b4782a178f7726192e32ad146241e5d629462244834c785444eab (by decide +kernel)) (k 6 8 13 0x86a6d1a1d321a15aad6bc999cdaa4da74c86bd6434c82339ac48911ac59564cc8685ef4734d4af323164cc5990d96c50d0c8d554ab74896c57b4fb2544cbcb174579326b5fe62b498a438f938ba58d3af1560d4c5aada24469de6ab2262348ecac7d13575464c29e0c1a3db688d2da6d56514a07c91ae0933068be4a10d34bfcfd7318b21b4ac5993c1fe588461c96c0cf222c7aa34d2c06d3689524cfb264d53146462c874325a471ee0ede234e9cac564ce331479902362bc18d3f5110a84214b71b4305082b7572f55e9739cc8f0af222560b56191a745973 (by decide +kernel))) (s 106 (k 6 8 14 0x45b99dbe19e642a4b9c824eb04af2eba195f6a888f03e445aa568ed655fa877f5a1c56c5da58bd37952afb585f33528320957b5d0e72ca4219f2795d8a5900e601103dd944e54ae99154362e6b11b240909bb5c5056334ea991543d2f57caefc1345b466873cccd6092d8799f29a45a5545d0c12c0abcf1ce8dd3348b4ab4725b24b9d48e3172aa2c2b748e746002f9ce0c898d319aa986724a7a28e8c2b2db244315a2a199319b142992d53a780a2ef326290bf006686de19767c3d547758d32da05c04fd3909cc0e183e4953d644eab (by decide +kernel)) (s 94 (k 6 6 10 0x3b7cac5739c5a015158670086af4b54ddfb7865aba2d16da80dae2957451ed5cd7d9ece0f9401370ae4e0fcb2db4018026b19a15458d30ce00ce02261911b83ba1a7699aeab (by decide +kernel)) (s 88 (k 6 7 14 0x3b314d4270c824c823a2d7214279ac66f96336aa06cb66aa9b6c57636daab5a847a7ba42af223a2c12640dc6195035cc8e3489558974dab5b8d6ad2d369322bacc055167e4c5ce596a56d5146411e0cd2c4230edb6aa06ab7c7640b1a696cb4380c4daf5a6d11cd6cb4458c06a94a6aa3f94c9f270e23966b62d36cde9b58b26643 (by decide +kernel)) (k 6 8 15 0x192622c7cdef433768380018642665b4b6997a27ad3688d163e6b19a6419a0cc99853218a5d9b4a34f9cb2c56d4c58654355168a34c98cb44a7327ab3986297399255f2866c355b14642188d621a4376ad56a5350d089b4daada6bb0980cc29e0c566fdbc542a2b0c8d3320cd6af92d587c5f55e749d195e9545e64882ac595f2b822b2660e02bc29ab4b21ba0b6dde43f56acc9ad60e1f4954405517a1942a6b4db34430e72a2762e9457ba707e62bcfe4e8c2b1a60a9fc90adab4bece8c00e02199392db6cd0d1968d2682b64a52f26f63c1255348464c862ba0c834d29a6adb691301f27d4c9aedc3a36c0adeb4b0500bb42bf21a6aae5e6baac0b (by decide +kernel)))))))) (s 151 (s 73 (s 106 (k 6 7 11 0x2caabd70d56eb49b74f4209680e157957dde7410a382e5606918bf2a84adf3d7ed7cba1efe5d015f2e850238ae8b54e93806de004c793352b7c8508dadf37555e9629e4b812c02815b740584dcc8164349ae920f5ae5726caadf3e5b8bac440d96ef25108cdcf80e012af15e8f32f42026bdf74200b2cdd0ed0bf87a3054745993 (by decide +kernel)) (s 118 (k 6 8 15 0x2ae81ca177794d4bfaa2909ebfc9d74a6a8a41ac3ebc070eb9289c29ea2b42c0665ea0705bae8800816978244fb5f2e87bc12bc03d7255a311ae74e15c5745fe4d7c52587c2eb09ae961e049bd64bf44af4d283220ab8ad1be5c9f2142580c1255142735bd7b53d7491062eb02cc9864a9cac2eb8c810ebed64d3014222b42c79fe50b69a818ee5911e3b03cff26a1c42ce9e2e2f58906d4a2a8e71b608abc77902cc9f6711009420a63cc89933 (by decide +kernel)) (k 6 8 12 0x316db020bec89f4b068b6da192608d2c162e94d5999155c16444da6782e3b2d82f191011efa4f910a20bb1d0c061b7440421e12d1e50bad150a0f3a69b7b3a28b820ad15107e91cd01028623b5e4e8d15168663d24daa3925cc1514382c99b8f547b92d70211444663327d98a2aecb501dc18f92d563266082e37c85088af32f4a911993a2e721349855dd21023cc10ca1e2006e12b31af7932cee012236aef2077beabd2c0b (by decide +kernel)))) (s 61 (s 112 (s 99 (k 6 6 10 0x3c90157e053654e12d7e62ce0e2a154058034c8df408264ab2676acbd7d10b35184d661f2a82362f2188d61c0deaba26156aaa3afaada80b (by decide +kernel)) (k 6 8 17 0x2ac10f4662f6409e0d7561c0dee7c09a07905e7b5956d3554c72bd0462b232ad2b14a510153e6c3578e8554ca94f03d93542a09ac3a0a3eca5057d966e54bce2bec8a81e2a8c802c09a56eb0089aa07a96c357922e887b59ad520e11e7205636af158502252d09ac3226d6d352b85f264d8d5419f4c36ad39daa77549e7c10e8216a953fc7d029558fc81486059e5d88454a7fd40e2b62c168102225eab40fb199a27cac35b9218f2191286d65592f9e0c04b90348c455d56b331ae82ad2ae2b2676a878650f605405aadb524b0d0bec95604ed429821f8ac5b2f2af3622af6b4c810de1543b2a00986ab45be65880b2ad2b61a0142a4c0802dabd2c128a0455f2a3341a8c02b0c10b61abb42f2e10b005808044eab (by decide +kernel))) (s 118 (k 6 8 13 0xe57ad4ddfcb41eb8caf1ef9c94d42f9681712b11ce42b2acb2536a372abc03fb25ce808d93a00f5e3d72a15c5745daa5eeafdd0aabb5024bd0aa3774c596dbbdea0e63799a3012b0059a343a48086e97a7385de29a2a4f5714f5f24a8008c0b32789ec9112b2cf541f95b8c5d240f99a845ce831256ea5df32058e42b98d02d8bdacabd5a75d49352b09a040014a0c5e67a80fa0ebe059418b2acc9933 (by decide +kernel)) (k 6 8 16 0x3219266191147a288d2d969336db0314b1e64223e58f2640ec42d43fcf634b01d0e5579c9ba1195d1e8856970bd92ad2f41332e779b3c0c5b3e2c0d99e375e2d9f43d6c7a4dba7ac49714f9c9f345bb5a30c8871956c94ad121795199b88054fd0f5e29f02b8ae8b9cd31a94f518bf45c42d542f1f640615a287d2d12b1d13d7396a4e519956250b4a452f6ac47a5824aa29531563e4e8d56b510a152b2ad2c99c2d568c56abbcc613699c05375d1664c0b (by decide +kernel)))) (s 105 (k 6 7 12 0x1ea0540871c57ab65bc7ea82fd5c6a409c0d6d5aa61c19287ea5c82fd7438828bf49953f502c6c1f72af4309a4329a5370f40b9c3ea82d0b0da1b5cf4305a1aad5c160ec69cd25da6dc0dced45907f0d76bd20f6a3ae25d821da8d1002d8b39a37ed38ea09bc295c31647a1ca902e7aa400b3563cea15ab8580d7a73c1913 (by decide +kernel)) (s 112 (k 6 8 15 0x12b6d3c10b05bd799355ebe28469520e290192f7815139a3345c994d29ae4f92e27b8b00497c9062f80e0585cd15e7c304828896f5035e30ead0b82c36b97ecc14968b416a145153aa76601920be18aa5eedc558016ea57c1216a132147a83e07d5d16eaa440920cb06b60862a27f09162d9bb3e48dfb92ac972868162b83d878ac7258e096dc351a83f8720860be5a6d2bdc70331bc240ab558c074b556288740f274618af9e43248f636055a177961235b93c90bc21f64ab92e2d2afc06ba8de4d766dc52c0b62c53348542c03aa0126a7ca77e075c0f140f80aa234ab42d56180a520abdad8b11a845981810a698749ce8b75038e64f03443be521755913 (by decide +kernel)) (s 84 (k 6 6 9 0x1548ba6d09ae44282e93428b0db472264314d1eaa43787058ad1ec360417d596486d33ea86efc25bc3226834dba42ba7417348e87eae1e1d170d5f8ba1051644c0b (by decide +kernel)) (s 126 (k 6 7 12 0x69bd447c9bd7a1ed37801d08b9aa81dc50e33148c22277005348bc0d070586dbc81ee4f950bd2fb2a7e8ca03f96838e736a5c42f432ef7d0940582740f321ce744069b1795016a1074586d4608de145993 (by decide +kernel)) (k 6 8 12 0x3690d09a850780cb9aaf674b65a044a2c0bb59cc063eab95e581d5e29da62a2c8994d83c168309a4403c1f445dd5699c46b151605a6d09ae482d09d7afa2c8873497f8462c869b4896360fd4c5a2d36070588d04b1745a0f528a1681e4071cad83e888873605062cd4c5042c869b6d3d545911544690dc6a98d00362c0b39a437ab5582f93d42340b01a214d805d5038509b031e6c5a0ea36ccd368ac1f44170b07a1779ea8a42abe120797141e6a0e062a85c1644fb23cda3240ec803581e1059b4d1efc10a8647474226c818ac5f019bd50883ce54040c66d68369ad5674ca00140c6cb03e4c0a0d4cc21816c59d3 (by decide +kernel)))))))) (s 73 (s 163 (s 124 (k 6 8 15 0x2371466aad4e28b69843e28742e236b74a1c15c8c620078a378011e4058ad8509857288f4634cd4bb8520842b6be49d0bb8568db255eb15c0e13003f5f5c509d578db79ca0ce992e1c2a2b51ce50be81a02768ab75a248ac4705fa95f075004aa0a8c09140849a5779ea2a5e449bf30410067a1b67c92914018c460db2d41220f8664c104af51e6429522302c32a911e8e8b555188002c534009006d51dd2139c806512fd788d12e95c5024ab51e0db314d91a4ac86a5fb45588f4bc44b86dca7480319d30533881a77975a34e083689375a37e224d2bd2d13a4a50cd0cc093b5308cc8915933 (by decide +kernel)) (s 130 (k 6 8 14 0xd4684495a334c5d62425b3444ff9b6d1a4134d9af4b6982671ae0e97540f1c9935996e3608f68d09e6bd2f1e257937c4c9ba44181a6795511a24c735aa668cf72450937589332226bc7a58178aaa811911a6ff365a6016008da6cd719a35dd207f3f26a94ad3cc0811b57893da7f919be424d2d36af0885788fc7832c82d83dd739b3dadea72f2c468d18c33a31034c52671bc53a772fa896c0cc992d0c88d7afcb5488f4bb5a291ac53039aca6856de097207d505a0cb20cd78e25344735933d58489f8737d54173340b11bccb8664c66d89ca0c16c18c6982a9b1de6680b6c8722bc8dbac69e9743 (by decide +kernel)) (s 112 (k 6 8 15 0x14b40ce80cba65019c69cd5569454220c0d7044905d15e43321058eaf4b65b550484f6b7530ca838a103362bc707fe446f1c48c659167520c4193b53ef14e4e932af744b62849e96334a894ab4bc5a9515d16a3072f7531b4f10bec080647e4c7325e302f924b17d170951938728f295c315c39aeaa07abab95b8d2a11ecdaced3a06315a5424f331412697b3473e3a115933 (by decide +kernel)) (k 6 8 13 0xcd65b45b590d9a5186d9a8186d05451e6b2664b516dbb2d0af1640d6630c8881358345b2db59ac66d57639595326e91a6795488e2a8b06436d8ae6be4cd0819b8b5abbab1e97e302c86c16acd213d5d2a29a02c36e95110de135a8f9347c10a66b81a6da56e11180d39ad1b2d9a060fa2dad96d14d28dc6d8d2e4d164378e9535816cb4c8294a9ae0795e24b5eb10af1427b5e646b990cf634876954551609e135816f911accc32f41cc3225c90d79a7cbe4ab8a14cd74588d7ef19e1993d1b2d11b77c1744a33e683 (by decide +kernel))))) (s 131 (k 6 8 15 0x15a840a555135b64e8f4bb4ce15a29926bd5a235320f79afc605aed3a6361841213e57ad76d5ec26b0a7533cd6d38d12b6e679a1e6bb4cf4405a871b4464d19f319bb5a4659bc79f8d061b741d70daa036ad34583fc61b4c8834db034278c10569b74a0846e321ba10bb23cd9b86d25a14592e809a059937ad36e9c08784a85856434c88423e525819ad52b03ce6b219ac70d835636b1aada4da37f8d26ca7c1a1095a8ed38a406f1063aa02c9274944b05827819381b24e884a592a1e342c954e4a85b652f2582e8b648934be51a7cb6be0428e01937e783 (by decide +kernel)) (s 123 (k 6 8 13 0x1b74a6816c017caa126cd0f315af535b5be40f1ae55cb451e3e76b7c8d6e595a0d96c81a113f3a4058cd7cede6cea634e4b9465deb9463d7350341f291068cb6c743019678f69b1c205de44f49af5c3551e4d7f99bc0b3265901a205deab77a24c70ce9eb9cbac0e6b226430da0a0b4c9e928dc68de42c0161b51934018e7290b75401dc1403012703c19641264220f049e95de734690474c141224f06e3 (by decide +kernel)) (s 111 (k 6 8 12 0x1b508ea150b93079f2dac100d04d7d98582e1c1d5f65c0f365ca35b39f303cf255ef8bb42b41dae0f96c483ef04039af6bb5039cd2638e724cc1a2e2bbea644de7cc4805b57ca81b6b8c369371003ece0cb30aa5da81e0be51e20fb9da80dbf950b4499cd634c11af22801dc6b041d646bc842ee3499887182b548051a6d91229d8783466f1e22e2150634e15ab02d2b (by decide +kernel)) (s 119 (k 6 8 11 0x86c0360850c9600852478c0b69b2207804997b37c26d32c0b2ca2d8cacc26d11d0c07590e001ce7006569b76849f640940031e0db68f2a688448735512695e320e8098320d6c81276a0128cbdaf944b9371e3564a3c00043912f030499664c86e3554c9a24594435c560e64f86436025789320b7803ccd47b957be5a8d339ba0005673469e764c10d039bd34680d732ed449ed683 (by decide +kernel)) (k 6 8 16 0x57f38107a904025e2888f0e2914996834668aa480cf45099e88f9c267de71eac4990c0b3278e3a1076a37b90833e801b650e0a0c42e4c31c25c01210b8513169e506d1a11b8d11acbd00293008018cf35b4398d08f07cbabb78f009073904c133020ce5e210bc1fa9833db69d6e30533d8848b069c6d7541603ee7ca437420db6c1fa1c72b0c160384460ee98d3c518746898d1d0e39c800242c18d3d5318293f931c83a4221fe4c38c99f2c2e8f002494087990cc9b6dda050bc3ce74e4b404b9332542c8739d18a8c998a16e309a2404ed28d07059d3 (by decide +kernel))))))) (k 6 9 14 0x624b62a0b59a228b6dba5b268f26414d779aa25ba505910668305a2d6da9ccc68b5bbe960e958c894301b2d63d512d6044f27c9a3ef3a5eab09af19a32754658cda253fd10d53feac643748470287aba166b262ba2c1911535d2d2a35697e36da64b59ac89544b74b018172a609baa98a064db2228b55e04c42d48b10a4b3af05b4d2cc17559cd4cc0954242e5ced44705c576ad5042036b5133d2dc6334469930585549697cbc0fbcdf4b78f15a9e8b78f97cde8a054b78715d0e8b9ca545e2b5eaab226998bc66f04aea766992ae44dac66e5ee206337480705a0c12097a69dce6d47d9287a0f5888ae8fec89ed5ebe4c941f4211d382c52d47514f7d578a1f04f79d056a1e233270c315b972cf1d5786d15382e6b69a15d3688fb244319d62212f11bc0c9c0de0643a9accb26643 (by decide +kernel))))))))))))))

end AP216Cell104H4

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H4_R9.H4 :=
  AP216Cell104H4.closed_to_case AP216Cell104H4.closed_root
