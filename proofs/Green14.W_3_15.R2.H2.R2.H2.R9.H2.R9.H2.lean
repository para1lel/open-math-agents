import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H2_R9
import Mathlib

-- Credit: @para1lel
/-!
# Three specified red cells in a 216-cell (3,15)-colouring

The 512-bit-lane propagation lemmas and prefix decoder below are adapted from
`Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H2`.
Source: https://github.com/lefttosolve2/open-math-agents/pull/230059

We prove the stronger statement that 93, 104 and 119 red suffice.
The search makes no use of the six prescribed blue positions.
We choose a branch point by weighting its unsatisfied 15-term progressions
by the number of still uncoloured positions, and favouring points whose
red assignment would force many blues. Each branch has two children. The
packed checker closes the remaining choices by forcing progressions,
then splitting on an uncoloured point and repeating in the surviving lanes.
The new picker favours blue progressions with two, then three open cells.
Within a priority class it tests two nested central intervals first.
This certificate has 77,154 leaves before the last probing pass (at most
7 adaptive splits per leaf). The kernel replays blocks of at most 256 lanes.
The colours given by `initR` and `initB` are the only hypotheses of this
search in addition to the absence of monochromatic progressions.
-/

namespace AP216Cell119H2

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

private lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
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
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))

private lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]

private lemma one_lt_512 : (1 : Nat) < 2 ^ 512 := by decide +kernel

private lemma pow_lt_512 : (2 : Nat) ^ 218 < 2 ^ 512 := by decide +kernel

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, Nat.pow_zero, Nat.mul_one]
    exact hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh

private lemma bit_xor {a b i} : Bit (Nat.xor a b) i ↔ (Bit a i ↔ ¬ Bit b i) := by
  change Bit (a ^^^ b) i ↔ _
  rcases ha : a.testBit i <;> rcases hb : b.testBit i <;> simp [Bit, ha, hb]

def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)

def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b

lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x

lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := pow_lt_512
  omega

lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega

lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2

lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1

lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)

def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M

lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN

lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN

lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [AtBit, Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

def force3Fast (d r : Nat) : Nat :=
  let r1 := Nat.shiftRight r d
  let r2 := Nat.shiftRight r (Nat.mul 2 d)
  Nat.lor (Nat.lor (Nat.land r1 r2) (Nat.shiftLeft (Nat.land r r2) d))
    (Nat.shiftLeft (Nat.land r r1) (Nat.mul 2 d))

lemma force3Fast_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 108)
    (hm : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3Fast d r) := by
  intro x hx hh
  change Bit (Nat.lor (Nat.lor (Nat.land (Nat.shiftRight r d) (Nat.shiftRight r (2 * d)))
    (Nat.shiftLeft (Nat.land r (Nat.shiftRight r (2 * d))) d))
    (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) (2 * d))) (512 * j + x) at hh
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
    · obtain ⟨h1, h2⟩ := bit_and.mp h
      obtain ⟨hx1, br1⟩ := rawR_at hN hj hx (by omega) hm h1
      obtain ⟨hx2, br2⟩ := rawR_at hN hj hx (by omega) hm h2
      have c1 := fr _ hx1 br1
      have c2 := fr _ hx2 br2
      cases hc : c x with
      | false => rfl
      | true => exact False.elim (no3 x hx2 hc c1 c2)
    · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx (by omega) (masked_and_left hm) h
      obtain ⟨b0, b2⟩ := bit_and.mp h'
      obtain ⟨hx2, br2⟩ := rawR_at hN hj (by omega) (by omega) hm b2
      have c0 := fr _ (by omega) b0
      have c2 := fr _ hx2 br2
      cases hc : c x with
      | false => rfl
      | true =>
        have hc' : c (x - d + d) = true := by rwa [show x - d + d = x by omega]
        exact False.elim (no3 (x - d) hx2 c0 hc' c2)
  · obtain ⟨hdx2, h2⟩ := rawL_at hN hj hx (by omega) (masked_and_left hm) h
    obtain ⟨b0, b1⟩ := bit_and.mp h2
    obtain ⟨hx1, br1⟩ := rawR_at hN hj (by omega) (by omega) hm b1
    have c0 := fr _ (by omega) b0
    have c1 := fr _ hx1 br1
    cases hc : c x with
    | false => rfl
    | true =>
      have hc' : c (x - 2 * d + 2 * d) = true := by rwa [show x - 2 * d + 2 * d = x by omega]
      exact False.elim (no3 (x - 2 * d) (by omega) c0 c1 hc')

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

lemma run_join {N : Nat} (hN : N ≤ 218) {c j g d p q m1 m2}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hm2 : Masked N g m2)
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

lemma st15_need {N : Nat} (hN : N ≤ 218) {c j g d} (hj : j < 2 ^ g) (hn : ¬ Goal N c)
    (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (14 * d) (tiles g (low N))) := by
  intro a ha h
  obtain ⟨hbound, _⟩ := shR1_at hN hj ha (by omega) (masked_M N g hN) h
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

lemma need_left1 {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (_hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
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

lemma need_right1 {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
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

lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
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

lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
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
  let d14 := Nat.mul 14 d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b3 := Nat.land b2 (Nat.shiftRight b d2)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b7 := Nat.land b4 (Nat.shiftRight b3 d4)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let st15 := shR1 M d14 M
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

lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b3 := Nat.land b2 (Nat.shiftRight b (2 * d))
  let b4 := Nat.land b2 (Nat.shiftRight b2 (2 * d))
  let b7 := Nat.land b4 (Nat.shiftRight b3 (4 * d))
  let b8 := Nat.land b4 (Nat.shiftRight b4 (4 * d))
  let st15 := shR1 M (14 * d) M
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
  let b1 := gatherAcc (fun d => force3Fast d s.1) 108 s.2
  let b := Nat.land b1 M
  let r1 := gatherAcc (fun d => force15 M d b) 15 s.1
  (Nat.land r1 M, b)

lemma step_sound {N : Nat} (hN : N ≤ 218) {c j g s}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hs : ValidM N c g j s) :
    ValidM N c g j (step (tiles g (low N)) s) := by
  unfold step
  dsimp only
  have fb1 : Fact N c false j (gatherAcc (fun d => force3Fast d s.1) 108 s.2) :=
    gatherAcc_ok hs.1.2 (fun d hd hb => force3Fast_sound hN hj hn hd hb hs.2.1 hs.1.1)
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

lemma advance_sound {N : Nat} (hN : N ≤ 218) {c j g}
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
-- combining adjacent subprogressions. Keep two and three in disjoint
-- fields of the same lane, so the gather can process both at once.
private def candidateFields (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u1 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let u2 := Nat.lor (Nat.land u1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u1))
  let u3 := Nat.lor (Nat.land u1 (shR1 M d2 b)) (Nat.land b2 (shR1 M d2 u))
  let u4 := Nat.lor (Nat.land u2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u2))
  let u7 := Nat.lor (Nat.land u2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 u3))
  let t1 := Nat.land u (shR1 M d u)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t1))) (Nat.land u1 (shR1 M d2 u1))
  let t3 := Nat.lor (Nat.land t1 (shR1 M d2 b)) (Nat.land u1 (shR1 M d2 u))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t2))) (Nat.land u2 (shR1 M d4 u2))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 t3))) (Nat.land u2 (shR1 M d4 u3))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 t7))) (Nat.land u4 (shR1 M d8 u7))
  let q3 := Nat.land t1 (shR1 M d2 u)
  let q4 := Nat.lor (Nat.land t1 (shR1 M d2 u1)) (Nat.land u1 (shR1 M d2 t1))
  let q7 := Nat.lor
    (Nat.lor (Nat.land q4 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 q3)))
    (Nat.lor (Nat.land u2 (shR1 M d4 t3)) (Nat.land t2 (shR1 M d4 u3)))
  let q8 := Nat.lor
    (Nat.lor (Nat.land q4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 q4)))
    (Nat.lor (Nat.land u2 (shR1 M d4 t2)) (Nat.land t2 (shR1 M d4 u2)))
  let r3 := Nat.lor
    (Nat.lor (Nat.land q8 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 q7)))
    (Nat.lor (Nat.land u4 (shR1 M d8 t7)) (Nat.land t4 (shR1 M d8 u7)))
  Nat.lor (Nat.land u (spread15 M d r2))
    (Nat.shiftLeft (Nat.land u (spread15 M d r3)) 256)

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

private lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (512 * 2 ^ n) := tiles_bound n one_lt_512
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (512 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact pow_lt_512)
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (512 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (512 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (512 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (512 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)

private def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))

private lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1

private lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (512 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (512 * 2 ^ n)) * 2 ^ (512 * 2 ^ n) := by
  set S := 512 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 218) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact pow_lt_512)
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n one_lt_512
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1)) < 2 ^ S :=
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

private lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 218) := by
      have : 1 ≤ Nat.shiftLeft 1 218 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 218)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 512 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hle : S ≤ 512 * j + y := by omega
      have hle2 : S ≤ 512 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + y - S = 512 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + z - S = 512 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'

-- Within a 512-bit lane choose the preferred set if it is nonempty.
private def prefer (ones M preferred backup : Nat) : Nat :=
  let flags := Nat.land ones (diffuse 8 preferred)
  let nonempty := Nat.sub (Nat.shiftLeft flags 218) flags
  Nat.lor preferred (Nat.land backup (Nat.xor M nonempty))

private def pool (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let both := gatherAcc (fun d => candidateFields M u s.2 d) 15 0
  let ones := tiles g 1
  let m2 := Nat.land M both
  let m3 := shR1 M 256 both
  let best := prefer ones M m2 (prefer ones M m3 u)
  let middle := Nat.land best (tiles g (Nat.shiftLeft (low 88) 64))
  let centre := Nat.land best (tiles g (Nat.shiftLeft (low 36) 90))
  prefer ones M centre (prefer ones M middle best)

-- Correctness only requires at most one chosen bit per lane. No
-- assumption on the heuristic pool enters the proof of this invariant.
private def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  firstPerLane g M (Nat.land M (pool g M s))

private lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let x := Nat.land M (pool g M s)
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hx : x < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  refine ⟨?_, lt_of_le_of_lt Nat.and_le_left hx, ?_⟩
  · intro j w hj hlo hhi h
    exact masked_M N g hN j w hj hlo hhi (bit_and.mp (firstPerLane_sub h)).1
  · intro j y z hj hy hz hby hbz
    exact firstPerLane_uniq (by omega) hx hj hy hz hby hbz

private lemma pickMask_spec {g j : Nat} (hj : j < 2 ^ g) (s : State) :
    let pm := pickMask g (tiles g (low 216)) s
    Masked 216 g pm ∧
    ((∃ p < 216, ∀ x < 512, AtBit j pm x ↔ x = p) ∨ (∀ x < 512, ¬ AtBit j pm x)) := by
  obtain ⟨hm, _, huniq⟩ := pickMask_props (N := 216) (g := g) (by decide) s
  refine ⟨hm, ?_⟩
  by_cases hex : ∃ p < 216, AtBit j (pickMask g (tiles g (low 216)) s) p
  · left
    obtain ⟨p, hp, hbp⟩ := hex
    refine ⟨p, hp, fun x hx => ⟨fun hbx => ?_, fun h => h ▸ hbp⟩⟩
    have hx218 : x < 216 := by
      by_contra hge
      exact hm j x hj (by omega) hx hbx
    exact huniq j x p hj hx218 hp hbx hbp
  · right
    intro x hx hbx
    have hx218 : x < 216 := by
      by_contra hge
      exact hm j x hj (by omega) hx hbx
    exact hex ⟨x, hx218, hbx⟩

def closed (g size M : Nat) (s : State) : Bool :=
  let clashes := Nat.land (Nat.land s.1 s.2) M
  let roots := Nat.land (tiles g 1) (low (Nat.mul 512 size))
  Nat.beq (Nat.land (diffuse 9 clashes) roots) roots

lemma closed_false {N : Nat} (hN : N ≤ 218) {c j g n s}
    (hj : j < 2 ^ g) (hj' : j < n) (hs : Valid N c j s) :
    closed g n (tiles g (low N)) s ≠ true := by
  intro h
  have hh := Nat.eq_of_beq_eq_true h
  have hroot : Bit (Nat.land (tiles g 1) (low (Nat.mul 512 n))) (512 * j) := by
    apply bit_and.mpr
    refine ⟨?_, bit_low.mpr (by change 512 * j < 512 * n; omega)⟩
    exact (tile_bit g (m := 1) (x := 0) one_lt_512 hj (by decide)).mpr (by rfl)
  rw [← hh] at hroot
  obtain ⟨x, hx, hc⟩ := (diffuse_bit 9 _ _).mp (bit_and.mp hroot).1
  obtain ⟨colors, mask⟩ := bit_and.mp hc
  have hx' := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hx).mp mask)
  obtain ⟨hr, hb⟩ := bit_and.mp colors
  exact Bool.noConfusion ((hs.1 x hx' hr).symm.trans (hs.2 x hx' hb))


lemma join_left512 {N c b j n a d} (hN : N ≤ 218) (hj : j < n) (h : Fact N c b j a) :
    Fact N c b j (joinBits (Nat.mul 512 n) a d) :=
  fun x hx hb => h x hx ((join_lo (by change 512 * j + x < 512 * n; omega : 512 * j + x < Nat.mul 512 n)).mp hb)

lemma join_right512 {N c b j n a d} (h : Fact N c b j d) :
    Fact N c b (n + j) (joinBits (Nat.mul 512 n) a d) := by
  intro x hx hb
  have he := (join_hi (by change 512 * n ≤ 512 * (n + j) + x; omega : Nat.mul 512 n ≤ 512 * (n + j) + x)).mp hb
  change Bit d (512 * (n + j) + x - 512 * n) at he
  exact h x hx (by simpa [AtBit, show 512 * (n + j) + x - 512 * n = 512 * j + x by omega] using he)

lemma masked_join_sz {N g sz a b : Nat} (hsz : sz ≤ 2 ^ g) (ha : Masked N g a) (hb : Masked N g b) :
    Masked N (g + 1) (joinBits (Nat.mul 512 sz) a (Nat.land b (low (Nat.mul 512 sz)))) := by
  intro j x _hj hlo hhi h
  by_cases hj0 : j < sz
  · exact ha j x (lt_of_lt_of_le hj0 hsz) hlo hhi ((join_lo (by change 512 * j + x < 512 * sz; omega)).mp h)
  · have he := (join_hi (by change 512 * sz ≤ 512 * j + x; omega)).mp h
    change Bit (Nat.land b (low (Nat.mul 512 sz))) (512 * j + x - 512 * sz) at he
    obtain ⟨hb1, hlow⟩ := bit_and.mp he
    have hlt_cut : 512 * j + x - 512 * sz < 512 * sz := by
      have := bit_low.mp hlow
      simpa using this
    have hj1 : j - sz < sz := by omega
    rw [show 512 * j + x - 512 * sz = 512 * (j - sz) + x by omega] at hb1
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
      let cut := Nat.shiftLeft 512 g
      let l := compact g half (Nat.land s.1 (low cut), Nat.land s.2 (low cut))
      let r := compact g (Nat.sub n half) (Nat.shiftRight s.1 cut, Nat.shiftRight s.2 cut)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, 0⟩

lemma compact_cover {c : Nat → Bool} :
    ∀ g sz j s, j < sz → sz ≤ 2 ^ g → Valid 216 c j s →
      ∃ j' < (compact g sz s).size,
        Valid 216 c j' ((compact g sz s).red, (compact g sz s).blue) := by
  have hN : 216 ≤ 218 := by decide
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
        have hx218 : x < 216 := bit_low.mp (bit_and.mp hrx).2
        have hrx0 : AtBit 0 rj x := by unfold AtBit; rwa [Nat.mul_zero, Nat.zero_add]
        have hbx0 : AtBit 0 bj x := by unfold AtBit; rwa [Nat.mul_zero, Nat.zero_add]
        exact Bool.noConfusion ((hvr x hx218 hrx0).symm.trans (hvb x hx218 hbx0))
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
            (Nat.land s.1 (low (Nat.shiftLeft 512 g)), Nat.land s.2 (low (Nat.shiftLeft 512 g)))
            (by rwa [diffuse_shift_eq]) (by rw [diffuse_shift_eq])
            ⟨fact_and_left hs.1, fact_and_left hs.2⟩
          exact ⟨j', lt_of_lt_of_le hj' (Nat.le_add_right ..),
            join_left512 hN hj' hv'.1, join_left512 hN hj' hv'.2⟩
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
          have hv2 : Valid 216 c j2 (Nat.shiftRight s.1 (Nat.shiftLeft 512 g), Nat.shiftRight s.2 (Nat.shiftLeft 512 g)) := by
            constructor
            · intro x hx hb
              have hb' : Bit s.1 (512 * j2 + x + Nat.shiftLeft 512 g) := bit_down.mp hb
              rw [tiles_shift_eq, show 512 * j2 + x + 512 * 2 ^ g = 512 * j + x by omega] at hb'
              exact hs.1 x hx hb'
            · intro x hx hb
              have hb' : Bit s.2 (512 * j2 + x + Nat.shiftLeft 512 g) := bit_down.mp hb
              rw [tiles_shift_eq, show 512 * j2 + x + 512 * 2 ^ g = 512 * j + x by omega] at hb'
              exact hs.2 x hx hb'
          obtain ⟨j', hj', hv'⟩ := ih (Nat.sub (sz' + 1) (Nat.shiftLeft 1 g)) j2 _ hj2 hsub_le hv2
          exact ⟨_ + j', Nat.add_lt_add_left hj' _,
            join_right512 hv'.1, join_right512 hv'.2⟩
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
        let cut := Nat.mul 512 f.size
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
    have hN : 216 ≤ 218 := by decide
    have hjg : j < 2 ^ g := lt_of_lt_of_le hjsz hsz
    exact closed_false hN hjg hjsz (advance_sound hN hjg hn rStep s hs).1
  | succ d ih =>
    intro g sz rStep j s hjsz hsz hs h
    have hN : 216 ≤ 218 := by decide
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
        let cut := Nat.mul 512 f.size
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
              ⟨join_left512 hN hjf (fact_or hsf.1.1 hfpm), join_left512 hN hjf hsf.1.2⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
          | false =>
            have hfpm : Fact 216 c false jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            let j2 := f.size + jf
            have hvR : Valid 216 c j2 (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                        joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_right512 (fact_and_left hsf.1.1), join_right512 (fact_and_left (fact_or hsf.1.2 hfpm))⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 j2 _ (by change f.size + jf < 2 * f.size; omega) hsz' ⟨hvR, hmL, hmR⟩ h
        · have hfpm : Fact 216 c true jf pm := fun x hx hbx => False.elim (hemp x (by omega) hbx)
          have hvL : Valid 216 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                     joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
            ⟨join_left512 hN hjf (fact_or hsf.1.1 hfpm), join_left512 hN hjf hsf.1.2⟩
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
      ⟨Nat.add 1 r.size, joinBits 512 (Nat.lor s.1 bit) r.red, joinBits 512 s.2 r.blue, r.tailCode⟩
    | false =>
      match Nat.beq (Nat.land (Nat.shiftRight code 1) 1) 0 with
      | true =>
        let ps := decChPt palCh (Nat.shiftRight code 2)
        let bit := Nat.shiftLeft 1 ps.1
        ⟨2, joinBits 512 (Nat.lor s.1 bit) s.1, joinBits 512 s.2 (Nat.lor s.2 bit),
         Nat.shiftRight code (Nat.add 2 ps.2)⟩
      | false =>
        let ps := decNcPt palNc (Nat.shiftRight code 3)
        let bit := Nat.shiftLeft 1 ps.1
        let nextCode := Nat.shiftRight code (Nat.add 3 ps.2)
        match Nat.beq (Nat.land (Nat.shiftRight code 2) 1) 0 with
        | true =>
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 bit, s.2)
          let r := collect4 palCh palNc h l.tailCode (s.1, Nat.lor s.2 bit)
          let off := Nat.mul 512 l.size
          ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, r.tailCode⟩
        | false =>
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 bit, s.2)
          let off := Nat.mul 512 l.size
          ⟨Nat.add l.size 1, joinBits off l.red s.1, joinBits off l.blue (Nat.lor s.2 bit), l.tailCode⟩

lemma set_color {N c b p m} (h : Fact N c b 0 m) (hp : c p = b) :
    Fact N c b 0 (Nat.lor m (Nat.shiftLeft 1 p)) := by
  intro x hx he
  rcases bit_or.mp he with h1 | h2
  · exact h x hx h1
  · have e : p = x := by
      change (1 <<< p).testBit (512 * 0 + x) = true at h2
      simpa [Nat.shiftLeft_eq, Nat.testBit_two_pow] using h2
    exact e ▸ hp

lemma collect4_cover {palCh palNc c} (h code : Nat) (s : State) (hs : Valid 216 c 0 s) :
    let z := collect4 palCh palNc h code s
    ∃ j < z.size, Valid 216 c j (z.red, z.blue) := by
  have hN : 216 ≤ 218 := by decide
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
            exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..), join_left512 hN hj hv.1, join_left512 hN hj hv.2⟩
          | false =>
            exact ⟨l.size + 0, Nat.add_lt_add_left (Nat.zero_lt_succ _) l.size,
              join_right512 hs.1, join_right512 (set_color hs.2 hp)⟩
        · -- BOTH_INT
          dsimp only
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2)
          cases hp : c ps.1 with
          | true =>
            obtain ⟨j, hj, hv⟩ := ih nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2) ⟨set_color hs.1 hp, hs.2⟩
            exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..), join_left512 hN hj hv.1, join_left512 hN hj hv.2⟩
          | false =>
            obtain ⟨j, hj, hv⟩ := ih l.tailCode (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
            exact ⟨l.size + j, Nat.add_lt_add_left hj l.size, join_right512 hv.1, join_right512 hv.2⟩
      · -- CHERRY
        dsimp only
        let ps := decChPt palCh (Nat.shiftRight code 2)
        cases hp : c ps.1 with
        | true =>
          have h0 : 0 < 1 := Nat.zero_lt_succ 0
          exact ⟨0, by decide,
            join_left512 (n := 1) hN h0 (set_color hs.1 hp),
            join_left512 (n := 1) hN h0 hs.2⟩
        | false =>
          exact ⟨1 + 0, by decide,
            join_right512 (n := 1) hs.1,
            join_right512 (n := 1) (set_color hs.2 hp)⟩
    · -- LEFT_LEAF
      dsimp only
      let ps := decNcPt palNc (Nat.shiftRight code 1)
      cases hp : c ps.1 with
      | true =>
        have h0 : 0 < 1 := Nat.zero_lt_succ 0
        exact ⟨0, by change 0 < 1 + _; omega,
          join_left512 (n := 1) hN h0 (set_color hs.1 hp),
          join_left512 (n := 1) hN h0 hs.2⟩
      | false =>
        obtain ⟨j, hj, hv⟩ := ih (Nat.shiftRight code (Nat.add 1 ps.2)) (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
        exact ⟨1 + j, Nat.add_lt_add_left hj 1,
          join_right512 (n := 1) hv.1,
          join_right512 (n := 1) hv.2⟩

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
  have hN : 216 ≤ 218 := by decide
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



def initR : Nat := 0x800100200000000000000000000000
def initB : Nat := 0

def palCh0 : Nat := 0x2d6123b7793a318529a835ada42f2b3ca771456d6cb154af65624d8b67a0696f333980896ba976a13e9c7d633781533f70a65fa242417475a39d97403d5c789e99729aa54844959f838f7c5bab93604a5a4966877b8c4651644f565758927a8e558d3b5e4c9b4b47904e828894986e507e8a9684
def palNc0 : Nat := 0x2d31a8b785295479356cad452b2f61a762803eaf6d9ca0336542b16fa9a239a6767140699e4d8ba3723f48444a67709a5f4174a18c46ab75565aa58137669f3d9d927d785395635c6b7b896499977c51583b8f50577a4f4c6049984e5e839390888e87945b47826e968d9b7e4b558a84

private theorem s (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) : Impossible (r, b) :=
  splitAt p hl hr

private theorem k (d g height code : Nat) {st : State}
    (h : reject4 palCh0 palNc0 d g 6 4 height code st = true) : Impossible st :=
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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 127 (s 130 (s 138 (s 153 (k 7 7 10 0x105a85da7998349ad3373a949ba80ba44d2ac04cceba5a56e533d4ce799e1157c96a12748e49a68462526d0755d2a26e67c4d2ac0c5d2d562a5ad46a11e826d1caa36b1734e936eb4aa9707d97aa4d8d625ba5886b5bbadaada2dcab061ab75b4c00dce4b (by decide +kernel)) (k 7 8 14 0x9ce2498a39c856d349be2a0da6e3294e9f8ca6896db4c76599a2cf02bec95050973b469aa4b7262ce76a299ec1339cc962b419ce4c35f3b49ba8c194bb525c7395a279cd225cf1152fb1a9d1678a73161ab9c9a44b95a9563da92c59bd3b4a8f9b1c94a882675c2d8e194e4591c666391a4a320add3398e6a39e7c942f392ac96a6b736ac185365bce416876319c7147e3eac76c710e4cc678dccc6c10e6d3369b15d880455ecd01fdef35ced9b1ce0949966dce4b25f380d92e080ced46ac4649984d6e6cd2ee54f7c7341bae0f1aa609c2bde350a7ca260cb7b1b4d31c96a312749a4a0e489684f93c9fe7393ac768b04b2ae324df0663499b350f34423afe7a36384cbcdecd01b4cf17b2c59739660b406d332e41392eab (by decide +kernel))) (s 144 (s 96 (k 7 8 13 0x2968f126cd01395bcc2da9c7e0f0f361b614eb6c5d2d8562da9b41cf19c4d026214e266dd4014c661b649f9a165b5490c0231e5dd7e1e6fa6810c763b562e9afcc930cbe60aac853069b1e64399a9c43f4d5617749275b5265dd62ff334c29daab0f31d69a3f34af33d5ab4789c5236558c5b5389d2b32c35fe332c5e339db2ad5da4abeb726334d262c356d95631735fab5252a28943b06049953 (by decide +kernel)) (s 131 (k 7 7 12 0xad9ca8c19534165b96d6296e0a4cd79a8ea6c9767d2ad5ac5dafe16ab316b3067c4ea682af7050a7c4c738a568b3c92c18f4c7340c0e56b7262cc920c75a75e598ed0a064b0cbb5b2c5a29a430e0cf19e97f3529e90b36d1ed7051556caa6994d72311597c32ce68f3d283f485362e92958c7a5ae6b (by decide +kernel)) (s 103 (k 7 7 11 0x2a6b5ea019d7ced9db2dccb14e33d2e565717e2cf136bf853230c52cc58a3f4cb1abe27134aa26c518815a2f950d826c4d2c4997760934b48f339b63cda552b4c356834cb1e08f37a4cbd313f2e6b (by decide +kernel)) (s 75 (k 7 7 11 0x332f49a1224d49b658688c1e669d6bcc9cb92a375209342e4b85af4d9ad424ee6e969956e69be735f973916397a5d29cfd6f4f53a5dc83356b19becc499cd2a9ad0799ea33cd746fded5b9335126335ab4976b15f146f4fc63366af77a400d35dac4a76a4ac56aad51b529394cd2ad92cb3a90a6d5da6ff32415ead5c1394fa66965b0495149f252b2ac15a97bf74cd29264c5d96c15498d019f13 (by decide +kernel)) (k 7 8 13 0x68d1235e2c49a2c92ee6f11c824fac9225c59a5a2d660a589e55ef6f9639afd2e443df6b32c4f3b0ea9d89636b89fa4abd76f1fe5096b402f3d8a3d245b62936833da14017419b2561b6be53b575634ba4e94976db135d26cd3a8c009943c29f9704d49da965b2e442fcb85be3a5a10b44f89d57429c563ccfcd7a392abb35c97737ea6bcbf9ae4f1bed5195c4c09c2ed79fe2168bf1305a14b1a93066935c90b5e82b547d093859afcb49be5f91675413b1a67529dca904e13e962de90929f9e266b87c4df305f842668fceebae42a73cdd3608216668b85256f48b56b33350ce79f94ac09ce42b4baf1c8b54b50a19cf0db60af169c9c9fa127b31cd89ad49a0cab (by decide +kernel)))))) (s 132 (s 96 (k 7 6 10 0xc485690adec95333ec950565cd662996e299212413eda2451b13a5faf3f14ab41a8209e29507914dabf9bc45ae991e2b34c8f229e0e94a895999cd928aed5d6754f04f2e6b (by decide +kernel)) (s 75 (k 7 7 13 0x133468bb46b4e7ed9a1a7ed1a713f1a15db459cd20e89be50ef95a216cc28bb5d8acb2faed1a6a41ad068d3ce80a9d0c1666a72d8540a596db254466334593495813c468998afa941c8df26a1a643b31a344161b4ca056734ea699e334182c7a66bf7f13c4c918d7c833d2fe849ee66bb1ca7e81935f951f4d34c34d26bd269198f3 (by decide +kernel)) (k 7 8 13 0x1775bba2a2b73825b3fc857f794c1350833485ffde9345fe5463596dfef44ddef3aa107fb541534cf6d84cd3cbf145f6dfcf97e1460cf46c71af5125e3449f58ad66350b31497380332dbe7d2729ab664d704c09aede6ebb58ba5ac439e620e69ee4a6db0cbf5e0f5435dbc18b1a70a64293a6c788db62b268d4c6bfca80ae2f0ba7892978982b526bf2fb6cd20ca99ab5e0cc4a11b81592df1e4534ca59e97c9060528fb6a08252f97358f34a64b5f3e3fca0ed3a4153529ba666b394dd580672cc6fb8cf19992d41758a41bd8c8b7a376680d16655c2833c7c333c49b10495d64b506d7fcfb69b3f283e4c53c7c90a9a4a7c90a9a2ac96f978066a3c6682963c29f6d4160a9a0d409ce3690b034e09a93 (by decide +kernel)))) (s 120 (k 7 8 13 0xc4fde0b94849aff2c46e24d32b5b034dce4b74ad0d6cd9ab56e7fcc068d517b3629342c82655e24e6831b98ed6c833f664b94d49afcb1da337cb928c93325a3c3a8a6a35a93592d16783aae769b2c2085a636ab89bac12769d9acc73b4d8dde92839da82486b2aea6b6d30e4c945914aacd4aa9824f16c4d675f2793a5c6406a0fc84992d41e535a536ac76c912c92801ac4921264cc06b8d6269364bf67699dba5a8a5d24a7995104e29dad160f3d26b10d496491a3660ced4796095486128d4e54a928d5cd7c3ecfd76547d7b371b88f0eb4becfd714f3273449098b389a2c4209fb35c88325421d735b33 (by decide +kernel)) (s 129 (s 96 (k 7 6 10 0x39a5445a14c794df17f304cab1daa30629d29a92a6ffb60855c4d627b09983aae5255adf3254a1898ed0628c1f8ed2c4c1ecbdfc247834596a153b2dca588a279973 (by decide +kernel)) (s 103 (k 7 6 9 0x12b5f53748159666b43c2d8c7c3d7db7c3179b700f35e6034a9af31ac4d2cb279f5e6902b89a5535f6df1e40cc69a6d62e83408659596de20f2788be5fde8615e66d6cd60cb1f33 (by decide +kernel)) (k 7 8 13 0x7a413e5e2cb6a9f08ceb3b4cf05c1a7b98ae9b5a865491a9e6831ce0d4e6c4bccb6cf2c7ad0c69facf10f09625e6fb66885427963999e4688581a794cabf4e3358257883d9c2d20a229c25890969c6b5705e6092e053fcf4d7e45354f0f67cce09a2f0d9beb51914f99824b9e414e96ea96852c6acc1981389a035015629a4db362855d2d1a5338264b506375ed06dd2103a58eabeda8336c13b5b1c40678e3eccabe1be6bbb045e66a5514c56851520fc6a4fb68f0d859b62b2534a55a660991ec92396bf87b3526833525c06adc92eabc5efa2461edb1b578d842e1af38501ad4bcc9493e31ad3693d1a4b5b9cd0331a663 (by decide +kernel)))) (s 126 (s 153 (k 7 6 9 0x9f26ab4f97b3cca86e265b894aace6a53874cef3044a46d9aed439a94426ccce6a51ab8dbe5d26ed339f2e08b5ab0afe739e1496ae09826d7ad5a8cab (by decide +kernel)) (k 7 8 14 0x294592da9eb80d39a55e6d2ae1192e6a304c64b9c97c4ed2ddc76c10ab95827ed821567525d562b626f972a24745cce6a82afeb25b499af42fa34ea08d7fd6a96ab4bd3a9a5df871351de693f19f1c9769a5aa4a67a344a936734e8b9e962b553a5e8dd28e356a0ab8a7534bbe2c77967172efdb639c392fb2a1b8544a61e9b56ccb4b771dbe3658d5a13a1b1c62410abbde9cd3a2672c92eab2525b6e645cea6f91abb4a1199fd7ecce695183a1dbac92fd275ecfee8b04f1436d8f1d26d2eabc5faf1ac43ad2e3365fbca563492ed6cb2f294f6674a32e6a9a6526d3e26d26426ccce6d26a5fad22e673528dce92e35e98cfe7f3609a82adab167f36731cc12734e84a99c64b9c4d42413c7f363855e97a35a698e26eb04b69a75fd6035a8cf4be7b5a5cd29da6d2c42e6758ed6e35157c4c2b (by decide +kernel))) (k 7 8 11 0x15a8401b47956eb64f2cd7682696991e28c1f8ee6f10c896ad7c31dbb44c36e4a25e6dc1258cd19a25c4d6e15133667db4d8a5d29134eb8cd882e55b560ad5c5e4892c4d4546cf8735de4784aa4e4cd097ccc961549c289634e56e2e32865931c290cc6cd2b12b3ace682f17055a3679912f872a942a39a55c4cb24b04ceb6ac95416608d5f17d1a0c12827d75dd1e4134bf1af315b69da582566fcbbca9019c314f6d52f04c186945b8cdaf3ae99fe7b69d3578315a6719a25e2a5630eb2e614c2b (by decide +kernel)))))))) (s 125 (s 138 (s 136 (k 7 6 10 0x30691764a9460ecd38c1ab0d34e98c4e6ca343c7ac59c26668f08aab659a67491ee4479ba4a71e869b7351a4c63ba638cccf9be4723cc0b (by decide +kernel)) (k 7 8 13 0x23596997c36290b74ad313563371a43adad45b588c899ba686f5b8d0661f9214519a5cbe302b854bd2835359cdc059228aeb6ad4d3f3aa6cb66996e3335b5443acc13f354fcd0b94954d0d64cceb259ae4c7226f07e6051d55aa50926564f04d713509c1abaa6d3459c951d4d6aed22caaca69a7dc6b535ab65d2121402aa32e6b8276334b4d43c6a19a0d7bc6a95981495b93b5a50a663d70a35c8db19d31dad58b688a39cc7766773d0aec1973cdb29caa71a60cb01a7c8ee6b66b95a62ab91a60cb4a71378377749f36da62ab2180d0a4773aed99ac1672b5b555709aafc85332ec6036a8d66a2b91b60c47301a842a9ae18d70b4c9a6b90c999b8d3231ba6aac695f66a8dc9a71a74a49832e68e365366a599b772a686845bd6c3 (by decide +kernel))) (s 114 (k 7 8 12 0x56a70d254667cb55b8d663091b54b5d25abe2e320ca49a9d6cce926a75cad89a92dabcda6b046af69a93065b0ee9d2855d16d36ef1336266c655b2853b69b229f6d36373eda6c42826a4cd285235ab89d24e9c8d9cb0ccb25ac3920ce275598c96c91132da6962dfbd252883115339a859d60596d1c9b36562e276073691e644cb68e4d9d2e51cd0af89a934cfaf11ebe50a6a46659b1c4c198c064b50946f138542e241325b42c2cd33d690bf542b104cc6e962e2fca05346cdd584d58cabf9af4954b34b59942b162b50b227c3 (by decide +kernel)) (s 142 (k 7 8 14 0x6cb64d9be78b7db7594036cc576c804e77c0469c13650a55068c759b74367802e93ca35f1659a1c401baba9b32c8d0d38b2c8d0d00704cc73b69327cd749b48f39e55301b54d29239b25679ac066374f9c8d22925b2df6213bdb49aa9d27289935b0db35443db26cdb202a83cc2b8af333569513dff235f17b9ecda6298f3b4e9281a60ad44b46b9ac06e9629e0f701a848a4d0d7d96e5526869b0d29d266fc5dccd651168b3c1a6c384a106805956d92274ad05252cb14df680c6b366636a8eba58ed3125f8ca6ad0c46d1aa26a3688616899a2d0e14c4963ccd30c3a02454432e79913 (by decide +kernel)) (s 118 (k 7 7 10 0x2732557d2daa1298da76b3c0a73b657899a951d6ccc2baaeb2c53dc910525395b4d09ced2da9c6e774eb30401b044e6b34284a94da755b6cc6dda684cb9924c69d0d7b9223a9e755d42450e3e2b53904f69e0d874a1575d36689cb2ec50db655c4d2a18d34dc266995a53ccba64ba4f12aba4f119982ad30cc765d91a69aae2982ad5f33ac0b (by decide +kernel)) (k 7 8 12 0xadbafe36b98df3913c4c9e8b83cc83248b9d24c30e76c173629725a630ac06a96a9ef692e1b354c972ac3e2eb692db0c38b94da42a4be24ab0c067b68908d6094c61cac12c605d6d958a01ca8300bf1d278f75f1f29b313e30182d0a4c8f089862b7c00e2b0413660f8c16808a6182d016331da64f22684ef99ed7a1a8231e52cccf6bd4a62be56a3180c869cd8a9a699421a4e78af434cb99cd43e26bd7334688cc0be5652a7694cb0d199ed02e5317a66c233cc850d65ce29d24d88c01ad5f35e88997394b01c8d583180f94cf9db24c1ebccb505633065681d0c987638ad09853 (by decide +kernel)))))) (s 140 (s 138 (s 94 (k 7 7 13 0x313634e6931ab8e6034aa3282c4f146394a12c59b4d6ee29518029acdf2c0f5893ec952cd260b146b3498240cfb9acd6e417b1a147ac19a5e90994db394ddad94c71cd872b7b25451b9cb012b16cef2c0cbaaef37560c70d6dae5c59b0b4d8ed2651729b63dab1b54638e6f9da4b7064ab0ee6d51336e725b4daee73793258ad8e6f4eabadc93dd383b8ecb209b0c2b (by decide +kernel)) (k 7 8 13 0xca3cb1a9c8da45853067348996e9b653963669ca64adb9a6c20a41341a176ac42b429a939d2456a0c6980d922499355734e36d62aac79ba56989a88b34f64296b6db40cb956ac29c575938ecd2d9ca9d7f021053ecdd397ca2b22cd628ebeb367884cb68adda64565b1e7299294a8f592ecb74a156de942a29850aa99a0deb5db4736eb8db6763859532a0f59a559c2b166b4e873508c5a1614ed668c7059e645a339da156b25d9f4a9894f6a402b9dac525bd305c6e2b418659d0a69f239f73bca17bc9330779261563b419e5e258fda1324baafb2e956683502b16ba4993d2510da6e35a6d5e3932cc6409994d724f361bf3 (by decide +kernel))) (s 118 (k 7 8 12 0x19ba46916f258cd92a9a2cd2ceb74ba534f66a9e48668b0aba592d2bad8adfae4e9755b4e7135b957c2d302494faef294f671b44aa9f96037326ccb6bd67cedba52bf5a73bc98b9a7432faf1315a58538da55040669f55d4e713da759304de96850db64b1461599298da6e4c2b01ad9826e95a9e6d18a9685095b883da616d39d6d93f72446cde932ac0a64b50e4b64b69ee4299d6f721419a8385a7421b4d39d56d96b3b1b699b710789820538da2569aa9f96a3558a3655598530da94da684d870b7924bb2da61becda6e12dcc06a7785a04f2db3b47221306709b2c8419be7a12d365942624e41345a540666339a5b6cb7d3538453442655d28530e2f5b6ab05c6694c0b (by decide +kernel)) (s 102 (s 154 (k 7 6 10 0x5a9d74d422a58c92c58cef27435fcd3af90d026085f28d66cef20cf9b60a9f299c49eb41a34da0d603c4bab03196d9e3519113466634e6894935717b9cac3b530e2b (by decide +kernel)) (k 7 8 12 0x366b54d2abb05ceb687e642856fd3579992f67159cdf60d715b54f66d2ab635ca9d7eabf79311434deb4ca13d455abd0d451cd060e489c51d6eab699c4a1635885354569ccf6bd1173daf434631a6dcf33240c0a49a0c0a0075bc40f955930d5a7374d64c090d6956166bd634f8669c6527e6d83adf0dd6de6c70e93832a73b448e9a6e3381b34cb127268831aef2c2a85b506f590dc390d41a5a670ec3348d02b8ae9305e5244121b394912a9e2628c30d19c53a48260989823732205b8342c150b8eeb699e02a60b00a052a03374a115089a33acee03bdd68012dd6b73018c6b05180df97b9f5804b7afcb (by decide +kernel))) (s 126 (s 90 (k 7 7 12 0x11a759e8724435d25ea7b8e58b323cbd7d7b91ac4b2dac464d36d30d6797af0dcfb6891ab04bd3d33188d2a19027c10ec6d16537ef66107ac89e2f832aeee92a1f311a34544e6036a9f45555c26d940e8f5a531dbec8249f55d8242fb3fafa6d96567b299fed30e9d6f6413222ae2b (by decide +kernel)) (s 74 (k 7 7 11 0x3a6c64db4d3d9b73a6fb1b8bb4d36d76e153a672b7d88689151d6ca91b6525412caa99bd74b24f5c933c2609189acd2ad292f66434c34d2ae5529b57c39560447573f04c64a9956d94c3fcc3aacdf8c66a2b14f059ba679eddeb9dad4ce6cd3d9a336ab64b2504db8d5c56734769572a94aa7594a7b3bced1e526cd89a9d255c53dcfb1d3b4dea3691755b1dbecf2c6b (by decide +kernel)) (s 66 (k 7 7 13 0xc559bacf160999d168866b31bbd31eb2267919af58d097990a8aed6886aab811e509b9d6df6165b9d73b5a21a3669942a23e77b6a92913e2ab9df76b275b1aaeddae1e54debaade64aaaf3c8d1b345a21a8aae699a23e643448aa29eb8a78af54c13e269131dadc8afcb (by decide +kernel)) (k 7 8 13 0x2cde3c54abd71b6f294a2fc4552fb7aa02dcdeb22e9497f598e6940a1ace6824494c1222276b48800967454fe6c951fe3812494b36f592dae14d7ac798ad656e7bdc17695ceb69f395b8c7aca9ee6bbb29b359af58d78a792a016991a3afe2ed3ae6592236665baad8e6b21b68b0da0aecdeb22e14e8acb2ebd3b31acb2c55dc96ab3e4ad9db437aca992d3a63d58f44adcabe16b9c64f9cad7aca9e64aaafac9b3ac9f395b8c5ab63d64592dae1b7489eb1e675b6dba7d50a8146f3c9166ceb6957051aeb9996e29c6d8a62f596e6f5794a5e528f58ed8a3722b69a1494e19174af4bcc51d313acd1ee9b9953857af65d227a627194a7b31afcb (by decide +kernel))))) (k 7 8 12 0x12dbaaca31eacbadceb28c8266dbacbb2168b95af59160892abf749368654c9279ab8f4eac5c1ee782ab6034f3e0b4027375ae6f543e5e201835e849dd6ebc4018bba80ee7818b1e72949a15b4d26d2d2222714c869b7aa6036abbe40ce13e554f130422453e2c5688dada75b3669c954a09111eb01d64d6bd6d329a653dfd4c879c25ea8644fd4ca84f1c6d8f8beda2525b5c72c5d25ab35af53cc060a77a4d567c9db6283d624c69f0f7234edb40786cda62484cf731a6cc94c252a9e264be2cb26c39b544a6240375b5975a75b0e54e849bad6e5a7c76896f95625311b598eb01f963374bb9e5ce68ad3ae59ca8ad3afb6a5385a258b319bdc066736a86c4ae610693228758cd16097c5d6d4a1cd2231f0d12d8684c6b (by decide +kernel)))))) (s 120 (s 94 (k 7 8 15 0x16953c5698d9bd99caa51c6c56d5a0eab9cd6550d5fed228255759d825676cb357cb34ccd4b2adc6b54af0d61556384d5097cb3cd4bc1e249959309403953564a9404ab018d865925b1d56dcdd3351b5d2e49a12cd26361d4d8e4ab939a6aca699465c9de6669534a9ad06b5281de258cd99a1321a54cac494e2ad4d83c9e50cc832c8e40e664a8e9d13626b3688854078cccb26cacb0e4ab343dadc6cd45ff9fcd56ff364cab856a1d129d8c14eb951d94126cd14daaec685091e769d26135546ccc75340fc35f244ea992d5bc8bc539db60d80cf136589ad47c3ecf0d611cfca5096398b34e7095a50314b3483eccd1530eb9ced39a84e0c36e7b95aeec3a5b2d3e6931636a39967f363e1b3485b7392c56e02abff92c9f1ccb361b9d5623 (by decide +kernel)) (s 100 (k 7 8 12 0x5a6ceea9c9e7f9aa6bc9689395a449c9e7e5baf932b2f9629e0859af970b189384917e686eadcf2e085cadb1b56036f36cdd48b5ad7998de56536704c19240b75aa6a353664961b73d4b737204a045da44854fcbbe7f959ac1bbb8d6e153d4a15b0a904f0769fcb33ace952b3b81b9fe46904d8655c2c26aac66b5393cf86035c68d301a9cec6d5370a9f96a58ad6624daa6af52ac0cab069ee48b856a2a7e58a6cba75ff222e76891a869b2a92d8acbe605aeda0d435d76d06a2a6f9f222f8683 (by decide +kernel)) (s 124 (k 7 8 15 0x48de0096a4262b6b8dcf2e46b0adb3c5afa21db8d602059825808427fb4e335369b35eb55993569cd66b713b825a9098ed6a6e4d796e96201ad588c8b9dbc76e74d56e6bc10baadb8d6a6ee499e3570d399a9ab3384f0e29d9f6ab31f33c369a6534d5a130a779c409b2950ebd4a70a943bcba48b14a062f199777152603502732499116292a695e26dd40146e293c5b89cfb2dcf22a763be60a64099e6699be121432e86d929a9ce1ee62b42935ba5a98aabb18d391ad5336afc6f8d5b7371b5c71b833582497699a6e62305fce96b35ab8669b9f0c1568caaff592c9264d5c2b9ced6afa6e7e58f3 (by decide +kernel)) (s 76 (k 7 8 12 0x24681557d0e03406816bce46b548d2ae76a01202d4bc578eb5b854f66b7029bad6e0f3f2d7680d5e70941ee70ad83cc4665d43ba569d2c4b405af3e5aaf234ab52cb23b597d9b7029a6428a5f96499e61e0a3ded9aed52c4704e12ca9360995079e58cd33dc6ad7cb5424e36b56bcdb2ca14f2d94a96db59be52ac36e6bb4a86d82904d4b5da19b62f39da458f04783bcb0b6e5414ab26b940b22e938c95b3e300b91ac3cb0a7c379334cccd5871b5ab6c952d84405af375e4fd694d3336ca7006ed0a99130d06bb5396922c4684c17b2b5fa7c849e2a5b28f1bb9670b0c953e1ba4c048bcc864bfb541036db65e6953526e34c763c4abe29cf33342460bcd26cf1a88b4a7c3 (by decide +kernel)) (s 70 (k 7 8 12 0x737d2a4dcba7335bbced1252f069a65e60592dad72016eaccdf2c341e0d52527c76dd1aaa980d6ae67e5fe5d2c403e4cd4edee605d4d8e39269ab6543fe44b3ab0cce54e8a6d8e169910fd28129b0d09ba58b681371986d21da669825359b0b48907ea9461d0c86981e7ab5393cff2c2a83698826e3599b8d21f28926929d8f87090a79e2971a9c52c2825da448bdc2875cf1d539548b429dff6e97cdd38c9a6c8935e763f574b16331e783 (by decide +kernel)) (k 7 8 14 0x198c8531e1cd6e00d52e13cc3a5e64b4e88b1e10fd3e9be5b3dc853bc9d116037c840f3c67e936fccd6e7095605314881e763ada6ca0fb6e8c187db98465d2d43829b374ad310f3c6661df4911b3054e0d2869376864c43cc8629b4b11b37cf3089063b544f34a6f34c8069d3bda54d4a3b9da4192424c06956d0492ad5b14d7ea743155d8c526c69a83c79b92d9e3173b469a53f4c6dc241c24d990e9685386cd62449d5273dce9014e9a9069d8cd37c32cf2b73bef49abdabe6d8f2fe6a5586e614e32d94e64449321e6bce66c17221e08d76df74e0d08a16a77418280d1a6808929be5bbc2506693014ec73342844c58cd09c292768c41c41da479829106d22081e78ce14c3a831e10db24a2139b65395434c7963e1bb3 (by decide +kernel))))))) (s 155 (s 95 (k 7 8 12 0x53409db43986dd22ed561d3a9a1b66b32ed6da9d385a65e53edb344dc4f25625aed524d3b6f6d21873edbdb52b866936790b6684bd262b536cf3e5a404b3a637beda74edb3b4e9ced1232c86cd01327da4d03dd50093c6d34884b66be1b4d124666b1193311b0dccb730b50b32026b5e7304f845453ab676a7455fe4486cfa994d322da7484e4cf2f48424e4b1ca1664cb721a7e865358966903fc70b6f8cd72acb6a1316ebe381b3e2763689184a6c7add3c4724d25623dd262c0998f10a1109ed9670cec6e977396a310a59e21422399d386102c1e059b9304421d969d76a04366797addb0c4ac4b9af19ae3e3e304f801928298da805f13e1bc407c015172a440c9576a237ac49d13 (by decide +kernel)) (s 100 (k 7 8 14 0x179bcf0cc68d3c7337cad7893c7e605c8d91b83acec909eccf2f8692d0ac14d80cf3314e926c9af8729065576db452082cf126cc1325f8ed3f4cb6dbc62912f3335c302d79de57bdd096be46ae9f966340ad44979ba9258979911b3e1913b48e54fc18e54f656bcd9f96399231be5f8c6695efdc0b1262b7c3295166c9788a7296aaedc264a09925a9b9af37cdf1bb8e4697c2a6491a42df322c5690d4e635f97496bd6869f31402f1be679f0c0769e1e09245ff225a50d3ab4c46722092509f605c2b124d6accfdb6692994d1211385b3425bd62924983a50667998e4d70c06a53c75cff22403dab331cb4cd7c336683 (by decide +kernel)) (s 90 (s 142 (k 7 7 11 0x5db7c45521a1c8235d1341bcd32f532227dc14cd7439574ed0870a2494c79c2a9775260525fa368625aed6a62a063b5ab43039a1a53e264b54010af594d7bc0929cf39cdaf75807833c4bd3c4e9789ee7e96ef1b5eb0a014d763 (by decide +kernel)) (k 7 8 12 0x5254a780d0a5d3bcb3106290388417943dd06680ca9a1375a03b2836bdd6f6406819983db4494b656e2f3952af512d288302e46833d598559a742825e20129f974b768d36a980d0a20a668411bd6434954bb4b310603508437cbba64b146e5e42f426d342929b350990d826436b37e580dd692ed369ae422b8d04aa77949b6339b3cc06231afb2d7b32eb92d22f4b6a8bcfcbeda4a24c0bb485017919e93e494c069366ace2346799ae02834f94fd7dc3a788502834bee197890ad498018e506231115ce39f6406f900d9479045e72a9441f131c905afeb43852b7264b49527a35b86315a04f423127e3 (by decide +kernel))) (s 105 (s 79 (k 7 6 9 0xc401cd039cdf1b314983637c609f194c1660132ac56e4d84f53e26096620c16d9e331e2cdf11a0a00c323483c675d8d8ee2b7c3ed9e79b6b8831661b71a1cd623 (by decide +kernel)) (k 7 8 13 0x1eba5ce864e920f404ed706e3374b506b29a64047ae899b74088786d10758ce127986b1ee0915a2384cb7ef0800ae9c1ad8b4506fdb57bdaa0cabc68bc962d329e76a04c46bb538c46425bd61b48ffa34582590d6994db55a68aa5c998a7c20c4ab4540a4e89a0d3a3df3cc738b7a99d009e2bd4df8af42cc4b5afb6c2fdc09e20910fcccb15a148485248cb1ae520009d5d6484603c09301b0800a66a05cd6088c1be31678cfd6897ad1260fd6ead58a23f02cc86eb787803da6cd08e1f1c1075ce8659e20ad0a2cd3cdacd5271342c06c93edfae9cc97a6414c6b34e8f7222a32da6fc00f167a64b3cd9c74a3a69b2bf5286044e64315a25d484a84a8992bed62f39e4d5a10c5689710cbb9a594e75334edd1d3026f5dcf61e1e329dad0250ef32544a03bb458e7d1d3ae663 (by decide +kernel))) (s 85 (k 7 8 13 0x149041bde42bd3e1ee7eb44889c2d252be9609a3b3089cb33a70a625bbaf911791be10603eb94e2df0072a2483d2e1ee665e24068b248478901a2ad02ad0d00f4b4db8ab4c168637d23cb5913c67eb448e8ea2104e44b022561b5d44b925a6392c9e6d39d5d1459f425a2b501331e0d4e62409e4d3a7637a6197e22856ebc9667a9daec5c3c48502e8d065b302fc6bcce6eb25362d36c0a1618fc7c9666838c98dced38fe4040cc1666f8c6859f242b01f1315bc4022d42f78a5786ce122010e89cc8ff43edb08ee87c4640bb9de950c9691fee7fa404cc66be3c8dbc29cd144496037c1500bb1893 (by decide +kernel)) (k 7 8 14 0x24d66054a566893c1a9e435969b049da7652249aacdd50d8bcfcb94ed76cd522844ee6f101b8512d9aff3c5ea9af3e1ca4182b5ebc849f8db3c0dba678090737942c29a97db50bfe5e9c47ac72f5f89e3b9b35a366b89f0d79dcd9ac4f13edacccc6f90937e60598d46e637c67b609af7450296032f3040ad09a6489d655eb1e7b3488dbbd0d7f91bd1814fcb357a68dc1c4fb98a44c96f12c4d7c30183e7b2dbcd33420176b05d08d5b4d3a1972789bacd6cce53a7ca5e9e8d26e15c4cc6d30c410aa6b1cd7089f0c56a735254f5dcdae7e341b2df9b04d09e316c250d7c0b34e643692f4e14c14d96f1cb189392e9294c78217f9123f302dd26accc666b499fba179b70001ae768adf2aa2168cc29fcda9b1c32da6e30cbb9ba4d4e989e6be5a09ad96a1e34b3519e2da7f07e049bd623 (by decide +kernel))))))) (s 105 (s 131 (k 7 8 13 0x71ae3669eb65425daf59d315b3961cd197f379243c5fce333a789c4b0cf2f5358e61218b3026399bccb5af132405c5e143def848755ce418c33c8d76443d735e264b8bdedec83361c268f1af4951eb9aeab6ebc5fd5eaab9c8e709baeb3619e717ae6ba67d966eb3508c3ecced41a901619f1e2bd10b4ee17842c462cd69ca4175b81e0c976bd0af89ba92fc0841d44033c44497558e698a5e86eb2a9e26a8554cc26c36c8840f7865051769d1ae6b2cbd2d12fed688568d7f4ec6c2f5d1013c55a52218b331ca64ad54f03c192ea6857c4cf2192a607a28892f76ef08e158b30c8650157c6629a2d321435cd623508a96340945ca4a835e2f57de10d8743 (by decide +kernel)) (s 75 (s 79 (k 7 7 11 0x76d19b34d41573b7da047a6fb576813aadf6dce7db9cfa6b37dbb9027559f3b59a1c6b649f6b342db6cce330c156ad944c777d34f33b056ee5030f8934e66db0e37cbcb544cc2a89e5399a71f6ca9399a55db5ab4e7ca8389e2d9f53 (by decide +kernel)) (s 167 (k 7 6 9 0x91b5539aae4b33a26e359820ef19b54ccf2c66d53310604dd787a8d08e26d5725ba4b2c4a55ced59669d16ca3c1aeabac45574f5fadca6f086c3 (by decide +kernel)) (s 68 (k 7 7 12 0x2d480d511a7dc6fd4d5ab0e2b6585219534561c42541bd6cac4379a764a290bc62914a9aa4b3cc43f4a93aa0e8bc50a207ae668517869d1a41e3e14b2a62ced6886a4f5da80283469b6585219534c85068b6a0debb4dc3e2b214fd68908a8a5dad1107a41d33 (by decide +kernel)) (k 7 8 14 0x336484bcd32d5e22a97e405a2f912c962385f3ed2cc1cd10160389c2471a3ad32477aa2f1e266a48299949feda83c37399b74c5e5c2f10e8abc5a27a6ac37765b94c70f2f535fd3a83365b4405d962beda81eb14c73b4dda90f5026f42cdd344bb538437aa6763788595611270868b6941e24ab89bd62941c4aa1ad1788828bb2df259bb4d16356e3409a999f5b8d066db59935deec8f68a20c6ab26987f98e12fd6ccd32f4d59e4a98bd605bab5781125babf75e31f369578c97ef9a14c73666d9924540f5b56d34463350f5ca22c90eabb4de245205f582495998e44735fe55804c301a1402d1a21eb6aec9ba8ad11e8dbbf86569865598130fd67204eabc5c68b7a6af36b72a836b56ccc59c219aacf2bdd49abc4886af2e99d53 (by decide +kernel))))) (s 107 (k 7 8 11 0x91b542992606db91b54c00809fe59b8832c0681027c03385996b8249ab1660926e0340a8982440150c1221aa4b9ac36d1017c1d35a5578cf729c1eed94e553165b58b52859d37da9ddf6c96d4c13e3f344f26d124b32c0689c06cdfc315be3650eec3a18d6834c8962bd2a4d0b95a64271e62b7ca128444c32cf8c09bd76b4c87bf2c97d0f3c013b4c95ad5621556ea83ebdca130c398cd7cd53177bd3149b0e8643 (by decide +kernel)) (s 139 (k 7 8 12 0xb681176bd6858b7142da9d6548049ce7332d1679c99ae4c726986237db3474c310b1ca14f38ac6fb637186544d49b4d29bf5f2a09ac66cd55759102cc09ad68bc9fa9a41cad618cd164f3fc8b3933cd808f96dadf039c4dc459d13527835b2d40e78b619b65395544ceb6cfed0af6c5613371bc99e7c9ea637b9db44c09a57db50297fcb011fe58794566349509f91d7737a80bbcc0992a2a061158cde2303ac66f57de013aad92c51d34dfa9a026d366b89ce709f51c61d330dbd940fc3acd66a2bb5e811808c59ad3 (by decide +kernel)) (s 147 (k 7 8 12 0x2963bad8d3e30d4b14a97c5c075dd3753e29eeb7cbf19cd42f8be5a97149d60314e6df2f1e6df261c562b63b8a66b15badc56c736188c1205e033e1d4078ca655b4d15b35d6d358a6346188ed717184286190a0d3f12b3aeab76ba98aa2d26cd633c1b594e7bc2192b2d3af962b69b34234ac97f2c046190a293456115ad68a4a22799a4eb75aa422290b3e74cca6adf8a431943e5e222f539e2576bdb67895a2a915f15ea23a18dec72848b3c5afe6d0cc6cd4644016344ae898b3 (by decide +kernel)) (k 7 8 12 0x87c2280111df8883449c960f9e1b4e8a80bfac524bc3149508e6b24d64e899a0d4a92d069f009d5609d1be369bac1621f468b00b3c8d3d0936add7cb006d6ad269a507259a95010b3aae2695f15c7c4787555cd66b4c421a7d6e8daaca697813826cb715f904e880ad5294b2ad968d7e50855e4831a0522b61a280111df89192a1024c59db65b822239e2d13d093c406288c59b56991cd12733ce318b3ce31a9927e6d7008b4d0b75116b4c1620d2baac53592ae1d64a8eaab13e94d026239ad89d13 (by decide +kernel))))))) (s 100 (s 165 (k 7 8 13 0x22f100e5b4b6816fce968d006d5352f949203608a5e0d96abf496e7049af55d8a38d2a34d04d8b31adc8235749125ac0b256e18d82317795ae92d580ef355f4c95f8df85a4f9545322e5325a4556db25856a2a2a66b734abb675db59b82af34ee97f35ab4ca90ab827e35e7699dad4dcff399aaff2736ab6aea9d576f8ddd89a7e6d0ac76c97f3406d56d5f8ef2079ae5b7c2ed62da8b6b53735e7d37f2c7af31da69d8272534eab71b6d263121a68aca015934d8af981683 (by decide +kernel)) (s 160 (k 7 8 13 0x5b41355e4299a609f2e6624c534b558c475b9536c9cf12943134c0ba5a4b40bbe65b6aba9759ba15721adcfcf14a96436ebf0c69c8d1239adc7e60d33c3583f3e56e7e59cdb61b7d1ac43e76ddaed25f8eb3b49a024f5de4f9fe58373b54e314d1b3e1aedb6f82a117634e953827cafcf3349b87695a9a37302d79e67eb3355df29a0d049817291dadcd2e4bc63b476eb3d9a5f0f3399fa9666b5b91ce5789b331cc9010add6799f2f6759db62b1b9b0e36eb3d8c49212e2902d24592e59baf9494cd6e64cf66eb1b8c3aadc6e8d22250480b39a94e1cd683 (by decide +kernel)) (s 175 (k 7 8 13 0x296d5212a7cd1f98a780d30496d7e605acd8a12dbe73b7c0d3e391371b4b6a8a5ca817e276d51f35452fc70c3219026194a6eafdd48c7e5893edacadc658237069d8d4e0d7e58a44bc22b54f06980d1af8603b4b031a54c701ad580c726b6a9e9866cc183340c6ee6b40e45ea40860a9de52861f9f9783de506450d9c8dd2607cf941914aafc70b0ac335b55e325065504b1cb72c6b35c683361346cf87c3581265be97f475d15822d36625558ed063500dfaf89925ab19ce58f5afa6a9ac0b5e75363893788d5e8d8e3ad57db63954d5b7345f2b4817b34098992dae0155321b2c6e7a5b8d61db6a9ab8db1425e5d97654a9bd017f5b8d75aa6265368333d4a522ac7a9b4c57b58240680e46d537cdf00b31cd683 (by decide +kernel)) (k 7 8 13 0xb354f14f01a7b91bf14a834dd6917e798dbccf3c0d3e19130ce1f148995f9f97e19469c31260949a6dfc5d2f9816992249be279c32da478a44bc70cb6f13c373be6031cb739406bd2978339b29e2633448d4c32512c0699048b05122d3f3f2d94a86dd22366cb6c2a1f34cdb17691725f8d76b506d62e132534ff2b591e8b6df35bed9532da0a846db459a311a62a7eb2445c13b4ad37302d79da41f64cd3ef49bd3f66c9759f6009af863b74f1cfd725e3d9ad515f32c4c96bd7d7636f2f59f26bbcc97e5de7cff1b3669998ad6aea9a4d62e935afaa67344bf124b21a7344b4a5677818e6b02da6f2853500ce68176961a525e36e683 (by decide +kernel))))) (s 95 (s 165 (k 7 8 13 0xd3e794c908f32cce194ed30d9929bce96cc4ca5082530e59c338db1b4a885f4e76873e59221e2f7a159e7da61144bb67ca83c5f3070017836773b39a5514c7c7c6ccec85154908e399d38da390bc06cb7077334a50ef1ca0c152f4a3d096230da779a5e84b66735a2d31e3d21412c0f45bcb778742495ce49f013d5ac463666a34d204667e940a5b5b65006d52cc6c3e26ea80463e375f08a830da23c5da6d0221eea804784af1021043be6fb749ca23d50604d1681723de52b867d9c1d902f89b16eabddd5f9faed7f069a4da0e72232aeab (by decide +kernel)) (s 170 (k 7 8 13 0x2b7c68569729faeb221ef20c3042a76897970ad2c111dcf33f427fae571b70b98e72cdc73159598c1db0ccb14fde2b4112f4b91b94256a6361f0d1ca11061d6d5a9e6962901f59d304d3109cbf5f2896970ce59825988accaa723648468bc044f7920ae542abbd6443d6e94a6c38e71b5ea193e15261a169985989442e1663f39cc2c4c2998f5a0d168e528c33daf4038dbc3367888c548425391afcceb29aca65f652b65624a6bb52f3a2ed32deb12e6bc40966a12598240a4b1481febbc8ed02cd2640430ccc1e1cd66965522ad169d69459b89374ac686361f1395100910e9da31c4d0b29a6417bede23031a5321a2333f525b5c642b21893 (by decide +kernel)) (k 7 8 15 0x19aeba5e642bd1bf427e51c74c6c315b8810569729fae669b18674f33f4c37bc36cf142be7ea846ce46ba897a7c3dcc14d8c332e768969e69208c4a30e19cb319ab35069799667636d7027c089e6159252b6ac6a112bd674e46e568dea18ccb61c7345667954d92418adfa02cd666dd36e1cdf2ce6956c3e27db448164b96e29922a267db44a5b82df099817799296e135b84cc46d91081b2804316f92af1f1148cbe6c3aadb2bc52f48840a4e361a4de3a5e2eed9e661a4dc6daad8be5123a41c4be66a05c0d98244297ed822920cab9ac92c41942dd397928560a546c31bd6534c82f5da54c4634a63374a498054276b21893 (by decide +kernel)))) (s 90 (s 165 (k 7 8 12 0x94b0e571b3b768c342715ecd6e330146aab01b34cde86cd35754f96b2f4355595683e553cf6bd2f391b13586dce46a13ba64b048a1289213ece2c136e7999a6e7e78884d99ced1a13ef3a5954ededb3c1adb985789512c138a1ed823736ac078da57996dda4f109f666bb6578d5f2d852d19bad656e2f3e5e2092972a941241bd6059b76f95c12a4a5573152ac7d38e6eb6abf84adac4ba696552ac7026e674dd6b718e0340baae857c4c320354986736295442152f3056a01b7cca90755f8f86d7279494aae62d84afa71cc56d57f09d9020a6e65474ed2474ab4d8ed2152992c6b7a788903639af150f8a258f0f6da62b1ab1d5623 (by decide +kernel)) (s 85 (k 7 7 11 0xcdd2ee30e1ba50f9f68c33a62b646f97d6eb25e5dce5204834b45da1930e59d276bc2d5bd39c830b2239ca0d15ab68c3aaf13248a15d6d5e0175b5abc30f5283e2671d45e08040f3953664b4cfa4c9a74ec6294039e188a1893 (by decide +kernel)) (s 75 (k 7 6 10 0x34ed9d1869d76524a9a52732da092a4558cd3b148cc2986629f6f1182538519a5557db5323ceb254764d34538dd732ced570c92a0d49867808f1b4deb34c5e29024662940f59b3 (by decide +kernel)) (k 7 8 13 0x26528f549dac730d8da9a65d8f54341b9544a09374a6ac66590d8e622535f112b4cc25eb5ae7b62ace547aa1d8d71b5c4a68c5daa47accb84891495a65e928b5c7361a988d2a42f5d0e36e5512862056332eb2208895ff3b9da8d4a52db1ed525e88f7a5fa6d9e36bb38da8c2a79377691ee46ff37ae864aa48a1167a4dd3d6d4d76bdf093f689fc36df2d1329e4d23ca4ec7eb7285962a2694f16de599fcf0691ee894332ec992d1e5021b1454fb6ede55ccab9965d205dad32ae6e9aad2982e92e6d0dc6bd1a98cd46330cb7aee6d53013c2c10456d3658f4226958734ce255dd95ccf689f969d646653e9be72a230db7d35d854527cb35f4463322bb1cad622512227d64344233663d669d5db4079aed1e7062d299d3 (by decide +kernel))))) (s 126 (k 7 7 10 0x49a936598b1d52688c06f8e4b75d1adcf1fd77903dd4a815c3b2ef9358dc6278f4b14e966719f2759c4d99e664a932424d32dc2676b494eb16755c32a71f82011979b7c9b90dcca59926b3e0b6cf98a34c19755c6609ac2ae265dd4ca93126c3 (by decide +kernel)) (k 7 8 16 0x75a0474ebd98a6d3e1da5b95509aa8aee82391b74f2e009f1b5c2b01bc398293ad8659b637381b7460162b581cd1e5a6c2b95b9f0d60f4f188ef9924ef8c817c34069527187cb55ed331b54e3f4d4e017b9e61d79624d26f70591912b155f26a98614237e7db706f6dda67405f0dbc9d58aac4729e2e336c67424d4b87bb8ad06fa5cab0f86fd695e4430ce9ba8806490a783324889964a9e7e007d9e8496960b0de54cb61cb324e264bb9ca576817e75ad2f19c8dbc8172342a48474912e18e6522ce48b254e16c02fc6f4dd653c3e485fe3d1a2c6664be4dc61f13048adf1e27eb4a4ac6034d89cdac72dc923618c49af3 (by decide +kernel)))))))))))) (s 121 (s 77 (s 75 (s 91 (k 7 7 12 0xd49e69a2b2283869b96d10eb74a0c12e5b6d9a3aac5560e42834d76a3361e73fca8060973506e7938d35a6d27ca3d1fedde65372346c0e6d593f49fa23b61fedea0709f333a1828b210356eb7c2000c3c5a1c19d39de755bd305d6800a68246af325a9c90149e69b7a994fa293150a2f119bb3 (by decide +kernel)) (k 7 8 15 0x336bb16d022c27e6cb9cf1fa5d9c2beda054f76d09a3b3f4a0560d08938fb684d0569f1395471b2a67b678ecf39e2d2209a459c2a7a9767f4c16d82b40aa8a9ee756d02a76c1a78b48b0e745f2d5daa40e6b34968d3ce64b641a7ceb1a74969d6f39aac8dd014cd9a9de7ab7a8c30e743e9a5b7e9b8d0a1b039917435993b7c8eb480e73b4b6a33ce6eb518a4fa6ecc6b4ce1e99ace946a1b2544ceb743d4bb3d52a1e65261e71da23d338e9d6723cc45ea5d9fd37dbe7451e1e7c50ceb68b40e37bb681c65a70aecf39bd78aecbaf690af184d7655719d223a4a1a2d53b345aa22d068a2c80ad95d955af371b8992fb344ec9ae94b8bb64623489c61580c15e0aa05e29361a53 (by decide +kernel))) (s 83 (k 7 8 13 0xcb5cbda9f309aec91e2341a918bb4b3dc57e941e52149c8d61ca15e394c8cd687049a66c6312b47f3509cb87056b03e699c1bb44e6349a1168e2bc1b6ae4cd27cd94399d7bcf86d5687ee34237048e538bc1868f0d1c56795ef491a69b740d78a45a93366aa1ded52b18e4d36e8f1601dcd70981168e2b649a509c9e2a92f240733adab4cf0d81ea68fd5b0349a15230e6cb8a441cf148a8b0c9a6064479b1536ca42a7a334ebb1968b84a565b50b2da85442a6e4e1244545251ecb50294d10b45529a2567ccab (by decide +kernel)) (s 91 (s 135 (k 7 7 10 0x564ead6cd207cb47fa4fb79e0d72d76873c59af6b6691582951b6d3275e7361e25b28244578a8241d7ab7481c52639d552668ed09f635037678971a1463e08a4564b6cc1ac5c0d76957d5ac46c1fd92d3cc1cd49c33552a28eaa9b6e2ba52bde6ef306877ea64f819e32359a93550a5b7c6a0743 (by decide +kernel)) (k 7 8 13 0x11026ad5aec86506660ae360637d921301834d8629e1801bc2833b99af77b24d773683ad31af491892c9b560a08bc14ebfca081b33fe77b4990ac4da6e0066635db8ed92031e9bab80183aaf73b9926234999e5c48066d5e205add9988da1f7c2b570b80198934c977454bc50d371a0545a2c520ee40d861cf86f890796205906db2ac328032818bb9b0ca034f1002491a93f480c4b56796261a53256a93bac862ceb75418b33fcb86cb0fb9c0d462a4a835e05387e7f24fdc26a09499b0f39fa606b8e46b52841b8d500354b50af0e6b31a2a8139e284d78c3767237c6b57e3546d9e0026bfca861d0fab (by decide +kernel))) (s 59 (s 103 (k 7 6 8 0x1888d2261880627d5b8de1ac09987341a093efd369418113355ee009afd200198a9518986a3 (by decide +kernel)) (s 96 (k 7 6 8 0x1b9b6166d869bb9a54c55c9d4eccd3a234d340cd3ac5aed760736cd527241531ac171559a29764e60afde1bcd3457e437ce153154ef3455bbc2a6ecd2b (by decide +kernel)) (k 7 8 15 0x1b92234bd1e6cb6a71e86889c9c2668344545e29d611b34c898bc5a9b46b05ea726334dbd4e432cd708bbf449a153c5a0bd4e4c670b46b25ee70a9a646839aab93a8cb0666db2da51f349e6f06cd0bb1532da758a3ed92a64fd3cdd0d336cd57b889f1b178b52897bf4ce25056cc45ceef78d02e334a51ff345c586135d8f46424d1599b93652c9768262d125db79a24bb5b34c89753e2a5056cca1873c5bdc34c54a3c76b30141739933723d65b76835a30ae4cbbb343cda57a3f481e69dc079b98bce1a65ea8907d3669ca9cfc6236198247d5c0f120f56e454b56071a3349a6e762a5ca2901cd140482e393356114eac723495a30ac160510ad1073ea1ca7028e4c06c779a25256e7acf46cce2b (by decide +kernel)))) (s 51 (k 7 8 12 0x5a58b536c0e7a9808c2a7cb75254b67f309ae4debc64297d032bc0e68582c37a5ea22ccb1fe9907015e873078a61e739cb3316e314679421a0e6f4d69da449dc15ad4e4d14b8d5d5a6d74e30ab36fba7191346839a9374d13a738f5d6d1ad26e3381a8ff6f542deac663b648cb55b078ace78a0dd4bc069b6ba2b0e615ba7fbc4d1a0e7d4cce86092e7724f253a6ad36d570b5869b75bb338cc538d81c2d09bd5e530ac17aa4297c7c7e647dc8184d84c333ad4695aa784de092e4964b82ab151fc1c4a6192a928fe5b9c7af52745485f0d6095a8d368adee55153e1b54f584d42d899f3 (by decide +kernel)) (s 139 (k 7 7 11 0x79a979b762b960743649f1c8b4de6d2ff3450d92b4d06a51f3b5154ac1d035873d66c95a50d5b6c2dabc722570b758b4d9578e961d0e070b61334d1e20180ed2aeecd19f364d0c174fd4e45a715c261ba5e234a81cd56b12d33af39da993b09ffa98ad49d45217a98114658d0738caad61e7759a8c523b34daa3a9a6b938678a1dd43d35a7a980a781a141cea68530eae8627b (by decide +kernel)) (s 43 (k 7 8 13 0x1adf4c9e867941ac5870b69f35505722d3b57a3e66db2acb6976b6ebb58ba969f0dea474695b2449244f926e87ac29e991d0e076b8c5ae5b538542bd8ba92b3afd2011407002eaea6c97895e018694d52024f75ee60a002aad3284f5a325a55d40d5316edc54e9466dd3a8a71b03c1ad355d3b24ab36faa7c77048ea1490f5a381a2973b88e8e2ba1b13ac9d400ef1980c4aa55a8c9628eb474b8072c3eacbba3493b2641b7cab55a21a5daf5c0e16aa7ab28eb8d1c5743057202870a875f674ea9e648eabc40d56f2b93d115a569975a2d881646a775aa36177619230e694c2b (by decide +kernel)) (k 7 7 10 0x52f4d76153f6ef0977ab719828cf4977f34a7438da3fdd18e5d9d5ad3acd163109a6c5e37a1653758205aacd973d51234a61cff6fd0a3b8594c26d038df2db66b4553642d2edc3379b9415fe6ece322aadd48ecca61cd2b (by decide +kernel))))))))) (s 97 (s 135 (s 83 (k 7 8 13 0x62912710eca35e14b11aac9a3f3f5c12361b59b06c17eb448a9e79b6e65b43b8116955dae0d4e6a4562334e4715acd56fb3506b37c17301d6890cd1f03737180d3cfead022734db059166368ef44ccd30bc01922c0b818cd166adb3ffd19307b6b989b0d35fac99b28b313d8ef555e9fe5d7eb166f3aac9d8edb5fd57d0b08767902f58a652970982aa22c09956c37ea1bee5d8b346f153c5b34f798ed71b23eb9a7532604c669920a40150c4b (by decide +kernel)) (s 71 (k 7 8 14 0x195d58b44b10712b6681ee18f4522f39a8c1438940a944437b34bab168a45e730ad15c11333848f18ac68e2b838dd162d22c2f34ea94d18b2b54e06a716394cd6070cce2b1c910ed0e2559f6d767351e2d23c094056896cb16990487322f2bfc8264d999a50b06b17632ac52e2d7b739468aab34c369508f52f56e5038c5e565942d5ac5d8c19d283188eaeac4c2945aec14694848e26bd9bc755718658bfb00b326ca00c6f07acd429c8fac4b (by decide +kernel)) (k 7 8 11 0x13f729b95207379abb668a4ca64b141ce0bf5bbcdda640c997de643026ca3c20c4592220c594d9478c41cf49a8d766ad867ab439b0daab51e0eeed799bcf49d8f53eb60709b5a47b3adb2bb739e2dea7bc3545c2c8f615f67c0ac33acc0de6ccccbb874db83779bb3acc33b1daf42f50cb7d864cd7ebd5a1482913589695967984112f486466db8f05539e73518df7397361847fde09ec2b32ec3055e986dea75981bcd99ad3 (by decide +kernel)))) (s 129 (k 7 8 13 0xaac5441784da0d5a6548eca2e5dd76396fb729c809ca72969ff351a99523b28984d76396235572b72027ab6349a8db1271da250311ac4b05ce8764e96ed4122738c5a2d82627671b40855d5559a9236a918bcad56012f77905aac01e789524051ae32e3174351a2902f10375a2dd608b99161cc2684d7626558a40e76992de7b5da8f046ed6b4dd4b8d4c5ed3a992f6b15a25ee6280415d0dc9d268be8d0e6ab01cb83c77a3bd72f49da86d803cc36a939988d82d6992811492765726594db059140c87a04c4953af8818eedd759b174351d2b952c92d34db8980b4d068ad027b586dfda042a6a4c749b962b429452c13066e44ba1dcee3255c55797c526e7dad561775498731da4aa30a060ad06097431dd8240854ea5bc644ad7615d4d8e6de2a74e5b578b556d7ee5833de643 (by decide +kernel)) (s 132 (k 7 8 14 0xad0ab9f8ed425876593a4b302859b8d920a0e66a357cc54262b7cbd1b249ce199746808a5a8c17d37cf1c8de1e41435a64694b84c27c8798ed8a213c86b52c495095f37190d1f4fde597195304a1d8b25bcd0e958b91aa04828863597345b632a6acfa64c26e560200cc152b9d7e549a8d46f9745b6059a8db00ceab51b4b9484e4b4db194a7aa93acd8cd7084cd7c615c8c1488b680d709cf1f27045c568b516292c09f65c16d4e1514b12e8b048142a8d16d09ac152848b6b16d72596d4e15149b7f65d9e12b8c81148b4d99d654874ade32a402d16a5509ac2b72767df1b4916755a3e36ab6268e051a05833d592dd693eebc1c78bc2f9e351e2b8a4d33785265260358980eb0afab (by decide +kernel)) (s 126 (k 7 8 13 0x3d70b28768ed72ee6ed71b72b2e6ab52b9570e4f54cb72cf31892ad690c99c2e111fc54e9c9d4d26073a9a4cf210f6b11b0ca1e5c46bd099d8dab45ba43491eb9fd27692ac984dca220e7d44a64d2ee7ed6510c99fed9cc13222bc26e5102202c06fb189e5ded01a4cdc62cc76d1741b9582d110dafc9d568b2152e18f057a22a2ed6913821c576941a95558cd70d535498b9a6478c49c7a22f1c0dd64e2a5420c5558ed0e3b0b9a6d2a3110f19d69b64e594a822281a530ac14839046a17f56222a2e14a8c4449c6e78f556941eb81daa235da911518939e385ac441099d70aac4e382265a2e14898b41a94e4e5354708adcc8715b33 (by decide +kernel)) (s 144 (k 7 8 13 0x7a84d22c1076506516890fb99a686050456bb44545a357b11452b338c8302b21f8f13f464d551b525d2d8da6acd3b4402b91ce66ba0d4aa161ab91b2354761c7d5f0daa4da5493c2f56aaa4c5a53550268bd4a4a4c1486e538549a48d32c4414b12f2b3513cd7b9c2a9372a44ad368f34291a2753958e47885438522fabb5e1afccd6a94bb9b8328d3afca1c8d8b0a6cb4bb8a6d2cc0a4e6a574fd5af73ed3b5c2b5e15c8cb2e7ed35e2aa43a0afd2ccfc709238ac852dad162c4cd297e28625b93 (by decide +kernel)) (k 7 8 11 0xb4da6d3b5c8ed324a0b9f8f515b35b59b7559354312d1612148ad998e588794b4e88759bae4b7c64b6484b4ca9268ac91ed6a991b15c26e992df19ac52469596d228afab66b75b204959d0e15c45e2b17d562a2aa38572625c2a5467abba66934e0ed58b2b39b6a9b549a8e87230a615a26a7797304c64b988d2194e33535a2d469071a9755aa4ef4a1af0839726bf5e38338ca93afa23cf0c103153a0610dc7dcc96afe19b7e8bbf09ad53f7857abb562920cd06d04ada0adab45a159557d2d42e1d2856d586adc7233c971a9982a5caaf93ea4deabf5abc58ccdc66ae141065ca2155d25ab0664a748376a07a98094f2d16a57d64b00e929a4c2bf1af3 (by decide +kernel))))))) (s 137 (s 92 (s 83 (k 7 6 9 0x5b769ea7782834457ea544231ef365b4df1166ebc346c90a91993e540fdd5344bcd33349195619a6f8f0d1ca7448dab (by decide +kernel)) (k 7 8 13 0x450c813b50e7593ada0b2044e6e586d0e425cbd4cd15689bd66b6881c42e0b7da797daf5a165659225581a1eb65a2c95aad84372f49da915177c97176c8f2b9cb37044b5da55959f389b21121c3e102acb242d9aa906adcb32c950e04c1d5532106c0332346e5ba80d6a41aa406ccdd400cd52d189713646853ccbc325ab0ad2bc408b3e964c8ed9c6d02e1c4afadcb11be9901b50745dafd2139a6997608d7afd6bf3da7d9c09b7d509bf28b798270077a24219352e26c855b666a64f12aeb3a4eafc78c1dd699c832e5b4ab19a5dc191db39483196ed099f566586d4a0e2edfeee94aa27cb0791a00991ed32856b59b0ee69208484d57c6b350f45ef37db6c661941e8b43242a46e5b5663 (by decide +kernel))) (s 62 (s 99 (k 7 7 11 0x2ab27876b61121fa505a9032919b6cabb5b67f4a039aa590c9fae41c73996a4d550a8906e918955cb5221bcd72d258cd6b9cb920cb12d1522392f43885fae703945a664b8530b920cbc9a4bf32d275133bcec663b52a0701640720bddbbc7231a25c9065a53 (by decide +kernel)) (s 75 (k 7 8 13 0x155e01f045264b1e3c64a579ccc69652909a7012a5a2f01a6734d5f8059aa9665b3db54dda4392bce6c344a974662ac4ad14056deaf948e6c069bb3fdae56a3c32fc292f7e5d23a54bd9bf2d69e586d5a0df237ab00819f678007fb7268d71972f16ac128452f46434cbe68b5542ef3a55c90af1b510c67bd4c779d8f951f02cdd7eb6a4ade99edcef8c978e8e18668b9c69a212576b00b98d167b52b4604c8b (by decide +kernel)) (s 85 (k 7 7 14 0x64f2498ccc3680d02586dc9a57c00ae538b74625a56c925064034e95248339cceb0ae331980bcc033365ae72e48018aa5a312d6986792c1691904e0aa66a05b02663b40f61147a0338c856bcfd2a52007c962f6b580171e6a4eb267190ad064a0c555212ceb46e5c64481807e516465cf542a266834dba972f4763 (by decide +kernel)) (k 7 8 14 0x3560fc68bb1ee495f4d0215132643cdd2044dba2ce54e0b2580946489695964d6b94178e80095bb38a7e99c82d8da7236c49371a65eb48650494159e601f253d58b00b99bd7b6478e394a579180cd6d84a13ca91819d68f06834952b34c5734a735e29397894a400efaab44aead36a512859856c964c3355b44dcb568734ad4f371e2569355a65d8d87aa9923fd8e9254420e707b25ef73f4982e2d0e153425a7a92af4812081822c12ef3a34ade986d0e6ae9394b3048543b9e672d2bbc9f7ceeab5cb32c8b (by decide +kernel))))) (s 72 (s 75 (k 7 6 11 0x119c5ae3008b0d2ced38f4689d20f5237a91900c870934b97b4ecd92044ac4d4e3663d32cd24c8299e646a59582509e5d48969a5f9a052719f3142f14f21a29196c3 (by decide +kernel)) (s 140 (k 7 6 10 0x116a2de9b341a7aa73bcdef3e5a4a53553afab8dafdc8954798d0d9e35b40097ca94d54eb62cb6c510988091e321f8349ccab (by decide +kernel)) (s 36 (k 7 7 12 0xe541d98a0cc520a6634dd704500e1135067ce66ccd22c11adf95941d168b5689469de114943bb04c5ea43a02193d481399d65490703e7a3c503babf38ca50a9064a94e1f678457d5e24f3690ea068502b2aee90e90788d0f007234dab4ce2505ec90212d06a533335acce639703 (by decide +kernel)) (k 7 8 14 0x5e729468734db05c8d125aee5fcfd60af295ed6f3a489651966b59b813adba1926ccf2c97e605e26032768fcd93d46cf878afc4621530f2fc42531c6c961c33db4c4202d4b3ca668a06235811253ec9d6cb78213f6c92999568304a13c98fd9e1a3d9a75fdc8b511120e2b14b86a2ad38edb1b48311a43282b91e06e46fad33d29c6d819dc8f03a04be4c0ea66695e4dea1e6410866ea018197bb749d8d5682642910c1e1214b49aa99795aabcd0e29389b234456c99075ed767b (by decide +kernel))))) (s 102 (k 7 8 13 0x5abb1f69534c87355ea7bd0b49a320cb1c96d7606d763d7058ac8e522eaccb72dd2f7da990f3151a0b7d1d41c82c57799472e4e8c1a646909e98e508cb2b62d69c24cba3452e9c7608d862ada261c2a705aac0e5eaccbb1a0d0284890d359b80d40b59b14830a81ead843d2407c9c38572335350ade6ef2c6eaa451f706472f46959a5086b1538c4aa97b96ecc32c78f10f1ab9a440aecd2b426335894a0fe37466a075271dcd2ce0e475ccd2f4449c3da479298b7e7caecca51aecc09cf268f3b1ea58846e5113968b1c8b299966344b142469cac5911968932766060448588d357e6644df924c6666370096959f3 (by decide +kernel)) (s 112 (k 7 8 13 0x4595c5f341ba4323034d32443402c33c112da35911568a235a2a5910136504a938c0949c93c580a4cb66b95073031e016092cc0f2c53c14be66094245e69d240c1284318d33552c49570d46ed1842645d27281bca6c40c537c2af069acd31a1118dc7a395700be78f3448d344aa91c72aa442635f65b9235c01314b71c293be603f5325a725c6a8330266b45bbaf0eade6bb328838d49f24b8e3558949d5956c34a9885bda8d18878e3d1ac4545ccd483b08bab31af3 (by decide +kernel)) (s 122 (s 47 (k 7 7 10 0x19716a519c82730dba4f522652cda93b3dba52a86e84e68463553843226acb6a920fd4a568b0c085da8d1177cfb2c9aa614e0dba83838cac66d51080971b0fd4c88bada04e001160d8b (by decide +kernel)) (k 7 8 13 0x194a9b56a9ced549a2486d2559ef7bd24cad6a9292a5ca9eaa73219ad4e257ea858a903e6822cc9ba66844692a68471f4ce916895bcd966885b5a8df582b1ad149df34db64469834e41a6c396d10f576ac68dab64a170264d5345a15b8c5206445d0d166870c3f532a2d4953caef31502098362d1295b54b4c3141c06827eb4268dd7c9b884166eb499c6c389bcabc81832384f310989c783ada0015e096e92a6920709420268817b10e8ed300bc5276aa43ad1c02dc2b7b9aa97327a91a356632196d2a2711527bde548730c9dad322a292f9f670017070c5e5669b (by decide +kernel))) (k 7 7 11 0x551a4cd554e7a91a6dcd568afbaabb28869b8c15497ded69929069997409b534fd52939a0cd7c5122c55120dd234fd4ca8af9916cb6b53843b0643ce137cf53227dd64e92933549db6f15e4855717cccb7234480995344ba4a89c64d9d4990c769a6c6cc84a936b8a7b3758dc61e2d72da22c6b (by decide +kernel)))))))) (s 147 (s 102 (s 79 (k 7 7 12 0x52b9296472351019a81c96917a309b2345048826633572ee00fd9c1a3b4bb7a184c96ac1c8cab46ebd2b801f65f983466b69c2cd5af767233af920b31c9c8d71c2e12960d22f466a547370fa0d5c8e2bac9ed424570c1a3d9a236844dc2dabc12381f668eeb5d98ac8d185a3024688a6ab0336fdfa3c1d674d5d9d70178efccd509a8c4b (by decide +kernel)) (k 7 8 13 0x2ad7d5b63118ec6a8d3dab4e8317ab43535dcc645ee506d7382ca9f2bb3f6bb7d5a1ce874af411ac0c72a6d84936a93a1b169b796a3fcf96e8cc64588d7a02871cb36ec50950f9756877a1bb0c7058d60a0ae5ea5d8e7c166b942aecc46c16b4d56c02ef8aff7766fc04a9780cb6b3096c78f09763b5d90764897159ce87d368f9c7cd6dfa496ccce3b3e566096890fce468900d15ccc6f5de6469749b4a25c64f368c46e548d46f56b4eb2cde16b812e33ab48b6571e8d46e13b246634caa8f73188d33a90498b255531a3204b8ace789c64157141ce8685d2b93aa402aad7ad150e491d40cd49d282e4e4680eae41568c2b930598c3ab256a91c56096175e1684d61d5b801d65cbf538666098a0e4902e739198ccb (by decide +kernel))) (s 72 (s 130 (k 7 7 14 0x11a292ec74a78ed0e6de61ab04c11761e1d0931dbec2ce0df8c590c54c4733bc2cd0bb1a6e96b892c55b881c4574588d955a10f06976f534dbb0962839d0c6b75a3952225c51d5ef776ef2cb66342f5255ab9515a8d12f16b9653a86332c141749fadca1969b60b30c343b9d67650e96c118de694ea6ff1480986b9ffba912a8c0b47a980234eb9276b5c3a9d683958a3a4a00d2b (by decide +kernel)) (s 124 (k 7 7 10 0x84aa5c796592284d70d8e3b1a9ce18d389a08b32e0a628344e38f56c12738635d6d13cbba79938ccda6e122629e8e07835bbe2a510a24e7d93282c1ae6a580ddefcba0b95ccc6a1269059a46ad2434e683 (by decide +kernel)) (k 7 8 13 0x1f3d903dd06b3ca10d1514b64a8f22e3f34cc2486a430cb54bc9c701278aa5c0ce030660f646bc5a235a60931db4c4268d4b91aea24df9b2de5a668441956eb5324a55d09a0d49d6f65388389aa58d78dd18e8b334406e0c0b46fcceb0cb82e728d7e5a2c94b9a0d5299760d3ba60953cab8c125cc168b01a530488d1a3c8d1a6cf6a13b2fcd2b75b2e9732a70b84ec4bca835c3d180d44c9796792a0178b44542e699acec25f990dd9c31262350b97768b41c0ec6d10a4b8fcd18147aa5f9c968dd774d15714b14971f9d334628fde95c944e14bc1d8d16013f216dd33608da2e49531a01a1354b2d23a527364ed00573820553d3200170b4d9f0c4b (by decide +kernel)))) (s 92 (s 83 (k 7 6 10 0x8cc532d2acf2edc54aa28a9c2a90a843652a25643b15a2902dcf284e4ed6b96f21843bbdbad724157ad0c4b55a3d13bc42f06ef08663 (by decide +kernel)) (s 79 (k 7 7 11 0xe915da6a4a92a74d5e40c69092ae9972ed4ab991d6df2ece5605b311ddb6f9235d144a07d3538345e173eca07e2714869a38ce921277e8ed2bce464ce33a2456d3a52eb6c0e06e86034d544979d33c586b97f7fa504832f56d5655326a5aad91a279fa555078c0d1b5665b (by decide +kernel)) (k 7 8 13 0x132e47be369e5c8f5bed722a7ab439917aa1c4da94f99e2dcbd29ab6407342ed7a6e9228abfa4dbe3c4e6e590f53ea25c55e62940732b7cfeda26aa1cd299976b442daec3274a7086e588d42320e705aa68833030c990d3902a34a215128a36c43f52a51481cc0fd688698e6edb61991000f65aa50086d365b0247338db44655912218d3258024bce99fa4dbf246ddde679939799191d957885b93a1a2bb196953bbeb328b2da859e5d8cb7c3b1eb55de2179ccf2fc5555f1bd684ec4a76aec13ffed76f4525eadd5ae5b3338edb0f367321faa16f7f53cddac161cd3245347bd94f36ab35c690599663 (by decide +kernel)))) (s 112 (k 7 8 12 0x8a880fa81420deea445953cd37e69374297e9f3c4d50e0b824cb288d35e00e0998ed3c314d9e345409365a3f1487d4a4c96f9d1126f91e00d1ac0663067e92eecbcc99ae35e78e26a8714ae3c605e92e624d95c237cd95c0d7a32ad568a509c069f2b538d16665931a45825c0d32e609420d704a108b44d71c7a3ecb73afece8f36f9371c6038adf205cc751a730f3665ddad26897188d2a253d416d1168be799c31cc1173f14a44400b12703 (by decide +kernel)) (s 122 (s 62 (k 7 7 12 0xc5b1b0c0706c3298b4da5442e66e94222f1508a905a2641834ed30a855baf9e440cd6efeeb9cc4b449d64364b260b256e68a551344b02d14009573a5a0246959cd0629751ac9a191024312ccba4115050c8a070b944494deb (by decide +kernel)) (s 47 (k 7 7 12 0x2d2a5ed4c92a0af9a2528c6916864c58ed7bd2897ba428dc6d4aa26694271de4cba1ba529080fb56291da994163bb65521a5398e528811356ca84957cd9612434ac1a944485f4d7ae87d4e14886f649842e5743d6cba73095f4d3cd471de946ba38526b421ef37491e94f9a2d0f5cf3 (by decide +kernel)) (k 7 8 15 0x690531ad0394b609cba5a84f49c6285b21c4032de0ed58b6928c57745adcd3904f4c3b5550262dd285ccd92dc02064695e2c160b446200d3d7437cb1257554e5171b54861ebcac15093873549d6d00348af5682d34903d49d7b37009773dd5a064e13d4ec6ef33190f5568ca94e1538c509dae8b45b04c922c6bbcb1eb5ef343da4a2160b203bea44928a3857272665eed0efab56989f449cbb5a84a44e6d64364c8f1135c48d115a264270eba54a74a43409695c33 (by decide +kernel)))) (k 7 7 13 0x6a957324c89ecbb515d169b569091e11151cbd4ed643e4c86e45febb4a4fb320eb1af17d58608af11a90759a89695a2533ccc887894df227d2a533a7caf3d7048cc6f913d5549964c6f99094f526912cb263464253c1d8e6df23cd5b5c3adbb0a98d16597ae5528552332d929d42896aa3c31b93554ae64aa95aabd66ce14800de12108a304a118635db3 (by decide +kernel))))))) (s 57 (s 132 (s 131 (k 7 7 11 0x74da24479e799a141e60d1a2cd3623528411b61151604d9387e4e8f1a5619a4df932596fe8148a8b4432058cdf2fc73347814c1953fcb2706994e1105068e319b35e5c574996ea7a9a0ce9240c9d29f347d7c3 (by decide +kernel)) (k 7 8 14 0x3ce5ec4c5b7cc0994a02e36f0d47434f240c9d0dfae36d11006797ded0607769b8059b0d06e43b1fe4c9f9320b2cf6792e613dae868b0879ef99144400b253a2e6c4f52943a99b498599a95e794a675359af0066a3ee7c37b2a74ae972b176ba5ca06604d46ed58f5dbec2672b718edcadab1838af14a841cff5caf176bf52a8aa5b0454ec6a4f46191af1f405fd46949a28d1d609f1443494d4ed982e4a81dd828d289e9aa68b410de7638cc55df7084354e8b1aa740d78a05e8bdad860a950b46b61ac443f485068ab7495068842d50e209f4d7615068ab52609bdadc71b654b060a34a29af142855c5759761d62a27109494a620a60a414b85a4212c58d675b33 (by decide +kernel))) (s 112 (k 7 8 12 0x1591af4bd445e26b234d178330b845d53a501ad5a27b992c533371c8d7ce578df26a14db234cafb9817a966e4ad5e3d4a2e0e0040cfb9af3d5c4a92ebfa7c6d9ee6a3d492a92078ec6793e7515f00d6a8e0abca2b666c34782918d70a549e1f90a693c352526a34098332da54449168a2d22ef996dd491635da9171c2995683682542a533311a5469b63759a9e6be92b72e96b13652b82b19ad8202dae064b822ba908dae58e18a8f068441442769aac6aa4a4db29566471c57a3 (by decide +kernel)) (s 102 (k 7 8 10 0x217548b857262d06bb304bad6ad46a8ee78b6894bd4e5b0dd686d7e714ccccb36ec551dca46a1d06ea687a38561b17596392d8ad191635aad7591e85551ba36602897434da3ce1ac9ce795196674ae4d025b16b4d0b2ee9d634d471532f06e0d852a72342f529b646bb54834cb6a90a90382ec7ab6232a3ba129d1ad3bee9c2d3e456c3d55db63fcb860a3ee623604539e2b63d1bed64a081bad05419d70972de508ad99827c998e791be5359ad9ca8c0b14917e7e9c7a312d2b (by decide +kernel)) (s 92 (k 7 8 14 0x22c1d4ad38196973e1bc354da769c391aa5c939af86e1c9457b9c2950965cff3f906773c4897c319a5df13c3c4b57235e7f9e3eaa77b52105bed72da91b57c9f629c56a99e66bd49d4042673787f98ad99a0d46aaf851ba4a8849545cd25472ed76b6ac5633014b39b038654ccd16415226a51514b2ac4ba7c193e18968abc25918ac8ea21c3ee605c2a25d9b2d41abe14b6ba2c327df53b5a65cb21b2d90a44a8342d16b933154ab658ad55484b4af470a9444992532c119212528e89fa991f78cc52561932a1b33651e15732649f12b5da54d44372d154b72a421a17a8d0f895ed6c3 (by decide +kernel)) (s 122 (s 135 (k 7 7 11 0x26d2a01036d062d368136b6565dae46c1635ee548abccd558b4ca6549c17634693c3d4ab316a73222a157d92a6a7115d2990582590d95842d85195e0cadae08a2ba5a04425a16b36930cd02fc22a9e2804ca1568bb7b32c457f9fa12d2b (by decide +kernel)) (k 7 8 14 0x4fe786d3c4b13ea6bcf4419c35e609a64b7165250819a67c6d8b211f874c4a3276a95358160a3484c138d129cf3ff2e019c344e0d79f73a5a8495b58b1434d1690fd2896e20e86b90854d51817e34418bdfb9c2d73fab900b91b562a34a53e493b5a25e60a342084548a4cd1212f39238c1254427c9f0eae9de601d78c0b448f0452e8b4503c5423ad06ccc9704d6a60bbe6894580666b688594971c57ea7c3aee9daf64a86b14a11b9459cd2ae1a0f57d50a892b6b3c8b2c7d92a6e3334ce8de1a528fc70984f53ee6c3 (by decide +kernel))) (k 7 6 11 0x2aaad7ee29be27106c97239c0a4655b2dee2374d93230675b5035e8b33c51e62a731a1168d1d1d4c38aeb6da5066b7a98694d56eaa5e35a375ee6eb2381c2da57201789327d68c4b (by decide +kernel))))))) (s 157 (s 92 (s 83 (k 7 6 11 0x49ba00bf204c00097e58007675cc95a9cf38ee9311a54de671d0e61934d43d49535691604e8b65a8243aa96195e7ab669a17791afc37c01208182bc3e78c8c3282468d2b (by decide +kernel)) (k 7 8 13 0x8db9df26896394223fb2a710b29ef32b85a991e70b688385422e36f3372e973bfa401f712d26fe589895e419aaaf100130266e5be4b9208ffaaa30e60d5e4d10ab2459f3caccb5572173462018093470d1268ce6a305039049a206e851b96992e0650516794a190d30db1523cad268004e8c4ba1f0dd1c3586823dc6766c0f4fc3586cd61a3266e5fa4d74625a56ca34024dbe90262343834e8b3cbf19409871d894cd69e60a16d1a6aa141e6659ad64ef30a36640f342e12a4bc91c749a8001730cc82533e8a4b02d66a91876b340208dce7a3c68f7678326adeb0497007a400978a281734d5c4d0279f26ff0e33b30e68c323461a5663 (by decide +kernel))) (s 102 (k 7 8 13 0x70d85d186d3a5ae2a9586d64c0e864b0036bd15eb4c36c04ac8f6a349a93786eb83b98ab90f8c3356097e8f86b5429168d89ba5323464c5dad0219117a98004327ad54077232c3353bcd6066a04f4695a8dcb0565d4b16f5f0d90aba4d93228685ea58fd4c50d3857bd8a4665e56ab0141f38eeb4d2e33e7974b82822008b0e95e8c4bbca9306a57a914f012c69dadad0f5265ea4e92b919668fc364197c344b425703b1ba40f93d8d03ff383cb01e30a0588d22ba6d59a4f8e0699b50ab3aa4e29066b5c8f95180d87e9700af38625e248996b71c6091016cb5b8c33491466936dc0488ab55223aa4bd00d47838cd2419b0226af4663 (by decide +kernel)) (s 112 (k 7 8 12 0x12a91a286ae92a187e91502df302ce4b014660d5b995b0fc629e029aa62b4f8e305e6110d32f61be5f3958168a841a0cd79f7351aa019334fba937c9f77cb8e2be4971423e4bc92cc6039cd9eca04b806fab03b27a92a80a3d5a0992c125c7ac323402cc624c12a54b559fba932d527571eb3319af0a4fb503325a7cae71cb284d526471c5733696912640b52d0819be38cab9565a1a5577a5a44f5a2d4a3e66ac0d3b5432202e07a3 (by decide +kernel)) (s 122 (s 62 (k 7 6 10 0x12d4c91201639424a31c365449e73c19ad5a2552d7a4a72f56d8df2946361dad2e8127ad33071c81312e66c9124ae87d350b5449eb22cd4d6c87ae1b240ba4d13d30f2b (by decide +kernel)) (k 7 8 12 0xa7824d02da812fc80e38689339e0f576ad6d8df26374a2db9df525779e7384a11918f5bbc62c6849b61ead74ead4e6f5a64cb99d24bb317b595a66769b6e042d04e8f69a646806096a6083557262747cb0302e96b160d3085a9129c74325be3ab16d56af4c56af4c59cf060a648494e9b1be738658c6c3ddaa7c40301258c1126812f16c2162d7acc7431c8e5399e5eac3179586d951ae14c3d685aa249b4c695ea891832c8bca62902e0d4097e38bcf7339e0ee7bd4de5cf7a9bcce78a846560936c345d4c9b1f49dacf3ccf150be553e8124ae860e8600a94ed698b1d2d6232f2b353afbf0d628a9f254681ad16a1645ab3 (by decide +kernel))) (k 7 8 13 0xcaf4c0c5f52c94bc68ab3ae54a6a3d4ba5299d58f5294a5a4404f2b7c8d39d52bcd52a0f9a38625e3c240d328f194692b72cb265d1a72069c663accab9cf2544271434d321b44a8bbe7cb17d120cf2a1d845e7de68e445ce15cba9bc618d64aa0b383a5a4c5405e2628c7965c91baa00501a9df261c69358f1a02632e7898a30e4ed4db81565322598ae7a3ac86dbe67cf868904a06e91a05dba57a912316369adc2a21723e1ab3 (by decide +kernel)))))) (s 167 (s 47 (s 141 (k 7 7 11 0x11b74b8656986d3eeb4ea32d14af26e6495a0d4a4e52b23d86d3239a549586d324a42d4ac99d137482df2e7689324a1dd92df013e18b99aa443d668bd58e4c8d6b9097469590266e59e5e908b2c484b4ed529059ed5668d52c8795daa7159099a06549ab20b7cf5256d9ebc819763 (by decide +kernel)) (k 7 8 12 0xf6e162e0070c321473d4d1600e948677d532b183312c526b4870c52135185cd4624f92e413c135a24f87d9e00749a8cef3d5859739ac768924d5181d2693705475344825f0da6f254607f480467f901aa83c2cb9c9629c1c0b809c2927e9f4f0c19d2d0d510335e1d59f26b149718bf266818a311a42c603f526ea9626292e28c49f730ce5e1c654e397790da1ccac7241cb82ee7b97fabd397a4e12c48440d5d84189ad309b9c1def56b0af2db6dca98baa0674e5a9cd413acc593425a57a3 (by decide +kernel))) (s 37 (k 7 8 13 0xf48d20d7228d90ec468eba5b046483438e44352689d21925399a3c1a027d98a1ae99a2be6798a4188d2035b2d4057ea419e28f06915822444e8c4ba5619494fd69f1cb6a07c35662964f0d99c35980b8064d673c1eaed6aef0936e9dace7236d69958dc8096ce46c55250b878159b0c13f9502c12eb279026c344e9009a3caeb3bdf5759b1f531475a3e501aba3666a3769cb92b4c4b21a974b5485782c3445693607e941bb46515a4d81ead8da527acd36a9d9395b26c60cdf691e7253b2599866f99583a36b0268cc369f72da841ced689c1e9b61344ed53995e93f5b979adce7eb68999659e616798658224600cd04372c36a2966d14c9b2d40bc9a1576a549a6f3daf0b (by decide +kernel)) (s 17 (k 7 8 12 0x41a04f480718344b92d2d4099ad32d87aa045a1910d33340da9cf2bd55a19256290b075a0d4a324a6fb5c8f89404fd48b2b8ec96490d99c8dee60dd2e9819d6a9f009b0d4bb66fb532e5e2569aed32cb6bb12f4ccd1cbe5d0016999457aab4d55a09381f0d51ac34ccd08b46835cb6849ccd1e00c09a333ce04210f62bc468eb14b0c094e66a0d51ac0986d7c8d456936068cd9225dcf3f86e0cd59243667237030d4bd51afead325a165cb8add2e46db749ad5a6e50374ef1c946ad34a68373847b28f86b5cb027c356749a4d13a4b96236039e7c0261b40f4b83b9a8da581d4e472cf8c385ae79f1999960a3782bd7c3449988583dc66196b4c13551dcdf301c097c953e07a33341a04de06d53a3832272f4695853 (by decide +kernel)) (s 102 (k 7 6 8 0x156da9f31c8d396ab6058e0f0489301cb9779ee30b1e93357a5e408ecd8f11af482c46bd10b5a608a8d3b9e201c33385a343e30ff6ea6d9f4d68042dbfdcb690ec08e5e8d2b (by decide +kernel)) (k 7 8 12 0x1a480d58f5b03475a8d62197cd83494ed6ad2084bc46af804c1718734b1214130f53aa54f48434ccd34995fae51171fd48999c8dee60d13acd4810eb79b0ed9a9683748a9ee3e48986f922d1dad9a150880715d2de5d045e280c951759af35268b5c969a41cc109381a30374116c912733c5be00c09a3354c1d92c22bacb9c6b9ed2a515f3acd120ec6c1396f06b019ad82f3f86e0f101a199b4d666061a9749d4ea8132ad92c19915d25465253b1a6c8212ec6c11f207c35669b5cac6817ac9d01379ed6a3688e4797a424a6f345ae55cf49bedfa7a6d8e59f7050112f1ebe5d15cd2bb52c90f52ec9a40c46a906988d524d3ab82f0b (by decide +kernel)))))) (s 47 (s 177 (s 92 (k 7 7 13 0x852a12750e44f0663b7b98e50a6bbca8552ae4b03d268959f4993592f528c06d562a125125f0c7284946537de681a4ab51833b4ab92cb992e5f2b67bcdaa4241cd312bc6a344982064944cd871b52a1608ca952ba2689324a8490dcbf532920e2518dab (by decide +kernel)) (k 7 8 13 0x56d602433a3340c6163fc8332b75b23a9462b54096eb79e1837752e5e786a375e13580d2a122e0254725d2f1fc3d5130f86c96289679bc8d720b99664e058adbca8c19c304c55130d5980f86892924cb3d35ea981292d568928e9489d262858c56a84ad544fa592fb8f5de449210b02d5694062b54093a4a89a9215907c62625b2e5773f2cd2e94aa2639554adcb75a6311b42c6d5be60f3167151a31187ac14f8610b151a1f0c196f93e184ad8614d97cf1c817c01224c524a05a3c389a07893518a4120cfb9f0d02e135a4d906953d83143d53045d25d5cb30436aff3738545967ba4986ac5689c133ecf051b0d4b (by decide +kernel))) (s 187 (s 141 (k 7 8 11 0x6515198641519ad34a257aa13a482d34a2511ed56c034b9304b252b46316194610c152f01a5497b93ea0c90c99b976a3942eac72ec4262c7234d95098a8b05184aa14b21e57ebeae58a8d0f68062fa8850df3d495d290ea32ec6f9451200c15aad5c66414c736921a1257a6683432f0b6cc01e45701a34d79e48cf124c82f8313c39c8b379da992575345c1c359a9663 (by decide +kernel)) (s 143 (k 7 7 11 0x20d4af220d06624dc8f711ac5910e40905aad721961991add4fa74ada6b2e9f59a9e8c21b97a3638e92024f54ca4988d7a1026773d200cec78813809a8cf1e20574f7685776e97e8c328cc212663 (by decide +kernel)) (k 7 8 14 0xd2a51a6b4c71344bf2d4698c180d552ac14605306791a420c90dc62a55e5faf845b85405f2741f03243f2fb9b1359bc7738640b6c81f6bb14a28162cd1b5e8b00bd1be5f87d582e01702cfb9867cf6b5ef02313a612a9eca14d19e5aa81cd214d198359b5da296bf31b73b8e56d2200e4d67c3b9e824328c0266be12bd662a740931c7371e8d135b3eb1017e573b35f28e66ae9b005eb3126a34514e016e6a092ac138147ea7dfcbb5da2ddd151f9473d1d2f8d5516307eb97d8ddaa3e1eedea02fb9a292a8c1e6d2ae1ea98b1e5893067aa25e94120d2f48414c73228806089119817c949a2c0a7c3519f9739d6faa6049f0e4b (by decide +kernel)))) (s 112 (k 7 7 12 0x146d26cf70da4fb9d08934ab266c3a482042431d9fdd6f70484ce6bd54da4dcc70357824b1b56fb49bbad002431c968a2b4062a8c5655a3acc02aee6c4dd68004e9c0090c6f1d78a4f59a4df48052608138268bdc6ce8dd4499570ae49b4c6cb7d8e0892bd389206a3 (by decide +kernel)) (s 92 (k 7 7 11 0x3534bd210176b276add700e40f51aa66b92b3e93196f851b0cd345d4fa3498c472cf2f4636ae29f2bae062767d624d79b449e146d941224b01acd421376becfa4c6a9ad569371292d1769ca65b2669ab51f0ed4c8c1e5e90a54cb22e54c9550b82c55f8bc21de7f2c11746a3fcb065d19334acab (by decide +kernel)) (k 7 8 13 0xa4986169b3c4c9ae544a4b554a40126570e461acd46c91216f67d9ac72aa5cc09a6f71c7794a70d5579835192e9e6bb8c4f922453b10c09497ca242decfb35de64bc5a2c08d261248f828c528240a46b258a71b1356603b3eb12d5e9280bb3ef0ecba9537890d2278900b9cf54d70d46aa00494bc912c113e68c7e5fe499c392cd69ac9629627399a1228fb9d9f4538059e2bd213130582221bd1285c298023d65b5cf8202256a3d1d0d359ab3dc93ad31a2bc3a4d9513334d2746a57c3054bdf9a10a953d6a361e3748a11b4b437a48f54c5851c334a9dcac0e4cac18e298e5294e6972d926395b1956d5853 (by decide +kernel)))))) (s 37 (s 187 (s 102 (k 7 7 11 0x5ad0532d46a86619e7cc72596232dcb3513c1599b93b7a5665ae8de98e5098b2b5a76961a19923415cb526aba009f2e86640c55c54d51da81e2cf40974364c250b49f2c0ea32d92c148f9d025f2e881d0ec68f1c12024b75ad5ba4690999f25151baf0c00ce1709d8d5e8c1ba5570542526197034d8663 (by decide +kernel)) (s 92 (k 7 7 12 0x59be18eeb7c486ad55f8bcc18e4a9275e016b3406d51ab89be24017e9120130c1a974a9932f3e321ebc4d1605e3224b4c966472abcf060391a036a8d59aa4d02ea864cc6d53a6bd349e4dd404b3d5a063470ac351def676b54b3602492f16d1fd5cbcab3ed56323518c19f0d9299018122b240a47034cda539cd107ca81f9a4de56a7ae8a4689196bccab (by decide +kernel)) (k 7 8 13 0x29715c6bc41b41cbd6c6a4f11a3ac1381f2c34a7aa7ccaa004ec6d10d165cb64b8d268246b2198d11ae79be7cb4483e591ae3f21ac56893cf49a05e2b8d1c8e46b275bb5769ee09090c98ae6d3238e475497035140040259de529e4ef262068cc6b0d47eb5cb56c79493596daff46c0c60cf86acc36e91c8c6273be0e944f475459b337540246af54c68c863b755385dd62d460ccad86a3dcd14459b33c5ab054e0c71a3a1e2414ce045180d500c2ed8d106ef08f895143526c39574e91686087c3598d5491a2085a3a18edf3c0b865693407241805b8c1c8d8ac4f0f030d5986dd23948d31f0d66355af54f1cd1d0c13aae18be8d1667aa61ab218240b2ba531e5e494a24c580cc1c8da3c2d8fd5cbca59aa41a18d876cd4b (by decide +kernel)))) (s 92 (k 7 7 13 0x3730972df6a521285959679841cbd26a3446a15132da841ce0b51a4fface73dda47a89dad5673288e59974ae4cc1db135a98709251dab33526ead4c382537566702e09743fcc9177c4a8929ae1e26d7a848a39aada2492c0ba1aa24987e95532d8ad726ac6acf264ea4342666632da2b48e54da6eacc60a5f0d60ccf1da90a26af6b (by decide +kernel)) (s 102 (k 7 7 12 0x12ba981dcc733505fb90ac4e484bbcd9f66ba489650339512ca92f12550292e70025a8f872af78a98557bd550b12e872b958e509e9817aa61dbaac031437a3572a0a650461d9de4131c0a1e295109e9b337da1cd2529f0cb15a1d281c73591a774cc6c3 (by decide +kernel)) (k 7 8 13 0x91a5523759832924068eb04b04a6882a9f8625a663925ebc331a6666a0a2d52c199dc1ae966bb92523e56645693549a930558ad6a66308ad56c8ee09207caa32929d2546503315a0c5025f0d59eae90c6a4c3374409ab21a4d52250c02c129c4ba18240b2b2ee8d29654cb74149b0c12d4cc8db01122598a1c4d66ed44375caf5300e8c30ed98ed13fb9f90628e1de40b048f4199ca91f86d0dab69bdce114c3566a5caa315b1f12b3715c7b982da62321a71598d70a4e49e2514c7c37c2935e7c9e5eadc025c72b306b91a3cc06af331ccd1a52603c4c4d70a149eaa881baa9c18d4eb2598c49a33 (by decide +kernel))))) (s 92 (k 7 7 11 0x429529f16d712a6badb3c92cbbde7100a39da2492eb6a94d7c3bcf0d6270a8bd58ed126a3b1ac44a254d73b7682492c0bd57da1c7282ff20400c639dafe14a875b54bc256cce7335c7284e0fcda663509341a78e1768c10126b3669b8a14b61eaed5a98cf2841ce14c2537c973abd205234adab (by decide +kernel)) (k 7 8 12 0xcdaaa3455faa56b315ac4d563a8d2988d2a0d1d7e92cf0e40ad4599be5863598fd3c04bb1a67d27e646c5391b1ccd304a3a1f0d8552333218240b2bb5624a1a225e949b0e966b8e39b512d4f3405bab8239160f69834a36663944d0c89ab3ca973a449140cd26361db352ef37902e1489abc5c0133365b4514846188d8da628b44ca8917315ac3b1b04ccc6bfca89592e463b64f60cc8ac06089292a4d54c62a932ac56b53318456cac328151a53fcb802602481d26494097c35670340979ea24f9515798254f348c968b3301da540264b1266349a0386f8127a80ef9f2891c01296096e03e0d376c5e6a4d66b2b8df244ac61c8d15bc37cf96e007158e64bd40b81a33 (by decide +kernel)))))))))))) (s 133 (s 137 (s 120 (s 91 (k 7 7 11 0xf9151a4ee7346869ba5686af9b73151a35a21a825f371e2606260273c4c1069f0c568a8f306737010e1a1125a8534c9c2b31ac463366839534984ae019cad9ace992712acc87f939a55de608e3c02ce46b34e6957beec40982193718cdc2190e693339a2cf07c932f546ad4b (by decide +kernel)) (k 7 8 14 0x35b2dc2a48c42244a0f999211e245827da7489695724c4c968f039ee756d9ad3b3b5360f0cb9190ed62912a91f04666b16a44bb4ceab10f3d5623661cc3287ccd1115a2786c4cd78385ee592211a37cdd98262a441e495a0f304c8366837290b32f19a0d651e411b1544b72fd4e9b592d1e4106d5aca6ed6f340895f2481774e9ad3626b91291a24b4ef295c0d1e1b049cb32c6b048d7655ada1ac941904919a89e1235233663b598b7b95ad026d7abb474f5768398f34612c495239c88ceb9c866433341aaaa4d404ce81cdad0bae7e97ca7387e9be38ec3a57c8fd321192d0b3593acd02f334e361942dc62592e291273866ce8b (by decide +kernel))) (s 99 (k 7 8 15 0x2069ad42de6dab5355ba4e8bc4c919066cd310b3e099c95ad12ee76c347bf87dae5058b345455a6fb5ca0beaf19d2d6213f725462ea1e60bd485aad926a6f361a262de0b4a65b58f1e7a64216593ca17b58e64b8e479bcd42f49a664637557ad0b1294e0b0e78fdbbd25399209495a8911eee76797a92e2b220b420e76b241db0582915170a9487acf99970bab890ca234592125e685e4dc9ab4d329c72f768739c9904a198f3c9b0df72ecb6073d4a70c9cb82c876b5530245ae930e6a98121e68cfda9c25a885a4c59a6d722db44726a7b96a21693eaf7207a20cd208d541b80c8763 (by decide +kernel)) (s 85 (k 7 8 13 0x22bf14af25dc525c16739421e4122d3ae7269da5a16625b8c922782c1f5b60809824d9b97b40cd79fa508a5e4299cf0d4a99be5785cfb3e94278fd2842e7abb425c306659123db00b9de76aebc67952dc644cf6df784f940c52e3822c0c92fcf69c6d43e723cce876f9726031168b302789804ddcf82c54b82c7025af302c76dd2ed14917d91af52940248cd9aab37c5dacebac9100977a0d6661b76b1e62b2155c0b199c16f374837f27c3b5ab08b42cc55c4806763018ad96e0c25a94b44cf920c65f20592c99aa8b056e02666ce723cdcb61b244c1630d92748772663ceebc57065c86991c13392dad86e1189994701936213344e160f5cb066cb6fbe2cc4b27ead31724e13dcc975b5c5868e033b5a1de013361be78102e346c364ae239ce7062cec623 (by decide +kernel)) (s 92 (k 7 8 13 0x556dab4fe6a5008e59e508a804dad1692568e56cd16b56f99175fa44f9251f79920d38cc8c8f773b5cdad0211ed2f45a3d6b34d11e749a668809ed68b2482551a40da2ff9b9764d06a25cbbcad74a68b04250dd16892d344c91cb4ad54d2e50345b458131665b4f3210baca506bb0d6a81c202463cd727b469c882cf3636892840d31cc0e4987391b64cb64096b9d3e9362ee06a2d0e71b5e909699a439a4e46ed50d1389604cd305c8db21232cc98ad83c544487e1d6f98124f935471e3b5a043212cab3e6c34992489264939d127405b33dca71096bdae93459232eeb25c105c97008d164904e3b2fab (by decide +kernel)) (s 78 (k 7 8 15 0x196f970148b3a3cf6f87e2932d3e6cb68b71bab88da2b5cb62d14ab818abf1c4d781a84dd782f334bd212506847d5c0de3f91cd03c15a8c9e5a1206957030cf8b3d1649a28d510d006e334de4cb34de4cbb278b4086495fcf556ae80b92d73ee8cbecd1784a674cb98668bb52089344c66cb4bbc0a2027236c9c92b166eb37d51969571b4ab86e97e7871f578b528cad4ea098994dd2190967cfc98a780b28f39a07f0a4e3d566166487565c225c0fb2bc9bdc1cda4c67a10465cdb6b32f68b2cbeaf078b43894e4f94489d13dc97745a2e0013158419d5e248964e332789221ad9659f074e3548d207508c99fa509e42dcd4a909c0475643468e31cc0e49c6d7e39f5606690e17365a943e705c73 (by decide +kernel)) (s 148 (s 64 (k 7 7 10 0xa8a853e4af315901415e1b4c568baa42f39afd34782579d5d533cfa7ab01abcf281fe459230182fe4982c91fe45984eae66850f9da77d82c61a4ce06230692074e62a84ef80a31868b206238da2475233da94a25e6e3 (by decide +kernel)) (k 7 8 14 0x46dc6253d164aba12e406332ca337aacdc2e0bba27cd101352384a540eb9aa793233e46d1aead1303426a981d47c66eab009bb96a9ea91759ad2e75401ab2d532201d0f825996ab08159380e6a99074d532200b386cbabb1acd1502c13017980a2eefacc1261b64c9da20a849c2a5a6fd3000bc50a0870a4acecba1a65e86c96a9a28184c89f6689a6e13e8c80355b000baa0cdbc99371f93a1be36c8cce869d3aacf6793a1f04bbdbd7d8e6b464425de8a048b9da6d5532fc515932679cec6a306ad6c0d164698bf49532e68af3f22c2608d86c92c00e46891e573546ba5ad4824a7c90e2569b7f2c79d3053af399ac59d8e062b7c5e23734a10f129ba7c0d7d5acd21b24718a817036c00d72ccda5e745c33 (by decide +kernel))) (k 7 7 9 0xd9a57ecd42769f4f0d7255833ec92d2e79643769c355a5c5e754c95f2bc6e64ba523552e592922cfcb551675213018250b8edb2266964b4c9542adf27c81e588cf2c35aba9cb2cc132d3ae48cccb304cb46bc7658cf6187482dae101e2c6e3 (by decide +kernel)))))))) (s 97 (s 120 (s 116 (k 7 6 8 0x4f375da6d90bb535119ac8c8688e18f375d4af7c1ee5098909ee5098b8614f724b2711a25583cc1df3554274d42e5cfa6c84270c6b (by decide +kernel)) (s 131 (k 7 6 10 0x12a12a9437c6a8c81d1c6198ca10f24623509602988d32b14a84e0bc18ae28510997399ad9be213a1a74c490e4605a2558108e9704a35c962350a0bb502f164623 (by decide +kernel)) (k 7 8 13 0x353334a8c5a67999b762840f36cc85e085242d1552af174909f64b9f65798344cd08fb3d9d2f333423f48842173cda20b8e305b660c999d66bc1d5c70c103cce07115baf0227bb512b4c808c94268b79a426cde73a26a08478ac4b4e30675c3c3038acc0b8d86696c13962b6aa4ccbea7a98a1100d370b8c075d8cc9b650baa5c605e6a48f046f9c65798f3aaea102bc6579ea4aa2af99af052ec78a85e32945e78b157ccd7829705d5315b5446b8155b54813843e8af6fd00c1af3d4b7086b8ef9c6d3a7571038ca1053be2a46b427491e1d01f1275f5a64283455c8d55098f554271e0d3a1e12a163588e4b (by decide +kernel)))) (s 85 (s 131 (k 7 5 8 0x2a78027c94aa9a2649c73360650166972a0b4c372b0caa9b387842664b8406623 (by decide +kernel)) (s 81 (k 7 6 9 0x1a776d0c39e900b4fd6ad106d0d99e4ddc873cae122408a36c9df069b6a1c24db22976be6a4dcb (by decide +kernel)) (k 7 8 13 0x53438e4535290b553ac8689009782266885e78fd2e008400d1601553457822102fc63cd66d2d12693418bcfd205e274b0167a8a3119b3ddb9dd980ad46cdaceb266c9025e0821ae00843aaf3f194dd214ddac1748ac0e6aaf479969a67489c72c79e2dda14885e0165350bb37076b919d6b3712bcfd205aaa801aace418a3119b33268b5329cd23970873dcad3f488755e0872f68d9a8dda21a212b5510bc5a68594d5a2a873dbceb92e128a059b011220d119111538299190d3679cd46eba37687089bae830d8a8f138acd93d5f069d336d8cf569ed6ea6db72039c93e36fab0464a2347758df5486babfa648e89f7d92ed459cf16ad36666dd11f9874f301e44553cc4f8db63bbc1b09b6fa9b9743 (by decide +kernel)))) (s 155 (s 131 (k 7 6 10 0x7e6a8e14f3cdd3049b30ce1d15c7e44afdcb9ecd05c3b8e47658264f0b0b73b79ba421ae5d0327a4235cf4a1d362eaba693262b58b04d0e0623 (by decide +kernel)) (s 81 (k 7 8 11 0x176fd74cc334cdb14944f731b4a987374e126619ad3e5b0c4bd76a9289a64c88ff445a71983c81e61073ea6e95a60db4db207d4d92bb606c5a5b26cb2ac2d3abca65b4f32672fa2783569b2bb039b5355ea74c0d0681e33a32a6c50937d01cd92b46679361893439e578b0791d46dd7609c031744e8789a488e10e64a0c9cf81a11f5693404ad04a3734119118b25138093fd203c7bb5a9e5c0dcb (by decide +kernel)) (s 91 (k 7 6 10 0x412e015260cd5510a0934c85006559b75ce0c9a059024db32006197e48d19d7899a8c9ab8f468b6dfd201c0ca6e9d922c26757c9923631639c3b32076bd16324c99324623 (by decide +kernel)) (s 71 (k 7 7 11 0x2369d20dca55266e30cf09ad14d80cf920c15062b3bde8332b8dbe79d1b26b01aa92a29d6c5a2c0c49e2d5501e0ab14d8d73f8e07634329ccd21de4675e8dd69738426b9e5c26b875fa64b3cb11b32276a8cf392d3a2c87391a29b3ab6564bd6fb56b3a719f284bd78e068a394e0b390a364b3631623 (by decide +kernel)) (k 7 8 12 0x62d0e28d32fd6e70e9d2d1e39629f06cc5a75ad304459684ae36ba568741e669325a1d3c71b438b4b44a366534cb38e98cb530e6e972e33190e6945a68a746c4afa99338488945cd72142fc70a0d4a6535c96844ed6ad2063cc53895e6001489ce64ec4233676b43b94d862d64942e62d3b5a47f84e9fa9a5675993251044bdbc0009d86c0c54a8c444c79a4d718980bcf5300062ab97a62c47e384cf848885c295e2441118b3676b5a85356b9ccd25665d762d33ae89ba4e977ae4981cef7a4ca2739220f70576e6cdcb7dbb9b2d722099a57191e0e478d472767ab85ad3b5ab41ee8350bcae4b (by decide +kernel)))))) (s 99 (k 7 8 13 0x17bd06eab7ba59259e6181993bcfde798064f54c96925de55254eb28811109745b654847e7ea46c591eee760c52902447946d122a65cf13f599fa9af2d96de4cb92e462b5d44bbcc2e9079c11911ee062b15e79ad9f54700425d1764c53e28925092fe1943b099a2811b549000b4cb15964ac788da9c2c51551e2b7cac40fa9b2d5e51e8b569a4ddb4381993166cbb4c4aaf4798045aab1743acb1e2b6463374a48c8c542063ce1798c56315b21d4441cc9aa6440d2e0b0e759110ba4b1f266b4a0b85b5b4019d260a831375102cfc7f9d2703b44655e5a6d4db05eed15110ce87a4327a31dba40a0971c2d8cc9c6d11150ae563c495450882ea99648996cd365b0139966689c2211f8fab (by decide +kernel)) (s 92 (k 7 7 11 0x8da2246ed40dd2e3ab0409c08d190d11a78da23ab5cf5f05d5365b0fa5c6fceacbbafc3cf966681ce46cb7048dbcd2b4a0cce06cb506d0919533acf28343941988972e068b6e9cbfb8b2321ce46db403a5c597d5c96eae3576a69c1df8b34540799e1a352f06f5fabb50311f8d1409c1ab852d52a41971a20523b2d86d08388c4b (by decide +kernel)) (s 148 (k 7 8 13 0x640197a4cd58bc1c053b3630b9508d72b97014ef688e32445e674e32e028bc2a65cff3f5634cac9bcd61b9cff9c28b3ec995874d886740a9ea6c973a40cae6b932c72846dd3ad952c674e19a46db3c79a2479424b5c80f2e13660a15d723cca87587391fa4dbfaa19b2c52ccc89b2802ac32ab6589745a248914eb8cd8d5dab00cd79a296579b8e1284917b7e916b37c1798168b344da4dc4a0b1e7e70fe2cb1929d62314c978dbdd60a6ac673458646660381a2848022422dcc4f0c4553bda4c22e0fe6467588a4b3207e5e292df3108ed40fc7a359ae2f6d661660ce4ddfc9b180e4683046db7c726c7a344030d06610477b6b32f315b23b2fab (by decide +kernel)) (k 7 8 14 0x10d100186fd13272240659349b0933060730441d391abc102ce46fb7699824c348f765c56b10980c0e709e7e291680ce9c8d03af1c0102542316703757189222f3849515803a2c546a45a5c0100e0bcf92092660c11f56ea3350a458ed459d35080b8cc8d3905b592883abad66f90a950eb667a30549f9e2191b07d53ecbf0eb1cf07e796b9daf1e8fd287c2a178d96897459a768cba2d62d1274558eda2e29f1b589332870375711b60aa9da4a809c083add404963b6cbc7d5b6da22d5045124512a1d17d9f0fb449994314f86625703c481e551971da409c70aa6b9f1f568a750497b6d6650f47e4c8b (by decide +kernel)))))))) (s 129 (s 91 (s 85 (k 7 6 8 0x537ef44e537c8d64d918855fbf29c356709dc95e9491f5c260b29a96aa4b642715986d72d18ed02d6b (by decide +kernel)) (k 7 8 14 0x64dba6a3b761b24d4cadb6ad01704285dcd646195a6a71675ee773c30dba452d52e245d694ee770a0956eaaf504a5dac105325d82a54782ca7bb7ebe5c05dcd5c66b23bac46d03cb0c94e949c5b530e67970db7e8b9925cfb99197287892aa3ecfa4c920648ff20cfa2e78325a3ecfb24e319a4c0617361ee429f7b654b29ea4eb132455b53755af8b3a79970a782dc1c3cda5cd2faf16402dc014c06b891f582d52ceb01a64e3a8d52c46335a9978cd5a6a71633419832af47a982f2b4eb85486a35228b29c274d4f72b580cd60805d48215729ea4e8435364ab16b52cdbaa4649518a73233afa68d609023bae7394a42eeaa6cb6aaa4cebfad12a7ab028190a6530c853eb051a48bacf2aac5aa9d35ac66b1196f939daa41a59edb31cda9956a3 (by decide +kernel))) (s 103 (k 6 7 11 0x54dc25edca2970a742270a33548881ce147843053a6e5be60ad6c1505669b50936e520b65c074ea6fd50d19c2b2f960a448505f58352ed6861765da877d5ca0130548880a843c0e6594221ad319eff056fd12edd8f981e3cc993e839d0ed48780e65782f2b2cd0dca132e93a1a1ca1c650bc1d32e7ca8559fa1be371c661479c8eeb (by decide +kernel)) (s 85 (k 7 7 12 0x2a9b086c162bf791287cb416b35ab465d06c966b56986490262bf792bf7325ac8943b53606d5ac66ad50d89e732491078c92201324d0f269120b15b85feb288952c544616034d9052444c99c2c321f86ccf691079b0d82d89b961b54823288de6691343c54401c883cf3305e56ab0c966c1552010d368def68a9d7d6acef6e64c9f5e169b4e9aa74326ea6c4e013a044f6b (by decide +kernel)) (s 94 (k 7 7 11 0x1daecf075c1496b1f228999679e27dac1466782da253e80263fd6004bbc76d133a6b5cad64f1ec4c14e98729ac3bacb2c504d47481189c912496b179cd46b4db6b1e45fb74353c1ab58edbac9ad45aba51926e8e99960a9ec968154e74d175813a1feda3c660110e9a6548b4fef2b7466dd521d403a7f4db69116ae7e336e9688874cd78b4604f6b (by decide +kernel)) (s 100 (k 7 7 11 0x41ba43daa41ced4cb0cc871c14992d9e2d36a97696b0268a536956982b5039cad2272e79aab2813f3366cb48b28326db52217ab95b54ba3eb65aa584d92745ac09957e993d9469e354e0f236644c1489a8ca0a4534fc703 (by decide +kernel)) (s 88 (k 7 7 12 0xaacb546b1324ad0f86db95ba421d88df27cd12149bed823a52ad3227abab05c0df6c25df5222470b03b262b09739074c52218f851a72356840d476a6c3e6658a5b6ad08c13e420b9825f8a5e5ab9423d18cd11a6575ad48f56840c09dac15032ebb11204cae812ee16cf8572c36e57f5aa8177cc82add244c9a188eeb11a4541a98ed11a4542eb25b24a37c8852cac89873 (by decide +kernel)) (k 7 8 11 0x18374e536972839c8c332386a5c65b446c5ea5123c81eaad20889c2a29134581e7395a0c5222b081dac11130e73b608785dfe50e689767e981e302654d46aa58f25b2385721a7cbe20764e15538345caf26b51861cd53008fc14153018674d1355e1906ce181e37cdf148430d466586d75819526d4640a54655a8d507df949546c59ed2a9188e170a4e8b7470bf40e28ceb24c9d16e568c09a174b6b0457a24467cdd4944723e52c9173119ab1123cf1859669686d4e0665bf3 (by decide +kernel)))))))) (s 81 (s 77 (k 7 8 12 0x3edda51b44da11b8594fcd0b11bfb59469b13963588d73deb11b408826b011b84fcd0b21a2b47a270b65c2bb194e9b96f587341b4272191bd873c542a189d245c1fa8d8073b2e15089fa54f2b4a74ba2d4e987392f90e7a15459a3060c8427da54cd36e439a8e1982a12b149aa5df34c9cc3fb45c390c2a7c5c258814d364bc10b7da54f2bf4c0d51ac54168886ee435956f35c83814c5549c376763 (by decide +kernel)) (s 117 (k 7 8 13 0x3248324f9aa434a033d5239f24b7dbb5a0d27cea6b9e436267b4cf209451b25369f084961378883138da641c3da3494b5da8df6ad1ca852fd33daf41cd36d011a37b96431676b879ed4a50f92943e7938dbc5c8d6239e43967aa034b8540cc1255e4c4c16e820cccd6ba569fa8a4cba1fa8d396a38e7d4cd59b8b7f1b80199af150d521c97ab42d78b5cb33892982d0e69b5c8872cce9b4dc09b63b9a70b1a6fb68255e7685986d3a67b5e839c0d3285c93a0d694e2c26a374a1f345ae48dd1682d023969435bd68f575519c2bd60bf5c08e78d69b6c929a8d06870d2b4a025a2a7ecde5d9f81ad18adcb21993 (by decide +kernel)) (s 167 (k 7 8 14 0x193b4e2110246b908d21634cf0f094e17accbaec34f17aa431ae46b94cd1a152c73b529d4d3243031f719badaadda635c3335e053729671572c6b5660307881693391a24e5b4d56e82e11ec961bf355a67c8dc085b4ec60af30e535cf61f2d6660767aa45bd629421de0f678b2ad16d8067cbc425828d0463585361b3c3a3edda0dae5aa469006f6a9a2593965322c10a4d0552834f52945e7aa7411bb3874651cf21a337cc0d07c4ca15574a989eb1a65af48434c3153e60ccb6cb4a835078da3434f44337c9ed7a2a40d969f334e8c8b35b3957b1a536c685d8d4214db18d7c594d66e24f347fa1c34e8dece9e52c6534c8e590d4b64a377a5c92ed7a5a6d5a11fd727ccd6f110d0e5a2ed664cd2b466e9b6cbeaf0b (by decide +kernel)) (s 57 (s 112 (k 7 7 11 0x33264da55a4149ae72bd5cb7490526b9a2656d013066b9ca72348d65305da026d952655f28d77392e93891f2a9688d0079715e2e9cf3e9b4e9b2d43e94cb62c46a5190d351ac35cb2188f33bb749468b4c9f9e0815288fc74b64e4c381d2be4e8ccf12a0c874b2c5264f195a53 (by decide +kernel)) (s 122 (k 7 7 11 0x236d84a3490fd5281ce86a8d0434b74871293cd7295c8588db83f0e674f14825767c0712996db6293a874b1993c4a86493706697999ca8d36833c1da2209bd96806473a512cab5b6ea49cf901874dcac71b6cb3278a94949af176694a331d284349494b26994a42b0940e71b796c61c3a76a35bb4e96316769b3e56ed3a3933321cb3 (by decide +kernel)) (k 7 8 11 0xbcd51cf89124a4015119e6fb21c80c3227cc07cc091f2fa88f68fcf548fa1fbeedd2ae7c3c2ca6b1070caf2235cbae779ca39256ab6dcd3b94ea2932dbb5be5cb3573ed0e9d8c16b0106911a75ec66dd72f68ab250608e18d614e46eae274acb11a546675ce46d65cbace5643dca92fbaadb311a6994b8d3559a7a9ea1d0a9d8f1334a3abcf294e9a53c48b307e1b4c9f2cb3b0ef26a9f8610c51d403278fbc1ee6639f2c92c8c9b4d327e589e2ef93d44259dd6e92c46672cd28f698d603 (by decide +kernel)))) (s 47 (k 7 8 13 0x164d3efc421a4590f43b78f2035aac56a8d6acc066920f42b2172fccab1cbf2b9c3c2d96a8dae217cb8444e7e53d77972a225669721ac54e9d56aa4e2ec614fd3e7f2610a4544d970887ab1309a4146e5ba68f85e91045d96394da8590cad198ada4833dda473e313ddbd4a3c49ad627254906ea3b5dde4d6d961b72bf5b1e97cb43842c750b3bcf50b7bcd95892d7395eb6306789d2fb3ca94c095c11fd8457bc6ab961cb51e0eca68e5284009959ab02ad2b2fd7d4e9cf1cb150487c5638e777bf59084348beb237a1aacc81a56603f5429c89654d6cb940cda9972b888696a59a5086ac0e52ac2130cd2f4843445d250b2b0a6ab6450d0e1f24197cb64256695a0710b2185cb3 (by decide +kernel)) (k 7 8 13 0xe4688252c566d3231a844a025386aced4a9f44a0e10b0535cbe96a1cd59c2e55278bd5219a6d4b34871294755a5c8045905cb3055cb61c6d201ccad198a871ef4da85c8dacb9695d65cf21e170a0c970ab40e033ddb3c518e6c0775a50855a0e439cf38e66b4d6ed01305aec35b85ad3f5b636ac839f2540728664c26e57ad51a65f2f165513bced651eda2633df679753a1d937dab43db430cd175a50ea62cd324fd5a197cb68895f2bb1299f305ac285df418946aea6a36ca798739664bb (by decide +kernel))))))) (s 73 (s 153 (s 95 (k 7 5 8 0x794612d72f26b516af6b96a395ab4ccf96493cc5b44fc6a795e4d19b85b2d5ac4b (by decide +kernel)) (k 7 8 15 0xda0b0e28aecfac4c208cb20b4d991309a3990a59104b21aa9baeb2d981d8c86a9610965966e4356b084b25b75b64061ec787bfe649cef7b61994222d51354dd6fb5e9f9959a56a833754dd7fcc93418bce5cb79a446663348995aa6eb23dd933dad4bcb32468930cf3c5ad35da19ca639227436ca3088cbc4c4c86b519990d12dcb055b8cd05b94c299ab025e2da9d8dd4d923448b99ac8d6b69b80bbdd674c26a30280026de678c14b85199a5cb2ac0536cc83600e19d6da480c76b9255811e13c483e4c206ab67f2605582cf76039a182556311b53064f44b5928288eeb1dbe78e44b878791b3226a33da69a12b51944d89c26de19e6a315b395184c96c91a9b9608532b826b0711c32a6a70b8142d7633501179540db023bafab (by decide +kernel))) (s 161 (s 107 (k 7 6 8 0x2aa05d25c6b9026b3556c8018122b8cab5caad019658888838e2b9ca9e72e1410ec3aa09bd9756b909b2ccd426cb3e04ce4623 (by decide +kernel)) (s 87 (k 7 7 10 0x2b68114d3e01375e551c0d60ccf940ac66dd560159655bedce29e94e842c60cca6d2b32ca7363eaf16c7174acc75b190e9599647cc47eb5451e791ae2c16c83a64b640110c3321f87cc4b (by decide +kernel)) (k 7 8 14 0x176ab292b4a2ea3e60cf300f8c35daac21d2e5797b2f1b65b90a1b6cab6c9ad5678515a8d4a6cd8d76e150e06b9e5b2566b9c2c4b5cdb7c2020ede551d4df2657b90a0170cab0286dbb2cab9cee6cbca8ae96c6542d9703dcf2e162583efeb3da14c234b950a20d3460716d334b92b35a04de25db848ca1ff3e5b2f1a390a033bbda8f5681ae1613ead96a318ff1b64958651984f59f325dd6440942e5593a4a52d146966c647b91b43fe6190108091eaa5580a708036669a19565a8d56c8d9478f7614d368cd72a32973437e61cd540acb0fd50a6791a01c0d0164048cfab51a4b6c7491e1b1cb21c33 (by decide +kernel)))) (s 169 (s 141 (k 7 6 9 0x2b221f6d96512dae5911eec9c8db286eb9ca7aacc6a61cdf6b9586ae6dd562d329ae56b3a79356b26f5321cadcbc9365925999f3 (by decide +kernel)) (s 159 (k 7 6 11 0x6bc1725cc110ddc15e087ae96b99f297a8f965f8df6b94adcac12ab2e49ce5c936e560b4428d46a83e70e02e5973cd1e180b875c06bd051460348763 (by decide +kernel)) (k 7 8 13 0x25d2518721a545ce46ded52c1972f6a8e18a6cb8a2b04f94970cd9655827c8b9236c98ed6610cd4b9c093e5a8c89d5339b3dfb380a9aa49aa4d992c0227974a8be503b4c574b64558ed5044ebb76904f97d759d2fd509c0d9e1b3c2af9655cb30da0b4b8a089867c8ab05bd515d5301b66b96520f87b46ac293148324fc40e736539d2c53e1899cdaa493c999ced927935715d8767b83e5ae7c6b962331aa499578a9dc295cf3e135c9263b7c644dc66b469679ed55b9563864cc721de56ad1d35c933ab55461f381b6086c4c526c22e4b7c4f2cb21a435a8b5c3266a3a4b64f9e5ce6798a5b9ea55c9366623 (by decide +kernel)))) (s 177 (s 141 (k 7 6 9 0xa6d9e86e564b67fb25966b599d0d3e1d04b6c82428e36ca13860373acc012fac99f6608dcc254b71a829b6708a69f1a99572594d0e103e4e6c8a690b1e5359a5425e13 (by decide +kernel)) (k 7 8 15 0x172445e01004da7471a20008448d36e4d3a70335a4b420679807c71d0d7581be4897902cb9be409c703448f9f9322c12544911913268709bc2e3e9aa49c0d0e4964a441143bacb249a1a20044936662b4569b36db4372fd20c81bb4718112f052119a77296c862b0076321c3ab7565e3f5f51e6852592c50873f32540565cf319eff2dbd02a5c883e625e17996accb5496664b0f7fcf524481eb68bbcc07e7a912223d764e76ced0673b7eb6da4492f53034b0e633748193ded64b14f09263344b3e62b41700c926f36c643cae06cf31325f326ce1478cc4292eb992d25a8405de50999ced3670e8bbcde6e7647f25a2525fce15c968e98d76b27c8dca927aa6cc876992fef89fa923a7b9525a21d8f8b (by decide +kernel))) (s 117 (k 7 6 9 0x22bcaaeb3416d576acf243880b51a43cbf5cae271b13d554b8bae164995d96cd7025fd609116b43cb352e70f2106cd735c7a36096a3 (by decide +kernel)) (k 7 8 14 0x549f026c9cf805fa769952471f8dca5003c50cd8f8b05e23e30e06f12ade29005866ce8c1a71d2649940335f202b2fd4f834e261a9335149af9596d9e2ea9e65b6a314989b6d92e06d9793eb71da7c98bae649f5acdaedf5259ae130182b9cafacf693314a961361c566be503697cbccc9527eb515db018a7c58922e497799510cf32a249a9f8db2927d6e345b1a7ddf5a8c4c192c26e0c27ab632acbeb02c124dd154f01c147ab65632bebd5b2516309b0e07cbcbcb84f0bf4fa648e3cc817b95a61f0d135f2aae335c7658cdc230d4b12f0faa35ce056584de2cabdd9edb0ef170c99de6cfb21ed6dbc3267a584d39b8401aa6410bae4b0c80c259e9b61bb52e96b8e4b6eb0993351ccd82e0119c14e0378e4cd66b724896df14784d8623 (by decide +kernel))))))) (s 153 (s 65 (s 91 (k 7 7 11 0x1caf991c5f6752ab72982d4a6d4f8709e664d62ef6fd65159f2fed72ca3b3849b38b6a7c90239b23c53670cc070956197e56b143305563edca2737664b4b95c0793409c3a1ad7a9c53aecfa4c5388e29526bd5e537caf129dd7d35693beac33383fdce033ca353d48dec7c1b5e2d79a25aade2ca685853 (by decide +kernel)) (k 7 8 13 0x40d1e72913b326bf342c4688d22a264b6483c72f6832445a12c6becbf2d4cb7795bf26b9645ea4db8f1d9bd64b694dbc908990d5a12e8b8cb6dca62a4421a85dabb346793488d9364892626db4ef1280444265973eea810ddadd982913f31ac32022f79ad481d2d2222745e73c57a4602a4393e7396209396d9466d7f5e2d3ef8b44d97adcb6ca336bc2623415cfda1ae15eb35ae5428b226a990a923e83d60aac22a145ad604e730acce56a8c4ae852a722ed4bab5deacad6662519365d684f549bced666f35a84451895174acc03d2b31c889fa44233f488badd9a53 (by decide +kernel))) (s 49 (k 7 8 15 0xb68d2946d1a1c8d2731e61372b06ff079a160e1f89f68939650b379b94225d28f56eb464b4ea4babc9a443e6c58cd1ce5305caeb4f2691ec494e9728668967cd320a85a52ebd261379409a3a5c0c10fb5a04727ad8b1ca7722a566092167cf72844445d962bb5561109745ad6599272e1653b295861653f342db6b2d1325ae5bd6492c9b1cb1ac92c724d11ca49bed7236745eedd53678b4eb6db9525d2b0d29b532c86d42cb255d089204eb9c0d3601096c570026a909745d0d65e2fe7034c8c09204f4635ed6caa0d70b8a4b2db2376b47097a51b0d3323069518baa2b7dbb435f291613f33ac66b5168f6e12d013e491e22724c26b2f1617f309bc42cc26ad28df69f312d2b (by decide +kernel)) (s 57 (k 7 8 13 0x5ad6a2658932db69582d362df9a17aaf925ac5ad35a2daecdac6b558be06c0e0691345a25d6448886ce8b4cb102a0d2a68ce156a89c9d085dd9b58d60ab5ef395437da24b5dac918091b36ba2c09c2ad517855188d2a3970b75eae29510a874b569f5391b7479625ae46dd28a1e975cdf32203e60573b5b428be6e5dd76766b9431e7d9a2a5ae7a422fb22a543ccecc52c0d945b534a6291281acde334249b5e1f45825ff3e565b5c3adb225a8c36d65870c0927a31da3b649f5695dab16d2d0a8278b6c80c1b65570787bfe608375d4db37400c98cd3501d9f4abc2353166aad424b53876a94f92bda985305baf14286c14c12460351ded5501ccd14853905592f0c208d55a81481cad36ec0c80cf4763 (by decide +kernel)) (k 7 8 14 0x41ba446f5912a2d568d70942d5ca12d261354a8694c10a697068763a1bfc1db63ab3e2ad3e6534ae14f90a7c12c54a9447c72fd387d1e8cdad16ad2821f0bb435e7391a1344b4a73966313922591fd16b304bf9f8d3e723589a34ac156e1b74814ec7f5d8d1a3da3404d323dc7254e676346b6b05b447c42d698a95132344a62a347ae969121517432278a856236d81ca12d3c1b43ead56d8dd1d1f16a5169c6dd2654c46d7741b406b7ab5b42c76b682531a7759ed2aef92a0d759225170acdd56dd74bd595a5335aa76612ed6394e1f289a57935db92dea2ae2c1e055959a77683543b1b53 (by decide +kernel))))) (s 65 (s 169 (s 107 (k 7 7 12 0x138183836eed009a2bdd4829cb83c8b88ae34646359af9171c48ae675acd01658707cbc542b041c715c0d73a0d1a0e76980df2e0b8c3dc8d2cb2ad535b5c719f23600d5365a53 (by decide +kernel)) (s 87 (k 7 6 10 0xace4d1ad944f14f5ee48a84e4db2b28b65a0f5813850dae5c0da0ccc86393659364d8f4d4c136f64f54354996a1c5fdfd4db7eb7f9a34e6cb4d3aec4e66cb256763 (by decide +kernel)) (s 77 (k 7 6 8 0x3ed25bb594760651cb35a6ca3f5688f58733da87a2d5a0d60b4003185179cd069319bced72d29bcde276036c4e64a2b6cfa82988d7ac468278b36763 (by decide +kernel)) (k 7 8 12 0x4319a4ab301d24af1cd92b28719b16cd4be5b9c208cc735c3e23784d70f8acd069f2c5b361a049e586014f09a2d4e21312e687236cac48db2b003b660b7430b2c4a52070f1529456006ace36a2d5a00c5747648ced5698af4e5da8d6d709da42b1853faf52212900568f5cb957361ac24843d4d70d96563f5224a603c5423c8738542ae71921b2904a60b6b65d8d4bacc0855a3957345ae443044592534676a34836b9da87345a85630a70cf1483d69c724169c26ce6df5cd1ef8c44cc1569ae46883d68d4b2cf33f69b6d0b462f16d12c90bfda6db41168cd946f657ad06a176b630a61b61648c5f399e5d834e59e5288565d8d1be1e1ae54b0a58d59e53 (by decide +kernel))))) (s 177 (s 141 (k 7 7 13 0x1ada0b4ca5d0e614eb6f36e8a989ed06ed390e5cf5a2d6d09ec32145a12ed5ea8b29fd38ca30ab9ed42c169706835de62a8bce60a2a8dca9c65499442eb3028b91b64e574f58730549699bee54b6b258511dd64384a9e0a9cbac28d4862959c8de4fd59edb375f44ce484f767d9261a4ceef63349709c9765b9f44cf2986429aab589763 (by decide +kernel)) (k 7 8 14 0x293094a75c5caf001128b755631e3c7a5a919652bd6d0163adaf41ce060a3076dd6b5d58a45b866abe7cf73f40e0294e0799667002ead3294a2046b42719ad5a21ae5fd7bc9d1133982bc0222253f264590d26fd5f16ef92cf691000f361a4c923ad168a7c5d64356999d0d16b3119175c93c1a9c13b802bbe1025ad4896ab73cc03b18a78557149379248da1866c72423c4b119924039cf2599831b6c96e321aacbaa4ad605d86f56e8cbb6d14d5199d0db6b3249e25c00dc81ee9680bb1f93218244ece964364b5542bc9d210d655be558078ca36352fb2e24889fad85ad99d2692422b420568283597321a14248524643428859248945817d9620de4a44a2e06d0ae64b529c6d56e145a32e2ac4dd61b8672992d6a6b40cc54abebb1f0f8b (by decide +kernel))) (s 161 (s 87 (k 7 7 9 0x5e48909221ae1244f582d90cb41ebe534cfca2c09c29d06d72e06d04502775c6648cccc3a1b4e3397e246812f312c86235810e263ccbbc519fefa1d99b74869ccbbbaaecc08acc87a2509b236d9d1776c9e887e04e8763 (by decide +kernel)) (s 117 (k 7 7 11 0x1ed4a3d5143c008f2e375f2f2645de768fb9ed1a7a81ae44a8bc19ad5a397d735ae540099ed1aa2ce6797a0e629e00a234a6a34ca120d2cb97b435d2d42a2c150929f17eb54e83680969b685d60be06b6b651284bcd22cd9c2479b9643 (by decide +kernel)) (s 107 (k 7 7 11 0xf564d8fd796c6eae2c98413526ca37c2bd74b8015876381b837d6e7139d8c9fa6dfa190c46cb0b821c202c9c60e2be5b4aab83616355ae675ce558a7e4f92126643f1b644c91d671428445588d181347d2342202e12472226e238563c886965a53 (by decide +kernel)) (k 7 8 12 0x852902938aacc076ac7e2206b5686a42c76cf56c2b352cd6b96d670822d02694467ab5dd1681305b630a7b9038e6b96029a2cf119f2f1110e4f84352c6f719e5b3c0c16b0d149a21a01ab305be401af47c61e2907ab1a30542a4a52d9ab2cb52fc69ad7261eaed504a596895f03468cd06b96d6aed013b57a0e70942dab1853faeb3028f45a07521aeb301199ed43d56c8d945873d4ede69d3a62f9807b5b3d4bc5dbd0829d8c5506b96d2a9b0f358c07ab614b45ae48cc87ea44a7a3129c33 (by decide +kernel))))) (s 155 (k 7 7 13 0x4db5c200d8c169b7fd3c44cc09b6daef0a0b75ad0d75b5cfc5b901ce56986496a68ec61900433ad96a310f6da1deb939d004deb6daddfc390d6db5698e4c2188c121404850d989619465d23c44b7efbaa380fc986518888bac9982a50b75d9694df6e2d4a07099c67c8d804c126dcea36f974325a25913 (by decide +kernel)) (k 7 8 15 0x1d7831704b802fac1201928cf4b5ca37ba92f927b488000b85162b7e9c70b034ca13d68fb38ae362f39626963b6caebebf26458ed22f999226629029216633649899992266881490b3b0df655354dc0edbab1f5d244b4bf26431fe812858bc9ed52e04cf4b21ba36f25be2eb85b2fc6d968b1ae44bfafd365c9b20a7c901f249975c97833542580cf0d2d52e70c80d2c868170c02270d899e58bc6db2d5225f8db2d163faf72d4b1a336c614e4be2db6d27c98959e47cfb3eb73bbdf26f3e5c7a66db7866d52d09c644406e64ce15e4cdf2e9364257554eabb6cbe5d373c277b5a92b4146b09853d5b246709d5d725fa8d516df6af54565c66eb0dbd9d39d6bb607635c9f14fa4853a4ad625fd6c3 (by decide +kernel)))))) (s 57 (s 161 (s 85 (k 7 7 12 0x1a9bbd146b6b726db8bb5d2478e58b34da9562e8176b728ca1784cd8df84fb65a8577ea76b723cd8160a959c3894bb588149f647b81a3c42bacd3ad4c435b5a6478e5c8ef20d8d95095847b05b6292ebb4f8621adac8691fa4523966ccf3e0f2fc27d95a57ad125af7691736e43479b970a315dde8b1444f14db8f007b5a73 (by decide +kernel)) (s 91 (k 7 7 12 0x10ab4abc485ae640118bda05b952404540bf26ea4cc15ab2c570f9587bfe60b5c3ac0e401ed58a42968c8baed52b68298732515a21a30d5605160c32016b8b6ce562cc1688012705a4a23006ced52829a8c1e1bb4d352dd6558214ba8ac12a414ba1182bac80185207a3 (by decide +kernel)) (k 7 8 12 0x10a0da0b5d5c205238564b0c92b4a0a362e068f30682813a190d2a60d0e48e10a317a9ead0b4660ab5ef2b592d1242dad46b952d625a6b42350b6bce7a962a5ac4b4d9798c5434542366d61cc156bde4898a870ab59ed00b5b5813a2f559538b5fedd1b5965899538b596d64a73daf39b658f91b756543855ac8691fc16ff365a0c38b47b58131ad54f3a0ab7c8d06d7e62365b8b2307ab3ad969df8b24d16f8e07cba39519b2e0600345ae414e136585c568b6c973b42ce176839a2d81ae5d0d191309ab9a3f0613580b33ca8c4b4aed539d9f01ca18f7f4c091e0f69128bb5aab430e7ccd7279938ab439a4c8b86c94f0d975695a53 (by decide +kernel)))) (s 177 (s 85 (k 7 6 10 0x116126e3ce46ed1d6db4d984d0174b49dd16dd1b3b4b31880c91c9345b74ea9c3675361da7e9884b7177a94255022a64b559f5325b209205e9763 (by decide +kernel)) (k 7 8 13 0x5a8d51665895cf1508a99cc16e50cd61d8ef6a53bbee2d4ab04cfc967d59ae04bfacd294b0d5d8d4ab0d3599c6d4a6af0f7fccd3ab953ccd22592f52a878a49a2d3235459cc9342b9a508f6a9908c81ac280d649ccd0eb9c2b51298ceec9eaed2512a8869a1d6d0219c0b7f9d8eefa944a75caa271b52a86b35c7d0960b7d6b0f2ac773b69a19e2f2856f3fcd2bea62ce36d12ad17121694696a4778cf176b95d13dda0ad4d4f8fcab1dab13512a4e69b2f335ce4982d878946f10162c3cdc67ca4923e4dced2b2f335ce87395cd8ba5cd0f6ae76f903e9214ec9a9daa52528ba9b0df6d95a78f616351ab4f06c8b2a1cf30e68b249e507db3ca1595223342c978012e74b66516fb56a80d7690651279696650d2992d3aa2eb96650c76c934afab (by decide +kernel))) (s 101 (k 7 6 9 0x5ea900bd4b3418c0a9a3385c5aa1698d60ab40b0b22ad36833a2e97a93beaa83670a9c6a48ec929cad0ee4b4296573b25b6a14d4763 (by decide +kernel)) (s 125 (k 6 6 9 0x8cf88cf8bbd728cd14d9c32678b438b4f94ae899e6326c4a6b94ae8669c5a24e6fb5c8d98ed0648c929565c93 (by decide +kernel)) (s 149 (k 7 6 10 0x96d730fe0b406c8ae051c61925bc31193314f8367ad5521b8ee7b642154fc9a2c90d96166a9610468b24b103d1a6df1a4cb9d926828c96e8ecb (by decide +kernel)) (k 7 8 14 0x1035811d2ac12d4e11d6847b51ba0994434f9ed524d73631be91e6ce7361ed6fb64961cb446fa23c8733cae439a5321b67a56b9b1d0e86a8a2f4ba241b296cba1d8db29274ba0d814b2b1bed4da95b586708c7b2df6d092313b1a45eca8ea3078052c773b1ddd2dc5b1a54ec1e6c10dda682a7ccd32790261c22f06e9e451217438da9dc283de135ce66b4d5789939dc6b152aa2e1548acb1ed7cacc50544a750129f5a5699a4ab342a4b90b38cc9247a942561b3b51e12b54933627321f536dae5b4c73cc93a242641b096b1e85bed6054d1581b28bce6aa6ca3c39bed925022f8afc11c2c9206cb4eb4ae12798386ceaeaa6ca1a660510718694d920950b305b591a70340533cf10d341b3b1b53 (by decide +kernel))))))) (s 161 (s 49 (s 87 (k 7 7 11 0x14b85634d64669463d57146c5dab2ab008b41af8b36efad725044f92a08f09745c6486811471961c245e2f17a345ba5c729cc321409afcd0b223e7eb54f19023330db759ad23c259c744f0239643 (by decide +kernel)) (k 7 8 12 0x13f48f65f7b6d4a89c2267cd76a975db8444ba42c32c4acc399874b279b4ef834a9aed22dcb6db6c35bd585e28e469398f351b8559020911079a161956051f6893912ecd5d8c32aebd576fc59444d8b0ce1110ab90dc2b6216ac21ad35c91e9cd17caf5a7c12e59ae4fbe1341a1c51b64247cfeb4ca10f73db5c4a3178b43843baf49c8d7223c8d72b212c2df3441c20c30dac5c333c666eac04682670813012f09fae1317a9a4c61a199ce5868519ab035a45e15968d93012feb35acb44e72e5b2e159613701f1d4410c4b22695dabf7b5ae6cac38b40d669421512e1ea4e806cb688121fd6acc968f10a2f804b509498cd0268cd1f0d44bfc23acb72630b291f5e161b533fced4a81ced46b476b40843baf6b (by decide +kernel))) (s 117 (k 7 6 10 0x35b9cb55607338e89ebb4d98f13b951cbb1a3440f68d6a538430276348073daed456b982d4a69b79ba1516f980f5baa2d72123cda2d124e6db449eb21d0e36d162ed71b4799ad80f5ad3 (by decide +kernel)) (s 107 (k 7 7 11 0x9c812b1720485f27f81cdad36a1e9b40854c46d0b1e8e36d88dbcc4222a1c6d5a7d5d8d1a7ab057e2bd5811dad4db43224a634f5222292949ce3276b0276aa4560738da4f80f34ea94235c8d146914b361c010c50b33cdbaacdda6347ae87cbe48499e82cf334991324a9b9643 (by decide +kernel)) (k 7 8 13 0x6e416d9f38e5a4f73856aa58516982472037ca9743b5a2c3f1429ed68b646d0c96b9647b0ef93570b6095c2e91699cf73ea95eb4352ec68368390730f3cc00e6a9f361d2529a5e87164bb96669daa5b1e4e94f965a2d23a826669b179b1b443a4a528ef3b5647cf49964892a9295fcd72c098a334811287cfc693086e59e647102db2669b1fcd1e20209aa48c61c8d0190c1607b40596a3a1c8d72b125ff6810d0d36159d97592db032661cff6870f2f4943e73960a35a6cb46ac0edb2664577fd1db63c9d90ab0dba4a4d0d152b81e8feb (by decide +kernel))))) (k 7 8 13 0x154d89c21a7cd955994d954b84d225d216aa6c5661cd329c1ef0922366e5e4d3e5a912b279b2ab212ac9e6e5ad7b9a3db6ab087092a2b148e59ed0a617de996221a2eb5a027b590d2cf2cd33ac5b953cd8bc51ef20b214d59aed05ba0448cb2c414c2690ca7adf6e5330f9a1769b64ed62ee9b6f569ce468b03849bad1908cc90f9ed6b4f72a5e01d2509754df1b24aa703447236cf30c36e8f0986d0da55c0d81e29d7f5e0d9a69f16b9592b3ca7934af05ac44046cb481d6b58ed226959272946f9325ae7dd6568c8692d11a50e899e4dda0e0f784bd1f3c78a944a3ad92db4999b3ea7aa6b7c9eab9c4133b5cae79a6528869540a2db6c2e5bd724cf2f43447e2d17167942cae89a8d6db9433b65b44f4940e62a75a361b53 (by decide +kernel))))))))))) (s 139 (s 97 (s 91 (s 135 (k 7 6 10 0x790da7451ea533bcc54a874f52ac2a013e2d16cad0213ed29d9b64b685078232da3c8acd34b37e062e070ce971ebc59924c99c76894a2f2a11a5a2b535a334dc2a0cf5727c75fd743 (by decide +kernel)) (k 7 8 14 0x34db9b278064e56c1ddbe0058f6a3d39ac16bd2382bc7bd09bd577368697693205e202735b4dd63d711b8217a68f1735ff39cd5f39d2f1d6f358ceec9f4d2a1e4b90c0dd9b8dd29ac1ccd902b22f80375a0242f35580237a6336393487466ff22d00d54474361aabe5c9965f58ad9556eb55226be2ce9ea4e8ac8ca920153c40450282284408e6ecd73142a03c1aac508058074a241f8d79a799584fbdcad603a188d422a48548349b9ace6c0fae56ef1c8093347900e9d57c58b3e4aad967135fa466f1603c9f2d07ef9a72c66e94d50d6b69a641642034b75a0c1791cd744d46b9110a8d1d49d5971941d6638a3008dd9ccd1e4063d73d926665ea991d16baca1165d9951c7c598d36cd902f8a328324cb7258a13311d0fab (by decide +kernel))) (s 131 (k 7 8 14 0x54dc4419334d07dafb76ba1e4d6739aadd7102104ccc982917a2ee9e3c8f1334bdb325c7c8a2a1e9764dc6aafd7a4e374907991192769caaf24d0d2fc99a5ca80ad7afac8990ef6def4998ed1dbe4f1e2267a58edf618d43f1133fafd6282388c9c2d87c54b92229bac8e2e15c9e9cb33a6e98273d2a85cdd2a27995ac1d3fc9e8dfaa9a8eb3faa18e4096b226a31da3b4e9b5e24dd8bb960b3932c81877b369bf1b972d6ba9aea4cf6b326534c876f9796224cf6bd2dc9eaad1a9125649a061fc54a46d153060e5ce29094d86955cde262dcb3a62356f3273c92c5e58abe4c99b5b935583dcfd1be455a27437da95b66439eb5a8e6b (by decide +kernel)) (s 136 (s 71 (k 7 7 11 0x132298afa81d115750ec5b4d3203f5822059f24899d305002f4c938356803faf15e29113218289d06fde035182a1eb2c423eac069371cb724288e777d7635140b311aa0c9ce7c8a1ce0574bdef9189fd7a3 (by decide +kernel)) (s 81 (k 7 5 6 0x136b3d59a569a314a2dd195311a44c9dac46b96c5fadd4e2ef35a7a94e39643 (by decide +kernel)) (s 61 (k 7 7 11 0x1a363864849141d0695311bb7b162cc54a8c4a311a2a5c22c14176b7a674c1400449da5a0b38466b120c99a22c8e11321829939f6ac444b5da992d3726994e02912d64addec80bef162a937d2dd488c9ed7a3 (by decide +kernel)) (k 7 8 14 0x666524794b93d1f5d6774f85bf5cb355a88510f59a2d4a55ab4d06e8e39b4dcccb23874dc8e364756ab616b1355aa355a448e6bb6f8ca95d5b10b3c9dd1329a64b7ead11b0ce669d3dafd53bfa9533272ed4ea16cd34ade6bb216e16f45a6494a1e6086ec97a6c9ea72616534a6ad6f377895a508b1fdba56fd5a74daed66895924f32f1698aeda6e9551d75da798af2aaddf1885988dc184e4c46e11175744c9998d59a5b4ea29d97c99017d523314d7996db6edb079da7d57a8813355653ac7914fd5c9d5216988e32593a8a6aaa058b4c06735950f1e08cb6c0d9529faeb765967698eb02c15db9e5c9d445aad726163358a28868329bab594e9ed76a9c2a2d3ac96d819d257a3327c93a393a9414d50f4e97a906b93c2d16bedde25645a2d45ab4cb274e590e4b (by decide +kernel))))) (s 151 (k 7 8 13 0x1414e9b2b53d4950832f92ab4cb6562323a694c1798ab5887982dc255aa0799962a21008d3ada9c247b9d10c46f17f7500b5d9d59082dcb54c8e2a2d5b4419d86da247059da9d203a63fd27c75f1de65b58a89b9329a4ff7221ed719824169629a213faeb943e0b7996d11a843afd60b72d554ba50894a85dd87582d9119738d75705b2f16120e89a57e9a516717444016995148e66b57ac17d93ac070b792e4e2e16e178bb7b910d065b6524c32e722c6ac16a076e41c7d5ad3f48cd321ae2c8510af17658ba216ed3788e9828d3b7425110d078bc7c0a216f99fa51e67e886e9fa3a6039ce9e5366b7da75ccbd4d1723d1b1c3573b50b3e4d6750f1cc16eb3266c375815f5743 (by decide +kernel)) (s 146 (k 7 8 16 0x3b658e3489a239e96288510e52e4feb1584914569411a798a22e6992ad752e21d3159252889faa5342d560f1449f572c89a5079fafde2cd242faab4ae6ec3ac99d290d8e6d34986ae4ec955ce5cbd914697636ab1e5d8c590dbe6436b95593b16744f56bad91a1e9ae58bc7116d97721026755aa64713ab8220ed2664324ad1c9a8fac66d532bb2b3788648a2b6260b509eed3a573166493ae414028b36dba3d2c09ca40816956c91182d8ae978929c2ab034a450f389bea4515faf11140ca6904a68364c5317acbb375d084c92b4ae67599371b0ede95a582c80cf162cd5547995a2568d06b910e0b15a216e2bc45ca23a67921f278f2490e8ae98e4eb9e4864378a8859c56eb4487e29190d21a2cc8688d2e1807464f4743 (by decide +kernel)) (s 126 (s 71 (k 7 7 13 0x69a649ad215d6fa433b65acbb1ea07d3776ef1a9f58a8ceca986daeeec423160b68b1660b447449dee646a4df0311a33cd660f09ae3d68c66e948c86d1761b01b5dd529ce46291fea8f5c537591c5aa53bc819ba4f5c733a7a36396916759d2efbb372b484e8bebecd16964359ae1aad46b83d3132eea502d5376643428cb15e49134a21315a2fab (by decide +kernel)) (s 81 (k 7 5 9 0x3b264ecb5563b0cbf2e109fcf8b65e211bc414f41532daecdbc16bb1cb62c46ad046b9643 (by decide +kernel)) (k 7 8 14 0x11426b741b15a1cf1cfb24741ae4f47d753759ebf58568352b4b29a64b796ddee236199d36b4c88d56664e58cdaad24ada6bb7e274e16b4dd2535585432e2c925376b4a22d16a5392d0cb0b1fd94d5bc46cd0e9b5aed764d12b05b8441698aec99ba5093436ea16535d2e5ad3d52b8aca69916482d32da9596ddae064979aec4af72547639709562115169e66680846a133a675a0d32ebd94e9da549c88694cc9aadaa71a84dc6f505683528cb4ba1ae43a4d6e959ac782c737660a84d40532ca9c5d0d161d3a88b3cbb05bb93ab0b266535695932ff6f56b355a744a664e89d2d625ada29af4b485b4c4ecdf6c2d623a2d62ba36b22f72548da85d8d22ca69976a84f8b653283e841ae4ca9858cd4c977d89a2d72766e374b93a0c9a1321813 (by decide +kernel)))) (s 96 (k 7 8 14 0x45a946972d56ad31dbf9426ecae76556bb3ae64ee89a664e4b97202298983643374a6a4684dd680915cc18a76604e1215d08ab4468af3b1ae74cb1723eca9705f266ab3ff993a13acbb34c81e4573a1baa95d228978f919ab8e3d56af3118aa5a2a4222b627e93571c588862b76688886e982dc2a123ae6c9cca96037ef9ad22e48d3374d0993354f12a40ae8bdc4216eb7a97bc0118305a02e884cc6b84271e2006c50b6b8c421007082d42774c6b05ae4ea0ae3b44715d53155e2900d152ac0a462abcb2eb548ff2a592ec183baaf3c5c11423c58a52d89d645406c9b2011423766eb404005b0046135414d514391d7305aa40b46fba60b46f0184dc58a699e2d448d09993 (by decide +kernel)) (k 7 8 13 0x55e2b2e4d900c185bd5c4c465b11578ab98284c460b44017a5d349f11d6740b91bae8ed30aeccd518c4cc807035555ba08d56cb4a66a15c13838b64f1db8031da64238add6a0d9a01aa5788f0e2c7205e88c5400644fd3740094c16f0ebcd7a6d66cc8070315b2ba0ab80188d101ae19446c4e170eccca2b25ebc869575ebcd56e8e2c96946f2269401c6dba60a41d2eceac46e9ebd8b88845705d53 (by decide +kernel))))))))) (s 137 (s 85 (s 91 (k 7 6 9 0x166b8e3d66b83ad55ad0604f346ffb93227d9801ee56b8f0215739d5a56b41933acc4d8e39ce907b95ae2d36b961fe12ac27dad18018b3 (by decide +kernel)) (s 81 (k 7 6 10 0xe7dbf921d52e006ea154ddc2968f1ea55b4b8830035ca40b92e0b8837e6636a845c53c5c648907c901c57b35ce748af39cb9c522cf8bc7c2974a1d4cd31a22cc280723 (by decide +kernel)) (s 61 (k 7 7 12 0x61ac4cca133284f6687eca1c4bc00d53c554d15298bf319b1c91b8d96817e4c16a0c536a1dc6fcf18ace6a1e32ec0e3f3c38e464ceb320ef0479a204c3407e3d5c3f93e5a18acbf0998a50864d068a135bf67d9b11f8258b389bc4e31f02cf1524a6d345915913 (by decide +kernel)) (k 7 8 13 0xf1a4f828c3af9cd2610685a6d72303cca6a539183af5263556860577594579e3d1abb7ab98ed244e290685a0d226ed31b2c563ccd26132e5d64e99d64cc565315a537698e5205c51b4c4520d0b15eb916bb2951336cdcb4cab0d31417b867593a675a6d5a39191d136ed565cb31d4c79993a9ae08803911687086b9643569eaf50c63ceb29b508f4d4834646858ef4f9b4b5dc8e875c97434c83b4d5c496b32268acd627a3589a5f9305b3350644754161d2cce342d66a0027075a0d5dae58f32663b6f8fc1dafc3ae5596ad342e5415cb1e62cc4b (by decide +kernel))))) (s 91 (s 120 (k 7 7 14 0x6986350ca1254027ab618e465b902647b4cab22f95b035c857524a6a2934cab0098734da55e0f4a6a396a5d85419d9ab88e7f429dc8d68f948c098b369a64b2ede7d9b125992558d42668d972b66b69a0416674c5608b350739e1b8eaed215f56810d4e9ad6ac6a5cd47d9eb166b572cce6b8f2b2e56cd663 (by decide +kernel)) (k 7 8 12 0xe96a4ad2a689da3223d82a9369a81cecba652be9731cc148ffb404c5982c4de1141cceb3ed3a43c91f6c90076454ce9d66495356697209c9176ab16a8b419e50fe22acb29aab452b60764c668b395a6301a2a9f0e2cb59ae20bc937345a0d5301f2e301c73767f90231a0565fe458035c80a2cc6fb2cf2e65b54972a465be481dd9b8c55f9d5e0eb6d6d7198d7165bcd721502603440a66c880037c971c40b2c39d664933604801ccd1a3881659d3dca302cb15900331bd3 (by decide +kernel))) (s 73 (k 7 8 14 0x92590e62a37bf28ac996d020949208f9e23c82eac934424a539593d5a22d1d3bcc9208f982a1c4b730598f11e41756fb5cacb924e99c750e850463457924b23e6b9aa3841d5c737675952bcd328bf4c0db2e8680e0649f62f2c8b98ad054a49f8b3edf1884b71a28f20babc1ca89124eb9f0c3a80b2703150ee2a2564db6ad1d3bca50f986d9212b6e6371de4afc44ad9c0d3e1862ee8b9a2bed3220e4a0bab22d66c978402b7c32da241ea89764c568120a7225d0da6483277942822acf9de68fb2f4cc5fbb8c94b9966080f2331daba9971e6d9f620eb305f57858664266420c78855de56eaad5933a23d596508c635bed4390d125249342a2f8b (by decide +kernel)) (s 61 (k 7 8 15 0x3db5c046b0cbb08929ae52f65c24a7736b9a3046910d66345b65eb21cc268b3c5b2f590e6cb8059b17635e86a38b95e60d968d3d35cbf71a22ce9aed6276ecb5e9e102db08b31973a5ac4ac5da45ee538c4b4f156bb1a59224a78d93d62346b319ed1ab2e8a804859b2df0634ae071b6b963629f91c7668fa5c2967b517e7659ed7a018315e0ff359167880b660c5157859f3456541a65e8068f9d9507c97187018d6cacb82cb7e60a4484d95ac27ad2a2b726880d4a522d1bd28950ce29c0d85b2471c0d01bd305c0e5064943807104d4b0b91ccd99a459a6ff705db54e12ac2eda250210f039f24e81c6278a77be4876635e2a6508146b41c0d4252c53a4e26a475cf8b (by decide +kernel)) (s 79 (k 7 8 14 0x7da6b44b85a1c9278aab5f99d68a81969d745ed501d496fb4c2d0962b6685924df69310efb49875da9d4966b7f24dd68c625c2d0e493c1d8cecb6b0d3ac4a0a48798a457e6eced7ce75258b24e0bf225e0db2e4e781b346452eb3e315b04d5e160ad48b5295168912920d7c58ad8212924d59715b24726f4c9760d9110f307c5226797e51731b0d924a68346a843776a1cc64cf13272a444a21e4b42d5476f81ad7281c3f33ae868b2369f311afcf06382c57cf4565c86c03a16724e398ac5250c2e4469120e69e26795266649242c16c5ecbc4359d6799bcce0b459896ab00e9cbe2c03a1216724feb (by decide +kernel)) (s 103 (k 7 7 11 0x1655b9adea4e62358b053e7521659624276f1963c798379b6ca2fc9ea326ab64b5da2591674f3335f51c11abb48b59a83c61744cd48ab6a0c2cc9b4dc0443942c2e4b318edd29af1bf5828239aad00cb848392da9ca9f30ffb43860f8eccd6c372241a7c30ecde6aabb3220e71ce0b (by decide +kernel)) (k 7 8 12 0xb243649c12e4cfa930ab489a3359ab940fce2b42cb691f0358b427da84aaa5e04936a7a9d4a17b5bed059a68463a2d9516914d3357a71112162a0b4c63ced588150888e9c93ac8678f2260b4c643628c12ee0b1ac150b11e211d37da3c4265763d249b53c478846354c882deb651bdd884093afbb1e9cbc5094bce43b91385b0b779897b59abd11696d62d08398e4a8847ce13a912dae333462c26f1216e4d69828f0b2ecdd40597809942719162afc521c80f07793a03bd381a743c2c9d15342e2ce996d421e32e0e23265b4e80fc52588d652a6f48544cd5e8446af419d9a92ec4b31d73 (by decide +kernel)))))))) (s 153 (s 91 (s 107 (k 7 6 10 0x34682d11e2950eb4c8d0e894d151c4a5f14a875f254629d34a60305aa5f14a875dd3549653822f9c5c578a55197023cdadc43c90c915f2dacc33d67a3 (by decide +kernel)) (k 7 8 13 0x2ac508d7a5030534a6d031ab301d0d3a2804c68cc16d0510a630a769f493249747cc568cce68de63541d197a5827234cc5597553a6aaa396603159659705b82b3f195e453002cf5682513e5182d515400e1868c29c330519794614d34c3329b43e2018b36ca31b2ac0198c54e8ab59a3fade6d1c186e0bd379b17d93fe60b418a8674059bed2527dd051aed06298b2a3a70a005a4b15dd2c98b3151f2d63e8f59bcda0f3459a8d53a694c17eba678be5af4ff6fd1d9eeda198da9ea9900d3a61b4c06d30e5f4cc9d6a09074ccb7aad43065ab538f54b233a6ecd769e63aca483d65494598555107fee65c25e8bb7f718ed53725dbea7e91ffef33a74374d2da1b514907bcc52928b75ae4862cf34762d182d03a70cd6b (by decide +kernel))) (s 103 (k 7 8 16 0x31782304e7bc64d6cf3048d41754d133b5fd9a4db724b35a0951b0c73478d202668a8ed44a34b53e9c10b33c8a8d139d71e8168d20b51d8d4e3d3a7eb0a6a18d940f54a7311a0482de8e982404375dad4c268567cd062b5ea0a56eed6a2733c971eb94b520b318ad95a9cc16c172b5eb3a7296a60d866c343343ba3a72b6e82a0b167159641c2419d1a7182c120079c3385dca9453c20ac15e1d2ed6aa083958ee07062943c2e292da9c8f728944a9c976a59adc2c95124494a59ad14500e19ba45874fac4b (by decide +kernel)) (s 109 (k 7 8 13 0x2a6286a40888518e0b4ca246b3af9261c8f3436ab33c8e60743b0dacd526a6a845d0d1618a1f24f90ce2986428090a4334cb918227f423508a975f16f356892e4cf84931b0db30de55e69950c89b0d62aceb735ad3375a8d06496ca91e4f9acd4988d421a24b933e08f14a875b6518a5ca74b5fd18ee9ca56b530c6cfd7164951a0e18552604a55ae49cad00aeacc209aa16b3ae4703608c05f0a63ebe53a5ae4a20ea877586da01b6820ecfb6461ad7a3 (by decide +kernel)) (s 73 (k 7 8 13 0x95ab54140cdc2e768f2560bd498220841ea4418ba7b95a12e5718a788928e57ef863538b918d72b3de56e99cd959e73442919ad35bacc92631c91335af50341bcdfa75927a226395ac4ba2e5619ef252395108319b879a5e96b12df9ca88a532e636151c9391a265679b001a3341a94b579baa19a7558d4555ace9924b6a14927827b2481324896e4cb2d91ce17f59111215ad18e2b (by decide +kernel)) (s 79 (k 7 8 16 0x2da8086894ab91e90c82427190272c118c894a258cd5a02fca63220921321a24c4c976aaf981238bf98ac8e21664a014947198004d1b90bb63582d1622746e40db65d116613466ad117a37250d21b47e2c2167ca04d1b90c12eeb36c91639192e4160e6ef24425db1395ab4f360bf9de61bc10b379b05a319a15d5cc61b5c9bb38ae76c12110d6272a20890109f2cf24904ecd199255746b355613c4115aaa081d65e6a0c8984d16ea0f825da90d12d554a79ead7a3e20cc74582d168723654a1bad0970014f90dc28156b35ba1a99d60ae45bc0984d3be78802f85a5b6d9d4d6b31bf3 (by decide +kernel)) (k 7 8 13 0x2569f784ea284969cad862d7eb6a863951ee43649cac170a90c11076bb22b42d1994d5a3520a1812109bad01aab4b48acbb649d397200d1f303549c8dd9c31487a0d1e75941c10cd5a12fd6926a9a30c6fcdeb2498d49842e26951ea0eaaf5159256844d66a90686341da913ed726a6eb64452d724c26ad2904d525a8ad94c6d15321bf4b4f589745a0d307cfbf06c83e2d769d2a11144465b0c22153466aafc4676594bb6ec9522a0fcd6bac9137ad93475a36518a444636ca336b41bd3497e5d9f8c79150d06d105be8dae19c2e9f730399afdcc7aacbbcdc988d01b43223a6b5a2de3d88169d311a6322635813 (by decide +kernel))))))) (s 113 (s 77 (k 7 8 11 0x19ac192fdd0b75b140dd00b1575a34e4b5da3491d168badd1586b342b4008e7a9811463eb7ac56c13d728508ba6d35868f46b0fab2e1b2d1231acb33c613b65587ab4492745a2d42df6d65cb30f5fd3e5b0ca19c1bcfb5682b15f5b07270babf524dd558449e61cf5303606a3859e49116849239b0d1a575931015468237cc0a592fa91a2c22b2ae16174a9b23e1a2d5608153a31f5d2fd30c0763 (by decide +kernel)) (s 117 (k 7 7 11 0x33456b8d15ee0589eb35c22052b412acb5e7e314b8d1c580d4e32b15f319a25b4d4a5efc279c25d579f8c0629b511967c6891e55701b071e78c068cd16a50a9012c4f0b8849d55347c598d10e192e2cbf18d67954be48515537c8d11453f2eaba636a9c59738799f292c51e3729988cf294406bfa8f33482c10732035b8e2b (by decide +kernel)) (s 147 (k 7 7 10 0xe5f07b6290b87422559bad0a635c291ec4610a8b158aa3c11ed31bd60bb43c312a8dd5315a168376ad4c745da8f0cef5fd34494ddad14c7ca993ac725482c075cd1536985a396160c260a2b56643 (by decide +kernel)) (s 57 (k 7 7 10 0x8912ba6885c48d92b5ebbdaedf45de592fcd36c5695e169b5c82a591a45799fa91d8d1e0ab15a3f503a2d3349a00462df25482c36f022eb980ed68e89425a6896255d085de40895bf32511a7d49d08ba629918d614d92d9b2caf7514c9ecb45323001c0e96869334b4561acc5640d341931198daa387cc801b28d04715a33 (by decide +kernel)) (s 157 (k 7 7 11 0x6d93d9de8d25433c0a2fd794c75cd66b8026159e01b54925e4603566b90ee79ae2d3a54aef2044be068732caf243f169de4e9cb21ced128abccf246fc31e172a997a4233d739585a62e9a3237e6b3585d75cb8918d614dd68a9d759ac3cbc18ecb59be1841e2a76f8606301a33 (by decide +kernel)) (k 7 8 12 0x79ae78dd0c3d6b944035674bcb6464cc6f9359d6689f91cf0b5c997d642d91a1f9f8dd164c06b0a639b089027af390eb869b11dc8573d6c5728806acc7284836b9a250bc2569b568e443c2f531500d362b823b1a948d8c068ce93455c86e824b35c456ab154403566894dbb5aa91eb8b4ec69072d5629f895e169942aef0b05b435b2d4ac29e8d0ef6484028d1992ee59dac12370da745673b487a3ba89aed524d3e98bf67804d2b6ca309bee4280a33fe669b0049e6636ca309b94d1fdad33cd72b3a2b344035674ae3406d1ac133d730a61b436ed74ba12b0dab4d9265c1678c331a3311dd8db1cbe4d159a201ab37da043cd708685a6cb6292bc2f95180a0068b6cb45ab4d1a3325de13 (by decide +kernel))))))) (s 105 (s 109 (k 7 8 12 0xbcc30c7a5bc5eaad0c10e1254e61a74a9c008c5c33e583f67009663d4eba5a04e5601d01e069d48c2b25bdba57b58625f0d599646fa0a4bb064057abf598de6f10e706b4c16b065e242f6b0a6f984b965b40884591272ccb4c99271550b5a6234a83dd3334d544217b5e16e974bd20dd334e0e0bad0014e040d91c4d7a41a93b5ec92d7a2ce86a81630f55686464c46c3796b96f1876a3c4144cc74b84162a80e5508332604d6b (by decide +kernel)) (s 100 (k 7 7 12 0x9aaab5bad41216ff4a0918582d2da85232ad49e2952f813569a944e1245879a4898959c246844d4d956b9260baad4f7295ad4f3dcb5306bd485af195a8791e1734e2b24925a944d9492ac4ae568739e63943c85bda80072879185cd3c647a64616ac42cc6e930ac7c951390cc0e735d649088370c3787c97123c2f322c38ea110d869d0cb5ac4b (by decide +kernel)) (s 118 (k 7 8 13 0xdb5b6c3159b5b66e969c314b5ee568c6ca9c9a212df6ab4c92637adb2ac6da74cd582d33560d4cc6e5a860886bb52230cac1a9bd61cd9655eb0ae0a4509227ad06a1775f2ab08a5489eb9dbd4de216b5813051e73372d4ba5ac6783c8a6ecdd445d254420d468b3c926cad193d2c1ee755a9eadd6c3408b59172a15da9596ae745ad8665ea9de602f953a1115590586e75810c9d64c1d6978a315b0c298ac51d437acc03a7671961b53c6788b3c1662a043261b6126361ad695c24c84f6b15ea8138628c6edde0135af569e64e4856643 (by decide +kernel)) (s 94 (k 7 8 14 0x5350f22ddb253c61991630fa13db53dc8f76a1118de68214acf1420a6391e115d6d91df9d16b4584c20f733cdb6c97d5cad9498d06cada2775a0d319cc689892d7a592b2f145700b33c31fd6f3558835a9c256b950a6c332f730c03dedfa3382ad30a709426073440f329ac5bad4045dd7abb93045d4e55584474ed55845bcd6b0260b4e68861aed4e433e5867079a15ab375aa7c0eb48bb541c5e2a0898614f536c8492fcbb78ea78c93c396b5e3e0ea1be275c5a0d13b0da9a5659021d00d909c8678375323954e72bbcd59ee4c8b2c008e5dd6f37798891c6f76b96f009ad643 (by decide +kernel)) (k 7 8 12 0x748368b339b03eb6cad5d4ed6a71cd069895a6039810b6ad100cd02ccbc2f525500e8c7570dbf4002ae96859ee6d264e585ba5c8097586d425acc9de654799d6964395326c915d65b7c19f132f0bb5309c22b562220270932d6b7cf9e790b1ccb6a60af36d78bc044f982e44c30a62378b01130566f3613c5e02260b5aad86604cf16c1a9a570938e81312242eebd499150689cc2f06c84e2b3d4ab18816f9e0dde11671d424e6b590e2b (by decide +kernel)))))) (s 161 (s 125 (k 7 8 15 0x1cb4cb0fc5320a60a5b7ebe168c09a144604d46053a992ee59ba49b9af8b3c09974603628c3466834c7d7320a68b3c8232c2f09ba6930d4f055048e095eb6cf0c9f996d9e78a2cd4aa2bc2eb267f299e3585375b23c59ed902f46a579a3386788df2213a80fccd58456aabcf4e0d123c8a6037830d19ba46936d64cb6185341a63ebced4ac86a4c451978585759258a46653506c17d37aca68d6f35e6fd16982d1080e9a53e5b0f130d074ca6d0ec7493ae1ca059b142b305b9643d4888a32eeb9525ec72870c773a7a93a808b60c70c4af5472ea1523a18ad9ce8e9da9d43321ba882a31a85f00115596590ae92277daa4db30330c332d6b (by decide +kernel)) (s 101 (k 7 8 13 0x62d1224cacb3ca861ce5850d3067ce581d3a2db3844c953e30e999a796c16190074c59b292f58785a3c266b54684bdd6c80309cb031f2a8ccbe522016dc1d08ce26a8d0acce9fd66b646865a943ee13647a20bd53e1ed562533a66b4d698a666b4c6148ccb0aed64e7c258a8542c08aa7c32d19d2b2409b658f1e410731ae14c94bc55174a2ce4a83a516cb047ce96c148d29bad8a0035d72028ba5a5b14e464a222809a3b1c333cb159d555743176a7ce8be98e40879d122c674d6b (by decide +kernel)) (s 141 (s 135 (k 7 6 10 0xf68d00db4fd9e1bc26fd2d3f33ad154813ecf16894f00dccab3c8d3abf319ab5478d3d37381c4d8a55366956eb5f9ecfae2b31bc298a731adce055eb3 (by decide +kernel)) (s 155 (k 7 6 10 0x25f081e6cb16b36d3107d98223007634f82cf188f141da6cb68918a5d4d5abaf1eb38549f839a620cf6d100fd9c6d048d639e1e1f839821ac868a8c448d634c93e2983545dd3 (by decide +kernel)) (k 7 8 13 0x42bcbae498db75a0e2a1bae24d941c576432f5867b2031ae14667b54bc729aa794562cc69c6d463d0a54bc45779f0490a20db315d33c44846294c32148aeab67cc26ee5690e00c61912e29d6c522af324a0e99de765b9ae13d48945433d4985aec9865003294198dd6a04a60a9096298ac59d17ea63d659a2da06080561b43940c7d61b482d649da5a22d0e68b438b45a219e6c29fe3e968c7f4e931b6c01059bad9050399ed4a1f3753e270870cde6d2d62217b42bead9c314b3c8d2b3ac804661b516c6416b3a7b90a19c81f3ebd57214319f09769b481f2199ad21898d6b32e07d9c16b4ccd6e82386eb4a9e30a130bc78694c95097b706a7ee7b3c20b01f2438e931853953a2d635ba41235de548614b04a05ae8b04ab7870ba48538af8b (by decide +kernel)))) (s 149 (s 135 (k 7 7 12 0x45520ca30e9c15ef6ff137c7cca438be98651874feb89b548a7b1b8d9524608cf3612a06b9f61570cc06c87a8231a45f4f969de612b01b17950821856cb5b9ec3ad9a55d2483d08eebf534901ad1945bb68f0c5521d8d6b (by decide +kernel)) (s 147 (k 7 6 9 0x10c778a5670b20b350f888f1c275000755bacec10aa3bc2bc407561b2c9d45391ae6e9ec8ee6b4c6175b578d350643a67cb796d72c37cb6b914c06fb2c3f14218b3 (by decide +kernel)) (k 7 8 12 0x9375134f235c5fb3b1bc7d568a7ea49bac3dd5375b59927798398d5be4623b1adca3cf3150319ab52341e2d1567098edf67d76346a896be2c99e22311525a4d2311d5740785badb4fb1062adb5192a7cc2e462355aac03b0de2200557f195207c5a11c8e29d8da21a4a58d4a0d3a62b11c6da21a8af6679959390d28d5f172ce2687786eaab5ded46f7b54bfaa4c335a3a61900e9c2fef55a25acc73932c2e6932866aa03eb3cbd2d67cecbac91d4f0c91f0b4632864540783e2c2048784cf6d1583da012bfaf4931b8523e23e0130c8021c333da3560f6d8a2fa60b7abd7355e3c40021ad60a0e2aee1378809a6d0243087758b3 (by decide +kernel)))) (k 7 8 14 0x106d0826cecd52c5680c5982da18565a2d05a635a42e1064010df68731687c5beda0a382e5426ad3a534fa9e195670a333a61369bc809bc5c2a7a8e0b1bdcb30cdd389954f05a14d0755de235166033cc573ce0f0b154b8bb2f09ae500095b3cc6904180aad8262be200878523c48f854ccc6fb366a0d4f0a6146407c5e2052dd47f5c2000a4f0ba506a389a844cc8f8b5513aaf16f9e25041061b441d00c59dd62b45c50b07a20dbc58b3d50228f556884043e789371651c871973e32b4f92a0f804d5619662cb231fd33cc0e2a9aa381b8b6864345407ccc196b5925b6ab168868a2a039185a2a0aafe3e059d974a9c24714c56cfe4c001e0c2b (by decide +kernel)))))) (s 169 (s 125 (k 7 8 13 0x26a3106a5183490bbd92ed73a182379db8585309eabed929e2565941e0c71941e24969913b57a5af75f8dd03ff34d1513c7c1d133e49324b6489f4c6edec68f82630da9ead11692b684f28f95a3587384c825b2e12c75a739a18ac36a694f13aa2f8f8a1c6528c34ae72136e9698643866f36930c467e9b5b1c3e52ada9f2e805ba182072eebc1a0b5d89cecb17ae93ab686435ace9b65e90f0b8f1bed313cd66c51c4968b9941e3e1c7097a0a553f260b442005a0941886a7992a718b7792c89a254092aaa6b59336ca3214288c8670a0f044e938b686b5d9777d09a8c0a4332526ed9a26b46a62b1420ab16d10c6b5b0ccb (by decide +kernel)) (s 141 (s 73 (k 7 6 9 0x3d6905c850c67c35ab9404b15b8dd6a08aa6615ae428890a59593d521c6d461f38660b6c8ebc290d7263c4f9ad74343baed623a78b4f9b53 (by decide +kernel)) (s 81 (k 7 6 9 0xb37cb32236e22c510a667b41294cf9a2d24692883cdbe419aad95456e30480dce1051a915b67800521af8b9565a3475bcd6a457a3 (by decide +kernel)) (k 7 8 13 0x4ad4a5a1e56b34ad1683f669da23d8abf724b52c72b68bb26cb68996d8a2dacf2947a5a6cb6c3d51251a9873d5d525dce42b3cd8ea7d7ab66bb9313535c8040b598f06bd2714f9cfd3961619625668b438e5758e538b590d15c29617ddbf5c66eb14b734b36b9db9acd6b8cd9f58a2b0531b53d1e6d75a234bf2e490d02a9421a379b7364d67fc0de9415d0fcfd745169cf36b734966b82ab2619c20e649462968ecba4e2a31f96059b2d1ab01cc562b4614cf688d4a73b668828b3e70ced51bb2603d683768c2d517ab46f06b2acda945aed6a5d3d61cf15e919f7dd0e56b026bb618a7b2dfbd5992dd70ab590de6dd2d0279b6ef2b6ea4b95b75595ad399e60687acf6ee68185aecbb19d3 (by decide +kernel)))) (s 117 (k 7 8 13 0x6497212f44324b92d0bbf4ba1899256861d9ae7c68ccd3e93ac11e72a422fe0f4834a639eaf4443a2a042c729c9269b5ab82812b9e7459a418af10340f14dccf363b5d82a05c878c6fa52094e76c93c5169ceb2806f46053c7c1ed1af1b59ed4a26da2e8765c336497215681c11ae590fd54177eb20103b3f48d14900734a66902102ef86d204bba563c698f164166f968c3982d05e380d03b31ac1468622f051a1801acdf2d1a330531a0688dd1d035e290fc705ca445ac1e9c84c10506ba2c57ad078346fa293e76a9c6f4e7bb5c86f46416792e3d603856cbd07385dcad753219676f9d5e78638ae76877ddb64f56abb6c2aea663b2ccb (by decide +kernel)) (s 149 (s 57 (k 7 8 13 0x550eec9026a9510c8e01f0cb2502f0014eb4adfba0d4211afcf004c5324f095d0d507c32d19a2d76f8360a478c1603f31dafca51668f1a57c945f241238ca9f293bc0705836587355b2b22832c6bc1a9c91099cad48cf804d36fad5a69505a25b87c926434541093e594934dab53cd56c8c92a874583398747bddb9d2825cc121c31434f4416f981a0298ae3041670a0d1d9763 (by decide +kernel)) (s 73 (k 7 6 9 0x1f694df270f1202668a82b354df6d8a12cd5499ca9f2cb5ac962929ebe4eeb8555b2820e639b29074e76c11f39da44bb70b31aad1f1010590c2b (by decide +kernel)) (k 7 8 15 0x19364ab647c4bd686259a6d3dbe2892b5a6d36708c763ebb51e3104d4acb3b5ce4c70348615d2e85aec9dad1687087759a51ba2bb0c3d61b6484334ad0c516693042c6b5fedb2e49a26d5816753458a301b24f520399242b1267243e6fb6c18c7fb24b1a36a68b600feaa5e11ad4672a7cf2596137da60720e81ac39c3c40129d86a7490db6059a80db634642eb9543e55eb35a94d92612bdcb506f5daf5a551f7245e1073dc8649990c2b82fd6c5101e938452d06d03e58466c9b2a4db353f101a2c959ae74233fad36a52dbc6d4678b441de76a53566bb606ab3218571b536caa53b16cc1e22ae36872c6718b6a6391c8135cbb75cd0ec70b6086b59d3 (by decide +kernel)))) (k 7 6 10 0x690e2215647cd41e68f61685ba83ca50f9c3394d9289498ccb555ee4941f8d01c6d0ac92a455659d3 (by decide +kernel)))))) (s 177 (s 73 (s 141 (k 7 7 10 0x79ab96a6b96ae74f520b446cb496cb81ded12ec9ee56826ab16ba9ca618b5a5c2b96b321aed560530b92e442b29ab598ef3243ca31ea698650b3db059f34513c095a94d0fb3758094a78a8c7a1180f144f098d2974c125ec314bc235ab5896a3 (by decide +kernel)) (k 7 8 15 0x2b648254b4385123a60c502f362b82e66b55d3edd674bc52047bb68903f53e4568305be5d3cd63ef97505c6d1143f2c7323d70899d2e1513d4a51544743acc37baace1705f8f7214c2c4059353a5bae4b29a6219434e943c4002a50c11a8d120c8e48876309b435404d007ce199ad5ac4bd2fb2e1b30b5ce16cbd2e26b8e26270b0a1cce925b2d08ae7b68b0bc5a2e2ec983143dc26f1416cb85e3c5ae3d096631dad56992d0f0b0524b4c96031cc16a9d24b8ac8639aaf8b25c2ad3ed5a0035d120da3a534182766d16491ac4b51913 (by decide +kernel))) (s 65 (s 125 (k 7 6 9 0x5ac31689e899b952f5705a4544e8253ac95256dd08da0b58cee56dd2d5aeec74bc445d5c16915133db44f4c304a32eac7f4e523b54055d7bb60a81138cd855a1ad643 (by decide +kernel)) (s 117 (k 7 7 10 0x19789432f15013db2d0e2519cc46a126509198edb2a2d9543d7f4c7688b223ec6fd50cf235c5d8d7a43a8c399e5c11f421608eb36a0f8bc54694e368d512269365cd55a51a1e160a4924031cc14945643 (by decide +kernel)) (k 7 8 14 0xecb892ecc4d71a852c19208466158a57c641d62b44775faee6eb8b516705a82c8050f10025fd7eb492037b0acdb55bebb1a401315638674b0b60876368b8b19aa722e281b60876cec6d881aab6321c3352f162912544a70d3294b0414bc63680ecbebb0e900ad59c6d23c15e089245385468cde6c6d51a6d4a1178a94e2da98e696858e92435af4b1ca9e8cba3da336d9c31597427bbc9d6e4c79ccf6bf0abcaf1216834c6d2d516bb5a8b574f5fd3cdb842abaacab118d4267b96a5d396cb6e965f58735cc970157ac962b25107514b98189ef92a3e887633618a7ab3556b12c328ce5aacda88ab598ec64b0db3861b670c52c1ba557588aa2b567a91c88eeb458a5ac86c3 (by decide +kernel)))) (s 57 (k 7 8 15 0x3575bc1e3bdb1a0d12c523bdd65331ded2eb32a743c68e7ca49f379fd76a891ae88d6fd67b50f81b45fd314c904a06c1097d335bf5a56b9faf1982088a1216715f96fd28ec7036c40d5a7495a0720b4db4de32a4125054f850eb9f26458d3e493f5ab5d28f905ee412a76321e97bb67387bccf2d0e0cd4a760a9ae44ae94cecfb5598a2b24fd2562cc5229bc9564cf0879faf5cd2ec9e2d168dba3f0a99e46ac57129c33ca504ae94ce3224944ad467924d7344a533cfd2567ceb3ec7e727082394fd5d3cdadb7cb2a65aa3ea709a4c16eb6b99f34bacdaa73a4dd394167cecd300bd664361e2d1d2a15299a49294c334a52864bb34a0d4a619ed4a82fe9ce5d4f8c309b750590fab (by decide +kernel)) (k 7 8 15 0x6da0b76ba113649e9cbd6e2b7c9082df15283915f0a1708c6e33da136b99734ca15774da6129bed30e4941c1af8b850e395774da35acd4094d470a1c5a390d025eb546b01df758bcbc683438e51590c899a6c07072349494a5762d772a7c7c970f8459a5eb0b8dbc59ed95b7494ec28fe9b2e17128a5e231feda1caad3f5a33dfe50c39d734584e86b41b4311bf855b352d368dfc2959d670b864f47bac87a59ed43d9543d74a87d2bd70aa06b0e64350f54f09582546e6e9a9c5d8d57c452b2b244e15caeb21f57499521ef711a67b3a5289faad315a27426290a67798a71cad0d5ad40e7c59f396d894873eaf1f68ab1198437f89bcb48756158cf52963e8d4c99e2d72b295cadb1aedc2ba21b96c3 (by decide +kernel))))) (s 81 (s 201 (k 7 8 13 0xef53204866b3703892d65d7c92602dd0a2c681d182ceef6a93e716805ba3798650efb4c00ecb4317c9d0a08715f306cb415784e148f0354763692a009901676340842c68eebd2dd3602be14a95233c5464519e134870cc46f142b910ccaebeacf68d62873c521a50287709b40c64236de46b8ae2d3698205ccd38a8c32f1487d58ed6e68dd21c466294d47acca69829a638b29a60b9ba7abb1bacc268cf6a5147a588d42452a6f43941e1298315c36a8d56e0e368719204d2b8b9572218d60ae7ea4669b52ad37cfa653409908ac59913 (by decide +kernel)) (s 141 (k 7 7 11 0xe4b6400dea3a1af9e23e6826619051977b1674946128d69451c3365af44a74606bb57afa719105515634da60f80a8d29b530da8dc36bd7c9515cc56a81632759d8e9529dd68b147c9cd33c79315a938d36d64cb4aeac2b (by decide +kernel)) (k 7 8 13 0x1f6a53e4b9c41cc26e0a1c4639db24f1a334828cd970710d6cb4389299a74a8f4434a6e13baf2699aafb15d43311a436e8a9bd50eefb84ba51d73166534f815a0e3a6b7460ec6a5196171b528cab9c5c6dfa19251163bb35a8ba329a7c62749d3e1381a69d1d933da340b755ccd6c6942ce19e2bd4a8b129ca52be4917baae7434cba190de216f1b40960e99c7548c7c9c268fc9c6d11de4d1191bd196219f2d4a586a67b6b90d8d2975a8f4b653da85a0d727ae54888dcd543d70aa06b0e6835ca8117f1b75e2159961351988562b501134adb20b5a98adf175d8fab (by decide +kernel)))) (k 7 8 13 0x1401df54c6b9f20518d700b499d9051f35dab447cedc2c86f16631512454003c9a8feb1db843afb35c59315a253c31c6d1253cad222d1d3d9b845a2218fc9a20b43cb65c2a08319b8492ecb65b5ea0c26f8ca6d0c2bd2e7385e7244ef6a1770a05441134bb5e93286b02b41cad25c25971b46a2889e8d0ae4b655a700420c688027044ecbc7d58384a41453de74acb824288c26e7ce17e792cf3aa70287cd66a3867436abb67b596492c9600237a31f823f1a94d469b4e87cb5b057f564cda9c4db2e2aeaf545ea7ab3a1f0c28ef27dc06957564cd6b9ceb2cfa4cc693facfaba605649b5ed9ef228eabb678987ceabb6792d56be7535daac5a3a73c31fd6c3 (by decide +kernel))))))))))) (s 103 (s 137 (s 130 (k 7 8 14 0xa4d9e12623ed02415801b6d12622f3cda34d423bcc1057890ac1fcadd4224b189593bcecb2d3e04904e898982a44a1a4970af05324641e6693ae12f4d44a30839498ba82e39bb305a4de0568938c76b81dad5252cd15a9c0b34186d82b00df1325ead8626031dad48c962b6080cc58231da8931b0d063124ac624cb32a6df3a094161590e96fb715be1c675b34b68f1c6742331a2c620ed164d79663589352580cb2394e0f0d9b0d1605313c67992d79e0cb686d01a22b4462b4063ccb25444472a24ceb74896e94a3145df6c901006937c1d79b6cfee341e17691ee5358f29a9ccca89fe5aa1066535a864c4ec789c7ca39fa870e8c4e0b86a6eb02b9a16096896a1920d7232219ed1a18dd36dda8acc61d392f2b (by decide +kernel)) (s 125 (k 7 8 13 0x10bf0ef1da83c492e042313f1c2fc41f9c1d94d32b26693a1931334fe707793ba266a04fdd1e1d6d1115ae5fbbaf0cb2e922c466ce18a5cb11f99d7d96224d6532c69c70d06eae254e86577b74dd59359ac4fc664da6c2841a195dee13141a79e18a597dcc5239e0d0965ee712b4eefb1c31e0f638d4f2b69a0deeb61ee70fb9caeefb7b5aa3998c46824420caef6d9186d4c46dedecf0b26c332c11004e1a986b1049d0dc230c876349b340c11b844544d8bf65f813703025da290d76ab0b6e166598c97a40cf89d3050197759a9a901272ad43261d8e4b (by decide +kernel)) (s 140 (s 151 (k 7 6 8 0xc53bc698a23659490c7385ca6c5d30e5481d32b41c38725c2fd4e9958962b491a635e91a0f0148b46603 (by decide +kernel)) (k 7 8 14 0x19b34e931778f314f840859ac5783ad738bf349b83058aef6832c893589f8d95890ab2b4f07a63c9dd1311b8444b37c8d882cf66719a3345964c96f9553c033bac46c308b084691611072d32c44442eb6268b15eb284f04592df2f183b2c09827c3a449e08bc09b4e995822421ca91c13e229a4db2c1d93c5fb9cdf2c1e3c3051a8ae39c17d98aacf8449935219c53041b89086f98504578f0cb2344e78f2b49bb9b2f0763bdbd9f1140de53acf076b942f8a24c1828d4571cd46dd28dc27f5a4d5dac4556347d315f065484b2ec9b0fb33794d2183fc262c470212b284f02cec9bcd0499f8c22fb3e5c864b85c33424c1b1349a47e533ce84fb31b858182d3f53a0b32bfac4b (by decide +kernel))) (s 150 (s 151 (k 7 6 11 0x3d361d36046037078e520a63b0fcda698d22e56c5d0510f0a5362e987b37c6568331b8328d72959fae33f5c2c4b3c8d7ae51123365c2ca8a78db6c571bce688f0603 (by decide +kernel)) (k 7 8 14 0x18d3cb1626361c65010e33858a405254b8c9b102e4c9ae587ca42c7cb8444404b7e7f5ba964074952c15265a3d09075cf9586a970896636d8acc241bf3427497ef4911b2c24697945d0d8e18cd9c3195db637e624f729dcb6c53423f7bdb641189749838289e358f006cbf902e999a6c5d6d63d0b13fd4cb8b166c1299acd82473b1a9783f4f90d257d383149178404c4682a176a43b1c9b6fe91b0d37eb844404ecb60a9de28841a31c83e72bc2a6729a1b658925613489888633f1dacae54163cb1691a5df69f6f67ad7eb31da72bdc8d7b1a0d94cf9487dce5f82c6a5a4df25dfc8e7c05b164fc6f66c9e9773d51a74f96c9e0f72f21e1349b43587f5897c3 (by decide +kernel))) (s 165 (k 7 8 14 0x1082f2d8fac07ebe7bad8d4bcc865055359b62d2836e7cb6054f8344195713594830b2765d6e354733cfd6637288989f966b6887833768c434c176903b3eb11914b4265982dcd8c6b829f311c575b581e4f883ada6b5065598d22f4a021e2ed3e987e5867b34c818a5019048f988c66b0d52c0b7e66b6b6c0cf259b103b2d12bdc7834896162060351a1507836352f06a3586025f9ab0c20278c41a7435219505ead9013f5b1ba896c4c46e14329224c06766b7960604e571b1ba89643b272b64b9ca618e6c64a25fd7e3 (by decide +kernel)) (s 160 (k 7 8 13 0xfca8d02e93f9960962305e608dc21e62360bf024e5263c56d8ae86896c3350205c29a6ac65b8399d9623581662be5f1a0cb6c1cb6a9755d96f33457e016636d79861a995aed6a30d07458abf30f5c9d60f161c3e115f99aa97ca83b67197efca832ac46a93167cd17804d8bc46ea8a24eb3e1877911c0f944728977932617b2c8c126fceb688bcf83cdaed3ad4b61a15252ddd648290875aedba61a0c869351ba26c0970d13638ea58af93a8509764436c94bf1f2d92921086b0b2f2f1478238ae1264632f21ab6d974c3418d3 (by decide +kernel)) (s 110 (k 7 8 13 0x8282146725e21946684c52292ad958016fcc06d5186d6db262dabcb5ca0da2138ac110cb05614b06c987d75900a5b4e52d5e0fd28419a64061ab1327daed2ad2d26b0027e3d49a9d315a27aa6284f66d26a9f0f94668960d8f07eb84c3078ed998d421ede5b28adf9e58ad4208f97870c3e40361658359abc39a03f1b172944996569b48397eb63d51dc636aee77eb8015a8c83cc6681c48c349a0009878eb3e1066744f9e081093c759f083627f911eb14c003fca0cc681d030ec609f2f601450c6cb3cc993c9b0dc084fa61896336b3f5e58cd2ac9409845213e583f94c914c0b0765d93 (by decide +kernel)) (k 7 6 11 0x149abf7e1e4a5ecc328a24c97059714c52b9619b39629e3e512d79de57ba4d7e60586d6019f2420978aa563018a78497b7b4d9f6c497e514ecfac4b135fae1016b9b1b9b618d8683 (by decide +kernel))))))))) (s 129 (s 130 (k 7 8 14 0x3558698f736b70b92f72a5840ce736495a11c6af73ea8cfd70b92d86c2906268b570f2067b9f5466092a6e356172592ee598a546d93b2eddee04cd896b4086505eae5c2c1656090258dabb3e9326b448f0b3c159c290466592185c9794c5265978a452744cf4b9cf97af8c19ea937ca9ad06997f741b43ab51a4392f19aad304dd56b1339a05c5830ac982aed82f8f4da61d9c647985b5769e065c95c60f1b4dc1e588de28260ceeb6daac54a24071cf5202b37ed523a188a769acef9e0339a5ce39d0d14e846c16ea3cf078f8a38f110105e5659fdb43d2164cbb5a63c2df283c6cdf282c53a4643a0f309aa47590c2b (by decide +kernel)) (s 136 (k 7 8 14 0xf209eacc68d1c62b60a066a454066c93966b39fae148886092cc7aa47906270a444214853331b80b9e2c57c0e30ae125b680d3c9a4580d02921e7959135c8132d10e1b82a3c1a01669b651e39cb83360604cb244346efd3478450a34c0be182596f577b5b86471965888a0725a3314852ad7129fa8a7434daa970c5dada1d5c4d2e3831b0cb2345ddc60eeb55ae0884e6b44f2a4139cd1068a70ceca7ce13ac9c21bf334ed3248d3b248389b24699c6e93adc31a7eaf45932df33431f4d023d11703c2d3697212c49b686e9c2ee7a1c22e06e9a0836803341b424beaf132427f21da14bcc36ef283927321e33 (by decide +kernel)) (s 148 (k 7 8 13 0x72ab40b32fa7153e582d00897a4e70d53e58d66351b98d4e616893e457455ba73e196d566300bf9be5bf306eb189ca4bd605d7a26ca49c78a8c2e6cb4f988cf259738ada2d94785cd19ca851f7b5a2dc0a4b9913a5a456982f8f5cc1173bad1245c7ea8510f19af3b5abc84a258f222a7691ac1204d485f16096a4ee999a5b1eba2d967be242a0bfc857d0967cc66d9ff2153cff215f425b8d4b (by decide +kernel)) (s 142 (s 91 (k 7 6 9 0x2ed75925672ba4a1696203016c964bb967f903c329cfd7898416ab55ba324bca603416b892c32e702d52f5fd6eb05437a8e89cdd538f543c4b0eeb (by decide +kernel)) (k 7 8 16 0x3ab9e398202318cdbdac3cad96830bac36fa60428d354a737ace3a049e3e68675b9582a035e2a92f10bb4b9fcb75e571e195e0d1c6f9eaef305032edca50f0b3ce52d5e5ee6e9861ceb360b5c7549f7940843c02d46903a75273bcc268bf1f42ebcab2f29ca0e7790a21ca6e8c705a25950b3e66582dca01a047b4c98f3f5acfca60b54bd7ea05a0d978b09c8a68573cd46b91d19689d5c9799fab2e74bdb8cfa21896c4d66a7702a5b05b2d2d2242c2cf9d2d62a5ac49ca1c279905a24f32700879c0e96d87c26f310754b0e873290b71b2e54deeadc618addec6497d5bf3b5a544e7376229ae40422c1488c74b48946b5496f902d326089eb41faf29022b661b48eacdd2449cc2c4b14a97a64b020ce127342e8b (by decide +kernel))) (k 7 7 10 0x2c81f492e6a970a96e2f361da5ce0362907b4b8c068816f9703b6062392c668cd925660a4319ae69bc900d708cc069538c2d87992af9ae3f9be7d4dc238d127cc22ad127c9ae999edc61541cf92588d12e212c54ced7983c224663b556c96190aa66accb244c42b7ab1da1443c6605bf3 (by decide +kernel)))))) (s 141 (s 81 (k 7 8 12 0x1509258195ce5c8115ba48e7c8027dd25360c20f878f88a75a83c1ad3115856eb5070da99ad702b54113166b58869e3658acb6db0a8bdfd3341e62b7c701a774d19c2c7a377ca374266b7178b95b05e4a071582dc581e0c146a0fc53b46a19a62d47c3949f70db25c206f9caf605689f8316a3f180df26189f38383f2e9c35b509e0a563f8603eca2fceb6f0d074b4ac58298d768f0696943a7321f8eeb (by decide +kernel)) (s 73 (k 7 8 13 0x86e882b26b5cf0ab06b4c683ba1ad12f8759f10a3ce19ac57013df3e381aad93eb8636cb3c90ea4e6fceb2ebc3753e21335be380d3accd3458aece570d39a0d96c51a956f3786b93e613f5307c0ac4785d670784541aade188c1a7c65e39b3950aae76ceb380d6db762ea3670d59fade39afd0966b42b75b1c3301fa46967f9c53345c9f17980d3e701a774dd41234d52bcc06811f20603a530155dd94d9be4f99ad80c44434b2c468cd368ad024e29c9fbd5d8dd6a053e560aa725eaf269f389a548a0e765b53 (by decide +kernel)) (s 153 (k 7 6 9 0x3b309423f36db8711ce6c9c345091409a8c11c572b78faa614616ab4a8091a662eb41ded6a4ad8658cd784ac977582ed056b57f5959e6c28c066b4a7cc2c4b (by decide +kernel)) (s 57 (k 7 8 14 0xcdc14a15604b87d9c11340895e3a50a12e19adb28af544acbebc2fd234f48d2e9be4468cc1209f034fa9d6a0f043badd6d760246a8145413518154ce2b7c82d48afd709a94cd2bc78f804a98295ae4981515a1301a6c02ae29c289977f94fadba12d018928f077792601e7cb27c395b85c2b365e309a8ce174c96f1ec1ad0ac06cb78097f5cb3f5ea3db44c96d705840f887e49f2e992dae00c2becf005a342174cd7800f06a73abbaf100ddf56d73b19e607551c26ab1025765c73 (by decide +kernel)) (k 7 8 12 0xae70b466e5728cf0b09ea82912b009ae52b51ab4f29c258b9295c65010f7384630ad56ad706e88086eb402031dd6a36c390b7c1b67bacaeae9374141cd5680ba2031b53bbed9294489773b709b4d8bf8600aeb28434f8f5679c396e8cf257c784d06a510453185785b2984a2caf06974cd2c440c08d19aad1eeab58b75a80866bc1f2c5e331dd68a4bd96609c115d362bc615bad5ca0c4beb25ecb775be02b75bf5a3365a0eb5018e96988721bad41c5bab4db2debabbafa9993 (by decide +kernel)))))) (s 131 (s 153 (k 7 7 10 0x2aa1303a7fb9f0e925fd56704889b8046a370016a5a25e8291204f42a7cf0603852a2ee4b2702cd6e09023c2d53c521522096c948b9dff38409c171978b2cbd48ce9daf70f59db5d2351e33 (by decide +kernel)) (k 7 8 13 0x14d824480f0a970a5b8575b4463c7dc8168bc3008d4b5cd4dc201753447859adb7c5a53569ab3b5ab432c2c2b32729f235bc30c8b714d9614886559e5d28574b95c396674c32acf3c124cc1f3c1cae1cb3a9b4b73b0accb471e1ba4e81599304ce4b9f67cb8b45e12dc060b7cfb2ca6905015e33fac668554d0a82c132dc28cb29a65f7c2a9f288057635eacbef8522ca2015db3f505a85914a58b0542229676365243fa0120b94f92c8a0819794d4b041e1c1f39b232e268051bc3966e9e1f5a65d88440ebfafd20b11a444328cb0ad59ae72bc3202bc9a14428654b9fbfd4f815993c2d1694e92794c0d126e14431182b8aaec0c078b14991a91f178cf4b (by decide +kernel))) (s 143 (s 153 (k 7 7 11 0x31416f0c66ca639a24cfb145c341aad7ca9eab78a59d8778feae1aa42b8ac4613728e6f9208e72a1595f5b6db07b4c79525b4d9215a593674a620b32e89e6d8e935cf8603dca33094682559a3149d385cb369a4df554629cae86d8e198adcbe96c7cb4c6d4e94532595e339595c2f2ad7f2b615651d46623985723 (by decide +kernel)) (s 97 (k 7 7 9 0x2521b72b2c95138e5a2d280d8bf4a015be059eadaecb9bad00808f8abc51a14832e6ea59f1240351a148381fd6aaaa4047c90600f92a9812039900add6c8b2e8b205986dd210f2bd2e149f428338513a0266e7eaaa8840d4c96f84143cafab (by decide +kernel)) (s 161 (k 7 7 12 0x4a96488862b45834c86f0e2e2f51a42eb0ac689c06914002cf24089a97c91aebb70a8b8083f1daf45bf2d7aed7b05815290e5a6392cf6d9d1263950ae79a8d3045c1215e962b4082beb2cd162f175cee9c28dd49d385cb73db0ce1840b8b4bbafd426cf3ae05723 (by decide +kernel)) (k 7 8 13 0x116461f59f003463eda13ce1fd58d3622a00045c1815f5cadba26e0c453611325a15e960b4403096b9e6089f57093645e034d9c3acc97e1d648d98a6cf18adba7f58ad03dd057c74364a47a5cb332c1bbe5690b1b6d31ced0ae7393659966c206a7d5aad55ad4fd282eb26e0e9f2cc66d701992dd3c1ae615996abc7851ede0a41423c48500ebbce5cfb3e9ed26744f1cafab8671ce934950a58222eb0a05a214fc480c1bad5400571cd36a845318adc1e0599af86db4431acee7609738278b9551cb3226f921c5eaa5e359b2517e015f18ade180e56c65055d3dc82d52d46b5311a4233c5dd623486505723d2e0b (by decide +kernel))))) (s 147 (s 153 (k 7 7 12 0x66b1026c96caf5c37498d23c6b8acd6bf7427031a37b11778ac462b6e7e793e556c268ad1473c02cd46c9e1372b865ce76cedc1a8c06e99e0d04da2f8b3c3cdcedd260a347588c97c86f11b3cc52a5e11cd39b6bb51e001ba4b294d49e6c4bcc56f965723 (by decide +kernel)) (s 157 (k 7 7 12 0xa4793c416a3c3a9e4ed8ee6463719a0cb9cedb0ef914428e679c95cece9ce684944d70a259c2cf24ae7665a6d3e1820a106870cb448ba32e9736cce9be60103e433327891d8a0633f194dc622992a60633a1fcd92cd4ebf8d512cca6c739e603 (by decide +kernel)) (s 149 (k 7 7 11 0xecb0d738ed25b1ccb9c56a9a6210528993e1dd3b1ab362bc5f269b3cf860375a5a583da6d0c0795e5fa407a499d8744e01c6346cd1621a523ada69d732a3bb186e173ce46cb4328832a8ca2173bbbe9ad62f6bae775955a1e0eccb6504861904eb006a3ca82c3247900ce576b62b0b3260b01468b365ca3a6599390c52c4a3c67e3 (by decide +kernel)) (k 7 8 12 0x4e035afcc4ef94674dc2fc70a37e5a6585c8e76c963e5251ccf264c52f95e49780b3c374e8de1a0cb9d67041feac58cdd6e0aaea8e1c4d705c8ae39d6705afe26b862664c46897152e20b05c668fac53c107fab16331666b4831796344341661372a3243a666358bc9c664fc644d528a8b14d40b3a583e4a59a264b72879194da52af2267bb4e90592c96238c9b1d325aed623a416038e6891e4305290bad19ea44a5dad32c2df302cf15b4cf1c107135c4562345dca0dd25971f81a11c8cc9d73 (by decide +kernel))))) (s 149 (s 136 (k 7 8 13 0xc804407d66a4594d4e72c4ca2273923c80661466399201a8dd518446a6572cd1062f795b7423f1a0c01b6d319444db698ca22e890d6a5d61017e4c66b5089740cf077eb8467f5b184d2175d5754f138ad01a8c26b532b96665c2a340ba4b1272c411c204e32b4663b4c0cdcaf0b9526ec429b95913357ce17897043bacc99edba22001da0a34bacc36d5200a3a1fa4042014b7510e005d6431daa08b2da4469d52c46a1353cae0b4da74ea152e753130587ab444e008775fa6a8e057aa408d57a80b2c80f2b15c4c8d7ba8d2662d0662341b05940351e33 (by decide +kernel)) (s 138 (k 7 8 16 0x3b3c0f6c739cd8b260a330a4b15bc108a30da94b4dc9101ed4898919a91d351b6407852db95912335282e927b7094acb32c769326b15b678254ac61354b828e59e5335e007acf0c0a5ba4995971daa96caa279a33fc9961784e732a644de39cad93656267b4b315a13f4cedf222c6b068f513751ac4e76a8f866b4cb9ad50620b9dac43474e5541972591395b2b12b659573ba4872d7524c7d382e96c8c4b5d3588d3388d42cadd6d8e399a64b2ac196d4ed6d0206106e90818fa6ab6015d9d2b2f1604c15c2910e0b1cf0478a2b9ad540909350678462456aa6df86a9e2a1aa081891c9665dd70a1dce9d559ea6268d678b454887434581c212359a75d5dd66bc19406e9ba62b6468952f2bece0e00b3932cea46a364b51e33 (by decide +kernel)) (k 7 8 18 0x1f20cc4f173b6c38e123c1a017e91a0d2247960ead9ba60b1943ecb9ca69928d02db6956d37e60b5c1b792e1f565ce56be4eaeb95b758c5e78a6dd182ea6b5279ba588dbd89e2f3e1ee70a94865237c214a9794d133464d4d86964cbbac523c3ac6605c8f17d23554d0be2a1792cb235c9064972325be974cf247258160aa7a5af4448c81cdd6c79d2d86221acd9b4d82c63a60b197bb74c163019a8d01aa3a5b1cb392f8619e03c223ca81ad3234221aced8cd04f977144ca6d4221d72cd856f0b60d36d432e56913687c82c12a7ca9af18c5f6454791596706ca3ce19664755b651a3675b5c41f8ae319cacd60b5554660819775f9603 (by decide +kernel)))) (s 153 (k 7 7 11 0x1ac952e16548e56a1c56d0c5b1cad8513cc07c3b3eaaf0cac1b1b10128c2256d224f33a266f9da2ae100f17871725b2daa64b852b5eb86f35a985234197309b136ebdc8e6eb8a0e70b1c80e2b1c811f094d9e0c94e680e477b50b8e67bb139cb9f44317465b6d6a58f8623 (by decide +kernel)) (k 7 8 13 0xd5d2879e36dc619391bad32ef75366331db4c2af36dde0096d89e190ab91cedb11dc8695193c188e26cadba4642cf219cb3a9b0c462ad9013d5d664d10139327258a8623b5e937325002f19f8e171bd0d59a83c50ec3cd9e72ce76cb725ae3aa622099c7305b536e907f349bfcd9662375a44cc9f0d14430df0d34b9a22761be3466889fc43e0cbc2e18ee03ae7c9f3e55d274a2d12741619069f8da6d2b17c9324706988fe68b0d30460ca39973226e9c679e791a1833d1a21a1d3c678febf9adb4cbc2e339184dba00446db9b40773b33ef6a331375a2808999309b4088810d00c5e33f184dba22006da02e7667ded225d352568032e56e3759d38e6cb4ebe9cc54278810091e332e773dc64ad8e773d8e6338bf9b3b50be30132e39a2993227c3eae4b (by decide +kernel)))))))))) (s 109 (s 131 (s 157 (s 113 (k 7 6 9 0x22c5367925cd1aaf820d55c61367cbb2fd4a6ed7c920b4cc0562a81f9c15ba2da06128299a56985b0f5529686106d0304fb41a94628196e9334a1b59aa3c356603 (by decide +kernel)) (s 137 (k 7 6 9 0x18d215b5c7eb851403833a1a7c8ae8f0c2cd6e0e49d8748e4b85aa78388a76b4e88801a626e312ac9ccdc26e3c1e8d92615379b25708464ddfc99c3f675ddc2f678d2f564c324cf06c3 (by decide +kernel)) (k 7 8 13 0x6ad889a54e143a5a84b4e868b346a8cf895ea95314a8add336cc060a045b2cc3a5461a970a61f41a54c15cb0a761d8a286cbdf832268b47a48f268a9f1438a643755076414a375b64fc61cb33a78d1dcb5681d394b0007cd72c029465b4e32518e54f8a25546b36550c281d3966ca0255c645c3244c28501cb381a4415a380c19c2a9e44f3ecb4ca9e6a03c261dceccb59b25cc6909ca8d06b36284b7038c89d4d73d4daad80c26d9e635c1135ce001f8cc6e1603ee637018f66bf300021ea984a518574bb37038cd405b3aca9e0226a8e1ab3454053a5207cc2d8664c145ae540898a6cb0618dc0434185cec9c28ac82e45306c82b0674e14d3659a42b51dadb5bbc4ac14e3634596d1a22f76c314743d1e33 (by decide +kernel)))) (s 137 (s 151 (k 7 6 9 0x2868d2304fe6ab2868d45322c54438841994d0ade9a222cbe6d7104d0b0b85c44d805c7044ecfa64d60578304403761bac0acd2b4c9a637222643 (by decide +kernel)) (s 163 (k 7 7 10 0x286826e6c53cba1a852068ab9664362bf64570603b4e972a98a9700bf262989a55a1c1382a98ac8118ae1c0b2676b4c885ad3a10b184d20b4d95e984436b0676b4e86a42c60a959c740969aed55c3a13c98b3615397a3 (by decide +kernel)) (s 175 (k 7 7 11 0x1134c6d33068ae789b67dbe1b229e0e06913574684f09aaf885f855b2d1084d54f321cbf0e9d26178dfb2ea539ee3783326298bc95c48c95c0178fd709e98df21b71bd084c19a2c806e8b230526ce6ba5288f6490f0bd9a13e5c2c14cf4b (by decide +kernel)) (k 7 8 14 0xc3586b9789dafb3adf46e979b4d585332668376b0f04a11868b4c3d345a43066834d4e9ba4f99846cbe433266a75d06e8d1c398c1d043c279cf97948033c4e134763cdbade5817e6de5a664cecfa4c3272ba19243c26959cdc14cf573f6b07a6ba34af36c12992cc2b31b04a61adda4a2666b7410d67a5acd04b8f46bd1f94cfd51dad2ac60f09a2d269365b4ac1f2909ce0e99a214888c1c8cc9e3ece6c8a62cd426b339b22e6d3389ac3267136099b6084cf36c1299acf4b45e08ae3f57a30a67eb85e47a213c2689cd4291859cd4253187d973ce42a161d33904332777b (by decide +kernel))))) (s 141 (k 7 8 12 0x95c60f619a9eb34a8b95b468e30a6a92a7185b2d44c6887e785d334715c1311c2f1406b9f629777bd5b09415f3680cd365d4b866899f0b9309a01e985684e16e830c42ba21518ae85183b3add576b6b1380a6e9da38c2dd6fb0429704ee7aa70c993264e6eff0ce169902b75becc2643adba9c25d3a9a14231af875b41be6d5206ed952c7ef0c99c331572457be292215f0986a9764c3275de8e4b5de1389a65cd2e732e6973d3099e0eeb6b97b5d85783 (by decide +kernel)) (s 161 (s 147 (k 7 7 12 0x20d85a41cb55c39d741a439c9961de863d530a335912b87aad9a90a660ba473cc28ed779ccd4ebba70ee4d41073ca69ab9321b59aab72218f1f78b76fe9a8b14fc8277346b0490e4396135d2437a2d3bbd9cd9115f927c9185a2486abe2d6b105386a335baa43c67ac166b4cbc1a57ea8e17c97155a29f2483d3b8eb9e996bdaade0e4b (by decide +kernel)) (k 7 8 12 0x26b9c1522a11aae1fd9f0a5f64298168370f61f649fa9f106b93f27c325920ce178d1426c8c0ba5a1fb543d3e9b230be18adf0737860729b05472252d06e2dd26f421d05f4c2c6f72cc33840d57e981346a16e0c838f866a09567eb0b706a59a8534552c2c0bc270b68a421eaba6a34e3018ad7167c2d710007e3c6038e9bc399aa5e3e9b04424270b68a060ee6c2da1e148c0b09a69519d3f6a268e6a4dd2b519d206cb47da72623c675b5c22342344b6b8f51ac4684db30195ef4252fd4f98b0311e0d97010aaf98d052182e0dc7eb8299f4d0a3128f86191a1a407cd11ac0ceb68e1d8bf1913 (by decide +kernel))) (s 149 (k 7 8 14 0xc9b20c85004334cf1fc22e0c89864c3be0064b85e254fc2b2010cd0682d0d95418c89e8d34a8c2b32cd4729465430548870a5585f67c7041a63e988d221ad97090b6482c0f0644d3347f562eb4df30193232095864070b1c33c7ea505705e3f6c8837d68777b749f71dab4ed4c8a943866e93efab76b3015b930491028192279ce6f0e488b75a6e7346a4b39a35c387848e298642927f177dc1dc321a1492d46e915ab4d28f30c8e870b272af0b9674a0a0a2f1112344790a022dc9ddf716daeec9a30daab43f1a0c3a70a8cc6e08551e8ec6cb14c1bddcb82d08a22e0ce9ed6fb49965e7214a39cd934695e33 (by decide +kernel)) (k 7 8 14 0x50d31bc3bbeb1147434c283e6f0c6a83a725a2a9426e9c660cd6e021c306e094260c6057f37e6e0f54c50e1a8f548e6b544b3a5c6725ded73e06c80c639d9220060cd64016c931c3067eb2582ccd624bcc053c2d54ac66a341ae4a35746602b7a7acc86853cff544c53c26ce13d34279b46bc2af87a655d4d86113b245e1619916f35148990dd5c15616997a75705585f6406f4c19c3e40577f4a34d254bf1c29f2c04d4ad0992b2d54c8c29c204a591189a8e96588b5c9c9eaed3d3c1ec1e958570a8b14d452857b9dc2f2d1a8a643547b90391086f92185c172956ecaa2805325a185b9341ae4ea20b814c970b7a7258b3 (by decide +kernel))))))) (s 137 (s 130 (s 111 (k 7 6 8 0x1aa494a0af6a7269b19a42b9c94db1ed053b38a6695a73de6ad2b2c649566d7c5e295f8a23c53ac7983 (by decide +kernel)) (s 91 (k 7 6 10 0x7e576faad64cf33f4c4b4e9382677378a6bcc931c4d63ec8b69b4e820042008739067e6c9b1229e2ad79389ae2e59924400fc889501c5384010c156b8b8266a4256080ce2d4b (by decide +kernel)) (k 7 8 13 0x16500a50780afd4ef1e397b93242bac469513ba0d3a2170f12032c768525649f0a463ccd0d0672b358a4d8c4f27744d10a7126d11af49a623476cd716f4a26834732145483f1a2234820db6853918d1ea4c7160b65314c860119b364f1208bd928207abfc8208df698c79ca6ebf6c112f72cd685f746920e58fee125430840b7092ba267593369b77ed4ae9f4b39a595a3192df1b5833a1a946725a836b9ad93c579d05b04cebf06349304e69064cc96a0a3f124c9a826a4c4c09e20046a469390a4ae29b642f8c80e323c11e0eb220c4285c23cf727590c124a5103ad1103cf0b440bbe468d9d87438d48582ad10307586d3165f2ec341e7c5993 (by decide +kernel)))) (s 122 (k 7 8 12 0x1a8cdc103d531b564fb381c61348b041f9429c9d3026e0221501b09572604fc6c366aa9f4734c38fd699d0da6377f1cac06391104268309b829bb8e5c294b10f9d171513d5a1c3a32f15130206d8a61ed6ca438a869ab8f89866342d17eb039e6bc7dab9365c17cd1509818b4789c8d5ed66a6ae309b829985724e10047c0536d31ad93619ae220874cfb3c18f837227304371f4d952054c6b72c49c1a42c1f1763 (by decide +kernel)) (s 132 (k 7 8 13 0xa1a410ec920758ae8b1dcf7463e564d18c4c94290e49626a3ac54696382789918be317ed65b4e98e63958163faf970883e429c58cd6a81ca4c62142e6f5c0d31ac0820e8b157047d24870b71868ccf3aa62c40f948173f59522dc7aa636ac71635c9703655074358e8b70b8c90dc98a46836a0db6e6dfa1a31b0f94858c15288a49e8c06952927414e163901acb9b2fd10a2b9a448cfd4886b71a13b9a677cdf0c05393659a272e6ca91642f990d3034f46b2b731adc773510ac06b558e07e36dad91a110316078e69f4d957670734bb029fab8be7eac444606b3ad16df794ed0d724db2358bc5b864cd0140ec783 (by decide +kernel)) (s 126 (s 85 (k 7 7 11 0x1ab74148bc192e1a6d330ae26f1d89ee6d89b6ebfac99aed5619f6b526045d6d360884a6056c35da23d3231ee76be5a6ee2eb04c4d426c4e26b80acc9e2d723129da30ace52e462d9a21dd0975c963b64910e4026767d2600d92d8761d0e2134763 (by decide +kernel)) (s 76 (k 7 6 10 0x53145d9a3d1508e3d045c2654b31cd8a9a77ceb3e5aa6982385b44e2574684d8653588c76746f4c52205220b3629101cf8b (by decide +kernel)) (k 7 8 14 0xc6b1332ca55c57aa0b63317525dcd33d8baf1f2bd1b691684d5373dd05c01be4551ce2bcccd1512e8cb9c364a1354f8d66f945ec366aa9c3e3c7692f0d09a325e3f805ac1e925b10b9dc6f32d37cb2a8bf36ed1f8f54525e6d6e450abc67963913d109d933adb2b02dafce0845ad6695493f3813399a349a212936cb5b8f4f1b2df1f8e37c9a76969499a76a69ccd1a36669b168afc7a7627324e32e88b1fd8ad1597258bf871765da4de0b99d6e0994d72684496c9e861ac4dcb6529aecca80b4cbbaf5302d6b00e703746eb043a763f1ac0c917a936b9cf90cb82d2292d36a5191c7c7959a29a6c375b198feb54b29d3bbcb2c4448b02232dcb8c8118f5a7abc5ab45ad6534369d139a2c5d8c94423c444cf2a4f6b3c8ade2cf2c36dab44598c6b (by decide +kernel)))) (k 7 8 14 0x18d31b03151e79659221a11e2b6de572cc0f39256779963e19ab97b52181cbee4e8686a85b4c26e00a74ce32340a1730ac1480f05234c294dcb68f06b850b991309a478aab32da34e26bf7f23ac92fdf80a5f94cf69fe703541ce6c51094cce6a12285cc29b0e720484df166c53421d66acbc3366634860b1eacd18968ce63509c2c6c3d1c263314cd492c56381c2469091a0f3e1be6dbbc079f97c5da7769ca6c5aed6669f384ee47990e923c1a74ce72779a937021b331b80858f471923db6991a879f16d91e2de7358526cb988e2b (by decide +kernel)))))) (s 135 (s 153 (k 7 8 12 0x837486b56809fcdfaa19edc29263349204c3692fd7438272d8b926d68112b0dba4e592257f36879cf960b0bc2b05adcb5192568e58b56b8a50257bb5cbb5de0d3a4a926697282c2bb9a6bc187cbcbf4d6bfa0a04854166341b0541e6c24a8c4b4f9749fcda1e7379ba4312ae505828d265c7f543b27759a6842dd665da5a1ad76b49204f5698fe9eadd4162a49d489ec080cea649baa1a5c2a939ba1316f338ea8926b3867eb69686f3409434b22eff0e36f3c6763 (by decide +kernel)) (s 113 (k 7 8 12 0x459cb964933833c56973438cb96c4cf6f00db84f19aab5a8f54c41e159a5c8d3678562493adcbea6f35e6a56b4c4e9cb304ccd2f3429cbc9a146382eefab4f3569cb2498e862cde6e3e4959a682d6f360808f356b51ce60a72b58577b55707801a242b855acc7a59a84d462d000ac3a278754c92144ae2474a15c341ae4f6ad18c26ad28e730415f8f5992a2dc8a151333dab4a33dab46324d2987e68ca67aa94630896ef2339501dabd252d684c93072a9cb977b568c783c49a4c2d28f86c3 (by decide +kernel)) (s 81 (k 7 8 15 0x3b42b54c60c54478d66f8e1fcd550e694aa84c0aa849a7435abbad3681036dd7bb719e0d06008676365bdb858ed01f67c601a227d99149c1dd6e58a64f0a41098244f1b6d2200c198e7235e318158b3d50671c96c906f2640d36526f13e3c1d25c9b69c7c8819b8c76fcdb190d31b2dd7e5fcdbaf3fcdbaf291aa90dbab6da384f06cae019c351d242bd2786b9b0035cd8c67935c96975b569b52906dd6234382951274af46f50e84372cd274d618c2b8e69b529e6910569b5e69112bb2c168171cbb0a84286b4badb686d0e6335dac5593a63fd5270cec793726853f50af1fbcb40964eebece0f044cc7a5cad9283db67d2b976a9463ca67b4aacff5beb47f1d3b192937511c72e199af0a498728e784d1701de8b6019955d6c3 (by decide +kernel)) (s 97 (k 7 8 12 0xc9acbd4f49eb7384de722cd26b59abb1e93baa9de839984dba42d69ca4528297c7d4ed7ce2a21076b7789b779d4ceb26695eaddda2cf496883536ad059e95d604c668a554eb34f8d174917ebce6a3a52dac42cdd5e8898b4b59be107d775d0c36a550eae0be0e9ead34c33ddbbc02609f2c0e0e9d059be3c8e360b5471cf538956aa81f875c25892a07f5a2bb78408e350ce3a05835551e9763 (by decide +kernel)) (s 105 (k 7 7 10 0xf3436d05acd6f50e924dda74a1fd61b5e6fd50c2bc2e17cb0df16d0c08b5a8e7204a0c5db3c1477b5691509c146c329bacba154e776c3286c4e32550147f5b9739fbc179ba5b67eb4ac18eed3619acd41e3eba1d969b482d40db5c95d649b9a4e924e398ac579eb26cf5528eb8cc5493fac2b (by decide +kernel)) (k 7 8 13 0x52a3ce0a3088c4f54c58ba4261b71fec4b1833db74398ac1b65197484ef6a80670d86f35e6853862919f67c113d2d72a2e973743fb5cdd2861cadd5928a1caa64eb8163fad7375aab4b44ad55a5aad6943fb267aa0cd581b0f168217ad3852b34b9724fd6a9cd365926eb0264371f0c2cb4ca5397834a81cbae87a902037dcb110428acc6f01182a51c768703b1832ac70a759466b9723007d5b250611986da0c029e53d5a1602b8a82d9e2b466b972b003867ca03499f2d0b2db28ce1638ca8feb1fe8ff499d6444930af139b5b9e445d64e819e471b553bc18a3bace9c73 (by decide +kernel))))))) (s 141 (s 132 (k 7 8 15 0x1b34462509dcf6ab70c0688f196d3aa1f5c3746e4962b6efa4bbcdbe14b2980d93f8780ce0f09e1ec56a138527ea6e106bece052cd5c834ac9ae7543eb04c54de8158b5d9ecce8a84e125d9e08b1564eb6f81a92e59e2b4d824575b46b87735b9e3c5c1e13dce10522f859a18d66a928f03fad971767cb46b5af6b45c9a84e4bebb3150cc36951131cfcf69f64d456d362b0709aadc385aa0f9a92e078b07ab2b284e034f8b848d0449ef91a4265cec62b594298724f0f8b7c881a6c9506909973bad7695069a6c13ea4b040ce6e22209e314b73ebd9b9b446696e684eb2f49583cdb258b3c600886070e54e909c6607d72a7422060eab6034449e5cc2b (by decide +kernel)) (s 126 (s 107 (k 7 6 9 0x4a9298114cfd653842e7136ef7ac7371d4d3af046451f8f520a341acd3aa421b4da60110b0da614854d0980d104a22599cd8e6736550b4521c173525d2dd9b345582da5a34c47c3 (by decide +kernel)) (k 7 8 14 0xadb573888ad12652dc9639a13aaed2646998aa32ac470ea69c665af527aa4aa2badb49909d93acec57678526d53b4ceb65b5326534a4d82dda79b4b8c5c132da64c485c25527d6d5270ea6c3029098d6a9339a50988b875e6d42da170ab54c0fb2545c8afeb0a72950554b74c9429408e738450dce5416a9382f9b68a06b9f65a75b995684e554955d70a0ab259a0a5023e1a9719310b55263214cf33997114c2852758e6a73222ad53e455f5c57992afab2e637ea16c02ac99ca9f3099ad2015ba495c9bd2efa9464d47e345b62cacb82c0a2d4811c9b0db0433e1a5486326633668c91c25aafb73b3dbcd25a677354bbd70983a4ad8681351ba638f40ad09d6444e6cf42a30ab0d92884272a154c50f5f0d6b (by decide +kernel))) (s 128 (k 7 8 13 0xf27c65b8582d7205335a5e1a9679721f16b05b758261685385b45c4a5a93c57e231968d5d633702960b6efc57e705ad1e252cc6cd01410538266345e0a7bdad9fad6b6b05b75a2f05386428b5b582db182dbac098a61685305b44a5a930cf019a5dc298a782971663066497e5f372594e38f876b3456116e488f9d116d4e1138d4b44a26bf5437265b5385b6299730a715e2cabf35be55fbaa5c457491ac185335f088d7759d6134288c3db0952f082904cb214a6649953e2852cd6b8467eb75f8e54682bb648869198e7c101abae4b9532f34e705a7c2660b6980cc16b892c46bd417460d22768ac21a8f8623 (by decide +kernel)) (k 7 8 11 0x4a60e62d517e769708cdb6850d725ca98d825640db6f178a8c1a684d133bcd5a0a81864ab8bc1aa552e2598577c9f1a9f244e3466c36b6d56e9330da4ce3e1e26cf5de72f6a7ce86cb739b77b71a968b5cbc2d3231c248886ca7cd6b61a6b4e68d31679b5a8c94cf33499a9a699371a3499a8b9857158aaa5f9826282344e8690b4f83411e1679bef4b4bbbf39599a55c538c44a8846f0e1634ecbb4ec152d5af0554ed381b9cdcd6b908b8a70b41bc002e16c2d6e72a55658d334c575a3979ca83e7395a4140cb6d660b69b0cb18d311a97e3 (by decide +kernel))))) (s 143 (s 128 (k 7 8 16 0x62852868b28eec2c9d6174b4790561294669421e417311275826282361b8c02d13cc1e4930e6d919a75b88a465c452498115391b653284db23cc19afd70e125492f08f3f26c8f0a875c8c86fd197ecd5319a4492c6be2d9403291324c8e4beaa8daf2d962bf8e8b6dae5ab62ea0b21a435cb21bb58cd5ab1d260aeb327ab89b1ed6ad88660dd71cc8649a1ab7d0dbbdc3ea868a7495a8d954f01f4f36ef7d50d15b275a5765c0df0a5fb3e3808db38c01f475b96aa1452fd9f1c047b5b93 (by decide +kernel)) (s 130 (s 153 (k 7 5 8 0x127e6ad3964dc26ad7d6d6637082b24d9714a56a30606c5319bc59254763 (by decide +kernel)) (s 161 (k 7 7 12 0xbded2f93a4ed0336ca95970b85b7c202c70a8cd2f5f0acbc67fb5c84144e6c94593f9b0f0c0963040843138c884ad6ba50443b32c9d617cb6d4a9059971608821dd68b6cac1d01c557275c5339b00e80bfae32890ee94a3e4a2439925c9a8767591ee7585c0d821e1d10c2b (by decide +kernel)) (k 7 8 13 0x52543121be3f4c6b13b25d614b9263121b8ed4a5ae26951282b7274b43619a2db0a2868b85e3384079c940796f4c5bc379f0a94a8c9512038272924dd716634ab80508c069503028066cdf2751485a741592b7018140345a4c501423f18254b8fe4830070b6082bf2e16ddfd73447286623618402b1dab5c938e72902f9b15e099de0ad03c575836369ae40acd9f241949ba02d16d8ba1184d2015f8f4b07ce741371ba0d727a76bb45b4bc5d2ed0168be565d0c168006cb19d8f5754cf8e72972da5a72724feb (by decide +kernel)))) (s 132 (k 7 8 14 0x5692d82494d729da839ab8cc9a2dba6dbb58fb61b1cfabbdae76aea4b548d38916d081d8eb3811649458cd2e78bf5838b23ddceed7b89b9d8ab82e63739a0c8a5cef59a2db0150715b81c78b838b326b9060541704f81acf3038b071cd736396ed7f587315be23b8adc1e0c9d24ebeb45b8dc56e0d282d7375b464c89c64d9e3c9a24eac22db1f5a2db17525cd764c5371918298e6798034827195ced50e4963eb6cb0d1af8f59a643bd16f9689b1c0c5345e0c32348b6c40d131c1a7e344ae489fe7eb44ed58b2c67f9c6415d7258b3e4c6506b941615b4d326ac1775f2d32fb59245bb4d32793b9b1c32033b190cd342cfda81a2781c399a3525db23475e0dd29542d3a2c0af53036bf1b93 (by decide +kernel)) (k 7 7 11 0xc5c581be519e66386483b6de2d09b2f034994111752e173458158d361a45da6a96d35cfc361a1590e2bc5a3cb821a6990d304c099a75fae10d37ced309a35c4715acd23a24c869d2d09a4069be62845913a5b47b28d3b2fd469000b8522c209a4434d86c7086237cc517354f13000ba5da1196d420adc9a97e3 (by decide +kernel))))) (s 147 (s 130 (k 7 8 12 0xa7c12f913314c93953a0720bd9a03c6e428b423326fb616933fcc938225b8c93878c1490b9f876714d5367aa5f99a66b2cf30cf4244a5623b54a13b4d9a9266982e19965896a0a06c1256ecd46889cdbf249639cd49319a095ea239f8c7fa89751e61cd89194ac96c90eab267981e79cf7374b42701e1d9993c1c2821724264c79b0d5bd86ab33af92e5e9659eedd65574e9c7345aa5e28e8922332724eb2952cd281a20e69734bc8071ccd21c5a3919382c86889d86fd16d03c99b0d719d63369748aad770933b5755a1d664cd305f8f0b (by decide +kernel)) (s 132 (k 7 7 13 0x3d70b07afd21d1701d78be3041703f5c232f888811cd86c1de9cac0e1ca9d213953afac5649048bf5073af0755b19be24ab32443ecc978c2fd514ab15b49b81ba5c73c7c22993ecf882de98ad839df053346a49e0c59be41314833656dc39d70988ee4790c2c12584d20b5d32c5b4eb2839272b61d22f09e961d8639bd0878a6732f8382dc70345786893a218525973 (by decide +kernel)) (k 7 8 13 0x5364f8239bf5c229827e9468915b052cd131cc875904c168376a4b7a6637cf89a64e06a1381b0b60193c1e2b4d71c966b4d690a671349bed06a4b15a666d2a365d28d09bafa8d2936a735a4299f0d07034d8c34fb92d1a62cda6f9edc35a342064e9992d6e6934df2ed63be07a1648664dc70356f6db49b14c1249c65ce2b11fa91451fbbd226b85ada7c961b4cf32647188e06c129d15a8a287676b5c5ded34c8b590c568b1bad1162a5c0520616b7a68344a24c88931b8e96cd209fbd2c71e8831a2e688d126d847a0e8b84b314c0b09c99ed5da45a3858d3b2e06c129d96c0d42821190e16b4dfaaadb4d1662a214645c2d82aaf9930be4acd111ce1326e4c1a97e3 (by decide +kernel)))) (s 149 (s 136 (k 7 8 14 0x1ed5286eaae4c662ae43e2d6f93e113f5d48a830062119dedfac2d36b15083d9701d3226436720cb9d90df21301874e1400059ce418e4f19f2796bd2c99f3a6a13b1c9ad7b5dcdc043d702970abb48bc044e7344a0e5cb265ded263d35acc6aa27f1a4c1621f19d6d151181205acd4924352e1712ddf1223218ae11e98ae0c07637cb84cb118a3925c10d078901ae301ce418e04775c2dda39e16c802df327e175835c901b68d352c460901bac79ab42352e732cbad06a3 (by decide +kernel)) (s 138 (k 7 8 14 0x2a80dc2e18af148c19264f69d5582c16b73c242689c2e1ddec1381086b03f9b2ab5c8ed7609c009c115c59ac50b304c538de6e32326c5ae471cc06c16112647034d9638689c26db656307783066d94661291276fb062398267c76bb17484edbadb6c00f0649339276bb0ee0b182dc18575c8ec9db75728109c0d44a0f874982ed9ba5a41b6d46705a36723519292dd3f3cdb05c365920a6498325b24e180e16c2d4262a747260ecb2c9171e3479a4b56b726493e715b6d5a7498de0b5c13749a782d605f266947236266b60529821b65dd7cd05b7593332c26be429be42803ac80227b4e168d388b87b6e88965c0d3ab1040354f15d31ae4b (by decide +kernel)) (k 7 8 13 0x8d64880cdae1698e0c68d8e932440734880ca190d317cd46891e23340c367c7ce51263139a41caae6c6d906ed9ba31c0f2e168579ce33d4dd6b483f9b74b4b9c2ceb02e4755de242ff582b3009317ed6d9fcad663acdd764ee6d0dc1c0db3ec7d60ccc6cd0b0e986b140ca69f05844eb3230033626b9308c0a632ea4b3ca324f0c852060e334358883b9a43cb918178d89245e0b4e87c2274981c0db117c0c263346a04962b6480b64556f2cd80cf860339a540b63985d16d8bab277b4abe866c53627158cda4e335ca8227eb75c977b54077a57af87d99a27319a365045321a7484ed990d316310a0d596434c6a12f36a3a1dd3251bc2885c86c014833e1c290048d717852580dd2b567e27d540163b41803f2c12346cda6dcdb26336e969898ac11468391973 (by decide +kernel)))) (k 7 7 11 0x35e232e7351835805982dc1f5c2d3ce0819ab8c0ba5f9b2c2a7a7ade95f235c5e0c5e98b3c56c8d06807d3518268434838e65cc54963b990cba9af9308cd12640182dc66f9badf260898d777d61b75ee4690403d1b1c321137188cd655cf8b45a25cd9469a3354d12a5c8eccd245e3354aa686a9c1aa746b163451dd6a970edcf2e08b74c11d28644df2277e617e3 (by decide +kernel))))))))) (s 97 (s 136 (s 151 (s 125 (k 7 5 8 0x2c29330448a365765960b09caec44304b1f4372c971907582040ceeb15409368763 (by decide +kernel)) (k 7 8 14 0xbb4d8c41348b2aab09a4595f586d5cb1ee5ad1e9a0d4a62d5dab024f572b698aab45ab47a787b8c97784187523c4d178801240f1274442ee6b4582248184dca7a48f0f61cef355e94145b2d003a081ae50110b9e274f19b43bccb7b27a7233a7e92214d4197706f8828b19a1340703c44595242a87844a22065723166eaaac423d54ab2dd7552acb01f5ba8288e1802dc07a5929d42b1744834f6fd50e0624d460a05a6d253a5685b76bc2cd50b6f22d16a1cd3b5237dbb424c4a86e4cdba94b4c4498aac01264cc544ba8c54e841102b72d069b649a4ce18a605191083dac9410679911dd789c57844d32a44e1140e124423cae14c6816d693610ae6688066e5bad119589643 (by decide +kernel))) (s 157 (s 131 (k 7 6 9 0x3cb854d1402267980031c9b1191659e6000ce98e4d8eb70310498ab80190cc6b8462824d46c5006a3350628f5e2df1cf65c66735dab338e47a3 (by decide +kernel)) (s 91 (k 7 6 10 0x215e9956996f69f260c557165dcefc6e51301939b20655674c46e53aa06ac59ba80d489351864326db52066f855baa08480dc40e1347761d7a3 (by decide +kernel)) (s 71 (k 7 7 11 0x6c802dbf1baf29d4028e1690d3aba62a03757a418aa90ea46158aa911731a44ca01a8d93d2a9605ca76b2906d5ead6ee6b7465b59b04e9b9a73048d01deb8c99762ed4dc53c0b7506151d48f47334968148727390a6210ce3a4405a3d49523033a51893 (by decide +kernel)) (s 61 (k 7 7 11 0x5a74b82c62fc9061336bf48120bacf2e4b2fc693019b7fadd78923e56ea0147a58eddbf1375baa8fd458c4caf92a1c965b562370889cb9ab9137ca458990f469314624c92a765b2ed58885d6595227379092522ce9e5603409d6a73b275b813be735cc80e60340895a8c89cd89ed7a3 (by decide +kernel)) (k 7 8 13 0xc96ab4d509189e0d16ef5202b11b8442eb64b55a449a189e224d1759e5c9a2cb65c24da9443c015ba85596851a4d6a49a0cd175da74657c97268b2fc6c508f8583282b1fddaec32bdc0895070b6cb85bb7dd28d2c54ea2901102b41ae5d409335aaf956df8b569ad4652bd1a2d5a5a5adcada5a673f572686264b4780bb534c39dacd34e14958aefd2044a83b2f572696cb75982e815c2d35218935cdd68c7f64cdd5c317f572133155cb8e9922ab89b22036dca2210d16dd593936acf24b5c7593a72639818afa9d7230add554ef8015a8d16ef64548b60729dab222683516873ddbbc4acebd1993 (by decide +kernel)))))) (s 163 (s 85 (k 7 7 12 0x5cdb9a0361a0be444f17a6d5c640f8c81f95040301af508170483d2dd49513033a418a8b0075590d8c882219321a2cf470982a18910726c11b16a3747d5eadd2aa02ea3612e5c16734e3015add0a3a189321a4b43205993b9eef0498640fd2d2680aac4b (by decide +kernel)) (s 94 (k 7 6 11 0x24d657a696b35c09217008e17000e06935017385228bf552a83166a4514f2dc9a6d3a18dc140898b658a457d5f244e8901aadb2c48a321b0bd5b2bd14193655024c36c150167a3 (by decide +kernel)) (k 7 8 14 0x14a71d44a8dd9f25b964f4c147995c254a6985a2526ed65b52b5a22f33297019402ce8b46e766459c0e13142e769db0fc5309c9b8d6a51ba5f56c3459d5a44b441734849a8c86890c82c0bc54b82c72527ab6ac26bd34b61a2cead231badf4849a8fe9c13148288c7bdcde6115f34ca668b0ba9a71a888a399e588a995b25e9a0f92a28fc5c9af371a2cb4e95539365c2d1e6546a5a16437d2a42cee6e90289371c369d2aa01c224e062a5ce1d3c5449a8c94b30444dd4c9c20424f46ca85d96cd3d4df3ead19b289e14449e8652a00ef99cdaece28f05c9af3a52e24dd1ae5c9929d08eadf9bac155271d6b355097094208eae07c975d3eaa06a1d6caa9c9a9783 (by decide +kernel)))) (s 169 (s 137 (k 7 7 10 0xc4b565ee93a25596b90268b72bd20cc531415a3d56599351b2744b8c5a8d81a8d0a166a9812039b6d0a21c16aa4af5db8d48301b804992e0716593311b94934023349a810b49a030763 (by decide +kernel)) (k 7 8 14 0x25c0b9baca64ac5b6df2ec0240e0b61c6c36884ca0fb717813341b9543ca739ca62d46d8c470a5c55c19a937a10594d12e78511b17394db05f96a360ac624d4759d6e18db290e351a4cf2cd6efca45b65d806749c3f90b344002e206a9f244c8719d619c27011a8f462932ec3629bad8a266aba39cc1508ce8dd6f9624fd7c972218b3511a3226c36827761b41ebb27a615a2ab447e9f4911c6396e48418aa8db1d5c81193346a6864598649988d13940351b2d51b2711bad11e5c25e9e9a25e8d82c8ac2b84a94865adcc10375adc8ae5244c8680d52f08aa1588f47a5aab70d869b2e7340598222b215a8db02cc5594eb11a3d2e961d195c282c6c3680561b614aecb7a6c95382232b74a5596b90082d44763eadab (by decide +kernel))) (s 181 (s 149 (k 7 7 12 0x15321c9d493442aa0c09540ab368f6bc5a1c23e2230b84068c1dd6c9c234e7086c9bbc65e980cb0d85693441b7e17692b466a0589683593475a5defd26df8436ad605c347d1da9e7c809c090169e73755a7ad82d798901e80e77903d922782d2b51de5920ce97ab40febbdaa9d7d1d56a05f48b421e73c49500d8196488461cf2b (by decide +kernel)) (k 7 8 14 0x222298902d56c80b466a6df558a7a3d700161598d021660880245b94b9ca12327a38400130dd1a8e96cb2a9728c9b56f4cf301530019aa6cf152e6d62a405995b568b6f36464f46a9f2c443171922d185644f13d9c165f241995b2e159f3906656d598d3a35e003c4c03a02d06e774ac50e6ca1dd2936a564ec93777d654231a0dc9943ce70a1cd2b29a8d054954a1a53162365bc3b3038511e8d47d59ad5751b61a99dedd6453148532902ed84aa5967325f2bbda2db20a55dbc2acb061cc19893 (by decide +kernel))) (s 155 (k 7 7 12 0x1d643ab9332ec9167e9000dd558846aa75d1d321cd10136b1705e240f872b84eb4763acee9ec2d2555760995897a598d85ae3c4c03a02f14e6a7781df00689b0aa63740d6854311f56497213f54390588dcab1893 (by decide +kernel)) (k 7 8 15 0xc6f5f2de26d52ab89b13489ead8eaf59b6db0535c825de5cbeb3251529b2375727d5a29378880270dcc55c6872553267a5acd8269eb369955c4df2655e449bd259dcf60e73628e331b23758a393d661592d51b6347d42ae3aaabc2773debd970b009355ae4bbca6b936b64e0b194dd10f5795e96ab8780dcaeab066aad415547980889615a573bcc855551f690aaa81e642aaa461ce527981234b1591559d34428088fb59185de42a29b2b2a569362c1b93a4e5625c01557d599309a2962c1bd2e6d8c57aa43ad90e3cad7387c29cd87a6037059657559a4d6c6ab74b2bd1ce4f343323d785b14dc699306158b3 (by decide +kernel)))))))) (s 142 (s 131 (s 157 (k 7 7 11 0x366d875eb2a59a8d3ae3b7d84326689728a036649cb75a80a991305a28039d5aae488624ca690c22a17715b03a25003f5a797af8328e98e644910d40569923e8e99c2aad96e00a7b3647a3 (by decide +kernel)) (k 7 8 14 0x10dd6fab6049e8d22ea389ae1082a84067558280146b47888d155f65d5ebecd0f69c982bb7425111332761dc0a32b1020054d5601082e14ab0bd2e9532e419360330a22663473000033127eaa3156b4649daa0e49444c46e1105adaec80a1b933267903f10054e141a390f2946ad28d282bc2d2ed774bac22e0a0d069f55adc88983475ada4efacd521b933270b5d486a012a7eb05e16970b7c6a0c5446191a5ad1d57ab42cbeaed5072749dad20ad0f468b733437221893626e34890b4cbd5695291362dc6911c865fab90cbeaa56b0d2852cc89c2daadc7eb4369dbca509990d7eb450ae4d16fad0e0624e4b (by decide +kernel))) (s 151 (k 7 8 15 0x152a92ae539444c146b8f11977529487b549692eddaee15439626ebbdee9f55345db2b32fd26dd0905160b6af7533f4b9ab1ba6882b918cd85b35a8dd551913860110146819e97082c0c2b01aae6609ba72f720a2261350b88808ee9ca416854132c937b01503c408ab34d0a2e891e3170a2639644fab1db0b7a98943f521a2981d0c2b05a1de17ab11b444355a5940436264360056e5a6d8605932ca110f2bb9eaaf142c0c39c286d42c870c0727b5c2c9e8b8897abb1893 (by decide +kernel)) (s 91 (k 7 8 13 0x2a6eb14f53758d5f5ec99ad540857a847590600c9444520f4b357a30d9a0671755fe74a0be666847a9f3ea80cc4982d020023c6931e8d5925ab460a9f44d78993812ac0ea11e24077372907a5e8d2ad1b3592d0d827a5b2629c40cc49daed5287c4c001e9ee98546d5d5aad13daa0c92a5c5d560a7b50b055735a3c4882ab541aa78baa098936278cd42e099e3498d5f56ab44f594180d2e1404dc19559cd1054d7cd03049fe6a9c6cd456b34c80cdb26b55b7047a38e6aa24fce955091424d00a4e09aa801268067e993a0126255db9a32add64f990182d0154d1c0feb (by decide +kernel)) (s 116 (k 7 8 12 0x129b4e938e162f0dd70e56a3639142eed590d1015a0f13f7a8d9ad1100cbbc14cb2bf48851e978c5ea4b5e88c2b91a6da562c76fd10e17263b54117055388c19a5c21580c110c5f2a18ef39626d36c8c4cadabd481da6dae22e8deee86adf2cdd2fcb5d642662351d6488637008eb2443511b130afab69a4a0c8a10e593711be94004208659e2eeb11a43f2238bdaed22018c37ebcacf34cc4b9f178d26756c4eab (by decide +kernel)) (s 126 (k 7 8 13 0x1f9fcb12ab59bf534d5a6d26ea9627a5b6dca627dec366b59a8409b0535ce4c9f5d563348e8b1744d5fe6ef09b1c266d9aa82627a5b0d44a70b9b819b35230ae2b9cd9188399ad46b64998e42804c4f4b1db437a88656a9dadab1dbd7d3073045cdc05644f66bf2cf6118934390a0148d2da6937b22cd62755a26a894d5ded327d4d06589e8cab6db95a7b6d9adc6cd61359a13639a5cd13325421979ad1aad90ab5c922c9c71ab1c9cd0a6c9eaa671557137880b6279b74532405623 (by decide +kernel)) (k 7 8 12 0x1f90a03828d294dfa3a50aa9ac5d46daedabeae520c0e62639da41964f1fa2a71b05b04c94411604c4c49a8dbad3c3d7f145313aad56c5f0c55562bc40ae22bd18e5a90845d18aed223ba769acd698065e26045080e723cce846475688ae53956bfb4d66cc98903b3ee52864b53132260364aa489b2d11f5f8922426290365a2312673406c578180d7a2263b5af1180ed3d4221304dcd182daae2baa63ce521b449aae81203364890ab49ba08982d8aed20736c93788041364890040c16c56d94e1131e64378a95af0a01d2cde07e291ca5cbca487690a36eab0880cc398ad93126c37f2243240ca889a3a1b249bd9e50149374ad76c9501495e66ab40a83049d9307431382fcb (by decide +kernel))))))) (s 124 (s 131 (k 7 8 13 0xd60ee3b35455e2cc6a10062a0731b238bc198dbe592998c8cab15a6480aeabbdb89b2679727131306cb8ad3f88071c441cb0afaed3b0415a58ad148e2d50a3a6cac472735f9729c4ce418c4eabc429c494535c8c4e6baceb83243b678bfacb992e00a25c0c4d10a32729c0a9708e0d89cd7135096bfd9b74b26eb707a5dad3a2a74b03899a15ad68e0b2fd97e3b339b136bb538d344adb2c36e8f5c8a1fd7a3 (by decide +kernel)) (s 135 (k 7 8 12 0x42dcd3c295443f307c965d2fe909b4dd26dbf5b8ed2dde26b7247296208d08d37e908c471e65a9bbc4d8e31047996a426d9916485d88e31e64a63639a5c2e535663638e3b199384e3a14f73347e689052d8682813dbd2a811769c0e02bfbf65f821c117d97e37156b8ce363cd15ced0d783604d315848b62ff31df6fca52e0bb4e938b2f3342900788ce170a4859c770763aa77b638c49a94b8d2af49b6d8624d7990a6a2afaca368b6c69f999afa0ada6a13e9abf264bf9fa0afb21b687d734d5d66c95b6e96d3589f41580daa2e7efacc84dab326036469ed366b01a6932f65c8fadc683 (by decide +kernel)) (s 137 (k 7 8 15 0x156d571ee69725a1d649fa6a3241ca66aa854235f8696263bb34c2559d5dcb65ac45a6b9d27e4ce3a876543f10f354f9483aeb36d9106dc168f3fda1c3a20ccb2670850dbb2b11d65b4eb20d56a160ab4a40a4484ab4cb2671ce1fc930eb11a45c5e59a5088a68c483b2744c1e2403b5d8fc3be1366b9ba7241946f163c890a89ae6ebfb9d0386581359aab429aad902336fea45e7de76084455c4d81202b5580d5a0c15578b6b6521fac8ea4aceb1535eacd6466be5c58f3326a981c42cd55a10ed20c262a857641cf109b9440392305040c111d592f96971777b7db77ce5cb54f16d60b6cbb260a083c3e5c5826a23e2ead89c170a3108b2ab0006a990835511bd374ab0b6b16856b2079e5673548b30007658355800b7cc538079f1763 (by decide +kernel)) (s 143 (k 7 7 14 0x4a42bb88cb64eacb918a5096477aadaa78a3cb271ca51eac29dd325250ad2c26c726bec87288cbeb39a4ba53564f33351cf32c4d36d1197d65cd0659b08350412b039dcdcac0cb81c6c5ee588893887c1b21383cff305965396381a276ae83bbb0873348a688799a9cb1d17496cdf2a9f5603b9b7343988d8ee4594aaf4d8b850acab1d5a2dba0a69aeccb24484c8623 (by decide +kernel)) (k 7 8 12 0x6da6b6369adc82626abc5d589c21aa12ef689a2ee2c9dd6d96e48dacc6e09398dc1d5d8df6991cb9cd22eac06c1716c4c4743718e7092d1620d898a506d60b51223558241dd65941632e7a78a8d11424590b3491c25c68314f548703cd56b801b824675e6dbe75f3505a24769be7da75c1b37263b7018dc075a8d8a60367d5aad9a6ee73639a5ba4c9c8c46ab04863bc32306d91a8a66cc768edfae2b8ed7a6ca649cb5ccb44c4a1fe60b8e6831db15de8eb668431239f965cc2b (by decide +kernel)))))) (s 130 (s 131 (k 7 8 14 0xa1b2508138519ac572a0aa5203921436aefab5b9302c942895c593d199329b47d532ee6f132687943fb85ae7deed505a191ee10a2ede73148108d16331a1525cd79b5090485bace16c17a64b384c9a204209215a8ca682e933294d9675105db0520a4e86134bbea4dafd705a7cc3052d74a078824e8ec76bbace9560d3badc0059288ec9828d09dd205c97a5ce626c102b4428c9a38026f103335c2d2ec9d24ca92e4957fb05ae28b31a0cd2e4baae733539064d717899a71e5ce7d9345cff6a8d3a6414056eb4ab66a9e8b07eb9582170b09aa32db45b8fb34415e8feb (by decide +kernel)) (s 151 (k 7 8 14 0x9365bc644453751275156cb4ca8aab07a848a3fc82d0ee4049faf57e9a2aaf924c75ead96d109351b970a5df4a521ed5242045dbb5de2f5e8613f3ccd521325a810a8bdac2690b2e9764613ff3344c59e2d17d3e59fae121f52547405b8de2e948195508c99aa57bf13a4079911b2d02c19dd708914ee9d3e73d5cd2ad9ca8c49d0ed22a54830570d4237a6ea9b414e9d57c5d8c95a8b69912893256ac09fe5d2d4c5a5a6d3a10aad369012623856a624ccd1c6b1744d12418ad9a24bbac599703caf55294f0da8f00be2d2689d489b5f875e164a2036fd795a6d421a7690b0da2079da5889669d8de9d9761dc11482764ca29800ba2a38cd9a42c2f55094443fc9b65db03cac2b (by decide +kernel)) (s 146 (k 7 8 16 0xebc56971fe5a80764b9d0994cf371ed9569a00d333402d323ce2c06e0dbe6fc71864094053d9b9b5c79b7005374d8e2ff21529fac0b36d83394d1e0a8879daec926a72c688171526b3053010a402b826a4e1369fa4b971c8249a8b56c374679aac099ad67dc6bf332057ae6073a512f6336deaa4dd1b5a4d51d90524db1a932ad46a8cdb59b068c28169559b0d0efb9acdd29963ce5305a6548c56301ee4db4d332f4e5224f673459f5526f4d581669d94992b3627a05564d28b41c0da68b0c935ebc4a3000dc17dbb0eda740510d1225d4782b361ce53a2c34a487c4a30213ace9b1c6e80a21d2d3628e9706fcd33c7825c2aea3a5c1d8ceb (by decide +kernel)) (s 116 (k 7 8 11 0x3549b374a668d157499af327926e5590ff257e57e92be9275e0eab05788066cd591268335004e1334c47875b849e69a0d6759730578e100d22bc79a559b6cf2a294ab4500084a12f382604d1a5ae049ccdfc8d60379b4179a938520594e566d0909b19d6d59aa38099d272aa6c1099e968b729a69339aff2246da84b12cd19ad28260ce93b5476dbb44369b64cadabece5f14e9ac51cf0057298a32d2ae6ac3a8cd365ac5d256b69a65e969b4c9f965e3824d4623 (by decide +kernel)) (s 126 (k 7 8 14 0x1f92e2355e90cd84d66e285b538036ac26e871a03407a5b8d8200d4200c2b45b8d5a6db05cfd7080b3af3680d01a8d6efd96e526dab9ce96666be9ab2e769fbed3a584d9ac0b04b9f96e566dd4b8dca2d0815c0e86973f3a30a69ad58cd8e5912aaffcfd17319b0dd29abb5ec702bfe7999ab5ec702b9cdae82a1436c6d5cb3a1a940856e90e58b24a6ad26b57d173827a36d70b3e9af19b64d2e6bb21581655f674324c9b4d69a55dadad26d09b56a969b64a4d9536db12cd5349a0984db2e05e97436ce136384ce6b51b856bf42129723985623 (by decide +kernel)) (s 96 (k 7 8 12 0x1b4c2a02fcd5e135abf502eb372951d7e242ab3aa31276bd356e566f4b7549a5cfeb0e799704b559288ff6a8c1d2d67f99800b7e729fbd53a5cd21319ba55515e1d0d45c51c355c5baa8c1d8dd66a734902f4bace81ed7a6a1ddf9f581615e642b331cf3204e2c9a29b42bfaf4739ecd871fd295569b7d45ff3559b5ca84274b82c6d59934da8cd15f59b4252d8daf9491e93c5d5669d0a45196e165b5380311ca6c3f4765a1790ed385817099a26db075b4249a54cb9c13 (by decide +kernel)) (k 7 7 11 0xc4aa547354341807d2c5047a5bcd75fca8e2943fce9666d77f595fa44007a6d5830e564bc5d566b59d02e9686816b96beaa098135cca40176e9696aac9c70cbcdae3706fcc1aa4262364b56dec951c281f0b03f1d70566c2b81fe74bf3a42385510f17a3a5c00e811431510f4dab25e3eabb1993 (by decide +kernel)))))))) (s 118 (s 131 (k 7 8 11 0xf25479818315bf42b833cc0b266a74c838f36d520e6a44399241d16d99212f64a319a33566e0c4990fcbb9b2952c1da7526cd39614a359a841cd553359b25b8dc1c0c7289b39c8302a9bb8aac8623ace856264a720c62755f4d1a8707358295253979d32087facb9aa6af9ab5ed934bccb0d9ad2b5db8d3269593a669345355dc746a6b626d982050af0535d6774b24ed2555783353afa444b982c6a95c85139830a5ae52e0b80b7cc1ed68a07a352e053a1fd7a3 (by decide +kernel)) (s 138 (k 7 8 13 0x724c8e00b4edb4c9e784d71955570b604b92f56a349ba26b14ae4eb31b1c20830aca6e6487997268785b57d96290aabe6b36d5008c9e8ce6fe4a9064b54d1f5519b31272996f292a715422d5349829c4132cd83628fab626b36c66429410366c3596ab0a5165b248197f36d3325ac5a0d0982b8d32393449d4a58f3674936526e3360d8e3eae9357a964b6a91902507271936793168921893c1b0d8e14d69ae4d074a136a90385da72624e4b (by decide +kernel)) (k 7 8 14 0x216aad70a0ab65c019219d6734c6d5384c524b19b25e5c0c56e6669064a87b202700b992d03e1690f2d7204828f75c0e4f1b124e35c97365b3c26a960cc099a905490ea82ee6d8d52a97a64443090655a4d3491e4be404144349b837260a421690127eaa5b8d10231abcc1f56759ab2a96eb240a55e589381d5689b155d1e60edc06dbf2fb3f407a3d9fa02f0553ece0f2e06b3509d9bae15f67ea995471acd62e71d52514cfcbf562e84f5a1f5816636ab212abb1442553d5b418bcbc19d7a3 (by decide +kernel)))) (s 151 (k 7 7 10 0xd91a2263db245cbbf56890a545a438023126d95e297b51e1132c8508b97399a44344711dd354837c5be39d1363ab526890520457cc5235ead01e644f1489cea18fc5222188e1f29a41e6be7c507996d1e58e0603 (by decide +kernel)) (k 7 8 13 0xd9be38d5e701499242008dd680aa2e6802e6340f031e60d508060e22a9bad516d019704413b1d281f4f75ad58e69429c168d5279800352aafcb99ae7abe668504982df0466cd925c700c0d9375c86c00199375b54735c00d12570a5e8fd25cd93d36680381d8fd44bb64b9aa716f8e3019b3f4d96a41bccd1a1e1136ce9550540c06a901692e113ba7e5fd79922eeaea1b4b9d97e90271014baac86c0f215aae5b7cb52f46ab6cf2c9132c9172e78a3c22d1dd339b336668d1b364f96a4f14dbaa74b40f399a343cf2c8980f33a015b3a3816305be1b311a13 (by decide +kernel)))))))) (s 91 (s 124 (s 151 (k 7 8 16 0x199612df33d534c329aadc26591a2ad6035c801d674c8aa40cbaae566fd2ea55ac354f8d2ea7ccaa0d86559ae972dc108d6c355ad53580f940716010c7f87ced335e26035f299dab55a65d56d4ed221578fca6be6b15905cd2ff207ead56b5769a74e57a8cbd4fd7c08595da905aad6aeab709cd7c90e1825be1d3966c37cdf229c79ab540cd2342e65b4c86946b572305ac3abaac29dcdaa389ac51a70ee6cd2ad71973c5b48d37af34f9d2c4769ebf4a680663780284dd68d771c4d2e3811b0c1284b48d08c56400eab4668f172406e92e03d5ba487a5aa7ab04e41843f53226e0ce2eab54b8de2d535403ab9aeeb (by decide +kernel)) (s 169 (s 137 (k 7 7 13 0x1b9826a216ad31acde54267354b06cb506234e88ab5c886a63a17aa54d43ed0abcdd946ee6f112b0db6ad2b14886f9008ceb36792bf4ad2f92af4953d5c43fb826a9eac1aad11a34d19e3c5d485d13155cb0a66d9bac5567c5ce58756b34f6a110427a33262b0973e23af8a848c3192418c0010f72c7eaccb (by decide +kernel)) (k 7 8 13 0x62e044ad2ad190ab006f5d10488e15600fab95b4b86a7f5c1381c1d3d1aa5b249e19cd0188dd68244673406d598d0051facd74c5bfc3436e81c7a39ac12db5690e5ceb6b9db6f041f8df260839db25cdb2b5d588c5468f484a3765e146b7ca33c089b48b32180f96c15de8857463b7a0d4fd4ebad6d9739ed0a1e6ec9721401ad433d1e96e90aee9567b983d1ba1d36c99794e130564addd2893242ca614d1264e44bf4672cd723952d728cf96aadca1d3320a784cf6805283ec8a6ee76b1e210538666377284ef3b2c820d3102ba14b0aee9d3c43d6c9def67832c595065ab82e5746f72571e0cbab04a949ab4e6d4e12ac6273c08435698db359d87038e889cde896cb3a6d9b286639c4db1d74e76465ad6c3 (by decide +kernel))) (s 163 (k 7 8 12 0xbdba7e481d68f68016ed5bd344990f6f0012c6afab3c97344839b21d9aa4982c14be4abb2c54592006f4e56cad62467d92af291b250b32cad66b5f8a854539164132af932742f2f8b55b038b44e45904d4b0755ba4c8537a8cf54c3782d545955c5354d52ad01aaf508f067b4a6ad67990e058037a7a5e25dcf203100b467b64c67a0405a659d305a05c59d56d9aa00493a62c12d5354d911e2c1701f5609c742ba3309d674c955a20c6a66ab5e8e6b (by decide +kernel)) (s 181 (k 7 8 12 0x4904a9ab64dcdba6acc992e0253272b610065b57d5c28c864653610065d0f26ad36d32708032db6c164384019f2b6ea0b6da64f060c20119ca903a2d6f4f4b04824a9a98a9711982d80616b24a927795ab4f5e6705ed252672cc299d3cc9249983309390660ee738496665d4db522c71ad32cc2b8aa3352ca66be454d42df4818d4e0b61b651800105b94c029a32599ad029a618743411660947fe94431b5651d3db22b3774d1b5304451d5321e9de7062b44c331b81868d6b85c1a7b56bf8bbae6b (by decide +kernel)) (s 137 (k 7 7 11 0x3176857867062df092a4bf20d5f2a1701a2dcabadaa58379a4bf024d77358217e506157d963cd79bb28db2402e50007a6299a8a78c5387956d6a426a4c339b37e3042af8bacdbe6443779aa9ea19d92cd12ec08c3fc9cd2afcb8b8407141738ca583a26f3573a1930dd86296ae2ff38325df2e0c562e2c09b2788d4066a2321993 (by decide +kernel)) (k 7 8 12 0x12500d5bcd048967b5ebb5664c94cb82d5f57b9a9b840a6b9b50a6b90a4b38678935c264ab9c268f9150b39666b85e1864ce9ee78e092a5ae12f4037cd9ef48cde9b6558d9462965338e857461cd38c0364a970cc15261ad414d192cf07a2dc18d4e0b61fae060d96ca316b0770c2480d866439660bed79ad4fa604618651995d18668dd64382c1239ae13e5a8902642199a90bacc9aac3703c28cf96905ade9e960b4002d2e649119ed00b4f5c120307a582dc1950cc2e4bdfa353ada34e2eb31b816bd1824aae6ad7757372a59b5767d5bda92b4eb9509275fab0a6496a3d79342ba325bcafd76a705b0e6b (by decide +kernel))))))) (s 136 (s 151 (k 7 8 12 0x126ded49b94fe9d9aa897a1dedea127d10cd5b82186aa8c73c0ab60628d36194d7a6ab078d00f536890643aaf33d48961aabd355eaa2c5f8a31268932d3c46d0eae33271024d800f32f46024eae1aac57c1098a21068c349af4e572baada9a23c1a71b35df9f2a9359d2d1a2a891799568955127540cd96b1e5b6f834e3b5e65f2474ae712ec06988e1051e00d1a60381a3369b82151e24878e0041843aac9713afab55a42afc4883a7eb05b0eeb (by decide +kernel)) (s 157 (s 137 (k 7 7 12 0xe5863d2f20cb9d9e5c4852f434ab11ac32819cad4a818730c8d2f314f04377cbb3d5b0c720e3d3ca166b976e036c986b97ac1ae55499bd30ca31a9959d3152e2a739b1eb3aab6ce72e37a788d20b9c67666ad59598f1c448a51cf9500914a99aedba522a6eac100938643 (by decide +kernel)) (k 7 8 13 0xd1a5465d86993e619bcd466235d31e9b563916593d7c0880b27aeb5a8dc0a58968810011ba369aedda690fe9a38e8012361a05a205a001b3866081680628dc0a7a3046ad7bcce9acd062f7021cc802418a95797960300665acd70048ca5f2f4b2cc06f4f4b9532432f69d37a02ddcf372ad5e78640c806ee74cc817a69cc1301046418c3606a5816c3406e0ba1d3952a80f4cc9eb3daa4343c8d209b25c4ad1a6559d596c34642ad91577a2bf835329a6084a905114d04a9002e148ff545268d6be57cd515549d0f523476775ae4d91dd96df1792009baf0d19893 (by decide +kernel))) (s 169 (s 137 (k 7 7 11 0x228f30e868c38cdf7357e6e069659abf7e1e58971893c5ebc5234cb234347196d4e790d206034508f92ae06d11d6d1d2cc933c235413253a11ab46342f3284705435ce5a85ff69827444341f28041a91a788059ac381da50fc90190d4b (by decide +kernel)) (k 7 8 12 0x124f6d97080debe8ecb0d71c64460e103dd27705eb4401b35182d4840196d5f572b6e969f2e72e68a3b6d5a7664019a2d40392d824678ad66be4e2eb518930cc91d6b8c128c1cbe459a9623e4a77f553eea0b24bd6830cc66eb5ad19ae0df582c06a7381a265bbe45988c96be7682ccab95b2cd1079d603d2cd2610a96a15deb474ca690d10cd968f201ed1a608b33cd926e9920352b4b5168029566c32b42cd399ed64dd62ba0070c6747014b82c95b6ad290a8fee09cad3109d3121d6c32858ae0deb7ce8d49899a342ac423364a070b5d96c3 (by decide +kernel))) (s 163 (k 7 8 13 0x64f25868b16be4b56f4c328c0088120c480fc683307665b6d461ae5024a84301c170a8d02dc1933da492a3a01bd3d2f26a3a901d930d82d1a3311b0799353a9aa7bafab04e4dbbda37840225e94e55f06a60b441b58fa251e64e99ae8e26f021ad6637042edc72540250d4775893050011e4b92155d99280021210e29bafa9331621f920375d22a12679b2de982243cd9783c4e255820503caeab (by decide +kernel)) (s 137 (k 7 7 9 0x89a4b65be0d4b96e353b349bc9018130d1638f064a895597d971a5aceefa94f583ecb56c346f6e960ed1c2f2b45992ecf6f2db3bdae3026f4f1c4e73b2e8135db74a454f16024a6788938643 (by decide +kernel)) (k 7 8 14 0xf35a9e6997045bb56f4c328c6a3cd79b95e4d5ac1a050cc872cde6b52e9e689dd4872b72b967eb952dfc819000cf0766586404370c80c186518d4cade69570da5452d1899025d7537864382c568b0e7b61995d97699c08664c128cbdb94862d00de9e96896bd469083e132f4b449244f0c172cd46db568f6dd2d6970a8cc9f560369312786b35b88ccd6eb25ea3764ad70b82eb3270cad5a01c365f0223385dbd0bad460c51b6a30070a19ed01833dab44306624c1309b2027a1cd9156ebc35aee68b7b4e082ed3800b3510f580cd204b3d268161b52b84168cd76ad426c9e8e9ae619bad93d196c980342105a96c3 (by decide +kernel))))))) (s 130 (s 151 (k 7 8 16 0x6a44be94d4b7a5218329d2e510c1f5a4d49b2cf1225e6b29ecd06097faca699d4875a5352dea6cd0084bcd6533c830a8ebeb01ab3b0ec51e842e6cd42fae5283189325da24b315d40939a5c891e9e5329ab97a734ea24feb466c34488974e9689421273594cb28425e974b9a966c374f3ae08334f32ed335ea4eba8127f585374a25d440032f4b74c17566bc59535c6633534ab6ae32a3788ab02f32a00e5423c49a956238624d268108844bf0f46fd0cd12655bd36a7a9549d74b80841f8932f4bbaf72076ca936ca57b9038d3068919a9278395ad96a02ab30e6e9b50a61b559b50e9ee5a863e2d16af0a0b668ab30ef2b55903436893b6674de982cd3e8c9c85439be5186463caf136b4f309ea680ed98347ca9d29259ab3051990eab (by decide +kernel)) (s 157 (s 137 (k 7 7 10 0x2a8896752b0048e9868902d2662fbbcd82838a13c7a560b5070dea8bfca22cfd49994d304921893b4c572194032571c38b827eb94a370093f5ca019af970d9ae3e2d4bc48ad93d5ae5a4020b3c62801c0303992c03ad1c93 (by decide +kernel)) (k 7 8 12 0x1a34a8cbea4c191ab6cad430c84b51b640546090c15e037b2c4080594b33a7397087c72978058a9503006534c59665a263701002cd629692180ef315c868cc9e96ea8dd6986c1ca8180361be48186f9208192572038278977205586d21e40c13066d5aa7d3c312de9b67c816bd31247b24e559339a742ccc35663729c7025b24c1e8e6b256e467061b50191c69932e674cbd265e90655fa950eb30eb9150eb982104c0b39a1b4a8f4559d3640bcad2a6f403f2c940860e8b9b24c5d76c34aa1683c8ab0614d2490cc413e1893 (by decide +kernel))) (s 181 (k 7 8 13 0x2d24bc16f95ab449326d5bd305d2db60b2499311d4d6a2d0172b60f6afab2539a4962657e4dba5aa67396e6d5ddf743ae85ac97cb05d664db6d12961c33445586428b46b75f960cc498307bd2551204c499ed49a14c062ec174c1053054b966c92398dd1f4cd68101262368103a6236982bc35db8776507ae96801332c73c0ce747a6b59ae552e54166a088a1e5196d4cd686244683262343205c8705fa5000f51199775e967b7800b4f1d5bda429a3259fa5b90aec13e8e114f16d97c56294cdeb860e2682f5f07a6b59ad004e564af454d498e1b57135e8a9c346d4e6b (by decide +kernel)) (s 163 (k 7 8 14 0x32586ade997aa6191ab7a633db2f390e64921d4d36f04066496a68e3220a90e6a0422c37194c81e55b6d1199384b904d4624d268b25864a9bc374cad12689966d5f56935e8d982fd60f7a1962edd547a40842330da544a01a978d26033870cf96c1fcb449aad5065b530dac786d9a7cb69409893c499664baf96993d058a012f50a04ce986da67021ad7a5b244af3d594ef32ce9449d5a1a9d282449f24af8a0974ba35ae6bece94d7674a6af364b344a2400f4c572b34950aff29ae2c534dc5254f810e59f27d4af26735f931a55893f5ca1186d7ae432807c9f29ae2e09be628f98a68d46c51062a7340980f72b5c5d1799c1d9f2d18a7000c53838b52eab (by decide +kernel)) (s 137 (k 7 7 11 0x6ca974a02f396bc969926b32d181b4455b51cd9ae19a3a50890049067688b781b35c0d0664bbc4b8c480c09bd301a55c082dcc98932373cb0da79066034c99571910e76e15357c900aded4005339a64d4e6be2ef3399a3268f100a2f92493a7135c9344029783 (by decide +kernel)) (k 7 8 12 0x79ba74cd30af3dab464daf7a7a34cf44da40844b3751064d47d5c4d6e1aeb3752e0a4b904c3200ebd1b2c11a8e54e844b7d49a9d622eb85300933fd332648135acc9a2c370689e0a4db4c9cb3cb06624d868931265bcd82123cd0272b4cbcaf1702401a36e8058225e582351c200cf060b0409b688cc9e8d3a100c12783851be4d8600f96ad6f4f4bc9aa35e9a5b6518d5cb7b495f4ddeb81b73da55c099c3c2e6b5704e33000e8ce055e5b5305ab4a115e1f564a0383d30781560d26b0d6af44535ae6b (by decide +kernel))))))) (s 118 (s 137 (k 7 8 15 0xc68f19b031db1cfad1d6d2a2a52badaf5d6d702425f8ce9525eaccba664a4bf32e192b8f254aa6c983342133da85c38e64a611e12a05e8eb6c0e2681155165cfad5344889354f0eae4b619a4f22aa5c730dbc3eb924cc0a2b2ea9a2801cdf6baab2cb3a6191234dfab2cc63b5d4e37d71cd196d561d6e63b88fabce72aade184a138e09b26075016eb45c260e7358f71a9665b1510a9a25da54b2f03b2e869d04bbce8e19e0ca6b11813e6de614d2a182e68331a042b58f30e3126f4ed6b1764fd7ca23409100a44382e116e39e0d32d218a5a79939a6d36e9d18ce6ace9992c4d702364ab04b315b607c3c1ba430bb539de448a4acc09a4d56f6c522a643 (by decide +kernel)) (s 135 (k 7 7 13 0x39749114b861c674b8e7791064e56ad0936da8c8a4d799ccb082e180756b8c9c2750f572b00e9871cdb6a322935a132db2a04567cc49a2346fcb34240a70dd78344cac08e6c7a1a2bd5993c4893c4888135f0db22bc324b5049c2740c0ae8ce135b1375adce01b5eb638a9d064ebc31871cc55cf1902f819301b1902db2e32485307790670c49a2c30709afeb (by decide +kernel)) (s 131 (k 7 7 9 0xe5f2549564b6cb06292e31389af5135ebcb0daf45cfeb19a5360bea54a9359730a60ba7e25423f5893a5322274b11acd15bdae3c194d6ced0a9bd7d6c352c730493648d8a982d59b0d1230620e4d9f5ad6a90a7c3 (by decide +kernel)) (k 7 8 12 0x93f95124735cff598db3eaa14b3ac76b9c76fd28cabc4ceab698e0af3c8ad71833127c33ca806e8a8214b25d5956334a948eb755bdd5198cd52f818db6b67818dd42875faed755ae10b2ad067b5688127af3ac134c04c733db25acd4273d17d663ba6c3e5fae067e9bca9ceabf095e6559edba5afa639edfa6398ee9e6668f6f092e731dd1d2e4876cd655f565cdb3745dfd45697361b4dc06b1c2e6e34f35a64912639c11ed2a2e77b4aa3bb8d876592cad93d19a912f030e344baa33e0b4431266ad42bda6bd7e54533a562614e9585376260bac9265fd659e95ab4daa781876b826be1f5623 (by decide +kernel))))) (s 112 (s 151 (k 7 7 11 0x2a5c460f6182d2d81aa79834de9f2ba95e5cfab4578bb46b99d4904f925c700ced2a72e38d9a7188c5220eb2ed3a1a5d9d01a7ca897674269c0c067920d9526b9ebe6b158663952169703434c4774ce6b71c1cd6af13e982733468e301a205d57497ab7c831c7c3c550c7fa5c68d64395ab37994cc1a56e556aa66c718d311893 (by decide +kernel)) (s 157 (k 7 7 12 0x2935aa0a8d18604a3486071a962a07bd1971cc73757155a9fa371a472dabc82733428a4f95c68337cc13319646bcf2cb11d6f176806e9634d16e918d02734e0603a5b4790d18a1452769dc8d186390a68cc774fd24751cb838382e10d00cdd4b8a921a38655b641e17cdd54b526e35d6cbf49e6c33c1eb31893 (by decide +kernel)) (s 142 (k 7 7 10 0xe5ebcacd6889e0696734429c06c10140d87f901ba5fad14a8d361dd399a14b4cd3031953e4eb40fab6c8ac77258064e0bab61b1c8261a26668f0d98526bd1fa478347bfd37c1a1a4164a5cd10950d30a7f9d1f9b26c9626058936481306272e88e78a2755ba1c5f325106069893840a0f0815331db1cd1ecd8ef4b706e352eab (by decide +kernel)) (k 7 8 12 0xfc99df2e0285dd5681688129755e24aa04aa334d4bd1fe74956d9ed5e8ba6e3587e715875504ff2d36ab69ac306603b9b691a8e757f27469769d42aa34d2e6c3b9b35a574df2141a2eea1a6d5fa4e30188e96d1e41268062dd68006f985126d5296a4c11202c5822421a2145e173c5be053460cd52bdc2855da585d74549780424cb2341470032c8d05346591a0a2955663752da5cc52758d3b149a603818ed83d2d718ab8018edaa382e2a74b54b861d960a5c71b6dc688624dc6e285049e8c4783 (by decide +kernel))))) (k 7 7 12 0x5b7464a96eb25336d847aade906eb5d44986747f9f5faaad0663248071aa582dba29066f83441a9375be9127f94cd568300638260b5f2c21325c5815d395b5524f424c168cd52f473346bd468c603066f95e02dd1be57824c73a14b2ac72c97155a9eea6cf3239921263961ecd6255683c5be0d138035da3952c7204b5af312d56e658010974b40b4699920295a9cc0703 (by decide +kernel))))))) (s 85 (s 151 (s 112 (k 7 8 12 0xe9e0a374d8703498c3ab75a03c22dcabad2d11af1d5bad01e1b6e9608178eafe99931dbb48b95e9f0c54374d864373bf2f8badcbab3a6eb7c7a65203022e4add78fab45cad2d1858b1a05f1b0e0b45d583d09168578c46f4d668d19468342399a34716a3c5e7d5ca5c5ac108e473348868dbbe4883cdb6e51882c0755825146f44f1e0714d1516e8e38582e18d30556f0dd48bc111419b8ef99e5401d56b8e1a2a3c6bced479c73ca2478c4eab6a021dadcf1c8e572b69126c42766cb9507a13136551ae39193547e311893 (by decide +kernel)) (s 130 (k 7 8 12 0xa5c9a0412ee5e564d2ccb3fa31a4d720572934897a9024e4284a0b1e3962b959a7b3e17ba1ea4d123c1a663aad26de52698f29a4d33e54b3440849f5a8d312de5729caed657d603c561ae332ea2c9d01cd588058930ad1698feea34c4b30da8545d56acd16a126abd74532d2faa5449e538ca4d72f322431cb3d585a2431ed097d7790da744ddcbdad4a50d0c755a2d5754670edc12615e170a3c424db9430d5cab97456282e133cb7b48b34506664ea6e562042099a272bbad0c19997a5d65d7c293440899dcf6b260c98573347867f803c19f5788870e94499f04c19e4d83c2b7ce5736cf931a250949cb3aaeeb (by decide +kernel)) (k 7 8 14 0x6a85091894895e5cb3055b71b4b4a258518d10343180ed9d2b81a01c76b50841dd2eb1530258d56e37d2e35cb12c0bb2a70e86524dc6891b3f4a1608950c89a4d12bc80c86981241ab306d4dbf6c5e69c81a2434f0bbc98c4cf5582443b702f3e9a44830500d7aa74a034c89828311a785f8e8b4511888aad06d085ce7196582dcb0af7699787c0082f2699783401155663b4da8f2abcaeb3a84a2d5a9cce62b0a358d313627371a643ccc7085e02ab6b86161d56560dcd0aea84b567094c8280cb609d6e06888c2e3cd16b8d1e6e9a1ca44886bb772e0b1a785c2a9f0033223c26ca8a9cd0f8f810358223c5f35260f899a84aac4553bae2b (by decide +kernel)))) (s 163 (s 118 (k 7 8 13 0x62593a91865682a33f5c65e9e8fd204224f293bca8420f4b453a5ef19d19cd11e67c80976a133bc3686d4acabada34b42341a2c215135280b3ad4baaf125df3287f1d4d53a24c81588e13a8ef0993d1b270f0957194015d57d586d73d76a96892bcb3e2062119bad508e0acc36c10cd0aa1b8ddae130541cbc2e143ca6b91d68a2009eb850e17796b489cb026b5893d5c3f1d0b5e2234b9c8b10f992a1603047d9f224e0f4755c270f1ca9799c05555a38382d624c4b (by decide +kernel)) (s 112 (k 7 7 11 0xc861a0bd36ad128f9210c9a24788a3c91bd3d1fa4449f1303446898180f4b0caf3c2a9b304799af804448e0baaf548b9569cd783529113030196468bc2e64b40f296a92723551a0a80df244df37cd1f8fabd5cae3a2d7232e3ce11e52c9c0a86092a417e399a34a639f53237c9108cd9893 (by decide +kernel)) (s 130 (k 7 8 15 0x1bb5d5c2042dd2f41250e530455a24518141773649e3e58a16db60b64857549375f129ea9260ccdb769d09342b24e66eb52f1ca74bcb05abc94ed38d6abad0685a4d1bf85ee599f175c16495db55b9fb409abe974bbacd9b6ddad16ab415ca7ab926a4d9215034c8178375852dd47d584d5a82ea1147805e968903e142ad624d126c32412ab11a8dda6be168577342ba91449d0dc6ab1170b82cc3a0a9c09598f381b6d7a6abd3463361807c25244992eb5ad2f7384a5f7eaad624c96f84147822015a41c1352aac09e2e2d722a7536480417d52b3153afc2ab079c2b25cb2a78586d7212e45d82556b580d36ce333542481ea46b52ceb04c2d5bd48598254812f45acc984d5274ba88326e45af4bc484d5a7a7f5b26f3e0b792831104c16a0d145b254baac4b (by decide +kernel)) (k 7 8 13 0x33a700c921b000724cd681554171c81551134186d43d5eab6a889a336639aa363a4dbc2409a1505e6390221a6cc32718d955b970abdd48689cc2c4bbc8100e436140634e14084922550976a04126bcc15489cb62f70da45aed224e00e06e354b8cd0aaa81ca6a9a889a0c0686d422278e976b8813aad4b11a742a27036b9eb40daa44af29e2994a0200e19c66a8d2e507ccd10b4cf30d0076cc96bd1925626c021169350092735ad56b8500771a83bac06bd0b31d2c369d556a58d7e3 (by decide +kernel))))) (s 157 (s 130 (k 7 8 14 0x4aed621b40bbae94c3d325323a8d136a93baf5275b5e8dd469e78a50bacc036ead21293927b983981e613615599d6158347f4baaf00013750143f1ea6298698fc6e82601394a8a1a0c1f3c5507eb468673263cd46b2419759b3949973382a5b59d7a5ea4dbaa430858ff4c83ce738b4a864ceb45ae43ff36ea298f1819d673153a0bd4073a19e5d8fcbbfc64bbfe3399ed564adb30e604c49cadd59f4cf8e8daf1d1758136da6ae71259ecc9e3e74551a8342f562916a9336673479ea983ac99d56e96485193d9a87e21602d066cb7d939c1e8eab54f97014f17c971c0d066f4c4b (by decide +kernel)) (s 118 (k 7 8 12 0x67d20574db6e120c5275592ee83b5ed64e899c64c9babd50fc61584d753a52e54191403408ebba67362a32545dba5da0a8668361d64e952dcc230f969428eb327097a360303275b93d184d89adccf69b359be454f592d94ad785e309ab4a477833476a74ac152a4672a045ac0b957be26b82ae96d1c7903e18932c9b101d1edc28cab3daed478744dc92ac465b009ded4630cc72a54c98aeebaac92a4393631ccb25af4c73266b5eab3a6c566394e6161b783d2d624c26ab13bfa503d6f4e86d33731471897e4b82e2f3d9ac71c9331620d5263786a971f6707a3aac4b (by decide +kernel)) (s 112 (k 7 7 12 0x6b5b8c702a52c826499adf18563922ed5864694b05c18bcd8774c96c914fb594a354696a345546c3c5818b24c781580cd68e4f9c335a84f954b2cdf0686b409c68435a04a5993d1dab1ed579f654b464b47803aac06812842756e78dd6a8799ab70d9893 (by decide +kernel)) (s 124 (k 7 8 14 0x153e0022a001b5a2dd6393e0b3ce8be43c2c8d33a01a832e769d01ae31600c2b69b097a36196396e1b0c9a28072452e056f4dab35a6ceaf29bad2c12e110ae5375a5993c53be2f5e2e381b3727a394a2193e664190064fd9f64d680f068b61b99191ab478424f8f4a5dd3619add0d6bd1b0cb35af4a79ad362b31ce1664c93849df100f5bd312d46896359fa2c509992b33cf83226f8b010096b596468f94e20f0b4502e8474a5964b3c586d261944d32683baeab (by decide +kernel)) (k 7 8 12 0x1e952ba03a286a3768280fa249bae8daad0769439b3f494d32a1a71849bd1eb0cc05e1f3f4a0aacd4d98964b649405549788272a32a398137cc021abcd062a5d33355ef798180d6a41e234b6296f5ca76b284ae6dd1b8d564ee6b71aae81cf872ba981b5cac05190d0aee6d50969586d538500d120a03db30500914e146912d6b49a4ddd6e012c2889f25b98807aea94b75ae3507758d7e3 (by decide +kernel)))))) (s 169 (s 130 (k 7 8 13 0x12aa32bad126e818e4e55e6ed61b4cbdd649c9ab4e5924c6f4dab81ae7c5a94b78011a3c3d53194d5f572b952b9594d69af95caeb40cd13400e8c520dab5a8c49ce41d01351203319ed83f2bca769264676b510ce3340090a8d6bc514da836ad422b8d6e8c57a3baf4bc478758b4ce5dbd2831f2fc217e9703ce54eb26689f36f3dae745b666339b7581345aa7295aed0e667c7cbc6568a6461caeb82c369d1e49be882c5a6598ed2adf13a2199d36b648320975993aaf56d1e48f9f3d0916e2da1c93951e6193acc9c649b964e8c98ff45280eb398a502b70e743c4803adc87382c4996432759cd1ee7464f571f20d723177b950e69505d56593a8478744ce11e1d19324c67c9c99d2132e87836b221c674020bd2c2b (by decide +kernel)) (s 124 (s 147 (k 7 7 13 0x85921c7797cbc20a1da6e879dcd22225c61d9edf3471669cf18390d167a0b8f5a0d54b960c1f9445338407871e8c7df2a22301a2ef6f3468f49556f85a5ccd2261ce0b86f88208390360b4b99a1c619f3b559a3ccea32843c61c669be8327aae973d92b4f1f7d97e537d177b651a07382eab (by decide +kernel)) (k 7 8 12 0x42d42e43419f1f9383bdb746b60889997718670a72e14b29a2d30e9b3d929339666b4d9b7c3335a6cdbc726c32cadd263c270bcb4c8c6b5b0ed4787589f3cab013309bb798c4dd604db6f9f80aa572ae819c16ab6ab80d11e5e200abc064c325956797e2f85a3231bcd56616d6c3aac1354e370b0dab5c24f8c96ee7c867cb55ed6a9aabda03ecf80cd66c32ddcc980d71e8eebd2de6ad1e4caab09a8ca1ab5f64c965c395598de6b26abdad56e57861660aabcad92811e4a0f4bbadab (by decide +kernel))) (s 118 (k 7 8 13 0x12a7575f72b4838c8814a2b8c2f82d4644056f4f468855d74525e1a0f111ca4ef0c88f47a5d2d1075e709ab44a62eb44bd05683c4e29918c26a91d774d870a20cd46ba4c64a62eb61ca92dd7a5e3e7953ad19292de188d47d5c26a8de576b86b40cc33848c14b70aa59caa3752c2c272ab5b0cd586812808c26a33c6a3253102d47941eb1fe9f34515e1e882c2b12659bbcc3a46731ccfb48b802b1270eac17e226f83ad4b25bbe13a0ac369252b31a0eab (by decide +kernel)) (s 112 (k 7 8 12 0x35a6c44b70f86c1fdf2bad124167c59bd555826cdd9aad00c193743e7546ca2f9794064b648c3ab2cc109349aa555996297bd922032c3f282c10579a90892639aa1e69348f65119b3c1b8d874fa4d574d93742e7578b07e2c9399a343672a3cc0684d9219026e3732d555b590daacaf974aaaebe49f2a82b1fda4d6ad26ee2c55a24367abb41b40e63aaf96aba8f9d93d5a59be4a8d3106cc1508a87cc537c5e295579cf32d555b7f2b55518f33d4a335b055415a57e3 (by decide +kernel)) (k 7 7 13 0x72f2d0dd68e53803927a3488734887ced267aad06b3584cdd1da5066cc9244aa71a4485022d66321b550df6bcc892198b52baf122d649d3d4b5192486dd6def24912b366916689aac2bada01ef7cb8a501b73366355dd6c961a4a02b97494055d6c3202956b2237324a90034857292262cfd2824b8650217cba404cf9b2af19244cd992d429502755d17e3 (by decide +kernel)))))) (s 124 (k 7 8 14 0x22de16f1cc990d720b1b6b9096ede6089f1c069b08bb8cc9e8de6ad61116932730ce59867c6dd044b329b84e127c86664f7385098668b4c613955adc9dcf4c9ab0ce133e54b382d8689e3a90670bb9ab580d3e00d3e433dad12e4e4c11f2198976a6c92424d94372e8a79f7a361934544c68d0e0bbaf4be5e52219f2b3375c16f36ea543940b26c33e57d386411133268a45d6b92e5bd36ac525582722dc19a5d5ca3a440264ad40cd282f6688c0d4c301a2052846af019331e65a9161be101325f264b5780c98661ba6559e130f6bc7cbc13714bb742780272ae505e257f65ab87060b7cb32775a2e1f8aacd92014b12eab (by decide +kernel)) (s 118 (k 7 8 12 0x3af9e165b92d26fc73262335f295e1c4d840a86a3126ab4481356859a8de389c9275993d1ba89340846f2bb585a24ebc2964a63cf2ba31cf011dd7a5f255680d064134b0c8b32666ddbbf68c9e4dbbd26a031c1755825e96f4a79ab5892aaadd5e8d8a372d26a3752cac3385b5a24c848eb4492cd26e13748916b3db844aaacc6c349b993245394abe5867cb84f0b64d2e961049f2609e986a5eac33338012f45472ef698f135d1a576ccd2e56dcd4c9956168b432243231ab3aac4b (by decide +kernel)) (s 112 (k 7 8 13 0x11626a52e5126ab6e824766c961a475f32c344160e87a7ca67ca1276bbb4e93044b01275465c2b1f32c34493365160a240fa582c36daa3ab14bd7d1964d955f29b25479893c183a7cab0c86997d261a32c9b18295574ba9bafab4270df744b1ea94b5e3e4db4adb31e324486b74baace769d2aaf489302765bc1aa34c416047c95aaca9da74aab6fe5aa31dcd51a5769d2123772cdf041b3e5d23e7cba42402d1600424aaf87e3 (by decide +kernel)) (k 7 7 12 0x42d2b569665aaab41b8dd06cf156b4fd124e572bdbe051a62e9b0ee6892f6c30d489bd0c9bcdc230de6e96394240aac4bbcc33944867e51228d6b36ea001a34f0be4b274b1cb0d4bc489e19d1a8d6ac898640b99f6ae6e012eabd583c48c555b7e4bcdd2de6b0ea94b79bb7b8d6a3191371ac23340086384c2811eb3628d6b61b4bd5b500d363d6978d57758d7e3 (by decide +kernel))))))))) (s 79 (s 157 (s 112 (k 7 7 11 0x1297c851785cc533c6acb68d73e45e5b508c6c3ccc979550153cf52f92266ce5261430c070be7ba800a9e66cfcc9391f2e11132e130e5ea664c36c022433b4853021b659960c8c59165bd3f186da0434d990d926c27691ec2b244810cf97a999381ac26bd1864cf648d9e05fc7e961a2b365f298d0b47cacf64c5720d9ead922db252724eab (by decide +kernel)) (s 124 (s 137 (k 7 7 10 0x126f30cce3af4d52b7917f91661719f1b3569bf1b3564c58030da748559d3e19097c592d25a4ccc81378a29804bd19af95674f86425e21428f9f0c80998dc2c064ecbacef832a28a62a90a684d968bcbe0a4c3 (by decide +kernel)) (k 7 8 13 0x81a247c4da7c61b655847ee428c3456a61859aab764853c23ce83e30fa9de429ab9439de581f365c28a30d1c333268a0b8e397197c7a5b65688f54b81dbb5c38a63b76acb07a36caa5b2b5a322d925cf114c12e60c2b35ba186cb536b75be45c32056c37268a031f06345b2f1e2078a59c92c84b89a137038e41702b94d9186acd685e246b6cb30c332d16aa5c317d18320b903746158656bcf6c973350a71a312f5699e54998e657405312d8735da5cfe5daf16bd1f1be5030ecbdce159724e10b312d174f9dbe1ab5ca1d86135684b31bd3 (by decide +kernel))) (k 7 8 13 0xb74e43601801ea4c4a489dd3d498949822683e5b0c35ac0cbe5aae55e989649bc9801aed223d724db08b862f39522090d3bce15052f5262161844d06b35c016845a03410304ea332b9cd86f974913c1ae45ac8bc1b6dda94331ae2f3b4c55c1132491106f4e95c993b5854648965c331afc7abb56409b64266904d49b8dd0e7ed591576a5b5393cd018d936ddc6e871f009a8312d1502ed4e493a00a9c525e559cd381dcdb54065fe231e201c4d682ae526a5db3550c4ff2d7972a909ca68ee5e181cfc1d70a0779b4301d7036ce1e81ad5fc5ee428b4f4c4b1ad73ab65ab6504d49b25cf518d9655fa798799150013a103c7102684637caf1008d0a625bd723 (by decide +kernel)))) (s 151 (s 112 (k 7 7 12 0x1b275a03c11381b648a44fab95ea61d4d0a81b85c26a89673b42b75a03c113fa664d161f05cb2c8bae74b75e05cf1d5cadd70115d4c382e56ced0ae06fd3042f82e73098d8735be79445d39ced2813c8f95f2c423b58291ccd221af1d96f4d9703054c08ae72270014f4c291f299d886b84c02beaeab (by decide +kernel)) (s 118 (k 7 8 11 0x63741024aaab1ce1c1cab918615bad9159902354d96c3792f4e684b54b1e87ba30d55cbcd4ab918615853a9b844669070f1b2f1e4dc269ef49a119e7aad4c6c355b34c02bc2dd445969e4a15c3ab74b9186a9e02184d7597a6d4e32252dee6e1133a9a4c71e2cb7a1a7c3127266231da4c302535aa912ac738428bcc1ba7c6161582d1391143c6a28c72bd5b0eab (by decide +kernel)) (s 124 (k 7 8 13 0x7e78fc0c333d534f461c335c5618564bd027299755a20af4d9539c5a1d1eac0797a6e34471635b2f16abd3a034c89c355f97218dfe74354fe5abb4d57c5a6dfcd53b332fef0b66ad355c13c1fe6a897a15552cff2e4cae4bd96784b4d56a90ae09b0f32c25335912a88b0a70ab9e2f030ccf54a6c986658edda350ae6b35e26155ae4ab8553d36a72a7c43aab7743953044309ef0a65f2b8d54cba9c31b5614d1b4997d0ba71060b44645ba5c38d6afc40c46c2edca84504d13f4d13233ac34f0b (by decide +kernel)) (k 7 7 11 0x55a47bd01aab67cb41e8d4f52448043506f982f806807a93044ba799223d2a84b21a67d5391e9e9060783f4a042ee6db316a635f8e8b71b0980d4e100bc4185b8d0eeeb430909ced9a011d9b8d32c29ee7280774cd3d30b2580d4da6c5306105663773837a2ede2ed70baae8bdcd4d724d01d3699053ca6d9c3856d97a0eda232e2eab5da5b4cb9aa3c2f4f89a98d723 (by decide +kernel))))) (s 163 (s 112 (k 7 7 11 0x1542f862b460a2c141f46990abd1bd34505ab14c92d678f4f96c0d86664c5367b9417a32268b0b2444c9ae5ca0bd1b0dd3d64b992d820185753638d5f56eb65271490d3660361a6504234409130701d2c9c47e3d2c5307aa88ac88d1cf3874489273590d42f39a911b3c5f1c93e688e613488cb82eab (by decide +kernel)) (s 118 (k 7 8 11 0x21e0a9e135d6606255977c40bc60952c27e5a988f4b158a8cc091e645629c9f8cd6b9247e707f98a6230aef6ad05224c95981c361b0585f56f444c1d131586428eb9af4689e4a0c26853868debae61be961354826e17d1f24144e5c5198dd1ad73589789b1f69d6c912f27b45c990a09ad0258cee18075f9c3993c5f105f266acb40964bb55ba0ef5cc0e72648211c737575f26ea2cf92e43e4d70b4d459d96ebe535793660f4604eab (by decide +kernel)) (s 124 (k 7 8 11 0x1e6b53548bc16ca8e1664d868968905b2cc86cb3ab21a64ea6822cde9b56cb80590ad5cc6ab3c2ead126a64c898569b6527cfa9e6ae48984d0ae0b55b84044113b0ee105664e56852d4a618b5f4e56d17b20a32dc9e3e4072e787a7a5824b813608470b5522cc2b04b288cb9d59e4890f296a49325aa6cb8464f47c947068c4b9aed556990eb363244b25b93fa2f19361332dbe169484b19da244986894141399b0068e3613702964bb05a1c5583cf9a27ab32c570ef4e2154e6162a71b551aa2d4ad3c7ae607aba37211604eab (by decide +kernel)) (k 7 8 13 0x1f92bc3244e06a48903ab21a8381b0781a44c064b486a0eab21ba4f464d5625b2e13d1c68173279b84f4fa764d962984f431aa09245e14cd7a651b31aa309e9f4e09b8d5ee0d540d4b07795eea4810b61a64e4aa0cb5286e34c94b2bad116b9d28cf56ab741130db55c335c9291106f4c6bf18a4d93cccc37ccad78d5604c33b9be7344e29364cd057978cccd5520e0609525ac7455625d2ee68f8bd3527f9d2aa02657b8d9afcd0f8a535524c1fe54675c2e03bcd6800e073b507805b2ce498f83228c477366b28b5c9d15589635ce684f2081280685214c123414d665b6d814826a4f333595d68e6a955604ff205a02bc9d7c6e356829848381a2e1e06bb36cb52868a830b11b0d9afce53ccd2e89ad6bc7455625bd723 (by decide +kernel))))) (s 118 (k 7 8 13 0x9db84d42bc4fc15323c229d1520e5792a3c5b28c6a48c9988e944f65e96ab503ad41c3b3ea8ebc4735cac66e9e262048e3300c397ada834bf1b0d72e8a8b23d2e33049541cd6230ae5307d6d7045e30ce13829f6956e9597999a0ac46490aeae49027f90a82cc77b5a9cb6082bd3c26f572aa11215cd675e8f1ea5ce2e4fa847abb49b7459604db2a414e5c26ad2968d73d59d67b4972ad966ab41374f478c26eb42b55a5b7eb9920f42d66361e2c20b136412a9b7826194c47ca235507a0d6e8b2c09a2c0ed50fe0d8993ac844dd0f44d7204d72820bb5dcc139ecbd0e9ead8663e9a34c9426888d015235cf8e1d015d565833aeab (by decide +kernel)) (s 130 (k 7 8 16 0x2e5afaad0a1e6d00af576ac9435fa0542baa2ede64140d5e8aaccd5057990cb57a2aafb61ce1d3e69b38956a4d586747f90aea909da573a5c287f29aeaa54af10159971994d54335daa5296a74324d53d3f1c0d3679236c148538084e069b3c9d9c21529aa92729106cfc8cb7cb9e1b672a54e181f8d19da74695540d36025c41c0d365a4af41f95f6dd9da41b2d2e6aab113980accb874f9ac5abd154e36682b4261900d7e8d2aa150afc6f5da74aaa069b3c7a78904135268b6ca7355e9289a44682b2ae53a388db84df1e642a79e66682aa9066307cec99aaa0a927f9d2aa0a41c0e8b (by decide +kernel)) (s 112 (k 7 8 12 0x366f8bc5280e37336788cd6dd31501996eb405f1782203b3e5b3f94f9c0daae66911b3a2dd680e5d07ccd95489365d096d5756ece5261401c53246174e55475665f0ed3a4c1f300f85c52aac33a364ca973ead52d5a16688ee9b27a94bf2cf0d863ccd5682260a341180d09da5852dcd16679b041be733441172a20699b3cc8523a3607cd92c053a02b82d56ca40755a288d3e50a94d519d48e32abe6e354b71ac179ca5a946811d97e3 (by decide +kernel)) (k 7 8 13 0x1a931f90a22775ff2144b4f904d072b9922700064b65244e06c0f464b5090557691524dae5c9550cca6c4f4ccb530c9ac555e87a593ccb50530ccb5685cb0ec9d2e935300ab8dfd35da017ba940c1d2d53d72bcdc6a0d0b653383b5a2d6531d968c186ed495b25ad861931b40d96d582492d455ba50cc079952d4639b272f19a3916960ac379ac922c898572ac704eb06a9ea22de9558d7e3 (by decide +kernel)))))))) (s 73 (s 151 (s 118 (k 7 8 13 0x7a70faac3957222d569d772b62ad914354c8a2396a9c6b618e0ba585a27caa1cb55e54198ec98b86d8eb44994ea88b0a74a2409aa2c8118be576416632cf3046c1729aa22dcb65e6656acd56892558693584b349ac3ab09aa7c30facf21cbc9f36555b66637db6463abca69b4f9d4bb4aa47518c2b35a5993e10c6bb4a9cbaaf0b2dbe5217394e168bb92ae57650371ac02fcab28ad26854a68f44e95cbca0563e9596236a68b2116419354cd70c3145ccd40f1123d2c1389c2c05ce73640cf1f568d6d5e20eaf11123aaeeb (by decide +kernel)) (s 100 (k 7 7 12 0xe9a47de48faad46d0bcd1dca55cad991644f150406a78c0c2f17cb53c46985a29941c0be7d733772d44184d819d6f73aad4c6b8adc6e4d62226f9c2da9095e0d2f8f96aeca9c1a6163fb82729518cf0c61b6865625f584d5efb9be7835daac7dad4c6b99a47db756613510be18e58aaa96b12b3057882685b469e175980a46a723 (by decide +kernel)) (k 7 8 12 0x95b841472edb5a98508d0299737cf2c17420a7d5cadc281e4daaa594d560ca6b15b32b94fd50c29eabb75da35e86d4d46da85730d348408db765b95d3faacb11b4149dd76b93669a0f4aed0a661a5669d96d769e695ca4d3b2f19543cd3526ea2004f3c2e47ab4216eb65e205b408829c2aa48bbaf29f2f16a916acf948b8bf6b93aa86d4c469108da03962ca775f29b7468ecdb6d0ed9f2eaad1d9be687aa45b53f18cd0aaa85b61ae530a7fb4db45295077588de2566835c9db9b7573fcd450f89a9c8c6b (by decide +kernel)))) (s 163 (s 112 (k 7 7 12 0x30d93a29135581a07226d592d35b15ae5780422470b05e7c2443660369b27152200fc7a59242a4e4b6080735ca5aa966b5215b500c9606c565cd1016599227e3ead72050555dd4b9a991aa88cd9b4d99abc8069b85822a6ebc3f18932cf9eb340bc66c148f7f48178c522241b32676aab641b3151e664c26912a87309a45d58a7c1f382eab (by decide +kernel)) (s 124 (k 7 7 10 0x43493a5d510d0a44d9696cbc555873cc8902daace9c0df017ced41e34b24896e4cd5c6f168a45b66e9a943eaf33990a127268ad58d570331a340a36709066342984232e769fbd8685f35b6404114b4bc6ab91c2cad22f04385f56f5a2809165a7c0d21ae4f197096a091856137883bf5356cbc58425ccd6a3221c92873660b44baae8b (by decide +kernel)) (k 7 8 14 0x297af049240b439b1d7c624cdbb97fdefb5a9fadb25add445d7a5cad5aa2e335cbbaca6acdbaeba7f5367293588d56d1f0949857eb5483452aaf26fd61f54bb56b12c54a8c4bb5a99356975ad3b30ce67aaeb6a0ab916ba1d2b1ee3469ae5c9b8deae1990d86ed485ab5917a980204a8fb90a001183844b8b69bf9aa128a7c52ce5225f529eae6a49cedf2f024a5a4d2bc18183c04624a3918d7890d92e43506031c89321a8736556caa01c1a0d5601201a61625b4de0f419562d1b6cd3b8bd6fb786a4f738594863edb25aea809fe7c86680aa41c0c73c2a84b91aed6a2d38dc17951c3379a6b5cad9ead11a994de9b6cd6b22d7225f78225a5f550c86b8d86799aa12353cac566b96d41e24590d121a785f8e8b (by decide +kernel)))) (s 118 (k 7 8 11 0x4edf2412a17e23cd2e46eb629b698ca41e2678a0acb9a8d73814aa0e16c5180afc6295395e59819815156a62a616bc2f1e26018e189351b64936e85c0674a25d46a0ec8ab3cca5c99722b8572caf1030cad01ef41445416598d86535ca8f808a7cecf54c8bad150017c499ccdc2e8c0a6596c331d565b41769e4d8673379a45a9f8af054c0f3a5307c22f9985aad939f94615994d3e14d3e0fec54f977b5ac4b (by decide +kernel)) (s 112 (k 7 7 12 0x727c0a3642f2e6b90a35729b25061866b408d6dd33ca87cb8ecbf1ae728c286bd722b95e978b67b99e282ba52e406180e534b741b6065629b2f4b51a602a6b91ae408120464dd5f320b99b3756e7a6cb01b23f18ad97258074c5547e91a59ef46361893a1a7473ed588f9d9f6a65cb6a130f5324f2b54c8bad940bf9d947996d42548f36198eab (by decide +kernel)) (s 124 (k 7 7 11 0x3565274dc9ca6385ba7205b40e9ca58393ddb3c615463bbdeaad7f35685d1d3e50ab2726596231e736db64d46b402baa95ac30e6b93aee43e1809bab0cd58f3558c5a8d6a6ca27d92d63fb5ca2800ada896d930c96d91f04baabbdbcd5611ec4d40e745a2b095b21271be04ad3703074f6a51a61864912eab6d909a839480e46f90a4a44b29065cdeb (by decide +kernel)) (k 7 8 13 0x31004342b94892a9cb49a0106578cf0c6393e551b04b24ae6879579aa72f957204e78637536551f0936589ec8685e2449b2cd6e563fb71ae7aedabc8f7ce16631201ad595fa502959764e530b84e5b2e118cd72b7caf2968d14bb2c39d0d75b81a9eb49ac1c006e779006ce56e84aab3cb91a695298e31a59635f8e54190276c0d9e4d285939db3405a187334dee773ccef364b581394b9651812e1ea926cbba1235b95e24dbf39516404d7303c478635db8425e73d1b001825d46e972ad5b6daac4ac9aed5da65bc70b15a1aedcac39bd73b70fc5299ee67d668b240672b74a0ab0606bb558b4258d723 (by decide +kernel))))))) (s 100 (k 7 7 10 0x1791248a5ac4440a44acc074b48aebb0d5cbd39a91f29d79a01d2d95fbf2845deddac49a3365abc2db20c7f97a392544991633555e98936bc2c11265f18225e0e9bab8b2f3b0d12de9ca894d7ab4ab4caba47bd18c499131db45c4817985348b72cf6b1dd8f47b48b31a4d016923f0bdaeab (by decide +kernel)) (k 7 8 13 0x53e657c4484984d16917d615e5641f30b54c87155a258fcae4eaaeb54e2230b85b75c2d0a6d981c2d19a5cc2b8a9f30b45aaba5d6fcf26fd057c9b2bf5e16bb6570baaf335575c8deb06a849337c978934036d91daecbb60d5090a6c13d0496bb0e6eb44920b203766eb5d449d53f309ac4e73e171b6d548e078ca6c13d0486b60176db293579c0acda24c1172cd01ea98b426eb74b2159024df9bd6e3596893e550c5c317c374cb9bad3e6fb6cb2bb2d75f1fd774136ab91a168cc16c071b74e4db30b6eb05a44d86912ab0e70c1d1805c54c0b5d87386a8cee7060f13c0cb8ecd5207ba21346608537214fac46b110955b0d72555d72386f6fd173d5dafa61a4d108ce161758a972436d71d56fcc5597288cdc6b91dbb085b43bad12234c742d9f8c6b (by decide +kernel))))))))))))))

theorem progression_of_three_red {c : Nat → Bool}
    (h93 : c 93 = true) (h104 : c 104 = true) (h119 : c 119 = true) : Goal 216 c := by
  by_contra h
  apply closed_root c h
  constructor
  · intro x hx hrx
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 93 ∨ i.val = 104 ∨ i.val = 119 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl | rfl | rfl
    · exact h93
    · exact h104
    · exact h119
  · intro x _ hbx
    simp [Bit, AtBit, initB] at hbx

end AP216Cell119H2

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H2_R9.H2 := by
  intro c _ _ h104 _ _ h93 _ _ h119 noRed noBlue
  exact AP216Cell119H2.not_goal216 noRed noBlue
    (AP216Cell119H2.progression_of_three_red h93 h104 h119)
