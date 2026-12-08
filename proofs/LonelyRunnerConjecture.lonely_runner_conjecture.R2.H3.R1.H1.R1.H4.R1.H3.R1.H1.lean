import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H3_R1

-- Step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H4.R1.H3.R1.H1: hypothesis H1 of reduction LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H4.R1.H3.R1
-- Credit: @para1lel
-- H1 := ∀ M : ℕ, 7 ≤ M → M ≤ 60 →     ∃ (Q W an ad bn bd : ℕ) (P : List (ℕ × ℕ × ℕ)),         0 < Q ∧ 1023 ≤ W ∧ 0 < ad ∧ 0 < bd ∧ bn * ad ≤ an * bd ∧ 4 * an * bd + bn * ad < ad * bd ∧         0 < (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum ∧         (∀ p ∈ P, p.1 < p.2.1 ∧ ∀ v ∈ List.range' (M - 6) 13,           (19 * (v * p.1 / Q) + 1) * Q ≤ 19 * v * p.1 ∧ 19 * v * p.2.1 ≤ (19 * (v * p.1 / Q) + 18) * Q) ∧         (∀ w ∈ List.range' 1 W,           ad * (P.map fun p => p.2.2 * ((List.range' (w * p.1 / Q) (w * p.2.1 / Q + 2 - w * p.1 / Q)).map               fun k => min (19 * w * p.2.1 + Q) ((19 * k + 2) * Q) - max (19 * w * p.1 + Q) (19 * k * Q)).sum).sum             ≤ an * (19 * w * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum)) ∧         (∀ w ∈ List.range' 1024 (W - 1023),           bd * (P.map fun p => p.2.2 * ((List.range' (w * p.1 / Q) (w * p.2.1 / Q + 2 - w * p.1 / Q)).map               fun k => min (19 * w * p.2.1 + Q) ((19 * k + 2) * Q) - max (19 * w * p.1 + Q) (19 * k * Q)).sum).sum             ≤ bn * (19 * w * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum)) ∧         bd * (P.map fun p => p.2.2 * min (361 * (W + 1) * (p.2.1 - p.1))             (38 * (W + 1) * (p.2.1 - p.1) + 42 * Q)).sum           ≤ bn * (361 * (W + 1) * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum)

/-! Kernel checks for the finite Lonely Runner interval certificates. -/

namespace RunnerProof

private abbrev Arc := ℕ × ℕ × ℕ

private theorem overlap_eq (L U s c : ℕ) (hLU : L ≤ U) :
    min U (s + c) - max L s = min c (U - s) - min c (L - s) := by
  omega

private theorem sum_sub {α : Type} (xs : List α) (f g : α → ℕ)
    (h : ∀ x, g x ≤ f x) :
    (xs.map fun x => f x - g x).sum = (xs.map f).sum - (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hsum := List.sum_le_sum (l := xs) (fun x _ => h x)
    simp only [List.map_cons, List.sum_cons, ih]
    have hx := h x
    omega

/-- Total length covered before `x` by bands of width `c` starting at multiples of `d`. -/
private def bandPrefix (x d c : ℕ) : ℕ := x / d * c + min c (x % d)

private theorem sum_clamps (x d c start len : ℕ) (hd : 0 < d) (hc : c ≤ d)
    (hstart : start ≤ x / d) (hend : x / d < start + len) :
    ((List.range' start len).map fun k => min c (x - d * k)).sum =
      bandPrefix x d c - start * c := by
  let k := x / d
  have hx : d * k + x % d = x := Nat.div_add_mod x d
  have hm := Nat.mod_lt x hd
  change start ≤ k at hstart
  change k < start + len at hend
  have hsplit : List.range' start len =
      List.range' start (k - start) ++ k :: List.range' (k + 1) (start + len - (k + 1)) := by
    have h := @List.range'_append start (k - start + 1) (start + len - (k + 1)) 1
    simp only [Nat.one_mul, List.range'_1_concat] at h
    rw [show start + (k - start) = k by omega,
      show start + (k - start + 1) = k + 1 by omega,
      show k - start + 1 + (start + len - (k + 1)) = len by omega] at h
    simpa using h.symm
  have hfull : (List.range' start (k - start)).map (fun j => min c (x - d * j)) =
      (List.range' start (k - start)).map (fun _ => c) := by
    apply List.map_congr_left
    intro j hj
    have hjk : j + 1 ≤ k := by
      have := List.mem_range'_1.mp hj
      omega
    have h := Nat.mul_le_mul_left d hjk
    rw [Nat.mul_add, Nat.mul_one] at h
    exact min_eq_left (by omega)
  have hzero : (List.range' (k + 1) (start + len - (k + 1))).map
      (fun j => min c (x - d * j)) =
      (List.range' (k + 1) (start + len - (k + 1))).map (fun _ => 0) := by
    apply List.map_congr_left
    intro j hj
    have h := Nat.mul_le_mul_left d (List.mem_range'_1.mp hj).1
    rw [Nat.mul_add, Nat.mul_one] at h
    simp [show x - d * j = 0 by omega]
  have hmul : (k - start) * c + start * c = k * c := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hstart]
  rw [hsplit, List.map_append, List.sum_append, hfull, List.map_cons, List.sum_cons, hzero]
  simp [bandPrefix, ← show k = x / d from rfl, show x - d * k = x % d by omega, ← hmul]
  omega

private def arcMass (Q w A B : ℕ) : ℕ :=
  bandPrefix (19 * w * B + Q) (19 * Q) (2 * Q) -
    bandPrefix (19 * w * A + Q) (19 * Q) (2 * Q)

private theorem arcMass_eq (Q w A B : ℕ) (hQ : 0 < Q) (hAB : A ≤ B) :
    ((List.range' (w * A / Q) (w * B / Q + 2 - w * A / Q)).map fun k =>
      min (19 * w * B + Q) ((19 * k + 2) * Q) -
        max (19 * w * A + Q) (19 * k * Q)).sum = arcMass Q w A B := by
  let start := w * A / Q
  let stop := w * B / Q + 2
  have hABw := Nat.mul_le_mul_left w hAB
  have hstarts : start ≤ stop := by
    have h := Nat.div_le_div_right (c := Q) hABw
    dsimp [start, stop]
    omega
  have hmul : 19 * Q * start ≤ 19 * (w * A) := by
    simpa [start, Nat.mul_assoc] using Nat.mul_le_mul_left 19 (Nat.mul_div_le (w * A) Q)
  have hleft (x : ℕ) (hx : w * A ≤ x) : start ≤ (19 * x + Q) / (19 * Q) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 19 * Q)).2
    rw [Nat.mul_comm start]
    omega
  have hright (x : ℕ) (hx : x ≤ w * B) : (19 * x + Q) / (19 * Q) < start + (stop - start) := by
    rw [Nat.add_sub_of_le hstarts]
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 19 * Q)).2
    have h := Nat.lt_mul_div_succ (w * B) hQ
    calc
      19 * x + Q < 19 * (Q * (w * B / Q + 1)) + 19 * Q := by omega
      _ = stop * (19 * Q) := by dsimp [stop]; ring
  let L := 19 * (w * A) + Q
  let U := 19 * (w * B) + Q
  let d := 19 * Q
  let c := 2 * Q
  have hLU : L ≤ U := by dsimp [L, U]; omega
  change ((List.range' start (stop - start)).map _).sum = arcMass Q w A B
  have hmap : (List.range' start (stop - start)).map (fun k =>
      min (19 * w * B + Q) ((19 * k + 2) * Q) - max (19 * w * A + Q) (19 * k * Q)) =
      (List.range' start (stop - start)).map (fun k => min c (U - d * k) - min c (L - d * k)) := by
    apply List.map_congr_left
    intro k _
    have hs : (19 * k + 2) * Q = d * k + c := by dsimp [d, c]; ring
    have ht : 19 * k * Q = d * k := by dsimp [d]; ring
    simpa only [hs, ht, L, U, Nat.mul_assoc] using overlap_eq L U (d * k) c hLU
  rw [hmap, sum_sub _ _ _ (fun _ => min_le_min (le_refl c) (Nat.sub_le_sub_right hLU _)),
    sum_clamps U d c start (stop - start) (by dsimp [d]; omega) (by dsimp [d, c]; omega)
      (hleft _ hABw) (hright _ le_rfl),
    sum_clamps L d c start (stop - start) (by dsimp [d]; omega) (by dsimp [d, c]; omega)
      (hleft _ le_rfl) (hright _ hABw)]
  have hbase : start * c ≤ bandPrefix L d c := by
    have h := Nat.mul_le_mul_right c (hleft (w * A) le_rfl)
    dsimp [bandPrefix, L, d]
    omega
  simp only [arcMass, L, U, d, c, Nat.mul_assoc] at *
  omega

private def totalMass (P : List Arc) : ℕ :=
  (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum

private def windowMass (Q w : ℕ) (P : List Arc) : ℕ :=
  P.foldl (fun acc p => acc + p.2.2 * arcMass Q w p.1 p.2.1) 0

private def windowBound (Q n d : ℕ) (P : List Arc) (T w : ℕ) : Prop :=
  d * windowMass Q w P ≤ n * (19 * w * T)

private def checkSpan (Q n d : ℕ) (P : List Arc) (T start len : ℕ) : Bool :=
  (List.range' start len).all fun w => (d * windowMass Q w P).ble (n * (19 * w * T))

private theorem spanChecked {Q n d : ℕ} {P : List Arc} {T start len : ℕ}
    (h : checkSpan Q n d P T start len = true) :
    ∀ w ∈ List.range' start len, windowBound Q n d P T w := by
  intro w hw
  exact Eq.mp Nat.ble_eq (List.all_eq_true.mp h w hw)

private theorem spanJoin {Q n d : ℕ} {P : List Arc} {T start len : ℕ}
    (left : ℕ)
    (h₁ : ∀ w ∈ List.range' start left, windowBound Q n d P T w)
    (h₂ : ∀ w ∈ List.range' (start + left) (len - left), windowBound Q n d P T w)
    (hle : left ≤ len) :
    ∀ w ∈ List.range' start len, windowBound Q n d P T w := by
  intro w hw
  rw [List.mem_range'_1] at hw
  by_cases h : w < start + left
  · exact h₁ w (List.mem_range'_1.mpr ⟨hw.1, h⟩)
  · exact h₂ w (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

private def inside (Q : ℕ) (p : Arc) (v : ℕ) : Prop :=
  (19 * (v * p.1 / Q) + 1) * Q ≤ 19 * v * p.1 ∧
    19 * v * p.2.1 ≤ (19 * (v * p.1 / Q) + 18) * Q

private def checkInside (M Q : ℕ) (P : List Arc) : Bool :=
  P.all fun p => p.1.blt p.2.1 && (List.range' (M - 6) 13).all fun v =>
    ((19 * (v * p.1 / Q) + 1) * Q).ble (19 * v * p.1) &&
      (19 * v * p.2.1).ble ((19 * (v * p.1 / Q) + 18) * Q)

private theorem insideChecked {M Q : ℕ} {P : List Arc} (h : checkInside M Q P = true) :
    ∀ p ∈ P, p.1 < p.2.1 ∧ ∀ v ∈ List.range' (M - 6) 13, inside Q p v := by
  intro p hp
  have hp' := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h p hp)
  refine ⟨Eq.mp Nat.blt_eq hp'.1, ?_⟩
  intro v hv
  have hv' := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hp'.2 v hv)
  exact ⟨Eq.mp Nat.ble_eq hv'.1, Eq.mp Nat.ble_eq hv'.2⟩

private def tailBound (Q W bn bd : ℕ) (P : List Arc) (T : ℕ) : Prop :=
  bd * (P.map fun p => p.2.2 * min (361 * (W + 1) * (p.2.1 - p.1))
      (38 * (W + 1) * (p.2.1 - p.1) + 42 * Q)).sum ≤ bn * (361 * (W + 1) * T)

private def windowExpr (Q n d : ℕ) (P : List Arc) (w : ℕ) : Prop :=
  d * (P.map fun p => p.2.2 * ((List.range' (w * p.1 / Q) (w * p.2.1 / Q + 2 - w * p.1 / Q)).map
    fun k => min (19 * w * p.2.1 + Q) ((19 * k + 2) * Q) - max (19 * w * p.1 + Q) (19 * k * Q)).sum).sum
    ≤ n * (19 * w * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum)

private instance (Q W bn bd : ℕ) (P : List Arc) (T : ℕ) :
    Decidable (tailBound Q W bn bd P T) := by
  unfold tailBound
  infer_instance

private theorem weakenBound {Q an ad bn bd : ℕ} {P : List Arc} {T w : ℕ}
    (hbd : 0 < bd) (hab : bn * ad ≤ an * bd) (h : windowBound Q bn bd P T w) :
    windowBound Q an ad P T w := by
  unfold windowBound at h ⊢
  apply Nat.le_of_mul_le_mul_left _ hbd
  calc
    bd * (ad * windowMass Q w P) = ad * (bd * windowMass Q w P) := by ac_rfl
    _ ≤ ad * (bn * (19 * w * T)) := Nat.mul_le_mul_left _ h
    _ = (bn * ad) * (19 * w * T) := by ac_rfl
    _ ≤ (an * bd) * (19 * w * T) := Nat.mul_le_mul_right _ hab
    _ = bd * (an * (19 * w * T)) := by ac_rfl

private theorem exposeWindow {M Q n d : ℕ} {P : List Arc} {T w : ℕ}
    (hQ : 0 < Q) (hP : ∀ p ∈ P, p.1 < p.2.1 ∧ ∀ v ∈ List.range' (M - 6) 13, inside Q p v)
    (hT : totalMass P = T) (h : windowBound Q n d P T w) :
    windowExpr Q n d P w := by
  unfold windowExpr
  unfold windowBound windowMass at h
  rw [← hT, totalMass, ← List.foldl_map, ← List.sum_eq_foldl] at h
  rw [List.map_congr_left (fun p hp => by rw [arcMass_eq Q w p.1 p.2.1 hQ (hP p hp).1.le])]
  exact h

private def Case (M : ℕ) : Prop :=
  ∃ (Q W an ad bn bd : ℕ) (P : List Arc),
    0 < Q ∧ 1023 ≤ W ∧ 0 < ad ∧ 0 < bd ∧ bn * ad ≤ an * bd ∧
      4 * an * bd + bn * ad < ad * bd ∧ 0 < totalMass P ∧
      (∀ p ∈ P, p.1 < p.2.1 ∧ ∀ v ∈ List.range' (M - 6) 13, inside Q p v) ∧
      (∀ w ∈ List.range' 1 W, windowExpr Q an ad P w) ∧
      (∀ w ∈ List.range' 1024 (W - 1023), windowExpr Q bn bd P w) ∧
      tailBound Q W bn bd P (totalMass P)

private theorem caseChecked {M Q W an ad bn bd : ℕ} {P : List Arc} {T : ℕ}
    (hQ : 0 < Q) (hW : 1023 ≤ W) (had : 0 < ad) (hbd : 0 < bd)
    (hab : bn * ad ≤ an * bd) (hbudget : 4 * an * bd + bn * ad < ad * bd)
    (hTpos : 0 < T) (hT : totalMass P = T)
    (hinside : checkInside M Q P = true)
    (hsmall : ∀ w ∈ List.range' 1 1023, windowBound Q an ad P T w)
    (hlarge : ∀ w ∈ List.range' 1024 (W - 1023), windowBound Q bn bd P T w)
    (htail : tailBound Q W bn bd P T) : Case M := by
  have hP := insideChecked hinside
  refine ⟨Q, W, an, ad, bn, bd, P, hQ, hW, had, hbd, hab, hbudget,
    hT ▸ hTpos, hP, ?_, fun w hw => exposeWindow hQ hP hT (hlarge w hw), hT ▸ htail⟩
  intro w hw
  have hw' := List.mem_range'_1.mp hw
  apply exposeWindow hQ hP hT
  by_cases hs : w < 1024
  · exact hsmall w (List.mem_range'_1.mpr ⟨hw'.1, hs⟩)
  -- The stronger large-speed bound also proves the bound required on the full range.
  · exact weakenBound hbd hab (hlarge w (List.mem_range'_1.mpr ⟨by omega, by omega⟩))

end RunnerProof

namespace RunnerProof

private def arcs7 : List Arc := [
  (131579, 135338, 21),
  (175439, 177033, 25),
  (186603, 189473, 5),
  (210527, 216374, 10),
  (234818, 236842, 16),
  (263158, 267942, 8),
  (311741, 315789, 11),
  (388664, 389473, 64),
  (436091, 438596, 24),
  (213450, 216374, 2),
  (52632, 57692, 13),
  (350878, 352871, 10),
  (356857, 358851, 27)
]

private theorem case7 : Case 7 := by
  exact caseChecked (M := 7) (Q := 1000000) (W := 1023)
    (an := 211) (ad := 1000) (bn := 153) (bd := 1000) (P := arcs7) (T := 564085)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs8 : List Arc := [
  (131579, 135338, 20),
  (175439, 177033, 31),
  (186603, 189473, 7),
  (263158, 267942, 7),
  (293234, 294736, 7),
  (311741, 315789, 6),
  (350878, 353383, 11),
  (388664, 389473, 64),
  (436091, 438596, 28),
  (26316, 46992, 2),
  (265550, 267942, 1),
  (46992, 57330, 13),
  (471660, 473684, 3)
]

private theorem case8 : Case 8 := by
  exact caseChecked (M := 8) (Q := 1000000) (W := 1023)
    (an := 21) (ad := 100) (bn := 3) (bd := 20) (P := arcs8) (T := 546655)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs9 : List Arc := [
  (175439, 177033, 65),
  (186603, 189473, 44),
  (234818, 236842, 10),
  (293234, 294736, 43),
  (311741, 315789, 22),
  (388664, 389473, 256),
  (410527, 412280, 30),
  (436091, 438596, 70),
  (470176, 486842, 23),
  (28947, 40350, 10),
  (40350, 51753, 10),
  (482675, 486842, 19),
  (46052, 51753, 22),
  (51753, 57455, 38)
]

private theorem case9 : Case 9 := by
  exact caseChecked (M := 9) (Q := 1000000) (W := 1023)
    (an := 21) (ad := 100) (bn := 3) (bd := 20) (P := arcs9) (T := 1871465)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs10 : List Arc := [
  (277512, 278195, 1024),
  (293234, 294736, 472),
  (342106, 353383, 40),
  (388664, 389473, 581),
  (410527, 412280, 36),
  (470176, 486842, 126),
  (36184, 59210, 150),
  (320175, 324561, 291),
  (342106, 347744, 149),
  (470176, 478509, 168)
]

private theorem case10 : Case 10 := by
  exact caseChecked (M := 10) (Q := 1000000) (W := 1023)
    (an := 1077) (ad := 5000) (bn := 677) (bd := 5000) (P := arcs10) (T := 11462701)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs11 : List Arc := [
  (277512, 278195, 16),
  (315790, 324561, 3),
  (388664, 389473, 64),
  (240906, 243421, 11),
  (259868, 263157, 4),
  (342106, 345975, 8),
  (473685, 482456, 1),
  (44427, 55727, 12),
  (238391, 239648, 24),
  (242163, 243421, 2),
  (256579, 258223, 14),
  (259868, 261512, 3),
  (315790, 317982, 3),
  (320175, 322368, 7),
  (342106, 344040, 4),
  (347910, 349845, 8),
  (478070, 482456, 5),
  (482456, 486842, 15)
]

private theorem case11 : Case 11 := by
  exact caseChecked (M := 11) (Q := 1000000) (W := 1023)
    (an := 103) (ad := 500) (bn := 19) (bd := 125) (P := arcs11) (T := 498656)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs12 : List Arc := [
  (190790, 194736, 64),
  (256579, 263157, 31),
  (405264, 408668, 29),
  (473685, 491228, 13),
  (30701, 52631, 18),
  (207895, 210526, 9),
  (240906, 243421, 52),
  (315790, 320175, 52),
  (342106, 345975, 42),
  (393274, 394736, 9),
  (473685, 482456, 19)
]

private theorem case12 : Case 12 := by
  exact caseChecked (M := 12) (Q := 1000000) (W := 1023)
    (an := 21) (ad := 100) (bn := 13) (bd := 100) (P := arcs12) (T := 1902761)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs13 : List Arc := [
  (7519, 49861, 1537),
  (160665, 162280, 16384),
  (171053, 173374, 7927),
  (190790, 194736, 3392),
  (238391, 243421, 4532),
  (256579, 260387, 5142),
  (339182, 349845, 4658),
  (391813, 394736, 3425),
  (405264, 408668, 10888),
  (476455, 493421, 2133)
]

private theorem case13 : Case 13 := by
  exact caseChecked (M := 13) (Q := 1000000) (W := 1023)
    (an := 10897) (ad := 50000) (bn := 1281) (bd := 10000) (P := arcs13) (T := 298630668)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs14 : List Arc := [
  (6579, 47368, 5),
  (160665, 162280, 3),
  (171053, 173374, 40),
  (238391, 243421, 17),
  (256579, 260387, 10),
  (280702, 281954, 20),
  (289474, 291021, 42),
  (318560, 327485, 16),
  (391813, 394736, 16),
  (405264, 408668, 37),
  (423823, 424812, 64),
  (432331, 434210, 18),
  (476455, 493421, 6)
]

private theorem case14 : Case 14 := by
  exact caseChecked (M := 14) (Q := 1000000) (W := 1023)
    (an := 1) (ad := 5) (bn := 7) (bd := 50) (P := arcs14) (T := 1029664)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs15 : List Arc := [
  (5848, 45112, 5),
  (120744, 121710, 32),
  (128290, 129824, 41),
  (136843, 139097, 23),
  (171053, 173374, 31),
  (192983, 194736, 17),
  (240602, 245614, 16),
  (254386, 260387, 6),
  (280702, 281954, 41),
  (318560, 327485, 16),
  (371192, 371710, 52),
  (391813, 394736, 11),
  (405264, 408668, 36),
  (423823, 424812, 64),
  (432331, 434210, 17),
  (478697, 494736, 6)
]

private theorem case15 : Case 15 := by
  exact caseChecked (M := 15) (Q := 1000000) (W := 1023)
    (an := 19) (ad := 100) (bn := 3) (bd := 20) (P := arcs15) (T := 1127156)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs16 : List Arc := [
  (5264, 43062, 4),
  (114036, 114551, 64),
  (120744, 121710, 29),
  (146617, 147368, 34),
  (160665, 162280, 22),
  (171053, 173374, 14),
  (205264, 207756, 20),
  (218046, 219298, 27),
  (240602, 245614, 5),
  (254386, 260387, 11),
  (280702, 281954, 12),
  (289474, 291021, 29),
  (320575, 328947, 3),
  (337720, 347368, 8),
  (371192, 371710, 20),
  (391813, 394736, 12),
  (405264, 406698, 35),
  (423823, 424812, 32),
  (432331, 434210, 16),
  (440790, 441520, 52),
  (478697, 494736, 4)
]

private theorem case16 : Case 16 := by
  exact caseChecked (M := 16) (Q := 1000000) (W := 1023)
    (an := 9) (ad := 50) (bn := 17) (bd := 100) (P := arcs16) (T := 902080)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs17 : List Arc := [
  (4785, 41189, 3),
  (114036, 114551, 59),
  (120744, 121710, 45),
  (146617, 147368, 44),
  (160665, 162280, 15),
  (203509, 207756, 15),
  (240602, 245614, 1),
  (254386, 258581, 14),
  (280702, 281954, 18),
  (289474, 291021, 25),
  (297214, 297368, 11),
  (320575, 328947, 1),
  (337720, 345537, 9),
  (378290, 378446, 64),
  (393593, 396491, 4),
  (403509, 406698, 7),
  (423823, 424812, 16),
  (440790, 441520, 18),
  (480550, 495614, 3)
]

private theorem case17 : Case 17 := by
  exact caseChecked (M := 17) (Q := 1000000) (W := 1023)
    (an := 19) (ad := 100) (bn := 9) (bd := 50) (P := arcs17) (T := 627468)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs18 : List Arc := [
  (4386, 39473, 2),
  (114036, 114551, 18),
  (120744, 121710, 10),
  (146617, 147368, 33),
  (160665, 162280, 17),
  (192983, 196491, 7),
  (203509, 206140, 10),
  (254386, 258581, 10),
  (270176, 270334, 64),
  (280702, 281954, 13),
  (337720, 345537, 6),
  (360903, 361244, 53),
  (371192, 371710, 15),
  (393593, 396491, 3),
  (403509, 406698, 2),
  (423823, 424812, 30),
  (440790, 441520, 5),
  (480550, 495614, 2)
]

private theorem case18 : Case 18 := by
  exact caseChecked (M := 18) (Q := 1000000) (W := 1023)
    (an := 1) (ad := 5) (bn := 19) (bd := 100) (P := arcs18) (T := 411811)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs19 : List Arc := [
  (4049, 37894, 135),
  (108034, 108187, 2813),
  (146617, 147368, 1713),
  (162106, 163742, 932),
  (169591, 171624, 94),
  (192983, 196491, 555),
  (242106, 246710, 89),
  (253290, 258581, 358),
  (270176, 270334, 2310),
  (297214, 297368, 4096),
  (336843, 345537, 316),
  (371192, 371710, 1362),
  (393593, 396491, 263),
  (403509, 406698, 310),
  (423823, 424812, 2850),
  (482106, 496240, 111)
]

private theorem case19 : Case 19 := by
  exact caseChecked (M := 19) (Q := 1000000) (W := 1023)
    (an := 501) (ad := 2500) (bn := 491) (bd := 2500) (P := arcs19) (T := 22839527)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs20 : List Arc := [
  (138756, 139097, 40),
  (146617, 147368, 42),
  (169591, 171624, 7),
  (203509, 206140, 22),
  (253290, 258581, 5),
  (322106, 329824, 4),
  (336843, 344129, 2),
  (371192, 371710, 64),
  (403509, 406698, 19),
  (20098, 36437, 7),
  (244408, 246710, 23),
  (253290, 255935, 6),
  (325965, 329824, 3),
  (336843, 340486, 17),
  (482106, 489173, 10)
]

private theorem case20 : Case 20 := by
  exact caseChecked (M := 20) (Q := 1000000) (W := 1023)
    (an := 1) (ad := 5) (bn := 4) (bd := 25) (P := arcs20) (T := 610304)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs21 : List Arc := [
  (3509, 35087, 61),
  (108034, 108187, 4096),
  (138756, 140350, 660),
  (169591, 171624, 429),
  (194332, 196491, 241),
  (203509, 206140, 372),
  (213297, 215102, 124),
  (242106, 246710, 143),
  (253290, 257309, 169),
  (322106, 329824, 128),
  (336843, 344129, 12),
  (356038, 357894, 352),
  (378290, 378446, 794),
  (431078, 432494, 166)
]

private theorem case21 : Case 21 := by
  exact caseChecked (M := 21) (Q := 1000000) (W := 1023)
    (an := 2007) (ad := 10000) (bn := 123) (bd := 625) (P := arcs21) (T := 9625165)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs22 : List Arc := [
  (3290, 33834, 2),
  (65790, 69548, 6),
  (138756, 140350, 12),
  (162106, 163742, 3),
  (169591, 171624, 10),
  (194332, 197368, 9),
  (202632, 206140, 5),
  (242106, 246710, 1),
  (253290, 257309, 9),
  (282106, 283208, 4),
  (288221, 289473, 6),
  (336258, 344129, 4),
  (378290, 378446, 64),
  (431078, 432494, 14),
  (466166, 467492, 17)
]

private theorem case22 : Case 22 := by
  exact caseChecked (M := 22) (Q := 1000000) (W := 1023)
    (an := 1) (ad := 5) (bn := 17) (bd := 100) (P := arcs22) (T := 309395)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs23 : List Arc := [
  (3096, 32667, 7),
  (61920, 67150, 1),
  (122106, 122807, 18),
  (127193, 128146, 60),
  (132724, 133971, 35),
  (145364, 146198, 2),
  (162106, 163742, 37),
  (169591, 170598, 20),
  (187135, 187969, 30),
  (194332, 197368, 34),
  (243195, 247368, 5),
  (252632, 257309, 25),
  (265928, 267206, 46),
  (282106, 283208, 64),
  (288221, 289473, 15),
  (312160, 313019, 49),
  (323309, 330409, 16),
  (394737, 397368, 14),
  (402632, 405458, 8),
  (425102, 426065, 27),
  (431078, 432494, 47),
  (437071, 437894, 64),
  (466166, 467492, 36)
]

private theorem case23 : Case 23 := by
  exact caseChecked (M := 23) (Q := 1000000) (W := 1023)
    (an := 9) (ad := 50) (bn := 17) (bd := 100) (P := arcs23) (T := 1230234)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs24 : List Arc := [
  (2924, 31578, 5),
  (58480, 64912, 11),
  (122106, 122807, 5),
  (127193, 128146, 27),
  (139746, 140350, 64),
  (145364, 146198, 12),
  (162106, 163742, 8),
  (169591, 170598, 43),
  (194332, 197368, 18),
  (243195, 247368, 14),
  (252632, 257309, 7),
  (282106, 283208, 18),
  (288221, 289473, 43),
  (323309, 330409, 9),
  (336258, 343012, 1),
  (352632, 355263, 10),
  (394737, 397368, 18),
  (402632, 405458, 2),
  (411484, 411978, 52),
  (425102, 426065, 1),
  (437071, 437894, 47),
  (468422, 470914, 22)
]

private theorem case24 : Case 24 := by
  exact caseChecked (M := 24) (Q := 1000000) (W := 1023)
    (an := 9) (ad := 50) (bn := 17) (bd := 100) (P := arcs24) (T := 837922)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs25 : List Arc := [
  (2771, 30560, 5),
  (55402, 62818, 19),
  (122106, 122807, 22),
  (139746, 140350, 6),
  (145364, 146198, 30),
  (162989, 164473, 29),
  (168860, 170598, 5),
  (176202, 176691, 8),
  (195247, 197368, 17),
  (202632, 205081, 7),
  (219680, 220272, 41),
  (243195, 247368, 3),
  (252632, 256366, 20),
  (282106, 283208, 24),
  (288221, 288624, 34),
  (335840, 343012, 9),
  (372320, 372807, 6),
  (394737, 397368, 16),
  (402632, 405458, 1),
  (425102, 426065, 47),
  (437071, 437894, 39),
  (442106, 442495, 64),
  (468422, 470914, 5)
]

private theorem case25 : Case 25 := by
  exact caseChecked (M := 25) (Q := 1000000) (W := 1023)
    (an := 9) (ad := 50) (bn := 17) (bd := 100) (P := arcs25) (T := 811480)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs26 : List Arc := [
  (2632, 29605, 4),
  (52632, 60855, 16),
  (122106, 122807, 40),
  (139746, 140350, 15),
  (145364, 146198, 29),
  (168860, 170598, 15),
  (195247, 197368, 13),
  (202632, 205081, 13),
  (210527, 212406, 10),
  (243195, 247368, 6),
  (252632, 256366, 8),
  (263158, 264912, 2),
  (288221, 288624, 64),
  (314145, 315789, 12),
  (324279, 330827, 8),
  (372320, 372807, 19),
  (394737, 397368, 5),
  (402632, 404605, 4),
  (425102, 426065, 27),
  (470395, 473684, 8),
  (485569, 497368, 2)
]

private theorem case26 : Case 26 := by
  exact caseChecked (M := 26) (Q := 1000000) (W := 1023)
    (an := 9) (ad := 50) (bn := 4) (bd := 25) (P := arcs26) (T := 667549)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs27 : List Arc := [
  (2507, 28708, 3),
  (50126, 59011, 18),
  (139746, 140350, 33),
  (145364, 146198, 57),
  (162989, 164473, 3),
  (168860, 170598, 12),
  (195247, 197894, 15),
  (202106, 205081, 7),
  (244020, 247807, 10),
  (252193, 256366, 7),
  (288221, 288624, 64),
  (293860, 294346, 23),
  (314145, 315789, 16),
  (324279, 330827, 6),
  (335840, 342105, 4),
  (350115, 353140, 15),
  (372320, 372807, 11),
  (377193, 377495, 5),
  (395535, 397894, 15),
  (425838, 426065, 41),
  (486444, 497607, 2)
]

private theorem case27 : Case 27 := by
  exact caseChecked (M := 27) (Q := 1000000) (W := 1023)
    (an := 9) (ad := 50) (bn := 17) (bd := 100) (P := arcs27) (T := 705804)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs28 : List Arc := [
  (2393, 27863, 1),
  (47847, 57275, 12),
  (113061, 113360, 64),
  (139746, 140977, 13),
  (144737, 145510, 6),
  (162989, 164473, 10),
  (168860, 170598, 2),
  (189145, 190283, 1),
  (195247, 197894, 6),
  (202106, 204334, 10),
  (236843, 237894, 8),
  (244020, 247807, 7),
  (252193, 256366, 10),
  (282895, 283834, 17),
  (287594, 288624, 2),
  (314145, 315789, 15),
  (325078, 331140, 10),
  (350115, 351393, 7),
  (372320, 372807, 35),
  (395535, 397894, 9),
  (402106, 404605, 7),
  (425838, 426691, 16),
  (430452, 431578, 26)
]

private theorem case28 : Case 28 := by
  exact caseChecked (M := 28) (Q := 1000000) (W := 1023)
    (an := 9) (ad := 50) (bn := 17) (bd := 100) (P := arcs28) (T := 523588)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs29 : List Arc := [
  (45767, 55639, 7),
  (135088, 136116, 17),
  (139746, 140977, 10),
  (162989, 164473, 10),
  (195247, 197894, 6),
  (244020, 247807, 4),
  (252193, 255639, 8),
  (277677, 277894, 64),
  (282895, 283834, 23),
  (315790, 317894, 8),
  (335527, 341353, 6),
  (350115, 351393, 2),
  (395535, 397894, 7),
  (402106, 404605, 6),
  (409357, 410216, 7),
  (430452, 431578, 5),
  (487219, 497807, 1)
]

private theorem case29 : Case 29 := by
  exact caseChecked (M := 29) (Q := 1000000) (W := 1023)
    (an := 9) (ad := 50) (bn := 9) (bd := 50) (P := arcs29) (T := 315895)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs30 : List Arc := [
  (43860, 54093, 18),
  (130731, 131578, 24),
  (135088, 136116, 1),
  (162989, 164473, 23),
  (168860, 169924, 19),
  (195907, 197894, 1),
  (202106, 204334, 8),
  (216166, 217105, 46),
  (244020, 247807, 15),
  (252193, 255639, 15),
  (282895, 283834, 16),
  (287594, 288624, 44),
  (315790, 317894, 33),
  (325078, 331140, 7),
  (335527, 341353, 5),
  (348179, 351393, 5),
  (377193, 377495, 25),
  (395535, 397894, 24),
  (402106, 404605, 27),
  (409357, 410216, 16),
  (430452, 431578, 41),
  (435088, 435855, 64),
  (487219, 497807, 4)
]

private theorem case30 : Case 30 := by
  exact caseChecked (M := 30) (Q := 1000000) (W := 1023)
    (an := 17) (ad := 100) (bn := 17) (bd := 100) (P := arcs30) (T := 931797)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs31 : List Arc := [
  (42106, 52631, 16),
  (122808, 123355, 44),
  (126645, 127334, 36),
  (140351, 140977, 2),
  (163585, 164912, 33),
  (168422, 169924, 2),
  (202106, 204334, 32),
  (208712, 210526, 21),
  (244666, 248120, 22),
  (251880, 255639, 6),
  (261209, 263157, 11),
  (282895, 283834, 37),
  (287594, 288624, 36),
  (292021, 292569, 54),
  (315790, 317894, 24),
  (325747, 331384, 6),
  (335283, 341353, 9),
  (348179, 349928, 17),
  (395535, 397894, 20),
  (402106, 403982, 6),
  (425838, 426691, 19),
  (435088, 435855, 64),
  (473685, 477894, 5),
  (487909, 497975, 5)
]

private theorem case31 : Case 31 := by
  exact caseChecked (M := 31) (Q := 1000000) (W := 1023)
    (an := 9) (ad := 50) (bn := 17) (bd := 100) (P := arcs31) (T := 959881)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs32 : List Arc := [
  (40486, 51246, 13),
  (122808, 123355, 3),
  (126645, 127334, 12),
  (140351, 140977, 8),
  (144737, 145510, 8),
  (163585, 164912, 10),
  (168422, 169924, 10),
  (195907, 198245, 17),
  (201755, 204334, 3),
  (244666, 248120, 14),
  (251880, 255639, 11),
  (282895, 283834, 21),
  (292021, 292569, 64),
  (317175, 319548, 25),
  (325747, 331384, 6),
  (335283, 340720, 8),
  (359023, 359649, 56),
  (372933, 373355, 35),
  (396122, 398245, 22),
  (401755, 403982, 11),
  (409357, 410216, 17),
  (425838, 426691, 6),
  (435088, 435855, 54),
  (439145, 439628, 7),
  (475070, 479532, 10),
  (487909, 497975, 5)
]

private theorem case32 : Case 32 := by
  exact caseChecked (M := 32) (Q := 1000000) (W := 1023)
    (an := 9) (ad := 50) (bn := 9) (bd := 50) (P := arcs32) (T := 798392)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs33 : List Arc := [
  (38987, 49932, 14),
  (115790, 116099, 39),
  (119196, 119617, 35),
  (122808, 123355, 9),
  (140351, 140977, 9),
  (168422, 169924, 27),
  (195907, 198245, 11),
  (201755, 203778, 15),
  (208712, 209141, 53),
  (244666, 248120, 16),
  (251880, 255060, 11),
  (268422, 268847, 22),
  (292021, 292569, 49),
  (317175, 319548, 15),
  (325747, 331384, 9),
  (335283, 340720, 3),
  (346643, 349928, 15),
  (372933, 373355, 32),
  (396122, 398245, 27),
  (401755, 403982, 8),
  (425838, 426691, 54),
  (439145, 439628, 64),
  (475070, 479532, 11),
  (488530, 498120, 7)
]

private theorem case33 : Case 33 := by
  exact caseChecked (M := 33) (Q := 1000000) (W := 1023)
    (an := 19) (ad := 100) (bn := 9) (bd := 50) (P := arcs33) (T := 870114)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs34 : List Arc := [
  (37594, 48684, 9),
  (73309, 73684, 64),
  (122808, 123355, 8),
  (140351, 140977, 37),
  (144737, 145510, 20),
  (163585, 164912, 10),
  (168422, 169924, 2),
  (201755, 203778, 2),
  (244666, 248120, 10),
  (251880, 255060, 7),
  (292021, 292569, 42),
  (317175, 319548, 11),
  (335088, 340720, 9),
  (346643, 348684, 8),
  (372933, 373355, 34),
  (396122, 398245, 23),
  (401755, 403982, 14),
  (407895, 408906, 13),
  (476316, 480943, 9),
  (488530, 498120, 4)
]

private theorem case34 : Case 34 := by
  exact caseChecked (M := 34) (Q := 1000000) (W := 1023)
    (an := 19) (ad := 100) (bn := 9) (bd := 50) (P := arcs34) (T := 547564)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs35 : List Arc := [
  (36298, 47496, 10),
  (70781, 71887, 12),
  (115790, 116099, 28),
  (140351, 141353, 6),
  (168422, 169448, 5),
  (185596, 185855, 37),
  (190612, 191850, 2),
  (196406, 198245, 25),
  (201755, 203778, 5),
  (213717, 214793, 38),
  (245187, 248355, 19),
  (251645, 255060, 1),
  (259763, 261772, 5),
  (287219, 288088, 32),
  (318357, 320882, 8),
  (326316, 331578, 9),
  (335088, 340179, 6),
  (346643, 348684, 6),
  (372933, 373355, 64),
  (401755, 403982, 19),
  (407895, 408906, 12),
  (430076, 431009, 16),
  (476316, 480943, 10),
  (489089, 498245, 4)
]

private theorem case35 : Case 35 := by
  exact caseChecked (M := 35) (Q := 1000000) (W := 1023)
    (an := 9) (ad := 50) (bn := 9) (bd := 50) (P := arcs35) (T := 645168)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs36 : List Arc := [
  (35088, 46365, 17),
  (68422, 70175, 21),
  (115790, 116099, 10),
  (136558, 137426, 64),
  (140351, 141353, 29),
  (168422, 169448, 35),
  (185596, 185855, 57),
  (201755, 203778, 40),
  (207431, 209141, 30),
  (245187, 248355, 12),
  (251645, 255060, 21),
  (283401, 284210, 42),
  (318357, 320882, 13),
  (326316, 331578, 10),
  (335088, 340179, 7),
  (345395, 348684, 21),
  (372933, 373355, 58),
  (396122, 398245, 22),
  (401755, 403508, 2),
  (407895, 408906, 16),
  (426316, 427067, 45),
  (430076, 431009, 48),
  (477444, 482173, 16),
  (489089, 498245, 10)
]

private theorem case36 : Case 36 := by
  exact caseChecked (M := 36) (Q := 1000000) (W := 1023)
    (an := 9) (ad := 50) (bn := 17) (bd := 100) (P := arcs36) (T := 1169642)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs37 : List Arc := [
  (33956, 45287, 18),
  (66214, 68543, 14),
  (136558, 137426, 42),
  (144361, 145057, 57),
  (164015, 165204, 22),
  (168129, 169448, 6),
  (196406, 198496, 20),
  (201504, 203778, 8),
  (207431, 208078, 64),
  (245187, 248355, 21),
  (251645, 254589, 12),
  (283401, 284210, 45),
  (287219, 288088, 35),
  (318357, 320882, 15),
  (334929, 340179, 16),
  (345395, 347613, 35),
  (376645, 376955, 21),
  (391528, 392344, 12),
  (401504, 403508, 17),
  (407895, 408906, 57),
  (430076, 431009, 64),
  (466341, 467105, 47),
  (477444, 482173, 15),
  (489597, 498355, 11)
]

private theorem case37 : Case 37 := by
  exact caseChecked (M := 37) (Q := 1000000) (W := 1023)
    (an := 9) (ad := 50) (bn := 17) (bd := 100) (P := arcs37) (T := 1187235)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs38 : List Arc := [
  (32895, 44258, 15),
  (64145, 66985, 17),
  (144361, 145057, 47),
  (164015, 165204, 5),
  (191730, 192982, 26),
  (196406, 198496, 21),
  (201504, 203349, 17),
  (207431, 208078, 64),
  (245187, 248355, 20),
  (251645, 254589, 9),
  (266254, 267008, 8),
  (283401, 284210, 35),
  (287219, 288088, 22),
  (290859, 291399, 46),
  (319378, 321981, 5),
  (326806, 331738, 8),
  (334929, 339712, 12),
  (345395, 347613, 25),
  (354490, 355889, 26),
  (391528, 392344, 23),
  (426316, 427067, 40),
  (430076, 430622, 3),
  (433855, 434547, 18),
  (478469, 483253, 19),
  (489597, 498355, 9)
]

private theorem case38 : Case 38 := by
  exact caseChecked (M := 38) (Q := 1000000) (W := 1023)
    (an := 17) (ad := 100) (bn := 17) (bd := 100) (P := arcs38) (T := 1009069)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs39 : List Arc := [
  (31898, 43274, 17),
  (62201, 65497, 32),
  (140759, 141353, 56),
  (144361, 145057, 62),
  (164015, 165204, 24),
  (191730, 192982, 23),
  (201504, 203349, 4),
  (207431, 208078, 34),
  (217639, 218228, 5),
  (245615, 248538, 10),
  (251462, 254589, 19),
  (258647, 260651, 3),
  (283401, 284210, 26),
  (319378, 321981, 8),
  (326806, 331738, 12),
  (334929, 339712, 5),
  (344361, 347613, 28),
  (391528, 392344, 19),
  (396573, 398496, 11),
  (401504, 403508, 30),
  (406828, 407894, 37),
  (426316, 427067, 64),
  (433855, 434547, 48),
  (478469, 483253, 20),
  (490059, 498452, 12)
]

private theorem case39 : Case 39 := by
  exact caseChecked (M := 39) (Q := 1000000) (W := 1023)
    (an := 17) (ad := 100) (bn := 17) (bd := 100) (P := arcs39) (T := 1189498)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs40 : List Arc := [
  (30960, 42334, 13),
  (60372, 64073, 21),
  (120301, 120667, 4),
  (126316, 126855, 22),
  (140759, 141353, 59),
  (144361, 145057, 29),
  (191730, 192982, 23),
  (201504, 203349, 17),
  (207431, 208078, 4),
  (211912, 213032, 26),
  (240275, 241820, 3),
  (245615, 248538, 13),
  (251462, 254589, 12),
  (290859, 291399, 35),
  (319378, 321981, 6),
  (334796, 339712, 18),
  (344361, 346681, 18),
  (396573, 398496, 7),
  (401504, 403508, 24),
  (406828, 407894, 24),
  (423392, 423684, 3),
  (426316, 427067, 64),
  (437247, 437740, 2),
  (479406, 484210, 17),
  (490059, 498452, 8)
]

private theorem case40 : Case 40 := by
  exact caseChecked (M := 40) (Q := 1000000) (W := 1023)
    (an := 17) (ad := 100) (bn := 17) (bd := 100) (P := arcs40) (T := 916807)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs41 : List Arc := [
  (30076, 41433, 12),
  (58647, 62709, 23),
  (140759, 141353, 33),
  (144361, 145057, 47),
  (201504, 203349, 23),
  (206478, 208078, 13),
  (245615, 248538, 18),
  (251462, 254199, 5),
  (280294, 280701, 19),
  (287219, 287719, 64),
  (290859, 291399, 37),
  (320269, 322901, 10),
  (327232, 331871, 13),
  (334796, 339305, 3),
  (344361, 346681, 14),
  (352774, 354385, 25),
  (396573, 398496, 18),
  (401504, 403135, 16),
  (406828, 407894, 9),
  (479406, 484210, 13),
  (490482, 498538, 8)
]

private theorem case41 : Case 41 := by
  exact caseChecked (M := 41) (Q := 1000000) (W := 1023)
    (an := 17) (ad := 100) (bn := 17) (bd := 100) (P := arcs41) (T := 841384)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs42 : List Arc := [
  (29240, 40570, 15),
  (57018, 61403, 40),
  (140759, 141604, 33),
  (168129, 169092, 8),
  (192610, 192982, 23),
  (201316, 203349, 31),
  (206478, 207236, 1),
  (245615, 248538, 18),
  (251462, 254199, 9),
  (257760, 259725, 7),
  (280294, 280701, 54),
  (283753, 284461, 7),
  (286968, 287719, 6),
  (313597, 314404, 24),
  (320269, 322901, 12),
  (327232, 331871, 8),
  (334796, 339305, 12),
  (343491, 346681, 16),
  (396930, 398684, 14),
  (401316, 403135, 24),
  (406828, 407894, 29),
  (426652, 427318, 2),
  (429825, 430622, 64),
  (480264, 485064, 19),
  (490482, 498538, 10)
]

private theorem case42 : Case 42 := by
  exact caseChecked (M := 42) (Q := 1000000) (W := 1023)
    (an := 17) (ad := 100) (bn := 4) (bd := 25) (P := arcs42) (T := 1092156)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs43 : List Arc := [
  (28450, 39742, 18),
  (55477, 60150, 33),
  (120301, 120667, 13),
  (140759, 141604, 22),
  (192610, 193838, 39),
  (196797, 198684, 49),
  (201316, 203007, 22),
  (220796, 221052, 16),
  (240275, 241820, 12),
  (245973, 248684, 17),
  (251316, 254199, 15),
  (280294, 280701, 34),
  (283753, 284461, 24),
  (320269, 322901, 14),
  (327605, 331983, 17),
  (334683, 339305, 8),
  (343491, 345864, 15),
  (352774, 353070, 10),
  (373318, 373684, 64),
  (392449, 393351, 8),
  (396930, 398684, 10),
  (423392, 423684, 41),
  (429825, 430622, 61),
  (470462, 472299, 27),
  (480264, 485064, 23),
  (490871, 498614, 12)
]

private theorem case43 : Case 43 := by
  exact caseChecked (M := 43) (Q := 1000000) (W := 1023)
    (an := 17) (ad := 100) (bn := 17) (bd := 100) (P := arcs43) (T := 1249657)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs44 : List Arc := [
  (27701, 38947, 20),
  (54017, 58947, 25),
  (134503, 135167, 15),
  (137560, 138310, 20),
  (144111, 144736, 24),
  (188597, 189223, 64),
  (192610, 193838, 51),
  (196797, 198684, 45),
  (201316, 203007, 43),
  (215539, 216247, 61),
  (245973, 248684, 18),
  (251316, 254199, 18),
  (283753, 284461, 17),
  (286968, 287719, 8),
  (321053, 323684, 8),
  (327605, 331983, 15),
  (334683, 338947, 10),
  (343491, 345864, 26),
  (351316, 353070, 29),
  (401316, 403135, 1),
  (423392, 423684, 9),
  (429825, 430622, 53),
  (433015, 433638, 19),
  (470462, 472299, 32),
  (481053, 485829, 21),
  (490871, 498614, 16)
]

private theorem case44 : Case 44 := by
  exact caseChecked (M := 44) (Q := 1000000) (W := 1023)
    (an := 17) (ad := 100) (bn := 4) (bd := 25) (P := arcs44) (T := 1393789)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs45 : List Arc := [
  (26991, 38183, 16),
  (52632, 57791, 17),
  (141053, 141604, 26),
  (144111, 144736, 26),
  (192610, 193838, 6),
  (201316, 203007, 14),
  (206478, 207236, 4),
  (210527, 211646, 49),
  (241053, 242618, 1),
  (245973, 248684, 19),
  (251316, 253869, 8),
  (283753, 284461, 47),
  (321053, 323684, 14),
  (327605, 331983, 5),
  (334683, 338947, 21),
  (342748, 345864, 9),
  (396930, 398684, 10),
  (401316, 403135, 43),
  (406016, 407089, 43),
  (423392, 423684, 13),
  (426652, 427318, 9),
  (433015, 433638, 64),
  (471621, 473684, 34),
  (481053, 485829, 23),
  (491229, 498684, 9)
]

private theorem case45 : Case 45 := by
  exact caseChecked (M := 45) (Q := 1000000) (W := 1023)
    (an := 17) (ad := 100) (bn := 4) (bd := 25) (P := arcs45) (T := 1107985)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs46 : List Arc := [
  (26316, 37449, 9),
  (51316, 56680, 23),
  (131579, 132163, 34),
  (144111, 144736, 19),
  (197111, 198684, 7),
  (201316, 203007, 26),
  (205742, 207236, 31),
  (245973, 248684, 11),
  (251316, 253869, 11),
  (257038, 258947, 2),
  (263158, 264232, 2),
  (283753, 284461, 29),
  (314758, 315789, 15),
  (321053, 323684, 20),
  (327936, 332080, 7),
  (334587, 338947, 7),
  (342748, 345141, 7),
  (358396, 358947, 8),
  (396930, 398684, 12),
  (401316, 402834, 1),
  (406016, 407089, 5),
  (410288, 410732, 4),
  (433015, 433638, 13),
  (435927, 436403, 64),
  (471621, 473684, 10),
  (481782, 486521, 13),
  (491229, 498684, 9)
]

private theorem case46 : Case 46 := by
  exact caseChecked (M := 46) (Q := 1000000) (W := 1023)
    (an := 17) (ad := 100) (bn := 17) (bd := 100) (P := arcs46) (T := 807367)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs47 : List Arc := [
  (25674, 36742, 8),
  (50065, 55610, 12),
  (126097, 126539, 19),
  (141053, 141604, 27),
  (201170, 203007, 6),
  (205742, 206554, 18),
  (241053, 242618, 20),
  (246277, 248803, 7),
  (251197, 253869, 8),
  (257038, 258947, 9),
  (286968, 287449, 18),
  (314758, 315789, 4),
  (321748, 324357, 7),
  (327936, 332080, 8),
  (334587, 338629, 13),
  (342748, 345141, 7),
  (393189, 394124, 11),
  (397220, 398830, 21),
  (401170, 402834, 15),
  (406016, 407089, 26),
  (426652, 427318, 64),
  (435927, 436403, 34),
  (472692, 474937, 23),
  (481782, 486521, 12),
  (491560, 498746, 5)
]

private theorem case47 : Case 47 := by
  exact caseChecked (M := 47) (Q := 1000000) (W := 1023)
    (an := 9) (ad := 50) (bn := 17) (bd := 100) (P := arcs47) (T := 725224)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs48 : List Arc := [
  (25063, 36062, 7),
  (48873, 54580, 4),
  (72682, 73099, 34),
  (141053, 141604, 12),
  (164340, 165413, 7),
  (167920, 168818, 14),
  (193320, 194508, 22),
  (197111, 198830, 20),
  (205742, 206554, 2),
  (241716, 243274, 26),
  (246277, 248803, 6),
  (251197, 253869, 5),
  (281053, 281464, 16),
  (284012, 284461, 10),
  (286968, 287449, 64),
  (321748, 324357, 8),
  (327936, 332080, 12),
  (342106, 345141, 9),
  (397220, 398830, 4),
  (401170, 402834, 18),
  (429825, 430340, 4),
  (472692, 474937, 24),
  (482457, 487148, 7),
  (491560, 498746, 4)
]

private theorem case48 : Case 48 := by
  exact caseChecked (M := 48) (Q := 1000000) (W := 1023)
    (an := 9) (ad := 50) (bn := 9) (bd := 50) (P := arcs48) (T := 565536)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs49 : List Arc := [
  (24480, 35406, 9),
  (47736, 53588, 8),
  (70992, 71770, 32),
  (123524, 123903, 3),
  (164594, 165570, 5),
  (171333, 172064, 9),
  (193320, 194508, 24),
  (197111, 198830, 30),
  (205742, 206554, 31),
  (213886, 214654, 2),
  (241716, 243274, 24),
  (246277, 248803, 20),
  (262014, 263157, 37),
  (284012, 284640, 13),
  (315790, 316985, 18),
  (321748, 324357, 5),
  (328230, 332163, 11),
  (334503, 338629, 14),
  (356726, 357497, 29),
  (397220, 398830, 4),
  (401170, 402834, 13),
  (410288, 410732, 19),
  (429646, 430340, 64),
  (438597, 438947, 15),
  (473685, 476076, 13),
  (482457, 487148, 19)
]

private theorem case49 : Case 49 := by
  exact caseChecked (M := 49) (Q := 1000000) (W := 1023)
    (an := 9) (ad := 50) (bn := 9) (bd := 50) (P := arcs49) (T := 792126)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs50 : List Arc := [
  (23924, 34774, 11),
  (46651, 52631, 10),
  (69378, 70488, 44),
  (138287, 138947, 56),
  (164594, 165570, 19),
  (167764, 168818, 28),
  (193320, 194508, 2),
  (205742, 206554, 35),
  (209430, 210526, 40),
  (241716, 243274, 7),
  (246277, 248803, 17),
  (251197, 253588, 6),
  (256439, 258284, 5),
  (262014, 263157, 50),
  (284012, 284640, 54),
  (315790, 316985, 9),
  (322369, 324942, 36),
  (328230, 332163, 20),
  (397220, 398830, 37),
  (401170, 402834, 25),
  (405376, 406432, 6),
  (429646, 430340, 64),
  (438597, 438947, 7),
  (473685, 476076, 11),
  (483083, 487719, 22),
  (491867, 498803, 4)
]

private theorem case50 : Case 50 := by
  exact caseChecked (M := 50) (Q := 1000000) (W := 1023)
    (an := 9) (ad := 50) (bn := 9) (bd := 50) (P := arcs50) (T := 1048575)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs51 : List Arc := [
  (23392, 34164, 11),
  (45615, 51708, 9),
  (67837, 69252, 49),
  (138287, 138947, 49),
  (164594, 165570, 15),
  (167764, 168818, 17),
  (171333, 172064, 10),
  (189673, 190369, 12),
  (205156, 206554, 22),
  (246538, 248903, 11),
  (251097, 253588, 25),
  (256439, 258284, 24),
  (284012, 284640, 28),
  (316713, 318029, 11),
  (322369, 324942, 38),
  (328230, 332163, 13),
  (341546, 344497, 6),
  (393797, 394736, 64),
  (397220, 398830, 31),
  (401170, 402585, 21),
  (409238, 409774, 1),
  (429646, 430340, 42),
  (432405, 432969, 64),
  (474608, 477116, 26),
  (483083, 487719, 9),
  (492152, 498855, 6)
]

private theorem case51 : Case 51 := by
  exact caseChecked (M := 51) (Q := 1000000) (W := 1023)
    (an := 9) (ad := 50) (bn := 9) (bd := 50) (P := arcs51) (T := 1037870)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs52 : List Arc := [
  (22884, 33575, 6),
  (44623, 50816, 22),
  (66362, 68058, 64),
  (133069, 133603, 22),
  (143932, 144497, 21),
  (164594, 165570, 41),
  (197369, 198947, 19),
  (205156, 205989, 51),
  (237321, 237986, 14),
  (246538, 248903, 3),
  (251097, 253588, 34),
  (286789, 287449, 54),
  (289474, 289952, 51),
  (316713, 318029, 14),
  (322369, 324942, 32),
  (328494, 332236, 10),
  (341546, 343920, 24),
  (355264, 356203, 23),
  (393797, 394736, 56),
  (401053, 402585, 12),
  (405376, 406432, 44),
  (409238, 409774, 5),
  (426901, 427497, 9),
  (474608, 477116, 3),
  (483667, 488241, 23),
  (492152, 498855, 9)
]

private theorem case52 : Case 52 := by
  exact caseChecked (M := 52) (Q := 1000000) (W := 1023)
    (an := 9) (ad := 50) (bn := 9) (bd := 50) (P := arcs52) (T := 1121429)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs53 : List Arc := [
  (22397, 33006, 16),
  (43674, 49955, 10),
  (64950, 66904, 56),
  (164594, 165570, 18),
  (167764, 168599, 22),
  (193906, 195046, 52),
  (197369, 198947, 47),
  (205156, 205989, 27),
  (216719, 217224, 28),
  (242287, 243823, 32),
  (246538, 248903, 48),
  (251097, 253345, 11),
  (281626, 282025, 32),
  (284012, 284640, 64),
  (316713, 318029, 9),
  (322926, 325456, 32),
  (334430, 338090, 13),
  (341546, 343920, 33),
  (348013, 349953, 8),
  (393797, 394736, 63),
  (397460, 398947, 11),
  (426901, 427497, 51),
  (432405, 432969, 25),
  (434956, 435406, 46),
  (475469, 478070, 36),
  (483667, 488241, 10),
  (492418, 498903, 5)
]

private theorem case53 : Case 53 := by
  exact caseChecked (M := 53) (Q := 1000000) (W := 1023)
    (an := 9) (ad := 50) (bn := 9) (bd := 50) (P := arcs53) (T := 1335110)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs54 : List Arc := [
  (21930, 32456, 2),
  (42764, 49122, 21),
  (63597, 65789, 33),
  (141275, 141783, 10),
  (164594, 165570, 17),
  (167764, 168599, 30),
  (190563, 191295, 22),
  (193906, 195046, 15),
  (197369, 198947, 40),
  (205156, 205989, 28),
  (212551, 213345, 56),
  (242287, 243823, 11),
  (246538, 248903, 34),
  (255934, 257713, 2),
  (281626, 282025, 64),
  (317544, 318947, 6),
  (322926, 325456, 24),
  (328494, 332236, 1),
  (334430, 338090, 7),
  (341053, 343920, 21),
  (393797, 394736, 23),
  (397460, 398947, 1),
  (404859, 405887, 11),
  (409238, 409774, 7),
  (426901, 427497, 16),
  (475469, 478070, 13),
  (484211, 488721, 22),
  (492418, 498903, 3)
]

private theorem case54 : Case 54 := by
  exact caseChecked (M := 54) (Q := 1000000) (W := 1023)
    (an := 9) (ad := 50) (bn := 9) (bd := 50) (P := arcs54) (T := 923015)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs55 : List Arc := [
  (41891, 48317, 30),
  (62299, 64710, 36),
  (164798, 165692, 33),
  (167642, 168599, 27),
  (190563, 191295, 48),
  (205156, 205989, 25),
  (208541, 209602, 17),
  (242287, 243823, 30),
  (246765, 248987, 26),
  (251013, 253345, 6),
  (281626, 282025, 64),
  (286789, 287243, 7),
  (322926, 325456, 20),
  (328732, 332301, 16),
  (334366, 338090, 1),
  (341053, 343399, 35),
  (353974, 355040, 54),
  (394306, 395233, 25),
  (397460, 398947, 45),
  (401053, 402585, 19),
  (434956, 435406, 40),
  (476273, 478947, 14),
  (484211, 488721, 30),
  (492667, 498947, 3)
]

private theorem case55 : Case 55 := by
  exact caseChecked (M := 55) (Q := 1000000) (W := 1023)
    (an := 9) (ad := 50) (bn := 9) (bd := 50) (P := arcs55) (T := 1135349)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs56 : List Arc := [
  (41053, 47538, 23),
  (61053, 63667, 45),
  (141275, 141917, 1),
  (164798, 165692, 26),
  (167642, 168599, 16),
  (190563, 191295, 4),
  (197585, 198947, 11),
  (201053, 202497, 27),
  (204679, 205989, 39),
  (242785, 244289, 26),
  (246765, 248987, 9),
  (281626, 282025, 31),
  (284211, 284774, 5),
  (286655, 287243, 11),
  (317544, 318947, 19),
  (323430, 325910, 10),
  (328732, 332301, 19),
  (347166, 349122, 15),
  (394306, 395233, 6),
  (397460, 398947, 17),
  (404859, 405887, 10),
  (427093, 427631, 64),
  (429512, 430127, 25),
  (476273, 478947, 1),
  (484720, 489164, 26),
  (492667, 498947, 4)
]

private theorem case56 : Case 56 := by
  exact caseChecked (M := 56) (Q := 1000000) (W := 1023)
    (an := 9) (ad := 50) (bn := 17) (bd := 100) (P := arcs56) (T := 877599)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs57 : List Arc := [
  (20640, 30910, 2),
  (40248, 46783, 25),
  (59856, 62656, 38),
  (138839, 139427, 64),
  (167642, 168599, 28),
  (197585, 199043, 13),
  (200957, 202497, 30),
  (204679, 205513, 11),
  (238931, 239766, 11),
  (242785, 244289, 13),
  (246765, 248987, 30),
  (260234, 261432, 12),
  (284211, 284774, 51),
  (318296, 319761, 7),
  (323430, 325910, 24),
  (328732, 332301, 18),
  (334366, 337860, 4),
  (340616, 343399, 13),
  (394306, 395233, 28),
  (400957, 402376, 27),
  (404859, 405887, 44),
  (429512, 430127, 61),
  (468591, 469556, 14),
  (477026, 479757, 20),
  (484720, 489164, 20),
  (492899, 498987, 4)
]

private theorem case57 : Case 57 := by
  exact caseChecked (M := 57) (Q := 1000000) (W := 1023)
    (an := 9) (ad := 50) (bn := 17) (bd := 100) (P := arcs57) (T := 1080107)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs58 : List Arc := [
  (20243, 30427, 6),
  (39474, 46052, 19),
  (58705, 61677, 47),
  (138839, 139427, 19),
  (164798, 165692, 35),
  (167642, 168599, 13),
  (194398, 195488, 41),
  (197585, 199043, 50),
  (200957, 202302, 15),
  (215226, 215789, 64),
  (246765, 248987, 13),
  (251013, 253132, 20),
  (255503, 257215, 15),
  (260234, 261432, 19),
  (318296, 319761, 3),
  (323430, 325910, 33),
  (334308, 337860, 19),
  (340616, 342927, 16),
  (352827, 353989, 13),
  (394306, 395233, 17),
  (397661, 399043, 27),
  (429512, 430127, 48),
  (431942, 432456, 2),
  (469573, 470705, 22),
  (477026, 479757, 16),
  (485198, 489572, 22),
  (492899, 498987, 2)
]

private theorem case58 : Case 58 := by
  exact caseChecked (M := 58) (Q := 1000000) (W := 1023)
    (an := 17) (ad := 100) (bn := 17) (bd := 100) (P := arcs58) (T := 1140608)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs59 : List Arc := [
  (19861, 29959, 6),
  (38729, 45344, 20),
  (57597, 60728, 51),
  (141448, 141917, 5),
  (164798, 165692, 8),
  (167642, 168421, 21),
  (194398, 195488, 38),
  (197585, 199043, 12),
  (200957, 202302, 9),
  (211450, 212251, 63),
  (242785, 244289, 20),
  (246964, 249060, 11),
  (250940, 253132, 30),
  (284211, 284774, 1),
  (286655, 287243, 53),
  (323887, 326315, 19),
  (334308, 337651, 17),
  (340616, 342927, 25),
  (346412, 348370, 19),
  (397661, 399043, 5),
  (400957, 402376, 31),
  (404433, 405427, 64),
  (408383, 408973, 17),
  (431942, 432456, 39),
  (469573, 470705, 11),
  (477733, 480506, 23),
  (485198, 489572, 11),
  (493118, 499025, 8)
]

private theorem case59 : Case 59 := by
  exact caseChecked (M := 59) (Q := 1000000) (W := 1023)
    (an := 9) (ad := 50) (bn := 17) (bd := 100) (P := arcs59) (T := 1164664)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

private def arcs60 : List Arc := [
  (19494, 29505, 8),
  (38012, 44657, 9),
  (56531, 59808, 38),
  (132011, 132456, 4),
  (167642, 168421, 16),
  (191312, 192059, 16),
  (194398, 195488, 22),
  (200957, 202302, 4),
  (207804, 208828, 30),
  (243222, 244690, 44),
  (246964, 249060, 27),
  (264082, 264802, 28),
  (323887, 326315, 11),
  (328948, 332358, 13),
  (334308, 337651, 6),
  (340226, 342927, 14),
  (346412, 347687, 15),
  (394737, 395644, 18),
  (400957, 402376, 37),
  (404433, 405427, 5),
  (431942, 432456, 64),
  (434211, 434634, 35),
  (477733, 480506, 23),
  (493118, 499025, 4)
]

private theorem case60 : Case 60 := by
  exact caseChecked (M := 60) (Q := 1000000) (W := 1023)
    (an := 9) (ad := 50) (bn := 9) (bd := 50) (P := arcs60) (T := 848981)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (spanJoin (start := 1) (len := 1023) 511
      (spanJoin (start := 1) (len := 511) 255
        (spanJoin (start := 1) (len := 255) 127
          (spanJoin (start := 1) (len := 127) 63
            (spanJoin (start := 1) (len := 63) 31
              (spanChecked (start := 1) (len := 31) (by decide +kernel))
              (spanChecked (start := 32) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 64) (len := 64) 32
              (spanChecked (start := 64) (len := 32) (by decide +kernel))
              (spanChecked (start := 96) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 128) (len := 128) 64
            (spanJoin (start := 128) (len := 64) 32
              (spanChecked (start := 128) (len := 32) (by decide +kernel))
              (spanChecked (start := 160) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 192) (len := 64) 32
              (spanChecked (start := 192) (len := 32) (by decide +kernel))
              (spanChecked (start := 224) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 256) (len := 256) 128
          (spanJoin (start := 256) (len := 128) 64
            (spanJoin (start := 256) (len := 64) 32
              (spanChecked (start := 256) (len := 32) (by decide +kernel))
              (spanChecked (start := 288) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 320) (len := 64) 32
              (spanChecked (start := 320) (len := 32) (by decide +kernel))
              (spanChecked (start := 352) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 384) (len := 128) 64
            (spanJoin (start := 384) (len := 64) 32
              (spanChecked (start := 384) (len := 32) (by decide +kernel))
              (spanChecked (start := 416) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 448) (len := 64) 32
              (spanChecked (start := 448) (len := 32) (by decide +kernel))
              (spanChecked (start := 480) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (spanJoin (start := 512) (len := 512) 256
        (spanJoin (start := 512) (len := 256) 128
          (spanJoin (start := 512) (len := 128) 64
            (spanJoin (start := 512) (len := 64) 32
              (spanChecked (start := 512) (len := 32) (by decide +kernel))
              (spanChecked (start := 544) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 576) (len := 64) 32
              (spanChecked (start := 576) (len := 32) (by decide +kernel))
              (spanChecked (start := 608) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 640) (len := 128) 64
            (spanJoin (start := 640) (len := 64) 32
              (spanChecked (start := 640) (len := 32) (by decide +kernel))
              (spanChecked (start := 672) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 704) (len := 64) 32
              (spanChecked (start := 704) (len := 32) (by decide +kernel))
              (spanChecked (start := 736) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (spanJoin (start := 768) (len := 256) 128
          (spanJoin (start := 768) (len := 128) 64
            (spanJoin (start := 768) (len := 64) 32
              (spanChecked (start := 768) (len := 32) (by decide +kernel))
              (spanChecked (start := 800) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 832) (len := 64) 32
              (spanChecked (start := 832) (len := 32) (by decide +kernel))
              (spanChecked (start := 864) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (spanJoin (start := 896) (len := 128) 64
            (spanJoin (start := 896) (len := 64) 32
              (spanChecked (start := 896) (len := 32) (by decide +kernel))
              (spanChecked (start := 928) (len := 32) (by decide +kernel))
              (by decide))
            (spanJoin (start := 960) (len := 64) 32
              (spanChecked (start := 960) (len := 32) (by decide +kernel))
              (spanChecked (start := 992) (len := 32) (by decide +kernel))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (spanChecked (start := 1024) (len := 0) (by decide +kernel))
    (by decide)

end RunnerProof

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro M hmin hmax
  change RunnerProof.Case M
  interval_cases M
  · exact RunnerProof.case7
  · exact RunnerProof.case8
  · exact RunnerProof.case9
  · exact RunnerProof.case10
  · exact RunnerProof.case11
  · exact RunnerProof.case12
  · exact RunnerProof.case13
  · exact RunnerProof.case14
  · exact RunnerProof.case15
  · exact RunnerProof.case16
  · exact RunnerProof.case17
  · exact RunnerProof.case18
  · exact RunnerProof.case19
  · exact RunnerProof.case20
  · exact RunnerProof.case21
  · exact RunnerProof.case22
  · exact RunnerProof.case23
  · exact RunnerProof.case24
  · exact RunnerProof.case25
  · exact RunnerProof.case26
  · exact RunnerProof.case27
  · exact RunnerProof.case28
  · exact RunnerProof.case29
  · exact RunnerProof.case30
  · exact RunnerProof.case31
  · exact RunnerProof.case32
  · exact RunnerProof.case33
  · exact RunnerProof.case34
  · exact RunnerProof.case35
  · exact RunnerProof.case36
  · exact RunnerProof.case37
  · exact RunnerProof.case38
  · exact RunnerProof.case39
  · exact RunnerProof.case40
  · exact RunnerProof.case41
  · exact RunnerProof.case42
  · exact RunnerProof.case43
  · exact RunnerProof.case44
  · exact RunnerProof.case45
  · exact RunnerProof.case46
  · exact RunnerProof.case47
  · exact RunnerProof.case48
  · exact RunnerProof.case49
  · exact RunnerProof.case50
  · exact RunnerProof.case51
  · exact RunnerProof.case52
  · exact RunnerProof.case53
  · exact RunnerProof.case54
  · exact RunnerProof.case55
  · exact RunnerProof.case56
  · exact RunnerProof.case57
  · exact RunnerProof.case58
  · exact RunnerProof.case59
  · exact RunnerProof.case60

