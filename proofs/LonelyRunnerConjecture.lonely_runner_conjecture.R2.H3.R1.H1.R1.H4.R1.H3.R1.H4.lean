import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H3_R1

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

private theorem bandPrefix_shift (d c k z : ℕ) (hd : 0 < d) :
    bandPrefix (d * k + z) d c = k * c + bandPrefix z d c := by
  simp only [bandPrefix, Nat.mul_add_div hd, Nat.mul_add_mod, Nat.add_mul, Nat.add_assoc]

private def minNat (a b : ℕ) : ℕ := bif a.ble b then a else b

private theorem minNat_eq (a b : ℕ) : minNat a b = min a b := by
  cases h : a.ble b
  · have hle : b ≤ a := by
      by_contra! hlt
      simp [Nat.ble_eq_true_of_le hlt.le] at h
    simp [minNat, h, min_eq_right hle]
  · simp [minNat, h, min_eq_left (Nat.ble_eq.mp h)]

/-- The opening partial band and any subsequent bands, measured from the starting phase. -/
private def segmentMass (period width phase gap : ℕ) : ℕ :=
  let head := minNat gap (Nat.sub width phase)
  let untilNext := Nat.sub period phase
  bif gap.ble untilNext then head else
    let rest := Nat.sub gap untilNext
    Nat.add head (bif rest.blt period then minNat width rest else bandPrefix rest period width)

private theorem segmentMass_eq (d c r g : ℕ) (hd : 0 < d) (hc : c ≤ d) (hr : r < d) :
    segmentMass d c r g = bandPrefix (r + g) d c - min c r := by
  unfold segmentMass
  change (bif g.ble (d - r) then minNat g (c - r) else
    minNat g (c - r) + (bif (g - (d - r)).blt d then minNat c (g - (d - r))
      else bandPrefix (g - (d - r)) d c)) = _
  simp only [minNat_eq]
  have hrest : (bif (g - (d - r)).blt d then min c (g - (d - r))
      else bandPrefix (g - (d - r)) d c) = bandPrefix (g - (d - r)) d c := by
    cases h : (g - (d - r)).blt d
    · rfl
    · have h := Nat.blt_eq.mp h
      simp [bandPrefix, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
  rw [hrest]
  suffices h : min g (c - r) + bandPrefix (g - (d - r)) d c = bandPrefix (r + g) d c - min c r by
    cases hgap : g.ble (d - r)
    · exact h
    · have hz : g - (d - r) = 0 := Nat.sub_eq_zero_of_le (Nat.ble_eq.mp hgap)
      simpa [hz, bandPrefix] using h
  by_cases h : r + g < d
  · simp only [show g - (d - r) = 0 by omega, bandPrefix,
      Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, Nat.zero_div, Nat.zero_mod, Nat.zero_mul,
      Nat.zero_add, min_zero, Nat.add_zero]
    omega
  · rw [show r + g = d * 1 + (g - (d - r)) by omega, bandPrefix_shift d c 1 _ hd, Nat.one_mul]
    have hx : min g (c - r) = c - min c r := by omega
    omega

private theorem bandPrefix_mono (d c : ℕ) : Monotone (fun x => bandPrefix x d c) := by
  intro a b hab
  change bandPrefix a d c ≤ bandPrefix b d c
  have hq := Nat.div_le_div_right (c := d) hab
  by_cases heq : a / d = b / d
  · have ha := Nat.div_add_mod a d
    have hb := Nat.div_add_mod b d
    rw [heq] at ha
    unfold bandPrefix
    rw [heq]
    omega
  · have hmul := Nat.mul_le_mul_right c (show a / d + 1 ≤ b / d by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    unfold bandPrefix
    omega

private theorem segmentMass_eq_arcMass (Q w a b : ℕ) :
    segmentMass (19 * Q) (2 * Q) ((19 * w * a + Q) % (19 * Q)) (19 * w * (b - a)) =
      arcMass Q w a b := by
  by_cases hQ : Q = 0
  · subst Q
    simp [segmentMass, minNat_eq, arcMass, bandPrefix]
  let d := 19 * Q
  let c := 2 * Q
  let x := 19 * w * a + Q
  let y := 19 * w * b + Q
  have hd : 0 < d := by dsimp [d]; omega
  have hc : c ≤ d := by dsimp [c, d]; omega
  change segmentMass d c (x % d) (19 * w * (b - a)) = bandPrefix y d c - bandPrefix x d c
  rw [segmentMass_eq d c _ _ hd hc (Nat.mod_lt x hd), Nat.mul_sub_left_distrib]
  have hxy : 19 * w * b - 19 * w * a = y - x := by dsimp [x, y]; omega
  rw [hxy]
  have hx : bandPrefix x d c = x / d * c + min c (x % d) := rfl
  by_cases hab : x ≤ y
  · have hy : y = d * (x / d) + (x % d + (y - x)) := by
      have h := Nat.div_add_mod x d
      omega
    conv_rhs => rw [hy, bandPrefix_shift d c _ _ hd, hx]
    omega
  · rw [show y - x = 0 by omega, Nat.add_zero]
    have h₁ : bandPrefix (x % d) d c = min c (x % d) := by
      simp [bandPrefix, Nat.div_eq_of_lt (Nat.mod_lt x hd), Nat.mod_eq_of_lt (Nat.mod_lt x hd)]
    rw [h₁, Nat.sub_self, Nat.sub_eq_zero_of_le (bandPrefix_mono d c (show y ≤ x by omega))]

private def fastWindowMass (Q w : ℕ) (P : List Arc) : ℕ :=
  let multiplier := Nat.mul 19 w
  let period := Nat.mul 19 Q
  let width := Nat.mul 2 Q
  P.foldl (fun acc p => Nat.add acc (Nat.mul p.2.2 (segmentMass period width
    (Nat.mod (Nat.add (Nat.mul multiplier p.1) Q) period) (Nat.mul multiplier (Nat.sub p.2.1 p.1))))) 0

private theorem fastWindowMass_eq (Q w : ℕ) (P : List Arc) :
    fastWindowMass Q w P = windowMass Q w P := by
  unfold fastWindowMass windowMass
  change P.foldl (fun acc p => acc + p.2.2 * segmentMass (19 * Q) (2 * Q)
    ((19 * w * p.1 + Q) % (19 * Q)) (19 * w * (p.2.1 - p.1))) 0 = _
  simp only [segmentMass_eq_arcMass]

private def checkSpan (Q n d : ℕ) (P : List Arc) (T start len : ℕ) : Bool :=
  (List.range' start len).all fun w =>
    (Nat.mul d (fastWindowMass Q w P)).ble (Nat.mul n (Nat.mul (Nat.mul 19 w) T))

private theorem spanChecked {Q n d : ℕ} {P : List Arc} {T start len : ℕ}
    (h : checkSpan Q n d P T start len = true) :
    ∀ w ∈ List.range' start len, windowBound Q n d P T w := by
  intro w hw
  have bound := List.all_eq_true.mp h w hw
  change (d * fastWindowMass Q w P).ble (n * (19 * w * T)) = true at bound
  rw [fastWindowMass_eq] at bound
  exact Eq.mp Nat.ble_eq bound

private def checkBlocks (Q n d : ℕ) (P : List Arc) (T start len : ℕ) : Bool :=
  (List.range ((len + 31) / 32)).all fun block =>
    checkSpan Q n d P T (start + 32 * block) (min 32 (len - 32 * block))

private theorem blocksChecked {Q n d : ℕ} {P : List Arc} {T start len : ℕ}
    (h : checkBlocks Q n d P T start len = true) :
    ∀ w ∈ List.range' start len, windowBound Q n d P T w := by
  intro w hw
  rw [List.mem_range'_1] at hw
  let block := (w - start) / 32
  have hblock : block < (len + 31) / 32 := by
    dsimp [block]
    omega
  have checked := List.all_eq_true.mp h block (List.mem_range.mpr hblock)
  apply spanChecked checked
  rw [List.mem_range'_1]
  dsimp [block]
  omega

private theorem bandPrefix_envelope (Q x : ℕ) (hQ : 0 < Q) :
    2 * x ≤ 19 * bandPrefix x (19 * Q) (2 * Q) ∧
      19 * bandPrefix x (19 * Q) (2 * Q) ≤ 2 * x + 34 * Q := by
  have hdiv := Nat.div_add_mod x (19 * Q)
  have hmod := Nat.mod_lt x (by omega : 0 < 19 * Q)
  unfold bandPrefix
  rw [Nat.mul_add, show 19 * (x / (19 * Q) * (2 * Q)) =
    2 * (19 * Q * (x / (19 * Q))) by ac_rfl]
  rcases le_total (2 * Q) (x % (19 * Q)) with h | h
  · rw [min_eq_left h]
    omega
  · rw [min_eq_right h]
    omega

private theorem arcMass_envelope (Q w a b : ℕ) (hQ : 0 < Q) :
    19 * arcMass Q w a b ≤ 38 * w * (b - a) + 34 * Q := by
  have hlo := (bandPrefix_envelope Q (19 * w * a + Q) hQ).1
  have hhi := (bandPrefix_envelope Q (19 * w * b + Q) hQ).2
  have hl := Nat.mul_sub (19 * w) b a
  unfold arcMass
  rw [Nat.mul_sub]
  have hmul : 38 * w * (b - a) = 2 * (19 * w * (b - a)) := by ring
  rw [hmul, hl]
  omega

private def totalDensity (P : List Arc) : ℕ := (P.map fun p => p.2.2).sum

private theorem windowMass_envelope (Q w : ℕ) (P : List Arc) (hQ : 0 < Q) :
    19 * windowMass Q w P ≤ 38 * w * totalMass P + 34 * Q * totalDensity P := by
  unfold windowMass totalMass totalDensity
  rw [← List.foldl_map, ← List.sum_eq_foldl]
  induction P with
  | nil => simp
  | cons p P ih =>
    simp only [List.map_cons, List.sum_cons]
    calc
      _ = p.2.2 * (19 * arcMass Q w p.1 p.2.1) +
          19 * (P.map fun q => q.2.2 * arcMass Q w q.1 q.2.1).sum := by ring
      _ ≤ p.2.2 * (38 * w * (p.2.1 - p.1) + 34 * Q) +
          (38 * w * (P.map fun q => q.2.2 * (q.2.1 - q.1)).sum +
            34 * Q * (P.map fun q => q.2.2).sum) :=
        Nat.add_le_add (Nat.mul_le_mul_left p.2.2 (arcMass_envelope Q w p.1 p.2.1 hQ)) ih
      _ = _ := by ring

private theorem highChecked {Q n d : ℕ} {P : List Arc} {T U W : ℕ}
    (hQ : 0 < Q) (hT : totalMass P = T) (hU : 1023 ≤ U)
    (hprefix : ∀ w ∈ List.range' 1024 (U - 1023), windowBound Q n d P T w)
    (hslope : 38 * d ≤ 361 * n)
    (hbound : d * (34 * Q * totalDensity P) ≤ (361 * n - 38 * d) * (U + 1) * T) :
    ∀ w ∈ List.range' 1024 (W - 1023), windowBound Q n d P T w := by
  intro w hw
  rw [List.mem_range'_1] at hw
  by_cases h : w ≤ U
  · exact hprefix w (List.mem_range'_1.mpr ⟨hw.1, by omega⟩)
  have hrest := hbound.trans (Nat.mul_le_mul_right T
    (Nat.mul_le_mul_left (361 * n - 38 * d) (show U + 1 ≤ w by omega)))
  have henv := Nat.mul_le_mul_left d (windowMass_envelope Q w P hQ)
  rw [hT] at henv
  unfold windowBound
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 19)
  calc
    _ = d * (19 * windowMass Q w P) := by ring
    _ ≤ d * (38 * w * T + 34 * Q * totalDensity P) := henv
    _ = 38 * d * w * T + d * (34 * Q * totalDensity P) := by ring
    _ ≤ 38 * d * w * T + (361 * n - 38 * d) * w * T := Nat.add_le_add_left hrest _
    _ = (38 * d + (361 * n - 38 * d)) * w * T := by ring
    _ = _ := by rw [Nat.add_sub_of_le hslope]; ring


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

private theorem bandPrefix_add_le (d c x y : ℕ) (hd : 0 < d) (hc : c ≤ d) :
    bandPrefix (x + y) d c ≤ bandPrefix x d c + bandPrefix y d c := by
  have hx := Nat.div_add_mod x d
  have hy := Nat.div_add_mod y d
  have hxr := Nat.mod_lt x hd
  have hyr := Nat.mod_lt y hd
  have hrest : bandPrefix (x % d + y % d) d c ≤ min c (x % d) + min c (y % d) := by
    by_cases h : x % d + y % d < d
    · simp only [bandPrefix, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, Nat.zero_mul, Nat.zero_add]
      omega
    · have hr : x % d + y % d - d < d := by omega
      rw [show x % d + y % d = d * 1 + (x % d + y % d - d) by omega,
        bandPrefix_shift d c 1 _ hd]
      simp only [bandPrefix, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr,
        Nat.zero_mul, Nat.zero_add, Nat.one_mul]
      omega
  rw [show x + y = d * (x / d + y / d) + (x % d + y % d) by rw [Nat.mul_add]; omega,
    bandPrefix_shift d c _ _ hd]
  unfold bandPrefix at *
  rw [Nat.add_mul]
  omega

private theorem arcMass_le_period (Q w a b : ℕ) (hQ : 0 < Q) :
    arcMass Q w a b ≤ bandPrefix (19 * w * (b - a)) (19 * Q) (2 * Q) := by
  by_cases hab : a ≤ b
  · have hsum : 19 * w * b + Q = (19 * w * a + Q) + 19 * w * (b - a) := by
      rw [Nat.mul_sub_left_distrib]
      have := Nat.mul_le_mul_left (19 * w) hab
      omega
    unfold arcMass
    rw [hsum]
    have h := bandPrefix_add_le (19 * Q) (2 * Q) (19 * w * a + Q)
      (19 * w * (b - a)) (by omega) (by omega)
    omega
  · unfold arcMass
    have h := bandPrefix_mono (19 * Q) (2 * Q)
      (show 19 * w * b + Q ≤ 19 * w * a + Q from Nat.add_le_add_right
        (Nat.mul_le_mul_left (19 * w) (by omega)) Q)
    rw [Nat.sub_eq_zero_of_le h]
    exact Nat.zero_le _

private def periodPeak (k : ℕ) : ℚ := (2 * (k + 1 : ℕ) : ℕ) / (19 * k + 2 : ℕ)

private theorem periodPeak_anti : Antitone periodPeak := by
  intro k l hkl
  unfold periodPeak
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  push_cast
  have h : (k : ℚ) ≤ l := by exact_mod_cast hkl
  nlinarith

private theorem periodRatio_le_peak (Q x : ℕ) (_hQ : 0 < Q) (hx : 0 < x) :
    (bandPrefix x (19 * Q) (2 * Q) : ℚ) / x ≤ periodPeak (x / (19 * Q)) := by
  let k := x / (19 * Q)
  let r := x % (19 * Q)
  have hsplit : x = 19 * Q * k + r := (Nat.div_add_mod x (19 * Q)).symm
  have hxq : (x : ℚ) = 19 * (Q : ℚ) * k + r := by exact_mod_cast hsplit
  unfold periodPeak
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  change ((k * (2 * Q) + min (2 * Q) r : ℕ) : ℚ) * _ ≤ _
  rcases le_total r (2 * Q) with hr | hr
  · rw [min_eq_right hr]
    push_cast
    rw [hxq]
    have h : (r : ℚ) ≤ 2 * Q := by exact_mod_cast hr
    nlinarith [mul_nonneg (show 0 ≤ (k : ℚ) by positivity) (show 0 ≤ 2 * (Q : ℚ) - r by linarith)]
  · rw [min_eq_left hr]
    push_cast
    rw [hxq]
    have h : 2 * (Q : ℚ) ≤ r := by exact_mod_cast hr
    nlinarith [mul_nonneg (show 0 ≤ (k : ℚ) + 1 by positivity) (show 0 ≤ (r : ℚ) - 2 * Q by linarith)]

private def tailRatio (Q x₀ : ℕ) : ℚ :=
  let k := x₀ / (19 * Q)
  if x₀ % (19 * Q) ≤ 2 * Q then periodPeak k
  else max ((bandPrefix x₀ (19 * Q) (2 * Q) : ℚ) / x₀) (periodPeak (k + 1))

private theorem periodRatio_le_tail (Q x₀ x : ℕ) (hQ : 0 < Q) (hx₀ : 0 < x₀) (hx : x₀ ≤ x) :
    (bandPrefix x (19 * Q) (2 * Q) : ℚ) / x ≤ tailRatio Q x₀ := by
  have hxpos : 0 < x := hx₀.trans_le hx
  have hquot := Nat.div_le_div_right (c := 19 * Q) hx
  unfold tailRatio
  dsimp only
  split_ifs with hr
  · exact (periodRatio_le_peak Q x hQ hxpos).trans (periodPeak_anti hquot)
  · by_cases he : x / (19 * Q) = x₀ / (19 * Q)
    · have ha := Nat.div_add_mod x (19 * Q)
      have hb := Nat.div_add_mod x₀ (19 * Q)
      rw [he] at ha
      have hmod : 2 * Q ≤ x % (19 * Q) := by omega
      have hsame : bandPrefix x (19 * Q) (2 * Q) = bandPrefix x₀ (19 * Q) (2 * Q) := by
        simp [bandPrefix, he, min_eq_left hmod, min_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge hr))]
      rw [hsame]
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hx)).trans
        (le_max_left _ _)
    · exact (periodRatio_le_peak Q x hQ hxpos).trans
        ((periodPeak_anti (show x₀ / (19 * Q) + 1 ≤ x / (19 * Q) by omega)).trans (le_max_right _ _))

private def oscillationMass (Q start : ℕ) (P : List Arc) : ℚ :=
  (P.map fun p => (p.2.2 * (p.2.1 - p.1) : ℕ) * tailRatio Q (19 * start * (p.2.1 - p.1))).sum

private theorem arcMass_le_tail (Q start w a b : ℕ) (hQ : 0 < Q) (hstart : 0 < start) (hw : start ≤ w) :
    (arcMass Q w a b : ℚ) ≤ (19 * w : ℕ) * ((b - a : ℕ) * tailRatio Q (19 * start * (b - a))) := by
  have hperiod := arcMass_le_period Q w a b hQ
  by_cases hlen : b - a = 0
  · have hzero : arcMass Q w a b = 0 := by simpa [hlen, bandPrefix] using hperiod
    simp [hlen, hzero]
  · have hx₀ : 0 < 19 * start * (b - a) := by positivity
    have hx : 19 * start * (b - a) ≤ 19 * w * (b - a) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 19 hw)
    have hp := periodRatio_le_tail Q _ _ hQ hx₀ hx
    have hden : (0 : ℚ) < (19 * w * (b - a) : ℕ) := by exact_mod_cast hx₀.trans_le hx
    have hp' := (div_le_iff₀ hden).mp hp
    have hcast : (arcMass Q w a b : ℚ) ≤ (bandPrefix (19 * w * (b - a)) (19 * Q) (2 * Q) : ℚ) := by
      exact_mod_cast hperiod
    refine hcast.trans (hp'.trans_eq ?_)
    push_cast
    ring

private theorem windowMass_le_tail (Q start w : ℕ) (P : List Arc)
    (hQ : 0 < Q) (hstart : 0 < start) (hw : start ≤ w) :
    (windowMass Q w P : ℚ) ≤ (19 * w : ℕ) * oscillationMass Q start P := by
  unfold windowMass oscillationMass
  rw [← List.foldl_map, ← List.sum_eq_foldl]
  induction P with
  | nil => simp
  | cons p P ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul]
    have hp := mul_le_mul_of_nonneg_left (arcMass_le_tail Q start w p.1 p.2.1 hQ hstart hw)
      (show 0 ≤ (p.2.2 : ℚ) by positivity)
    simp only [Nat.cast_mul] at hp ih
    rw [mul_add]
    refine add_le_add (hp.trans_eq ?_) ih
    ring

private theorem highOscillationChecked {Q n d : ℕ} {P : List Arc} {T U W : ℕ}
    (hQ : 0 < Q) (hU : 1023 ≤ U)
    (hprefix : ∀ w ∈ List.range' 1024 (U - 1023), windowBound Q n d P T w)
    (htail : (d : ℚ) * oscillationMass Q (U + 1) P ≤ (n : ℚ) * T) :
    ∀ w ∈ List.range' 1024 (W - 1023), windowBound Q n d P T w := by
  intro w hw
  rw [List.mem_range'_1] at hw
  by_cases h : w ≤ U
  · exact hprefix w (List.mem_range'_1.mpr ⟨hw.1, by omega⟩)
  have hmass := windowMass_le_tail Q (U + 1) w P hQ (by omega) (by omega)
  unfold windowBound
  have hcast : (d : ℚ) * windowMass Q w P ≤ (n : ℚ) * ((19 * w * T : ℕ) : ℚ) := by
    calc
      _ ≤ (d : ℚ) * ((19 * w : ℕ) * oscillationMass Q (U + 1) P) :=
        mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg d)
      _ = (19 * w : ℕ) * ((d : ℚ) * oscillationMass Q (U + 1) P) := by ring
      _ ≤ (19 * w : ℕ) * ((n : ℚ) * T) :=
        mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg (19 * w))
      _ = _ := by push_cast; ring
  exact_mod_cast hcast

end RunnerProof

namespace RunnerProof

private def checkInsideGroup (lo hi Q : ℕ) (P : List Arc) : Bool :=
  P.all fun p => p.1.blt p.2.1 && (List.range' (lo - 6) (hi + 7 - (lo - 6))).all fun v =>
    ((19 * (v * p.1 / Q) + 1) * Q).ble (19 * v * p.1) &&
      (19 * v * p.2.1).ble ((19 * (v * p.1 / Q) + 18) * Q)

private theorem checkInside_of_group {lo hi M Q : ℕ} {P : List Arc}
    (hlo : 6 ≤ lo) (hMl : lo ≤ M) (hMh : M ≤ hi)
    (h : checkInsideGroup lo hi Q P = true) : checkInside M Q P = true := by
  apply List.all_eq_true.mpr
  intro p hp
  have hp' := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h p hp)
  apply Bool.and_eq_true_iff.mpr
  refine ⟨hp'.1, List.all_eq_true.mpr ?_⟩
  intro v hv
  apply List.all_eq_true.mp hp'.2
  rw [List.mem_range'_1] at hv ⊢
  omega

private theorem groupChecked {lo hi Q W an ad bn bd : ℕ} {P : List Arc} {T : ℕ}
    (hlo : 6 ≤ lo)
    (hQ : 0 < Q) (hW : 1023 ≤ W) (had : 0 < ad) (hbd : 0 < bd)
    (hab : bn * ad ≤ an * bd) (hbudget : 4 * an * bd + bn * ad < ad * bd)
    (hTpos : 0 < T) (hT : totalMass P = T)
    (hinside : checkInsideGroup lo hi Q P = true)
    (hsmall : ∀ w ∈ List.range' 1 1023, windowBound Q an ad P T w)
    (hlarge : ∀ w ∈ List.range' 1024 (W - 1023), windowBound Q bn bd P T w)
    (htail : tailBound Q W bn bd P T) : ∀ M, lo ≤ M → M ≤ hi → Case M := by
  intro M hMl hMh
  exact caseChecked hQ hW had hbd hab hbudget hTpos hT
    (checkInside_of_group hlo hMl hMh hinside) hsmall hlarge htail

end RunnerProof

namespace RunnerProof

private def arcs751 : List Arc := [
  (28259, 28878, 536),
  (30944, 31509, 625),
  (33628, 34141, 753),
  (36313, 36772, 466),
  (38997, 39404, 968),
  (53762, 53878, 4096),
  (199806, 199929, 1836),
  (200338, 200458, 1506),
  (244456, 244582, 2087),
  (249410, 249593, 1434),
  (251408, 251577, 1464),
  (252745, 252895, 2379),
  (253083, 253228, 1989),
  (254422, 254547, 2090),
  (328566, 328788, 1246),
  (334743, 335022, 813),
  (335642, 335899, 992),
  (337873, 338088, 1986),
  (338759, 338980, 1429),
  (340098, 340299, 885),
  (396896, 396988, 1598),
  (398218, 398325, 2456),
  (399013, 399128, 3315),
  (480966, 481162, 1196),
  (482283, 482503, 1608),
  (483601, 483843, 2195),
  (485596, 485835, 1031),
  (486236, 486524, 1088)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case751 : ∀ M, 751 ≤ M → M ≤ 754 → Case M := by
  exact groupChecked (lo := 751) (hi := 754) (Q := 1000000) (W := 6506)
    (an := 1001) (ad := 5000) (bn := 19919) (bd := 100000) (P := arcs751) (T := 8389276)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3588) (W := 6506) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs755 : List Arc := [
  (30778, 31344, 334),
  (32113, 32653, 709),
  (33449, 33962, 582),
  (36119, 36580, 1003),
  (38789, 39198, 1140),
  (53475, 53596, 3776),
  (54810, 54904, 3073),
  (247113, 247270, 2066),
  (248101, 248260, 2723),
  (248760, 248931, 2782),
  (254398, 254524, 4096),
  (328154, 328367, 1127),
  (328603, 328824, 1586),
  (331221, 331487, 913),
  (332091, 332372, 1149),
  (337854, 338069, 1289),
  (338286, 338513, 1610),
  (396916, 397008, 3157),
  (398230, 398336, 1410),
  (398754, 398866, 2229),
  (400336, 400454, 3542),
  (481066, 481263, 2267),
  (483687, 483929, 1586),
  (484997, 485263, 1346),
  (485671, 485911, 899),
  (486308, 486596, 1372)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case755 : ∀ M, 755 ≤ M → M ≤ 758 → Case M := by
  exact groupChecked (lo := 755) (hi := 758) (Q := 1000000) (W := 6522)
    (an := 9997) (ad := 50000) (bn := 9997) (bd := 50000) (P := arcs755) (T := 8999748)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3676) (W := 6522) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs759 : List Arc := [
  (30615, 31181, 579),
  (33271, 33785, 739),
  (35927, 36389, 868),
  (37255, 37691, 1571),
  (53191, 53316, 3615),
  (200863, 200975, 2712),
  (202719, 202810, 1811),
  (247128, 247284, 3398),
  (248767, 248936, 1570),
  (251393, 251561, 1782),
  (252060, 252218, 2510),
  (254375, 254500, 2083),
  (328622, 328842, 1913),
  (336060, 336306, 1133),
  (337819, 338051, 607),
  (338267, 338473, 2720),
  (339143, 339356, 1842),
  (396666, 396755, 4096),
  (399547, 399664, 1661),
  (400070, 400192, 2734),
  (482468, 482688, 919),
  (483772, 484015, 2485),
  (485076, 485341, 1055),
  (485746, 485985, 1306),
  (486379, 486667, 1284)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case759 : ∀ M, 759 ≤ M → M ≤ 762 → Case M := by
  exact groupChecked (lo := 759) (hi := 762) (Q := 1000000) (W := 6786)
    (an := 2011) (ad := 10000) (bn := 19559) (bd := 100000) (P := arcs759) (T := 8918734)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3828) (W := 6786) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs763 : List Arc := [
  (30453, 31019, 181),
  (33095, 33610, 269),
  (35737, 36201, 329),
  (37058, 37496, 181),
  (52910, 53040, 1024),
  (201651, 201754, 926),
  (247143, 247299, 383),
  (248121, 248279, 587),
  (248443, 248614, 381),
  (252701, 252850, 595),
  (253368, 253507, 434),
  (254352, 254477, 852),
  (328214, 328426, 503),
  (328640, 328860, 291),
  (334721, 334996, 282),
  (337801, 338014, 476),
  (338247, 338453, 600),
  (397204, 397299, 274),
  (397988, 398091, 564),
  (400334, 400451, 944),
  (400858, 400973, 446),
  (482559, 482780, 140),
  (483856, 484099, 538),
  (485153, 485418, 339),
  (485820, 486059, 383),
  (486450, 486737, 453)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case763 : ∀ M, 763 ≤ M → M ≤ 766 → Case M := by
  exact groupChecked (lo := 763) (hi := 766) (Q := 1000000) (W := 6424)
    (an := 3999) (ad := 20000) (bn := 3999) (bd := 20000) (P := arcs763) (T := 2366650)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3532) (W := 6424) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs767 : List Arc := [
  (30293, 30860, 98),
  (32921, 33437, 227),
  (35549, 36014, 382),
  (38177, 38591, 420),
  (52632, 52767, 984),
  (53946, 54055, 713),
  (247158, 247313, 524),
  (248780, 248948, 320),
  (251378, 251544, 698),
  (253018, 253161, 620),
  (253350, 253489, 498),
  (254663, 254783, 342),
  (328234, 328445, 543),
  (328677, 328895, 546),
  (333841, 334125, 407),
  (337783, 337996, 300),
  (338208, 338433, 493),
  (398516, 398624, 775),
  (399032, 399145, 1024),
  (400332, 400448, 785),
  (402684, 402781, 1024),
  (481359, 481558, 193),
  (483939, 484182, 730),
  (485230, 485495, 385),
  (486520, 486807, 460),
  (489759, 490075, 236)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case767 : ∀ M, 767 ≤ M → M ≤ 770 → Case M := by
  exact groupChecked (lo := 767) (hi := 770) (Q := 1000000) (W := 6428)
    (an := 19999) (ad := 100000) (bn := 19999) (bd := 100000) (P := arcs767) (T := 2622767)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3582) (W := 6428) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs771 : List Arc := [
  (30135, 30701, 800),
  (32749, 33265, 817),
  (35363, 35829, 505),
  (36671, 37112, 910),
  (53664, 53778, 3899),
  (200851, 200963, 1650),
  (201629, 201731, 1891),
  (247172, 247327, 1676),
  (248459, 248629, 2365),
  (249425, 249604, 1146),
  (253003, 253145, 1659),
  (253333, 253471, 1618),
  (328273, 328484, 2128),
  (328695, 328913, 930),
  (331688, 331957, 689),
  (337748, 337978, 1225),
  (338189, 338394, 806),
  (339052, 339263, 1077),
  (396465, 396550, 4096),
  (398264, 398368, 2396),
  (399553, 399671, 2349),
  (482738, 482960, 1152),
  (484022, 484265, 1536),
  (485306, 485570, 994),
  (485965, 486205, 1134),
  (486589, 486876, 1211)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case771 : ∀ M, 771 ≤ M → M ≤ 774 → Case M := by
  exact groupChecked (lo := 771) (hi := 774) (Q := 1000000) (W := 6625)
    (an := 10003) (ad := 50000) (bn := 799) (bd := 4000) (P := arcs771) (T := 7555973)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3790) (W := 6625) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs775 : List Arc := [
  (29978, 30545, 679),
  (31278, 31820, 908),
  (32579, 33096, 704),
  (37780, 38198, 674),
  (53385, 53504, 4096),
  (54685, 54779, 1113),
  (200846, 200956, 2116),
  (201880, 201978, 2341),
  (244626, 244750, 1911),
  (250069, 250252, 932),
  (251364, 251529, 1532),
  (252659, 252806, 1952),
  (252987, 253129, 1668),
  (254614, 254734, 2160),
  (327434, 327629, 1627),
  (328292, 328503, 832),
  (330425, 330671, 532),
  (331270, 331531, 1450),
  (337731, 337943, 1528),
  (338590, 338807, 907),
  (398275, 398379, 2040),
  (399556, 399673, 2899),
  (481549, 481749, 1524),
  (482826, 483048, 1635),
  (485381, 485645, 1600),
  (486037, 486277, 874),
  (486658, 486944, 779)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case775 : ∀ M, 775 ≤ M → M ≤ 778 → Case M := by
  exact groupChecked (lo := 775) (hi := 778) (Q := 1000000) (W := 6612)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs775) (T := 7617314)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3700) (W := 6612) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs779 : List Arc := [
  (31116, 31659, 319),
  (32410, 32928, 294),
  (37585, 38004, 432),
  (53109, 53232, 1024),
  (54402, 54501, 897),
  (200840, 200950, 760),
  (202649, 202738, 630),
  (247201, 247354, 397),
  (248475, 248643, 752),
  (249431, 249608, 364),
  (252646, 252792, 670),
  (253298, 253436, 312),
  (254590, 254710, 331),
  (327478, 327674, 542),
  (328312, 328521, 421),
  (332129, 332402, 403),
  (337714, 337925, 546),
  (338133, 338355, 392),
  (398027, 398128, 918),
  (399559, 399673, 609),
  (400585, 400696, 591),
  (481643, 481844, 442),
  (482914, 483136, 540),
  (485455, 485720, 465),
  (486108, 486348, 417),
  (489267, 489596, 226)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case779 : ∀ M, 779 ≤ M → M ≤ 782 → Case M := by
  exact groupChecked (lo := 779) (hi := 782) (Q := 1000000) (W := 6641)
    (an := 9997) (ad := 50000) (bn := 9997) (bd := 50000) (P := arcs779) (T := 2533639)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3713) (W := 6641) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs783 : List Arc := [
  (30956, 31499, 105),
  (32243, 32761, 185),
  (34817, 35287, 118),
  (37391, 37812, 267),
  (38678, 39074, 298),
  (52835, 52963, 748),
  (54122, 54226, 1024),
  (201608, 201709, 527),
  (244681, 244804, 479),
  (247215, 247368, 607),
  (251350, 251513, 680),
  (252632, 252777, 459),
  (254567, 254686, 528),
  (327501, 327695, 448),
  (328350, 328558, 211),
  (334689, 334952, 400),
  (337680, 337908, 502),
  (338114, 338317, 436),
  (398039, 398140, 778),
  (399307, 399420, 436),
  (400326, 400440, 907),
  (483000, 483222, 477),
  (484264, 484508, 376),
  (485528, 485793, 438),
  (486178, 486418, 326),
  (489321, 489649, 143)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case783 : ∀ M, 783 ≤ M → M ≤ 786 → Case M := by
  exact groupChecked (lo := 783) (hi := 786) (Q := 1000000) (W := 6659)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs783) (T := 2195262)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3688) (W := 6659) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs787 : List Arc := [
  (30798, 31340, 232),
  (32078, 32597, 273),
  (34639, 35109, 226),
  (37200, 37622, 235),
  (53845, 53953, 1008),
  (201856, 201953, 328),
  (244707, 244830, 887),
  (250068, 250248, 549),
  (251343, 251506, 655),
  (252619, 252763, 655),
  (253265, 253401, 471),
  (326700, 326880, 385),
  (328369, 328577, 527),
  (328782, 328997, 306),
  (331301, 331558, 363),
  (338510, 338724, 163),
  (338942, 339129, 234),
  (339787, 339984, 286),
  (397293, 397385, 560),
  (399057, 399167, 809),
  (399564, 399677, 1024),
  (402615, 402711, 805),
  (480570, 480751, 390),
  (481828, 482029, 179),
  (483086, 483308, 458),
  (484343, 484587, 302),
  (485601, 485866, 343),
  (486248, 486488, 418)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case787 : ∀ M, 787 ≤ M → M ≤ 790 → Case M := by
  exact groupChecked (lo := 787) (hi := 790) (Q := 1000000) (W := 6784)
    (an := 19999) (ad := 100000) (bn := 19999) (bd := 100000) (P := arcs787) (T := 2366192)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3767) (W := 6784) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs791 : List Arc := [
  (30641, 31184, 286),
  (31915, 32434, 137),
  (34462, 34934, 189),
  (37010, 37434, 366),
  (53571, 53684, 1024),
  (200321, 200435, 958),
  (200830, 200938, 660),
  (201588, 201688, 607),
  (244734, 244857, 752),
  (247243, 247395, 747),
  (249440, 249614, 353),
  (250704, 250874, 419),
  (252605, 252750, 293),
  (252926, 253066, 640),
  (327566, 327760, 407),
  (328387, 328595, 318),
  (331316, 331572, 253),
  (337647, 337856, 383),
  (338060, 338279, 307),
  (340601, 340786, 614),
  (397052, 397141, 515),
  (398308, 398410, 680),
  (481919, 482121, 322),
  (483170, 483393, 530),
  (485066, 485283, 288),
  (485673, 485938, 469),
  (486316, 486557, 418)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case791 : ∀ M, 791 ≤ M → M ≤ 794 → Case M := by
  exact groupChecked (lo := 791) (hi := 794) (Q := 1000000) (W := 6745)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs791) (T := 2355162)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3704) (W := 6745) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs795 : List Arc := [
  (30485, 31029, 889),
  (31753, 32272, 510),
  (33020, 33516, 504),
  (34288, 34760, 658),
  (36823, 37247, 652),
  (53299, 53417, 4096),
  (54567, 54660, 2264),
  (200571, 200682, 2165),
  (244760, 244883, 2003),
  (247257, 247408, 1824),
  (248822, 248985, 1438),
  (249443, 249616, 2256),
  (252912, 253051, 1769),
  (254498, 254615, 1302),
  (327180, 327367, 1509),
  (328424, 328631, 1723),
  (335086, 335345, 1695),
  (338042, 338242, 1349),
  (338470, 338664, 1224),
  (397070, 397159, 2005),
  (398318, 398420, 1650),
  (400067, 400183, 3007),
  (482009, 482211, 1843),
  (483254, 483477, 1442),
  (485141, 485357, 1155),
  (485745, 486009, 984),
  (486384, 486625, 1585)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case795 : ∀ M, 795 ≤ M → M ≤ 798 → Case M := by
  exact groupChecked (lo := 795) (hi := 798) (Q := 1000000) (W := 6737)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs795) (T := 7929964)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3723) (W := 6737) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs799 : List Arc := [
  (30332, 30875, 256),
  (31593, 32113, 161),
  (32854, 33350, 110),
  (34115, 34588, 316),
  (53030, 53152, 1024),
  (54291, 54390, 829),
  (244786, 244908, 541),
  (246029, 246165, 293),
  (248828, 248990, 613),
  (250067, 250244, 430),
  (252579, 252722, 581),
  (254475, 254593, 534),
  (327609, 327802, 295),
  (328036, 328235, 314),
  (331331, 331585, 285),
  (335079, 335330, 225),
  (338024, 338224, 565),
  (339689, 339885, 337),
  (398076, 398175, 869),
  (400067, 400182, 718),
  (400317, 400432, 459),
  (480859, 481042, 266),
  (482098, 482301, 385),
  (483337, 483560, 359),
  (485815, 486079, 464),
  (486452, 486692, 408)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case799 : ∀ M, 799 ≤ M → M ≤ 802 → Case M := by
  exact groupChecked (lo := 799) (hi := 802) (Q := 1000000) (W := 6690)
    (an := 20001) (ad := 100000) (bn := 3999) (bd := 20000) (P := arcs799) (T := 2137146)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3683) (W := 6690) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs803 : List Arc := [
  (30179, 30723, 372),
  (32689, 33186, 177),
  (33944, 34417, 208),
  (36453, 36880, 208),
  (52764, 52890, 1024),
  (54019, 54122, 320),
  (199573, 199684, 824),
  (200317, 200429, 942),
  (244812, 244934, 744),
  (250693, 250862, 669),
  (251316, 251476, 586),
  (252882, 253021, 819),
  (254452, 254570, 560),
  (327652, 327844, 482),
  (328461, 328666, 544),
  (331346, 331598, 268),
  (334653, 334910, 347),
  (337989, 338206, 298),
  (339240, 339441, 258),
  (396852, 396938, 697),
  (398088, 398186, 611),
  (480953, 481137, 554),
  (482186, 482390, 533),
  (485885, 486149, 595),
  (486519, 486759, 457)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case803 : ∀ M, 803 ≤ M → M ≤ 806 → Case M := by
  exact groupChecked (lo := 803) (hi := 806) (Q := 1000000) (W := 6734)
    (an := 19999) (ad := 100000) (bn := 19999) (bd := 100000) (P := arcs803) (T := 2388550)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3725) (W := 6734) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs807 : List Arc := [
  (30029, 30572, 909),
  (31277, 31798, 485),
  (33774, 34249, 1242),
  (36271, 36700, 733),
  (53749, 53857, 3475),
  (199573, 199684, 1426),
  (200066, 200181, 2324),
  (201810, 201905, 4096),
  (244838, 244959, 2719),
  (246068, 246203, 1858),
  (246994, 247125, 2399),
  (250377, 250549, 2156),
  (253183, 253317, 2875),
  (326846, 327025, 1733),
  (328075, 328273, 1452),
  (328496, 328701, 1899),
  (331353, 331605, 1306),
  (338796, 339001, 1630),
  (397849, 397944, 1894),
  (398589, 398692, 2765),
  (481047, 481231, 1334),
  (482274, 482478, 1234),
  (483501, 483724, 1277),
  (485359, 485577, 1034),
  (485955, 486218, 1226),
  (486585, 486825, 1335)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case807 : ∀ M, 807 ≤ M → M ≤ 810 → Case M := by
  exact groupChecked (lo := 807) (hi := 810) (Q := 1000000) (W := 6964)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs807) (T := 8256023)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3861) (W := 6964) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs811 : List Arc := [
  (29880, 30423, 136),
  (31122, 31643, 92),
  (33606, 34082, 183),
  (36091, 36521, 181),
  (38575, 38960, 198),
  (53482, 53594, 1024),
  (244863, 244984, 659),
  (250066, 250240, 103),
  (251927, 252077, 314),
  (252541, 252682, 458),
  (252854, 252991, 361),
  (253168, 253301, 520),
  (254408, 254525, 238),
  (327293, 327478, 345),
  (328113, 328311, 328),
  (328514, 328718, 257),
  (331361, 331611, 414),
  (337954, 338153, 394),
  (398349, 398449, 742),
  (399086, 399193, 506),
  (399820, 399934, 685),
  (401796, 401896, 502),
  (482360, 482564, 430),
  (483581, 483805, 317),
  (484802, 485046, 197),
  (485431, 485648, 199),
  (486023, 486287, 295),
  (486650, 486891, 146)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case811 : ∀ M, 811 ≤ M → M ≤ 814 → Case M := by
  exact groupChecked (lo := 811) (hi := 814) (Q := 1000000) (W := 6914)
    (an := 9999) (ad := 50000) (bn := 9999) (bd := 50000) (P := arcs811) (T := 1816218)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3792) (W := 6914) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs815 : List Arc := [
  (30968, 31489, 648),
  (32204, 32703, 732),
  (33440, 33916, 564),
  (37148, 37557, 786),
  (38384, 38771, 950),
  (53218, 53334, 4096),
  (54454, 54547, 3562),
  (199821, 199935, 3192),
  (201787, 201882, 3148),
  (244888, 245009, 1572),
  (250065, 250239, 1642),
  (251917, 252067, 1458),
  (252528, 252669, 1920),
  (252840, 252977, 2005),
  (327734, 327925, 1787),
  (331375, 331624, 1701),
  (337920, 338135, 1659),
  (338337, 338528, 1443),
  (340386, 340568, 1446),
  (397141, 397229, 3180),
  (398359, 398459, 1525),
  (399577, 399689, 1265),
  (483661, 483885, 1032),
  (484876, 485120, 1878),
  (486091, 486354, 1469),
  (486715, 486955, 1293),
  (488521, 488823, 909)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case815 : ∀ M, 815 ≤ M → M ≤ 818 → Case M := by
  exact groupChecked (lo := 815) (hi := 818) (Q := 1000000) (W := 7271)
    (an := 201) (ad := 1000) (bn := 19599) (bd := 100000) (P := arcs815) (T := 8264780)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4154) (W := 7271) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs819 : List Arc := [
  (30816, 31337, 588),
  (32046, 32545, 1048),
  (36966, 37376, 986),
  (38196, 38583, 770),
  (52956, 53076, 3638),
  (54186, 54284, 4096),
  (199580, 199690, 2223),
  (244913, 245033, 2283),
  (247038, 247167, 1882),
  (248856, 249015, 1632),
  (249459, 249627, 1731),
  (252826, 252962, 1331),
  (326941, 327118, 1007),
  (328151, 328348, 1821),
  (334217, 334477, 605),
  (335446, 335685, 1308),
  (337903, 338100, 1440),
  (338715, 338919, 1182),
  (398123, 398219, 2509),
  (398852, 398956, 3027),
  (399336, 399445, 1662),
  (480113, 480279, 1519),
  (482531, 482736, 497),
  (483740, 483964, 552),
  (484949, 485193, 1738),
  (486158, 486421, 1317),
  (488577, 488878, 942)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case819 : ∀ M, 819 ≤ M → M ≤ 822 → Case M := by
  exact groupChecked (lo := 819) (hi := 822) (Q := 1000000) (W := 6946)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs819) (T := 7662296)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3864) (W := 6946) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs823 : List Arc := [
  (30665, 31186, 607),
  (33113, 33590, 674),
  (34337, 34792, 654),
  (35561, 35994, 572),
  (38009, 38398, 682),
  (52696, 52821, 4096),
  (53920, 54023, 2779),
  (244937, 245057, 1509),
  (248862, 249019, 1245),
  (250065, 250237, 900),
  (251284, 251440, 1280),
  (252812, 252948, 1822),
  (254344, 254460, 1854),
  (328189, 328385, 1176),
  (328584, 328786, 982),
  (335028, 335273, 1192),
  (335438, 335676, 1084),
  (337886, 338083, 1434),
  (338282, 338490, 900),
  (398134, 398230, 2560),
  (398615, 398716, 2507),
  (399340, 399448, 3699),
  (483818, 484043, 2416),
  (485641, 485859, 1319),
  (486225, 486488, 1379),
  (489246, 489531, 893)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case823 : ∀ M, 823 ≤ M → M ≤ 826 → Case M := by
  exact groupChecked (lo := 823) (hi := 826) (Q := 1000000) (W := 6884)
    (an := 1001) (ad := 5000) (bn := 19919) (bd := 100000) (P := arcs823) (T := 7235780)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3862) (W := 6884) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs827 : List Arc := [
  (31733, 32233, 178),
  (32951, 33429, 319),
  (35387, 35822, 170),
  (36605, 37018, 111),
  (37823, 38214, 194),
  (53658, 53764, 1024),
  (200064, 200176, 344),
  (201766, 201859, 903),
  (244962, 245081, 596),
  (247066, 247195, 814),
  (248563, 248722, 766),
  (250064, 250236, 320),
  (253106, 253238, 642),
  (327402, 327585, 349),
  (328207, 328403, 454),
  (335022, 335266, 290),
  (337853, 338066, 524),
  (339068, 339265, 295),
  (339481, 339649, 263),
  (396698, 396780, 847),
  (398623, 398724, 487),
  (399585, 399693, 823),
  (481501, 481687, 400),
  (483896, 484120, 456),
  (485093, 485337, 300),
  (485709, 485928, 309),
  (486291, 486553, 458)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case827 : ∀ M, 827 ≤ M → M ≤ 830 → Case M := by
  exact groupChecked (lo := 827) (hi := 830) (Q := 1000000) (W := 7093)
    (an := 9999) (ad := 50000) (bn := 9999) (bd := 50000) (P := arcs827) (T := 2188146)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3973) (W := 7093) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs831 : List Arc := [
  (30367, 30889, 702),
  (32792, 33270, 926),
  (35216, 35651, 542),
  (36428, 36842, 388),
  (37640, 38032, 1014),
  (53398, 53508, 4096),
  (200305, 200414, 3253),
  (200790, 200893, 2033),
  (201512, 201607, 1654),
  (244986, 245105, 1708),
  (248273, 248421, 1829),
  (250064, 250235, 1411),
  (251272, 251427, 1466),
  (252785, 252920, 2293),
  (253091, 253222, 1929),
  (328226, 328421, 1579),
  (328635, 328835, 1409),
  (335010, 335259, 1211),
  (337837, 338032, 1928),
  (338637, 338839, 1663),
  (396718, 396800, 2329),
  (398389, 398487, 1457),
  (402959, 403047, 2601),
  (481589, 481776, 1347),
  (483973, 484197, 1728),
  (485165, 485408, 1889),
  (486356, 486619, 1813)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case831 : ∀ M, 831 ≤ M → M ≤ 834 → Case M := by
  exact groupChecked (lo := 831) (hi := 834) (Q := 1000000) (W := 7074)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs831) (T := 8019926)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3981) (W := 7074) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs835 : List Arc := [
  (30221, 30743, 234),
  (32633, 33112, 189),
  (35046, 35482, 185),
  (37458, 37852, 220),
  (53140, 53255, 1024),
  (54346, 54440, 772),
  (245010, 245129, 602),
  (250064, 250234, 364),
  (251266, 251420, 356),
  (252771, 252906, 350),
  (253076, 253207, 546),
  (327854, 328042, 173),
  (328262, 328456, 239),
  (328651, 328852, 291),
  (331417, 331661, 247),
  (331816, 332066, 226),
  (337820, 338015, 302),
  (338211, 338417, 325),
  (397682, 397773, 644),
  (398398, 398496, 739),
  (399587, 399696, 544),
  (400304, 400411, 680),
  (481676, 481864, 126),
  (484049, 484273, 420),
  (485235, 485478, 387),
  (486421, 486683, 364),
  (490584, 490889, 238)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case835 : ∀ M, 835 ≤ M → M ≤ 838 → Case M := by
  exact groupChecked (lo := 835) (hi := 838) (Q := 1000000) (W := 6971)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs835) (T := 1900303)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3950) (W := 6971) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs839 : List Arc := [
  (26474, 27060, 384),
  (30076, 30598, 606),
  (32477, 32956, 1121),
  (37279, 37673, 650),
  (38479, 38853, 862),
  (52885, 53003, 3303),
  (54085, 54183, 4096),
  (199590, 199697, 2144),
  (245033, 245152, 2339),
  (248583, 248740, 1206),
  (250063, 250233, 1717),
  (251260, 251413, 1998),
  (252758, 252892, 2508),
  (253061, 253192, 1949),
  (327486, 327667, 1310),
  (327893, 328080, 1940),
  (328668, 328868, 1082),
  (332214, 332469, 1092),
  (337788, 337999, 1659),
  (338193, 338381, 1127),
  (398167, 398262, 2386),
  (398879, 398981, 1890),
  (400543, 400647, 2125),
  (481763, 481951, 2172),
  (482943, 483150, 899),
  (484124, 484349, 1934),
  (485305, 485548, 1343),
  (485912, 486131, 1373)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case839 : ∀ M, 839 ≤ M → M ≤ 842 → Case M := by
  exact groupChecked (lo := 839) (hi := 842) (Q := 1000000) (W := 6996)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs839) (T := 8287771)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3800) (W := 6996) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs843 : List Arc := [
  (31127, 31628, 191),
  (32321, 32802, 211),
  (34711, 35149, 214),
  (37100, 37496, 180),
  (38295, 38670, 186),
  (52632, 52755, 1024),
  (53827, 53928, 567),
  (199827, 199937, 594),
  (202685, 202768, 630),
  (245057, 245175, 699),
  (246831, 246953, 353),
  (250660, 250821, 528),
  (251254, 251407, 702),
  (253047, 253177, 301),
  (255129, 255232, 564),
  (327912, 328099, 544),
  (334591, 334838, 344),
  (335386, 335618, 312),
  (337772, 337966, 465),
  (338176, 338363, 442),
  (398178, 398272, 986),
  (399356, 399461, 611),
  (481848, 482037, 220),
  (483024, 483230, 372),
  (484199, 484424, 332),
  (485374, 485617, 427),
  (486549, 486810, 487)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case843 : ∀ M, 843 ≤ M → M ≤ 846 → Case M := by
  exact groupChecked (lo := 843) (hi := 846) (Q := 1000000) (W := 7100)
    (an := 4999) (ad := 25000) (bn := 4999) (bd := 25000) (P := arcs843) (T := 2160540)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3975) (W := 7100) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs847 : List Arc := [
  (30979, 31480, 1119),
  (32168, 32648, 1142),
  (34546, 34985, 874),
  (38113, 38489, 1498),
  (53571, 53676, 4096),
  (54760, 54845, 4005),
  (200537, 200642, 3104),
  (201724, 201816, 2732),
  (245080, 245198, 4048),
  (247135, 247262, 2179),
  (249477, 249640, 1927),
  (250955, 251106, 3211),
  (253032, 253162, 3473),
  (327931, 328118, 1953),
  (333792, 334050, 1648),
  (337756, 337950, 2474),
  (338141, 338345, 1960),
  (339327, 339516, 2039),
  (396776, 396857, 2055),
  (397950, 398041, 3445),
  (399828, 399937, 2656),
  (481933, 482122, 1813),
  (483103, 483310, 2039),
  (485442, 485685, 2306),
  (486043, 486263, 1349),
  (486612, 486873, 1640)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case847 : ∀ M, 847 ≤ M → M ≤ 850 → Case M := by
  exact groupChecked (lo := 847) (hi := 850) (Q := 1000000) (W := 7259)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs847) (T := 10283255)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4111) (W := 7259) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs851 : List Arc := [
  (30832, 31334, 786),
  (32015, 32496, 781),
  (34382, 34822, 921),
  (36749, 37148, 1173),
  (53317, 53427, 4096),
  (54501, 54589, 3067),
  (245103, 245220, 2403),
  (250654, 250813, 2077),
  (251242, 251393, 2445),
  (252719, 252852, 1512),
  (253018, 253147, 2562),
  (328350, 328542, 1908),
  (328733, 328931, 1409),
  (331064, 331298, 1765),
  (338124, 338310, 1411),
  (338906, 339099, 1674),
  (397258, 397343, 2528),
  (399128, 399231, 2906),
  (400063, 400171, 3093),
  (400299, 400404, 2011),
  (480853, 481025, 1852),
  (482018, 482207, 1703),
  (483182, 483389, 986),
  (485510, 485753, 976),
  (486108, 486328, 873),
  (486674, 486935, 1419)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case851 : ∀ M, 851 ≤ M → M ≤ 854 → Case M := by
  exact groupChecked (lo := 851) (hi := 854) (Q := 1000000) (W := 7223)
    (an := 19993) (ad := 100000) (bn := 19993) (bd := 100000) (P := arcs851) (T := 8223492)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3988) (W := 7223) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs855 : List Arc := [
  (27153, 27716, 150),
  (30687, 31189, 166),
  (34220, 34661, 336),
  (37754, 38133, 283),
  (38932, 39290, 112),
  (53066, 53179, 1024),
  (54244, 54337, 1004),
  (199135, 199234, 677),
  (250062, 250228, 443),
  (251236, 251387, 692),
  (252706, 252839, 656),
  (253004, 253132, 749),
  (328368, 328559, 610),
  (328765, 328962, 534),
  (332237, 332488, 338),
  (338107, 338293, 228),
  (338488, 338686, 578),
  (397736, 397825, 510),
  (398899, 398999, 756),
  (400297, 400402, 836),
  (403345, 403427, 996),
  (482101, 482291, 348),
  (483260, 483467, 711),
  (485015, 485214, 192),
  (485577, 485820, 452),
  (489053, 489349, 110),
  (489645, 489926, 247)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case855 : ∀ M, 855 ≤ M → M ≤ 858 → Case M := by
  exact groupChecked (lo := 855) (hi := 858) (Q := 1000000) (W := 7281)
    (an := 19997) (ad := 100000) (bn := 19997) (bd := 100000) (P := arcs855) (T := 2317716)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4086) (W := 7281) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs859 : List Arc := [
  (27026, 27589, 108),
  (30543, 31045, 231),
  (31715, 32197, 283),
  (34060, 34501, 222),
  (36405, 36805, 188),
  (52817, 52934, 964),
  (53990, 54086, 1024),
  (199135, 199234, 710),
  (245148, 245265, 781),
  (250648, 250806, 620),
  (251230, 251381, 742),
  (252694, 252826, 740),
  (252990, 253118, 684),
  (328006, 328191, 448),
  (328402, 328593, 327),
  (335349, 335579, 359),
  (337694, 337886, 349),
  (338074, 338276, 554),
  (339243, 339431, 425),
  (398210, 398303, 687),
  (398905, 399005, 872),
  (399367, 399471, 532),
  (481030, 481203, 653),
  (482183, 482373, 267),
  (483337, 483544, 523),
  (485644, 485886, 581),
  (486236, 486456, 337)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case859 : ∀ M, 859 ≤ M → M ≤ 862 → Case M := by
  exact groupChecked (lo := 859) (hi := 862) (Q := 1000000) (W := 7170)
    (an := 19999) (ad := 100000) (bn := 19999) (bd := 100000) (P := arcs859) (T := 2434111)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3899) (W := 7170) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs863 : List Arc := [
  (30400, 30902, 204),
  (31567, 32049, 123),
  (33901, 34343, 326),
  (36235, 36636, 188),
  (37401, 37783, 316),
  (53738, 53838, 980),
  (199602, 199706, 521),
  (199831, 199938, 503),
  (200295, 200400, 875),
  (202623, 202704, 561),
  (245170, 245287, 863),
  (247187, 247313, 391),
  (250062, 250226, 554),
  (250937, 251086, 402),
  (251224, 251374, 472),
  (252976, 253103, 1024),
  (326498, 326659, 272),
  (326896, 327063, 509),
  (328419, 328609, 518),
  (331483, 331719, 325),
  (337664, 337870, 439),
  (338828, 339019, 563),
  (398220, 398312, 821),
  (403081, 403165, 1004),
  (482265, 482456, 600),
  (483413, 483621, 419),
  (484562, 484787, 340),
  (485710, 485952, 578),
  (486299, 486519, 381)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case863 : ∀ M, 863 ≤ M → M ≤ 866 → Case M := by
  exact groupChecked (lo := 863) (hi := 866) (Q := 1000000) (W := 7374)
    (an := 19997) (ad := 100000) (bn := 19997) (bd := 100000) (P := arcs863) (T := 2510744)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4105) (W := 7374) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs867 : List Arc := [
  (30259, 30761, 338),
  (31421, 31903, 495),
  (32582, 33044, 533),
  (33743, 34186, 806),
  (36066, 36469, 595),
  (37228, 37611, 800),
  (53488, 53592, 4096),
  (54649, 54734, 3913),
  (245193, 245309, 3044),
  (247200, 247325, 1710),
  (250933, 251081, 1252),
  (251219, 251368, 2416),
  (251802, 251944, 1916),
  (252962, 253089, 1365),
  (327292, 327465, 1231),
  (327686, 327864, 917),
  (328436, 328626, 2530),
  (331111, 331341, 1535),
  (338416, 338612, 750),
  (339575, 339756, 1107),
  (396850, 396929, 1368),
  (397997, 398087, 2441),
  (399143, 399244, 1975),
  (399604, 399707, 3117),
  (482346, 482537, 2003),
  (483489, 483697, 1062),
  (484632, 484857, 930),
  (485775, 486017, 1758),
  (486362, 486582, 1246)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case867 : ∀ M, 867 ≤ M → M ≤ 870 → Case M := by
  exact groupChecked (lo := 867) (hi := 870) (Q := 1000000) (W := 7452)
    (an := 19993) (ad := 100000) (bn := 19993) (bd := 100000) (P := arcs867) (T := 7791774)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4152) (W := 7452) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs871 : List Arc := [
  (30119, 30622, 461),
  (31275, 31758, 722),
  (32431, 32894, 755),
  (35899, 36303, 710),
  (37056, 37440, 471),
  (53241, 53349, 4096),
  (54397, 54485, 1539),
  (199832, 199939, 1728),
  (200291, 200395, 2256),
  (245214, 245331, 1179),
  (247213, 247337, 832),
  (251213, 251362, 2740),
  (252656, 252787, 1746),
  (252948, 253075, 2422),
  (328079, 328262, 1815),
  (328469, 328659, 780),
  (335321, 335548, 1254),
  (338008, 338208, 1871),
  (339162, 339347, 1400),
  (397321, 397404, 2506),
  (398008, 398098, 2334),
  (401672, 401766, 2118),
  (482427, 482618, 1085),
  (484702, 484927, 1225),
  (485840, 486082, 1204),
  (486424, 486644, 1872),
  (489253, 489546, 725)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case871 : ∀ M, 871 ≤ M → M ≤ 874 → Case M := by
  exact groupChecked (lo := 871) (hi := 874) (Q := 1000000) (W := 7351)
    (an := 9997) (ad := 50000) (bn := 9997) (bd := 50000) (P := arcs871) (T := 6994735)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4117) (W := 7351) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs875 : List Arc := [
  (26528, 27089, 85),
  (31131, 31614, 252),
  (32282, 32745, 220),
  (35734, 36139, 113),
  (38036, 38402, 194),
  (52995, 53107, 1024),
  (54146, 54239, 878),
  (199381, 199480, 547),
  (245236, 245352, 686),
  (246666, 246782, 281),
  (247226, 247350, 646),
  (248929, 249078, 524),
  (251208, 251356, 403),
  (327353, 327525, 143),
  (327725, 327902, 424),
  (328114, 328297, 249),
  (328486, 328675, 179),
  (331126, 331354, 352),
  (333778, 334028, 230),
  (337992, 338175, 390),
  (397788, 397875, 661),
  (398924, 399022, 619),
  (399606, 399710, 751),
  (481374, 481548, 341),
  (482506, 482698, 402),
  (484771, 484996, 388),
  (485904, 486146, 260),
  (486485, 486705, 197),
  (489301, 489594, 198)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case875 : ∀ M, 875 ≤ M → M ≤ 878 → Case M := by
  exact groupChecked (lo := 875) (hi := 878) (Q := 1000000) (W := 7378)
    (an := 4001) (ad := 20000) (bn := 19979) (bd := 100000) (P := arcs875) (T := 1941054)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4086) (W := 7378) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs879 : List Arc := [
  (33280, 33724, 188),
  (34425, 34850, 139),
  (36716, 37102, 309),
  (37861, 38229, 323),
  (52753, 52868, 1024),
  (53898, 53994, 879),
  (199609, 199711, 665),
  (200061, 200166, 324),
  (245258, 245373, 538),
  (246959, 247079, 399),
  (247238, 247362, 343),
  (250633, 250787, 573),
  (251202, 251349, 497),
  (328132, 328315, 517),
  (334540, 334777, 183),
  (335301, 335526, 380),
  (337976, 338159, 486),
  (340632, 340798, 411),
  (397119, 397200, 642),
  (398250, 398341, 397),
  (398930, 399027, 584),
  (483713, 483921, 439),
  (484840, 485065, 337),
  (485967, 486209, 348),
  (486546, 486766, 283),
  (489350, 489642, 230)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case879 : ∀ M, 879 ≤ M → M ≤ 882 → Case M := by
  exact groupChecked (lo := 879) (hi := 882) (Q := 1000000) (W := 7377)
    (an := 9999) (ad := 50000) (bn := 9999) (bd := 50000) (P := arcs879) (T := 1904458)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4094) (W := 7377) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs883 : List Arc := [
  (26286, 26846, 195),
  (33128, 33573, 563),
  (35408, 35815, 346),
  (36549, 36936, 682),
  (37689, 38057, 876),
  (38829, 39178, 606),
  (53652, 53752, 4096),
  (244154, 244258, 2398),
  (245279, 245394, 1550),
  (248938, 249086, 1278),
  (249778, 249940, 593),
  (251197, 251343, 1583),
  (252908, 253034, 1318),
  (254047, 254159, 1682),
  (328535, 328722, 886),
  (331898, 332135, 632),
  (335294, 335518, 1119),
  (337944, 338143, 1066),
  (339855, 340008, 1370),
  (340220, 340390, 1824),
  (397135, 397216, 1428),
  (398260, 398351, 2105),
  (398708, 398803, 3102),
  (400060, 400165, 2816),
  (482663, 482855, 684),
  (483243, 483406, 1197),
  (483786, 483994, 1461),
  (484364, 484546, 1193),
  (484908, 485133, 646),
  (486030, 486272, 1238)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case883 : ∀ M, 883 ≤ M → M ≤ 886 → Case M := by
  exact groupChecked (lo := 883) (hi := 886) (Q := 1000000) (W := 7666)
    (an := 9999) (ad := 50000) (bn := 9999) (bd := 50000) (P := arcs883) (T := 6494313)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4198) (W := 7666) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs887 : List Arc := [
  (28437, 28959, 684),
  (30707, 31191, 607),
  (32977, 33423, 840),
  (34112, 34539, 790),
  (53409, 53512, 4096),
  (199836, 199940, 2023),
  (200513, 200613, 858),
  (202320, 202401, 2126),
  (245300, 245415, 3202),
  (247263, 247386, 1195),
  (249221, 249373, 1307),
  (251191, 251337, 950),
  (251761, 251900, 1693),
  (252895, 253020, 1753),
  (327068, 327233, 1178),
  (328551, 328738, 1230),
  (331532, 331763, 799),
  (332274, 332516, 859),
  (338312, 338488, 1591),
  (338678, 338867, 1406),
  (396476, 396550, 3120),
  (398042, 398130, 3416),
  (480506, 480665, 1031),
  (481624, 481799, 1430),
  (483858, 484067, 1369),
  (484976, 485201, 773),
  (486093, 486334, 870),
  (486666, 486886, 1268)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case887 : ∀ M, 887 ≤ M → M ≤ 890 → Case M := by
  exact groupChecked (lo := 887) (hi := 890) (Q := 1000000) (W := 7652)
    (an := 4999) (ad := 25000) (bn := 4999) (bd := 25000) (P := arcs887) (T := 6817043)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4296) (W := 7652) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs891 : List Arc := [
  (30568, 31052, 727),
  (32828, 33274, 857),
  (35088, 35497, 790),
  (37348, 37719, 1187),
  (53167, 53274, 4096),
  (54297, 54385, 3224),
  (200736, 200834, 1633),
  (245321, 245436, 2278),
  (251186, 251331, 3009),
  (252596, 252725, 1583),
  (252882, 253007, 2915),
  (327089, 327254, 855),
  (327453, 327624, 1081),
  (328201, 328383, 828),
  (328567, 328754, 1414),
  (331170, 331395, 915),
  (332281, 332522, 618),
  (335274, 335497, 618),
  (338279, 338471, 1375),
  (398052, 398141, 2383),
  (399167, 399265, 3463),
  (399613, 399715, 1450),
  (399836, 399940, 1399),
  (481705, 481881, 1593),
  (483930, 484139, 1349),
  (485042, 485267, 1572),
  (486155, 486396, 1456),
  (489492, 489782, 795)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case891 : ∀ M, 891 ≤ M → M ≤ 894 → Case M := by
  exact groupChecked (lo := 891) (hi := 894) (Q := 1000000) (W := 7490)
    (an := 2001) (ad := 10000) (bn := 19959) (bd := 100000) (P := arcs891) (T := 7486431)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4149) (W := 7490) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs895 : List Arc := [
  (30431, 30915, 225),
  (32681, 33127, 241),
  (37180, 37552, 370),
  (39430, 39764, 205),
  (52928, 53039, 1024),
  (54053, 54145, 918),
  (200957, 201052, 664),
  (245342, 245456, 583),
  (250621, 250773, 597),
  (251745, 251883, 343),
  (252585, 252713, 615),
  (252869, 252993, 571),
  (254544, 254648, 655),
  (327855, 328030, 468),
  (328599, 328784, 250),
  (334143, 334382, 216),
  (335268, 335489, 375),
  (337882, 338079, 418),
  (338262, 338437, 442),
  (398948, 399044, 854),
  (399615, 399717, 868),
  (480679, 480839, 414),
  (481786, 481963, 305),
  (482894, 483086, 207),
  (484001, 484210, 281),
  (485109, 485334, 406),
  (486216, 486457, 404)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case895 : ∀ M, 895 ≤ M → M ≤ 898 → Case M := by
  exact groupChecked (lo := 895) (hi := 898) (Q := 1000000) (W := 7732)
    (an := 20061) (ad := 100000) (bn := 3951) (bd := 20000) (P := arcs895) (T := 2106157)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4221) (W := 7732) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs899 : List Arc := [
  (28055, 28576, 112),
  (30295, 30779, 150),
  (32534, 32981, 204),
  (37014, 37386, 396),
  (38133, 38488, 165),
  (52691, 52805, 1024),
  (53811, 53906, 914),
  (245363, 245476, 581),
  (247027, 247144, 550),
  (250619, 250770, 580),
  (251175, 251320, 475),
  (251737, 251875, 409),
  (252856, 252980, 358),
  (327512, 327681, 497),
  (328614, 328800, 385),
  (331184, 331408, 118),
  (333766, 334010, 327),
  (337867, 338047, 424),
  (338245, 338420, 512),
  (397183, 397262, 645),
  (398289, 398378, 622),
  (398954, 399049, 725),
  (400059, 400162, 881),
  (481867, 482044, 557),
  (484072, 484281, 567),
  (485174, 485399, 352),
  (486277, 486518, 377),
  (490147, 490422, 148)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case899 : ∀ M, 899 ≤ M → M ≤ 902 → Case M := by
  exact groupChecked (lo := 899) (hi := 902) (Q := 1000000) (W := 7491)
    (an := 9999) (ad := 50000) (bn := 9999) (bd := 50000) (P := arcs899) (T := 2140408)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4126) (W := 7491) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs903 : List Arc := [
  (26815, 27354, 71),
  (30160, 30644, 168),
  (32389, 32837, 108),
  (34619, 35030, 195),
  (39078, 39415, 251),
  (53571, 53670, 1024),
  (54686, 54766, 655),
  (200282, 200382, 642),
  (245383, 245497, 541),
  (248962, 249107, 333),
  (250059, 250216, 221),
  (250616, 250767, 283),
  (251170, 251314, 537),
  (252843, 252967, 471),
  (327171, 327335, 275),
  (327909, 328083, 320),
  (328630, 328815, 339),
  (331199, 331420, 146),
  (332295, 332533, 164),
  (337852, 338032, 292),
  (338213, 338403, 239),
  (397198, 397277, 304),
  (398737, 398830, 406),
  (399838, 399941, 268),
  (402945, 403025, 467),
  (481946, 482124, 217),
  (483044, 483237, 461),
  (484142, 484351, 300),
  (485239, 485464, 450),
  (486337, 486578, 163)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case903 : ∀ M, 903 ≤ M → M ≤ 906 → Case M := by
  exact groupChecked (lo := 903) (hi := 906) (Q := 1000000) (W := 7609)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs903) (T := 1664127)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4251) (W := 7609) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs907 : List Arc := [
  (30026, 30510, 539),
  (32245, 32693, 769),
  (34465, 34877, 506),
  (36685, 37060, 665),
  (38905, 39243, 784),
  (53333, 53435, 4096),
  (54443, 54527, 2210),
  (200502, 200600, 1872),
  (201609, 201696, 2465),
  (245403, 245517, 2728),
  (250336, 250489, 1960),
  (250613, 250763, 1233),
  (251165, 251308, 1664),
  (252830, 252954, 1300),
  (327192, 327355, 904),
  (327927, 328101, 1054),
  (328286, 328465, 1389),
  (334132, 334368, 527),
  (335242, 335461, 1458),
  (337822, 338016, 1570),
  (396988, 397065, 3320),
  (399621, 399720, 2092),
  (482025, 482203, 622),
  (483118, 483311, 899),
  (484211, 484420, 1425),
  (485304, 485529, 874),
  (486397, 486637, 1735),
  (490233, 490507, 485)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case907 : ∀ M, 907 ≤ M → M ≤ 910 → Case M := by
  exact groupChecked (lo := 907) (hi := 910) (Q := 1000000) (W := 7607)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs907) (T := 6642913)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4336) (W := 7607) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs911 : List Arc := [
  (29893, 30377, 944),
  (32103, 32551, 1000),
  (34313, 34725, 622),
  (36523, 36899, 886),
  (37628, 37986, 388),
  (53097, 53203, 4096),
  (54202, 54290, 3626),
  (199622, 199721, 2265),
  (245423, 245536, 2766),
  (250058, 250214, 1724),
  (251160, 251302, 3078),
  (251714, 251851, 1106),
  (252818, 252941, 2823),
  (327945, 328118, 1349),
  (328319, 328497, 1538),
  (328676, 328860, 1282),
  (331213, 331433, 1246),
  (333760, 334001, 638),
  (337807, 337986, 849),
  (338537, 338722, 1675),
  (397004, 397081, 2908),
  (399621, 399721, 2401),
  (401599, 401689, 3452),
  (482103, 482281, 1027),
  (483192, 483385, 1752),
  (484280, 484489, 836),
  (485368, 485593, 1785),
  (486456, 486696, 1750),
  (490275, 490549, 421)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case911 : ∀ M, 911 ≤ M → M ≤ 914 → Case M := by
  exact groupChecked (lo := 911) (hi := 914) (Q := 1000000) (W := 7556)
    (an := 3999) (ad := 20000) (bn := 3999) (bd := 20000) (P := arcs911) (T := 8168122)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4241) (W := 7556) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs915 : List Arc := [
  (30861, 31328, 181),
  (31962, 32410, 121),
  (34162, 34575, 227),
  (37462, 37821, 133),
  (38562, 38904, 191),
  (52864, 52973, 1024),
  (53964, 54055, 727),
  (199407, 199503, 346),
  (200278, 200376, 585),
  (245443, 245556, 485),
  (248975, 249118, 525),
  (250058, 250213, 306),
  (251155, 251297, 527),
  (254444, 254547, 479),
  (254723, 254823, 285),
  (327980, 328152, 220),
  (328691, 328874, 259),
  (331226, 331446, 186),
  (334124, 334358, 175),
  (335223, 335440, 306),
  (337792, 337971, 229),
  (340344, 340506, 439),
  (396797, 396872, 480),
  (399623, 399723, 578),
  (482181, 482359, 362),
  (483264, 483458, 584),
  (485431, 485656, 211),
  (485988, 486190, 234),
  (486515, 486755, 303)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case915 : ∀ M, 915 ≤ M → M ≤ 918 → Case M := by
  exact groupChecked (lo := 915) (hi := 918) (Q := 1000000) (W := 7608)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs915) (T := 1728468)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4212) (W := 7608) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs919 : List Arc := [
  (30726, 31193, 438),
  (31822, 32270, 1100),
  (34012, 34426, 947),
  (36203, 36581, 588),
  (37298, 37658, 363),
  (38393, 38736, 1346),
  (52632, 52745, 3869),
  (53727, 53822, 4011),
  (198976, 199067, 3698),
  (199626, 199724, 4096),
  (245463, 245575, 2908),
  (250331, 250483, 1493),
  (250605, 250753, 2809),
  (251150, 251291, 1934),
  (252793, 252916, 1825),
  (254425, 254527, 2576),
  (327997, 328169, 1873),
  (328351, 328529, 1892),
  (335217, 335434, 2654),
  (337763, 337956, 1001),
  (338132, 338305, 1476),
  (338856, 339036, 1228),
  (397244, 397322, 3565),
  (398326, 398414, 2852),
  (483337, 483531, 3310),
  (485494, 485719, 1440),
  (486049, 486251, 1193),
  (486573, 486813, 2171),
  (489809, 490095, 615)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case919 : ∀ M, 919 ≤ M → M ≤ 922 → Case M := by
  exact groupChecked (lo := 919) (hi := 922) (Q := 1000000) (W := 7646)
    (an := 19993) (ad := 100000) (bn := 19993) (bd := 100000) (P := arcs919) (T := 9526012)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4283) (W := 7646) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs923 : List Arc := [
  (30592, 31059, 530),
  (31683, 32132, 733),
  (33864, 34278, 598),
  (36045, 36424, 893),
  (37135, 37497, 245),
  (53493, 53591, 4096),
  (200275, 200374, 2973),
  (245482, 245594, 1707),
  (250602, 250750, 974),
  (251145, 251286, 1644),
  (251692, 251827, 1488),
  (252781, 252903, 2546),
  (254682, 254782, 1384),
  (327662, 327829, 555),
  (328014, 328186, 906),
  (328383, 328560, 821),
  (335205, 335427, 935),
  (336293, 336502, 747),
  (337748, 337926, 940),
  (338117, 338289, 1015),
  (339557, 339728, 888),
  (398335, 398422, 2343),
  (399411, 399508, 958),
  (399842, 399942, 834),
  (402881, 402960, 2695),
  (482334, 482513, 1204),
  (483408, 483602, 1382),
  (485556, 485781, 1627),
  (486108, 486311, 534),
  (486631, 486870, 1227)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case923 : ∀ M, 923 ≤ M → M ≤ 926 → Case M := by
  exact groupChecked (lo := 923) (hi := 926) (Q := 1000000) (W := 7737)
    (an := 4999) (ad := 25000) (bn := 4999) (bd := 25000) (P := arcs923) (T := 6259804)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4307) (W := 7737) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs927 : List Arc := [
  (31545, 31995, 732),
  (33717, 34131, 279),
  (35888, 36268, 769),
  (36974, 37336, 705),
  (38060, 38405, 1109),
  (53261, 53362, 4096),
  (54346, 54430, 3153),
  (199628, 199725, 1935),
  (199843, 199943, 2141),
  (201574, 201660, 2297),
  (245502, 245614, 2673),
  (246852, 246963, 1506),
  (250600, 250747, 1111),
  (251140, 251280, 1240),
  (251684, 251819, 1756),
  (252769, 252891, 1910),
  (328048, 328220, 997),
  (328399, 328576, 573),
  (328751, 328933, 1583),
  (331253, 331470, 1135),
  (332322, 332554, 664),
  (337734, 337911, 615),
  (338086, 338273, 1628),
  (398771, 398862, 2210),
  (482410, 482589, 1079),
  (483479, 483673, 2502),
  (485618, 485843, 1024),
  (486168, 486370, 898),
  (486688, 486927, 1189)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case927 : ∀ M, 927 ≤ M → M ≤ 930 → Case M := by
  exact groupChecked (lo := 927) (hi := 930) (Q := 1000000) (W := 7770)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs927) (T := 6876616)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4304) (W := 7770) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs931 : List Arc := [
  (31409, 31858, 334),
  (33571, 33986, 874),
  (34652, 35050, 311),
  (37895, 38241, 1069),
  (38976, 39305, 720),
  (53030, 53135, 4096),
  (54111, 54199, 2485),
  (200272, 200370, 1496),
  (200705, 200798, 1509),
  (245521, 245632, 2036),
  (247128, 247243, 1934),
  (248993, 249134, 2183),
  (250057, 250210, 584),
  (251135, 251275, 1239),
  (327716, 327882, 1442),
  (328065, 328236, 741),
  (328780, 328961, 1074),
  (331260, 331476, 692),
  (334111, 334342, 927),
  (337706, 337896, 749),
  (338070, 338241, 1034),
  (397068, 397144, 2437),
  (398136, 398221, 2202),
  (400057, 400157, 1624),
  (482485, 482664, 781),
  (483550, 483744, 440),
  (484615, 484824, 1634),
  (485680, 485904, 1215),
  (486227, 486429, 892),
  (489939, 490223, 789)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case931 : ∀ M, 931 ≤ M → M ≤ 934 → Case M := by
  exact groupChecked (lo := 931) (hi := 934) (Q := 1000000) (W := 7812)
    (an := 3999) (ad := 20000) (bn := 3999) (bd := 20000) (P := arcs931) (T := 6219011)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4352) (W := 7812) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs935 : List Arc := [
  (31274, 31723, 677),
  (33426, 33842, 526),
  (36656, 37020, 739),
  (37732, 38079, 957),
  (38808, 39139, 983),
  (52802, 52910, 4096),
  (53878, 53969, 3606),
  (199844, 199943, 1497),
  (245540, 245651, 2407),
  (247140, 247255, 1482),
  (248464, 248597, 1512),
  (248997, 249137, 1580),
  (251130, 251269, 1219),
  (251670, 251803, 1611),
  (253276, 253390, 1803),
  (327734, 327900, 1667),
  (328082, 328253, 647),
  (328446, 328622, 1216),
  (331267, 331482, 693),
  (337692, 337867, 1074),
  (338055, 338226, 1589),
  (339477, 339646, 1416),
  (396865, 396939, 1377),
  (398993, 399085, 2011),
  (399631, 399729, 2523),
  (482559, 482739, 1766),
  (483619, 483814, 1346),
  (484680, 484889, 1128),
  (485740, 485964, 1240),
  (486285, 486488, 1751)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case935 : ∀ M, 935 ≤ M → M ≤ 938 → Case M := by
  exact groupChecked (lo := 935) (hi := 938) (Q := 1000000) (W := 7820)
    (an := 9997) (ad := 50000) (bn := 9997) (bd := 50000) (P := arcs935) (T := 7249925)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4165) (W := 7820) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs939 : List Arc := [
  (26852, 27370, 162),
  (30068, 30535, 277),
  (33283, 33699, 136),
  (35427, 35809, 107),
  (37570, 37919, 92),
  (53647, 53741, 1024),
  (200057, 200156, 724),
  (244501, 244601, 334),
  (245559, 245670, 423),
  (250324, 250472, 334),
  (251125, 251264, 584),
  (252734, 252854, 273),
  (253262, 253376, 459),
  (254602, 254701, 474),
  (327752, 327917, 285),
  (328462, 328637, 239),
  (328809, 328989, 402),
  (331280, 331494, 287),
  (335175, 335387, 120),
  (338025, 338210, 367),
  (339094, 339267, 156),
  (397302, 397379, 530),
  (398361, 398448, 643),
  (398998, 399090, 860),
  (481577, 481742, 293),
  (482633, 482813, 451),
  (483689, 483883, 434),
  (485288, 485474, 394),
  (485801, 486025, 250)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case939 : ∀ M, 939 ≤ M → M ≤ 942 → Case M := by
  exact groupChecked (lo := 939) (hi := 942) (Q := 1000000) (W := 7960)
    (an := 20001) (ad := 100000) (bn := 3999) (bd := 20000) (P := arcs939) (T := 1715565)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4411) (W := 7960) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs943 : List Arc := [
  (29939, 30406, 670),
  (31007, 31457, 553),
  (32074, 32507, 548),
  (33141, 33558, 375),
  (35275, 35659, 515),
  (37410, 37759, 857),
  (53418, 53516, 4096),
  (54486, 54566, 3095),
  (200270, 200366, 1283),
  (200907, 200997, 1303),
  (244524, 244624, 2516),
  (246631, 246752, 2253),
  (250056, 250207, 1733),
  (251120, 251259, 2327),
  (252722, 252842, 1042),
  (254854, 254949, 1658),
  (327080, 327236, 1487),
  (328132, 328302, 1512),
  (328477, 328652, 1696),
  (332687, 332921, 819),
  (335169, 335381, 1310),
  (338010, 338180, 1159),
  (398370, 398456, 3665),
  (399424, 399518, 1796),
  (399845, 399944, 1439),
  (481654, 481820, 1583),
  (482706, 482886, 1390),
  (483757, 483952, 667),
  (484809, 485018, 1233),
  (485860, 486084, 1097),
  (486400, 486603, 1506)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case943 : ∀ M, 943 ≤ M → M ≤ 946 → Case M := by
  exact groupChecked (lo := 943) (hi := 946) (Q := 1000000) (W := 7982)
    (an := 19993) (ad := 100000) (bn := 19993) (bd := 100000) (P := arcs943) (T := 7264466)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4460) (W := 7982) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs947 : List Arc := [
  (26624, 27141, 162),
  (30875, 31325, 163),
  (33000, 33417, 178),
  (37251, 37601, 208),
  (38314, 38647, 282),
  (53191, 53292, 890),
  (54254, 54338, 1024),
  (199846, 199944, 812),
  (200480, 200574, 481),
  (201114, 201202, 651),
  (201541, 201625, 912),
  (246645, 246766, 694),
  (248744, 248884, 619),
  (252710, 252830, 830),
  (254563, 254661, 645),
  (328148, 328318, 453),
  (328507, 328682, 268),
  (331293, 331506, 279),
  (332341, 332568, 224),
  (337995, 338164, 540),
  (339399, 339567, 431),
  (397115, 397190, 386),
  (482778, 482958, 333),
  (483825, 484020, 585),
  (484872, 485082, 267),
  (485919, 486143, 461),
  (490108, 490389, 230)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case947 : ∀ M, 947 ≤ M → M ≤ 950 → Case M := by
  exact groupChecked (lo := 947) (hi := 950) (Q := 1000000) (W := 8024)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs947) (T := 1990854)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4459) (W := 8024) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs951 : List Arc := [
  (30744, 31195, 190),
  (32860, 33278, 330),
  (34977, 35361, 154),
  (37093, 37445, 227),
  (38151, 38486, 158),
  (52966, 53070, 1024),
  (54024, 54111, 892),
  (199846, 199944, 841),
  (201320, 201406, 802),
  (246659, 246779, 572),
  (249014, 249152, 452),
  (250056, 250205, 416),
  (251111, 251248, 516),
  (252699, 252818, 450),
  (254544, 254642, 551),
  (327139, 327293, 361),
  (327822, 327986, 435),
  (328180, 328349, 469),
  (334094, 334320, 177),
  (335506, 335711, 286),
  (337965, 338149, 604),
  (397130, 397204, 764),
  (401531, 401618, 797),
  (481807, 481973, 416),
  (483893, 484088, 287),
  (484935, 485145, 293),
  (485978, 486202, 480),
  (486514, 486716, 383),
  (489106, 489373, 167)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case951 : ∀ M, 951 ≤ M → M ≤ 954 → Case M := by
  exact groupChecked (lo := 951) (hi := 954) (Q := 1000000) (W := 7967)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs951) (T := 2080194)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4441) (W := 7967) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs955 : List Arc := [
  (28507, 28991, 436),
  (30614, 31065, 866),
  (31668, 32103, 414),
  (32722, 33140, 1074),
  (36937, 37289, 554),
  (52743, 52849, 4096),
  (53797, 53887, 3469),
  (201525, 201608, 2882),
  (246673, 246793, 1606),
  (247199, 247313, 2331),
  (248496, 248627, 1349),
  (249018, 249156, 1822),
  (249535, 249681, 1377),
  (254793, 254888, 2314),
  (327158, 327313, 1148),
  (328196, 328365, 1160),
  (328538, 328711, 1119),
  (335146, 335355, 793),
  (335845, 336044, 865),
  (337951, 338119, 2253),
  (338307, 338470, 868),
  (399014, 399104, 2610),
  (399639, 399734, 3393),
  (480844, 480997, 2239),
  (482921, 483102, 589),
  (483960, 484155, 1358),
  (486036, 486260, 1670),
  (486570, 486772, 1086),
  (489152, 489418, 444)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case955 : ∀ M, 955 ≤ M → M ≤ 958 → Case M := by
  exact groupChecked (lo := 955) (hi := 958) (Q := 1000000) (W := 7992)
    (an := 2001) (ad := 10000) (bn := 19959) (bd := 100000) (P := arcs955) (T := 7126897)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4368) (W := 7992) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs959 : List Arc := [
  (30486, 30937, 158),
  (32585, 33003, 115),
  (34683, 35069, 233),
  (37831, 38168, 86),
  (38880, 39201, 215),
  (53571, 53664, 1024),
  (199641, 199735, 312),
  (200056, 200152, 365),
  (200682, 200773, 315),
  (244615, 244714, 519),
  (246687, 246806, 467),
  (250056, 250204, 274),
  (251102, 251238, 397),
  (252676, 252795, 528),
  (254506, 254603, 443),
  (328212, 328381, 130),
  (328567, 328740, 419),
  (331318, 331529, 163),
  (335134, 335349, 279),
  (337936, 338104, 143),
  (338276, 338454, 317),
  (339323, 339490, 227),
  (397983, 398064, 537),
  (398395, 398480, 514),
  (399019, 399109, 361),
  (482992, 483173, 338),
  (484026, 484221, 349),
  (485060, 485269, 240),
  (486094, 486317, 341),
  (486625, 486828, 254)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case959 : ∀ M, 959 ≤ M → M ≤ 962 → Case M := by
  exact groupChecked (lo := 959) (hi := 962) (Q := 1000000) (W := 8042)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs959) (T := 1536698)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4490) (W := 8042) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs963 : List Arc := [
  (30359, 30810, 191),
  (34538, 34925, 344),
  (36628, 36982, 200),
  (37673, 38011, 252),
  (53347, 53443, 1024),
  (54392, 54472, 547),
  (199643, 199737, 237),
  (201307, 201391, 517),
  (244637, 244736, 328),
  (248765, 248903, 329),
  (250055, 250203, 383),
  (251097, 251233, 286),
  (252665, 252783, 606),
  (253180, 253292, 708),
  (254487, 254584, 524),
  (327552, 327711, 367),
  (328244, 328412, 420),
  (331330, 331540, 397),
  (337907, 338090, 434),
  (338260, 338423, 513),
  (398404, 398488, 770),
  (399848, 399945, 468),
  (400264, 400358, 622),
  (482032, 482199, 320),
  (483062, 483243, 329),
  (484092, 484287, 476),
  (485122, 485331, 314),
  (485651, 485838, 270),
  (486152, 486375, 239)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case963 : ∀ M, 963 ≤ M → M ≤ 966 → Case M := by
  exact groupChecked (lo := 963) (hi := 966) (Q := 1000000) (W := 8122)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs963) (T := 1877191)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4477) (W := 8122) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs967 : List Arc := [
  (30232, 30683, 122),
  (32313, 32732, 163),
  (34394, 34782, 141),
  (36476, 36831, 152),
  (37516, 37855, 207),
  (53125, 53224, 1024),
  (54166, 54249, 415),
  (200055, 200151, 108),
  (200471, 200563, 427),
  (201509, 201591, 616),
  (246714, 246833, 327),
  (248770, 248908, 272),
  (250055, 250202, 253),
  (250315, 250459, 215),
  (251092, 251228, 256),
  (252654, 252772, 721),
  (327234, 327388, 290),
  (327570, 327728, 351),
  (328260, 328427, 282),
  (335465, 335674, 180),
  (337893, 338060, 162),
  (338245, 338407, 202),
  (338581, 338754, 332),
  (397174, 397248, 582),
  (398821, 398909, 399),
  (400263, 400356, 283),
  (483131, 483313, 314),
  (484157, 484352, 304),
  (485183, 485392, 300),
  (486208, 486431, 383),
  (490311, 490589, 135)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case967 : ∀ M, 967 ≤ M → M ≤ 970 → Case M := by
  exact groupChecked (lo := 967) (hi := 970) (Q := 1000000) (W := 8061)
    (an := 9999) (ad := 50000) (bn := 9999) (bd := 50000) (P := arcs967) (T := 1511251)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4454) (W := 8061) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs971 : List Arc := [
  (30107, 30558, 174),
  (32179, 32599, 163),
  (34252, 34640, 226),
  (37361, 37701, 168),
  (52905, 53007, 1024),
  (53941, 54027, 435),
  (200261, 200355, 329),
  (244681, 244780, 504),
  (248775, 248912, 292),
  (249543, 249686, 132),
  (250055, 250201, 261),
  (251088, 251223, 294),
  (252643, 252760, 469),
  (254450, 254547, 195),
  (254713, 254807, 333),
  (327253, 327406, 261),
  (327940, 328102, 310),
  (331343, 331551, 126),
  (335459, 335660, 273),
  (335806, 336003, 96),
  (337879, 338046, 315),
  (339248, 339414, 294),
  (398212, 398294, 447),
  (399236, 399326, 305),
  (399645, 399739, 279),
  (400262, 400354, 319),
  (482179, 482347, 262),
  (483200, 483382, 384),
  (484222, 484417, 205),
  (485243, 485452, 147),
  (485768, 485955, 195),
  (486265, 486487, 318)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case971 : ∀ M, 971 ≤ M → M ≤ 974 → Case M := by
  exact groupChecked (lo := 971) (hi := 974) (Q := 1000000) (W := 8026)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs971) (T := 1459084)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4402) (W := 8026) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs975 : List Arc := [
  (31015, 31450, 165),
  (32047, 32466, 191),
  (34111, 34499, 208),
  (37207, 37548, 208),
  (38239, 38564, 181),
  (52686, 52792, 1024),
  (53718, 53808, 819),
  (200466, 200557, 413),
  (244702, 244801, 568),
  (247256, 247368, 367),
  (248780, 248917, 491),
  (249038, 249173, 594),
  (250055, 250200, 434),
  (254694, 254788, 580),
  (326938, 327087, 285),
  (327956, 328119, 292),
  (328640, 328811, 296),
  (331355, 331562, 401),
  (335106, 335312, 135),
  (337851, 338031, 279),
  (338199, 338361, 374),
  (396588, 396657, 877),
  (399646, 399740, 372),
  (400055, 400150, 505),
  (482251, 482419, 168),
  (483269, 483450, 550),
  (484810, 484981, 351),
  (485826, 486013, 355),
  (486321, 486543, 488)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case975 : ∀ M, 975 ≤ M → M ≤ 978 → Case M := by
  exact groupChecked (lo := 975) (hi := 978) (Q := 1000000) (W := 8111)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs975) (T := 1812615)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4472) (W := 8111) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs979 : List Arc := [
  (29859, 30311, 363),
  (30887, 31323, 534),
  (31915, 32335, 459),
  (33970, 34359, 682),
  (36026, 36383, 373),
  (37054, 37396, 555),
  (53498, 53590, 4096),
  (54525, 54602, 2252),
  (200054, 200149, 1614),
  (244724, 244823, 1574),
  (246754, 246872, 1199),
  (249547, 249688, 1339),
  (250054, 250199, 1289),
  (252621, 252738, 2265),
  (254413, 254510, 950),
  (328321, 328488, 1000),
  (328654, 328825, 1243),
  (331025, 331228, 870),
  (331361, 331568, 681),
  (334413, 334632, 356),
  (337837, 338003, 663),
  (338184, 338345, 723),
  (338516, 338689, 1019),
  (398023, 398103, 1704),
  (398428, 398511, 1859),
  (399039, 399127, 2435),
  (399444, 399536, 1303),
  (482323, 482492, 685),
  (483336, 483518, 1814),
  (485363, 485572, 1343),
  (486376, 486598, 1368),
  (490429, 490705, 534)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case979 : ∀ M, 979 ≤ M → M ≤ 982 → Case M := by
  exact groupChecked (lo := 979) (hi := 982) (Q := 1000000) (W := 8159)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs979) (T := 5891977)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4611) (W := 8159) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs983 : List Arc := [
  (30761, 31196, 1002),
  (31784, 32205, 360),
  (33831, 34221, 659),
  (34855, 35229, 432),
  (35878, 36237, 421),
  (36902, 37245, 637),
  (53279, 53374, 4096),
  (54302, 54382, 3488),
  (200259, 200351, 2637),
  (244745, 244844, 1773),
  (250054, 250199, 1018),
  (251075, 251208, 1602),
  (251588, 251716, 1789),
  (252611, 252727, 1963),
  (253115, 253226, 1469),
  (328336, 328502, 1224),
  (328683, 328853, 1480),
  (331367, 331573, 554),
  (332377, 332597, 551),
  (335090, 335300, 760),
  (338154, 338330, 1721),
  (339176, 339340, 1357),
  (398436, 398519, 2868),
  (399447, 399538, 1190),
  (399851, 399946, 1646),
  (402705, 402780, 2462),
  (483404, 483586, 1940),
  (484413, 484608, 491),
  (485422, 485631, 956),
  (485941, 486128, 568),
  (486431, 486653, 1806),
  (490467, 490743, 795)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case983 : ∀ M, 983 ≤ M → M ≤ 986 → Case M := by
  exact groupChecked (lo := 983) (hi := 986) (Q := 1000000) (W := 8160)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs983) (T := 6880087)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4608) (W := 8160) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs987 : List Arc := [
  (29616, 30067, 78),
  (30635, 31071, 588),
  (31655, 32075, 850),
  (33693, 34083, 370),
  (35732, 36091, 663),
  (37771, 38099, 1082),
  (53061, 53160, 4096),
  (54081, 54164, 2383),
  (199650, 199742, 2301),
  (200054, 200148, 2310),
  (244766, 244865, 2435),
  (246781, 246897, 1906),
  (249049, 249183, 1930),
  (250054, 250198, 713),
  (251070, 251203, 1699),
  (252600, 252716, 752),
  (254378, 254474, 1686),
  (328021, 328182, 1689),
  (328697, 328866, 981),
  (331379, 331584, 1212),
  (333726, 333951, 553),
  (335426, 335625, 522),
  (337796, 337975, 1390),
  (338140, 338300, 1390),
  (397231, 397304, 1351),
  (398239, 398320, 3154),
  (398845, 398931, 1051),
  (482465, 482634, 1211),
  (483470, 483653, 1434),
  (484476, 484671, 410),
  (485481, 485689, 1313),
  (485997, 486184, 792),
  (486486, 486708, 1488),
  (490506, 490781, 317)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case987 : ∀ M, 987 ≤ M → M ≤ 990 → Case M := by
  exact groupChecked (lo := 987) (hi := 990) (Q := 1000000) (W := 8167)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs987) (T := 6932316)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4559) (W := 8167) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs991 : List Arc := [
  (29496, 29947, 242),
  (30511, 30947, 469),
  (31526, 31947, 442),
  (33556, 33947, 500),
  (36602, 36947, 717),
  (37617, 37947, 1011),
  (52846, 52947, 4096),
  (53861, 53947, 4073),
  (200256, 200348, 2191),
  (246794, 246910, 1772),
  (250054, 250197, 540),
  (251066, 251198, 2392),
  (251320, 251450, 1420),
  (253347, 253454, 693),
  (254618, 254711, 2534),
  (328382, 328547, 1289),
  (328711, 328880, 1595),
  (334064, 334281, 970),
  (335079, 335282, 1027),
  (337782, 337947, 1282),
  (338453, 338624, 956),
  (398248, 398328, 1894),
  (398648, 398732, 1242),
  (399251, 399340, 1412),
  (399652, 399744, 1256),
  (481535, 481691, 683),
  (482536, 482705, 755),
  (483537, 483719, 1312),
  (484538, 484733, 553),
  (485539, 485747, 1159),
  (486540, 486762, 1222),
  (489543, 489804, 702)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case991 : ∀ M, 991 ≤ M → M ≤ 994 → Case M := by
  exact groupChecked (lo := 991) (hi := 994) (Q := 1000000) (W := 8161)
    (an := 9997) (ad := 50000) (bn := 9997) (bd := 50000) (P := arcs991) (T := 6384303)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4535) (W := 8161) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs995 : List Arc := [
  (30387, 30824, 96),
  (31399, 31820, 104),
  (33421, 33812, 121),
  (34432, 34808, 177),
  (35443, 35804, 100),
  (37465, 37796, 272),
  (52632, 52736, 1024),
  (53643, 53732, 725),
  (199853, 199946, 423),
  (244808, 244906, 335),
  (246806, 246922, 366),
  (250054, 250196, 207),
  (250559, 250696, 154),
  (251062, 251193, 583),
  (251315, 251444, 474),
  (254599, 254692, 672),
  (327398, 327550, 193),
  (328069, 328229, 167),
  (328396, 328561, 224),
  (328738, 328907, 126),
  (332722, 332943, 115),
  (334397, 334608, 132),
  (335407, 335604, 213),
  (337769, 337933, 360),
  (338096, 338270, 328),
  (397053, 397124, 311),
  (398654, 398738, 318),
  (399653, 399745, 731),
  (480611, 480754, 225),
  (481608, 481765, 211),
  (482605, 482775, 171),
  (483602, 483785, 213),
  (484599, 484795, 205),
  (485596, 485805, 228),
  (486109, 486296, 269),
  (486593, 486815, 244)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case995 : ∀ M, 995 ≤ M → M ≤ 998 → Case M := by
  exact groupChecked (lo := 995) (hi := 998) (Q := 1000000) (W := 8154)
    (an := 19999) (ad := 100000) (bn := 19999) (bd := 100000) (P := arcs995) (T := 1629233)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4409) (W := 8154) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs999 : List Arc := [
  (30265, 30762, 392),
  (32279, 32750, 230),
  (33286, 33744, 366),
  (34293, 34738, 282),
  (53427, 53625, 799),
  (54434, 54619, 634),
  (55441, 55613, 966),
  (56448, 56607, 700),
  (58462, 58595, 270),
  (59469, 59589, 1024),
  (248308, 248437, 852),
  (249057, 249193, 398),
  (249556, 249695, 805),
  (252061, 252190, 830),
  (326421, 326580, 206),
  (327416, 327585, 834),
  (328738, 328920, 521),
  (329734, 329926, 569),
  (336737, 336925, 501),
  (337742, 337919, 703),
  (400053, 400147, 938),
  (484148, 484337, 590),
  (485625, 485862, 600),
  (486620, 486868, 582),
  (489118, 489372, 519),
  (490112, 490380, 248)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case999 : ∀ M, 999 ≤ M → M ≤ 1000 → Case M := by
  exact groupChecked (lo := 999) (hi := 1000) (Q := 1000000) (W := 6552)
    (an := 10037) (ad := 50000) (bn := 19703) (bd := 100000) (P := arcs999) (T := 2971904)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3318) (W := 6552) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs1001 : List Arc := [
  (32214, 32685, 168),
  (33219, 33677, 397),
  (34224, 34670, 323),
  (38244, 38638, 285),
  (53320, 53519, 712),
  (54325, 54511, 757),
  (55330, 55503, 573),
  (57340, 57487, 478),
  (59350, 59471, 776),
  (249804, 249947, 741),
  (251057, 251189, 966),
  (251556, 251688, 791),
  (252558, 252683, 476),
  (327091, 327256, 623),
  (328085, 328260, 454),
  (328752, 328934, 416),
  (336737, 336925, 614),
  (338067, 338241, 408),
  (339070, 339233, 449),
  (400254, 400345, 1024),
  (483667, 483882, 326),
  (484180, 484369, 628),
  (484661, 484886, 301),
  (485654, 485890, 376),
  (486164, 486379, 290),
  (489626, 489906, 393)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case1001 : ∀ M, 1001 ≤ M → M ≤ 1002 → Case M := by
  exact groupChecked (lo := 1001) (hi := 1002) (Q := 1000000) (W := 6522)
    (an := 19997) (ad := 100000) (bn := 19997) (bd := 100000) (P := arcs1001) (T := 2588855)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3289) (W := 6522) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs1003 : List Arc := [
  (31147, 31631, 277),
  (32150, 32621, 161),
  (33153, 33611, 388),
  (34156, 34601, 384),
  (53213, 53413, 882),
  (54216, 54403, 756),
  (57225, 57373, 712),
  (58228, 58363, 883),
  (59231, 59353, 917),
  (200253, 200344, 1024),
  (248315, 248444, 941),
  (248814, 248947, 665),
  (249805, 249947, 423),
  (252053, 252182, 783),
  (327109, 327274, 316),
  (327434, 327602, 629),
  (328426, 328604, 469),
  (329091, 329276, 516),
  (336390, 336581, 482),
  (337729, 337906, 733),
  (483700, 483915, 732),
  (485682, 485919, 397),
  (486191, 486406, 283),
  (486673, 486921, 345),
  (489162, 489415, 341),
  (490637, 490929, 254)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case1003 : ∀ M, 1003 ≤ M → M ≤ 1004 → Case M := by
  exact groupChecked (lo := 1003) (hi := 1004) (Q := 1000000) (W := 6459)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs1003) (T := 2793673)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3315) (W := 6459) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs1005 : List Arc := [
  (30083, 30580, 682),
  (32085, 32556, 938),
  (33086, 33544, 1708),
  (34087, 34532, 1686),
  (53106, 53307, 3629),
  (54107, 54295, 4096),
  (56109, 56272, 2664),
  (57110, 57260, 2519),
  (59112, 59236, 3761),
  (248814, 248947, 2917),
  (250552, 250691, 2467),
  (250802, 250936, 2681),
  (251550, 251682, 3165),
  (327451, 327619, 2049),
  (327775, 327947, 1613),
  (328765, 328947, 2674),
  (336390, 336581, 409),
  (336716, 336904, 2510),
  (337715, 337892, 1984),
  (338053, 338226, 1755),
  (400253, 400344, 3724),
  (483732, 483947, 1608),
  (484242, 484431, 1892),
  (485710, 485947, 1832),
  (486219, 486433, 1731),
  (489183, 489436, 1343),
  (490656, 490947, 1599)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case1005 : ∀ M, 1005 ≤ M → M ≤ 1006 → Case M := by
  exact groupChecked (lo := 1005) (hi := 1006) (Q := 1000000) (W := 6360)
    (an := 2001) (ad := 10000) (bn := 19959) (bd := 100000) (P := arcs1005) (T := 11564133)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3179) (W := 6360) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs1007 : List Arc := [
  (32021, 32492, 450),
  (33020, 33478, 265),
  (34019, 34464, 306),
  (37016, 37423, 249),
  (53000, 53202, 855),
  (53999, 54188, 640),
  (54998, 55174, 674),
  (55997, 56161, 436),
  (58994, 59119, 846),
  (59993, 60105, 754),
  (200252, 200342, 528),
  (249064, 249199, 958),
  (250302, 250441, 380),
  (251049, 251184, 1024),
  (252045, 252173, 792),
  (327792, 327963, 668),
  (328116, 328290, 705),
  (329104, 329288, 490),
  (329766, 329957, 296),
  (337715, 337892, 536),
  (338039, 338212, 533),
  (480803, 480985, 414),
  (484273, 484462, 391),
  (484751, 484977, 724),
  (486246, 486460, 682),
  (489687, 489967, 401)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case1007 : ∀ M, 1007 ≤ M → M ≤ 1008 → Case M := by
  exact groupChecked (lo := 1007) (hi := 1008) (Q := 1000000) (W := 6449)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs1007) (T := 2855889)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3199) (W := 6449) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs1009 : List Arc := [
  (28966, 29475, 193),
  (29963, 30460, 187),
  (32954, 33412, 203),
  (33951, 34397, 267),
  (37939, 38334, 262),
  (52894, 53097, 824),
  (53891, 54082, 836),
  (54888, 55066, 570),
  (57879, 58019, 478),
  (58877, 59003, 731),
  (199657, 199748, 822),
  (248573, 248703, 1024),
  (248818, 248951, 654),
  (249313, 249450, 554),
  (251049, 251179, 433),
  (326161, 326315, 741),
  (327469, 327636, 876),
  (328455, 328632, 408),
  (329116, 329300, 452),
  (337702, 337879, 514),
  (482811, 483015, 263),
  (483320, 483496, 471),
  (484304, 484493, 468),
  (484781, 485007, 412),
  (486273, 486487, 298),
  (488722, 488991, 463)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case1009 : ∀ M, 1009 ≤ M → M ≤ 1010 → Case M := by
  exact groupChecked (lo := 1009) (hi := 1010) (Q := 1000000) (W := 6495)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs1009) (T := 2534447)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3250) (W := 6495) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs1011 : List Arc := [
  (28909, 29417, 770),
  (31894, 32364, 876),
  (32889, 33347, 1470),
  (33884, 34329, 1336),
  (52789, 52993, 3363),
  (53784, 53975, 2959),
  (55774, 55940, 1847),
  (58759, 58887, 4096),
  (59754, 59869, 3612),
  (200053, 200145, 2750),
  (248328, 248456, 3075),
  (249068, 249202, 1635),
  (250301, 250439, 2273),
  (251045, 251179, 3420),
  (326824, 326985, 2419),
  (327486, 327653, 2483),
  (328469, 328646, 1606),
  (328792, 328973, 1908),
  (329777, 329967, 1668),
  (330111, 330295, 1740),
  (483828, 484043, 1232),
  (484811, 485037, 1330),
  (485795, 486031, 1878),
  (486300, 486514, 1758),
  (489728, 490007, 1060),
  (490711, 491001, 1345)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case1011 : ∀ M, 1011 ≤ M → M ≤ 1012 → Case M := by
  exact groupChecked (lo := 1011) (hi := 1012) (Q := 1000000) (W := 6453)
    (an := 1001) (ad := 5000) (bn := 19919) (bd := 100000) (P := arcs1011) (T := 10347275)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3316) (W := 6453) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs1013 : List Arc := [
  (29844, 30340, 261),
  (32823, 33281, 391),
  (33816, 34262, 315),
  (37789, 38183, 351),
  (52684, 52889, 825),
  (53677, 53869, 818),
  (54670, 54850, 601),
  (55663, 55830, 734),
  (56657, 56811, 194),
  (58643, 58771, 896),
  (248579, 248708, 1024),
  (250548, 250685, 430),
  (250796, 250928, 1024),
  (251538, 251668, 407),
  (252528, 252652, 765),
  (327164, 327328, 669),
  (327824, 327995, 578),
  (328806, 328986, 403),
  (336696, 336883, 453),
  (337689, 337865, 426),
  (338011, 338183, 464),
  (338346, 338515, 395),
  (483860, 484074, 638),
  (484366, 484555, 540),
  (484841, 485066, 374),
  (486327, 486541, 707),
  (490248, 490513, 427)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case1013 : ∀ M, 1013 ≤ M → M ≤ 1014 → Case M := by
  exact groupChecked (lo := 1013) (hi := 1014) (Q := 1000000) (W := 6318)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs1013) (T := 2937304)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3104) (W := 6318) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs1015 : List Arc := [
  (28794, 29302, 226),
  (30776, 31259, 264),
  (32758, 33216, 394),
  (37714, 38108, 272),
  (52580, 52786, 430),
  (53571, 53764, 1024),
  (54562, 54743, 400),
  (55553, 55721, 718),
  (58526, 58656, 804),
  (59517, 59635, 766),
  (248091, 248216, 618),
  (248335, 248462, 325),
  (248828, 248959, 503),
  (250300, 250437, 457),
  (251041, 251175, 972),
  (328162, 328335, 462),
  (328483, 328660, 785),
  (330121, 330313, 415),
  (335038, 335242, 468),
  (338331, 338500, 481),
  (338666, 338831, 467),
  (400250, 400340, 857),
  (482912, 483116, 436),
  (483891, 484106, 666),
  (486353, 486568, 675),
  (490267, 490532, 276),
  (490747, 491036, 353)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case1015 : ∀ M, 1015 ≤ M → M ≤ 1016 → Case M := by
  exact groupChecked (lo := 1015) (hi := 1016) (Q := 1000000) (W := 6453)
    (an := 4999) (ad := 25000) (bn := 4999) (bd := 25000) (P := arcs1015) (T := 2763272)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3288) (W := 6453) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs1017 : List Arc := [
  (29726, 30222, 142),
  (30715, 31198, 168),
  (32694, 33151, 191),
  (33683, 34128, 285),
  (34672, 35104, 196),
  (53465, 53659, 693),
  (54454, 54636, 545),
  (55443, 55612, 631),
  (56432, 56589, 418),
  (58411, 58542, 394),
  (59400, 59518, 647),
  (248584, 248714, 560),
  (250793, 250925, 690),
  (251532, 251662, 857),
  (328498, 328674, 560),
  (328819, 328999, 316),
  (336353, 336543, 479),
  (337009, 337191, 221),
  (337664, 337839, 502),
  (338651, 338815, 464),
  (399660, 399750, 1024),
  (483923, 484137, 402),
  (485403, 485605, 462),
  (486380, 486594, 459),
  (490286, 490551, 283),
  (490766, 491054, 341)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case1017 : ∀ M, 1017 ≤ M → M ≤ 1018 → Case M := by
  exact groupChecked (lo := 1017) (hi := 1018) (Q := 1000000) (W := 6536)
    (an := 5003) (ad := 25000) (bn := 19951) (bd := 100000) (P := arcs1017) (T := 2253066)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3326) (W := 6536) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs1019 : List Arc := [
  (29667, 30163, 117),
  (30655, 31137, 242),
  (32629, 33087, 148),
  (33616, 34061, 289),
  (34603, 35036, 322),
  (53359, 53554, 756),
  (54347, 54529, 614),
  (55334, 55504, 407),
  (56321, 56478, 718),
  (57308, 57453, 444),
  (59282, 59402, 707),
  (199661, 199751, 1024),
  (248341, 248468, 537),
  (248832, 248963, 805),
  (249808, 249948, 538),
  (252021, 252147, 723),
  (327200, 327364, 611),
  (328177, 328350, 374),
  (328832, 329012, 605),
  (336344, 336534, 465),
  (337664, 337839, 491),
  (338651, 338815, 381),
  (483954, 484169, 682),
  (485432, 485634, 426),
  (486407, 486621, 502),
  (489808, 490086, 363),
  (490305, 490569, 263)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case1019 : ∀ M, 1019 ≤ M → M ≤ 1020 → Case M := by
  exact groupChecked (lo := 1019) (hi := 1020) (Q := 1000000) (W := 6518)
    (an := 9999) (ad := 50000) (bn := 9999) (bd := 50000) (P := arcs1019) (T := 2554048)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3281) (W := 6518) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs1021 : List Arc := [
  (30594, 31077, 282),
  (32565, 33022, 213),
  (33550, 33995, 240),
  (34535, 34968, 278),
  (53254, 53450, 698),
  (54240, 54423, 763),
  (56210, 56369, 449),
  (57195, 57341, 774),
  (59166, 59287, 356),
  (60151, 60260, 353),
  (248590, 248719, 561),
  (248832, 248963, 677),
  (251526, 251655, 720),
  (252508, 252631, 280),
  (327537, 327704, 486),
  (328192, 328365, 493),
  (328512, 328688, 308),
  (330139, 330331, 310),
  (336335, 336524, 491),
  (337983, 338155, 512),
  (400249, 400339, 1024),
  (483986, 484200, 486),
  (485460, 485662, 238),
  (486433, 486647, 637),
  (489351, 489603, 420),
  (489828, 490105, 240)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case1021 : ∀ M, 1021 ≤ M → M ≤ 1022 → Case M := by
  exact groupChecked (lo := 1021) (hi := 1022) (Q := 1000000) (W := 6546)
    (an := 19999) (ad := 100000) (bn := 19999) (bd := 100000) (P := arcs1021) (T := 2305402)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3339) (W := 6546) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs1023 : List Arc := [
  (29551, 30075, 1112),
  (32501, 32990, 1402),
  (33484, 33962, 1690),
  (34467, 34934, 1142),
  (53150, 53398, 3065),
  (55116, 55342, 3124),
  (56099, 56314, 3178),
  (57083, 57286, 1467),
  (59049, 59229, 2363),
  (60033, 60201, 2655),
  (63966, 64088, 4096),
  (248837, 248968, 3694),
  (249564, 249702, 4000),
  (252013, 252139, 2728),
  (327873, 328042, 2378),
  (328526, 328702, 2238),
  (329818, 330007, 2195),
  (336335, 336524, 2369),
  (337638, 337826, 3025),
  (338619, 338799, 2125),
  (484017, 484231, 2915),
  (486433, 486673, 3149),
  (490324, 490607, 3037),
  (490819, 491107, 1287)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case1023 : ∀ M, 1023 ≤ M → M ≤ 1023 → Case M := by
  exact groupChecked (lo := 1023) (hi := 1023) (Q := 1000000) (W := 5795)
    (an := 501) (ad := 2500) (bn := 19839) (bd := 100000) (P := arcs1023) (T := 13026612)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 2908) (W := 5795) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

end RunnerProof

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H3_R1.H4 := by
  intro M hmin hmax
  change RunnerProof.Case M
  by_cases h898 : M ≤ 898
  ·
    by_cases h822 : M ≤ 822
    ·
      by_cases h786 : M ≤ 786
      ·
        by_cases h766 : M ≤ 766
        ·
          by_cases h758 : M ≤ 758
          ·
            by_cases h754 : M ≤ 754
            ·
              exact RunnerProof.case751 M (by omega) (by omega)
            ·
              exact RunnerProof.case755 M (by omega) (by omega)
          ·
            by_cases h762 : M ≤ 762
            ·
              exact RunnerProof.case759 M (by omega) (by omega)
            ·
              exact RunnerProof.case763 M (by omega) (by omega)
        ·
          by_cases h774 : M ≤ 774
          ·
            by_cases h770 : M ≤ 770
            ·
              exact RunnerProof.case767 M (by omega) (by omega)
            ·
              exact RunnerProof.case771 M (by omega) (by omega)
          ·
            by_cases h778 : M ≤ 778
            ·
              exact RunnerProof.case775 M (by omega) (by omega)
            ·
              by_cases h782 : M ≤ 782
              ·
                exact RunnerProof.case779 M (by omega) (by omega)
              ·
                exact RunnerProof.case783 M (by omega) (by omega)
      ·
        by_cases h802 : M ≤ 802
        ·
          by_cases h794 : M ≤ 794
          ·
            by_cases h790 : M ≤ 790
            ·
              exact RunnerProof.case787 M (by omega) (by omega)
            ·
              exact RunnerProof.case791 M (by omega) (by omega)
          ·
            by_cases h798 : M ≤ 798
            ·
              exact RunnerProof.case795 M (by omega) (by omega)
            ·
              exact RunnerProof.case799 M (by omega) (by omega)
        ·
          by_cases h810 : M ≤ 810
          ·
            by_cases h806 : M ≤ 806
            ·
              exact RunnerProof.case803 M (by omega) (by omega)
            ·
              exact RunnerProof.case807 M (by omega) (by omega)
          ·
            by_cases h814 : M ≤ 814
            ·
              exact RunnerProof.case811 M (by omega) (by omega)
            ·
              by_cases h818 : M ≤ 818
              ·
                exact RunnerProof.case815 M (by omega) (by omega)
              ·
                exact RunnerProof.case819 M (by omega) (by omega)
    ·
      by_cases h858 : M ≤ 858
      ·
        by_cases h838 : M ≤ 838
        ·
          by_cases h830 : M ≤ 830
          ·
            by_cases h826 : M ≤ 826
            ·
              exact RunnerProof.case823 M (by omega) (by omega)
            ·
              exact RunnerProof.case827 M (by omega) (by omega)
          ·
            by_cases h834 : M ≤ 834
            ·
              exact RunnerProof.case831 M (by omega) (by omega)
            ·
              exact RunnerProof.case835 M (by omega) (by omega)
        ·
          by_cases h846 : M ≤ 846
          ·
            by_cases h842 : M ≤ 842
            ·
              exact RunnerProof.case839 M (by omega) (by omega)
            ·
              exact RunnerProof.case843 M (by omega) (by omega)
          ·
            by_cases h850 : M ≤ 850
            ·
              exact RunnerProof.case847 M (by omega) (by omega)
            ·
              by_cases h854 : M ≤ 854
              ·
                exact RunnerProof.case851 M (by omega) (by omega)
              ·
                exact RunnerProof.case855 M (by omega) (by omega)
      ·
        by_cases h878 : M ≤ 878
        ·
          by_cases h866 : M ≤ 866
          ·
            by_cases h862 : M ≤ 862
            ·
              exact RunnerProof.case859 M (by omega) (by omega)
            ·
              exact RunnerProof.case863 M (by omega) (by omega)
          ·
            by_cases h870 : M ≤ 870
            ·
              exact RunnerProof.case867 M (by omega) (by omega)
            ·
              by_cases h874 : M ≤ 874
              ·
                exact RunnerProof.case871 M (by omega) (by omega)
              ·
                exact RunnerProof.case875 M (by omega) (by omega)
        ·
          by_cases h886 : M ≤ 886
          ·
            by_cases h882 : M ≤ 882
            ·
              exact RunnerProof.case879 M (by omega) (by omega)
            ·
              exact RunnerProof.case883 M (by omega) (by omega)
          ·
            by_cases h890 : M ≤ 890
            ·
              exact RunnerProof.case887 M (by omega) (by omega)
            ·
              by_cases h894 : M ≤ 894
              ·
                exact RunnerProof.case891 M (by omega) (by omega)
              ·
                exact RunnerProof.case895 M (by omega) (by omega)
  ·
    by_cases h974 : M ≤ 974
    ·
      by_cases h934 : M ≤ 934
      ·
        by_cases h914 : M ≤ 914
        ·
          by_cases h906 : M ≤ 906
          ·
            by_cases h902 : M ≤ 902
            ·
              exact RunnerProof.case899 M (by omega) (by omega)
            ·
              exact RunnerProof.case903 M (by omega) (by omega)
          ·
            by_cases h910 : M ≤ 910
            ·
              exact RunnerProof.case907 M (by omega) (by omega)
            ·
              exact RunnerProof.case911 M (by omega) (by omega)
        ·
          by_cases h922 : M ≤ 922
          ·
            by_cases h918 : M ≤ 918
            ·
              exact RunnerProof.case915 M (by omega) (by omega)
            ·
              exact RunnerProof.case919 M (by omega) (by omega)
          ·
            by_cases h926 : M ≤ 926
            ·
              exact RunnerProof.case923 M (by omega) (by omega)
            ·
              by_cases h930 : M ≤ 930
              ·
                exact RunnerProof.case927 M (by omega) (by omega)
              ·
                exact RunnerProof.case931 M (by omega) (by omega)
      ·
        by_cases h954 : M ≤ 954
        ·
          by_cases h942 : M ≤ 942
          ·
            by_cases h938 : M ≤ 938
            ·
              exact RunnerProof.case935 M (by omega) (by omega)
            ·
              exact RunnerProof.case939 M (by omega) (by omega)
          ·
            by_cases h946 : M ≤ 946
            ·
              exact RunnerProof.case943 M (by omega) (by omega)
            ·
              by_cases h950 : M ≤ 950
              ·
                exact RunnerProof.case947 M (by omega) (by omega)
              ·
                exact RunnerProof.case951 M (by omega) (by omega)
        ·
          by_cases h962 : M ≤ 962
          ·
            by_cases h958 : M ≤ 958
            ·
              exact RunnerProof.case955 M (by omega) (by omega)
            ·
              exact RunnerProof.case959 M (by omega) (by omega)
          ·
            by_cases h966 : M ≤ 966
            ·
              exact RunnerProof.case963 M (by omega) (by omega)
            ·
              by_cases h970 : M ≤ 970
              ·
                exact RunnerProof.case967 M (by omega) (by omega)
              ·
                exact RunnerProof.case971 M (by omega) (by omega)
    ·
      by_cases h1004 : M ≤ 1004
      ·
        by_cases h990 : M ≤ 990
        ·
          by_cases h982 : M ≤ 982
          ·
            by_cases h978 : M ≤ 978
            ·
              exact RunnerProof.case975 M (by omega) (by omega)
            ·
              exact RunnerProof.case979 M (by omega) (by omega)
          ·
            by_cases h986 : M ≤ 986
            ·
              exact RunnerProof.case983 M (by omega) (by omega)
            ·
              exact RunnerProof.case987 M (by omega) (by omega)
        ·
          by_cases h998 : M ≤ 998
          ·
            by_cases h994 : M ≤ 994
            ·
              exact RunnerProof.case991 M (by omega) (by omega)
            ·
              exact RunnerProof.case995 M (by omega) (by omega)
          ·
            by_cases h1000 : M ≤ 1000
            ·
              exact RunnerProof.case999 M (by omega) (by omega)
            ·
              by_cases h1002 : M ≤ 1002
              ·
                exact RunnerProof.case1001 M (by omega) (by omega)
              ·
                exact RunnerProof.case1003 M (by omega) (by omega)
      ·
        by_cases h1014 : M ≤ 1014
        ·
          by_cases h1008 : M ≤ 1008
          ·
            by_cases h1006 : M ≤ 1006
            ·
              exact RunnerProof.case1005 M (by omega) (by omega)
            ·
              exact RunnerProof.case1007 M (by omega) (by omega)
          ·
            by_cases h1010 : M ≤ 1010
            ·
              exact RunnerProof.case1009 M (by omega) (by omega)
            ·
              by_cases h1012 : M ≤ 1012
              ·
                exact RunnerProof.case1011 M (by omega) (by omega)
              ·
                exact RunnerProof.case1013 M (by omega) (by omega)
        ·
          by_cases h1018 : M ≤ 1018
          ·
            by_cases h1016 : M ≤ 1016
            ·
              exact RunnerProof.case1015 M (by omega) (by omega)
            ·
              exact RunnerProof.case1017 M (by omega) (by omega)
          ·
            by_cases h1020 : M ≤ 1020
            ·
              exact RunnerProof.case1019 M (by omega) (by omega)
            ·
              by_cases h1022 : M ≤ 1022
              ·
                exact RunnerProof.case1021 M (by omega) (by omega)
              ·
                exact RunnerProof.case1023 M (by omega) (by omega)
