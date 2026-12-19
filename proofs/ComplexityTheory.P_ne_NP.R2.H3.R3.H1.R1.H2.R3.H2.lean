import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R3

namespace OMA.P_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R3_H2

private abbrev Gate := (Bool → Bool → Bool) × ℕ × ℕ

private def stepWires (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]

private def evalWires (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl stepWires x

private def ValidGates (n : ℕ) (gs : List Gate) : Prop :=
  ∀ i (hi : i < gs.length), (gs[i]).2.1 < n + i ∧ (gs[i]).2.2 < n + i

private lemma stepWires_length (w : List Bool) (g : Gate) :
    (stepWires w g).length = w.length + 1 := by
  simp [stepWires]

private lemma evalWires_nil (x : List Bool) : evalWires [] x = x := rfl

private lemma evalWires_append (gs₁ gs₂ : List Gate) (x : List Bool) :
    evalWires (gs₁ ++ gs₂) x = evalWires gs₂ (evalWires gs₁ x) :=
  List.foldl_append

private lemma evalWires_singleton (g : Gate) (x : List Bool) :
    evalWires [g] x = stepWires x g := rfl

private lemma evalWires_length (gs : List Gate) (x : List Bool) :
    (evalWires gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [evalWires]
  | cons g gs ih =>
    simp only [evalWires, List.foldl_cons, List.length_cons]
    change (evalWires gs (stepWires x g)).length = x.length + (gs.length + 1)
    rw [ih (stepWires x g), stepWires_length]
    omega

private lemma stepWires_getElem?_lt (w : List Bool) (g : Gate) {k : ℕ} (hk : k < w.length) :
    (stepWires w g)[k]? = w[k]? :=
  List.getElem?_append_left hk

private lemma stepWires_getElem?_self (w : List Bool) (g : Gate) :
    (stepWires w g)[w.length]? = some (g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)) := by
  unfold stepWires
  rw [List.getElem?_append_right (le_refl _)]
  simp

private lemma evalWires_getElem?_lt (gs : List Gate) (x : List Bool) {k : ℕ} (hk : k < x.length) :
    (evalWires gs x)[k]? = x[k]? := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalWires, List.foldl_cons]
    change (evalWires gs (stepWires x g))[k]? = x[k]?
    rw [ih (stepWires x g) (by rw [stepWires_length]; omega), stepWires_getElem?_lt x g hk]

private lemma validGates_nil (n : ℕ) : ValidGates n [] := by
  intro i hi
  simp at hi

private lemma validGates_singleton {n : ℕ} {g : Gate} (h1 : g.2.1 < n) (h2 : g.2.2 < n) :
    ValidGates n [g] := by
  intro i hi
  have hi0 : i = 0 := by simp at hi; omega
  subst hi0
  simpa using ⟨h1, h2⟩

private lemma validGates_append {n : ℕ} {gs₁ gs₂ : List Gate}
    (h₁ : ValidGates n gs₁) (h₂ : ValidGates (n + gs₁.length) gs₂) :
    ValidGates n (gs₁ ++ gs₂) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hlt : i < gs₁.length
  · rw [List.getElem_append_left hlt]
    exact h₁ i hlt
  · have hge : gs₁.length ≤ i := Nat.le_of_not_lt hlt
    have hi₂ : i - gs₁.length < gs₂.length := by omega
    rw [List.getElem_append_right hge]
    have hspec := h₂ (i - gs₁.length) hi₂
    have heq : n + gs₁.length + (i - gs₁.length) = n + i := by omega
    rw [heq] at hspec
    exact hspec

private lemma validGates_pair {n : ℕ} {g₁ g₂ : Gate}
    (h1 : g₁.2.1 < n) (h2 : g₁.2.2 < n)
    (h3 : g₂.2.1 < n + 1) (h4 : g₂.2.2 < n + 1) :
    ValidGates n [g₁, g₂] :=
  validGates_append (validGates_singleton h1 h2) (validGates_singleton h3 h4)

private lemma validGates_append_left {n : ℕ} {gs₁ gs₂ : List Gate}
    (h : ValidGates n (gs₁ ++ gs₂)) : ValidGates n gs₁ := by
  intro i hi
  have hi' : i < (gs₁ ++ gs₂).length := by rw [List.length_append]; omega
  have hspec := h i hi'
  rwa [List.getElem_append_left hi] at hspec

private lemma validGates_snoc_last {n : ℕ} {gs : List Gate} {g : Gate}
    (h : ValidGates n (gs ++ [g])) : g.2.1 < n + gs.length ∧ g.2.2 < n + gs.length := by
  have hi : gs.length < (gs ++ [g]).length := by simp
  have hspec := h gs.length hi
  simpa [List.getElem_append_right (le_refl _)] using hspec

private def selectColAux (B m base j : ℕ) : ℕ → List Gate
  | 0 => [((· && ·), B * m + 0, 0 * m + j)]
  | k + 1 =>
    selectColAux B m base j k ++
      [((· && ·), B * m + (k + 1), (k + 1) * m + j),
       ((· || ·), base + 2 * k, base + 2 * k + 1)]

private lemma selectColAux_length (B m base j k : ℕ) :
    (selectColAux B m base j k).length = 2 * k + 1 := by
  induction k with
  | zero => simp [selectColAux]
  | succ k ih =>
    simp [selectColAux, ih]
    omega

private lemma selectColAux_valid (B m base j k : ℕ)
    (hbase : B * m + B + m + 1 ≤ base) (hj : j < m) (hk : k < B) :
    ValidGates base (selectColAux B m base j k) := by
  induction k with
  | zero =>
    apply validGates_singleton
    · dsimp; omega
    · dsimp
      have h1 : 1 * m ≤ B * m := Nat.mul_le_mul_right m (by omega)
      omega
  | succ k ih =>
    unfold selectColAux
    apply validGates_append (ih (by omega))
    rw [selectColAux_length]
    apply validGates_pair
    · dsimp; omega
    · dsimp
      have h1 : (k + 2) * m ≤ B * m := Nat.mul_le_mul_right m (by omega)
      have h2 : (k + 2) * m = (k + 1) * m + m := by ring
      omega
    · dsimp; omega
    · dsimp; omega

private lemma selectColAux_eval (B m base j k : ℕ) (x : ℕ → Bool) (i : Fin B)
    (hi_oh : ∀ a : Fin B, x (B * m + a.val) = true ↔ a = i)
    (w : List Bool) (hw_len : w.length = base)
    (hbase : B * m + B + m + 1 ≤ base)
    (hw_pre : ∀ t < B * m + B + m + 1, w[t]?.getD false = x t)
    (hj : j < m) (hk : k < B) :
    (evalWires (selectColAux B m base j k) w)[base + 2 * k]?.getD false =
      if i.val ≤ k then x (i.val * m + j) else false := by
  induction k with
  | zero =>
    unfold selectColAux
    rw [evalWires_singleton]
    have hidx : base + 2 * 0 = w.length := by omega
    rw [hidx, stepWires_getElem?_self]
    simp only [Option.getD_some]
    have hr0 : w[B * m + 0]?.getD false = x (B * m + 0) := hw_pre _ (by omega)
    have hd0 : w[0 * m + j]?.getD false = x (0 * m + j) := by
      apply hw_pre
      have h1 : 1 * m ≤ B * m := Nat.mul_le_mul_right m (by omega)
      omega
    rw [hr0, hd0]
    have h0 : x (B * m + 0) = decide ((⟨0, hk⟩ : Fin B) = i) := by
      cases hval : x (B * m + 0) with
      | true =>
        have heq : (⟨0, hk⟩ : Fin B) = i := (hi_oh ⟨0, hk⟩).mp hval
        simp [heq]
      | false =>
        have hne : (⟨0, hk⟩ : Fin B) ≠ i := fun h => by
          have := (hi_oh ⟨0, hk⟩).mpr h
          rw [hval] at this
          cases this
        simp [hne]
    rw [h0]
    by_cases hi0 : i.val ≤ 0
    · have hi_eq : i = ⟨0, hk⟩ := Fin.ext (by dsimp; omega)
      subst hi_eq
      simp
    · have hne : (⟨0, hk⟩ : Fin B) ≠ i := fun h => hi0 (by rw [← h])
      simp [hi0, hne]
  | succ k ih =>
    unfold selectColAux
    rw [evalWires_append]
    set w1 := evalWires (selectColAux B m base j k) w
    have hw1_len : w1.length = base + (2 * k + 1) := by
      simp only [w1, evalWires_length, hw_len, selectColAux_length]
    have hw1_pre : ∀ t < B * m + B + m + 1, w1[t]?.getD false = x t := by
      intro t ht
      simp only [w1]
      rw [evalWires_getElem?_lt _ w (by omega)]
      exact hw_pre t ht
    have hprev : w1[base + 2 * k]?.getD false =
        if i.val ≤ k then x (i.val * m + j) else false := ih (by omega)
    set g_and : Gate := ((· && ·), B * m + (k + 1), (k + 1) * m + j)
    set g_or : Gate := ((· || ·), base + 2 * k, base + 2 * k + 1)
    have hsplit : evalWires [g_and, g_or] w1 = stepWires (stepWires w1 g_and) g_or := rfl
    rw [hsplit]
    set w2 := stepWires w1 g_and
    have hw2_len : w2.length = base + 2 * (k + 1) := by
      simp only [w2, stepWires_length, hw1_len]; omega
    rw [← hw2_len, stepWires_getElem?_self]
    simp only [Option.getD_some, g_or]
    have hleft : w2[base + 2 * k]?.getD false = w1[base + 2 * k]?.getD false := by
      simp only [w2]
      rw [stepWires_getElem?_lt w1 g_and (by omega)]
    have hright : w2[base + 2 * k + 1]?.getD false =
        (x (B * m + (k + 1)) && x ((k + 1) * m + j)) := by
      have hidx : base + 2 * k + 1 = w1.length := by omega
      simp only [w2, hidx, stepWires_getElem?_self, Option.getD_some, g_and]
      have h1 : w1[B * m + (k + 1)]?.getD false = x (B * m + (k + 1)) := hw1_pre _ (by omega)
      have h2 : w1[(k + 1) * m + j]?.getD false = x ((k + 1) * m + j) := by
        apply hw1_pre
        have hm1 : (k + 2) * m ≤ B * m := Nat.mul_le_mul_right m (by omega)
        have hm2 : (k + 2) * m = (k + 1) * m + m := by ring
        omega
      rw [h1, h2]
    rw [hleft, hprev, hright]
    have hrk : x (B * m + (k + 1)) = decide ((⟨k + 1, hk⟩ : Fin B) = i) := by
      cases hval : x (B * m + (k + 1)) with
      | true =>
        have heq : (⟨k + 1, hk⟩ : Fin B) = i := (hi_oh ⟨k + 1, hk⟩).mp hval
        simp [heq]
      | false =>
        have hne : (⟨k + 1, hk⟩ : Fin B) ≠ i := fun h => by
          have := (hi_oh ⟨k + 1, hk⟩).mpr h
          rw [hval] at this
          cases this
        simp [hne]
    rw [hrk]
    by_cases hle : i.val ≤ k
    · have hle' : i.val ≤ k + 1 := by omega
      have hne : (⟨k + 1, hk⟩ : Fin B) ≠ i := fun h => by
        have : k + 1 = i.val := congrArg Fin.val h
        omega
      simp [hle, hle', hne]
    · by_cases heq : i.val = k + 1
      · have hfeq : (⟨k + 1, hk⟩ : Fin B) = i := Fin.ext (by dsimp; omega)
        simp [hfeq, heq]
      · have hgt : ¬ i.val ≤ k + 1 := by omega
        have hne : (⟨k + 1, hk⟩ : Fin B) ≠ i := fun h => heq (congrArg Fin.val h).symm
        simp [hle, hgt, hne]

private def rowSelectGates (B m : ℕ) : ℕ → List Gate
  | 0 => []
  | j + 1 =>
    rowSelectGates B m j ++
      selectColAux B m (B * m + B + m + 1 + j * (2 * B - 1)) j (B - 1)

private lemma rowSelectGates_length (B m : ℕ) (hB : 0 < B) (t : ℕ) :
    (rowSelectGates B m t).length = t * (2 * B - 1) := by
  induction t with
  | zero => simp [rowSelectGates]
  | succ t ih =>
    simp only [rowSelectGates, List.length_append, ih, selectColAux_length]
    have h1 : 2 * (B - 1) + 1 = 2 * B - 1 := by omega
    rw [h1]
    ring

private lemma rowSelectGates_valid (B m : ℕ) (hB : 0 < B) (t : ℕ) (ht : t ≤ m) :
    ValidGates (B * m + B + m + 1) (rowSelectGates B m t) := by
  induction t with
  | zero => exact validGates_nil _
  | succ t ih =>
    unfold rowSelectGates
    apply validGates_append (ih (by omega))
    rw [rowSelectGates_length B m hB t]
    exact selectColAux_valid B m _ t (B - 1) (by omega) (by omega) (by omega)

private def yWire (B m j : ℕ) : ℕ :=
  B * m + B + m + 1 + j * (2 * B - 1) + 2 * (B - 1)

private lemma yWire_lt (B m j t : ℕ) (hB : 0 < B) (hjt : j < t) :
    yWire B m j < B * m + B + m + 1 + t * (2 * B - 1) := by
  unfold yWire
  have h1 : (j + 1) * (2 * B - 1) ≤ t * (2 * B - 1) := Nat.mul_le_mul_right _ (by omega)
  have h2 : (j + 1) * (2 * B - 1) = j * (2 * B - 1) + (2 * B - 1) := by ring
  omega

private lemma rowSelectGates_eval (B m : ℕ) (hB : 0 < B) (t : ℕ) (ht : t ≤ m)
    (x : ℕ → Bool) (i : Fin B) (hi_oh : ∀ a : Fin B, x (B * m + a.val) = true ↔ a = i)
    (x₀ : List Bool) (hx0_len : x₀.length = B * m + B + m + 1)
    (hx0_pre : ∀ k < B * m + B + m + 1, x₀[k]?.getD false = x k) :
    ∀ j < t, (evalWires (rowSelectGates B m t) x₀)[yWire B m j]?.getD false = x (i.val * m + j) := by
  induction t with
  | zero =>
    intro j hj
    omega
  | succ t ih =>
    intro j hj
    unfold rowSelectGates
    rw [evalWires_append]
    set w_prev := evalWires (rowSelectGates B m t) x₀
    have hw_len : w_prev.length = B * m + B + m + 1 + t * (2 * B - 1) := by
      simp only [w_prev, evalWires_length, hx0_len, rowSelectGates_length B m hB t]
    by_cases hjt : j < t
    · have hlt : yWire B m j < w_prev.length := by
        rw [hw_len]
        exact yWire_lt B m j t hB hjt
      rw [evalWires_getElem?_lt _ w_prev hlt]
      exact ih (by omega) j hjt
    · have hjeq : j = t := by omega
      subst hjeq
      have hw_pre : ∀ k < B * m + B + m + 1, w_prev[k]?.getD false = x k := by
        intro k hk
        simp only [w_prev]
        rw [evalWires_getElem?_lt _ x₀ (by omega)]
        exact hx0_pre k hk
      have hev := selectColAux_eval B m (B * m + B + m + 1 + j * (2 * B - 1)) j (B - 1)
        x i hi_oh w_prev hw_len (by omega) hw_pre (by omega) (by omega)
      have hile : i.val ≤ B - 1 := by omega
      simpa [yWire, hile] using hev

private def remapWire (B m base₂ w : ℕ) : ℕ :=
  if w < m then yWire B m w else base₂ + (w - m)

private def shiftGates (B m base₂ : ℕ) (gs : List Gate) : List Gate :=
  gs.map (fun g => (g.1, remapWire B m base₂ g.2.1, remapWire B m base₂ g.2.2))

private lemma remapWire_lt (B m k idx : ℕ) (hB : 0 < B) (hk : k < m + idx) :
    remapWire B m (B * m + B + m + 1 + m * (2 * B - 1)) k <
      B * m + B + m + 1 + m * (2 * B - 1) + idx := by
  unfold remapWire
  split_ifs with hlt
  · have := yWire_lt B m k m hB hlt
    omega
  · omega

private lemma shiftGates_valid (B m : ℕ) (hB : 0 < B) (gs : List Gate) (hvalid : ValidGates m gs) :
    ValidGates (B * m + B + m + 1 + m * (2 * B - 1))
      (shiftGates B m (B * m + B + m + 1 + m * (2 * B - 1)) gs) := by
  intro idx hidx
  have hidx' : idx < gs.length := by simpa [shiftGates] using hidx
  have hv := hvalid idx hidx'
  simp only [shiftGates, List.getElem_map]
  exact ⟨remapWire_lt B m _ idx hB hv.1, remapWire_lt B m _ idx hB hv.2⟩

private lemma shiftGates_eval (B m : ℕ) (hB : 0 < B) (gs : List Gate)
    (hvalid : ValidGates m gs)
    (w₁ y : List Bool)
    (hw₁_len : w₁.length = B * m + B + m + 1 + m * (2 * B - 1))
    (hy_len : y.length = m)
    (hmatch : ∀ j < m, w₁[yWire B m j]?.getD false = y[j]?.getD false) :
    ∀ k < m + gs.length,
      (evalWires (shiftGates B m (B * m + B + m + 1 + m * (2 * B - 1)) gs) w₁)[remapWire B m (B * m + B + m + 1 + m * (2 * B - 1)) k]?.getD false =
      (evalWires gs y)[k]?.getD false := by
  set base₂ := B * m + B + m + 1 + m * (2 * B - 1)
  induction gs using List.reverseRecOn with
  | nil =>
    intro k hk
    have hkm : k < m := by simpa using hk
    simp only [shiftGates, List.map_nil, evalWires_nil, remapWire, if_pos hkm]
    exact hmatch k hkm
  | append_singleton gs g ih =>
    have hvg : ValidGates m gs := validGates_append_left hvalid
    have hglast : g.2.1 < m + gs.length ∧ g.2.2 < m + gs.length := validGates_snoc_last hvalid
    have ih' := ih hvg
    intro k hk
    have hlen_map : (shiftGates B m base₂ gs).length = gs.length := by simp [shiftGates]
    have hsh : shiftGates B m base₂ (gs ++ [g]) =
        shiftGates B m base₂ gs ++ [(g.1, remapWire B m base₂ g.2.1, remapWire B m base₂ g.2.2)] := by
      simp [shiftGates]
    rw [hsh, evalWires_append, evalWires_singleton, evalWires_append, evalWires_singleton]
    set ws := evalWires (shiftGates B m base₂ gs) w₁
    set wc := evalWires gs y
    have hws_len : ws.length = base₂ + gs.length := by
      simp only [ws, evalWires_length, hw₁_len, hlen_map, base₂]
    have hwc_len : wc.length = m + gs.length := by
      simp only [wc, evalWires_length, hy_len]
    rw [List.length_append, List.length_singleton] at hk
    by_cases hlt : k < m + gs.length
    · have hrm_lt : remapWire B m base₂ k < ws.length := by
        rw [hws_len]
        exact remapWire_lt B m k gs.length hB hlt
      rw [stepWires_getElem?_lt ws _ hrm_lt, stepWires_getElem?_lt wc g (by omega)]
      exact ih' k hlt
    · have hkeq : k = m + gs.length := by omega
      subst hkeq
      have hrm_eq : remapWire B m base₂ (m + gs.length) = ws.length := by
        have hnot : ¬ (m + gs.length < m) := by omega
        simp only [remapWire, if_neg hnot, hws_len]
        omega
      rw [hrm_eq, stepWires_getElem?_self, ← hwc_len, stepWires_getElem?_self]
      simp only [Option.getD_some]
      rw [ih' g.2.1 hglast.1, ih' g.2.2 hglast.2]

private def colSelectAux (B m base₃ : ℕ) : ℕ → List Gate
  | 0 => [((· && ·), B * m + B + 0, yWire B m 0)]
  | k + 1 =>
    colSelectAux B m base₃ k ++
      [((· && ·), B * m + B + (k + 1), yWire B m (k + 1)),
       ((· || ·), base₃ + 2 * k, base₃ + 2 * k + 1)]

private lemma colSelectAux_length (B m base₃ k : ℕ) :
    (colSelectAux B m base₃ k).length = 2 * k + 1 := by
  induction k with
  | zero => simp [colSelectAux]
  | succ k ih =>
    simp [colSelectAux, ih]
    omega

private lemma colSelectAux_valid (B m base₃ k : ℕ) (hB : 0 < B)
    (hbase : B * m + B + m + 1 + m * (2 * B - 1) ≤ base₃) (hk : k < m) :
    ValidGates base₃ (colSelectAux B m base₃ k) := by
  induction k with
  | zero =>
    apply validGates_singleton
    · dsimp; omega
    · dsimp
      have := yWire_lt B m 0 m hB hk
      omega
  | succ k ih =>
    unfold colSelectAux
    apply validGates_append (ih (by omega))
    rw [colSelectAux_length]
    apply validGates_pair
    · dsimp; omega
    · dsimp
      have := yWire_lt B m (k + 1) m hB hk
      omega
    · dsimp; omega
    · dsimp; omega

private lemma colSelectAux_eval (B m base₃ k : ℕ) (hB : 0 < B) (x : ℕ → Bool)
    (i : Fin B) (j : Fin m)
    (hj_oh : ∀ b : Fin m, x (B * m + B + b.val) = true ↔ b = j)
    (w : List Bool) (hw_len : w.length = base₃)
    (hbase : B * m + B + m + 1 + m * (2 * B - 1) ≤ base₃)
    (hw_pre : ∀ t < B * m + B + m + 1, w[t]?.getD false = x t)
    (hw_y : ∀ t < m, w[yWire B m t]?.getD false = x (i.val * m + t))
    (hk : k < m) :
    (evalWires (colSelectAux B m base₃ k) w)[base₃ + 2 * k]?.getD false =
      if j.val ≤ k then x (i.val * m + j.val) else false := by
  induction k with
  | zero =>
    unfold colSelectAux
    rw [evalWires_singleton]
    have hidx : base₃ + 2 * 0 = w.length := by omega
    rw [hidx, stepWires_getElem?_self]
    simp only [Option.getD_some]
    rw [hw_pre (B * m + B + 0) (by omega), hw_y 0 hk]
    have hc0 : x (B * m + B + 0) = decide ((⟨0, hk⟩ : Fin m) = j) := by
      cases hval : x (B * m + B + 0) with
      | true =>
        have heq : (⟨0, hk⟩ : Fin m) = j := (hj_oh ⟨0, hk⟩).mp hval
        simp [heq]
      | false =>
        have hne : (⟨0, hk⟩ : Fin m) ≠ j := fun h => by
          have := (hj_oh ⟨0, hk⟩).mpr h
          rw [hval] at this
          cases this
        simp [hne]
    rw [hc0]
    by_cases hj0 : j.val ≤ 0
    · have hj_eq : j = ⟨0, hk⟩ := Fin.ext (by dsimp; omega)
      subst hj_eq
      simp
    · have hne : (⟨0, hk⟩ : Fin m) ≠ j := fun h => hj0 (by rw [← h])
      simp [hj0, hne]
  | succ k ih =>
    unfold colSelectAux
    rw [evalWires_append]
    set w1 := evalWires (colSelectAux B m base₃ k) w
    have hw1_len : w1.length = base₃ + (2 * k + 1) := by
      simp only [w1, evalWires_length, hw_len, colSelectAux_length]
    have hw1_pre : ∀ t < B * m + B + m + 1, w1[t]?.getD false = x t := by
      intro t ht
      simp only [w1]
      rw [evalWires_getElem?_lt _ w (by omega)]
      exact hw_pre t ht
    have hw1_y : ∀ t < m, w1[yWire B m t]?.getD false = x (i.val * m + t) := by
      intro t ht
      have hlt : yWire B m t < w.length := by
        have := yWire_lt B m t m hB ht
        omega
      simp only [w1]
      rw [evalWires_getElem?_lt _ w hlt]
      exact hw_y t ht
    have hprev : w1[base₃ + 2 * k]?.getD false =
        if j.val ≤ k then x (i.val * m + j.val) else false := ih (by omega)
    set g_and : Gate := ((· && ·), B * m + B + (k + 1), yWire B m (k + 1))
    set g_or : Gate := ((· || ·), base₃ + 2 * k, base₃ + 2 * k + 1)
    have hsplit : evalWires [g_and, g_or] w1 = stepWires (stepWires w1 g_and) g_or := rfl
    rw [hsplit]
    set w2 := stepWires w1 g_and
    have hw2_len : w2.length = base₃ + 2 * (k + 1) := by
      simp only [w2, stepWires_length, hw1_len]; omega
    rw [← hw2_len, stepWires_getElem?_self]
    simp only [Option.getD_some, g_or]
    have hleft : w2[base₃ + 2 * k]?.getD false = w1[base₃ + 2 * k]?.getD false := by
      simp only [w2]
      rw [stepWires_getElem?_lt w1 g_and (by omega)]
    have hright : w2[base₃ + 2 * k + 1]?.getD false =
        (x (B * m + B + (k + 1)) && x (i.val * m + (k + 1))) := by
      have hidx : base₃ + 2 * k + 1 = w1.length := by omega
      simp only [w2, hidx, stepWires_getElem?_self, Option.getD_some, g_and]
      rw [hw1_pre (B * m + B + (k + 1)) (by omega), hw1_y (k + 1) hk]
    rw [hleft, hprev, hright]
    have hck : x (B * m + B + (k + 1)) = decide ((⟨k + 1, hk⟩ : Fin m) = j) := by
      cases hval : x (B * m + B + (k + 1)) with
      | true =>
        have heq : (⟨k + 1, hk⟩ : Fin m) = j := (hj_oh ⟨k + 1, hk⟩).mp hval
        simp [heq]
      | false =>
        have hne : (⟨k + 1, hk⟩ : Fin m) ≠ j := fun h => by
          have := (hj_oh ⟨k + 1, hk⟩).mpr h
          rw [hval] at this
          cases this
        simp [hne]
    rw [hck]
    by_cases hle : j.val ≤ k
    · have hle' : j.val ≤ k + 1 := by omega
      have hne : (⟨k + 1, hk⟩ : Fin m) ≠ j := fun h => by
        have : k + 1 = j.val := congrArg Fin.val h
        omega
      simp [hle, hle', hne]
    · by_cases heq : j.val = k + 1
      · have hfeq : (⟨k + 1, hk⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
        simp [hfeq, heq]
      · have hgt : ¬ j.val ≤ k + 1 := by omega
        have hne : (⟨k + 1, hk⟩ : Fin m) ≠ j := fun h => heq (congrArg Fin.val h).symm
        simp [hle, hgt, hne]

end OMA.P_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R3_H2

open OMA.P_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R3_H2 in
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R3.H2 := by
  intro B m hB hm P c hc_valid hc_spec
  set L := B * m + B + m + 1
  set base₂ := L + m * (2 * B - 1)
  set base₃ := base₂ + c.1.length
  set base₄ := base₃ + (2 * m - 1)
  set evalWire := remapWire B m base₂ c.2
  set readWire := base₃ + 2 * (m - 1)
  set modeWire := B * m + B + m
  let gs1 := rowSelectGates B m m
  let gs2 := shiftGates B m base₂ c.1
  let gs3 := colSelectAux B m base₃ (m - 1)
  let gs4 : List Gate :=
    [((· && ·), modeWire, evalWire),
     ((fun a b => !a && b), modeWire, readWire),
     ((· || ·), base₄, base₄ + 1)]
  let d : List Gate × ℕ := (gs1 ++ gs2 ++ gs3 ++ gs4, base₄ + 2)
  have hlen1 : gs1.length = m * (2 * B - 1) := rowSelectGates_length B m hB m
  have hlen2 : gs2.length = c.1.length := by simp [gs2, shiftGates]
  have hlen3 : gs3.length = 2 * m - 1 := by
    simp only [gs3, colSelectAux_length]; omega
  have hlen4 : gs4.length = 3 := rfl
  have hlen_d : d.1.length = m * (2 * B - 1) + c.1.length + (2 * m - 1) + 3 := by
    simp only [d, List.length_append, hlen1, hlen2, hlen3, hlen4]
  have heval_lt : evalWire < base₃ := by
    simpa [evalWire, base₂, base₃, L] using remapWire_lt B m c.2 c.1.length hB hc_valid.1
  have hread_lt : readWire < base₄ := by
    simp only [readWire, base₄]; omega
  refine ⟨d, ?_, ?_, ?_⟩
  · constructor
    · change base₄ + 2 < L + d.1.length
      rw [hlen_d]
      omega
    · have hv1 : ValidGates L gs1 := rowSelectGates_valid B m hB m (le_refl m)
      have hv2 : ValidGates (L + gs1.length) gs2 := by
        rw [hlen1]
        exact shiftGates_valid B m hB c.1 hc_valid.2
      have hv12 : ValidGates L (gs1 ++ gs2) := validGates_append hv1 hv2
      have hv3 : ValidGates (L + (gs1 ++ gs2).length) gs3 := by
        have hbase_eq : L + (gs1 ++ gs2).length = base₃ := by
          rw [List.length_append, hlen1, hlen2]
          omega
        rw [hbase_eq]
        exact colSelectAux_valid B m base₃ (m - 1) hB (by omega) (by omega)
      have hv123 : ValidGates L (gs1 ++ gs2 ++ gs3) := validGates_append hv12 hv3
      have hv4 : ValidGates (L + (gs1 ++ gs2 ++ gs3).length) gs4 := by
        have hbase_eq : L + (gs1 ++ gs2 ++ gs3).length = base₄ := by
          rw [List.length_append, List.length_append, hlen1, hlen2, hlen3]
          omega
        rw [hbase_eq]
        have h4a : ValidGates base₄ [((· && ·), modeWire, evalWire)] :=
          validGates_singleton (by dsimp; omega) (by dsimp; omega)
        have h4b : ValidGates (base₄ + 1) [((fun a b => !a && b), modeWire, readWire)] :=
          validGates_singleton (by dsimp; omega) (by dsimp; omega)
        have h4c : ValidGates (base₄ + 2) [((· || ·), base₄, base₄ + 1)] :=
          validGates_singleton (by dsimp; omega) (by dsimp; omega)
        have h4ab := validGates_append h4a h4b
        simpa [gs4, List.append_assoc] using validGates_append h4ab h4c
      exact validGates_append hv123 hv4
  · rw [hlen_d]
    have hmul : m * (2 * B - 1) ≤ 2 * (B * m) := by
      have h1 : 2 * B - 1 ≤ 2 * B := Nat.sub_le _ _
      calc m * (2 * B - 1) ≤ m * (2 * B) := Nat.mul_le_mul_left m h1
        _ = 2 * (B * m) := by ring
    omega
  · intro x i hi_oh
    set x₀ : List Bool := List.ofFn fun j : Fin L => x j.val
    have hx0_len : x₀.length = L := List.length_ofFn
    have hx0_pre : ∀ k < L, x₀[k]?.getD false = x k := by
      intro k hk
      rw [List.getElem?_eq_getElem (by rw [hx0_len]; exact hk)]
      simp only [x₀, List.getElem_ofFn, Option.getD_some]
    set y : List Bool := List.ofFn fun j : Fin m => x (i.val * m + j.val)
    have hy_len : y.length = m := List.length_ofFn
    have hy_pre : ∀ k < m, y[k]?.getD false = x (i.val * m + k) := by
      intro k hk
      rw [List.getElem?_eq_getElem (by rw [hy_len]; exact hk)]
      simp only [y, List.getElem_ofFn, Option.getD_some]
    set w1 := evalWires gs1 x₀
    set w2 := evalWires gs2 w1
    set w3 := evalWires gs3 w2
    set w4 := evalWires gs4 w3
    have hw1_len : w1.length = base₂ := by
      simp only [w1, evalWires_length, hx0_len, hlen1, base₂]
    have hw2_len : w2.length = base₃ := by
      simp only [w2, evalWires_length, hw1_len, hlen2, base₃]
    have hw3_len : w3.length = base₄ := by
      simp only [w3, evalWires_length, hw2_len, hlen3, base₄]
    have hw1_y : ∀ j < m, w1[yWire B m j]?.getD false = x (i.val * m + j) :=
      rowSelectGates_eval B m hB m (le_refl m) x i hi_oh x₀ hx0_len hx0_pre
    have hw2_pre : ∀ k < L, w2[k]?.getD false = x k := by
      intro k hk
      simp only [w2]
      rw [evalWires_getElem?_lt gs2 w1 (by omega)]
      simp only [w1]
      rw [evalWires_getElem?_lt gs1 x₀ (by omega)]
      exact hx0_pre k hk
    have hw2_y : ∀ j < m, w2[yWire B m j]?.getD false = x (i.val * m + j) := by
      intro j hj
      have hlt : yWire B m j < w1.length := by
        rw [hw1_len]
        exact yWire_lt B m j m hB hj
      simp only [w2]
      rw [evalWires_getElem?_lt gs2 w1 hlt]
      exact hw1_y j hj
    have hw2_eval : w2[evalWire]?.getD false = (evalWires c.1 y)[c.2]?.getD false := by
      have hmatch : ∀ j < m, w1[yWire B m j]?.getD false = y[j]?.getD false := by
        intro j hj
        rw [hw1_y j hj, hy_pre j hj]
      exact shiftGates_eval B m hB c.1 hc_valid.2 w1 y hw1_len hy_len hmatch c.2 hc_valid.1
    have hw3_mode : w3[modeWire]?.getD false = x modeWire := by
      simp only [w3]
      rw [evalWires_getElem?_lt gs3 w2 (by omega)]
      exact hw2_pre modeWire (by omega)
    have hw3_eval : w3[evalWire]?.getD false = (evalWires c.1 y)[c.2]?.getD false := by
      simp only [w3]
      rw [evalWires_getElem?_lt gs3 w2 (by omega)]
      exact hw2_eval
    have hrun_eq : (d.1.foldl stepWires x₀)[base₄ + 2]?.getD false =
        ((x modeWire && (evalWires c.1 y)[c.2]?.getD false) ||
         (!(x modeWire) && w3[readWire]?.getD false)) := by
      have hfold_eq : d.1.foldl stepWires x₀ = w4 := by
        change evalWires (gs1 ++ gs2 ++ gs3 ++ gs4) x₀ = evalWires gs4 w3
        rw [evalWires_append, evalWires_append, evalWires_append]
      rw [hfold_eq]
      have h4_eq : w4 = stepWires (stepWires (stepWires w3 ((· && ·), modeWire, evalWire))
          ((fun a b => !a && b), modeWire, readWire)) ((· || ·), base₄, base₄ + 1) := rfl
      rw [h4_eq]
      set wa := stepWires w3 ((· && ·), modeWire, evalWire)
      set wb := stepWires wa ((fun a b => !a && b), modeWire, readWire)
      have hwa_len : wa.length = base₄ + 1 := by simp [wa, stepWires_length, hw3_len]
      have hwb_len : wb.length = base₄ + 2 := by simp [wb, stepWires_length, hwa_len]
      rw [← hwb_len, stepWires_getElem?_self]
      simp only [Option.getD_some]
      have hwa_val : wa[base₄]?.getD false = (x modeWire && (evalWires c.1 y)[c.2]?.getD false) := by
        simp only [wa, ← hw3_len, stepWires_getElem?_self, Option.getD_some, hw3_mode, hw3_eval]
      have hwb_left : wb[base₄]?.getD false = wa[base₄]?.getD false := by
        simp only [wb]
        rw [stepWires_getElem?_lt wa _ (by omega)]
      have hwb_right : wb[base₄ + 1]?.getD false = (!(x modeWire) && w3[readWire]?.getD false) := by
        simp only [wb, ← hwa_len, stepWires_getElem?_self, Option.getD_some]
        have hma : wa[modeWire]?.getD false = x modeWire := by
          simp only [wa]
          rw [stepWires_getElem?_lt w3 _ (by omega)]
          exact hw3_mode
        have hra : wa[readWire]?.getD false = w3[readWire]?.getD false := by
          simp only [wa]
          rw [stepWires_getElem?_lt w3 _ (by omega)]
        rw [hma, hra]
      rw [hwb_left, hwa_val, hwb_right]
    constructor
    · intro hmode
      change (d.1.foldl stepWires x₀)[base₄ + 2]?.getD false = true ↔ P y
      rw [hrun_eq, hmode]
      simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]
      exact hc_spec y hy_len
    · intro j hmode hj_oh
      change (d.1.foldl stepWires x₀)[base₄ + 2]?.getD false = x (i.val * m + j.val)
      rw [hrun_eq, hmode]
      simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or]
      have hread := colSelectAux_eval B m base₃ (m - 1) hB x i j hj_oh w2 hw2_len
        (by omega) hw2_pre hw2_y (by omega)
      have hjle : j.val ≤ m - 1 := by omega
      simpa [w3, gs3, readWire, hjle] using hread
