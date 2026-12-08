import OMAReductions.R_oeis_a393029_R1_H2_R1_H2_R1


namespace PowerPrefixBits

-- State index k stores the sums of nonempty chains with exponents at least 3 + k.
-- An absent entry stands for zero. During a step, `p` is the current power of `b`.
private def prefixStepAux (maxN mask b : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, old => old
  | fuel + 1, p, old =>
    if p ≤ maxN then
      let high := prefixStepAux maxN mask b fuel (p * b) old.tail
      let atExponent := ((old.getD 1 0 ||| 1) <<< p) &&& mask
      (old.getD 0 0 ||| atExponent ||| high.getD 0 0) :: high
    else old

private def prefixRows (maxN mask fuel : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _ => []
  | count + 1, b, old =>
    old.getD 0 0 :: prefixRows maxN mask fuel count (b + 1)
      (prefixStepAux maxN mask b fuel (b ^ 3) old)

/-- Row `b - 2`, for `2 ≤ b ≤ maxBase`, contains prefix sums before processing base `b`.
The exponent loop considers exponents 3 through 7, stopping once `b ^ e > maxN`.
The shifts are clipped to `maxN + 1` bits. -/
private def powerPrefixRows (maxN maxBase : ℕ) : List ℕ :=
  prefixRows maxN ((1 <<< (maxN + 1)) - 1) 5 (maxBase - 1) 2 []

private def PrefixValid (b e n : ℕ) : Prop :=
  ∃ L : List (ℕ × ℕ), L ≠ [] ∧
    (∀ p ∈ L, 2 ≤ p.1 ∧ p.1 < b ∧ e ≤ p.2) ∧
    L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
    (L.map (fun p => p.1 ^ p.2)).sum = n

private theorem PrefixValid.mono {b b' e e' n : ℕ} (h : PrefixValid b e n)
    (hb : b ≤ b') (he : e' ≤ e) : PrefixValid b' e' n := by
  obtain ⟨L, hne, hmem, hchain, hsum⟩ := h
  refine ⟨L, hne, ?_, hchain, hsum⟩
  intro p hp
  obtain ⟨ha, ha', hp'⟩ := hmem p hp
  exact ⟨ha, ha'.trans_le hb, he.trans hp'⟩

private theorem PrefixValid.single {b e : ℕ} (hb : 2 ≤ b) : PrefixValid (b + 1) e (b ^ e) := by
  refine ⟨[(b, e)], by simp, ?_, by simp, by simp⟩
  intro p hp
  rw [List.mem_singleton] at hp
  subst p
  exact ⟨hb, Nat.lt_succ_self b, le_rfl⟩

private theorem PrefixValid.snoc {b e n : ℕ} (h : PrefixValid b (e + 1) n)
    (hb : 2 ≤ b) : PrefixValid (b + 1) e (n + b ^ e) := by
  obtain ⟨L, _, hmem, hchain, hsum⟩ := h
  refine ⟨L ++ [(b, e)], by simp, ?_, ?_, by simp [hsum]⟩
  · intro p hp
    simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · obtain ⟨ha, ha', he⟩ := hmem p hp
      exact ⟨ha, ha'.trans (Nat.lt_succ_self b), Nat.le_of_succ_le he⟩
    · exact ⟨hb, Nat.lt_succ_self b, le_rfl⟩
  · refine List.pairwise_append.mpr ⟨hchain, by simp, ?_⟩
    intro p hp q hq
    rw [List.mem_singleton] at hq
    subst q
    exact ⟨(hmem p hp).2.1, (hmem p hp).2.2⟩

private def StateSound (b e : ℕ) (old : List ℕ) : Prop :=
  ∀ k n, (old.getD k 0).testBit n = true → PrefixValid b (e + k) n

private theorem StateSound.raiseBase {b e : ℕ} {old : List ℕ} (h : StateSound b e old) :
    StateSound (b + 1) e old :=
  fun k n hn => (h k n hn).mono (Nat.le_succ b) le_rfl

private theorem StateSound.tail {b e : ℕ} {old : List ℕ} (h : StateSound b e old) :
    StateSound b (e + 1) old.tail := by
  intro k n hn
  have hget : old.tail.getD k 0 = old.getD (k + 1) 0 := by
    cases old <;> simp
  rw [hget] at hn
  have he : e + (k + 1) = e + 1 + k := by omega
  rw [← he]
  exact h (k + 1) n hn

private theorem atExponent_sound {b e n previous mask : ℕ} (hb : 2 ≤ b)
    (hprev : ∀ k, previous.testBit k = true → PrefixValid b (e + 1) k)
    (hn : (((previous ||| 1) <<< b ^ e) &&& mask).testBit n = true) :
    PrefixValid (b + 1) e n := by
  rw [Nat.testBit_land, Bool.and_eq_true] at hn
  have hs := hn.1
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_lor, Bool.or_eq_true] at hs
  rcases hs with ⟨hle, hprevBit | hsingle⟩
  · have h := (hprev (n - b ^ e) hprevBit).snoc hb
    rwa [Nat.sub_add_cancel hle] at h
  · have hzero := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hsingle
    have heq : b ^ e = n := by omega
    rw [← heq]
    exact PrefixValid.single hb

private theorem prefixStepAux_sound {maxN mask b : ℕ} (hb : 2 ≤ b) (fuel : ℕ) :
    ∀ e old, StateSound b e old →
      StateSound (b + 1) e (prefixStepAux maxN mask b fuel (b ^ e) old) := by
  induction fuel with
  | zero =>
    intro e old hold
    exact hold.raiseBase
  | succ fuel ih =>
    intro e old hold
    rw [prefixStepAux]
    split
    · rw [← Nat.pow_succ]
      have hhigh := ih (e + 1) old.tail hold.tail
      intro k n hn
      cases k with
      | zero =>
        rw [List.getD_cons_zero, Nat.testBit_lor, Nat.testBit_lor,
          Bool.or_eq_true, Bool.or_eq_true] at hn
        rcases hn with (hn | hn) | hn
        · exact hold.raiseBase 0 n hn
        · exact atExponent_sound hb (hold 1) hn
        · exact (hhigh 0 n hn).mono le_rfl (Nat.le_succ e)
      | succ k =>
        rw [List.getD_cons_succ] at hn
        have he : e + (k + 1) = e + 1 + k := by omega
        rw [he]
        exact hhigh k n hn
    · exact hold.raiseBase

private theorem prefixRows_sound {maxN mask fuel : ℕ} (count : ℕ) :
    ∀ b old i row n, 2 ≤ b → StateSound b 3 old →
      (prefixRows maxN mask fuel count b old)[i]? = some row →
      row.testBit n = true → PrefixValid (b + i) 3 n := by
  induction count with
  | zero =>
    intro b old i row n hb hold hrow hn
    simp [prefixRows] at hrow
  | succ count ih =>
    intro b old i row n hb hold hrow hn
    cases i with
    | zero =>
      simp only [prefixRows, List.getElem?_cons_zero, Option.some.injEq] at hrow
      subst row
      exact hold 0 n hn
    | succ i =>
      simp only [prefixRows, List.getElem?_cons_succ] at hrow
      have he : b + (i + 1) = b + 1 + i := by omega
      rw [he]
      exact ih (b + 1) _ i row n (hb.trans (Nat.le_succ b))
        (prefixStepAux_sound hb fuel 3 old hold) hrow hn

/-- Every set bit in a prefix row is witnessed by a nonempty chain with increasing bases
and decreasing exponents. -/
private theorem powerPrefixRows_sound {maxN maxBase b row n : ℕ} (hb : 2 ≤ b)
    (hrow : (powerPrefixRows maxN maxBase)[b - 2]? = some row)
    (hn : row.testBit n = true) :
    ∃ L : List (ℕ × ℕ), L ≠ [] ∧
      (∀ p ∈ L, 2 ≤ p.1 ∧ p.1 < b ∧ 3 ≤ p.2) ∧
      L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
      (L.map (fun p => p.1 ^ p.2)).sum = n := by
  have hempty : StateSound 2 3 [] := by
    intro k n hn
    simp at hn
  have h := prefixRows_sound (maxBase - 1) 2 [] (b - 2) row n le_rfl hempty hrow hn
  rwa [show 2 + (b - 2) = b by omega] at h

end PowerPrefixBits

private structure PowerThresholds where
  one : ℕ
  two : ℕ
  three : ℕ

private def powerThresholdStep (state : PowerThresholds) (entry : ℕ × ℕ) : PowerThresholds :=
  let mask := entry.2
  ⟨state.one ||| mask, state.two ||| (state.one &&& mask),
    state.three ||| (state.two &&& mask)⟩

private def powerThresholds (masks : List (ℕ × ℕ)) : PowerThresholds :=
  masks.foldl powerThresholdStep ⟨0, 0, 0⟩

/-- Marks the indices present in at least three entries of `masks`. -/
private def powerTripleMask (masks : List (ℕ × ℕ)) : ℕ :=
  (powerThresholds masks).three

private theorem powerThresholds_testBit (masks : List (ℕ × ℕ)) (n : ℕ) :
    let count := (masks.filter fun entry => entry.2.testBit n).length
    let state := powerThresholds masks
    (state.one.testBit n = true ↔ 1 ≤ count) ∧
    (state.two.testBit n = true ↔ 2 ≤ count) ∧
    (state.three.testBit n = true ↔ 3 ≤ count) := by
  dsimp only
  induction masks using List.reverseRecOn with
  | nil => simp [powerThresholds]
  | append_singleton masks entry ih =>
      obtain ⟨h₁, h₂, h₃⟩ := ih
      have hstep : powerThresholds (masks ++ [entry]) =
          powerThresholdStep (powerThresholds masks) entry := by
        simp only [powerThresholds, List.foldl_append]
        rfl
      rw [hstep, List.filter_append, List.length_append]
      cases hbit : entry.2.testBit n <;>
        simp [powerThresholdStep, hbit, Bool.or_eq_true, h₁, h₂, h₃]
      omega

private theorem powerTripleMask_testBit (masks : List (ℕ × ℕ)) (n : ℕ) :
    (powerTripleMask masks).testBit n = true ↔
      3 ≤ (masks.filter fun entry => entry.2.testBit n).length :=
  (powerThresholds_testBit masks n).2.2

/-- A marked index has witnesses from three distinct bases when bases are pairwise distinct. -/
private theorem powerTripleMask_sound {masks : List (ℕ × ℕ)} {n : ℕ}
    (hdistinct : masks.Pairwise fun a b => a.1 ≠ b.1)
    (hbit : (powerTripleMask masks).testBit n = true) :
    ∃ b₁ b₂ b₃ m₁ m₂ m₃ : ℕ,
      b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃ ∧
      (b₁, m₁) ∈ masks ∧ m₁.testBit n = true ∧
      (b₂, m₂) ∈ masks ∧ m₂.testBit n = true ∧
      (b₃, m₃) ∈ masks ∧ m₃.testBit n = true := by
  have hlen := (powerTripleMask_testBit masks n).mp hbit
  have hp := hdistinct.filter fun entry => entry.2.testBit n
  generalize hfiltered : (masks.filter fun entry => entry.2.testBit n) = hits at hlen hp
  rcases hits with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  all_goals try solve | simp at hlen
  have ha : a ∈ masks.filter (fun entry => entry.2.testBit n) := by rw [hfiltered]; simp
  have hb : b ∈ masks.filter (fun entry => entry.2.testBit n) := by rw [hfiltered]; simp
  have hc : c ∈ masks.filter (fun entry => entry.2.testBit n) := by rw [hfiltered]; simp
  obtain ⟨haMem, haBit⟩ := List.mem_filter.mp ha
  obtain ⟨hbMem, hbBit⟩ := List.mem_filter.mp hb
  obtain ⟨hcMem, hcBit⟩ := List.mem_filter.mp hc
  obtain ⟨haNe, hp⟩ := List.pairwise_cons.mp hp
  have hbNe := (List.pairwise_cons.mp hp).1
  exact ⟨a.1, b.1, c.1, a.2, b.2, c.2, haNe b (by simp), haNe c (by simp),
    hbNe c (by simp), haMem, haBit, hbMem, hbBit, hcMem, hcBit⟩

/-- Checks that every bit in the inclusive interval `[lo, hi]` is set. -/
private def powerWindowCovered (bits lo hi : ℕ) : Bool :=
  let window := (1 <<< (hi + 1 - lo)) - 1
  ((bits >>> lo) &&& window) == window

private theorem powerWindowCovered_sound {bits lo hi n : ℕ}
    (h : powerWindowCovered bits lo hi = true) (hlo : lo ≤ n) (hhi : n ≤ hi) :
    bits.testBit n = true := by
  have heq : (bits >>> lo) &&& ((1 <<< (hi + 1 - lo)) - 1) =
      ((1 <<< (hi + 1 - lo)) - 1) := by
    simpa only [powerWindowCovered, beq_iff_eq] using h
  have hbit := congrArg (fun x : ℕ => x.testBit (n - lo)) heq
  have hindex : lo + (n - lo) = n := by omega
  have hwidth : n - lo < hi + 1 - lo := by omega
  simpa only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.one_shiftLeft,
    Nat.testBit_two_pow_sub_one, hindex, decide_eq_true hwidth, Bool.and_true] using hbit

open OMA.S_oeis_a393029

private theorem power_rep_from_prefix {L : List (ℕ × ℕ)} {s b : ℕ}
    (hne : L ≠ []) (hmem : ∀ p ∈ L, 2 ≤ p.1 ∧ p.1 < b ∧ 3 ≤ p.2)
    (hpair : L.Pairwise fun p q => p.1 < q.1 ∧ q.2 < p.2)
    (hs : (L.map fun p => p.1 ^ p.2).sum = s) :
    Rep (s + b ^ 2) (L ++ [(b, 2)]) := by
  have hprefix : Rep s L := by
    refine ⟨hne, hpair, ?_, hs, ?_, ?_⟩
    · intro p hp
      have := hmem p hp
      omega
    · intro x hx
      have hp : (1, x) ∈ L := by rw [hx]; simp
      have := (hmem _ hp).1
      omega
    · intro x p M hx
      have hp : (1, x) ∈ L := by rw [hx]; simp
      have := (hmem _ hp).1
      omega
  have hs2 : 2 ≤ s := by
    cases L with
    | nil => contradiction
    | cons p M =>
      have hp := hmem p (by simp)
      have hpow : 2 ≤ p.1 ^ p.2 := by
        calc
          2 ≤ p.1 := hp.1
          _ = p.1 ^ 1 := by simp
          _ ≤ p.1 ^ p.2 := Nat.pow_le_pow_right (by omega) (by omega)
      simp only [List.map_cons, List.sum_cons] at hs
      omega
  exact OMA.R_oeis_a393029_R1_H2_R1_H2_R1.rep_append_sq hs2 hprefix
    (fun p hp => (hmem p hp).2.2) (fun p hp => (hmem p hp).2.1)

private theorem power_rep_prepend_one {L : List (ℕ × ℕ)} {n : ℕ} {p : ℕ × ℕ} {M : List (ℕ × ℕ)}
    (hL : L = p :: M) (hrep : Rep n L) (hp : 2 ≤ p.1) :
    Rep (n + 1) ((1, p.2 + 1) :: L) := by
  subst L
  obtain ⟨_, hpair, hpos, hsum, _, _⟩ := hrep
  have hp2 := (hpos p (by simp)).2
  refine ⟨by simp, List.pairwise_cons.mpr ⟨?_, hpair⟩, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨by omega, by omega⟩
    · have h := (List.pairwise_cons.mp hpair).1 q hq
      exact ⟨by omega, by omega⟩
  · intro q hq
    rcases List.mem_cons.mp hq with hq | hq
    · rw [hq]
      exact ⟨by simp, by omega⟩
    · exact hpos q hq
  · simp only [List.map_cons, List.sum_cons, one_pow] at hsum ⊢
    omega
  · simp
  · intro x q T heq
    simp only [List.cons.injEq, Prod.mk.injEq] at heq
    obtain ⟨⟨_, hx⟩, rfl, _⟩ := heq
    exact hx.symm

private theorem power_rep_last {L : List (ℕ × ℕ)} {s b : ℕ}
    (hne : L ≠ []) (hmem : ∀ p ∈ L, 2 ≤ p.1 ∧ p.1 < b ∧ 3 ≤ p.2)
    (hpair : L.Pairwise fun p q => p.1 < q.1 ∧ q.2 < p.2)
    (hs : (L.map fun p => p.1 ^ p.2).sum = s) (addOne : Bool) :
    ∃ R, Rep (s + b ^ 2 + addOne.toNat) R ∧ R.getLast? = some (b, 2) := by
  have hr := power_rep_from_prefix hne hmem hpair hs
  cases addOne
  · exact ⟨L ++ [(b, 2)], by simpa using hr, by simp⟩
  · cases L with
    | nil => contradiction
    | cons p M =>
      have hp := (hmem p (by simp)).1
      refine ⟨(1, p.2 + 1) :: ((p :: M) ++ [(b, 2)]), ?_, ?_⟩
      · exact power_rep_prepend_one rfl hr hp
      · simp [List.getLast?_cons]

private theorem power_rep_bounds {n : ℕ} {L : List (ℕ × ℕ)} (h : Rep n L) :
    L.length ≤ n ∧ ∀ p ∈ L, p.1 ≤ n ∧ p.2 ≤ n + 1 := by
  have hpow (p : ℕ × ℕ) (hp : p ∈ L) :=
    OMA.R_oeis_a393029_R1_H2_R1_H2_R1.pow_le_of_mem h hp
  have hnonone (p : ℕ × ℕ) (hp : p ∈ L) (hp2 : 2 ≤ p.1) : p.2 ≤ n :=
    (Nat.lt_two_pow_self (n := p.2)).le.trans
      ((Nat.pow_le_pow_left hp2 p.2).trans (hpow p hp))
  obtain ⟨_, hpair, hpos, hsum, hsingle, hhead⟩ := h
  have hlength : ∀ M : List (ℕ × ℕ), (∀ p ∈ M, 0 < p.1) →
      M.length ≤ (M.map fun p => p.1 ^ p.2).sum := by
    intro M
    induction M with
    | nil => simp
    | cons p M ih =>
      intro hp
      have h₁ := Nat.pow_pos (hp p (by simp)) (n := p.2)
      have h₂ := ih (fun q hq => hp q (by simp [hq]))
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  refine ⟨(hlength L fun p hp => (hpos p hp).1).trans_eq hsum, ?_⟩
  intro p hp
  have hposp := hpos p hp
  refine ⟨?_, ?_⟩
  · exact (show p.1 ≤ p.1 ^ p.2 from calc
      p.1 = p.1 ^ 1 := by simp
      _ ≤ p.1 ^ p.2 := Nat.pow_le_pow_right hposp.1 (by omega)).trans (hpow p hp)
  · by_cases hbase : 2 ≤ p.1
    · exact (hnonone p hp hbase).trans (by omega)
    · have hp1 : p.1 = 1 := by omega
      cases L with
      | nil => simp at hp
      | cons q M =>
        rcases List.mem_cons.mp hp with rfl | hmem
        · cases p with
          | mk a x =>
            change a = 1 at hp1
            subst a
            cases M with
            | nil =>
              have hx := hsingle x rfl
              have hn := hpow (1, x) (by simp)
              simp at hn
              omega
            | cons r T =>
              have hx := hhead x r T rfl
              have hr := (List.pairwise_cons.mp hpair).1 r (by simp)
              have := hnonone r (by simp) (by omega)
              omega
        · have hqpos := (hpos q (by simp)).1
          have hqp := (List.pairwise_cons.mp hpair).1 p hmem
          omega

private theorem power_reps_finite (n : ℕ) : {L : List (ℕ × ℕ) | Rep n L}.Finite := by
  let f : List (Fin (n + 2) × Fin (n + 2)) → List (ℕ × ℕ) :=
    List.map (fun p => (p.1.val, p.2.val))
  refine ((List.finite_length_le (Fin (n + 2) × Fin (n + 2)) n).image f).subset ?_
  intro L hL
  have h := power_rep_bounds hL
  let g (p : ℕ × ℕ) : Fin (n + 2) × Fin (n + 2) :=
    (⟨p.1 % (n + 2), Nat.mod_lt _ (by omega)⟩, ⟨p.2 % (n + 2), Nat.mod_lt _ (by omega)⟩)
  refine ⟨L.map g, by simpa using h.1, ?_⟩
  dsimp only [f]
  rw [List.map_map]
  convert List.map_id L using 1
  apply List.map_congr_left
  intro p hp
  have hb := h.2 p hp
  simp [g, Nat.mod_eq_of_lt (show p.1 < n + 2 by omega),
    Nat.mod_eq_of_lt (show p.2 < n + 2 by omega)]

private theorem power_ways_ne_two {n a b c : ℕ} {A B C : List (ℕ × ℕ)}
    (ha : Rep n A) (hb : Rep n B) (hc : Rep n C)
    (hA : A.getLast? = some (a, 2)) (hB : B.getLast? = some (b, 2)) (hC : C.getLast? = some (c, 2))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ways n ≠ 2 := by
  classical
  have hne {P Q : List (ℕ × ℕ)} {x y : ℕ} (hp : P.getLast? = some (x, 2))
      (hq : Q.getLast? = some (y, 2)) (hxy : x ≠ y) : P ≠ Q := by
    intro he
    subst Q
    exact hxy (congrArg Prod.fst (Option.some.inj (hp.symm.trans hq)))
  have hab' := hne hA hB hab
  have hac' := hne hA hC hac
  have hbc' := hne hB hC hbc
  have hm : ({A, B, C} : Set (List (ℕ × ℕ))) ⊆ {L | Rep n L} := by
    intro L hL
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
    rcases hL with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hcard := Set.ncard_le_ncard hm (power_reps_finite n)
  rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton] at hcard
  · unfold ways
    omega
  · simpa using hbc'
  · simp [hab', hac']
-- The rows contain prefix sums before each possible final square base, starting at two.
private def powerSquareMasks (rows : List ℕ) : List (ℕ × ℕ) :=
  (rows.zipIdx 2).map fun (row, b) => (b, (row ||| (row <<< 1)) <<< (b ^ 2))

private theorem powerSquareMasks_distinct (rows : List ℕ) :
    (powerSquareMasks rows).Pairwise fun a b => a.1 ≠ b.1 := by
  rw [powerSquareMasks, List.pairwise_map, List.pairwise_iff_getElem]
  intro i j hi hj hij he
  simp only [List.getElem_zipIdx] at he
  omega

private theorem powerSquareMask_sound {rows : List ℕ}
    (hrows : ∀ b row s : ℕ, 2 ≤ b → rows[b - 2]? = some row → row.testBit s = true →
      ∃ L : List (ℕ × ℕ), L ≠ [] ∧ (∀ p ∈ L, 2 ≤ p.1 ∧ p.1 < b ∧ 3 ≤ p.2) ∧
        L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧ (L.map (fun p => p.1 ^ p.2)).sum = s)
    {b m n : ℕ} (hm : (b, m) ∈ powerSquareMasks rows) (hn : m.testBit n = true) :
    ∃ R, Rep n R ∧ R.getLast? = some (b, 2) := by
  rcases List.mem_map.mp hm with ⟨⟨row, i⟩, hi, he⟩
  cases he
  have ⟨hb, hrow⟩ := List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mp hi
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_or,
    Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hn
  obtain ⟨hle, hplain | ⟨hsucc, hone⟩⟩ := hn
  · obtain ⟨L, hne, hmem, hpair, hs⟩ := hrows _ _ _ hb hrow hplain
    obtain ⟨R, hr, hlast⟩ := power_rep_last hne hmem hpair hs false
    exact ⟨R, by simpa [Nat.sub_add_cancel hle] using hr, hlast⟩
  · obtain ⟨L, hne, hmem, hpair, hs⟩ := hrows _ _ _ hb hrow hone
    obtain ⟨R, hr, hlast⟩ := power_rep_last hne hmem hpair hs true
    have hsum : n - b ^ 2 - 1 + b ^ 2 + 1 = n := by omega
    exact ⟨R, by simpa [hsum] using hr, hlast⟩

private theorem powerSquareWays_ne_two {rows : List ℕ}
    (hrows : ∀ b row s : ℕ, 2 ≤ b → rows[b - 2]? = some row → row.testBit s = true →
      ∃ L : List (ℕ × ℕ), L ≠ [] ∧ (∀ p ∈ L, 2 ≤ p.1 ∧ p.1 < b ∧ 3 ≤ p.2) ∧
        L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧ (L.map (fun p => p.1 ^ p.2)).sum = s)
    {n : ℕ} (hn : (powerTripleMask (powerSquareMasks rows)).testBit n = true) : ways n ≠ 2 := by
  obtain ⟨a, b, c, x, y, z, hab, hac, hbc, hx, hx', hy, hy', hz, hz'⟩ :=
    powerTripleMask_sound (powerSquareMasks_distinct rows) hn
  obtain ⟨A, ha, hA⟩ := powerSquareMask_sound hrows hx hx'
  obtain ⟨B, hb, hB⟩ := powerSquareMask_sound hrows hy hy'
  obtain ⟨C, hc, hC⟩ := powerSquareMask_sound hrows hz hz'
  exact power_ways_ne_two ha hb hc hA hB hC hab hac hbc

private def powerRows : List ℕ := PowerPrefixBits.powerPrefixRows 238880 488

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem powerCoverage :
    powerWindowCovered (powerTripleMask (powerSquareMasks powerRows)) 3200 238880 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a393029_R1_H2_R1_H2_R1.H2 := by
  intro n hlo hhi
  apply powerSquareWays_ne_two (rows := powerRows)
  · intro b row s hb hrow hs
    exact PowerPrefixBits.powerPrefixRows_sound hb hrow hs
  · exact powerWindowCovered_sound powerCoverage (by omega) hhi
