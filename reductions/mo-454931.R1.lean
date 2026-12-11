import OMAStatements.S_mo_454931

-- Credit: @para1lel

namespace OMA.R_mo_454931_R1

open OMA.S_mo_454931

private lemma lower_succ {n : ℕ} {f : (Fin n → ℕ) → ℕ} (hf : LowerElem n f) :
    LowerElem n (fun v => f v + 1) := by
  exact LowerElem.comp _ LowerElem.succ (fun _ => f) (fun _ => hf)

private lemma lower_binary {n : ℕ} {op : (Fin 2 → ℕ) → ℕ} (hop : LowerElem 2 op)
    {a b : (Fin n → ℕ) → ℕ} (ha : LowerElem n a) (hb : LowerElem n b) :
    LowerElem n (fun v => op ![a v, b v]) := by
  refine LowerElem.comp (n := n) op hop (fun i v => ![a v, b v] i) ?_
  intro i
  fin_cases i <;> assumption

private lemma lower_sub {n : ℕ} {a b : (Fin n → ℕ) → ℕ}
    (ha : LowerElem n a) (hb : LowerElem n b) : LowerElem n (fun v => a v - b v) :=
  lower_binary LowerElem.msub ha hb

private lemma lower_mul {n : ℕ} {a b : (Fin n → ℕ) → ℕ}
    (ha : LowerElem n a) (hb : LowerElem n b) : LowerElem n (fun v => a v * b v) := by
  have hmul : LowerElem 2 (fun v => v 0 * v 1) := by
    have hs := LowerElem.sum (n := 1) (fun v => v 0) (LowerElem.proj 0)
    simpa [Finset.sum_const, nsmul_eq_mul, Nat.mul_comm] using hs
  exact lower_binary hmul ha hb

private lemma lower_add {n : ℕ} {a b : (Fin n → ℕ) → ℕ}
    (ha : LowerElem n a) (hb : LowerElem n b) : LowerElem n (fun v => a v + b v) := by
  have hOne : LowerElem n (fun _ => 1) := by
    simpa using lower_succ (lower_sub ha ha)
  convert lower_sub (lower_sub (lower_mul (lower_succ ha) (lower_succ hb)) (lower_mul ha hb)) hOne using 1
  funext v
  rw [Nat.add_mul, Nat.mul_add]
  omega

private lemma lower_min {n : ℕ} {a b : (Fin n → ℕ) → ℕ}
    (ha : LowerElem n a) (hb : LowerElem n b) : LowerElem n (fun v => min (a v) (b v)) := by
  convert lower_sub ha (lower_sub ha hb) using 1
  funext v
  omega

private lemma lower_init {n : ℕ} {f : (Fin n → ℕ) → ℕ} (hf : LowerElem n f) :
    LowerElem (n + 1) (fun v => f (Fin.init v)) :=
  LowerElem.comp _ hf (fun i v => v i.castSucc) (fun i => LowerElem.proj i.castSucc)

private lemma lower_snoc_comp {n m : ℕ} {f : (Fin (m + 1) → ℕ) → ℕ}
    (hf : LowerElem (m + 1) f) {a : (Fin n → ℕ) → Fin m → ℕ}
    (ha : ∀ i, LowerElem n (fun v => a v i)) {b : (Fin n → ℕ) → ℕ} (hb : LowerElem n b) :
    LowerElem n (fun v => f (Fin.snoc (a v) (b v))) := by
  refine LowerElem.comp (n := n) (m := m + 1) f hf
    (fun i v => @Fin.snoc m (fun _ => ℕ) (a v) (b v) i) ?_
  intro i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simpa only [Fin.snoc_last] using hb
  · simpa only [Fin.snoc_castSucc] using ha k

private lemma lower_extend_bound {n : ℕ} {j : (Fin (n + 1) → ℕ) → ℕ}
    (hj : LowerElem (n + 1) j) :
    LowerElem (n + 1) (fun v => ∑ i ∈ Finset.range (v (Fin.last n) + 1),
      j (Fin.snoc (Fin.init v) i)) := by
  have hSum := LowerElem.sum j hj
  simpa only [Fin.snoc_last, Fin.snoc_castSucc] using
    lower_snoc_comp hSum (a := Fin.init) (fun i => LowerElem.proj i.castSucc)
      (lower_succ (LowerElem.proj (Fin.last n)))

/-- Iteration of a time-independent transition on a bounded state interval,
with initial state and interval depending on the parameters alone. -/
def H1 : Prop :=
  ∀ (n : ℕ) (start bound : (Fin n → ℕ) → ℕ) (step : (Fin (n + 1) → ℕ) → ℕ),
    LowerElem n start → LowerElem n bound → LowerElem (n + 1) step →
    (∀ u, start u ≤ bound u) → (∀ u q, q ≤ bound u → step (Fin.snoc u q) ≤ bound u) →
    LowerElem (n + 1) (fun v =>
      (fun q => step (Fin.snoc (Fin.init v) q))^[v (Fin.last n)] (start (Fin.init v)))

/-- The two projections from the quotient-remainder encoding with positive radix. -/
def H2 : Prop :=
  LowerElem 2 (fun v => v 0 / (v 1 + 1)) ∧ LowerElem 2 (fun v => v 0 % (v 1 + 1))

set_option maxHeartbeats 700000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_454931.main := by
  intro hIter ⟨hDiv, hMod⟩ n g h j f hg hh hj hStart hStep hBound
  let B (v : Fin (n + 1) → ℕ) := ∑ i ∈ Finset.range (v (Fin.last n) + 1), j (Fin.snoc (Fin.init v) i)
  let cap (v : Fin (n + 1) → ℕ) := B v + (B v + 1) * v (Fin.last n)
  let start (v : Fin (n + 1) → ℕ) := g (Fin.init v)
  let q (v : Fin (n + 2) → ℕ) := v (Fin.last (n + 1))
  let oldB (v : Fin (n + 2) → ℕ) := B (Fin.init v)
  let time (v : Fin (n + 2) → ℕ) := q v / (oldB v + 1)
  let state (v : Fin (n + 2) → ℕ) := q v % (oldB v + 1)
  let nextState (v : Fin (n + 2) → ℕ) :=
    h (Fin.snoc (Fin.snoc (Fin.init (Fin.init v)) (time v)) (state v))
  let step (v : Fin (n + 2) → ℕ) :=
    min (nextState v + (oldB v + 1) * (time v + 1)) (cap (Fin.init v))
  have hB : LowerElem (n + 1) B := lower_extend_bound hj
  have hcap : LowerElem (n + 1) cap :=
    lower_add hB (lower_mul (lower_succ hB) (LowerElem.proj (Fin.last n)))
  have hq : LowerElem (n + 2) q := LowerElem.proj (Fin.last (n + 1))
  have hOldB : LowerElem (n + 2) oldB := lower_init hB
  have hTime : LowerElem (n + 2) time := lower_binary hDiv hq hOldB
  have hState : LowerElem (n + 2) state := lower_binary hMod hq hOldB
  have hNextState : LowerElem (n + 2) nextState := by
    apply lower_snoc_comp hh _ hState
    intro i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simpa only [Fin.snoc_last] using hTime
    · simpa only [Fin.snoc_castSucc, Fin.init, Function.comp_apply] using
        (LowerElem.proj (n := n + 2) k.castSucc.castSucc)
  have hstep : LowerElem (n + 2) step :=
    lower_min (lower_add hNextState (lower_mul (lower_succ hOldB) (lower_succ hTime))) (lower_init hcap)
  have hbound (v : Fin (n + 1) → ℕ) (t : ℕ) (ht : t ≤ v (Fin.last n)) :
      f (Fin.snoc (Fin.init v) t) ≤ B v := by
    have ht' : t ∈ Finset.range (v (Fin.last n) + 1) := Finset.mem_range.mpr (by omega)
    apply (hBound (Fin.init v) t).trans
    exact Finset.single_le_sum (f := fun i => j (Fin.snoc (Fin.init v) i)) (fun i _ => Nat.zero_le _) ht'
  have hstartBound (v : Fin (n + 1) → ℕ) : start v ≤ cap v := by
    change g (Fin.init v) ≤ B v + _
    rw [← hStart]
    exact (hbound v 0 (Nat.zero_le _)).trans (Nat.le_add_right _ _)
  have hstepBound (v : Fin (n + 1) → ℕ) (r : ℕ) : step (Fin.snoc v r) ≤ cap v := by
    simpa only [step, Fin.init_snoc] using
      (min_le_right (nextState (Fin.snoc v r) + (oldB (Fin.snoc v r) + 1) * (time (Fin.snoc v r) + 1)) (cap v))
  have hPacked := hIter (n + 1) start cap step (lower_init hg) hcap hstep hstartBound
    (fun v r _ => hstepBound v r)
  let result (v : Fin (n + 1) → ℕ) := (fun r => step (Fin.snoc v r))^[v (Fin.last n)] (start v)
  have hResult : LowerElem (n + 1) result := by
    have hSpecialized := lower_snoc_comp hPacked (a := fun v => v) (fun i => LowerElem.proj i)
      (LowerElem.proj (Fin.last n))
    simpa only [result, Fin.init_snoc, Fin.snoc_last] using hSpecialized
  have hCorrect (v : Fin (n + 1) → ℕ) : ∀ t ≤ v (Fin.last n),
      (fun r => step (Fin.snoc v r))^[t] (start v) =
        f (Fin.snoc (Fin.init v) t) + (B v + 1) * t := by
    intro t
    induction t with
    | zero => simp [start, hStart]
    | succ t ih =>
      intro ht
      rw [Function.iterate_succ_apply', ih (by omega)]
      dsimp only [step, nextState, time, state, q, oldB]
      simp only [Fin.snoc_last, Fin.init_snoc]
      have hprev : f (Fin.snoc (Fin.init v) t) < B v + 1 := by
        have := hbound v t (by omega)
        omega
      rw [Nat.add_mul_div_left _ _ (Nat.succ_pos _), Nat.div_eq_of_lt hprev, zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hprev, ← hStep]
      apply min_eq_left
      exact Nat.add_le_add (hbound v (t + 1) ht) (Nat.mul_le_mul_left _ ht)
  have hout := lower_binary hMod hResult hB
  convert hout using 1
  funext v
  change f v = result v % (B v + 1)
  dsimp only [result]
  rw [hCorrect v _ le_rfl, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hbound v _ le_rfl)), Fin.snoc_init_self]

end OMA.R_mo_454931_R1
