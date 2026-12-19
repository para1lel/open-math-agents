import OMAReductions.R_opg_p_vs_np_R1_H2_R1

-- Step opg-p-vs-np.R1.H2.R1.H3: hypothesis H3 of reduction opg-p-vs-np.R1.H2.R1
-- Credit: @para1lel

open Computability Turing StateTransition OMA.S_opg_p_vs_np

namespace OMA.R_opg_p_vs_np_R1_H2_R1.H3Proof

/-- Auxiliary Boolean stacks surrounding the embedded decision machine. -/
private inductive AuxK
  | inp
  | out
  | cnt
  | pRev
  | encRev
  | tmp
  deriving DecidableEq

private instance : Fintype AuxK where
  elems := {.inp, .out, .cnt, .pRev, .encRev, .tmp}
  complete
    | .inp => by simp
    | .out => by simp
    | .cnt => by simp
    | .pRev => by simp
    | .encRev => by simp
    | .tmp => by simp

/-- Auxiliary control labels for setup, loop orchestration, subroutine bridging, and cleanup. -/
private inductive AuxL
  | setup
  | loopCheck
  | copyP
  | restoreP
  | copyEnc
  | restoreEnc
  | afterSub
  | emitOut
  | drainEnc
  deriving DecidableEq

private instance : Fintype AuxL where
  elems := {.setup, .loopCheck, .copyP, .restoreP, .copyEnc, .restoreEnc,
            .afterSub, .emitOut, .drainEnc}
  complete
    | .setup => by simp
    | .loopCheck => by simp
    | .copyP => by simp
    | .restoreP => by simp
    | .copyEnc => by simp
    | .restoreEnc => by simp
    | .afterSub => by simp
    | .emitOut => by simp
    | .drainEnc => by simp

private abbrev liftΓ (tm : FinTM2) : AuxK ⊕ tm.K → Type
  | .inl _ => Bool
  | .inr k => tm.Γ k

/-- Lift a statement of the embedded decider so it operates solely on the `Sum.inr` stacks and
`var.1`, redirecting `halt` to `Sum.inl .afterSub`. -/
private def liftStmt (tm : FinTM2) :
    TM2.Stmt tm.Γ tm.Λ tm.σ → TM2.Stmt (liftΓ tm) (AuxL ⊕ tm.Λ) (tm.σ × Option Bool)
  | .push k f q => .push (.inr k) (fun s => f s.1) (liftStmt tm q)
  | .peek k f q => .peek (.inr k) (fun s o => (f s.1 o, s.2)) (liftStmt tm q)
  | .pop k f q => .pop (.inr k) (fun s o => (f s.1 o, s.2)) (liftStmt tm q)
  | .load a q => .load (fun s => (a s.1, s.2)) (liftStmt tm q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (liftStmt tm q₁) (liftStmt tm q₂)
  | .goto f => .goto (fun s => .inr (f s.1))
  | .halt => .goto (fun _ => .inl .afterSub)

/-- Build the stack map from six auxiliary Boolean stacks and an inner stack map. -/
private def mkStk (tm : FinTM2)
    (sInp sOut sCnt sPRev sEncRev sTmp : List Bool)
    (sub : ∀ k, List (tm.Γ k)) : ∀ k', List (liftΓ tm k')
  | .inl .inp => sInp
  | .inl .out => sOut
  | .inl .cnt => sCnt
  | .inl .pRev => sPRev
  | .inl .encRev => sEncRev
  | .inl .tmp => sTmp
  | .inr k => sub k

private lemma update_mkStk_inr (tm : FinTM2)
    (sInp sOut sCnt sPRev sEncRev sTmp : List Bool)
    (sub : ∀ k, List (tm.Γ k)) (k : tm.K) (xs : List (tm.Γ k)) :
    Function.update (mkStk tm sInp sOut sCnt sPRev sEncRev sTmp sub) (.inr k) xs =
      mkStk tm sInp sOut sCnt sPRev sEncRev sTmp (Function.update sub k xs) := by
  funext k'
  cases k' with
  | inl a =>
    rw [Function.update_of_ne (by simp)]
    cases a <;> rfl
  | inr j =>
    by_cases h : j = k
    · subst h
      rw [Function.update_self]
      dsimp only [mkStk]
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simp [h])]
      dsimp only [mkStk]
      rw [Function.update_of_ne h]

private lemma update_mkStk_inp (tm : FinTM2) (a b c d e f xs : List Bool)
    (sub : ∀ k, List (tm.Γ k)) :
    Function.update (mkStk tm a b c d e f sub) (.inl .inp) xs = mkStk tm xs b c d e f sub := by
  funext k'; cases k' with
  | inl x => cases x <;> simp [mkStk]
  | inr _ => simp [mkStk]

private lemma update_mkStk_out (tm : FinTM2) (a b c d e f xs : List Bool)
    (sub : ∀ k, List (tm.Γ k)) :
    Function.update (mkStk tm a b c d e f sub) (.inl .out) xs = mkStk tm a xs c d e f sub := by
  funext k'; cases k' with
  | inl x => cases x <;> simp [mkStk]
  | inr _ => simp [mkStk]

private lemma update_mkStk_cnt (tm : FinTM2) (a b c d e f xs : List Bool)
    (sub : ∀ k, List (tm.Γ k)) :
    Function.update (mkStk tm a b c d e f sub) (.inl .cnt) xs = mkStk tm a b xs d e f sub := by
  funext k'; cases k' with
  | inl x => cases x <;> simp [mkStk]
  | inr _ => simp [mkStk]

private lemma update_mkStk_pRev (tm : FinTM2) (a b c d e f xs : List Bool)
    (sub : ∀ k, List (tm.Γ k)) :
    Function.update (mkStk tm a b c d e f sub) (.inl .pRev) xs = mkStk tm a b c xs e f sub := by
  funext k'; cases k' with
  | inl x => cases x <;> simp [mkStk]
  | inr _ => simp [mkStk]

private lemma update_mkStk_encRev (tm : FinTM2) (a b c d e f xs : List Bool)
    (sub : ∀ k, List (tm.Γ k)) :
    Function.update (mkStk tm a b c d e f sub) (.inl .encRev) xs = mkStk tm a b c d xs f sub := by
  funext k'; cases k' with
  | inl x => cases x <;> simp [mkStk]
  | inr _ => simp [mkStk]

private lemma update_mkStk_tmp (tm : FinTM2) (a b c d e f xs : List Bool)
    (sub : ∀ k, List (tm.Γ k)) :
    Function.update (mkStk tm a b c d e f sub) (.inl .tmp) xs = mkStk tm a b c d e xs sub := by
  funext k'; cases k' with
  | inl x => cases x <;> simp [mkStk]
  | inr _ => simp [mkStk]

/-- The iterative prefix-generation `FinTM2` wrapping a polynomial-time decider `c`. -/
private abbrev iterTM {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime id encodeBool D) : FinTM2 where
  K := AuxK ⊕ c.tm.K
  kDecidableEq := inferInstance
  kFin := @instFintypeSum AuxK c.tm.K inferInstance c.tm.kFin
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := liftΓ c.tm
  Λ := AuxL ⊕ c.tm.Λ
  main := .inl .setup
  ΛFin := @instFintypeSum AuxL c.tm.Λ inferInstance c.tm.ΛFin
  σ := c.tm.σ × Option Bool
  initialState := (c.tm.initialState, none)
  σFin := @instFintypeProd c.tm.σ (Option Bool) c.tm.σFin inferInstance
  Γk₀Fin := inferInstance
  m
    | .inr l => liftStmt c.tm (c.tm.m l)
    | .inl .setup =>
        .pop (.inl .inp) (fun s o => (s.1, o)) <|
        .branch (fun s => s.2.isSome)
          (.push (.inl .cnt) (fun _ => true) <|
           .push (.inl .encRev) (fun _ => true) <|
           .push (.inl .encRev) (fun s => s.2.getD false) <|
           .load (fun s => (s.1, none)) <|
           .goto (fun _ => .inl .setup))
          (.push (.inl .encRev) (fun _ => false) <|
           .load (fun s => (s.1, none)) <|
           .goto (fun _ => .inl .loopCheck))
    | .inl .loopCheck =>
        .pop (.inl .cnt) (fun s o => (s.1, o)) <|
        .branch (fun s => s.2.isSome)
          (.load (fun s => (s.1, none)) <| .goto (fun _ => .inl .copyP))
          (.load (fun s => (s.1, none)) <| .goto (fun _ => .inl .emitOut))
    | .inl .copyP =>
        .pop (.inl .pRev) (fun s o => (s.1, o)) <|
        .branch (fun s => s.2.isSome)
          (.push (.inl .tmp) (fun s => s.2.getD false) <|
           .push (.inr c.tm.k₀) (fun s => c.inputAlphabet.invFun (s.2.getD false)) <|
           .load (fun s => (s.1, none)) <|
           .goto (fun _ => .inl .copyP))
          (.load (fun s => (s.1, none)) <| .goto (fun _ => .inl .restoreP))
    | .inl .restoreP =>
        .pop (.inl .tmp) (fun s o => (s.1, o)) <|
        .branch (fun s => s.2.isSome)
          (.push (.inl .pRev) (fun s => s.2.getD false) <|
           .load (fun s => (s.1, none)) <|
           .goto (fun _ => .inl .restoreP))
          (.load (fun s => (s.1, none)) <| .goto (fun _ => .inl .copyEnc))
    | .inl .copyEnc =>
        .pop (.inl .encRev) (fun s o => (s.1, o)) <|
        .branch (fun s => s.2.isSome)
          (.push (.inl .tmp) (fun s => s.2.getD false) <|
           .push (.inr c.tm.k₀) (fun s => c.inputAlphabet.invFun (s.2.getD false)) <|
           .load (fun s => (s.1, none)) <|
           .goto (fun _ => .inl .copyEnc))
          (.load (fun s => (s.1, none)) <| .goto (fun _ => .inl .restoreEnc))
    | .inl .restoreEnc =>
        .pop (.inl .tmp) (fun s o => (s.1, o)) <|
        .branch (fun s => s.2.isSome)
          (.push (.inl .encRev) (fun s => s.2.getD false) <|
           .load (fun s => (s.1, none)) <|
           .goto (fun _ => .inl .restoreEnc))
          (.load (fun s => (s.1, none)) <| .goto (fun _ => .inr c.tm.main))
    | .inl .afterSub =>
        .pop (.inr c.tm.k₁) (fun s o => (s.1, o.map c.outputAlphabet)) <|
        .push (.inl .pRev) (fun s => s.2.getD false) <|
        .load (fun _ => (c.tm.initialState, none)) <|
        .goto (fun _ => .inl .loopCheck)
    | .inl .emitOut =>
        .pop (.inl .pRev) (fun s o => (s.1, o)) <|
        .branch (fun s => s.2.isSome)
          (.push (.inl .out) (fun s => s.2.getD false) <|
           .load (fun s => (s.1, none)) <|
           .goto (fun _ => .inl .emitOut))
          (.load (fun s => (s.1, none)) <| .goto (fun _ => .inl .drainEnc))
    | .inl .drainEnc =>
        .pop (.inl .encRev) (fun s o => (s.1, o)) <|
        .branch (fun s => s.2.isSome)
          (.load (fun s => (s.1, none)) <| .goto (fun _ => .inl .drainEnc))
          (.load (fun _ => (c.tm.initialState, none)) <| .halt)

private def emptySub (tm : FinTM2) : ∀ k, List (tm.Γ k) := fun _ => []

private def auxCfg {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime id encodeBool D)
    (l : AuxL) (a b cnt pRev encRev tmp : List Bool)
    (sub : ∀ k, List (c.tm.Γ k)) : (iterTM c).Cfg :=
  ⟨some (.inl l), (c.tm.initialState, none), mkStk c.tm a b cnt pRev encRev tmp sub⟩

private def liftCfg {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime id encodeBool D)
    (a b cnt pRev encRev tmp : List Bool) (cfg : c.tm.Cfg) : (iterTM c).Cfg where
  l := some (match cfg.l with | some l => .inr l | none => .inl .afterSub)
  var := (cfg.var, none)
  stk := mkStk c.tm a b cnt pRev encRev tmp cfg.stk

private lemma evals_succ {α : Type*} {f : α → Option α} {a a' : α} {b : Option α} {k : ℕ}
    (h1 : f a = some a') (h2 : (flip bind f)^[k] (some a') = b) :
    (flip bind f)^[k + 1] (some a) = b := by
  rw [Function.iterate_succ_apply]
  change (flip bind f)^[k] (f a) = b
  rw [h1, h2]

private lemma evals_trans {α : Type*} {f : α → Option α} {a b c : α} {k₁ k₂ : ℕ}
    (h1 : (flip bind f)^[k₁] (some a) = some b)
    (h2 : (flip bind f)^[k₂] (some b) = some c) :
    (flip bind f)^[k₁ + k₂] (some a) = some c := by
  rw [Nat.add_comm, Function.iterate_add_apply, h1, h2]

private lemma iterate_flip_bind_none {α : Type*} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private lemma stepAux_liftStmt {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime id encodeBool D)
    (a b cnt pRev encRev tmp : List Bool)
    (q : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ) (v : c.tm.σ) (S : ∀ k, List (c.tm.Γ k)) :
    TM2.stepAux (liftStmt c.tm q) (v, none) (mkStk c.tm a b cnt pRev encRev tmp S) =
      liftCfg c a b cnt pRev encRev tmp (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux, mkStk]
    rw [update_mkStk_inr]
    exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux, mkStk]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux, mkStk]
    rw [update_mkStk_inr]
    exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load f q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux]
    cases hf : f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f =>
    rfl
  | halt =>
    rfl

private lemma step_liftCfg {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime id encodeBool D)
    (a b cnt pRev encRev tmp : List Bool)
    {cfg cfg' : c.tm.Cfg} (h : c.tm.step cfg = some cfg') :
    (iterTM c).step (liftCfg c a b cnt pRev encRev tmp cfg) =
      some (liftCfg c a b cnt pRev encRev tmp cfg') := by
  cases cfg with
  | mk l v S =>
    cases l with
    | none => simp [FinTM2.step, TM2.step] at h
    | some l =>
      simp only [FinTM2.step, TM2.step] at h
      cases h
      exact congrArg some (stepAux_liftStmt c a b cnt pRev encRev tmp (c.tm.m l) v S)

private lemma iterate_liftCfg {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime id encodeBool D)
    (a b cnt pRev encRev tmp : List Bool)
    (n : ℕ) {cfg cfg' : c.tm.Cfg}
    (h : (flip bind c.tm.step)^[n] (some cfg) = some cfg') :
    (flip bind (iterTM c).step)^[n] (some (liftCfg c a b cnt pRev encRev tmp cfg)) =
      some (liftCfg c a b cnt pRev encRev tmp cfg') := by
  induction n generalizing cfg with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h ⊢
    rw [h]
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind c.tm.step)^[n] (c.tm.step cfg) = some cfg' at h
    cases hstep : c.tm.step cfg with
    | none =>
      rw [hstep, iterate_flip_bind_none] at h
      cases h
    | some cfg₁ =>
      rw [hstep] at h
      change (flip bind (iterTM c).step)^[n]
        ((iterTM c).step (liftCfg c a b cnt pRev encRev tmp cfg)) = _
      rw [step_liftCfg c a b cnt pRev encRev tmp hstep]
      exact ih h

private lemma initList_iterTM {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime id encodeBool D) (y : List Bool) :
    initList (iterTM c) y = auxCfg c .setup y [] [] [] [] [] (emptySub c.tm) := by
  simp only [initList, auxCfg]
  congr 1
  funext k'
  cases k' with
  | inl a => cases a <;> rfl
  | inr k => rfl

private lemma haltList_iterTM {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime id encodeBool D) (out : List Bool) :
    haltList (iterTM c) out =
      ⟨none, (c.tm.initialState, none), mkStk c.tm [] out [] [] [] [] (emptySub c.tm)⟩ := by
  simp only [haltList]
  congr 1
  funext k'
  cases k' with
  | inl a => cases a <;> rfl
  | inr k => rfl

private lemma setup_evals {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime id encodeBool D) (xs cs es : List Bool) :
    (flip bind (iterTM c).step)^[xs.length + 1]
      (some (auxCfg c .setup xs [] cs [] es [] (emptySub c.tm))) =
      some (auxCfg c .loopCheck [] [] (List.replicate xs.length true ++ cs) []
        ((encodeBitsWithEnd xs).reverse ++ es) [] (emptySub c.tm)) := by
  induction xs generalizing cs es with
  | nil =>
    refine evals_succ ?_ rfl
    simp only [FinTM2.step, TM2.step, auxCfg, iterTM, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_mkStk_inp, update_mkStk_encRev]
    rfl
  | cons b rest ih =>
    have hstep : (iterTM c).step (auxCfg c .setup (b :: rest) [] cs [] es [] (emptySub c.tm)) =
        some (auxCfg c .setup rest [] (true :: cs) [] (b :: true :: es) [] (emptySub c.tm)) := by
      simp only [FinTM2.step, TM2.step, auxCfg, iterTM, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        update_mkStk_inp, update_mkStk_cnt, update_mkStk_encRev]
      rfl
    have hlen : (b :: rest).length + 1 = (rest.length + 1) + 1 := by simp
    rw [hlen]
    refine evals_succ hstep ?_
    have hih := ih (true :: cs) (b :: true :: es)
    have hcnt : List.replicate rest.length true ++ true :: cs =
        List.replicate (b :: rest).length true ++ cs := by
      simp [List.replicate_succ', List.append_assoc]
    have henc : (encodeBitsWithEnd rest).reverse ++ b :: true :: es =
        (encodeBitsWithEnd (b :: rest)).reverse ++ es := by
      simp [encodeBitsWithEnd, List.reverse_cons, List.append_assoc]
    rw [hcnt, henc] at hih
    exact hih

private lemma copyP_evals {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime id encodeBool D)
    (cnt encRev xs ts : List Bool) (sub : ∀ k, List (c.tm.Γ k)) :
    (flip bind (iterTM c).step)^[xs.length + 1]
      (some (auxCfg c .copyP [] [] cnt xs encRev ts sub)) =
      some (auxCfg c .restoreP [] [] cnt [] encRev (xs.reverse ++ ts)
        (Function.update sub c.tm.k₀ (xs.reverse.map c.inputAlphabet.invFun ++ sub c.tm.k₀))) := by
  induction xs generalizing ts sub with
  | nil =>
    refine evals_succ ?_ rfl
    simp only [FinTM2.step, TM2.step, auxCfg, iterTM, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_mkStk_pRev, List.reverse_nil, List.nil_append, List.map_nil, Function.update_eq_self]
    rfl
  | cons b rest ih =>
    have hstep : (iterTM c).step (auxCfg c .copyP [] [] cnt (b :: rest) encRev ts sub) =
        some (auxCfg c .copyP [] [] cnt rest encRev (b :: ts)
          (Function.update sub c.tm.k₀ (c.inputAlphabet.invFun b :: sub c.tm.k₀))) := by
      simp only [FinTM2.step, TM2.step, auxCfg, iterTM, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        update_mkStk_pRev, update_mkStk_tmp, update_mkStk_inr]
      rfl
    have hlen : (b :: rest).length + 1 = (rest.length + 1) + 1 := by simp
    rw [hlen]
    refine evals_succ hstep ?_
    have hih := ih (b :: ts) (Function.update sub c.tm.k₀ (c.inputAlphabet.invFun b :: sub c.tm.k₀))
    simp only [Function.update_self, Function.update_idem, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.map_append, List.map_cons, List.map_nil] at hih ⊢
    exact hih

private lemma restoreP_evals {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime id encodeBool D)
    (cnt pRev encRev xs : List Bool) (sub : ∀ k, List (c.tm.Γ k)) :
    (flip bind (iterTM c).step)^[xs.length + 1]
      (some (auxCfg c .restoreP [] [] cnt pRev encRev xs sub)) =
      some (auxCfg c .copyEnc [] [] cnt (xs.reverse ++ pRev) encRev [] sub) := by
  induction xs generalizing pRev with
  | nil =>
    refine evals_succ ?_ rfl
    simp only [FinTM2.step, TM2.step, auxCfg, iterTM, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_mkStk_tmp, List.reverse_nil, List.nil_append]
    rfl
  | cons b rest ih =>
    have hstep : (iterTM c).step (auxCfg c .restoreP [] [] cnt pRev encRev (b :: rest) sub) =
        some (auxCfg c .restoreP [] [] cnt (b :: pRev) encRev rest sub) := by
      simp only [FinTM2.step, TM2.step, auxCfg, iterTM, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        update_mkStk_tmp, update_mkStk_pRev]
      rfl
    have hlen : (b :: rest).length + 1 = (rest.length + 1) + 1 := by simp
    rw [hlen]
    refine evals_succ hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: pRev)

private lemma copyEnc_evals {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime id encodeBool D)
    (cnt pRev xs ts : List Bool) (sub : ∀ k, List (c.tm.Γ k)) :
    (flip bind (iterTM c).step)^[xs.length + 1]
      (some (auxCfg c .copyEnc [] [] cnt pRev xs ts sub)) =
      some (auxCfg c .restoreEnc [] [] cnt pRev [] (xs.reverse ++ ts)
        (Function.update sub c.tm.k₀ (xs.reverse.map c.inputAlphabet.invFun ++ sub c.tm.k₀))) := by
  induction xs generalizing ts sub with
  | nil =>
    refine evals_succ ?_ rfl
    simp only [FinTM2.step, TM2.step, auxCfg, iterTM, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_mkStk_encRev, List.reverse_nil, List.nil_append, List.map_nil, Function.update_eq_self]
    rfl
  | cons b rest ih =>
    have hstep : (iterTM c).step (auxCfg c .copyEnc [] [] cnt pRev (b :: rest) ts sub) =
        some (auxCfg c .copyEnc [] [] cnt pRev rest (b :: ts)
          (Function.update sub c.tm.k₀ (c.inputAlphabet.invFun b :: sub c.tm.k₀))) := by
      simp only [FinTM2.step, TM2.step, auxCfg, iterTM, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        update_mkStk_encRev, update_mkStk_tmp, update_mkStk_inr]
      rfl
    have hlen : (b :: rest).length + 1 = (rest.length + 1) + 1 := by simp
    rw [hlen]
    refine evals_succ hstep ?_
    have hih := ih (b :: ts) (Function.update sub c.tm.k₀ (c.inputAlphabet.invFun b :: sub c.tm.k₀))
    simp only [Function.update_self, Function.update_idem, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.map_append, List.map_cons, List.map_nil] at hih ⊢
    exact hih

private lemma restoreEnc_evals {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime id encodeBool D)
    (cnt pRev encRev xs : List Bool) (sub : ∀ k, List (c.tm.Γ k)) :
    (flip bind (iterTM c).step)^[xs.length + 1]
      (some (auxCfg c .restoreEnc [] [] cnt pRev encRev xs sub)) =
      some ⟨some (.inr c.tm.main), (c.tm.initialState, none),
        mkStk c.tm [] [] cnt pRev (xs.reverse ++ encRev) [] sub⟩ := by
  induction xs generalizing encRev with
  | nil =>
    refine evals_succ ?_ rfl
    simp only [FinTM2.step, TM2.step, auxCfg, iterTM, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_mkStk_tmp, List.reverse_nil, List.nil_append]
    rfl
  | cons b rest ih =>
    have hstep : (iterTM c).step (auxCfg c .restoreEnc [] [] cnt pRev encRev (b :: rest) sub) =
        some (auxCfg c .restoreEnc [] [] cnt pRev (b :: encRev) rest sub) := by
      simp only [FinTM2.step, TM2.step, auxCfg, iterTM, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        update_mkStk_tmp, update_mkStk_encRev]
      rfl
    have hlen : (b :: rest).length + 1 = (rest.length + 1) + 1 := by simp
    rw [hlen]
    refine evals_succ hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: encRev)

private lemma emitOut_evals {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime id encodeBool D) (out xs encRev : List Bool) :
    (flip bind (iterTM c).step)^[xs.length + 1]
      (some (auxCfg c .emitOut [] out [] xs encRev [] (emptySub c.tm))) =
      some (auxCfg c .drainEnc [] (xs.reverse ++ out) [] [] encRev [] (emptySub c.tm)) := by
  induction xs generalizing out with
  | nil =>
    refine evals_succ ?_ rfl
    simp only [FinTM2.step, TM2.step, auxCfg, iterTM, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_mkStk_pRev, List.reverse_nil, List.nil_append]
    rfl
  | cons b rest ih =>
    have hstep : (iterTM c).step (auxCfg c .emitOut [] out [] (b :: rest) encRev [] (emptySub c.tm)) =
        some (auxCfg c .emitOut [] (b :: out) [] rest encRev [] (emptySub c.tm)) := by
      simp only [FinTM2.step, TM2.step, auxCfg, iterTM, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        update_mkStk_pRev, update_mkStk_out]
      rfl
    have hlen : (b :: rest).length + 1 = (rest.length + 1) + 1 := by simp
    rw [hlen]
    refine evals_succ hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: out)

private lemma drainEnc_evals {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime id encodeBool D) (out xs : List Bool) :
    (flip bind (iterTM c).step)^[xs.length + 1]
      (some (auxCfg c .drainEnc [] out [] [] xs [] (emptySub c.tm))) =
      some (haltList (iterTM c) out) := by
  induction xs with
  | nil =>
    refine evals_succ ?_ rfl
    rw [haltList_iterTM]
    simp only [FinTM2.step, TM2.step, auxCfg, iterTM, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_mkStk_encRev]
    rfl
  | cons b rest ih =>
    have hstep : (iterTM c).step (auxCfg c .drainEnc [] out [] [] (b :: rest) [] (emptySub c.tm)) =
        some (auxCfg c .drainEnc [] out [] [] rest [] (emptySub c.tm)) := by
      simp only [FinTM2.step, TM2.step, auxCfg, iterTM, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        update_mkStk_encRev]
      rfl
    have hlen : (b :: rest).length + 1 = (rest.length + 1) + 1 := by simp
    rw [hlen]
    exact evals_succ hstep ih

private lemma update_emptySub_eq_initStk (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    Function.update (emptySub tm) tm.k₀ s = (initList tm s).stk := by
  funext k
  by_cases h : k = tm.k₀
  · subst h
    simp [initList]
  · simp [initList, emptySub, h]

private lemma haltList_stk_self (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk tm.k₁ = s := by
  dsimp only [haltList]
  rw [dif_pos rfl]
  rfl

private lemma haltList_stk_ne (tm : FinTM2) (s : List (tm.Γ tm.k₁)) {k : tm.K} (hk : k ≠ tm.k₁) :
    (haltList tm s).stk k = [] := by
  dsimp only [haltList]
  rw [dif_neg hk]

private lemma step_afterSub {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime id encodeBool D)
    (cnt pRev encRev : List Bool) (r : Bool) :
    (iterTM c).step
        (liftCfg c [] [] cnt pRev encRev [] (haltList c.tm [c.outputAlphabet.invFun r])) =
      some (auxCfg c .loopCheck [] [] cnt (r :: pRev) encRev [] (emptySub c.tm)) := by
  have hr : c.outputAlphabet (c.outputAlphabet.invFun r) = r := c.outputAlphabet.right_inv r
  have hempty :
      Function.update (haltList c.tm [c.outputAlphabet.invFun r]).stk c.tm.k₁ [] =
        emptySub c.tm := by
    funext k
    by_cases hk : k = c.tm.k₁
    · subst hk; simp [emptySub]
    · rw [Function.update_of_ne hk, haltList_stk_ne c.tm _ hk]; rfl
  change some (TM2.stepAux ((iterTM c).m (.inl .afterSub)) (c.tm.initialState, none)
    (mkStk c.tm [] [] cnt pRev encRev [] (haltList c.tm [c.outputAlphabet.invFun r]).stk)) =
      some (auxCfg c .loopCheck [] [] cnt (r :: pRev) encRev [] (emptySub c.tm))
  congr 1
  simp only [iterTM, TM2.stepAux, mkStk, haltList_stk_self, List.head?_cons, List.tail_cons,
    Option.map_some, hr, Option.getD_some, update_mkStk_inr, hempty, update_mkStk_pRev, auxCfg]

private lemma encodeBitsWithEnd_length (y : List Bool) :
    (encodeBitsWithEnd y).length = 2 * y.length + 1 := by
  induction y with
  | nil => rfl
  | cons b rest ih => simp [encodeBitsWithEnd, ih]; omega

private lemma eval_mono (q : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add h₁ h₂
  | monomial n a₀ =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left a₀ (Nat.pow_le_pow_left hab n)

/-- One full iteration of the loop: given `true :: rest` on `cnt`, appends `D (encodeBitPair (y, p))`
to `p` (stored in reverse on `pRev`) in at most `6 * y.length + 8 + c.time.eval (3 * y.length + 1)`
steps when `p.length ≤ y.length`. -/
private lemma one_iter_evals {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime id encodeBool D)
    (y p cnt : List Bool) (hp : p.length ≤ y.length) :
    ∃ s : ℕ, s ≤ 6 * y.length + 8 + c.time.eval (3 * y.length + 1) ∧
      (flip bind (iterTM c).step)^[s]
        (some (auxCfg c .loopCheck [] [] (true :: cnt) p.reverse
          (encodeBitsWithEnd y).reverse [] (emptySub c.tm))) =
      some (auxCfg c .loopCheck [] [] cnt (p ++ [D (encodeBitPair (y, p))]).reverse
        (encodeBitsWithEnd y).reverse [] (emptySub c.tm)) := by
  let q := encodeBitPair (y, p)
  have hrun := c.outputsFun q
  have hstep1 : (iterTM c).step
      (auxCfg c .loopCheck [] [] (true :: cnt) p.reverse
        (encodeBitsWithEnd y).reverse [] (emptySub c.tm)) =
      some (auxCfg c .copyP [] [] cnt p.reverse
        (encodeBitsWithEnd y).reverse [] (emptySub c.tm)) := by
    simp only [FinTM2.step, TM2.step, auxCfg, iterTM, TM2.stepAux, mkStk,
      List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, update_mkStk_cnt]
    rfl
  have h2 := copyP_evals c cnt (encodeBitsWithEnd y).reverse p.reverse [] (emptySub c.tm)
  simp only [List.reverse_reverse, List.append_nil, emptySub] at h2
  have h3 := restoreP_evals c cnt [] (encodeBitsWithEnd y).reverse p
    (Function.update (emptySub c.tm) c.tm.k₀ (p.map c.inputAlphabet.invFun))
  simp only [List.append_nil] at h3
  have h4 := copyEnc_evals c cnt p.reverse (encodeBitsWithEnd y).reverse []
    (Function.update (emptySub c.tm) c.tm.k₀ (p.map c.inputAlphabet.invFun))
  simp only [List.reverse_reverse, List.append_nil, Function.update_self, Function.update_idem,
    ← List.map_append] at h4
  have h5 := restoreEnc_evals c cnt p.reverse [] (encodeBitsWithEnd y)
    (Function.update (emptySub c.tm) c.tm.k₀ (q.map c.inputAlphabet.invFun))
  simp only [List.append_nil] at h5
  have hinitEq :
      (⟨some (.inr c.tm.main), (c.tm.initialState, none),
          mkStk c.tm [] [] cnt p.reverse (encodeBitsWithEnd y).reverse []
            (Function.update (emptySub c.tm) c.tm.k₀ (q.map c.inputAlphabet.invFun))⟩ :
          (iterTM c).Cfg) =
        liftCfg c [] [] cnt p.reverse (encodeBitsWithEnd y).reverse []
          (initList c.tm (q.map c.inputAlphabet.invFun)) := by
    rw [update_emptySub_eq_initStk]
    rfl
  rw [hinitEq] at h5
  have h6 := iterate_liftCfg c [] [] cnt p.reverse (encodeBitsWithEnd y).reverse []
    hrun.steps hrun.evals_in_steps
  have hout : List.map c.outputAlphabet.invFun (encodeBool (D q)) =
      [c.outputAlphabet.invFun (D q)] := rfl
  simp only [id_eq, hout] at h6
  have h7 := step_afterSub c cnt p.reverse (encodeBitsWithEnd y).reverse (D q)
  have hev1 : (flip bind (iterTM c).step)^[1]
      (some (auxCfg c .loopCheck [] [] (true :: cnt) p.reverse
        (encodeBitsWithEnd y).reverse [] (emptySub c.tm))) =
      some (auxCfg c .copyP [] [] cnt p.reverse
        (encodeBitsWithEnd y).reverse [] (emptySub c.tm)) :=
    evals_succ hstep1 rfl
  have hev7 : (flip bind (iterTM c).step)^[1]
      (some (liftCfg c [] [] cnt p.reverse (encodeBitsWithEnd y).reverse []
        (haltList c.tm [c.outputAlphabet.invFun (D q)]))) =
      some (auxCfg c .loopCheck [] [] cnt (D q :: p.reverse)
        (encodeBitsWithEnd y).reverse [] (emptySub c.tm)) :=
    evals_succ h7 rfl
  have hcomb :=
    evals_trans (evals_trans (evals_trans (evals_trans (evals_trans (evals_trans hev1 h2) h3) h4) h5) h6) hev7
  have hrev : D q :: p.reverse = (p ++ [D q]).reverse := by
    simp [List.reverse_append]
  rw [hrev] at hcomb
  refine ⟨_, ?_, hcomb⟩
  have hqlen : q.length ≤ 3 * y.length + 1 := by
    simp only [q, encodeBitPair, List.length_append, encodeBitsWithEnd_length]
    omega
  have hsteps : hrun.steps ≤ c.time.eval (3 * y.length + 1) :=
    hrun.steps_le_m.trans (eval_mono c.time hqlen)
  have henclen : (encodeBitsWithEnd y).length = 2 * y.length + 1 := encodeBitsWithEnd_length y
  simp only [List.length_reverse, henclen]
  omega

/-- Inductive loop bound for `m` remaining iterations starting from prefix `p`. -/
private lemma loop_evals {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime id encodeBool D)
    (y : List Bool) (m : ℕ) :
    ∀ p : List Bool, p.length + m ≤ y.length →
      ∃ s : ℕ, s ≤ m * (6 * y.length + 8 + c.time.eval (3 * y.length + 1)) ∧
        (flip bind (iterTM c).step)^[s]
          (some (auxCfg c .loopCheck [] [] (List.replicate m true) p.reverse
            (encodeBitsWithEnd y).reverse [] (emptySub c.tm))) =
        some (auxCfg c .loopCheck [] [] []
          ((fun q : List Bool => q ++ [D (encodeBitPair (y, q))])^[m] p).reverse
          (encodeBitsWithEnd y).reverse [] (emptySub c.tm)) := by
  induction m with
  | zero =>
    intro p _
    exact ⟨0, by simp, rfl⟩
  | succ m ih =>
    intro p hp
    obtain ⟨s₁, hs₁, hev₁⟩ :=
      one_iter_evals c y p (List.replicate m true) (by omega)
    let p' := p ++ [D (encodeBitPair (y, p))]
    have hp' : p'.length + m ≤ y.length := by
      simp only [p', List.length_append, List.length_singleton]
      omega
    obtain ⟨s₂, hs₂, hev₂⟩ := ih p' hp'
    refine ⟨s₁ + s₂, ?_, ?_⟩
    · rw [Nat.succ_mul]
      omega
    · have hrep : List.replicate (m + 1) true = true :: List.replicate m true := rfl
      rw [hrep, Function.iterate_succ_apply]
      exact evals_trans hev₁ hev₂

private lemma iter_length (next : List Bool → Bool) (n : ℕ) :
    ((fun p => p ++ [next p])^[n] []).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', ih]

end OMA.R_opg_p_vs_np_R1_H2_R1.H3Proof

theorem OMA.solution : OMA.R_opg_p_vs_np_R1_H2_R1.H3 := by
  intro D ⟨c⟩
  let poly : Polynomial ℕ :=
    Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 12 * Polynomial.X + Polynomial.C 5 +
      Polynomial.X * c.time.comp (Polynomial.C 3 * Polynomial.X + Polynomial.C 1)
  refine ⟨{
    tm := OMA.R_opg_p_vs_np_R1_H2_R1.H3Proof.iterTM c
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := poly
    outputsFun := fun y => ?_
  }⟩
  let out := (fun p : List Bool => p ++ [D (encodeBitPair (y, p))])^[y.length] []
  have hsetup := OMA.R_opg_p_vs_np_R1_H2_R1.H3Proof.setup_evals c y [] []
  simp only [List.append_nil] at hsetup
  have hloopEx :=
    OMA.R_opg_p_vs_np_R1_H2_R1.H3Proof.loop_evals c y y.length [] (by simp)
  let sLoop := Classical.choose hloopEx
  have hloopSpec := Classical.choose_spec hloopEx
  have hsLoop := hloopSpec.1
  have hloop := hloopSpec.2
  have hexitStep :
      (OMA.R_opg_p_vs_np_R1_H2_R1.H3Proof.iterTM c).step
        (OMA.R_opg_p_vs_np_R1_H2_R1.H3Proof.auxCfg c .loopCheck [] [] [] out.reverse
          (encodeBitsWithEnd y).reverse []
          (OMA.R_opg_p_vs_np_R1_H2_R1.H3Proof.emptySub c.tm)) =
      some (OMA.R_opg_p_vs_np_R1_H2_R1.H3Proof.auxCfg c .emitOut [] [] [] out.reverse
        (encodeBitsWithEnd y).reverse []
        (OMA.R_opg_p_vs_np_R1_H2_R1.H3Proof.emptySub c.tm)) := by
    simp only [FinTM2.step, TM2.step, OMA.R_opg_p_vs_np_R1_H2_R1.H3Proof.auxCfg,
      OMA.R_opg_p_vs_np_R1_H2_R1.H3Proof.iterTM, TM2.stepAux,
      OMA.R_opg_p_vs_np_R1_H2_R1.H3Proof.mkStk, List.head?_nil, List.tail_nil,
      Option.isSome_none, Bool.cond_false,
      OMA.R_opg_p_vs_np_R1_H2_R1.H3Proof.update_mkStk_cnt]
    rfl
  have hexit : (flip bind (OMA.R_opg_p_vs_np_R1_H2_R1.H3Proof.iterTM c).step)^[1]
      (some (OMA.R_opg_p_vs_np_R1_H2_R1.H3Proof.auxCfg c .loopCheck [] [] [] out.reverse
        (encodeBitsWithEnd y).reverse []
        (OMA.R_opg_p_vs_np_R1_H2_R1.H3Proof.emptySub c.tm))) =
      some (OMA.R_opg_p_vs_np_R1_H2_R1.H3Proof.auxCfg c .emitOut [] [] [] out.reverse
        (encodeBitsWithEnd y).reverse []
        (OMA.R_opg_p_vs_np_R1_H2_R1.H3Proof.emptySub c.tm)) :=
    OMA.R_opg_p_vs_np_R1_H2_R1.H3Proof.evals_succ hexitStep rfl
  have hemit := OMA.R_opg_p_vs_np_R1_H2_R1.H3Proof.emitOut_evals c [] out.reverse
    (encodeBitsWithEnd y).reverse
  simp only [List.reverse_reverse, List.append_nil] at hemit
  have hdrain := OMA.R_opg_p_vs_np_R1_H2_R1.H3Proof.drainEnc_evals c out
    (encodeBitsWithEnd y).reverse
  have htotal :=
    OMA.R_opg_p_vs_np_R1_H2_R1.H3Proof.evals_trans
      (OMA.R_opg_p_vs_np_R1_H2_R1.H3Proof.evals_trans
        (OMA.R_opg_p_vs_np_R1_H2_R1.H3Proof.evals_trans
          (OMA.R_opg_p_vs_np_R1_H2_R1.H3Proof.evals_trans hsetup hloop) hexit) hemit) hdrain
  have houtLen : out.length = y.length :=
    OMA.R_opg_p_vs_np_R1_H2_R1.H3Proof.iter_length (fun p => D (encodeBitPair (y, p))) y.length
  have hencLen : (encodeBitsWithEnd y).length = 2 * y.length + 1 :=
    OMA.R_opg_p_vs_np_R1_H2_R1.H3Proof.encodeBitsWithEnd_length y
  refine {
    steps := (y.length + 1) + sLoop + 1 + (out.reverse.length + 1) +
      ((encodeBitsWithEnd y).reverse.length + 1)
    evals_in_steps := ?_
    steps_le_m := ?_
  }
  · simp only [id_eq, Option.map_some]
    rw [OMA.R_opg_p_vs_np_R1_H2_R1.H3Proof.initList_iterTM]
    have hmap : ∀ l : List Bool, List.map (Equiv.refl Bool).invFun l = l := fun l => List.map_id l
    rw [hmap y, hmap out]
    exact htotal
  · simp only [poly, id_eq, List.length_reverse, houtLen, hencLen, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_comp]
    have hsLoop' : sLoop ≤ y.length * (6 * y.length + 8 + Polynomial.eval (3 * y.length + 1) c.time) :=
      hsLoop
    nlinarith [hsLoop']
