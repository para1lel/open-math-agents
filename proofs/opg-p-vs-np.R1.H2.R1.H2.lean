import OMAReductions.R_opg_p_vs_np_R1_H2_R1

-- Step opg-p-vs-np.R1.H2.R1.H2: hypothesis H2 of reduction opg-p-vs-np.R1.H2.R1
-- Credit: @para1lel

open Computability Turing StateTransition OMA.S_opg_p_vs_np

namespace OMA.R_opg_p_vs_np_R1_H2_R1.H2Proof

/-- Auxiliary Boolean stacks surrounding the embedded machine `c.tm`. -/
private inductive AuxK
  | inp
  | out
  | qRev
  | r1Rev
  | r1
  | r2Rev
  | expRev
  deriving DecidableEq

private instance : Fintype AuxK where
  elems := {.inp, .out, .qRev, .r1Rev, .r1, .r2Rev, .expRev}
  complete
    | .inp => by simp
    | .out => by simp
    | .qRev => by simp
    | .r1Rev => by simp
    | .r1 => by simp
    | .r2Rev => by simp
    | .expRev => by simp

/-- Auxiliary control labels for decoding, parsing, prefix check, calling `f`, encoding,
comparing, and draining on rejection. -/
private inductive AuxL
  | readQ
  | checkTag
  | parseW
  | revR1
  | cmpPfx
  | saveR1Tail
  | loadSub
  | encF
  | revR2
  | pushR2
  | cmpQ
  | rejInp
  | rejQ
  | rejR1Rev
  | rejR1
  | rejR2Rev
  | rejExp
  deriving DecidableEq

private instance : Fintype AuxL where
  elems := {.readQ, .checkTag, .parseW, .revR1, .cmpPfx, .saveR1Tail, .loadSub,
            .encF, .revR2, .pushR2, .cmpQ,
            .rejInp, .rejQ, .rejR1Rev, .rejR1, .rejR2Rev, .rejExp}
  complete
    | .readQ => by simp
    | .checkTag => by simp
    | .parseW => by simp
    | .revR1 => by simp
    | .cmpPfx => by simp
    | .saveR1Tail => by simp
    | .loadSub => by simp
    | .encF => by simp
    | .revR2 => by simp
    | .pushR2 => by simp
    | .cmpQ => by simp
    | .rejInp => by simp
    | .rejQ => by simp
    | .rejR1Rev => by simp
    | .rejR1 => by simp
    | .rejR2Rev => by simp
    | .rejExp => by simp

private abbrev liftΓ (tm : FinTM2) : AuxK ⊕ tm.K → Type
  | .inl _ => Bool
  | .inr k => tm.Γ k

/-- Lift a statement of `tm` to operate on `Sum.inr` stacks and `var.1`, redirecting `halt`
to `Sum.inl .encF`. -/
private def liftStmt (tm : FinTM2) :
    TM2.Stmt tm.Γ tm.Λ tm.σ →
      TM2.Stmt (liftΓ tm) (AuxL ⊕ tm.Λ) (tm.σ × (Option Bool × Option Bool))
  | .push k f q => .push (.inr k) (fun s => f s.1) (liftStmt tm q)
  | .peek k f q => .peek (.inr k) (fun s o => (f s.1 o, s.2)) (liftStmt tm q)
  | .pop k f q => .pop (.inr k) (fun s o => (f s.1 o, s.2)) (liftStmt tm q)
  | .load a q => .load (fun s => (a s.1, s.2)) (liftStmt tm q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (liftStmt tm q₁) (liftStmt tm q₂)
  | .goto f => .goto (fun s => .inr (f s.1))
  | .halt => .goto (fun _ => .inl .encF)

/-- Stack constructor for the 7 auxiliary Boolean stacks plus the inner `tm` stacks. -/
private def mkStk (tm : FinTM2)
    (sInp sOut sQRev sR1Rev sR1 sR2Rev sExpRev : List Bool)
    (sub : ∀ k, List (tm.Γ k)) : ∀ k', List (liftΓ tm k')
  | .inl .inp => sInp
  | .inl .out => sOut
  | .inl .qRev => sQRev
  | .inl .r1Rev => sR1Rev
  | .inl .r1 => sR1
  | .inl .r2Rev => sR2Rev
  | .inl .expRev => sExpRev
  | .inr k => sub k

private lemma update_mkStk_inr (tm : FinTM2)
    (a b c d e f g : List Bool) (sub : ∀ k, List (tm.Γ k)) (k : tm.K) (xs : List (tm.Γ k)) :
    Function.update (mkStk tm a b c d e f g sub) (.inr k) xs =
      mkStk tm a b c d e f g (Function.update sub k xs) := by
  funext k'
  cases k' with
  | inl u =>
    rw [Function.update_of_ne (by simp)]
    cases u <;> rfl
  | inr j =>
    by_cases h : j = k
    · subst h
      rw [Function.update_self]
      dsimp only [mkStk]
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simp [h])]
      dsimp only [mkStk]
      rw [Function.update_of_ne h]

private lemma update_mkStk_inp (tm : FinTM2) (a b c d e f g xs : List Bool)
    (sub : ∀ k, List (tm.Γ k)) :
    Function.update (mkStk tm a b c d e f g sub) (.inl .inp) xs = mkStk tm xs b c d e f g sub := by
  funext k'; cases k' with | inl u => cases u <;> simp [mkStk] | inr _ => simp [mkStk]

private lemma update_mkStk_out (tm : FinTM2) (a b c d e f g xs : List Bool)
    (sub : ∀ k, List (tm.Γ k)) :
    Function.update (mkStk tm a b c d e f g sub) (.inl .out) xs = mkStk tm a xs c d e f g sub := by
  funext k'; cases k' with | inl u => cases u <;> simp [mkStk] | inr _ => simp [mkStk]

private lemma update_mkStk_qRev (tm : FinTM2) (a b c d e f g xs : List Bool)
    (sub : ∀ k, List (tm.Γ k)) :
    Function.update (mkStk tm a b c d e f g sub) (.inl .qRev) xs = mkStk tm a b xs d e f g sub := by
  funext k'; cases k' with | inl u => cases u <;> simp [mkStk] | inr _ => simp [mkStk]

private lemma update_mkStk_r1Rev (tm : FinTM2) (a b c d e f g xs : List Bool)
    (sub : ∀ k, List (tm.Γ k)) :
    Function.update (mkStk tm a b c d e f g sub) (.inl .r1Rev) xs = mkStk tm a b c xs e f g sub := by
  funext k'; cases k' with | inl u => cases u <;> simp [mkStk] | inr _ => simp [mkStk]

private lemma update_mkStk_r1 (tm : FinTM2) (a b c d e f g xs : List Bool)
    (sub : ∀ k, List (tm.Γ k)) :
    Function.update (mkStk tm a b c d e f g sub) (.inl .r1) xs = mkStk tm a b c d xs f g sub := by
  funext k'; cases k' with | inl u => cases u <;> simp [mkStk] | inr _ => simp [mkStk]

private lemma update_mkStk_r2Rev (tm : FinTM2) (a b c d e f g xs : List Bool)
    (sub : ∀ k, List (tm.Γ k)) :
    Function.update (mkStk tm a b c d e f g sub) (.inl .r2Rev) xs = mkStk tm a b c d e xs g sub := by
  funext k'; cases k' with | inl u => cases u <;> simp [mkStk] | inr _ => simp [mkStk]

private lemma update_mkStk_expRev (tm : FinTM2) (a b c d e f g xs : List Bool)
    (sub : ∀ k, List (tm.Γ k)) :
    Function.update (mkStk tm a b c d e f g sub) (.inl .expRev) xs = mkStk tm a b c d e f xs sub := by
  funext k'; cases k' with | inl u => cases u <;> simp [mkStk] | inr _ => simp [mkStk]

/-- The verifier `FinTM2` wrapping a polynomial-time function machine `c` for `f`. -/
private abbrev verifTM {f : List Bool → List Bool}
    (c : TM2ComputableInPolyTime id id f) : FinTM2 where
  K := AuxK ⊕ c.tm.K
  kDecidableEq := inferInstance
  kFin := @instFintypeSum AuxK c.tm.K inferInstance c.tm.kFin
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := liftΓ c.tm
  Λ := AuxL ⊕ c.tm.Λ
  main := .inl .readQ
  ΛFin := @instFintypeSum AuxL c.tm.Λ inferInstance c.tm.ΛFin
  σ := c.tm.σ × (Option Bool × Option Bool)
  initialState := (c.tm.initialState, (none, none))
  σFin := @instFintypeProd c.tm.σ (Option Bool × Option Bool) c.tm.σFin inferInstance
  Γk₀Fin := inferInstance
  m
    | .inr l => liftStmt c.tm (c.tm.m l)
    | .inl .readQ =>
        .pop (.inl .inp) (fun s o => (s.1, (o, none))) <|
        .branch (fun s => s.2.1 == some true)
          (.pop (.inl .inp) (fun s o => (s.1, (o, none))) <|
           .push (.inl .qRev) (fun s => s.2.1.getD false) <|
           .load (fun s => (s.1, (none, none))) <|
           .goto (fun _ => .inl .readQ))
          (.load (fun s => (s.1, (none, none))) <|
           .goto (fun _ => .inl .checkTag))
    | .inl .checkTag =>
        .pop (.inl .inp) (fun s o => (s.1, (o, none))) <|
        .branch (fun s => s.2.1 == some false)
          (.load (fun s => (s.1, (none, none))) <| .goto (fun _ => .inl .parseW))
          (.load (fun s => (s.1, (none, none))) <| .goto (fun _ => .inl .rejInp))
    | .inl .parseW =>
        .pop (.inl .inp) (fun s o => (s.1, (o, none))) <|
        .branch (fun s => s.2.1 == some false)
          (.load (fun s => (s.1, (none, none))) <| .goto (fun _ => .inl .revR1))
          (.branch (fun s => s.2.1 == some true)
            (.pop (.inl .inp) (fun s o => (s.1, (s.2.1, o))) <|
             .branch (fun s => s.2.2.isSome)
               (.push (.inl .r1Rev) (fun s => s.2.2.getD false) <|
                .load (fun s => (s.1, (none, none))) <|
                .goto (fun _ => .inl .parseW))
               (.load (fun s => (s.1, (none, none))) <| .goto (fun _ => .inl .rejInp)))
            (.load (fun s => (s.1, (none, none))) <| .goto (fun _ => .inl .rejInp)))
    | .inl .revR1 =>
        .pop (.inl .r1Rev) (fun s o => (s.1, (o, none))) <|
        .branch (fun s => s.2.1.isSome)
          (.push (.inl .r1) (fun s => s.2.1.getD false) <|
           .load (fun s => (s.1, (none, none))) <|
           .goto (fun _ => .inl .revR1))
          (.load (fun s => (s.1, (none, none))) <| .goto (fun _ => .inl .cmpPfx))
    | .inl .cmpPfx =>
        .pop (.inl .inp) (fun s o => (s.1, (o, none))) <|
        .pop (.inl .r1) (fun s o => (s.1, (s.2.1, o))) <|
        .branch (fun s => s.2.1.isSome)
          (.branch (fun s => s.2.1 == s.2.2)
            (.push (.inl .r2Rev) (fun s => s.2.1.getD false) <|
             .push (.inl .r1Rev) (fun s => s.2.1.getD false) <|
             .load (fun s => (s.1, (none, none))) <|
             .goto (fun _ => .inl .cmpPfx))
            (.load (fun s => (s.1, (none, none))) <| .goto (fun _ => .inl .rejInp)))
          (.branch (fun s => s.2.2 == some true)
            (.push (.inl .r1Rev) (fun _ => true) <|
             .load (fun s => (s.1, (none, none))) <|
             .goto (fun _ => .inl .saveR1Tail))
            (.load (fun s => (s.1, (none, none))) <| .goto (fun _ => .inl .rejInp)))
    | .inl .saveR1Tail =>
        .pop (.inl .r1) (fun s o => (s.1, (o, none))) <|
        .branch (fun s => s.2.1.isSome)
          (.push (.inl .r1Rev) (fun s => s.2.1.getD false) <|
           .load (fun s => (s.1, (none, none))) <|
           .goto (fun _ => .inl .saveR1Tail))
          (.load (fun s => (s.1, (none, none))) <| .goto (fun _ => .inl .loadSub))
    | .inl .loadSub =>
        .pop (.inl .r1Rev) (fun s o => (s.1, (o, none))) <|
        .branch (fun s => s.2.1.isSome)
          (.push (.inr c.tm.k₀) (fun s => c.inputAlphabet.invFun (s.2.1.getD false)) <|
           .load (fun s => (s.1, (none, none))) <|
           .goto (fun _ => .inl .loadSub))
          (.load (fun s => (s.1, (none, none))) <| .goto (fun _ => .inr c.tm.main))
    | .inl .encF =>
        .pop (.inr c.tm.k₁) (fun s o => (s.1, (o.map c.outputAlphabet, none))) <|
        .branch (fun s => s.2.1.isSome)
          (.push (.inl .expRev) (fun _ => true) <|
           .push (.inl .expRev) (fun s => s.2.1.getD false) <|
           .load (fun s => (s.1, (none, none))) <|
           .goto (fun _ => .inl .encF))
          (.push (.inl .expRev) (fun _ => false) <|
           .load (fun _ => (c.tm.initialState, (none, none))) <|
           .goto (fun _ => .inl .revR2))
    | .inl .revR2 =>
        .pop (.inl .r2Rev) (fun s o => (s.1, (o, none))) <|
        .branch (fun s => s.2.1.isSome)
          (.push (.inl .r1) (fun s => s.2.1.getD false) <|
           .load (fun s => (s.1, (none, none))) <|
           .goto (fun _ => .inl .revR2))
          (.load (fun s => (s.1, (none, none))) <| .goto (fun _ => .inl .pushR2))
    | .inl .pushR2 =>
        .pop (.inl .r1) (fun s o => (s.1, (o, none))) <|
        .branch (fun s => s.2.1.isSome)
          (.push (.inl .expRev) (fun s => s.2.1.getD false) <|
           .load (fun s => (s.1, (none, none))) <|
           .goto (fun _ => .inl .pushR2))
          (.load (fun s => (s.1, (none, none))) <| .goto (fun _ => .inl .cmpQ))
    | .inl .cmpQ =>
        .pop (.inl .qRev) (fun s o => (s.1, (o, none))) <|
        .pop (.inl .expRev) (fun s o => (s.1, (s.2.1, o))) <|
        .branch (fun s => s.2.1 == s.2.2)
          (.branch (fun s => s.2.1.isSome)
            (.load (fun s => (s.1, (none, none))) <| .goto (fun _ => .inl .cmpQ))
            (.push (.inl .out) (fun _ => true) <|
             .load (fun _ => (c.tm.initialState, (none, none))) <|
             .halt))
          (.load (fun s => (s.1, (none, none))) <| .goto (fun _ => .inl .rejInp))
    | .inl .rejInp =>
        .pop (.inl .inp) (fun s o => (s.1, (o, none))) <|
        .branch (fun s => s.2.1.isSome)
          (.load (fun s => (s.1, (none, none))) <| .goto (fun _ => .inl .rejInp))
          (.load (fun s => (s.1, (none, none))) <| .goto (fun _ => .inl .rejQ))
    | .inl .rejQ =>
        .pop (.inl .qRev) (fun s o => (s.1, (o, none))) <|
        .branch (fun s => s.2.1.isSome)
          (.load (fun s => (s.1, (none, none))) <| .goto (fun _ => .inl .rejQ))
          (.load (fun s => (s.1, (none, none))) <| .goto (fun _ => .inl .rejR1Rev))
    | .inl .rejR1Rev =>
        .pop (.inl .r1Rev) (fun s o => (s.1, (o, none))) <|
        .branch (fun s => s.2.1.isSome)
          (.load (fun s => (s.1, (none, none))) <| .goto (fun _ => .inl .rejR1Rev))
          (.load (fun s => (s.1, (none, none))) <| .goto (fun _ => .inl .rejR1))
    | .inl .rejR1 =>
        .pop (.inl .r1) (fun s o => (s.1, (o, none))) <|
        .branch (fun s => s.2.1.isSome)
          (.load (fun s => (s.1, (none, none))) <| .goto (fun _ => .inl .rejR1))
          (.load (fun s => (s.1, (none, none))) <| .goto (fun _ => .inl .rejR2Rev))
    | .inl .rejR2Rev =>
        .pop (.inl .r2Rev) (fun s o => (s.1, (o, none))) <|
        .branch (fun s => s.2.1.isSome)
          (.load (fun s => (s.1, (none, none))) <| .goto (fun _ => .inl .rejR2Rev))
          (.load (fun s => (s.1, (none, none))) <| .goto (fun _ => .inl .rejExp))
    | .inl .rejExp =>
        .pop (.inl .expRev) (fun s o => (s.1, (o, none))) <|
        .branch (fun s => s.2.1.isSome)
          (.load (fun s => (s.1, (none, none))) <| .goto (fun _ => .inl .rejExp))
          (.push (.inl .out) (fun _ => false) <|
           .load (fun _ => (c.tm.initialState, (none, none))) <|
           .halt)

private def emptySub (tm : FinTM2) : ∀ k, List (tm.Γ k) := fun _ => []

private def auxCfg {f : List Bool → List Bool}
    (c : TM2ComputableInPolyTime id id f)
    (l : AuxL) (a b qRev r1Rev r1 r2Rev expRev : List Bool)
    (sub : ∀ k, List (c.tm.Γ k)) : (verifTM c).Cfg :=
  ⟨some (.inl l), (c.tm.initialState, (none, none)),
    mkStk c.tm a b qRev r1Rev r1 r2Rev expRev sub⟩

private def liftCfg {f : List Bool → List Bool}
    (c : TM2ComputableInPolyTime id id f)
    (a b qRev r1Rev r1 r2Rev expRev : List Bool) (cfg : c.tm.Cfg) : (verifTM c).Cfg where
  l := some (match cfg.l with | some l => .inr l | none => .inl .encF)
  var := (cfg.var, (none, none))
  stk := mkStk c.tm a b qRev r1Rev r1 r2Rev expRev cfg.stk

/-! ### General evaluation and output-length bounds -/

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

/-- Upper bound on the number of `push` instructions executed along any path of a `TM2.Stmt`. -/
private def stmtPushes {K : Type} {Γ : K → Type} {Λ σ : Type} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtPushes q + 1
  | .peek _ _ q => stmtPushes q
  | .pop _ _ q => stmtPushes q
  | .load _ q => stmtPushes q
  | .branch _ q₁ q₂ => max (stmtPushes q₁) (stmtPushes q₂)
  | .goto _ => 0
  | .halt => 0

private lemma length_stepAux_le {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtPushes q := by
  induction q generalizing v S with
  | push j f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih v (Function.update S j (f v :: S j))
    by_cases hjk : k = j
    · subst hjk
      simp only [Function.update_self, List.length_cons] at h1
      omega
    · rw [Function.update_of_ne hjk] at h1
      omega
  | peek j f q ih =>
    simpa only [TM2.stepAux, stmtPushes] using ih (f v (S j).head?) S
  | pop j f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih (f v (S j).head?) (Function.update S j (S j).tail)
    by_cases hjk : k = j
    · subst hjk
      rw [Function.update_self] at h1
      have ht : (S k).tail.length ≤ (S k).length := by cases S k <;> simp
      omega
    · rw [Function.update_of_ne hjk] at h1
      exact h1
  | load f q ih =>
    simpa only [TM2.stepAux, stmtPushes] using ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushes]
    cases f v
    · exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f =>
    simp [TM2.stepAux, stmtPushes]
  | halt =>
    simp [TM2.stepAux, stmtPushes]

private def maxPushes (tm : FinTM2) : ℕ :=
  letI : Fintype tm.Λ := tm.ΛFin
  Finset.univ.sup (fun l : tm.Λ => stmtPushes (tm.m l))

private lemma length_step_le (tm : FinTM2) {cfg cfg' : tm.Cfg}
    (h : tm.step cfg = some cfg') (k : tm.K) :
    (cfg'.stk k).length ≤ (cfg.stk k).length + maxPushes tm := by
  cases cfg with
  | mk l v S =>
    cases l with
    | none => simp [FinTM2.step, TM2.step] at h
    | some l =>
      simp only [FinTM2.step, TM2.step] at h
      cases h
      have hsup : stmtPushes (tm.m l) ≤ maxPushes tm := by
        let _ : Fintype tm.Λ := tm.ΛFin
        exact Finset.le_sup (f := fun l' : tm.Λ => stmtPushes (tm.m l')) (Finset.mem_univ l)
      exact (length_stepAux_le (tm.m l) v S k).trans (Nat.add_le_add_left hsup _)

private lemma length_iterate_le (tm : FinTM2) (n : ℕ) {cfg cfg' : tm.Cfg}
    (h : (flip bind tm.step)^[n] (some cfg) = some cfg') (k : tm.K) :
    (cfg'.stk k).length ≤ (cfg.stk k).length + n * maxPushes tm := by
  induction n generalizing cfg with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    change (flip bind tm.step)^[n] (tm.step cfg) = some cfg' at h
    cases hstep : tm.step cfg with
    | none =>
      rw [hstep, iterate_flip_bind_none] at h
      cases h
    | some cfg₁ =>
      rw [hstep] at h
      have h1 := length_step_le tm hstep k
      have h2 := ih h
      rw [Nat.succ_mul]
      omega

private lemma initList_stk_le (tm : FinTM2) (s : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm s).stk k).length ≤ s.length := by
  dsimp only [initList]
  split_ifs with h
  · subst h; simp
  · simp

private lemma haltList_stk_self (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk tm.k₁ = s := by
  dsimp only [haltList]
  rw [dif_pos rfl]
  rfl

private lemma haltList_stk_ne (tm : FinTM2) (s : List (tm.Γ tm.k₁)) {k : tm.K} (hk : k ≠ tm.k₁) :
    (haltList tm s).stk k = [] := by
  dsimp only [haltList]
  rw [dif_neg hk]

private lemma output_length_le {f : List Bool → List Bool}
    (c : TM2ComputableInPolyTime id id f) (x : List Bool) :
    (f x).length ≤ x.length + c.time.eval x.length * maxPushes c.tm := by
  have hrun := c.outputsFun x
  have hlen := length_iterate_le c.tm hrun.steps hrun.evals_in_steps c.tm.k₁
  simp only [id_eq, haltList_stk_self, List.length_map] at hlen
  have hinit : ((initList c.tm (List.map c.inputAlphabet.invFun x)).stk c.tm.k₁).length ≤ x.length := by
    simpa [List.length_map] using initList_stk_le c.tm (List.map c.inputAlphabet.invFun x) c.tm.k₁
  have hm : hrun.steps * maxPushes c.tm ≤ c.time.eval x.length * maxPushes c.tm :=
    Nat.mul_le_mul_right (maxPushes c.tm) hrun.steps_le_m
  omega

/-! ### Lifting `c.tm` inside `verifTM c` -/

private lemma stepAux_liftStmt {f : List Bool → List Bool}
    (c : TM2ComputableInPolyTime id id f) (a b qRev r1Rev r1 r2Rev expRev : List Bool)
    (q : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ) (v : c.tm.σ) (S : ∀ k, List (c.tm.Γ k)) :
    TM2.stepAux (liftStmt c.tm q) (v, (none, none))
        (mkStk c.tm a b qRev r1Rev r1 r2Rev expRev S) =
      liftCfg c a b qRev r1Rev r1 r2Rev expRev (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k fn q ih =>
    simp only [liftStmt, TM2.stepAux, mkStk]
    rw [update_mkStk_inr]
    exact ih v (Function.update S k (fn v :: S k))
  | peek k fn q ih =>
    simp only [liftStmt, TM2.stepAux, mkStk]
    exact ih (fn v (S k).head?) S
  | pop k fn q ih =>
    simp only [liftStmt, TM2.stepAux, mkStk]
    rw [update_mkStk_inr]
    exact ih (fn v (S k).head?) (Function.update S k (S k).tail)
  | load fn q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih (fn v) S
  | branch fn q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux]
    cases fn v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto fn => rfl
  | halt => rfl

private lemma step_liftCfg {f : List Bool → List Bool}
    (c : TM2ComputableInPolyTime id id f) (a b qRev r1Rev r1 r2Rev expRev : List Bool)
    {cfg cfg' : c.tm.Cfg} (h : c.tm.step cfg = some cfg') :
    (verifTM c).step (liftCfg c a b qRev r1Rev r1 r2Rev expRev cfg) =
      some (liftCfg c a b qRev r1Rev r1 r2Rev expRev cfg') := by
  cases cfg with
  | mk l v S =>
    cases l with
    | none => simp [FinTM2.step, TM2.step] at h
    | some l =>
      simp only [FinTM2.step, TM2.step] at h
      cases h
      exact congrArg some
        (stepAux_liftStmt c a b qRev r1Rev r1 r2Rev expRev (c.tm.m l) v S)

private lemma iterate_liftCfg {f : List Bool → List Bool}
    (c : TM2ComputableInPolyTime id id f) (a b qRev r1Rev r1 r2Rev expRev : List Bool)
    (n : ℕ) {cfg cfg' : c.tm.Cfg}
    (h : (flip bind c.tm.step)^[n] (some cfg) = some cfg') :
    (flip bind (verifTM c).step)^[n] (some (liftCfg c a b qRev r1Rev r1 r2Rev expRev cfg)) =
      some (liftCfg c a b qRev r1Rev r1 r2Rev expRev cfg') := by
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
      change (flip bind (verifTM c).step)^[n]
        ((verifTM c).step (liftCfg c a b qRev r1Rev r1 r2Rev expRev cfg)) = _
      rw [step_liftCfg c a b qRev r1Rev r1 r2Rev expRev hstep]
      exact ih h

private lemma initList_verifTM {f : List Bool → List Bool}
    (c : TM2ComputableInPolyTime id id f) (s : List Bool) :
    initList (verifTM c) s = auxCfg c .readQ s [] [] [] [] [] [] (emptySub c.tm) := by
  simp only [initList, auxCfg]
  congr 1
  funext k'
  cases k' with
  | inl u => cases u <;> rfl
  | inr k => rfl

private lemma haltList_verifTM {f : List Bool → List Bool}
    (c : TM2ComputableInPolyTime id id f) (r : Bool) :
    haltList (verifTM c) [r] =
      ⟨none, (c.tm.initialState, (none, none)),
        mkStk c.tm [] [r] [] [] [] [] [] (emptySub c.tm)⟩ := by
  simp only [haltList]
  congr 1
  funext k'
  cases k' with
  | inl u => cases u <;> rfl
  | inr k => rfl

private lemma update_emptySub_eq_initStk (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    Function.update (emptySub tm) tm.k₀ s = (initList tm s).stk := by
  funext k
  by_cases h : k = tm.k₀
  · subst h; simp [initList]
  · simp [initList, emptySub, h]

/-! ### Phase-by-phase evaluation lemmas -/

private lemma drain_rejExp {f : List Bool → List Bool}
    (c : TM2ComputableInPolyTime id id f) (xs : List Bool) :
    (flip bind (verifTM c).step)^[xs.length + 1]
      (some (auxCfg c .rejExp [] [] [] [] [] [] xs (emptySub c.tm))) =
      some (haltList (verifTM c) [false]) := by
  induction xs with
  | nil =>
    refine evals_succ ?_ rfl
    rw [haltList_verifTM]
    simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_mkStk_expRev, update_mkStk_out]
    rfl
  | cons b rest ih =>
    have hstep : (verifTM c).step (auxCfg c .rejExp [] [] [] [] [] [] (b :: rest) (emptySub c.tm)) =
        some (auxCfg c .rejExp [] [] [] [] [] [] rest (emptySub c.tm)) := by
      simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        update_mkStk_expRev]
      rfl
    have hlen : (b :: rest).length + 1 = (rest.length + 1) + 1 := by simp
    rw [hlen]
    exact evals_succ hstep ih

private lemma drain_rejR2Rev {f : List Bool → List Bool}
    (c : TM2ComputableInPolyTime id id f) (xs es : List Bool) :
    (flip bind (verifTM c).step)^[xs.length + 1]
      (some (auxCfg c .rejR2Rev [] [] [] [] [] xs es (emptySub c.tm))) =
      some (auxCfg c .rejExp [] [] [] [] [] [] es (emptySub c.tm)) := by
  induction xs with
  | nil =>
    refine evals_succ ?_ rfl
    simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, update_mkStk_r2Rev]
    rfl
  | cons b rest ih =>
    have hstep : (verifTM c).step (auxCfg c .rejR2Rev [] [] [] [] [] (b :: rest) es (emptySub c.tm)) =
        some (auxCfg c .rejR2Rev [] [] [] [] [] rest es (emptySub c.tm)) := by
      simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, update_mkStk_r2Rev]
      rfl
    have hlen : (b :: rest).length + 1 = (rest.length + 1) + 1 := by simp
    rw [hlen]
    exact evals_succ hstep ih

private lemma drain_rejR1 {f : List Bool → List Bool}
    (c : TM2ComputableInPolyTime id id f) (xs r2s es : List Bool) :
    (flip bind (verifTM c).step)^[xs.length + 1]
      (some (auxCfg c .rejR1 [] [] [] [] xs r2s es (emptySub c.tm))) =
      some (auxCfg c .rejR2Rev [] [] [] [] [] r2s es (emptySub c.tm)) := by
  induction xs with
  | nil =>
    refine evals_succ ?_ rfl
    simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, update_mkStk_r1]
    rfl
  | cons b rest ih =>
    have hstep : (verifTM c).step (auxCfg c .rejR1 [] [] [] [] (b :: rest) r2s es (emptySub c.tm)) =
        some (auxCfg c .rejR1 [] [] [] [] rest r2s es (emptySub c.tm)) := by
      simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, update_mkStk_r1]
      rfl
    have hlen : (b :: rest).length + 1 = (rest.length + 1) + 1 := by simp
    rw [hlen]
    exact evals_succ hstep ih

private lemma drain_rejR1Rev {f : List Bool → List Bool}
    (c : TM2ComputableInPolyTime id id f) (xs r1s r2s es : List Bool) :
    (flip bind (verifTM c).step)^[xs.length + 1]
      (some (auxCfg c .rejR1Rev [] [] [] xs r1s r2s es (emptySub c.tm))) =
      some (auxCfg c .rejR1 [] [] [] [] r1s r2s es (emptySub c.tm)) := by
  induction xs with
  | nil =>
    refine evals_succ ?_ rfl
    simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, update_mkStk_r1Rev]
    rfl
  | cons b rest ih =>
    have hstep : (verifTM c).step (auxCfg c .rejR1Rev [] [] [] (b :: rest) r1s r2s es (emptySub c.tm)) =
        some (auxCfg c .rejR1Rev [] [] [] rest r1s r2s es (emptySub c.tm)) := by
      simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, update_mkStk_r1Rev]
      rfl
    have hlen : (b :: rest).length + 1 = (rest.length + 1) + 1 := by simp
    rw [hlen]
    exact evals_succ hstep ih

private lemma drain_rejQ {f : List Bool → List Bool}
    (c : TM2ComputableInPolyTime id id f) (xs r1rs r1s r2s es : List Bool) :
    (flip bind (verifTM c).step)^[xs.length + 1]
      (some (auxCfg c .rejQ [] [] xs r1rs r1s r2s es (emptySub c.tm))) =
      some (auxCfg c .rejR1Rev [] [] [] r1rs r1s r2s es (emptySub c.tm)) := by
  induction xs with
  | nil =>
    refine evals_succ ?_ rfl
    simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, update_mkStk_qRev]
    rfl
  | cons b rest ih =>
    have hstep : (verifTM c).step (auxCfg c .rejQ [] [] (b :: rest) r1rs r1s r2s es (emptySub c.tm)) =
        some (auxCfg c .rejQ [] [] rest r1rs r1s r2s es (emptySub c.tm)) := by
      simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, update_mkStk_qRev]
      rfl
    have hlen : (b :: rest).length + 1 = (rest.length + 1) + 1 := by simp
    rw [hlen]
    exact evals_succ hstep ih

private lemma drain_rejInp {f : List Bool → List Bool}
    (c : TM2ComputableInPolyTime id id f) (xs qs r1rs r1s r2s es : List Bool) :
    (flip bind (verifTM c).step)^[xs.length + 1]
      (some (auxCfg c .rejInp xs [] qs r1rs r1s r2s es (emptySub c.tm))) =
      some (auxCfg c .rejQ [] [] qs r1rs r1s r2s es (emptySub c.tm)) := by
  induction xs with
  | nil =>
    refine evals_succ ?_ rfl
    simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, update_mkStk_inp]
    rfl
  | cons b rest ih =>
    have hstep : (verifTM c).step (auxCfg c .rejInp (b :: rest) [] qs r1rs r1s r2s es (emptySub c.tm)) =
        some (auxCfg c .rejInp rest [] qs r1rs r1s r2s es (emptySub c.tm)) := by
      simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, update_mkStk_inp]
      rfl
    have hlen : (b :: rest).length + 1 = (rest.length + 1) + 1 := by simp
    rw [hlen]
    exact evals_succ hstep ih

/-- Complete rejection drain from `.rejInp` to `haltList [false]`. -/
private lemma reject_evals {f : List Bool → List Bool}
    (c : TM2ComputableInPolyTime id id f) (a qs r1rs r1s r2s es : List Bool) :
    (flip bind (verifTM c).step)^[a.length + qs.length + r1rs.length + r1s.length + r2s.length + es.length + 6]
      (some (auxCfg c .rejInp a [] qs r1rs r1s r2s es (emptySub c.tm))) =
      some (haltList (verifTM c) [false]) := by
  have h1 := drain_rejInp c a qs r1rs r1s r2s es
  have h2 := drain_rejQ c qs r1rs r1s r2s es
  have h3 := drain_rejR1Rev c r1rs r1s r2s es
  have h4 := drain_rejR1 c r1s r2s es
  have h5 := drain_rejR2Rev c r2s es
  have h6 := drain_rejExp c es
  have h := evals_trans (evals_trans (evals_trans (evals_trans (evals_trans h1 h2) h3) h4) h5) h6
  have hlen : a.length + 1 + (qs.length + 1) + (r1rs.length + 1) + (r1s.length + 1) +
      (r2s.length + 1) + (es.length + 1) =
      a.length + qs.length + r1rs.length + r1s.length + r2s.length + es.length + 6 := by omega
  rw [hlen] at h
  exact h

private lemma readQ_evals {f : List Bool → List Bool}
    (c : TM2ComputableInPolyTime id id f) (q w qs : List Bool) :
    (flip bind (verifTM c).step)^[q.length + 1]
      (some (auxCfg c .readQ (encodeBitsWithEnd q ++ w) [] qs [] [] [] [] (emptySub c.tm))) =
      some (auxCfg c .checkTag w [] (q.reverse ++ qs) [] [] [] [] (emptySub c.tm)) := by
  induction q generalizing qs with
  | nil =>
    refine evals_succ ?_ rfl
    simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk, encodeBitsWithEnd,
      List.cons_append, List.nil_append, List.head?_cons, List.tail_cons, update_mkStk_inp,
      List.reverse_nil]
    rfl
  | cons b rest ih =>
    have hstep : (verifTM c).step
        (auxCfg c .readQ (encodeBitsWithEnd (b :: rest) ++ w) [] qs [] [] [] [] (emptySub c.tm)) =
        some (auxCfg c .readQ (encodeBitsWithEnd rest ++ w) [] (b :: qs) [] [] [] [] (emptySub c.tm)) := by
      simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk, encodeBitsWithEnd,
        List.cons_append, List.head?_cons, List.tail_cons, beq_self_eq_true, Bool.cond_true,
        Option.getD_some, update_mkStk_inp, update_mkStk_qRev]
      rfl
    have hlen : (b :: rest).length + 1 = (rest.length + 1) + 1 := by simp
    rw [hlen]
    refine evals_succ hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: qs)

/-- The exact parser defined in `H2`. -/
private def parseAux : List Bool → Bool → Option (List Bool × List Bool) :=
  List.rec (fun _ => none) (fun b t rest data =>
    if data then (rest false).map (fun r => (b :: r.1, r.2))
    else if b then rest true else some ([], t))

private lemma parseW_evals_some {f : List Bool → List Bool}
    (c : TM2ComputableInPolyTime id id f) (s qRev acc r1 r2 : List Bool)
    (hp : parseAux s false = some (r1, r2)) :
    2 * r1.length + 1 + r2.length = s.length ∧
    (flip bind (verifTM c).step)^[r1.length + 1]
      (some (auxCfg c .parseW s [] qRev acc [] [] [] (emptySub c.tm))) =
      some (auxCfg c .revR1 r2 [] qRev (r1.reverse ++ acc) [] [] [] (emptySub c.tm)) := by
  induction s using List.twoStepInduction generalizing acc r1 r2 with
  | nil =>
    simp [parseAux] at hp
  | singleton a =>
    cases a with
    | false =>
      simp only [parseAux, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨by simp, evals_succ ?_ rfl⟩
      simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, beq_self_eq_true, Bool.cond_true, update_mkStk_inp,
        List.reverse_nil, List.nil_append]
      rfl
    | true =>
      simp [parseAux] at hp
  | cons_cons a b t ih =>
    cases a with
    | false =>
      simp only [parseAux, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨by simp; omega, evals_succ ?_ rfl⟩
      simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, beq_self_eq_true, Bool.cond_true, update_mkStk_inp,
        List.reverse_nil, List.nil_append]
      rfl
    | true =>
      have hp' : (parseAux t false).map (fun r => (b :: r.1, r.2)) = some (r1, r2) := hp
      cases ht : parseAux t false with
      | none => simp [ht] at hp'
      | some r =>
        obtain ⟨u, v⟩ := r
        simp only [ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp'
        obtain ⟨rfl, rfl⟩ := hp'
        obtain ⟨hlen, hev⟩ := ih (b :: acc) u v ht
        refine ⟨by simp; omega, ?_⟩
        have hstep : (verifTM c).step
            (auxCfg c .parseW (true :: b :: t) [] qRev acc [] [] [] (emptySub c.tm)) =
            some (auxCfg c .parseW t [] qRev (b :: acc) [] [] [] (emptySub c.tm)) := by
          simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
            List.head?_cons, List.tail_cons, Bool.cond_true, Option.isSome_some,
            Option.getD_some, update_mkStk_inp, update_mkStk_r1Rev]
          rfl
        have hstepLen : (b :: u).length + 1 = (u.length + 1) + 1 := by simp
        rw [hstepLen]
        refine evals_succ hstep ?_
        simpa [List.reverse_cons, List.append_assoc] using hev

private lemma parseW_evals_none {f : List Bool → List Bool}
    (c : TM2ComputableInPolyTime id id f) (s qRev acc : List Bool)
    (hp : parseAux s false = none) :
    ∃ k acc', k ≤ s.length + 1 ∧ acc'.length ≤ acc.length + s.length ∧
      (flip bind (verifTM c).step)^[k]
        (some (auxCfg c .parseW s [] qRev acc [] [] [] (emptySub c.tm))) =
        some (auxCfg c .rejInp [] [] qRev acc' [] [] [] (emptySub c.tm)) := by
  induction s using List.twoStepInduction generalizing acc with
  | nil =>
    refine ⟨1, acc, by simp, by simp, evals_succ ?_ rfl⟩
    simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, update_mkStk_inp]
    rfl
  | singleton a =>
    cases a with
    | false => simp [parseAux] at hp
    | true =>
      refine ⟨1, acc, by simp, by simp, evals_succ ?_ rfl⟩
      simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
        Bool.cond_false, Option.isSome_none, update_mkStk_inp]
      rfl
  | cons_cons a b t ih =>
    cases a with
    | false => simp [parseAux] at hp
    | true =>
      simp only [parseAux, Bool.false_eq_true, ↓reduceIte, ↓reduceIte, Option.map_eq_none_iff] at hp
      obtain ⟨k, acc', hk, hacc, hev⟩ := ih (b :: acc) hp
      have hstep : (verifTM c).step
          (auxCfg c .parseW (true :: b :: t) [] qRev acc [] [] [] (emptySub c.tm)) =
          some (auxCfg c .parseW t [] qRev (b :: acc) [] [] [] (emptySub c.tm)) := by
        simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
          List.head?_cons, List.tail_cons, Bool.cond_true, Option.isSome_some,
          Option.getD_some, update_mkStk_inp, update_mkStk_r1Rev]
        rfl
      refine ⟨k + 1, acc', by simp; omega, by simp at hacc ⊢; omega, evals_succ hstep hev⟩

private lemma revR1_evals {f : List Bool → List Bool}
    (c : TM2ComputableInPolyTime id id f) (r2 qRev xs acc : List Bool) :
    (flip bind (verifTM c).step)^[xs.length + 1]
      (some (auxCfg c .revR1 r2 [] qRev xs acc [] [] (emptySub c.tm))) =
      some (auxCfg c .cmpPfx r2 [] qRev [] (xs.reverse ++ acc) [] [] (emptySub c.tm)) := by
  induction xs generalizing acc with
  | nil =>
    refine evals_succ ?_ rfl
    simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, update_mkStk_r1Rev,
      List.reverse_nil, List.nil_append]
    rfl
  | cons b rest ih =>
    have hstep : (verifTM c).step
        (auxCfg c .revR1 r2 [] qRev (b :: rest) acc [] [] (emptySub c.tm)) =
        some (auxCfg c .revR1 r2 [] qRev rest (b :: acc) [] [] (emptySub c.tm)) := by
      simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        update_mkStk_r1Rev, update_mkStk_r1]
      rfl
    have hlen : (b :: rest).length + 1 = (rest.length + 1) + 1 := by simp
    rw [hlen]
    refine evals_succ hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: acc)

private lemma cmpPfx_evals_true {f : List Bool → List Bool}
    (c : TM2ComputableInPolyTime id id f) (qRev r2 tail acc1 acc2 : List Bool) :
    (flip bind (verifTM c).step)^[r2.length + 1]
      (some (auxCfg c .cmpPfx r2 [] qRev acc1 (r2 ++ true :: tail) acc2 [] (emptySub c.tm))) =
      some (auxCfg c .saveR1Tail [] [] qRev (true :: r2.reverse ++ acc1) tail (r2.reverse ++ acc2)
        [] (emptySub c.tm)) := by
  induction r2 generalizing acc1 acc2 with
  | nil =>
    refine evals_succ ?_ rfl
    simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk, List.nil_append,
      List.head?_nil, List.tail_nil, List.head?_cons, List.tail_cons, Option.isSome_none,
      Bool.cond_false, beq_self_eq_true, Bool.cond_true, update_mkStk_inp, update_mkStk_r1,
      update_mkStk_r1Rev, List.reverse_nil]
    rfl
  | cons b rest ih =>
    have hstep : (verifTM c).step
        (auxCfg c .cmpPfx (b :: rest) [] qRev acc1 ((b :: rest) ++ true :: tail) acc2 [] (emptySub c.tm)) =
        some (auxCfg c .cmpPfx rest [] qRev (b :: acc1) (rest ++ true :: tail) (b :: acc2) [] (emptySub c.tm)) := by
      simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk, List.cons_append,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, beq_self_eq_true,
        Option.getD_some, update_mkStk_inp, update_mkStk_r1, update_mkStk_r2Rev, update_mkStk_r1Rev]
      rfl
    have hlen : (b :: rest).length + 1 = (rest.length + 1) + 1 := by simp
    rw [hlen]
    refine evals_succ hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: acc1) (b :: acc2)

private lemma cmpPfx_evals_false {f : List Bool → List Bool}
    (c : TM2ComputableInPolyTime id id f) (qRev r2 r1 acc1 acc2 : List Bool)
    (hnp : ¬ (r2 ++ [true]) <+: r1) :
    ∃ k a' r1r' r1' r2r',
      k ≤ r2.length + 1 ∧
      a'.length ≤ r2.length ∧
      r1r'.length ≤ acc1.length + r2.length ∧
      r1'.length ≤ r1.length ∧
      r2r'.length ≤ acc2.length + r2.length ∧
      (flip bind (verifTM c).step)^[k]
        (some (auxCfg c .cmpPfx r2 [] qRev acc1 r1 acc2 [] (emptySub c.tm))) =
        some (auxCfg c .rejInp a' [] qRev r1r' r1' r2r' [] (emptySub c.tm)) := by
  induction r2 generalizing r1 acc1 acc2 with
  | nil =>
    cases r1 with
    | nil =>
      refine ⟨1, [], acc1, [], acc2, by simp, by simp, by simp, by simp, by simp, evals_succ ?_ rfl⟩
      simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
        List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
        update_mkStk_inp, update_mkStk_r1]
      rfl
    | cons b t =>
      cases b with
      | true =>
        exfalso
        exact hnp ⟨t, rfl⟩
      | false =>
        refine ⟨1, [], acc1, t, acc2, by simp, by simp, by simp, by simp, by simp, evals_succ ?_ rfl⟩
        simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
          List.head?_nil, List.tail_nil, List.head?_cons, List.tail_cons, Option.isSome_none,
          Bool.cond_false, update_mkStk_inp, update_mkStk_r1]
        rfl
  | cons a rest ih =>
    cases r1 with
    | nil =>
      refine ⟨1, rest, acc1, [], acc2, by simp, by simp, by simp, by simp, by simp, evals_succ ?_ rfl⟩
      simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.isSome_some,
        Bool.cond_true, update_mkStk_inp, update_mkStk_r1]
      rfl
    | cons b t =>
      by_cases hab : a = b
      · subst hab
        have hnp' : ¬ (rest ++ [true]) <+: t := by
          intro ⟨u, hu⟩
          exact hnp ⟨u, by simpa [List.cons_append] using congrArg (List.cons a) hu⟩
        obtain ⟨k, a', r1r', r1', r2r', hk, ha', hr1r', hr1', hr2r', hev⟩ :=
          ih t (a :: acc1) (a :: acc2) hnp'
        have hstep : (verifTM c).step
            (auxCfg c .cmpPfx (a :: rest) [] qRev acc1 (a :: t) acc2 [] (emptySub c.tm)) =
            some (auxCfg c .cmpPfx rest [] qRev (a :: acc1) t (a :: acc2) [] (emptySub c.tm)) := by
          simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
            List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, beq_self_eq_true,
            Option.getD_some, update_mkStk_inp, update_mkStk_r1, update_mkStk_r2Rev, update_mkStk_r1Rev]
          rfl
        refine ⟨k + 1, a', r1r', r1', r2r', by simp; omega, by simp; omega,
          by simp at hr1r' ⊢; omega, by simp; omega, by simp at hr2r' ⊢; omega,
          evals_succ hstep hev⟩
      · have hbeq : (some a == some b) = false := by
          simp [hab]
        refine ⟨1, rest, acc1, t, acc2, by simp, by simp, by simp, by simp, by simp, evals_succ ?_ rfl⟩
        simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
          List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, hbeq,
          Bool.cond_false, update_mkStk_inp, update_mkStk_r1]
        rfl

private lemma saveR1Tail_evals {f : List Bool → List Bool}
    (c : TM2ComputableInPolyTime id id f) (qRev acc xs r2Rev : List Bool) :
    (flip bind (verifTM c).step)^[xs.length + 1]
      (some (auxCfg c .saveR1Tail [] [] qRev acc xs r2Rev [] (emptySub c.tm))) =
      some (auxCfg c .loadSub [] [] qRev (xs.reverse ++ acc) [] r2Rev [] (emptySub c.tm)) := by
  induction xs generalizing acc with
  | nil =>
    refine evals_succ ?_ rfl
    simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, update_mkStk_r1,
      List.reverse_nil, List.nil_append]
    rfl
  | cons b rest ih =>
    have hstep : (verifTM c).step
        (auxCfg c .saveR1Tail [] [] qRev acc (b :: rest) r2Rev [] (emptySub c.tm)) =
        some (auxCfg c .saveR1Tail [] [] qRev (b :: acc) rest r2Rev [] (emptySub c.tm)) := by
      simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        update_mkStk_r1, update_mkStk_r1Rev]
      rfl
    have hlen : (b :: rest).length + 1 = (rest.length + 1) + 1 := by simp
    rw [hlen]
    refine evals_succ hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: acc)

private lemma loadSub_evals {f : List Bool → List Bool}
    (c : TM2ComputableInPolyTime id id f) (qRev xs r2Rev : List Bool)
    (sub : ∀ k, List (c.tm.Γ k)) :
    (flip bind (verifTM c).step)^[xs.length + 1]
      (some (auxCfg c .loadSub [] [] qRev xs [] r2Rev [] sub)) =
      some ⟨some (.inr c.tm.main), (c.tm.initialState, (none, none)),
        mkStk c.tm [] [] qRev [] [] r2Rev []
          (Function.update sub c.tm.k₀ (xs.reverse.map c.inputAlphabet.invFun ++ sub c.tm.k₀))⟩ := by
  induction xs generalizing sub with
  | nil =>
    refine evals_succ ?_ rfl
    simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, update_mkStk_r1Rev,
      List.reverse_nil, List.map_nil, List.nil_append, Function.update_eq_self]
    rfl
  | cons b rest ih =>
    have hstep : (verifTM c).step (auxCfg c .loadSub [] [] qRev (b :: rest) [] r2Rev [] sub) =
        some (auxCfg c .loadSub [] [] qRev rest [] r2Rev []
          (Function.update sub c.tm.k₀ (c.inputAlphabet.invFun b :: sub c.tm.k₀))) := by
      simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        update_mkStk_r1Rev, update_mkStk_inr]
      rfl
    have hlen : (b :: rest).length + 1 = (rest.length + 1) + 1 := by simp
    rw [hlen]
    refine evals_succ hstep ?_
    have hih := ih (Function.update sub c.tm.k₀ (c.inputAlphabet.invFun b :: sub c.tm.k₀))
    simp only [Function.update_self, Function.update_idem, List.reverse_cons, List.map_append,
      List.map_cons, List.map_nil, List.append_assoc, List.singleton_append] at hih ⊢
    exact hih

private lemma encF_evals {f : List Bool → List Bool}
    (c : TM2ComputableInPolyTime id id f) (qRev r2Rev xs es : List Bool) :
    (flip bind (verifTM c).step)^[xs.length + 1]
      (some (auxCfg c .encF [] [] qRev [] [] r2Rev es
        (Function.update (emptySub c.tm) c.tm.k₁ (xs.map c.outputAlphabet.invFun)))) =
      some (auxCfg c .revR2 [] [] qRev [] [] r2Rev ((encodeBitsWithEnd xs).reverse ++ es)
        (emptySub c.tm)) := by
  induction xs generalizing es with
  | nil =>
    refine evals_succ ?_ rfl
    have hup : Function.update (emptySub c.tm) c.tm.k₁ [] = emptySub c.tm := by
      funext k; by_cases hk : k = c.tm.k₁
      · subst hk; simp [emptySub]
      · simp [hk]
    simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk, List.map_nil, hup,
      emptySub, List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none,
      Bool.cond_false, update_mkStk_inr, update_mkStk_expRev, encodeBitsWithEnd,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
    rfl
  | cons b rest ih =>
    have hb : c.outputAlphabet (c.outputAlphabet.invFun b) = b := c.outputAlphabet.right_inv b
    have hstep : (verifTM c).step
        (auxCfg c .encF [] [] qRev [] [] r2Rev es
          (Function.update (emptySub c.tm) c.tm.k₁ ((b :: rest).map c.outputAlphabet.invFun))) =
        some (auxCfg c .encF [] [] qRev [] [] r2Rev (b :: true :: es)
          (Function.update (emptySub c.tm) c.tm.k₁ (rest.map c.outputAlphabet.invFun))) := by
      simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk, List.map_cons,
        Function.update_self, List.head?_cons, List.tail_cons, Option.map_some, hb,
        Option.isSome_some, Bool.cond_true, Option.getD_some, update_mkStk_inr,
        Function.update_idem, update_mkStk_expRev]
      rfl
    have hlen : (b :: rest).length + 1 = (rest.length + 1) + 1 := by simp
    rw [hlen]
    refine evals_succ hstep ?_
    have hih := ih (b :: true :: es)
    have henc : (encodeBitsWithEnd rest).reverse ++ b :: true :: es =
        (encodeBitsWithEnd (b :: rest)).reverse ++ es := by
      simp [encodeBitsWithEnd, List.reverse_cons, List.append_assoc]
    rw [henc] at hih
    exact hih

private lemma revR2_evals {f : List Bool → List Bool}
    (c : TM2ComputableInPolyTime id id f) (qRev acc xs es : List Bool) :
    (flip bind (verifTM c).step)^[xs.length + 1]
      (some (auxCfg c .revR2 [] [] qRev [] acc xs es (emptySub c.tm))) =
      some (auxCfg c .pushR2 [] [] qRev [] (xs.reverse ++ acc) [] es (emptySub c.tm)) := by
  induction xs generalizing acc with
  | nil =>
    refine evals_succ ?_ rfl
    simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, update_mkStk_r2Rev,
      List.reverse_nil, List.nil_append]
    rfl
  | cons b rest ih =>
    have hstep : (verifTM c).step
        (auxCfg c .revR2 [] [] qRev [] acc (b :: rest) es (emptySub c.tm)) =
        some (auxCfg c .revR2 [] [] qRev [] (b :: acc) rest es (emptySub c.tm)) := by
      simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        update_mkStk_r2Rev, update_mkStk_r1]
      rfl
    have hlen : (b :: rest).length + 1 = (rest.length + 1) + 1 := by simp
    rw [hlen]
    refine evals_succ hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: acc)

private lemma pushR2_evals {f : List Bool → List Bool}
    (c : TM2ComputableInPolyTime id id f) (qRev xs es : List Bool) :
    (flip bind (verifTM c).step)^[xs.length + 1]
      (some (auxCfg c .pushR2 [] [] qRev [] xs [] es (emptySub c.tm))) =
      some (auxCfg c .cmpQ [] [] qRev [] [] [] (xs.reverse ++ es) (emptySub c.tm)) := by
  induction xs generalizing es with
  | nil =>
    refine evals_succ ?_ rfl
    simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, update_mkStk_r1,
      List.reverse_nil, List.nil_append]
    rfl
  | cons b rest ih =>
    have hstep : (verifTM c).step
        (auxCfg c .pushR2 [] [] qRev [] (b :: rest) [] es (emptySub c.tm)) =
        some (auxCfg c .pushR2 [] [] qRev [] rest [] (b :: es) (emptySub c.tm)) := by
      simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        update_mkStk_r1, update_mkStk_expRev]
      rfl
    have hlen : (b :: rest).length + 1 = (rest.length + 1) + 1 := by simp
    rw [hlen]
    refine evals_succ hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: es)

private lemma cmpQ_evals_eq {f : List Bool → List Bool}
    (c : TM2ComputableInPolyTime id id f) (xs : List Bool) :
    (flip bind (verifTM c).step)^[xs.length + 1]
      (some (auxCfg c .cmpQ [] [] xs [] [] [] xs (emptySub c.tm))) =
      some (haltList (verifTM c) [true]) := by
  induction xs with
  | nil =>
    refine evals_succ ?_ rfl
    rw [haltList_verifTM]
    simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, beq_self_eq_true, Bool.cond_true, Option.isSome_none,
      Bool.cond_false, update_mkStk_qRev, update_mkStk_expRev, update_mkStk_out]
    rfl
  | cons b rest ih =>
    have hstep : (verifTM c).step
        (auxCfg c .cmpQ [] [] (b :: rest) [] [] [] (b :: rest) (emptySub c.tm)) =
        some (auxCfg c .cmpQ [] [] rest [] [] [] rest (emptySub c.tm)) := by
      simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, beq_self_eq_true, Bool.cond_true, Option.isSome_some,
        update_mkStk_qRev, update_mkStk_expRev]
      rfl
    have hlen : (b :: rest).length + 1 = (rest.length + 1) + 1 := by simp
    rw [hlen]
    exact evals_succ hstep ih

private lemma cmpQ_evals_ne {f : List Bool → List Bool}
    (c : TM2ComputableInPolyTime id id f) (xs ys : List Bool) (hne : xs ≠ ys) :
    ∃ k xs' ys', k ≤ xs.length + 1 ∧ xs'.length ≤ xs.length ∧ ys'.length ≤ ys.length ∧
      (flip bind (verifTM c).step)^[k]
        (some (auxCfg c .cmpQ [] [] xs [] [] [] ys (emptySub c.tm))) =
        some (auxCfg c .rejInp [] [] xs' [] [] [] ys' (emptySub c.tm)) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact (hne rfl).elim
    | cons b t =>
      refine ⟨1, [], t, by simp, by simp, by simp, evals_succ ?_ rfl⟩
      simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
        List.head?_nil, List.tail_nil, List.head?_cons, List.tail_cons,
        update_mkStk_qRev, update_mkStk_expRev]
      rfl
  | cons a rest ih =>
    cases ys with
    | nil =>
      refine ⟨1, rest, [], by simp, by simp, by simp, evals_succ ?_ rfl⟩
      simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
        update_mkStk_qRev, update_mkStk_expRev]
      rfl
    | cons b t =>
      by_cases hab : a = b
      · subst hab
        have hne' : rest ≠ t := fun h => hne (congrArg (List.cons a) h)
        obtain ⟨k, xs', ys', hk, hxs', hys', hev⟩ := ih t hne'
        have hstep : (verifTM c).step
            (auxCfg c .cmpQ [] [] (a :: rest) [] [] [] (a :: t) (emptySub c.tm)) =
            some (auxCfg c .cmpQ [] [] rest [] [] [] t (emptySub c.tm)) := by
          simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
            List.head?_cons, List.tail_cons, beq_self_eq_true, Bool.cond_true, Option.isSome_some,
            update_mkStk_qRev, update_mkStk_expRev]
          rfl
        refine ⟨k + 1, xs', ys', by simp; omega, by simp; omega, by simp; omega,
          evals_succ hstep hev⟩
      · have hbeq : (some a == some b) = false := by simp [hab]
        refine ⟨1, rest, t, by simp, by simp, by simp, evals_succ ?_ rfl⟩
        simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
          List.head?_cons, List.tail_cons, hbeq, Bool.cond_false, update_mkStk_qRev,
          update_mkStk_expRev]
        rfl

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

private lemma haltList_eq_update_emptySub (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk = Function.update (emptySub tm) tm.k₁ s := by
  funext k
  by_cases hk : k = tm.k₁
  · subst hk
    rw [haltList_stk_self, Function.update_self]
  · rw [haltList_stk_ne tm s hk, Function.update_of_ne hk]
    rfl

/-- Total run of `verifTM c` on `encodeBitPair (q, w)`: produces `[R (q, w)]` within the
explicit linear-plus-`c.time` bound. -/
private lemma verif_evals {f : List Bool → List Bool}
    (c : TM2ComputableInPolyTime id id f) (q w : List Bool) :
    let R := decide (w.head? = some false) &&
      (parseAux w.tail false).any (fun r =>
        decide (q = encodeBitPair (f r.1, r.2) ∧ (r.2 ++ [true]) <+: r.1))
    let N := (encodeBitPair (q, w)).length
    ∃ s : ℕ, s ≤ 22 * N + 25 + (4 * maxPushes c.tm + 1) * c.time.eval N ∧
      (flip bind (verifTM c).step)^[s] (some (initList (verifTM c) (encodeBitPair (q, w)))) =
        some (haltList (verifTM c) [R]) := by
  intro R N
  have hN : N = 2 * q.length + 1 + w.length := by
    simp only [N, encodeBitPair, List.length_append, encodeBitsWithEnd_length]
  have hread := readQ_evals c q w []
  simp only [List.append_nil] at hread
  rw [initList_verifTM]
  cases w with
  | nil =>
    have hR : R = false := rfl
    rw [hR]
    have htag : (verifTM c).step
        (auxCfg c .checkTag [] [] q.reverse [] [] [] [] (emptySub c.tm)) =
        some (auxCfg c .rejInp [] [] q.reverse [] [] [] [] (emptySub c.tm)) := by
      simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
        List.head?_nil, List.tail_nil, update_mkStk_inp]
      rfl
    have hrej := reject_evals c [] q.reverse [] [] [] []
    have hcomb := evals_trans (evals_trans hread (evals_succ (k := 0) htag rfl)) hrej
    refine ⟨_, ?_, hcomb⟩
    simp only [List.length_nil, List.length_reverse]
    omega
  | cons tag wt =>
    cases tag with
    | true =>
      have hR : R = false := rfl
      rw [hR]
      have htag : (verifTM c).step
          (auxCfg c .checkTag (true :: wt) [] q.reverse [] [] [] [] (emptySub c.tm)) =
          some (auxCfg c .rejInp wt [] q.reverse [] [] [] [] (emptySub c.tm)) := by
        simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
          List.head?_cons, List.tail_cons, update_mkStk_inp]
        rfl
      have hrej := reject_evals c wt q.reverse [] [] [] []
      have hcomb := evals_trans (evals_trans hread (evals_succ (k := 0) htag rfl)) hrej
      refine ⟨_, ?_, hcomb⟩
      simp only [List.length_nil, List.length_reverse, List.length_cons] at hN ⊢
      omega
    | false =>
      have htag : (verifTM c).step
          (auxCfg c .checkTag (false :: wt) [] q.reverse [] [] [] [] (emptySub c.tm)) =
          some (auxCfg c .parseW wt [] q.reverse [] [] [] [] (emptySub c.tm)) := by
        simp only [FinTM2.step, TM2.step, auxCfg, verifTM, TM2.stepAux, mkStk,
          List.head?_cons, List.tail_cons, beq_self_eq_true, Bool.cond_true, update_mkStk_inp]
        rfl
      have htoParse := evals_trans hread (evals_succ (k := 0) htag rfl)
      cases hp : parseAux wt false with
      | none =>
        have hR : R = false := by simp [R, hp]
        rw [hR]
        obtain ⟨kp, acc', hkp, hacc', hparse⟩ := parseW_evals_none c wt q.reverse [] hp
        have hrej := reject_evals c [] q.reverse acc' [] [] []
        have hcomb := evals_trans (evals_trans htoParse hparse) hrej
        refine ⟨_, ?_, hcomb⟩
        simp only [List.length_nil, List.length_reverse, List.length_cons, Nat.zero_add] at hN hacc' ⊢
        omega
      | some r =>
        obtain ⟨r1, r2⟩ := r
        obtain ⟨hplen, hparse⟩ := parseW_evals_some c wt q.reverse [] r1 r2 hp
        simp only [List.append_nil] at hparse
        have hrev1 := revR1_evals c r2 q.reverse r1.reverse []
        simp only [List.reverse_reverse, List.append_nil] at hrev1
        have htoCmp := evals_trans (evals_trans htoParse hparse) hrev1
        by_cases hpfx : (r2 ++ [true]) <+: r1
        · obtain ⟨tail, htail⟩ := hpfx
          have htailLen : r2.length + 1 + tail.length = r1.length := by
            have := congrArg List.length htail
            simp only [List.length_append, List.length_singleton] at this
            omega
          have hcmp := cmpPfx_evals_true c q.reverse r2 tail [] []
          simp only [List.append_nil] at hcmp
          have hht : r2 ++ true :: tail = r1 := by
            simpa [List.append_assoc] using htail
          rw [hht] at hcmp
          have hsave := saveR1Tail_evals c q.reverse (true :: r2.reverse) tail r2.reverse
          have hr1rev : tail.reverse ++ true :: r2.reverse = r1.reverse := by
            rw [← hht, List.reverse_append, List.reverse_cons, List.append_assoc]
            rfl
          rw [hr1rev] at hsave
          have hload := loadSub_evals c q.reverse r1.reverse r2.reverse (emptySub c.tm)
          simp only [List.reverse_reverse, emptySub, List.append_nil] at hload
          have hinitEq :
              (⟨some (.inr c.tm.main), (c.tm.initialState, (none, none)),
                  mkStk c.tm [] [] q.reverse [] [] r2.reverse []
                    (Function.update (emptySub c.tm) c.tm.k₀ (r1.map c.inputAlphabet.invFun))⟩ :
                  (verifTM c).Cfg) =
                liftCfg c [] [] q.reverse [] [] r2.reverse []
                  (initList c.tm (r1.map c.inputAlphabet.invFun)) := by
            rw [update_emptySub_eq_initStk]
            rfl
          rw [hinitEq] at hload
          have hrun := c.outputsFun r1
          have hsub := iterate_liftCfg c [] [] q.reverse [] [] r2.reverse []
            hrun.steps hrun.evals_in_steps
          simp only [id_eq, Option.map_some] at hsub
          have hhaltEq :
              liftCfg c [] [] q.reverse [] [] r2.reverse []
                (haltList c.tm ((f r1).map c.outputAlphabet.invFun)) =
              auxCfg c .encF [] [] q.reverse [] [] r2.reverse []
                (Function.update (emptySub c.tm) c.tm.k₁ ((f r1).map c.outputAlphabet.invFun)) := by
            dsimp only [liftCfg, auxCfg]
            rw [haltList_eq_update_emptySub]
            rfl
          rw [hhaltEq] at hsub
          have henc := encF_evals c q.reverse r2.reverse (f r1) []
          simp only [List.append_nil] at henc
          have hrev2 := revR2_evals c q.reverse [] r2.reverse (encodeBitsWithEnd (f r1)).reverse
          simp only [List.reverse_reverse, List.append_nil] at hrev2
          have hpush2 := pushR2_evals c q.reverse r2 (encodeBitsWithEnd (f r1)).reverse
          have hexpEq : r2.reverse ++ (encodeBitsWithEnd (f r1)).reverse =
              (encodeBitPair (f r1, r2)).reverse := by
            simp [encodeBitPair, List.reverse_append]
          rw [hexpEq] at hpush2
          have htoCmpQ :=
            evals_trans
              (evals_trans
                (evals_trans
                  (evals_trans
                    (evals_trans
                      (evals_trans
                        (evals_trans htoCmp hcmp) hsave) hload) hsub) henc) hrev2) hpush2
          have hr1N : r1.length ≤ N := by simp [List.length_cons] at hN; omega
          have htimeN : c.time.eval r1.length ≤ c.time.eval N := eval_mono c.time hr1N
          have hstepsN : hrun.steps ≤ c.time.eval N := hrun.steps_le_m.trans htimeN
          have hflen : (f r1).length ≤ N + c.time.eval N * maxPushes c.tm := by
            have h1 := output_length_le c r1
            have h2 := Nat.mul_le_mul_right (maxPushes c.tm) htimeN
            omega
          have hprod : (4 * maxPushes c.tm + 1) * c.time.eval N =
              4 * (c.time.eval N * maxPushes c.tm) + c.time.eval N := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm (maxPushes c.tm)]
          by_cases hqeq : q = encodeBitPair (f r1, r2)
          · have hR : R = true := by
              simp [R, hp, hqeq, show (r2 ++ [true]) <+: r1 from ⟨tail, htail⟩]
            rw [hR]
            have hcmpQ : (flip bind (verifTM c).step)^[q.reverse.length + 1]
                (some (auxCfg c .cmpQ [] [] q.reverse [] [] []
                  (encodeBitPair (f r1, r2)).reverse (emptySub c.tm))) =
                some (haltList (verifTM c) [true]) := by
              rw [← hqeq]
              exact cmpQ_evals_eq c q.reverse
            have hcomb := evals_trans htoCmpQ hcmpQ
            refine ⟨_, ?_, hcomb⟩
            simp only [List.length_reverse, List.length_cons] at hN ⊢
            omega
          · have hR : R = false := by simp [R, hp, hqeq]
            rw [hR]
            have hqne : q.reverse ≠ (encodeBitPair (f r1, r2)).reverse :=
              fun h => hqeq (List.reverse_injective h)
            obtain ⟨kc, xs', ys', hkc, hxs', hys', hcmpQ⟩ :=
              cmpQ_evals_ne c q.reverse (encodeBitPair (f r1, r2)).reverse hqne
            have hrej := reject_evals c [] xs' [] [] [] ys'
            have hcomb := evals_trans (evals_trans htoCmpQ hcmpQ) hrej
            refine ⟨_, ?_, hcomb⟩
            have hexpLen : (encodeBitPair (f r1, r2)).length = 2 * (f r1).length + 1 + r2.length := by
              simp [encodeBitPair, encodeBitsWithEnd_length]
            simp only [List.length_nil, List.length_reverse, List.length_cons, hexpLen] at hN hxs' hys' hkc ⊢
            omega
        · have hR : R = false := by simp [R, hp, hpfx]
          rw [hR]
          obtain ⟨kc, a', r1r', r1', r2r', hkc, ha', hr1r', hr1', hr2r', hcmp⟩ :=
            cmpPfx_evals_false c q.reverse r2 r1 [] [] hpfx
          have hrej := reject_evals c a' q.reverse r1r' r1' r2r' []
          have hcomb := evals_trans (evals_trans htoCmp hcmp) hrej
          refine ⟨_, ?_, hcomb⟩
          simp only [List.length_nil, List.length_reverse, List.length_cons, Nat.zero_add] at hN hr1r' hr2r' ⊢
          omega

end OMA.R_opg_p_vs_np_R1_H2_R1.H2Proof

theorem OMA.solution : OMA.R_opg_p_vs_np_R1_H2_R1.H2 := by
  intro f ⟨c⟩
  let B := OMA.R_opg_p_vs_np_R1_H2_R1.H2Proof.maxPushes c.tm
  let poly : Polynomial ℕ :=
    Polynomial.C 22 * Polynomial.X + Polynomial.C 25 + Polynomial.C (4 * B + 1) * c.time
  refine ⟨{
    tm := OMA.R_opg_p_vs_np_R1_H2_R1.H2Proof.verifTM c
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := poly
    outputsFun := fun qw => ?_
  }⟩
  have hEx := OMA.R_opg_p_vs_np_R1_H2_R1.H2Proof.verif_evals c qw.1 qw.2
  let s := Classical.choose hEx
  have hSpec := Classical.choose_spec hEx
  have hsLe : s ≤ 22 * (encodeBitPair qw).length + 25 +
      (4 * B + 1) * c.time.eval (encodeBitPair qw).length := hSpec.1
  have hEval := hSpec.2
  refine {
    steps := s
    evals_in_steps := ?_
    steps_le_m := ?_
  }
  · have hmap : ∀ l : List Bool, List.map (Equiv.refl Bool).invFun l = l := fun l => List.map_id l
    simp only [Option.map_some, hmap]
    exact hEval
  · simp only [poly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact hsLe
