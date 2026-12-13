import OMAReductions.R_oeis_a325480_R1_H3_R2_H3_R1_H4_R1

/- Width 36. Each range certificate covers all completions of an owner seed.
   At a branch, choose the prime whose possible offsets give the cheapest
   set of subtrees. At each leaf, the pivot's ranks are inconsistent for
   every admissible cofactor. This is a condition on a full completion,
   so the certificate need not visit the owners in sieve order. -/
-- Arithmetic and free-order cover lemmas by @adammcarter, adapted from the sibling width-36 step.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/227235/files
-- Source: https://github.com/adammcarter/open-math-agents/blob/95ee8ce5dc032809b82a1ca01462551615ef1a80/proofs/oeis-a325480.R1.H3.R2.H3.R1.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/aa41c9f58c811ca5f1d6a516465edfe126aa52a1/proofs/oeis-a325480.R1.H3.R2.H1.lean#L7-L234 (via LTS Wiki)
open private A325480Modular.divisorChoices from OMAReductions.R_oeis_a325480_R1_H3_R2
namespace A325480Modular
open private checkOwnerSeed ownerSeed ownerRemainder siftMask nextMaskStates stateMask
  candidateMask remainingChoices checkedRanks prepareTest PreparedTest calculateRank
  PreparedTest.mk PreparedTest.factor PreparedTest.modulus PreparedTest.deltaInverse PreparedTest.period PreparedTest.table
  cachedTable readRank compatibleWith remainingGap lowest highest
  from OMAReductions.R_oeis_a325480_R1_H3_R2
namespace Cert
/-- Light check: the pivot rejects every cofactor, whatever the residue mask. -/
def deadAt (N : ℕ) (state : List (ℕ × ℤ)) (unsel : List ℕ) (pivot : ℕ × ℤ) : Bool :=
  (remainingChoices N state pivot.2 unsel).all fun u =>
    (checkedRanks
      (((state.filter (fun a => a.1 != pivot.1)).map
        fun (q,y) => q^(pivot.2-y).natAbs.factorization q).prod*u) []
      ((state.filter (fun a => a.1 != pivot.1)).filterMap
        fun (q,y) => prepareTest N pivot.1 q (pivot.2-y))).isNone
theorem foldl_zero {α : Type} (f : ℕ → α → ℕ) (l : List α) (h : ∀ u ∈ l, f 0 u = 0) :
    l.foldl f 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, h a (List.mem_cons_self ..)]
    exact ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
theorem candidateMask_dead {N : ℕ} {state : List (ℕ × ℤ)} {unsel : List ℕ} {pivot : ℕ × ℤ}
    (h : deadAt N state unsel pivot = true) (allowed : ℕ) :
    candidateMask N state pivot (remainingChoices N state pivot.2 unsel) allowed = 0 := by
  unfold candidateMask
  apply foldl_zero
  intro u hu
  have hu' := List.all_eq_true.mp h u hu
  simp only [Option.isNone_iff_eq_none] at hu'
  simp only [hu']
  split <;> simp_all
theorem foldl_kill {α : Type} (g : ℕ → α → ℕ) (hz : ∀ x, g 0 x = 0) (l : List α) (x : α)
    (hx : x ∈ l) (hk : ∀ m, g m x = 0) (a : ℕ) : l.foldl g a = 0 := by
  induction l generalizing a with
  | nil => cases hx
  | cons y l ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hk]
      exact foldl_zero g l (fun u _ => hz u)
    · exact ih hx _
theorem stateMask_dead {N : ℕ} {state : List (ℕ × ℤ)} {unsel : List ℕ} {pivot : ℕ × ℤ}
    (hp : pivot ∈ state) (h : deadAt N state unsel pivot = true) (allowed : ℕ) :
    stateMask N state unsel allowed = 0 := by
  unfold stateMask
  refine foldl_kill _ (fun x => by simp) state pivot hp (fun m => ?_) allowed
  split
  · rfl
  · exact candidateMask_dead h m
theorem siftMask_nil (N : ℕ) (rem : List ℕ) : siftMask N rem [] = [] := by
  induction rem with
  | nil => rfl
  | cons p rem ih => simp [siftMask, nextMaskStates]
theorem siftMask_cons (N p : ℕ) (rem : List ℕ) (states : List (List (ℕ × ℤ) × ℕ)) :
    siftMask N (p :: rem) states = siftMask N rem (nextMaskStates N p rem states) := by
  rw [siftMask]
  split
  · rename_i h
    rw [List.isEmpty_iff.mp h, siftMask_nil]
  · rfl
theorem nextMaskStates_flat (N p : ℕ) (rem : List ℕ) (states : List (List (ℕ × ℤ) × ℕ)) :
    nextMaskStates N p rem states = states.flatMap fun s => nextMaskStates N p rem [s] := by
  simp [nextMaskStates]
theorem siftMask_split (N : ℕ) (rem : List ℕ) (states : List (List (ℕ × ℤ) × ℕ)) :
    siftMask N rem states = [] ↔ ∀ s ∈ states, siftMask N rem [s] = [] := by
  induction rem generalizing states with
  | nil =>
    cases states with
    | nil => simp [siftMask]
    | cons s t =>
      simp only [siftMask]
      constructor
      · intro h; cases h
      · intro h; exact absurd (h s (List.mem_cons_self ..)) (by simp)
  | cons p rem ih =>
    simp only [siftMask_cons]
    rw [ih, nextMaskStates_flat]
    constructor
    · intro h s hs
      rw [ih]
      intro t ht
      exact h t (List.mem_flatMap.mpr ⟨s,hs,ht⟩)
    · intro h t ht
      obtain ⟨s,hs,ht⟩ := List.mem_flatMap.mp ht
      exact (ih _).mp (h s hs) t ht
/-- A state is finished: its mask dies, or everything below it dies. -/
def Done (N : ℕ) (rem : List ℕ) (state : List (ℕ × ℤ)) : Prop :=
  ∀ a, stateMask N state rem a = 0 ∨ siftMask N rem [(state,stateMask N state rem a)] = []
def offsets (N : ℕ) : List ℤ := (List.range (2*N-1)).map fun (j : ℕ) => (j : ℤ)-((N-1 : ℕ) : ℤ)
def valid (N : ℕ) (state : List (ℕ × ℤ)) (x : ℤ) : Bool :=
  state.all (fun (_,y) => x != y && (x-y).natAbs < N)
theorem expand_sound {N p : ℕ} {rem : List ℕ} {state : List (ℕ × ℤ)}
    (h : ∀ x ∈ offsets N, valid N state x = true → Done N rem ((p,x) :: state)) (b : ℕ) :
    siftMask N (p :: rem) [(state,b)] = [] := by
  rw [siftMask_cons, siftMask_split]
  intro t ht
  simp only [nextMaskStates, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_filterMap] at ht
  obtain ⟨x,hx,hx2⟩ := ht
  split at hx2
  · rename_i hv
    split at hx2
    · cases hx2
    · rename_i hne
      cases hx2
      rcases h x hx hv b with h0 | h0
      · exact absurd h0 hne
      · exact h0
  · cases hx2

def deadIdx (N : ℕ) (state : List (ℕ × ℤ)) (unsel : List ℕ) (k : ℕ) : Bool :=
  match state[k]? with
  | some pivot => deadAt N state unsel pivot
  | none => false

def seedSt (N i : ℕ) : List (ℕ × ℤ) := [(3,(i : ℤ)-((N-1 : ℕ) : ℤ)),(2,0)]

end Cert
namespace Fast
def inP (q : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight 140132362412 q) 1) 1
def dec (N j : ℕ) : ℤ := (j : ℤ)-((N-1 : ℕ) : ℤ)
def decS (N : ℕ) (a : ℕ × ℕ) : ℕ × ℤ := (a.1,dec N a.2)
def fdist (a b : ℕ) : ℕ := Nat.add (Nat.sub a b) (Nat.sub b a)
def vgo (q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, n => bif Nat.beq (Nat.mod n q) 0 then Nat.succ (vgo q f (Nat.div n q)) else 0
def vq (q n : ℕ) : ℕ := bif Nat.beq n 0 then 0 else vgo q 7 n
def lgo (q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, n => bif Nat.ble q n then Nat.succ (lgo q f (Nat.div n q)) else 0
def lg (q n : ℕ) : ℕ := lgo q 7 n
def tup (t : PreparedTest) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (PreparedTest.factor t,PreparedTest.modulus t,PreparedTest.deltaInverse t,PreparedTest.period t,PreparedTest.table t)
def finv (m q t : ℕ) : ℕ :=
  (fun di => bif Nat.beq (Nat.mod (Nat.mul di t) m) 1 then di else (t.gcdA m % (m : ℤ)).toNat)
    (Nat.mod (Nat.pow t (Nat.sub (Nat.sub m (Nat.div m q)) 1)) m)
def prepK (p g m t : ℕ) : Option PreparedTest :=
  match cachedTable p m with
  | none => none
  | some (_,T,tb) => some (PreparedTest.mk g m (t.gcdA m % (m : ℤ)).toNat T tb)
def fprepK (p q g m t : ℕ) : Option (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  match cachedTable p m with
  | none => none
  | some (_,T,tb) => some (g,m,finv m q t,T,tb)
def fprepD (N p q : ℕ) (neg : Bool) (d : ℕ) : Option (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (fun g => (fun m =>
      fprepK p q g m ((fun t0 => bif neg then Nat.mod (Nat.sub m t0) m else t0) (Nat.mod (Nat.div d g) m)))
    (Nat.div (Nat.pow q (Nat.succ (lg q (Nat.sub N 1)))) g)) (Nat.pow q (vq q d))
def frank (c f m di T tb : ℕ) : ℕ :=
  (fun ir => bif Nat.blt ir T then Nat.mod (Nat.sub T ir) T else T)
    (Nat.mod (Nat.shiftRight tb (Nat.mul 11 (Nat.mod (Nat.mul di (Nat.mod (Nat.div c f) m)) m))) 2048)
def fcompat (T r : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (T2,r2) :: rest => (fun g => Nat.beq (Nat.mod r g) (Nat.mod r2 g)) (Nat.gcd T T2) && fcompat T r rest
def fcr (c : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => false
  | known, (f,m,di,T,tb) :: rest =>
    (fun r => bif Nat.blt r T && fcompat T r known then fcr c ((T,r) :: known) rest else true)
      (frank c f m di T tb)
def fallK (g : ℕ → Bool) (q : ℕ) : ℕ → ℕ → Bool
  | 0, acc => g acc
  | e+1, acc => g acc && fallK g q e (Nat.mul acc q)
def fall (f : ℕ → Bool) : List (ℕ × ℕ) → ℕ → Bool
  | [], acc => f acc
  | (q,e) :: rest, acc => fallK (fun a => fall f rest a) q e acc
def flo : List (ℕ × ℕ) → ℕ → ℕ
  | [], a => a
  | (_,j) :: r, a => flo r (bif Nat.ble a j then a else j)
def fhi : List (ℕ × ℕ) → ℕ → ℕ
  | [], a => a
  | (_,j) :: r, a => fhi r (bif Nat.ble j a then a else j)
def fcap (N : ℕ) (st : List (ℕ × ℕ)) (jp : ℕ) : ℕ :=
  Nat.sub (Nat.sub N 1)
    ((fun a b => bif Nat.ble a b then a else b) (Nat.sub jp (flo st jp)) (Nat.sub (fhi st jp) jp))
def fkn (jp : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q,j) :: r => Nat.mul (Nat.pow q (vq q (fdist jp j))) (fkn jp r)
def fguard (N : ℕ) (st : List (ℕ × ℕ)) (unsel : List ℕ) : Bool :=
  Nat.ble N 40 && st.all (fun a => inP a.1 && Nat.blt a.2 80) && unsel.all inP
def fdeadAt (N : ℕ) (st : List (ℕ × ℕ)) (unsel : List ℕ) (pv : ℕ × ℕ) : Bool :=
  bif fguard N st unsel && inP pv.1 && Nat.blt pv.2 80 then
    (fun others =>
      fall (fun c => fcr c [] (others.filterMap fun a =>
          fprepD N pv.1 a.1 (Nat.blt pv.2 a.2) (fdist pv.2 a.2)))
        (unsel.map fun q => (q,lg q (fcap N st pv.2))) (fkn pv.2 others))
      (st.filter fun a => !(Nat.beq a.1 pv.1))
  else Cert.deadAt N (st.map (decS N)) unsel (decS N pv)
def fvalid (N j : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (_,i) :: r => !(Nat.beq j i) && Nat.blt (fdist j i) N && fvalid N j r
def fdeadIdx (N : ℕ) (st : List (ℕ × ℕ)) (unsel : List ℕ) (k : ℕ) : Bool :=
  match st[k]? with
  | some pv => fdeadAt N st unsel pv
  | none => false
def fkids (N p : ℕ) (f : List (ℕ × ℕ) → ℕ → Option ℕ) (st : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, c => some c
  | n+1, j, c =>
    bif fvalid N j st then
      match f ((p,j) :: st) c with
      | none => none
      | some c' => fkids N p f st n (Nat.succ j) c'
    else fkids N p f st n (Nat.succ j) c

theorem nbeq (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff]; simp
theorem nblt (a b : ℕ) : Nat.blt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.blt]
theorem nmod (a b : ℕ) : Nat.mod a b = a % b := rfl
theorem nble (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff]; simp
theorem inP_lt {q : ℕ} (h : inP q = true) : q < 38 := by
  by_contra hq
  have h38 : 38 ≤ q := by omega
  have h0 : Nat.shiftRight 140132362412 q = 0 := by
    change 140132362412 >>> q = 0
    rw [Nat.shiftRight_eq_div_pow]
    apply Nat.div_eq_of_lt
    calc 140132362412 < 2^38 := by norm_num
      _ ≤ 2^q := Nat.pow_le_pow_right (by norm_num) h38
  rw [inP, h0] at h
  exact absurd h (by decide)
theorem inP_prime {q : ℕ} (h : inP q = true) : q.Prime := by
  have hq := inP_lt h
  interval_cases q <;> first | exact absurd h (by decide) | norm_num
theorem vgo_eq {q : ℕ} (hq : q.Prime) : ∀ (f n : ℕ), n ≠ 0 → n < q^f → vgo q f n = n.factorization q
  | 0, n, h0, h => by
    simp at h; exact absurd h h0
  | f+1, n, h0, h => by
    rw [vgo]
    by_cases hd : q ∣ n
    · have hm : Nat.beq (Nat.mod n q) 0 = true := by
        rw [nbeq, decide_eq_true_eq]; exact Nat.mod_eq_zero_of_dvd hd
      rw [hm, cond_true]
      obtain ⟨k,rfl⟩ := hd
      have hk : k ≠ 0 := by rintro rfl; simp at h0
      have hdiv : Nat.div (q*k) q = k := Nat.mul_div_cancel_left k hq.pos
      have hlt : k < q^f := by
        rw [pow_succ'] at h; exact Nat.lt_of_mul_lt_mul_left h
      rw [hdiv, vgo_eq hq f k hk hlt, Nat.factorization_mul hq.ne_zero hk]
      simp [hq.factorization_self]; omega
    · have hm : Nat.beq (Nat.mod n q) 0 = false := by
        rw [nbeq, decide_eq_false_iff_not]; exact fun h => hd (Nat.dvd_of_mod_eq_zero h)
      rw [hm, cond_false, Nat.factorization_eq_zero_of_not_dvd hd]
theorem vq_eq {q n : ℕ} (hq : q.Prime) (hn : n < q^7) : vq q n = n.factorization q := by
  unfold vq
  by_cases h0 : n = 0
  · subst h0; simp
  · have : Nat.beq n 0 = false := by rw [nbeq, decide_eq_false_iff_not]; exact h0
    rw [this, cond_false]; exact vgo_eq hq 7 n h0 hn
theorem lgo_eq {q : ℕ} (hq : 1 < q) : ∀ (f n : ℕ), n < q^f → lgo q f n = Nat.log q n
  | 0, n, h => by
    have h0 : n = 0 := by simpa using h
    subst h0; simp [lgo]
  | f+1, n, h => by
    rw [lgo]
    by_cases hle : q ≤ n
    · have hm : Nat.ble q n = true := by rw [nble, decide_eq_true_eq]; exact hle
      rw [hm, cond_true, Nat.log_of_one_lt_of_le hq hle]
      have hlt : n / q < q^f := Nat.div_lt_of_lt_mul (by rw [pow_succ'] at h; exact h)
      show lgo q f (n / q) + 1 = _
      rw [lgo_eq hq f (n / q) hlt]
    · have hm : Nat.ble q n = false := by rw [nble, decide_eq_false_iff_not]; exact hle
      rw [hm, cond_false, Nat.log_of_lt (not_le.mp hle)]
theorem lg_eq {q n : ℕ} (hq : 1 < q) (hn : n < q^7) : lg q n = Nat.log q n := lgo_eq hq 7 n hn
theorem small_lt {q n : ℕ} (hq : 1 < q) (hn : n < 128) : n < q^7 :=
  lt_of_lt_of_le hn (le_trans (by norm_num : 128 ≤ 2^7) (Nat.pow_le_pow_left hq 7))
theorem fallK_eq (g : ℕ → Bool) (q : ℕ) : ∀ (e acc : ℕ),
    fallK g q e acc = (List.range (e+1)).all fun k => g (acc * q^k)
  | 0, acc => by simp [fallK]
  | e+1, acc => by
    rw [fallK, fallK_eq g q e, List.range_succ_eq_map (n := e+1), List.all_cons, List.all_map]
    simp [Function.comp_def, pow_succ', mul_assoc]
theorem dc_nil : A325480Modular.divisorChoices [] = [1] := rfl
theorem dc_cons (p e : ℕ) (rest : List (ℕ × ℕ)) : A325480Modular.divisorChoices ((p,e) :: rest) =
    (List.range (e+1)).flatMap fun k => (A325480Modular.divisorChoices rest).map fun d => p^k*d := by
  rw [A325480Modular.divisorChoices]
theorem fall_eq (f : ℕ → Bool) : ∀ (l : List (ℕ × ℕ)) (acc : ℕ),
    fall f l acc = (A325480Modular.divisorChoices l).all fun d => f (acc * d)
  | [], acc => by simp [fall, dc_nil]
  | (q,e) :: rest, acc => by
    rw [fall, fallK_eq, dc_cons, List.all_flatMap]
    congr 1; funext k
    rw [fall_eq f rest, List.all_map]
    simp [Function.comp_def, mul_assoc]
theorem fcompat_eq (T r : ℕ) : ∀ known : List (ℕ × ℕ), fcompat T r known = compatibleWith (T,r) known
  | [] => rfl
  | (T2,r2) :: rest => by
    rw [fcompat, fcompat_eq T r rest]
    simp only [compatibleWith, List.all_cons, nbeq, nmod]
    congr 1
theorem rank_eq (c : ℕ) (t : PreparedTest) : calculateRank c t = (PreparedTest.period t,
    frank c (PreparedTest.factor t) (PreparedTest.modulus t) (PreparedTest.deltaInverse t)
      (PreparedTest.period t) (PreparedTest.table t)) := by
  unfold calculateRank frank readRank
  simp only [nblt, Bool.cond_eq_ite, decide_eq_true_eq]
  rfl
theorem fcr_eq (c : ℕ) : ∀ (ts : List PreparedTest) (known : List (ℕ × ℕ)),
    fcr c known (ts.map tup) = (checkedRanks c known ts).isNone
  | [], known => by simp [fcr, checkedRanks]
  | t :: rest, known => by
    show fcr c known ((PreparedTest.factor t,PreparedTest.modulus t,PreparedTest.deltaInverse t,
      PreparedTest.period t,PreparedTest.table t) :: rest.map tup) = _
    rw [fcr, checkedRanks]
    simp only [rank_eq, fcompat_eq, fcr_eq c rest, nblt, Bool.cond_eq_ite, Bool.and_eq_true, decide_eq_true_eq]
    split <;> simp
theorem inv_unique {m t di : ℕ} (hdi : di % m = di) (h : (di * t) % m = 1) :
    (t.gcdA m % (m : ℤ)).toNat = di := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.mod_zero] at h
    have hd1 : di = 1 := Nat.dvd_one.mp (Dvd.intro t h)
    subst hd1
    have ht1 : t = 1 := by simpa using h
    subst ht1
    first | decide | rfl | simp
  · have hdm : di < m := by rw [← hdi]; exact Nat.mod_lt _ hm
    have hm1 : m ≠ 1 := by
      rintro rfl
      rw [Nat.mod_one] at h
      exact absurd h (by decide)
    have hmz : ((m : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    have ha : (((t.gcdA m % (m : ℤ)).toNat : ℕ) : ℤ) = t.gcdA m % (m : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hmz)
    have halt : (t.gcdA m % (m : ℤ)).toNat < m := by
      have := Int.emod_lt_of_pos (t.gcdA m) (by exact_mod_cast hm : (0 : ℤ) < (m : ℤ))
      omega
    have h1 : ((di : ZMod m)) * (t : ZMod m) = 1 := by
      have : ((di * t : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
        rw [← ZMod.natCast_mod (di * t) m, h]
      simpa using this
    have hcop : Nat.Coprime t m := by
      apply Nat.coprime_of_mul_modEq_one di
      show (t * di) % m = 1 % m
      rw [mul_comm, h, Nat.mod_eq_of_lt (by omega)]
    have h2 : (t : ZMod m) * ((t.gcdA m % (m : ℤ)).toNat : ZMod m) = 1 := by
      have hb := Nat.gcd_eq_gcd_ab t m
      rw [hcop] at hb
      have hb' := congrArg (fun z : ℤ => (z : ZMod m)) hb
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        add_zero, Nat.cast_one, Int.cast_one] at hb'
      have hc : (((t.gcdA m % (m : ℤ)).toNat : ℕ) : ZMod m) = ((t.gcdA m : ℤ) : ZMod m) := by
        rw [← Int.cast_natCast, ha, ZMod.intCast_mod]
      rw [hc, ← hb']
    have he : (((t.gcdA m % (m : ℤ)).toNat : ℕ) : ZMod m) = (di : ZMod m) := by
      calc (((t.gcdA m % (m : ℤ)).toNat : ℕ) : ZMod m)
          = ((di : ZMod m) * (t : ZMod m)) * ((t.gcdA m % (m : ℤ)).toNat : ZMod m) := by rw [h1, one_mul]
        _ = (di : ZMod m) * ((t : ZMod m) * ((t.gcdA m % (m : ℤ)).toNat : ZMod m)) := by ring
        _ = (di : ZMod m) := by rw [h2, mul_one]
    exact Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ _).mp he) halt hdm
theorem finv_eq (m q t : ℕ) : finv m q t = (t.gcdA m % (m : ℤ)).toNat := by
  unfold finv
  show (bif Nat.beq (Nat.mod (Nat.mul (Nat.mod (Nat.pow t (Nat.sub (Nat.sub m (Nat.div m q)) 1)) m) t) m) 1
    then Nat.mod (Nat.pow t (Nat.sub (Nat.sub m (Nat.div m q)) 1)) m else _) = _
  cases hc : Nat.beq (Nat.mod (Nat.mul (Nat.mod (Nat.pow t (Nat.sub (Nat.sub m (Nat.div m q)) 1)) m) t) m) 1
  · rfl
  · rw [nbeq, decide_eq_true_eq] at hc
    rw [cond_true]
    exact (inv_unique (Nat.mod_mod _ _) hc).symm
theorem fprepK_eq (p q g m t : ℕ) : fprepK p q g m t = (prepK p g m t).map tup := by
  unfold fprepK prepK
  cases cachedTable p m with
  | none => rfl
  | some x =>
    obtain ⟨m',T,tb⟩ := x
    show some (g,m,finv m q t,T,tb) = _
    rw [finv_eq]; rfl
theorem prepareTest_K (N p q : ℕ) (d : ℤ) : prepareTest N p q d =
    prepK p (q^d.natAbs.factorization q) (q^(Nat.log q (N-1)+1)/q^d.natAbs.factorization q)
      ((d/((q^d.natAbs.factorization q : ℕ) : ℤ)) %
        ((q^(Nat.log q (N-1)+1)/q^d.natAbs.factorization q : ℕ) : ℤ)).toNat := rfl
theorem neg_mod (a M : ℕ) : ((-(a : ℤ)) % (M : ℤ)).toNat = (M - a % M) % M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hle : a % M ≤ M := (Nat.mod_lt a hM).le
    have h1 : (((M - a % M : ℕ)) : ℤ) = (M : ℤ) - (a : ℤ) % (M : ℤ) := by
      rw [Nat.cast_sub hle, Int.natCast_mod]
    have h2 : (-(a : ℤ)) % (M : ℤ) = ((M : ℤ) - (a : ℤ) % (M : ℤ)) % (M : ℤ) := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
      have h3 : -(a : ℤ) - ((M : ℤ) - (a : ℤ) % (M : ℤ)) = (M : ℤ) * (-(1 + (a : ℤ) / (M : ℤ))) := by
        have := Int.emod_add_mul_ediv (a : ℤ) (M : ℤ)
        linarith
      rw [h3, Int.mul_emod_right]
    rw [h2, ← h1, ← Int.natCast_mod, Int.toNat_natCast]
theorem prepareTest_nat {N q d : ℕ} (p : ℕ) (neg : Bool) (hq : q.Prime) (hd : d < 128) (hN : N ≤ 128) :
    prepareTest N p q (bif neg then -(d : ℤ) else (d : ℤ)) =
      prepK p (q ^ vq q d) (q ^ (lg q (N - 1) + 1) / q ^ vq q d)
        (bif neg then (q ^ (lg q (N - 1) + 1) / q ^ vq q d - d / q ^ vq q d % (q ^ (lg q (N - 1) + 1) / q ^ vq q d)) %
            (q ^ (lg q (N - 1) + 1) / q ^ vq q d)
          else d / q ^ vq q d % (q ^ (lg q (N - 1) + 1) / q ^ vq q d)) := by
  have hna : (bif neg then -(d : ℤ) else (d : ℤ)).natAbs = d := by cases neg <;> simp
  have hGd : q ^ vq q d ∣ d := by
    rw [vq_eq hq (small_lt hq.one_lt hd)]; exact Nat.ordProj_dvd d q
  rw [prepareTest_K, hna, ← vq_eq hq (small_lt hq.one_lt hd),
    ← lg_eq hq.one_lt (small_lt hq.one_lt (by omega : N - 1 < 128))]
  generalize q ^ vq q d = G at hGd ⊢
  generalize q ^ (lg q (N - 1) + 1) / G = M
  congr 1
  cases neg
  · show ((d : ℤ) / (G : ℤ) % (M : ℤ)).toNat = d / G % M
    have : (d : ℤ) / (G : ℤ) % (M : ℤ) = ((d / G % M : ℕ) : ℤ) := by norm_cast
    rw [this, Int.toNat_natCast]
  · show ((-(d : ℤ)) / (G : ℤ) % (M : ℤ)).toNat = (M - d / G % M) % M
    have : (d : ℤ) / (G : ℤ) = ((d / G : ℕ) : ℤ) := by norm_cast
    rw [Int.neg_ediv_of_dvd (Int.natCast_dvd_natCast.mpr hGd), this, neg_mod]
theorem fprepD_eq {N q d : ℕ} (p : ℕ) (neg : Bool) (hq : q.Prime) (hd : d < 128) (hN : N ≤ 128) :
    fprepD N p q neg d = (prepareTest N p q (bif neg then -(d : ℤ) else (d : ℤ))).map tup := by
  rw [prepareTest_nat p neg hq hd hN, ← fprepK_eq]; rfl
theorem flo_eq (N : ℕ) : ∀ (st : List (ℕ × ℕ)) (a : ℕ),
    (st.map (decS N)).foldl (fun low w => min low w.2) (dec N a) = dec N (flo st a)
  | [], a => rfl
  | (q,j) :: r, a => by
    rw [List.map_cons, List.foldl_cons, flo, ← flo_eq N r]
    congr 1
    show min (dec N a) (dec N j) = _
    rw [nble]
    by_cases h : a ≤ j
    · have : dec N a ≤ dec N j := by unfold dec; omega
      rw [min_eq_left this]; simp [h]
    · have : dec N j ≤ dec N a := by unfold dec; omega
      rw [min_eq_right this]; simp [h]
theorem fhi_eq (N : ℕ) : ∀ (st : List (ℕ × ℕ)) (a : ℕ),
    (st.map (decS N)).foldl (fun high w => max high w.2) (dec N a) = dec N (fhi st a)
  | [], a => rfl
  | (q,j) :: r, a => by
    rw [List.map_cons, List.foldl_cons, fhi, ← fhi_eq N r]
    congr 1
    show max (dec N a) (dec N j) = _
    rw [nble]
    by_cases h : j ≤ a
    · have : dec N j ≤ dec N a := by unfold dec; omega
      rw [max_eq_left this]; simp [h]
    · have : dec N a ≤ dec N j := by unfold dec; omega
      rw [max_eq_right this]; simp [h]
theorem fcap_eq (N : ℕ) (st : List (ℕ × ℕ)) (jp : ℕ) :
    remainingGap N (st.map (decS N)) (dec N jp) = fcap N st jp := by
  show N - 1 - min (dec N jp - (st.map (decS N)).foldl (fun low w => min low w.2) (dec N jp)).toNat
      ((st.map (decS N)).foldl (fun high w => max high w.2) (dec N jp) - dec N jp).toNat =
    N - 1 - (bif Nat.ble (jp - flo st jp) (fhi st jp - jp) then jp - flo st jp else fhi st jp - jp)
  rw [flo_eq, fhi_eq]
  have h1 : (dec N jp - dec N (flo st jp)).toNat = jp - flo st jp := by unfold dec; omega
  have h2 : (dec N (fhi st jp) - dec N jp).toNat = fhi st jp - jp := by unfold dec; omega
  rw [h1, h2, nble]
  by_cases h : jp - flo st jp ≤ fhi st jp - jp
  · rw [min_eq_left h]; simp [h]
  · rw [min_eq_right (not_le.mp h).le]; simp [h]
theorem fkn_eq (N jp : ℕ) : ∀ (o : List (ℕ × ℕ)), (∀ a ∈ o, a.1.Prime ∧ fdist jp a.2 < 128) →
    ((o.map (decS N)).map fun (q,y) => q^(dec N jp - y).natAbs.factorization q).prod = fkn jp o
  | [], _ => rfl
  | (q,j) :: r, h => by
    have hq := h (q,j) (List.mem_cons_self ..)
    rw [List.map_cons, List.map_cons, List.prod_cons, fkn,
      fkn_eq N jp r (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    show q ^ (dec N jp - dec N j).natAbs.factorization q * _ = q ^ vq q (fdist jp j) * _
    have hn : (dec N jp - dec N j).natAbs = fdist jp j := by
      unfold dec; show _ = (jp - j) + (j - jp); omega
    rw [hn, vq_eq hq.1 (small_lt hq.1.one_lt hq.2)]
theorem dsub (N a b : ℕ) : dec N a - dec N b =
    bif Nat.blt a b then -((fdist a b : ℕ) : ℤ) else ((fdist a b : ℕ) : ℤ) := by
  have hf : fdist a b = (a - b) + (b - a) := rfl
  rw [nblt, hf]; unfold dec
  by_cases h : a < b
  · rw [decide_eq_true h, cond_true]; omega
  · rw [decide_eq_false h, cond_false]; omega
theorem ftests_eq {N : ℕ} (p jp : ℕ) (hN : N ≤ 128) : ∀ (o : List (ℕ × ℕ)),
    (∀ a ∈ o, a.1.Prime ∧ fdist jp a.2 < 128) →
    (o.filterMap fun a => fprepD N p a.1 (Nat.blt jp a.2) (fdist jp a.2)) =
      ((o.map (decS N)).filterMap fun (q,y) => prepareTest N p q (dec N jp - y)).map tup
  | [], _ => rfl
  | (q,j) :: r, h => by
    have hq := h (q,j) (List.mem_cons_self ..)
    have ih := ftests_eq p jp hN r (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have e : fprepD N p q (Nat.blt jp j) (fdist jp j) =
        (prepareTest N p q (dec N jp - dec N j)).map tup := by
      rw [dsub]; exact fprepD_eq p _ hq.1 hq.2 hN
    simp only [List.map_cons, List.filterMap_cons, ih, decS, e]
    cases prepareTest N p q (dec N jp - dec N j) <;> simp
theorem rc_eq (N : ℕ) (st : List (ℕ × ℤ)) (x : ℤ) (u : List ℕ) : remainingChoices N st x u =
    A325480Modular.divisorChoices (u.map fun q => (q,Nat.log q (remainingGap N st x))) := rfl
theorem deadAt_fast {N : ℕ} {st : List (ℕ × ℕ)} {unsel : List ℕ} {pv : ℕ × ℕ} (hN : N ≤ 40)
    (hst : ∀ a ∈ st, a.1.Prime ∧ a.2 < 80) (hun : ∀ q ∈ unsel, q.Prime) (hp : pv.2 < 80) :
    Cert.deadAt N (st.map (decS N)) unsel (decS N pv) =
      fall (fun c => fcr c [] ((st.filter fun a => !(Nat.beq a.1 pv.1)).filterMap fun a =>
          fprepD N pv.1 a.1 (Nat.blt pv.2 a.2) (fdist pv.2 a.2)))
        (unsel.map fun q => (q,lg q (fcap N st pv.2)))
        (fkn pv.2 (st.filter fun a => !(Nat.beq a.1 pv.1))) := by
  have hfil : (st.map (decS N)).filter (fun a => a.1 != (decS N pv).1) =
      (st.filter fun a => !(Nat.beq a.1 pv.1)).map (decS N) := by
    rw [List.filter_map]; congr 1
    apply List.filter_congr; intro a _
    show (a.1 != pv.1) = !(Nat.beq a.1 pv.1)
    rw [nbeq]; rfl
  have ho : ∀ a ∈ st.filter (fun a => !(Nat.beq a.1 pv.1)), a.1.Prime ∧ fdist pv.2 a.2 < 128 := by
    intro a ha
    have h := hst a (List.mem_filter.mp ha).1
    refine ⟨h.1,?_⟩
    have hf : fdist pv.2 a.2 = (pv.2 - a.2) + (a.2 - pv.2) := rfl
    omega
  have hcap : fcap N st pv.2 < 128 := by
    have : fcap N st pv.2 ≤ N - 1 := Nat.sub_le _ _
    omega
  have hl : (unsel.map fun q => (q,Nat.log q (remainingGap N (st.map (decS N)) (decS N pv).2))) =
      unsel.map fun q => (q,lg q (fcap N st pv.2)) := by
    apply List.map_congr_left; intro q hq
    show (q,Nat.log q (remainingGap N (st.map (decS N)) (dec N pv.2))) = _
    rw [fcap_eq, lg_eq (hun q hq).one_lt (small_lt (hun q hq).one_lt hcap)]
  unfold Cert.deadAt
  rw [rc_eq, hl, hfil, fall_eq]
  show ((A325480Modular.divisorChoices _).all fun u => (checkedRanks
    ((((st.filter fun a => !(Nat.beq a.1 pv.1)).map (decS N)).map
      fun (q,y) => q^(dec N pv.2-y).natAbs.factorization q).prod*u) []
    (((st.filter fun a => !(Nat.beq a.1 pv.1)).map (decS N)).filterMap
      fun (q,y) => prepareTest N pv.1 q (dec N pv.2-y))).isNone) = _
  rw [fkn_eq N pv.2 _ ho, ftests_eq pv.1 pv.2 (by omega) _ ho]
  simp only [fcr_eq]
theorem fdeadAt_eq (N : ℕ) (st : List (ℕ × ℕ)) (unsel : List ℕ) (pv : ℕ × ℕ) :
    fdeadAt N st unsel pv = Cert.deadAt N (st.map (decS N)) unsel (decS N pv) := by
  unfold fdeadAt
  cases hg : (fguard N st unsel && inP pv.1 && Nat.blt pv.2 80)
  · rfl
  · rw [cond_true]
    simp only [fguard, Bool.and_eq_true, List.all_eq_true, nble, nblt, decide_eq_true_eq] at hg
    obtain ⟨⟨⟨⟨hN,hst⟩,hun⟩,hp1⟩,hp2⟩ := hg
    exact (deadAt_fast hN (fun a ha => ⟨inP_prime (hst a ha).1,(hst a ha).2⟩)
      (fun q hq => inP_prime (hun q hq)) hp2).symm
theorem fvalid_eq (N j : ℕ) : ∀ st : List (ℕ × ℕ),
    fvalid N j st = Cert.valid N (st.map (decS N)) (dec N j)
  | [] => rfl
  | (q,i) :: r => by
    rw [fvalid, fvalid_eq N j r]
    show _ = ((dec N j != dec N i && decide ((dec N j - dec N i).natAbs < N)) &&
      Cert.valid N (r.map (decS N)) (dec N j))
    have hn : (dec N j - dec N i).natAbs = fdist j i := by
      unfold dec; show _ = (j - i) + (i - j); omega
    have hne : (dec N j != dec N i) = !(Nat.beq j i) := by
      rw [nbeq]; unfold dec
      by_cases h : j = i <;> simp [h]
    rw [hn, hne, nblt]
theorem fdeadIdx_eq (N : ℕ) (st : List (ℕ × ℕ)) (unsel : List ℕ) (k : ℕ) :
    fdeadIdx N st unsel k = Cert.deadIdx N (st.map (decS N)) unsel k := by
  unfold fdeadIdx Cert.deadIdx
  rw [List.getElem?_map]
  cases st[k]? with
  | none => rfl
  | some pv => exact fdeadAt_eq N st unsel pv

end Fast
namespace Free
open Cert
/-! ### Rank lists: failing depends only on the set of tests -/
theorem cw_cons (r a : ℕ × ℕ) (k : List (ℕ × ℕ)) : compatibleWith r (a :: k) = true ↔
    r.2 % r.1.gcd a.1 = a.2 % r.1.gcd a.1 ∧ compatibleWith r k = true := by
  unfold compatibleWith
  simp [List.all_cons]
theorem cw_nil (r : ℕ × ℕ) : compatibleWith r [] = true := rfl
theorem cr_some (c : ℕ) : ∀ (ts : List PreparedTest) (k : List (ℕ × ℕ)),
    (checkedRanks c k ts).isSome = true ↔
      (∀ t ∈ ts, (calculateRank c t).2 < (calculateRank c t).1 ∧
        compatibleWith (calculateRank c t) k = true) ∧
      ts.Pairwise (fun t t' => (calculateRank c t').2 % (calculateRank c t').1.gcd (calculateRank c t).1
        = (calculateRank c t).2 % (calculateRank c t').1.gcd (calculateRank c t).1)
  | [], k => by simp [checkedRanks]
  | t :: ts, k => by
    rw [checkedRanks]
    by_cases h : ((calculateRank c t).2 < (calculateRank c t).1 ∧
        compatibleWith (calculateRank c t) k = true)
    · have hb : (decide ((calculateRank c t).2 < (calculateRank c t).1) &&
          compatibleWith (calculateRank c t) k) = true := by simp [h.1, h.2]
      simp only [hb, if_true]
      rw [cr_some c ts, List.pairwise_cons, List.forall_mem_cons]
      simp only [cw_cons]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h, fun u hu => ⟨(h1 u hu).1, (h1 u hu).2.2⟩⟩, fun u hu => (h1 u hu).2.1, h2⟩
      · rintro ⟨⟨_, h1⟩, h2, h3⟩
        exact ⟨fun u hu => ⟨(h1 u hu).1, h2 u hu, (h1 u hu).2⟩, h3⟩
    · have hb : (decide ((calculateRank c t).2 < (calculateRank c t).1) &&
          compatibleWith (calculateRank c t) k) = false := by
        rcases not_and_or.mp h with h | h
        · simp [h]
        · simp [h]
      simp only [hb]
      constructor
      · intro hh; simp at hh
      · rintro ⟨h1, _⟩
        exact absurd (h1 t (List.mem_cons_self ..)) h
theorem none_of {α : Type} {o : Option α} (h : o.isSome = true → False) : o.isNone = true := by
  cases o with
  | none => rfl
  | some a => exact (h rfl).elim
theorem not_some {α : Type} {o : Option α} (h : o.isNone = true) : o.isSome = true → False := by
  cases o with
  | none => intro h2; cases h2
  | some a => cases h
theorem cr_none_cons {c : ℕ} {t : PreparedTest} {ts : List PreparedTest}
    (h : (checkedRanks c [] ts).isNone = true) : (checkedRanks c [] (t :: ts)).isNone = true := by
  refine none_of fun hs => not_some h ?_
  rw [cr_some] at hs ⊢
  exact ⟨fun u hu => ⟨(hs.1 u (List.mem_cons_of_mem _ hu)).1, cw_nil _⟩, (List.pairwise_cons.mp hs.2).2⟩
theorem cr_none_perm {c : ℕ} {ts ts' : List PreparedTest} (hp : ts.Perm ts')
    (h : (checkedRanks c [] ts).isNone = true) : (checkedRanks c [] ts').isNone = true := by
  refine none_of fun hs => not_some h ?_
  rw [cr_some] at hs ⊢
  refine ⟨fun u hu => hs.1 u (hp.mem_iff.mp hu), ?_⟩
  refine (hp.pairwise_iff ?_).mpr hs.2
  intro a b hab
  rw [Nat.gcd_comm]
  exact hab.symm
/-! ### Cofactor lists -/
theorem mem_dc_cons {p e : ℕ} {l : List (ℕ × ℕ)} {d : ℕ} :
    d ∈ A325480Modular.divisorChoices ((p,e) :: l) ↔
      ∃ k, k ≤ e ∧ ∃ d' ∈ A325480Modular.divisorChoices l, d = p^k*d' := by
  rw [Fast.dc_cons]
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨k, hk, d', hd', rfl⟩
    exact ⟨k, by omega, d', hd', rfl⟩
  · rintro ⟨k, hk, d', hd', rfl⟩
    exact ⟨k, by omega, d', hd', rfl⟩
theorem dc_perm {l l' : List (ℕ × ℕ)} (h : l.Perm l') :
    ∀ d, d ∈ A325480Modular.divisorChoices l → d ∈ A325480Modular.divisorChoices l' := by
  induction h with
  | nil => exact fun d h => h
  | cons a _ ih =>
    obtain ⟨p, e⟩ := a
    intro d hd
    rw [mem_dc_cons] at hd ⊢
    obtain ⟨k, hk, d', hd', rfl⟩ := hd
    exact ⟨k, hk, d', ih d' hd', rfl⟩
  | swap a b l =>
    obtain ⟨p, e⟩ := a
    obtain ⟨q, f⟩ := b
    intro d hd
    simp only [mem_dc_cons] at hd ⊢
    obtain ⟨k, hk, d', ⟨j, hj, d2, hd2, rfl⟩, rfl⟩ := hd
    exact ⟨j, hj, _, ⟨k, hk, d2, hd2, rfl⟩, Nat.mul_left_comm ..⟩
  | trans _ _ ih1 ih2 => exact fun d hd => ih2 d (ih1 d hd)
theorem dc_mono (e e' : ℕ → ℕ) (h : ∀ q, e' q ≤ e q) : ∀ (U : List ℕ) (d : ℕ),
    d ∈ A325480Modular.divisorChoices (U.map fun q => (q, e' q)) →
    d ∈ A325480Modular.divisorChoices (U.map fun q => (q, e q))
  | [], d, hd => hd
  | q :: U, d, hd => by
    rw [List.map_cons, mem_dc_cons] at hd ⊢
    obtain ⟨k, hk, d', hd', rfl⟩ := hd
    exact ⟨k, le_trans hk (h q), d', dc_mono e e' h U d' hd', rfl⟩
/-! ### The cap only shrinks, and it bounds the new exponent -/
theorem lowest_cons (x : ℤ) (a : ℕ × ℤ) (S : List (ℕ × ℤ)) :
    lowest x (a :: S) = lowest (min x a.2) S := rfl
theorem highest_cons (x : ℤ) (a : ℕ × ℤ) (S : List (ℕ × ℤ)) :
    highest x (a :: S) = highest (max x a.2) S := rfl
theorem lowest_le : ∀ (S : List (ℕ × ℤ)) (x : ℤ), lowest x S ≤ x
  | [], x => le_refl x
  | a :: S, x => by rw [lowest_cons]; exact le_trans (lowest_le S _) (min_le_left _ _)
theorem highest_ge : ∀ (S : List (ℕ × ℤ)) (x : ℤ), x ≤ highest x S
  | [], x => le_refl x
  | a :: S, x => by rw [highest_cons]; exact le_trans (le_max_left _ _) (highest_ge S _)
theorem lowest_mono : ∀ (S : List (ℕ × ℤ)) (x x' : ℤ), x ≤ x' → lowest x S ≤ lowest x' S
  | [], x, x', h => h
  | a :: S, x, x', h => by
    rw [lowest_cons, lowest_cons]; exact lowest_mono S _ _ (min_le_min h (le_refl _))
theorem highest_mono : ∀ (S : List (ℕ × ℤ)) (x x' : ℤ), x ≤ x' → highest x S ≤ highest x' S
  | [], x, x', h => h
  | a :: S, x, x', h => by
    rw [highest_cons, highest_cons]; exact highest_mono S _ _ (max_le_max h (le_refl _))
theorem lowest_mem : ∀ (S : List (ℕ × ℤ)) (x : ℤ), lowest x S = x ∨ ∃ a ∈ S, lowest x S = a.2
  | [], x => Or.inl rfl
  | b :: S, x => by
    rw [lowest_cons]
    rcases lowest_mem S (min x b.2) with h | ⟨a, ha, h⟩
    · rcases min_choice x b.2 with h2 | h2
      · exact Or.inl (h.trans h2)
      · exact Or.inr ⟨b, List.mem_cons_self .., h.trans h2⟩
    · exact Or.inr ⟨a, List.mem_cons_of_mem _ ha, h⟩
theorem highest_mem : ∀ (S : List (ℕ × ℤ)) (x : ℤ), highest x S = x ∨ ∃ a ∈ S, highest x S = a.2
  | [], x => Or.inl rfl
  | b :: S, x => by
    rw [highest_cons]
    rcases highest_mem S (max x b.2) with h | ⟨a, ha, h⟩
    · rcases max_choice x b.2 with h2 | h2
      · exact Or.inl (h.trans h2)
      · exact Or.inr ⟨b, List.mem_cons_self .., h.trans h2⟩
    · exact Or.inr ⟨a, List.mem_cons_of_mem _ ha, h⟩
theorem gap_cons (N : ℕ) (a : ℕ × ℤ) (S : List (ℕ × ℤ)) (x : ℤ) :
    remainingGap N (a :: S) x ≤ remainingGap N S x := by
  unfold remainingGap
  have h1 : lowest x (a :: S) ≤ lowest x S := by
    rw [lowest_cons]; exact lowest_mono S _ _ (min_le_left _ _)
  have h2 : highest x S ≤ highest x (a :: S) := by
    rw [highest_cons]; exact highest_mono S _ _ (le_max_left _ _)
  have h3 := lowest_le S x
  have h4 := highest_ge S x
  omega
theorem valid_iff {N : ℕ} {S : List (ℕ × ℤ)} {x : ℤ} :
    valid N S x = true ↔ ∀ b ∈ S, x ≠ b.2 ∧ (x - b.2).natAbs < N := by
  unfold valid
  rw [List.all_eq_true]
  constructor
  · rintro h ⟨q, y⟩ hb
    simpa using h (q,y) hb
  · rintro h ⟨q, y⟩ hb
    simpa using h (q,y) hb
theorem exp_le {N : ℕ} {S : List (ℕ × ℤ)} {pv : ℕ × ℤ} {y : ℤ} (q : ℕ) (hp : pv ∈ S)
    (hv : valid N S y = true) :
    (pv.2 - y).natAbs.factorization q ≤ Nat.log q (remainingGap N S pv.2) := by
  rw [valid_iff] at hv
  have hlo : ∃ b ∈ S, lowest pv.2 S = b.2 := by
    rcases lowest_mem S pv.2 with h | h
    · exact ⟨pv, hp, h⟩
    · exact h
  have hhi : ∃ b ∈ S, highest pv.2 S = b.2 := by
    rcases highest_mem S pv.2 with h | h
    · exact ⟨pv, hp, h⟩
    · exact h
  obtain ⟨b1, hb1, e1⟩ := hlo
  obtain ⟨b2, hb2, e2⟩ := hhi
  have h1 := lowest_le S pv.2
  have h2 := highest_ge S pv.2
  have h3 := hv pv hp
  have h4 := hv b1 hb1
  have h5 := hv b2 hb2
  have hn : (pv.2 - y).natAbs ≠ 0 ∧ (pv.2 - y).natAbs ≤ remainingGap N S pv.2 := by
    unfold remainingGap
    omega
  by_cases hq : q.Prime
  · exact Nat.le_log_of_pow_le hq.one_lt (le_trans (Nat.ordProj_le q hn.1) hn.2)
  · rw [Nat.factorization_eq_zero_of_not_prime _ hq]
    exact Nat.zero_le _
/-! ### One more prime placed keeps a dead pivot dead -/
theorem dead_step {N : ℕ} {S : List (ℕ × ℤ)} {q : ℕ} {U : List ℕ} {pv : ℕ × ℤ} {y : ℤ}
    (hp : pv ∈ S) (hv : valid N S y = true) (h : deadAt N S (q :: U) pv = true) :
    deadAt N ((q,y) :: S) U pv = true := by
  unfold deadAt at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro u hu
  rw [Fast.rc_eq] at hu
  have hu2 : u ∈ A325480Modular.divisorChoices
      (U.map fun r => (r, Nat.log r (remainingGap N S pv.2))) :=
    dc_mono _ _ (fun r => Nat.log_mono_right (gap_cons N (q,y) S pv.2)) U u hu
  by_cases hq : (q != pv.1) = true
  · have hm : q ^ (pv.2 - y).natAbs.factorization q * u ∈ remainingChoices N S pv.2 (q :: U) := by
      rw [Fast.rc_eq, List.map_cons, mem_dc_cons]
      exact ⟨_, exp_le q hp hv, u, hu2, rfl⟩
    have h0 := h _ hm
    simp only [List.filter_cons, hq, if_true, List.map_cons, List.prod_cons, List.filterMap_cons]
    rw [show ∀ a b c : ℕ, a * b * c = b * (a * c) from fun a b c => by ring]
    cases prepareTest N pv.1 q (pv.2 - y) with
    | none => exact h0
    | some t => exact cr_none_cons h0
  · have hm : u ∈ remainingChoices N S pv.2 (q :: U) := by
      rw [Fast.rc_eq, List.map_cons, mem_dc_cons]
      exact ⟨0, Nat.zero_le _, u, hu2, by simp⟩
    have h0 := h _ hm
    simp only [List.filter_cons, hq]
    exact h0
theorem dead_perm_unsel {N : ℕ} {S : List (ℕ × ℤ)} {U U' : List ℕ} {pv : ℕ × ℤ} (hU : U.Perm U')
    (h : deadAt N S U pv = true) : deadAt N S U' pv = true := by
  unfold deadAt at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro u hu
  apply h
  rw [Fast.rc_eq] at hu ⊢
  exact dc_perm (hU.symm.map _) u hu
theorem dead_perm_state {N : ℕ} {L L' : List (ℕ × ℤ)} {pv : ℕ × ℤ} (hL : L.Perm L')
    (h : deadAt N L [] pv = true) : deadAt N L' [] pv = true := by
  unfold deadAt at h ⊢
  have hf := hL.filter (fun a => a.1 != pv.1)
  have hk := (hf.map fun (q,y) => q^(pv.2-y).natAbs.factorization q).prod_eq
  simp only [Fast.rc_eq, List.map_nil, Fast.dc_nil, List.all_cons, List.all_nil, Bool.and_true] at h ⊢
  rw [← hk]
  exact cr_none_perm (hf.filterMap _) h
/-- Pairwise validity of a state. -/
def PV (N : ℕ) (L : List (ℕ × ℤ)) : Prop :=
  L.Pairwise fun a b => a.2 ≠ b.2 ∧ (a.2 - b.2).natAbs < N
theorem PV_cons {N : ℕ} {S : List (ℕ × ℤ)} {p : ℕ} {x : ℤ} (hS : PV N S)
    (hv : valid N S x = true) : PV N ((p,x) :: S) :=
  List.pairwise_cons.mpr ⟨valid_iff.mp hv, hS⟩
theorem PV_head {N : ℕ} {T S : List (ℕ × ℤ)} {a : ℕ × ℤ} (h : PV N (T ++ a :: S)) :
    valid N S a.2 = true :=
  valid_iff.mpr (List.pairwise_cons.mp (List.pairwise_append.mp h).2.1).1
theorem dead_ext {N : ℕ} {pv : ℕ × ℤ} : ∀ (T S : List (ℕ × ℤ)), pv ∈ S →
    deadAt N S (T.map Prod.fst) pv = true → PV N (T.reverse ++ S) →
    deadAt N (T.reverse ++ S) [] pv = true
  | [], S, _, h, _ => h
  | (q,y) :: T, S, hp, h, hv => by
    have hv' : PV N (T.reverse ++ (q,y) :: S) := by
      simpa [List.reverse_cons, List.append_assoc] using hv
    have := dead_ext T ((q,y) :: S) (List.mem_cons_of_mem _ hp) (dead_step hp (PV_head hv') h) hv'
    simpa [List.reverse_cons, List.append_assoc] using this
/-! ### Covers -/
/-- Every full valid completion of S by the primes U is dead at some pivot. -/
def Cover (N : ℕ) (S : List (ℕ × ℤ)) (U : List ℕ) : Prop :=
  ∀ T : List (ℕ × ℤ), (T.map Prod.fst).Perm U → (∀ a ∈ T, a.2 ∈ offsets N) → PV N (T ++ S) →
    ∃ pv ∈ T ++ S, deadAt N (T ++ S) [] pv = true
theorem cover_leaf {N : ℕ} {S : List (ℕ × ℤ)} {U : List ℕ} {pv : ℕ × ℤ} (hp : pv ∈ S)
    (h : deadAt N S U pv = true) : Cover N S U := by
  intro T hT _ hv
  refine ⟨pv, List.mem_append_right _ hp, ?_⟩
  have h1 : deadAt N S (T.reverse.map Prod.fst) pv = true :=
    dead_perm_unsel (hT.symm.trans ((List.reverse_perm T).symm.map _)) h
  have := dead_ext T.reverse S hp h1 (by rwa [List.reverse_reverse])
  rwa [List.reverse_reverse] at this
theorem cover_branch {N : ℕ} {S : List (ℕ × ℤ)} {U : List ℕ} {q : ℕ} {rest : List ℕ}
    (hU : U.Perm (q :: rest))
    (h : ∀ x ∈ offsets N, valid N S x = true → Cover N ((q,x) :: S) rest) : Cover N S U := by
  intro T hT ho hv
  have hq : q ∈ T.map Prod.fst := (hT.trans hU).mem_iff.mpr (List.mem_cons_self ..)
  obtain ⟨⟨q', y⟩, ha, hqq⟩ := List.mem_map.mp hq
  simp only at hqq
  subst hqq
  have hpT := List.perm_cons_erase ha
  have hrest : ((T.erase (q',y)).map Prod.fst).Perm rest :=
    List.Perm.cons_inv (((hpT.map Prod.fst).symm.trans (hT.trans hU)))
  have hLL : (T.erase (q',y) ++ (q',y) :: S).Perm (T ++ S) :=
    List.perm_middle.trans (hpT.symm.append_right S)
  have hsym : ∀ {a b : ℕ × ℤ}, (a.2 ≠ b.2 ∧ (a.2 - b.2).natAbs < N) →
      (b.2 ≠ a.2 ∧ (b.2 - a.2).natAbs < N) := by
    intro a b hab
    exact ⟨fun e => hab.1 e.symm, by omega⟩
  have hv' : PV N (T.erase (q',y) ++ (q',y) :: S) := (hLL.pairwise_iff hsym).mpr hv
  obtain ⟨pv, hpv, hd⟩ := h y (ho _ ha) (PV_head hv') (T.erase (q',y)) hrest
    (fun b hb => ho b (List.mem_of_mem_erase hb)) hv'
  exact ⟨pv, hLL.mem_iff.mp hpv, dead_perm_state hLL hd⟩
theorem cover_cons {N : ℕ} {S : List (ℕ × ℤ)} {p : ℕ} {rem : List ℕ} {x : ℤ}
    (h : Cover N S (p :: rem)) (hx : x ∈ offsets N) : Cover N ((p,x) :: S) rem := by
  intro T hT ho hv
  have e : (T ++ [(p,x)]) ++ S = T ++ (p,x) :: S := by simp
  have h2 := h (T ++ [(p,x)])
    (by rw [List.map_append]; exact (List.perm_append_singleton _ _).trans (hT.cons p))
    (by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ho a ha
      · rw [List.mem_singleton.mp ha]; exact hx)
    (by rw [e]; exact hv)
  rw [e] at h2
  exact h2
theorem cover_done {N : ℕ} : ∀ (rem : List ℕ) (S : List (ℕ × ℤ)), PV N S → Cover N S rem →
    Done N rem S
  | [], S, hv, h => by
    obtain ⟨pv, hp, hd⟩ := h [] (List.Perm.refl _) (fun a ha => by cases ha) hv
    exact fun a => Or.inl (stateMask_dead hp hd a)
  | p :: rem, S, hv, h => fun _ => Or.inr (expand_sound
      (fun x hx hval => cover_done rem ((p,x) :: S) (PV_cons hv hval) (cover_cons h hx)) _)
theorem cover_seed {N p : ℕ} {rem : List ℕ} {i : ℕ} (hr : ownerRemainder N = p :: rem)
    (hi : i < 2*N-1) (h : Cover N (seedSt N i) (p :: rem)) : checkOwnerSeed N i = true := by
  unfold checkOwnerSeed ownerSeed
  by_cases hx : (i : ℤ)-((N-1 : ℕ) : ℤ) = 0
  · simp only [hx, if_true, siftMask_nil, List.isEmpty_nil]
  · simp only [hx, if_false]
    have hpv : PV N (seedSt N i) := by
      unfold PV seedSt
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩
      intro b hb
      rw [List.mem_singleton.mp hb]
      exact ⟨by simpa using hx, by simp only; omega⟩
    rw [hr, expand_sound (fun x hx hv => ?_)]
    · rfl
    · exact cover_done rem _ (PV_cons hpv hv) (cover_cons h hx)
/-! ### The free-order checker (shifted natural offsets, as in Fast) -/
/-- Take the prime with index m out of the list of unplaced primes. -/
def gpick : ℕ → List ℕ → Option (ℕ × List ℕ)
  | _, [] => none
  | 0, q :: r => some (q, r)
  | m+1, a :: r =>
    match gpick m r with
    | none => none
    | some (q, rest) => some (q, a :: rest)
theorem gpick_perm : ∀ (m : ℕ) (U : List ℕ) (q : ℕ) (rest : List ℕ),
    gpick m U = some (q, rest) → U.Perm (q :: rest)
  | m, [], _, _, h => by cases m <;> simp [gpick] at h
  | 0, a :: r, q, rest, h => by
    rw [gpick] at h
    cases h
    exact List.Perm.refl _
  | m+1, a :: r, q, rest, h => by
    rw [gpick] at h
    cases hg : gpick m r with
    | none => rw [hg] at h; cases h
    | some w =>
      obtain ⟨q', rest'⟩ := w
      rw [hg] at h
      cases h
      exact ((gpick_perm m r q rest' hg).cons a).trans (List.Perm.swap _ _ _)
/-- One node: digit k+1 = dead by pivot st[k]; digit 0 then digit m = place the prime with index m. -/
def gnode (N : ℕ) : ℕ → List ℕ → List (ℕ × ℕ) → ℕ → Option ℕ
  | 0, U, st, c =>
    bif !(Nat.beq (Nat.mod c 16) 0) && Fast.fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1) then
      some (Nat.div c 16) else none
  | fuel+1, U, st, c =>
    bif Nat.beq (Nat.mod c 16) 0 then
      match gpick (Nat.mod (Nat.div c 16) 16) U with
      | none => none
      | some (q, rest) =>
        Fast.fkids N q (gnode N fuel rest) st (Nat.sub (Nat.mul 2 N) 1) 0 (Nat.div c 256)
    else bif Fast.fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1) then some (Nat.div c 16) else none
def gRange (N fuel : ℕ) (U : List ℕ) (m i lo hi c : ℕ) : Bool :=
  match gpick m U with
  | none => false
  | some (q, rest) =>
    (Fast.fkids N q (gnode N fuel rest) [(3,i),(2,Nat.sub N 1)] (Nat.sub hi lo) lo c).isSome

theorem fkids_cov {N p : ℕ} {f : List (ℕ × ℕ) → ℕ → Option ℕ} {P : List (ℕ × ℤ) → Prop}
    (hf : ∀ s c c', f s c = some c' → P (s.map (Fast.decS N))) (st : List (ℕ × ℕ)) :
    ∀ (n j c c' : ℕ), Fast.fkids N p f st n j c = some c' → ∀ j', j ≤ j' → j' < j + n →
      Fast.fvalid N j' st = true → P ((p, Fast.dec N j') :: st.map (Fast.decS N))
  | 0, j, c, c', _, j', h1, h2, _ => by omega
  | n+1, j, c, c', h, j', h1, h2, hv => by
    rw [Fast.fkids] at h
    by_cases hj : Fast.fvalid N j st = true
    · rw [hj, cond_true] at h
      cases hfy : f ((p,j) :: st) c with
      | none => rw [hfy] at h; cases h
      | some c2 =>
        rw [hfy] at h
        by_cases e : j' = j
        · subst e; exact hf _ _ _ hfy
        · exact fkids_cov hf st n (j+1) c2 c' h j' (by omega) (by omega) hv
    · have hj2 : Fast.fvalid N j st = false := by simpa using hj
      rw [hj2, cond_false] at h
      by_cases e : j' = j
      · subst e; exact absurd hv hj
      · exact fkids_cov hf st n (j+1) c c' h j' (by omega) (by omega) hv
theorem gdead_cover {N : ℕ} {st : List (ℕ × ℕ)} {U : List ℕ} {k : ℕ}
    (h : Fast.fdeadIdx N st U k = true) : Cover N (st.map (Fast.decS N)) U := by
  rw [Fast.fdeadIdx_eq] at h
  unfold deadIdx at h
  split at h
  · rename_i pv hk
    exact cover_leaf (List.mem_of_getElem? hk) h
  · cases h
theorem mem_offsets {N : ℕ} {x : ℤ} (hx : x ∈ offsets N) : ∃ j, j < 2*N-1 ∧ x = Fast.dec N j := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  exact ⟨j, List.mem_range.mp hj, rfl⟩
theorem gnode_sound (N : ℕ) : ∀ (fuel : ℕ) (U : List ℕ) (st : List (ℕ × ℕ)) (c c' : ℕ),
    gnode N fuel U st c = some c' → Cover N (st.map (Fast.decS N)) U
  | 0, U, st, c, c', h => by
    rw [gnode] at h
    by_cases hb : (!(Nat.beq (Nat.mod c 16) 0) && Fast.fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1)) = true
    · exact gdead_cover ((Bool.and_eq_true _ _).mp hb).2
    · have hb2 := eq_false_of_ne_true hb
      rw [hb2, cond_false] at h
      cases h
  | fuel+1, U, st, c, c', h => by
    rw [gnode] at h
    by_cases h0 : Nat.beq (Nat.mod c 16) 0 = true
    · rw [h0, cond_true] at h
      cases hg : gpick (Nat.mod (Nat.div c 16) 16) U with
      | none => rw [hg] at h; cases h
      | some w =>
        obtain ⟨q, rest⟩ := w
        rw [hg] at h
        refine cover_branch (gpick_perm _ _ _ _ hg) (fun x hx hv => ?_)
        obtain ⟨j, hj, rfl⟩ := mem_offsets hx
        exact fkids_cov (P := fun S => Cover N S rest)
          (fun s c c' hs => gnode_sound N fuel rest s c c' hs) st _ 0 _ _ h j (Nat.zero_le _)
          (by rw [Nat.zero_add]; exact hj) ((Fast.fvalid_eq N j st).trans hv)
    · have h02 := eq_false_of_ne_true h0
      rw [h02, cond_false] at h
      by_cases hd : Fast.fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1) = true
      · exact gdead_cover hd
      · have hd2 := eq_false_of_ne_true hd
        rw [hd2, cond_false] at h
        cases h
theorem seed_map (N i : ℕ) :
    ([(3,i),(2,Nat.sub N 1)] : List (ℕ × ℕ)).map (Fast.decS N) = seedSt N i := by
  simp [Fast.decS, Fast.dec, seedSt]
/-- First-level offsets lo ≤ j < hi of the prime with index m are all covered. -/
def GCov (N : ℕ) (U : List ℕ) (m i lo hi : ℕ) : Prop :=
  ∃ q rest, gpick m U = some (q, rest) ∧ ∀ j, lo ≤ j → j < hi →
    valid N (seedSt N i) (Fast.dec N j) = true → Cover N ((q, Fast.dec N j) :: seedSt N i) rest
theorem GCov.of {N fuel : ℕ} {U : List ℕ} {m i lo hi c : ℕ}
    (h : gRange N fuel U m i lo hi c = true) : GCov N U m i lo hi := by
  unfold gRange at h
  cases hg : gpick m U with
  | none => rw [hg] at h; cases h
  | some w =>
    obtain ⟨q, rest⟩ := w
    rw [hg] at h
    obtain ⟨c', hc⟩ := Option.isSome_iff_exists.mp h
    refine ⟨q, rest, hg, fun j h1 h2 hv => ?_⟩
    have h3 := fkids_cov (P := fun S => Cover N S rest)
      (fun s c c' hs => gnode_sound N fuel rest s c c' hs) _ _ lo c c' hc j h1
      (by show j < lo + (hi - lo); omega)
      (by rw [Fast.fvalid_eq, seed_map]; exact hv)
    rw [seed_map] at h3
    exact h3
theorem GCov.app {N : ℕ} {U : List ℕ} {m i a b c : ℕ}
    (h1 : GCov N U m i a b) (h2 : GCov N U m i b c) : GCov N U m i a c := by
  obtain ⟨q, rest, e1, c1⟩ := h1
  obtain ⟨q', rest', e2, c2⟩ := h2
  rw [e1] at e2
  cases e2
  refine ⟨q, rest, e1, fun j hl hh hv => ?_⟩
  by_cases hj : j < b
  · exact c1 j hl hj hv
  · exact c2 j (Nat.le_of_not_lt hj) hh hv
theorem GCov.seed {N p : ℕ} {rem : List ℕ} {m i : ℕ} (hr : ownerRemainder N = p :: rem)
    (hi : i < 2*N-1) (h : GCov N (p :: rem) m i 0 (2*N-1)) : checkOwnerSeed N i = true := by
  obtain ⟨q, rest, e, hc⟩ := h
  refine cover_seed hr hi (cover_branch (gpick_perm _ _ _ _ e) (fun x hx hv => ?_))
  obtain ⟨j, hj, rfl⟩ := mem_offsets hx
  exact hc j (Nat.zero_le _) hj hv
end Free

theorem r36 : ownerRemainder 36 = 23 :: [11,13,5,7,17,19,29,31] := by decide
end A325480Modular

open A325480Modular A325480Modular.Free

/- Start with prime 19 (index 6). The subsequent prime choices are encoded
   as the digit after each branch, read from least to most significant. -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf46_0 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 46 0 18
    0x44244444444444241141144444244424444444220442444444441114111411141141444414444424044424244441442114111411442455555555555555111111151555555555555540442444244204424444444441111111114142424444444442041444441114111111141111121455555555115511111111111551555555222041411445042444444144411111111141444244444442044444444441111111111111444444444450 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf46_1 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 46 18 23
    0x434434444444424424424414424424424424424222222044444444444444444444411444444444444144444445023444442444421444441114422444442444422422220414555555515555511111115555555555555552044141441141441222222222222222222111122222222252222223320111111441141441144141150444244444444444244114114444242424444444220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf46_2 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 46 23 27
    0x323444442244444244444114141124444444455555555555555555555555555555555555553333340444244222222224033334344144242244211111411141224442414444422222503444414444442444441411411114414244444555555355535535551511115515553555333333320442222224042243324442442222555525555355555511555515555535555553333330244224441441244224424442222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf46_3 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 46 27 28
    0x33343342344444424545455455515111111115155555555535555540444424422442411414444444444445555555555551111155555555555333322333320244444545454535555555511111115555555535353333322404444222222422220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf46_4 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 46 28 30
    0x33143333134112442414411111111442424412424424242242250334444444444444444444444444444444444441041444444444454444444444141111444444544444445555520424444444444445555555511111115555555555555555333320444241441111442444444555555552555255555111155555552222222222222223044424244222224422240 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf46_5 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 46 30 31
    0x23233232333232444444444454444455551111511115555555555355555333202222222222222222242252255551111115555555555555555333333340444444444444422225535511111155555555553333333333333202221222242222424224242333333333333333333333333333333333333333022222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf46_6 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 46 31 32
    0x4444444444444444444444444444444410332322333232242224444444442444433333331111111133355555533555533333320222222241222224224222224222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf46_7 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 46 32 34
    0x3323323223332322222224244442444424444343133531111133133555533533335333353320222222222222222222222222222222222203332333323224444444444444444444444444444444444344444455410322222224444444442444442121111111111111115555533333333333333320222221122224444444444344443333333331111133355555333333333333333202242224222242222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf46_8 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 46 34 37
    0x333223324223332322222442222222222222222222424242422222222203243233233222322322222222222222244444444411111111111111111353333333333333333202222122224444444444444444444444444444144444442233333333333333333102222222222222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf46_9 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 46 37 38
    0x113311331424444441444444444444144444444444444444441033332311244244444444444444444444414144444444444443333333333310121121444444444444442224222223333113333333333333533333333333352011111212222422224222424142224450 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf46_10 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 46 38 40
    0x342323323223332232442444444444444444444441441144444433443333333333331024222222212222222222222222222222222422202322323323322232232222222244444444444444441111114444333333333333333333202222222222222222222222343333333333335353333333335333335333333533222230222223333555353333333331153333335333335333333302222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf46_11 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 46 40 42
    0x333444444444444144441141144444444444441032343444443444444444441114444444444444444410232323334424444444444344444444444444444444444433333333331032222222222222222222224222242424455555555555555551111555555555555553555304424422022233323233222223322222222222222222222224224444422444422420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf46_12 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 46 42 43
    0x2222212322322222222222121111133433333333333343333333333331333222232222252555555555255201211124443444433333333333333311111133335555555552222222222204121112444441444441250 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf46_13 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 46 43 44
    0x2223232333223222223353333333333333333333333333333333333333533022222222224223333433333333333333333333333333333355555553022222433333333333333333333323233113333333355535555355553555535202222222224333433343333333333555511111152555555555552522222222402224244244442255555555555555111111555555555555555530244420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf46_14 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 46 44 45
    0x22232344444434444434444411114444444444444444103332232252232233333333331333311333333333333333333335540222222222222222224222343333333333333333333331111113335555555555222222222230333333333333333335555511111555555555555555522222222402222444444455555555555555551111115555555555555555540244224420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf46_15 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 46 45 47
    0x324444444444444114414411444444444444103233234233322222222233333333333333333333333331113333333355555555555555555552022223334333333333433333212222222222221222255555555555555555540222222333333333333333333111111131111111155555555552252222222022244242444242444424220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf46_16 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 46 47 48
    0x232222222232222223222223322233223333333434333311113331333155555555555555555520222222222233333333333333334341111111111111111555555555222222222220222333333433333434555555111111155555555555555552222222024442433335455555555555155555155555535555525555223044422444444555555555111111111111155555555554020 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf46_17 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 46 48 49
    0x222222222222232223222222222122222222222442444555555555555555555555555555555555555555554044424444220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf46_18 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 46 49 50
    0x22222222222323232322223333333333333334442433331111333333335555555555555555520242122222333333333333333414441311111111111112525555525555555552023333333434333344443333111111133333555555555525555552022223444334345455555555111111155555555555555555555202444444444244220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf46_19 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 46 50 51
    0x22222233333333333333333333333333333323334333202222222222142222222222222222222222222111112222222222555555555555553022212133333333333333222222222221122222222222222222222222253022112214412422444444444440 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf46_20 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 46 51 52
    0x1222112311333313111143343434444444424444414411444444444444444455555555510443444444444444444444441414444444444444444455555555101111111433444344444444444444444411444444444442222255555555101443444444444444444444444141444444444444442225522555101134444444444444444444441411144444444444445555522251014444444444444444444414141114444444444425555525510144444444555455555551151111111511554555555555520444444450 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf46_21 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 46 52 54
    0x22222223233222322232233223113232433444444444444444444444444444444444424444425242210332234432342444445555555555115511511555555555555402022222222222333232222222322222333333333333444444444411111114444422225522225555552022222322224444244444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf46_22 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 46 54 56
    0x22222332222333222332212331324434444444444444444444444444444444444442222222210332222334444444444444444444444444444444444444444541034433244422022222232322333224334444444444244444444444444444444444443441455451032232133213232433444444444434444444444444444444444444444222242103233322323243444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf46_23 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 46 56 58
    0x22223233233244444444444444444444443414444434444444444454103223233233223443233233244444444441444441414144444444444444444444103243433442022223323233333444444444444444444444444444444444444444410222332232332144444444444442444444444444444444444422222222221013322323322423344344420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf46_24 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 46 58 62
    0x222333232322222333232331222333232332233333203332323223323332323113113332323224444444444434444444444444444444444444444410333343432022233323444444444444144444411444444444444444444410332242333231332111333232332233333232022232332322332442444444444434444444444444444444444444444441032332321331232334323332234334320 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf46_25 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 46 62 66
    0x213434444444444414444111414444444444444444102331111111111111113213131313133150223311312333113111111111131332344444444444444444444114444444444444444101333333502223232332232252222222222222211111112222222222444444402323111123221323233233222320222323233223222323231144344444444444444444144444444444444444441031223232332332223320 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf46_26 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 46 66 71
    0x23321311111111111111111111133232150332434444444444414111111444444444444103322123331311131111333322332244444444444414444411114444444444102011311331111111111111111111333134444444444441444114411444444444444101335011311331111111111111222224222222222111111222222224222242011111133134133350232223323322231211131332232232332332320 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cover46 : GCov 36 [23,11,13,5,7,17,19,29,31] 6 46 0 71 :=
  (GCov.app (GCov.app (GCov.app (GCov.app (GCov.of leaf46_0)
      (GCov.app (GCov.of leaf46_1)
      (GCov.of leaf46_2)))
      (GCov.app (GCov.of leaf46_3)
      (GCov.app (GCov.of leaf46_4)
      (GCov.of leaf46_5))))
      (GCov.app (GCov.app (GCov.of leaf46_6)
      (GCov.app (GCov.of leaf46_7)
      (GCov.of leaf46_8)))
      (GCov.app (GCov.app (GCov.of leaf46_9)
      (GCov.of leaf46_10))
      (GCov.app (GCov.of leaf46_11)
      (GCov.of leaf46_12)))))
      (GCov.app (GCov.app (GCov.app (GCov.of leaf46_13)
      (GCov.app (GCov.of leaf46_14)
      (GCov.of leaf46_15)))
      (GCov.app (GCov.app (GCov.of leaf46_16)
      (GCov.of leaf46_17))
      (GCov.app (GCov.of leaf46_18)
      (GCov.of leaf46_19))))
      (GCov.app (GCov.app (GCov.of leaf46_20)
      (GCov.app (GCov.of leaf46_21)
      (GCov.of leaf46_22)))
      (GCov.app (GCov.app (GCov.of leaf46_23)
      (GCov.of leaf46_24))
      (GCov.app (GCov.of leaf46_25)
      (GCov.of leaf46_26))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf47_0 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 47 0 17
    0x44412444455555555555555111111555555555555555540111111111111111114124244424404444444444444111111111144444444444445042444442111441111111111111124444424404555555155511111111111151555555555204444411411111111111111114414445555555555111111111111155515555552044024444111114111411124214411424444240 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf47_1 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 47 17 20
    0x444444444555555555555515511111155515555555555553204141411141111111144244444244444044444442444411111111111441114444424444440144444444444444111111114444444445555555555515151111111111155555555355204444450 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf47_2 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 47 20 24
    0x32434424242242444414211141444424224242422224204344344444444244244444444244244444444242222204444344444424444144211114444144244455555555555555555111155555555555555533304442222044444455555555555555555115555555555555555555404444444444422522225222252222211222222252222222222224011114444444255555555555555155511111155555535555555254024444444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf47_3 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 47 24 26
    0x344444444444411114411145444444444410333434242242424444142222225222222222222112122122222255555555553334012242444422444242222222203343444444255525555555555555515115551555555555555555554044444444442244444444422244422222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf47_4 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 47 26 29
    0x43334433432344444422442244444422422444442222222222043431444442242442244414111144244455555555525552555511111155555522222222222222304244444454555555555555555511515555555553333333332024442222222240334333232444444454445553555551111111115555553555555555552044442221444111442244444444555555555555111111155555555555333322332024424242222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf47_5 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 47 29 31
    0x23333244444444444444444141144441444444444444103423222222222222444224222222222222222221111222222555555555333333334011212422224442222222222222220144124414114444244424444444311111111141144345455555555332044242444244443335311111111111333355535555553333202444121114111112414454445444555555535555111111515555555333333333332024424224242222250 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf47_6 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 47 31 33
    0x32333332244444444444414444444144444444444444444344102233222224444444444444444333333111111133335555533355533333332024444444422444422221111111111111111555353333533333333202212142224222222222224235333333333333333333333333333333533333330222222220323333223423222222222222212422222222422222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf47_7 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 47 33 34
    0x2333244444443444444444444444144444444444441023344444444444444444444144444444434444444444103334322222244444444424444424131311111111331115555333333333333333202222222222222422222222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf47_8 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 47 34 36
    0x433233333222223322222222222444444444422222222222222222222222222253335333333333333402222444444444444444444333133311111131325253333333333333333202244444444444444433333343113111133533333333333333333320222222222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf47_9 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 47 36 37
    0x323323223334144444444444444444444444444444444444444444102322323224222244442444424444244222222333131331331333333333333333333332012224443444444444444414333133311113331333333333333333333333202244444444444443444333333331111133333333333333222222222204344443444434444333433311111113133353333533325222252202222222222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf47_10 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 47 37 38
    0x444444111111411111111111411444440023324444444444144444411441444444444444444103333222223322212222222222222222222222333333333333335333333333335333355333333535223022222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf47_11 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 47 38 39
    0x12122211212211222244444444444444441111141444444443333333333320211122222222224444434443331111131333333333333333333333320222112114444444244444444422122222222222223333333353333333333335201144444443444444444431333333311131333333333233333333333352011222222222412142424222450 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf47_12 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 47 39 41
    0x3233232233322322342222222222222244224433333333313333333333333533355555555530222222222222222222422222222222242220233234144444444444444441144444444444144444102322333223222222224444444244444444111111144433333333333333333320222222222222222444444444444444333333333333133333333333333332222222222022222242222222222224220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf47_13 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 47 41 43
    0x22323233322232232222222222222222222223344433333333333333333311113333335555555552522222230222222424242444424202323332222333232222222222222222222222224222444444424414420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf47_14 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 47 43 44
    0x232333222233323222222222422333333333333333333333332222222222322225555555555555555540222233333333333333333333333333111333333252555555553555555552022244444443333333333333331111111333555555555555222222220422444422244444444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf47_15 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 47 44 45
    0x22222222222212222222221222243333333433334333333332222112232222222555555555555555552011212112112422444443555555535555111111111511155555555555555204441444450 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf47_16 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 47 45 48
    0x222222222222222222222222223333333333333333111133333333333555555555555520222222222222222244224424424444422444203323232223323222222222222222143333333333333333333333333111333222252555555555555555552022122333333333333333333111111111111111555555555552222222220222224442424442445555555555511111111111555555555555404420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf47_17 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 47 48 49
    0x2222222224233333333333333133333331311313333333133333333335202222222242222222222223333333433333434333333311111133135535555255552555522022243343333345555555555111111155555555555555555555202333333555555555511555115555555555555555555553044444244444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf47_18 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 47 49 50
    0x222222222222322322222222222233333333333333344222222222122222222222222255555555555402223333333333333334444111111111111131125255555255555555520233333334433334434333331111111333333555555555555555520222244442424244444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf47_19 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 47 50 51
    0x22222222222232232222222221221223333333333333344444311111111111111222255552255555552202222222244455555555555555555515115555555555555555555404445555555555555555111155555555555555555404444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf47_20 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 47 51 52
    0x2222223223222223333333333333333444344111111114444443444555555555552022433333332223334444443311111113333333355555555555555520221212123433334334343444444111111111111111222255522255525552022233333344433444434333111111131333335555555555555552024234444334444445551111111111115355555555555555520224444555555555511111111111115552555555555554044444244420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf47_21 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 47 52 54
    0x2222422333222223322223111222423333344444444444444444111114444344444442222252225102222334444444144443444111111111114414445555555555520222442244444422022222222233233323222422213212434444444444444444444444144444144444442222222222221022422223244444455555555555155111111155555555555555554022444242420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf47_22 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 47 54 56
    0x222223223332232323223311311323223222324444444444444444444414444444444444414445410344445444414444444411144414444444454444410342344420222222232233333334444444444444444444444414444444444445444410233223233334444442424444444444414444444444444444244455510332234424444444441444444444444441444444444422222242521032232233223434234244420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf47_23 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 47 56 57
    0x233333333333331331113133333333333340222233332222332334444444442444441444444444444441444444444444510313343444444444444424444444444424444444444442444451033344444444424424444444444424444444444442244451014344444444242444444444444444444444442222222225103322343444444444444444444444144414444444442444422451033222444445454444444444441444444444444444544451033443234420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf47_24 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 47 57 59
    0x2232322322332332322322332332322322332334344322022233322223333232444444444444444444444444444444444444444544410332112334444444444444444444444144444414444422442224241031233242233444444444444444444141444441444444444444441032433244220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf47_25 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 47 59 61
    0x232333222233444444444444444444444141444443444444444444103233322113323233322234444444444444444444444444444443444444444103323233332022332322333424444444444434444444444444444434444444444410343323123342444444444444444444444444444442444444444241013133132233444444444444444444441444444444144444444441023233434420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf47_26 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 47 61 64
    0x332323223323331313111113332323244444444434144444441114443444444444444410244444444444444444411144444444444444444403333232023233322233323233311113323133342444444244444441414111114141444444444444440233232332022323233322322323133322222222222222222222222222222222222222222401321323233332332343220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf47_27 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 47 64 67
    0x233223324444444444144441444114444444442444441023223323133123423323233233422034444444444141114111414444444444441033222333241444444444442441414144444444441444441032331111114244444444444444411141444444444244444102323323223332332033232322332333132324242222222222222112222222222222242222401111333132344444444444444444411114444441444444444102223333220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf47_28 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 47 67 69
    0x143444444444411111111414444144444420214444444444444141144144444444444444101111111111111111111111111412215023334344444444444444111114444444444344410234433344444444444444444111144444424444444103311111113313344244444444144414111114444444444444103444444444111111111111111111444444422044444444411111111141111111144444444003433320 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf47_29 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 47 69 71
    0x2332233332111231211331121233223332023232333214444444444444141111441414444424441034222222222222221122222222222222222403111111113213232333320 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cover47 : GCov 36 [23,11,13,5,7,17,19,29,31] 6 47 0 71 :=
  (GCov.app (GCov.app (GCov.app (GCov.app (GCov.of leaf47_0)
      (GCov.app (GCov.of leaf47_1)
      (GCov.of leaf47_2)))
      (GCov.app (GCov.app (GCov.of leaf47_3)
      (GCov.of leaf47_4))
      (GCov.app (GCov.of leaf47_5)
      (GCov.of leaf47_6))))
      (GCov.app (GCov.app (GCov.app (GCov.of leaf47_7)
      (GCov.of leaf47_8))
      (GCov.app (GCov.of leaf47_9)
      (GCov.of leaf47_10)))
      (GCov.app (GCov.app (GCov.of leaf47_11)
      (GCov.of leaf47_12))
      (GCov.app (GCov.of leaf47_13)
      (GCov.of leaf47_14)))))
      (GCov.app (GCov.app (GCov.app (GCov.of leaf47_15)
      (GCov.app (GCov.of leaf47_16)
      (GCov.of leaf47_17)))
      (GCov.app (GCov.app (GCov.of leaf47_18)
      (GCov.of leaf47_19))
      (GCov.app (GCov.of leaf47_20)
      (GCov.of leaf47_21))))
      (GCov.app (GCov.app (GCov.app (GCov.of leaf47_22)
      (GCov.of leaf47_23))
      (GCov.app (GCov.of leaf47_24)
      (GCov.of leaf47_25)))
      (GCov.app (GCov.app (GCov.of leaf47_26)
      (GCov.of leaf47_27))
      (GCov.app (GCov.of leaf47_28)
      (GCov.of leaf47_29))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf48_0 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 48 0 19
    0x24444444424424444111414414444444424424202442455555555555551511111555555555555555410555555555555555111115555555555555555204444411441111144441144444244444044444444444444411111144444444444444450444444414444441111111444444444444444014244444424441121141141444444144444041144114444411111111111444444444450 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf48_1 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 48 19 22
    0x4444444255555555555555555555555555555555555555553044444444442222222222255222222222222255222222222222240444444444424444444442044444444444444444441144444444444444444445054555555555555555555555555555555404444455255555555555555555555555555555255555404444442225555555555555555555555555555525555540444411144444144444444442440 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf48_2 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 48 22 25
    0x43323455555555555555511111155555555555555555404244442424414244442455555555555555555555511555555555555555225224044245555555355555555555551155555555555555255555404444242442220444444244444244411121111111444444444555555555555515511111555555555555555552042444444444044444444444444444444444444444444444444444450 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf48_3 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 48 25 27
    0x434243444454444555555111111411111555555555555555204244442424424424222222222222222222212222222222555555555553304414142444454444555555555555111111155555555555555555532024444444442222044343224444444455555555111111111111515555555555555204444244224411414244224444444244222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf48_4 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 48 27 29
    0x33334444444444444444444111144414444444454445104134141124411414442222222222222222221212222222222222555555353320411141142421441443555555555555355555155555355555555553534044422225033344414311445555555555555555555555555555555555555555530144441141121144442222222222222222222111222222222255555555332011414441444441444244250 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf48_5 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 48 29 30
    0x3332332234222222222224222122122244444444444455555555111111111555555555555555333320444424444422222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf48_6 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 48 30 31
    0x3233322344323222444444444444455555511111111155555555553555553333202222222222222222555351111111155555555555555553333340444221212244544444454445555555511111111555555555355555333332022244444444444453535353111111113553553533535553333320444445553555555555555155551155553555555355353333044444444224222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf48_7 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 48 31 34
    0x23323223333322322222244444444224444222211111111111111115555333355333333332022222122222222222222222222222222033222333233232222242242222222222222242222242222222222032244444344444441444444444444444444444103332332322222222242222224444444444442222322222221112223222222222555533333340222222222222242222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf48_8 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 48 34 37
    0x3233333333311211311444222242444422244433133111111333333333333333333333332011111111141111112442222244242424445033344444444444444444444444444144444444103333232223242222244444444424444425231111111111111411535333335333333333202222221244444444444444444333333331111133222235333335333333333202222224422222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf48_9 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 48 37 39
    0x3323323223333322322444444444444454444111111111111111313333333333333333202222222222224444444444444444431333133314113133333333333355555555552022244444434333433333333333333333333333333535552222252302222222244442444422031333333333212213112121141111121121222222222243333335335333533355133355533353353535533204444424250 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf48_10 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 48 39 40
    0x44444444441444444444444444444444103323333332444444444444444444444444414444443144444433310323242444444444444444444341111111111113333333333333333332044444444444444443433331111111333333333333333535555320444444444444444444333331311113331333333333335555555520222444444444444444422223331311113313331333313335553555535202422424444444444444444443313331311113333333333333355555555552022222222233333333333333533333331333533333533555555555230222444244444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf48_11 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 48 40 41
    0x323233233322322323422222222222222444444344444434333333333333133333333333333353555535552022242222222424444444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf48_12 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 48 41 42
    0x3133333333322244444444444444444444444444444344444443333333101444444444444444444444114111444443333333333333332022144422244444444444333333311133333333333333333555555520222212121444444443444444443333333333333333333332333335555555555204444444444444444433333333333333333333323333355555555552022222222122224444444444450 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf48_13 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 48 42 44
    0x323332243332222222222222241222222222233333333333333333333311111113333355555555555552552022222444442455555555555555511111555555555555555540442420233233333322222222222222222222222222222222244444444444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf48_14 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 48 44 45
    0x4444444444144444444444444444444410332333333222444444444443444434444444444444444443333333333102222222222222222222222333333333333333333111111111111115555555555555555552022244244444244224420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf48_15 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 48 45 46
    0x23332333323222222222222224444444444233323223222222212222222222255555555555555554022222222233333333333333333311111111111111155155552555555555520222424244444444444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf48_16 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 48 46 47
    0x23332333322222222244444444443333333333331111333333333333555555555555202444444444443333433333311131133333333555555555555555520222222444444444433333333222222212222222222222222555555555555401222223333333333333333331111111111111113555555555555555555202222422444444444444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf48_17 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 48 47 49
    0x3323233322322222222224444244443333333331333313111333333335535555355553555520222444444444433332322222223221222222222225555555555555555402244444444443333333323222222222222322222222255555555555540222233333333333333333111111111113131331555255552555525555202222233333333335555555555111111555555555555555555555204444243555555555555555555155555555555555555555304444444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf48_18 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 48 49 51
    0x2222222233322223224233333333443333442433331131113333333355555555555555552022212333333334433322222222222222222222222222222555555555540222222222222224444244444222032223222332222232322222333333333433333422222131111133133313555555555555555552022122222222224224444444444422420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf48_19 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 48 51 52
    0x2222222233323323444444444443444444441111144444144444444454455555102222212133333334442332222222222211222222222222252555555555540333333344433322222222221212222222222225222555555555402224333333344433344443333311111113333323225555225555555202222333444333444443333111111111113335355555555555552024424424444442420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf48_20 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 48 52 53
    0x22222232233333223222222233333344443222222232222122222222322222222255555555401222333333434433441444131111111111112222225522225555552022222222224433445455555551111111111115515555555555552044424444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf48_21 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 48 53 54
    0x22222333333444444444444344444444444444444444444444103222324223444444444444444444444141144444444434444455455555510211112214444444444444444444444141144444444444422222222222102324444444444444444444441411414443444442442442522221022222444344444555455111111111111155555545555555202444442420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf48_22 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 48 54 55
    0x2223323223333344444444444344444444444444444444444444445444451022224444444444444444444414144114441444444445544555551022212333344444422222222222121222222222222222222225555401322224444444444434444444441414414144444444444222222221022222444245555555555555511111111555555555555555404444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf48_23 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 48 55 58
    0x332332322333322322212333344444444444244444444444444444444444424442224210232222233332234244442022333333333112133131111411111213332244444444444444444444444444414444444454445510344444414554555555551111111115555554555552050223333333331133433444444444444411111111444444444344444455520133131111111111213331113443344144350 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf48_24 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 48 58 60
    0x313333333331444444444444444444444441444444444443444444420113313111111111144444444444444444444444444414444444444422441044444444444444444444444444444444444444442441033344444444444444444444141444444414444444444103133433445023323333332223222323321323222323322323244323320 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf48_25 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 48 60 65
    0x31333333331131333111333333113233333323350233233333223233233333113444444444424444444444444444444444444444103323333322323322032333222333331333411333332333224333332333202332333332232331333331132332333332232332332033232333423232231332133232234444444444444444414444444444444444444444241033223344444444444444444414114444441344444444410322343320 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf48_26 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 48 65 71
    0x2333211333333133311233333233322232033332223333331333111333332333222332033224133311113131111112112323222233403333113312444444444444444444444444444442444410333311111111331133331333335034444444441444444444444444444444441033333333113133111113333311323333331503133333333113133313113333311323333331350 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cover48 : GCov 36 [23,11,13,5,7,17,19,29,31] 6 48 0 71 :=
  (GCov.app (GCov.app (GCov.app (GCov.app (GCov.of leaf48_0)
      (GCov.app (GCov.of leaf48_1)
      (GCov.of leaf48_2)))
      (GCov.app (GCov.of leaf48_3)
      (GCov.app (GCov.of leaf48_4)
      (GCov.of leaf48_5))))
      (GCov.app (GCov.app (GCov.of leaf48_6)
      (GCov.app (GCov.of leaf48_7)
      (GCov.of leaf48_8)))
      (GCov.app (GCov.app (GCov.of leaf48_9)
      (GCov.of leaf48_10))
      (GCov.app (GCov.of leaf48_11)
      (GCov.of leaf48_12)))))
      (GCov.app (GCov.app (GCov.app (GCov.of leaf48_13)
      (GCov.app (GCov.of leaf48_14)
      (GCov.of leaf48_15)))
      (GCov.app (GCov.app (GCov.of leaf48_16)
      (GCov.of leaf48_17))
      (GCov.app (GCov.of leaf48_18)
      (GCov.of leaf48_19))))
      (GCov.app (GCov.app (GCov.of leaf48_20)
      (GCov.app (GCov.of leaf48_21)
      (GCov.of leaf48_22)))
      (GCov.app (GCov.app (GCov.of leaf48_23)
      (GCov.of leaf48_24))
      (GCov.app (GCov.of leaf48_25)
      (GCov.of leaf48_26))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf49_0 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 49 0 21
    0x4444444444444444441114444444444444444445014144414444114414411144114444145555555555555511111111555555555555552304141447044444444444444441111444444444444444445044244244444444211211144444244424444420444444444444441141411444444414444444044244444444442141411144442424444442044441455555555555555555555555555552555404444111111111144414444442440 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf49_1 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 49 21 26
    0x32334444442422222222255555555511111111155555555555555555404444441411124444444224444444422034432244444244442244142144442244424444444442043344244444444244244414444244244444444244220444444442555555255551555555155555155555555555535304444444444414444444444444444444420444424424442444414411442444424442442444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf49_2 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 49 26 29
    0x3344343344224444442244214414442242244444444222220424224442424555555555555555555511155555555555555555555404424114111411111424555555555555555555555515555555555555555525534042244244444424240422444442244442244111222222222222222252222222122225222222222222253011141214444244445551555555155553111515355555555553555320442444244440 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf49_3 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 49 29 31
    0x3332222223222222242221222241222244444444445555555555511111111555555555355555333320242444444555555555555111111111555555535555533332022244422222220332244444444444444411111114444444444454510223344444444444441111111111111114445555555553202222222222212222122222224424444442222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf49_4 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 49 31 32
    0x23223332343224344443444433313111111111111133355555533555532024444444444443331331111111111133355555533555533320222444442224442222233431111311113315531553355553333320241122224444444444422322222232211111122222522222555533333402224444444444444331333331111311113355555533555533333202444444544445555555511111111115555555335535333332022222244224222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf49_5 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 49 32 33
    0x333223332332244444444444444444414411141414444444434334555310222222242211214222222444444444445555555511111111115535553335553333332022222242222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf49_6 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 49 33 34
    0x333322333444444444414444444441444444444444444444441033222222224444444224444223233333111111133333555533335533333332044444442224442222211111111111311115355533355333353320222122244444244444442222222222221111222222222222255333333340222222444444444445555555511111111115555533335533333332022222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf49_7 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 49 34 37
    0x3232333344444444444444444444444444444414444444441033223222222222221122222222422222222222222222220232333323322322222444444444442444433333111111113333335353333353333332022444444442244442122111111111111131131353333353333333320222211222222222222222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf49_8 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 49 37 38
    0x2333232444444444444444444411444444444444444444403332344444444443444444444444444444444444443434433310324444444444444444443411111111144344333333333333332022244442444424444224111111311111111113335353353333533332042222212424444424444444242222222222123222222223233335555555554022222222222222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf49_9 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 49 38 39
    0x3332333322222332444444444442444444444141444444444443333333333333104244444444444444444111111111111111133333333333333333320222222222222222222222222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf49_10 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 49 39 40
    0x3232333344444444444444444444444444444344444444441033244442444434443444411111141114443443333333333203244244444444444444444111111111111111333333333333333333202244444444424444424233333311111333133333333333555555555202222222244444444444434444313331331111113333333333333555555555202222222222333333333333335333333333335333335355555555553022244442444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf49_11 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 49 40 43
    0x3332333322222222222222222222222222222222222224444424422023332322333232322244442444424444333333311111333333333333333335555520222222222122222222222222222244444444203123332232322221111241222121121144444444444444433333333333313333333333323222222222222202124444433333333333333333333333333333353333555522222202222224141444442450 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf49_12 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 49 43 45
    0x31233312322222222212221222124444444443333433333333333313333332222222222255555555520222222221244444144444444450234444444444444444444444444444434444103223332322232224444443333333333333333333333333333333333355530222222222222222222224344433333333333313333111113333333555555555555555204222224333335555555555555111555555555555555555554044444444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf49_13 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 49 45 47
    0x33233233322322222222222224444444443333322333322222122222232222255555555555555540222222223433334333343333131111111111111111515555255552555522022224244224255555555555555555511555555555555555555404444442023232233323222222222222222222242222422244242424242444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf49_14 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 49 47 50
    0x2232222222222222222333333333333333333333111111133333333555555555555555202222221222333333333333333333333333111113333222225555555555555552022222222244244444444555555555555551111515555555555555540242033233233324222222222222222444434444333322232222222222222322222222222555555555554022222242222242244444444444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf49_15 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 49 50 51
    0x222222223232223222222422211222233333333433333334123113111111111111222225522255552552022222222244244424444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf49_16 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 49 51 52
    0x222222223332332244444444444444444444144141444344444444434444555510222333333344333344243333111111133333333555555555555555202244112224222222234433334444555551111111111115553555555555555520443333555555555551115115115555555555555555554044444444444220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf49_17 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 49 52 55
    0x222233223231444444444434444444444444444441444444444544441021111111111121112111111211244444445555551111111111111115555555555552014444450222233332332232222222211221142222222222444442424442022222322333233222222222122122222333333444333444343333111111113313333525552525555552022242224442242444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf49_18 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 49 55 57
    0x2333232233323223244444444444444444444444444444144444444444444451022332323132224444444441444444344444414444444344444444442222102323232342244442022323333233243223222122211333444444222224222221221222242222222222222222224013222222242444444444444511111111111111144545555555552024442444220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf49_19 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 49 57 58
    0x3332333322222322333144444444444444444444444444444444444444444445510222332233323222332433343220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf49_20 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 49 58 59
    0x323233334444444444444444444444444444424444444444103323444444444414444444444444444444444444454544441032332123144444444444222242222211222242222242222224222303232334444444444444444444444444444444444244444422210233244444414444441444444144444441144444444444103234334444444444444111111114444144444444104320 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf49_21 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 49 59 61
    0x23334444444444444444444444414444444434441032233332323221233331313222223332323242202323223332322323214444444444444444444444444444444444444442444103133123444444444444444444444444444442444444442224410322232332234344445444444444111111141444444444444104444444444444111111111444444444444104320 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf49_22 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 49 61 64
    0x321333133344113331111113331124444444444444444444444444444414444444441033313331435023232233333344444444424444444444444444444444444444451032312333333132322333333232342033323333222233323331422222222222222212222222222222242222222224021233323332322444444444444444444111444441444444444441033343320 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf49_23 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 49 64 67
    0x3323233321333313313312333323323332333203232222131231311211111113131344444444434444444444144444444444444441023123444444144444444441444444444444444410234023232233333313131133333313232444444444444444444444444444444444444441033333323220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf49_24 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 49 67 71
    0x23333213331331333312331331333324444444444444444444444444444434410220233232233333133313113333133323222320323232233333323313113333313323223332033333333313313444444444444444444444444444444444441013344444444444444444444444444444444444103333333133444444444441444444444441444444444421044444444444444414444444444414444444103333310 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cover49 : GCov 36 [23,11,13,5,7,17,19,29,31] 6 49 0 71 :=
  (GCov.app (GCov.app (GCov.app (GCov.app (GCov.of leaf49_0)
      (GCov.app (GCov.of leaf49_1)
      (GCov.of leaf49_2)))
      (GCov.app (GCov.of leaf49_3)
      (GCov.app (GCov.of leaf49_4)
      (GCov.of leaf49_5))))
      (GCov.app (GCov.app (GCov.of leaf49_6)
      (GCov.app (GCov.of leaf49_7)
      (GCov.of leaf49_8)))
      (GCov.app (GCov.of leaf49_9)
      (GCov.app (GCov.of leaf49_10)
      (GCov.of leaf49_11)))))
      (GCov.app (GCov.app (GCov.app (GCov.of leaf49_12)
      (GCov.app (GCov.of leaf49_13)
      (GCov.of leaf49_14)))
      (GCov.app (GCov.of leaf49_15)
      (GCov.app (GCov.of leaf49_16)
      (GCov.of leaf49_17))))
      (GCov.app (GCov.app (GCov.of leaf49_18)
      (GCov.app (GCov.of leaf49_19)
      (GCov.of leaf49_20)))
      (GCov.app (GCov.app (GCov.of leaf49_21)
      (GCov.of leaf49_22))
      (GCov.app (GCov.of leaf49_23)
      (GCov.of leaf49_24))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf50_0 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 50 0 23
    0x44244442244444414441114444441444441444444044444444444441444411444444444444444444440444444444444444441111444444444444444445044444444444444441111144444444444444445044444444444444441111144444444444444440424444414144441111141414444244444244044444444444441111111144444444441445044444444444411111111144444444414450 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf50_1 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 50 23 27
    0x22234444444222244444441112244444444242444442203344444444555451111111111111111155554555552024442422222225555555515111111155555555555555555540244422411112244422442444244444204444444444444444444114144444444444444444445044244555555555555551111111155555555555555540444444442442441444442445555555555555555555511155555555555555555404444444424420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf50_2 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 50 27 28
    0x33334432244445455555555151111111111555555555555555204442424412222222222222222222221211222222222255555555555404124124444444455555555555511111111155555555555555552204455555555355555551551111515555555555555252240244444444442220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf50_3 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 50 28 30
    0x3333444444444444444441111144144444444545441013144142414214411114111441424411414424222503343343444444444445555555551151111111555555555555555552044442424222222222225555511111111555555555555555555340444414214244445555555555555555111111115555555555555522234044424444444422220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf50_4 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 50 30 32
    0x23332332232222222222211122122122222244444455555555555511111111155555553355553333202222442222222033324324343222222222241211424444444442222522222221111111222222222222225522340222224422224422222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf50_5 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 50 32 33
    0x3333333144444444444444444441144144144444444443441023111212122211444442222224222222222222112222222222223335353333320121121112212144245333333333335333331111333333333353533333204242222250 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf50_6 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 50 33 34
    0x2333323222322222444444444444443333311111131113333355553333553333202444444244444242313313131111111335355553333553333332022412122122222244444444444333133313111111114131555533335533333320422222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf50_7 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 50 34 36
    0x32333323244444444444444444444144444411444444444444104444444434444444444444444144444444444543441032222222222222122222444444444444444331333131111111333222253332253333333202222222222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf50_8 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 50 36 38
    0x344444441444444414444444444444444410333333223232222222222222222222222223443333335333333333333333333333333333333333332330222222222222222203332223334332322222444444444444444433333311111113333333333333333333333204444444424444424211431111111111111333333333333333333202222221224222222222222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf50_9 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 50 38 39
    0x2323334444444414444444444444444444444444444410233222222222222222222222222222222222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf50_10 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 50 39 40
    0x32332333244444444444444444444144444444444444444343103223232244444444444444441111111111131111133333333333333333202222224444444422222222222222222111222223333333333355555555401444444442222222222222222221222222233233333335555555540222222222222222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf50_11 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 50 40 41
    0x32333333223232222222224444424443333333111111333333333333333333335530222224444244442244422223333333113333333333333333355555555202222222222222222222224444444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf50_12 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 50 41 43
    0x232333223322222222222222212222222222224222222444442442022333333332223222222224444444422222222233333333133333133333353333355555555202121112222222234433333333333333333333333313333353333355555222202222243333333333333333311113333335333355555555204424442450 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf50_13 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 50 43 44
    0x32332333222222222222444444442333333333333333313333333333333333335355553520222222222244444444333333333333333333133333333333333322555555552022222222222224244444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf50_14 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 50 44 46
    0x33233332322232222222222222222222222222222224242444444202332322333232244444343333433333433333333334433333333333333302444444443333333333333311313333333333333333335552022222222222222222444444433333333333333333331333333335352225252222252302434333333333333333333311111113333535555555555222230222242244424444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf50_15 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 50 46 47
    0x233232232222222222222222212244444444333333333322222211122222222222222555555555554022222333333333333333333111111111111111155555555555555552022222244444444442220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf50_16 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 50 47 49
    0x2222222222222222222222222212122222222224244444444424420333222332232222222222221444444443333333222222221112222222222225555555555555540242222223333333333333333333111113111111113155555555555255552023333333333333333333331111111133335555555555555555202224424444444444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf50_17 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 50 49 51
    0x222222222222222222222222221422223333333333333333311111111111111131125255555255555555202222224424244424444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf50_18 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 50 51 52
    0x22422322222214444444444444444444444444444444444444454444441023333334434333434444111111144444444444355555555520422222334222334322221111111212222222222555555555553022222222222222222222221211111222222222255555555555553024333333342222222222222221122222222222222222225555555301333333322222222222222222222222222222222222222225222301211223333333333433422222222111111122222222222222222222223023333334333333322222221111111122322222222222222222230411334333334352222221111111111122222555222222222230444425555555355555555555115555555555555555555404444444440 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf50_19 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 50 52 53
    0x22222332322232222222221121333333342233222222222222222222222222222222555555554022333343443433444411111111111411112222225522225555552022222222244424444424420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf50_20 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 50 53 55
    0x2223333322323444444444444444444444444444434444444444444444102222222211111422222222222442244444220222233323222322222233333444333444242331111111113333313355555555555552022122122333334444434442222222211111122222222222222222222240222233334443334443333331111111111333333555555555555520222222442444444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf50_21 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 50 55 57
    0x22333333223444444444344434444444444444444444444445444410322222212322243444344442222222222222222222222222222222222223022222223222222244444420223222333233232222231222233344444324222222222121122222222222222225222555401222223242224444444444444411111111114114444454444555510244443455555155555551111111515555555555540420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf50_22 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 50 57 59
    0x3233233322344444444444444444444444444444444344444454441032332231231131332234444444444444344414444444444444444444444442210232432332234220232333223322232332233211232332223222432334233420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf50_23 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 50 59 60
    0x32333333444444444444444444114144444431444444444410233244444444244444144444444444444434444444444441023444444444444444444444444444434444444444444410331231314444444422222222212211112222222222222222222401323334444444444444444444444144444411444444424444103444444414444144444441444444444444444544441032243433320 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf50_24 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 50 60 63
    0x3233233323223233133113223133233313444444444444444441411444444444434444451023233420232333243232232332131132132332444444444444441444444444444444444444445441043232232334444444444441144111414444444445410202332322333344444444434444444444444444444444444444544410232222111331232222243332234442444444111111111111111111114444442020 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf50_25 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 50 63 67
    0x1444444444414111114144414444444444203333333131333311311333313233332333350244444444444444444444444444441444410333333313133331111133332323333233333502233333331323333111113333132333313333335021333333343133334444444444444444444444441444444444444241013113333134444444444444444444444444444244444444421033331333333350 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leaf50_26 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 50 67 71
    0x323332133133131333133233132333233202233332331231313333331231313333332203434333133323133233133344444444444441444144444444444444441032331333444444444444444444444444444441444410332011333333313133311111133334444444424444444444444444444444444410342444444444444444444444444444444444103333133350 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cover50 : GCov 36 [23,11,13,5,7,17,19,29,31] 6 50 0 71 :=
  (GCov.app (GCov.app (GCov.app (GCov.app (GCov.of leaf50_0)
      (GCov.app (GCov.of leaf50_1)
      (GCov.of leaf50_2)))
      (GCov.app (GCov.of leaf50_3)
      (GCov.app (GCov.of leaf50_4)
      (GCov.of leaf50_5))))
      (GCov.app (GCov.app (GCov.of leaf50_6)
      (GCov.app (GCov.of leaf50_7)
      (GCov.of leaf50_8)))
      (GCov.app (GCov.app (GCov.of leaf50_9)
      (GCov.of leaf50_10))
      (GCov.app (GCov.of leaf50_11)
      (GCov.of leaf50_12)))))
      (GCov.app (GCov.app (GCov.app (GCov.of leaf50_13)
      (GCov.app (GCov.of leaf50_14)
      (GCov.of leaf50_15)))
      (GCov.app (GCov.app (GCov.of leaf50_16)
      (GCov.of leaf50_17))
      (GCov.app (GCov.of leaf50_18)
      (GCov.of leaf50_19))))
      (GCov.app (GCov.app (GCov.of leaf50_20)
      (GCov.app (GCov.of leaf50_21)
      (GCov.of leaf50_22)))
      (GCov.app (GCov.app (GCov.of leaf50_23)
      (GCov.of leaf50_24))
      (GCov.app (GCov.of leaf50_25)
      (GCov.of leaf50_26))))))

theorem OMA.solution : OMA.R_oeis_a325480_R1_H3_R2_H3_R1_H4_R1.H1 := by
  intro i hi hl
  interval_cases i
  exacts [GCov.seed (i := 46) r36 (by decide) cover46,
    GCov.seed (i := 47) r36 (by decide) cover47,
    GCov.seed (i := 48) r36 (by decide) cover48,
    GCov.seed (i := 49) r36 (by decide) cover49,
    GCov.seed (i := 50) r36 (by decide) cover50]
