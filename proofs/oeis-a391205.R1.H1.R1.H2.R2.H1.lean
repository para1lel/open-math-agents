import OMAReductions.R_oeis_a391205_R1_H1_R1_H2_R2

-- Step oeis-a391205.R1.H1.R1.H2.R2.H1: hypothesis H1 of reduction oeis-a391205.R1.H1.R1.H2.R2
-- Credit: @para1lel

/-
Four nonzero digits. The gap restrictions come from @Eloitor (#261029).
The units filter, the sparse-window idea, and the obstruction to covering the ranges by
individual affine witnesses, were described by @shayan621993 in notes
#2434430, #2434646 and #2434813. The proof below groups monomials by their three
slopes on translated cones instead. It uses the digit transfer lemma
from the first reduction, and the truncated-binomial argument used in
@i-kacba’s SevenBlock.truncated_binomial (#104632,
proofs/oeis-a391205.R1.H1.R1.H1.lean).

For p ≥ 5, start with nine cones in the ordinary case and seven rays
per exceptional digit pair. A node either separates zero from positive
values of a parameter or compares two parameters. The resulting 3666
witnesses need at most the first four terms after the constant in the
binomial expansion. Every tree is checked in Lean, including boundary
points and discarded tails. For p < 5, modular prefixes handle all
possible gaps by a smaller finite calculation.
-/

namespace SparseFour

open OMA.R_oeis_a391205_R1

private def Hit (m : ℕ) : Prop := ∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m ^ k)

/- An exponent is its base value and three slopes on a translated cone.
   Store powers of 10 at the base in the coefficient of a term. -/
private structure Vec where
  x : ℕ
  y : ℕ
  z : ℕ
  deriving DecidableEq

private def Vec.eval (v n : Vec) := v.x*n.x + v.y*n.y + v.z*n.z
private def Vec.le (v w : Vec) := decide (v.x ≤ w.x) && decide (v.y ≤ w.y) && decide (v.z ≤ w.z)

private lemma Vec.mono {v w : Vec} (n : Vec) (h : v.le w) : v.eval n ≤ w.eval n := by
  simp only [le,Bool.and_eq_true,decide_eq_true_eq] at h
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ h.1.1)
    (Nat.mul_le_mul_right _ h.1.2)) (Nat.mul_le_mul_right _ h.2)

private structure Term where
  w : Vec
  c : ℕ

private def Term.val (n : Vec) (t : Term) := t.c * 10 ^ t.w.eval n

private def value (n : Vec) (ts : List Term) := (ts.map (Term.val n)).sum

private structure Bounds where
  valid : Bool
  lo : ℕ
  hi : ℕ

/-- Contributions below a chosen slope are bounded by their base values
once the common shift is factored out. Terms strictly above it must be
multiples of the next place, so they cannot change the chosen digit. -/
private def bounds (v : Vec) (D : ℕ) : List Term → Bounds
  | [] => ⟨true,0,0⟩
  | t :: ts =>
    let a := bounds v D ts
    if t.w.le v then
      ⟨a.valid, if v.le t.w then t.c+a.lo else a.lo, t.c+a.hi⟩
    else ⟨a.valid && v.le t.w && (t.c % D == 0),a.lo,a.hi⟩

private lemma bounds_sound (v n : Vec) (D : ℕ) (ts : List Term)
    (h : (bounds v D ts).valid) :
    ∃ a, (bounds v D ts).lo * 10 ^ v.eval n ≤ a ∧ a ≤ (bounds v D ts).hi * 10 ^ v.eval n ∧
    ∃ b, value n ts = a + (D * 10 ^ v.eval n) * b := by
  induction ts with
  | nil => exact ⟨0,by simp [bounds],by simp [bounds],0,by simp [value]⟩
  | cons t ts ih =>
    rw [show value n (t :: ts) = t.c * 10 ^ t.w.eval n + value n ts by simp [value,Term.val]]
    by_cases lo : t.w.le v
    · simp only [bounds,if_pos lo] at h ⊢
      obtain ⟨a,ha,hA,b,hb⟩ := ih h
      refine ⟨t.c * 10 ^ t.w.eval n + a,?_,?_,b,by rw [hb,add_assoc]⟩
      · split
        · rename_i hi
          rw [Nat.add_mul]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Vec.mono n hi))) ha
        · exact ha.trans (Nat.le_add_left _ _)
      · rw [Nat.add_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Vec.mono n lo))) hA
    · simp only [bounds,if_neg lo,Bool.and_eq_true,beq_iff_eq] at h ⊢
      obtain ⟨a,ha,hA,b,hb⟩ := ih h.1.1
      obtain ⟨c,hc⟩ := Nat.dvd_of_mod_eq_zero h.2
      obtain ⟨d,hd⟩ := pow_dvd_pow (10 : ℕ) (Vec.mono n h.1.2)
      exact ⟨a,ha,hA,c*d+b,by rw [hb,hc,hd];ring⟩

private def sees (v : Vec) (f : ℕ) (ts : List Term) : Bool :=
  let a := bounds v (10^f*10) ts
  a.valid && (a.lo / 10^f == a.hi / 10^f) && (a.lo / 10^f % 10 == 7)

private lemma sees_sound {v : Vec} {f : ℕ} {ts : List Term} (h : sees v f ts)
    (n : Vec) : value n ts / 10 ^ (f + v.eval n) % 10 = 7 := by
  simp only [sees,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨a,ha,hA,b,hb⟩ := bounds_sound v n _ ts h.1.1
  have lo := Nat.div_le_div_right (c := 10^(f+v.eval n)) ha
  have hi := Nat.div_le_div_right (c := 10^(f+v.eval n)) hA
  rw [pow_add, Nat.mul_div_mul_right _ _ (by positivity)] at lo hi
  rw [hb,pow_add,show 10^f*10*10^v.eval n*b = (10^f*10^v.eval n)*(10*b) by ring,
    Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
  exact (congrArg (· % 10) (le_antisymm (hi.trans_eq h.1.2.symm) lo)).trans h.2

private def Vec.add (u v : Vec) : Vec := ⟨u.x+v.x,u.y+v.y,u.z+v.z⟩
private def Vec.mul (u : Vec) (a : ℕ) : Vec := ⟨a*u.x,a*u.y,a*u.z⟩

private lemma Vec.eval_add (u v n : Vec) : (u.add v).eval n = u.eval n + v.eval n := by
  simp [eval,add];ring

private lemma Vec.eval_mul (u n : Vec) (a : ℕ) : (u.mul a).eval n = a * u.eval n := by
  simp [eval,mul];ring

private def prod (b a d : Term) (m i j t : ℕ) : Term :=
  ⟨((b.w.mul i).add (a.w.mul j)).add (d.w.mul t),m*b.c^i*a.c^j*d.c^t⟩

private lemma value_prod (n : Vec) (b a d : Term) (m i j t : ℕ) :
    Term.val n (prod b a d m i j t) = m*Term.val n b^i*Term.val n a^j*Term.val n d^t := by
  simp only [prod,Term.val,Vec.eval_add,Vec.eval_mul,pow_add,mul_comm i,mul_comm j,mul_comm t,pow_mul]
  ring

private structure Dig where
  b : ℕ
  a : ℕ
  d : ℕ

private structure Cone where
  b : Vec
  x : Vec
  y : Vec
  z : Vec

private def Cone.pt (C : Cone) (n : Vec) :=
  ((C.b.add (C.x.mul n.x)).add (C.y.mul n.y)).add (C.z.mul n.z)

private def Cone.P (C : Cone) := Vec.mk C.x.x C.y.x C.z.x
private def Cone.G (C : Cone) := Vec.mk C.x.y C.y.y C.z.y
private def Cone.R (C : Cone) := Vec.mk C.x.z C.y.z C.z.z

private def num (l : Dig) (p : Vec) := 1 + 10^p.x*(l.b+10^p.y*(l.a+10^p.z*l.d))

private def low (l : Dig) (C : Cone) : Term := ⟨C.P,l.b*10^C.b.x⟩
private def med (l : Dig) (C : Cone) : Term := ⟨C.P.add C.G,l.a*10^(C.b.x+C.b.y)⟩
private def top (l : Dig) (C : Cone) : Term :=
  ⟨(C.P.add C.G).add C.R,l.d*10^(C.b.x+C.b.y+C.b.z)⟩

private def tail (l : Dig) (C : Cone) (n : Vec) :=
  Term.val n (low l C) + Term.val n (med l C) + Term.val n (top l C)

private lemma P_eq (C : Cone) (n : Vec) : (C.pt n).x = C.b.x+C.P.eval n := by
  simp [Cone.pt,Cone.P,Vec.add,Vec.mul,Vec.eval];ring

private lemma decomp (l : Dig) (C : Cone) (n : Vec) :
    tail l C n = 10^(C.pt n).x * (l.b+10^(C.pt n).y*(l.a+10^(C.pt n).z*l.d)) := by
  have gy : (C.pt n).y = C.b.y+C.G.eval n := by
    simp [Cone.pt,Cone.G,Vec.add,Vec.mul,Vec.eval];ring
  have rz : (C.pt n).z = C.b.z+C.R.eval n := by
    simp [Cone.pt,Cone.R,Vec.add,Vec.mul,Vec.eval];ring
  simp only [tail,low,med,top,Term.val,Vec.eval_add,gy,rz,P_eq,pow_add]
  ring

private lemma value_add (n : Vec) (U V : List Term) : value n (U ++ V) = value n U + value n V := by
  simp [value]

private def block1 (l : Dig) (C : Cone) (m : ℕ) :=
  let b := low l C
  let a := med l C
  let d := top l C
  [prod b a d m 1 0 0,
   prod b a d m 0 1 0,
   prod b a d m 0 0 1]

private lemma block1_val (l : Dig) (C : Cone) (m : ℕ) (n : Vec) :
    value n (block1 l C m) = m * tail l C n ^ 1 := by
  simp only [value,block1,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,value_prod,tail]
  ring

private def block2 (l : Dig) (C : Cone) (m : ℕ) :=
  let b := low l C
  let a := med l C
  let d := top l C
  [prod b a d m 2 0 0,
   prod b a d (m*2) 1 1 0,
   prod b a d (m*2) 1 0 1,
   prod b a d m 0 2 0,
   prod b a d (m*2) 0 1 1,
   prod b a d m 0 0 2]

private lemma block2_val (l : Dig) (C : Cone) (m : ℕ) (n : Vec) :
    value n (block2 l C m) = m * tail l C n ^ 2 := by
  simp only [value,block2,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,value_prod,tail]
  ring

private def block3 (l : Dig) (C : Cone) (m : ℕ) :=
  let b := low l C
  let a := med l C
  let d := top l C
  [prod b a d m 3 0 0,
   prod b a d (m*3) 2 1 0,
   prod b a d (m*3) 2 0 1,
   prod b a d (m*3) 1 2 0,
   prod b a d (m*6) 1 1 1,
   prod b a d (m*3) 1 0 2,
   prod b a d m 0 3 0,
   prod b a d (m*3) 0 2 1,
   prod b a d (m*3) 0 1 2,
   prod b a d m 0 0 3]

private lemma block3_val (l : Dig) (C : Cone) (m : ℕ) (n : Vec) :
    value n (block3 l C m) = m * tail l C n ^ 3 := by
  simp only [value,block3,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,value_prod,tail]
  ring

private def block4 (l : Dig) (C : Cone) (m : ℕ) :=
  let b := low l C
  let a := med l C
  let d := top l C
  [prod b a d m 4 0 0,
   prod b a d (m*4) 3 1 0,
   prod b a d (m*4) 3 0 1,
   prod b a d (m*6) 2 2 0,
   prod b a d (m*12) 2 1 1,
   prod b a d (m*6) 2 0 2,
   prod b a d (m*4) 1 3 0,
   prod b a d (m*12) 1 2 1,
   prod b a d (m*12) 1 1 2,
   prod b a d (m*4) 1 0 3,
   prod b a d m 0 4 0,
   prod b a d (m*4) 0 3 1,
   prod b a d (m*6) 0 2 2,
   prod b a d (m*4) 0 1 3,
   prod b a d m 0 0 4]

private lemma block4_val (l : Dig) (C : Cone) (m : ℕ) (n : Vec) :
    value n (block4 l C m) = m * tail l C n ^ 4 := by
  simp only [value,block4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,value_prod,tail]
  ring

/- Truncation at depth j leaves a multiple of the (j+1)-st power, and
   the omitted coefficient vanishes if the requested power is at most j. -/
private lemma cut1 (X k : ℕ) : ∃ z : ℕ, (k ≤ 1 → z = 0) ∧
    (1+X)^k = 1 + k.choose 1 * X^1 + X^2*z := by
  induction k with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨z,hz,eq⟩ := ih
    refine ⟨z*(1+X)+k.choose 1,?_,?_⟩
    · intro h
      rw [hz (by omega),Nat.choose_eq_zero_of_lt (show k < 1 by omega)];simp
    · rw [pow_succ,eq,Nat.choose_succ_succ k 0,Nat.choose_zero_right]
      ring

private lemma cut2 (X k : ℕ) : ∃ z : ℕ, (k ≤ 2 → z = 0) ∧
    (1+X)^k = 1 + k.choose 1 * X^1 + k.choose 2 * X^2 + X^3*z := by
  induction k with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨z,hz,eq⟩ := ih
    refine ⟨z*(1+X)+k.choose 2,?_,?_⟩
    · intro h
      rw [hz (by omega),Nat.choose_eq_zero_of_lt (show k < 2 by omega)];simp
    · rw [pow_succ,eq,Nat.choose_succ_succ k 1, Nat.choose_succ_succ k 0,Nat.choose_zero_right]
      ring

private lemma cut3 (X k : ℕ) : ∃ z : ℕ, (k ≤ 3 → z = 0) ∧
    (1+X)^k = 1 + k.choose 1 * X^1 + k.choose 2 * X^2 + k.choose 3 * X^3 + X^4*z := by
  induction k with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨z,hz,eq⟩ := ih
    refine ⟨z*(1+X)+k.choose 3,?_,?_⟩
    · intro h
      rw [hz (by omega),Nat.choose_eq_zero_of_lt (show k < 3 by omega)];simp
    · rw [pow_succ,eq,Nat.choose_succ_succ k 2, Nat.choose_succ_succ k 1, Nat.choose_succ_succ k 0,Nat.choose_zero_right]
      ring

private lemma cut4 (X k : ℕ) : ∃ z : ℕ, (k ≤ 4 → z = 0) ∧
    (1+X)^k = 1 + k.choose 1 * X^1 + k.choose 2 * X^2 + k.choose 3 * X^3 + k.choose 4 * X^4 + X^5*z := by
  induction k with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨z,hz,eq⟩ := ih
    refine ⟨z*(1+X)+k.choose 4,?_,?_⟩
    · intro h
      rw [hz (by omega),Nat.choose_eq_zero_of_lt (show k < 4 by omega)];simp
    · rw [pow_succ,eq,Nat.choose_succ_succ k 3, Nat.choose_succ_succ k 2, Nat.choose_succ_succ k 1, Nat.choose_succ_succ k 0,Nat.choose_zero_right]
      ring

private def blocks (l : Dig) (C : Cone) (k j : ℕ) :=
  let b := [Term.mk ⟨0,0,0⟩ 1] ++ block1 l C (k.choose 1)
  let c := b ++ block2 l C (k.choose 2)
  let d := c ++ block3 l C (k.choose 3)
  if j == 1 then b else if j == 2 then c else if j == 3 then d
  else d ++ block4 l C (k.choose 4)

set_option maxHeartbeats 700000 in
private lemma blocks_eq (l : Dig) (C : Cone) (k j : ℕ) (n : Vec) (h : 1 ≤ j ∧ j ≤ 4) :
    ∃ z, (k ≤ j → z = 0) ∧ (num l (C.pt n))^k = value n (blocks l C k j) + tail l C n^(j+1)*z := by
  have init : value n [Term.mk ⟨0,0,0⟩ 1] = 1 := by simp [value,Term.val,Vec.eval]
  rw [show num l (C.pt n) = 1 + tail l C n by rw [decomp];rfl]
  obtain ⟨hj,hh⟩ := h
  interval_cases j
  · rw [show blocks l C k 1 = [Term.mk ⟨0,0,0⟩ 1] ++ block1 l C (k.choose 1) by rfl,
      value_add, init,block1_val]
    exact cut1 (tail l C n) k
  · rw [show blocks l C k 2 = [Term.mk ⟨0,0,0⟩ 1] ++ block1 l C (k.choose 1) ++ block2 l C (k.choose 2) by rfl,
      value_add, value_add, init,block1_val,block2_val]
    exact cut2 (tail l C n) k
  · rw [show blocks l C k 3 = [Term.mk ⟨0,0,0⟩ 1] ++ block1 l C (k.choose 1) ++ block2 l C (k.choose 2) ++ block3 l C (k.choose 3) by rfl,
      value_add, value_add, value_add, init,block1_val,block2_val,block3_val]
    exact cut3 (tail l C n) k
  · rw [show blocks l C k 4 = [Term.mk ⟨0,0,0⟩ 1] ++ block1 l C (k.choose 1) ++ block2 l C (k.choose 2) ++ block3 l C (k.choose 3) ++ block4 l C (k.choose 4) by rfl,
      value_add, value_add, value_add, value_add, init,block1_val,block2_val,block3_val,block4_val]
    exact cut4 (tail l C n) k

private def test (l : Dig) (C : Cone) (k j f : ℕ) (v : Vec) :=
  decide (k ≤ 14) && decide (1 ≤ j ∧ j ≤ 4) &&
  (decide (k ≤ j) || (decide (f < (j+1)*C.b.x) && v.le (C.P.mul (j+1)))) &&
  sees v f (blocks l C k j)

private lemma test_ok (l : Dig) (C : Cone) (k j f : ℕ) (v : Vec)
    (h : test l C k j f v) (n : Vec) : Hit (num l (C.pt n)) := by
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk,hj⟩,hcut⟩,hsee⟩ := h
  obtain ⟨z,z0,eq⟩ := blocks_eq l C k j n hj
  let i := f + v.eval n
  refine ⟨k,hk,mem7 i _ ?_⟩
  have dvd : 10^i * 10 ∣ tail l C n^(j+1)*z := by
    rcases hcut with hle|⟨hbase,hv⟩
    · rw [z0 hle,mul_zero];exact dvd_zero _
    rw [decomp,mul_pow,← pow_mul,← pow_succ]
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    apply pow_dvd_pow
    have hm := Vec.mono n hv
    rw [Vec.eval_mul] at hm
    rw [P_eq,mul_comm, Nat.mul_add]
    unfold i
    omega
  obtain ⟨w,hw⟩ := dvd
  rw [eq,hw,Nat.mul_assoc,Nat.add_mul_div_left _ _ (by positivity),Nat.add_mul_mod_self_left]
  exact sees_sound hsee n

/-- The suffix condition used at large first gaps. -/
private def legal (l : Dig) (p : Vec) := 5 ≤ p.x ∧
  (p.y = 1 → l.b+10*l.a ∈ ({28,32,65,66} : Finset ℕ)) ∧ (2 ≤ p.y → l.b=2 ∨ l.b=4)

private def Works (l : Dig) (C : Cone) :=
  ∀ n : Vec, legal l (C.pt n) → Hit (num l (C.pt n))

private def zero : Vec := ⟨0,0,0⟩

private def reject (l : Dig) (C : Cone) :=
  decide (C.b.x < 5 ∧ C.P = zero) ||
  decide (C.b.y = 1 ∧ C.G = zero ∧ l.b+10*l.a ∉ ({28,32,65,66} : Finset ℕ)) ||
  decide (2 ≤ C.b.y ∧ ¬(l.b=2 ∨ l.b=4))

private lemma reject_ok (l : Dig) (C : Cone) (h : reject l C) : Works l C := by
  intro n hn
  obtain ⟨hp,hg,hr⟩ := hn
  have gy : (C.pt n).y = C.b.y+C.G.eval n := by
    simp [Cone.pt,Cone.G,Vec.add,Vec.mul,Vec.eval];ring
  simp only [reject,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with (⟨a,b⟩|⟨a,b,c⟩)|⟨a,b⟩
  · rw [P_eq,b] at hp
    simp [zero,Vec.eval] at hp
    omega
  · apply (c (hg ?_)).elim
    rw [gy,a,b];simp [zero,Vec.eval]
  · exact (b (hr (by omega))).elim

private def turn (C : Cone) (i : ℕ) : Cone :=
  match i with
  | 3 | 8 => ⟨C.b,C.y,C.x,C.z⟩
  | 4 | 10 => ⟨C.b,C.z,C.y,C.x⟩
  | 6 => ⟨C.b,C.x,C.z,C.y⟩
  | 7 => ⟨C.b,C.y,C.z,C.x⟩
  | 9 => ⟨C.b,C.z,C.x,C.y⟩
  | _ => C

private lemma turn_ok {l : Dig} {C : Cone} (i : ℕ) (h : Works l (turn C i)) : Works l C := by
  intro n hn
  have aux (m : Vec) (he : (turn C i).pt m = C.pt n) : Hit (num l (C.pt n)) := by
    rw [← he] at hn ⊢
    exact h _ hn
  unfold turn at aux
  split at aux
  · apply aux ⟨n.y,n.x,n.z⟩
    simp [Cone.pt,Vec.add,Vec.mul,add_comm,add_left_comm,add_assoc]
  · apply aux ⟨n.y,n.x,n.z⟩
    simp [Cone.pt,Vec.add,Vec.mul,add_comm,add_left_comm,add_assoc]
  · apply aux ⟨n.z,n.y,n.x⟩
    simp [Cone.pt,Vec.add,Vec.mul,add_comm,add_left_comm,add_assoc]
  · apply aux ⟨n.z,n.y,n.x⟩
    simp [Cone.pt,Vec.add,Vec.mul,add_comm,add_left_comm,add_assoc]
  · apply aux ⟨n.x,n.z,n.y⟩
    simp [Cone.pt,Vec.add,Vec.mul,add_comm,add_left_comm,add_assoc]
  · apply aux ⟨n.y,n.z,n.x⟩
    simp [Cone.pt,Vec.add,Vec.mul,add_comm,add_left_comm,add_assoc]
  · apply aux ⟨n.z,n.x,n.y⟩
    simp [Cone.pt,Vec.add,Vec.mul,add_comm,add_left_comm,add_assoc]
  · exact aux n rfl

private def leftSide (C : Cone) (small : Bool) : Cone :=
  if small then ⟨C.b,zero,C.y,C.z⟩ else ⟨C.b,C.x,C.x.add C.y,C.z⟩
private def rightSide (C : Cone) (small : Bool) : Cone :=
  if small then ⟨C.b.add C.x,C.x,C.y,C.z⟩ else ⟨C.b.add C.y,C.x.add C.y,C.y,C.z⟩

private lemma apply_at {l : Dig} {C : Cone} (h : Works l C) (m : Vec) {u : Vec}
    (hu : legal l u) (he : C.pt m = u) : Hit (num l u) := by
  rw [← he] at hu ⊢
  exact h _ hu

private lemma split_ok {l : Dig} {C : Cone} {s : Bool}
    (hl : Works l (leftSide C s)) (hr : Works l (rightSide C s)) : Works l C := by
  rintro ⟨x,y,z⟩ hn
  cases s
  · rcases le_or_gt y x with h|h
    · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
      apply apply_at hl ⟨u,y,z⟩ hn
      simp only [leftSide,Bool.false_eq_true, if_false,Cone.pt,Vec.add,Vec.mul,Vec.mk.injEq];constructor
      · ring
      · constructor <;> ring
    · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
      apply apply_at hr ⟨x,u,z⟩ hn
      simp only [rightSide,Bool.false_eq_true,if_false,Nat.succ_eq_add_one,Cone.pt,Vec.add,Vec.mul,Vec.mk.injEq];constructor
      · ring
      · constructor <;> ring
  · cases x with
    | zero =>
      apply apply_at hl ⟨0,y,z⟩ hn
      simp [leftSide,zero,Cone.pt,Vec.add,Vec.mul]
    | succ x =>
      apply apply_at hr ⟨x,y,z⟩ hn
      simp only [rightSide,if_true,Cone.pt,Vec.add,Vec.mul,Vec.mk.injEq];constructor
      · ring
      · constructor <;> ring

/- Prefix code. The low four bits distinguish empty cones, witnesses and
   subdivisions. Witnesses carry the exponent k, cut depth, decimal place
   and the three slopes. A subdivision stores the bit length of its left
   subtree, a choice of axes, and the two subtrees. -/
private def verify (l : Dig) : Cone → ℕ → ℕ → Bool
  | _, 0, _ => false
  | C,n+1,w =>
    let o := w &&& 15
    if o == 0 then reject l C
    else if o == 1 then test l C ((w >>> 4) &&& 15) ((w >>> 8) &&& 7) ((w >>> 11) &&& 127)
      ⟨(w >>> 18) &&& 31,(w >>> 23) &&& 31,(w >>> 28) &&& 31⟩
    else
      let D := turn C o
      let s := decide (o < 5)
      verify l (leftSide D s) n (w >>> 20) &&
      verify l (rightSide D s) n (w >>> (20+((w >>> 4) &&& 65535)))

private lemma verify_ok {l : Dig} {C : Cone} {n w : ℕ} (h : verify l C n w) : Works l C := by
  induction n generalizing C w with
  | zero => simp [verify] at h
  | succ n ih =>
    simp only [verify] at h
    split at h
    · exact reject_ok _ _ h
    split at h
    · exact fun m _ => test_ok _ _ _ _ _ _ h m
    obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp h
    exact turn_ok _ (split_ok (ih a) (ih b))

/- The first nine cones cover g+r ≤ 2p+2. In order, these treat
   g+r ≤ p, both gaps ≤ p, either gap ≥ p, the two boundary levels
   2p+1 and 2p+2, and their common central point. The exceptional
   shapes of the hypothesis supply two additional one-variable lists. -/
private def shape0 : Cone := ⟨⟨2,1,1⟩,⟨1,1,0⟩,⟨1,0,1⟩,⟨1,0,0⟩⟩
private def shape1 : Cone := ⟨⟨2,1,1⟩,⟨1,0,1⟩,⟨1,1,0⟩,⟨1,1,1⟩⟩
private def shape2 : Cone := ⟨⟨1,1,1⟩,⟨1,1,1⟩,⟨1,0,2⟩,⟨1,0,1⟩⟩
private def shape3 : Cone := ⟨⟨1,1,1⟩,⟨1,2,0⟩,⟨1,1,1⟩,⟨1,1,0⟩⟩
private def shape4 : Cone := ⟨⟨1,1,2⟩,⟨1,1,1⟩,⟨1,0,2⟩,⟨0,0,0⟩⟩
private def shape5 : Cone := ⟨⟨1,2,1⟩,⟨1,1,1⟩,⟨1,2,0⟩,⟨0,0,0⟩⟩
private def shape6 : Cone := ⟨⟨1,1,3⟩,⟨1,1,1⟩,⟨1,0,2⟩,⟨0,0,0⟩⟩
private def shape7 : Cone := ⟨⟨1,3,1⟩,⟨1,1,1⟩,⟨1,2,0⟩,⟨0,0,0⟩⟩
private def shape8 : Cone := ⟨⟨1,2,2⟩,⟨1,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩
private def shape9 : Cone := ⟨⟨5,5,8⟩,⟨1,1,2⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩
private def shape10 : Cone := ⟨⟨5,5,9⟩,⟨1,1,2⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩
private def shape11 : Cone := ⟨⟨5,5,10⟩,⟨1,1,2⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩
private def shape12 : Cone := ⟨⟨5,5,11⟩,⟨1,1,2⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩
private def shape13 : Cone := ⟨⟨5,5,12⟩,⟨1,1,2⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩
private def shape14 : Cone := ⟨⟨5,5,13⟩,⟨1,1,2⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩
private def shape15 : Cone := ⟨⟨5,11,2⟩,⟨1,2,1⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩
private def shape16 : Cone := ⟨⟨5,11,3⟩,⟨1,2,1⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩
private def shape17 : Cone := ⟨⟨5,11,4⟩,⟨1,2,1⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩
private def shape18 : Cone := ⟨⟨5,11,5⟩,⟨1,2,1⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩
private def shape19 : Cone := ⟨⟨5,11,6⟩,⟨1,2,1⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩
private def shape20 : Cone := ⟨⟨5,11,7⟩,⟨1,2,1⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩
private def shape21 : Cone := ⟨⟨5,5,8⟩,⟨1,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩
private def shape22 : Cone := ⟨⟨5,11,2⟩,⟨1,2,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩

private def mainShapes := [shape0,shape1,shape2,shape3,shape4,shape5,shape6,shape7,shape8]
private def fourShapes := [shape9,shape10,shape11,shape12,shape13,shape14,shape21]
private def twoShapes := [shape15,shape16,shape17,shape18,shape19,shape20,shape22]

private def casesFor (l : Dig) := mainShapes ++
  (if l.b == 2 && l.a == 4 then fourShapes else if l.b == 2 && l.a == 2 then twoShapes else [])

private def allCases (l : Dig) : List Cone → ℕ → Bool
  | [],_ => true
  | C::Cs,w => verify l C 13 (w >>> 11) && allCases l Cs (w >>> (11+(w &&& 2047)))

private lemma allCases_ok (l : Dig) (cs : List Cone) (w : ℕ) (h : allCases l cs w) :
    ∀ C ∈ cs, Works l C := by
  induction cs generalizing w with
  | nil => simp
  | cons C cs ih =>
    simp only [allCases,Bool.and_eq_true] at h
    intro D hd
    rcases List.mem_cons.mp hd with rfl|hD
    · exact verify_ok h.1
    · exact ih _ h.2 D hD

private def Row (b a : ℕ) : Prop := ∀ d, 0 < d → d < 10 →
  ∀ C ∈ casesFor ⟨b,a,d⟩, Works ⟨b,a,d⟩ C

private def readRows (b a : ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | d+1,w => let l := Dig.mk b a (d+1)
             allCases l (casesFor l) (w >>> 16) && readRows b a d (w >>> (16+(w &&& 65535)))

private lemma rows_ok (b a w : ℕ) (h : readRows b a 9 w) : Row b a := by
  have aux (n v : ℕ) (hv : readRows b a n v) (d : ℕ) (hd : 0 < d) (hl : d ≤ n) :
      ∀ C ∈ casesFor ⟨b,a,d⟩, Works ⟨b,a,d⟩ C := by
    induction n generalizing v with
    | zero => omega
    | succ n ih =>
      simp only [readRows,Bool.and_eq_true] at hv
      by_cases he : d=n+1
      · subst d;exact allCases_ok _ _ _ hv.1
      · exact ih _ hv.2 (by omega)
  exact fun d hd hl => aux _ _ h d hd (by omega)

set_option maxHeartbeats 2200000 in
private lemma row82 : Row 8 2 := rows_ok _ _ 0x40008004007441002120720010000414882000086007241440000001100070c00d082600802109046000866200424000842410000420000440051300bb21a60020002a7100213003940a20210033610021207205440010002000a012cc4008481c80040000a3598800021801c9051000000044001c300342098040148b31000425b8800022001c900031114400011000e4c02ec869808400a984008501c808401098400850420054c2004281b80afc002000402523d98821000804a4633104200000008800386006841300a03906620014733100004400393006e210c021002a610021407202100426100214108015308010a06e022a0008001000a013882004240e40020000a3510400010c00e482880180014cc40084c00e482881c0a2f104001054620000880072600dc421800400066c200426007281440420066c2004240e40968002000400080111080109039000800100222100212072021001b6100212072060209c4100041548800022001c9803710860108011188010a0390108021208010a0840088c40085037012380040008001002221002120720010000106442000086007241440000001100070c00d082600802109046000866200424000833b10000440039300a32176021002a510021407202100426100214108015288010a06e02a700080010031852220840020063084441088630644410886306444108c42084441084420844410809a80040008005009c41002120720010000391662000086007241440000001100070c00d0826014071ecc40020b6620000880072600dc4218004000546200426007281440021084c201002a3100214005620dc05140010002012922cc41080040252399882132522d9882132522d98821498c3998821198c39988210135 (by decide +kernel)
set_option maxHeartbeats 2200000 in
private lemma row23 : Row 2 3 := rows_ok _ _ 0x1888a20000840e40939466200187331000043003920dc0424fc410080151880109804006d840084c45812722cc400186662000086007241b80849d88201002a310021300800db08010988b31d25d9888400aa440084d20315662300033410021400041520800022001c98051990d088214c880e424cc4030066620042800ac620082a3100041538800022001c98037110d088414c880431690402007462004260100226100214008b4180210c5a4110801d18801098440089840084c4582f980040c88410806314e4403006662004240600a441002121160298a3310080151880109804006d840084c4580e62ccc40300666200426001464410000430039314602989b310080151880109804006d840084c4594e628cc4640086620042620082a9110000dd880109802b10c0084414c888400a8c40084c40085322400043310021400062da080002100002200289805d9925088414c888400a984008502b08431a9044200946200428208029c100213108015308010a0c005c300123d988210252619880061ccc400010c00e483701291ecc41081292acc400186662000086007241b80948c6620846318d72231804b310021401986d98812528cc40c0156620042400ad001803b310021400c023012499880020a88400011000e4c01b88d6192924cc40930f6620024933100004300394006e31466324ab31108015308010a056084418c888400e8c400850420054c20042822c13480020b6620000840e40318896204808331002120ac052d44410080151880109804006d840084c45806314f84030089420042604806b3100212116052d2c410080151880109804006d840084c458c8316d04c90136620042620082a91000c4198800022001c9803710d83a968a2088400a8c40084c0231046202009b310021204969a2080c014d8400848015a0020045820042400145b3100004300394014233581108299100ca2d208046208c40401388200426001872310000430039200a35008011588010a0086a142108c4118884016b04008484518b482201872311000251080109802b10045c044008ac40084c9503c180082d1040001081c806314e4403006662004240600b44100212116008829910080151880109804006d840084c4580630eec40c012882004241580110532201002a310021300800db08010988b49987998a08a28cc58f4986620043200ace018c5b4100c01da08010a002b1084006d84008489504220a6444200546200426008829910080154080109804006d8400850022cc7a8863169044200646200428210022c100212116210c6a41108025188010a08200a6440084c420044620042830017f4003936620000840e4031888c20600ac41002120ac008829910080151880109804006d840084c45806314d040400a6620042606008c4100212116008829910080151880109804006d840084c45908318cc48018b6823000334100213005641004154880020a90400011000e4c01b888684220a64442005462004260118823101004e208010900620c6440600a6c20042400ad0010022c10021200041548800021801ca00a119ac088414c888400a944008502b08431a90442009462004282080296100213108015288010a0c006620006148882100c6148882100c6148882100c6108882100c6108882110c60c8882110c60c888211884108882108841088821018c0006151082102505d98812020cc4008482b00ef46cc4020054620042407a0ab31001e7198800021801c9003728d80250519881201acc4008482b00461c8c4020074620042407a0d331000c3598800021801c900374004006d840084c86990934cc442005522004266480533100213116541cc331008214c880400aa44008500158c40105462000c5b41000042000044005130086224a310c5a4100862d2080400e904008500158c0210532203006b3100214005621ea210449911080212080109080316904400074820042600ac833006b31002131ea0d5e00248b3104204a4d33103005e208010905601d0399882102525d98818027104008482b01291ccc41099293acc50c01b882004266024a33140003e2080109802b10c02a0e4598812622cc4001876620000860072800dc628cc649766221002aa1002140ac21042931108015508010a0560381 (by decide +kernel)
set_option maxHeartbeats 2200000 in
private lemma row56 : Row 5 6 := rows_ok _ _ 0x2000400841518804006d040084c2b000400841518804006d040084c2b00080006d840084c00e482888420a8c40208458200000860038800a26218042005462004280e4421054620840930002000401d03598821000801082a3100800da0801098560010000d1080109801c985101004151880020cf8400011000e4c01b8843000002109c400010c00e500144c3480802109c4400084420042600ac41b80a50002000402523d98821000801082a3100800da080109856000000044001c300342098020082a31000a3998800022001c98037108600000a4598800021801ca002898690884194881000211040084c00e4c3701478004000801082a3100800da080109856000801082a3100800da080109856000000044001c300343098020082a3100021160800022001c9803710860108015288010a03910841d1888400a944008502b013e0004000801082a3100800da080109856000801082a3100800da080109856010800da0801090391084151880420a984020036820042800ac622c420845820842110458208408840020004010a2110821000802143a210420020001b6100213003920a221082a3101000125080109801c986e0108015208010a03910841d1888400a904008502b00ff80040008018c29110420010031842220844318322208443183222084621042220842210422208404d4002000400841518804006d040084c2b000400841518804006d040084c2b010c00e8840084c1c808020a8c4001054820000880072600dc421842085382002004a2100214003920dc11082a9104204d20010002012922cc410800402523998821000000044001c300343098020082a31000c4598800022001c9803710860108015408010a0390884154082101dd (by decide +kernel)
set_option maxHeartbeats 2200000 in
private lemma row66 : Row 6 6 := rows_ok _ _ 0x8001002085382010022210021200800db08010988b0008010429c10080111080109004006d840084c45800000022000e1801a104c088214e080410a704020044420042800ac4010429c100801110801090000021800e20043192500008015188010a001c98510080214e08c0014cc40084c015883701da8004000803a06b3104200100839266201001b61002130ac0000000880038600684130a839066204149b3100801110801090000021800e2004318bb0108015288010a039088214e0808000c8840084c00e4c37014a0004000804a47b3104200100949566201001b61002130ac0000000880038600684130c94926620498ab3100801110801090000021800e2004318bb0108015288010a039000841d3880400a8c4008500158837014a00040008010429c10080111080109004006d840084c458004008214e080400888400848020036c20042622c0000001100070c00d082604410a70402085382010022210021400562008214e080400888400848000010c007100218c92800410a704020045220042800ac81b82208538211002261002130ac0774001000200410a704020044420042401001b6100213116001002085382010022210021200800db08010988b010800db080109039088214e080410a704020044420042800ac4010429c10080111080109004006d8400850022cc9508410a70442004442004241584108538221002a61002140ac07280010002008510884108004010a1d10821000000044001c30034209832905221014625108000021800e2002898860108015308010a03910821ce088400c88400848420054c20042822c091c002000400c614888210008018c2111042218c1911042218c19110423108211104211082111042026a001000200410a704020044420042401001b6100213116001002085382010022210021200800db08010988b021801d1080109839088214e080410a704020044420042800ac4010429c100801110801090000021800e200431925001000151080109801ca051088214e08880128840084c2b01c50004000804a48b3104200100948e6620840000001100070c00d0826192928cc40931166200000860038800a26218004000548200426007281444110726220802971002130008015208010a001ca0a30277 (by decide +kernel)
set_option maxHeartbeats 2200000 in
private lemma row21 : Row 2 1 := rows_ok _ _ 0x1443310420188337101c02d9880109056008214b88080131040084c00010837006314d040701188200426001c83310000430039214601042971008015708010980002106e18c635c890a01ecc400850630077420042820082ae100082620800022001c98037110d088214b880410a5c4040086620042800ac600008428c411052e200882971000044003930dc108829710000420720960000c43310000420720188337100061da0800021801c906e008214b88080131040084c000108370043109c40400988200426000c3b310000430039214601042971008015708010980002106e18cc4dc88c601ad04008486618d7224028c331180029a080109802b10045d0c600ed8400850401055c200082a3100004400393006e235811042971008214b880c018cc4008500158c0001085188220a5c4011052e2000088007261b8211052e20000840e415fc0040d6620840940e6620840948f6620840941366200104b31000043003920dc04a4633104264248b313010419880030ed0400011000e4c01b885194e820cc40001081c88220a5c405413662000088007261b8211052e20000840e40b6000206442084031066e2000c3b41000043003920dc01042971008015708010980002106e01103620810c231040461588201803b910021300565008b5000619b8800021801c910d008214b880e020cc40084c00010837186320e44c300d682004286198cb9130c04da08010a208023304008508518a4e2401462716000559880109802b10045c80953200c45104600088e20042600ac620082ae110000dd880109802b1268088214b880410a5c40500b6620042800ac600008428c411052e200882971000044003930dc108829710000420720d1a0020733104204a1033100c01da08010980600acc40084c4580e82acc40001081c812828cc40c01188200424158074136620000840e46318d722318053410021418c01dd88010a180822cc4004158820000880072600dc4434a74116620000840e4411052e202a0a331000044003930dc10882971000042072078800105b31000042072018833710180291080109056014c3d9880002103900c635a080c0291040084c0901566200424030042210021218003149b31008015708010980002106e190855988c601cd840084cc901b6620042621002ae10021321801910801098f5088214b880410a5c4040086620042800ac600008428c411052e200882971000044003930dc108829710000420720930000c2911042018c2911042018c2911042018c2111042018c2111042218c1911042218c19110423108211104211082111042031800187b3100004207201884b710100299880109800728cc400010c00e4c5180230a5c4021892e202006c410021301802110801090045a8000210d80086213880600ef840084c002096620000860072428c011862e2000084010c3971010025988010980c00888400848022d46c0843149c4850106620042632004331002131004157080030ed0400011000e4c01b888684410a5c4020852e202004c7100214005630000421462088297100862120800022001c986e084414b880002103905e9001245988210252459882102524598821025239988210252399882132522d9882132522d98821498c3998821198c3998821018c (by decide +kernel)
set_option maxHeartbeats 2200000 in
private lemma row22 : Row 2 2 := rows_ok _ _ 0xc8a2082100085e70821000c862082100085598821000e9220821000e8e20821000e8a208210004151880002103900c62db081202ecc40084c030056620042622c051115c20300834100213018639b08010a80c0311040084800010c020036c2004264340318a68201002a310021302402d988010908b014445708180431040084c0618d6820042a010042d10021200004301c025988010990d18c639e08c6016f84008484200546200424010c4271010025988010980020a98400010c00e50028c8a1084528b84401115c24000e4410021300562288c693894402898400848a200e5220042861989b9100cc4de080a027104008500158c022d804a94420085a200424000086010c423100004300041530800021801ca00431ab030c665c898602cd0400850630106c200424220c7271014445708180431040085001590c019672260009b4100214180035b080109804590095388400eb04008500218e4e2018083410021301c059988010900a01acc40084c0001100360d750841125c4420095c20042833008b310021300004214618fe00190c4104200259c410420014dc410420010ac410420029b441042002154410420010dcd10000862080109056000c299882100c629c880600ed84008480030f8820000860072428c022915c2030c9b910180459880109002b400a0291040084c080208820042400008601001b61002132840210dcd101809220801098080253440084c0300c8e20042601803b310021300041518800021801c9942008a457080652eb84040167220042603008b8100212008b800c0359880109804010b440084800010c020036c2004265dc6318e78231805be100212108015188010900420e98402005462004260180245100214008b225451089ae17940b62080109940222b84c00106c20042600ac82294dae12b00d220801090ce02cd0400850c6010682004269318cb9162006a388010a192c3af046c31c722404174712000762080109802b2180c40f058002c8820042600ac401eaa6024d3c16000922080109802b13b0045104008480725808cd80c1d4420085a20042400008601148ae101864dc880c020d0400848015a00300c68200426010042910021200004300c012288010a00a11d7e18cc71c88c602ee4400848c33197225288bae1318059c880109002b31100371c400848030204200c5020042421004a310021210801d308010a006228b84040188820042402009b3100213008029408010900400e8c4008480001100434d7508472ab84482a15c22400eae10021443009e388010a09002ad840084803018651135c202a14ca100c059b08010980c02adc400850022d0030144200c5a200428208039810021310801d308010a000021280129d000c9198821000c8598821001909988210018fd98821000a69988210010a5988210010a19882100123d988210252619881201ccc4008482b01291ecc41080e62ccc40600d6620042600082a310000430039314604a4633104264a4933130124598880006ec40084c0158c45992924cc4c0492662000086007261b8c649b66221003a910021401925598800022001c98a31998919888c322904008544200c5a200428210042c10021210801d488010a00002110d059c000c9220821000e9a208210010b198821000a6d988210018fe208210008522082100191e20800049104008482b00020a8c40001081c8063112c40901066200424158084a98820400fc410021300801530801098000210a300c629f080400a8c40084c0900d6620042422c0942f88202008c9100213020076208010980c01ccc40084c0001086c0c6326e44630117220042831807b710021210801d188010908400a9840084cc900a662004264a8c88b5882f34624416140a2208010a25f18f1050d02e8820042863008b6100212008b600f5821806198801099d40411040084c0418c66201803b71002140056300004242c3198cb9130cc65c8b5e67b104c60167220042400acc01174210072910021210803160801090c801ecc4008500318d6c203009b310021400563008625b8800022001c9a16108a457088652eb84430126e2004263480c33100212008b510802968801098cc026cc40084c000108a1057c800326f841080085ecc41080042ccc41080085910410800852cc41080084ecc410800426f841080020a8c40001081c806616dc40618a72205006b31002120056503005a20801090c0030ca59880c020d040084c0c3236620300733100212005650080216880109000021804006d840084ca100630eec40c01288200424158051115c20300833100213030c6d988010a804010b440084800010c020036c2004264346319372231807b910021418c03db88010908400e8c40084d0c01a8820042621001b610021225421148ae1230c7d988010c10c030cc40084c420085a20042400008604988c4100800db08010a002b194210863d70884016ac40084842008462004283180536100213008625b8800022001c990d10822cf08840149c40084842008462004284400d441002130000421b0130c0010c3310420014eb310420014e3310420029b3310420018fb310420014cb310420014c33104200082a31000042072049cab3103005220801090560296a220800021804006d840084c3700e936cc4020054620042606008c4100212116052d2c4100004300800db08010986e31d2619888400a9840084d0061888200082a4100004400393006e31b075a9144102ce7e2080400a984008500158c00010851a0eb5f1044200a5420042421003a5100214008625b8800022001c98d810822ce0884016b840084d0401d8820042621003a51002140000421b00d70000c91110420010b9110420010b1110420010a9110420010a1110420010991104200109111042000c2911042018c2911042018c2911042018c2111042018c2111042218c1911042218c1911042310821110421108211104205800019144104200190b31042001d34410420010b4d1042001d24410420014d441042001d144104200082a31000042072018c5391030082208010900c0148840084845810951104050156620042400008601001b6100213146018c5ba1008015188010980c010884008484581094d104070196620042400008601001b6100213146318c9b9118c045c88010a14c03710400848420074620042421002a6100213218019108010992a3222b22099f1831048a01f8820042863008341002137c75122099232ef052f01e6620042400ace820094610021300c06015f529c05d98801098067212c4033137220280a4410021301802db0801090045c00400a9840085003d4c00010975104326a45250238820042441006ae10021400c641b080802088400850015884418f5223300937100212110025708010a10c0148840084803020021896e2000088007268588208b3224100524100212208025708010a18622adc48200d5c20042822008221002131180291080109006028000211770bcd0006499882100085d9882100191198821001905988210008519882100084d9882100084998821001245988210252459882102524598821025239988210252399882132522d9882132522d98821498c3998821198c399882102c0 (by decide +kernel)
set_option maxHeartbeats 2200000 in
private lemma row24 : Row 2 4 := rows_ok _ _ 0x42f88208400539882084002168820840042a66208400320882084002996620840052f882084001886620000840e4031888c204807331002120ac01148a9100043948800021801c9006628d84040128820042604007b3100212008b500042148800021801c900002117200c629a08080151040084c0900b6620042422c0310e52202008c41002120140422080109800210a4400010c00e48000108780c62169c46018c6e260009c410021300564100625b8800316f8400011000e4c01b88c049166220001bb100213005632ee21885a9121804998801098000218083291c406016662004260300d44100212000043000c3620800021801ca0078197218c44548884014a440084c8019366250009b31002130056400c43948804010a440084c020085220042801164010c52710080213880109000022003719e110c42d488ca01ccc40084c00010837052580053acc410800644cc410800642cc410800640cc41080042b3841080063ecc41080063acc410800416cc40001081c806616f840618a72205006b31002120056501802510801090c0008a454880021ca4400010c00e480971a88202b9244101405d9880109800e3f10400010c00e48028d40361400420882000086007240000846fc041937220280ac410021300c02da08010900600ed040084c06007442004243d40310e52201806b310021201003a2080109800210a4400010c00e48000108780c6421284420085820042643005a210021320083a2898001acc4008500020944200008800726014645084310e52232809b31002120106419880c026cc4008500158c40108522000c633100004400393006e20000422b431885a9100842148808016884008500158c0218b52201003a3100212000044006e321a21885a9111002d108010980002106e0a4b000c91988210010b998821001909988210018fd98821000c7d98821000c7d9882100109198821000615108210252a99881804f1040084c0300866200426000c3be1000043003921b004a47b310420298cb3100c02da08010980600ee440084c0400644200426300094956620000840e485317662210042c10021201083a28808013104008500158c401866a200082a2100004400393006e328464a4db3100c42118808013104008500158c00010851986422d04820095220042832885a912180291080109002b400431090400011000e4c86884516a444328e5221100325100213005650000421460e7e00259c410420021744104200321c410420014d33104200299c410420010a3310420010ac7104200188b31000042072018c44b1030056208010905600c43948804010a4400848070196620042600084291000043003920000421e0018c53e1010026208010980800c8840084c45806216a44020065220042401803b3100213000042146319084a11080216080109a180331040084c0420e8a20400ac410021300062250800021801ca0051914210c42d4890c024cc40084c00010c0310c742028073310021300004300062250800021801ca005d993d18ca4548804214a440300c6820042800ac432885a912180291080109002b400431090400011000e4ca1084516a444328e5224400cc410021300565000042146115000192b3104200217b31042002163310420014dc410420010ac610420010a33104200212b3104200188441000042072018c5391000846708000210000218028901201ecc4008485d80cc22cc4032915220100429100212018041988010982402310400848030147a8084251c40300a66200426018042210021200082a20800021801c98d8008a3948804010a4400848066216620380c3310021301802110801090045a80002110d19064dc890c030cc40084c4200852200424210033c10021220083a288c000ecc4008500010546200008800726014645dc4510b52223005221002132198959899204d10400848031096e201803b31002140056300c0500004228431887291108021488010988400eac40085062005442004263004310b52233009331002130000420dc12980010c3310420014eb310420014e3310420010ab3104200214c410420010a3310420014c3310420020b44100004207202107b3100c025108010900031118400010c00e4c51814a4d1040a01d882004240000841b80318a6820280633100213030046208010908b01546d9881404910400848044166620300a3310021301802110801090045a80002110d19083198808316cc4030064420042800ac802106b3100c01d108010900600914400850022d09510aa32cc4682146624500a331002120056810c025b88010980002200aa2acc4082116620300522100212005660000441800122880109806c21c418c43948884010a440084c420074a20042831002a210021318031086a91410076208010988400e944008500001085184650003244441080042e4441080042c4441080042a4441080042844410800426444108004244441080030a4441080630a4441080630a44410806308444108063084441088630644410886306444108c420844410844208444108160000860cc410800a74cc410800a70cc410800a6ccc410800852cc410800a64cc410800a60cc41080030a8841080631ee440400f6620042401804b310021302403998801090c001de919880002101e82ccc4060054420042400aca28c0318b7420180433100213018025108010908b01d0519880002103932506998992022cc400848860074420042622ca741a66253808b31002120000420dc31885a910084214880400c8c4008500158c02188442000088007263604310b52222006a21002130000420dc0c3c000c93310420010bb310420010b3310420014d33104200214b3104200109b310420010933104200248b3104204a0bb3103005e20801090560252459882102505198818027104008482b01291ccc410992846cc50c02488200426010c5a31008021208010980600e88400850022c80218a4620400fc410021300c0191080109000928cc400010c00e5003608f0992928cc40001081c98a834cc442007582004280324bb31000044003931463318d33122006e208010980002106e05d1 (by decide +kernel)
set_option maxHeartbeats 2200000 in
private lemma row25 : Row 2 5 := rows_ok _ _ 0x81bb104203287b31040e5598814012cc400848015944580410e784020064e200426000086010012310021314603289b31040e6d9881401acc400848015a00200376200426300011873c203105b310021500004300800918801098a318c62de088400aac400848420024620042422c220873c24380a3310021300004300c831988000218040048c40085001b8c780841127848400f66200426200439e120002d9880109802b200410e7840400b6820042600008800dc6508220873c211003251002130000420dc0c80001c6331042018c5be1008019d88010980600acc4008484580410e784020064e200426000086010012310021314603289b31008a3970804010ac40084c0a00d662004240117001001bb1002131ea010439e100801938801098000218040048c40084c518c6316f0442005562004242100123100212116110439e101064238808016cc4008500158c00010c020873c20300944100213000043008009188010a0051995a10822cf0908026cc40084c420094620042421003a6100214008224f080e032cc40084c0200746200424000088014665dc220873c2110032b1002130000420dc0e280010322104204a50b31024059988010900c012cc4008484581291ecc41080841d1040200556200426018022210021211604a4ab31008009188010985610862d7088400eac400848420044620042621801a210021318064a49331019261988000218040048c40085001b8c51992642cc48400f6620042621003a9100214024c6d98808018cc40084c00011001b8c8684410e784220064a2004260000841b813bc001037620840318896200187b31000043003920dc010439e102408620801098000218040048c40084c51806314f84030077220042601001bb100213116010439e102407e20801098000218040048c40084c5188451cb848a3176620042a210042b10021210801558801090840048c4008487a84410e784860136620042600008601885a3102807620801098000218040048c400850028cc928841127848400f66200426200439e12000363880109802b200410e7840400c6620042600008800dc6508220873c211003261002130000420dc0d1a00081bb10420328ab31040e799881401ecc400848015a003006662004263000741c66200008601001231002130dc049cdb3100c01d988010980600acc40084c4580e834cc400010c02002462004261b8c782a6624518bb3100215108021588010908400aac40084842002462004243d4a7418662000086021c9b31000043008009188010a003718bb210c3d9888610e7848600a4420042400ad00390b33101003198801098000220037190d08461cf08ccb3acc4220064a20042600aca00008428c182c00103762084031888c204808331002120ac05293441000043008009188010986e00c61da081201acc4008482b014a4710400010c02002462004261b86420966221001231002120ac7529044100004300c42d1880400c9c40084c00010c0200246200428014663c08430f662218439e12180291080109002b400410e7840400c6620042600008800dc6434211873c2110c49e119804d9880109802b28000210a305020006148882100c6148882100c6148882100c6108882100c6108882110c60c8882110c60c888211884108882108841088821018c00040dd882100cc41c8806012e44008480330d72203008b31002130056500c01510801090f50250a62080801d2440084c00010c020024620042628c0318894201802221002120ac010439e100801938801098000218040048c40084c51884316b844200756200424210022310021310c00d10801098c008821cf080410e7840400b6620042800ac600008630084b71100011188010a0000218037192510821cf08042109c4020064620042800ac6010439e101002d98801098000220037190d08821cf088801a8840084c00010837033a800922cc410806310cc40900f6620042415809491662084031888c201001bb1002130ac04a4733104242aceb31228c5d988010a884010ac400848420055620042421001231002121ea64a4a331024c45988040048c4008500158c4598c93acc4420075820042801906331000044003931463318d331198049988010980002106e0403 (by decide +kernel)
set_option maxHeartbeats 2200000 in
private lemma row26 : Row 2 6 := rows_ok _ _ 0x414cc40001081c80831acc40300768200426000c4b310000430039314602987b31000042072020c833101805198801098060111c4008480018866200008600726360062936620480ac41002130000420dc618c6b9130c029a08010a186716cc4c618e782601c9b312000217080109802b118071ecc4c00076820042600ac401eb20254e20082a5100061dc8800022001c98037121610c42d188ca01ccc4008480310b4620280733100212008015288010a0045980002110d18c42d188043189c40300d6e20042401804b3100214008b300862938804010b040084800011001b8ca10862168c422006562004260000841b81e440040e6620840418966204807b31002120ac03a06b31042020c4331024031988010905601d02d9882119062d98992024cc40084c420036a20042422ca74116620000840e46329146203210331018061988010a002b10ca2168c46028e4620020d33100004400393006e200a3801505198800022001c998f108a2d1888651c8c4660126620042600aca00008428c11a0003116620000840e40438d66203a8833106d2859882a026cc40084801594022d400393662000086007244340948f6620840418c66203808b3100213010019108010988b0252559880002103919062d98a180311040084c401054a220001b61002130056218064a4db31024c619880400a944008500158c00010851986422d04820095220042832885a312180291080109002b40062168c40039966200008600726000088010c65684228b46221948a3119404d988010988c01488400848022d40001086c031180051ccc40001081c8063112c40900f662004241580310b46201003ae10021200c01da0801098000210a3010e519881203ccc40084807510662050c633100144d98800021801c9003728051c00800c8840084ca100451c8c4020085c20042401948a3102409620801090060111840084c022d4000108868c8326cc4c902466200426210042e10021218c0223080109084006d44008487a8845168c44328e462010439c100c025988010a002b18045c00410e704020075c20042401803b9100214008b30000422ee6220dbc1300859d0900018b040084c01588c441778201948a31018061988010a002b18045b8ca2168c48600a4420042400ad0010c5a91008021388010900002200371a16108a2d1888651c8c4660126620042600aca00008428c24240020b6620000840e40320d6620180433100213024041988010908b00c42d1880400eb8400848030076820042600008428c0318776204806b31002120ac01147231008021708010900cc36cc4030076820042600aca0000843606320866220082a513000299880109802b108b108a2d1888651c8c4430097620042600ad001884231008015288010a002b180002110d210c4de08ca21c8c48600e6820042400ad0010c6ae10080255880109004010b0400850022c80218b4e20100428100212000044006e335831087231100429188c001acc40084c015900210b462010042c1002140056200004221a0e9200144a2104202207b3101c6359881401acc400848015a00028f44200008600726360042884420840418c6620480ab3100213000a3510800021801c98a3010a1d108211908359888400ce8400848420036a20042422c6428b4420000840e48329144221003a510021400ca3510800022001c98a31884351898602acc40084c420074a20042800008428c112c0018522208403185222084031852220840318422208403184222084431832220844318322208462104222084221042220840630003116620000840e40320d662000c53910000430039303005620801090a3018a519880600ed040084c00010837006418cc4020067420042606008c410021211602ac9b310196659880e022cc40084c01594000108518c6416cc4420054a20042643003a210021311621145a3110ca391880410e704020075c20042800ac6011700218c3310080214880109808012cc400850022cc000108bb8c62168c40218d52201806b3100212008019188010a0045980431090400011000e4c868862168c488019882004260000841b81960004916620840939566204807331002120ac04a48b3104204a4bb3100125198800021801c906e0252399882118c645e08c601ce4400850420085c200424210033a10021230125198880006ec40084c0158895192928cc40001081c98c93acc442007582004280324bb310000440039314621885a31088019308010980002106e03fe (by decide +kernel)
set_option maxHeartbeats 2200000 in
private lemma row27 : Row 2 7 := rows_ok _ _ 0x40c8882100c410888210044088882100c40c8882100440888821108608888210844088882110820c8882108440c88821018c00040c8882100c410888210044088882100c40c8882100440888821108608888210844088882110820c8882108440c88821018c00040c8882100c410888210044088882100c40c8882100440888821108608888210844088882110820c8882108440c88821018c00040c8882100c410888210044088882100c40c8882100440888821108608888210844088882110820c8882108440c88821018c00040c8882100c410888210044088882100c40c8882100440888821108608888210844088882110820c8882108440c88821018c00040c8882100c410888210044088882100c40c8882100440888821108608888210844088882110820c8882108440c88821018c00040c8882100c410888210044088882100c40c8882100440888821108608888210844088882110820c8882108440c88821018c00040c8882100c410888210044088882100c40c8882100440888821108608888210844088882110820c8882108440c88821018c00040c8882100c410888210044088882100c40c8882100440888821108608888210844088882110820c8882108440c88821018c (by decide +kernel)
set_option maxHeartbeats 2200000 in
private lemma row28 : Row 2 8 := rows_ok _ _ 0x51acc40001081c806314e440901466200424020032210021211601884b7101c049988010980002106e00c629a080600edc40084c040054420042422c031096e203007331002130000420dc218c4b71190021108010988020ab84001874420000880072600dc43602208732221804b5100213000043008625b880002180030ccc400010c00e500218c840c4318dc440087322200032310021300564008625b8800022001c98d8104228c88820125040084c40089322200042310021300564108021408010900002110d06530006151082100c635c880c028cc4008480701266200426000c5391000042000043005131e001884b7101c049988010980002106e0106323880e020cc40084c0020a8820000860072628c021896e2000086000c3a210000430039310c210c5a91108021408010908400ab840084c86006442004263002208732221804a210021300004310021cc888000c904008488000944200428000086014664946218c6e221003a6100214008625b8800022001c98a3088224c88ca028cc40084c420085020042400008428c18d800207442084093a566202808c41002120240599880109800738cc400010800010c0144c7801291ecc4108064191c40300768200426018024510021211604a4ab3100125598800021801c986e10862d48884010a040084c430064420042620082ae100041520800022001c98037110d3252499880c930cc400010c0020944200008600728010c62ec6218f6e221004a9100214008631b880400ea440085001588021896e2000088007264344108a3222080492100213108025488010a084010a04008480001086c031d800620cc40001081c80631ef440300c6620042402807b310021300082998800021801c90d802227e2080ec4acc4090218820042603004a2100212008b50000421b0049cd3310240559880109000412cc400010c00e4851804312dc400010c00391662000086007262184218b5222100428100213190021988010988020ab84001055220000880072600dc4434c9423882020c7b31008019208010a002b180002180a322cc4070146620042600008600082ae10000430039400bb32e4310c637110021cc8900016cc40084c0159002188462000088007263604108832231005a310021310021cc8900016cc40084c015900001086c03d2000616cc41080631ef040300c66200424030093310021300062198800021801c90d8008a25b881862ecc4060094420042400aca00008428c0320c8e2020053310021300c012288010908b00461cc880002100cc36cc4030077220042603002a2100212008b51b0319064710084214080600ed040085001588401055c200082ae100004400393006e221a1104399110c025a8801098000218043109c400010c001055c200008600728010c6420621896e2010c4231000044003930dc210c4b710000420720c3c000c4331000042072018c539102405d988010900061ecc400010c00e485180ab28cc4065a06620380cb310021301802510801090045a8000210d800c635a080a024cc40084c0901466200424001c8b31000043003921b002989b3100004300061db8800021801c988619084598884010a040084c640084420042620082ae100061d10800022001c98037110d218a5d988062168c4070156620042800ac6000086028c8b3101002d988010980002180020ab8400010c00e5002eccb90c4318dc4420074a200428010c4231000044003931462084419110401ca08010988400e9440085000010851839d00030a4441080630a4441080630a44410806308444108063084441088630644410886306444108c4208444108442084441080c6000414cc40001081c80e63ecc4090216620042602005c410021301802910801090c000c425b880c01ecc40084c00010837006316e840500d66200426030042210021211601884b71008015708010980002106e10862d48884010a0400848420055c20042643003221002131801104399110c025e08010900410e644020064820042402004c4100214008b300004221a210c599100c63d98808020cc4008500158843087322430052210021200568008625b8800022001c994208461cc88443126444400c4420042600aca00008428c19d4004916620840949a66200105331000043003920dc04a48b3104204a4bb3100c012288010905602523998821325275988c8010cc40084cc049466200082a7100004400393006e21b064a4a331024c4598800928cc400010c00e5001b8c51b0c946cc4c300e6c2004289618d3312180291080109002b400c92ecc400011000e4c868ccc34cc44120b26231005a310021311001d508010a0045a8000210d804ea (by decide +kernel)
set_option maxHeartbeats 2200000 in
private lemma row29 : Row 2 9 := rows_ok _ _ 0x4156620000840e403108462001ccb310000430039200c01198801090a301d0319882100c421188080131040084c001066e20000860072628c0208326201001ba1002130ac218c4b711900211080109884006e8400848458441064c40208326201001ba1002140056311621041931042108819310420762000c2a2104201884231000c5220800021801c9006008cc400848518041064c402003742004261580310b462020074410021300042118800021801c900030ed0400010c00e4c780041064c402003742004261584218c462210052710021462007e20801098c600ed840085042003742004243d4220832620104193100800dd08010a002b188b10820c9882108440c988210485000e519880002103900c42d1880801ccc40084c0300866200426018023310021218004a47b310420188423100c01d1080109800414cc400010c00e4c518041064c402003742004261584218a462210042710021310c0191080109884006e8400848600441064c40208326201001ba100214005631162104193104210881931042080600144a2104203147a2100c0119880109056010a211082100c4211881202acc40084c0030f6620000860072628c0428744208442188462018c53e100c022288010a002b1084006e8400848600441064c40208326201001ba10021400563116210419310421088193104206980020b331000042072018842310240599880109006008cc400848458041064c402003742004261580310b462020073310021300c021108010900020cdc400010c00e4c6c0041064c4020037420042615842188462018c64a100c01d108010a002b1084006e8400848600441064c40208326201001ba1002140056311621041931042108819310420870001c9b31000042072018842310300862080109006008cc400848458041064c402003742004261580941c6620600ec4100212018021108010908b01d04d9880002103910862118806420cc4020084820042601803a2100214008b210800dd0801090f508820c988041064c4030048a20042800ac622c4208326208421103262084100c0018522208403185222084031852220840318422208403184222084431832220844318322208462104222084221042220840630004176620000840e4031084620480b3310021200c011988010908b01d0399882102507598812026cc4008480900e6620042422c0208326201001ba1002130ac210c52311080213880109992028cc40084c4200374200424300220832620104193100800dd08010a002b188b10820c9882108440c9882103b60012459882102526998806008cc4008482b012922cc41080631118400497662000086007261b80948e66208442188462010c5a31018065988010980600e88400850022c842003742004243d4220832620104193100800dd08010a002b188b10820c9882108440c98821034c (by decide +kernel)
set_option maxHeartbeats 2200000 in
private lemma row41 : Row 4 1 := rows_ok _ _ 0x415188000210390084154880020aa4400010c00e483700420ce840001081c80630eec400186662000086007241b8021067420000840e44210752221002a31002121004157080020aa4400011000e4c01b886c08420ce840001081c88220a5c4011052e2000088007261b8211052e20000840e40e88002064420840210552200082a91000043003920dc010833a100004207201083a91008015188010980030ccc400010c00e485180420ce840001081c88420ea44420054620042420082ae10004214880002100002200289804310f0108419d0800021039104414b880220a5c400011000e4c3704220a5c40001081c81eb80091ecc41081282ccc400497662000086007241b80948f66208409413662000c3331000043003920dc04a4633104232106b311080151880109180924cc4002096620000880072600dc4360c94926620000840e4411052e202188331000044003930dc1088297100004207206b400082a3100004207201082a9100187a20800021801c906e008419d080002103900841d4880400a8c40084c001866620000860072428c021067420000840e44210752221002a31002121004157080020a8c400011000e4c01b886c08420ce840001081c88220a5c4011052e2000088007261b8211052e20000840e40f5c0030a662084094176620600ac41002120ac03a0ab3100004207204a0a331030046208010905601d04d9880002103910841d4888400a8c400848c04116620020ac4100004400393006e21b053a08b310000420722088297101505198800022001c986e084414b8800021039035a000415188000210390084154880c014884008482b00420ce840001081c80420ea4402005462004260300422100212116010833a100004207221084a9110801d188010908400ab840084c8600644200426300421067420000840e4411052e200882971000044003930dc10882971000042072071e000c2911042018c2911042018c2911042018c2111042018c2111042218c1911042218c19110423108211104211082111042031800082a3100004207201082a91000e5198800021801c906e008419d080002103900c629a080400a8c40084c001866620000860072428c02209522000084020833a10180111080109002b28a310841d4888400a8c400848401055c220001bb10021300562180210833a100004207220882971004414b8800022001c986e084414b88000210390429001245988210252459882102524598821025239988210252399882132522d9882132522d98821498c3998821198c3998821018c (by decide +kernel)
set_option maxHeartbeats 2200000 in
private lemma row42 : Row 4 2 := rows_ok _ _ 0x81b7104201082a9101c02d9880109056008419d080002103900841d4880600ecc40084c0900b6620042422c0210752200008601001b51002130dc21083a91108015208010908020a9440030e6620000880072600dc43604210752200008601083a91000043000c3620800021801ca004318d3108435488840168c400848420095c20042801085a91008025188010900401090400850022c80210952201003a3100212000044006e3358210842a10000420720b38001c633104201082a9100062198800021801c906e00841d48800021804006d440084c3700420ea44020054820042600104a210000430039214601083a9100004300800da88010986e1084254888400e9040084c640084420042621001b510021218021083a9100004300841d48800021804006d440085001b8c5d88421aa444200b4820042421004a510021400842d488040129040084802008482004280116401084a9100801d2080109000022003719ac1084215080002103905d100123d988210252619881201ccc4008482b01291ecc41081292acc400494662000086007241b80948c6620846420d66221002a410021230124998800628cc40001080001100144c0218878192924cc40930f6620024933100004300394006e314663250b31108021188010a00c936cc4020064620042800ac40324ab310000440039321a210842a100004207208c600081b7104201082a91024041988010905600841d48800021804006d440084c3700420ea44070116620042604806b310021211601083a9100004300800da88010986e1084254890a020cc40084cc90136620042621001b510021218021083a9100004300841d48800021804006d440085001b8c5d8c6522a44042136620300cb310021400562194431d090c01488400848015a00310c7420100329100213000044006e32ee210842a10000420720ad800248c4104201082a9103005a208010905600841d48800021804006d440084c3700420ea440200548200426060094410021211601083a9100004300800da88010986e1084254888400e90400848420054a200426860074410021318021083a91000043100419d0800021801c988618c431d0804210a440801a8820042800ac6010c4221000044003931b0210842a1000042072093000081b71042049cab3103005620801090560296a220800021804006d440084c3700e936cc403008662004260030e44100004300392146052d2c4100004300800da88010986e10841d4888400a90400848420036a20042422cea5a288200008603acfc4100004300800da88010a003718bb42ceae20884010a440084c420074e200428010c4221000044003931b0210842a10000420720960000c2911042018c2911042018c2911042018c2111042018c2111042218c1911042218c191104231082111042110821110420318000c2a2104201082a91018029108010905600841d48800021804006d440084c37006314d040300866200426030042210021211601083a9100004300800da88010986e10841d4888400a90400848420036a20042422c4210752200008601083a9100004300800da88010a003718bb18c431d0804210a44020074620042800ac6010c4221000044003931b0218863a1110031108010980002106e04cd001245988210252459882102524598821025239988210252399882132522d9882132522d98821498c3998821198c3998821018c (by decide +kernel)
set_option maxHeartbeats 2200000 in
private lemma row43 : Row 4 3 := rows_ok _ _ 0x1446208210106259880061ccc400010c00e483700a61ecc40001081c80420aa440200344200426158021067420000840e44210752221002a2100212100411188002088c400011000e4c01b886c08420ce840001081c88220a64401105322000088007261b8211053220000840e40dc80010344208404189662000c4331000043003920dc010833a100004207201082a9100800d1080109856008419d080002103910841d4888400a88400848420036a20042422c421067420000840e44110532200882991000044003930dc10882991000042072064a00247b3104204a4c33100125598800021801c906e02523d98821008415488040068840084c2b012918cc4108c841acc442005442004242008223100041118800022001c9803710d832524998800021039104414c880c92acc400011000e4c3704220a6440001081c81a10002068841080420aa4409010662004241580a59e8820000840e40210552201001a21002130ac052cdc4100004207221083a911080151080109084006d44008484588420ce840001081c88220a64401105322000088007261b8211053220000840e40c3400103442084021055220600b441002120ac010833a100004207201904b3100800d1080109856008419d080002103918c8319888400a88400848401044620008223100004400393006e21b0210833a100004207220882991004414c8800022001c986e084414c8800021039035a00040d108210084154881802b104008482b00420ce840001081c80420aa440200344200426158021067420000840e44210752221002a210021210800da88010908b108419d0800021039104414c880220a64400011000e4c3704220a6440001081c818680030a4441080630a4441080630a44410806308444108063084441088630644410886306444108c4208444108442084441080c60002068841081282ecc409010662004241580228b462000084020833a100165198800021801c9003728bb008415488040068840084c2b00420ce840001081c88420ea44420054420042421001b5100212116210833a100004207220882991004414c8800022001c986e084414c8800021039038f0012459882101081d1082102524598821010829108040068840084c2b01291ccc4108c84128844010446280007c41002130056211664a4a3310000420722088299101925d98800022001c986e084414c880002103902a8 (by decide +kernel)
set_option maxHeartbeats 2200000 in
private lemma row44 : Row 4 4 := rows_ok _ _ 0x30ed040001081c80420aa440900e6620042415802107522000086000833a10000430039310c018c53b1000625a0800021801c9012016cc4008485180420ea4400010c0010674200008600726218431896e264808b31002131806223080061ccc400011000e4c01b886c08420ea4400010c02107522000086000c446100004300394008631a6518c7b71208025708010a0ca2169c46028e4e200107b3100004400393006e200a38008625b8800022001c995a1084215080002103905df000615108210084154880c012884008482b00420ce840001081c80420ea440400a4420042603003a2100212116010833a100004207221084a91210039988010990c0168840084c601888c200104a2100004400393006e221a21083a9100004300841d4880002180030ed8400010c00e500218c698c65229c40210a48201806b41002140056219442d3890c01488400848015a0021896e200008800726508421085420000840e414c8004986620000840e40210552202003221002120ac04a47b31042018c5341014035988010980800a884008484581292acc400495662000086007261b864211662420073310021319002110801098c0311184001874420000880072600dc4434c94926620324c33100004300062230800021801ca004318bb188631b888400e94400850021896e20000880072628c421085420000840e412c0001876820000840e4021055220600ac41002120ac01083a91000043000419d0800021801c988600841d4880a018cc40084c0c0118820042422c02107522000086001873310000430039310c21083a9110042168a000331040084c01588601888c200082a4100004400393006e221a21083a9100004300841d4880002180030ecc400010c00e500218c698c4318dc44200854200428010c423100004400393146210842a10000420720a8a0010533100004207201082a9102403d98801090560198459880820ce84120118820042400aca22c0210752201803b3100213024031988010908b00841d4880002180020ce8400010c00e4c43084212a448400f88200426648093310021318062230880006ec40084c015887a88420ea4400010c02107522000086000c3b3100004300394008631a6310c4b7100862118800022001c986e108625b880002103904fd000c45988000210390084154881802b104008482b00420ce840001081c80420ea4400292882000086007260030dc4100004300392176010833a100004207221083a9110042168a000331040084c01588601888c2000c445100004400393006e221a21083a9100004300841d4880002180030ecc400010c00e500218c698c4318dc4420074c200428010c4b7100004400393146210842a100004207209b6000c2911042018c2911042018c2911042018c2111042018c2111042218c1911042218c19110423108211104211082111042031800188b3100004207201082a91024039988010905601de919880002101e82ccc4060054420042400aca28c0941d6620480a33100212018025108010908b01d0519880002103910842548884010b4400848420067420042643003a2100213180210833a100004207231885a710084212080400e8c4008500158c0541d6620280a33100212000044006e321a21885a7110c025108010980002106e04cd0012459882101081d108210252459882102505198818027104008482b01291ccc4108c8412884c049466280007c41002130056211664a4a331024c459880030ccc400010c00e5001b8c5198a834cc442007462004280324bb31000044003931463318d33122006e208010980002106e037c (by decide +kernel)
set_option maxHeartbeats 2200000 in
private lemma row45 : Row 4 5 := rows_ok _ _ 0xc4198800021039024e559880e016cc4008482b00420ce840001081c812724cc400390662000086007241b8021067420000840e4c9398662538073310021310800dd08010908b108419d0800021039108224f090801ecc40084c420075c200428010439e100801910801098000220037190d1084215080002103903dc00144a208210084154880061ecc400010c00e483700420ce840001081c80631114400391662000086007241b8021067420000840e46318a72231803b310021410800dd08010908b108419d0800021039210c3d9888610e784401893c20008422100004400393006e200a3800821cf08140351040084c00011001b8cad084210a840001081c8214800416cc40001081c80420aa4403005442004241580948f6620840318768201802221002120ac04a4ab3100004207232106b3129c0399880109884006e84008484588420ce840001081c90861ecc4430873c2430052210021200568024c6d9880400c8840084c00011001b8c86884210a840001081c81d60006231040001081c80420aa440030f662000086007241b8021067420000840e40420d88202004b3100212000e4620800021801c90a3008419d080002103918cc35c898661ae45cc9a188279b91c41302086208c0012d040084c01590022d80302403d60630076620042821001ba100212328210833a1000042072210449e11080211080109884010a8400850020873c202005b3100213000044006e321a210842a10000420720a64000c2b31042049cab3100c015988010905601d0559880002103902505198800926cc400010c00e483700e826cc40001081c992730cc40931666201803b41002140056310800db0801090c0108419d080002103910821cf088400c8840084c082996620100322100213000044006e31b0210842a1000042072078800103a2104201082a910240419880109056008419d080002103900841d488080151040084c0900d6620042422c021067420000840e46310c782318053510021432404d9880109884006e84008486008420ce840001081c884112784420084420042621003a61002140188559880400c8840084c00011001b8c86884210a840001081c820b00030a4441080630a4441080630a44410806308444108063084441088630644410886306444108c4208444108442084441080c6000a3b1040001081c80420aa440300544200424158073946620000840e40318768201802221002120ac010833a100004207221084a91214045988010908400a9c40084c8600744200426300421067420000840e4420873c20108422100801d188010a002b180410e7840400c8820042600008800dc6434220873c222006a21002130000420dc085c00248b3104202103a2104204a48b3104204a4bb31000c3d98800021801c906e0252399882119082510884006e84008482b192928cc40001081c98c93acc442007462004280324bb31000044003931463318d331088019308010980002106e02f5 (by decide +kernel)
set_option maxHeartbeats 2200000 in
private lemma row46 : Row 4 6 := rows_ok _ _ 0xc42208000210390084154880051acc400010c00e4837004210a8400010c020036c2004261b80210752202806b3100213000e3d98800021801c90a300842150800021804006d840084c3708420ea44420055820042420082a7100041540800022001c9803710d8108421508000218043108c400010c0020988200008600728010c634c8431a6e22100522100214208025708010a0ca218d846028f6c20008422100004400393006e200a3800c431b080400c8840084c00011001b8ce2084210a840001081c831880081ccc41081282ecc40900f662004241580740d6620840941466204806331002120ac03a05b3104264a0d3313240499880109980822cc40030f6620000880072600dc4360a83906620414733100104598800021801ca003718a33150699888400e94400850054146620000880072628c421085420000840e40f24004986620000840e40210552200146b31000043003920dc04a47b31042018c5341008019b88010980030ecc400010c00e485181292acc4020036c20042615864211662210042710021310c019108010988020a9c4001055620000880072600dc4434c94926620324c33100004300061998800021801ca004318bb324c85988840108840084c420074a2004280498db3100801910801098000220037190d108421508000210390532000621988000210390084154881201ecc4008482b00a628cc400010c020036c2004261b8021075220100337100213024031988010908b014c4d98800021804006d840084c3708420ea44420055820042420082a71000c3d98800022001c9803710d810842150800021804210a8400010c001054e200008600728010c634c6310f6c22100422100213108021508010a006218d84020064420042600008800dc6434421085420000840e41528005138820840210552204808331002120ac0298ab3100004300800db08010986e018e5d9880e024cc40084c0900d6620042422c0849f88200008601001b61002130dc531cb3311080156080109084006d840084845884210a8400010c0210854200008601001b6100214006e317631886361108019108010980c42acc40a01b8820042600008800dc6360421085420000840e41260002894420840628f44204807b31002120ac0214422104203146a2100125598800021801c906e010a1d1082110841d4888400ab04008488028b44200082a9100004400393006e21b0329052210146251080051688400010c00e5001b8c51906522884420074c20042801946a2100004400393146210842a100004207207c2000c2911042018c2911042018c2911042018c2111042018c2111042218c1911042218c1911042310821110421108211104203180008337100004207201082a91030056208010905600842150800021804006d840084c37006314d04030086620042603004a2100212116010842a100004300800db08010986e108425488840109c400848420054e20042643003a2100213180210833a1000042072318863610084211080400e8c4008500158c0310c6c20100322100213000044006e321a21886361110035108010980002106e04cd0012459882101081d108210252459882102525d98800928cc400010c00e483701291ccc4108c8412884c0494662000c5a21000042000044005130086217664a4a331024c4598800928cc400010c00e5001b8c5198c93acc442007462004280324bb31000044003931463318d331088019308010980002106e03c4 (by decide +kernel)
set_option maxHeartbeats 2200000 in
private lemma row47 : Row 4 7 := rows_ok _ _ 0x40c8882100c410888210044088882100c40c8882100440888821108608888210844088882110820c8882108440c88821018c00040c8882100c410888210044088882100c40c8882100440888821108608888210844088882110820c8882108440c88821018c00040c8882100c410888210044088882100c40c8882100440888821108608888210844088882110820c8882108440c88821018c00040c8882100c410888210044088882100c40c8882100440888821108608888210844088882110820c8882108440c88821018c00040c8882100c410888210044088882100c40c8882100440888821108608888210844088882110820c8882108440c88821018c00040c8882100c410888210044088882100c40c8882100440888821108608888210844088882110820c8882108440c88821018c00040c8882100c410888210044088882100c40c8882100440888821108608888210844088882110820c8882108440c88821018c00040c8882100c410888210044088882100c40c8882100440888821108608888210844088882110820c8882108440c88821018c00040c8882100c410888210044088882100c40c8882100440888821108608888210844088882110820c8882108440c88821018c (by decide +kernel)
set_option maxHeartbeats 2200000 in
private lemma row48 : Row 4 8 := rows_ok _ _ 0x1034420840210552200187b31000043003920dc010842a1008015188010980002106e008415488040068840084c2b004210a8402005462004260000841b84210752221002a21002121004151880020ab0400011000e4c01b886c084210a8400010c0210854200008600082a3100004300394008631a6210459911080291080109884014a8400850020893220100422100213008021388010a0045900410e644020064420042600008800dc66b0421085420000840e416d0001034420840210552203005221002120ac010842a1008015188010980002106e008415488040068840084c2b004210a8402005462004260000841b84210752221002a21002121004151880020a88400011000e4c01b886c084210a8400010c021896c200008600082a3100004300394008631a621044991108021108010988400e94400850020873220100322100213000044006e321a210842a100004207209fa00081a2104201082a91000e4d98800021801c906e02523d98821008415488040068840084c2b01292acc40001081c88420ea44420054420042420082a3100061d98800022001c9803710d83252499880c930cc400010c0010546200008600728010c62ec833176622100522100214208025288010a08610e644401893220008422100004400393006e200a38024c6d9880400c8840084c00011001b8ce2084210a840001081c82990002068841080420aa4400393662000086007241b80220854202a0cb3100801d188010980c01288400848022d40001086c00420aa4402003442004261580210854201002a31002130000420dc21083a91108015108010908020a8c4001054e20000880072600dc436042108542000086010c4a2100004300041518800021801ca004318d33994a598884014884008508200a54200428218439912180291080109002b400410e644020064420042600008800dc65dc421085420000840e417a4001034420840210552200146b31000043003920dc011042a1020a459880c01288400848015940001085180420aa4402003442004261580210854201002a31002130000420dc21083a91108015108010908020a8c40020d66200008400008800a26010c43c04210854221803a21002130000420dc21043991108019108010980410e644020064420042600008800dc6360421085420000840e41320001034420840210552200187b31000043003920dc011042a10150659880400e8c40084c06009442004240116a0000843600210552201001a21002130ac010842a1008015188010980002106e10841d4888400a884008484010546200082ac100004400393006e21b0210842a10000430086251080002180020a8c400010c00e500218c698841126444200844200426210042a10021400821cc880400c8840084c00011001b8c86884210a840001081c82bf80030a4441080630a4441080630a44410806308444108063084441088630644410886306444108c4208444108442084441080c60002068841080420aa4404007442004241580210854201002a31002130000420dc01082a9100800d10801098560084215080400a8c40084c00010837084212a44420074420042421002a310021321801d10801098c010842150804210a84020054620042800ac600008428c420873220108422100801d188010a002b180410e644020064420042600008800dc64342208732222006221002130000420dc09d400248b3104204a4d331000a3598800021801c906e02524598821010829108040068840084c2b01291ccc4108c841288440105462000833a100004400393006e214664a4a331024c459880020a8c400010c00e5001b8c5198c93acc442007462004280324bb31000044003931463318d331088019588010980002106e03e1 (by decide +kernel)
set_option maxHeartbeats 2200000 in
private lemma row49 : Row 4 9 := rows_ok _ _ 0x1037620840418944200082a91000043003920dc03a0a331000042072020c422100041548800021801c906e01d049988000210391086211888400aac4008484010546200082a4100004400393006e21b01104293110c01d108010980002106e1044149880220a4c400011000e4c3704220a4c40001081c81df800206ec4108083128840c01388200424158021874420000840e40418844206008c41002120ac01042931008015188010980002106e1086211888400aac4008484010546280006c4100213005621801104293110c01d108010980002106e1044149880220a4c400011000e4c3704220a4c40001081c81d6000206ec41080831288400188442000086007241b80948f66208404188442000c3a21000043003920dc04a4ab31000042072320c5a2110c019108010988020a8c4400036c20042600ac43002208526221803a21002130000420dc2088293100441498800022001c986e08441498800021039038f000a2510821018a3d1081201ecc4008482b0085108841080c51a8840900c66200424158042874420844218846221002ab1002121004151880061ecc400011000e4c01b886c0c85168840001081c88220a4c401105262000088007261b8211052620000840e40ca800185442084021055220024b331000043003920dc03a0ab31000042072010c423100c01d9880109800c3710400010c00e485180e826cc40001081c8c641088440105462000c3a2100004400393006e2146110429310082149880400a8c4008500158c0001085188220a4c401105262000088007261b8211052620000840e40fd0001037620840210552203005221002120ac03a0ab3100004207204a0e331030076208010900c010884008484580e826cc40001081c8843108c4420055620042420082a3100041520800022001c9803710d808821498940832cc4400066e20042600ac600008428c4110526200882931000044003930dc1088293100004207207f2000c2911042018c2911042018c2911042018c2111042018c2111042218c1911042218c19110423108211104211082111042031800081bb104201082a91024045988010905601d05998800021039008621188080148840084c0900e6620042422c074146620000840e46320b44221002a310021332402d988010988b0882149880410a4c4020054620042800ac600008428c4110526200882931000044003930dc10882931000042072075800248b3104204a4d33102404198801090560252459882102525d9881201acc4008482b01291ccc4108c8412884401054620018833100004400393006e214664a4a3310000420722088293100441498800022001c986e0844149880002103902f5 (by decide +kernel)

private lemma row_of_legal {l : Dig} {u : Vec} (h : legal l u) (hg : 0 < u.y)
    (hb : l.b < 10) (ha : 0 < l.a) (ht : l.a < 10) : Row l.b l.a := by
  by_cases hsmall : u.y = 1
  · have h0 := h.2.1 hsmall
    simp only [Finset.mem_insert,Finset.mem_singleton] at h0
    have hc : (l.b=8 ∧ l.a=2) ∨ (l.b=2 ∧ l.a=3) ∨ (l.b=5 ∧ l.a=6) ∨ (l.b=6 ∧ l.a=6) := by omega
    rcases hc with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂]
    · exact row82
    · exact row23
    · exact row56
    · exact row66
  · rcases h.2.2 (by omega) with h₂|h₄
    · rw [h₂]
      interval_cases l.a
      · exact row21
      · exact row22
      · exact row23
      · exact row24
      · exact row25
      · exact row26
      · exact row27
      · exact row28
      · exact row29
    · rw [h₄]
      interval_cases l.a
      · exact row41
      · exact row42
      · exact row43
      · exact row44
      · exact row45
      · exact row46
      · exact row47
      · exact row48
      · exact row49

private def present (l : Dig) (u : Vec) := ∃ C ∈ casesFor l, ∃ n, C.pt n = u

private lemma normal (l : Dig) (p g r : ℕ) (hp : 0 < p) (hg : 0 < g) (hr : 0 < r) (hs : g+r ≤ 2*p+2) :
    present l ⟨p,g,r⟩ := by
  by_cases h0 : g+r ≤ p
  · refine ⟨shape0, ?_, ⟨g-1,r-1,p-g-r⟩, ?_⟩
    · unfold casesFor
      exact List.mem_append.mpr (Or.inl (by simp [mainShapes]))
    · simp [Cone.pt,shape0,Vec.mul,Vec.add];omega
  by_cases h1 : g+r ≤ 2*p ∧ g < p ∧ r < p
  · refine ⟨shape1, ?_, ⟨p-g-1,p-r-1,g+r-p⟩, ?_⟩
    · unfold casesFor
      exact List.mem_append.mpr (Or.inl (by simp [mainShapes]))
    · simp [Cone.pt,shape1,Vec.mul,Vec.add];omega
  by_cases h2 : g+r ≤ 2*p ∧ p ≤ r
  · refine ⟨shape2, ?_, ⟨g-1,r-p,2*p-g-r⟩, ?_⟩
    · unfold casesFor
      exact List.mem_append.mpr (Or.inl (by simp [mainShapes]))
    · simp [Cone.pt,shape2,Vec.mul,Vec.add];omega
  by_cases h3 : g+r ≤ 2*p ∧ p ≤ g
  · refine ⟨shape3, ?_, ⟨g-p,r-1,2*p-g-r⟩, ?_⟩
    · unfold casesFor
      exact List.mem_append.mpr (Or.inl (by simp [mainShapes]))
    · simp [Cone.pt,shape3,Vec.mul,Vec.add];omega
  by_cases h4 : g+r = 2*p+1 ∧ g ≤ p
  · refine ⟨shape4, ?_, ⟨g-1,p-g,0⟩, ?_⟩
    · unfold casesFor
      exact List.mem_append.mpr (Or.inl (by simp [mainShapes]))
    · simp [Cone.pt,shape4,Vec.mul,Vec.add];omega
  by_cases h5 : g+r = 2*p+1 ∧ r ≤ p
  · refine ⟨shape5, ?_, ⟨r-1,p-r,0⟩, ?_⟩
    · unfold casesFor
      exact List.mem_append.mpr (Or.inl (by simp [mainShapes]))
    · simp [Cone.pt,shape5,Vec.mul,Vec.add];omega
  by_cases h6 : g+r = 2*p+2 ∧ g ≤ p
  · refine ⟨shape6, ?_, ⟨g-1,p-g,0⟩, ?_⟩
    · unfold casesFor
      exact List.mem_append.mpr (Or.inl (by simp [mainShapes]))
    · simp [Cone.pt,shape6,Vec.mul,Vec.add];omega
  by_cases h7 : g+r = 2*p+2 ∧ r ≤ p
  · refine ⟨shape7, ?_, ⟨r-1,p-r,0⟩, ?_⟩
    · unfold casesFor
      exact List.mem_append.mpr (Or.inl (by simp [mainShapes]))
    · simp [Cone.pt,shape7,Vec.mul,Vec.add];omega
  refine ⟨shape8, ?_, ⟨p-1,0,0⟩, ?_⟩
  · unfold casesFor
    exact List.mem_append.mpr (Or.inl (by simp [mainShapes]))
  · simp [Cone.pt,shape8,Vec.mul,Vec.add];omega

private lemma four_cover (l : Dig) (p g r : ℕ) (hp : 5 ≤ p) (hb : l.b = 2)
    (ha : l.a = 4) (hg : g = p) (hl : 2*p+2 < g+r) (hh : g+r < 3*p+4)
    (h : g+r ≤ 2*p+3 ∨ 3*p ≤ g+r+2) : present l ⟨p,g,r⟩ := by
  by_cases hsmall : g+r ≤ 2*p+3
  · refine ⟨shape21, ?_, ⟨p-5,0,0⟩, ?_⟩
    · unfold casesFor
      exact List.mem_append.mpr (Or.inr (by simp [hb,ha,fourShapes]))
    · simp [Cone.pt,shape21,Vec.mul,Vec.add];omega
  by_cases h0 : g+r+2 = 3*p+0
  · refine ⟨shape9, ?_, ⟨p-5,0,0⟩, ?_⟩
    · unfold casesFor
      exact List.mem_append.mpr (Or.inr (by simp [hb,ha,fourShapes]))
    · simp [Cone.pt,shape9,Vec.mul,Vec.add];omega
  by_cases h1 : g+r+2 = 3*p+1
  · refine ⟨shape10, ?_, ⟨p-5,0,0⟩, ?_⟩
    · unfold casesFor
      exact List.mem_append.mpr (Or.inr (by simp [hb,ha,fourShapes]))
    · simp [Cone.pt,shape10,Vec.mul,Vec.add];omega
  by_cases h2 : g+r+2 = 3*p+2
  · refine ⟨shape11, ?_, ⟨p-5,0,0⟩, ?_⟩
    · unfold casesFor
      exact List.mem_append.mpr (Or.inr (by simp [hb,ha,fourShapes]))
    · simp [Cone.pt,shape11,Vec.mul,Vec.add];omega
  by_cases h3 : g+r+2 = 3*p+3
  · refine ⟨shape12, ?_, ⟨p-5,0,0⟩, ?_⟩
    · unfold casesFor
      exact List.mem_append.mpr (Or.inr (by simp [hb,ha,fourShapes]))
    · simp [Cone.pt,shape12,Vec.mul,Vec.add];omega
  by_cases h4 : g+r+2 = 3*p+4
  · refine ⟨shape13, ?_, ⟨p-5,0,0⟩, ?_⟩
    · unfold casesFor
      exact List.mem_append.mpr (Or.inr (by simp [hb,ha,fourShapes]))
    · simp [Cone.pt,shape13,Vec.mul,Vec.add];omega
  refine ⟨shape14, ?_, ⟨p-5,0,0⟩, ?_⟩
  · unfold casesFor
    exact List.mem_append.mpr (Or.inr (by simp [hb,ha,fourShapes]))
  · simp [Cone.pt,shape14,Vec.mul,Vec.add];omega

private lemma two_cover (l : Dig) (p g r : ℕ) (hp : 5 ≤ p) (hb : l.b = 2)
    (ha : l.a = 2) (hg : g = 2*p+1) (hl : 2*p+2 < g+r) (hh : g+r < 3*p+4)
    (h : g+r ≤ 2*p+3 ∨ 3*p ≤ g+r+2) : present l ⟨p,g,r⟩ := by
  by_cases hsmall : g+r ≤ 2*p+3
  · refine ⟨shape22, ?_, ⟨p-5,0,0⟩, ?_⟩
    · unfold casesFor
      exact List.mem_append.mpr (Or.inr (by simp [hb,ha,twoShapes]))
    · simp [Cone.pt,shape22,Vec.mul,Vec.add];omega
  by_cases h0 : g+r+2 = 3*p+0
  · refine ⟨shape15, ?_, ⟨p-5,0,0⟩, ?_⟩
    · unfold casesFor
      exact List.mem_append.mpr (Or.inr (by simp [hb,ha,twoShapes]))
    · simp [Cone.pt,shape15,Vec.mul,Vec.add];omega
  by_cases h1 : g+r+2 = 3*p+1
  · refine ⟨shape16, ?_, ⟨p-5,0,0⟩, ?_⟩
    · unfold casesFor
      exact List.mem_append.mpr (Or.inr (by simp [hb,ha,twoShapes]))
    · simp [Cone.pt,shape16,Vec.mul,Vec.add];omega
  by_cases h2 : g+r+2 = 3*p+2
  · refine ⟨shape17, ?_, ⟨p-5,0,0⟩, ?_⟩
    · unfold casesFor
      exact List.mem_append.mpr (Or.inr (by simp [hb,ha,twoShapes]))
    · simp [Cone.pt,shape17,Vec.mul,Vec.add];omega
  by_cases h3 : g+r+2 = 3*p+3
  · refine ⟨shape18, ?_, ⟨p-5,0,0⟩, ?_⟩
    · unfold casesFor
      exact List.mem_append.mpr (Or.inr (by simp [hb,ha,twoShapes]))
    · simp [Cone.pt,shape18,Vec.mul,Vec.add];omega
  by_cases h4 : g+r+2 = 3*p+4
  · refine ⟨shape19, ?_, ⟨p-5,0,0⟩, ?_⟩
    · unfold casesFor
      exact List.mem_append.mpr (Or.inr (by simp [hb,ha,twoShapes]))
    · simp [Cone.pt,shape19,Vec.mul,Vec.add];omega
  refine ⟨shape20, ?_, ⟨p-5,0,0⟩, ?_⟩
  · unfold casesFor
    exact List.mem_append.mpr (Or.inr (by simp [hb,ha,twoShapes]))
  · simp [Cone.pt,shape20,Vec.mul,Vec.add];omega

private lemma large (b a d p g r : ℕ) (hb : b < 10) (ha : 0 < a) (ht : a < 10)
    (hd : 0 < d) (hd' : d < 10) (hg : 0 < g) (hr : 0 < r)
    (hleg : legal ⟨b,a,d⟩ ⟨p,g,r⟩) (hh : g+r < 3*p+4)
    (hs : g+r ≤ 2*p+2 ∨ b=2 ∧ ((a=4 ∧ g=p) ∨ (a=2 ∧ g=2*p+1)))
    (hx : g+r ≤ 2*p+3 ∨ 3*p ≤ g+r+2) : Hit (num ⟨b,a,d⟩ ⟨p,g,r⟩) := by
  have hp : 5 ≤ p := hleg.1
  have pres : present ⟨b,a,d⟩ ⟨p,g,r⟩ := by
    by_cases h : g+r ≤ 2*p+2
    · exact normal _ _ _ _ (by omega) hg hr h
    obtain ⟨e,u⟩ := hs.resolve_left h
    rcases u with ⟨v,w⟩|⟨v,w⟩
    · exact four_cover _ _ _ _ hp e v w (by omega) hh hx
    · exact two_cover _ _ _ _ hp e v w (by omega) hh hx
  obtain ⟨C,hC,n,he⟩ := pres
  exact apply_at (row_of_legal hleg hg hb ha ht _ hd hd' _ hC) n hleg he

/- For p < 5 a prefix which already has a 7 in some power is enough:
   adding higher digits preserves every lower digit of every power. -/
private def got (m r w : ℕ) :=
  let k := w &&& 15
  let i := (w >>> 4) &&& 63
  decide (k < 15) && decide (i < r) && (m^k / 10^i % 10 == 7)

private lemma got_ok {m r w : ℕ} (h : got m r w) (x : ℕ) (hx : x % 10^r = m % 10^r) : Hit x := by
  simp only [got,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  let k := w &&& 15
  let i := (w >>> 4) &&& 63
  refine ⟨k,Nat.le_of_lt_succ h.1.1,mem7 i _ ?_⟩
  have hmod : x^k % 10^r = m^k % 10^r := by rw [Nat.pow_mod x,Nat.pow_mod m,hx]
  have dvd : 10^i*10 ∣ (10 : ℕ)^r := by rw [← pow_succ]; exact pow_dvd_pow _ h.1.2
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mod_of_dvd _ dvd,hmod,
    Nat.mod_mod_of_dvd _ dvd,Nat.mod_mul_right_div_self]
  exact h.2

private def scan (f : ℕ → ℕ → ℕ → Bool) (shift : ℕ → ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [],_ => true
  | (x,y)::xs,w => f x y w && scan f shift xs (w >>> shift w)

private def pairs (k : ℕ) := (List.range 9).flatMap fun x =>
  (List.range (k-1)).map fun y => (x+1,y+1)

private lemma scan_ok {f : ℕ → ℕ → ℕ → Bool} {s : ℕ → ℕ} {k w x y : ℕ}
    (h : scan f s (pairs k) w) (hx : 0 < x) (hx' : x < 10) (hy : 0 < y) (hy' : y < k) :
    ∃ t, f x y t := by
  have hm : (x,y) ∈ pairs k := by
    apply List.mem_flatMap.mpr
    refine ⟨x-1,List.mem_range.mpr (by omega),List.mem_map.mpr ?_⟩
    exact ⟨y-1,List.mem_range.mpr (by omega),Prod.ext (by simp;omega) (by simp;omega)⟩
  generalize pairs k = L at h hm
  induction L generalizing w with
  | nil => simp at hm
  | cons z zs ih =>
    rcases z with ⟨a,b⟩
    simp only [scan,Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with he|he
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨_,h.1⟩
    · exact ih h.2 he

/-- Each entry reads ten bits for an exponent and digit position. A zero
exponent flags a longer prefix, or a row of nine terminal witnesses. -/
private def trie (p c : ℕ) := scan
  (fun b g u =>
    let m := c+10^p*b
    let v := u >>> 14
    got m (p+g) v ||
      scan (fun a r w =>
        let t := m+10^(p+g)*a
        got t (p+g+r) w || (List.range 9).all fun d =>
          got (t+10^(p+g+r)*(d+1)) 54 (w >>> (10*(d+1))))
        (fun w => if w &&& 15 == 0 then 100 else 10) (pairs (max 10 (4*p+4)-(p+g))) (v >>> 10))
  (fun u => 14 + (u &&& 16383)) (pairs (max 5 (2*p+2)))

private def hasTrie (p c : ℕ) := ∃ w, trie p c w = true

set_option maxHeartbeats 1600000 in
private lemma trie11 : hasTrie 1 1 := ⟨0x1300281300281300281300282400282400282400284310c4310c430e82b1084210842108330b821084210842108421088220882208822088320c8320c8320c824190641902709c2709c5415054150480b82e1084210842108360b02208822088220882200028004400a04400a04400a04400a08800a08800a08800a18c6318c340d0340985214852148330cc620c831108c519432110760002108421084210842108c2308c2308c2308c2208822088220882210c4310c4310c260986318c630d4350d46214c3124c520cc93108340004310c4310c430d42c10c4310c4310c2709c000cd03600283600284511445114452cc92104821884318c93290000d0340d0340d0340c4310c4310c43116459164591283c0cc330cc330cc331cc730ec3b0ec3b0d0340d0340d03414c5314c531107220841194822086214c530005615856158480f0000b682509425094250942514852148520e439188720c4b53503324c732d000084210842108421084731cc340d0340d0d41c83131463310630c8520006318c630d0340d02514c5314c530d4351cc720c4e41483511032110001d074094250942509466198661304c38cd4104b34107330c4324c0020c420c442108422103218c00094250942509425094001108240028240028240028330cc330cc330cc250c8320c8320c8320b42108421084210842108c2308c2308c2308c2409024090240902414c5314c531142e0b8441104411044094250cc330cc330cc330a02509425094250942500028008c00a08c00a08c00a06400a12800a148521485210c54150541504a1044110441104731cc4a1284a1284a1284a128761d8481204820c751a44a1284411044110441d0741284a1280007304210842108420e46719c67175131885134c8314c7214873000931884110c5324ca410852000310c4310c4310c4330cc330cc330cc56158561583b0ec44110441104410c92104641cc62188622cc0010c4310c4310ca434c411c86334c8418c9300046118461184618862104a320852214a318c001184611846118380003e820c54150540e83a14c720c4621cc441084324c001084210842108330a021084210842108421210350d4350d43509842108421084208c230c8320c8320c832148720c4830c854148952500010c4310c4310c340a05314c5314c360d8b3188311486218842114340004310c4310c430982600038e11800a05c00a05c00a05c00a,by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private lemma trie13 : hasTrie 1 3 := ⟨0xc00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a04400a04400a04400a04400a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a,by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private lemma trie15 : hasTrie 1 5 := ⟨0x4c00a04c00a04c00a04c00a0c800a0c800a0c8320c8320c8320c8320c8320c8320c4310c4310c4310c8320c8320c8320c8320c8320c8320c8320c8320c8320c8320c8320c8320c8320c8320c8320c8320c8320c8320002261084210842108421084110842108421084200052148311486510c5518c9300052148521484b24c63104821cc722147429000148720c4621d07310c7418c00084210842108421084741d056158491485610483190c31906219000148720c46314c741086220c00190641905714c641448214c7314cd31880038c6410472350624105235400108520c49510cc51cc7310c00198661984711c6218841294522108318c73000841c83120c6314cc4108530006318c6350c631846330c6348c631c80044c631447428c633cc741880018c521046320d1518ca318800108720c4522505320c5514c0019064190451149318c41190831cc621905200073210311d06218c52310b4000741d068165131d0511d1251ccf31c8620006325041210a5290c318852000a314c3121053188e510864000002620110028110028110028110028430028521485214852148511485214852148520004310c4310c431044110441104621886210c431e87a1b07238c612551331103208f3000f32c85120c723d0b430cd30004310c4310c431d0741b07224c6130cb31d0c31d07400093188511d0b340c9430c930004310c4310c4318c6318c7218c6118c8218c9318d34000e318c511c8b318cb318914000001108421084210842108421044210842108421080010c4310c4310c522084110c7210c9418885000310c4310c4310c4521485214852148511485214852148520004318841250432cc431c843000751d45715cc31cc5124c73188831cca3000622484134c73394a624c650004310c4310c4314c921044314c52214721880020c681a05914ca3144621c91414cd314c0020c521046218cd31cc531c8001e87a1b07229061208a328ce3294c30008234c5130cb51ccf324c62000722084128c52208432cc430006318c6316d13208511c88418ca318873000e31c841208623908314883000001c488511c4711c471c8b3104521887231073250000cc420c4930ccc4148520cc001485214852148521445214852148521480018cb310482188a418c533d400188720c46220c7420c64108000842108421084210844310c4310c4328c431044318c4319062148001d0720c473154521d46210800220591645912c7314841498f418ce424c63000331c831310332905210833000841b06c1c892184841cc82208931cc0018882144c428c721c8d42d00024c72104941486214c7318c0024c720c4521506415042150000cc330cc330cc33148420c43314833198331900010842108421084210841108421084210842000b32d4311d45224c6419484000320c8320c8320c8320c8310c8320c8320c8320000021e813002813002813002813002849002845114451144518862188561244110441104411d07415856124451144511445158561585612452148521484519465194561244511445114450001cc14c5314c5312c8324841188d414c7320c520005214852148493108210465210a41888228c000c4310c4310c431114451144511483148411148330c531c862000741d0591644b2d4921048320cf414c6235400194651945612493248411489318c641c86200042108421084210842104421084210842108001144511445114722084114c82148a514c93000651946512c4b18c6310482210c4148f524c000004f61dc771b0922906128d0324872208a300082310513cce3208621c8830007221441208631c86229052000e420c311cca531064108520005214852148492cc541048218c54150931880018c720c48314c421486325000084210842108421084741d04711c472ccf4104621ccc328cb31940024c520c45314c4218c95148000c8320c8320c8320c8320c4320c8320c8320c8001144511445114431c84120c431484318843000531c83110cd414864108630006519465174a320c5134c731c86228c830006318c4124cc3148c3410620006218c312d083108631d0740005314c5314c4b20c5310474410531489328c00108620c485188a31588514c0019465194733cc61208732907238c730007334c511c8b32906230cb4000532cc41188533d05228c530005318c311484218843218840000026201300281300281300281300286318c631645515455154511445114455154551546318c6316483154551548419465164731cc551546318c631640005c85314c5314cd32c8512887414c7414c93000551545515463288511cc63154832886300041104411044121065194593d0b21446340ca31cc9230c0014c5314c53188b2144531885318853188001cc7315455188b2144b31889418892188001d07415c5714d03144b314d0314c9314c0018c6318c5920ca214484288a234c8438c0014c5314c5344c53144a234c5338c5320c0000049c19465194d338c6140cc32888338cf30007319451288e4248b32d073000d3248412086430c64390640005515455154d328c5124c8324c721c8930005320841188532cc7320853000310c4310c4310c4831d05715c531c8512485328c5338c53000932484114cd320c621885500066198661c8b5185241c8c41c8b41c8001c8b3144a32cc9334c931cc0014892104d314862148a31480018c6318c5924863144d3154631ccb328c0014892104b41488414862148001906419113190612cc93190c3190a3000d33cc51190f3190f3190640013434c411c87320c8320ce40005314c5314d1314c5114c7414cf314c74000732084118882208551d0b3000731cce31cc711ccc31cc931ccf3000931cc6138cb31cc83218d3000831cc513cc93314c319466000e32d0412087324c642d06400000262083114451144518894104822107214c622d00024c720c4621544510c84148001d4751a05944cc41448428c933cc8420c0038d04104731d08414cd418800314620c45324c94190621cc00084210842108421084641906424ca31849219083208f328c0044c8314482190641c8d324c0038c641047218c93188a339000154720c4731cc6414c63290001084210842108421084110842108421084200052108311084310896108430005314c5314c8214c5114c7414cf31c8740007214c411d07314c55188a4000931c831390641d052210640004711c4711c4710c96104b410c8310c7310c00210a30c44314c5220c431480019866198d355461208b324cd320cd3001134d4511c90420c7330cb3000e325041188643106328c64000b31883114862188a41907400045114451144514c83104c314c73188c414c0020c730c462298621485315400000a3c04c00a04c00a04c00a04c00a,by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private lemma trie17 : hasTrie 1 7 := ⟨0x400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a,by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private lemma trie19 : hasTrie 1 9 := ⟨0x10c00a188621884c1305415054150931c85120c531d072288d400041104411044119064190562087214482208831c89224c001cc7312048120621886211c471a4691a45b14c831445245093150b314800110441104411059164591645318c51148e320d241cc52000000cd05214852148330cc340d0340d0340d0310c4310c4310c4320c8320c8320c8731cc69188831847518c6220c731cc0044d75144521ccd34d4c314800110921044228c8310c74108001cc730e0380e03810c4310c4310c3410c4310c4310c360c8320c8320c83200033418c6318c921d0613cca324923190d60008228c51148932cc6318c520004318c411086318c6318c420008318c3111033214b41cc930004310c4310c430f8621c831188521cc7310c43000210842108421084210d0340d0340d034108420c442108531d0622d80008c2308c2308c2308c65194650d8360d8431c8310c844194740cc32000360d8360d8360d82714c5314c530e038108420c432108a3190540c80018c6318c290a4290a40015403200283200284310c4310c4334c921047214c5218914390001cc73150540e4390c4310c4310c4311084210842108370c8320c8320c8321485214852114521c841188c510c67108b3000731cc44110440f08511846118461cc8210455208721486220c000cc330cc330cc3300033410842108421082c0b05214852148370dc2d084210842108421084220882208822088220d8360d8360d8360a4741d048120480b02c1d8760ac2b0ac2b0ac330cc330cc330cc26088220882208822088000a001100281100281100281100282200282200282200285415054150450d82c148521485212c2e0b8210842108421084210c8320c8320c8320902208822088220882208c2308c2308c2308c340d0340d0340d02e10842108421083a2cc420c4731483314c650d400090240902409024090000b68130028130028130028130028330028330028731cc64158380e052148521484b11082104633905214852148000c4310c4310c4313ccb2244d24cce46cc9334c0038ca2204c2410b360d4330c0034c721c4b22cc951c92330c0040d14184a224c6348c831d40014882144922105231073210001d0921044224c931cc721080020c54150540d83619866198570e03814c5314c530e4391d07411846118722084110882208622cc420005615856158472ccc41048210c84210734140000055010c4310c4310c250945214852148450e4621c83110c4310c9314c34000210842108421084211cc73114451143714c720c43310c4318c3214800094250942509425094350d4350d4350d4531c83139083148330c8c50002509425094250942511445114451145310c411cca31149311473000b33d8311d06220c331cca5000330cc330cc330cc2500044209800a09800a09800a05c00a0d000a0d000a14c5314c530f83e2105515455118390c4310c4310c43118c6318c360d83618c6318c340d03412449124491243e10842108421083710c4310c4310c3b0cc330cc330cc3300022614c5314c530d0340a0320c8320c8320c823084210842108421084551545515426098261084210842108e310c411484228c5320c9300053148310c8540ccf51cc32000731cc45114450a02821048120481203a188420c5360d45214c33148002102709c2709c2709c741d026098260982600038e11400a09c00a09c00a06400a,by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private lemma trie21 : hasTrie 2 1 := ⟨0x8c00a08c00a08c00a08c00a08c00a0e400a0e400a0e400a0e400a1104411044110441103b0c8320c8320c8320c8320c4310c4310c4310c43114c5314c5314c530d0340cc330cc330cc330cc3311c4711c4711c4711c3c0c8320c8320c8320c83218862188621884c1305314c4114c6218c72190930005314c5314c5314c340d0000cd02100282100282100282100282100286300283c00283c00283c0028421084210842108420d8320c8320c8320c8320c8310c4310c4310c4310c44210842108421084214852104431087214c621c8001084210842108421083c24c931104411044110360c8320c8320c8320c8321485214852148520cc3311c4711c4711c4711c3b00033414c00a14c00a0f800a0f800a10c4310c4310c4310c350c8320c8320c8320c8320c4310c4310c4310c43114c5314c5314c531307424841150831d0a4208720005314c5314c5314c350d45314c5314c5314c360d8320c8320c8320c8320c8330cc330cc330cc330cc5314c5314c5314c350d4000cd0590028590028822088218c6316c521485214852148511445114451144842108419c67170a5220881ec6e24862185031d0631887328c0028c741d074349431c4931ccc334ca224c00248821849348c63208b244c0014852148521485215054150541505414c5314c5314c530003341c8721c87214c531245314c5314c5314cc3288512d1342088214863000411044110441104411585615856158561c8b21446440c832d0922080019064190641905618cb21450328c542088219000294862186a1a8b22cc611cc731ccf434c94000c31c85124cf330c72208820004310c4310c4310c432108421055154552486214462188623907238c00210842106a1a85e30c52144a219053148f4314000004f610842108421084210834108421084210842108380c4310c4310c4310c43110842108421084210839108421084210842108350d0340d0340d0340d034110441104411044110351485214852148520cc3320c8320c54150540d4350002da10c00a10c00a10c00a0a400a0a400a1cc731cc732a48a228a3208812888324c82408a2000711c4711c4a31d0741d089224891ec84210841f88421084289532049324ca238ca32cc0021084210834088134d02408b33d173000741d0741d0000a00a926c7c1f0821c871208823cc723cc92000992646e1b86e18461184611849324c871a0682989a1ac6b1ac982607e1f8822087120882248d3349430006318c6318c631d8761d8761b46719c6719c67000280210842106719c72188611c87234c6234c82000731cc731cca22887148c9338c7440d1300063188612087420c62308820005114451144511448320c831d06a34c621846320c93188b228c00258961a4691a45b1a4691a4691a4721c8611c872208d32c913000a8288e3285135d4a278cd34d0002c943244b4610e330cb334c0038c82204c324c93208a22100030d431c4a354da454cb334c00208a3184631d0821cc731cc0014c5314c5314c531d0741d0741b94320c61308b435063290b3000001810952544711c4711c4725c9716058160582088214472694e3150a21c800104411044110441104a31d0741d055154d4148512cd0320852208b40004310c4310c4310c4319c6719c6719cb23cc611cc73550c334cd40006214851188621c85224873000a515856158561587214851248531c8522d0c30005615856158561588220851150a2288b314c8300094250861a469170d32cc51288c31906414c940000013d8330cc330cc330cc330cc62188621886214c440dc310c4310c4310c4310c494250360d8360d8360d862188621886211c470ec6218862188620e4390e45314c5314c5314c4c4d0d31049310c931cc531c8002589621c380e0380e03820c8320c360d8360d83600033409c00a09c00a09c00a09c00a09c00a,by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private lemma trie23 : hasTrie 2 3 := ⟨0xc00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a08400a08400a08400a08400a08400a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a,by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private lemma trie25 : hasTrie 2 5 := ⟨0xcc00a0cc00a0cc00a0cc00a20c8320c6c1b0a21c86140c9328923208d500062250512886334ce324c720008338c41148a3294e42ccc3000721c8721c8330cc330cc310c4310c4310c4310c4421084210842108420cc85214851dc6c1ccc3184a21cc7224d031cc0044cf414492254821889330c0014872104a420c6224c721cc000cc330cc330cc330cc3318c6318c6318ca218c611c8b318c7318c920009218c51208f318c951888200094248411cc52188a31c8f4000330cc330cc330cc330cc85214851d86c50cc318544254f430c9238c0014c73144a414c6214c8214c0028c821045318c82188721480000071211c00a11c00a11c00a15455154551545512c6318c6318c6311c4710441104411044110462188621886211c4715455154551545512c65194651946511c4719866198661984b12c842108411c4711c4714852148521485212c000a005615856158561584935083104521c874114a31cc0018862188621884711c8224841208c418c7414873000310c4310c4310c4310c4741d0741d06612c4b1c8921047319452554822cc0018c6318c6318c561247224841450533144530c520006318c6318c6311c47188921048314c622508414c0010842108421084210842108411084210842108420006218862188621544b148b3104b3208d31c86411c0014c5314c5314c531246314c4115852188a31c8450000016a821002821002821002821002821002845002845002845002885214851585615849188621886218845114411044110441104411c8721c8721144511494250561585615849148521485214852114561585615856158491144511445114451148320c831d056158490002802904711c4711c4711c4338c4130c52290431c843000721c8721c84511445208921048214c4530c6314c000c4310c4310c4310c431190641906419056124732484128c451c89318852000a3194651946511c4710c921047310c721489310c0014c5314c5314c5311483248411c85214c62114b50004310c4310c4310c4320852104431c84330c621d000148521485214852124721d04128c6230c45210830004210842108421084210842104421084210842108000005aa0cc00a0cc00a0cc00a0cc00a20c8320c761a8a21c8611cd13288921cce30009220c51288842488220d140006424c4128c93148531c8c3000721c8721c8330cc330cc310c4310c4310c4310c4330cc330cc330cc330cc751d4751d47328c7128c732cc733cc730014324c611ccb31c8c31cc95001132d0511cca334cb334cd3000d32484120cd31488325073000330cc330cc330cc330cc751d4751d46c20d0318472290c338cb3248003cc93144c3188c330c732080020872104851490530cb414c00108421084210842108331946519465194922d06128c8320d2334cb300082210513cc6238cf3450a4000721d0412085220883350f4000001db06600284b00284b0028721c8721c84711c4729466198661984b12c4110441104411044114852148521485212c731cc731cc6511c4720c8320c661984b12c761d8761d84711c4718c6318c6318c5512c6318c6318c6311c470002801505415054150541145424841188931505215072000721c8721c86612c4b14c921047214d451c874148000c4310c4310c4310c43120c8320c641904711c8324841190d3190a4188730009324c54150541504524c921046214893150831880014c5314c5314c5312d342484130c731c85220c620006318c6318c631504920854104541508328c521c80014852148521485211c63208411d08220873310550004210842108421084210842104421084210842108000005aa10c00a10c00a10c00a210842106719d4321061309942c8731c882000822c851288a31cc621c8b40004310c4310c4310c431044110441104411044310c4310c4310c431d0741d074248931c5133cce320c823cc0018c92184a318c7218c8218c001c8b21446351072208632500010c4310c4310c4310c6519465194651cc82184721ccb4208b41cc00188a31449228cd32cc831c80010c4310c4310c4310c862188619c6750cb31848240ce440d242080044c73144722d0d334c95188000005aa0cc330cc330cc330cc331084210842108421084210841108421084210842000310c4310c4310c4310c45214852148521485214851148521485214852000722484118c723d04339043000330cc330cc330cc330cc4310c4310c4310c43290621044324c431c8521cc000cc330cc330cc330cc33224892248328c812c88334c8324c830017334c712892328cd320ce50014330c61248932cc733cc8400093454511c8831ccc3188b3000431c8412d0821484318843000521485214852148330cc00181056002856002849002845114451144511445158561585615856124411044110441104411cc731cc7315856124842108411445114451d4751d475158561249324c4511445114451d0741d074158561248320c831d0451144500028014852148521485212cd318841208931546214cc30006218862188621584930c8210453188522cc8218c000c4310c4310c4310c4311144511445114451147424841114833d063148a500062188621886212c4b14c9210473188a320c9414c00188621886218856124722484118c452d4c41cc5200042108421084210842108421044210842108421080014c5314c5314c5311452188411908220862191350008320c831d0551544b28cb41048224c6214873390000005aa0cc00a0cc00a0cc00a0cc00a290852147a1b0722086128ca32888238c93000721cc512886224883208a3000d3148411c863350b3188a3000330cc330cc330cc330cc310c4310c4310c4310c4421084210842108420cc94250751d46c20c82184d41c8e448d262500024ca3144e41cc7324ce41880021092104d330cb314c831cc000cc330cc330cc330cc331d4751d4751a89351061249142ccb328ca40008318851208733507234ca3000c320c41254b3194631d052000330cc330cc330cc330cc85214851b06c30c921848320d241cc934900014c821446214c7314c9414c0038c721048214873188531cc00000712,by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private lemma trie27 : hasTrie 2 7 := ⟨0x400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a,by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private lemma trie29 : hasTrie 2 9 := ⟨0x6900284b00284b0028541505415054150932085124872310b3190c30004411044110441104410441104411044110482208821545515447148521485214852130721c8721c8662c86218524208731888318c0014862144822905214c622cc0010c4310c4310c4310c62188621886216c7228851188a224883148930006419064190641644e0003e810c4310c4310c4310ca32cc411884520c522ccc3000421084210842108420dc310c4310c4310c4310c4521485214852148330cc4411044110441104410c92105042cc623104214c0019064190641905518c721445420c5520c6214c001489210442294a314c441080020c8320c64190580e43910c4310c4310c4310c3821084210765ccd31c4932d08230ca240c0050c62184c31cc721889220c002ccd3144531ccb32cc6228c00188821045228c821d053194000005aa10c00a10c00a10c00a0b400a0b400a08400a08400a08400a08400a08400a10800a10800a10800a0d800a24c9315054150540d4351c8721c87211c4711c52248411886314cc3108d5000310c4310c4310c4310c4421084210842108420dca3250350d4350d4350d49324c65194651284a3d09210472350a31487424c0014c5314c5314c530d43520c8320c55154550f03c0d4350d4350d4350d43500038e10c00a10c00a10c00a0a000a0a000a0c800a0c800a0c800a0c800a09c00a0e400a0e400a0e400a0e400a0b800a09000a09000a09000a09000a09000a16800a16800a0ac00a0ac00a0ac00a,by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private lemma trie31 : hasTrie 3 1 := ⟨0xcc00a0cc00a0cc00a0cc00a0cc00a0cc00a0cc00a22000a22000a12400a12400a12400a12400a160581605816058160581605812c4210842108421084210842108421044110441104411044110441104731cc731cc731cc731cc441104410c4310c4310c4310c4310c4310ca6298a6298a622c8b1304c1304c10842108421084210842108421088220882208822088224c83204b3208d434e052cc0028cf31c4a43147340c84210001cc731848220882208822080014c83144d3209032489330c001cc731cc731cc731cc73110441100015403100283100283100283100283100283100283100288700288700284c00284c00284c00284c0028b32ccb32cc46118461184611846108421084210842108421084210841104411044110441104411044130cc330c771dc771dc7716c5b188521446218892148822480034cd325896258961304c1304c130c330cc3118461184611846118461084210842108421084210842108721c8721c8721c8721c84310c4320c8320c8320c8320c7712c4b12c0011087300287300287300284e00284e00284e0028731cc731cc731cc731cc451144510842108421084210842108421084110441104411044110441104411cc731cc731cc731cc7316c5b18c52144731cc73148a2248001cc731cc731cc731cc7311445114731cc731cc731cc731cc461184610842108421084210842108421084310c4310c4310c4310c4310c431cc731cc731cc731cc7311445114001108790028790028790028b22c8b22c8a4218861ec721c8721c8721c8721c8711c4711c4711c4711c4d43508721c8721c871f0c6318c62e099264d244c913d0a328ca328c93000c22088138d6354c8220ce3000e3290a4290a422088308b2204a438c942c8f25cc001c8721c8721c8721c8721d0741d0741d0741d0741cc731cc731cc731cc730003e8288a2288a2288731cc731a4731cc731cc731cc731ccb22c87130cc330ca31c8c400061184611846118461184611d8761d8761d8761d8762c8f21c4c330cc33ccd240c001d8761d8761d8761d8762c8f21c4e338c7444cd344c002d8b62d8b62288a228f25cc813d1032ccc3308f4000b2288713cd5348ca2349430006318c6318c6318c6318c631d4751d4751d4751d4752c8e21c533388e250ca244c002d4b52d4b52288a2287e2c8721c4e22d0731c8d52d0000005aa188621886218862188621885318862188621886218862188633086124c62288a230893000511445114451144511445114462188621886218862188621ccd2184631892338cb22880018862188621886218862188733486118c6234ca2288d3000b32ccb32cc6419064190641cc921846328c94248a2288002ccb32ccb31906419064190592ccb32ccb319c6719c6719cb23086144cc22886324913000b52d4b52d45715c5715c5715c0015404411044110441104411044110442489224892248921dc77120481204110441104411044110441104411d0741d0741d0741d074124491248320c8320c8320c83114451144511044110441104411044110441109324c9324c9324c4511445114451c8721c8721c8721c87210c4310cb32ccb32cc741d0741d045114450003e818c00a18c00a18c00a18c00a0e400a0e400a0e400a28ca328ca328cc9324c92e8e32c8b1388b338cb2588e2000a1284a1284a138ca4290a4290e7324c92acab350d42e0b82b8e42b4ad2b4ad3cd533c533b910454de43d4007cd843852338dc3a8d1455000a4f1434623711139ccd434c0030d643053364db340d24590002cd622c4f35896254d5480c00290a4290a4290000fa0e62e4b92e4c2308b1308c2548e354d93001f3288a1348e378ca2390d2000e62e4b92e4b344cb130cc330d1450cf3000d3288a13491434ca2508d2000912449124491244d334cb92e4b334cb1548d334cd334cd3001d3288a138ca35cca24c943000992649926499264b92e4b92e4c2308b1308c25cd63451d4000d2548a138ca3349744c9630009324c9324c9324ca6298a6298a67cd42284e3509424cca374c0025c9725c9725c9700055020c8320c8320c8320cc731cc72a4a92348d204812048120481204c330cc3264992648e358d62a4a92a48b22c892248922489224893a0a92a4a92a4a354ca12ccb32cde34cce3000c244c9134d833089330d83000c731cc7220882208821c8721c8721c8721c000cd08721c8721c8721c8764c82204b220d83208e32c800310c43108822088220a3208812c8832cc82408b2000711c4711c4711c4711c4b32ccb32cca42288a40c82204c32cd33208f238c00310c4310a92a47b1ec7b2308c2308c2308c230b24488130d432c9c43c923000b42d0b42d08d2348d2c8a3204c358cb244c8354c001cc731cc731cc731cc73290a4290a4291234d0a1510a3890e335184001d340c9154d3354c9344d03000832cc81408a4290b344cf30000016a8d5354b62d86719c6719c67390781e0781e0781e078490e21c4a22cd4438ce22880018461184611846118461184a4290a4290a41d4751d5431c87154d6344c72349230006318c6318c6318c6318c63394d7508d2344d3451033494368c004c99330554611e44cce551000308c22c4c2308c34cd333cc00348a22854360cd2288e44100040973244a328e446cd334d0002489220492248c23090430c00288721c4a31cca21c8d228c001d8761d8761d8761d876288721c4b31cca21c9031d0001d8761d8761d8761d87630ce21c4b3388e23cc7334c00350d41f07c1f07c1f07c44ca41c4e2350d444c7344c0000076c14c5314c5314c5314c5314c5324c9324c9324c9319064190a228861188932cca3308620005114451144511445114451144c4310c42d47c1f07c1f0b230c71348b528cf31cd14000d43486118933288a228862000b32ccb32cc6719c6719c6728cd2184622897434cb318800350d429ca729c691a4691a492348612cd23248a22c8b3000a4290a4290a42208816459164a4290a4290a42348d4cd53204b3290c348c9420c0038c941c494250d354c7334c00288a218594308c2514f32cc0015c5715c5715c5715c5715c5700065e10c4310c4310c4310c4310c4310c822088220882208821cc4711c4710441104411044110441104411044611846118461184611846118462088220882208822084b12c4b12c8220882208822088212449124491cc731cc731cc731cc732c8b41c51328ce354cd35100024893184d318c9224c731cc0014c73144731cc731cc73248002589625896258961204812048120b32ccb32cc461184611846118460004f60dc00a0dc00a0dc00a0dc00a0dc00a0dc00a0dc00a,by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private lemma trie33 : hasTrie 3 3 := ⟨0xc00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a0c400a0c400a0c400a0c400a0c400a0c400a0c400a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a,by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private lemma trie35 : hasTrie 3 5 := ⟨0x10c00a10c00a10c00a10c00a10c00a10c00a34cd3114451144511445114451149224892248922484310c4310c4310441104411044110441104411048220882208822088210c4310c431d0741d0741d0741d074114451144310c4310c4310c4310c4310c4318c6318c6318c6318c6318c451144310c4310c4310c4310c4310c431144511445114451144511445114000fa04700284700284700284700284700284700286318c6318c6318c6318c6312c4b2088220882208822087511c4711c4110441104411044110441104412d4b52d4b51d8761d87611c4711cb42d0b42d066198661986612c4b11c4711c4711c4711c4711c4711c55154551545515455154551544b208822088220882208651944711c661986619866198661986612c4b0003e80c400a0c400a0c400a0c400a0c400a0c400a0c400a15400a15400a15400a15400a15400a12c00a18c6318c6318c6318c6318c4711c92248922489224855154551544b1044110441104411044110441104c330cc3290a4198661986612c4b34cd32d0b41d4751d47511c4711c8320c8320c8320c83154551544b14c5314c5314c5314c5314c5311c721c8721c8721c8721c86612c4b310c43104711c4711c4711c4711c000fa0430028430028430028430028430028430028c330cc31906419064190641144524892248922489210c4310c4310c41104411044110441104411044110c4310c4310c4310c4310c4310c731cc731cc731cc731cc641144510c4310c4310c4310c4310c4310c6318c6318c6318c6318c631144510c4310c4310c4310c4310c4310c731cc731cc731cc731cc64114450003e81d800a1d800a1d800a11c00a11c00a11c00a18c6318c6318c6318c6318c5512c922489224892248761d84711c4710441104411044110441104411044711c4711c4711c4711c4711c4720c8320c8320c8320c641905512ca4290a4290a4194651946511c47190641906419064190641904b12c721c8721c8721c8721c84711c472ccb32ccb319064190641905512c000fa09300284500284500284500284500284500284310c4310c4310c4310c4310c4334cd3290a429045114451144511441104411044110441104411044114c5314c5314c5314c5314c531144310c4310c4310c4310c4310c4320c8320c8320c8320c74114451144310c4310c4310c4310c4310c4314c5314c5314c5314c5314c531144310c4310c4310c4310c4310c430003e819800a19800a19800a19800a12c00a12c00a34cd31946519465194651944711c822088220882208821986612c4b104411044110441104411044110455154551545515455154551544b2088220882208822087611c4711c822088220882208821986612c4b2ccb32ccb311c4711c4711c4711c55154551545515455154551544b2ccb32ccb319465194651944711c000fa0430028430028430028430028430028430028e3114451144511445114451144510c4310c4310c4310c4310c4310c4110441104411044110441104412088220882208822084310c4310c741d0741d0741d0741d0451144510c4310c4310c4310c4310c4310c6318c6318c6318c6318c631144510c4310c4310c4310c4310c4310cc4310c4114451144511445114450003e8,by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private lemma trie37 : hasTrie 3 7 := ⟨0x400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a,by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private lemma trie39 : hasTrie 3 9 := ⟨0x8c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a0c400a0c400a0c400a0c400a0c400a0c400a0c400a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a10800a10800a10800a10800a10800a10800a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a,by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private lemma trie41 : hasTrie 4 1 := ⟨0x430028430028430028430028430028430028430028430028430028a80028a80028a80028590028590028590028590028590028b42d0b42d0b42d0b42d0681a0681a06816c52148521485214852148521485214852148511445114451144511445114451144511449324c9324c9324c9324c9324c54150541505314c5314c5314c5314c5314c5314c5314ce739ce739ce72acab2acab1705c1705c17052148521485214852148521485214852148a2288a2288a2288a2288a240ca3284e32891440d1438c0034d33244f43d49350ca42900024c93204a2288a2288a228800288a21c4a2288a2288a22880018ca3184d3289332c8c33cc0024c9324c9324c9324c9324c9315054150540006b810400a10400a10400a10400a10400a10400a10400a10400a10400a29c00a29c00a29c00a17000a17000a17000a17000a17000a2ccb32ccb32ccb32ccb3158561585615856148521485214852148521485214852148521445114451144511445114451144511445130cc330cc330cc330c9725c971ac6b1acd318861610d42c862288b20010340d032d8b62d8b62d85c1705c1705c170f33ccf33cc56158561585615856158561585214852148521485214852148521485214892248922489224892248922485314c5314ca328ca328ca328ca328ca325c5b16c5b16c0015409300289300289300289300285e00285e00285e00285e00289324c9324c9324c9324c9324c551545515452148521485214852148521485214852148511445114451144511445114451144511449324c9324c9324c9324c9324c6b1ac6b24c621849324c93188c22c80024c9324c9324c9324c9324c93154551545524c9324c9324c9324c9324c9315856158561485214852148521485214852148521485214c5314c5314c5314c5314c5314c5314c5324c9324c9324c9324c9324c93154551545500055026400a26400a26400a26400a388e2388e2388d4298a62989b248922489224892248922489224491244912449124491244914511429ca729ca729ca729c9c3d8f63d8f63a0d96cd73345b35cdb3488e46cc00449633057434cd334cd330c00409532c53354cf340d534cc003c8a22852370d75288a348c0048cd4350d4350d42a0a82a0f2388a135123350e24c9d3000922489224892248922489224894250942509425094250942509324c9324c9324c9324c9324c001540d2348d2348d23489324c9324c8924c9324c9324c9324c9324c93388e22453344d7334c927100020481204812048120481204812049625896258962589625896258e24c89154d736cd83449530009625896258962589625896258e24c89148d2360d6344d63000e6398e6398e62a8aa2a8aa3c9332857354ce33cda34cc00388d22453460d333491268c0020c8320c8320c8320c8320c8320c9525495254952549525495254e24889151122489a334963000e5394e5394e52a8aa2a8aa278e224891488e424c92454e40000019788220882208822088220882208821cc822088220882208822088220882348d2204c3208d33cd0230c001c4711c4711c4711c4711c4711c4712088220882208822088220882208d24488120c8234d633c9330008220882208822088220882208823491220483208d33ccf33cc0034cd334cd334cd32108421084210d23088120d8354cc23c8c3000d334cd334cd334c8421084210841e4f33ccf33cc8721c8721c8721c8734902205634090220cc250c0045114398e6398771dc771dc771dc770006042c8b22c8b22c8b22c8b218c6318c6318cc330cc330cc330cc329ca71e4791e4821c8712088230872388f30006118461184611846118461184611846134cd334cd334cd331899264991f07c208721c482208f31c8d23080035cd735cd735cd726499264991f87e208721c482208841c8c238c003d0f43d0f42dcb72dcb72649938892244e328ca3248d224c003c893205c46110420d7438c00208821c482208f32c8c2308002ccb32ccb32ccb32ccb329c691a4691a4d334cd334cd334cc726499264a224891288a244c9225093000d224c813cce334c8340d23000822087120882308e32c943000c330cc330cc330cc319c6719c6719c670007c6150541505415054150541505415054150542c8b22c8b22c8b22c8b225c971605816058144511445114451144511445114451144512509425094250942509425094164591645928ca328ca328ca328ca328c551545515455150541505415054150541505415054150543d0f43d0f41545515455154551545515455248922489224892248922489214c5314c5338ce338ce338c94250942509415455154550004f620c00a20c00a20c00a20c00a20c00a12400a12400a12400a12400a34cd334cd334cd33a8ea3a8ea3a923388e1488e348ce270922000d1344d1344d134523350d4350d43512736cdb36cdb36d14450e83a0e837924374dd374dd375336cd3160e247d1b3a91b5002547d1215cd2390db4591b40035381511b0e4458f3345113001037510164e1381153911d4000f3550f150d547ce136d1e3000e3708e14cdc2709b36d293000d4350d4350d4350001271263a4e93a4e938d23385c26cdb248d9480c00a0cd23451248db33492444800498e93a4e93a4e374ce14ce449cd3468dc300113348d14496444cd268912000c1304c1304c1304c144d133a4e93a4e344ce16c91344d1344d13001b3348d148cd39ccd2649a3000c9324c9324c9324c93a4e93a4e93a5b280ce14cdd380db378df5001126c8d148cd3449e4649d3000c330cc330cc330cc3358d6358d6358d678da234523689a264cd398c0031cc731cc731cc731c0016a8b32ccb32ccb32ccb32cd0741d07364d9365336ccd148da490d2434da3000c3308c14095440cc260902000b12c4b12c4b12c4b12c50340d03324c9324c964cc2304c340e433097260c0045916364d9364d934d843452390d735cd635cc005ccc2304c35cd73309735cc00364d9364d9364d933902648c130d83409045c9b3000b92e4b92e4b92e4b92e51745cd9364d9364d34d0d148d346cdd35d1a3001c3608c144d82608c379233000b72dcb72dcb72dcb72dc0016a8a328ca328ca328ca328ca341104410f72e4b92e4b92b4a1284a1284a1284a1284a13ccf33ccf3364d92f0bc2b90441104364d9364ab2acab2a4a92a4a92a4a92a4a92a4f43d0f43d0d9364d350cd138ce338d4350d230012360cc144d4354cc36cd83000f254cb140de33c9533cde3000f73dcf73dca82a0a82a0a829ca729ca729ca729ca729c001108a729ca729ca729ca729ca77cca2284e228d5328923388003dcf73dcf72a0a82a0a82a0e3288a1388a338ca2508e20009124491244912449124491244e338ce338ce3350aa2a8aa50ca2284f338de32893248c00498d9364d9364d926c9b26c9b2b0ac2b0ac2b0ac2b0ac2b0e2548a13cd93389944c973000e4390e4390e42b4ad2b4ad38943284f36cce26cca36cc0024c9324c9324c9324c9324c93350d4350d4350d45cda4345a434ec448d147d00098d533056464e0530d6354c002cd432c50380cd47ccd450c0028ce32854254cd438cd44cc000006b845515398e63988721c8721c8721d24260982609826098260982617348891348e34cd23488d2000812048120481204812048120481350d4350d4350d4254952549568c922454350d83249127500020c8320c8320c8320c8320c8320d2545da24491144d6454d1268e230019284d0185125a5193495a400102408f14090240d9364d430017280ce14cdc380ea35cd2400112348d168df3448d2491540015278cc134cd38d64364d94000c2308b1308c2409025cd030013274ca13cd53390f44cd93000d22489134c9334892448d30009625896258962589625896258d22489138c933489254d830009625896258962589625896259634889138d22489a324d13001144509c2709c2709c2709c2719335091489144516324d63000002350731cc731cc731cc731cc731cc731ccc330cc330cc330cc321084210843cd022048230cf375102208001c4711c4711c4711c4711c4711c47142d0b42c9c2709c2709c2709c4ccd3245125cce238893550005cd122048234d234ccf2208003ccf33ccf321c8721c8721c8721cf344881208d33ccf33cc82001272248922489224892248922489309122052334cc244cf24cc0038ce338ce338cd61e4791e4791e479358d6358d6358d6a4ce43455358d2548cd33500030d043051360d8390d144d0008cd442c4f34110368cc42cc0028cc4284c43113350cf348c00388e2244d460d2334c9358c0048d02204f34090258d243cc001dc771dc771dc771dc771dc771dc7700082018c6318c6318c6318c6318c6318c6318cc4310c4310c4310c42dca81e4791e4c21c8712c8732cc72388b2000611846118461184611846118461184612ccb32ccb32ccb32ccb31f07c1f07c30c721c5232ccc21c8c230c003e0f83e0f8364d91f87e1f87e1f87e54c721c4c2309b41c8731d4003a0e83a0e83a0a92a4a92a5122cca150d0360ca33cd23000a228891288a2348f324cd3000f254c8140c8348d84350f3000b23c871491532c8c2348c3001232d0b42d0b42d0b42d0a81a4691a46949108420fb2b4ad2b4ad2b52368ca15cd743cde3590a30016360c914113460ce324d63001134d0814d0833cd037d504000c23087130ce2388e43cd43000d6358d6358d63586719c6719c6719c6700087a14c5314c5314c5314c5314c5314c5314c53288a2288a2288a2288a22889315c5715c571445114451144511445114451144511445115856158561585615856158561585615856288a2288a2288a2288a22885b16c5b16c5b288a2288a2288a2288a228859164591645924c9324c9324c9324c9324c93388e424514351336cce451000349132054320d4360c9324c002c8931c49324cb224c9324c0018c931849324c9324c932c8002d8b62d8b62d8b62d8b616058160581605838ce338ce338c561585615856158561585600065e11c00a11c00a11c00a11c00a11c00a11c00a11c00a11c00a11c00a,by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private lemma trie43 : hasTrie 4 3 := ⟨0xc00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a10400a10400a10400a10400a10400a10400a10400a10400a10400a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a00c00a,by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private lemma trie45 : hasTrie 4 5 := ⟨0x14c00a14c00a14c00a14c00a14c00a14c00a14c00a14c00a12c00a11c00a11c00a11c00a11c00a11c00a11c00a11c00a11c00a11c00a10400a10400a10400a10400a10400a10400a10400a10400a10400a19400a19400a19400a19400a19400a19400a19400a11c00a11c00a14c00a14c00a14c00a14c00a14c00a14c00a14c00a14c00a12c00a21800a21800a21800a21800a21800a11c00a11c00a11c00a11c00a30c00a15400a15400a15400a15400a15400a15400a15400a12c00a1d800a1d800a1d800a1d800a1d800a1d800a11c00a11c00a11c00a14c00a14c00a14c00a14c00a14c00a14c00a14c00a14c00a12c00a,by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private lemma trie47 : hasTrie 4 7 := ⟨0x400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a00400a,by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private lemma trie49 : hasTrie 4 9 := ⟨0x8c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a10400a10400a10400a10400a10400a10400a10400a10400a10400a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a14800a14800a14800a14800a14800a14800a14800a14800a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a08c00a,by decide +kernel⟩

private lemma small {c b a d p g r : ℕ} (hc : c < 10) (ho : c%2 = 1)
    (hb : 0 < b) (hb' : b < 10) (ha : 0 < a) (ha' : a < 10) (hd : 0 < d) (hd' : d < 10)
    (hp : 0 < p) (hp' : p < 5) (hg : 0 < g) (hr : 0 < r)
    (hg' : g < max 5 (2*p+2)) (hr' : p+g+r < max 10 (4*p+4)) :
    Hit (c+10^p*(b+10^g*(a+10^r*d))) := by
  have check : hasTrie p c := by
    have cases : c=1 ∨ c=3 ∨ c=5 ∨ c=7 ∨ c=9 := by omega
    interval_cases p <;> rcases cases with rfl|rfl|rfl|rfl|rfl
    · exact trie11
    · exact trie13
    · exact trie15
    · exact trie17
    · exact trie19
    · exact trie21
    · exact trie23
    · exact trie25
    · exact trie27
    · exact trie29
    · exact trie31
    · exact trie33
    · exact trie35
    · exact trie37
    · exact trie39
    · exact trie41
    · exact trie43
    · exact trie45
    · exact trie47
    · exact trie49
  obtain ⟨w,hw⟩ := check
  obtain ⟨v,hv⟩ := scan_ok hw hb hb' hg hg'
  rcases Bool.or_eq_true _ _ |>.mp hv with h|h
  · refine got_ok h _ ?_
    rw [show c+10^p*(b+10^g*(a+10^r*d)) = c+10^p*b+10^(p+g)*(a+10^r*d) by rw [pow_add];ring,
      Nat.add_mul_mod_self_left]
  obtain ⟨t,ht⟩ := scan_ok h ha ha' hr (by omega)
  rcases Bool.or_eq_true _ _ |>.mp ht with j|j
  · refine got_ok j _ ?_
    rw [show c+10^p*(b+10^g*(a+10^r*d)) = c+10^p*b+10^(p+g)*a+10^(p+g+r)*d by
      simp only [pow_add];ring, Nat.add_mul_mod_self_left]
  · have h := List.all_eq_true.mp j (d-1) (List.mem_range.mpr (by omega))
    refine got_ok h _ ?_
    congr 1
    simp only [pow_add,Nat.sub_add_cancel hd];ring

private lemma units : ∀ c : Fin 10, c.val % 2 = 1 → c.val ≠ 1 → ∃ w : Fin 80,
    got c.val 5 w.val = true := by
  decide +kernel

private lemma eligible {b a d p g r : ℕ} (hp : 5 ≤ p) (hr : 0 < r)
    (hb : 0 < b) (hb' : b < 10) (ha : 0 < a) (ha' : a < 10)
    (hrule : ∀ t j : ℕ, 2 ≤ j → t%10 ≠ 0 → 1+10^p*(b+10^g*(a+10^r*d)) = 1+10^j*t →
      t%100 ∈ ({2,4,28,32,65,66} : Finset ℕ) ∧ 10^j ≤ 78*t^2)
    (hg : 0 < g) : legal ⟨b,a,d⟩ ⟨p,g,r⟩ := by
  have ne : (b+10^g*(a+10^r*d)) % 10 ≠ 0 := by
    obtain ⟨u,hu⟩ := pow_dvd_pow (10 : ℕ) (show 1 ≤ g from hg)
    rw [hu,pow_one,mul_assoc,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb']
    omega
  have h := (hrule _ p (by omega) ne rfl).1
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  refine ⟨hp,?_,?_⟩
  · intro e
    change g=1 at e
    obtain ⟨u,hu⟩ := pow_dvd_pow (10 : ℕ) (show 1 ≤ r from hr)
    rw [e,pow_one,hu,pow_one,show b+10*(a+10*u*d) = b+10*a+100*(u*d) by ring,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : b+10*a < 100)] at h
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  · intro e
    change 2 ≤ g at e
    obtain ⟨u,hu⟩ := pow_dvd_pow (10 : ℕ) e
    rw [hu,show (10:ℕ)^2=100 by decide,mul_assoc,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega : b < 100)] at h
    change b=2 ∨ b=4
    omega

end SparseFour

open SparseFour

theorem OMA.solution : OMA.R_oeis_a391205_R1_H1_R1_H2_R2.H1 := by
  intro m c b a d p g r hc ho hb hb' ha ha' hd hd' hp hg hr hg' hr' hs hx hm _ hrule
  subst m
  by_cases hp' : p < 5
  · exact small hc ho hb hb' ha ha' hd hd' hp hp' hg hr hg' hr'
  have big : 5 ≤ p := by omega
  by_cases h : c=1
  · subst c
    exact large b a d p g r hb' ha ha' hd hd' hg hr
      (eligible big hr hb hb' ha ha' hrule hg) (by omega) (by omega) (by omega)
  · obtain ⟨w,hw⟩ := units ⟨c,hc⟩ ho h
    refine got_ok hw _ ?_
    obtain ⟨u,hu⟩ := pow_dvd_pow (10 : ℕ) big
    rw [hu,mul_assoc,Nat.add_mul_mod_self_left]
