import OMAReductions.R_oeis_a369228_R1

/-
Exact runs of shifted Big Omega, without any claim of minimality.
Starts 1–8 from OEIS A369228 (including a(8) by Daniel Suteu).
Starts 9–12 from the CRT search by @wzwzwz9394 in the parent problem notes.
Each run includes the two guards, except that the run at 1 needs no left guard.

The prime certificates use the Lucas criterion in Mathlib. Each line gives a
witness and the full factorization of p-1 into previously certified primes.
The repeated squaring argument follows the one in our A007497.R2.H4 proof.
-/

open OMA.S_oeis_a369228

namespace OmegaRuns

private def Factors (l : List ℕ) : Prop := ∀ q ∈ l, Nat.Prime q

private theorem nilP : Factors [] := by simp [Factors]

private theorem addP {p : ℕ} {l : List ℕ} (hp : p.Prime) (hl : Factors l) :
    Factors (p :: l) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | h
  · exact hp
  · exact hl q h

private def powRem (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n => if n = 0 then 1 else
      let r := powRem p a k (n/2)
      if n%2 = 0 then r*r%p else r*r*a%p

private theorem cast_powRem (p a k n : ℕ) (hn : n < 2^k) :
    (powRem p a k n : ZMod p) = (a : ZMod p)^n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this, powRem]
  | succ k ih =>
    rw [pow_succ] at hn
    have e := ih (n/2) (by omega)
    rw [powRem]
    by_cases hz : n = 0
    · simp [hz]
    rw [if_neg hz]
    by_cases he : n%2 = 0
    · rw [if_pos he, ZMod.natCast_mod, Nat.cast_mul, e, ← pow_add]
      congr 1; omega
    · rw [if_neg he, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, e, ← pow_add,
        ← pow_succ]
      congr 1; omega

private def test (p a : ℕ) (l : List ℕ) : Bool :=
  decide (1 < p) && decide (p < 2^128) && l.prod == p-1 &&
    powRem p a 128 (p-1) == 1 &&
    l.all (fun q => powRem p a 128 ((p-1)/q) % p != 1)

private theorem cert {p : ℕ} (a : ℕ) {l : List ℕ} (hl : Factors l)
    (ok : test p a l = true) : p.Prime := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨hp, hb⟩, prod⟩, ha⟩, hd⟩ := ok
  apply lucas_primality p (a : ZMod p)
  · rw [← cast_powRem p a 128 _ (by omega), ha, Nat.cast_one]
  intro q hq hdiv he
  have mem := (Nat.mem_primeFactorsList (by omega : p-1 ≠ 0)).mpr ⟨hq,hdiv⟩
  apply hd q ((Nat.primeFactorsList_unique prod hl).mem_iff.mpr mem)
  rw [← cast_powRem p a 128 _ ((Nat.div_le_self _ _).trans_lt (by omega))] at he
  simpa only [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp]
    using congrArg ZMod.val he

private theorem value {n r : ℕ} {l : List ℕ} (hl : Factors l)
    (prod : l.prod = n) (sum : n + l.length = r) : shiftedOmega n = r := by
  unfold shiftedOmega
  rw [← (Nat.primeFactorsList_unique prod hl).length_eq, sum]

private theorem p2 : Nat.Prime 2 := by decide
private theorem p3 : Nat.Prime 3 := by decide
private theorem p5 : Nat.Prime 5 := by decide
private theorem p7 : Nat.Prime 7 := by decide
private theorem p11 : Nat.Prime 11 := by decide
private theorem p13 : Nat.Prime 13 := by decide
private theorem p17 : Nat.Prime 17 := by decide
private theorem p19 : Nat.Prime 19 := by decide
private theorem p23 : Nat.Prime 23 := by decide
private theorem p29 : Nat.Prime 29 := by decide
private theorem p31 : Nat.Prime 31 := by decide
private theorem p37 : Nat.Prime 37 := by decide
private theorem p41 : Nat.Prime 41 := by decide
private theorem p43 : Nat.Prime 43 := by decide
private theorem p47 : Nat.Prime 47 := by decide
private theorem p53 : Nat.Prime 53 := by decide
private theorem p59 : Nat.Prime 59 := by decide
private theorem p61 : Nat.Prime 61 := by decide
private theorem p67 : Nat.Prime 67 := by decide
private theorem p71 : Nat.Prime 71 := by decide
private theorem p73 : Nat.Prime 73 := by decide
private theorem p79 : Nat.Prime 79 := by decide
private theorem p83 : Nat.Prime 83 := by decide
private theorem p89 : Nat.Prime 89 := by decide
private theorem p97 : Nat.Prime 97 := by decide
private theorem p101 : Nat.Prime 101 :=
  cert 2 (addP p2 (addP p2 (addP p5 (addP p5 nilP)))) (by decide +kernel)
private theorem p103 : Nat.Prime 103 :=
  cert 5 (addP p2 (addP p3 (addP p17 nilP))) (by decide +kernel)
private theorem p107 : Nat.Prime 107 :=
  cert 2 (addP p2 (addP p53 nilP)) (by decide +kernel)
private theorem p109 : Nat.Prime 109 :=
  cert 6 (addP p2 (addP p2 (addP p3 (addP p3 (addP p3 nilP))))) (by decide +kernel)
private theorem p113 : Nat.Prime 113 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p2 (addP p7 nilP))))) (by decide +kernel)
private theorem p127 : Nat.Prime 127 :=
  cert 3 (addP p2 (addP p3 (addP p3 (addP p7 nilP)))) (by decide +kernel)
private theorem p131 : Nat.Prime 131 :=
  cert 2 (addP p2 (addP p5 (addP p13 nilP))) (by decide +kernel)
private theorem p137 : Nat.Prime 137 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p17 nilP)))) (by decide +kernel)
private theorem p139 : Nat.Prime 139 :=
  cert 2 (addP p2 (addP p3 (addP p23 nilP))) (by decide +kernel)
private theorem p149 : Nat.Prime 149 :=
  cert 2 (addP p2 (addP p2 (addP p37 nilP))) (by decide +kernel)
private theorem p151 : Nat.Prime 151 :=
  cert 6 (addP p2 (addP p3 (addP p5 (addP p5 nilP)))) (by decide +kernel)
private theorem p157 : Nat.Prime 157 :=
  cert 5 (addP p2 (addP p2 (addP p3 (addP p13 nilP)))) (by decide +kernel)
private theorem p163 : Nat.Prime 163 :=
  cert 2 (addP p2 (addP p3 (addP p3 (addP p3 (addP p3 nilP))))) (by decide +kernel)
private theorem p167 : Nat.Prime 167 :=
  cert 5 (addP p2 (addP p83 nilP)) (by decide +kernel)
private theorem p173 : Nat.Prime 173 :=
  cert 2 (addP p2 (addP p2 (addP p43 nilP))) (by decide +kernel)
private theorem p179 : Nat.Prime 179 :=
  cert 2 (addP p2 (addP p89 nilP)) (by decide +kernel)
private theorem p181 : Nat.Prime 181 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p5 nilP))))) (by decide +kernel)
private theorem p191 : Nat.Prime 191 :=
  cert 19 (addP p2 (addP p5 (addP p19 nilP))) (by decide +kernel)
private theorem p193 : Nat.Prime 193 :=
  cert 5 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p3 nilP))))))) (by decide +kernel)
private theorem p197 : Nat.Prime 197 :=
  cert 2 (addP p2 (addP p2 (addP p7 (addP p7 nilP)))) (by decide +kernel)
private theorem p199 : Nat.Prime 199 :=
  cert 3 (addP p2 (addP p3 (addP p3 (addP p11 nilP)))) (by decide +kernel)
private theorem p211 : Nat.Prime 211 :=
  cert 2 (addP p2 (addP p3 (addP p5 (addP p7 nilP)))) (by decide +kernel)
private theorem p223 : Nat.Prime 223 :=
  cert 3 (addP p2 (addP p3 (addP p37 nilP))) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  cert 2 (addP p2 (addP p113 nilP)) (by decide +kernel)
private theorem p229 : Nat.Prime 229 :=
  cert 6 (addP p2 (addP p2 (addP p3 (addP p19 nilP)))) (by decide +kernel)
private theorem p233 : Nat.Prime 233 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p29 nilP)))) (by decide +kernel)
private theorem p239 : Nat.Prime 239 :=
  cert 7 (addP p2 (addP p7 (addP p17 nilP))) (by decide +kernel)
private theorem p241 : Nat.Prime 241 :=
  cert 7 (addP p2 (addP p2 (addP p2 (addP p2 (addP p3 (addP p5 nilP)))))) (by decide +kernel)
private theorem p251 : Nat.Prime 251 :=
  cert 6 (addP p2 (addP p5 (addP p5 (addP p5 nilP)))) (by decide +kernel)
private theorem p257 : Nat.Prime 257 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 nilP)))))))) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  cert 5 (addP p2 (addP p131 nilP)) (by decide +kernel)
private theorem p269 : Nat.Prime 269 :=
  cert 2 (addP p2 (addP p2 (addP p67 nilP))) (by decide +kernel)
private theorem p277 : Nat.Prime 277 :=
  cert 5 (addP p2 (addP p2 (addP p3 (addP p23 nilP)))) (by decide +kernel)
private theorem p281 : Nat.Prime 281 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p5 (addP p7 nilP))))) (by decide +kernel)
private theorem p307 : Nat.Prime 307 :=
  cert 5 (addP p2 (addP p3 (addP p3 (addP p17 nilP)))) (by decide +kernel)
private theorem p311 : Nat.Prime 311 :=
  cert 17 (addP p2 (addP p5 (addP p31 nilP))) (by decide +kernel)
private theorem p313 : Nat.Prime 313 :=
  cert 10 (addP p2 (addP p2 (addP p2 (addP p3 (addP p13 nilP))))) (by decide +kernel)
private theorem p317 : Nat.Prime 317 :=
  cert 2 (addP p2 (addP p2 (addP p79 nilP))) (by decide +kernel)
private theorem p331 : Nat.Prime 331 :=
  cert 3 (addP p2 (addP p3 (addP p5 (addP p11 nilP)))) (by decide +kernel)
private theorem p337 : Nat.Prime 337 :=
  cert 10 (addP p2 (addP p2 (addP p2 (addP p2 (addP p3 (addP p7 nilP)))))) (by decide +kernel)
private theorem p347 : Nat.Prime 347 :=
  cert 2 (addP p2 (addP p173 nilP)) (by decide +kernel)
private theorem p349 : Nat.Prime 349 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p29 nilP)))) (by decide +kernel)
private theorem p353 : Nat.Prime 353 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p11 nilP)))))) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  cert 7 (addP p2 (addP p179 nilP)) (by decide +kernel)
private theorem p373 : Nat.Prime 373 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p31 nilP)))) (by decide +kernel)
private theorem p383 : Nat.Prime 383 :=
  cert 5 (addP p2 (addP p191 nilP)) (by decide +kernel)
private theorem p401 : Nat.Prime 401 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p2 (addP p5 (addP p5 nilP)))))) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  cert 21 (addP p2 (addP p2 (addP p2 (addP p3 (addP p17 nilP))))) (by decide +kernel)
private theorem p421 : Nat.Prime 421 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p5 (addP p7 nilP))))) (by decide +kernel)
private theorem p431 : Nat.Prime 431 :=
  cert 7 (addP p2 (addP p5 (addP p43 nilP))) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  cert 5 (addP p2 (addP p2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p3 nilP))))))) (by decide +kernel)
private theorem p439 : Nat.Prime 439 :=
  cert 15 (addP p2 (addP p3 (addP p73 nilP))) (by decide +kernel)
private theorem p443 : Nat.Prime 443 :=
  cert 2 (addP p2 (addP p13 (addP p17 nilP))) (by decide +kernel)
private theorem p461 : Nat.Prime 461 :=
  cert 2 (addP p2 (addP p2 (addP p5 (addP p23 nilP)))) (by decide +kernel)
private theorem p463 : Nat.Prime 463 :=
  cert 3 (addP p2 (addP p3 (addP p7 (addP p11 nilP)))) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  cert 2 (addP p2 (addP p233 nilP)) (by decide +kernel)
private theorem p479 : Nat.Prime 479 :=
  cert 13 (addP p2 (addP p239 nilP)) (by decide +kernel)
private theorem p491 : Nat.Prime 491 :=
  cert 2 (addP p2 (addP p5 (addP p7 (addP p7 nilP)))) (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  cert 2 (addP p2 (addP p2 (addP p127 nilP))) (by decide +kernel)
private theorem p521 : Nat.Prime 521 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p5 (addP p13 nilP))))) (by decide +kernel)
private theorem p541 : Nat.Prime 541 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p3 (addP p5 nilP)))))) (by decide +kernel)
private theorem p571 : Nat.Prime 571 :=
  cert 3 (addP p2 (addP p3 (addP p5 (addP p19 nilP)))) (by decide +kernel)
private theorem p577 : Nat.Prime 577 :=
  cert 5 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p3 (addP p3 nilP)))))))) (by decide +kernel)
private theorem p599 : Nat.Prime 599 :=
  cert 7 (addP p2 (addP p13 (addP p23 nilP))) (by decide +kernel)
private theorem p607 : Nat.Prime 607 :=
  cert 3 (addP p2 (addP p3 (addP p101 nilP))) (by decide +kernel)
private theorem p613 : Nat.Prime 613 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p17 nilP))))) (by decide +kernel)
private theorem p641 : Nat.Prime 641 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p5 nilP)))))))) (by decide +kernel)
private theorem p661 : Nat.Prime 661 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p5 (addP p11 nilP))))) (by decide +kernel)
private theorem p673 : Nat.Prime 673 :=
  cert 5 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p3 (addP p7 nilP))))))) (by decide +kernel)
private theorem p683 : Nat.Prime 683 :=
  cert 5 (addP p2 (addP p11 (addP p31 nilP))) (by decide +kernel)
private theorem p701 : Nat.Prime 701 :=
  cert 2 (addP p2 (addP p2 (addP p5 (addP p5 (addP p7 nilP))))) (by decide +kernel)
private theorem p709 : Nat.Prime 709 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p59 nilP)))) (by decide +kernel)
private theorem p719 : Nat.Prime 719 :=
  cert 11 (addP p2 (addP p359 nilP)) (by decide +kernel)
private theorem p739 : Nat.Prime 739 :=
  cert 3 (addP p2 (addP p3 (addP p3 (addP p41 nilP)))) (by decide +kernel)
private theorem p743 : Nat.Prime 743 :=
  cert 5 (addP p2 (addP p7 (addP p53 nilP))) (by decide +kernel)
private theorem p761 : Nat.Prime 761 :=
  cert 6 (addP p2 (addP p2 (addP p2 (addP p5 (addP p19 nilP))))) (by decide +kernel)
private theorem p773 : Nat.Prime 773 :=
  cert 2 (addP p2 (addP p2 (addP p193 nilP))) (by decide +kernel)
private theorem p787 : Nat.Prime 787 :=
  cert 2 (addP p2 (addP p3 (addP p131 nilP))) (by decide +kernel)
private theorem p797 : Nat.Prime 797 :=
  cert 2 (addP p2 (addP p2 (addP p199 nilP))) (by decide +kernel)
private theorem p809 : Nat.Prime 809 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p101 nilP)))) (by decide +kernel)
private theorem p829 : Nat.Prime 829 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p23 nilP))))) (by decide +kernel)
private theorem p857 : Nat.Prime 857 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p107 nilP)))) (by decide +kernel)
private theorem p863 : Nat.Prime 863 :=
  cert 5 (addP p2 (addP p431 nilP)) (by decide +kernel)
private theorem p919 : Nat.Prime 919 :=
  cert 7 (addP p2 (addP p3 (addP p3 (addP p3 (addP p17 nilP))))) (by decide +kernel)
private theorem p929 : Nat.Prime 929 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p29 nilP)))))) (by decide +kernel)
private theorem p937 : Nat.Prime 937 :=
  cert 5 (addP p2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p13 nilP)))))) (by decide +kernel)
private theorem p941 : Nat.Prime 941 :=
  cert 2 (addP p2 (addP p2 (addP p5 (addP p47 nilP)))) (by decide +kernel)
private theorem p983 : Nat.Prime 983 :=
  cert 5 (addP p2 (addP p491 nilP)) (by decide +kernel)
private theorem p991 : Nat.Prime 991 :=
  cert 6 (addP p2 (addP p3 (addP p3 (addP p5 (addP p11 nilP))))) (by decide +kernel)
private theorem p997 : Nat.Prime 997 :=
  cert 7 (addP p2 (addP p2 (addP p3 (addP p83 nilP)))) (by decide +kernel)
private theorem p1031 : Nat.Prime 1031 :=
  cert 14 (addP p2 (addP p5 (addP p103 nilP))) (by decide +kernel)
private theorem p1061 : Nat.Prime 1061 :=
  cert 2 (addP p2 (addP p2 (addP p5 (addP p53 nilP)))) (by decide +kernel)
private theorem p1063 : Nat.Prime 1063 :=
  cert 3 (addP p2 (addP p3 (addP p3 (addP p59 nilP)))) (by decide +kernel)
private theorem p1069 : Nat.Prime 1069 :=
  cert 6 (addP p2 (addP p2 (addP p3 (addP p89 nilP)))) (by decide +kernel)
private theorem p1087 : Nat.Prime 1087 :=
  cert 3 (addP p2 (addP p3 (addP p181 nilP))) (by decide +kernel)
private theorem p1091 : Nat.Prime 1091 :=
  cert 2 (addP p2 (addP p5 (addP p109 nilP))) (by decide +kernel)
private theorem p1103 : Nat.Prime 1103 :=
  cert 5 (addP p2 (addP p19 (addP p29 nilP))) (by decide +kernel)
private theorem p1117 : Nat.Prime 1117 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p31 nilP))))) (by decide +kernel)
private theorem p1129 : Nat.Prime 1129 :=
  cert 11 (addP p2 (addP p2 (addP p2 (addP p3 (addP p47 nilP))))) (by decide +kernel)
private theorem p1229 : Nat.Prime 1229 :=
  cert 2 (addP p2 (addP p2 (addP p307 nilP))) (by decide +kernel)
private theorem p1283 : Nat.Prime 1283 :=
  cert 2 (addP p2 (addP p641 nilP)) (by decide +kernel)
private theorem p1321 : Nat.Prime 1321 :=
  cert 13 (addP p2 (addP p2 (addP p2 (addP p3 (addP p5 (addP p11 nilP)))))) (by decide +kernel)
private theorem p1381 : Nat.Prime 1381 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p5 (addP p23 nilP))))) (by decide +kernel)
private theorem p1423 : Nat.Prime 1423 :=
  cert 3 (addP p2 (addP p3 (addP p3 (addP p79 nilP)))) (by decide +kernel)
private theorem p1447 : Nat.Prime 1447 :=
  cert 3 (addP p2 (addP p3 (addP p241 nilP))) (by decide +kernel)
private theorem p1453 : Nat.Prime 1453 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p11 (addP p11 nilP))))) (by decide +kernel)
private theorem p1481 : Nat.Prime 1481 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p5 (addP p37 nilP))))) (by decide +kernel)
private theorem p1487 : Nat.Prime 1487 :=
  cert 5 (addP p2 (addP p743 nilP)) (by decide +kernel)
private theorem p1543 : Nat.Prime 1543 :=
  cert 5 (addP p2 (addP p3 (addP p257 nilP))) (by decide +kernel)
private theorem p1571 : Nat.Prime 1571 :=
  cert 2 (addP p2 (addP p5 (addP p157 nilP))) (by decide +kernel)
private theorem p1583 : Nat.Prime 1583 :=
  cert 5 (addP p2 (addP p7 (addP p113 nilP))) (by decide +kernel)
private theorem p1607 : Nat.Prime 1607 :=
  cert 5 (addP p2 (addP p11 (addP p73 nilP))) (by decide +kernel)
private theorem p1637 : Nat.Prime 1637 :=
  cert 2 (addP p2 (addP p2 (addP p409 nilP))) (by decide +kernel)
private theorem p1667 : Nat.Prime 1667 :=
  cert 2 (addP p2 (addP p7 (addP p7 (addP p17 nilP)))) (by decide +kernel)
private theorem p1693 : Nat.Prime 1693 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p47 nilP))))) (by decide +kernel)
private theorem p1733 : Nat.Prime 1733 :=
  cert 2 (addP p2 (addP p2 (addP p433 nilP))) (by decide +kernel)
private theorem p1753 : Nat.Prime 1753 :=
  cert 7 (addP p2 (addP p2 (addP p2 (addP p3 (addP p73 nilP))))) (by decide +kernel)
private theorem p1783 : Nat.Prime 1783 :=
  cert 10 (addP p2 (addP p3 (addP p3 (addP p3 (addP p3 (addP p11 nilP)))))) (by decide +kernel)
private theorem p1811 : Nat.Prime 1811 :=
  cert 6 (addP p2 (addP p5 (addP p181 nilP))) (by decide +kernel)
private theorem p1931 : Nat.Prime 1931 :=
  cert 2 (addP p2 (addP p5 (addP p193 nilP))) (by decide +kernel)
private theorem p1979 : Nat.Prime 1979 :=
  cert 2 (addP p2 (addP p23 (addP p43 nilP))) (by decide +kernel)
private theorem p2087 : Nat.Prime 2087 :=
  cert 5 (addP p2 (addP p7 (addP p149 nilP))) (by decide +kernel)
private theorem p2129 : Nat.Prime 2129 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p2 (addP p7 (addP p19 nilP)))))) (by decide +kernel)
private theorem p2131 : Nat.Prime 2131 :=
  cert 2 (addP p2 (addP p3 (addP p5 (addP p71 nilP)))) (by decide +kernel)
private theorem p2207 : Nat.Prime 2207 :=
  cert 5 (addP p2 (addP p1103 nilP)) (by decide +kernel)
private theorem p2237 : Nat.Prime 2237 :=
  cert 2 (addP p2 (addP p2 (addP p13 (addP p43 nilP)))) (by decide +kernel)
private theorem p2339 : Nat.Prime 2339 :=
  cert 2 (addP p2 (addP p7 (addP p167 nilP))) (by decide +kernel)
private theorem p2389 : Nat.Prime 2389 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p199 nilP)))) (by decide +kernel)
private theorem p2399 : Nat.Prime 2399 :=
  cert 11 (addP p2 (addP p11 (addP p109 nilP))) (by decide +kernel)
private theorem p2459 : Nat.Prime 2459 :=
  cert 2 (addP p2 (addP p1229 nilP)) (by decide +kernel)
private theorem p2531 : Nat.Prime 2531 :=
  cert 2 (addP p2 (addP p5 (addP p11 (addP p23 nilP)))) (by decide +kernel)
private theorem p2551 : Nat.Prime 2551 :=
  cert 6 (addP p2 (addP p3 (addP p5 (addP p5 (addP p17 nilP))))) (by decide +kernel)
private theorem p2591 : Nat.Prime 2591 :=
  cert 7 (addP p2 (addP p5 (addP p7 (addP p37 nilP)))) (by decide +kernel)
private theorem p2593 : Nat.Prime 2593 :=
  cert 7 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p3 (addP p3 nilP))))))))) (by decide +kernel)
private theorem p2657 : Nat.Prime 2657 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p83 nilP)))))) (by decide +kernel)
private theorem p2663 : Nat.Prime 2663 :=
  cert 5 (addP p2 (addP p11 (addP p11 (addP p11 nilP)))) (by decide +kernel)
private theorem p2693 : Nat.Prime 2693 :=
  cert 2 (addP p2 (addP p2 (addP p673 nilP))) (by decide +kernel)
private theorem p2767 : Nat.Prime 2767 :=
  cert 3 (addP p2 (addP p3 (addP p461 nilP))) (by decide +kernel)
private theorem p2837 : Nat.Prime 2837 :=
  cert 2 (addP p2 (addP p2 (addP p709 nilP))) (by decide +kernel)
private theorem p2963 : Nat.Prime 2963 :=
  cert 2 (addP p2 (addP p1481 nilP)) (by decide +kernel)
private theorem p2971 : Nat.Prime 2971 :=
  cert 10 (addP p2 (addP p3 (addP p3 (addP p3 (addP p5 (addP p11 nilP)))))) (by decide +kernel)
private theorem p3037 : Nat.Prime 3037 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p11 (addP p23 nilP))))) (by decide +kernel)
private theorem p3167 : Nat.Prime 3167 :=
  cert 5 (addP p2 (addP p1583 nilP)) (by decide +kernel)
private theorem p3391 : Nat.Prime 3391 :=
  cert 3 (addP p2 (addP p3 (addP p5 (addP p113 nilP)))) (by decide +kernel)
private theorem p3457 : Nat.Prime 3457 :=
  cert 7 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p3 nilP)))))))))) (by decide +kernel)
private theorem p3469 : Nat.Prime 3469 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p17 (addP p17 nilP))))) (by decide +kernel)
private theorem p3547 : Nat.Prime 3547 :=
  cert 2 (addP p2 (addP p3 (addP p3 (addP p197 nilP)))) (by decide +kernel)
private theorem p3613 : Nat.Prime 3613 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p7 (addP p43 nilP))))) (by decide +kernel)
private theorem p3673 : Nat.Prime 3673 :=
  cert 5 (addP p2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p3 (addP p17 nilP))))))) (by decide +kernel)
private theorem p3767 : Nat.Prime 3767 :=
  cert 5 (addP p2 (addP p7 (addP p269 nilP))) (by decide +kernel)
private theorem p3863 : Nat.Prime 3863 :=
  cert 5 (addP p2 (addP p1931 nilP)) (by decide +kernel)
private theorem p3907 : Nat.Prime 3907 :=
  cert 2 (addP p2 (addP p3 (addP p3 (addP p7 (addP p31 nilP))))) (by decide +kernel)
private theorem p3943 : Nat.Prime 3943 :=
  cert 3 (addP p2 (addP p3 (addP p3 (addP p3 (addP p73 nilP))))) (by decide +kernel)
private theorem p4091 : Nat.Prime 4091 :=
  cert 2 (addP p2 (addP p5 (addP p409 nilP))) (by decide +kernel)
private theorem p4217 : Nat.Prime 4217 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p17 (addP p31 nilP))))) (by decide +kernel)
private theorem p4253 : Nat.Prime 4253 :=
  cert 2 (addP p2 (addP p2 (addP p1063 nilP))) (by decide +kernel)
private theorem p4517 : Nat.Prime 4517 :=
  cert 2 (addP p2 (addP p2 (addP p1129 nilP))) (by decide +kernel)
private theorem p4637 : Nat.Prime 4637 :=
  cert 2 (addP p2 (addP p2 (addP p19 (addP p61 nilP)))) (by decide +kernel)
private theorem p4679 : Nat.Prime 4679 :=
  cert 11 (addP p2 (addP p2339 nilP)) (by decide +kernel)
private theorem p4793 : Nat.Prime 4793 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p599 nilP)))) (by decide +kernel)
private theorem p4831 : Nat.Prime 4831 :=
  cert 3 (addP p2 (addP p3 (addP p5 (addP p7 (addP p23 nilP))))) (by decide +kernel)
private theorem p4919 : Nat.Prime 4919 :=
  cert 13 (addP p2 (addP p2459 nilP)) (by decide +kernel)
private theorem p5003 : Nat.Prime 5003 :=
  cert 2 (addP p2 (addP p41 (addP p61 nilP))) (by decide +kernel)
private theorem p5113 : Nat.Prime 5113 :=
  cert 19 (addP p2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p71 nilP)))))) (by decide +kernel)
private theorem p5227 : Nat.Prime 5227 :=
  cert 2 (addP p2 (addP p3 (addP p13 (addP p67 nilP)))) (by decide +kernel)
private theorem p5303 : Nat.Prime 5303 :=
  cert 5 (addP p2 (addP p11 (addP p241 nilP))) (by decide +kernel)
private theorem p5581 : Nat.Prime 5581 :=
  cert 6 (addP p2 (addP p2 (addP p3 (addP p3 (addP p5 (addP p31 nilP)))))) (by decide +kernel)
private theorem p5693 : Nat.Prime 5693 :=
  cert 2 (addP p2 (addP p2 (addP p1423 nilP))) (by decide +kernel)
private theorem p5741 : Nat.Prime 5741 :=
  cert 2 (addP p2 (addP p2 (addP p5 (addP p7 (addP p41 nilP))))) (by decide +kernel)
private theorem p5749 : Nat.Prime 5749 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p479 nilP)))) (by decide +kernel)
private theorem p6067 : Nat.Prime 6067 :=
  cert 2 (addP p2 (addP p3 (addP p3 (addP p337 nilP)))) (by decide +kernel)
private theorem p6131 : Nat.Prime 6131 :=
  cert 2 (addP p2 (addP p5 (addP p613 nilP))) (by decide +kernel)
private theorem p6151 : Nat.Prime 6151 :=
  cert 3 (addP p2 (addP p3 (addP p5 (addP p5 (addP p41 nilP))))) (by decide +kernel)
private theorem p6173 : Nat.Prime 6173 :=
  cert 2 (addP p2 (addP p2 (addP p1543 nilP))) (by decide +kernel)
private theorem p6247 : Nat.Prime 6247 :=
  cert 5 (addP p2 (addP p3 (addP p3 (addP p347 nilP)))) (by decide +kernel)
private theorem p6323 : Nat.Prime 6323 :=
  cert 2 (addP p2 (addP p29 (addP p109 nilP))) (by decide +kernel)
private theorem p6367 : Nat.Prime 6367 :=
  cert 3 (addP p2 (addP p3 (addP p1061 nilP))) (by decide +kernel)
private theorem p6373 : Nat.Prime 6373 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p3 (addP p59 nilP)))))) (by decide +kernel)
private theorem p6521 : Nat.Prime 6521 :=
  cert 6 (addP p2 (addP p2 (addP p2 (addP p5 (addP p163 nilP))))) (by decide +kernel)
private theorem p6701 : Nat.Prime 6701 :=
  cert 2 (addP p2 (addP p2 (addP p5 (addP p5 (addP p67 nilP))))) (by decide +kernel)
private theorem p6763 : Nat.Prime 6763 :=
  cert 2 (addP p2 (addP p3 (addP p7 (addP p7 (addP p23 nilP))))) (by decide +kernel)
private theorem p7369 : Nat.Prime 7369 :=
  cert 7 (addP p2 (addP p2 (addP p2 (addP p3 (addP p307 nilP))))) (by decide +kernel)
private theorem p7433 : Nat.Prime 7433 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p929 nilP)))) (by decide +kernel)
private theorem p7699 : Nat.Prime 7699 :=
  cert 3 (addP p2 (addP p3 (addP p1283 nilP))) (by decide +kernel)
private theorem p7727 : Nat.Prime 7727 :=
  cert 5 (addP p2 (addP p3863 nilP)) (by decide +kernel)
private theorem p8233 : Nat.Prime 8233 :=
  cert 10 (addP p2 (addP p2 (addP p2 (addP p3 (addP p7 (addP p7 (addP p7 nilP))))))) (by decide +kernel)
private theorem p8263 : Nat.Prime 8263 :=
  cert 3 (addP p2 (addP p3 (addP p3 (addP p3 (addP p3 (addP p3 (addP p17 nilP))))))) (by decide +kernel)
private theorem p9091 : Nat.Prime 9091 :=
  cert 3 (addP p2 (addP p3 (addP p3 (addP p5 (addP p101 nilP))))) (by decide +kernel)
private theorem p9293 : Nat.Prime 9293 :=
  cert 2 (addP p2 (addP p2 (addP p23 (addP p101 nilP)))) (by decide +kernel)
private theorem p9511 : Nat.Prime 9511 :=
  cert 3 (addP p2 (addP p3 (addP p5 (addP p317 nilP)))) (by decide +kernel)
private theorem p9649 : Nat.Prime 9649 :=
  cert 7 (addP p2 (addP p2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p67 nilP))))))) (by decide +kernel)
private theorem p9901 : Nat.Prime 9901 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p5 (addP p5 (addP p11 nilP))))))) (by decide +kernel)
private theorem p9923 : Nat.Prime 9923 :=
  cert 2 (addP p2 (addP p11 (addP p11 (addP p41 nilP)))) (by decide +kernel)
private theorem p9949 : Nat.Prime 9949 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p829 nilP)))) (by decide +kernel)
private theorem p10007 : Nat.Prime 10007 :=
  cert 5 (addP p2 (addP p5003 nilP)) (by decide +kernel)
private theorem p11831 : Nat.Prime 11831 :=
  cert 7 (addP p2 (addP p5 (addP p7 (addP p13 (addP p13 nilP))))) (by decide +kernel)
private theorem p12037 : Nat.Prime 12037 :=
  cert 5 (addP p2 (addP p2 (addP p3 (addP p17 (addP p59 nilP))))) (by decide +kernel)
private theorem p12043 : Nat.Prime 12043 :=
  cert 2 (addP p2 (addP p3 (addP p3 (addP p3 (addP p223 nilP))))) (by decide +kernel)
private theorem p12149 : Nat.Prime 12149 :=
  cert 2 (addP p2 (addP p2 (addP p3037 nilP))) (by decide +kernel)
private theorem p12263 : Nat.Prime 12263 :=
  cert 5 (addP p2 (addP p6131 nilP)) (by decide +kernel)
private theorem p12647 : Nat.Prime 12647 :=
  cert 5 (addP p2 (addP p6323 nilP)) (by decide +kernel)
private theorem p12829 : Nat.Prime 12829 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p1069 nilP)))) (by decide +kernel)
private theorem p13007 : Nat.Prime 13007 :=
  cert 5 (addP p2 (addP p7 (addP p929 nilP))) (by decide +kernel)
private theorem p13043 : Nat.Prime 13043 :=
  cert 2 (addP p2 (addP p6521 nilP)) (by decide +kernel)
private theorem p13337 : Nat.Prime 13337 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p1667 nilP)))) (by decide +kernel)
private theorem p13633 : Nat.Prime 13633 :=
  cert 5 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p3 (addP p71 nilP)))))))) (by decide +kernel)
private theorem p13903 : Nat.Prime 13903 :=
  cert 3 (addP p2 (addP p3 (addP p7 (addP p331 nilP)))) (by decide +kernel)
private theorem p14009 : Nat.Prime 14009 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p17 (addP p103 nilP))))) (by decide +kernel)
private theorem p14461 : Nat.Prime 14461 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p5 (addP p241 nilP))))) (by decide +kernel)
private theorem p14851 : Nat.Prime 14851 :=
  cert 2 (addP p2 (addP p3 (addP p3 (addP p3 (addP p5 (addP p5 (addP p11 nilP))))))) (by decide +kernel)
private theorem p15187 : Nat.Prime 15187 :=
  cert 2 (addP p2 (addP p3 (addP p2531 nilP))) (by decide +kernel)
private theorem p15877 : Nat.Prime 15877 :=
  cert 5 (addP p2 (addP p2 (addP p3 (addP p3 (addP p3 (addP p3 (addP p7 (addP p7 nilP)))))))) (by decide +kernel)
private theorem p16561 : Nat.Prime 16561 :=
  cert 7 (addP p2 (addP p2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p5 (addP p23 nilP)))))))) (by decide +kernel)
private theorem p16573 : Nat.Prime 16573 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p1381 nilP)))) (by decide +kernel)
private theorem p17033 : Nat.Prime 17033 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p2129 nilP)))) (by decide +kernel)
private theorem p17539 : Nat.Prime 17539 :=
  cert 3 (addP p2 (addP p3 (addP p37 (addP p79 nilP)))) (by decide +kernel)
private theorem p17827 : Nat.Prime 17827 :=
  cert 2 (addP p2 (addP p3 (addP p2971 nilP))) (by decide +kernel)
private theorem p18233 : Nat.Prime 18233 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p43 (addP p53 nilP))))) (by decide +kernel)
private theorem p18587 : Nat.Prime 18587 :=
  cert 2 (addP p2 (addP p9293 nilP)) (by decide +kernel)
private theorem p18713 : Nat.Prime 18713 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p2339 nilP)))) (by decide +kernel)
private theorem p19141 : Nat.Prime 19141 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p5 (addP p11 (addP p29 nilP)))))) (by decide +kernel)
private theorem p20117 : Nat.Prime 20117 :=
  cert 2 (addP p2 (addP p2 (addP p47 (addP p107 nilP)))) (by decide +kernel)
private theorem p20347 : Nat.Prime 20347 :=
  cert 3 (addP p2 (addP p3 (addP p3391 nilP))) (by decide +kernel)
private theorem p20743 : Nat.Prime 20743 :=
  cert 5 (addP p2 (addP p3 (addP p3457 nilP))) (by decide +kernel)
private theorem p21727 : Nat.Prime 21727 :=
  cert 3 (addP p2 (addP p3 (addP p3 (addP p17 (addP p71 nilP))))) (by decide +kernel)
private theorem p22039 : Nat.Prime 22039 :=
  cert 6 (addP p2 (addP p3 (addP p3673 nilP))) (by decide +kernel)
private theorem p23371 : Nat.Prime 23371 :=
  cert 2 (addP p2 (addP p3 (addP p5 (addP p19 (addP p41 nilP))))) (by decide +kernel)
private theorem p23663 : Nat.Prime 23663 :=
  cert 5 (addP p2 (addP p11831 nilP)) (by decide +kernel)
private theorem p24337 : Nat.Prime 24337 :=
  cert 5 (addP p2 (addP p2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p13 (addP p13 nilP)))))))) (by decide +kernel)
private theorem p24527 : Nat.Prime 24527 :=
  cert 5 (addP p2 (addP p12263 nilP)) (by decide +kernel)
private theorem p25603 : Nat.Prime 25603 :=
  cert 2 (addP p2 (addP p3 (addP p17 (addP p251 nilP)))) (by decide +kernel)
private theorem p26861 : Nat.Prime 26861 :=
  cert 2 (addP p2 (addP p2 (addP p5 (addP p17 (addP p79 nilP))))) (by decide +kernel)
private theorem p27031 : Nat.Prime 27031 :=
  cert 6 (addP p2 (addP p3 (addP p5 (addP p17 (addP p53 nilP))))) (by decide +kernel)
private theorem p28019 : Nat.Prime 28019 :=
  cert 2 (addP p2 (addP p14009 nilP)) (by decide +kernel)
private theorem p29137 : Nat.Prime 29137 :=
  cert 5 (addP p2 (addP p2 (addP p2 (addP p2 (addP p3 (addP p607 nilP)))))) (by decide +kernel)
private theorem p29383 : Nat.Prime 29383 :=
  cert 6 (addP p2 (addP p3 (addP p59 (addP p83 nilP)))) (by decide +kernel)
private theorem p30529 : Nat.Prime 30529 :=
  cert 13 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p53 nilP))))))))) (by decide +kernel)
private theorem p31247 : Nat.Prime 31247 :=
  cert 5 (addP p2 (addP p17 (addP p919 nilP))) (by decide +kernel)
private theorem p33893 : Nat.Prime 33893 :=
  cert 2 (addP p2 (addP p2 (addP p37 (addP p229 nilP)))) (by decide +kernel)
private theorem p34211 : Nat.Prime 34211 :=
  cert 2 (addP p2 (addP p5 (addP p11 (addP p311 nilP)))) (by decide +kernel)
private theorem p36037 : Nat.Prime 36037 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p7 (addP p11 (addP p13 nilP))))))) (by decide +kernel)
private theorem p37831 : Nat.Prime 37831 :=
  cert 3 (addP p2 (addP p3 (addP p5 (addP p13 (addP p97 nilP))))) (by decide +kernel)
private theorem p38239 : Nat.Prime 38239 :=
  cert 13 (addP p2 (addP p3 (addP p6373 nilP))) (by decide +kernel)
private theorem p38953 : Nat.Prime 38953 :=
  cert 5 (addP p2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p541 nilP)))))) (by decide +kernel)
private theorem p39227 : Nat.Prime 39227 :=
  cert 2 (addP p2 (addP p11 (addP p1783 nilP))) (by decide +kernel)
private theorem p39511 : Nat.Prime 39511 :=
  cert 3 (addP p2 (addP p3 (addP p3 (addP p5 (addP p439 nilP))))) (by decide +kernel)
private theorem p53591 : Nat.Prime 53591 :=
  cert 13 (addP p2 (addP p5 (addP p23 (addP p233 nilP)))) (by decide +kernel)
private theorem p53861 : Nat.Prime 53861 :=
  cert 2 (addP p2 (addP p2 (addP p5 (addP p2693 nilP)))) (by decide +kernel)
private theorem p55147 : Nat.Prime 55147 :=
  cert 5 (addP p2 (addP p3 (addP p7 (addP p13 (addP p101 nilP))))) (by decide +kernel)
private theorem p56039 : Nat.Prime 56039 :=
  cert 7 (addP p2 (addP p28019 nilP)) (by decide +kernel)
private theorem p56053 : Nat.Prime 56053 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p3 (addP p3 (addP p173 nilP))))))) (by decide +kernel)
private theorem p59183 : Nat.Prime 59183 :=
  cert 5 (addP p2 (addP p127 (addP p233 nilP))) (by decide +kernel)
private theorem p71549 : Nat.Prime 71549 :=
  cert 2 (addP p2 (addP p2 (addP p31 (addP p577 nilP)))) (by decide +kernel)
private theorem p71879 : Nat.Prime 71879 :=
  cert 11 (addP p2 (addP p83 (addP p433 nilP))) (by decide +kernel)
private theorem p74531 : Nat.Prime 74531 :=
  cert 2 (addP p2 (addP p5 (addP p29 (addP p257 nilP)))) (by decide +kernel)
private theorem p75557 : Nat.Prime 75557 :=
  cert 2 (addP p2 (addP p2 (addP p13 (addP p1453 nilP)))) (by decide +kernel)
private theorem p78259 : Nat.Prime 78259 :=
  cert 2 (addP p2 (addP p3 (addP p13043 nilP))) (by decide +kernel)
private theorem p84223 : Nat.Prime 84223 :=
  cert 6 (addP p2 (addP p3 (addP p3 (addP p4679 nilP)))) (by decide +kernel)
private theorem p85213 : Nat.Prime 85213 :=
  cert 6 (addP p2 (addP p2 (addP p3 (addP p3 (addP p3 (addP p3 (addP p263 nilP))))))) (by decide +kernel)
private theorem p86573 : Nat.Prime 86573 :=
  cert 2 (addP p2 (addP p2 (addP p23 (addP p941 nilP)))) (by decide +kernel)
private theorem p87797 : Nat.Prime 87797 :=
  cert 2 (addP p2 (addP p2 (addP p47 (addP p467 nilP)))) (by decide +kernel)
private theorem p88037 : Nat.Prime 88037 :=
  cert 2 (addP p2 (addP p2 (addP p13 (addP p1693 nilP)))) (by decide +kernel)
private theorem p89107 : Nat.Prime 89107 :=
  cert 2 (addP p2 (addP p3 (addP p14851 nilP))) (by decide +kernel)
private theorem p110059 : Nat.Prime 110059 :=
  cert 10 (addP p2 (addP p3 (addP p13 (addP p17 (addP p83 nilP))))) (by decide +kernel)
private theorem p114157 : Nat.Prime 114157 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p3 (addP p7 (addP p151 nilP))))))) (by decide +kernel)
private theorem p114847 : Nat.Prime 114847 :=
  cert 6 (addP p2 (addP p3 (addP p19141 nilP))) (by decide +kernel)
private theorem p119981 : Nat.Prime 119981 :=
  cert 2 (addP p2 (addP p2 (addP p5 (addP p7 (addP p857 nilP))))) (by decide +kernel)
private theorem p125113 : Nat.Prime 125113 :=
  cert 5 (addP p2 (addP p2 (addP p2 (addP p3 (addP p13 (addP p401 nilP)))))) (by decide +kernel)
private theorem p128761 : Nat.Prime 128761 :=
  cert 14 (addP p2 (addP p2 (addP p2 (addP p3 (addP p5 (addP p29 (addP p37 nilP))))))) (by decide +kernel)
private theorem p132103 : Nat.Prime 132103 :=
  cert 3 (addP p2 (addP p3 (addP p3 (addP p41 (addP p179 nilP))))) (by decide +kernel)
private theorem p135511 : Nat.Prime 135511 :=
  cert 3 (addP p2 (addP p3 (addP p5 (addP p4517 nilP)))) (by decide +kernel)
private theorem p141761 : Nat.Prime 141761 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p5 (addP p443 nilP)))))))) (by decide +kernel)
private theorem p152111 : Nat.Prime 152111 :=
  cert 7 (addP p2 (addP p5 (addP p7 (addP p41 (addP p53 nilP))))) (by decide +kernel)
private theorem p161167 : Nat.Prime 161167 :=
  cert 3 (addP p2 (addP p3 (addP p26861 nilP))) (by decide +kernel)
private theorem p175979 : Nat.Prime 175979 :=
  cert 2 (addP p2 (addP p11 (addP p19 (addP p421 nilP)))) (by decide +kernel)
private theorem p176299 : Nat.Prime 176299 :=
  cert 2 (addP p2 (addP p3 (addP p29383 nilP))) (by decide +kernel)
private theorem p182011 : Nat.Prime 182011 :=
  cert 3 (addP p2 (addP p3 (addP p5 (addP p6067 nilP)))) (by decide +kernel)
private theorem p187123 : Nat.Prime 187123 :=
  cert 2 (addP p2 (addP p3 (addP p13 (addP p2399 nilP)))) (by decide +kernel)
private theorem p192383 : Nat.Prime 192383 :=
  cert 5 (addP p2 (addP p43 (addP p2237 nilP))) (by decide +kernel)
private theorem p196139 : Nat.Prime 196139 :=
  cert 2 (addP p2 (addP p281 (addP p349 nilP))) (by decide +kernel)
private theorem p199211 : Nat.Prime 199211 :=
  cert 2 (addP p2 (addP p5 (addP p11 (addP p1811 nilP)))) (by decide +kernel)
private theorem p211151 : Nat.Prime 211151 :=
  cert 13 (addP p2 (addP p5 (addP p5 (addP p41 (addP p103 nilP))))) (by decide +kernel)
private theorem p211643 : Nat.Prime 211643 :=
  cert 2 (addP p2 (addP p29 (addP p41 (addP p89 nilP)))) (by decide +kernel)
private theorem p217271 : Nat.Prime 217271 :=
  cert 13 (addP p2 (addP p5 (addP p21727 nilP))) (by decide +kernel)
private theorem p218797 : Nat.Prime 218797 :=
  cert 5 (addP p2 (addP p2 (addP p3 (addP p18233 nilP)))) (by decide +kernel)
private theorem p239963 : Nat.Prime 239963 :=
  cert 2 (addP p2 (addP p119981 nilP)) (by decide +kernel)
private theorem p311099 : Nat.Prime 311099 :=
  cert 2 (addP p2 (addP p23 (addP p6763 nilP))) (by decide +kernel)
private theorem p313037 : Nat.Prime 313037 :=
  cert 2 (addP p2 (addP p2 (addP p78259 nilP))) (by decide +kernel)
private theorem p327193 : Nat.Prime 327193 :=
  cert 5 (addP p2 (addP p2 (addP p2 (addP p3 (addP p13633 nilP))))) (by decide +kernel)
private theorem p351959 : Nat.Prime 351959 :=
  cert 11 (addP p2 (addP p175979 nilP)) (by decide +kernel)
private theorem p354169 : Nat.Prime 354169 :=
  cert 11 (addP p2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p4919 nilP)))))) (by decide +kernel)
private theorem p354421 : Nat.Prime 354421 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p5 (addP p11 (addP p179 nilP))))))) (by decide +kernel)
private theorem p390223 : Nat.Prime 390223 :=
  cert 7 (addP p2 (addP p3 (addP p3 (addP p7 (addP p19 (addP p163 nilP)))))) (by decide +kernel)
private theorem p392279 : Nat.Prime 392279 :=
  cert 19 (addP p2 (addP p196139 nilP)) (by decide +kernel)
private theorem p395111 : Nat.Prime 395111 :=
  cert 13 (addP p2 (addP p5 (addP p39511 nilP))) (by decide +kernel)
private theorem p398423 : Nat.Prime 398423 :=
  cert 5 (addP p2 (addP p199211 nilP)) (by decide +kernel)
private theorem p404539 : Nat.Prime 404539 :=
  cert 2 (addP p2 (addP p3 (addP p191 (addP p353 nilP)))) (by decide +kernel)
private theorem p406717 : Nat.Prime 406717 :=
  cert 6 (addP p2 (addP p2 (addP p3 (addP p33893 nilP)))) (by decide +kernel)
private theorem p422911 : Nat.Prime 422911 :=
  cert 3 (addP p2 (addP p3 (addP p3 (addP p5 (addP p37 (addP p127 nilP)))))) (by decide +kernel)
private theorem p488051 : Nat.Prime 488051 :=
  cert 2 (addP p2 (addP p5 (addP p5 (addP p43 (addP p227 nilP))))) (by decide +kernel)
private theorem p493777 : Nat.Prime 493777 :=
  cert 5 (addP p2 (addP p2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p3 (addP p3 (addP p3 (addP p127 nilP)))))))))) (by decide +kernel)
private theorem p515351 : Nat.Prime 515351 :=
  cert 7 (addP p2 (addP p5 (addP p5 (addP p11 (addP p937 nilP))))) (by decide +kernel)
private theorem p555143 : Nat.Prime 555143 :=
  cert 5 (addP p2 (addP p7 (addP p19 (addP p2087 nilP)))) (by decide +kernel)
private theorem p569717 : Nat.Prime 569717 :=
  cert 2 (addP p2 (addP p2 (addP p7 (addP p20347 nilP)))) (by decide +kernel)
private theorem p574817 : Nat.Prime 574817 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p11 (addP p23 (addP p71 nilP)))))))) (by decide +kernel)
private theorem p639907 : Nat.Prime 639907 :=
  cert 2 (addP p2 (addP p3 (addP p23 (addP p4637 nilP)))) (by decide +kernel)
private theorem p644669 : Nat.Prime 644669 :=
  cert 2 (addP p2 (addP p2 (addP p161167 nilP))) (by decide +kernel)
private theorem p665207 : Nat.Prime 665207 :=
  cert 5 (addP p2 (addP p23 (addP p14461 nilP))) (by decide +kernel)
private theorem p772567 : Nat.Prime 772567 :=
  cert 3 (addP p2 (addP p3 (addP p128761 nilP))) (by decide +kernel)
private theorem p834221 : Nat.Prime 834221 :=
  cert 2 (addP p2 (addP p2 (addP p5 (addP p53 (addP p787 nilP))))) (by decide +kernel)
private theorem p842161 : Nat.Prime 842161 :=
  cert 13 (addP p2 (addP p2 (addP p2 (addP p2 (addP p3 (addP p5 (addP p11 (addP p11 (addP p29 nilP))))))))) (by decide +kernel)
private theorem p890797 : Nat.Prime 890797 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p19 (addP p3907 nilP))))) (by decide +kernel)
private theorem p910747 : Nat.Prime 910747 :=
  cert 2 (addP p2 (addP p3 (addP p3 (addP p19 (addP p2663 nilP))))) (by decide +kernel)
private theorem p1026677 : Nat.Prime 1026677 :=
  cert 3 (addP p2 (addP p2 (addP p7 (addP p37 (addP p991 nilP))))) (by decide +kernel)
private theorem p1100591 : Nat.Prime 1100591 :=
  cert 7 (addP p2 (addP p5 (addP p110059 nilP))) (by decide +kernel)
private theorem p1210241 : Nat.Prime 1210241 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p5 (addP p31 (addP p61 nilP)))))))))) (by decide +kernel)
private theorem p1244393 : Nat.Prime 1244393 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p23 (addP p6763 nilP))))) (by decide +kernel)
private theorem p1442003 : Nat.Prime 1442003 :=
  cert 2 (addP p2 (addP p97 (addP p7433 nilP))) (by decide +kernel)
private theorem p1554193 : Nat.Prime 1554193 :=
  cert 5 (addP p2 (addP p2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p43 (addP p251 nilP)))))))) (by decide +kernel)
private theorem p1653409 : Nat.Prime 1653409 :=
  cert 11 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p5741 nilP)))))))) (by decide +kernel)
private theorem p1826893 : Nat.Prime 1826893 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p31 (addP p1637 nilP)))))) (by decide +kernel)
private theorem p2124797 : Nat.Prime 2124797 :=
  cert 2 (addP p2 (addP p2 (addP p17 (addP p31247 nilP)))) (by decide +kernel)
private theorem p2147461 : Nat.Prime 2147461 :=
  cert 6 (addP p2 (addP p2 (addP p3 (addP p5 (addP p7 (addP p5113 nilP)))))) (by decide +kernel)
private theorem p2390539 : Nat.Prime 2390539 :=
  cert 2 (addP p2 (addP p3 (addP p398423 nilP))) (by decide +kernel)
private theorem p2504297 : Nat.Prime 2504297 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p313037 nilP)))) (by decide +kernel)
private theorem p2588983 : Nat.Prime 2588983 :=
  cert 3 (addP p2 (addP p3 (addP p11 (addP p39227 nilP)))) (by decide +kernel)
private theorem p2616869 : Nat.Prime 2616869 :=
  cert 2 (addP p2 (addP p2 (addP p307 (addP p2131 nilP)))) (by decide +kernel)
private theorem p2676731 : Nat.Prime 2676731 :=
  cert 6 (addP p2 (addP p5 (addP p7 (addP p38239 nilP)))) (by decide +kernel)
private theorem p2693363 : Nat.Prime 2693363 :=
  cert 2 (addP p2 (addP p7 (addP p192383 nilP))) (by decide +kernel)
private theorem p2977939 : Nat.Prime 2977939 :=
  cert 10 (addP p2 (addP p3 (addP p3 (addP p3 (addP p55147 nilP))))) (by decide +kernel)
private theorem p3092107 : Nat.Prime 3092107 :=
  cert 2 (addP p2 (addP p3 (addP p515351 nilP))) (by decide +kernel)
private theorem p3196397 : Nat.Prime 3196397 :=
  cert 3 (addP p2 (addP p2 (addP p7 (addP p114157 nilP)))) (by decide +kernel)
private theorem p3358507 : Nat.Prime 3358507 :=
  cert 2 (addP p2 (addP p3 (addP p23 (addP p24337 nilP)))) (by decide +kernel)
private theorem p4023401 : Nat.Prime 4023401 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p5 (addP p5 (addP p20117 nilP)))))) (by decide +kernel)
private theorem p5234653 : Nat.Prime 5234653 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p3 (addP p19 (addP p2551 nilP))))))) (by decide +kernel)
private theorem p5314493 : Nat.Prime 5314493 :=
  cert 2 (addP p2 (addP p2 (addP p71 (addP p18713 nilP)))) (by decide +kernel)
private theorem p5353463 : Nat.Prime 5353463 :=
  cert 5 (addP p2 (addP p2676731 nilP)) (by decide +kernel)
private theorem p5592469 : Nat.Prime 5592469 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p7 (addP p7 (addP p9511 nilP)))))) (by decide +kernel)
private theorem p5613691 : Nat.Prime 5613691 :=
  cert 2 (addP p2 (addP p3 (addP p5 (addP p187123 nilP)))) (by decide +kernel)
private theorem p5862973 : Nat.Prime 5862973 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p311 (addP p1571 nilP))))) (by decide +kernel)
private theorem p6216773 : Nat.Prime 6216773 :=
  cert 2 (addP p2 (addP p2 (addP p1554193 nilP))) (by decide +kernel)
private theorem p6221981 : Nat.Prime 6221981 :=
  cert 2 (addP p2 (addP p2 (addP p5 (addP p311099 nilP)))) (by decide +kernel)
private theorem p6874061 : Nat.Prime 6874061 :=
  cert 2 (addP p2 (addP p2 (addP p5 (addP p41 (addP p83 (addP p101 nilP)))))) (by decide +kernel)
private theorem p7157893 : Nat.Prime 7157893 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p7 (addP p85213 nilP))))) (by decide +kernel)
private theorem p7357699 : Nat.Prime 7357699 :=
  cert 2 (addP p2 (addP p3 (addP p3 (addP p61 (addP p6701 nilP))))) (by decide +kernel)
private theorem p8820961 : Nat.Prime 8820961 :=
  cert 19 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p3 (addP p5 (addP p17 (addP p23 (addP p47 nilP)))))))))) (by decide +kernel)
private theorem p10886999 : Nat.Prime 10886999 :=
  cert 7 (addP p2 (addP p43 (addP p71 (addP p1783 nilP)))) (by decide +kernel)
private theorem p10982273 : Nat.Prime 10982273 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p7 (addP p7 (addP p17 (addP p103 nilP))))))))))) (by decide +kernel)
private theorem p11754569 : Nat.Prime 11754569 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p7 (addP p79 (addP p2657 nilP)))))) (by decide +kernel)
private theorem p13092559 : Nat.Prime 13092559 :=
  cert 3 (addP p2 (addP p3 (addP p19 (addP p114847 nilP)))) (by decide +kernel)
private theorem p14338409 : Nat.Prime 14338409 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p7 (addP p53 (addP p4831 nilP)))))) (by decide +kernel)
private theorem p15025783 : Nat.Prime 15025783 :=
  cert 3 (addP p2 (addP p3 (addP p2504297 nilP))) (by decide +kernel)
private theorem p19826839 : Nat.Prime 19826839 :=
  cert 6 (addP p2 (addP p3 (addP p3 (addP p173 (addP p6367 nilP))))) (by decide +kernel)
private theorem p23451893 : Nat.Prime 23451893 :=
  cert 2 (addP p2 (addP p2 (addP p5862973 nilP))) (by decide +kernel)
private theorem p25388929 : Nat.Prime 25388929 :=
  cert 14 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p22039 nilP)))))))))) (by decide +kernel)
private theorem p28676819 : Nat.Prime 28676819 :=
  cert 2 (addP p2 (addP p14338409 nilP)) (by decide +kernel)
private theorem p32120779 : Nat.Prime 32120779 :=
  cert 2 (addP p2 (addP p3 (addP p5353463 nilP))) (by decide +kernel)
private theorem p35356463 : Nat.Prime 35356463 :=
  cert 5 (addP p2 (addP p2399 (addP p7369 nilP))) (by decide +kernel)
private theorem p37300639 : Nat.Prime 37300639 :=
  cert 3 (addP p2 (addP p3 (addP p6216773 nilP))) (by decide +kernel)
private theorem p38222309 : Nat.Prime 38222309 :=
  cert 2 (addP p2 (addP p2 (addP p313 (addP p30529 nilP)))) (by decide +kernel)
private theorem p41905189 : Nat.Prime 41905189 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p3 (addP p3 (addP p13 (addP p9949 nilP)))))))) (by decide +kernel)
private theorem p49972331 : Nat.Prime 49972331 :=
  cert 2 (addP p2 (addP p5 (addP p23 (addP p217271 nilP)))) (by decide +kernel)
private theorem p51666227 : Nat.Prime 51666227 :=
  cert 2 (addP p2 (addP p29 (addP p890797 nilP))) (by decide +kernel)
private theorem p52444783 : Nat.Prime 52444783 :=
  cert 6 (addP p2 (addP p3 (addP p3 (addP p13 (addP p79 (addP p2837 nilP)))))) (by decide +kernel)
private theorem p69804967 : Nat.Prime 69804967 :=
  cert 3 (addP p2 (addP p3 (addP p7 (addP p11 (addP p139 (addP p1087 nilP)))))) (by decide +kernel)
private theorem p73875887 : Nat.Prime 73875887 :=
  cert 5 (addP p2 (addP p7 (addP p223 (addP p23663 nilP)))) (by decide +kernel)
private theorem p77868163 : Nat.Prime 77868163 :=
  cert 3 (addP p2 (addP p3 (addP p3 (addP p3 (addP p1442003 nilP))))) (by decide +kernel)
private theorem p78982313 : Nat.Prime 78982313 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p29 (addP p61 (addP p5581 nilP)))))) (by decide +kernel)
private theorem p91614041 : Nat.Prime 91614041 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p5 (addP p7 (addP p327193 nilP)))))) (by decide +kernel)
private theorem p94832893 : Nat.Prime 94832893 :=
  cert 5 (addP p2 (addP p2 (addP p3 (addP p3 (addP p7 (addP p11 (addP p34211 nilP))))))) (by decide +kernel)
private theorem p128652637 : Nat.Prime 128652637 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p7 (addP p7 (addP p218797 nilP)))))) (by decide +kernel)
private theorem p152889239 : Nat.Prime 152889239 :=
  cert 17 (addP p2 (addP p19 (addP p4023401 nilP))) (by decide +kernel)
private theorem p162844771 : Nat.Prime 162844771 :=
  cert 2 (addP p2 (addP p3 (addP p5 (addP p11 (addP p37 (addP p13337 nilP)))))) (by decide +kernel)
private theorem p169096567 : Nat.Prime 169096567 :=
  cert 3 (addP p2 (addP p3 (addP p373 (addP p75557 nilP)))) (by decide +kernel)
private theorem p181099981 : Nat.Prime 181099981 :=
  cert 10 (addP p2 (addP p2 (addP p3 (addP p3 (addP p5 (addP p17 (addP p59183 nilP))))))) (by decide +kernel)
private theorem p185669611 : Nat.Prime 185669611 :=
  cert 10 (addP p2 (addP p3 (addP p5 (addP p7 (addP p107 (addP p8263 nilP)))))) (by decide +kernel)
private theorem p216524383 : Nat.Prime 216524383 :=
  cert 3 (addP p2 (addP p3 (addP p29 (addP p1244393 nilP)))) (by decide +kernel)
private theorem p279219869 : Nat.Prime 279219869 :=
  cert 2 (addP p2 (addP p2 (addP p69804967 nilP))) (by decide +kernel)
private theorem p297736331 : Nat.Prime 297736331 :=
  cert 2 (addP p2 (addP p5 (addP p29 (addP p1026677 nilP)))) (by decide +kernel)
private theorem p305778479 : Nat.Prime 305778479 :=
  cert 13 (addP p2 (addP p152889239 nilP)) (by decide +kernel)
private theorem p329263079 : Nat.Prime 329263079 :=
  cert 17 (addP p2 (addP p23 (addP p7157893 nilP))) (by decide +kernel)
private theorem p395917783 : Nat.Prime 395917783 :=
  cert 3 (addP p2 (addP p3 (addP p13 (addP p19 (addP p463 (addP p577 nilP)))))) (by decide +kernel)
private theorem p457000723 : Nat.Prime 457000723 :=
  cert 5 (addP p2 (addP p3 (addP p3 (addP p25388929 nilP)))) (by decide +kernel)
private theorem p482795429 : Nat.Prime 482795429 :=
  cert 2 (addP p2 (addP p2 (addP p73 (addP p1653409 nilP)))) (by decide +kernel)
private theorem p599667973 : Nat.Prime 599667973 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p49972331 nilP)))) (by decide +kernel)
private theorem p668033801 : Nat.Prime 668033801 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p5 (addP p5 (addP p7 (addP p83 (addP p5749 nilP)))))))) (by decide +kernel)
private theorem p1148484367 : Nat.Prime 1148484367 :=
  cert 5 (addP p2 (addP p3 (addP p3 (addP p3 (addP p37 (addP p574817 nilP)))))) (by decide +kernel)
private theorem p1724262679 : Nat.Prime 1724262679 :=
  cert 3 (addP p2 (addP p3 (addP p3 (addP p37 (addP p2588983 nilP))))) (by decide +kernel)
private theorem p2014234507 : Nat.Prime 2014234507 :=
  cert 2 (addP p2 (addP p3 (addP p3 (addP p3 (addP p37300639 nilP))))) (by decide +kernel)
private theorem p2243306447 : Nat.Prime 2243306447 :=
  cert 5 (addP p2 (addP p3167 (addP p354169 nilP))) (by decide +kernel)
private theorem p4630879763 : Nat.Prime 4630879763 :=
  cert 2 (addP p2 (addP p5693 (addP p406717 nilP))) (by decide +kernel)
private theorem p4783555087 : Nat.Prime 4783555087 :=
  cert 3 (addP p2 (addP p3 (addP p3767 (addP p211643 nilP)))) (by decide +kernel)
private theorem p5472939191 : Nat.Prime 5472939191 :=
  cert 11 (addP p2 (addP p5 (addP p15187 (addP p36037 nilP)))) (by decide +kernel)
private theorem p7794877789 : Nat.Prime 7794877789 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p216524383 nilP))))) (by decide +kernel)
private theorem p9021859783 : Nat.Prime 9021859783 :=
  cert 3 (addP p2 (addP p3 (addP p13 (addP p127 (addP p910747 nilP))))) (by decide +kernel)
private theorem p10052064661 : Nat.Prime 10052064661 :=
  cert 6 (addP p2 (addP p2 (addP p3 (addP p5 (addP p11 (addP p173 (addP p88037 nilP))))))) (by decide +kernel)
private theorem p12202767359 : Nat.Prime 12202767359 :=
  cert 17 (addP p2 (addP p1091 (addP p5592469 nilP))) (by decide +kernel)
private theorem p15121022563 : Nat.Prime 15121022563 :=
  cert 2 (addP p2 (addP p3 (addP p3 (addP p59 (addP p199 (addP p71549 nilP)))))) (by decide +kernel)
private theorem p17090735219 : Nat.Prime 17090735219 :=
  cert 2 (addP p2 (addP p431 (addP p19826839 nilP))) (by decide +kernel)
private theorem p18173412083 : Nat.Prime 18173412083 :=
  cert 2 (addP p2 (addP p7 (addP p103 (addP p761 (addP p16561 nilP))))) (by decide +kernel)
private theorem p20981915191 : Nat.Prime 20981915191 :=
  cert 3 (addP p2 (addP p3 (addP p3 (addP p3 (addP p3 (addP p3 (addP p5 (addP p521 (addP p16573 nilP))))))))) (by decide +kernel)
private theorem p24405534719 : Nat.Prime 24405534719 :=
  cert 11 (addP p2 (addP p12202767359 nilP)) (by decide +kernel)
private theorem p26130751489 : Nat.Prime 26130751489 :=
  cert 7 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p354421 nilP)))))))))))))))) (by decide +kernel)
private theorem p28964459317 : Nat.Prime 28964459317 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p13 (addP p185669611 nilP))))) (by decide +kernel)
private theorem p37105119941 : Nat.Prime 37105119941 :=
  cert 2 (addP p2 (addP p2 (addP p5 (addP p7 (addP p89 (addP p2977939 nilP)))))) (by decide +kernel)
private theorem p47524794503 : Nat.Prime 47524794503 :=
  cert 5 (addP p2 (addP p13007 (addP p1826893 nilP))) (by decide +kernel)
private theorem p86432640527 : Nat.Prime 86432640527 :=
  cert 5 (addP p2 (addP p683 (addP p6323 (addP p10007 nilP)))) (by decide +kernel)
private theorem p107408921927 : Nat.Prime 107408921927 :=
  cert 5 (addP p2 (addP p17 (addP p19 (addP p6151 (addP p27031 nilP))))) (by decide +kernel)
private theorem p109677035291 : Nat.Prime 109677035291 :=
  cert 2 (addP p2 (addP p5 (addP p3547 (addP p3092107 nilP)))) (by decide +kernel)
private theorem p127525428763 : Nat.Prime 127525428763 :=
  cert 2 (addP p2 (addP p3 (addP p29 (addP p1733 (addP p422911 nilP))))) (by decide +kernel)
private theorem p129151324567 : Nat.Prime 129151324567 :=
  cert 3 (addP p2 (addP p3 (addP p3 (addP p11 (addP p1321 (addP p493777 nilP)))))) (by decide +kernel)
private theorem p142412061509 : Nat.Prime 142412061509 :=
  cert 2 (addP p2 (addP p2 (addP p31 (addP p1148484367 nilP)))) (by decide +kernel)
private theorem p172553744917 : Nat.Prime 172553744917 :=
  cert 6 (addP p2 (addP p2 (addP p3 (addP p3 (addP p7 (addP p31 (addP p163 (addP p135511 nilP)))))))) (by decide +kernel)
private theorem p265046594243 : Nat.Prime 265046594243 :=
  cert 2 (addP p2 (addP p37 (addP p4253 (addP p842161 nilP)))) (by decide +kernel)
private theorem p379545877031 : Nat.Prime 379545877031 :=
  cert 17 (addP p2 (addP p5 (addP p15877 (addP p2390539 nilP)))) (by decide +kernel)
private theorem p472349735827 : Nat.Prime 472349735827 :=
  cert 2 (addP p2 (addP p3 (addP p17 (addP p4630879763 nilP)))) (by decide +kernel)
private theorem p484517670211 : Nat.Prime 484517670211 :=
  cert 2 (addP p2 (addP p3 (addP p3 (addP p5 (addP p7 (addP p137 (addP p5613691 nilP))))))) (by decide +kernel)
private theorem p530093188487 : Nat.Prime 530093188487 :=
  cert 5 (addP p2 (addP p265046594243 nilP)) (by decide +kernel)
private theorem p654894504701 : Nat.Prime 654894504701 :=
  cert 2 (addP p2 (addP p2 (addP p5 (addP p5 (addP p41 (addP p151 (addP p997 (addP p1061 nilP)))))))) (by decide +kernel)
private theorem p765152572579 : Nat.Prime 765152572579 :=
  cert 2 (addP p2 (addP p3 (addP p127525428763 nilP))) (by decide +kernel)
private theorem p798209597261 : Nat.Prime 798209597261 :=
  cert 2 (addP p2 (addP p2 (addP p5 (addP p761 (addP p52444783 nilP))))) (by decide +kernel)
private theorem p1654511730847 : Nat.Prime 1654511730847 :=
  cert 10 (addP p2 (addP p3 (addP p13 (addP p67 (addP p17033 (addP p18587 nilP)))))) (by decide +kernel)
private theorem p2165246347921 : Nat.Prime 2165246347921 :=
  cert 14 (addP p2 (addP p2 (addP p2 (addP p2 (addP p3 (addP p5 (addP p9021859783 nilP))))))) (by decide +kernel)
private theorem p2484907418527 : Nat.Prime 2484907418527 :=
  cert 3 (addP p2 (addP p3 (addP p13 (addP p107 (addP p297736331 nilP))))) (by decide +kernel)
private theorem p3414932476931 : Nat.Prime 3414932476931 :=
  cert 2 (addP p2 (addP p5 (addP p13 (addP p277 (addP p94832893 nilP))))) (by decide +kernel)
private theorem p6445734457693 : Nat.Prime 6445734457693 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p488051 (addP p1100591 nilP))))) (by decide +kernel)
private theorem p7124183028673 : Nat.Prime 7124183028673 :=
  cert 11 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p3 (addP p37105119941 nilP)))))))) (by decide +kernel)
private theorem p7604210637437 : Nat.Prime 7604210637437 :=
  cert 2 (addP p2 (addP p2 (addP p7 (addP p20743 (addP p13092559 nilP))))) (by decide +kernel)
private theorem p7774637808841 : Nat.Prime 7774637808841 :=
  cert 11 (addP p2 (addP p2 (addP p2 (addP p3 (addP p5 (addP p7 (addP p47 (addP p1117 (addP p176299 nilP))))))))) (by decide +kernel)
private theorem p20489594861587 : Nat.Prime 20489594861587 :=
  cert 5 (addP p2 (addP p3 (addP p3414932476931 nilP))) (by decide +kernel)
private theorem p22825006187453 : Nat.Prime 22825006187453 :=
  cert 2 (addP p2 (addP p2 (addP p7 (addP p107 (addP p193 (addP p4091 (addP p9649 nilP))))))) (by decide +kernel)
private theorem p47043900204649 : Nat.Prime 47043900204649 :=
  cert 11 (addP p2 (addP p2 (addP p2 (addP p3 (addP p12037 (addP p162844771 nilP)))))) (by decide +kernel)
private theorem p61403426737787 : Nat.Prime 61403426737787 :=
  cert 2 (addP p2 (addP p7 (addP p7 (addP p47 (addP p83 (addP p251 (addP p639907 nilP))))))) (by decide +kernel)
private theorem p61490809864493 : Nat.Prime 61490809864493 :=
  cert 2 (addP p2 (addP p2 (addP p29 (addP p530093188487 nilP)))) (by decide +kernel)
private theorem p106221324327043 : Nat.Prime 106221324327043 :=
  cert 2 (addP p2 (addP p3 (addP p509 (addP p3943 (addP p8820961 nilP))))) (by decide +kernel)
private theorem p214180083225907 : Nat.Prime 214180083225907 :=
  cert 2 (addP p2 (addP p3 (addP p7 (addP p59 (addP p86432640527 nilP))))) (by decide +kernel)
private theorem p706186713927161 : Nat.Prime 706186713927161 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p5 (addP p19 (addP p739 (addP p2207 (addP p569717 nilP)))))))) (by decide +kernel)
private theorem p764991854528599 : Nat.Prime 764991854528599 :=
  cert 3 (addP p2 (addP p3 (addP p3 (addP p127 (addP p1979 (addP p169096567 nilP)))))) (by decide +kernel)
private theorem p1984901468965673 : Nat.Prime 1984901468965673 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p3358507 (addP p73875887 nilP))))) (by decide +kernel)
private theorem p2239095688946209 : Nat.Prime 2239095688946209 :=
  cert 13 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p7774637808841 nilP)))))))) (by decide +kernel)
private theorem p2557250434625111 : Nat.Prime 2557250434625111 :=
  cert 7 (addP p2 (addP p5 (addP p7 (addP p6874061 (addP p5314493 nilP))))) (by decide +kernel)
private theorem p2878966112987623 : Nat.Prime 2878966112987623 :=
  cert 5 (addP p2 (addP p3 (addP p7 (addP p23 (addP p6173 (addP p482795429 nilP)))))) (by decide +kernel)
private theorem p3502175308351763 : Nat.Prime 3502175308351763 :=
  cert 2 (addP p2 (addP p7 (addP p17 (addP p137 (addP p107408921927 nilP))))) (by decide +kernel)
private theorem p4385959887654277 : Nat.Prime 4385959887654277 :=
  cert 6 (addP p2 (addP p2 (addP p3 (addP p211 (addP p2593 (addP p668033801 nilP)))))) (by decide +kernel)
private theorem p7130379011832277 : Nat.Prime 7130379011832277 :=
  cert 7 (addP p2 (addP p2 (addP p3 (addP p29 (addP p20489594861587 nilP))))) (by decide +kernel)
private theorem p11571176139926369 : Nat.Prime 11571176139926369 :=
  cert 6 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p7 (addP p7 (addP p97 (addP p107 (addP p2963 (addP p239963 nilP))))))))))) (by decide +kernel)
private theorem p17070152633104787 : Nat.Prime 17070152633104787 :=
  cert 2 (addP p2 (addP p139 (addP p61403426737787 nilP))) (by decide +kernel)
private theorem p68292418512859379 : Nat.Prime 68292418512859379 :=
  cert 2 (addP p2 (addP p4793 (addP p7124183028673 nilP))) (by decide +kernel)
private theorem p118805290224405347 : Nat.Prime 118805290224405347 :=
  cert 2 (addP p2 (addP p23 (addP p53 (addP p773 (addP p12043 (addP p5234653 nilP)))))) (by decide +kernel)
private theorem p136584837025718759 : Nat.Prime 136584837025718759 :=
  cert 13 (addP p2 (addP p68292418512859379 nilP)) (by decide +kernel)
private theorem p665542913439881131 : Nat.Prime 665542913439881131 :=
  cert 2 (addP p2 (addP p3 (addP p5 (addP p29 (addP p764991854528599 nilP))))) (by decide +kernel)
private theorem p745733169907082017 : Nat.Prime 745733169907082017 :=
  cert 5 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p3 (addP p11 (addP p706186713927161 nilP)))))))) (by decide +kernel)
private theorem p1184681942849322139 : Nat.Prime 1184681942849322139 :=
  cert 2 (addP p2 (addP p3 (addP p13 (addP p13 (addP p19 (addP p61490809864493 nilP)))))) (by decide +kernel)
private theorem p2188737948444607111 : Nat.Prime 2188737948444607111 :=
  cert 3 (addP p2 (addP p3 (addP p5 (addP p665207 (addP p109677035291 nilP))))) (by decide +kernel)
private theorem p4905700760140606577 : Nat.Prime 4905700760140606577 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p2 (addP p43 (addP p7130379011832277 nilP)))))) (by decide +kernel)
private theorem p15052399079579317171 : Nat.Prime 15052399079579317171 :=
  cert 3 (addP p2 (addP p3 (addP p3 (addP p5 (addP p11 (addP p13 (addP p29 (addP p7369 (addP p5472939191 nilP))))))))) (by decide +kernel)
private theorem p18859195588708261841 : Nat.Prime 18859195588708261841 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p2 (addP p5 (addP p23451893 (addP p10052064661 nilP))))))) (by decide +kernel)
private theorem p34111444502907771751 : Nat.Prime 34111444502907771751 :=
  cert 3 (addP p2 (addP p3 (addP p3 (addP p5 (addP p5 (addP p5 (addP p834221 (addP p18173412083 nilP)))))))) (by decide +kernel)
private theorem p42971429370069083461 : Nat.Prime 42971429370069083461 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p5 (addP p41905189 (addP p17090735219 nilP)))))) (by decide +kernel)
private theorem p74293952006276776049 : Nat.Prime 74293952006276776049 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p2 (addP p11 (addP p701 (addP p787 (addP p765152572579 nilP)))))))) (by decide +kernel)
private theorem p1709155812297362146411 : Nat.Prime 1709155812297362146411 :=
  cert 2 (addP p2 (addP p3 (addP p5 (addP p7 (addP p11 (addP p257 (addP p2878966112987623 nilP))))))) (by decide +kernel)
private theorem p1752059033783084973329 : Nat.Prime 1752059033783084973329 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p2 (addP p233 (addP p9901 (addP p9923 (addP p4783555087 nilP)))))))) (by decide +kernel)
private theorem p2709431834324277090781 : Nat.Prime 2709431834324277090781 :=
  cert 10 (addP p2 (addP p2 (addP p3 (addP p3 (addP p5 (addP p15052399079579317171 nilP)))))) (by decide +kernel)
private theorem p2757916597913336800379 : Nat.Prime 2757916597913336800379 :=
  cert 2 (addP p2 (addP p23 (addP p37 (addP p56053 (addP p87797 (addP p329263079 nilP)))))) (by decide +kernel)
private theorem p2783377952789175196127 : Nat.Prime 2783377952789175196127 :=
  cert 7 (addP p2 (addP p7 (addP p23 (addP p71 (addP p25603 (addP p404539 (addP p11754569 nilP))))))) (by decide +kernel)
private theorem p15942186593710412073109 : Nat.Prime 15942186593710412073109 :=
  cert 6 (addP p2 (addP p2 (addP p3 (addP p7 (addP p331 (addP p12829 (addP p74531 (addP p599667973 nilP)))))))) (by decide +kernel)
private theorem p18426861996030102587177 : Nat.Prime 18426861996030102587177 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p89 (addP p937 (addP p29137 (addP p2693363 (addP p351959 nilP)))))))) (by decide +kernel)
private theorem p84477299980699463087813 : Nat.Prime 84477299980699463087813 :=
  cert 2 (addP p2 (addP p2 (addP p17827 (addP p1184681942849322139 nilP)))) (by decide +kernel)
private theorem p1729588879095794320468643 : Nat.Prime 1729588879095794320468643 :=
  cert 2 (addP p2 (addP p395111 (addP p2188737948444607111 nilP))) (by decide +kernel)
private theorem p214109746313630902503885499 : Nat.Prime 214109746313630902503885499 :=
  cert 10 (addP p2 (addP p3 (addP p167 (addP p129151324567 (addP p1654511730847 nilP))))) (by decide +kernel)
private theorem p1836359346590924113867485089 : Nat.Prime 1836359346590924113867485089 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p23 (addP p53 (addP p2591 (addP p125113 (addP p84223 (addP p1724262679 nilP))))))))))) (by decide +kernel)
private theorem p6010120887976605056863248881 : Nat.Prime 6010120887976605056863248881 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p2 (addP p5 (addP p17 (addP p149 (addP p279219869 (addP p106221324327043 nilP))))))))) (by decide +kernel)
private theorem p24669473012761057365171086099 : Nat.Prime 24669473012761057365171086099 :=
  cert 2 (addP p2 (addP p13 (addP p555143 (addP p1709155812297362146411 nilP)))) (by decide +kernel)
private theorem p978142772793674235164010070459 : Nat.Prime 978142772793674235164010070459 :=
  cert 3 (addP p2 (addP p3 (addP p313 (addP p7357699 (addP p10982273 (addP p6445734457693 nilP)))))) (by decide +kernel)
private theorem p2871953817073444433129532783377 : Nat.Prime 2871953817073444433129532783377 :=
  cert 3 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2124797 (addP p84477299980699463087813 nilP)))))) (by decide +kernel)
private theorem p5409737320073016377938816536307 : Nat.Prime 5409737320073016377938816536307 :=
  cert 2 (addP p2 (addP p3 (addP p20981915191 (addP p42971429370069083461 nilP)))) (by decide +kernel)
private theorem p19557826514539650633067280349901 : Nat.Prime 19557826514539650633067280349901 :=
  cert 2 (addP p2 (addP p2 (addP p3 (addP p5 (addP p5 (addP p983 (addP p15121022563 (addP p4385959887654277 nilP)))))))) (by decide +kernel)
private theorem p124566401560463718019850873223401 : Nat.Prime 124566401560463718019850873223401 :=
  cert 17 (addP p2 (addP p2 (addP p2 (addP p5 (addP p5 (addP p7 (addP p13 (addP p19 (addP p113 (addP p173 (addP p18426861996030102587177 nilP))))))))))) (by decide +kernel)
private theorem p416124670779253515635705880317933 : Nat.Prime 416124670779253515635705880317933 :=
  cert 2 (addP p2 (addP p2 (addP p4217 (addP p24669473012761057365171086099 nilP)))) (by decide +kernel)
private theorem p15197100990376573598421806533254923 : Nat.Prime 15197100990376573598421806533254923 :=
  cert 2 (addP p2 (addP p61 (addP p124566401560463718019850873223401 nilP))) (by decide +kernel)

private theorem run1 : StartsRun 1 1 := by
  have h0 : shiftedOmega 1 = 1 :=
    value nilP rfl rfl
  have h1 : shiftedOmega 2 = 3 :=
    value (addP p2 nilP) rfl rfl
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro j hj
    interval_cases j
    · exact h0.trans h0.symm
  · exact Or.inl rfl
  · exact fun h => (by decide : 3 ≠ 1) (h1.symm.trans (h.trans h0))

private theorem run2 : StartsRun 2 4 := by
  have hLeft : shiftedOmega 3 = 4 :=
    value (addP p3 nilP) rfl rfl
  have h0 : shiftedOmega 4 = 6 :=
    value (addP p2 (addP p2 nilP)) rfl rfl
  have h1 : shiftedOmega 5 = 6 :=
    value (addP p5 nilP) rfl rfl
  have h2 : shiftedOmega 6 = 8 :=
    value (addP p2 (addP p3 nilP)) rfl rfl
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro j hj
    interval_cases j
    · exact h0.trans h0.symm
    · exact h1.trans h0.symm
  · exact Or.inr fun h => (by decide : 4 ≠ 6) (hLeft.symm.trans (h.trans h0))
  · exact fun h => (by decide : 8 ≠ 6) (h2.symm.trans (h.trans h0))

private theorem run3 : StartsRun 3 45 := by
  have hLeft : shiftedOmega 44 = 47 :=
    value (addP p2 (addP p2 (addP p11 nilP))) rfl rfl
  have h0 : shiftedOmega 45 = 48 :=
    value (addP p3 (addP p3 (addP p5 nilP))) rfl rfl
  have h1 : shiftedOmega 46 = 48 :=
    value (addP p2 (addP p23 nilP)) rfl rfl
  have h2 : shiftedOmega 47 = 48 :=
    value (addP p47 nilP) rfl rfl
  have h3 : shiftedOmega 48 = 53 :=
    value (addP p2 (addP p2 (addP p2 (addP p2 (addP p3 nilP))))) rfl rfl
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro j hj
    interval_cases j
    · exact h0.trans h0.symm
    · exact h1.trans h0.symm
    · exact h2.trans h0.symm
  · exact Or.inr fun h => (by decide : 47 ≠ 48) (hLeft.symm.trans (h.trans h0))
  · exact fun h => (by decide : 53 ≠ 48) (h3.symm.trans (h.trans h0))

private theorem run4 : StartsRun 4 104 := by
  have hLeft : shiftedOmega 103 = 104 :=
    value (addP p103 nilP) rfl rfl
  have h0 : shiftedOmega 104 = 108 :=
    value (addP p2 (addP p2 (addP p2 (addP p13 nilP)))) rfl rfl
  have h1 : shiftedOmega 105 = 108 :=
    value (addP p3 (addP p5 (addP p7 nilP))) rfl rfl
  have h2 : shiftedOmega 106 = 108 :=
    value (addP p2 (addP p53 nilP)) rfl rfl
  have h3 : shiftedOmega 107 = 108 :=
    value (addP p107 nilP) rfl rfl
  have h4 : shiftedOmega 108 = 113 :=
    value (addP p2 (addP p2 (addP p3 (addP p3 (addP p3 nilP))))) rfl rfl
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro j hj
    interval_cases j
    · exact h0.trans h0.symm
    · exact h1.trans h0.symm
    · exact h2.trans h0.symm
    · exact h3.trans h0.symm
  · exact Or.inr fun h => (by decide : 104 ≠ 108) (hLeft.symm.trans (h.trans h0))
  · exact fun h => (by decide : 113 ≠ 108) (h4.symm.trans (h.trans h0))

private theorem run5 : StartsRun 5 71874 := by
  have hLeft : shiftedOmega 71873 = 71875 :=
    value (addP p41 (addP p1753 nilP)) rfl rfl
  have h0 : shiftedOmega 71874 = 71881 :=
    value (addP p2 (addP p3 (addP p3 (addP p3 (addP p11 (addP p11 (addP p11 nilP))))))) rfl rfl
  have h1 : shiftedOmega 71875 = 71881 :=
    value (addP p5 (addP p5 (addP p5 (addP p5 (addP p5 (addP p23 nilP)))))) rfl rfl
  have h2 : shiftedOmega 71876 = 71881 :=
    value (addP p2 (addP p2 (addP p7 (addP p17 (addP p151 nilP))))) rfl rfl
  have h3 : shiftedOmega 71877 = 71881 :=
    value (addP p3 (addP p13 (addP p19 (addP p97 nilP)))) rfl rfl
  have h4 : shiftedOmega 71878 = 71881 :=
    value (addP p2 (addP p83 (addP p433 nilP))) rfl rfl
  have h5 : shiftedOmega 71879 = 71880 :=
    value (addP p71879 nilP) rfl rfl
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro j hj
    interval_cases j
    · exact h0.trans h0.symm
    · exact h1.trans h0.symm
    · exact h2.trans h0.symm
    · exact h3.trans h0.symm
    · exact h4.trans h0.symm
  · exact Or.inr fun h => (by decide : 71875 ≠ 71881) (hLeft.symm.trans (h.trans h0))
  · exact fun h => (by decide : 71880 ≠ 71881) (h5.symm.trans (h.trans h0))

private theorem run6 : StartsRun 6 392274 := by
  have hLeft : shiftedOmega 392273 = 392275 :=
    value (addP p7 (addP p56039 nilP)) rfl rfl
  have h0 : shiftedOmega 392274 = 392280 :=
    value (addP p2 (addP p3 (addP p3 (addP p19 (addP p31 (addP p37 nilP)))))) rfl rfl
  have h1 : shiftedOmega 392275 = 392280 :=
    value (addP p5 (addP p5 (addP p13 (addP p17 (addP p71 nilP))))) rfl rfl
  have h2 : shiftedOmega 392276 = 392280 :=
    value (addP p2 (addP p2 (addP p281 (addP p349 nilP)))) rfl rfl
  have h3 : shiftedOmega 392277 = 392280 :=
    value (addP p3 (addP p229 (addP p571 nilP))) rfl rfl
  have h4 : shiftedOmega 392278 = 392280 :=
    value (addP p2 (addP p196139 nilP)) rfl rfl
  have h5 : shiftedOmega 392279 = 392280 :=
    value (addP p392279 nilP) rfl rfl
  have h6 : shiftedOmega 392280 = 392287 :=
    value (addP p2 (addP p2 (addP p2 (addP p3 (addP p5 (addP p7 (addP p467 nilP))))))) rfl rfl
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro j hj
    interval_cases j
    · exact h0.trans h0.symm
    · exact h1.trans h0.symm
    · exact h2.trans h0.symm
    · exact h3.trans h0.symm
    · exact h4.trans h0.symm
    · exact h5.trans h0.symm
  · exact Or.inr fun h => (by decide : 392275 ≠ 392280) (hLeft.symm.trans (h.trans h0))
  · exact fun h => (by decide : 392287 ≠ 392280) (h6.symm.trans (h.trans h0))

private theorem run7 : StartsRun 7 305778473 := by
  have hLeft : shiftedOmega 305778472 = 305778476 :=
    value (addP p2 (addP p2 (addP p2 (addP p38222309 nilP)))) rfl rfl
  have h0 : shiftedOmega 305778473 = 305778480 :=
    value (addP p7 (addP p7 (addP p11 (addP p13 (addP p17 (addP p17 (addP p151 nilP))))))) rfl rfl
  have h1 : shiftedOmega 305778474 = 305778480 :=
    value (addP p2 (addP p3 (addP p3 (addP p59 (addP p83 (addP p3469 nilP)))))) rfl rfl
  have h2 : shiftedOmega 305778475 = 305778480 :=
    value (addP p5 (addP p5 (addP p47 (addP p197 (addP p1321 nilP))))) rfl rfl
  have h3 : shiftedOmega 305778476 = 305778480 :=
    value (addP p2 (addP p2 (addP p19 (addP p4023401 nilP)))) rfl rfl
  have h4 : shiftedOmega 305778477 = 305778480 :=
    value (addP p3 (addP p719 (addP p141761 nilP))) rfl rfl
  have h5 : shiftedOmega 305778478 = 305778480 :=
    value (addP p2 (addP p152889239 nilP)) rfl rfl
  have h6 : shiftedOmega 305778479 = 305778480 :=
    value (addP p305778479 nilP) rfl rfl
  have h7 : shiftedOmega 305778480 = 305778488 :=
    value (addP p2 (addP p2 (addP p2 (addP p2 (addP p3 (addP p5 (addP p7 (addP p182011 nilP)))))))) rfl rfl
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro j hj
    interval_cases j
    · exact h0.trans h0.symm
    · exact h1.trans h0.symm
    · exact h2.trans h0.symm
    · exact h3.trans h0.symm
    · exact h4.trans h0.symm
    · exact h5.trans h0.symm
    · exact h6.trans h0.symm
  · exact Or.inr fun h => (by decide : 305778476 ≠ 305778480) (hLeft.symm.trans (h.trans h0))
  · exact fun h => (by decide : 305778488 ≠ 305778480) (h7.symm.trans (h.trans h0))

private theorem run8 : StartsRun 8 24405534712 := by
  have hLeft : shiftedOmega 24405534711 = 24405534717 :=
    value (addP p3 (addP p3 (addP p3 (addP p53 (addP p197 (addP p86573 nilP)))))) rfl rfl
  have h0 : shiftedOmega 24405534712 = 24405534720 :=
    value (addP p2 (addP p2 (addP p2 (addP p13 (addP p13 (addP p47 (addP p239 (addP p1607 nilP)))))))) rfl rfl
  have h1 : shiftedOmega 24405534713 = 24405534720 :=
    value (addP p7 (addP p7 (addP p17 (addP p17 (addP p19 (addP p61 (addP p1487 nilP))))))) rfl rfl
  have h2 : shiftedOmega 24405534714 = 24405534720 :=
    value (addP p2 (addP p3 (addP p11 (addP p11 (addP p863 (addP p38953 nilP)))))) rfl rfl
  have h3 : shiftedOmega 24405534715 = 24405534720 :=
    value (addP p5 (addP p23 (addP p149 (addP p173 (addP p8233 nilP))))) rfl rfl
  have h4 : shiftedOmega 24405534716 = 24405534720 :=
    value (addP p2 (addP p2 (addP p1091 (addP p5592469 nilP)))) rfl rfl
  have h5 : shiftedOmega 24405534717 = 24405534720 :=
    value (addP p3 (addP p103 (addP p78982313 nilP))) rfl rfl
  have h6 : shiftedOmega 24405534718 = 24405534720 :=
    value (addP p2 (addP p12202767359 nilP)) rfl rfl
  have h7 : shiftedOmega 24405534719 = 24405534720 :=
    value (addP p24405534719 nilP) rfl rfl
  have h8 : shiftedOmega 24405534720 = 24405534736 :=
    value (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p5 (addP p7 (addP p37831 nilP)))))))))))))))) rfl rfl
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro j hj
    interval_cases j
    · exact h0.trans h0.symm
    · exact h1.trans h0.symm
    · exact h2.trans h0.symm
    · exact h3.trans h0.symm
    · exact h4.trans h0.symm
    · exact h5.trans h0.symm
    · exact h6.trans h0.symm
    · exact h7.trans h0.symm
  · exact Or.inr fun h => (by decide : 24405534717 ≠ 24405534720) (hLeft.symm.trans (h.trans h0))
  · exact fun h => (by decide : 24405534736 ≠ 24405534720) (h8.symm.trans (h.trans h0))

private theorem run9 : StartsRun 9 170701526331047871 := by
  have hLeft : shiftedOmega 170701526331047870 = 170701526331047873 :=
    value (addP p2 (addP p5 (addP p17070152633104787 nilP))) rfl rfl
  have h0 : shiftedOmega 170701526331047871 = 170701526331047881 :=
    value (addP p3 (addP p3 (addP p3 (addP p3 (addP p3 (addP p3 (addP p3 (addP p31 (addP p13903 (addP p181099981 nilP)))))))))) rfl rfl
  have h1 : shiftedOmega 170701526331047872 = 170701526331047881 :=
    value (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p5303 (addP p17539 (addP p28676819 nilP))))))))) rfl rfl
  have h2 : shiftedOmega 170701526331047873 = 170701526331047881 :=
    value (addP p7 (addP p7 (addP p7 (addP p7 (addP p7 (addP p7727 (addP p24527 (addP p53591 nilP)))))))) rfl rfl
  have h3 : shiftedOmega 170701526331047874 = 170701526331047881 :=
    value (addP p2 (addP p3 (addP p17 (addP p181 (addP p7699 (addP p9091 (addP p132103 nilP))))))) rfl rfl
  have h4 : shiftedOmega 170701526331047875 = 170701526331047881 :=
    value (addP p5 (addP p5 (addP p5 (addP p41 (addP p644669 (addP p51666227 nilP)))))) rfl rfl
  have h5 : shiftedOmega 170701526331047876 = 170701526331047881 :=
    value (addP p2 (addP p2 (addP p167 (addP p541 (addP p472349735827 nilP))))) rfl rfl
  have h6 : shiftedOmega 170701526331047877 = 170701526331047881 :=
    value (addP p3 (addP p11 (addP p2389 (addP p2165246347921 nilP)))) rfl rfl
  have h7 : shiftedOmega 170701526331047878 = 170701526331047881 :=
    value (addP p2 (addP p43 (addP p1984901468965673 nilP))) rfl rfl
  have h8 : shiftedOmega 170701526331047879 = 170701526331047881 :=
    value (addP p797 (addP p214180083225907 nilP)) rfl rfl
  have h9 : shiftedOmega 170701526331047880 = 170701526331047889 :=
    value (addP p2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p5 (addP p7 (addP p10886999 (addP p6221981 nilP))))))))) rfl rfl
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro j hj
    interval_cases j
    · exact h0.trans h0.symm
    · exact h1.trans h0.symm
    · exact h2.trans h0.symm
    · exact h3.trans h0.symm
    · exact h4.trans h0.symm
    · exact h5.trans h0.symm
    · exact h6.trans h0.symm
    · exact h7.trans h0.symm
    · exact h8.trans h0.symm
  · exact Or.inr fun h => (by decide : 170701526331047873 ≠ 170701526331047881) (hLeft.symm.trans (h.trans h0))
  · exact fun h => (by decide : 170701526331047889 ≠ 170701526331047881) (h9.symm.trans (h.trans h0))

private theorem run10 : StartsRun 10 136584837025718750 := by
  have hLeft : shiftedOmega 136584837025718749 = 136584837025718751 :=
    value (addP p61 (addP p2239095688946209 nilP)) rfl rfl
  have h0 : shiftedOmega 136584837025718750 = 136584837025718760 :=
    value (addP p2 (addP p5 (addP p5 (addP p5 (addP p5 (addP p5 (addP p5 (addP p23 (addP p12647 (addP p15025783 nilP)))))))))) rfl rfl
  have h1 : shiftedOmega 136584837025718751 = 136584837025718760 :=
    value (addP p3 (addP p3 (addP p3 (addP p3 (addP p3 (addP p83 (addP p193 (addP p383 (addP p91614041 nilP))))))))) rfl rfl
  have h2 : shiftedOmega 136584837025718752 = 136584837025718760 :=
    value (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p11 (addP p17 (addP p22825006187453 nilP)))))))) rfl rfl
  have h3 : shiftedOmega 136584837025718753 = 136584837025718760 :=
    value (addP p7 (addP p7 (addP p7 (addP p7 (addP p7 (addP p311 (addP p26130751489 nilP))))))) rfl rfl
  have h4 : shiftedOmega 136584837025718754 = 136584837025718760 :=
    value (addP p2 (addP p3 (addP p19 (addP p19 (addP p79 (addP p798209597261 nilP)))))) rfl rfl
  have h5 : shiftedOmega 136584837025718755 = 136584837025718760 :=
    value (addP p5 (addP p29 (addP p31 (addP p390223 (addP p77868163 nilP))))) rfl rfl
  have h6 : shiftedOmega 136584837025718756 = 136584837025718760 :=
    value (addP p2 (addP p2 (addP p4793 (addP p7124183028673 nilP)))) rfl rfl
  have h7 : shiftedOmega 136584837025718757 = 136584837025718760 :=
    value (addP p3 (addP p13 (addP p3502175308351763 nilP))) rfl rfl
  have h8 : shiftedOmega 136584837025718758 = 136584837025718760 :=
    value (addP p2 (addP p68292418512859379 nilP)) rfl rfl
  have h9 : shiftedOmega 136584837025718759 = 136584837025718760 :=
    value (addP p136584837025718759 nilP) rfl rfl
  have h10 : shiftedOmega 136584837025718760 = 136584837025718771 :=
    value (addP p2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p5 (addP p7 (addP p67 (addP p107 (addP p6247 (addP p1210241 nilP))))))))))) rfl rfl
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro j hj
    interval_cases j
    · exact h0.trans h0.symm
    · exact h1.trans h0.symm
    · exact h2.trans h0.symm
    · exact h3.trans h0.symm
    · exact h4.trans h0.symm
    · exact h5.trans h0.symm
    · exact h6.trans h0.symm
    · exact h7.trans h0.symm
    · exact h8.trans h0.symm
    · exact h9.trans h0.symm
  · exact Or.inr fun h => (by decide : 136584837025718751 ≠ 136584837025718760) (hLeft.symm.trans (h.trans h0))
  · exact fun h => (by decide : 136584837025718771 ≠ 136584837025718760) (h10.symm.trans (h.trans h0))

private theorem run11 : StartsRun 11 12101582385003337637449132591718749 := by
  have hLeft : shiftedOmega 12101582385003337637449132591718748 = 12101582385003337637449132591718753 :=
    value (addP p2 (addP p2 (addP p3 (addP p1031 (addP p978142772793674235164010070459 nilP))))) rfl rfl
  have h0 : shiftedOmega 12101582385003337637449132591718749 = 12101582385003337637449132591718761 :=
    value (addP p11 (addP p11 (addP p11 (addP p11 (addP p11 (addP p11 (addP p11 (addP p11 (addP p11 (addP p211151 (addP p3196397 (addP p7604210637437 nilP)))))))))))) rfl rfl
  have h1 : shiftedOmega 12101582385003337637449132591718750 = 12101582385003337637449132591718761 :=
    value (addP p2 (addP p5 (addP p5 (addP p5 (addP p5 (addP p5 (addP p5 (addP p5 (addP p47 (addP p142412061509 (addP p11571176139926369 nilP))))))))))) rfl rfl
  have h2 : shiftedOmega 12101582385003337637449132591718751 = 12101582385003337637449132591718761 :=
    value (addP p3 (addP p3 (addP p3 (addP p3 (addP p3 (addP p3 (addP p19 (addP p23 (addP p2014234507 (addP p18859195588708261841 nilP)))))))))) rfl rfl
  have h3 : shiftedOmega 12101582385003337637449132591718752 = 12101582385003337637449132591718761 :=
    value (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p37 (addP p89 (addP p172553744917 (addP p665542913439881131 nilP))))))))) rfl rfl
  have h4 : shiftedOmega 12101582385003337637449132591718753 = 12101582385003337637449132591718761 :=
    value (addP p7 (addP p7 (addP p7 (addP p7 (addP p7 (addP p23371 (addP p654894504701 (addP p47043900204649 nilP)))))))) rfl rfl
  have h5 : shiftedOmega 12101582385003337637449132591718754 = 12101582385003337637449132591718761 :=
    value (addP p2 (addP p3 (addP p13 (addP p13 (addP p67 (addP p97 (addP p1836359346590924113867485089 nilP))))))) rfl rfl
  have h6 : shiftedOmega 12101582385003337637449132591718755 = 12101582385003337637449132591718761 :=
    value (addP p5 (addP p17 (addP p17 (addP p761 (addP p2243306447 (addP p4905700760140606577 nilP)))))) rfl rfl
  have h7 : shiftedOmega 12101582385003337637449132591718756 = 12101582385003337637449132591718761 :=
    value (addP p2 (addP p2 (addP p89107 (addP p457000723 (addP p74293952006276776049 nilP))))) rfl rfl
  have h8 : shiftedOmega 12101582385003337637449132591718757 = 12101582385003337637449132591718761 :=
    value (addP p3 (addP p191 (addP p7794877789 (addP p2709431834324277090781 nilP)))) rfl rfl
  have h9 : shiftedOmega 12101582385003337637449132591718758 = 12101582385003337637449132591718761 :=
    value (addP p2 (addP p379545877031 (addP p15942186593710412073109 nilP))) rfl rfl
  have h10 : shiftedOmega 12101582385003337637449132591718759 = 12101582385003337637449132591718761 :=
    value (addP p2237 (addP p5409737320073016377938816536307 nilP)) rfl rfl
  have h11 : shiftedOmega 12101582385003337637449132591718760 = 12101582385003337637449132591718773 :=
    value (addP p2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p5 (addP p7 (addP p11 (addP p41 (addP p61 (addP p109 (addP p2147461 (addP p745733169907082017 nilP))))))))))))) rfl rfl
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro j hj
    interval_cases j
    · exact h0.trans h0.symm
    · exact h1.trans h0.symm
    · exact h2.trans h0.symm
    · exact h3.trans h0.symm
    · exact h4.trans h0.symm
    · exact h5.trans h0.symm
    · exact h6.trans h0.symm
    · exact h7.trans h0.symm
    · exact h8.trans h0.symm
    · exact h9.trans h0.symm
    · exact h10.trans h0.symm
  · exact Or.inr fun h => (by decide : 12101582385003337637449132591718753 ≠ 12101582385003337637449132591718761) (hLeft.symm.trans (h.trans h0))
  · exact fun h => (by decide : 12101582385003337637449132591718773 ≠ 12101582385003337637449132591718761) (h11.symm.trans (h.trans h0))

private theorem run12 : StartsRun 12 2218776744594979745369583753855218748 := by
  have hLeft : shiftedOmega 2218776744594979745369583753855218747 = 2218776744594979745369583753855218750 :=
    value (addP p41 (addP p2767 (addP p19557826514539650633067280349901 nilP))) rfl rfl
  have h0 : shiftedOmega 2218776744594979745369583753855218748 = 2218776744594979745369583753855218761 :=
    value (addP p2 (addP p2 (addP p3 (addP p7 (addP p7 (addP p7 (addP p7 (addP p7 (addP p7 (addP p109 (addP p1447 (addP p3613 (addP p2757916597913336800379 nilP))))))))))))) rfl rfl
  have h1 : shiftedOmega 2218776744594979745369583753855218749 = 2218776744594979745369583753855218761 :=
    value (addP p11 (addP p11 (addP p11 (addP p11 (addP p11 (addP p11 (addP p11 (addP p11 (addP p37 (addP p12149 (addP p47524794503 (addP p484517670211 nilP)))))))))))) rfl rfl
  have h2 : shiftedOmega 2218776744594979745369583753855218750 = 2218776744594979745369583753855218761 :=
    value (addP p2 (addP p5 (addP p5 (addP p5 (addP p5 (addP p5 (addP p5 (addP p47 (addP p439 (addP p28964459317 (addP p118805290224405347 nilP))))))))))) rfl rfl
  have h3 : shiftedOmega 2218776744594979745369583753855218751 = 2218776744594979745369583753855218761 :=
    value (addP p3 (addP p3 (addP p3 (addP p3 (addP p3 (addP p3 (addP p59 (addP p577 (addP p32120779 (addP p2783377952789175196127 nilP)))))))))) rfl rfl
  have h4 : shiftedOmega 2218776744594979745369583753855218752 = 2218776744594979745369583753855218761 :=
    value (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p2 (addP p409 (addP p2484907418527 (addP p34111444502907771751 nilP))))))))) rfl rfl
  have h5 : shiftedOmega 2218776744594979745369583753855218753 = 2218776744594979745369583753855218761 :=
    value (addP p13 (addP p13 (addP p13 (addP p13 (addP p13 (addP p661 (addP p5227 (addP p1729588879095794320468643 nilP)))))))) rfl rfl
  have h6 : shiftedOmega 2218776744594979745369583753855218754 = 2218776744594979745369583753855218761 :=
    value (addP p2 (addP p3 (addP p17 (addP p167 (addP p128652637 (addP p395917783 (addP p2557250434625111 nilP))))))) rfl rfl
  have h7 : shiftedOmega 2218776744594979745369583753855218755 = 2218776744594979745369583753855218761 :=
    value (addP p5 (addP p7 (addP p19 (addP p53861 (addP p35356463 (addP p1752059033783084973329 nilP)))))) rfl rfl
  have h8 : shiftedOmega 2218776744594979745369583753855218756 = 2218776744594979745369583753855218761 :=
    value (addP p2 (addP p2 (addP p31 (addP p43 (addP p416124670779253515635705880317933 nilP))))) rfl rfl
  have h9 : shiftedOmega 2218776744594979745369583753855218757 = 2218776744594979745369583753855218761 :=
    value (addP p3 (addP p809 (addP p152111 (addP p6010120887976605056863248881 nilP)))) rfl rfl
  have h10 : shiftedOmega 2218776744594979745369583753855218758 = 2218776744594979745369583753855218761 :=
    value (addP p2 (addP p73 (addP p15197100990376573598421806533254923 nilP))) rfl rfl
  have h11 : shiftedOmega 2218776744594979745369583753855218759 = 2218776744594979745369583753855218761 :=
    value (addP p772567 (addP p2871953817073444433129532783377 nilP)) rfl rfl
  have h12 : shiftedOmega 2218776744594979745369583753855218760 = 2218776744594979745369583753855218769 :=
    value (addP p2 (addP p2 (addP p2 (addP p3 (addP p3 (addP p5 (addP p11 (addP p2616869 (addP p214109746313630902503885499 nilP))))))))) rfl rfl
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro j hj
    interval_cases j
    · exact h0.trans h0.symm
    · exact h1.trans h0.symm
    · exact h2.trans h0.symm
    · exact h3.trans h0.symm
    · exact h4.trans h0.symm
    · exact h5.trans h0.symm
    · exact h6.trans h0.symm
    · exact h7.trans h0.symm
    · exact h8.trans h0.symm
    · exact h9.trans h0.symm
    · exact h10.trans h0.symm
    · exact h11.trans h0.symm
  · exact Or.inr fun h => (by decide : 2218776744594979745369583753855218750 ≠ 2218776744594979745369583753855218761) (hLeft.symm.trans (h.trans h0))
  · exact fun h => (by decide : 2218776744594979745369583753855218769 ≠ 2218776744594979745369583753855218761) (h12.symm.trans (h.trans h0))

end OmegaRuns

open OmegaRuns

theorem OMA.solution : OMA.R_oeis_a369228_R1.H1 := by
  intro L hpos hle
  interval_cases L
  · exact ⟨_, run1⟩
  · exact ⟨_, run2⟩
  · exact ⟨_, run3⟩
  · exact ⟨_, run4⟩
  · exact ⟨_, run5⟩
  · exact ⟨_, run6⟩
  · exact ⟨_, run7⟩
  · exact ⟨_, run8⟩
  · exact ⟨_, run9⟩
  · exact ⟨_, run10⟩
  · exact ⟨_, run11⟩
  · exact ⟨_, run12⟩
