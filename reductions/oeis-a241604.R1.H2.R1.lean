import OMAReductions.R_oeis_a241604_R1

/-!
The certificate checks 117 eligible primes up to 16384. Since 13 and 89
are Fibonacci numbers and both are 1 modulo four, quadratic reciprocity
removes every larger prime whose residue is non-square at either of them.
The two hypotheses concern the remaining classes 71 and 119 modulo 120.
-/

namespace OMA.R_oeis_a241604_R1_H2_R1

open OMA.S_oeis_a241604 (pr)

private def blocker : ℕ := 13353756090997411579403749204440236542538872688049072000

set_option maxRecDepth 12000 in
private theorem blocker_checked :
    ((List.range 128).all fun j => decide ((j + 1) ∣ blocker)) = true := by decide

private theorem div_blocker (d : ℕ) (hd : 1 ≤ d) (hb : d ≤ 128) : d ∣ blocker := by
  have h := List.all_eq_true.mp blocker_checked (d - 1) (List.mem_range.mpr (by omega))
  rw [show d - 1 + 1 = d by omega] at h
  exact of_decide_eq_true h

set_option maxRecDepth 12000 in
private theorem blocker_dvd : blocker ∣ (128 : ℕ).factorial := by decide

private def primeTest (n : ℕ) : Bool :=
  if n ≤ 128 then decide n.Prime else decide (n.gcd blocker = 1)

private theorem primeTest_spec {n : ℕ} (hn : n ≤ 16384) : primeTest n = true ↔ n.Prime := by
  unfold primeTest
  split_ifs with h128
  · exact decide_eq_true_iff
  rw [decide_eq_true_eq]
  constructor
  · intro hcop
    by_contra hnp
    have hmin := Nat.minFac_prime (by omega : n ≠ 1)
    have hle := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hb : n.minFac ≤ 128 := by
      by_contra! h
      nlinarith only [hle, hn, Nat.pow_le_pow_left (show 129 ≤ n.minFac by omega) 2]
    have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (div_blocker _ hmin.pos hb)
    rw [hcop] at hd
    exact hmin.not_dvd_one hd
  · intro hp
    exact (hp.coprime_factorial_of_lt (by omega : 128 < n)).coprime_dvd_right blocker_dvd

private def powerMod (p x e : ℕ) : ℕ → ℕ
  | 0 => 1 % p
  | fuel + 1 =>
    let z := powerMod p x (e / 2) fuel
    (z * z * (if e % 2 = 0 then 1 else x)) % p

private theorem powerMod_lt {p : ℕ} (hp : 0 < p) (x e fuel : ℕ) :
    powerMod p x e fuel < p := by
  cases fuel <;> exact Nat.mod_lt _ hp

private theorem powerMod_cast (p x : ℕ) {e fuel : ℕ} (he : e < 2^fuel) :
    (powerMod p x e fuel : ZMod p) = (x : ZMod p)^e := by
  induction fuel generalizing e with
  | zero =>
    have h0 : e = 0 := by simpa using he
    subst e
    simp [powerMod]
  | succ fuel ih =>
    have hh : e / 2 < 2^fuel := by rw [pow_succ] at he; omega
    have hsplit : e = (e / 2 + e / 2) + e % 2 := by omega
    have hr : ((if e % 2 = 0 then 1 else x : ℕ) : ZMod p) = (x : ZMod p)^(e % 2) := by
      split_ifs with h
      · simp [h]
      · have hh' : e % 2 = 1 := by omega
        simp [hh']
    simp only [powerMod, ZMod.natCast_mod, Nat.cast_mul, ih hh, hr, ← pow_add]
    rw [← hsplit]

private theorem not_one {p x e : ℕ} (hp : 1 < p) (he : e < 2^14)
    (h : powerMod p x e 14 ≠ 1) : (x : ZMod p)^e ≠ 1 := by
  intro heq
  rw [← powerMod_cast p x he, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff'] at heq
  rw [Nat.mod_eq_of_lt (powerMod_lt (by omega) _ _ _), Nat.mod_eq_of_lt hp] at heq
  exact h heq

private def Admissible (p : ℕ) : Prop := p % 120 = 71 ∨ p % 120 = 119
private instance (p : ℕ) : Decidable (Admissible p) := by
  unfold Admissible
  infer_instance

private def checkEntry (p k : ℕ) : Bool :=
  let f := Nat.fib k
  decide (0 < f ∧ 2 * f < p) && decide (powerMod p f (p / 2) 14 ≠ 1)

private theorem entry_sound {p k : ℕ} (hp : p.Prime) (hb : p ≤ 16384)
    (he : checkEntry p k = true) :
    2 * Nat.fib k < p ∧ ¬ IsSquare ((Nat.fib k : ℕ) : ZMod p) := by
  letI : Fact p.Prime := ⟨hp⟩
  simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq] at he
  have hf0 : ((Nat.fib k : ℕ) : ZMod p) ≠ 0 := by
    intro hz
    exact (Nat.not_dvd_of_pos_of_lt he.1.1 (by omega))
      ((ZMod.natCast_eq_zero_iff (Nat.fib k) p).mp hz)
  have hpow := not_one hp.one_lt (by omega : p / 2 < 2^14) he.2
  exact ⟨he.1.2, fun hs => hpow ((ZMod.euler_criterion p hf0).mp hs)⟩

private def rows : Array (List (ℕ × ℕ)) := #[
  [(71, 7), (191, 8), (239, 7)],
  [(311, 9), (359, 7), (431, 7), (479, 7)],
  [(599, 8), (719, 9)],
  [(839, 7), (911, 8)],
  [(1031, 8), (1151, 7)],
  [(1319, 7), (1439, 8), (1511, 10)],
  [(1559, 9)],
  [(1871, 8), (2039, 7)],
  [(2111, 7)],
  [(2351, 7), (2399, 7)],
  [(2591, 8), (2711, 7)],
  [(2879, 7), (2999, 9)],
  [(3119, 8), (3191, 7)],
  [(3359, 7)],
  [(3671, 7), (3719, 8)],
  [(3911, 7), (4079, 10)],
  [(4271, 7)],
  [(4391, 8)],
  [(4679, 10), (4751, 7), (4799, 7)],
  [(4871, 10), (4919, 7), (5039, 7)],
  [(5231, 7), (5279, 8), (5351, 7)],
  [(5399, 8), (5471, 7), (5519, 7), (5591, 10)],
  [(5639, 8), (5711, 11), (5879, 9)],
  [],
  [(6311, 7), (6359, 7)],
  [(6551, 9), (6599, 7)],
  [(6719, 7), (6791, 7), (6911, 7)],
  [(6959, 8), (7079, 7), (7151, 8)],
  [],
  [(7559, 7)],
  [(7919, 7)],
  [(8039, 7), (8111, 10)],
  [(8231, 7)],
  [],
  [(8831, 8), (8951, 7)],
  [(8999, 8)],
  [(9239, 14), (9311, 8), (9431, 7)],
  [(9479, 7), (9551, 9), (9719, 7)],
  [(9791, 7), (9839, 7)],
  [(10079, 10), (10151, 7)],
  [(10271, 8), (10391, 13)],
  [(10559, 14), (10631, 9)],
  [(10799, 11)],
  [(11159, 7)],
  [(11279, 7), (11351, 7), (11399, 7), (11471, 7), (11519, 8)],
  [],
  [(11831, 8)],
  [(12071, 7), (12119, 8), (12239, 7)],
  [(12479, 10)],
  [(12671, 8), (12791, 8)],
  [(12911, 7), (12959, 7)],
  [(13151, 7)],
  [],
  [(13679, 8), (13751, 10), (13799, 7)],
  [],
  [(14159, 7)],
  [(14519, 7), (14591, 7)],
  [(14639, 8), (14759, 9), (14831, 7)],
  [(14879, 7), (14951, 13)],
  [(15359, 7)],
  [(15551, 8)],
  [(15671, 7), (15791, 11)],
  [(15959, 7)],
  [(16319, 8)]
]

private def checkBlock (j : ℕ) : Bool :=
  (List.range 256).all fun i =>
    let p := 256 * j + i + 1
    !(decide (Admissible p) && primeTest p) ||
      rows[j]!.any (fun row => decide (row.1 = p) && checkEntry p row.2)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked0 : checkBlock 0 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked1 : checkBlock 1 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked2 : checkBlock 2 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked3 : checkBlock 3 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked4 : checkBlock 4 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked5 : checkBlock 5 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked6 : checkBlock 6 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked7 : checkBlock 7 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked8 : checkBlock 8 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked9 : checkBlock 9 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked10 : checkBlock 10 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked11 : checkBlock 11 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked12 : checkBlock 12 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked13 : checkBlock 13 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked14 : checkBlock 14 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked15 : checkBlock 15 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked16 : checkBlock 16 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked17 : checkBlock 17 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked18 : checkBlock 18 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked19 : checkBlock 19 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked20 : checkBlock 20 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked21 : checkBlock 21 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked22 : checkBlock 22 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked23 : checkBlock 23 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked24 : checkBlock 24 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked25 : checkBlock 25 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked26 : checkBlock 26 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked27 : checkBlock 27 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked28 : checkBlock 28 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked29 : checkBlock 29 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked30 : checkBlock 30 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked31 : checkBlock 31 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked32 : checkBlock 32 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked33 : checkBlock 33 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked34 : checkBlock 34 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked35 : checkBlock 35 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked36 : checkBlock 36 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked37 : checkBlock 37 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked38 : checkBlock 38 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked39 : checkBlock 39 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked40 : checkBlock 40 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked41 : checkBlock 41 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked42 : checkBlock 42 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked43 : checkBlock 43 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked44 : checkBlock 44 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked45 : checkBlock 45 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked46 : checkBlock 46 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked47 : checkBlock 47 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked48 : checkBlock 48 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked49 : checkBlock 49 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked50 : checkBlock 50 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked51 : checkBlock 51 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked52 : checkBlock 52 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked53 : checkBlock 53 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked54 : checkBlock 54 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked55 : checkBlock 55 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked56 : checkBlock 56 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked57 : checkBlock 57 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked58 : checkBlock 58 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked59 : checkBlock 59 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked60 : checkBlock 60 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked61 : checkBlock 61 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked62 : checkBlock 62 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked63 : checkBlock 63 = true := by decide

private theorem blocks : ∀ j < 64, checkBlock j = true := by
  intro j hj
  interval_cases j
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28
  · exact checked29
  · exact checked30
  · exact checked31
  · exact checked32
  · exact checked33
  · exact checked34
  · exact checked35
  · exact checked36
  · exact checked37
  · exact checked38
  · exact checked39
  · exact checked40
  · exact checked41
  · exact checked42
  · exact checked43
  · exact checked44
  · exact checked45
  · exact checked46
  · exact checked47
  · exact checked48
  · exact checked49
  · exact checked50
  · exact checked51
  · exact checked52
  · exact checked53
  · exact checked54
  · exact checked55
  · exact checked56
  · exact checked57
  · exact checked58
  · exact checked59
  · exact checked60
  · exact checked61
  · exact checked62
  · exact checked63

/-- Every relevant prime through the cutoff admits a small Fibonacci non-square. -/
theorem finite_window {p : ℕ} (hp : p.Prime) (hb : p ≤ 16384) (ha : Admissible p) :
    ∃ k : ℕ, 2 * Nat.fib k < p ∧ ¬ IsSquare ((Nat.fib k : ℕ) : ZMod p) := by
  let j := (p - 1) / 256
  let i := (p - 1) % 256
  have hpos := hp.pos
  have hj : j < 64 := by dsimp [j]; omega
  have hi : i < 256 := by dsimp [i]; omega
  have hpi : 256 * j + i + 1 = p := by dsimp [i, j]; omega
  have ht := List.all_eq_true.mp (blocks j hj) i (List.mem_range.mpr hi)
  have hs := (primeTest_spec hb).mpr hp
  have ha' : decide (Admissible p) = true := decide_eq_true ha
  simp only [hpi, hs, ha', Bool.and_self, Bool.not_true, Bool.false_or, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨row, _, _, hrow⟩ := ht
  exact ⟨row.2, entry_sound hp hb hrow⟩

private def squareTest (q n : ℕ) : Bool :=
  (List.range q).any fun a => decide (a * a % q = n % q)

private theorem squareTest_of_square {q n : ℕ} [NeZero q]
    (hs : IsSquare ((n : ℕ) : ZMod q)) : squareTest q n = true := by
  obtain ⟨a, ha⟩ := hs
  have hcast : ((a.val * a.val : ℕ) : ZMod q) = (n : ZMod q) := by
    simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using ha.symm
  exact List.any_eq_true.mpr ⟨a.val, List.mem_range.mpr (ZMod.val_lt a),
    decide_eq_true ((ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast)⟩

private theorem transferred {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq4 : q % 4 = 1)
    (hp2 : p ≠ 2) (h : squareTest q p = false) : ¬ IsSquare ((q : ℕ) : ZMod p) := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact q.Prime := ⟨hq⟩
  intro hs
  have ht := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := q) (q := p) hq4 hp2).mpr hs
  exact Bool.noConfusion (h.symm.trans (squareTest_of_square ht))

/-- The remaining class 71 modulo 120 has passed both auxiliary square tests. -/
def H1 : Prop := ∀ p : ℕ, 16384 < p → p.Prime → p % 120 = 71 →
  squareTest 13 p = true → squareTest 89 p = true →
  ∃ k : ℕ, 2 * Nat.fib k < p ∧ ¬ IsSquare ((Nat.fib k : ℕ) : ZMod p)

/-- The remaining class 119 modulo 120 has passed both auxiliary square tests. -/
def H2 : Prop := ∀ p : ℕ, 16384 < p → p.Prime → p % 120 = 119 →
  squareTest 13 p = true → squareTest 89 p = true →
  ∃ k : ℕ, 2 * Nat.fib k < p ∧ ¬ IsSquare ((Nat.fib k : ℕ) : ZMod p)

theorem main : H1 → H2 → OMA.R_oeis_a241604_R1.H2 := by
  intro h1 h2 n hn h24 h5
  let p := pr n
  change p % 24 = 23 at h24
  change p % 5 = 1 ∨ p % 5 = 4 at h5
  change ∃ k : ℕ, 2 * Nat.fib k < p ∧ ¬ IsSquare ((Nat.fib k : ℕ) : ZMod p)
  have hp : p.Prime := Nat.prime_nth_prime _
  have ha : Admissible p := by
    unfold Admissible
    rcases h5 with h5 | h5 <;> omega
  by_cases hb : p ≤ 16384
  · exact finite_window hp hb ha
  cases h13 : squareTest 13 p with
  | false =>
    refine ⟨7, ?_, ?_⟩
    · rw [show Nat.fib 7 = 13 by decide]; omega
    · rw [show Nat.fib 7 = 13 by decide]
      exact transferred hp (by decide) (by decide) (by omega) h13
  | true =>
    cases h89 : squareTest 89 p with
    | false =>
      refine ⟨11, ?_, ?_⟩
      · rw [show Nat.fib 11 = 89 by decide]; omega
      · rw [show Nat.fib 11 = 89 by decide]
        exact transferred hp (by decide) (by decide) (by omega) h89
    | true =>
      rcases ha with ha | ha
      · exact h1 p (by omega) hp ha h13 h89
      · exact h2 p (by omega) hp ha h13 h89

end OMA.R_oeis_a241604_R1_H2_R1
