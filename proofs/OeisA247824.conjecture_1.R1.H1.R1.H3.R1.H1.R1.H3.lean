import OMAReductions.R_OeisA247824_conjecture_1_R1_H1_R1_H3_R1_H1_R1

-- Step OeisA247824.conjecture_1.R1.H1.R1.H3.R1.H1.R1.H3: hypothesis H3 of reduction OeisA247824.conjecture_1.R1.H1.R1.H3.R1.H1.R1
-- Credit: @para1lel
-- H3 := ∀ j : Fin 143,   let row := Nat.land (Nat.shiftRight 0x67be74a5682a749e68c2749b68f2749a674a74996646749166567490631a74275e86737b620a731e65166fde4eba6a8a4bbe69374dce68d84f26688b4cce63124bfa59e244325821453e576e2dfa4fce28924faf28be4fa63a124aa440e6403a3d563f30268e3b5d19f6398732a2340e1dfa3135295a31341e5231321f0631311dbe312e1dfa31211e52311b1dd6311511ee30aa20da2c4321062c4220fa2c39211a2c37215e2c2a1a7a285f1b1e2858097224b2077624ae067224ab0172247b02ba23e80bde22270c5622220d4a22160cf6214d0e8a213f0bd6207406021e1700021d96008e1d8c14a21a5615761a241e4e1904149218e313fa18e120f615531b5e0f5a22c60ef423760e6933fa0a0c35fa09aa409a06d3414206c4339a052e2acded6e3725e6f44abddbfa3741d41c5d61bc7449bdb1bc59a1a3c953dd8b714ae18a7a30c587c228d9865f2e8176d82e8576d64d01730a49bd6eef4f696d1f461d6ad043e16a9259896470590164655941645e23fd5a540c114de206614b36049547580819475405a1474d05bd474c05cd474b065d474a05bd474903414741126d431a2325385423e5385119bd385032a136173a4120d246ed1e9a45f5103059c10bbb5ae905894e0901304e95012f4a8cf8064cb4f7fe4030ee553f7cee514778e3a84850e0a94388df4f4e10dbc04e54dba34cf8d9044cf8d9004c38d8de36c4d78d3234d77a3464d6414a40d3a949ecd39d4eecc2cf6ba49b447798903a4f6c7ba14e70734b4c245f54287c408b3cb83720561432404a5028a9 (32*j.val)) 4294967295   let n := Nat.land row 262143   let s := Nat.nth Nat.Prime (n-1)   let coeff : ℕ × ℕ × ℕ := (20,955,69707472)   let q := coeff.1   let m := coeff.2.2+coeff.2.1*(q*n-s)/1024+row/262144   let p := q*(m+n)-s   0 < m ∧ s≤q*(m+n) ∧ p.Prime ∧ ((Finset.Icc 2 (p-1)).filter (fun v => v.Prime ∨ (p-1).sqrt<v.minFac)).card=m-1

/-!
# A247824, first 143 exceptional partners at slope 20

Credit: @para1lel. The packed witnesses and slope formula are from PR #253001.
The proof adapts the certified Meissel calculation of @i-kacba in PR #125387
for the second conjecture. It uses a shorter 311-packet wheel, a new prime
cutoff 1118 and new partial sieve counts at the first partner minus one.
The original credits @VestigeClub (PR #30900), Physbuzz (PR #9315), Daniel
Veljjanoski and rleshner (Palomar), and Genbox's A111291 R2.H1 sieve.
https://github.com/veljjanoski/oeis100475-palomar/tree/0968200356e449a24a023264821d4ea966091cf0

Above that anchor, a segmented sieve checks both the ranks and the prime
bits of all 142 distinct partners up to 1414805617. The mask and bit-count
lemmas are from @Eloitor's A238902 reduction in PR #263289, crediting
@Dolcruz and Neal Patel. Each segment shares one sieve across all queries.
-/

namespace MSLReuse_ColtonSieve

open Finset

/-- The first entries of a periodic mask have no gaps in units of its stride. -/
def pulses (step len : Nat) : Nat :=
  ((2 ^ step) ^ len - 1) / (2 ^ step - 1)

lemma pulses_succ {step : Nat} (hs : 0 < step) (len : Nat) :
    pulses step (len+1) = (pulses step len <<< step) ||| 1 := by
  have hbase : 2 ≤ (2 : Nat)^step := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 1 ≤ step by omega)
  unfold pulses
  rw [← Nat.geomSum_eq hbase, ← Nat.geomSum_eq hbase, geom_sum_succ]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (show 1 < (2 : Nat)^step by omega)]
  rw [Nat.shiftLeft_eq, Nat.mul_comm]

theorem pulses_bit {step : Nat} (hs : 0 < step) (len i : Nat) :
    (pulses step len).testBit i = true ↔ ∃ j < len, i = step * j := by
  induction len generalizing i with
  | zero => simp [pulses]
  | succ len ih =>
    rw [pulses_succ hs, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro (⟨hi, j, hj, h⟩ | rfl)
      · refine ⟨j+1, by omega, ?_⟩
        rw [Nat.mul_succ]
        omega
      · exact ⟨0, by omega, by simp⟩
    · rintro ⟨j, hj, h⟩
      cases j with
      | zero => exact Or.inr (by simpa using h)
      | succ j =>
        rw [Nat.mul_succ] at h
        exact Or.inl ⟨by omega, j, by omega, by omega⟩

/-- Offset from the segment start to the first multiple of p. -/
def phase (lo p : Nat) : Nat := p * ((lo+p-1)/p) - lo

lemma phase_bounds {p : Nat} (hp : 0 < p) (lo : Nat) :
    phase lo p < p ∧ p ∣ lo + phase lo p := by
  have hmod := Nat.mod_lt (lo+p-1) hp
  have hdiv := Nat.mod_add_div (lo+p-1) p
  unfold phase
  constructor
  · omega
  · refine ⟨(lo+p-1)/p, ?_⟩
    omega

lemma divides_phase {p : Nat} (hp : 0 < p) (lo i : Nat) :
    p ∣ lo+i ↔ ∃ j, i = phase lo p + p*j := by
  have ⟨hbound, q, hq⟩ := phase_bounds hp lo
  constructor
  · rintro ⟨r, hr⟩
    have hqr : q ≤ r := by
      by_contra! h
      have hm := Nat.mul_le_mul_left p (show r+1 ≤ q by omega)
      rw [Nat.mul_succ] at hm
      omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hqr
    rw [Nat.mul_add] at hr
    exact ⟨j, by omega⟩
  · rintro ⟨j, rfl⟩
    refine ⟨q+j, ?_⟩
    rw [Nat.mul_add]
    omega

/-- Bit zero describes lo. Wider bit positions reserve unused bits for digit sums. -/
def progressionMask (width lo len p : Nat) : Nat :=
  pulses (width*p) (len/p+1) <<< (width * phase lo p)

lemma progression_bit {width p : Nat} (hw : 0 < width) (hp : 0 < p)
    (lo len i : Nat) (hi : i < len) :
    (progressionMask width lo len p).testBit (width*i) = true ↔ p ∣ lo+i := by
  rw [progressionMask, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    pulses_bit (Nat.mul_pos hw hp), divides_phase hp]
  constructor
  · rintro ⟨hle, j, _, he⟩
    have hle' : phase lo p ≤ i := Nat.le_of_mul_le_mul_left hle hw
    have he' : width * (i-phase lo p) = width * (p*j) := by
      simpa only [Nat.mul_sub, Nat.mul_assoc] using he
    exact ⟨j, by have := Nat.eq_of_mul_eq_mul_left hw he'; omega⟩
  · rintro ⟨j, rfl⟩
    have hj : j < len/p+1 := by
      have h : p*j ≤ len := by omega
      exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm] using h))
    refine ⟨Nat.mul_le_mul_left _ (Nat.le_add_right _ _), j, hj, ?_⟩
    simp [Nat.mul_add, Nat.mul_assoc]

private lemma pulses_lt (step len : Nat) : pulses step len < 2^(step*len) := by
  unfold pulses
  rw [Nat.pow_mul]
  have hp : 0 < (2^step : Nat)^len := by positivity
  exact (Nat.div_le_self _ _).trans_lt (by omega)

private def encoded (width len : Nat) (f : Nat → Bool) : Nat :=
  ∑ i ∈ range len, if f i then 2^(width*i) else 0

private lemma encoded_bound {width len : Nat} (hw : 0 < width) (f : Nat → Bool) :
    encoded width len f < 2^(width*len) := by
  have h2 : 2 ≤ (2 : Nat)^width := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 1 ≤ width by omega)
  refine lt_of_le_of_lt ?_ (pulses_lt width len)
  unfold pulses encoded
  rw [← Nat.geomSum_eq h2]
  refine sum_le_sum fun i hi => ?_
  rw [← Nat.pow_mul]
  split <;> simp

private lemma encoded_bit {width : Nat} (hw : 0 < width) (len i : Nat) (f : Nat → Bool) :
    (encoded width len f).testBit i = true ↔ ∃ j < len, i = width*j ∧ f j = true := by
  induction len generalizing i with
  | zero => simp [encoded]
  | succ len ih =>
    have hsplit : encoded width (len+1) f =
        (((f len).toNat <<< (width*len)) ||| encoded width len f) := by
      rw [← Nat.shiftLeft_add_eq_or_of_lt (encoded_bound hw f)]
      unfold encoded
      rw [sum_range_succ, Nat.add_comm]
      cases h : f len <;> simp [Nat.shiftLeft_eq]
    rw [hsplit, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (⟨hi,hbit⟩ | ⟨j,hj,he,hf⟩)
      · have h : f len = true := by
          cases h : f len <;> simp [h] at hbit ⊢
        have he : i = width*len := by
          rw [h] at hbit
          change (1 : Nat).testBit (i-width*len) = true at hbit
          have hz := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hbit
          omega
        exact ⟨len, by omega, he, h⟩
      · exact ⟨j, by omega, he, hf⟩
    · rintro ⟨j,hj,he,hf⟩
      by_cases h : j = len
      · subst j
        rw [he, hf]
        simp
      · exact Or.inr ⟨j, by omega, he, hf⟩

private def eligibleDivisors : List Nat :=
  (List.range 3201).filter (fun p => decide (2 ≤ p ∧ (p ≤ 64 ∨ Nat.Coprime p (Nat.factorial 64))))

private def smallDivisors : List Nat := [
  2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
  20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37,
  38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55,
  56, 57, 58, 59, 60, 61, 62, 63, 64, 67, 71, 73, 79, 83, 89, 97, 101, 103,
  107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
  199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
  311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
  421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523,
  541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643,
  647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761,
  769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883,
  887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019,
  1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129,
  1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279,
  1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427,
  1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543,
  1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663,
  1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801,
  1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951,
  1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087,
  2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239,
  2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371,
  2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521,
  2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671,
  2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789,
  2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927,
  2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083,
  3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem smallDivisors_eq : smallDivisors = eligibleDivisors := by decide +kernel

private lemma mem_smallDivisors {p : Nat} :
    p ∈ smallDivisors ↔ p < 3201 ∧ 2 ≤ p ∧ (p ≤ 64 ∨ Nat.Coprime p (Nat.factorial 64)) := by
  rw [smallDivisors_eq, eligibleDivisors, List.mem_filter, List.mem_range, decide_eq_true_eq]

private lemma prime_mem_smallDivisors {p : Nat} (hp : p.Prime) (hb : p < 3201) :
    p ∈ smallDivisors := by
  refine mem_smallDivisors.mpr ⟨hb,hp.two_le,?_⟩
  by_cases h : p ≤ 64
  · exact Or.inl h
  · exact Or.inr (hp.coprime_factorial_of_lt (by omega))

private def properMask (width lo len p : Nat) : Nat :=
  progressionMask width lo len p ^^^
    (if lo ≤ p ∧ p < lo+len then (1 : Nat) <<< (width*(p-lo)) else 0)

private lemma properMask_bit {width lo len p i : Nat} (hw : 0 < width) (hp : 0 < p)
    (hi : i < len) :
    (properMask width lo len p).testBit (width*i) = true ↔ p ∣ lo+i ∧ p ≠ lo+i := by
  have singleton :
      (if lo ≤ p ∧ p < lo+len then (1 : Nat) <<< (width*(p-lo)) else 0).testBit
        (width*i) = true ↔ p = lo+i := by
    split
    · next h =>
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro ⟨hle,hzero⟩
        have he : width*i = width*(p-lo) := by omega
        have hi := Nat.eq_of_mul_eq_mul_left hw he
        omega
      · intro he
        have hi : p-lo = i := by omega
        simp [hi]
    · next h =>
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]
      omega
  unfold properMask
  rw [Nat.testBit_xor]
  by_cases h : p = lo+i
  · have hm := (progression_bit hw hp lo len i hi).mpr (h ▸ (dvd_rfl : p ∣ p))
    rw [hm, singleton.mpr h]
    simp [h]
  · have hs : (if lo ≤ p ∧ p < lo+len then (1 : Nat) <<< (width*(p-lo)) else 0).testBit
          (width*i) = false := Bool.eq_false_iff.mpr (h ∘ singleton.mp)
    rw [hs, Bool.xor_false, progression_bit hw hp lo len i hi]
    simp [h]

private def rejectMask (width lo len : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => (properMask width lo len p) ||| rejectMask width lo len ps

private lemma rejectMask_bit {width lo len i : Nat} (hw : 0 < width) (hi : i < len)
    (ps : List Nat) (hps : ∀ p ∈ ps, 0 < p) :
    (rejectMask width lo len ps).testBit (width*i) = true ↔ ∃ p ∈ ps, p ∣ lo+i ∧ p ≠ lo+i := by
  induction ps with
  | nil => simp [rejectMask]
  | cons p ps ih =>
    rw [rejectMask, Nat.testBit_or, Bool.or_eq_true, properMask_bit hw (hps p (by simp)) hi,
      ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))]
    simp only [List.mem_cons]
    constructor
    · rintro (hp | ⟨q,hq,hd⟩)
      · exact ⟨p, Or.inl rfl, hp⟩
      · exact ⟨q, Or.inr hq, hd⟩
    · rintro ⟨q,rfl | hq, hd⟩
      · exact Or.inl hd
      · exact Or.inr ⟨q,hq,hd⟩

private def intervalDivisors (limit : Nat) : List Nat :=
  smallDivisors.filter (fun p => decide (p^2 < limit))

private lemma mem_intervalDivisors {limit p : Nat} :
    p ∈ intervalDivisors limit ↔ p ∈ smallDivisors ∧ p^2 < limit := by
  rw [intervalDivisors, List.mem_filter, decide_eq_true_eq]

private lemma no_small_factor {n limit : Nat} (hlo : 2 ≤ n) (hn : n < limit) (hhi : limit ≤ 10240000) :
    (¬ ∃ p ∈ intervalDivisors limit, p ∣ n ∧ p ≠ n) ↔ n.Prime := by
  constructor
  · intro h
    by_contra hnot
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnot
    have hmin : n.minFac < 3201 := by
      by_contra! h
      have := Nat.pow_le_pow_left h 2
      norm_num at this
      omega
    exact h ⟨n.minFac, mem_intervalDivisors.mpr ⟨prime_mem_smallDivisors hp hmin, hs.trans_lt hn⟩, n.minFac_dvd,
      ne_of_lt ((Nat.not_prime_iff_minFac_lt hlo).mp hnot)⟩
  · intro h hn
    obtain ⟨p, hp, hd, hne⟩ := hn
    obtain ⟨hbound,hp,_⟩ := mem_smallDivisors.mp (mem_intervalDivisors.mp hp).1
    exact hne ((Nat.dvd_prime_two_le h hp).mp hd)

private def liveMask (width lo len : Nat) : Nat :=
  let box := pulses width len
  box ^^^ (box &&& rejectMask width lo len (intervalDivisors (lo+len)))

private lemma liveMask_eq {width lo len : Nat} (hw : 0 < width)
    (hlo : 2 ≤ lo) (hhi : lo+len ≤ 10240000) :
    liveMask width lo len = encoded width len (fun i => decide ((lo+i).Prime)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have he :
      (liveMask width lo len).testBit j = true ↔
        ∃ i < len, j = width*i ∧ (lo+i).Prime := by
    unfold liveMask
    rw [Nat.testBit_xor, Nat.testBit_and]
    cases h : (pulses width len).testBit j
    · simp only [Bool.false_and, Bool.false_xor, Bool.false_eq_true, false_iff]
      rintro ⟨i, hi, hj, _⟩
      have htrue := (pulses_bit hw len j).mpr ⟨i,hi,hj⟩
      rw [h] at htrue
      cases htrue
    · simp only [Bool.true_and, Bool.true_xor]
      obtain ⟨i,hi,rfl⟩ := (pulses_bit hw len j).mp h
      have hit := rejectMask_bit (lo := lo) hw hi (intervalDivisors (lo+len))
          (fun p hp => Nat.lt_of_lt_of_le (by decide : 0 < 2) (mem_smallDivisors.mp (mem_intervalDivisors.mp hp).1).2.1)
      have hbool :
          (!(rejectMask width lo len (intervalDivisors (lo+len))).testBit (width*i)) = true ↔
          (rejectMask width lo len (intervalDivisors (lo+len))).testBit (width*i) = false := by
        cases (rejectMask width lo len (intervalDivisors (lo+len))).testBit (width*i) <;> decide
      have hnn : (rejectMask width lo len (intervalDivisors (lo+len))).testBit (width*i) = false
          ↔ ¬ ∃ p ∈ intervalDivisors (lo+len), p ∣ lo+i ∧ p ≠ lo+i := by
        rw [← Bool.not_eq_true, hit]
      rw [hbool, hnn, no_small_factor (by omega) (by omega) hhi]
      constructor
      · intro hp
        exact ⟨i,hi,rfl,hp⟩
      · rintro ⟨k,hk,hik,hp⟩
        have heq := Nat.eq_of_mul_eq_mul_left hw hik
        simpa only [heq] using hp
  apply Bool.eq_iff_iff.mpr
  rw [he, encoded_bit hw]
  simp only [decide_eq_true_eq]

/-- Unwidened packed prime flags for a segment starting at two or later. -/
private def primeMaskCore (lo len : Nat) : Nat := liveMask 1 lo len

private theorem primeMaskCore_bit {lo len i : Nat} (hlo : 2 ≤ lo) (hhi : lo+len ≤ 10240000)
    (hi : i < len) : (primeMaskCore lo len).testBit i = true ↔ (lo+i).Prime := by
  unfold primeMaskCore
  rw [liveMask_eq (by decide) hlo hhi, encoded_bit (by decide : 0 < 1)]
  simp only [one_mul, decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,rfl,hp⟩
    exact hp
  · intro h
    exact ⟨i,hi,rfl,h⟩

def primeMask (lo len : Nat) : Nat :=
  if lo = 1 then primeMaskCore 2 (len-1) <<< 1 else primeMaskCore lo len

theorem primeMask_bit {lo len i : Nat} (hlo : 1 ≤ lo) (hhi : lo+len ≤ 10240000)
    (hi : i < len) : (primeMask lo len).testBit i = true ↔ (lo+i).Prime := by
  unfold primeMask
  by_cases h : lo = 1
  · subst lo
    rw [if_pos rfl, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [Nat.not_prime_one]
    | succ i =>
      simp only [Nat.le_add_left, decide_true, Bool.true_and, Nat.add_sub_cancel]
      rw [primeMaskCore_bit (by decide : 2 ≤ 2) (by omega : 2+(len-1) ≤ 10240000)
        (by omega : i < len-1), show 2+i = 1+i.succ by omega]
  · rw [if_neg h]
    exact primeMaskCore_bit (by omega) hhi hi

end MSLReuse_ColtonSieve


/- A small verified population-count table for packed prime flags. -/

namespace ColtonPop

open Finset

def popByte (word : Nat) : Nat :=
  (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4*(word%256))) % 16

private lemma popByte_checked : ∀ b : Fin 256,
    popByte b.val = ∑ i ∈ range 8, (b.val.testBit i).toNat := by
  decide +kernel

private lemma popByte_eq (word : Nat) :
    popByte word = ∑ i ∈ range 8, (word.testBit i).toNat := by
  have h := popByte_checked ⟨word % 256, Nat.mod_lt _ (by decide)⟩
  have hp : popByte (word%256) = popByte word := by simp [popByte]
  change popByte (word % 256) = ∑ i ∈ range 8, ((word % 256).testBit i).toNat at h
  rw [hp] at h
  rw [h]
  refine sum_congr rfl fun i hi => ?_
  have hlt := mem_range.mp hi
  rw [show (256:Nat) = 2^8 by decide, Nat.testBit_mod_two_pow]
  simp [hlt]

def popBytes : Nat → Nat → Nat
  | 0, _ => 0
  | len+1, word => popByte word + popBytes len (word >>> 8)

private lemma popBytes_eq (len word : Nat) :
    popBytes len word = ∑ i ∈ range (8*len), (word.testBit i).toNat := by
  induction len generalizing word with
  | zero => simp [popBytes]
  | succ len ih =>
    rw [popBytes, popByte_eq, ih]
    rw [show 8*(len+1) = 8 + 8*len by omega, sum_range_add]
    simp [Nat.testBit_shiftRight, Nat.add_comm]

/-- Counts the bits strictly below the given index. -/
def popPrefix (word len : Nat) : Nat :=
  popBytes (len/8) word + popByte ((word >>> (8*(len/8))) % (2^(len%8)))

theorem popPrefix_eq (word len : Nat) :
    popPrefix word len = ∑ i ∈ range len, (word.testBit i).toNat := by
  unfold popPrefix
  rw [popBytes_eq, popByte_eq]
  let base := 8*(len/8)
  let tail := len%8
  have hsum : base+tail=len := by
    dsimp [base,tail]
    omega
  conv_rhs => rw [← hsum, sum_range_add]
  apply congrArg (fun x : Nat => (∑ i ∈ range base, (word.testBit i).toNat) + x)
  rw [← sum_filter_add_sum_filter_not (s := range 8) (p := fun i => i < tail)]
  rw [show (range 8).filter (fun i => i < tail) = range tail by
    ext i
    rw [mem_filter, mem_range, mem_range]
    dsimp [tail]
    omega]
  have hz : (∑ i ∈ (range 8).filter (fun i => ¬ i < tail),
      (((word >>> base) % (2 ^ tail)).testBit i).toNat) = 0 := by
    apply sum_eq_zero
    intro i hi
    have hi' := (mem_filter.mp hi).2
    simp [Nat.testBit_mod_two_pow, hi']
  rw [hz, add_zero]
  refine sum_congr rfl fun i hi => ?_
  have h : i < len % 8 := mem_range.mp hi
  simp [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, h, base, Nat.add_comm]

end ColtonPop



namespace SmallRanks

def index (n : ℕ) : ℕ := 8*(n/30) + ((703383147439395582067753010374709520 : ℕ) >>> (4*(n%30)))%16

def number (i : ℕ) : ℕ := 30*(i/8) + ((1021784272097 : ℕ) >>> (5*(i%8)))%32

theorem shift_index (q r : ℕ) : index (30*q+r) = 8*q+index r := by
  unfold index
  rw [Nat.mul_add_div (by decide : 0<30),Nat.mul_add_mod]
  omega

theorem shift_number (q j : ℕ) : number (8*q+j) = 30*q+number j := by
  unfold number
  rw [Nat.mul_add_div (by decide : 0<8),Nat.mul_add_mod]
  omega

theorem wheel_step (n : ℕ) :
    (index (n+1) = index n ∧ (2 ∣ n+1 ∨ 3 ∣ n+1 ∨ 5 ∣ n+1)) ∨
    (index (n+1) = index n+1 ∧ number (index n) = n+1) := by
  have tab : ∀ r : Fin 30,
      (index (r.1+1) = index r.1 ∧ (2 ∣ r.1+1 ∨ 3 ∣ r.1+1 ∨ 5 ∣ r.1+1)) ∨
      (index (r.1+1) = index r.1+1 ∧ number (index r.1) = r.1+1) := by decide +kernel
  let q := n/30
  let r := n%30
  have split : n = 30*q+r := (Nat.div_add_mod n 30).symm
  have next : n+1 = 30*q+(r+1) := by omega
  rcases tab ⟨r,Nat.mod_lt _ (by decide)⟩ with ⟨eq,hd⟩ | ⟨eq,hn⟩
  · left
    constructor
    · rw [next,split,shift_index,shift_index,eq]
    · rw [next]
      rcases hd with h|h|h
      · exact Or.inl (dvd_add (dvd_mul_of_dvd_left (by decide : 2 ∣ 30) q) h)
      · exact Or.inr (Or.inl (dvd_add (dvd_mul_of_dvd_left (by decide : 3 ∣ 30) q) h))
      · exact Or.inr (Or.inr (dvd_add (dvd_mul_of_dvd_left (by decide : 5 ∣ 30) q) h))
  · change index (r+1) = index r+1 at eq
    change number (index r) = r+1 at hn
    right
    constructor
    · rw [next,split,shift_index,shift_index,eq]
      omega
    · rw [next,split,shift_index,shift_number,hn]

theorem skips_composite {n : ℕ} (large : 5 < n) (d : 2 ∣ n ∨ 3 ∣ n ∨ 5 ∣ n) : ¬ n.Prime := by
  intro h
  rcases d with hd|hd|hd
  all_goals rcases (Nat.dvd_prime h).mp hd with e|e <;> omega

theorem index_bound {n b : ℕ} (h : n ≤ b) : index n < 8*(b/30+2) := by
  have t : ∀ r : Fin 30, ((703383147439395582067753010374709520 : ℕ) >>> (4*r.val))%16 ≤ 8 := by decide +kernel
  have a := t ⟨n%30,Nat.mod_lt _ (by decide)⟩
  change ((703383147439395582067753010374709520 : ℕ) >>> (4*(n%30)))%16 ≤ 8 at a
  have d : n/30 ≤ b/30 := Nat.div_le_div_right h
  unfold index
  omega


private def packet (i : ℕ) : ℕ := (if i < 155 then (if i < 77 then (if i < 38 then (if i < 19 then (if i < 9 then (if i < 4 then (if i < 2 then (if i < 1 then 0xe5360ca2f2ae68392e117599e589223849f164000000060e119d9b6d2b6344308218d32405aae522434c0a262c757b01689d1784d8c18ada9c22287ce2405618302abcad593d22770494d45aa5a8614089851b7e355602e1568bf88056a079c742f3ad40648d1c41e22a6502b96248dea735ca8950119f8246c44cbf10b43307a4c570c944ab202cdcdb50238f12cc383dc8219f6264e4c58b42aa71c8b5a4d33f3243e88518d99eb813c26c73811a0e3266581d892d287588f9265aefb72468c83e5081a9654ef17c19b717158214f8cbcc8b37ac18c54bf11453a2b4cb83a13f666e944fd2ef8a154039ff0a3d9554c2ade2dade35656a61e78bd92676aa559dd3bd3d30ce69eeda6eaf31e4fd5f93ddbb67eefdffe else 0xc0ac9a826b8ea04745a05b13c420d3274660c800003caa1aab3e1522a44b5155941180896a816b1474266d7588898f40c0fd888a1336730831c4901c11218e8021d1461b0180d5c788582a4742d9fa08ac312424892d5073110366302a4b01b6614e808d83c6ac476e0092ca50a614a84d62d2a8b9356c319653818c126cd91500ec0f60c2e0615a9d8d2182f54f00931a610461a81828bc61a44c88c2722c760421da13859b2104ac2b029c3d300a508e9861b265682818992787024225d4c8ed84446e5c16cb430300a25c31934e34730e982b129e91006c514dc3dcb142e644e1194e3471a2902ac8f81c5680a1cb59861572ae6c338b14873440319e032c8231e685da127105574a88388099a947a44d060391a67) else (if i < 3 then 0xb5ea99de43851e66c17e55d283d0c0244630d400006ffb7484c511415c0161a8596b4a171c00e2d050c8b409530c0197c9080613a698cd9364b110a844565866253324449301db2f02e6f1008977014780a82150eaae11483817d0c62a472c280308cf9324441912809c930700d06e0bb5812248c845938db21462d1ccc92c1834c29426c92b304002a54cd032bd37e47c008a48aa32e0c518403e1146428903c80a0805a42c4c525021058098e49076a4626448f309c6b2520cf8291bc083730adc5093211c1328a0cb018b1e120a3d629317a25562c022439c28252c20b750b88570ce409c41063206c478c980b50a0560e57012ca8840a61d0780191567e08150c826b36200ad654be00673ca30ca5111855624559 else 0xaea8f98a35809d569179525183a4ba244610ac0000a085a952b004238a29c30860982146a41a909532438eb84908c28221601d9188881c45009c16123701604484ac5b842d1522145352a53c102605e80848b24268a1a612c29522ec79b2cb618c242e1ca0180b2f000a50c4409b3230686435c3148061aecd9f8078851140c05b0838296320302808f2981148042391b8914542e144d8ca9445083dddc835014462046a0a352d11286981d9228d5442e88092671216cc88a3421c1634248d2692cf1064001da898452e13c015aa029ca1712421c40b64872222704a9188823548144410652a16061d12c82900406a851a1197b5528e3471023aae20ec48b5c2033c078e91eb4220891108190d51ca1022e8a89109579)) else (if i < 6 then (if i < 5 then 0xade8897a2a7f9d26917a5291c3b4bd2205d0c00000cef43047663443486d26028088a811e1b0012a5510c8c02022c0ac891af329768430890ae3170184851a5208a1206a1ca2819e99312448f94a163544a8299653818f30800c84c2ac2c522860514324b021ecac44930a9342e04d1800300025c605f3101326344489b0593030404e496acac18010ca0c2543c220472a44ad18459c02a2d9990a4413512ce4bc11c09333800062c820307446154319473a1482016f9b6c2644aa6026910f995300209658580d14c62c8d991c382206c0ee4203a500a45c2ec1c1b220ccd07e91cf0071849c88c30aaf430c54a001148b010c1853c221ac2144a1d1c2680001e821b9016f3606e2e8c05a928c054270445ada2c14a02 else 0xa8e7692e207cdca67d6d4e90e368b321c5b0b00000fd1458300a4e80050c95e009b10131a8508b0994855002a48910eb26462401584378051400a1968928a9160a29c448598174e0288dc974060102d140009fa811ca481e5312936166d48418240017e280704258a73380c10941511740005c1450243222442481990c8a34ac18069a41a5152aed22c04239040a65f583b28a342cc109c9ba22404cd08788cbb115a89c0641582a014a717d880e1d122480cb41540212a4f4cf12d1806168b0844aa0a6274e9116480b80032235089a2d9207802074000d0470862cc392a083460e442811ad3b424a48aa826816204c505e00560a24e8c594005f2a50e28daa01c6043284e445529094232cec38ca1c836400401f100) else (if i < 7 then 0xa726d9161979dbc655654e50936cb320c550b0000129c8130c418eb9c218218204627062818a1b02c068d3099728602615b108ce1821a08925594502620674c9520184006ac014582e2412e4a14413303211c248ac1a8b2523081c168930ac6448743c4b7d0413c821851a278231c200599016194288c52a9009a44420906102f01e24a0184541a6165064c071010d1e5528e4c2c02738114494738139111382a4a00b3c08664638c382c12314047c3908ec1225ca988500229b20ea3970c003930646141d817c8907244460c8522841a8a05a12820d006c6c3412250b3300e1d8438a8a5284b57008532344c82daa11110813ae4503502180208849341b60196184788e8858aa046a31781210192342d02a09d0b406c else (if i < 8 then 0xa6e6d9121d7adc1655664ed0a370ad2045a0a4000156202c18a6c03414144008d2424034614014a79b0a00508ce1a88a1b3572000949802c242484b1061340a8034aa1dd00698851424028808232458c2c1e437011620620e5c32d2b540014869b242a46a4acc2d949851768001003151512a86044c2a2a04060d934cb81160040b96e18e21a056c641181851842aa0cf4116e2a266015130304a120242ca318119a50c4cc8e492989600e8552d9c4243706a130d15606134204eacba4b114aa0412038b032262149d40980d2108f0e842afad04047155c2da8a0148510918121417c4100a8bb014212c0c7812468a43206846022d103602a11d10e63867820d1ec1711645284020919290540a20d50249a370684c158 else 0xa125e8ca04759af619564a90537ca9204570b00001820a00b01a5404212f58801c1162a8c98a0c111106515d83a00a10421018422f005140c9129080a966e054248a32a7548a0810494b29344e60a75a420e0108d113c3499a440c6c90818b9602a4d049409a946404891518968a41a8448599a0141008404e41038c616804c5434211176209101bb921662a38b718220326a4518188a3220486e14e5a14871502113853460144c4202889c0b65324008a80cc061400a8c640350311c08851818d210208b005988e94452ab86b097b221542a5861a393531c8603013080864a2a81803d80b4506502850949411828d25508a8165a8051080619704008d5840fa0851a8347948a20250a2804142a4353566841d82659c1)))) else (if i < 14 then (if i < 11 then (if i < 10 then 0xa1a5f8c60876daf6115f4c50836cac1f8500a40001acd07184210d1841a210e2655410c42b04808c1e90a0072286580240fe207080888441b504538e0c4b40b19d54080141d9252c222889b8934882060069c002168566647022591ba9008099255073084642c0e580b1a8204ae93a901c306162045601252b060091414a9c15072c550d00b284602ad0629108a00240154048c70e218e34769a00a10182a94ad38580226405934050062460a138c3d0074202d985920d94342a394d13091042ec14240182992086c4aacb06bf20a0e98210758a024a08935a391c5326c40488822821a2390cc22833434a809c103628426c38e518f209520af008584823274809c30231140404010803d5a260ce406180072c45c09c2 else 0xa025a8be08779ae61d544a8ff350ac2145d0b00001d7b1ad51590303a8042ad2588570083d0141880c544624841190231204986948e100214ab53a8118120724f98100211636208d1082049c0120cd4703c200308e507a182d9d0040a45a0142307726949a0005135780e4ba1888a822064921c9632a400ee52800a21240ce902cc00c8714a0486543d7920486b90088ca8f132091f9435601212418c308210c32282c92d311a740603048432d0601c8b1cdd0290003e220f64a1a300440459389298a4688581542ec142086400b004a1721888d78011530068424b8983929032040214170a21604cda310420a5128a84602818a04649196cb42307066bc361b411300aa68a04bcf04506460144832a440cc0d04c13a1) else (if i < 12 then 0x9c64a885f971d9c5b148498f7338a81ec51094000202848260a0540d03761200a064f051841444025015c0488c078491b70042b406a80c86db4318008a294111710434c4a00842a3095308802792160301e2cc008254292764883108ec1772a608ab410a9a262c00025b851741c0bc510a918d540224864166880426b199506d821108a4b483fe10324011f4031801048c1c0191080330481864402802208a0109d19891416884158116187642dc8383b8b85404b18408258c61c0d0381899844260c44a4b8002750404648a462003022c42c25134448a59d091e2ae026650b1c0a803324000c28805bb044044344346396142158108eb1012c0c4a009ac9c02244cf04932133102801b0118a0514c708e18020244ce1 else (if i < 13 then 0x9f24f8960075db1625614d106374b222c5f0bc00022c0ea8a1409f0a30846076438122024271630102235480540bca8e04458c44ab1ba70903428039c20c194104c48912ac8a632821e302303502008c10413038254468065bc883300210241807075704580692813f0020c40850813b4124140211ea8c10640161c32aab40a0708013418121aa744841043c064e04d2192900220c81931322b056200cdc8135b0004665124a610670ca948809302d62cc9904907794014e80588188836646702188a01814a499d880a43d43081c7310940a3008c07a08a883266264d710411820c208c4002830478285f8802905402e21c5da022a12c4ad0d001503514281e8525a34252cd939809330018a381299eda4310215b88b8 else 0x9b240849ed70d985c146484fe350a51dc4d0900002569300a640002168880e14226440261a39844088e911817c0411c2e94692e9381000f01100d53145a859b39083a34402cc2000cc256488a89402200350a054a602b005172e4109016ab876002ccb120505012040360912a4304a1860ca988d74e24881885d2412c8010cc821993006c1069306a302a44ddb900c8820e0d108008632340c15b608409140cae0288918003100b01082eb0c01442418c072121182c00043a58065066c871051832028291c02d627504a11c3589699250a604e8381284366144491161441e4cd220a48a63480bd0013a49a43e244414a30256500050c59083406860816100b27548a2034c8e484326020a688c20c022c0898500c30720))) else (if i < 16 then (if i < 15 then 0x9963f851f27059e5c949478f3354a71f45109800027f9084c5a209601c60a0409282250b166c041a5ac19c30a000ad100901408a486a02678164040da0d0928d244e40050a271a17008120c041230468242100d713002800a609ff9546c459f109123e4108902913100060a410cdc8803042020500cb60ba1764a8448a55234048218e02841d27425d10d0202c644c600c49e10662008165101c8330600c3a90069802286dea18881d0146184040728d37a4a0d30872000208d056519004100a008e48a020450cb48bda2600506004c21a2e21632058d48169a054a22408581a3c55048904507b8d25ec0146c252230102b00111962700e214430980171424b4e842630a1064e85051851527201191438d10304e10800 else 0x9ca42871f370d9d5b949484fd33ca71f4580a40002a8534aa80914c21404c01b0860a2e946801f0421c20d904bc0a3110848df518199520c2480030401512041d3134d143508b8440b3cb61468080259488011c21d6101eb2a3466b0098b16195146212d48140400647442120ca0248a91a010b3234144d482c0521a6624c9241b33853042b88488010b02060053c105a01688183b892d00050065f09092190168287640988c42880415829a264400218f02c21c21009075801b88214ae05c192cb072c2c88300341a3700056408d41a204a588cc180aa4044e5064a87941108a8b8015223450800880bc11451a4415252008e2600592850ba0031083880c0d79e3464fd550088a144e85504881a024200c57ac20a245) else (if i < 17 then 0x99a41855e96f1945a147480f7330a71ec540900002d1f51582a9289a0b8d01823c44589021422e3430806c231500900482a9890040d827408f2b426e08c21140876402c9a2003c2c122455da58840c61cc00330104af024640981a0db230ce207950642314c88d02c800a4410c105401aaa320442d3c5aad037602482540a08604845079534322050c841811c00832848003498010768c940450d0807022f46490200a6560111792041461222176d00617432080149904b1658a596140122320444c29908a16224459640253b404822478100b2005060cfa88668e04804130c886322700019f02f103108cd0acc12100106e8454410486646021e941343214c0e126c82aa9638044620a0a2c420434150a1130158a406 else (if i < 18 then 0x98a3b849e16e98d59142458f231c9a1d04d0900002fb080958a605434c402c8135180708609140a4a8028c81a501091505a08d8e98440c120a75059303200202ec9c002e1a40c028cd18c03811c0897650d4a2678c55aa81912526240c128324a4030028cd025202302478605325be5204110bc8e298270a10f11059941048490a8b2a0060e825330109045028e80809f000058840a1181e9d00e2a42d1154080762ac02998808018490d04804b94628c02448c20c4068246819388754409189806d2612840877084507442000fa136a31366200379242031284711889853602063106804b02100a3d0ac04b00274a90f11019305044096b037080550075811854804288d01610983620200088c961880202b03ed80a0 else 0x94a2d81de26ed955c14b46cf43309e1dc4e0ac000323a0a2100e283380cc384580c90391d13654a25048018c2c02a4200c4842855304b0510b802a204cb14a40680846ac18111852270602446a12b08407c20080d0308870a0081c00f532008a4928c22887112ecd30829101060070ee00210860e40480009e8a01a0e0604b13041304200b58ada810088544522028204035468b4093016a491058712014c61487404b2b662e91004a1b104604a04c0270ad14ca18605142b04402a00a09c3836422985902e60b34a038b001868770444c611289313168844019800a7306115450309102aa4d10c02a38412055830a89a34686f0a040192804c84900900128250e8c1243808260061169097e20318258a1c8c22642807))))) else (if i < 28 then (if i < 23 then (if i < 21 then (if i < 20 then 0x9b643869f1709995d549478f031ca61f0510b000034b820506da222d33024ca2817a200040118509e8001642b80b08379a15240d00511aa30182c84018cf26640011a10a4cac010444e41b24030302e4434189980624b51543a2963528b046815827008a85e0921d90404038271a380a36c825014b0411200a01639244a504026547808c190028fd8210413d34405418885a854320906a19c200038408d4d8b808474c705489223a04249c82d92b85514068f410bc0904c421d0c382a202823190990a16314240c202883c11e8804cc01421022200468112ae462288d109a091702430380a7105524e8483590893012c811843a09460c02d8941228210e8282c10863c01022522ca20ab440a14b090410c2744d86388c else 0x94627809d36bd895953f43ce83189c1d44b094000374c18190402a640512ac29130081871049a241c899329b3896044028c0908d25240e000491308e1020fc08ca43003048198c12ee831164e01d021c984646a1518813224500058acb600c22880584421188118c00915b100805247155912908028a241752048244e24810c88030222e4010c16920748c182c400b0b2002588682a1071080983193cd9b6264150c10790d0260c0990014a31008a997485616200850e1011800550a200b932000326a08584260000040e0d8926581572e15814a9a231240948489f0052642104ad0742201c8212c5005a025c2442b08a58253041c1ac084150208a8261294932188c0c381113d6420700748c330102000ae884802446) else (if i < 22 then 0x91a23801d66998558539460ee31ca01d44b0a000039c30a09d0c400412454c2180991802158250b882100514046ca1118014220c60ac811080326cc00243490840a415d18005101442eca4401a38034814318a03a9706ce82d084a0077c428c018848b246ee070400111022e80b808e889222289600210847404115011a1063208081fc0a401530ad5900aad00362291c50026141440808e0b601904801090035208608830a481e232004481439a8135104a491ac254830186114891fc0022445d42425096010c45b440b08101e8043c819133000a844c58632800c038a8c1213242aac0681a6695424c542583a284320c180880072d424800040a120c0168b920d01e024106d4d90082191246c471805c0061241c8c1 else 0x95a2981de56f5945c149478f6330a8200520a00003c2d21b443953a838139289a766004535521c0c0344f0e0c8cb0a308ca840c3818a6488d04080860c44a414c048a2913008400012041b42049808993422424205c910828e31889805007324450821384a471041022d10537303246804a94152290780c8a99a6222044e4074801800032009c5880b1d0260094288c2b60080056e083102506834ac89ac944322001dd20434552608878859a1018a087240012d026c419680e08d22cc6900929a20570a20c400490c14c4040bc04093078c2011814234352641ba407208350c083302a48140869cf102898e652a20445845224460358e1808b502a8c408d16aa11424141691010a06463d040ac3086242118b880b910)) else (if i < 25 then (if i < 24 then 0x94a2980dd86b58759545478ee30c961b44909c0003eb5212c8504b41843034264582ca832070028900c0073410204578019f2c53002d928b3a86200441100818296408498742a132148a8100d1439926a8490a88e49503009c0908468243285c7a03331911246c98c02083274a7083020b8006249803084b204000e58482dc81108030c248c00a00209020138c184042210d000c3c1544810c12513163463c5018410021c4843a49e8af0008bd4202a307134484dc88a826546864c9416032448680b0826a8156402412d3a98c13ac418001d00636e07830934838258058a1481b1421885124c30310422689a780189160c60013010412008c10b500f2060126108908b8050066500082e2a045c620280b3b0540c8205 else 0x9562f811e46f18f59d41480f8338a91ec4f098000412f82882160041e0d483012e39014208d1cb30bf40800098031019600890e60a112d410800165840ac658e803a032a851780ac2010000c632254645280204222418090602d33089162c0a30124847054838c8222a8cd83915917206011ca82221a200030c348819d1042e4e052240a7560844c0880a81488b1320a44b65448002a49a020000270249073255084050440522253c0208910a03c14a8ad4b0081802746741f90570c2280090102ba100284e4a34a470a11c840001a11083300815892ab1060e80da04266a51360a58608dc2827246ce050428336e8152048101e018e4104900d36340a3d4143832804c208bc00208554a218e3016c054324302802119) else (if i < 26 then 0x9462c805db6c98a5993c464ee320a61ec540a400043abe2110c428041b81a2360c25140831006440c00c100b90216ce818025fb00240884889648e1086044ac326310324906350c18c0222348191801f2548e0014182ac40caa0704b07121102044602da38138e649180192512a6048cc0402942c4310818492a30e4042612c618228a00280141934100157a0830341680b1e01aa58c00287057c23108000c4019118a2425480cca4072920580e17089478c0264043243c22e00620da1d2a00852043106409080308088038200a222429599012488370015d940ce155184088809e18a40a40c7480bd212044118012c4ac0084344693521503a2a432512d00212039d1d1aa0300c0411581c720164e00e44894b005a8a else (if i < 27 then 0x90e217c9ce6958056d35444e7318971c44d0a000046220d8350919036202340290698400ccb928003d860200080059858014284d3102e88870065c9992b7040400e86d48d1b9040601250086004400f0a9880e2a25a495e3402229202424d11156151284c806811581130045d0188902204499850078304760217c1a5800440004d581402906aa38a05906241308f000800f91204a8840001a1b05c4d8f88808b7048041000148b23508d10b08450821e62089433411220a0450100cb066221900921180034a21c850629526664027c973244244b40c4a612033c41904c808282140641c8192194082306390030e5344012a40148a1108096e00040430a030d55281842160554c11010416ae0140d2098412e8a0da412 else 0x95e3081dde6ed995cd4b490fd33ca51fc560b4000488e000a106041426116396168045b24188185328cd4c025490022408a2c22436006294d389878a11422542401134000a64ca018c80514801341a2a2344a2ac940ac832208e094800ad17152051000010b84500ac60014235264088800190062384305508410a010a0ce01ba80152603190d0e60824c8803c091504060a8c34415b8d20c20185da0100308cf009899c04424e00489218010582714111d0190708a53608e6266660443241b28b2020711e486083310a28c11b8c88214a501453a53203a8b4ca890402140a41c0c0e11900a029020a4325206219040ade0f1408e9018a171415a2003a52052902e0e5540028245302841a02d48a060c70f95aa482416)))) else (if i < 33 then (if i < 30 then (if i < 29 then 0x922227e9d16a58455530408e12fc931ac4a09c0004b0a5020982910185128041088a332d4608200380d92700a8cc6b01d00844086520812fa03380c4310b02295500dc0001341052aae0c80015ba20400402c9eb98406691204a3580040a8ca8c01820564670a1520081022c708000a01e074cf142506a8b21e8710f030aa92026a4419183095400d46040a0220488b44c53171c3080242e8a24122740615392481876021d27125500002808a41042b161e820441a0183400a0c04502d217144080398030a050a5923d38f00444e380d00701220a0d0a103582252047874488217412038c08890105062c10b020604300c28ad90502400c2894a80b4a060642407428020248051a459810e42c2290c4a003614c401244 else 0x95628805d46ad875753a450ed3109f1d8520980004d76789991c5422b48802a53266202418cb00a00362887ec9369003645c170a290a048e8414120437258a518d809001208c1c0cd1cab2038431c5010123556208f80a743a040c7078414497100264a112048620600086082028008a2c14c31d9341c868ec122d3400061130c9192d10c6408110400505c040878aa8900142ad524047104184c5091921050420511a8816862080254d12d202120a481b18902c402ad0c8038e88606004c7c02b0511e001ec8a0b3024042862595280442048a948a806344a802450b28c1006412e415292614618901935120282188002fc0043a011190190090388244c1a8411434c958dcb6000460620d90b13255280a51882ec004) else (if i < 31 then 0x8920376dba66176525243fcda2d8911bc480900004ff98034a61e80850a340405189815c80122054200821000242909291b104240cf50018e48244c02029db000506c22cb842910804882983520829600e81a0404b002488612c8061091028594200c78060820cc011510c66868038010209030880d0487200324234078b3911240c641e520cb4048c088b103b1205e0400410d705520835f14a508c2088248818f0185100010980878c106a4038020900272011b3818912504498c18098004020c1095155065020d01a12849130620489034c3851a0818008012310822c5c1805803186143219ca08000a411090ea16660498c4ca022b150e381081020043022453182a1e0044c8a902f08a0484a01101d2014266100 else (if i < 32 then 0x9422c7f9d86bd8f59941450ed3189f1d8530b40005243d4640d08b40e0c0bc41c023628008624a700205c21821900e810026006998e08142a454630388ac350824554296993284f015830823324860049288841142154a0a320003c0c19483a08d602e41d0d0208050060d0d01691a5180104a10019025800d2a811882622e6440109a1627428c3102080c642060d10a148b00089c925985b10564d00910699600e838a1c20c9240c0c5b4905e0820a811208b5924202c808cca92110286a94108542b10402c4c01900247420197000d061246488bc1682526008c3c41860430ca10149129267208105d038126012495c0426122014881a0410e18270c681242238c542a2010811a087448a106c25510312cb057500e9 else 0x91e237f1d66998059d3f454ee30c981c44c09000054bcda0334c110081880003840c108804864222cd6803a00941661020416282140810ac4a54084686a0848896b60042002990983825a864c2181020302488d80146ac55a0b90502a08160e0d8f34a81095744048b9808086468ad20d94cb404080400801a00548c004401422c000808a088443d6508e1844057851108893081490026841c67008bb8252049410186323004e1aa08210150000ceb52342e062630811949aa0582059150321140aac12440cb30630a355443c026044a8508c85a0a31c01887d2051a10044c48d28702420a4c1480100227004142417eaa000c3cb602470c10e0e829099906020090528b023070aca510d820820142e4101b1098100c4))) else (if i < 35 then (if i < 34 then 0x8fe197d9d16b58056933448f0318a01d0510b400057230495891c98a50408ce80310950580306208361e200c3443c9040a200280475a4020424020bcc10d8100206c90d044a15126788501312802c25138021201400ad0af40c200008a556a030110210c288591b18835e04c4942620d1588843b08a0941104646f4030160740a0448be100340011e3110910404208e889a03850c851b48a180950442c288024112240c98010981100c22056028b30410e981080c289054200024b4c26608828d809d107212a780401a486022e61831040b627240c0452088002e829dc09b1254686253613122e20e095855888062180802108181120a2a802025828072211420090b946a2190b426406532c542418538740a4b034482 else 0x92a277c1c768d7b5512d418e12e48f1b444088000598a2f3264080450500813b350208040004003464206a108480428c04801848bd250615508b3c0373a8d54950f19a12ccd8844138320726a106c02002210cb1a54b41831060280253f434062008101b0301504ac401d24210050c294ec2e38c20601014d152a1412a3c00001d0271c0c49241a610038401d350240d52a0c80111b11a120e500b10eaae402008b218628300208500904e94128c00500b03a4544c18a081d51a138c3880182c0021605945419c9800ac59880084a7222654600a52b4208810290265040220c03c89903c302424c2d20a04126219548054310500ed5c0a182105c801014020826462152080f2156502880192e10a052c1050528003002) else (if i < 36 then 0x90a197c9c96918058d3c43cec31ca31e0540b40005bf414e0048c9a604216a087411041603e2694c1af110012404a04a48295082dc0c50981f060e1108ca029021443d180182a9048474420875b941a048998940221600090211d0840068804548a4993428e49240892260ca9841014524022a2004c990084164042080002a04c2d88400b0286504b9881ad2053428800701582304824044118b8101060568caf62223a860de405004028a1c130228a2364861188284803308a0c6011a94420881b0800b9451406c030909243480b4348802144340c90a4a2c1215a4e90880d5110240ac69181aa841a4d020c8381140a881681000161246908450a10c462c00905a87a0552010315a4f2051020d1a838e01362410c7c else (if i < 37 then 0x8e21a7cdcc6857a5412840cde2f4931c44b0a00005e5fe1944835084086902009831ac1c104122034346c4425304201502000089200064c60c73881023518801e2486509070005b750010a360000b042271d0200e9409a40012420f84c02561225c0a12b81b53123008cf1c818ba6200001e004589614c1ca1182c11004c848109aab62648a1401a4237140225bc1360a9044018041330a1068e29800a47024146512242808520a00950430a0a62a4b1d090181455200429400800542c057a00810c3040203c590c2f4024c1131049b850ec00fa08208504a2400a41ab11038641145222804008bc09088701700460a700e323108c80035004804262991580ad000324901181160b30882de019821100c02c0f4181262 else 0x8e6147a5c16796e52526420e0304a01e0550a400060bd620481430591302000e284c50270801ea300d11802a470405c900e0ad1600810a4330903020703f01f18022e228c1ca0c8a6120000c8a4c1062a0813dd2253100284de002161560022501898880422c88a1124c0a3486c086585b1e018ad87a8118a020cca40510c02e170000b24b029140a48c1a01a481310e58010209160420200c4025b8144c011012580211082900d00220058035415a338812aa612d0320063400200088109234c45524108e1805c28dab81519300804802800814020404cc0a6706200010198015a85320b0d8c80b8c6106b09001008113c0414248521c524214220901231022cd850bfc32434480e452330d210ca12910108345e0509)))))) else (if i < 57 then (if i < 47 then (if i < 42 then (if i < 40 then (if i < 39 then 0x89a0177db86656f52920404d82cc8f1c04b090000631a443c10316170630304204324120a906833280050020154318230488f910514e080080a0411a060e21841124d11b8002a08c541864106640941988202914084db240048c332210b148010205640042508426320601d812580004e860e65a858c410078f00b8b8060002ca0022e1d1444082908903130845d02c3d5b2012a410680800050644180021e3020a08c154922190082901c0b813a0706450a024eb47040808b480004428a094240b40563c62871921b2860802c8c9a81100280c06090a20d10624c6600040104ac5088014a1002e01543830c2d5000408e00920222623422813c8d406041925106ba110091940a44225400c13400da213026400419298 else 0x92a227fdd56b5825793141ce230c9b1d048090000656631c2244c900ca1007428cb1a348108a21c81480032416344ca159092b181006a808c32a9014024c48102520056a10845ac300040c559090902f4246f02cca0111054a000192d40826e0184d81e62310a2554a88209442201c6552630e30c4a840c20c05440cc102538a96240831221209241108649e03838550ea01c680520b7064ad91002020360838860aeaba114c4435c052290440442209bd9005040889480002232c403418e0844000800bc80ca56120d08602e014162c285700101716228c10c8c88021e240e291800c322421b418062940ca286e9814b31406c90013d0826420219718202e40e0990a08808524a8540c50640101429458d080a403023) else (if i < 41 then 0x8ce08785ba6516851527400d92e8901ac4709800067d98102503510664005187520c2430244438034a0201e6ac089829a0260045fa48d22e060800a419720a430cac76812030000a3414d168a2426004e7083001428a60f8090518020c2522c3808712c4c128021025644690c2c8d63f0040114cc19c204540011300319003a0c1e2800c03738000850224123286c80100ad8424480015492208604c301e12503751808420116d0072462c8108e0841480bc01480330700c380900380821c0911a014501602c08b218c49a6180906801c63a5080852153160832ea004f822038264090049044184126113b582124408205bcc0880c0006693440512402020890c89500020410e212e20d00ac4050408b1143004dbc801 else 0x936247f5d96d9895813843ce8300981c04907c0006a31a269006062d001a280053a8841808198d3306541300520066e20834930211134438a008030c24a4685ed2002946a28402118531200099920156901028408d0b211840c29405421113200a24c7030e0206c2b0c5991895016864021b400527027c02015921424aa89d126036340a0824508a272182696042020362c414b8901d04574448124b00840524498103269b52261c5c4121810004319f00c42022602dc0d95414406ae0a2009c0c324814c5c00ba0222a480403342254407109921d0314aa802750c9900560103c188a844486107048c696208c092511c08132202cc14214081600f140918e0a636091591309920080496082980022a42920c28185240)) else (if i < 44 then (if i < 43 then 0x8f2147c1cc6a17c55530438e42f0931a8490980006ca2726010ac0a035630c297002458000ca900d41b50b2560308888c0121500246b93248351208452c28108104058740328836080482113981a0082c0400a511c24e09542808030034c81d5010624450258cb8b08231108b10a08d38232ce849b4001b36224601c8880a00248057c8078841780400280603547043991cb00a222600008c088003008884fc299850082a036105d1200a0e8e289d504612040e18126a850080c8b40421b1344840098943a7706501618281a54a481289163070102a5461b68b0104a1c0048ba08544c68a41041014586080108e828016800708359090300e0c280fa1c00041c8140023415a0810f029218514a0020d921080208e51cc else 0x8da0f78dc0675775452c420e02f4981c8490980006f069d0fc21044250415252a30400e943018111034e2457100792008041520a542d1008591503868760208c66908d344746408108a094012004e9d210b416c208580801902188249700418a064c9408492229018e0940c0308214481500d215a2616648e4804039108005b2c162915508801340e50023c4a888c82811100ab10502822c5028884c40110044ea211c52a11402440c25c83aa824227409988509204241e0425e07006444341100922288490010b007400609f1414c00002c249019d619018848881b0525132c40c210688811c090068b07a652006082430b89450a51a092b102108464240081292388c0e10858ae14c4610d00080202e60c0918c3103) else (if i < 45 then 0x8b606771bd64d7152d243f4d62bc8f1b04c0a0000716587064302cd04402000860160340900682082143510f1068a4a419700e0204d08a5221040026040d0014a140c6bd5709f4014080886100968470001d99180108214a605e199902400490dc01a78834a20c2c91003451080842080a1c3446406080328d002c08a1411318140ac9e208c11c1568044141db200486e11008923401c288114232a522241151198400012cd4b600a8924044018711220823eea90a0257210088a06c885788420060e209b20310243020508803740ce9611008802104197202582102ce3192810920410084088054220528902453319062040c020108813200919511218a00081d8440219214e28838c9ab9145a47c620000052206280 else (if i < 46 then 0x902187cdce68d7c57137440ed3149d1d4550a000073b208100c293250849a050441a43042473801198104041894a028446c610de1368a240e22914400499162c1110481a810662150c98e1103480090442250a21247419c0570b02a0083090231d7442d430027214028c617a48250260a0c810800dbc4060600090290c12082067000e04118aed80427a950282290181008a240a2cb0009f3e254490004069b0044a98160118022742804d100aa2420050a90196a10020f5d9482404210ab86850880025049157cb460264081442c9192010424868c28e0800a0500212232032a265b0d8081f540400c68091a21004044852033a21481d881008be63c6495281180531083c31481604220424234880b4462ae14a89a03 else 0x8b60b7b9c76697653929420e9318a21dc4c0940007617f00300cc1e41a08000006204600501900621110002527310681b38000184624214002110211000435129005144230ca02470243222181934984430065a8500c1126ac1043c339084488a59553010570c050099233200408647b808e9043800c0e10402d200080820aa8b903a08d7e02c59e402c040150090f0204d41a130a02438681100a6a2700a200588012301404204049c8824226c00900451220c40820c0ec9420088003138610254248a480e10a148210ca4bb885112008c6512010004410091aa4ab6326d40040e82e02489520c931820140cc000ad61055c42db013e008128e103081f530040a714b008d2521204961935401206048cc88520216608)))) else (if i < 52 then (if i < 49 then (if i < 48 then 0x902197c9ca6957f55530424e52e8941dc4c0900007862409881255104580480e0180ac04e02846496aa222400028020e265602704c52249914a099521009810142201701989a324409c10208b964a445324ad2106000b4e500102c00207109c38a2401c8a52a09729742a0a1041a90881604001302328b000a8819106321670af046c0290505c0384442892a220c086588451a1684081002e8226224314440e4881264b08c0994986044859013040e0060092b415310160a057048150802426d5681508340e2f889803900320c78080039a301a8d115019000400ec524010602124010008a9a2475ac0cd001949111a02c4ac1048d442ac1c0802f0c2180289d00011254684c745804b934024067c0820010c20084cb8 else 0x88dfb735a95fd604ed133b4cd28c851883e0840007ac413400700890a503108a12e66014180114022c640380a194240e8598113c0510e84040c3e58c02a83cf40a8b07608a0ca80b092c544a91e898042021404411c00a026462e00208898a25468c3a0a32950280182400a180608268540034011306a00088ee20708018edd1410044880982c0c110722e2d06928b093428e0000891145406616400ce3c10800d0951003a2488515b01063540220022080c0d2024480612450103829c565039a41304d00999030000080836c02094020080acc04ea0512844b459d2240000001141ac0a2444516092b6190184205740c012428099200041880062000b001412148ca01152058823600ca0012812142080dc80a90200e) else (if i < 50 then 0x88e00761ba65d715352840cdf2d8921bc4a0940007d0a18c50a8420395312c0c04c345982428b80c080b0c102045514018024580b8e8529208428804f180b02c630c80cc504e26426405030044b04080645802140024264110d902a140029020c06b05208838200a178831460c4dc18613008cc8130000a1512250b142281b0708a10408a00152c040a080841d4500a4071a631041ea015900123003888066890e21412041c699888122c25098025c236204890d80002b25248534028721264a148800e888628414700a149a448c818a0142140102a89a808999204c4046484400102414624a5221414084a290e5341148000518ab0160a04824c12c081240500288f0380566750b024a2822e28d811850bc002284100 else (if i < 51 then 0x8ca09791b96516d5312741ce3304981cc4c0a00007f588426c0204220100d007ad11405483130826442405a85a183c0006a8424850973180c50000408906e8899d18ad842244009ac0700f6520801a51b195410a08349284890642404bc2e50611201849000726006808f2414a81338440c1c0f2082486610113c4301000a04a0af2000446900c418c3041ee043a11300201e401c0018802508c310708548120420c808980a04048a04c81072651020d41112724014060120201011686207258220d10484038d0dc0e070889a8009e9b048078214106216108b14490180800e2513ac83214500425c810701a32040c129b083a2224409042a20071600c31887080464a6024093e01018428911b23a104a434850a32091 else 0x8ea157adc868d8156d3d458ee338a71f4530a800081ad40000f419411499416268940228146420a09c00481844c80158522e0211e8452409b89425482d00428b81268e901492112022086807c2c12404803823c3060a07000c7100ec0c2540c0c10284b1242445b201d0040000008e82213e10643588080d240386045c0a28271420099210d81012804964180080226211310151100586100e9820a000cca45440588962e6082980b3844022102bc1022f620405c843420c3240801883a028104a4451098282048a0929111a1017a001084a3625622845f158602c1004c590105911300c706512a78811a0cd0390883963803864080c2212820c4889a0a402846c431bd296410e90d90a84122142119a91051201cc30c))) else (if i < 54 then (if i < 53 then 0x861f7739a962d645011e3e0d42bc8f1b84f0a0000840c08092100104882162000a230448c0179911b8402085104a6600650020b800a0850124382b01141d032211884acf2840682093436403054081c40928b95208240018c32850ea5000001d280680008c1000010022e52c121e0b4100c8471814393006884042789a30804932190181026438481191272048800c006282624834c20046140508ed00d00384004e60a503f20030001095c253342004088658d8a82488c10003c11846ac0543882c21422600c08062184300a113090180016450325828054242900291298a21008c60804e24000288d4183409620804005112285002553113a129014088a310c20e0460c910c000b2626819218191b11182d40282da0 else 0x8be0c7bdc96ad8255d3443ce93009c1e05009c00086423b704c8603288442170c42c3118c0aa106e082043651613804040902b8821060c22c2c082012831b0011089400080028194816428c8c7588508210e00d00a102410082001932a98702005450011200680898602d711258a1513c9502166008014ca081733862061c2ad03044e0c120251204102d41181242c446250f88082060020894c0b51111242e020500d391400d58298a21826c080c2c30504020aa154827a305580688698c022022a808d08b416014a19a0187821012480421284b1224c84c009102c26840cd908b420048c014a41e48a1160409452bd060160114242443a20a28864915c0145a8094c422d0032cc402010ab207264a89993062200822) else (if i < 55 then 0x8ba0b799c46797954d2b41cdd2d49a1cc4e0ac000889d42c8858610e42840068dbad12012404051001103080193f406693000801149a84a9104a44828040226624c498098a21204a0803c01e1a25401540008c194046192218243657a41c9040c08800a0816818028740840070d904805500408f49e12415aa8d108042255048405c51400103e001b042b20c72a2cd94484a0121c0e00c0044122180543f508a88022a6902082e1463241d5008cc08508491f810429500e29098c83108074031449049247640ac28002722052000341a90201002042202c08c0444f188c3bf02040050ae08402f00223000928ab94042900619820261665463812c852228210858040800c4109312b419264244114a0c8e11040c8f815 else (if i < 56 then 0x8a1fb775ba6496d5192840ce22f09a1c44c0840008af20600f10c4b97b40c1a14400e84798900b44625d23886628330800f211b110432a4400812021400204948361085004b50e000bb24288c0085008880704187001b3a004803d85c33a0c070a00834045b010001832004d80216ee41a10a30603e0804840241f060460c053861610022ce7433010704084d1002200314c04125100861180c040999000632208160a730c5600009040900c40889848c0c7052406295c1181280304309309050142069832cb40390308a94200618b220450468100164400f194090d2a64c80129d91210018aa0845a98252022011143300d12e2648801442b6346484c00b2b43482910801939b6020a81e007201014015b900020c102 else 0x8fa197e1d26a98156d34444e5304951b8490740008d4548a0560d2002026aa60e00093054040ac8508500e60c4b004128da00408445250011b20a4183110431c20e6092200240716841100516101704024a48304a64328200a92c202176604be9204101328e04a8121a520c078564380086002652dc8152a758410830a82201184c01242583063a4a095814d12522041e1400a181184400d1901816222841cd2a1014200b0188a4286710a107e48350050a2ac58808e181424092403900d34001830832b0916482984588aa51160510601cf1020acb43480261473a0c1e108182417007511009402034c086c0a1123310c90854028a462623828133691464a88f88b408800ca4481c90085108024888b280004002840d))))) else (if i < 67 then (if i < 62 then (if i < 59 then (if i < 58 then 0x8de0f7a1bf64d6a511203f8d52b487194420700008fa6500008211265008098910056200d842642815ae1434c102044142642209aba026cc10c003c0275080083d10760a01883980982a9f1100115e105302020c61d480482436a20cb000d48d70887d0d022718316cc0088210bd226ca44640008a43c0311b0928030180a81440a9347168490240eb804424a1201b13201104a02112a10d21a2084c10801a0220456200ea20374284c84382981480885300941540e8d0001b1d236040d00e902e141242318748101500288856480894360449568289a1424445a84244161348112a008a8401089514801080030e34608928a700824091407034520845e209060a510048915294940204c01003091022a08811490a004 else 0x879fd75db462d614e5133a4ce2a8881884608c00091fc900840c0281808006205520881013100611280bd8200480142402018a02a450581001a01528214392e288340c90a08a5ba11242054608401811204546c3020030e2000d8232043042898dc23a3f2140291102c119450604bc10549532805d2309aa824124c5600a5316524008109124a8400e74824843ac000088634844a45622cc22c0d61924a0401782022106ec88340815052100e1201012000040412d90168002402d2b185085206494108034a213a0c82c00c5006140181148119e22400416400724718c018942240250884458d0822800ac118001200d0248808191411b0484888cc0703a004c4140900c0305401545082a1830064028c82ca0602824a) else (if i < 60 then 0x871fb76db163d7053d253f4de2e08f1b04a088000943453000590425aa0850900024402cac0900682111425121127c920400102c80803224408800914316640000c80b84302584e19411068813002418013ca577226148880938010a108c4a528704c0450200382505a80002093a8006000da9083804048840298a0108112e5413004d01600a04579182890364489280c823602c14d20a0418700058438120260744e1538aa60072228126080480148081180b101124ae2894421088620c102151c221070c21641ad0b234409c6842c1a8416a040c00a414470459180b84082600d80c01228301c0b080c028287044a1051ac882500808c2d2151214a22064830021038468f1181a81000050100361095608292b10658 else (if i < 61 then 0x899fb75db665d73545233f4d42a8901a04a09c000967149210084c0602309802643197026a0a502491079b00a40482a88a595730602c61b3c1310810862180430624414610c4006d00300e200c02112066a004190882b5210080508806225084b18010d088406e44aa0901191500144b104610420a90414052800280890680330c72001827d0890b7042ec84d9a908240ec1e74009042064606b1006292280d0411858b10460c0fa02482454a4881918b21c2144b030888ca4020234d083e40220861cb41332a24100048000c0840520595451000402ac21acc822393202d1051a41903060140842500846a2a04080b10460604408c000012720890e1240110220e0e44205ab0622811441821402c0387e190d9040c88 else 0x8e6107b1c667d7856136438e8308981c84f0b000098bd0a073421b894420b1ab08742626c241da0b1c24020c408913641b10e06cc08a200a700cd41100050a75680128182a310300690a00d934074805841a09a262041091029528418aa90950cb922162800810ce000224310808eda344c240e0c150a82028f0a941120001488083130409310c0450596206402098c400290052c208ca48970006064d9401b028200a9c3410b024520818a5ca4326108c4c31120198040098e29028ac43005890402c033504718148160212420ce14b88125448d589ca02242708942f42361003e208408a22091302445509a0a06428640c10c811010a110b905086246a2408914202014204a4008f8a506414430ab435468c61410ac))) else (if i < 64 then (if i < 63 then 0x88a0375db5641675151d3f0d92b486190450880009b25b182570aa20428a4025508651048329212502406e580982202050110011302304c12888ac936386154182022f440064bd1260881084e48a00051c104e610082020633a0b108c043951288094210920824282c8401e002106871b489a51412ca286a40408904244945001100018c956e00d82a16a2c90900000c032485505b878011c80c58429425560010000a8292448628905a0131012a21865258053000401382418564625494d10c3b110811608ac01404c2d57640161000ccc0aa190a12238200518140884528d94302700140260431c8b102420204184984220248008840118113c2600250629840840ca290c22c1668000d03200e304c6022080d88042 else 0x86df7745aa619614d50f3acc82747d178440880009d700ec100d00319f030c500c406a2800c21804c33934110a280098140100c46813cae20c468060810206056344308a40750020c8c918c0d11864a6c044801b8c108011ca00a82a630830a8088518214860a6401482544220498840b0320a8d53005d340502048088433840ae7c20cae3a056820009405d0c048038809a4689152c503901c81000227d2381708805841102c1a004128c381511438c20080c611320142764e1128a091c500c813b025ca44020c49882889054e40422108a8000e80104191211200ca1040a2201254294601000800340703490469242201020002408012c450440061721009007032831064220c408883450c2b0494128104428208c8) else (if i < 65 then 0x89e0478dba6557755527408da2cc90198440940009fb02c35f220182b009913420430404794a801a0580c8a141c1834202f0309010130108118408c894008e2d020207124440c06a523604052871135292054200488d5a6200214461c408703300880c794241820424143200420602004d728902100684bc0818450401800c920904ad140c20434366380542212bc31f01104069944959a432281052105a8e0060e101020d26040c008c1ab68d30686861c2182040c0a1ca912033310410214834a852808d0348218c01e420265880243106a05400452407821084530293542a2dd8810c344220005490880212e05900c95b11044090618056a900020c41c100000004853d09a0a840820531882c81322028cd10d0036 else (if i < 66 then 0x88200765ae62d664fd1d3f4de2ec971c04909c000a201445023480980b84220ac491c1521a0504416f0052900444c112909020000a482901600640660118c2a68d408824d44a221a03223c47003091430ab14558e01c25a81431c0632100200570132c0421c00c60008b0e246a082049303e10809101528e2b100a30389344812004a0da809c00440454a2ca48252108e52009340020882404411804114a215802262214c43006813900524880021041192100501440b8a604606510420413640a0049d008251424001480902a4420c1091106ad6422d08900ba9021a4d874424311004e8c30020429002a44c891860c1462202bc223a402e08912080e2420a6040211402a30eec991504a0624c2088540c8320524084 else 0x87df9759ab6316c50d213f8d72b88c1a848090000a44709e8800862208648609438a112021a49878165100a508501a00134a68368250040006181c0269206542e0a90804072142c42d519a220366400c18a23141c0951049de0551a0208a020084502218010021201402205940c28230a890550100944200e0968a462125a8286051a02a10a4d43cc09820628c4800d2220021a4851003150003c2c8c20010b800c610124910b5260821304bb310220628580985806420740f42a48456ac1401024986060221b082308003241114818026744ec021414a100108804518072a118a304c0085886060c8ac8112020564019a0254233080094d18240c30a0502e110087404050445b0992000021809b0e8342080c841216a)))) else (if i < 72 then (if i < 69 then (if i < 68 then 0x8be06789bc669755492c418df2d88e1943f08c000a68bf124160240699210c4002853a404e192684241b10041133a8b441081c2f022a11144043b422200478c813a414082460810620664808d3086308000065989aea073200408400429405845828419722440025a201849421824160c9ca2020a414ce00318923208050593c203042c08410818047c239e90a01005128049200e11943001112404b83124c3c9883202251086841901500002e7000030ea94700f95b00369505008932c962a842007d4400938b1060b02a508020364a84874b0418628229d1115a0604a0e58a8af020110605040852a024660485d0601564c851288209010008107940908801e010868043001000010a8088ad5604897c10121f10005 else 0x88dfa765b865970521243f4d32b88c1a845094000a8e2000410ae0007088f42908830113821000d0902c2540c86880c18365001da190e10840e404d248800b12a81c4002011862008cd480098a0420a14181613004c095c0124912140a8806481810058650a0810805426c60a50054110382988c085d800180b546004c3800661c2c1939a844c090588292817500013c42148e0308602799200617248518082816026e2142402c901620c162c2339c008801b04ac1a52040008998df3c4286a060c8009030c80402c0001b200408c308f008226458e842068955a00122092181210814361220172340a1c4c247060524203881201002a028020980085108198201d18b1020e9098b9824100890e10a0a0614c02502c24) else (if i < 70 then 0x8a1fc74daf6356f52d23414e02d8911d8530ac000ab249882101000004c28190214814415224a012606c7a10a6a8432a00d3c28b0930444880c0c61237c428218090bd04ac980340590b40a2452708021a00449151090e812308c10c4b4000026058888080aa244a448600418c00429482815912000201205b393070821044024180604c70809216050104518b8aae1e0148a82152410126c4101400940c02000d008a14816500e92c1922084224c41e90180900260452d14c08628299c0113c1200e8644c08e50532400d8690028240a26d0002503535c280004048a034c2586041102000040db009448a05068490c2408502a8201102758120a4d0d40a900f010ae540018816028e05895922a500a8050451623c62a else (if i < 71 then 0x861fa755b4621654f9183d8d32bc911ac47080000ad6a122448810d10705068008c128af1020a45301e20110644002819130420605000003880408b00e8b00005760600853b39111e600058a58217400c80d008021060e40eb4295a420ee4420100b09406cd0440150345106858000062933882c31401010008290d1092c265744d481c2e11020480831087601528260440b43bc6088282052ca02446231144096012048214810003034408c1e1004bb000ac92318380241801da380309844243d2a1842104004002043108f0024108cc1249e40040083c20300120068dc834189006c48f600280c20067001404d1a3448d90018102a340ec15100930120c2e42b00180761e08c180850004288a0b010b60e028290204 else 0x871fb755b462d6850d1d3d8d12c0861a846084000afa600189823448e03843810a0042c08190d60000e2044110961820880125980d1850464538004c0640a49d8612c001322e088c1084214428511200c9220088ac0e09258653028018d0d205046448f153010452821939000a11020e2040c26c0b3004c8230302a040a40c20011b8d5422c42308e43c100c509200168043224483ca10384026d005810d8255e014560225310280492498c81c452c1460884086344804850a8a0806003002484617010cb10810c62a4528289d90901326e01050c26c00100c45a041110131a2044e100010024a1550938988208809400010b64502849c110c1902e0651310022e32848420188b144004706a081cb02582a8011002004))) else (if i < 74 then (if i < 73 then 0x881f973dae62d6a519223dcd62e4961bc4d090000b1e5861005440db492044009033900fb512ca25a6c02aa0450205450a50a860280c2d0ac035534cc08a404103240c210893d0a10482911800628130844c0300f2205084108849841e434e20744000822300d08d090a161424092140010640e040ca19d904140c104511980c128400380a4c164000600c00050b1562312640143a474e4c9189e8122746882281a210060414740af48a4062008483153100245000118380014601355020060100c06042181412203521c04801040a3584c8002a4182e00f90ba2d10682c1d1106006080251300a020268281830a602d0320403450c09860a220420b2506310c215c9289a0552c3002900203060864509887853504144 else 0x82de772da4619604e11b3c0d32c484178440a4000b42e08a80703734c4094208a83213a008f5121089510808be1030080702a11a014d200600250008380411602c10c934281008309010282734628c2001bf100004f9850020900400e4469210322120910c011b18220085180180015104ac6e03628c5300f845888c996022b40118022a042e882708500101884006c264812400048141a90b50ec04b81947014488a0a81a418910260132115601018400050082a05400c82303d0234100208808240613886078592d8c4260405082468856c690d51b00231422096e00798574c8101448220440041924919520000a092140848020002802c24000420a09a980a0204202544002f61d0200281a01e68120a4742212889) else (if i < 75 then 0x8920077dbc6657654126400e02f4951a449078000b66310710c481a9101105054e286090dc30048a8059101a0024007c4c81843e01248508038a850008019a00159621247820018836200e808580032e100210cf010a1050c081a4481994622860e30812812000190199bc31020640c90a24a00108c40b400110240c1d0c1904b55102006983ce0b350818325227090106d4121281071020250ed18006028081f5405aa2506a0c2080ce00500030840b12025082301c58052412820948503a221142d940100588256aa09108ab1b61c01d9a8808000084605442471743c890810905a2564e20c919c09600ae1c0081221117000800c0039d0668186140f1a0566880159104142180408a4a242a01024404509c0061880 else (if i < 76 then 0x891fd781ba64d6d51d273fce02d8951bc4c098000b8ad6305c8100a6544a206d41130052a228a258a90022005d04d2300902c04895c1781902841104501a0230aa104003080061cc156308042031c0c0b04846a41220a498198508230438301089886428d49480c32065c2a01a18320112022c5848a0a5072430e482e1011608813000281c6640d00812918c04009800c044b30024e842080ca1154084e8c19c1e670410a302041041e6480308008d060405481300a01066388b004a1702204d348182ad24423814813b0110069420110424324018234a62a2112841484001032448893d809581032098e1024a020428e0911384830122800ac00000622e70cd4b218060ce888642701300428d0001f489504848025a9 else 0x88603779bc6757855529404d72d48c1b040080000bafa0431312040090c1641a3404018602c201028e204443800b310a8505000800302aa501c80b940140447e083015418000908199086486c0301006035600182450c8082028603880d2a3460898008830010760447009100d058084a3520018026c908180ac190044211a024710542690a24b1a25016088a408c730452a04e6089aac20a869815010053380084a82b53105c4601c529aa04262d50810908900e2c960c01c17060421c80a5180208200aad0253102280403cae5b802482db0114482156860248145041420618298402200884d01d2f60c5440b10e8802192026ac26014ea0604200c1094d23200418480084244008458511520102829c4012a885010))))))) else (if i < 116 then (if i < 96 then (if i < 86 then (if i < 81 then (if i < 79 then (if i < 78 then 0x88600779b764d725312a400d92e4941b042084000bd3b0ce3580c09524410aa00350723c04004060130529422a808180100a0706518288380120200c1a0a85841360002bc8a08e6248c104118b943600301c88480201e0008e1001a4172208f2508a2260241c8492ae0101881006080c1020cc746202098304caa14811fe200180813000143c2000240343068040c0101c928c91750830c31aa1b62700891c194a0103c0841a12222461003c44d2032830e22808c9d0111488f109900124052844060292000520006200770524024d728308394080c1c450e70642c240d25204a50248a196800406318090ce12691111228cc200e3351388102708010e4224682800882015443100483e02108e045842808a022451910 else 0x875f9761b16356750d233f4d52d48d1b045084000bf820008e80234a0945800c84060044d8007080140054170a790520a448ad49020a000221001a2f8414c2a14080d4082688006b9011a105801848c9042a4104382e5142871300580e8a0909006015110a4e0e110aa40210000006a045480337bc42e460d24a480a2044a00d92c42124405802024081012c4408c0d10104c8b06208650250428c89c32029458014144b141050a054790b20b06204e04dc12e00124c00ac8216b01660212210411800c02101489108228e34295237002100894750069b1006e11580401020e8885410290220229891c0782366883c6403000250c4804c821d024224408608429c45029540510c13000aa992904c14144410078101080) else (if i < 80 then 0x8a201771ba64d6e53d25414e52ec951c04b0b4000c1bf1200441c90008072588941450029320008c1249a0063402055183218a042c1c794011a1002a259a8a6c900300480701610c0228b0b940912c0242a0c280801110020145c253300602a09609870472e44c29c9442c03a0d0040824111044207c40242e424600048188a005080130d059051082209c1323ad11c41c46115288062cc410092a284002604a408b0d0500801080403a000ce122004c183402448043be10152c204511b29820a2a8954a0c8c054261800b20b00724b448082aa0142a8418d0003824481c569b280706000511111d0b000610c152d20c10a6800811c5130028048211041000e000ab4bc016028845e309d18d01e0788288052e104025d else 0x88202771b3645735492c434e62fc951c045098000c40651c0a240064849804420a2a10e2405b40801140045468084da1120219a0000684240899a841261822087401c891061528840b484910306894a642350053a064580148004606390012202252e4149810b220158c90a040300001448046839500234a08300960ab324048808b34820000098240a20772204800831501132c51198302044048040658009640202c240a5138172e61600028015202e508510e1d108629c018151a2122c9134054822142c80f8912a40606002a012eb2460c18e1403509108e60599a340e1020a0424221880742855e5203100528210849cc0964ca20e08a0a8600205101c0251200c40128909c20008ec915930cb802c4608500218)) else (if i < 83 then (if i < 82 then 0x811e6719a36095e4f11b3e8d72d08e19447090000c64b1a4538080b8c3010614220950d05810108c008140a08042029d84031601104259c3804a3c10001411000d2021824ca008483013a690090180b9140095825002101364089200b8a344023010580880170608141941214282485cc8410106a260204182245244d58403fb100288090080062434a0005201598901800444190a06260450324224000300e57218008922a040090314090624308958061c20a08125900100026a0d6281730422803c2018692b140850011ac032560e408a8828233022a526809b120080688f08f894604081500100351580d1465ac012004000201310ad2124204a12008460428802831d81530a84e000830111c44103c00323468c4 else 0x88e00775b86496a509213f8dd2dc8e19847098000c8740c80a0b3a35408818150a010d0000e425130024426814ca58208412800cbc02060013800c9291a5303080098300d88502ea08a8c90916410038620288260180a90452548306ec28e99801a00302010148440a0720d05c412403312c381c02a1a0564c90104105046542b164496b10054840449034b400a00487d1320000260c889a000127c821470821211580492050801224209530189110360401818188a82388406010e489000654e3c305307208054513c09200e80164c83d830200ccb019040c258a38a19b820a60620110cb0c0151cc40004204a020427c14118500018e490800a7a202c09510801006022844220193902140208d03240b4744640982a) else (if i < 84 then 0x809dc6d1955b9544ad0c3a4cb2887e1744209c000caba0352266c820449a13a5006c25191118a22382a84d18019050e69101406220708cdd3201e2084268280e8b0000404285d05a880c2504240d8a44060000c08091898002423456522185302878840b4a0300448004804527202020298098000040b4b300b894034200c04a02895584bc98130090400c8018181c126462c1100122284224a0209816a1400085ac89508d20043015006388540e001808a50050028081823b1e0404c94a024e2b240a606001cc0000224ceb41301a342430e01280105028680f80101335001406806c3204808062084020030a0c0640310020482c34001221240280804359050046608000038204805901d043ba422021e0809a8a162 else (if i < 85 then 0x849f0741ab62d705051e400d82c48c1a045084000cce7102bd8201303351aac02c00e2301666581610e922008060388288204080906d985c8300e02c23410100002c344300601114065168c0da0622a0608b0110853006d0b40218001008018a518d08070200910223205240240e0000285200305201112362889db848290076cc01a848799901c418401117900100817080be82016054314316100408804a09461b200400081009801740d1068b0a3254008962994a2104c028c053120c45c605065128a830628904491817154480c00a481111c8492c10d821262e88b40051004022054a01c2a6000084d508020350ec200ecb200605022482806036214c0420932494134848f003479104ca2425088001040028094 else 0x851ed735a7609645011a3e4dd2d0901bc44088000cf250080293232808705123112148a0f50898847022148c4804184486198a5942825460a4260010852208115009c820102e20914ac40d24c0712080c004108e855a83002120a42449183a831502490a89b00a340044891844041108880409801e0122c10a83c61244841104ca490401a000741a5309062248a040028a14466031d1400f20402806480c223026d545811000454a80240880204426440b00200101a0a03d00661951621088022c31404cb0ce40410054220594d0209502208966190e2062400cd5109b0a400234204284340106c863c82108250e542c5306980048691280e50270e088c309d0901000050850150403a00481c08104034225d68046304)))) else (if i < 91 then (if i < 88 then (if i < 87 then 0x879f9761b964d72535223e8d82cc901b04e0ac000d15fc404608660a60881084382b10489103642c40011f12312411e009d0920480c84050138450001c0e0828121102d00619a12463a0280313108143e08004081028060465060a1aa05684c0a0c1002404cc91068022062446a821c2010a014a4016891295430455c208ea310508801203800e310810ebc09cae5228601211441a204808c4804c2054ea41440a37b820244981c1208106041c101bdd3a20008103004a1210cc180c41c8202046303801f82301068828c082865128204113641502803009c9883150608102c060862244a05a422f8204002810410c801580054180e20860844430002c311380086fc0482a0482451d00c43a6220e80418833e07224c8 else 0x859f2731aa61d604f5173cccf2b0861783e06c000d3a29a1101604000089744ad81010a80d1001428814e8412cd0c6266008012192040931e4087a535ca8200400918044121204152042068a600c98150893002048541012002155482000030f0e02a608890b7317500a2430c1443c010278c682080526a0909c01b63924008024c80521004284060003024546904388931561a288ca08583c74a011401304891040640c5021884160911089888622688848185405460a24609048a1260440640b1086022c2508c16711200a088c90a212354c202a03001b404841b4910fa8006080814bba206020410018918c534808539030001500b519020c0a062a040f1014901162893000ba1906e600400120002004040412c20) else (if i < 89 then 0x861ff76db56456f5191a3d8cf2a0891a844094000d5d948f5520306150a6043040400a8a0190304401148040000242244e830c2101200112429429700441b199092a2080f0000a890267429088801c88348068098114a20508c1b0182b8070604413c240091124183342571202201c6042842a00204144912302438804d15920b143c0890689180c20e2090692708b3628ac2440f40a520281a01033110444ac16c08a23020e20998190211380084ac0309206880dea58000f706c6494029891174460c80a0082764a2080c111240082a10040202416202101c1290020c6c000d944011104d80002e4012102e0611250b9456a94180820146564084800688004040c0158648b002a0c434010221602754303881c02661 else (if i < 90 then 0x86dfa751b564d6c531233e0d92cc921ac4a09c000d816ec0e25808910060040a03181820a0201808900862809418c10aa9212044045a040020862888882001474264cf1061aa50048c00124730500200385046891068496188402050a67414420a320108700088a536210a61701090904020e49588228221060511022c1125806481121514002a882d0911160164044250e21465c4ac08d16a20048008d253449057a63c2011c8850068903c0118081080900c82862500068c608300026182d10b015b1c668201000a020442aca10a0956100162c41283209343086043100828108e94b2484992040209120ac730640401a1094b21008614a90283284708086040a03e10042120810c9a24e4d90d09329d40c00541000 else 0x87dfe765b36356d52923408da2cc931c04a074000da510083002800c9008900041267114412385120a11a4da0004400040a0c8628d110631001201030704f40500d60406e041b08b3c102080780150411550aa888e1810282700c59880a518120c0d600824a55020a4829a858055880010080b073402080009221d0602514282132611469540029121406238238992a6010040514b4a206728300842e01802c4206000188a306a44c1d10108756aac01d804360000807a42880830800072430a8826e07d180a30180784a00152e08c25008100800b2920aa1062008d07208090100a548962047040510714002c54bb10a50b360a101013410a1640294c0859b140e889060bc9b051401c84100a04440a108d822820500))) else (if i < 93 then (if i < 92 then 0x875f976daf621624f91d3ccd52ac8a1a048090000dc8d10429440124062106742408b483542a011a8ac8a222089417403a910408009080020442c04132880001242a200953c12c228491ce80260101ea89675112814520249b18310117420c01004e3a148c0d1451510a03ac502c01a492220204845a4ca4400018300a16301088287241229d440819e01002841400208548e12c2404d1464004ab014ab50212c512076cc0c908168c0364412001600d4004108108141052485883589808632a858398a3120248203a03090102002498808989254230524240241406a031d02408120680e1c24983006c5810030e392020403590000400a0c1608a20025100511b50828d2046a0860b10907162308c098c2030a008864 else 0x88e00765b76557052924408d92e0981bc450a0000dece1820296050090280141192444c0e10045a0004481130280827120016a41e2183146a01d4b09202208401552261c01e220400831b21040c0d0106ea02728002258ca00220899044881101104a92c8a222a3080386752060902a408ab088122204409290200883484d02802471332463c259b04130000848411ce06606c948ac00ab051c28460190800020240c18851a0364255950a281a04cc98038811322008e46810191106c0315001d8a10024003a08a4ac0308840010808821401c8e01219c2100805d88458842c208c34a10175560c9ce9026286468250542b8a50004c42040283820821042884808310c914810831224441d2401681505e60c0a40d4a01) else (if i < 94 then 0x849e36fd9a5d1534d5113d8d42c08f1a444070000e1102140a8004800c0d20c05c2151080840480138919914308ea86e1a38283504b4519099292200cd8400a5140360182101500205a0b8025ac192518c10a0580c06224270148002945286158ad20c030720808401428420c401110320af26821015111a040548604140b00230a4406090820940c4058590782d50804840019c0840a01c010a200701805035001008262c1006424f10408c2c20005506120200405aa69801005142c22302602a0c01d0a5160640508c40570f00ca80404248280000d0a50104040646c42a8baa85522089021836140362240a0198a1046204c80aac0613c0882688481043826548d909341208118002102d426c38840001124000812 else (if i < 95 then 0x879f4755b36416e52124404e22e8961c4460a0000e33f13b411584300488e818141900266406000088660418b35257174600419c994229000c713009402500c8042493400310801881082125100a80130185286626344500940910401992410a02142428f340528b00c008c81a9c04454c0098192810016a094e5a02054122a04c1360303300004052ab03704084acc08a0941c021480234011488052801490203240c5311e4840002481b02c8311008c14a00c20520a0e866c000167264a513894ab404800046912802410080f288001161aa05b4034a874042300010053306c200cd1217121422051f01489360aec8669800b40446100889340224800c0c121083120a2811422c947264250400af06042c219148501 else 0x845f4741ad6115e4ed1c3d4d42c4891983f094000e5828900186091a4282b820a45130886185050010624822010100004018360e33e000038b8001422051c0d32526062210b082481012c8288e01001106004d565818a87060942818b6260704f082101394112a090d8048a92506a100012d0023c09c52402204458091a9489081012064548b1806634ca401d0012012081018034222050ae412d14d806002293593010002a068844224172202484688841110001449c14a000080144d910e3972208063804c084104d892127182306ac0c04895a10242c40100820e0502217c8a5c80418001b4028604064a24a64ae1a1000a818898ec20010a6043008210250421090108104208909301d2a030404068490c0a52a0b))))) else (if i < 106 then (if i < 101 then (if i < 98 then (if i < 97 then 0x819e9725a7621635091f3f0dc2e8921a44909c000e7b8a41440206b0414231411a60280228148010433944009080c846280124054082030024e0501988930110461900084c180100010410240c410e901283b8bc420a2102d10c06300001128300b314a009120a72a80108089210a10d04cadc00c13006214210a04880ab250c3000121730400c0c3008cf20464081e000808700a0817843549072084885c00800400221c552c0065048b405900c011242c42801201854c4090290d0033442001d08893240828009d0c20604e40c0c03ce9161c48441199480762250708914270224691150241501008402c0288a222410d68243900420b10490130444884848034124640a60a50b01851220c581c3660014c000c908f else 0x83de97099c601584e9103acca290861903c078000e9e090492002c8c0b1080824006f49001ed0221648084892224164264448906a9304245e602220c0044a09009b4397188212ec07c842060314510890005822d62081d1234408810806824210c440400c100028c0cf1d82508220410198ac094038291485022900020240000769c1480688309290a2466a804c841103480900d521f322402b4620386a820448954900028474044c20368880400c02218930443021c9f101085440281024985224380b83151108601a20886006205008620024b48064606053183a40032800100c0c3a70008c014820c2104e2b56409380834a29412c08088210001f51b04085240a099003000014a2501408390134014240111a4410) else (if i < 99 then 0x849e8715a05e95b4e51b3e8db2d8921a041084000ec13068b078418cb224888401009d0c4440044300a22a708c750a5ba08441a0c0614808950402809d084488052a111d1202a111280c24d8e91006220c5018d00650448518820f0560ca08605890920580152282000a6404c11a805081070481a141062c3084693049c01051401801820800700601488a0204022a8ca248341415000184988080160650e102490a60600484402a00060ac006186823204401218352020482609d11463805228480c1a021710408df0351911008405048bc001220258210828441621d05806e224560c184da952520860970000228568415191b09134388210300c33204a448200102016046a0120016342006145140daa8410038c04 else (if i < 100 then 0x87e00781b564568515243f4d62c4921c849088000ee49001400813a464049b08206024a5201b36084084084308e8a804008035105610422201270151b001e40d0840281302040cd051318842a6609441913c412c0119490a10144610ae436180158821008a0681600c452143020e040aa581531e121742b009d02e382006e02b020c000702810390e09210404910084819608458820842904242d0760125356608845111c80204883c668a04845122ac520a018070241083109085066448a8039c3020c8484510002d0008b52a024800036ae00a00219d1020001040163134a409010ac083038010c25804954144d00d48e92e65600140d82587140a8108408d8052a47041c0a08a02808029190236324a21a49005041 else 0x865f5761ac62967511223fcdb2d48f1b84b0ac000f08b242a4c08411a020502081cc0200a8600605a04168a50120081a100584574c208092708816a050904182200100a182800ea2144ce904c1051b00cc090b895083200684c3001e0b418070850125141022241a43000d0104c50bc0608817802d800211004542e84810e02104225804d90a84228018204a2901544008e0d0610b248008128200b204ae2188812e144360c80a001e880528188402128332c4504309158704487040000d38116c31a8800b21110280185042a117200cd00bb90324c4288040202a404e8024c0283b05c0010e82d020220a289990200a60a05422898604540049d012a510200044dc8214100448614a49cd8e10061047c342a1408a488))) else (if i < 103 then (if i < 102 then 0x84df973dac6055f4fd173f0d52b48b19043084000f2c282d008b2101c01d5809008664c41050404a00150004631a101010020868908807500a1101904a1c036ca191801f2750082c3403181014401440c9482816c4c0858b23303344418948140b3022941190d4110328d4ae000099266210918080820220906e418401018490cc802800136804d009022e01203073102c07006accc4510900008021f300010a50088830504c08548890a582c112042e052b918480222c6ce008082d40e08d400164910480d95858240b0002503708203245400550c3029050000c91d81c86018028704a771502a04050d1a820422a510c400e0a0480410202f015246608120101202128984788a308232204208b8808500461211a101 else 0x855f173db062d644f91b3e8d92dc8f1b8470ac000f4f922d4360202650930440ac0d8019850c210e904242650a10e01950421a180042a0b49083384000816280800a560cc41443310510c40409192094400041401209927120191c12350547880c0a10021122404402c97022220a8dadc06821404608ac082730158a94020186002564b96011010a1240816b82a82f000061c2091081214088824b3410064a7013420684008209f098088300e0004208c900422a601050910d1022011d11900460c4086202c38431041051814e0920c418148025b656a20839802c8e3400842410620c2028700a0081a12048208591c0925560982d183704028ac0d0822d30420200041000280206f98d99d9114288198700240015029) else (if i < 104 then 0x87dfa751af6256850d1d3f8d42b4911a843088000f735470234088080564305402a48012041541c34c16506a68840121243122108400a18852402510db7a032080090a8284183400014050920025ce4c1311d0096702986a401aa42088147451050260086cc301902901067058404180026601f180300307c0c126823f8012404d248948200002ac2800cc34204a30e740043c0180c03800400202c0440b9000aa354215c200aa841100000a51d29662c2341c9a1922604824c083290c724600b15015234700a8020805a062040823420a860204001c884a24500041821046ba21e89446c2403844042548013ca5338008904b40b2740418470b601820ec80000825030206c408088192412420784070a25008214c40a else (if i < 105 then 0x84dee7119c5e55a4d5133d0d52d88d1944106c000f9752dc022142e084810c28610255b841008451ac806a0112942002800c8835391440451202e62a62468122805b1541e82c00ca96212684017402a80402e27090d1840c0204606980c2081548602d1188912324095181280c000259010a429860080c6613c10e022490261121084042050391002a10860080184da24648015c02ac80144814904020224026041002e63744040169088b000082143840408345005160194824224019824270162020212801218310227c32808d0c40004488d8652e60c2a42b9a2581432801461070055600589782a18212c84810108c213202998008719e00848c22d0912002c485d0080700106004c0c0508010ac4110008214312 else 0x815e170d9a5e1574d50c3a0c328c7b1743a064000fbad3cc4db050102414263101081121010490a2121680042845308059a8416e0120913c1245800c08400228010018115a501d03200028d1a0901546f00b11289416a028104164115060c82250020835a20d41192904140654091210281100298c502c95218211030008b244a450880842a100204c8001d0bc24a4252a5b3682204a8888c01902124e0484c0022c4206b0e24b6a300002043a80311015a438a30889064644c981c015045080d0610800242006306c42981120ea0c050042186246dc030030294128a0111002182082d4301800292028c1080128a0120898ec802b86402008425065b0102c2d4001482072248020115c102200110808180c148425000)))) else (if i < 111 then (if i < 108 then (if i < 107 then 0x83dee719a65dd544f51a3d4d12ac8819845088000fdd6d40002470040410092b3a4040a0061150800300a5909a4d89054220335080200606a490582d2a2108600242131a014cd802c1d4912406288511001900a0c8008392364308508d0b2484008ee4ad4b18a0036214da00252840449039182e200120013c000005238200441a40020084088c92b90c700a4808c0849c00007028108d39606405a901d90a110080320a0085040c082158938020408ce190b41a2400514b498b38700a840298260007422842021420412449001049ac42e0d49101a202248c8142105a000008855c81c22206a8504c11d20054204c7042208a440004a600400f20cc884c0a9430222004c2c308b0142820869901220200e0cc900b011 else 0x88dfe781ba6797554d2f420dd300991cc4f09c001000500200080808a22c452240d182a0044124451a520699202450f182a0112120a00008432652000020084a0200ea406888e30813860535929220620c600c02500b1040918d020821148210640011980104188909a231062210688282b3178015845a400c208014d89a848c40005418c201a2530834590202810340488a826a1120c420e508490614a815a811e23206c0404340ab0930e06c52804490438644189870084082446908a29c0008003200e01e0124086c0a219340048100da0b2233ec0895185085420ac160420439020450f210a88320001084c8c20036c088c4d0c63434e0106b51d8200000c11e118d8c2286c143c244022220ec1018110a70aac04) else (if i < 109 then 0x849f1731a96296952d28418d92e48c1b4480940010244503c981001048601cc291081708b8a50098070002714200812861224106889c1e3120142001ac316220095742020c6024c483900c10420ad1424a003c004601a00018a300028c541b40840302193440128044cc6c18019522028000204049ab0042101dc1000804a8202581a42610440923c20a042180a1021336080224a00a9210087340011801248826a4ac0e10601115226cbc02f53400020da141520f4262300401420352cc188000842001ce446252123247261d930982ba040045c300f00c1100886041c20210e0b402410892644aa04900ca04210821695804a50342c1869b1889218011849148005024a90800052352c20107c8a02724401122500d8 else (if i < 110 then 0x821e67019f5ed504d90d3b0cb29c8817c3d070001047c03d042800165ac00605ea8daf400210122a058019859970a2440440000072c0149198a100430288a3028905246c002751103a0182181c0164922080056948802a200c506908100101a23010592d83072c90d8d0c9080284b940c37430442800f40a8a001400510140d100608a40000321114208a12d8876a60120055a801c9a20cc600618e00164a6841080521120804d32000005520a289881388b02043404084700572c01425060140408c47e00920834cc688048c18402403180101101104208c29a6e280420a0794010a120c66c550100963246c9980000030024199c02c287108200bc0100a4210c015003a8125080044d01520603a800a4910004402a0 else 0x815e46eda05e9574d90e3b0cb2a07d1783e08400106ac0a12210210413068c13491e10420030c0118002508654e0121402322c8506090910420695464145855242a14c11850154280c1480320604204081104c014400602800418d25a41940c0d58862602c4090ccb230a09500890e000584f0d002001d500c80114028140700501090e5084468a41302048215c8883e01ba1120a8506612c9214008b08d09860041061024c0829611004021c309884444018300130534a0114902b22c208080854212074122940d4a0d0e154225969380385080083a9008b10002240202a02131ec1cc40012262028490400382003c8514898888201460d008380820100401809500155240c28414aa6202848881166002024b031400))) else (if i < 113 then (if i < 112 then 0x829e6711a460d5d4e1123b4ca294881944309800108d3081a33642183402ac101644198040091b208ac13c008422248094c01023aa0482400048d03940a8149248a2146022a8075080140224010509a0a0208001744a5ca0014824c480881067c2050512320002e4e11c82001f1204004c1260093448350810c0302028c8ab18820e22e00550cb02047780092000670a218a1070d214824302608148ac321464102c0126130540403003fe24604230400152014068718811643812466004480a38100c0543c312080140410880802262a200a00238972184c58600a004004a4c4e80bc22120884c880a6ac060c24a3810021418804600b042022081c0041430204844828c1280c208651670a82b80008d04582cf00400 else 0x865f4751b362d65509183d8de2f08f1a44b08c0010b013249404884b04570234b01821a4466840a210578514045450122824700c9528023c080508a1a6809a8014000c0150910a00821888005424100615c1c21c88218009690b3099726030470a3100204ce1000808ae35401d11d0228044626c00ca2d015180003490218112805c81c0541c400a290218463a2040d4431159930728e082006b2b1480c46288461014088043123200000424008a2810402204960140202564241f02100242a809040218a104ec4015d030ab2204492c9a5a21730aa10140c623016838718287004688d009018a167002c003801015010c0008424182520e0cb290191b7060440e1a0d001204308a9a04854200458cc954b9412200000) else (if i < 114 then 0x815df6ed9f5fd624e5173ecd82d88f1ac460800010d43e91018b06241da303c686440049a20005102120081a8914a8340ad19453082421a00123010d241540c162098400416e6081025a0800802400003502330868c300189b0102c139800a93040460080022961682810802e080008400181330011320d821c88003446a45c8c0a0123560899ac82a3114a0a4a04844202502140100382e1428441180260800800900884a18006620040041306524197210a4982406409200c8962024214841c590204c10909a91065162240b10a282410aa8880b038501228500032894104870a288580866c43880828432004a886380370215a2411d9019014282048518380702c0891a0964116208483140d416128810098081110 else (if i < 115 then 0x859f3751b362d665091e3e8d22bc921bc4c0940010f705040078a44804023484a0e440800c10a8e00c110d304220505a801928008204f8022e220084711b01848833000884020088604c10114003a203c2216409453006088930c9c20831022c905a038454069c00438e35400088ccd2818001c8014d40c40b064800c509432471429443004608630004175ab60d20c08c808028045044d0099a290213048ca8101433018a008691d02d02a208665249851204082482c122000a68021074ad10aaa018d1000b0306e4a50090080200501a41a090000c0097095494702024894804384424208041088410c4a1625858011582644802811804c000c25871050606d00951a32047c0c8268080111086985152c62360c8041 else 0x82dec73da9621614ed1b3ecd52b4891ac4709800111a61c492a810216091800900944040286a0030042460015001190b6084811500b11353c008008821072422402a000212408a104599260a5120403008803217206c38130119010a9c51101c1c34000114028a34662898068115201408e482911900530030d4010b28000a81345b5622170480860a44192004904340809144c0940b0022bf00061028022c22700001940b140363441c8740310b050441c00ae4022102045d11799606c808d4c201b40200046200c22d240830ac481032054ca022c0a1b41044096240421020649800810c084020cc01007c0465001c9058a31460446818412902144e809009400020e40c47414234030221029046994026610283798)))))) else (if i < 135 then (if i < 125 then (if i < 120 then (if i < 118 then (if i < 117 then 0x84df3735ae63168505223fcd82e0941c84e08800113d168604e209c8024029160cd4ca50a60943808c0441102960222018102390430834758123074480408a0b301c528040a188c12e026084a14109010084400700682420246d521207810048b183908000502084f008200c2020a4ca10449b31024c5718a4124408201d00c0a0748e1505d042134500281a03a0810504180010c888560820a0c242315400186b90408811622d5cd1530a20a8204a000e2514a2102100861051800c4108120a024aa0c6582010612c0413136c02568624108841124100e5240801a422a20d1480510c40603010107622020a9085c8282834200c2f0243ab018c01031989153740c8f002321b020c412048800c5080d033011c0d1500b else 0x7e5d86c58a5a1484a906398c4280791643c074001160e61528009908008ce80640a900048884380295a2626230100131160080402a034208272871a4419280132000c9c2b104566a054199c5a8418815ca821002026000ac100334412065a7082802220288901104107002518240a00c3100883c119829244009409108940282802901748404040831097406012a88134a80114542209201641610c0205200620300aa2984814b101042414058282824041021099a117386010282028700e4b8141189800720c839000c006504d50848ca0427acc81050440220021825829420226e1098102230500824d098411216024552003000014811a108910000484481920f1e040009400830103028a406810c812046c015001) else (if i < 119 then 0x87a01781be665725453343cea300991d04c0a000118281088400481088882003000ac0008181346104017202090100a0480401832412cc48401aca8b04802000031000420cd1739806b022a001084930a500008c1710200b60268c534805822622d50441800821800c2280171154c208e842f90853240c94102202040601295060184044788510060011e04002400103000ab830194f82104081c0017a26060c654540360030c8203a4010b1024640db1b40b82404108d1851b60402811898f81d204a54401881a5540eb4984a430066806020089426042890519007032026104290e40305a4c1b1000c3200a4592503c3805062282dc88c1c1204805800829c504828a8893825528241920118a134407095429986060 else 0x835e8719a4619604f9173d0ce2b8891a44707c0011a5e24400a341a00302841005031487422c90128018b81560404288a11c14c83120d00800420a21a0c26c3104805d808ae02324200088500a1b24c44805484b0204c80054104812400021e890190c40261c0288a2181180dc084b808a210a80a9918007054081c40a011206c028554a1087008a846e428a204244104180a20d628cec28830a1630c4280c8058802044852050172a028c459680d8060442c502487001500404081894045020703d503021430810980383a8134e0468c01093034048480202a160a40854d3012d002811001224005082e0c75026040066492050500165642c5d0034900122195a409c113288001f49408a230c1810110000314210049)) else (if i < 122 then (if i < 121 then 0x859f4751b36557152d2a400da2dc901a44b0a00011c8d0520320544881af429c0800a4844a038d180006085d19201900801d838a00114508e4140027981308940040b000000cb4444a842205469801091621400240a09005910206006149002d0200b0b50046091408a12140321b04a03161818830244a21c108841220865418cb200521284d14500294028014410a89192308059908208a660a0112c0610646a06d3c92a8203008207013188e346e2418c110014386808158e4182408c810014412026488f601b6aa240258820880825500902659560640666069183418000aa0c7416c2000e2a0840041201400a0401a2219076c401211cb0540804130d29c1125400800823f2730080812d3101840285d808121a85 else 0x819e6719a55f55b4c9143c8cc2948a1a84a09c0011ec8463620801110e034622a90209210952a2110552100a40c2858518502c2004082810000600462c1150032b20c844f001450811848c6288040064046c2300a41600c418560b3c14304c1484c0860205a231a50b4c1206a00408510c8c010241700b3a8242a6940480e839304201814280b004c081088091a8020a940e106a04300000b902188c71a0288208c6120000e46009a9a91424c1538001942400207b89061310404846110c95458a2042c16b0840221021c0a90900006020900e8820608c4c8381210004998010420631200c89090824230498600a5301020a002413a802136c200c4bc08040a490015244071102e104103b883468216408130e4004949) else (if i < 123 then 0x831e8719a16055e4d50e3b0c92a0861a84306c00120f404848d4b830a4190f08020900e2801213a400300a240110468042e218ed5202801100c860c04830024c25a411c98212888189015c24468600811a8ba11028882a101c2024a81148080b80406041d00920a22384045212f18a502614084204104564109c902a84610e9876482082428a019813422c170c0011989028548a440991c20d4442080900879c10a80046025828624a4c12890101250048e8c0141050a880c70b05011204c8404010221644119b010d00220499201a18100262cca8401a246180110080620030468181100d20050a708888b4890400092a93c5a0420c28d501469220604899c3a4194020506602400c11400004d8211061400108c3802 else (if i < 124 then 0x7f1db6e5905a5464990b398c4298821843d07c0012324433050a288c52b12421026028c045024204700800280b6402d180014a092508b0d008e200408050435a1d0e1402a5400b030e1404a50e502c30022069669904140526001212f103120048901a892d734098060042320402651cd30c20058030d9887000018014c0c012a25000159848c1883120a80301081500480004416420222e21d102110544a000261a8018364a210601308470888485ca60027144084202440215e2e95102008200a4402a00800501a24c48419c061088952113c001028200e30a803143006110820424240498d801508412e829c040ba2102c041c118132020401ca042392a5006000518081400880830010c8203a4209081801953224 else 0x7e5d66d9905b54e4b5123b0cb2a085190450800012545008b1502f8042428826026201250840800bf20002ac4c800b812b048a900c80000805a0d065428a21200a00af01220107c6194208809376ac081800848610c000be11110e21023040d0061052c008c05905a2020000ce8012310204305092428b3048f00d00d20c104c40480a048a0004202200148100081da19014164140010182a0814004e1b308560442a468031980280540004050e91c0048818f0170854480a904c0d30013c00d4019e30000a42c21424608100829425082132006212f824c1122c0a0208071a812a014504018811028506840811611e480b008003441044510124210446098811925b005888cc2109808732808248940a1400a8118880)))) else (if i < 130 then (if i < 127 then (if i < 126 then 0x839f3735ae63567515223fcdb2c8941a03f07c001275f180210420087442530140c8b828180810100a10004808b05026a49c0024101020011c138081214a50824a4b8526a4111559402a06000048c28c8100803400538a00402228d401108914248c780902244108a07b5111930220801702a42e500c058180458841020d4813380404a004b282ac3c03a800c401100a320280809834383288d04b582c88304200035040282222d458809990748410a001920416005c0343011e01a000f881ac224502a159518004100c01258021101208245418d42520025541c2a92e0468e5ac4023186102e10380020c0580c013835cab6780909d10700204060c8081029123a0154801c38100080c84580c024222441358010e130 else 0x869ef741b363d71521263f8d52d4911b84c0a4001298d08481670022b030800c46014abb01806dc918809320e001c00250b3452888b3518202208e48040b39a42204940c0020087004249343010052204030112c010208592500d00f0400812842021730c0d120c019082582a00010461224c86104009604638085aa8036034300c1dc12411912624c6600b090042c048c80c80042c81456804a135188085c91012146c04c24cb432346228539098f202042212480849220044934c0401004a239339000241062d46009000e622c404941a41c0360600c0a040d1164d18109c010138c001902462442604016083908206a4010188a063000852118c2283602608652459304208961d20411660851488189960144c84a8) else (if i < 128 then 0x7bdd06c18a59d484ad0b3a4c727c83194450880012bcb0001502428061ca12aa1005a0049489c8000600800490971040c011c190642721e010061342830000b9020045b40424192801a09517083180025394104a24138011b2254805005ba01060c0801b43201042e82800984a1514240142804808228a31205821002208190c8012210120284010000026ca005108840e45a414900a7236002c80c1426081112094c843040c242c0183480810504ca824880ba401a80cac18380413e6717010018110484c90110604500218c10215000120e00f4082022682942300210920c040308a0406050820014a020711405c2092b1a814021003c244104520212cc002861120c03889219500064050528a0840c0c98082b00e2 else (if i < 129 then 0x801db6e59e5f1584f51a3c8ce2a88c1ac4609c0012ddc90080b00e0222952280002d5a1ca76208101a91000004a498724a68260360a51682011432801860810320464060b1c8881a4000c00608520210089102411a2802860510905c011742405282882801241c2240b388012218835091364048c008404d8002042008102d02148844a0801414008c00411ac004206e348c82c6170400390c422a2b2402142393848b21402940084c003122053903b09010a081de111081600228c2128c09224460411a0d9464260812415304028060424908a025800915c062a020006881c8200145841801506135342e6c380090120108381409212500429010c80e9d4020180200211820ec1013d8203423220146822a8656808c0 else 0x831ea6f19c5e9564dd113b8cc2ac8c1b0460900013002860821034050c60310140b8032844c8803b0000e48859029099222c854040048d004a24ab02a9023004f0df52251c42a40009d3301410820088033918144a1020404380300c5415801927640a8022025383110c300080540122882c5090e51a44005190096c3b0404052800a1030040c0894088a5426431c40840ba41a010865a001211a020c2831ba043680cc41000a71224251082a50851c09880008e0101420111009911416020460188b437020111820620508430a441e40a4100243202048c404a1400126904170028138848060448c10040d23c74624ce001402054a48094998221504c80a30830242400900d115023004ea56208b4050740500b01408))) else (if i < 132 then (if i < 131 then 0x845ea721ab621674fd173d8d02b0891904608c001323008111884830c08005400050024311a30440d10491232610ca1185081aac2044c142c24aa16400340400002213a4013b4002015120451648101400a4ac00920030630225850000a4472a00430115b61088007a480281200c043113d9011288401c00141d600a08c280198d15c06927121e02050600a881b4b130a0811bc00a073100441c1255920102e0b410000253640084818a0a40a298605029105348a1d4490108318c04274811a6160059081b08042400c14b121a0b01602001838d912084988610cd924462100380861c1120848008068830046414c80492424011c009481821080c6212088054228c2289712900664c020aa10340c6a000532420408e4 else 0x87e03759b26456b51d2c430e42fc991c44f0bc001345d049c950130c1280e0c1401818200240498b20a004800004920d910048801018421c446648a1c8708b06a2452cd30e00110a384992922405a80c430291a1060001230889882162501b828808000441314a9002700e6041830113602894c10227104482346f03019001a009080a50b01660418201408100c2209800c80405c091224088a221403100021d3240883039810c22266418d809a03e0788410049011e0124d017c2289c0408400801e314302681119b42851500052e8ab020404000f190330c4064602d486e1e54c0600b0028282428491142882b000c4082902b0a4220c06a098037150008c848500011860c0990a41c1400c153c3c22673063ce4806) else (if i < 133 then 0x829e970da05ed544dd173d0d22cc8b1ac45090001369c2243700e0fc5c8108830380f504087bb810a440b9c10834030c20120a81122040304d4a1428140a248000a506430aa4f0100106046a2844415d9d0528200089c2826684c821ca0115710221800a043a0482b129418a8801e22c06190e1c1404088082302a5000210650450530200089402019200c040243612230081c848305a002c8001c0b0015550e7c20010a8c22482110d060123348580e000d82300244105317002028044618131804008170c08ca44288c59851000d31448c8008a989404020c05a453856c48c03c80201000028160981957602088440232c0460288c5821025104112840a2300028587311070203846974081028240004c2c816ac10a else (if i < 134 then 0x809e36f19d5e5574d51139cc429c891884108000138d568000249849980484050281932000cc20211a600202c0204600072c048455580249ba4462b422004014044009a3c924a80404302302079201684020580910446a448b01011060ca01c1c902a61240608203b00005e42040182a255448108c01c3230106284090f800010a39640209882340240a90d0085506850883a48065041d6242a01722cc402a4920b652444484088102558280821b09044060055248233d010200229240066440501183c000114c400210d82004801031504221400e183409da27034605808146216200640612520d1020900a12a08e1044004fd0228803e01004401d0256206c8092843004c0092212302c22a01104d03001504001851 else 0x821e4701a25f5594d5103a4c92b08c1ac4e0a40013af7d0b620013484c0210308c120010439a6930770c80848268870220c18e010408020050c481000a70a85425020f18268610c4902530116080410110822682d00409e9a21460182002c8235108049b1082014388a8101b992561061018030c2010200020c836a25000a9c040c028612e0d51c0b28f06a8c004025009020ae1a1401a801140fc06809232660281b090111941a08931834a29020450c0104100630028400090020146001c59202806888048d10f1114c801208a5900400810630041a004a0388808a115550658841007080440a844005a3002680130014290418050434af80c24a820c2198401304028058114ac2562350083841a742224600a49320))))) else (if i < 145 then (if i < 140 then (if i < 137 then (if i < 136 then 0x7edd46d1945c1504a102390c3298861883f0740013d23835023465800b912128b94a80320446004842c3062f4000bd8410850823e024544a240010284092c8001655a011c2802091004840e0122a0842040cb000cb25400e010849021620c200e8c0458014ce700610541202260d9280a8214040c48300b6823100583000828962c898c403993a15004002426a025460b5a74311001342011880508c0302615089100000289c3c42961b4242080c507000250a0c04001130418004a1806c0340201c310a020801088918130791400460804005950020711840af1a040a8520881214002a600ec11e2024280181cb108512248c2048502d4000e1811081a100aa416050002b258448840000ac03429000c834140584180 else 0x7f1db6dd9d5e5574c5113bccc298881a44908c0013f46062488419006868248a030a42462029008e19504e80285a00a904008c5501000061e8001a102ba112009900c0301607a40000104404008c04395010223520409e01431200060450c824900340edb210810121e408960209aa26c82881000c0110822845c0f91625489040800a3921282c82006c1040a64cca012000248061640210900386000b80009c272a504c01c214400c9114d8670003024c124b000812a045e2d02a030422e92910d00c2244210188a132000051631103282028200b008e18620000a3019e00028068e20130800180084a18040b0048949100cb8c25080199c1081301806c0c81c2b010c434a0405006226c18195ba028040a818a02280) else (if i < 138 then 0x805dd6d9915c5534c50b3a4c72a484198430880014164480222c84e441208811203409038c0002848c17406912414881b8093880404040421392a71444b58901c10c018a108602e09a0420a8308247812422115890b0092604102040980610a4c583105007200050e1400112422600c50220a0118c804a09441406808c02190028458a2c10489a840042d505415830240e480608d702204a2c319192224440708210001d410440c8402ca91620440350c01820e080a50820803062800492800804e00d0a1325021500a11a80968172c029829a580400444c85986c0000040168022b2530000106d14a1961481144110214170401580000ae70082450080394100ce021922404020805d1c00a88318000074a3a0150a20 else (if i < 139 then 0x7e9d86dd945dd514bd0738cbe28085184460840014384238684041926300808211822920008d228a3c00460c290142218240a214180134154000249a0906ac26243100031c100188404282601d006a686480822d2088140903940a0082100192a0ac00280401c2188963c221dd100500044444b00a588200a0089901e01060a21c7012a400730c11010a022227c03cb0c33480512a4880492e20154c10b5910b0810088080c29623408829068a4b0310e078210198004164c080180520510204230232804404c005020011008010940a003d13084106c8292a2062a9464026040440a42480b12c50200842c931090400d08900043000006828c024001028e00a814c9144cc7c1480462c3120448140561a00007406112 else 0x825e3711a45e55e50d203f4db2c48c1b449094001459f13e3404ce003519c20f32a06c0000d00f5482c1204204981440a00b50880b22c0800100970670441080c0581a2108988009c1006106a481131011404cc0c0510886164405d18a2880034265c8402abc540404100021a40000a100132e0135822040001a890526040002021300a2681110642446008458c0121c1600283609438a60c0889781903a5000350401402c4206142089140002c200400b64a470441d420938a8602cd1a8421005440c582c18f800240660205101a10242b5d5813806534008880190a0072c9013022016414800419331003408701fc1001a4222002352430305608c6013f424400845c410220900484c8819402933407108885183310))) else (if i < 142 then (if i < 141 then 0x84def735a960d5a4cd0d3accd2a48c1bc4c09c00147d10000041108d284222459c00e010218809e840600404c22956c80e8021a0180309500c04867514da382140040040902012240251419301ba00048dc308512004c0c4b80170b565a80406130082038880589a8c040548705e42a20405083d8a8829a507202948522704014058664882026280d411088b0a314210a4088504356a8458911528028641a3010c325424000808202210003ca700c0000142088ec11810046a614081c40611c280d49931804028041c020228142045205a000544484420420905004080648a443400e4112011483020a00dc19189184282841881049060ace02d4a34042002200c80211b0306d59c184110322e0c96094033008a08701 else 0x7c9d86f19a5d9514bd123acc82ac8b19c450900014a00402049b00cc34008080a241c248c3030000748030c3002410028020068314084004408d12e030640800880209a140408590010905238424001261051604251918f40a0588086392a710000885138200180406548980358101a090c94b40b2202ca0501814830182c488582802504a5000022228404028580036944600284288408901626103029882448418959038276006c84a88d881100211041055a0264264220165051020101200889a2208c128020010220cf0d000a0b5300e2010480d0c31209106493602058004ba428405208660250300212404a91408440344c8506d08802c15080800d0921021049c4211622373809010c1100d0788302e1800105) else (if i < 143 then 0x885ff76db86717754d2a41ce12e89d1cc520a40014c13454e010924180250080248dca5808340089480ac502002e844410c6806240c18101128a01c0d0484a2a133008045c1925041104440252041e402e6041828c9821082002120615030860400a191020027c50d812ac10401080c95204704ea0c0028281016ac8064008106384088d08d13004c2d0890056990684053e4810966160300c4280810204119c1a432213c234214841a40220eca219a3801144790500110e10a0612c82a41826061823c08139100a7504c3440820c4012888148010008cd0883a9630208952085491218838c60081082022850301023841460d28505832014880dc5a0a0027e618119b220016a4e5098b2a3f0242288b0079100024290 else (if i < 144 then 0x815e76f59a5e5594cd0e3acc62a4861803907c0014e57c169104a1030010c25a2f8e4322900511012007a2007011b435100801c08a0009628a2084d1731f418458028a0304304808628384922600306c88230d6200410340049604a800a2022408000e747848882c32200010980898210494408a7102122a499210d6151480012748da800004652400c53311800185424ea0114e60300280314028791090481415448038c242853204780502d3894246288082108a0422b040000020244aa033c125810000c090105224068461c2016180540c4c0c027314160459890060a00028c52c9113b02208b8088946af060458c281260a13040870086518304008a4000000244460014308a214840014181a9600628040d1080 else 0x865f4745ab61d5e4e5173d8d92ac891904507c00150859090148505010c2822300018843b429008c088a40b290530020f00b013c2224c091534c0e05600082ca5c804602006049d8a561203441889020244015111194255300018d900e0125828852804c0902c2c94000712c5526cc9b814208640c042e02208143803ce00908a4602610d21822801100a0891046a100404d7252141c122400048a180840c61980105d046108702c48283805800104438120038020071052af35c0808a82f8a0332ca18102e114002c4c3058218446281148002d8440c095f4903003000204d8819529028a4c0143000800260520034407120c2189885013304a71400310834082846219430e30440030892c8c6328281908020300c40)))) else (if i < 150 then (if i < 147 then (if i < 146 then 0x7f9d26d1965e5574cd0b3a4cb2b4881983f08400152bf068509a8180148065b082620d44423069d0399025c8a11183cbb842028042891c99402241038048341008400b00a01500ea880181308e0462210380040800a80886084811400a00121103280508705083f123268225800282020380282600620414082c414008a80324904411dc8506c4493003cc0f12081c6003d2060082f44c0009081342a580082880320e20f60900a04702c048001c00410c7014183082464a4800412b126102882480811104001500129208264008e890d08115021d52c8602703284443430703210800118a110312260543108a28700284c990700451a24436102181104800e4d240a4020030008b4830564009a60009b4100cc020810 else 0x7bdd16bd89599464a100380c1270731703c07c00154e33b11a0000d01ec16cb030ec18a1894f0010a024c2009f00658810540318003004c92010502906c0a0401085122424616500158064ca449d108a3225260450404e124480002819b40152401483c8202314269083184330740c040d02520200008104c0108454e8110491818204420508085b0a020e00c952188d0082806c831632200409958940000300c5a80a420942a8059050420002ec0028c02583120aa00152a18051020c544a66a04020203a0ac3115068345151a00b064858298221134240410098100024006409011010006a104609840910460051096828600001ce11001823c4984448150034020103c80000242e10424200260200059403a924218) else (if i < 148 then 0x839e771da56055b4e9153b8d02b08718c4508000157005a8a92000051a0146850b0a20017084050d4364900302901c929d320020445600a48c20001080884b140182a016116911120614f0c01b09300c20b4105032000ab0a20261831024390d10980000c8903800aa9d040249b00216241580752a09001002e2d4c048118d4328000143042420e2281d8b100010a829ea08aa051004458088410d46a0e4304a6934228c800092500a0408201880418002a098a380cd0b422299304144890008a08849911c2204dc201a88a05022d48703040045ea0000802f8500624c205b40384020604119a00a4062b531001000150841a89040b000281d520305322288840881580653221c0a410485040409c10a851c00048c230 else (if i < 149 then 0x7c9d56bd915b9514990739cc528c7e1883f080001593005352844484b804104109410e800500422e0088082211821324420036008110414008c909a081440458f702801a12a85091920d882024204402860a03848014020784502a8580505818008a1866038802406620900908200148c020c05c2020a0a05c10189b64ce0010088db142e614aa08d0166004200812330022403c0c00a08a540e444242418c0500a570d000000602407802dc0902c04181c80080242a5894d00425008248e68a203001c401421017296008442618043156241d0b0018290200815718c3800000802080903121406008118c2243ce003c110c8101a808c008e3041022218000688214260c09c30210200838c848610204ce002243080a6 else 0x821df6e1965d14f4b10f3d4ce288831a4460900015b42d4404101c40010205289112ca1692010804c0d19a8c0524201592832940828d3040242a3202f12400ad1e24247842821132420020f5009802400289c982582414a0601e4083914300240e09000a1062354a094ca2202680924020820748c1b040001c212a7514400923000095389164224280482548042001220911c0c8080160004b002a01320050a800c2040208390203141670006806d1a828124060c798878811260516120825114069168bfc8066a25000004a0e5060401d10211c204400600804803442a008900003040c40e881c4860200d0800382221008455a03969200249880c82c230044941249cb2024008109c051241188802e48a09822882ca))) else (if i < 152 then (if i < 151 then 0x831ea6fda15f9584d108398c629c861943e0740015d6b0c880650055020422c19003008448d81b0089006c8861511404014431c202640c068489e5085a805560294c104534146025204290094020612882020613c010cb08d8181148482240980220844d1d0088b526c64810482e84310088210083063088705a1005a41024641081c3842304a1b05219001140492c03ce2174ae380652c0000082e80c1bf028030200694883800144042c900a182160540311182111a088180844242000cc0419d30600a210500a89934106b105880e00006e20050010104600482ac24030060629841141871240810d0201336648b1a08a04a8316a006181411002c4f0810126bc020001a88000183420a18100050030e81c13402c0 else 0x865f2749b36356a53525400d32c08d198440740015f97b0926205438812600050c00c108a304006aa142804c8124082d0b88e1260440d482029020012c00055036811140c01d9a8892360a204b504104000600184010a04308e800c28005778029441a3900722460080a923640084008484d2f1104550842ce002084010080669c0000516088163820804c0c50140c23ca14d31830341106a05500008e1004b0d10929b244e80c34527521632c002610d3086288582cc9e8345480a0054210a3148e0400020299450230031804b156005168009409230840e24bb08f00e04091820c1d2402850551093073a091148103050042018242081113040c928b88a016402d28103d0231484021180995000a491480c32000480) else (if i < 153 then 0x7edd66e5965d5564cd123c8ce2b08718c4209000161d1a4406180c36010814ce0948360028c442122b2c508220434940a930c4141002cc087006196100c09314280c0200001107c0d85010828160828010c2088254a03040088094438e44810089a5020081d700000c07c0b03189742042200c6081020100604c23ca5b2070002124d290204202418852160d00246142800408402cd03a0004b80662c0024140080584543810370632402cc490b12055002092094030440c8503cb08321660000e020c002248394081a82504e0801411860350c8b180926800154230004203b92220e823095a0a154050800338000424152440170073284013d0018844008006414084228a08bcd2448043e82c2489522800060c12100 else (if i < 154 then 0x845f6755ab6255e4fd183dcce2a0891984507800163f10bb080044402848689b54a405d003e08010002490008096214c019198020001e81c1840243014c82940d0a0a0000258938102a446200c01c8a1287144f18f02681105c8c06540110322242021895610048205e200121472a4246e1b9108308ea8018830800102600a98e10241003c8e003f0746c0848c1822000102447689492014828024837a0a14c8402990061101043c200106836568b854910a1c25200898418880100c5cb111111e0042c8aa42a5022000401101a63053a204a5012a0403a048580111a9010640c1503a810648008891b13404042008c06481340c105c024e890220289d98208d41a241a04a4012262021e310c001012c0810828428300 else 0x849ea721a760d5d4d9183f4d22cc921b8440940016629042201048c900410a80005832920100897240943207402c0419f583240000d880242042a44140128616414880e091918131080158002280700a342291438310402006091c00272e25810b180000ca693c403c11258298c012453b010a802152030a440ac18d98782842a04828416200608c148140020160e208580384205028804302001815041910100a110048217209b880620418269241a1600811ad59a5122240918282008d30aaa940100018006689400185032584910300302a5000948008201b210cdc0cc82d222642040900c28e04ea20159256840100a0c85a8e8920000522507000306099900980037040d84750c48820e08825031608202071a30)))))))) else (if i < 233 then (if i < 194 then (if i < 174 then (if i < 164 then (if i < 159 then (if i < 157 then (if i < 156 then 0x81de47059e5f5624e9193e0d52b8901b84b09000168556998420454c30400342011602200213103001080d1083082f20226d0853b1001580a869c802091046e50600801b2080840d80031e50c0109803228833006851004603220604480129300220701250cc9e000008b38012a60240204000110135061891c04103502258051aa1204702b0e10268101440b060808e110680c84408d01c00e00080095606142818230b900470e87484802c052104e48898080c420601478204921620413050031122ae0535404080620c10008a5a01008881a8422b20006c4079d0d10b060224128164080024489342689220a0d0364a0210224200854094a0204a60884bab1012c080e2930411530884a618102c1064008719a1090 else 0x7b5d26cd915bd524b90a3a8c92a08a18c410900016a7d611a44cab0800ab2408e92041200800a030480288071640210013010014c80481c0121212088524100a2430e0490281020a408220989825000108804e5a9d04112acc22c018304260510408a1a510001898018406708858304120020126080011ad2d1640c00200070c02480165c12c01042264825258140508286513aa02420a0084c88500020e600580442c1486c8080010012304114910949035244c38c80aa903880c1a0812007280a060c0010a414c008dda44a00084006942020510002c08828a88328c4920024aa602e0e43013113965023942080020008c2035038828034c0820813602440041020a5413040024c048651700c410b81909130144841) else (if i < 158 then 0x7f5d86d18a5ad4849502378bd2888418c430840016c8e900092220404c408280d60930a8b90880972221e830b6010aa54240c00840602c07a060911214825142640818801505488004d100a4252a3076122ba247808d40c9008466400c1418402116204001c34902210a90a7c0931d20a03000034620024408a2191faa1000080848642c4184811b1882891002a090581ca20320411901a5082062a12002252041684c8a50921506840920011900048c9439005022654000464011001104a91010070a070a090a11820905e018608a84004000094142100820a0002a52003a2428944f102a24400224f18806a042804000081108574c54d6002201648a010948811505462026028a363044005c818828604640040802a else 0x815ed70d9f605605051e3c8cc2cc901b4470980016eadc2e120a04c88125800288e590894a0d0082400001380024440ca508003a008041000830130040f84e135bb06784a96408be0d01020033498412002c05e2406080202298504000980644d00282402c42621406111093040025a890542000a065605b092050080081022435668040c6004c1201ac602000419205e0852c00422f02408d1241d2a63584a92453048263442c264230900008d5198822025460ac1b00018200802060886304160000070842a9002a040882833c0188804b00b391302a0858900a09056090860109007724884108280022a8419f18a08d00880c4c51b41104021441182c287184202890101657228068104730400474e151910900c84)) else (if i < 161 then (if i < 160 then 0x7d5d06dd9b5cd4f4a9053a4c4290831704008800170d92841000c830448c61e212031203c410a29181820546a40a4000164782894150360102000cc40a220006280142814102042e183010001534c0c0050004a20002417051ce2040e8e44298902a40c650010120b85380a1061a000151a490131088ab364201010a038460a4109b484934020009144068a41006008183bbad400a14a482870f4088018202c18020082006001c0304880128095b0e248288d20b0c180520984109a00001a614078004046248a0184b2200414298188141a3120204a24a44812446080518522942a0991480e430248c900418840001026c5a0113020100a928804821200480d0c15801002c501603558602ac301680000a0068c181804 else 0x7c5d36ad8c5bd544c5133c8d22a4871944809800172f190a0824002920020e1404c000018001096026086900d1981000500ac000860200e18b13028c014c309e00152a700c8411404310004884e28b2b20442020248101b140040820c918820044f00100242a018a00c4020c2900400018d0120005426d2c09898403c201d0029006500838041162810208e03008881c42604002828300340481600114315620c902420434444000029800063044000d8899295184496280442b0500c14b80d038230ec531183c301302c49a00e02240a05c020042162008203809102a404a408053e3b85004158213002100600c8c4118150600210480922204242110c0580c1580106ac2390e2126e00a50843000c0a0dd091c12600) else (if i < 162 then 0x809e16f9a55fd5c4f91e3e4d42cc8d1ac4909000174f96c008839b450356a00d08c26680302844864203092440f00940e70d0200c00040493611800004930938060a11b411a2000000cd5008002420201d82190102104460d31019a83008111559c08a002c0850c0082241002c38031d2125a268704043ac00a0980001620d064c2040001811242c582e430111000c854180008260c08900c1522c4288213002370c5086cc2008240453202050822c8846aa106c1023354640482a814810228820449a0020748084b0487b0305c22043001192100a3c60d005204700086b002a1314448081ca4821268c8085094000402808619a9d101424a48802268411e8244a4048b544420c001081011562752640388c408095205 else (if i < 163 then 0x829ec721aa6195e4f5153c8d02c082178460940017724101600415a0704000f0070000c0e200000d310221000860126444a040d80aa001824446d2201020a2188010392256a0a0014009140500c98340298900ce00061040936348013d00d224708008124b60051504c49840818111065c5240ad8c130441044b260a102010b0c0500614ca0482182514076c00109a3a80100cc41853700a60809941806138200c04515252a822420d0b109003654284420920033204842900c40912204c004124150502405a90a99a7246012fd26d8413c0a940000694608400d48900a424225980195c020782014308081810620410004001206209149020231700809808a29c210c488900231c4104d046492c1447040088c880a42 else 0x841ea6fda35fd534d9183d4ce2a0811944509c0017949201000886100222200c4412408ca961ee2085016089412241d080b8116720680810419952ec040d08b0204360f45c0b280224489c10402a830020081c180500430e2062c0e102200815a440fe0a0080488bc2c9860088b565811e210528654200712c04c00102082688208409044260120020041289818a6500111858032040a8908a502a020020c140c16195420e2051c9aaac128a1424484028040c80c152c00c3526a42193850b00a001e0091409502488714a121e35880ce019201a4084106d1280014260201c024420106025800858000060204e12219160a414a1808308204a7010c24202000420894a560024400429035522428c0ca91004152660595)))) else (if i < 169 then (if i < 166 then (if i < 165 then 0x829e46f1995c1544d1143acc82a4891a44408c0017b78c83416c01140200069a8c88700219f44801001046850990e210460ac864107e320140a805538982056a10de01e424430048004188b51428388352900520a4501c088023200ad5c4d2011a0082adac0a3104140221bc0121986008006010208140c078108a20020000c9a2029799010480268150006128182888381624c00091817628062808fc009783410020011b25b21208044451c41806e030a40a16144240240052d2015180018219d1003006848458103c120e2863000e200062140302011024a0b44a1805083104481a00801a40005d6053030330cc1090c808a8700834430844184704a8008043a45400291240a08906041010812aa0122e890482972 else 0x811e57099c5f9584dd0e3b4c72a4861883f0700017da9c300080c8261010066200680200102452448489c10822040228c31050301022899a008401510e40b483020032c0289500fc1104c65820508803016a2003905c10638cc565100008000285590222280000541203318803c8a49442b08612628019108b04000ea53003111113000d00505584420a1c82c862801224e4b109430a6700104482621a05001120000b3a2202f970889016604045aa4242301480709509908440442c701a20010024c09400c0121622018140241700a0498498c1ad004c1112c1b0042242110c01bd0d50804805c281890002350a800b110268409501a1820420c832007681348834031101981088840b021910466214100801b000240) else (if i < 167 then 0x7ddd26bd8e5c14e4b108394c42988318c3d06c0017fc8089ec1841a2308c002b1050910484689a10c3065060089081ce1c1220b1a600010470c400b2c10c221100c58250a128406c01c80308204022a1909838a0242244850149080084113810042951005006985ab0000081024159014586b1018104ad64224413426483012000611b80060046f41490b00634640000484108362a00964048375080410099830872c0640300812d5082452001182411001909888c9014cc08214241822400551208010b00c20128832001208c9c1852270820a8700900342c502821588a4088504034090070050240a0848926a4022a654381100e246aa408190b143080508e9886012100401a4204a801068c009100204242001a420 else (if i < 168 then 0x835ea711a25f5564d5113bcc828c821904209800181e500e075442050212801c0540111240ca0710c02181c381314400090c50541604244144020e0840a0890d91129811c69d0888041b402c05a048d281000ac081c901100300951c002e007586acb10109811262207e41341004a608d0126b204040d58c02000c230ca0c240790020ca98001007992580006489b620326094980102095200842742221903022c500830920504914d40ce263026080889000703e04852119010004e2934884a2a3202781011603112047080c283061008551082d0902504b0068049951400982200400405a020c918051c0240206c1330a00004448f1202806102808c8100010102e82a488c017082548781200120c44824906b25214 else 0x7d9cb6a1875994148905390bf2847d17c3e08c0018412000854008500900a238c94090263122605783298422c28954192a8440e02cc4820828200e243008308a020c959540d215000e1040d205a001083105024908666600a000170a068411614040a83400dc84508100032828eb88841954083082594506252200000245000382c0401ab224500000b28002835202c18410182802c430435807331508091a4140a20040090281829602c4009840b00f21a06c060a21880100105a91a1002024444c002994038c09e98a0291004a01908a089075080122d08a0c028a41a0430510130c80000046010082210412d0a0406a2c3400420f4426883008801b4400243009a090400008048ab824544c044382e002400a0d030))) else (if i < 171 then (if i < 170 then 0x7d9db6e9965c54d4bd093a0c428c7e17c390800018628f52053000086054c0003300e600029910201100c1c90280a12180840440a10a010e5016488100024211004a050e73042038c250060428c0c882e8142700581483008430a4612c4889380080712610c68a144a6946514610042a500819042023004ca10120340000c04c0035831084688d4a1c911102108b00031a44a8b830021002540800645056a1206c248700a081142e9800c306086104f10980710000e88058411812028624c400513544c041028b2c04200c40bf110410700a04430928957040841208853010809402403b00032ac50a89019c26040062184aa244409820884a2a41060800d03014110018200001114628484010309213c001a9008c802 else 0x805df7059e5e55a4c10d3b0c529c8b1984707c0018840003080054400189100001915119a54482280c00172100c6398580120011cc1448c1002843a88c008800285060051801a2030708905800870822a08c94088985244071065aa0140462a025981d0401824010036a08460449071248092208a0110ade03108a50820841a705a49c0200ca310502197409a8aa444240584a1090040051021b84140222606403a48d2204010083498c120404214b100300eac562c341201484249499002040c4211011022a44404188808092006458161055004022092690710400a01c10401224140435ed40010c408458861b00234420c1c0806800430aa06a1075160408a8e4804b0c462210a140590224480085000e06520ca02) else (if i < 172 then 0x7f1d86ed9c5d5564cd0c3a0c729c81194480840018a5e11c53520012441870002005200014000001b61304b03100601254682d10103600044428824a108300ee6100408801440201088a7a3004c094400310212020a18481648564e6185802c08b5700c08202060103265018080804462a404489280605828c88514901408820a4d024b54008099090c0a0542e61180338132380c060481628108a9440c21600444230c908392844c001ab020031320420d608720601008008101c28034c6158522410502291045131b006a22544d0030500023c0498c1a24000340909a004410490c0c80b000040c800911c092508918201580110820c224acca64000854903821250a624205114182146c10b000000278400970a318 else (if i < 173 then 0x81deb741ad6156451d26408e330c9c1dc4d09c0018c74034048251738301210140b10a014d86308059204026240080c94250168a00080c0048811001024001082e9800a820311842241240840e086189034a08e1502220548e54a100421641cc280c0a82b130c8010151822847601422189405400090d000240f052019241254021308004408a59020268086428420700a38050062320080846019983d13e000c0415204724024001005191240a18252812020460c3840030805a0180a084c30560608614208a2262040a443220f430284c11024996526344400239006481053c824314462a4020b17a430603883dba902000455105228302144800f82109a31a049420181a3626a48b808ccab02841d1808888041049 else 0x7bdd06d1955d54f4c50c3acc5284841904308c0018ea1000f4485338544440235a9906402a08a001501c000c31634005050100604712529203221c1a0121000224842008240410008c2041a30040460402c901113444b41d9b0124028000004b74310002c1880a4c2050682054c16a88146461a04281003080204418d4120448dc60400028228a418400b48503a28c50c2100311a02c490af00a508a80e04020b31028010901030a42c00030104e9202488534136d08342840b048e02f028a5c210004062406588100e48200a89003804502400890c5094a1d00809180011600062ce0210214844042c046402814200221c09bc090360c08160a082301224c2081a8142100446290b00040488199c0c4212502584890a))))) else (if i < 184 then (if i < 179 then (if i < 176 then (if i < 175 then 0x835eb71da15fd5e4e5173c8d02a8831a44308c00190b81951032a480005829850268c1018b08085320148388553200a088a410008053260c2680032542081800d98303708010e1121e00048c08468017394688648818ab980144011240fc18002821854900034062e880d30d820048048403002c250410e8c00720422205484120a9378431408920206020390942710f07c0500510020e00a0983c50861043c08c8180620210e6446941600c0104051a50278020080c6901a119226060c200442074409cf01940825560014248621c34843172920828322001000340024082f8001a441004c6041c12142364c0902108099242a6452283c022008c000411018500ee285590011c40220000890caa310a0d4d822280078 else 0x7b1c46797f5994448103388bf2847f1744107400192e8182100801cc000208e52400221c27c0889841f2aa43280118004681608a0c5c42a101442404d45827280086a0d3812122042000a8409f0d14203125410023008420b19840000000c000c0043415082030108909038a0126802420734458c3800409250004011825976166801108b8a046004114402106100490a44864221460002053a28502202541098100362084390078072400d84008249104029d31c00a10446000858844083284c10380161122002d9418040c0004988f008408452430d40a080041e20412c118b0050a602051d080004c00e1c0d820208a200811a6020380380b02c39904220061401e8a000c60e001c809224090010212b0240084894) else (if i < 177 then 0x801df6e1986055b4dd103a4ca2b08519c4208400194f3208e09024881c400031040404a18d00702157c600c992002810004103134821452e848f10b01626648041832e08020029444085115082240e5008085320a00483800051800000001484020048c612c08102e839021000a53628498c4830280744d062484032000aa141131482472c202b8134a051a449814ac0846320884c008584038c1815829d9b440810041a82142040302f40490446c0201010209900cc410419500000c04d919821182442810012b51f05a201154109084184854a0048a4404000288880254008546b18c10c018058088a2d2d006494ca01879600000911030024100809c2029a2030ca2023d062066408000159281c6004e888c060150 else (if i < 178 then 0x7e9d86fd9c5f1554d1113c8cb2ac8b1a84808000197121214824918910b8140ca04881ee2261029d24d205010108a0ba004081060068a0005a070002e02800522040ca80280000b5200601484004b100e2484881918b23a241aa401c803100401210d1130024046812008015041518424b8e208614d71060101228288889863421206550c1200c0060810940c228260c9140d241a80522914c4292106028a03a008c040020c04b4804ba200040d008e5134066e01d10209c10404088484308078214080a669100c0a820020ea400803044d1138500226c00002406340a48e2d015041088910a43cea202240145180039600058a801082e070c64b6121005330820334920901304a40202e80a11420054024aa1002041b else 0x7d5d46d9935c9534cd113b8cd2b4881ac420800019933c35800392036c11140145032040d831081824208045a44a22020000745e0889100102a0091040a650648053005d30400000a858bd280142510258f084022288081329000540b1040ab0041040744e80418044806190090d181420180380cc0411240988408415422ecc501280084028048010060220a8311d8a11111160844a406298028244118900a32400d8945a10222202d1228028290080dc2ec1001244002454109786258000300920185108814310c6031220008f10888c0700309e0a608060083915c043200488810800230867c6006182ba0152c60435c03807440081048244b230680d1200c10020209c169942190504801882482040803c6111230))) else (if i < 181 then (if i < 180 then 0x855f3735ab6296850d1b3e4cf2a88c1984208c0019b4d40001084805115b2804aa0108c38f0011444822000a2901800d16000c2b2782595910092533c019a100b01c0224a0244b108340803098803103442e6015402202062829004b22b2554200a800040510a449a2812b2016e0040008471e4408080e98b304018a804040930140a0686a1822270264018009d4b82604445e02049a304a580019012403084146130b0472061560cb45a014c040e250f43904022ca0122084226a3031834f01044800804a31b10040f400510a8300022809812e1c0080c4410286b0738c24a20860002144b0d5100430042c301910430407a8892b881a0302606110804104700c21058010a64202143c40971d04046801086500204c5 else 0x7c1c86b98d5a54c4a109380bd25479158350680019d83204289810834520d41902082021a08c030a6c105602c084410a10624678468a81240000300c9100240108388082150a1584a0000007b202444d8181aa0420045041806e925420443403430630c004605308006640111800052401a824085810a20462e802031111070810c508d02d20c090289161094002482408071021c4940892990a002e04a08124a242a6c5a24326800400204c02c0110348685f8815066400049643019c3148ac88d11e021388814011330c404c40100038200404601d028003720610084a6b042404192590418207026540102c00268080698818805328141100000e4202140901a00b230800c04028022400007442490114a8c102020) else (if i < 182 then 0x839e46f9995d1514bd0a39cc5294891a8490880019f9308b0041040c1a90523501e000020a14217088093c13310f12c2688a028123430201c0916da02502195d81088710a00060c08925628011068259a5740084209a0a28540e0022d88c8421c48073820c0021261484008839012205a90816a01428c02850010720e8d804020c22024a045592820043861002012330028021ca5ba3bc1440312050488130e8a90908040612c0212540c424144a054210c50a0628850c8012a062240c80c16202122001990114984102b40440388641008480c80000224815228048000200089008f30125e818061142a44480a03142810c000a81c152908b014cd009409293060e9006994081412299004a622642240542082300702 else (if i < 183 then 0x7f5dc7099b5e15d4e9183ecdb2fc9d1bc4e09c001a1c004421d48a0823406054b50b2002030a982248ca0411408d1200468100e82905090328306004038102105080c10058000051ccc4aa08ad18010004c1d12c0a20c0181c896cb14188207a000829208051004800250044c9085814011384000088618a1422086343c0024522101009a3803040488b42a0000100f8c1431486004cb0120210304502c1420301042426211248042411220038827c8013c00510130881022024210a0605418881070858002088d024404aa200840c0411a3862044486882928f07a8ac38192695700844d0109d80064800838aa3a000401430001e8151402806486b106184103540230c22ce61390052351606b14a82cc08146280041 else 0x7e9d36c5925ad4b4a107394c22947f16c37074001a3e218b00993048241480e984332c00c642762500822024d10a8c4568612402782c44402501d039284140a8811806aa01440909138488420850071022004524418208d21122004d1403d1946102049c1124a32604040910810a01a814619002360128a52a82028106a4282100220a1480bc845180224400380dc89828002c411312009163804801100c9522e0c0000ae889030c100f02d09c61a00c0c008039050a004a00431060409029007320402004a8539080102200710ae90b64066508023c10270451e280b014044015674082a90108692188c00032a04428c02e90220cc90301401011005400980012704c11080228020044910a404a920540241018c4204)))) else (if i < 189 then (if i < 186 then (if i < 185 then 0x761b76497155934448f1344af24c731643d080001a60522082610110d585100254800206062000d51c00300840cac4a34200b10240a00f0a408a046e80c142050511a2002089ca21440c6c0208e10026882c1082c020170840244840070000501b50041007040804800301368440390334266088c9004154805020386102880a402490c40b0e882282894ec25407028200808130882106708012420e022a04904059112040112c48800000480c20009b21450620f598623106001011c886844020406a1043000120a842412118640481511200a004ea08828824140002201000140d10806c218200a044808994005930304060400281150060500a10022243009418001b9144041051c8380e24005040109084500e40c else 0x831ea72da45e1574dd113b8ce294851a049090001a7fa4004a0808000041a40b0a3526020048880d0131a814120087202144812201d2164604107a8232815000b01000c106002860721aa51d01007040d0a686042c042cc24a110300894440d90134c81dd39911a40080a409cae40051422081003608308029555212200060a05c10c12222021433420822062c141219428a62a43842000416624ca540d1280a70a000e140110206002010c14b2c52600482024380344081218a050060ccd8265a42b92588b005c20310454200939024282104410088321151201c8410c082438a00200005211342c08089a81004e22c0418012004428970422c2954020c3042d22112004828c10c34100c408c8019121108d85601532) else (if i < 187 then 0x859ef721a36095e4e9153d4d02a0871b44308c001aa21910570c01c500011a4004181580580002a06528d8a61423002c0482010952aa10945a750a41027000c8c1813104c825411310252c109801c63250248c2002c23224204cc30920164200b00c40089c4120e54a48068474022c8980208015c20884120581022e10139071282460b00840b80112861909101d0b114648799000b004a0c08100602a1444005841280f2008710a0a9194000a20b0590894414a140b9125202580b4c44a2d204108a51a88443870046c0209e1a23024a0041082104280410040f8070066201202041100021425087aa950a6144102508a54a49c2048408f2308088613101104042191c02032062c0d04c810a3100289c210951012404 else (if i < 188 then 0x7e1d66d9975d9514b5103c8cf2a0891944108c001ac5582530002e260500815142a80643206c04506411008480724884ac00229018d226882024009500099552480866000c28442055620910221088800119802c1088c0074220201142c51e01809a248c001608901556664808411a00452010784344160082a0e0920c81610a004643e184128e0d08920201140aac1c0000090200214208210c5000a0908a8b1c4440000848340001a8947a0288a94282015108623021a0ccc3895423310414e24831840204002110a12022080000926434604e00ad836082502a008888f42104260c300948a06040309150321a034c91854a86a00080600752c80104aa010800e22230440049808081610060f941040c1142b851808 else 0x801dc6e5955c14f4d5163b8cd2b4871843d074001ae70200000404902840412d0602118600c3980448806d81d7020002b91300130c01c090ab48aa024100c12542b01821280c069018072660640c13a008008014d3025ba540e80806400a302266101018c38034083001928022040c28a8ca70a1018600108200802106945111000c00001999400001468844365804193080e8220130004262045a882110130a2c1cc21681578208c882058143e040471a50060448400cc8882b41024008022922240c0450414d016300443d88c632568240288060204604a919000293208ca0248bb01056242043010392212031ac021d2406e080065336a00128688400608c16e6301000000212c2218140001c31840109504088030))) else (if i < 191 then (if i < 190 then 0x81de26f5a1605624fd1e3c0cb2a88619445088001b08c024909a42402020c00060d11020002825a0885e3c00244026c0a2a042a204818a040b3004604612488b14406d68109402400084ac00001004e6082a4254844084100d41138040aa4c500085381120240a02082c6124a080116b10004820d000940820ca011301c2202008548d4874123548112010a59400a80c010240034286b84d100591178014380a24be67a899034092114228905a810403670a940118c308706800044a031102820852924500662e2d411100820284103403a007208e29831242071100204410581200c0658a9111042006cd0849142600043080039510606a9c05000d187422d4920862060100000a021a8103c02028cb8024148c04625 else 0x82de770d9c5f55b4e5193d0d42a48318843074001b2ad60090246542d0238806013088009a01229002a6c8540095212568018800e0a4404815a610300304c2c500117b0405481dc0c15004428e1805501701150839211a09180402b82610d4080240408e0004914000d4c0800ebf50000c8d40c2021048d0b4130ca11020a0020000307322a113904d000002890400e4986706058200210a0422a034d002300648b0c8107d882006202501c711032c0003088e1d010200eb824a841480a0c049528842e478741984803108110fd02e08578000189a12205380001651509421a0100081f80150c62c81000126210c80a810101300840974815b32074480b991508604441001085090422c00b100418b50021008411c012) else (if i < 192 then 0x7b5cc6b98558942464fc37cc026c7c1604209c001b4d9a0602001c110028150459c1487213050a093081da220008b004818d00014210b009c6042504181e00d210012840e00800b513464556c308822144192082132500822c5601503544ca100401882a02a0a4a140a0146000010f92240b2004400d93489806a488d900359d0046152b4002806004a04a00d115434080181a21002022040840c0320280a0514941800622405402a4180000688401a92440a83480419519050211c152643a01602026031090602a406a115801412000038ab429000038421aa00533c0901d81a80b2106600000013002c6040008080000084422c30608402c180090800842408d1180060c300c6928c012b8242c5130108138018211a else (if i < 193 then 0x7f5de6fd9a5e5574b50d3a4c52707a1543a074001b6e8412908130400e0c6e106133500808648b9304140014041320ad00008121884810224828a480881035444001c394102044d114084e847060d4c30082062188005c5190881044800289001c700060c19348a854e0b40240010253a8013a19020000c01174c2398452860c8910e905264820e7020128042a840910c088040068ac81498000a491438a100e028c656208510560409423192016004655050902b821000d92c35a100002210a091d3156604cb602c12b00a6c01408d90b4000404a9006a005c2080c40828126ce180208a194500081320244a42108b81100200821c0208800901914488150538c80012881004066104000419a80050941640085801a0 else 0x7edd46c5925c54f4a9053b4cf2c88b1a047084001b909288204208c9c2e00741a4291058e004500e801012b41e142831820b833252882c9010192015e0c920407404206604029110ac0240a010001c1a1506f80080812324c42025001a230680c00010829a26220858491a8240040410487288118c50c10a20b40300a1c8896124126009039151051400401e098e9060624402c0982570200880012102308040a0d29c840002085710042a4084248500002a4542c0020240233788082310000920800064103506004c814142ae22252a20045025b34500e04041688963002184100285060c719001f020120a2000ca918024e20d0e5005384084644e18802822228cc14904870100591108e01002626c550008a236040)))))) else (if i < 213 then (if i < 203 then (if i < 198 then (if i < 196 then (if i < 195 then 0x811e67059e5fd624e51d3b8d02c48818846098001bb2a431145080021100096182d48710a058318016920100192000012036264520093801138c891b40340d0280484d1120886248409a080aac4208013c1900b041a06000c0603401422c60403a8c106630100067000184800a8881a0214a801610060b2348c1a881081814c010d1cb808a05a00160518008732a00540304090204044adb04a654e21583001c934402a80e12dc28152848001811010082140842c8063680280c006d21216048580380300024458890069366241522800a1b3588c00648410642284436c811b02068c00b19c1000008103d02082002a20050980e94428204850880a9502c3d0c4020210308880058e32325248506500b02424a110c110 else 0x7e9d26c58e5a14a4a10239cbe25c7d1703f078001bd518442255a0316f80041653480182199194212c21d6d0620e40a2951c02780802082861100111206485218008386288c42290311254041d20c08002660c404841e40b410cb400128924100eb106122e8822c02840494703004a40529000806022204003890200aad410c01c0530c2006d12688b2060e000821d820524904c18d0331002948180100d242808001005123080380c13ada3334244d00382840006b44b800f22476004a812001036a440d1c22024044050244002280088c001188b181020610a820b80406425790836040002901182503000008cda00520121481805109882410e344858aa82000c80009a41040022641200402d500e20205940ac020) else (if i < 197 then 0x805e26f59f5ed544d1143a8c82a88f1a446094001bf75184002103282510049c100a200b61209800500410146ec094c902002624004e0830b5514080185201a4030c64230282a0000acc011003046606e142008a1800a06041c09429248208679004ba1400548040662803a0c4e71b028803aa043048202e1420754a890510000829a04008940340c4a840a321016410220802052084a02158120462ce588d1084aa048e651243c028404a08ca01b28000c4989809208150846464018000110a2460821c020320310790081011c889c00a0010500008409098914622092308892320488d1808d0280646e106c01ba424841848410109028648a110930814248082028419442095ac41c300126080190809b160489090c else 0x7d9d76d1955d5554c10f3acc82a4901a44b098001c195850280f22c4818510433a00601034808c902088001c011205544010220a461c45204930130708006ce0408084153420900e82c300120001c3101494010a0c0cc31300040274c4411188200608a8c064080640098298700034801d60120d09040600ab10e914436059000244952408310c42260a10c03802c98021100224418b00160408b0f2831c011088801441c2a5400a18910b018304a049290ad10e004030e8402abc3040850890100822400c1109018052420102080a0806084016003109014074025290136406a0d901280c64a80403c044004622051018060d004429361048022020592083701a5484b94300932331401801c00a280648f0c7099c001)) else (if i < 200 then (if i < 199 then 0x7b5cc6b1915b9504b50b38cbe2607e1843d084001c3ae4100cac0911190404400c66c2501d030814c241628b0008a8a4d2c1002400084300cb1020042c25930611450820060805004500014001029c51206110002214516458410b80201222050718800223e090018832014422ad0a0383005000343000c80134c020b08b2015048a81aad008041008107b12058001ec0078811826208608c2c31a220520b0a018070e23c804a1c898204048054c02203014c42c1392719004ca24684a919040880114513b2c000c1410802000604a180510d084014a04414187210222e4500006001102811101b81a148020940a800c52a24001c28d8e1420014800003050241548132a8000888822994290208428101041090666c08 else 0x791c0685825813c47901384c52988818842080001c5be11a0a8809650491b143021c024c30864129ac400464d092ca0c00020426503810108ae0504894a4038049000160825202018881c011040870080007a210ec441750180145203870102b80044414888a0c81052430e741620110a4800853008323440048018506262008a082201614422d149814010042008012c104602c4004909524600e69600002201180e40802491260e8103200092820000d21c0a2040108412210d010700024a0c01cab04480016922114520a98f0002002000288c4400701042c41b1c0220234242c819841311040108202561401c4c04a0297a901080d8c801806020658930a880300204c144a5004212244b64100a8000e314a00009) else (if i < 201 then 0x7ddd86e9945c9524c90b3b0ce2b08619c4307c001c7c900b400808a0d2041220c0210a1248082148051611918d3080414a4050900000209810000a5044fc2c109005130000824860a801481940d8290514c205801a3680102e544201500204a04418026734254c10021040830004400d03c82042ea54a380c01b3442588088c00860a08401011208028c6439d0082c0262b4d081818a2042848158121642808d2040099800a8091090438132800820808608428448288813010180901001073b260049d0904a8e0080509140a492200055e30b930341802c2502b81042485046110018018209195346210042014408acb00200516558180026400898900108078ad14ec0ad0121020048828001454050650891250324c else (if i < 202 then 0x809df6e1985e5544d10c3accc2908517440084001c9dc0800208120541a0850c02629c1420010410680b4460140c02350112068122d09136014a2024d380b1420888c5013025502404b101001c0200204a01871a5266282c43101805400088890a02304880b4134d94502000aac298000546052099218050a248091160206040384d10a4a81006007b40982b2182c00780331005c485184346362280280001720571801814080189530221c29024084302092a8220000320082c8086a8702070d15b4a0130609420808c0a01c011281a0e1400c02543014caa068448d018748841229c200a063160a8c931011284428840080008040644800481a38e02642085103000002a41681a80b44546185002120806c42014082 else 0x7f1d96f99e5e1544bd0c394c92b0841883e074001cbfa02019038c51a05ae3130328541548209845408008892034378e20859220020628400210830002880c81028083002664a402600a1204a9a948e09300281000114e9a24ca3024010916030010f9030019108865d00a508650841c4b810190004a8101008a083702940d40113305424532c8678502c40c20580288000c28181b940f0786b04852a409000088649051182380200c00c28a0240005208562b0028e00d40861001c48082009021012601138044ac7000800101652302602db2482e1870080011890a2e4480b930880e0270822041008882340c2c74d1900840249d1181290065200820c028010120388b4b928000c4a0c151190714204003098800044)))) else (if i < 208 then (if i < 205 then (if i < 204 then 0x7d5d06bd8759145484fa390c72988519c4608c001ce1f000882080b20220081820c04e8022c4483b088511460290010826314700b51801e0041240184aca1818406080c05080b250829d6649080255aac0089301143020607242082400a0cc80190101728ec9070000a00082483551890140e8a05400423044060188021e08300c143348f708000a04f38b2800654a7511430c902400218080000402a000a010c1046400410540732000ea84091088187344c00000000814000d100391110422816b086a080582c0810900822180850e48f002030ca0a40094a22022100e83058c0006082a9004241300400082151934a008f0010b24628c0400c81a11218a108288603c1408701783902801660511002685540684030 else 0x7ddd66e1965c54b4c106390c6280861984c0a4001d02f419143002084860982c20130a1d0643f302002cc81081aa0b14048107c011a00002682200c400212480dc1838311220000a411890460418440b0189232a28580004a9432c5401d0e82460880474010d02038281940aa10d13ca60c502502a1004013003452402082103924c02208400038251b164aec960005e82010089c98100121500e5421036081060680e0000a375440105102412020c34b008408102a24800d0202c044470221b7207100c34a850600504c43845c84500000060480101020208c49a800e060220d00880b415028ccc21009402300040c00128021202408941218822408da802180446a0e05a020018352c292340e0042406c121d08b1e4) else (if i < 206 then 0x7bdd06ad895a147485083acc42948019040080001d24da048840020a420b020000351b00862460608c022e0e5402200149110010c2a044535420612200d100580060cc21a910e5201540908e187b050148080c1004814042214191848a10c24ca002a088458404135a26144140080a43118614200013018c180640356642101040a2cccc8a082c400050604080280202012811040e61006082008011118e5906100d0806044028085a1700824d42c38a061000a1904bc10050cc04a3181001410430511a42a0046c20e48258040648a17c80002440a6100501c800200835840b95181002810802300120c2250dd1048160601d859060007022cc890a20174404401841418820062c201081210048a1910a84205220305 else (if i < 207 then 0x7b1c96ad825814749909394c9298831803f07c001d45a10292bd340046c104c08c9043260527103a0b04000c028a80202088d1cf18429423e61034c000a12004e0004882a00082a8841047861460649c483198050838320a200702468429416d0506440805081284108040410100124120006210c81073201419c0262c0020e031136400202214500918003002701100ce201180858100680002080c20832ea1408c09648ae92112a4000c1a1602100021008000b7046ad81a400311010450e000cca03060087203c6886080608b0104023324c409111800032a21d58340b6500211c202400252204900000ba852e408809172012600ad0451e920410000c802820d0400102f825102062208f09108242100003a41281 else 0x79dcc6ad8a58d3f464fd364b62647b1704108c001d66f4b15260400808880151aa1c530280081040001c4800310704602a580004110c8110800fa342c82046100282110059888080830420e0ec40629e1008a090812025040431164909b825020c6882011055e0042051b2a47222249402488266c0208c09003244442002406ebe046088279180a96000011009033543040c00800c822680188351009243024c085829235108800051a80404a8801bc0512314280c9688c81c2080084018510012c0149401242801c848610016083444c840818082410081500825006184102141920401a46862021107000090501231a4010204c002640444800002d840b14100a58081441436440041c943832200481492901964804))) else (if i < 210 then (if i < 209 then 0x855ed715a05dd524cd09390c52888419c47094001d878084055990814280002092000532400040598526166210628842261388854013239c5542406400a8093064a13c08201b16884060805b1610807500c3c8322260048208109d3226001aca388d47a0005918b110204a00c308a490216e150540c81000a2141cd3680040088000036c042782584112a3aa4684b18989c40a52002827426b801124a012408093200e791000c70015424089c180003200804440a50d1006acc75120904302518001003202ac198c000003110001b0900a9802c8350091122410820410114a0425040804d09304042c5820804a28442034b611c00300005011080ca3262460304a0088500a546401900e1466a0c688a0186024008a097 else 0x7d1d36cd8d5a148491083a4c92a48618c3d084001daa705625058a081a4010210424490080c0ab006204c2c114900680890043011860c00814c901382000b4048a220a12883034922e0051a22072402a0c10044d1582a101062ed400104309004a51ac40e09d0128a4188013200706143481012b420004e2c08032150820c300600c7206742100a41100004013024c24300a28c512020040c08008c0061405a0742148b80110accd80424a24008219090000a30400652140128005aad11081009846005548802e134200283101408441804482d0a18d42045110126a0c6104b4dc80128600a009e809050d06280852199b201000c8a1100002024050a34a8a1001660831001a0106e4180000fc0802448929002a26102) else (if i < 211 then 0x7bdca6ad8d5914249105384c02807e14c39064001dcba34a4492413a00116c280040918040429181120e206140108d408b3c240680784100800300c09b10302e23024c02811880400ca54210061d2028180418812c400a31125384122700a911504523408a00f81a8189428c049001280f2620381102020d308c80878010830042a86010000b008201aa008428034050b3c0020443284dfd0214883084a81002200152007044500288252e083088181047e0006408a28475c410004859a024440091c102041408e148400d0c30489109c0160024a02099005b3a06828400c9c4063528196241760060280004802531426040050046005040a0989849a00602a44040ec1402c00800004286440c0914034021648008040 else (if i < 212 then 0x805df6dd955ad484a9093a0ca2a88219c4307c001decb61104174000180408053e3224d40b80821c23c6842493421204006182002520142825b20af085064e8415400224468a01408223820000053951c003402a50ee09119405a21cc1018628450c095753900b032820220034160464540300822a5520a02343650400020160c38484000208e001022270c02198800c311082a02458720300449c1a501012210a0900993086270291808142211008008c002591508030020b8c060506e101114d0c0160a020094aa4128288645a182964280006c232202204112480830802c0006698088800c2015282041843e2092718240862025908c152b80204087200249501880cc809900d05401094020680032019c21868a10 else 0x821e36fd995dd524b50a39cc82b0841ac4709c001e0ef1300440348012326086700f08000041c449a90012223684881210708102ea901a0988b0340205c1000d8a20402855c124101428c922c0c524412a18e110e10a048081a543213214c800a2889e100002200c02c3180122b4511907a41126812202428d5080691b1800920326481900883f2160040841e002010a8d0692420152820948530a051024505400832e100c2518984100200c500b00e402114c811003c3802004ac3008c890740040028098200380109753969960008095800c0a1720c018182400260c08c00801005008858419c330000a38620138230442841d02890b554010e380242915220042810812000444e9100119204011ca82aa884020b5d))))) else (if i < 223 then (if i < 218 then (if i < 215 then (if i < 214 then 0x771b76597356138460f335cba2848519449084001e3164701014010560108610d822406c0828094500160a800d90f12810aa0868c0422a0380c47081048226268990410090208838d000441922441473001116000875878208080420018b980c1040822000414099048020109b002a108a809448122514ca002a48a031040c0004921580414c211000b384626008294a160d460444b2008007230000c45201083128010040cd1c02e001714008150188a808004b000488458640088c600024804000071040084018410a31283c164084010020900401882665a01c32009a10620828205100020046102511000500020102516a146206014352530311280156c8900d00804d86c0910230824108504b0e0344c1a08a040 else 0x7fdda6d18b5c1534c5153c8d32b4881a4480a0001e5110944000840089140a346260008082a40080a929d22d8240608124424611154400424921837608541542012020c049e4c8a02631685161029108028a446e111e21150400d3085802008420940a020021465088810000044e241c88c09220480800191c250140000013a210410e714113a0011240290982011804c0810602010f14046800d100884128642910921264c6804a082401630068360810842222908481b1205660411a08c780700004a20943a342a28810192700534405c018a809260e6801892010060041894282a0000ab803901c9000a050300898a46464102001c0131400f1404980066384840082b010130e0000d3263a728089158a18a350020) else (if i < 216 then 0x801e170da55f15b4e9143bcd02bc8b17c4008c001e72b62921400e00400801b00040862640c9c3828018440484c011021200ca88208b202870005480120304526284d00200065242000200850110a2498242a10b1462053159a83b00c440080a8b1125861460400020042004d081638e038059428382a8462849c4003300000020b68181a63042249202062001e818a9436b24540a204ac0388050aa4c410b000d6484980002b1120000110502750c1060551c1181900026fc28880f10008000418a502a4084488110770612a20c01d985024100d10803c41814640026cb7e875048c172111001314204069a0802202ee02049850000406802406c1010441011118811412080d10012384540c43100182a440434280af else (if i < 217 then 0x7a5c6691825a9494a907380be2808418441084001e94a8562960226da05213a25020d0204910104708a0a0da2a2811800160024a0b0640fc078089113000008140342451044d1310f08c2102100c83a891604000d040c50002ec00401931210080006850200000041094806905100c11b0008634204cb0000a0a0325806500015c1822c8a00700892422440062031c8814845c041871816024f84652a124612a008d1142244102b040c818840048a0a88822a072e4080050802e12822128088a01700000a510941d00009865400e024400a41008c0a0048059cb41c002408c012e1904982120002c19182a20045506830120400284e0403920014804b68881186500403441408304082c0c90320043c420484a3511008 else 0x7fddb6e5955f961505193f8da2d0921c446080001eb5b00c10f08100a50044c0d581002a67200d56804c030042842e081520366008211809030660302858813201ca306892000910e00000934380060e391990c098034040408208000220789102a51140200000001022650a40ca08600071809550020ba04220019a4042906184400092808260a0ec04104501038e810bd0e8990102e8029104320004045008060300260891c02690018cc471012019202a40e0821c95024070464a0eb614243147404820044088c288240444263006030b0500c86c1d0920021106b80092110001cc0c1412500b64221595901b834446047a8b0815030891c512078250681ca60a01900020e40240068e20448466d10710002029280))) else (if i < 220 then (if i < 219 then 0x825e7715a3609604dd123ccd02b88f1ac4a088001ed7b193c421210000f4085a1832c041900800950088110a5942150142044440a186300a345208c4a84402a80981068143084062514198078038a000590850ca40048046082400a8c142800415ca950e00029042c88100904681754084880894982304288850101f51a0003bc831ac2224c14490200602ca11c9584122132840c610c70156205040092120106c04b180a010068809c200f400000eac01c0c02b4180940c013214542090ea01a4046200c104535282508060c4118480244411441000a0004098938051954000a9101b1e24650801650b3000200630108a523116880188c00c38242a05784353930020612381808422a49d63088404618010440a121a0 else 0x799c66958559d47488fb35cb3250781743f074001efa6000c44500114023248201248033010006006610013801aca06102888840006942800c0402204080c11c133208c5444a958410683002428902000eb418c30a000364a4944a102200c04094026828010005b14a3020628204a090a0114180080c00e5b130048c61104c0a028824ca01130a05060d8a0062090224c43112c19a03a810f0400122540c30878bce284000a1070053024402e53048128c110805b088122c1404c900031112304260010a2c0121ec093c011801034880480142000100182009088812a03012408085430080a088018c124c800200048826e8a90048108104e2400401941c01001567520b0204aa840410b039010208865048202044204) else (if i < 221 then 0x7e1d86dd925d5564c10e3b8ce2a88818c44088001f1a506440308a0020b599000e140006180050000211c028024b4185540648e04280a4140a70ac09810a1200b04810088910a8a918d1023044c444428118912384c0034a0682040840a6411090400220124908115202300d12402046041095802384042ac1185082b531684c02c043802024101c08412024821041cad5070468540013100064e281e20011180204c510404c2b0120950b00408932262068028410120c40950100200480bc66514b01104a8580800d2103ce30804920064224508140e902104ed10a00458625680810429d08448481008044071040c10900f61012a0c12a00801540a0280e81241b4700804719240a00201ce448220015a20d8018413 else (if i < 222 then 0x80de4721ac619685051d3ecda2d8921b84e0a0001f3bb49a0520300e80b02406c000d30242322088512141800a104234324918812044048510060034820480132580410284a0004235208840008163016084080482141000c288e0d2220730c0787900c720018684600002a806021c1002a202300c48a84006126000d873530c01646a0005c9a23005cca04b80383000aa2c0c021811104219c701c0006000180d407a0e018a412cc08884014074009299012300882890c82922a0408203902344281dc0192419122820418118190140d048c96a02268421821847860140658080fb04430410264a018060088819024826030200c212b5200102f849508cb30380043700a0a064e6102041c0301088915c02f281606a6 else 0x7d5d66e1975c94f4b90b39cc52848818843094001f5e1a6003184a20202071988a1021014ca1c648002120209d4912580803cc048000261614009503415221030810201b0000224480a5d21c08200c240059c40251200079110bb4000a2080024f8c01e0690482438942403510014e1e548800c1000c2200ce1404128000236e84800122996022d4828810b00520242958d602004c0828c81024022a1102c0cca401881964921104010a204e00042913820501d2ab0c440069218300031140604eca0125148a65501001800108c12d00e0000260410103ac107100c0130356044302a05c8a21094400b0d018a412244881250009040440ac5a8ba80120400901007202000444240ba2024280e1404a419b15001012525)))) else (if i < 228 then (if i < 225 then (if i < 224 then 0x795c96b985585474a907384be27c7c16037068001f7fa138801742f5448800aa408c2196102f9202008c1840298c60807020c210860008a11c101c2d200400000a00101026805bc001184306fc0c800285300089eb4836990400f11008910c7020888f10943004001409010028002601729024011220680288cd1024006900484a221084011040f1160088016050809435068821424b02242c783881c1341024108a038a0b60009001122518112c706dc08001660241850aca086508900882050401208528022c0000a248505a32872262800192d011010a28a118fc22002008144043b36420412800ab00528084a0894a89060c40601803105182280088848b024041c01100900440802148472250420510598020000 else 0x7b1cb6917f58541474f7370bd28c851843d080001fa0a308589410122c23c281508888812680b494006104600a60e4c0101a1028901942c182376ca4084041030200c15402f130008270b618088e2488ac215a1228044801c290353c200a04501104012440410481190b1280080a0880310224c10c10b01f4000c8580380a0640c1410c08aac5120383103048745aa056a4a04803244051080820700446000801424700861c002133a0580440340c0200242a0910116042020080081609c002404890a4080134c00270239054200108c480188062080501a74814408a43880800156e0206302a20b06824c008b2417610641209029820464206403840040009c4419c22021800968001c0a068cb002018011034208c21) else (if i < 226 then 0x791c369d8459d3e470f9370be2748117c3a070001fc1c4502002064a282c00c30242845148004882006c010c8248802128881101a383360081404a82241500806040e600406020058914906062e44a40023e06042051004c9006e880120a280002000c8481590d00642508c891251444294012d6a9114824018112084222001a188d20432244f941f41204000828003700124678851180800100d0c0088106124811c80911251200c100c14a190004148400a88212626598423a00458491008059100100d07800118026008105016702134410000064325100cc8a1321993000901000850d2124004e80a30616282501930c001580656e00621001c805438038080004c0391010320280104f0009a2008888181050830 else (if i < 227 then 0x7d9d36e9985e9594d50e3b4c328c841a842084001fe1ec4100901640080c240029158a18300680440210c414706a2020c8832460a484958a080d00480022d000102444600a0004b3004064411083a03006808149402a61083c12181082508014c11208890500409140618250a88050d80214424001c610531002ac211683508b36041c200340006140514b02b11021460529900e38628004d58158a3600440128368a10000051848e71452c080b288800d06427016986280050205f058242504800060999320010e1892080009140048844280133504c80642e10800e4d0401140090042004000ca0e51265449401818702828085370886200a048001c230708200412219c338610181042010140cc0c439ca0108c043 else 0x831e77299e5dd564d9153bcc629882198440980020033c9218012e40c000600864023620513602169c02a0885850082c640004ca9384124106103a4049224400080840e081414048060bc326440c8828817f2e7048388918e31c14065412508c802502a46800a8922080089bc84230220c004343000b20aaa080db0c2a1200910100088403c200448912805282801600218065c841311058806228c4a5d0a30c6482204008d50525822839411c21008e186c00b13946001c9b022200002c201901d10812448896492d0822429041084a3c300210c4111022442085e0c1210810c000201148031420848908a412260a912408168101e0450a91908100481520882300404600584394804324405858960903a064e188200))) else (if i < 230 then (if i < 229 then 0x7c1cc6c1905c1544b9123bcd12a88f198410740020261a08004c00009904000780f8490871892448a84a404080022e94099132882642404009248021000870122301510468980121905004800391040242263c85002707002009608284302246489400098260ca00a818a9301108808012000c2044a04bc2062a25600488099c8134e01410404892010490091840844008e400118812414c00c0028888428a285948603015226162008ca4014208c58080040400599440ed26100a28a400441905a21d23805218240c040218028800604808821a050704e596115192102818d20898b8040a41110909a04446201c8b51b00148210018f400328048111050a4422e90a9822f30010020a2c0208510c400450102910484b else 0x761b666d7c5513043cee348b025c751644207800204718058508481462429c25090110472a2804519095030a100508622a22ac40a0080224028c0049000021042ac028d084030200197008b80824e01470024223100028e9411102028e44c3c2a41020686508906e8251243c1480090310204994081e04110c1db0400085068441108b3006410010a080dba004800430405090412acc501148314302404082221901a0211200240a400888c25081a56120b080994008508081248109050260203a000000264221c10a080042a0e1140804272584180b100a8320a0112212021201083940908088118058204062061200210001040230069c21029480264c810308c98014421480520605000800ac090c0c25480190432) else (if i < 231 then 0x7b9cc6b9895c1524ad0f3a8cb2b4841903f07c002066d1443323420561c8b08651081c8f42e09350009022020d21522220d213041c24400068492712008085100a442924c0202289da204064b00419021521c40926402002312024169081000302000d007020242085000890264780d124412004500414a94805a032603492024592522224a20906000102816851d0892200003080320c6222b42409540811402129d0920411426011000d8040864140805418110681d00220287408dc0810a08511208086101113214805520b2c046508301cd21d06148004dc08411100022100c289a762240408119301360041440a88ae204839648019a0400a142009501a44e450100816180000c0930b320403243c03830019400 else (if i < 232 then 0x7e1de6dd915d1514b103390c62a4841804308c00208880802c28904813554a8026002c0f1068a002808080028a05a308032600428029093000340084ad43820503ce281219189345441011186502134035c41050865122c00840029d0306301012110074028011485b08318040c9c2200401a4b403420a3005400d9a00a40c1180594001dc85440030e608c61e214860481a151c1422e11258042850c4246040020005c081c291940812040821028008044c99244128344480402c40e93200448825014008028260988800075224598982088c302414c040850c3304480501b9031422114499809c404209028228164448c4c000000c102844331242080680291083410b1244094d0a04a404068934c0490120aa08600 else 0x7bdce6bd935bd4b4990a3b4c829088194440800020aa5502450c02001107104e8000c001a0d082305044210003822000ae2c90106a1924068001905080158a70601200a02064c00080928241600400433886440424601a020d2124287c889119000ab08813001e510c8d0600309001488152490314340440528b580050a2e005500f14020261a802100111008009c0548a40265c01808d01100454224840213284019108001c02e2404e1225121444008108a4a6248234361970a00008481200850174266490c020000080c01001912e20c898c042928304084144931c28238864408801906246040a0226150220591911840a314204020a210a6226c51f80c0040380081258181707020484508000400844949160874))))))) else (if i < 272 then (if i < 252 then (if i < 242 then (if i < 237 then (if i < 235 then (if i < 234 then 0x7f1e16f5995d5524c5133ccd02a08619c400700020cb122022114182b011008488c318000c3100205500288b0020800450481200281d219868120048697010192520c42c0403228a30c458b9418008100281e102c10c1040d40a414e8304a048840012b026e0c8a34b060b0128e000026000528494390aa41801200406492294334020848800b013080c2c124a0001a20803098b024400912882d527304220a05820a410020007138018448010d209843620048838034e03232030260a648412e418b0c018852000e403c26e00250804d08124b05180408e02282044c640141901a3020848210aa00a144e80a09870962062514600831007889cc880d68002204072c202ac102830220801884040b00810a408030cc14 else 0x7c9da6dd955d9594d91a3d0d22bc901983e07c0020ecbc04001820244e010b08b62e244650081180a202a8000e008c81050081000244003200440053610800acd4b98228180646250c02c11c038820eb081c12000089000310b004226d83d04b00004c90000224042100a94248280221a0e10a0101006560e407007a25204600084902190228841400e20220882ca1000028440214829a20a206869c21006f0100628c24d2028410446910c0d023004a49211894212108884280310e00e41450900009624c88b0810405244000180a50a80384652a50101f21845c30500190462ae5080bcc90408e010953482110a208c44073b14788103192c0250044212dc01e100000a0610240380402810503c0322460190c91400) else (if i < 236 then 0x815e370da4611614d5163e4d22cc911ac4508c00210e002e42c61940501c0502002150989c20058208868111281028b400c161040342a90880908331a0c160000a02204220d290021f01c009200208106488810803a3941060684cc900a1020445c38800820122a4845266215142c48281b00004c01010c1cba070481c94821609300678878894360008046a40c0220644c0b000a9880120116a017a0c100820010992040100300302b01e2722a416902428604a0491c004830142a0cc0888016060246102b08b30824181c1200144c0192e1805120084ac00910209450e684011069550804c71c8c01505081855520410112ca0b808b1081024d405d84910748000845b010600c2608001a505428805c4d3380040429 else 0x779c169181589474a10e3a4c52907f1703c080002130740c4300648a0020c41243c200436a9889110095004481500089b0468004d0010281408801e4011b003600100402320430882111402a0f4202314f0285112420144a00d0030322058908200844069052402033240014100a850043004c8011141f4004210a100da4100828a88040161080a80202081424042c8442008a54200100425520670230624290210108c168d218aa0002c190813809032489414820ad17a4111a40e2080040c414803480434800141b810e228408d81a16044300ac1880e5281008418002308b20886894c2470460048986005a021502242611050822224063113c11000640210840140200cc0b01201841e08488100d9004421491180)) else (if i < 239 then (if i < 238 then 0x831e8711a25fd5e4e1123b0c72a8871a049094002150822e0d31c0a08900868404082800500a306060b98309981221c0400109282423ac88090154844302481801ad185108854a1002905022012cd06aa406608402818034700a01410892ad4060700411860342045821ca21100124ad1a00180200a8c98301533b00044c714b820130a0088219d01272e650225a09000306040181603c05801400892422402a81de006e1905c00c0198b0a10004f020493a06070c21e45a1186018060244140000486c980004b0915641910c100190108492348208840803ca00884843120404888c71202408090d0093000a241c4124205040051131140202288a921024225160489a0583836210c38324052122300b814994904404 else 0x7f9d96e1965d1574dd103bccc2988818c4707800217350403400d806064340a02009101901c04126d3000b4600108881f120038649e0000490206e450400938004a82c02983a0303c00411024084402c30d940638510805043c82433604c01c3000b00000ca1540a200610a8250010d2881000006449920000440421580224708608c8521c2701a60c150210ab0286013610698070849d008058000524e8701216064108a48041188714081096c1609453040c20002a8041082d8a930c901204585203f22104809010800c0f4508c00600900c0460e14d81189022e8289988668a410200000a902832a040e202011132840080c021180646010c5389a254029139504c83144048d6ca8504008060821008840628100c0) else (if i < 240 then 0x761b464d7254d31440ec348b3250761583b074002195028a3a326180a08912509b20a81c9b0028803042418949899e004c110209470446022450c066a04440087290422910060800d843184608204c02818811a00922c15910404440e3190814046210014188025024950e1880911062040b9200801164201812009000a8243c48342706e0018408238520206d1052020010cea8a4419d09048000440200b01088001b81049802040d1091c30412004062087800140c3030110300218290a0d0110c640015454882a03002041f0830a21140804802608103e8480408c204024241a501402302cab84000891100c0a0180144004488300d19a406000219320800003000109d50440930c808c20a20246002014400c6202 else (if i < 241 then 0x7c5d66dd8e5bd514b90a3a4c52a483188420800021b5200740882a0013000408a44012980144800930088b242002085a0200964008009a010798400244d2508402030000c5814c8250288816c8593310600d68991424028e2026119024100421a0412e284004010e002021344260354083100180009c8898060522c0628b20201300b18c40830401c014944bb50d150690020289041040808192168213a04028421404244e007148410910028d20d02c145600718a428da1004008529040130042305c00002050e6584a40a0380284112610021a216e8800830d017408a101812c00036420e21020130128a1804140a9162260a4014a04164c200d43910c0248288412918001200c49125320470024c0002814018441b else 0x825e9715a5631614f5193ccd32b0921d04b0880021d5e4780002044402040e823201538c0c00d06081026a580d0202050540494bc0010e20a46814420111458085c1002d0272065002001a9c302c406518408d02800048021000050000c240042c05a201b1500b22028a0d669a58b0100605e00b3281200834990257100500d080482582252a6118808b8002c47040816e864400d88242ca9c05a80403016002030684718839255028a04e48200a41202900086003524a84d018313070a804a6518009600e4810824315300020c4801026300200088306100106388910620804440963008480210cd1c1425680106c3806908413302a504c1ae8284162a04153381442a081d0ca2a991280240482a829408e010858002)))) else (if i < 247 then (if i < 244 then (if i < 243 then 0x805d86cd925cd4c4a50c3b8cb2b08919c4708c0021f87c944004645402b219030830b08b3010000a4552000c2e55a21865934a10174201c490821962204d019028021062dd0412880814c06800586f09208c812240c001202c410200c030220600e0404c8e3188102a0051054320b4c211299c7004c15110a01c328010300139a64040c19488522100201020418a2450e0401849010960c22021081cbc000444510004a84440342a18112103601900c9501e2180541800250013428034020101504410429a4720440429e24200a5530209e800da04240808710188a01260c001988622244821a89001321084640240000920ce2c02915c3a6440010883901a0480e1a0424191108804215818b20620011c50c29444868 else 0x7c1cf6b98f5b14c4a1063b0cc2b0891844408400221ac0092210009801423821810c2245a81014180921112440134056344280285c00448a420230220294341060140349a20444c03808002693528a2004090620028030c143a00816240d0080cc285344404c42919b218080494088880404452088c10a604050a9021c0825a004b803160871004068081416164421020b0ca0062a350908181045080012888080614a10021100246240200c898e00420c10414ad6020420c44803802020089505010707152419224348ac440884215004086062404e8a0020074c208e18252423068998c338801042608400002802c0051518800e72c48120880a1206c8f040103f2500083110030a200428606201730200a2d030c86) else (if i < 245 then 0x7ddce6b1905c5534bd0c3b8cc2a4821883c06c00223ba102045288c048d80288622410d310f02a06407004127e0e320ec98800483205a405145116202040904d19c8212082482809440001a0014b526083016240028000841168208540268a4068b0005204804100404e0b0800130210c38819045220802d084c04678000c092588824060d6502cab00208181f8080a2442044228860944504980048040010c658801a05a0070844d20b4920612a14be00180000084820403435022461200a43a840c0240d02e218334441cd028894200a2d4d80142a044484140105000240899242381a6080d03140201e004ccc4281b8a0650290c492238830280c080b07960008249012c10920403400c003090480788048440b000 else (if i < 246 then 0x7a9cf6b98d5a5484a503390be280841704408c00225d55001c5100911960ca181880a9220260240e81800410822058000185104a0058414625058e1942c10a844000210500a1001504292c0068a3202c085200959a0008402080a23a1344c492420a8c4100a46308120502841c170090026426804b00c20063208905c0228402a0406250d80407022900520186340408adc1b40e120a0880d08a13116c803092c0000204910081053360864cc008540300007d240ba41a5122000dc08400214a80009a041400e61818001820000088b00a1a2952041084d1480826ee50208921257504088100e1a5008210111004014020641100010a1042001b826c03002c004d08609c30221493420c12202a44c0d22338002000531 else 0x801d66d9965dd5d4f1143c8ce2c88c1bc470b000227e28001f9020801141100d290124642300049455000451800e33560478825141971240080c821082222600c401058e3182954a00000003406024ca8918204a0cd141380200c4048c0145011300608642c500000240081192030104650880540166009d80c2e2294120008a18218d4000802b400d2017206491d3090a200099f4804004420808a00150a964a005c602992c4662409141a910508881821a002a00a47006820102616218a30818882200881009e2284220681a012600714088b5828483142414060a212004049028410a8204486100d15c1033c8290000ea80328aa911508508158a006e08490000000048c015812220e06408523275444c5b8a60382))) else (if i < 249 then (if i < 248 then 0x789c06817f57d3c47905384c2298851883e0800022a00041200dda0be108200000119188801260890d0813107640512198013301200c065208220008d19610083c0204494108280220a454c00191901108e42e0008a500004483c008082102a1709a21825708086c802429200628254860a34022c0814a0308404801019049081028a03f820201004a5101110300054010010192301080250458250013a044f85b04160106810490a412126aa050080d0204020d300021090220114499600200009d1401180141c470448003a1010a4d0b0100a20040b5c001449a2044401248c6aa3004211302948021082c224204142128e1984a2e00004084350056345302204c90290042020c0140200300aa083419432e2102580 else 0x7e1de6cd955c9554ad0d3a0c12807f1743f0840022c02145084084022e40a3c00811102a4541580020208420d443228002a0811280408103424cc11a018812c694b94a30113646012400282a05ac401081112200400d98080c8123e0000309163116208970182300006078a910240211088090008324524a14848b0620558880a258781430aa6084009900202a6905823811504001c2001c9100a0854a0248a90720901d11d08744041c00c908a43388950809b285402044c7500039062c4008c28804442014928122800208609840012d12c405358a08a440608820d845102048e041808ca8208405060004080400415d01a4ba74008ca0002284058014391100892002186052010655083458014a086280144a11402) else (if i < 250 then 0x7f5de70da1601594d5153bccb2b48b198470980022e1c10221205016000cb0024628240050080282585801ac3013ac004000120600049808490098220a2148182400214c0100422f22144a204090258401a20441424129002c8138900d122000810fc0a02c14005d11d089806120a4e9914208056401104b0a0d1020c8681122820286780300b4324406400040868014cc18ba1840060108080841c19063ca1004c1c827164460888a1020110af84992000515082c4c90848026003049007b040280807043160b1080648548111e3226a00a500400022801088260a034843c8f18248140e88882021180510810128069a16222201001e610144011040a4c2824421c1c82819800041d089846944504d8ab43c28024200 else (if i < 251 then 0x7e5d76b58b5a1494a50a3a8c42888c198480880023033200c891ed2030c204530079ac224a4401010a192500c9008232b4044c14450211a02724501810c0b643248138c80e8e10206168002305322410060a15b3204285034040885408a0c348181007c204d28024281342090153382006a0108812280840c0408a58680211a491070009800460bc1091080032009900c09e000104389411f098030c4c00c00020404a850ac10604266480450333a3068a298081408845801584c2020624005409d08910510c2180ca00060086000502402021001101180e8346825c2a88f02040008c3808e1012080802901a508406a04850a8134100805d28248350242444640319d1044412201a1a71080089109d6244400480280d else 0x7c1cc6ad8b5c1524bd0c3a4cf2ac871944608400232540c18540c860148a90122300258840012a0580309088239507080882584c08234e604103a8800040a131883410408c2064101a2600e2312810c400014224c819048100824049010808762485000905001304503a1a8500424881005008040484a1025062345100a420899000570858215381054020149848cc0d004c6180820b8c21840048c11aab4442248108849400c00802c360060004548502008900a08484c304a06720441803681a2208202c023c241000c18c88383944881840104321724e918d1110050002186310430300a81c00d380020762000600571024c0012282c003460448a302519a40e02061098430400c1012918ba002e2240482409204e))))) else (if i < 262 then (if i < 257 then (if i < 254 then (if i < 253 then 0x7e5d16d18f5c14f4a903378c227c7f1883c07c00234640c00846025188400415e38002202000418a01c2943228c81b00800030acdc525108b14420700240490200829101c8003013202d5a405a89208424078a40a23000dc901081110204900890230f00c884084304b102068da4187009008200984086b40188b002034306522060111195121420d090c8c50e40280d1292458605a8018850ad04228225c2002384624c6414084008254431840240182004a801101989274cc80480e00067029d2048048101081c88035204202a041848a112040e900041a12004040137512612040008480382b174c00805d202090442010503702e6088002682b2841100a0301010016642219291b4011500510a001428100409064 else 0x7d9d26dd9f5f1584dd173b4d32a4871a0470940023678092328d0020092000a88a54228501988110354a8108d0a508002e1030029e114062200109001c226040c80100931508003000421041c0408080b001230431001aa6320602092cc04e034480241002052444a03c01502a0b460c103dc0460000c0100c80c894344a24004113a12048344800610a33a080190b108040084c2c4a0212024270149a1d336408c50148c5883228000310200304c041044a063052040c94889108444a5c3459232216024981880692014ee0108008880248c07401b4103440c0928358813408280000a50a420620004b940d414000911224a4026600c402509101e2289000850c07ca012041c00820aac5148290163742204150342a0) else (if i < 255 then 0x7b9cc6b98e5c14e4c10d384c427c7e1743d080002388f001406c2009800c0020200c1203102306805f101a26020081921014810700289000492030cc0080010122630a196412140030c2281082cd08002430ca8087201002c810086c8b0108340a400218030850a30800a4026a41d10045101408a806d35820012a400400b81100a600748810254060b481098002400e902a484a352084940380119067ec2c7a81310523c011200080852280500d0ad6014022208809852b222cd59100068a146828840001b002400cc092450c50a011840221280604b18049b108030260a04048b001603950801c0b00a0c18118001260a644820848a220a0f01408568712040000108806240c208d83801c058a08428240850400e00 else (if i < 256 then 0x7c9d06d1965d5554c9133c0cb29c8b19c450900023a9580c4306a8648680c0001110424091fa0030916500dd251901040226280489008211000001c86122306824788006001202a48a4840051122494400b10004048888839426340a1000100d8000e8486110c922000020a0801f041142009a012e9235008d1410a108702ec8404228382044410810200661408406590ea2010229900818804248304240d285062ea4a088202d600099c4809019244c3152c044234000385400811824a20d40ca441e5320208b180414020e44008218044020414a10419a512098a4105081508a00b2c0028525422412596883220c8000c0242031405007c08499010c58001285134402102b01419401841069c05c2442a0442052168 else 0x74db46557355539458f7368bb27c7b1784206c0023caa3340308450149a22b4060312048a823704080a102888100e45031025418030ca16018600234249c6040409010a0184c01350b10202826d388094500200053090602000023102920122089641b14a04102088200d00a104c2910020c292300c005000214008ac060134311044c10b819b00e050048e18a44120600900a01a3081108001a5021120240608a08a0924202a09410040111824428c1a01006285067000208108225051a10160040c84c1840210020d41e501409440684ab00821d0700002889c01014880c4940910c02a0049042040b4128208b00c600104228301029920580c16ac1d3a5000001138009ac10006c04032b300540e00842220401800))) else (if i < 259 then (if i < 258 then 0x7b9c9685865693d470f7370b32487715c340680023ea522c804900212120104a900290010014034a6826006844ec01e09830206002c04204466474a112cc2740420004caa41e04003013c0002102824d828000281486011880608912a8e45250a30d43ca102dc80190002615060028141108a4c040382054200c1ed0808c042820021a438030609130125409000401e8083d3a20a0355051520a0000a180188e1002448420820819200405801b34027142b85b192981262e808d080104124491250900060460a0408858a0314028d040000742004008c2b02e0080894840098a3100944202841904a4e04509380c302601c04000395408400b40000a700480208094941208240a4000881002844808310115802054021 else 0x7edd46d5925bd504c9123ccd32b48d1b44509400240ac1418a02280414016017016008080a9a841228d9c40044044000b88349bd38250020930104907202085e824a0200000d9c08180103a610f04a10040286911151120141c2512c40b822048e1808811a28040e00181060b903004510408824562084a20301922064a8130008052408009248c882240880e4510614444220240024a8232c0c200000217024580011702a418ca0a318010a000051204013820300d56a00590050c60ca84a66052220188252c400018c4068038019060084c883260e11c410018301000402a11402970940687c6782a2004480501d1a2d11124061a110500000e68009908c0845aa4451008a18562400810088126388792c018585310) else (if i < 260 then 0x7c5cc6b98c5a14949d09390c6284801883706c00242c646648f1100a06048a8921528934508490ef002f2030020970400c1b6120808911013200261d120860803720140850100e21461400d0200613049014c2a2a0110a04a1030081410a60c2030418676868814139020000219000821542c4014688d0011008000702133865e0d01418a4a1102001aa090899730404410821034004442342a018250ac08c1080b4428425289203830080a0280b51051182084282500e06265098c90822140c206090ad04102899128083034000991600090534221421003632210c601c01028000c86411030c8c2544b4001841380386ac431274941202c10a9902082420146200100640828094c02208000c400448202614248050c else (if i < 261 then 0x7cdd26d18e5b9514b5113b4cf2b4901a44809400244e08c090050340841841080001c23482893812412008e208c03444004cb551c02002244900414602420e2104500e0201c0445983032905244c2880288017441583011400128021244be588220c6803400088400a6104024000240aa0105231844340c0bc183298172055108048221248802042a220020e99040080050024110e128e01040218a0010d8750c24cd24832010580a4c00a048a2000186c03081004445150c9803a20c8101080088641e0818641240056024491111385004009208042207200e1430a1521042c642242da122144c81200ab0922460808085621148400c512b485202260264180a852200058508324440e906a53438204080980c22a090 else 0x7fde0705a25e95d5011c3d0cd2a48b1ac4909400246f290484812518243205a010804808840704214450909120801828d080821128405c9023921620b881c00c154000000000b089250050d281000912446880494a0011406143008c14350af100d11f20610c49328008280480050288302025200c7200168a10e000a4880810044a8046400524640a294c811000440804e819448d06a629415282007044199c80821a03c8d84180478110e21817c2018925e011c0980d083026410a801881332488d0020287420044160000223340940c08019c11e8052898232402406c0840451004481025488388500a2c2880b500040269020a02b32126044801121826c048440863b854049150404e3c64a04c42115014320a100)))) else (if i < 267 then (if i < 264 then (if i < 263 then 0x7edd76d59b5d5594ed173d4d22b8881904107400249101360352070208048908040421c008c010a1021100b05001cc09416ed541810304152000934880346680d44441040520a0c8040a30180004e401c020104060a04a4800b55180c198920530422208861a210d02008c0c0181032004480c002aa120860061d0c020028030c40025a25220804a0be0ba1404682813900321400819082034400ed0c05345101028054a0924021080c54412282c230004c7124023542451091218293402d8060a89013402902e0049130080883080e52033848179431208660c20644a220440287c33820c03060094104022021168a8bb00730116802c46428690114008800a390820c2c43518110000c800430a309404a220051088b else 0x7b1ca6a58a599514b9113c0cb2b48c1a0450840024b295a01304549200a90223220119015d0104c020204a090052aa0c57410a8264002025011d2001c450a280020c01c4c04a52401002020d19080500410298284afc06218815a901320123402042d0353200428004880020042814c4c00220100200281365104048400381990b0000c93c03250174040000909015100af940809100014211a301983000a4408289042430047097106191406e58400004ac1004451d41401a4380800801720010c8081812d48c20602800c1238b40020500488f014700a84c12eb0b0588a968401000600c40401108b620a208e0822e084284151413061003c0a8e01230112066350298e000160215940050a000480528c1a810604a6) else (if i < 265 then 0x7f5e16f99b5d14949d0a3a8cd2b08b19c4608c0024d38408510193064662816081081931886d4208500200485064d028b00028a100890c385462008011450210ca04164281b40082492108182c04e0a018c81227010a38a490ca280046345042471342029c6209aa045060ddb9009c8a2204082c02f60540c460a453841c012214071020240448104908049040004d3c1000a52442300402118942a0298110812c240840a058180000080932408b81204480a408782246c4003a4134060480211848c0095102101ac0989c0200f10b4880202200188198162610404542c02a2420c0749099808150204430081c2805c2218912400134a0444450c80a046419a708031b4184010002c0170604116c091680620e0823490 else (if i < 266 then 0x791bb66d8159d40468fa370bc27c801743e0780024f5c0b80e2426010141210d7008400d0a0a1e01a0a51481958a460c60a20861016580102a016081020c90464846142202a8654020800124001018a222010890a048688300004104520c0802044034035801146ce18110120544c210c5188728054a0471431e092188295090001076c40948025030252081c84021841022d092809101000a3418022612108c20648043010382242c00433406800d30490100260ca40002780200004041c24ea0300e29008240000488c0290913064064c0e08802384004e0af01241a10c2c0c3900100552400950a02a4428a040501188206a0084050bc807040280508680224e420050280330280102210e40024264c4c00c88020c else 0x781be67981591464a10138cc127882194460900025162500e54200250063e001945a4634100a08a0d1119442040420c1600030822989c2282440c0186b001310150c0000414d390560c000818c112144882202040834084092019200600a800a8b00065640804e51a0040164812188060042c0401602001124206d4510500804a2180088022340c61040c0cf0004caa01451878224067885007020008000aa8948384604cc1000848230a8408b898904020c501388089c108828e21a63260280006000372c300000041900080620a0980a851a4482d003028c011448900110422b04005040905003428011084312034524284c106008502088da188081310a10189169081660006c822b0002e2881250152570c804804))) else (if i < 269 then (if i < 268 then 0x7a9c56917e5914848d01380c02787b1804407c0025366e91caa440800152c940846180a80513110c528a0c1b02050007005059d0842e4000a0a301608100a0c8acc0ab9004c80126d101294060a985011206104e10a6880b0500640178101e00014014010000a24002102b0a82204008501d1901022020606800a4a76000b1c850620a106c24145a1010560aa1000ba9980508144280000832200038c12a0a10822921d8081520a0c96242990046044478808409200209d1006285100420d20001186380544d08852a230044921942280108112a80748402420040994000002278a10a200b44080c2080e0121040a88212109320a001010318ab008215d019988810e004c102500026a8008d029781300c600802100a6 else 0x7d5d86d5905954949906394c22a48717c3e08000255771220048380a47300382a023c804160002312a8002002040814d807424044004538a8821240891c10082060242d06390200d700ac48d88243202221c1601711004800c6c10e2a923c0582510412524ee1124180c06224880c81804022048600302468805069cc8882203204494310020953384a00200501200a8a0951908a20042e583c0600621a8200080208012a20c9a80440440006c1610508330282d3c482603224080240048192400c026000111030a18d40188876022006100249c408058691a0600400c04f4121887242c70d9004914008021504a1130110260a4c295204184018082820022020c395a28154104f1440a683310000426024e804048008) else (if i < 270 then 0x7b9ce6cd8c5a94d4a906398c42788118842080002578c0040040122000993f8104a4540a848459c8304040288501820252488090198420200e88601a203c0484014081000342041d11008e87446214228822184284d0324844161080245583118d1608105800860a008024800120851060a40c939009020010c2c14a85200ed4b000400f318018241805001460c00b83929820642924902ca15122041208c8a8028089e052000152261400489008622a440e10a10045c00dd00a1503010a040a9b348946a0488012a20050006ca802c7002100284180c093100218321105014022304811650602200028801820010844d042361d4286a800802938050cc0900a289a134091a208000240a0280ac3962450ca042141410 else (if i < 271 then 0x79dc569d8556d3a464f9368c1284791744106c002599a5190000590808002e0008c035090300302600b20930023160d01000ec8040ae10095036b0014240100832a000e6002608b022620e0005591925060030c088c005040c217a03c7882202c54380360f202010604a0c16642061564011072082900a113838200411111a0524424009a20a0e101640e058801c9103005552000880000a411498a0160002404e4054013140a0099248020540404609060b40040800024c9b1420112e120208004480094880394422248303c68270c0882b1056241300042409050400820ce0426a22004064109091384488c04550008900200c0240418b21c42470005ab0028085380a1a0450204029406414028098200009003302b else 0x7cdd06bd8a59d4548500390c3288831703f07c0025b9d600b05826202000d88610d41b2120352c105f8022c8152a11620002c2811000cc80110c086143508841c218010080b6402c34820be1a8052000dc82310400686150022a8142045d0543098114221009c38234430cc100da10810080c90211181805068d419808091486082340f0a80428080810b200020224124b01a7614014d0090e2466e0206600008015220002108818034041c203c2860204112488ea0200447000508c1521002c2b0288180468900400148413c000d1c220361024318a090089604c209a429101270cc504882b26062a102e8809070282041000400041a000b080e1225222000801cd0454466102020110212c10490016a02420a8c0915)))))) else (if i < 291 then (if i < 281 then (if i < 276 then (if i < 274 then (if i < 273 then 0x78dc2679805994549503384bf268811903f07c0025db5a43020280040218782100004440d214010442156019a204600024348212254308310a5041050546480b41d4020404295600412a1060111280880000201d291931140124100840891402040198d10030054421020350a054404082009281354c100018008824042124982601660229e54835080446541050120344840830190d183204c0a1c1141812a810410b0512102890828901a40402840e18240c118234680906810380683689408045244d520a11a314c87910401a0020040002004080048c71104203024044858500022910400041c32018122cb189124218306c081280288d10204041018614340428c542013005c8600080e414402850a0c01b0042c else 0x7d9d46e5915d5514ad0839cc829c83194430880025fb34009049806e2a1520705c09940251020871d20c0c066401d28080840408018d000130000a00b29a09842048680011012c3242750c41050062808968c82a3811408012904d380544e0a10889004000400380e2856200544413301500061098d02c80402024051ba6aa410a90c15009b404488c0a10449005ac101208230e5480a490038104008029ab40d5001422445050041940a0813200729160221190800c11232450450a110a20881cb2010806420460104161a4304090e51a33a41202008c42401011844091100b0640449884011810220c2841408306042aa42602c48944020ca6185830648201430302900204c03401548513209895110119106085400) else (if i < 275 then 0x7d1d26c98f5b1534b90b3a0cf29c841884108400261cd01a8c29044608ce4038802004010902c73044826107805c01104009280826025280141852131d20404cc00a0c213002059e0028880240151418290503a0c4860081b8428a40421910034246a1204143243084480048109000084528808409402ae02e00c581130018220b00b8240809b153001e506094a8128c282240b4400108240366240e09420605a220401268a803c021c00098000060049040380801842860902c2611849c0c93512126081c0980038413000442804891710c15e852610b2344080108080a040ca55150858e0028190c481010412805a40213a06322202710428402424018010c225086406d40400331a60c24815021402880148150a50 else 0x7a9d16c5915a9494790538cbc2807b16c3906400263e161466b890104584040209800b4038104a112040a020400088050230141640108088308811403125400988214a909888080826801c1a0abc20308004a0489401018e5834c09194420461115a42084060a403800201120820d801773810c02021d8812220ca90a153d836114a318d803021100000098002a30082380610a40024a2806148348d4408001009929261e020409330200744b000d1678a01a03c4401312145a041c0c80081400008c3003208244c61a1021c3130084083421984242a444280861203ac041b1002842004c01a40628e45801c820861022208600700a89426041417408910258400101158141282000c00052c20040820c25221020401a)) else (if i < 278 then (if i < 277 then 0x7adc868d7a57d4548901380c22847b1744107c00265ed1d20b38000000ac800170882004449781b82256620001420db0250a0010095821444a2506082491674811041b20a002a808815294115406d86810c22c35003d421084022400882a004520122605024094820128984142600002281012108028432c40c118060a20a681440a200002e2e898082919104015b5d0308c00241020001610044029810818a70480306c01c4a10008e110008ca5042090d9412888008410ea0a51081288b0810810864448840c82460a20c02468920d9153000434123008020408448089a06402109802f1047000008d40613420689c280245100400885008190400840c4180d22d028c758041829c01406803031d030028008448221 else 0x7b5d06c1915c14c4b1093b4cc2b4871a04308000267f812040cc300212509004404d0001920a020a2014082a04320084b9c0108110082c8019b08200080008538406046c8110d3041c002080e58230104660c020411114200a1c06c13006502a20255a0008038800e19204053002715200dc1902c6014508a0050584581101002e248c100042e21022c0a871808d23220440181065940400150a900e040208295001800c032030c4c01380600a8c8443001661c02008580806008040111090b04004615919368642821001032819372081961a118640c8c03581300620086114c0808010c23408c86501038840d01b101544a80c7000aa86344010a1800601124061eb02058110042872901a2b4120018200810432464) else (if i < 279 then 0x7e9d46cd925c94c4b5133c0cf2c08c1b8430800026a01c1128c011a156c200a840a104400c50d31013881024b4a811203227488823d006142548a024c20c88202821b000061300600ca80a5400170400a70105810384604c9200100162d0829180223042a1890242a414280d0a48422805c22d3640230230002580111c006084184390c02304a42460800512012c411001808b1000090940c4a802a085310280821160d4200a39340140409a51282020040006023ea455024848801411212e0124004301268050994052214288a04c02d4a00408903d800282248e308c00c10012801d8381002433081c5d00d3002048f0a7cb151006401146484030402284af9b0c10110081988205017088240409002d30a44118814 else (if i < 280 then 0x7b1d16b98e5b14e4ad0e3a8cf2b8861783d06c0026c1f880940604003300421250000898c00182252c00824001143040191088011410804c4818400c032061705930a162408c01002c2d000650438a011a1128802700453900e685a81100110620882000c6824300109c12c6004064300c0114b2020020c8900a204242091e91440110202972c8c8a8020220050183060480e480880812164aa10c80a120218c0512904a1804c01402910420000089c00a80170500d9000062012206904a18b823240801c49146ac21040c30c0038105004c0a9ba3b03268001103db0a22289800882e1c060e70a50044361082a4024199380406941001003002e0c113ca502052004c02189518212008b612280060444081008084460 else 0x805d76d5945d5524ad0f3accd2a087198470900026e25640a8080004bc044cc12383d2036040010709b61030245010cab429620824b85a300071240008010d3a0648141248ca222300011110192105aa483e0a1011044805419098aa00c0400512600c4004b0414226a20002c92442899000a830ec0031b6064409200382a650a850ca10c00c610420c841209c0260000c08001a644211088245220148e0a6428a0c64420c2280290c002c4000d04910420a11285063050422404a00c29b4000042a1186337346808a004a811108480148e1070286241390011a500a81848a850251408508082120510000c4092e2404047905909081062a149c5054082308488010f02820a0190a52550043829558010104660044434)))) else (if i < 286 then (if i < 283 then (if i < 282 then 0x7bdce6c9945c94e4bd0b3b0cb2c48e1b44b088002704914071164022c034d0043400840101c040094440099102e52b20488028400c813100080010029b2440085690b62221000510810c0430005004034486420640ca438821710091c4008418210c194642401340224470c09181054268c0c03322120a0415800121004668851a2c032002401502c881048a50bd0022831700042188a8a4468c816a420300038410440084082528040d48e20c008a25134020004160643480c1140124089001400b0204850002c40a1482604482a43c0048e440101910036085b0005a0e60029058094800318c60860200864306501bc131010004c410828800528808d5505e8543880870db230410a2258083208150083400d12a053 else 0x7bdc66897f59544478ff38cbd2647816c3d0840027257010a0e1890000822080d0121814866722811518ebb64440b0428842815648014440a02c61a400819b110c50061c21502a245202102540019e2160010dc2883022a0007001803210804c488018023220007400070921400c8091108515262184822c90608298aa40111411ca8402917800460030204080a2144604280155067300100a1a032400281810c240010402758200c0182300c06089d0296004b0d31bc08a31a81864802828246aa5c482080402802443424a2443808c8208803830a400441202823220183c4883122008182002840015cc80588117a300200441008012128008b041a6980128698000020200444009413c01044c2017124584240a00c) else (if i < 284 then 0x7adcc69d895bd494ad02394bd2707a1743e07c0027466022c0112c0500d0048085a0014614e0010422352050200106115604901018078a4262904d41910212202016412eb200881c038840a40022000241422072444541009801008a85140120022002814092c91305c24851101009468a0da88080970084443ac004822008b500125000218a2c200b2081032e015bc027b8120485c110070000208094888119002a1015c09920508a888943ee12438010a1089924116640548054904660600a803101012211c100f68135041808192286010a5840108414440424814240222688042840708040000180c04d1c24223ce4028006100439800042365400a04052023524a09120018f000200252310089c0040c41a8900a else (if i < 285 then 0x7a1c16958858d4448d01380bd2607b1744008c002766fb8142006c920304005006446218000e62267030805f01320049c042dc8a102445304204212460088190023040a0102a0892150224218048148112a0440812040a2362308512a2a041240d958810a4000208540962007288004099020a1624081d48f4001200298b00690801204544500f0826a4003200401f4040044001923a60088c6e01120a4022a0a3510081200e44400328181724a5008b283040486d00100f8042020c9318c22620c410009a66334044110192980430486048405120040201c00940216142c042000c022208c1b80882005262200480800e0048600e0b6422330085220219040000014a084a087060780402c808028a780012272c064a4 else 0x7b9cd6c1935d54d4a9073a0c92a88b1984608800278784088541311023000841010d2d122270420804b241c028410a1d305082011880300070c048c258122404805101038012220cc94240e60100400108c1098244020438111132644211384030881500040002101c02acc803c0a104422a85c992e01801a0881a8a1c044422c01648891501202104522004346224b9501c11618008c6c06e880000481501041902847c0100109c5626c028813800048004680001942000a804122ca63346008483401011880c1a0141231068644800110102e8009100120500ace014c21e022588512948380424c62441930191034008001904043420cc88002c0a04849411180308510ecc35083905650010448360b0000e01d0106))) else (if i < 288 then (if i < 287 then 0x76dbc6597356938450ef344b72747b18c410940027a872812030289d07d280080680713410900c61c008484208a13504815100d00200422c945228a8012c911e88038023e0800c8100115182243080138d134848c1088000020ad001034a223104510002210010a4607801871006c848009115110120940002fc122228804c01b10c0208a0d5c8342b3204741a9900a0028210854212155100012c009804024c44025851260204841002080c148c102002c20800a0415000c820226c3c949001100000400009388420043904121680214200a5018532702a2108c20020500c2004010a140440890083000852ac059010c2883024950c815831608209044006a50000200c1003284102589208118946a08842ca861a022 else 0x801e1701935a94d4b90f3c0c72807c1804407c0027c85060a800010821050425500090020600a908004f053008402200100e05a6280450110063808c0000c4a0578010a18132b350a44d7948a20a5140202b8319892344d006c0470e3066a1c2414a0304488160480004640c24118238002008cc24d102100700a88f083103240ca0104200214582552100b200630204000060b5740005cc4a318c40c014000280200420304b080c0074422962d21e1514e0488e88480c2282056241108f408a348812a83c500881ac989a242020602403022204c0c590005008030045800886a8400c803a09c300614430180208840604804c02212a05002895d02086002084f208a830112e608540610104c49004889500060411259) else (if i < 289 then 0x761b9669825813c470fc360b526c81188480940027e9d41872044020c08818101605046544c20c82030481e450302010400842801724130600004b800156480d0002b8110340c1a100502100604502020c280000c0c101f91804c40412020a8911a0643210040540a24c5a0910292462108118881803821c229008024020892640ea30014420348191812042688c50c0250406a00002c71200049178111c0022a8182f810021546615134110062528686008250040684412102408120060dc000006228200590048824100c1800070b4048041078008080048202088c01140089144da44a130880402d041a004088c0009821015401100c0a08a04a0e00a41260130a64060589021414a01c99183121202a5255a06800 else (if i < 290 then 0x7adc56a9875854148cfe37cbf2687c1684107c0028095404020820c0c88804e44c028830a300844089038419232889c053848402e4805343009940080046180a000028908811470012c2a1429ba480508008375008800280d08588043067c8486a4241323020100590083b60a0206c01a60332000901000e29100410b00206810204a0a050899e0004644443c01421441047833c1114400900ca843120c80c4209b02020065080020a04104e018682728d05a2c1008001a04568b49e0881214406100881520c43085928021194520620c008200460022416580490408e190182031102404902d047850008002408402054800000cb4509204a88a2107634000ea030000d88402820a880320a4560c01000d0324000b42 else 0x7e1d66c5925c1534cd103ccd32c8921c04f0b4002829e088822800432c700241e88e04c4413100001a240250a3021a8b2048042a8253224328800501a8b800204160c17c9a5204255c0140802184b88002a0182248900858230a25489c580041840080884098a0813042042500510246886081004c2500001008506e9a10a031614081aa60008853111ca25142198a000a0042082522411008120000f00a10a201424486802d1250c4890c180012424004820023ac618a501050688106848488cb0004748c000b4831850500091a4202a824280003009d8c00e001d20980810004254550c1070000440cdb040235248056c20004124c2ca79260811000840c084c90122429a0027a23740090b8085a2b0342b1409814b))))) else (if i < 301 then (if i < 296 then (if i < 293 then (if i < 292 then 0x79dce6a5845994649906398c72948a1a84608c00284b920b000814001a850d110011c3090310440420080a0f10404009181032302000288289c8080462381c00d830600ad1821800b320c024500040b3230a0974180f26018410c10b4210022850e2410004700820d29101852068800c01002402e09c211a01111062000280202460ea40051b9001308400a843681d300000009a69a8118095120219030064001c11190643220c3808c026120484c001550a0040040cc1801210022011d1699231089c48012881000808688aa010400a301411428014205824198130208480034aa1002106886002122123808c5118380360c2c0210a721d4500c10551710901a81842012085044e21914b42004320142390049203820 else 0x7bdd46d18e5a1464a50d3a4c729c7d18c4308000286be0801180081800c881ce90700140240489820400040c482100050052cc4400189014652e4040820e8002421068403720014a0886d8d38014203862086a801408c09043e401140ca023021c11044e9941c01d8001a2308800402a10c605ca822a816004210308048462c4240a08388104029040182200038014085031324460014c93088116020c4483c92820c820885040085200c98208c03825682512c0128303004832894985040295b04000a44400842c48c610502a5099983c144326840e084220416410018b051205a24010000001020018a0109aa944c40c0c00e1201140b1241a0c820428307013851004226181008c3a1006c1c0c2e40f01289000000) else (if i < 294 then 0x7c9d66c5895994548501380b9268791683b07400288c9205b82288550448e10e02224d184190180544400e50012025080865021801408814d1017190500654a9802e90130c000f01440b33c0c84241211e00682082998b1a2002210190243615006508481718014809224940044642b880101912468400cc0251a100c6101ed10201602c214a0051b421401c0000222421845023025389008020c84209153544048a12840e21080168437c120228444442c3a044aa41245229240080f53101001002048844c06a9021220c0910402b0280180410de0a120081000038982424f10a4a20101304340d00908d0162104191060c40220008d80ca25600684043001d110800028ac0060262641042000c014258e00a2000052 else (if i < 295 then 0x7cdd46ad88599474a90c3bcd129482194480900028ae2340406283849411401401180880048c00420202100300a500c262a15622288111ba8716046024880403724a890240d516008a4901000222624211c9112698426004a8021c1320843d901220190082a89018182233400103c820022364b00240240200ca040c12420175063034088008068840088080361104000510609321c840218200886666284280d1002420800903002c2180914c10908801400c9a0804171606a05418e080730e1c81424ca2146240a609423d410031520a0022228214a49052024180408810510b04800901914408064018330047902004580148a0240484789600c18001c86084423806052a21054b822c50a485a20a40801680204e0 else 0x825e770d9f5e9584d5113b8d02b0891a0460880028cf2d024600448210ba1021a4264080188240110700412848a00b228c94c10908311460844759a012242c000c09242410ea0162511c100680208418c0031406a9b502e031550ac000d0890424605160924180030091c80187ae1102401841040b44a4801959039a0046cc71c0100014444042cb268a202c0c1200429440002828437a08004e6105802300520605284a623302c2010c9a00880008114b1007212024101d00a90027025d22cb80064084a09010f004700c006550802e1024849040cc92240001a8c0000710a068a80ad90410e210d4401124102811a888390803c85042123c3c21040005411c212500a50609a983308204c0486810018859300141944))) else (if i < 298 then (if i < 297 then 0x799c56a1885ad49489063a0c92b4871a4420900028f1c901480925800100020cf03401022065029085c028320580804443802122c44844000413022605008ac0210584304302201861069404c8209066000014438184540819cc00110114e008a208d00d4000048301608240084405d11a0922401868ca80b9000041329315b90100e080196b2010e044b200048d228861020050080224645100980940480508020606642c0802004931048020185a8900148214c042602132621000804104020cb08018248511228d14121880216888c088ae8c408259104804012420014a119502112880c2829c24400e0050d16e901300314803193044008c32480211664601900110a1044888141a4006034c81e94a900805441c0 else 0x765bd6657456137448f0350b42487b17c42090002911f405108022026240080a208071ee050090062203420cc49150105004602008022b40a4110918312400c8b004085e13240cb0045282a2460e140000e03507a48800404a0d1220859052250003800034010c07260a001409018061c230c2c0142201c040aa9a813010060981801a0f26a04d19180839500819280000bd0402c830000100056c8140088220174010804b222003004ce04124080024acb001a127404c040001eb92022400d4481380148a81100390000100400302112032821410830108014028224800a121200916018d1024c014c4102c014082400a4930a02400141410148670483025d009026008044002041c402431229a6280410a886280cd0) else (if i < 299 then 0x7bdcc6b1905c94c4bd0e3acc82a8881a4410880029317001412281140121186222484302c00a10a484841891890204887c481c1001483048904a84000e0055835402552008504844a92460142612010000008819021a012600584158120100608023c0581061085523191a3143848409c0122a5000c40901c10032c0a01208811954028104002b06016a00089111845000843400368942ea249059212a0288409180880644401986027c811020e0030108a3028055a2001308210208e1003622642c2092000414226e04a148109902006144000d2a10c0a54c121284020200040890a060e821520bd182148e10141a240d5600282bc0149000040541c2420a0000446c11989c2004883080008b00a84cd340c31641601 else (if i < 300 then 0x7c9d56ed9a5e5544b50d3a4c829c891803c06c0029524a502180010c00a6240c906c0343c680c44850202122004d809228028c29020102263200050a00400d0180281840420210a44050d014390442d4048b000a402221140a2980400aa132512824238400061a582046cc401148100215ca512b80900921025d4892c19042428c81111226124018508064280188882100a11b4202c8a69001152264009b8940a06402948511013100c0454e0acc2401602126800a08020e2830880a1045862003189c0020c84d165050aa2000049200223b0080c400009c805608a8c84ae189408c30ac09211b5324118001e40412068028411a15114028548006201402595208820f00e021a1c0370260449001400b0100240011900 else 0x7c5cc6a98c5a546488fc364b72787a17c4308c002973a330041446308d184038108c90080224054660a0085016110400793100810736c4e9208004067008d88a50082a10462014d081210104208a08080551c28100885ca0662c040800150c3142408210b9842162e002010d8060029401824da444c2248811c29c010228b099a08c40266020102211368cc8404a0a1800ceac448154004000a00289102c566091a20b180931a0002242260171e22894899000710011911000201420003459412340680006008705070e014010320d16205499802308028c00200064a410401d3700020001c4001880f3905240000008843c400820a0103014014884f4083018012864469140085400888283219146a0482200a80c274)))) else (if i < 306 then (if i < 303 then (if i < 302 then 0x755af63d6f54936458f735caf2587415036074002994b466092190401a108011084a800340a049841b4191304024009b9504214c640143018431880900180c0246222c44083039128040f30a70804200480910423c008c00608a2004200c001881c929210200b000442400a004610122241104118251b2981104d0bc090028040c109142882044c2a005106e0000c8002c833211110200915000a81422200081e001324ca04f0a870234c2050ac1402a01ea4504889c0100000008004e0a02204c5009209441acd40881a11822006503030000022c99980918100242edd283040000a81120c10104140021844a8b14400248070072201464040210010002a04c3010810802c28920080801408020500a9687400838411 else 0x771b765d7b5814247cfd37cbd268801743f0880029b3e700c0a1348845008a5c242086c08402240121ca684403482a072200c880140b71a099000082305004958d480089410c801602388203000110830a045106140c00253004284192020d100202009050c08a20003095c06d020040c020124180154a8d04000422220a0109813795200445c20046045200000709d51b014620981890214142100350c0b6014009404149a00500a13800b80001e82442c1b120008aa91082853f4340500a42208a3080101483001020208420804b0000800cc98a2814060c006f01130110ac68448220892060001a0b043a200605824050014360c01050098024880910409200600c89318092286080602a0a108400846c2a41c7024) else (if i < 304 then 0x7b9c76918256d4048503390c92988b1ac4e0900029d3d01200840081280c008211d19029304742802802213111261c01c908a7220e742812260560488808c065a8002a6022c1800341a2b10a09ca10212211c08042190180005549d40120206cf18009077402b4880a6200408a84004824200228091a020019148039070089a1000000941a13342408908000609224a811400003b3068e09a00854020344142040560050881483000004100830f0118518006041094900164202b024420a230100a52e03a9180002200348910850a200240154016000e1408a890b0042c005100633000e0ca808801661005062c2423016040d0041000702c4582b180029462cd0c0da0708122224a041389210808036813484142849c else (if i < 305 then 0x7a5c76a5845893f49505398c92a48a198450880029f49c450008a22360d8800818106704f90609219503002461012405064860104027a4540a0ca2c0408310020514422080068830450a218526a238a0980121444040e85058242160802bd088a90088005008702c0740884082a4805280f9491812900100100d0018056520a0101200323200185102188044e204088160a5012469800ac026300054101040143100a048c085980400842200da1a4040844100552060a410b90918800028288348100560a0b8081aa1881608249510c610444080201002810660280ad170a4428418309023090222540489b1030086114280a2080448c94b0151130600401500938010a005d34180ac3108a102081704504410849b140 else 0x75dbc6697855d31440f837cc028c8018442080002a15732450408921821802160c006a4204a0000830030000880064adb010c40810c4007240541902201d4050871201c8b40001011e020031c948009020468033912a100602c080135028418448740262055480802011ba044500f9480a430425c6291090d200018c40618810810722445a02a8010404414240c0040044200380803a1024410101080000021d80c8630443800498880b102284058243188010a0490108680a0204590100bc283506100800020320c0bd041861804406001909282841a8607c40050250a00411882822010ac10402e984000030c2c210b740200806081a8864881c840aa20004063194ca840002020927c054013504980003040200a63))) else (if i < 308 then (if i < 307 then 0x79dc6691875c14749d04380c628c831944a098002a34d2f112810a206408a10400270015e0412888480c240208330b090404a8d420908c14000270c412248510000c4391589a0580280289089b0446041040c2010280800200c28820400800430d201006808909292224a6185613162601a24008d18304014c608090500414c8e08040fa28008000c012109224a83464418e0800e8346c01a215114200ab007a1271000919018092620400220005052202440698200841209940101531400009d4d242ad04401c008080040402083182443a454690e4420c100540a130825b900400902708008f4100400001e824108001404b201800a6008a1000953160045490a52820c61c2a482085120a080ad19a0863644100929 else 0x7f9d96d1945bd4a4a90a3b0cd2b48c1a441094002a5569d21030060d60c1900800088c48035004612260740a81042202a18e5a040062600987003401174020d648c8b803220190d1390c4460412c02c02040c8a00082452014441c02011481408eb96a00202e374011c2024280030879e602541b0008c8001281045000944a03c3080546b0184128055108e1c880408c1400344002382064080d0540252226840009905209008a9840d109910002241c80200e06a0008049c0161224088300658050480409c0a111130801c5808830508298168808a010488880182208164205d20a8980304ea1944a140954c4500402dd22118218171041102500902801208242c2c418408031440835a0108281602c1cc8099117500) else (if i < 309 then 0x78dc0689885ad4549506394c22848018c3f074002a7742aa30281b1631018c61090a1cb001c2140310c413422cf58418212c0022101200021940809042412007530210140a1c8e526200008042020180005103203104228136926400108401e10240261000018089c91c244a40a6123022110885194098a10008048091262c214204018b681211006000581582232808ae40809460044050cae482050c34040148a101004c8818930500000900cb2024502c5c2cd0610620c028c142830900068405c21c082502a9810051124602108980983100a0681158060a4044281418048a2226010c000114626801905119a300000534198c84230820150101231480540993823312801042080803004040110355980564401b0 else (if i < 310 then 0x751b865d7855537468f8364b32507216c3b084002a9805124d200520bd080073035428c0ae8080a0464c280012c00204448884580801400a506190b488148218204280394424015500a298244418000320243420c06042040170c22048589520020e0556918408130005c48118324082601800891102200c01001b097246840010500c000c70229099321004ac40110500610a001988728800a251288020110420cc6c521600022c9830481d14142a0443c2462a050084650a6000058825d882911010240420007288104280990a050951862802400a3c1108800080883040004422000c8016441d40802a034084085910008a01a46810d0010a650aa40800c004104030220040800600208043c48024606ca350ab024 else 0x7d9d76bd8d5ad4249d0a3b0ce2b48d1a047090002ab7cc040281580904a3228034e000e408328018d199053611002408010002404a85854127131480a016420d116462216100d8a60022100d98040675880009c220912100a45a82028a00065d410145a8054209f0429e1d1220c52308201222c204225910900200908000028e0446081a5022150080440010c011520c54a442088202a09839419424100270c408810a2000240480003264a2400499142141c004c8001c2d4400f00111a109118004a6501402002c11005008880304a108d34234124a05604220a0070a5074d801094024b888406436100a808000189d1008d84a0119822006214608460431a0842881063a342484505a078133e084110030112104605)))))))))

/-- Spread a byte of wheel flags into their positions in a thirty-number interval. -/
private def spreadByte (x : ℕ) : ℕ :=
  (0x411451050451440411450050451400411441050451040411440050451000411411050450440411410050450400411401050450040411400050450000411051050441440411050050441400411041050441040411040050441000411011050440440411010050440400411001050440040411000050440000410451050411440410450050411400410441050411040410440050411000410411050410440410410050410400410401050410040410400050410000410051050401440410050050401400410041050401040410040050401000410011050400440410010050400400410001050400040410000050400000401451050051440401450050051400401441050051040401440050051000401411050050440401410050050400401401050050040401400050050000401051050041440401050050041400401041050041040401040050041000401011050040440401010050040400401001050040040401000050040000400451050011440400450050011400400441050011040400440050011000400411050010440400410050010400400401050010040400400050010000400051050001440400050050001400400041050001040400040050001000400011050000440400010050000400400001050000040400000050000000011451040451440011450040451400011441040451040011440040451000011411040450440011410040450400011401040450040011400040450000011051040441440011050040441400011041040441040011040040441000011011040440440011010040440400011001040440040011000040440000010451040411440010450040411400010441040411040010440040411000010411040410440010410040410400010401040410040010400040410000010051040401440010050040401400010041040401040010040040401000010011040400440010010040400400010001040400040010000040400000001451040051440001450040051400001441040051040001440040051000001411040050440001410040050400001401040050040001400040050000001051040041440001050040041400001041040041040001040040041000001011040040440001010040040400001001040040040001000040040000000451040011440000450040011400000441040011040000440040011000000411040010440000410040010400000401040010040000400040010000000051040001440000050040001400000041040001040000040040001000000011040000440000010040000400000001040000040000000040000000 >>> (30*(x%256))) % 2^30

private theorem residue_lt (r : ℕ) : number (r%8) - 1 < 30 := by
  have h : ∀ a : Fin 8, number a.val - 1 < 30 := by decide +kernel
  exact h ⟨r%8, Nat.mod_lt _ (by decide)⟩

private theorem spreadByte_spec (x r : ℕ) (hr : r < 8) :
    (spreadByte x).testBit (number r - 1) = x.testBit r := by
  have h : ∀ b : Fin 256, ∀ i : Fin 8,
      (spreadByte b.val).testBit (number i.val - 1) = b.val.testBit i.val := by decide +kernel
  have h0 := h ⟨x%256, Nat.mod_lt _ (by decide)⟩ ⟨r, hr⟩
  change (spreadByte (x%256)).testBit (number r-1) = (x%256).testBit r at h0
  rw [show spreadByte (x%256) = spreadByte x by simp [spreadByte],
    show (256:ℕ)=2^8 by decide, Nat.testBit_mod_two_pow] at h0
  simpa only [hr, decide_true, Bool.true_and] using h0

private def spread : ℕ → ℕ → ℕ
  | 0, _ => 0
  | l+1, x => ((spread l (x >>> 8)) <<< 30) ||| spreadByte x

private theorem spread_spec (l x q r : ℕ) (hq : q < l) (hr : r < 8) :
    (spread l x).testBit (30*q+(number r-1)) = x.testBit (8*q+r) := by
  induction l generalizing x q with
  | zero => omega
  | succ l ih =>
    have hlim : number r - 1 < 30 := by simpa [Nat.mod_eq_of_lt hr] using residue_lt r
    rw [spread, Nat.testBit_or, Nat.testBit_shiftLeft]
    cases q with
    | zero => simp [Nat.not_le.mpr hlim, spreadByte_spec x r hr]
    | succ q =>
      have hc : ¬ 30*q.succ + (number r-1) < 30 := by omega
      have hd : 30 ≤ 30*q.succ + (number r-1) := by omega
      have he : 30*q.succ + (number r-1) - 30 = 30*q+(number r-1) := by omega
      rw [show (spreadByte x).testBit (30*q.succ+(number r-1)) = false by
        change ((0x411451050451440411450050451400411441050451040411440050451000411411050450440411410050450400411401050450040411400050450000411051050441440411050050441400411041050441040411040050441000411011050440440411010050440400411001050440040411000050440000410451050411440410450050411400410441050411040410440050411000410411050410440410410050410400410401050410040410400050410000410051050401440410050050401400410041050401040410040050401000410011050400440410010050400400410001050400040410000050400000401451050051440401450050051400401441050051040401440050051000401411050050440401410050050400401401050050040401400050050000401051050041440401050050041400401041050041040401040050041000401011050040440401010050040400401001050040040401000050040000400451050011440400450050011400400441050011040400440050011000400411050010440400410050010400400401050010040400400050010000400051050001440400050050001400400041050001040400040050001000400011050000440400010050000400400001050000040400000050000000011451040451440011450040451400011441040451040011440040451000011411040450440011410040450400011401040450040011400040450000011051040441440011050040441400011041040441040011040040441000011011040440440011010040440400011001040440040011000040440000010451040411440010450040411400010441040411040010440040411000010411040410440010410040410400010401040410040010400040410000010051040401440010050040401400010041040401040010040040401000010011040400440010010040400400010001040400040010000040400000001451040051440001450040051400001441040051040001440040051000001411040050440001410040050400001401040050040001400040050000001051040041440001050040041400001041040041040001040040041000001011040040440001010040040400001001040040040001000040040000000451040011440000450040011400000441040011040000440040011000000411040010440000410040010400000401040010040000400040010000000051040001440000050040001400000041040001040000040040001000000011040000440000010040000400000001040000040000000040000000 >>> (30*(x%256))) % (2^30)).testBit _ = false
        rw [Nat.testBit_mod_two_pow]
        simp [hc]]
      simp only [Bool.or_false, hd, decide_true, Bool.true_and, he, ih _ _ (by omega : q<l), Nat.testBit_shiftRight]
      congr 1
      omega

private def word (q : ℕ) : ℕ := packet (q/16) >>> (128*(q%16))

private def offset (q : ℕ) : ℕ :=
  let data := packet (q/16)
  (data >>> 2048) % 2^20 + (data >>> (2068+10*(q%16))) % 1024

private def raw (j : ℕ) : ℕ := offset (j/128) + ColtonPop.popPrefix (word (j/128)) (j%128)

private def small (n : ℕ) : ℕ := if 5≤n then 3 else if 3≤n then 2 else if 2≤n then 1 else 0

def direct (n : ℕ) : ℕ := raw (index n) + small n

private def checkPacket (i : ℕ) : Bool :=
  (spread 256 (packet i) ||| if i=0 then 22 else 0) ==
    MSLReuse_ColtonSieve.primeMask (7680*i+1) 7680

private def checkOffset (i : ℕ) : Bool :=
  offset (i+1) == offset i + ColtonPop.popPrefix (word i) 128

private def good (test : ℕ → Bool) (lo count : ℕ) : Prop := (List.range' lo count).all test = true

private theorem join_good (test : ℕ → Bool) (lo a b : ℕ)
    (u : good test lo a) (v : good test (lo+a) b) : good test lo (a+b) := by
  unfold good at *
  rw [←List.range'_append_1,List.all_append,u,v]
  rfl

private theorem of_good (test : ℕ → Bool) {n j : ℕ} (h : good test 0 n) (hj : j < n) : test j = true :=
  List.all_eq_true.mp h j (List.mem_range'_1.mpr ⟨Nat.zero_le _,by simpa using hj⟩)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
section
private def p0 : PLift (good checkPacket 0 19) := ⟨by unfold good; decide +kernel⟩
private def p19 : PLift (good checkPacket 19 19) := ⟨by unfold good; decide +kernel⟩
private def p38 : PLift (good checkPacket 38 19) := ⟨by unfold good; decide +kernel⟩
private def p57 : PLift (good checkPacket 57 20) := ⟨by unfold good; decide +kernel⟩
private def p77 : PLift (good checkPacket 77 19) := ⟨by unfold good; decide +kernel⟩
private def p96 : PLift (good checkPacket 96 20) := ⟨by unfold good; decide +kernel⟩
private def p116 : PLift (good checkPacket 116 19) := ⟨by unfold good; decide +kernel⟩
private def p135 : PLift (good checkPacket 135 20) := ⟨by unfold good; decide +kernel⟩
private def p155 : PLift (good checkPacket 155 19) := ⟨by unfold good; decide +kernel⟩
private def p174 : PLift (good checkPacket 174 20) := ⟨by unfold good; decide +kernel⟩
private def p194 : PLift (good checkPacket 194 19) := ⟨by unfold good; decide +kernel⟩
private def p213 : PLift (good checkPacket 213 20) := ⟨by unfold good; decide +kernel⟩
private def p233 : PLift (good checkPacket 233 19) := ⟨by unfold good; decide +kernel⟩
private def p252 : PLift (good checkPacket 252 20) := ⟨by unfold good; decide +kernel⟩
private def p272 : PLift (good checkPacket 272 19) := ⟨by unfold good; decide +kernel⟩
private def p291 : PLift (good checkPacket 291 20) := ⟨by unfold good; decide +kernel⟩
private def o0 : PLift (good checkOffset 0 621) := ⟨by unfold good; decide +kernel⟩
private def o621 : PLift (good checkOffset 621 622) := ⟨by unfold good; decide +kernel⟩
private def o1243 : PLift (good checkOffset 1243 621) := ⟨by unfold good; decide +kernel⟩
private def o1864 : PLift (good checkOffset 1864 622) := ⟨by unfold good; decide +kernel⟩
private def o2486 : PLift (good checkOffset 2486 621) := ⟨by unfold good; decide +kernel⟩
private def o3107 : PLift (good checkOffset 3107 622) := ⟨by unfold good; decide +kernel⟩
private def o3729 : PLift (good checkOffset 3729 622) := ⟨by unfold good; decide +kernel⟩
private def o4351 : PLift (good checkOffset 4351 622) := ⟨by unfold good; decide +kernel⟩
private theorem packets_ok : good checkPacket 0 311 := (join_good checkPacket 0 155 156 (join_good checkPacket 0 77 78 (join_good checkPacket 0 38 39 (join_good checkPacket 0 19 19 p0.down p19.down) (join_good checkPacket 38 19 20 p38.down p57.down)) (join_good checkPacket 77 39 39 (join_good checkPacket 77 19 20 p77.down p96.down) (join_good checkPacket 116 19 20 p116.down p135.down))) (join_good checkPacket 155 78 78 (join_good checkPacket 155 39 39 (join_good checkPacket 155 19 20 p155.down p174.down) (join_good checkPacket 194 19 20 p194.down p213.down)) (join_good checkPacket 233 39 39 (join_good checkPacket 233 19 20 p233.down p252.down) (join_good checkPacket 272 19 20 p272.down p291.down))))
private theorem offsets_ok : good checkOffset 0 4973 := (join_good checkOffset 0 2486 2487 (join_good checkOffset 0 1243 1243 (join_good checkOffset 0 621 622 o0.down o621.down) (join_good checkOffset 1243 621 622 o1243.down o1864.down)) (join_good checkOffset 2486 1243 1244 (join_good checkOffset 2486 621 622 o2486.down o3107.down) (join_good checkOffset 3729 622 622 o3729.down o4351.down)))
end


private theorem flag_correct (j : ℕ) (hj : j < 636544) :
    (word (j/128)).testBit (j%128) = true ↔ (number j).Prime := by
  let i := j/2048
  let q := j%2048/8
  let r := j%8
  have hbound : i < 311 := by dsimp [i]; omega
  have hc := beq_iff_eq.mp (of_good checkPacket packets_ok hbound)
  let bit := 30*q+(number r-1)
  have hlt : bit < 7680 := by
    have h := residue_lt j
    dsimp [bit,q,r]; omega
  have hnum : 7680*i+1+bit = number j := by
    have hp : 0 < number r := by
      have f : ∀ a : Fin 8, 0 < number a.val := by decide +kernel
      exact f ⟨r, Nat.mod_lt _ (by decide)⟩
    have hw : number j = 30*(j/8)+number r := by
      conv_lhs => rw [show j = 8*(j/8)+r by dsimp [r]; omega]
      exact shift_number _ _
    dsimp [i,q,r,bit] at *
    omega
  have he := congrArg (fun x : ℕ => x.testBit bit) hc
  change ((spread 256 (packet i)) ||| _).testBit bit = _ at he
  rw [Nat.testBit_or, spread_spec 256 (packet i) q r (by dsimp [q]; omega)
    (Nat.mod_lt _ (by decide))] at he
  have hspecial : (if i=0 then (22:ℕ) else 0).testBit bit = false := by
    split_ifs with h0
    · by_cases q0 : q = 0
      ·
        have f : ∀ a : Fin 8, (22:ℕ).testBit (number a.val-1) = false := by decide +kernel
        simpa only [bit, q0, Nat.mul_zero, Nat.zero_add] using f ⟨r, Nat.mod_lt _ (by decide)⟩
      · have hh : bit ≥ 30 := by dsimp only [bit]; omega
        exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : 22 < (2:ℕ)^30)
          (Nat.pow_le_pow_right (by decide) hh))
    · simp
  rw [hspecial, Bool.or_false] at he
  rw [word, Nat.testBit_shiftRight]
  have hp : (j/128)/16 = i := by dsimp [i]; omega
  have hq : 128*(j/128%16)+j%128 = 8*q+r := by dsimp [q,r]; omega
  have cap : 7680*i+1+7680 ≤ 10240000 := by omega
  rw [hp,hq,he, MSLReuse_ColtonSieve.primeMask_bit (by dsimp [i]; omega) cap hlt, hnum]

private theorem raw_succ (j : ℕ) (hj : j < 636544) :
    raw (j+1) = raw j + ((word (j/128)).testBit (j%128)).toNat := by
  let q := j/128
  let r := j%128
  have hq : q < 4973 := by dsimp [q]; omega
  have hp : ColtonPop.popPrefix (word q) (r+1) =
      ColtonPop.popPrefix (word q) r + ((word q).testBit r).toNat := by
    simp only [ColtonPop.popPrefix_eq, Finset.sum_range_succ]
  by_cases h : r+1=128
  · have he : (j+1)/128 = q+1 := by dsimp [q,r] at *; omega
    have hm : (j+1)%128 = 0 := by dsimp [r] at *; omega
    have ho := beq_iff_eq.mp (of_good checkOffset offsets_ok hq)
    change offset (q+1) = offset q + ColtonPop.popPrefix (word q) 128 at ho
    unfold raw
    rw [he, hm, ho, show ColtonPop.popPrefix (word q) 128 = _ from h ▸ hp,
      show ColtonPop.popPrefix (word (q+1)) 0 = 0 by simp [ColtonPop.popPrefix_eq], Nat.add_zero]
    exact (Nat.add_assoc ..).symm
  · have heir : (j+1)/128 = q := by dsimp [q,r] at *; omega
    have hm : (j+1)%128 = r+1 := by dsimp [r] at *; omega
    unfold raw
    rw [heir, hm, hp]
    exact (Nat.add_assoc ..).symm

theorem direct_correct (n : ℕ) (bound : n ≤ 2386980) : direct n = Nat.primeCounting n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases smallN : n < 6
    · have tests : ∀ i : Fin 7, direct i.val = Nat.primeCounting i.val := by decide +kernel
      exact tests ⟨n+1,by omega⟩
    · have unchanged : small (n+1) = small n := by simp [small,show 5≤n by omega,show 5≤n+1 by omega]
      rw [show Nat.primeCounting (n+1) = Nat.primeCounting n + (if (n+1).Prime then 1 else 0)
          from Nat.count_succ Nat.Prime (n+1),←ih (by omega)]
      rcases wheel_step n with ⟨e,hd⟩ | ⟨e,whose⟩
      · have hp := skips_composite (by omega : 5<n+1) hd
        simp only [direct,e,unchanged,if_neg hp,Nat.add_zero]
      · have ix := index_bound (show n≤2386980 by omega)
        rw [direct, direct, unchanged, e, raw_succ _ ix]
        have hh := flag_correct _ ix
        rw [whose] at hh
        by_cases hp : (n+1).Prime
        · simp [hp,hh.mpr hp,Nat.add_right_comm]
        · simp [hp, Bool.eq_false_iff.mpr (hp ∘ hh.mp)]

def prime (n : ℕ) : Bool :=
  if n ≤ 5 then decide n.Prime else
    let j := index (n-1)
    if number j = n then (word (j/128)).testBit (j%128) else false

theorem prime_ok (n : ℕ) (hn : n ≤ 2386980) : prime n = true ↔ n.Prime := by
  simp only [prime]
  split_ifs with hsmall hnum
  · simp
  · have hj := index_bound (show n-1 ≤ 2386980 by omega)
    exact (flag_correct _ hj).trans (by rw [hnum])
  · simp only [false_iff]
    have e : n-1+1 = n := by omega
    rcases wheel_step (n-1) with ⟨_,ht⟩ | ⟨_,ht⟩
    · rw [e] at ht
      exact skips_composite (by omega) ht
    · rw [e] at ht
      exact (hnum ht).elim

/-- Direct ranks for the small arguments used most often in the Meissel recurrence. -/
private def tinyPacket (i : ℕ) : ℕ := (if i < 15 then (if i < 7 then (if i < 3 then (if i < 1 then 0x7c1e0781e0781e0781e0781e0781e0781e0781d0741d0741c0701b06c1b06c1a0681906419064180601806018060180601705c1705c1705c1605816058150541505415054140501304c1304c120481204812048110441004010040100400f03c0f03c0f03c0e0380e0380d0340c0300c0300b02c0b02c0b02c0a02809024090240902408020080200701c06018060180501404010040100300c020080100000 else (if i < 2 then 0xd8360d8360d8350d4350d4350d4350d4350d4340d0330cc330cc330cc320c8320c8310c4300c0300c02f0bc2f0bc2f0bc2f0bc2f0bc2f0bc2e0b82e0b82e0b82e0b82e0b82e0b82d0b42c0b02c0b02b0ac2a0a82a0a82a0a82a0a82a0a8290a4280a0280a0280a02709c2709c2709c26098260982509425094250942409024090240902308c2208822088220882208822088210842008020080200801f07c1f else 0x1304b12c4b12c4a1284a1284a128491244912449124481204812048120481204711c4711c4711c46118461184511444110441104411044110441104310c4310c4310c421084210842108421084210842108421084110441104401003f0fc3f0fc3e0f83e0f83e0f83e0f83e0f83e0f83e0f83d0f43d0f43d0f43d0f43d0f43c0f03b0ec3b0ec3a0e83a0e83a0e8390e4380e0380e0380e0370dc370dc370dc36)) else (if i < 5 then (if i < 4 then 0x184611846018060180601805f17c5f17c5e1785e1785e1785e1785d1745d1745c1705c1705c1705c1705b16c5b16c5b16c5b16c5b16c5b16c5a1685a1685916458160581605715c5715c5715c5715c56158561585615855154551545415054150541505314c52148521485214852148521485114450140501405014050140501404f13c4f13c4f13c4f13c4e1384e1384d1344d1344d1344d1344c1304c1304c else 0x1cc731cc731cc731cc731cc721c8721c8721c8721c8721c8721c8711c4701c0701c06f1bc6f1bc6f1bc6e1b86e1b86e1b86d1b46c1b06c1b06c1b06b1ac6b1ac6b1ac6a1a86a1a86a1a86a1a86a1a8691a4691a4691a4681a06719c6719c6719c66198661986619865194651946519465194651946419064190641906318c6318c6318c6318c6318c6318c6318c6318c6318c621886118461184611846118461) else (if i < 6 then 0x21c8721c8721c8721c8621886218852148521485214842108421084210842108320c8320c822088220882208812048120481204802008020080200802007f1fc7f1fc7f1fc7f1fc7f1fc7e1f87e1f87e1f87e1f87d1f47d1f47d1f47d1f47d1f47c1f07c1f07c1f07c1f07b1ec7b1ec7b1ec7a1e87a1e8791e4791e4791e4791e4791e4791e4781e0771dc771dc771dc761d8761d8761d8751d4751d4741d073 else 0x2689a2689a2689a2689a2689926499264982609725c9725c962589625896258962589625896258962589525495254942509324c9324c922489224892248922489224892248922489124491244912449124491244902408f23c8f23c8e2388d2348d2348d2348d2348d2348c2308b22c8b22c8b22c8b22c8b22c8b22c8a2288a2288a2288a2288a22889224892248922489224892248922489224882208822087))) else (if i < 11 then (if i < 9 then (if i < 8 then 0x2b0ac2b0ab2acaa2a8aa2a8aa2a8a92a4a92a4a82a0a82a0a82a0a82a0a82a0a82a0a729ca729ca729ca6298a6298a6298a6298a5294a5294a5294a4290a4290a4290a328ca328ca2288a2288a2288a2288a2288a2288a2288a1284a1284a1284a0280a0280a02809f27c9f27c9e2789e2789e2789e2789d2749d2749d2749d2749d2749c2709c2709c2709c2709b26c9b26c9a2689a2689a2689a2689a2689a else 0x2f8bd2f4bd2f4bd2f4bd2f4bd2f4bd2f4bd2f4bd2f4bd2f4bd2f4bd2f4bc2f0bc2f0bc2f0bb2ecbb2ecbb2ecba2e8ba2e8ba2e8ba2e8b92e4b92e4b92e4b82e0b82e0b82e0b72dcb72dcb62d8b52d4b52d4b42d0b42d0b42d0b42d0b42d0b42d0b42d0b42d0b42d0b32ccb32ccb32ccb22c8b12c4b12c4b12c4b12c4b12c4b02c0af2bcaf2bcaf2bcaf2bcaf2bcae2b8ae2b8ae2b8ad2b4ac2b0ac2b0ac2b0ac) else (if i < 10 then 0x33cce338cd334cd334cd334cd334cd334cd334cd334cd334cd334cc330cc330cc330cc330cc330cb32ccb32ccb32ccb32ccb32ccb32cca328ca328ca328c9324c8320c8320c8320c731cc731cc731cc6318c6318c5314c5314c5314c5314c5314c5314c4310c4310c4310c4310c330cc330cc330cc2308c2308c2308c1304c1304c1304c1304c1304c0300c0300c0300c0300bf2fcbf2fcbf2fcbf2fcbf2fcbe else 0x378de378de378de378de378dd374dd374dd374dd374dd374dd374dd374dd374dd374dc370dc370dc370dc370db36cdb36cdb36cda368da368da368d9364d9364d9364d9364d9364d9364d9364d9364d9364d9364d9364d9364d9364d9364d9364d9364d9364d8360d8360d8360d735cd6358d6358d6358d6358d6358d6358d5354d5354d4350d334cd334cd2348d2348d2348d1344d0340d0340d0340cf33ccf)) else (if i < 13 then (if i < 12 then 0x3c8f23c8f23c8f13c4f13c4f13c4f13c4f03c0f03c0f03c0f03c0f03c0f03c0ef3bcef3bcef3bcef3bcef3bcef3bcee3b8ee3b8ee3b8ed3b4ed3b4ec3b0eb3aceb3acea3a8e93a4e93a4e93a4e93a4e93a4e83a0e83a0e83a0e83a0e83a0e83a0e739ce739ce739ce6398e5394e5394e4390e4390e4390e4390e338ce338ce338ce2388e2388e1384e0380e0380df37cdf37cdf37cdf37cdf37cdf37cdf37cde else 0x4150441104411044110340d0340d0340d0340d0340d0340d0340d0340d0340d0340d024090240902409024090240901405014050140500400ff3fcff3fcff3fcfe3f8fe3f8fd3f4fc3f0fc3f0fc3f0fb3ecfb3ecfa3e8fa3e8fa3e8fa3e8fa3e8fa3e8fa3e8f93e4f93e4f83e0f83e0f83e0f83e0f73dcf73dcf63d8f63d8f63d8f63d8f53d4f53d4f53d4f43d0f43d0f33ccf33ccf33ccf23c8f23c8f23c8f2) else (if i < 14 then 0x459164591545514451144511344d1344d1344d1244912449124491244912449124491244912449124491144511445114451044110441104410f43d0f43d0f43d0e4390e4390e4390e4390d4350d4350d4350d4350d4350c4310b42d0b42d0b42d0b42d0b42d0b42d0a4290a4290a4290a4290a4290942508421084210741d0741d0741d0741d0741d0741d0741d0741d0741d0741d0741d0741d064190541505 else 0x4952549525495254952449124491244912348d2348d2348d2248922489224892248922489224892148521485214852148521485204811f47d1f47d1e4791d4751d4751c4711c4711c4711b46d1b46d1b46d1b46d1b46d1b46d1b46d1a4691a4691a4691a4691a4691a4691a4691a469194651946519465194651846118461184611846118461184611745d1745d1745d1745d1745d1645916459164591645916)))) else (if i < 22 then (if i < 18 then (if i < 16 then 0x4d5354d5354d5354d5354d5344d1344d1344d1344d1344d1334cd324c9324c9324c9324c9324c9314c5314c5314c5304c1304c1304c1304c12f4bd2f4bd2e4b92d4b52d4b52c4b12c4b12c4b12b4ad2b4ad2b4ad2b4ad2a4a92a4a92a4a9294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5284a12749d2749d2749d2749d2749d2749d2749d2749d26499254952549525495254952549525 else (if i < 17 then 0x519465194651946519465194651946519465194551545515455154551544511445114451144511445114350d4250942509415054150541505405013f4fd3f4fd3f4fd3f4fd3f4fd3f4fd3f4fd3f4fd3e4f93d4f53d4f53d4f53d4f53d4f53d4f53c4f13c4f13c4f13c4f13c4f13b4ed3a4e93a4e9394e5384e1384e1384e1384e1384e1384e1374dd374dd374dd364d9364d9364d9364d9364d9354d5354d535 else 0x55956559565595655955555555555455154551545515354d5354d5354d525495254952549525495154551545505414f53d4f53d4f53d4f53d4f53d4f53d4f53d4f53d4e5394e5394e5394e5394d5354d5354c5314b52d4b52d4b52d4b52d4b52d4b52d4b52d4b52d4a5294a5294a5294a52949525495254952548521485214751d4751d4751d4751d4751d4751d4751d4751d4751d4751d4751d4751d4651946)) else (if i < 20 then (if i < 19 then 0x5a1685a1685a1685a1685a16759d6759d6759d6659966599665996559565595655956559565595655956459164591645916358d6358d6258962589625896158560581605815f57d5f57d5f57d5e5795e5795e5795e5795e5795e5795e5795d5755d5755d5755c5715c5715b56d5b56d5b56d5a56959565595655956558561585615856158561585615856158561585615856158561585615755d565595655956 else 0x5dd775dd765d9765d9765d9755d5745d1745d1745d1735cd735cd725c9725c9725c9725c9715c5715c5715c5715c5715c5705c1705c1705c1705c1705c1705c1705c1705c1705c16f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6e5b96e5b96d5b56d5b56d5b56c5b16c5b16c5b16c5b16b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6a5a96a5a96a5a9695a5695a5685a1685a168) else (if i < 21 then 0x61985615856158461184611846118360d8360d8360d826098260982609826098160581605806017f5fd7f5fd7f5fd7f5fd7f5fd7e5f97e5f97e5f97e5f97e5f97e5f97e5f97d5f57d5f57d5f57d5f57d5f57d5f57c5f17c5f17b5ed7b5ed7b5ed7b5ed7a5e97a5e97a5e97a5e97a5e97a5e97a5e97a5e9795e5785e1785e1785e1785e1785e1785e1775dd775dd775dd775dd775dd775dd775dd775dd775dd77 else 0x665996659966599665996659966599665986619765d9765d966599665996659956559465194651946519465194651946519364d9364d9364d9364d9364d926499264992649926499264992649926499164591645906419064190641906418f63d8f63d8f63d8f63d8f63d8e6398d6358d6358d6358d6358d6358c6318c6318c6318b62d8a6298a629896258962589625896258862188621886218761d8761d86))) else (if i < 26 then (if i < 24 then (if i < 23 then 0x6a1a86a1a86a1a769da769da769da769da769da769da6699a6699a6699a6699a6699a5695a5695a5695a5695a4691a4691a4691a368da368da368da2689a2689a2689a2689a2689a1685a1685a1685a1685a0681a0681a0681a0681a0681a0681a0681a0681a06819f67d9f67d9e6799e6799e6799d6759d6759d6759d6759c6719c6719c6719b66d9b66d9a6699a6699a6699a6699a6699a6699a6699966599 else 0x6ddb76ddb76ddb66d9b66d9b66d9b56d5b56d5b56d5b56d5b56d5b56d5b46d1b46d1b46d1b46d1b36cdb36cdb26c9b26c9b26c9b26c9b26c9b26c9b26c9b16c5b16c5b06c1b06c1b06c1b06c1af6bdaf6bdaf6bdaf6bdaf6bdae6b9ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ac6b1ab6adab6adab6adaa6a9aa6a9aa6a9a96a5a96a5a86a1a86a1a86a1a86a1a8) else (if i < 25 then 0x711c4711c4711c4711c4711c370dc370dc2709c2709c2709c1705c1705c1705c1705c1705c1705c0701bf6fdbf6fdbe6f9be6f9be6f9be6f9be6f9be6f9be6f9be6f9be6f9be6f9be6f9be6f9be6f9bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bc6f1bb6edbb6edbb6edbb6edbb6edba6e9ba6e9ba6e9ba6e9ba6e9ba6e9ba6e9ba6e9ba6e9ba6e9b96e5b96e5b96e5b86e1b86e1b76ddb76ddb76ddb7 else 0x751d4751d4751d374dd374dd2749d2749d2749d1745d1745d1745d0741d0741d0741cf73dce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739cd735cd735cd735cd735cd735cd735cc731cb72dcb72dca729c9725c9725c9725c9725c9725c9725c9725c9725c9725c9725c9725c8721c8721c8721c8721c771dc771dc6719c6719c6719c6719c5715c5715c5715c4711c4)) else (if i < 28 then (if i < 27 then 0x789e2789e2789e2789e1785e1785e1785e1785e1785e1785e1785e1785e0781e0781e0781e0781e0781e0781e0781e0781e0781e0781df77ddf77ddf77dde779de779de779de779de779de779de779de779dd775dc771dc771dc771dc771dc771dc771dc771dc771db76dda769da769da769da769da769d9765d8761d8761d8761d8761d8761d8761d775dd775dd6759d6759d6759d6759d6759d6759d5755d4 else 0x7d9f57d5f47d1f47d1f47d1f47d1f47d1f37cdf37cdf37cdf37cdf37cdf37cdf27c9f17c5f17c5f17c5f17c5f17c5f07c1f07c1f07c1ef7bdee7b9ee7b9ee7b9ed7b5ed7b5ec7b1eb7adeb7adeb7adeb7adeb7adea7a9ea7a9ea7a9e97a5e97a5e97a5e97a5e97a5e97a5e87a1e87a1e87a1e87a1e779de779de779de779de779de779de779de779de779de779de779de6799e5795e5795e4791e378de378de2) else (if i < 29 then 0x81a0681a0581605816058160581604812048120380e0380e0380e0280a0280a0280a0280a0280a0280a0280a018060180600801ff7fdff7fdff7fdff7fdff7fdff7fdfe7f9fe7f9fe7f9fe7f9fe7f9fe7f9fe7f9fe7f9fd7f5fd7f5fd7f5fc7f1fc7f1fc7f1fb7edfb7edfb7edfb7edfa7e9fa7e9fa7e9f97e5f97e5f87e1f87e1f87e1f77ddf77ddf77ddf77ddf77ddf77ddf77ddf67d9f67d9f67d9f67d9f6 else 0x8521485214852148521384e1384e1384e1384e1384e1284a1184611846118461184611846118461184611846118461084210842108420f83e0f83e0e83a0e83a0e83a0e83a0e83a0e83a0e83a0d8360d8360d8360d8360d8360c8320b82e0b82e0b82e0a82a0a82a0a82a0a82a0a82a0a82a0a82a0a82a0a82a0a82a0a82a0982609826098260882208822088220781e0781e0781e0781e0681a0681a0681a06)))))
private def tiny (n : ℕ) : ℕ := (tinyPacket (n/128) >>> (10*(n%128))) % 1024
private def checkTiny (n : ℕ) : Bool := tiny n == direct n

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
section
private def t0 : PLift (good checkTiny 0 960) := ⟨by unfold good; decide +kernel⟩
private def t960 : PLift (good checkTiny 960 960) := ⟨by unfold good; decide +kernel⟩
private def t1920 : PLift (good checkTiny 1920 960) := ⟨by unfold good; decide +kernel⟩
private def t2880 : PLift (good checkTiny 2880 960) := ⟨by unfold good; decide +kernel⟩
private theorem tiny_ok : good checkTiny 0 3840 := (join_good checkTiny 0 1920 1920 (join_good checkTiny 0 960 960 t0.down t960.down) (join_good checkTiny 1920 960 960 t1920.down t2880.down))
end

def fast (n : ℕ) : ℕ := if n < 3840 then tiny n else direct n

theorem fast_correct (n : ℕ) (hn : n ≤ 2386980) : fast n = Nat.primeCounting n := by
  rw [← direct_correct n hn, fast]
  split_ifs with h
  · exact beq_iff_eq.mp (of_good checkTiny tiny_ok h)
  · rfl

end SmallRanks

namespace ShortPeriod30030

open Finset

def cop (n : ℕ) : Bool := decide (n%2≠0 ∧ n%3≠0 ∧ n%5≠0 ∧ n%7≠0 ∧ n%11≠0 ∧ n%13≠0)

private def pop (x : ℕ) : ℕ :=
  let a := x - ((x >>> 1) &&& 0x5555555555555555)
  let b := (a &&& 0x3333333333333333) + ((a >>> 2) &&& 0x3333333333333333)
  let c := (b+(b >>> 4)) &&& 0x0f0f0f0f0f0f0f0f
  ((c*0x0101010101010101) >>> 56)%256

private def packet (i : ℕ) : ℕ := (if i < 7 then (if i < 3 then (if i < 1 then 0x17c808228220808a208017108200220a080288201648228200a00a288200159228800a08a080200014c2882020882882820013f0a20a00a2802802801328202082208282282012520808a08808220a201190808228028228a00010c800a28808228800a010108800820228a202000f58020828008a20a0800e7a28008028220a08a00dc208202282008088200d08808020a2020822800c4820220a00a00a28000b628228820a082088200ab0208a20200808828009f208a20008a280280009228a20a00a0080822008702208088288082200079a20808220828208a006d00a00a208282280200620a08208820028a000056208828808008a202004a08a28028020220a0003e88208282280208080031228800220a20a082002608028228800800a2001a8028208820a00a08000d800228a202088288000028208a20a08a0002 else (if i < 2 then 0x30728808200a20a000202fa8828228a00200a2002ec828208820a08a08802e0202202202088288202d40208a00808a2802802c7028a00208a20828202bc202208082288080202af0820a0822880822802a2a00a00a088282280029620808808020228a2028c0200828800208a20027ea08828028028820a027208a208282082208002660a288082202202080258228820228a00a00a024d08828020820208a002418820220a200088280236828208800a082200022928028a20a0820082021d8028220808a280080210220a20a002288082020328200a008288282201f78820a08a0082020801eba20208828028208001df20a08a28020008a001d30a00a2082802822001c5008a28808220a20a01ba08208828220800a001ad022882822882080801a1a08820228a000088019520028208a20a002201898008028a20a08820 else 0x48f8228028228a00a000482a20808228820a080047608820028a202088204680808208a20a08a28045c028028220a088208045020228200808a288004450020a202082280280438220800a00a288282042d08820a002088202204208a202088088282080413a20808a08028020a040620a00a208082282203fb0808828808220a0003eda08220828208a00a03e200228828028020a003d68a08800228a0020803ca828828008220208803bc28028020a20a08a203b1082022802080822803a6008220820a082088039a28208a00800a2802038f8228820200a088000381228a202088088282037600a20a08a200280003678a20808a20828228035c200808a20800220a034f00a08228828028a003440200a288082208200337a08a088202280202032a08028828208a20a0031e8a08020028a208080312a20028228020800a)) else (if i < 5 then (if i < 4 then 0x616a008088282288208060a08a08020228a202005ff0828008208820a0805f2828028008a20a00a05e620828208220008a205da8808220220a0820805cd820220a00a00a28805c128028820008a088205b60220a0020882082805aa208820a082280280059c28a20a08a008082205908220808a280082200583220a00028808228a057700a0082882022882056d0a08a00020208820055f208828828208220a055500a28020028a002005498a20828028220008053ba08808220a20a082052f288282288008002205228828228800a08a000517820228a200080280050b28008a20a00a280004fd8028a20a0882082804f1228220808820808204e400a20a082288202204d88200a00a2802022804cc800a08a08820008a04c020200828828200a204b40208a2802802882004a8a082008282202208049c08a08808220a2080 else 0x79f20208208820228a207940208808828200a200786808a28028028a208077c00a2080822820080076f8820808220a20a080763220828008a00a00a075628808228020a08a0074a8820228200208828073d828008a20208a280073120020a20a08a2002072582280208082288080719200a20a002088282070d28a00000a280282207028820a00a0880022006f3a20208828828208a06e820808a20028008a006da0a08a2082822822006cf808228800020a00a06c408228808028a002006b70a28828220020a0806ac8088202288202080069e28820208a20a08a006928028028820808a200686028208220800a288067a08220a2020802882066d8228a00a00a008280661200820a08a0882020656282200088288202006498a00a08a20028028063da202082208280202063020808a288082208206230a08228828228200) else (if i < 6 then 0x92a0a20208028828008091d820a08228008028a090f20a08a008282282209040808828008220a2008f7a00228800228a00a08eb00828028228820a008e08a00820208a2020008d2828828208220208a08c628020028a00a08a008bb0828020220008a2808ae808220a20808228808a228228800a002208208958228820a08208820088a028a200088280082087e08a20a00a280080208708220a088208282280865220808a20800200a085920a0822802822800084e0a00a288202088000841a00a08820028a202083408828828200a20a008288a08028020820a08081a220828228220808a080f08808220a008082208030028228a00a0022807f7808028820a08808807eb00228a202088208207de8208220a0882802807d1028220a08a20820207c628200808a280080207bb082020822882820007aca00a00a288282288 else 0xab0008a20208a2802800aa320820a08a20828200a9980208002288082200a8aa20208208828228a0a8000800a08028220820a740a00a08800228a200a67008828828208a00a0a5b08a20028008a20a00a4f82208280282208080a42a28800220a00a0820a3728828028200200820a298828220820a08a080a1e82022882020802800a1128208820a08a08020a068008a20800a2002809fa228220000a28808209ed20a20a080088282209e10a00a00a2082820809d4820808a08820228209ca00208820820208a009bd0a08228028028a2009b1208a20808220220809a508a28808220020a009988028828228a00a00098aa08820228820808a0980080202288202008209738808208a20a008280966028028a20208a208095a28208220808a0880094d8220220a082288200940228a00800a288280093528800208a0082022))) else (if i < 11 then (if i < 9 then (if i < 8 then 0xc3b20020a00a08a20820c2f8028220008a288080c22220a00a0822082820c1628800a00228828020c098820a08a088002280bfda2000882802820820bf120a00828008028a20be50a088208202282200bda808a20008200820a0bce08228828208200a00bc20a288202288002080bb5a08820028a2020880ba708828200a20a08a20b9c80280288208082200b90828228200808a0080b8408220a20808228020b778028a00a00a288080b6a228820a0880882020b5e28220208820828200b508a20a08a280200280b44220a08a2002022800b3900808a28808000a20b2e0200228828220a000b1f200a28828228820a0b1408208820220a20200b078808828208a208080af9a28028028a00a00a0aee20808228220808020ae28808020a20a082200ad5808208a00a00a2880ac828228020a08808820abc0228a00208828820 else 0xdc10808228220808a280db7800220200a0802880daa28028a00200a28820d9f0220820a08a080200d9222882020802882820d8608a20a00a08028020d798a20008a200282280d6d220800a08808220a0d5f20a08028828228a00d550800a208282088000d48a08a0082022822020d3e08028820008a00a00d318a28008028a202080d24a2082822022080880d1728808220820a08220d0a8820228a00a00a080cfe028228820808a0800cf320208a20200828800ce68208a202088280280cd8028a20a08a0082820ccc00220808a28808220cc002208082288202280cb3a00a00a2082802880ca820208208820020a20c9d02088288082088200c8fa08228028028220a0c8408800828228220800c788a28000220a20a000c6d228008228800a0080c6028828208820a00a00c540820208a202088280c47828208220a08a080) else (if i < 10 then 0xf4da20808200a20a0020f4028828228200200a20f338820228800a08a080f27820020a2020882880f1a28200a20808a28020f0e8028800a082208280f0322822080820880800ef720a20808228008220ee98a00a00a288082280edc020a08808820228a0ed020208820820208a20ec40a08a280280280200eb8a08a2082020820080ead00a28808020a20200ea08228828220a00a000e92a08828220820a0820e8708820228a20008800e7a8828208a00808a200e6e028028a20a0022080e6308028220808828800e558220a20a082208280e49208200a0082882820e3c28020a08a08820220e318a002088280280080e25820208a28028000a0e1820a00a20828228020e0d0008228808220a200e00a08208828220a0080df400a28028228820800de90a08800228a002080ddb820828208a20a0820dce20028008a20a08a2 else 0x10d408028828228a00a010c70a20828208820a0810bc208820028220208810af28800208a00a08a210a480280282202088201096828220220808a288108b00220820a0822802107e8228800a00a088281074208820800a080202106828a2020082880820105c8a20a08808028020104da20a08a208282082104120808a288082202010350a08220820228a001028a002288280288202101d08a08800220a202010108828828208020a081002028028028a20a08a0ff600820228220808a20feb8008220820a002280fdf808208a00a0082880fd228228820208a00820fc60208a202088088280fbb200220a08a2802000fae28a00808a20828020fa48200008a208082200f95a20a0822882802880f8900a00228808228820f7c0a08a088202282200f6f008828028208a20a0f6400a28000028a20a00f598820028228020808)) else (if i < 13 then (if i < 12 then 0x125e0a008288082288201250a08808820228a202124508820028208820a012398a28028008220a00122da20820228200008a122228808020a202082012148828220a00a00a281207828228820808208811fc20228a002088008211ef8208a2080822802811e2028a20a00a20808211d5282208088288082211ca0220a0802082820811bda00a00a28820228011b120a08a080202288011a50208828828008a201199200a28028020a202118d08a208282280208011808208808220a20a081173208828228a00800a116728028228800a00a0115c0800228a20208028114f828008a20a08a200114208008a20a08a208211368228220808828800112a220a00a082288200111d28a00200a280282211110820a08a088202081105820200028828208a10f820208a08028028a210ee0808a0002822022010e1800a28808220a208 else 0x13e5820008a08020228a13db20200808808200a213ce0a08828028028a2013c2808a20828208200813b608a20808220220a013aa8228820028a00a00139ca28808028820208a1391088202202202088213838828208820a082281378020028a20a08a000136c28228020808a280013608200a20a002288081353228a002008288282134728820a08a0082020133a0a20208828828208132d220808a28020028a132000a08a208280282213160008228808020a201308a08228808228800a12fc00228828228020a012f08808820228a2000812e3828020208a20a00a12d728008028820a088212cc0828208220800a2012c0808200a20208228812b328228200a00a088212a80220800a08a08820129b028a200088288282129000a00a08a200280212838820a082208280281276220808a08808220a126a2080822802822820) else (if i < 14 then 0x157228a202080088280015658a20808a280080281557a20a00a208082282154a20808828808220a2153f0a08220820208a001531a00a28028228020a152608a08820208a0020151a0828828008a20208150ba28028020a20a08a1501008282200208082214f58808220a2080820814e9828228a00800a20014dd28228820a002088014d10028a2020882880814c4208a20a08a20028014b708220a088208282214ab8220808a28800220149ea00a082280280288149300200a288282008214870a00a088202288201479208028828208a20a146e08a08028020a208014628a200282282208001455a28808220a00a080144820828228a00a0022143c0828008820a08a0814308002282202088288142520208200a088280214188028a20208a20820140c220220808a28008213ff20820a082288282013f18a00a00a08828228 else 0x167f0000000000002000167028828228820a08a016638820228a200088281657028208820a00a280164c08008a20a008208216408228220008a208081633200a20a082088282162720200a00a2882022161c8800808a088200281610a00208820828200a160320a082280280288215f70a0822080822822015eb808a08808220220815df08028028228a00a015d20a28800228820a0815c7808020228820208815b920828208a20a00a215ad8028028220208a2015a1820228200808a088159508020a202082288215888220a00800a28828157d228800a082008202))))
private def withinPeriod (n : ℕ) : ℕ :=
  let word := (packet (n/2048) >>> (80*((n%2048)/64)))%(2^80)
  (word >>> 64)+pop (word%(2^(n%64+1)))

def wheel (n : ℕ) : ℕ := (n/30030)*5760+withinPeriod (n%30030)
private def check (r : ℕ) : Bool :=
  wheel (r+1) == wheel r + (if cop (r+1) then 1 else 0)

private def valid (lo len : ℕ) : Prop := (List.range' lo len).all check=true
private theorem glue {lo a b : ℕ} (u : valid lo a) (v : valid (lo+a) b) : valid lo (a+b) := by
  unfold valid at *
  rw [← List.range'_append_1,List.all_append,u,v]
  rfl

private theorem halve (lo n : ℕ) (h : valid lo (n/2))
    (k : valid (lo+n/2) (n-n/2)) : valid lo n := by
  simpa only [show n/2+(n-n/2)=n by omega] using glue h k
private def covered (lo hi : ℕ) : Prop := ∀ j, lo≤j → j < hi → check j=true
private theorem checked {lo hi : ℕ} (h : valid lo (hi-lo)) : covered lo hi := by
  intro j lower upper
  exact List.all_eq_true.mp h j (List.mem_range'_1.mpr ⟨lower,by omega⟩)
private theorem joinCoverage {lo mid hi : ℕ} (l : covered lo mid) (r : covered mid hi) :
    covered lo hi := by
  intro j lower upper
  by_cases h : j < mid
  · exact l j lower h
  · exact r j (by omega) upper

private theorem c0 : covered 0 938 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c938 : covered 938 1876 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c1876 : covered 1876 2814 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c2814 : covered 2814 3753 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c3753 : covered 3753 4691 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c4691 : covered 4691 5630 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c5630 : covered 5630 6568 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c6568 : covered 6568 7507 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c7507 : covered 7507 8445 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c8445 : covered 8445 9384 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c9384 : covered 9384 10322 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c10322 : covered 10322 11261 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c11261 : covered 11261 12199 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c12199 : covered 12199 13138 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c13138 : covered 13138 14076 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c14076 : covered 14076 15015 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c15015 : covered 15015 15953 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c15953 : covered 15953 16891 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c16891 : covered 16891 17829 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c17829 : covered 17829 18768 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c18768 : covered 18768 19706 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c19706 : covered 19706 20645 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c20645 : covered 20645 21583 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c21583 : covered 21583 22522 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c22522 : covered 22522 23460 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c23460 : covered 23460 24399 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c24399 : covered 24399 25337 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c25337 : covered 25337 26276 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c26276 : covered 26276 27214 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c27214 : covered 27214 28153 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c28153 : covered 28153 29091 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c29091 : covered 29091 30030 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

set_option maxRecDepth 16000 in
private theorem allrows : covered 0 30030 := (joinCoverage (joinCoverage (joinCoverage (joinCoverage (joinCoverage c0 c938) (joinCoverage c1876 c2814)) (joinCoverage (joinCoverage c3753 c4691) (joinCoverage c5630 c6568))) (joinCoverage (joinCoverage (joinCoverage c7507 c8445) (joinCoverage c9384 c10322)) (joinCoverage (joinCoverage c11261 c12199) (joinCoverage c13138 c14076)))) (joinCoverage (joinCoverage (joinCoverage (joinCoverage c15015 c15953) (joinCoverage c16891 c17829)) (joinCoverage (joinCoverage c18768 c19706) (joinCoverage c20645 c21583))) (joinCoverage (joinCoverage (joinCoverage c22522 c23460) (joinCoverage c24399 c25337)) (joinCoverage (joinCoverage c26276 c27214) (joinCoverage c28153 c29091)))))

private theorem wheel_shift (q r : ℕ) : wheel (30030*q+r)=q*5760+wheel r := by
  simp [wheel,Nat.mul_add_div (by decide : 0<30030),Nat.add_mul,Nat.add_assoc]

private theorem cop_shift (q r : ℕ) : cop (30030*q+r)=cop r := by
  have m2 : (30030*q+r)%2 = r%2 := by rw [show 30030*q=2*(15015*q) by ring,Nat.mul_add_mod]
  have m3 : (30030*q+r)%3 = r%3 := by rw [show 30030*q=3*(10010*q) by ring,Nat.mul_add_mod]
  have m5 : (30030*q+r)%5 = r%5 := by rw [show 30030*q=5*(6006*q) by ring,Nat.mul_add_mod]
  have m7 : (30030*q+r)%7 = r%7 := by rw [show 30030*q=7*(4290*q) by ring,Nat.mul_add_mod]
  have m11 : (30030*q+r)%11 = r%11 := by rw [show 30030*q=11*(2730*q) by ring,Nat.mul_add_mod]
  have m13 : (30030*q+r)%13 = r%13 := by rw [show 30030*q=13*(2310*q) by ring,Nat.mul_add_mod]
  simp only [cop,m2,m3,m5,m7,m11,m13]

theorem wheel_succ (t : ℕ) :
    wheel (t+1)=wheel t+(if cop (t+1) then 1 else 0) := by
  let r := t%30030
  let q := t/30030
  have split : t=30030*q+r := (Nat.div_add_mod t 30030).symm
  have item := allrows r (Nat.zero_le _) (Nat.mod_lt t (by decide))
  have step : wheel (r+1)=wheel r+(if cop (r+1) then 1 else 0) := beq_iff_eq.mp item
  rw [split,Nat.add_assoc,wheel_shift,wheel_shift,cop_shift,step,Nat.add_assoc]

private theorem cop_iff (n : ℕ) : cop n=true ↔ ∀ p ∈ Nat.primesLE 13, ¬ p ∣ n := by
  have ps : Nat.primesLE 13 = ({2,3,5,7,11,13} : Finset ℕ) := by decide +kernel
  rw [ps]
  simp [cop,Nat.dvd_iff_mod_eq_zero]

theorem count_rough (t : ℕ) :
    ((Icc 1 t).filter (fun n => ∀ p ∈ Nat.primesLE 13, ¬ p ∣ n)).card = wheel t := by
  induction t with
  | zero => decide +kernel
  | succ n ih =>
    have interval : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext k
      simp only [mem_Icc,mem_insert]
      omega
    have fresh : n+1 ∉ Icc 1 n := by simp
    rw [interval,Finset.filter_insert,wheel_succ,←ih]
    by_cases hp : ∀ p ∈ Nat.primesLE 13, ¬p ∣ n+1
    · rw [if_pos hp,(cop_iff _).mpr hp]
      exact Finset.card_insert_of_notMem (fun mem => fresh (Finset.mem_filter.mp mem).1)
    · have no : cop (n+1)=false := Bool.eq_false_iff.mpr (mt (cop_iff _).mp hp)
      rw [if_neg hp,no]
      simp

end ShortPeriod30030


/- The Legendre and Meissel identities below are the public Physbuzz reduction
for OEIS A247824, itself crediting Daniel Veljjanoski and rleshner. The numerical proof below certifies one of the residual ranks. -/
open Finset
namespace CountAnchor

lemma legendre {ps : List ℕ} (hsort : ps.Pairwise (· > ·)) (hprime : ∀ p ∈ ps, Nat.Prime p)
    (hcomp : ∀ p ∈ ps, ∀ q, Nat.Prime q → q < p → q ∈ ps) (x : ℕ) :
    ps.foldr (fun (p : ℕ) (f : ℕ → ℕ) (t : ℕ) => if t < p then (if t = 0 then 0 else 1) else f t - f (t / p)) id x =
      ((Icc 1 x).filter (fun n => ∀ p ∈ ps, ¬ p ∣ n)).card := by
  let sieveSet (ps : List ℕ) (x : ℕ) := (Icc 1 x).filter (fun n => ∀ p ∈ ps, ¬ p ∣ n)
  have mem_sieveSet {ps : List ℕ} {x n : ℕ} :
      n ∈ sieveSet ps x ↔ (1 ≤ n ∧ n ≤ x) ∧ ∀ p ∈ ps, ¬ p ∣ n := by
    simp [sieveSet]

  have sieveSet_nil (x : ℕ) : sieveSet [] x = Finset.Icc 1 x := by
    ext n; simp [sieveSet]

  /- Legendre's recursion step. -/
  have card_sieveSet_cons {p : ℕ} {ps : List ℕ} (hp : p.Prime) (hps : ∀ q ∈ ps, q.Prime ∧ q ≠ p)
      (x : ℕ) :
      (sieveSet (p :: ps) x).card = (sieveSet ps x).card - (sieveSet ps (x / p)).card := by
    have hsplit : sieveSet (p :: ps) x = (sieveSet ps x).filter (fun n => ¬ p ∣ n) := by
      ext n; simp [sieveSet, List.mem_cons]; tauto
    have himage : (sieveSet ps x).filter (fun n => p ∣ n) = (sieveSet ps (x / p)).image (p * ·) := by
      ext n
      simp only [Finset.mem_filter, mem_sieveSet, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨h1, hx⟩, hq⟩, ⟨m, rfl⟩⟩
        refine ⟨m, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
        · rcases Nat.eq_zero_or_pos m with rfl | hm
          · simp at h1
          · exact hm
        · exact (Nat.le_div_iff_mul_le hp.pos).2 (by rw [mul_comm]; exact hx)
        · intro q hq' hdvd
          exact hq q hq' (dvd_mul_of_dvd_right hdvd p)
      · rintro ⟨m, ⟨⟨h1, hm⟩, hq⟩, rfl⟩
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, dvd_mul_right p m⟩
        · exact Nat.one_le_iff_ne_zero.2 (mul_ne_zero hp.ne_zero (by omega))
        · rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).1 hm
        · intro q hq' hdvd
          obtain ⟨hqp, hqne⟩ := hps q hq'
          rcases (Nat.Prime.dvd_mul hqp).1 hdvd with h | h
          · exact hqne ((Nat.prime_dvd_prime_iff_eq hqp hp).1 h)
          · exact hq q hq' h
    have hcard := Finset.card_filter_add_card_filter_not (s := sieveSet ps x) (fun n => p ∣ n)
    rw [himage, Finset.card_image_of_injective _ (mul_right_injective₀ hp.ne_zero)] at hcard
    rw [hsplit]
    omega

  /- Pruning: below `p`, only `1` survives the sieve by all primes less than `p`. -/
  have card_sieveSet_of_lt {p : ℕ} {ps : List ℕ} (hps : ∀ q ∈ ps, q.Prime)
      (hcomplete : ∀ q, q.Prime → q < p → q ∈ ps) {x : ℕ} (hx : x < p) :
      (sieveSet (p :: ps) x).card = if x = 0 then 0 else 1 := by
    split_ifs with h0
    · subst h0; simp [sieveSet]
    · have : sieveSet (p :: ps) x = {1} := by
        ext n
        simp only [mem_sieveSet, Finset.mem_singleton, List.mem_cons, forall_eq_or_imp]
        constructor
        · rintro ⟨⟨h1, hnx⟩, -, hq⟩
          by_contra hne
          have hn1 : n ≠ 1 := hne
          have hmf := Nat.minFac_prime hn1
          have hlt : Nat.minFac n < p := lt_of_le_of_lt (Nat.minFac_le (by omega)) (by omega)
          exact hq _ (hcomplete _ hmf hlt) (Nat.minFac_dvd n)
        · rintro rfl
          refine ⟨⟨le_rfl, by omega⟩, ?_, ?_⟩
          · intro h
            have := Nat.le_of_dvd one_pos h
            omega
          · intro q hq; exact Nat.Prime.not_dvd_one (hps q hq)
      rw [this, Finset.card_singleton]

  change _ = (sieveSet ps x).card
  induction ps generalizing x with
  | nil => simp [sieveSet_nil]
  | cons p ps ih =>
    obtain ⟨hgt,hs⟩ := List.pairwise_cons.mp hsort
    have hp := hprime p List.mem_cons_self
    have hq (q) (hq : q ∈ ps) := hprime q (List.mem_cons_of_mem p hq)
    have hc (q) (h : q.Prime) (lt : q < p) : q ∈ ps := by
      rcases List.mem_cons.mp (hcomp p List.mem_cons_self q h lt) with eq | hm
      · omega
      · exact hm
    have closed (r) (hr : r ∈ ps) (q) (h : q.Prime) (lt : q < r) := hc q h (lt.trans (hgt r hr))
    simp only [List.foldr_cons]
    split_ifs with lt zero
    · rw [card_sieveSet_of_lt hq hc lt, if_pos zero]
    · rw [card_sieveSet_of_lt hq hc lt, if_neg zero]
    · rw [card_sieveSet_cons hp (fun q h => ⟨hq q h, (hgt q h).ne⟩), ih hs hq closed, ih hs hq closed]

lemma legendre_range (y x : ℕ) :
    (((List.range (y+1)).filter (fun p => decide p.Prime)).reverse.foldr
      (fun (p : ℕ) (f : ℕ → ℕ) (t : ℕ) => if t < p then (if t = 0 then 0 else 1) else f t - f (t / p)) id x) =
    ((Icc 1 x).filter (fun n => ∀ p ∈ Nat.primesLE y, ¬ p ∣ n)).card := by
  let ps := ((List.range (y+1)).filter (fun p => decide p.Prime)).reverse
  have mem (p : ℕ) : p ∈ ps ↔ p ∈ Nat.primesLE y := by simp [ps, Nat.mem_primesLE]
  have hsort : ps.Pairwise (· > ·) := by
    apply List.pairwise_reverse.mpr
    exact List.pairwise_lt_range.filter _
  have e := legendre hsort (fun p hp => Nat.prime_of_mem_primesLE ((mem p).mp hp))
    (fun p hp q hq hlt => (mem q).mpr (Nat.mem_primesLE.mpr ⟨hlt.le.trans (Nat.le_of_mem_primesLE ((mem p).mp hp)), hq⟩)) x
  convert e using 1
  congr 1
  ext n
  simp only [mem_filter, mem_Icc, mem]

/-- At a cube-root cutoff, every surviving composite has exactly two prime factors,
with multiplicity. Sorting the factors makes this parametrization injective. -/
lemma meissel {x y z : ℕ} (hx : 1 ≤ x) (hy : y ≤ x) (cube : x < (y+1)^3)
    (sq : x < (z+1)^2) :
    ((Icc 1 x).filter (fun n => ∀ p ∈ Nat.primesLE y, ¬ p ∣ n)).card +
      (Nat.primesLE y).card = 1 + (Nat.primesLE x).card +
      ∑ p ∈ (Nat.primesLE z).filter (y < ·), ((Nat.primesLE (x/p)).filter (p ≤ ·)).card := by
  classical
  let R := (Icc 1 x).filter (fun n => ∀ p ∈ Nat.primesLE y, ¬ p ∣ n)
  let T := R.filter (fun n => n ≠ 1 ∧ ¬n.Prime)
  let B := (Nat.primesLE z).filter (y < ·)
  let Q (p : ℕ) := (Nat.primesLE (x/p)).filter (p ≤ ·)
  have memR (n) : n ∈ R ↔ (1 ≤ n ∧ n ≤ x) ∧ ∀ p ∈ Nat.primesLE y, ¬ p ∣ n := by simp [R]
  have memT (n) : n ∈ T ↔ n ∈ R ∧ n ≠ 1 ∧ ¬n.Prime := by simp [T]
  have memB (p) : p ∈ B ↔ (p ≤ z ∧ p.Prime) ∧ y < p := by simp [B, Nat.mem_primesLE]
  have memQ (p q) : q ∈ Q p ↔ (q ≤ x/p ∧ q.Prime) ∧ p ≤ q := by simp [Q, Nat.mem_primesLE]
  have least {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p ≤ q) : (p*q).minFac = p := by
    have hn : p*q ≠ 1 := by have := hp.two_le; have := hq.two_le; nlinarith
    have hm := Nat.minFac_prime hn
    apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q))
    rcases hm.dvd_mul.mp (Nat.minFac_dvd (p*q)) with a | b
    · exact ((Nat.prime_dvd_prime_iff_eq hm hp).mp a).symm.le
    · exact pq.trans_eq ((Nat.prime_dvd_prime_iff_eq hm hq).mp b).symm
  have pair : (B.sigma Q).card = T.card := by
    apply card_bij (fun a _ => a.1 * a.2)
    · intro ⟨p,q⟩ h
      obtain ⟨hb,hq⟩ := mem_sigma.mp h
      obtain ⟨⟨_,pp⟩,yp⟩ := (memB p).mp hb
      obtain ⟨⟨ub,qp⟩,ord⟩ := (memQ p q).mp hq
      have pos := Nat.mul_pos pp.pos qp.pos
      have bound : p*q ≤ x := by simpa [mul_comm] using (Nat.le_div_iff_mul_le pp.pos).mp ub
      apply (memT _).mpr
      refine ⟨(memR _).mpr ⟨⟨pos,bound⟩, ?_⟩, ?_, ?_⟩
      · intro r hr hd
        obtain ⟨ry,rp⟩ := Nat.mem_primesLE.mp hr
        rcases rp.dvd_mul.mp hd with a | b
        · have := (Nat.prime_dvd_prime_iff_eq rp pp).mp a; omega
        · have := (Nat.prime_dvd_prime_iff_eq rp qp).mp b; omega
      · have := pp.two_le; have := qp.two_le; dsimp; nlinarith
      · intro prime
        have := (Nat.prime_dvd_prime_iff_eq pp prime).mp (dvd_mul_right p q)
        have := pp.two_le; have := qp.two_le; dsimp at *; nlinarith
    · intro ⟨p,q⟩ ha ⟨r,s⟩ hb eq
      obtain ⟨ha,hq⟩ := mem_sigma.mp ha
      obtain ⟨hb,hs⟩ := mem_sigma.mp hb
      obtain ⟨⟨_,pp⟩,_⟩ := (memB p).mp ha
      obtain ⟨⟨_,rp⟩,_⟩ := (memB r).mp hb
      obtain ⟨⟨_,qp⟩,a⟩ := (memQ p q).mp hq
      obtain ⟨⟨_,sp⟩,b⟩ := (memQ r s).mp hs
      change p*q=r*s at eq
      have same := (least pp qp a).symm.trans ((congrArg Nat.minFac eq).trans (least rp sp b))
      subst r
      obtain rfl := Nat.eq_of_mul_eq_mul_left pp.pos eq
      rfl
    · intro n hn
      obtain ⟨hr,ne,np⟩ := (memT n).mp hn
      obtain ⟨⟨pos,bound⟩,rough⟩ := (memR n).mp hr
      let p := n.minFac
      let q := n / p
      have pp : p.Prime := Nat.minFac_prime ne
      have product : p*q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have ord : p ≤ q := Nat.minFac_le_div pos np
      have yp : y < p := by
        by_contra! h
        exact rough _ (Nat.mem_primesLE.mpr ⟨h,pp⟩) (Nat.minFac_dvd n)
      have qp : q.Prime := by
        by_contra hq
        have qpos : 0 < q := pp.pos.trans_le ord
        have qq := Nat.minFac_sq_le_self qpos hq
        have qne : q ≠ 1 := by have := pp.two_le; omega
        have rprime := Nat.minFac_prime qne
        have yr : y < q.minFac := by
          by_contra! h
          apply rough _ (Nat.mem_primesLE.mpr ⟨h,rprime⟩)
          rw [← product]
          exact dvd_mul_of_dvd_right (Nat.minFac_dvd q) _
        have b := Nat.mul_le_mul (show y+1 ≤ p by omega)
          (le_trans (Nat.pow_le_pow_left (show y+1 ≤ q.minFac by omega) 2) qq)
        nlinarith only [product,b,bound,cube]
      have pz : p ≤ z := by
        by_contra! h
        have a := Nat.mul_le_mul (show z+1≤p by omega) (show z+1≤q by omega)
        nlinarith only [product,a,sq,bound]
      refine ⟨⟨p,q⟩, mem_sigma.mpr ⟨(memB _).mpr ⟨⟨pz,pp⟩,yp⟩,
        (memQ _ _).mpr ⟨⟨(Nat.le_div_iff_mul_le pp.pos).mpr ?_,qp⟩,ord⟩⟩, product⟩
      simpa [mul_comm,product] using (product.le.trans bound)
  have primepart : R.filter Nat.Prime = (Nat.primesLE x).filter (fun n => ¬ n ≤ y) := by
    ext n
    simp only [mem_filter,memR,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨⟨_,ub⟩,r⟩,np⟩
      exact ⟨⟨ub,np⟩,fun h => r n ⟨h,np⟩ (dvd_refl n)⟩
    · rintro ⟨⟨ub,np⟩,gt⟩
      refine ⟨⟨⟨np.one_le,ub⟩,fun p hp hd => ?_⟩, np⟩
      exact gt (((Nat.prime_dvd_prime_iff_eq hp.2 np).mp hd) ▸ hp.1)
  have low : (Nat.primesLE x).filter (· ≤ y) = Nat.primesLE y := by
    ext n
    simp only [mem_filter,Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans hy,h.2⟩,h.1⟩⟩
  have other : R.filter (fun n => ¬n.Prime) = insert 1 T := by
    ext n
    simp only [mem_filter,mem_insert,memT]
    constructor
    · rintro ⟨hr,hp⟩; by_cases h : n=1
      · exact Or.inl h
      · exact Or.inr ⟨hr,h,hp⟩
    · rintro (rfl | ⟨hr,_,hp⟩)
      · exact ⟨(memR _).mpr ⟨⟨le_rfl,hx⟩,fun p hp => (Nat.prime_of_mem_primesLE hp).not_dvd_one⟩,Nat.not_prime_one⟩
      · exact ⟨hr,hp⟩
  have one : 1 ∉ T := fun h => ((memT 1).mp h).2.1 rfl
  have v := card_filter_add_card_filter_not (s:=R) Nat.Prime
  have w := card_filter_add_card_filter_not (s:=Nat.primesLE x) (· ≤ y)
  rw [primepart,other,card_insert_of_notMem one] at v
  rw [low] at w
  rw [card_sigma] at pair
  change R.card + _ = 1 + _ + ∑ p ∈ B, (Q p).card
  omega

/-- Interval subtraction evaluates each row of the semiprime count using only ordinary prime counts. -/
lemma prime_row {p t : ℕ} (pos : 0 < p) (le : p ≤ t) :
    ((Nat.primesLE t).filter (p ≤ ·)).card = Nat.primeCounting t - Nat.primeCounting (p-1) := by
  have eq : (Nat.primesLE t).filter (fun n => ¬p ≤ n) = Nat.primesLE (p-1) := by
    ext n
    simp only [mem_filter,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_,pr⟩,lt⟩; exact ⟨by omega,pr⟩
    · rintro ⟨ub,pr⟩; exact ⟨⟨by omega,pr⟩,by omega⟩
  have h := card_filter_add_card_filter_not (s:=Nat.primesLE t) (p ≤ ·)
  rw [eq, Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at h
  omega

lemma rank_of_parts {x y z a b r : ℕ} (hx : 1 ≤ x) (hy : y ≤ x) (cube : x < (y+1)^3)
    (sq : x < (z+1)^2) (zs : z*z ≤ x)
    (sieved : (((List.range (y+1)).filter (fun p => decide p.Prime)).reverse.foldr
      (fun (p : ℕ) (f : ℕ → ℕ) (t : ℕ) => if t < p then (if t = 0 then 0 else 1) else f t - f (t / p)) id x) +
      (Nat.primesLE y).card = a)
    (pairs : (∑ p ∈ (Nat.primesLE z).filter (y < ·), (Nat.primeCounting (x/p) - Nat.primeCounting (p-1))) = b)
    (result : 1+r+b = a) : Nat.primeCounting x = r := by
  have e := meissel hx hy cube sq
  have row (p : ℕ) (hp : p ∈ (Nat.primesLE z).filter (y < ·)) := by
    have bound := Nat.le_of_mem_primesLE (mem_filter.mp hp).1
    have pos := (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).pos
    exact prime_row pos ((Nat.le_div_iff_mul_le pos).mpr ((Nat.mul_le_mul bound bound).trans zs))
  rw [legendre_range] at sieved
  rw [sum_congr rfl row, pairs, Nat.primesLE_card_eq_primeCounting x] at e
  omega

def advance (p : ℕ) (f : ℕ → ℕ) (x : ℕ) :=
  if x < p then (if x=0 then 0 else 1) else f x - f (x/p)

private def evalPhi (table : ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [], t => t
  | p :: ps, t => if p=13 then ShortPeriod30030.wheel t else if t < p then (if t=0 then 0 else 1) else
      if t < (p+1)^2 then 1 + table t - table p else
        evalPhi table ps t - evalPhi table ps (t/p)

private theorem square_cut {p t : ℕ} (hp : 0 < p) (pt : p ≤ t) (square : t < (p+1)^2) :
    (((List.range (p+1)).filter (fun n => decide n.Prime)).reverse.foldr advance id) t +
      Nat.primeCounting p = 1 + Nat.primeCounting t := by
  have cube : t < (p+1)^3 :=
    lt_of_lt_of_le square (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3))
  have empty : (Nat.primesLE p).filter (p < ·) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    exact (not_lt_of_ge (Nat.le_of_mem_primesLE (Finset.mem_filter.mp hn).1))
      (Finset.mem_filter.mp hn).2
  have h := meissel (x:=t) (y:=p) (z:=p) (by omega) pt cube square
  simp only [empty,Finset.sum_empty,Nat.add_zero,Nat.primesLE_card_eq_primeCounting] at h
  rw [←legendre_range] at h
  exact h

private theorem refine_row {bound p : ℕ} (tab : ℕ → ℕ) (ok : ∀ t, t ≤ bound → tab t = Nat.primeCounting t)
    (ps : List ℕ) (lst : ((List.range (p+1)).filter (fun n => decide n.Prime)).reverse = p::ps)
    (prev : ∀ t, ps.foldr advance id t = evalPhi tab ps t)
    (pos : 0 < p) (cap : (p+1)^2 ≤ bound+1) : ∀ t,
    (p::ps).foldr advance id t = evalPhi tab (p::ps) t := by
  intro t
  by_cases hbase : p=13
  · subst p
    have val : (13::ps).foldr advance id t = ShortPeriod30030.wheel t := by
      rw [←lst]
      exact (legendre_range 13 t).trans (ShortPeriod30030.count_rough t)
    simpa [evalPhi] using val
  by_cases sm : t < p
  · simp [List.foldr_cons,advance,evalPhi,hbase,sm]
  · by_cases short : t < (p+1)^2
    · have h := square_cut pos (by omega : p ≤ t) short
      rw [lst] at h
      rw [evalPhi,if_neg hbase,if_neg sm,if_pos short,ok t (by omega),ok p (by omega)]
      omega
    · simp only [List.foldr_cons,advance,evalPhi,if_neg hbase,if_neg sm,if_neg short,prev]

private theorem eval_delta (tab : ℕ → ℕ) (ps : List ℕ) (p n q old dec ans : ℕ)
    (notWheel : p≠13) (le : p ≤ n) (sq : (p+1)^2 ≤ n) (div : n/p = q)
    (base : evalPhi tab ps n = old) (cut : evalPhi tab ps q = dec) (sub : old-dec=ans) :
    evalPhi tab (p::ps) n = ans := by
  rw [evalPhi,if_neg notWheel,if_neg (not_lt.mpr le),if_neg (not_lt.mpr sq),div,base,cut,sub]

private theorem assemble {x y z a b r : ℕ} (hx : 1 ≤ x) (hy : y ≤ x) (cube : x < (y+1)^3)
    (sq : x < (z+1)^2) (zs : z*z ≤ x)
    (sieved : (((List.range (y+1)).filter (fun p => decide p.Prime)).reverse.foldr advance id x) +
      (Nat.primesLE y).card = a)
    (rows : (∑ p ∈ (Nat.primesLE z).filter (y < ·), (Nat.primeCounting (x/p) - Nat.primeCounting (p-1))) = b)
    (total : 1+r+b=a) : Nat.primeCounting x=r := by
  exact rank_of_parts hx hy cube sq zs sieved rows total

private theorem agree_range {bound : ℕ} (table : ℕ → ℕ)
    (ok : ∀ t, t ≤ bound → table t = Nat.primeCounting t)
    (y : ℕ) (cap : (y+1)^2 ≤ bound+1) :
    ∀ t, (((List.range (y+1)).filter (fun p => decide p.Prime)).reverse.foldr advance id) t =
      evalPhi table ((List.range (y+1)).filter (fun p => decide p.Prime)).reverse t := by
  induction y with
  | zero => simp [List.range_succ,evalPhi]
  | succ n ih =>
    have c : (n+1)^2 ≤ bound+1 :=
      le_trans (Nat.pow_le_pow_left (by omega : n+1 ≤ n+1+1) 2) cap
    by_cases hp : (n+1).Prime
    · have row : ((List.range (n+1+1)).filter (fun p => decide p.Prime)).reverse =
          (n+1) :: ((List.range (n+1)).filter (fun p => decide p.Prime)).reverse := by
        rw [List.range_succ (n:=n+1),List.filter_append,List.reverse_append]
        simp [hp]
      rw [row]
      exact refine_row table ok _ row (ih c) (by omega) cap
    · have row : ((List.range (n+1+1)).filter (fun p => decide p.Prime)).reverse =
          ((List.range (n+1)).filter (fun p => decide p.Prime)).reverse := by
        rw [List.range_succ (n:=n+1),List.filter_append,List.reverse_append]
        simp [hp]
      rw [row]
      exact ih c

private def contribution (x y : ℕ) (tab : ℕ → ℕ) (prime : ℕ → Bool) (p : ℕ) : ℕ :=
  if y < p then if prime p then tab (x/p) - tab (p-1) else 0 else 0

private def blockSum (f : ℕ → ℕ) (lo len val : ℕ) : Prop :=
  ((List.range' lo len).map f).sum = val

private theorem join_sums (f : ℕ → ℕ) {lo a b u v : ℕ}
    (h : blockSum f lo a u) (k : blockSum f (lo+a) b v) :
    blockSum f lo (a+b) (u+v) := by
  unfold blockSum at *
  rw [← List.range'_append_1,List.map_append,List.sum_append,h,k]

private theorem right_from_blocks {x y z b value : ℕ} (tab : ℕ → ℕ) (prime : ℕ → Bool)
    (ok : ∀ n, n≤b → tab n = Nat.primeCounting n)
    (prime_ok : ∀ n, n≤b → (prime n=true ↔ n.Prime))
    (hz : z≤b) (hq : x/(y+1)≤b)
    (result : blockSum (contribution x y tab prime) 0 (z+1) value) :
    (∑ p ∈ (Nat.primesLE z).filter (y < ·),
      (Nat.primeCounting (x/p) - Nat.primeCounting (p-1))) = value := by
  have same : (Nat.primesLE z).filter (y<·) =
      (Finset.range (z+1)).filter (fun p => y<p ∧ p.Prime) := by
    ext p
    simp only [Finset.mem_filter,Nat.mem_primesLE,Finset.mem_range,Nat.lt_succ_iff]
    tauto
  rw [same,Finset.sum_filter]
  calc
    _ = ∑ p ∈ Finset.range (z+1), contribution x y tab prime p := by
      apply Finset.sum_congr rfl
      intro p member
      have pb : p≤b := by have := Finset.mem_range.mp member; omega
      by_cases large : y<p
      · by_cases hp : p.Prime
        · have ub : x/p ≤ x/(y+1) := Nat.div_le_div_left (show y+1≤p by omega) (by omega)
          simp [contribution,large,hp,(prime_ok p pb).mpr hp,ok _ (le_trans ub hq),ok _ (by omega : p-1≤b)]
        · have no : prime p=false := Bool.eq_false_iff.mpr (mt (prime_ok p pb).mp hp)
          simp [contribution,large,hp,no]
      · simp [contribution,large]
    _ = ((List.range (z+1)).map (contribution x y tab prime)).sum := by
      have rng : Finset.range (z+1) = (List.range (z+1)).toFinset := by ext p; simp
      rw [rng]
      exact List.sum_toFinset (contribution x y tab prime) (List.nodup_range (n:=z+1))
    _ = value := by
      rw [List.range_eq_range']
      exact result


private abbrev tab := SmallRanks.fast
private abbrev F := evalPhi tab

private abbrev prime := SmallRanks.prime
private theorem prime_ok (n : ℕ) (hn : n≤2386980) : prime n=true ↔ n.Prime := SmallRanks.prime_ok n hn


private abbrev bigX := 1396184218

private theorem takeStep {ps : List ℕ} {p val cut : ℕ}
    (hp : p ≤ 1118 ∧ p ≠ 13) (base : F ps bigX = val) (part : F ps (bigX/p) = cut) :
    F (p::ps) bigX = val-cut := by
  apply eval_delta tab ps p bigX (bigX/p) val cut (val-cut) hp.2 (by unfold bigX; omega) ?_ rfl base part rfl
  exact (Nat.pow_le_pow_left (by omega : p+1 ≤ 1119) 2).trans (by decide)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
section
private structure PhiRow where
  ps : List ℕ
  value : ℕ
  verified : F ps bigX = value

private def advanceRow (r : PhiRow) (p cut : ℕ) (h : F r.ps (bigX/p) = cut)
    (hp : p ≤ 1118 ∧ p ≠ 13 := by decide) : PhiRow :=
  ⟨p::r.ps, r.value-cut, takeStep hp r.verified h⟩

private def r0 : PhiRow := ⟨[], bigX, rfl⟩
private def r1 := advanceRow r0 2 698092109 (by decide +kernel)
private def r2 := advanceRow r1 3 232697370 (by decide +kernel)
private def r3 := advanceRow r2 5 93078948 (by decide +kernel)
private def r4 := advanceRow r3 7 53187970 (by decide +kernel)
private def r5 := advanceRow r4 11 29011620 (by decide +kernel)
private def r6 : PhiRow := ⟨13::r5.ps, 267799571, by decide +kernel⟩
private def r7 := advanceRow r6 17 15752917 (by decide +kernel)
private def r8 := advanceRow r7 19 13265615 (by decide +kernel)
private def r9 := advanceRow r8 23 10381785 (by decide +kernel)
private def r10 := advanceRow r9 29 7875838 (by decide +kernel)
private def r11 := advanceRow r10 31 7113656 (by decide +kernel)
private def r12 := advanceRow r11 37 5767840 (by decide +kernel)
private def r13 := advanceRow r12 41 5064460 (by decide +kernel)
private def r14 := advanceRow r13 43 4711130 (by decide +kernel)
private def r15 := advanceRow r14 47 4209947 (by decide +kernel)
private def r16 := advanceRow r15 53 3653852 (by decide +kernel)
private def r17 := advanceRow r16 59 3220267 (by decide +kernel)
private def r18 := advanceRow r17 61 3061773 (by decide +kernel)
private def r19 := advanceRow r18 67 2741727 (by decide +kernel)
private def r20 := advanceRow r19 71 2548530 (by decide +kernel)
private def r21 := advanceRow r20 73 2443692 (by decide +kernel)
private def r22 := advanceRow r21 79 2227093 (by decide +kernel)
private def r23 := advanceRow r22 83 2092906 (by decide +kernel)
private def r24 := advanceRow r23 89 1928358 (by decide +kernel)
private def r25 := advanceRow r24 97 1749609 (by decide +kernel)
private def r26 := advanceRow r25 101 1663186 (by decide +kernel)
private def r27 := advanceRow r26 103 1614932 (by decide +kernel)
private def r28 := advanceRow r27 107 1539773 (by decide +kernel)
private def r29 := advanceRow r28 109 1497677 (by decide +kernel)
private def r30 := advanceRow r29 113 1431768 (by decide +kernel)
private def r31 := advanceRow r30 127 1263171 (by decide +kernel)
private def r32 := advanceRow r31 131 1215349 (by decide +kernel)
private def r33 := advanceRow r32 137 1153631 (by decide +kernel)
private def r34 := advanceRow r33 139 1129097 (by decide +kernel)
private def r35 := advanceRow r34 149 1046213 (by decide +kernel)
private def r36 := advanceRow r35 151 1025735 (by decide +kernel)
private def r37 := advanceRow r36 157 980375 (by decide +kernel)
private def r38 := advanceRow r37 163 938586 (by decide +kernel)
private def r39 := advanceRow r38 167 910759 (by decide +kernel)
private def r40 := advanceRow r39 173 874198 (by decide +kernel)
private def r41 := advanceRow r40 179 840241 (by decide +kernel)
private def r42 := advanceRow r41 181 826484 (by decide +kernel)
private def r43 := advanceRow r42 191 779065 (by decide +kernel)
private def r44 := advanceRow r43 193 767019 (by decide +kernel)
private def r45 := advanceRow r44 197 747617 (by decide +kernel)
private def r46 := advanceRow r45 199 736322 (by decide +kernel)
private def r47 := advanceRow r46 211 690881 (by decide +kernel)
private def r48 := advanceRow r47 223 650482 (by decide +kernel)
private def r49 := advanceRow r48 227 636032 (by decide +kernel)
private def r50 := advanceRow r49 229 627561 (by decide +kernel)
private def r51 := advanceRow r50 233 613927 (by decide +kernel)
private def r52 := advanceRow r51 239 595722 (by decide +kernel)
private def r53 := advanceRow r52 241 588121 (by decide +kernel)
private def r54 := advanceRow r53 251 562033 (by decide +kernel)
private def r55 := advanceRow r54 257 546483 (by decide +kernel)
private def r56 := advanceRow r55 263 531650 (by decide +kernel)
private def r57 := advanceRow r56 269 517533 (by decide +kernel)
private def r58 := advanceRow r57 271 511579 (by decide +kernel)
private def r59 := advanceRow r58 277 498333 (by decide +kernel)
private def r60 := advanceRow r59 281 489202 (by decide +kernel)
private def r61 := advanceRow r60 283 483733 (by decide +kernel)
private def r62 := advanceRow r61 293 465165 (by decide +kernel)
private def r63 := advanceRow r62 307 441965 (by decide +kernel)
private def r64 := advanceRow r63 311 434591 (by decide +kernel)
private def r65 := advanceRow r64 313 430149 (by decide +kernel)
private def r66 := advanceRow r65 317 423036 (by decide +kernel)
private def r67 := advanceRow r66 331 403438 (by decide +kernel)
private def r68 := advanceRow r67 337 394720 (by decide +kernel)
private def r69 := advanceRow r68 347 381831 (by decide +kernel)
private def r70 := advanceRow r69 349 378280 (by decide +kernel)
private def r71 := advanceRow r70 353 372669 (by decide +kernel)
private def r72 := advanceRow r71 359 365062 (by decide +kernel)
private def r73 := advanceRow r72 367 355744 (by decide +kernel)
private def r74 := advanceRow r73 373 348766 (by decide +kernel)
private def r75 := advanceRow r74 379 341996 (by decide +kernel)
private def r76 := advanceRow r75 383 337249 (by decide +kernel)
private def r77 := advanceRow r76 389 330855 (by decide +kernel)
private def r78 := advanceRow r77 397 323081 (by decide +kernel)
private def r79 := advanceRow r78 401 318773 (by decide +kernel)
private def r80 := advanceRow r79 409 311469 (by decide +kernel)
private def r81 := advanceRow r80 419 302952 (by decide +kernel)
private def r82 := advanceRow r81 421 300574 (by decide +kernel)
private def r83 := advanceRow r82 431 292592 (by decide +kernel)
private def r84 := advanceRow r83 433 290335 (by decide +kernel)
private def r85 := advanceRow r84 439 285402 (by decide +kernel)
private def r86 := advanceRow r85 443 281940 (by decide +kernel)
private def r87 := advanceRow r86 449 277293 (by decide +kernel)
private def r88 := advanceRow r87 457 271520 (by decide +kernel)
private def r89 := advanceRow r88 461 268370 (by decide +kernel)
private def r90 := advanceRow r89 463 266433 (by decide +kernel)
private def r91 := advanceRow r90 467 263356 (by decide +kernel)
private def r92 := advanceRow r91 479 255899 (by decide +kernel)
private def r93 := advanceRow r92 487 250945 (by decide +kernel)
private def r94 := advanceRow r93 491 248193 (by decide +kernel)
private def r95 := advanceRow r94 499 243418 (by decide +kernel)
private def r96 := advanceRow r95 503 240807 (by decide +kernel)
private def r97 := advanceRow r96 509 237293 (by decide +kernel)
private def r98 := advanceRow r97 521 231111 (by decide +kernel)
private def r99 := advanceRow r98 523 229629 (by decide +kernel)
private def r100 := advanceRow r99 541 221259 (by decide +kernel)
private def r101 := advanceRow r100 547 218218 (by decide +kernel)
private def r102 := advanceRow r101 557 213711 (by decide +kernel)
private def r103 := advanceRow r102 563 210869 (by decide +kernel)
private def r104 := advanceRow r103 569 208109 (by decide +kernel)
private def r105 := advanceRow r104 571 206871 (by decide +kernel)
private def r106 := advanceRow r105 577 204212 (by decide +kernel)
private def r107 := advanceRow r106 587 200191 (by decide +kernel)
private def r108 := advanceRow r107 593 197674 (by decide +kernel)
private def r109 := advanceRow r108 599 195228 (by decide +kernel)
private def r110 := advanceRow r109 601 194142 (by decide +kernel)
private def r111 := advanceRow r110 607 191772 (by decide +kernel)
private def r112 := advanceRow r111 613 189456 (by decide +kernel)
private def r113 := advanceRow r112 617 187778 (by decide +kernel)
private def r114 := advanceRow r113 619 186747 (by decide +kernel)
private def r115 := advanceRow r114 631 182759 (by decide +kernel)
private def r116 := advanceRow r115 641 179493 (by decide +kernel)
private def r117 := advanceRow r116 643 178560 (by decide +kernel)
private def r118 := advanceRow r117 647 177093 (by decide +kernel)
private def r119 := advanceRow r118 653 175083 (by decide +kernel)
private def r120 := advanceRow r119 659 173125 (by decide +kernel)
private def r121 := advanceRow r120 661 172261 (by decide +kernel)
private def r122 := advanceRow r121 673 168807 (by decide +kernel)
private def r123 := advanceRow r122 677 167469 (by decide +kernel)
private def r124 := advanceRow r123 683 165671 (by decide +kernel)
private def r125 := advanceRow r124 691 163416 (by decide +kernel)
private def r126 := advanceRow r125 701 160725 (by decide +kernel)
private def r127 := advanceRow r126 709 158621 (by decide +kernel)
private def r128 := advanceRow r127 719 156117 (by decide +kernel)
private def r129 := advanceRow r128 727 154109 (by decide +kernel)
private def r130 := advanceRow r129 733 152572 (by decide +kernel)
private def r131 := advanceRow r130 739 151074 (by decide +kernel)
private def r132 := advanceRow r131 743 150007 (by decide +kernel)
private def r133 := advanceRow r132 751 148149 (by decide +kernel)
private def r134 := advanceRow r133 757 146713 (by decide +kernel)
private def r135 := advanceRow r134 761 145724 (by decide +kernel)
private def r136 := advanceRow r135 769 143962 (by decide +kernel)
private def r137 := advanceRow r136 773 142983 (by decide +kernel)
private def r138 := advanceRow r137 787 140233 (by decide +kernel)
private def r139 := advanceRow r138 797 138286 (by decide +kernel)
private def r140 := advanceRow r139 809 136032 (by decide +kernel)
private def r141 := advanceRow r140 811 135531 (by decide +kernel)
private def r142 := advanceRow r141 821 133697 (by decide +kernel)
private def r143 := advanceRow r142 823 133195 (by decide +kernel)
private def r144 := advanceRow r143 827 132394 (by decide +kernel)
private def r145 := advanceRow r144 829 131904 (by decide +kernel)
private def r146 := advanceRow r145 839 130170 (by decide +kernel)
private def r147 := advanceRow r146 853 127915 (by decide +kernel)
private def r148 := advanceRow r147 857 127160 (by decide +kernel)
private def r149 := advanceRow r148 859 126710 (by decide +kernel)
private def r150 := advanceRow r149 863 125979 (by decide +kernel)
private def r151 := advanceRow r150 877 123860 (by decide +kernel)
private def r152 := advanceRow r151 881 123182 (by decide +kernel)
private def r153 := advanceRow r152 883 122782 (by decide +kernel)
private def r154 := advanceRow r153 887 122117 (by decide +kernel)
private def r155 := advanceRow r154 907 119339 (by decide +kernel)
private def r156 := advanceRow r155 911 118713 (by decide +kernel)
private def r157 := advanceRow r156 919 117611 (by decide +kernel)
private def r158 := advanceRow r157 929 116243 (by decide +kernel)
private def r159 := advanceRow r158 937 115168 (by decide +kernel)
private def r160 := advanceRow r159 941 114599 (by decide +kernel)
private def r161 := advanceRow r160 947 113797 (by decide +kernel)
private def r162 := advanceRow r161 953 113019 (by decide +kernel)
private def r163 := advanceRow r162 967 111333 (by decide +kernel)
private def r164 := advanceRow r163 971 110812 (by decide +kernel)
private def r165 := advanceRow r164 977 110064 (by decide +kernel)
private def r166 := advanceRow r165 983 109340 (by decide +kernel)
private def r167 := advanceRow r166 991 108445 (by decide +kernel)
private def r168 := advanceRow r167 997 107787 (by decide +kernel)
private def r169 := advanceRow r168 1009 106471 (by decide +kernel)
private def r170 := advanceRow r169 1013 106026 (by decide +kernel)
private def r171 := advanceRow r170 1019 105373 (by decide +kernel)
private def r172 := advanceRow r171 1021 105124 (by decide +kernel)
private def r173 := advanceRow r172 1031 104098 (by decide +kernel)
private def r174 := advanceRow r173 1033 103867 (by decide +kernel)
private def r175 := advanceRow r174 1039 103274 (by decide +kernel)
private def r176 := advanceRow r175 1049 102290 (by decide +kernel)
private def r177 := advanceRow r176 1051 102080 (by decide +kernel)
private def r178 := advanceRow r177 1061 101141 (by decide +kernel)
private def r179 := advanceRow r178 1063 100938 (by decide +kernel)
private def r180 := advanceRow r179 1069 100381 (by decide +kernel)
private def r181 := advanceRow r180 1087 98806 (by decide +kernel)
private def r182 := advanceRow r181 1091 98459 (by decide +kernel)
private def r183 := advanceRow r182 1093 98280 (by decide +kernel)
private def r184 := advanceRow r183 1097 97945 (by decide +kernel)
private def r185 := advanceRow r184 1103 97424 (by decide +kernel)
private def r186 := advanceRow r185 1109 96931 (by decide +kernel)
private def r187 := advanceRow r186 1117 96283 (by decide +kernel)
end

private theorem filter_from_test {bound : ℕ} (test : ℕ → Bool)
    (ok : ∀ n, n≤bound → (test n=true ↔ n.Prime)) (y : ℕ) (hy : y≤bound) :
    (List.range (y+1)).filter (fun n => decide n.Prime) =
      (List.range (y+1)).filter test := by
  apply List.filter_congr
  intro n member
  have nbound : n≤bound := by have := List.mem_range.mp member; omega
  by_cases hp : n.Prime
  · simp [hp,(ok n nbound).mpr hp]
  · have miss : test n=false := Bool.eq_false_iff.mpr (mt (ok n nbound).mp hp)
    simp [hp,miss]

set_option maxRecDepth 24000 in
private theorem last_row :
    ((List.range (1118+1)).filter (fun p => decide p.Prime)).reverse = (r187.ps) := by
  rw [filter_from_test prime prime_ok 1118 (by decide)]
  decide +kernel

private theorem left_from_rows {bound x y val total : ℕ} (tab : ℕ → ℕ)
    (ok : ∀ t, t ≤ bound → tab t = Nat.primeCounting t) (ps : List ℕ)
    (cap : (y+1)^2 ≤ bound+1) (yb : y ≤ bound)
    (row : ((List.range (y+1)).filter (fun p => decide p.Prime)).reverse = ps)
    (value : evalPhi tab ps x = val) (sum : val+tab y=total) :
    (((List.range (y+1)).filter (fun p => decide p.Prime)).reverse.foldr advance id x) +
      (Nat.primesLE y).card = total := by
  rw [agree_range tab ok y cap,row,value,Nat.primesLE_card_eq_primeCounting,←ok y yb,sum]

set_option maxRecDepth 8000 in
private theorem left_part :
    (((List.range (1118+1)).filter (fun p => decide p.Prime)).reverse.foldr advance id bigX) +
    (Nat.primesLE 1118).card = 111804054 := by
  exact left_from_rows tab SmallRanks.fast_correct (r187.ps) (by decide) (by decide) last_row (show evalPhi tab (r187.ps) bigX = 111803867 from r187.verified) (by decide +kernel)

private abbrev term := contribution bigX 1118 tab prime
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
section
private def s0 : PLift (blockSum term 0 1024 0) := ⟨by unfold blockSum; decide +kernel⟩
private def s1024 : PLift (blockSum term 1024 1024 8733420) := ⟨by unfold blockSum; decide +kernel⟩
private def s2048 : PLift (blockSum term 2048 1024 5881570) := ⟨by unfold blockSum; decide +kernel⟩
private def s3072 : PLift (blockSum term 3072 1024 4083662) := ⟨by unfold blockSum; decide +kernel⟩
private def s4096 : PLift (blockSum term 4096 1024 3106101) := ⟨by unfold blockSum; decide +kernel⟩
private def s5120 : PLift (blockSum term 5120 1024 2450234) := ⟨by unfold blockSum; decide +kernel⟩
private def s6144 : PLift (blockSum term 6144 1024 2066811) := ⟨by unfold blockSum; decide +kernel⟩
private def s7168 : PLift (blockSum term 7168 1024 1739984) := ⟨by unfold blockSum; decide +kernel⟩
private def s8192 : PLift (blockSum term 8192 1024 1554866) := ⟨by unfold blockSum; decide +kernel⟩
private def s9216 : PLift (blockSum term 9216 1024 1359148) := ⟨by unfold blockSum; decide +kernel⟩
private def s10240 : PLift (blockSum term 10240 1024 1172648) := ⟨by unfold blockSum; decide +kernel⟩
private def s11264 : PLift (blockSum term 11264 1024 1043995) := ⟨by unfold blockSum; decide +kernel⟩
private def s12288 : PLift (blockSum term 12288 1024 983078) := ⟨by unfold blockSum; decide +kernel⟩
private def s13312 : PLift (blockSum term 13312 1024 814293) := ⟨by unfold blockSum; decide +kernel⟩
private def s14336 : PLift (blockSum term 14336 1024 828978) := ⟨by unfold blockSum; decide +kernel⟩
private def s15360 : PLift (blockSum term 15360 1024 709985) := ⟨by unfold blockSum; decide +kernel⟩
private def s16384 : PLift (blockSum term 16384 1024 624013) := ⟨by unfold blockSum; decide +kernel⟩
private def s17408 : PLift (blockSum term 17408 1024 604283) := ⟨by unfold blockSum; decide +kernel⟩
private def s18432 : PLift (blockSum term 18432 1024 485984) := ⟨by unfold blockSum; decide +kernel⟩
private def s19456 : PLift (blockSum term 19456 1024 500665) := ⟨by unfold blockSum; decide +kernel⟩
private def s20480 : PLift (blockSum term 20480 1024 431058) := ⟨by unfold blockSum; decide +kernel⟩
private def s21504 : PLift (blockSum term 21504 1024 405542) := ⟨by unfold blockSum; decide +kernel⟩
private def s22528 : PLift (blockSum term 22528 1024 358507) := ⟨by unfold blockSum; decide +kernel⟩
private def s23552 : PLift (blockSum term 23552 1024 343766) := ⟨by unfold blockSum; decide +kernel⟩
private def s24576 : PLift (blockSum term 24576 1024 267498) := ⟨by unfold blockSum; decide +kernel⟩
private def s25600 : PLift (blockSum term 25600 1024 258829) := ⟨by unfold blockSum; decide +kernel⟩
private def s26624 : PLift (blockSum term 26624 1024 226164) := ⟨by unfold blockSum; decide +kernel⟩
private def s27648 : PLift (blockSum term 27648 1024 218352) := ⟨by unfold blockSum; decide +kernel⟩
private def s28672 : PLift (blockSum term 28672 1024 170402) := ⟨by unfold blockSum; decide +kernel⟩
private def s29696 : PLift (blockSum term 29696 1024 140605) := ⟨by unfold blockSum; decide +kernel⟩
private def s30720 : PLift (blockSum term 30720 1024 128210) := ⟨by unfold blockSum; decide +kernel⟩
private def s31744 : PLift (blockSum term 31744 1024 103105) := ⟨by unfold blockSum; decide +kernel⟩
private def s32768 : PLift (blockSum term 32768 1024 87888) := ⟨by unfold blockSum; decide +kernel⟩
private def s33792 : PLift (blockSum term 33792 1024 57883) := ⟨by unfold blockSum; decide +kernel⟩
private def s34816 : PLift (blockSum term 34816 1024 36500) := ⟨by unfold blockSum; decide +kernel⟩
private def s35840 : PLift (blockSum term 35840 1024 19285) := ⟨by unfold blockSum; decide +kernel⟩
private def s36864 : PLift (blockSum term 36864 502 2466) := ⟨by unfold blockSum; decide +kernel⟩
end

private theorem rows : blockSum term 0 37366 41999778 := (join_sums term (lo:=0) (a:=18432) (b:=18934) (join_sums term (lo:=0) (a:=9216) (b:=9216) (join_sums term (lo:=0) (a:=4096) (b:=5120) (join_sums term (lo:=0) (a:=2048) (b:=2048) (join_sums term (lo:=0) (a:=1024) (b:=1024) s0.down s1024.down) (join_sums term (lo:=2048) (a:=1024) (b:=1024) s2048.down s3072.down)) (join_sums term (lo:=4096) (a:=2048) (b:=3072) (join_sums term (lo:=4096) (a:=1024) (b:=1024) s4096.down s5120.down) (join_sums term (lo:=6144) (a:=1024) (b:=2048) s6144.down (join_sums term (lo:=7168) (a:=1024) (b:=1024) s7168.down s8192.down)))) (join_sums term (lo:=9216) (a:=4096) (b:=5120) (join_sums term (lo:=9216) (a:=2048) (b:=2048) (join_sums term (lo:=9216) (a:=1024) (b:=1024) s9216.down s10240.down) (join_sums term (lo:=11264) (a:=1024) (b:=1024) s11264.down s12288.down)) (join_sums term (lo:=13312) (a:=2048) (b:=3072) (join_sums term (lo:=13312) (a:=1024) (b:=1024) s13312.down s14336.down) (join_sums term (lo:=15360) (a:=1024) (b:=2048) s15360.down (join_sums term (lo:=16384) (a:=1024) (b:=1024) s16384.down s17408.down))))) (join_sums term (lo:=18432) (a:=9216) (b:=9718) (join_sums term (lo:=18432) (a:=4096) (b:=5120) (join_sums term (lo:=18432) (a:=2048) (b:=2048) (join_sums term (lo:=18432) (a:=1024) (b:=1024) s18432.down s19456.down) (join_sums term (lo:=20480) (a:=1024) (b:=1024) s20480.down s21504.down)) (join_sums term (lo:=22528) (a:=2048) (b:=3072) (join_sums term (lo:=22528) (a:=1024) (b:=1024) s22528.down s23552.down) (join_sums term (lo:=24576) (a:=1024) (b:=2048) s24576.down (join_sums term (lo:=25600) (a:=1024) (b:=1024) s25600.down s26624.down)))) (join_sums term (lo:=27648) (a:=5120) (b:=4598) (join_sums term (lo:=27648) (a:=2048) (b:=3072) (join_sums term (lo:=27648) (a:=1024) (b:=1024) s27648.down s28672.down) (join_sums term (lo:=29696) (a:=1024) (b:=2048) s29696.down (join_sums term (lo:=30720) (a:=1024) (b:=1024) s30720.down s31744.down))) (join_sums term (lo:=32768) (a:=2048) (b:=2550) (join_sums term (lo:=32768) (a:=1024) (b:=1024) s32768.down s33792.down) (join_sums term (lo:=34816) (a:=1024) (b:=1526) s34816.down (join_sums term (lo:=35840) (a:=1024) (b:=502) s35840.down s36864.down))))))

private theorem right_part :
    (∑ p ∈ (Nat.primesLE 37365).filter (1118 < ·),
      (Nat.primeCounting (bigX/p) - Nat.primeCounting (p-1))) = 41999778 :=
  right_from_blocks tab prime SmallRanks.fast_correct prime_ok (by decide) (by decide) rows

set_option maxRecDepth 12000 in
theorem exact_count : Nat.primeCounting bigX = 69804275 :=
  assemble (x:=bigX) (y:=1118) (z:=37365) (a:=111804054) (b:=41999778) (r:=69804275)
    (by decide) (by decide) (by decide) (by decide) (by decide) left_part right_part (by decide)
end CountAnchor


namespace PrimeWindows

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/OeisA238902.conjecture_2.R1.H1.lean (via LTS Wiki)
theorem geo_succ {q : ℕ} (hq : 2 ≤ q) (L : ℕ) :
    (q ^ (L + 1) - 1) / (q - 1) = q * ((q ^ L - 1) / (q - 1)) + 1 := by
  obtain ⟨s, hs⟩ : q - 1 ∣ q ^ L - 1 := by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 L
  have h1 : 1 ≤ q ^ L := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ q ^ (L + 1) := Nat.one_le_pow _ _ (by omega)
  have hpos : 0 < q - 1 := by omega
  have key : q ^ (L + 1) - 1 = (q - 1) * (q * s + 1) := by
    zify [h1, h2, (by omega : 1 ≤ q)] at hs ⊢
    rw [pow_succ]
    have hsm := congrArg (fun z : ℤ => (q : ℤ) * z) hs
    nlinarith only [hsm]
  rw [key, hs, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]

theorem stripe {d : ℕ} (hd : 0 < d) (L i : ℕ) (hi : i < d * L) :
    (((2^d)^L - 1) / (2^d - 1)).testBit i = true ↔ d ∣ i := by
  induction L generalizing i with
  | zero => simp at hi
  | succ L ih =>
    have h : 2 ≤ 2^d := (show 2 ≤ 2^1 by decide).trans (Nat.pow_le_pow_right (by decide) hd)
    rw [geo_succ h, Nat.testBit_two_pow_mul_add _ (show 1 < 2^d by omega)]
    rw [Nat.mul_succ] at hi
    split_ifs with hs
    · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      exact ⟨fun e => e.symm ▸ dvd_zero d, fun dv => Nat.eq_zero_of_dvd_of_lt dv hs⟩
    · rw [ih _ (by omega)]
      exact ⟨fun dv => by simpa [Nat.sub_add_cancel (by omega : d ≤ i)] using Nat.dvd_add dv (dvd_refl d),
         fun dv => Nat.dvd_sub dv (dvd_refl d)⟩

/-- Sieve the entire initial interval with one bit per integer. Each stripe begins at 2d. -/
theorem bit_sieve (N : ℕ) (ds : List ℕ)
    (hall : ∀ p : ℕ, p.Prime → p * p < N → p ∈ ds) (hds : ∀ d ∈ ds, 2 ≤ d)
    {i : ℕ} (hi : i < N) :
    (ds.foldl (fun B d =>
      let M := (((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^N-1) ^^^ 3)).testBit i = true ↔ i.Prime := by
  have aux (l : List ℕ) (hl : ∀ d ∈ l, 2 ≤ d) (B : ℕ) :
      (l.foldl (fun B d =>
        let M := (((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)
        B ^^^ (B &&& M)) B).testBit i = true ↔
      B.testBit i = true ∧ ∀ d ∈ l, ¬ (2*d ≤ i ∧ d ∣ i) := by
    induction l generalizing B with
    | nil => simp
    | cons d l ih =>
      have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) (hl d List.mem_cons_self)
      have bound := Nat.lt_mul_div_succ N hd
      have hm : ((((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)).testBit i = true ↔
          2*d ≤ i ∧ d ∣ i := by
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, stripe hd _ _ (by omega)]
        have dv : d ∣ 2*d := dvd_mul_left _ _
        exact ⟨fun ⟨a,b⟩ => ⟨a, by simpa [Nat.sub_add_cancel a] using Nat.dvd_add b dv⟩,
          fun ⟨a,b⟩ => ⟨a, Nat.dvd_sub b dv⟩⟩
      rw [List.foldl_cons, ih (fun e he => hl e (List.mem_cons_of_mem d he)),
        List.forall_mem_cons, ← hm, Nat.testBit_xor, Nat.testBit_land]
      cases B.testBit i <;> simp
      grind
  rw [aux ds hds]
  have hinit : ((2^N-1) ^^^ 3).testBit i = true ↔ 2 ≤ i := by
    rw [show (3:ℕ) = 2^2-1 by decide, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
      Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_xor, Bool.not_eq_true',
      decide_eq_false_iff_not]
    omega
  rw [hinit]
  constructor
  · rintro ⟨h2, hn⟩
    by_contra hc
    have hp := Nat.minFac_prime (show i ≠ 1 by omega)
    have hs := Nat.minFac_sq_le_self (show 0 < i by omega) hc
    rw [sq] at hs
    exact hn _ (hall _ hp (hs.trans_lt hi))
      ⟨(Nat.mul_le_mul_right _ hp.two_le).trans hs, Nat.minFac_dvd i⟩
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro d hd ⟨h, dv⟩
    have := hds d hd
    rcases hp.eq_one_or_self_of_dvd d dv with e | e <;> omega


/-- Count a column of bits. Base 65536 is one modulo 65535, and the column
    is short enough that reduction modulo 65535 loses no information. -/
theorem column (L : ℕ) (hl : L < 65535) (x : ℕ) :
    (x &&& (((2^16)^L - 1) / (2^16 - 1))) % 65535 =
      Nat.count (fun i => x.testBit (16*i) = true) L := by
  induction L generalizing x with
  | zero => simp
  | succ L ih =>
    have step : x &&& (((2^16)^(L+1) - 1) / (2^16 - 1)) =
        2^16 * ((x / 2^16) &&& (((2^16)^L - 1) / (2^16 - 1))) + x%2 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [geo_succ (by decide : 2 ≤ (2:ℕ)^16), Nat.testBit_land,
        Nat.testBit_two_pow_mul_add _ (by decide : 1 < 2^16),
        Nat.testBit_two_pow_mul_add _ (show x%2 < 2^16 by omega)]
      split_ifs with h
      · by_cases hi : i = 0
        · subst i
          simp [Nat.testBit_zero]
        · have hz : Nat.testBit 1 i = false := Bool.eq_false_iff.mpr
            (fun ht => hi (Nat.testBit_one_eq_true_iff_self_eq_zero.mp ht))
          rw [hz, Bool.and_false]
          rcases Nat.mod_two_eq_zero_or_one x with e | e <;> simp [e, hz]
      · rw [Nat.testBit_land, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]
    rw [step, Nat.count_succ']
    simp only [Nat.mul_succ, Nat.add_comm (16 * _ : ℕ) 16]
    have h := ih (by omega) (x / 2^16)
    simp only [Nat.testBit_div_two_pow, Nat.add_comm (16 * _ : ℕ) 16] at h
    have hc := Nat.count_le (n := L) (fun i => x.testBit (16 + 16*i) = true)
    simp only [Nat.mul_zero, Nat.testBit_zero, decide_eq_true_iff]
    rcases Nat.mod_two_eq_zero_or_one x with e | e <;> simp only [e, ↓reduceIte, zero_ne_one] <;> omega

theorem columns (x L : ℕ) (hl : L < 65535) :
    (((List.range 16).map (fun r => ((x >>> r) &&& (((2^16)^L - 1) / (2^16 - 1))) % 65535))).sum =
      Nat.count (fun i => x.testBit i = true) (16*L) := by
  simp only [column L hl, Nat.testBit_shiftRight]
  have aux (n : ℕ) :
      ((List.range n).map (fun r => Nat.count (fun i => x.testBit (r + 16*i) = true) L)).sum =
        ∑ r ∈ range n, Nat.count (fun i => x.testBit (r + 16*i) = true) L := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
  rw [aux]
  clear aux hl
  induction L with
  | zero => simp
  | succ L ih =>
    simp only [Nat.count_succ (fun i => x.testBit (_ + 16*i) = true) L, sum_add_distrib, ih]
    rw [Nat.mul_succ, Nat.count_add, Nat.count_eq_card_filter_range _ 16, sum_boole, Nat.cast_id]
    congr 2
    exact filter_congr fun i _ => by rw [Nat.add_comm i]


theorem count_bits {lo N B : ℕ} (hb : ∀ i < N, B.testBit i = true ↔ Nat.Prime (lo+i))
    (a b : ℕ) (ha : lo ≤ a) (hab : a ≤ b) (hN : b ≤ lo+N) (hlen : (b-a)/16+1 < 65535) :
    let x := (B >>> (a-lo)) % 2^(b-a)
    let L := (b-a)/16+1
    let mask := ((2^16)^L - 1) / (2^16 - 1)
    Nat.count Nat.Prime b = Nat.count Nat.Prime a +
      ((List.range 16).map (fun r => ((x >>> r) &&& mask) % 65535)).sum := by
  intro x L mask
  unfold mask
  rw [columns x L hlen]
  conv_lhs => rw [← Nat.add_sub_of_le hab, Nat.count_add]
  congr 1
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  ext i
  simp only [mem_filter, mem_range, x, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Bool.and_eq_true, decide_eq_true_iff]
  unfold L
  by_cases hi : i < b - a
  · rw [hb _ (by omega), show lo + (a-lo+i) = a+i by omega]
    simp [hi, show i < 16 * ((b-a)/16+1) by omega]
  · simp [hi]


theorem later_sieve {lo S : ℕ} (hlo : 2 ≤ lo) (ds : List ℕ)
    (hall : ∀ p : ℕ, p.Prime → p * p < lo+S → p ∈ ds)
    (hds : ∀ d ∈ ds, 2 ≤ d ∧ d < lo) {i : ℕ} (hi : i < S) :
    (ds.foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(S/d+2) - 1) / (2^d - 1)) >>> (lo%d)
      B ^^^ (B &&& M)) (2^S-1)).testBit i = true ↔ Nat.Prime (lo+i) := by
  have aux (l : List ℕ) (hl : ∀ d ∈ l, 2 ≤ d ∧ d < lo) (B : ℕ) :
      (l.foldl (fun (B d : ℕ) =>
        let M := (((2^d)^(S/d+2) - 1) / (2^d - 1)) >>> (lo%d)
        B ^^^ (B &&& M)) B).testBit i = true ↔
      B.testBit i = true ∧ ∀ d ∈ l, ¬ d ∣ lo+i := by
    induction l generalizing B with
    | nil => simp
    | cons d l ih =>
      have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) (hl d List.mem_cons_self).1
      have bound := Nat.lt_mul_div_succ S hd
      have hm : ((((2^d)^(S/d+2) - 1) / (2^d - 1)) >>> (lo%d)).testBit i = true ↔
          d ∣ lo+i := by
        have h : lo%d+i < d*(S/d+2) := by
          rw [Nat.mul_succ]
          have := Nat.mod_lt lo hd
          omega
        rw [Nat.testBit_shiftRight, stripe hd _ _ h]
        have e : lo+i = lo%d+i+d*(lo/d) := by have := Nat.mod_add_div lo d; omega
        rw [e, Nat.dvd_add_left (dvd_mul_right d (lo/d))]
      rw [List.foldl_cons, ih (fun e he => hl e (List.mem_cons_of_mem d he)),
        List.forall_mem_cons, ← hm, Nat.testBit_xor, Nat.testBit_land]
      cases B.testBit i <;> simp
  rw [aux ds hds, Nat.testBit_two_pow_sub_one, decide_eq_true hi, eq_self, true_and]
  constructor
  · intro hn
    by_contra hc
    have hp := Nat.minFac_prime (show lo+i ≠ 1 by omega)
    have hs := Nat.minFac_sq_le_self (show 0 < lo+i by omega) hc
    rw [sq] at hs
    exact hn _ (hall _ hp (hs.trans_lt (by omega))) (Nat.minFac_dvd _)
  · intro hp d hd dv
    have := hds d hd
    rcases hp.eq_one_or_self_of_dvd d dv with e | e <;> omega


theorem later_mask {lo S D : ℕ} (hlo : D ≤ lo) (h2 : 2 ≤ lo) (hN : lo+S ≤ D*D) (hD : D ≤ 65536) :
    let small := (List.range' 2 254).foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(D/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^D-1) ^^^ 3)
    let ds := (List.range D).filter (fun p => small.testBit p)
    let B := ds.foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(S/d+2) - 1) / (2^d - 1)) >>> (lo%d)
      B ^^^ (B &&& M)) (2^S-1)
    ∀ i < S, B.testBit i = true ↔ Nat.Prime (lo+i) := by
  intro small ds B
  have sm : ∀ i < D, small.testBit i = true ↔ Nat.Prime i := by
    refine fun i hi => bit_sieve D (List.range' 2 254) ?_ ?_ hi
    · intro p hp h
      have := hp.two_le
      have h' : p < 256 := by nlinarith
      exact List.mem_range'.mpr ⟨p-2, by omega, by omega⟩
    · intro p h
      obtain ⟨i, _, rfl⟩ := List.mem_range'.mp h
      omega
  refine fun i hi => later_sieve h2 ds ?_ ?_ hi
  · intro p hp h
    have e : p < D := by nlinarith
    exact List.mem_filter.mpr ⟨List.mem_range.mpr e, (sm p e).mpr hp⟩
  · intro p h
    obtain ⟨hh, ht⟩ := List.mem_filter.mp h
    exact ⟨((sm p (List.mem_range.mp hh)).mp ht).two_le, (List.mem_range.mp hh).trans_le hlo⟩

private def sieve (lo S : ℕ) : ℕ :=
  let D := 37615
  let small := (List.range' 2 254).foldl (fun (B d : ℕ) =>
    let M := (((2^d)^(D/d+1) - 1) / (2^d - 1)) <<< (2*d)
    B ^^^ (B &&& M)) ((2^D-1) ^^^ 3)
  let ds := (List.range D).filter (fun p => small.testBit p)
  ds.foldl (fun (B d : ℕ) =>
    let M := (((2^d)^(S/d+2) - 1) / (2^d - 1)) >>> (lo%d)
    B ^^^ (B &&& M)) (2^S-1)

private def partialCount (B k : ℕ) : ℕ :=
  let x := B % 2^k
  let mask := ((2^16)^(k/16+1) - 1) / (2^16 - 1)
  ((List.range 16).map (fun r => ((x >>> r) &&& mask) % 65535)).sum

private def verify (lo S x y : ℕ) (rows : List (ℕ × ℕ)) : Bool :=
  let B := sieve lo S
  decide (37615 ≤ lo ∧ S ≤ 1000000 ∧ lo+S ≤ 37615^2 ∧ y = x + partialCount B S) &&
  rows.all (fun r => decide (lo ≤ r.1 ∧ r.1 < lo+S ∧ r.2 = x + partialCount B (r.1-lo) + 1) &&
    B.testBit (r.1-lo))

private def Valid (lo x : ℕ) (rows : List (ℕ × ℕ)) : Prop :=
  Nat.count Nat.Prime lo = x → ∀ r ∈ rows, r.1.Prime ∧ Nat.count Nat.Prime r.1 = r.2-1

private theorem finish {lo x : ℕ} : Valid lo x [] := by
  intro _ _ h
  simp at h

private theorem join {lo S x y : ℕ} {rows rest : List (ℕ × ℕ)}
    (h : verify lo S x y rows = true) (more : Valid (lo+S) y rest) :
    Valid lo x (rows ++ rest) := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlo, hS, htop, hy⟩, hx⟩ := h
  have mask : ∀ i < S, (sieve lo S).testBit i = true ↔ Nat.Prime (lo+i) :=
    later_mask hlo (by omega) htop (by decide)
  intro start
  have counts (k : ℕ) (hk : k ≤ S) :
      Nat.count Nat.Prime (lo+k) = x + partialCount (sieve lo S) k := by
    have he := count_bits mask lo (lo+k) le_rfl (by omega) (by omega) (by omega)
    simp only [Nat.sub_self, Nat.shiftRight_zero, Nat.add_sub_cancel_left, start] at he
    exact he
  intro r hr
  rcases List.mem_append.mp hr with hr|hr
  · have h1 := List.all_eq_true.mp hx r hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨ha,hb,hc⟩,h2⟩ := h1
    have hp := (mask (r.1 - lo) (by omega)).mp h2
    have he := counts (r.1 - lo) (by omega)
    rw [Nat.add_sub_of_le ha] at hp he
    exact ⟨hp, by rw [he, hc, Nat.add_sub_cancel]⟩
  · exact more ((counts S le_rfl).trans hy.symm) r hr

private theorem filter_card {p : ℕ} :
    ((Icc 2 (p-1)).filter (fun v => v.Prime ∨ (p-1).sqrt<v.minFac)).card =
      Nat.count Nat.Prime p := by
  rw [Nat.count_eq_card_filter_range]
  congr 1
  ext v
  simp only [mem_filter, mem_Icc, mem_range]
  constructor
  · rintro ⟨⟨hv,hu⟩,hd⟩
    refine ⟨by omega, ?_⟩
    by_contra hp
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < v) hp
    rw [sq] at hsq
    exact (not_le_of_gt (hd.resolve_left hp)) (Nat.le_sqrt.mpr (hsq.trans hu))
  · exact fun ⟨hv,hp⟩ => ⟨⟨hp.two_le, by omega⟩, Or.inl hp⟩

private def checks (rows : List (ℕ × ℕ)) (n s extra : ℕ) : Bool :=
  let m := 69707472+955*(20*n-s)/1024+extra
  let p := 20*(m+n)-s
  decide (s ≤ 2386980 ∧ SmallRanks.prime s = true ∧ SmallRanks.fast (s-1) = n-1 ∧
    0 < m ∧ s ≤ 20*(m+n) ∧ (p,m) ∈ rows)

private theorem derive (rows : List (ℕ × ℕ)) (ranks : ∀ r ∈ rows,
    r.1.Prime ∧ Nat.count Nat.Prime r.1 = r.2-1) (n s extra : ℕ)
    (h : checks rows n s extra = true) :
    let t := Nat.nth Nat.Prime (n-1)
    let m := 69707472+955*(20*n-t)/1024+extra
    let p := 20*(m+n)-t
    0 < m ∧ t ≤ 20*(m+n) ∧ p.Prime ∧
      ((Icc 2 (p-1)).filter (fun v => v.Prime ∨ (p-1).sqrt<v.minFac)).card=m-1 := by
  unfold checks at h
  obtain ⟨hs,hsp,hn,hm,ht,hr⟩ := of_decide_eq_true h
  have hp := (SmallRanks.prime_ok s hs).mp hsp
  rw [SmallRanks.fast_correct _ (by omega), Nat.primeCounting_sub_one] at hn
  have eq : Nat.nth Nat.Prime (n-1) = s := by rw [← hn]; exact Nat.nth_count hp
  obtain ⟨hp',hc⟩ := ranks _ hr
  rw [eq]
  exact ⟨hm, ht, hp', filter_card.trans hc⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 64000000 in
private theorem block0 : verify 1396184219 1000000 69804275 69851617 [(1396184219, 69804276), (1396598809, 69823989), (1396766999, 69831888), (1397112287, 69848208)] = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 64000000 in
private theorem block1 : verify 1397184219 1000000 69851617 69899238 [] = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 64000000 in
private theorem block2 : verify 1398184219 1000000 69899238 69946705 [(1398343873, 69906770), (1399086133, 69942002)] = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 64000000 in
private theorem block3 : verify 1399184219 1000000 69946705 69994244 [(1399385123, 69956194), (1400172049, 69993669)] = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 64000000 in
private theorem block4 : verify 1400184219 1000000 69994244 70041605 [(1400543993, 70011281)] = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 64000000 in
private theorem block5 : verify 1401184219 1000000 70041605 70088995 [(1401859903, 70073635)] = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 64000000 in
private theorem block6 : verify 1402184219 1000000 70088995 70136515 [(1402407893, 70099624), (1402409851, 70099718), (1402466603, 70102340), (1402505947, 70104200), (1402514717, 70104631), (1402584721, 70108023), (1402588969, 70108227), (1402589053, 70108231), (1402679507, 70112528), (1402683761, 70112729), (1402788623, 70117671), (1402840301, 70120139), (1402934699, 70124616)] = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 64000000 in
private theorem block7 : verify 1403184219 1000000 70136515 70183996 [(1403266229, 70140323), (1403267867, 70140403), (1403600687, 70156231), (1403602099, 70156305), (1403904331, 70170652), (1403904989, 70170685), (1404055357, 70177861)] = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 64000000 in
private theorem block8 : verify 1404184219 1000000 70183996 70231221 [(1404253453, 70187258), (1404369613, 70192706), (1404828163, 70214470), (1404880933, 70216933)] = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 64000000 in
private theorem block9 : verify 1405184219 1000000 70231221 70278647 [(1405528417, 70247635), (1405567297, 70249399), (1405580453, 70250054), (1405580591, 70250063), (1405883903, 70264400), (1405990727, 70269420), (1405994939, 70269628), (1405995103, 70269632), (1405995137, 70269637), (1405995167, 70269639), (1405995529, 70269658), (1405998929, 70269825), (1406116841, 70275415)] = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 64000000 in
private theorem block10 : verify 1406184219 1000000 70278647 70326277 [(1406210327, 70279870), (1406621639, 70299467), (1406999707, 70317582), (1407000209, 70317605), (1407002153, 70317699), (1407168677, 70325531), (1407176131, 70325892)] = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 64000000 in
private theorem block11 : verify 1407184219 1000000 70326277 70373767 [(1407251437, 70329496), (1407302063, 70331880), (1407427387, 70337838), (1407494909, 70340943), (1407495247, 70340959), (1407956443, 70362827), (1408009907, 70365390), (1408121527, 70370772), (1408160189, 70372636)] = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 64000000 in
private theorem block12 : verify 1408184219 1000000 70373767 70421254 [(1408889483, 70407264)] = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 64000000 in
private theorem block13 : verify 1409184219 1000000 70421254 70468624 [(1409280811, 70425783), (1409621803, 70442029)] = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 64000000 in
private theorem block14 : verify 1410184219 1000000 70468624 70516013 [(1410249443, 70471690), (1410496463, 70483476), (1410784643, 70497088), (1410955459, 70505154)] = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 64000000 in
private theorem block15 : verify 1411184219 1000000 70516013 70563403 [(1411631549, 70537267), (1411693807, 70540266), (1411694611, 70540302), (1411762139, 70543472), (1411770979, 70543885), (1411874777, 70548757), (1411885571, 70549267), (1411892063, 70549551), (1412065799, 70557814), (1412157091, 70562104), (1412157829, 70562141), (1412173787, 70562930)] = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 64000000 in
private theorem block16 : verify 1412184219 1000000 70563403 70610925 [(1412187017, 70563529), (1412189707, 70563654), (1412254997, 70566687), (1412256089, 70566737), (1412278561, 70567823), (1412357519, 70571589), (1412382329, 70572770), (1412382557, 70572786), (1412408351, 70574006), (1412409491, 70574057), (1412409587, 70574060), (1412442391, 70575587), (1412459843, 70576411), (1412471701, 70576990), (1412473717, 70577089), (1412476657, 70577235), (1412602259, 70583251), (1412602447, 70583262), (1412712479, 70588504), (1412713147, 70588534), (1412713177, 70588536), (1412713193, 70588537), (1412713349, 70588544), (1412820859, 70593597), (1412848237, 70594935), (1412849531, 70594998), (1412849723, 70595006), (1412849929, 70595015), (1412851049, 70595070), (1412851093, 70595071), (1412851801, 70595108), (1412865611, 70595797), (1412959841, 70600299), (1413081899, 70606011), (1413147707, 70609175)] = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 64000000 in
private theorem block17 : verify 1413184219 1000000 70610925 70658438 [(1413270323, 70615068), (1413306217, 70616783), (1413597019, 70630561), (1413715181, 70636112), (1413715361, 70636120), (1413725927, 70636639), (1413962383, 70647936), (1413978343, 70648690), (1414036517, 70651476)] = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 64000000 in
private theorem block18 : verify 1414184219 621399 70658438 70688068 [(1414288273, 70663426), (1414439791, 70670624), (1414446647, 70670945), (1414453553, 70671266), (1414493701, 70673181), (1414669153, 70681580), (1414755653, 70685675), (1414759603, 70685851), (1414784849, 70687064), (1414801253, 70687853), (1414801363, 70687858), (1414803569, 70687966), (1414804697, 70688021), (1414804879, 70688031), (1414805563, 70688066), (1414805617, 70688068)] = true := by decide +kernel

private def allRows : List (ℕ × ℕ) :=
  [(1396184219, 69804276), (1396598809, 69823989), (1396766999, 69831888), (1397112287, 69848208)] ++
  [(1398343873, 69906770), (1399086133, 69942002)] ++
  [(1399385123, 69956194), (1400172049, 69993669)] ++
  [(1400543993, 70011281)] ++
  [(1401859903, 70073635)] ++
  [(1402407893, 70099624), (1402409851, 70099718), (1402466603, 70102340), (1402505947, 70104200), (1402514717, 70104631), (1402584721, 70108023), (1402588969, 70108227), (1402589053, 70108231), (1402679507, 70112528), (1402683761, 70112729), (1402788623, 70117671), (1402840301, 70120139), (1402934699, 70124616)] ++
  [(1403266229, 70140323), (1403267867, 70140403), (1403600687, 70156231), (1403602099, 70156305), (1403904331, 70170652), (1403904989, 70170685), (1404055357, 70177861)] ++
  [(1404253453, 70187258), (1404369613, 70192706), (1404828163, 70214470), (1404880933, 70216933)] ++
  [(1405528417, 70247635), (1405567297, 70249399), (1405580453, 70250054), (1405580591, 70250063), (1405883903, 70264400), (1405990727, 70269420), (1405994939, 70269628), (1405995103, 70269632), (1405995137, 70269637), (1405995167, 70269639), (1405995529, 70269658), (1405998929, 70269825), (1406116841, 70275415)] ++
  [(1406210327, 70279870), (1406621639, 70299467), (1406999707, 70317582), (1407000209, 70317605), (1407002153, 70317699), (1407168677, 70325531), (1407176131, 70325892)] ++
  [(1407251437, 70329496), (1407302063, 70331880), (1407427387, 70337838), (1407494909, 70340943), (1407495247, 70340959), (1407956443, 70362827), (1408009907, 70365390), (1408121527, 70370772), (1408160189, 70372636)] ++
  [(1408889483, 70407264)] ++
  [(1409280811, 70425783), (1409621803, 70442029)] ++
  [(1410249443, 70471690), (1410496463, 70483476), (1410784643, 70497088), (1410955459, 70505154)] ++
  [(1411631549, 70537267), (1411693807, 70540266), (1411694611, 70540302), (1411762139, 70543472), (1411770979, 70543885), (1411874777, 70548757), (1411885571, 70549267), (1411892063, 70549551), (1412065799, 70557814), (1412157091, 70562104), (1412157829, 70562141), (1412173787, 70562930)] ++
  [(1412187017, 70563529), (1412189707, 70563654), (1412254997, 70566687), (1412256089, 70566737), (1412278561, 70567823), (1412357519, 70571589), (1412382329, 70572770), (1412382557, 70572786), (1412408351, 70574006), (1412409491, 70574057), (1412409587, 70574060), (1412442391, 70575587), (1412459843, 70576411), (1412471701, 70576990), (1412473717, 70577089), (1412476657, 70577235), (1412602259, 70583251), (1412602447, 70583262), (1412712479, 70588504), (1412713147, 70588534), (1412713177, 70588536), (1412713193, 70588537), (1412713349, 70588544), (1412820859, 70593597), (1412848237, 70594935), (1412849531, 70594998), (1412849723, 70595006), (1412849929, 70595015), (1412851049, 70595070), (1412851093, 70595071), (1412851801, 70595108), (1412865611, 70595797), (1412959841, 70600299), (1413081899, 70606011), (1413147707, 70609175)] ++
  [(1413270323, 70615068), (1413306217, 70616783), (1413597019, 70630561), (1413715181, 70636112), (1413715361, 70636120), (1413725927, 70636639), (1413962383, 70647936), (1413978343, 70648690), (1414036517, 70651476)] ++
  [(1414288273, 70663426), (1414439791, 70670624), (1414446647, 70670945), (1414453553, 70671266), (1414493701, 70673181), (1414669153, 70681580), (1414755653, 70685675), (1414759603, 70685851), (1414784849, 70687064), (1414801253, 70687853), (1414801363, 70687858), (1414803569, 70687966), (1414804697, 70688021), (1414804879, 70688031), (1414805563, 70688066), (1414805617, 70688068)]

set_option maxRecDepth 6000 in
private theorem checked : ∀ r ∈ allRows, r.1.Prime ∧ Nat.count Nat.Prime r.1 = r.2-1 := by
  have start : Nat.count Nat.Prime 1396184219 = 69804275 := CountAnchor.exact_count
  exact (join block0 (join block1 (join block2 (join block3 (join block4 (join block5 (join block6 (join block7 (join block8 (join block9 (join block10 (join block11 (join block12 (join block13 (join block14 (join block15 (join block16 (join block17 (join block18 finish))))))))))))))))))) start

-- The small prime for each row is supplied as a candidate. Its primality
-- and rank are independently checked against the certified wheel table.
private def smallPrime (j : ℕ) := (0x212daf84b4d612cfb84b3d612cdb84b1a612c5f849a6e11d05845dbe0e867826c1e087c38208f607ded80b7fdfa8137e3a55f84097c5275f12eb7c492deca0978d52de26bd77b355dd1fd760c4dd5a7b7569a5d5a5775692dd5a1b7564c5d58d975620dd5291744ee5d13af744bbdd12d7744825cda557367a5ca5737294ddca51f7289d5c9ac5720225c804971ff45c753371d1ddc68e5711f5dc40b371011dc1225703bedbfd5d6fededbfb516f26b5b73556dba25b65ff6c9e45b222d6be605af8a96b875d98afd64ba35891496080556cd6958d745570a950651d40b614f92353d16d4bdff52f7e74b04952871d49b97d24ccd49237d1f4d347d0dd1f3d545a2950bb69425c6d0618141854d060e7418395060c941831d060a94180f5026493e3d8cf8f513e3d2cf70e739289ce2b7d35986cd291733536cc98a532624cc1cd53071e4b9a852e696cb09152b808cace292a7a0ca9d2929e97ca7a1329e04ca6633299534a553928c8c4a318f253ea4745ab1ad76c5ac1915023c444370b20f4255a908702c1aba9 >>> (22*j)) % 4194304

private def packed (j : Fin 143) : ℕ :=
  Nat.land (Nat.shiftRight 0x67be74a5682a749e68c2749b68f2749a674a74996646749166567490631a74275e86737b620a731e65166fde4eba6a8a4bbe69374dce68d84f26688b4cce63124bfa59e244325821453e576e2dfa4fce28924faf28be4fa63a124aa440e6403a3d563f30268e3b5d19f6398732a2340e1dfa3135295a31341e5231321f0631311dbe312e1dfa31211e52311b1dd6311511ee30aa20da2c4321062c4220fa2c39211a2c37215e2c2a1a7a285f1b1e2858097224b2077624ae067224ab0172247b02ba23e80bde22270c5622220d4a22160cf6214d0e8a213f0bd6207406021e1700021d96008e1d8c14a21a5615761a241e4e1904149218e313fa18e120f615531b5e0f5a22c60ef423760e6933fa0a0c35fa09aa409a06d3414206c4339a052e2acded6e3725e6f44abddbfa3741d41c5d61bc7449bdb1bc59a1a3c953dd8b714ae18a7a30c587c228d9865f2e8176d82e8576d64d01730a49bd6eef4f696d1f461d6ad043e16a9259896470590164655941645e23fd5a540c114de206614b36049547580819475405a1474d05bd474c05cd474b065d474a05bd474903414741126d431a2325385423e5385119bd385032a136173a4120d246ed1e9a45f5103059c10bbb5ae905894e0901304e95012f4a8cf8064cb4f7fe4030ee553f7cee514778e3a84850e0a94388df4f4e10dbc04e54dba34cf8d9044cf8d9004c38d8de36c4d78d3234d77a3464d6414a40d3a949ecd39d4eecc2cf6ba49b447798903a4f6c7ba14e70734b4c245f54287c408b3cb83720561432404a5028a9 (32*j.val)) 4294967295

set_option maxRecDepth 24000 in
set_option maxHeartbeats 32000000 in
private theorem links : ∀ j : Fin 143,
    checks allRows ((packed j) &&& 262143) (smallPrime j.val) (packed j / 262144) = true := by
  decide +kernel

end PrimeWindows

open PrimeWindows in
theorem OMA.solution : OMA.R_OeisA247824_conjecture_1_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro j
  exact derive allRows checked _ _ _ (links j)

