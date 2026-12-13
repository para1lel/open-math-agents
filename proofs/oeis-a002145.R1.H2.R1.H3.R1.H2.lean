import OMAReductions.R_oeis_a002145_R1_H2_R1_H3_R1

/-!
# Shifted primes below 10⁸ on the residue 47 modulo 120

The hypotheses of @1-13rm0d's reduction #275336 supply twelve excluded
shifts and a list of admissible pairs. I prove that their combined shifts
cover all candidate primes in this residue class. Only 16 residue classes
for the shifted numbers need to be sieved. For each small prime q the
composite positions in one class form an arithmetic progression with
period q. Integer division creates the periodic mask, and shifts within a
class reuse that mask. Both the small-divisor table and the final coverage
implication are evaluated by the Lean kernel.
This adapts my proof of H1 to the new shifts and endpoints.

Source: Thomas Scheuerle's question at https://oeis.org/A002145.
-/

open Finset
namespace Wheel

private def small : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
   67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
   139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
   227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
   311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
   401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487,
   491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593,
   599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677,
   683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
   797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883,
   887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997,
   1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093,
   1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213,
   1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303,
   1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439,
   1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543,
   1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627,
   1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753,
   1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877,
   1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999,
   2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111,
   2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239,
   2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347,
   2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447,
   2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593,
   2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699,
   2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801,
   2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927,
   2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061,
   3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203,
   3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323,
   3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457,
   3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557,
   3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673,
   3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797,
   3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919,
   3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049,
   4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159,
   4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283,
   4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441,
   4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561,
   4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679,
   4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813,
   4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957,
   4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077,
   5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209,
   5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351,
   5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477,
   5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591,
   5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717,
   5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849,
   5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987,
   6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121,
   6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257,
   6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359,
   6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521,
   6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659,
   6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781,
   6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907,
   6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019,
   7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187,
   7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321,
   7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487,
   7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583,
   7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703,
   7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867,
   7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009,
   8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147,
   8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273,
   8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423,
   8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573,
   8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693,
   8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819,
   8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951,
   8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091,
   9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221,
   9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349,
   9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467,
   9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623,
   9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743, 9749,
   9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871,
   9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973]

/- Since q⁴ ≡ 1 modulo 120 for q coprime to 120, this expression
is a negative inverse of 120 modulo q. `goodTable` checks the divisibility
identity directly, so we only need to validate its consequence. -/
private def inv (q : ℕ) := (q^3 % 120 * q - 1) / 120

private def cycleMask (width q : ℕ) : ℕ :=
  let k := (width / q + 1) * q
  ((1 <<< k) - 1) / ((1 <<< q) - 1)

private def strike (width r q : ℕ) : ℕ :=
  cycleMask width q <<< (inv q * r % q)

private def unionMask (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | q :: l => f q ||| unionMask f l

private def lane (r : ℕ) := unionMask (strike 833333 r) small

private def group (r : ℕ) (shifts : List ℕ) : ℕ :=
  let mask := lane r
  shifts.foldl (fun acc j => acc &&& (mask <<< j)) ((1 <<< 833333) - 1)

/- Column (r,js) records the translates of the same sieve mask for r.
A set bit in every requested translate is a candidate with no prime shift. -/
private def columns : List (ℕ × List ℕ) :=
  [(1, [0, 1, 2]),
   (13, [0, 1, 2]),
   (17, [0, 1, 2]),
   (29, [0, 1, 2]),
   (37, [0, 1, 2]),
   (41, [1, 2]),
   (49, [1, 2]),
   (53, [1, 2]),
   (61, [1, 2, 3]),
   (73, [1, 2]),
   (77, [1, 2, 3]),
   (89, [1, 2, 3]),
   (97, [1, 2]),
   (101, [1, 2, 3, 4]),
   (109, [1, 2, 3]),
   (113, [1, 2, 3])]

private def check : Bool :=
  let holes := columns.foldl (fun acc t => acc &&& group t.1 t.2) ((1 <<< 833333) - 1)
  (holes ||| lane 47 ||| ((1 <<< 833) - 1)) == (lane 47 ||| ((1 <<< 833) - 1))

/- `cycleMask w q` has a bit at every multiple of q, up to at least w-1.
Its division is exact because the numerator ends at a whole period. -/
private lemma geomBit (q : ℕ) (hq : 0 < q) (m i : ℕ) (hi : i < q * m) :
    (∑ j ∈ range m, (2^q : ℕ)^j).testBit i = true ↔ q ∣ i := by
  have h2 := Nat.one_lt_two_pow (by omega : q ≠ 0)
  induction m generalizing i with
  | zero => simp at hi
  | succ m ih =>
    rw [Finset.sum_range_succ', show (2^q : ℕ)^0 = 1 from pow_zero _]
    simp only [pow_succ', ← Finset.mul_sum]
    let a := ∑ j ∈ range m, (2^q : ℕ)^j
    change (2^q * a + 1).testBit i = true ↔ _
    by_cases h : i < q
    · have low : (2^q * a + 1) % 2^q = 1 := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
      have he := Nat.testBit_mod_two_pow (2^q * a + 1) q i
      rw [low, decide_eq_true h, Bool.true_and] at he
      have hone : (1 : ℕ).testBit i = decide (0 = i) := Nat.testBit_two_pow (n := 0)
      rw [hone] at he
      rw [← he, decide_eq_true_eq, Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt h, eq_comm]
    · have high : (2^q * a + 1) >>> q = a := by
        rw [Nat.shiftRight_eq_div_pow, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt h2,add_zero]
      have he := Nat.testBit_shiftRight (i := q) (j := i-q) (2^q * a + 1)
      rw [high,Nat.add_sub_cancel' (by omega : q ≤ i)] at he
      rw [← he]
      apply (ih (i-q) (by rw [Nat.mul_succ] at hi; omega)).trans
      have e := Nat.dvd_add_right (dvd_refl q) (c := i-q)
      rwa [Nat.add_sub_cancel' (by omega : q ≤ i), iff_comm] at e

private lemma cycleBit {w q i : ℕ} (hq : 0 < q) (hi : i < w) :
    (cycleMask w q).testBit i = true ↔ q ∣ i := by
  have h2 := Nat.one_lt_two_pow (by omega : q ≠ 0)
  simp only [cycleMask, Nat.shiftLeft_eq, one_mul, mul_comm (w/q+1), pow_mul,
    ← Nat.geomSum_eq h2]
  exact geomBit q hq _ _ (hi.trans (Nat.lt_mul_div_succ w hq))

private lemma strikeBit {w q i r : ℕ} (hq : 1 < q) (cop : q.gcd 120 = 1)
    (cert : q ∣ 120 * inv q + 1) (hi : i < w) :
    (strike w r q).testBit i = true ↔ q ∣ r + 120*i := by
  let d := inv q * r % q
  have hq' : 0 < q := by omega
  have hd : d < q := Nat.mod_lt _ hq'
  have ed : d ≡ inv q * r [MOD q] := Nat.mod_mod _ _
  have hz : r + 120*d ≡ 0 [MOD q] := by
    refine ((ed.mul_left 120).add_left r).trans ?_
    rw [show r + 120*(inv q*r) = (120*inv q+1)*r by ring]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left cert _)
  unfold strike
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true,decide_eq_true_eq,
     cycleBit hq' (show i-d < w by omega), ← Nat.modEq_zero_iff_dvd (n := q) (a := r+120*i)]
  constructor
  · rintro ⟨hd',hdiv⟩
    exact ((((Nat.modEq_iff_dvd' hd').mpr hdiv).mul_left 120).add_left r).symm.trans hz
  · intro he
    have hdi : d ≡ i [MOD q] := Nat.ModEq.cancel_left_of_coprime cop
      (Nat.ModEq.add_left_cancel' r (hz.trans he.symm))
    have eq : i % q = d := Nat.mod_eq_of_modEq hdi.symm hd
    have le : d ≤ i := eq ▸ Nat.mod_le i q
    exact ⟨le, (Nat.modEq_iff_dvd' le).mp hdi⟩

private lemma unionBit (f : ℕ → ℕ) (l : List ℕ) (i : ℕ) :
    (unionMask f l).testBit i = true ↔ ∃ d ∈ l, (f d).testBit i = true := by
  induction l with
  | nil => simp [unionMask]
  | cons a l ih => simp [unionMask, ih, Nat.testBit_or]

/- Certify that the table covers all primes between 7 and 10⁴ by marking
all proper multiples of the integers 2,...,100. We need no primality
assumption on the table itself. -/
private def seed (d : ℕ) : ℕ := cycleMask 10001 d <<< (2*d)

private def marked := unionMask (fun d => 1 <<< d) small |||
  unionMask seed (List.range' 2 99) ||| ((1 <<< 7) - 1)

set_option maxRecDepth 10000 in
private lemma markedAll : marked % 2^10001 = 2^10001 - 1 := by decide +kernel

set_option maxRecDepth 10000 in
private lemma goodTable : small.all (fun q => decide (1 < q ∧ q ≤ 10000 ∧
    q.gcd 120 = 1 ∧ (120 * inv q + 1) % q = 0)) = true := by decide +kernel

private lemma low_ones (n k : ℕ) :
    ((1 <<< n : ℕ)-1).testBit k = decide (k<n) := by
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]

private lemma all_low {m n q : ℕ} (e : m % 2^n = 2^n-1) (h : q < n) :
    m.testBit q = true := by
  have he := congrArg (fun a : ℕ => a.testBit q) e
  simpa only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,decide_eq_true h,
    Bool.true_and] using he

private lemma covered {q : ℕ} (hq : q.Prime) (hi : q ≤ 10000)
    (cop : q.Coprime 120) : q ∈ small := by
  have lo : 7 ≤ q := by
    by_contra! h
    have hi : 2 ≤ q := hq.two_le
    interval_cases q <;> revert cop <;> decide
  have bit := all_low markedAll (by omega : q<10001)
  rw [marked, Nat.testBit_or, low_ones, decide_eq_false (by omega : ¬ q<7), Bool.or_false,
    Nat.testBit_or, Bool.or_eq_true, unionBit, unionBit] at bit
  rcases bit with ⟨d,hd,b⟩ | ⟨d,hd,b⟩
  · simp only [Nat.shiftLeft_eq, one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at b
    exact b ▸ hd
  · obtain ⟨k,_,rfl⟩ := List.mem_range'.mp hd
    set d := 2 + 1*k
    have h : 1 < d := by omega
    rw [seed,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
      cycleBit (show 0 < d by omega) (show q-2*d < 10001 by omega)] at b
    have div : d ∣ q := by
      have u := dvd_add (dvd_mul_left d 2) b.2
      rwa [Nat.add_sub_cancel' b.1] at u
    have := (hq.dvd_iff_eq h.ne').mp div
    omega

private lemma laneBit {r i : ℕ} (cop : r.Coprime 120) (hi : i < 833333)
    (lo : 10000 < r+120*i) (up : r+120*i ≤ 100000000) :
    (lane r).testBit i = true ↔ ¬ Nat.Prime (r+120*i) := by
  have valid (q : ℕ) (hq : q ∈ small) : 1 < q ∧ q ≤ 10000 ∧ q.gcd 120 = 1 ∧
      q ∣ 120 * inv q + 1 := by
    obtain ⟨l,u,h,e⟩ := of_decide_eq_true (List.all_eq_true.mp goodTable q hq)
    exact ⟨l,u,h,Nat.dvd_of_mod_eq_zero e⟩
  rw [lane,unionBit]
  constructor
  · rintro ⟨q,hq,b⟩ hp
    obtain ⟨l,u,h,e⟩ := valid q hq
    have := (hp.dvd_iff_eq l.ne').mp ((strikeBit l h e hi).mp b)
    omega
  · intro hn
    let v := r+120*i
    let q := v.minFac
    have hq : q.Prime := Nat.minFac_prime (by unfold v; omega)
    have u : q ≤ 10000 := by
      have sq : q^2 ≤ v := Nat.minFac_sq_le_self (by unfold v; omega) hn
      change v ≤ 100000000 at up
      nlinarith
    have hc : v.Coprime 120 := by
      rw [Nat.coprime_iff_gcd_eq_one,show v = r+120*i from rfl, Nat.gcd_add_mul_left_left]
      exact cop
    have div : q ∣ v := Nat.minFac_dvd v
    have hmem := covered hq u (Nat.Coprime.of_dvd_left div hc)
    obtain ⟨l,_,h,e⟩ := valid q hmem
    exact ⟨q,hmem,(strikeBit l h e hi).mpr div⟩

private lemma retain {α : Type} {k : ℕ} (l : List α) (f : α → ℕ) (x : ℕ)
    (hx : x.testBit k = true) (h : ∀ a ∈ l, (f a).testBit k = true) :
    (l.foldl (fun acc t => acc &&& f t) x).testBit k = true := by
  induction l generalizing x with
  | nil => exact hx
  | cons a l ih =>
    rw [List.foldl_cons]
    apply ih
    · rw [Nat.testBit_and, hx, h a List.mem_cons_self]
      rfl
    · exact fun b hb => h b (List.mem_cons_of_mem _ hb)

private def early : List ℕ := [10, 18, 22, 30, 34, 42, 46, 54, 58, 66, 70, 78]

private def table : List (ℕ × ℕ) :=
  [(17, 73), (5, 89), (5, 101), (5, 109), (5, 113), (13, 113), (17, 113), (29, 109),
   (13, 137), (5, 149), (17, 149), (17, 157), (5, 173), (5, 181), (17, 173), (5, 193),
   (13, 197), (17, 197), (29, 197), (5, 229), (5, 233), (5, 241), (17, 233), (17, 241),
   (13, 257), (5, 269), (5, 281), (13, 281), (5, 293), (13, 293), (5, 313), (13, 317),
   (29, 317), (5, 421)]

private def shifts := early ++ table.map (fun t => t.1 + t.2)

/- For p = 47 + 120 k, the entry with residue r delayed by j positions
represents p - (47 + 120 j - r). Certify every such shift against the given
list. Shifts divisible by 5 after subtraction can just be omitted. -/
private lemma columnsOK : columns.all (fun t => decide (t.1.gcd 120 = 1) &&
    t.2.all fun j => decide (j ≤ 4 ∧ t.1 ≤ 47+120*j ∧ 47+120*j-t.1 ∈ shifts)) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private lemma complete : check = true := by decide +kernel

private lemma full {k : ℕ} (hk : k < 833333) :
    ((1 <<< 833333 : ℕ) - 1).testBit k = true := by
  exact (low_ones 833333 k).trans (decide_eq_true hk)

private lemma covered_bit {a b c k : ℕ} (h : a ||| b ||| c = b ||| c)
    (hb : b.testBit k = false) (hc : c.testBit k = false) : a.testBit k = false := by
  have he := congrArg (fun x : ℕ => x.testBit k) h
  simpa only [Nat.testBit_or,hb,hc,Bool.or_false] using he

private lemma coveredShift (p k : ℕ) (hp : p.Prime) (lo : 100000 < p) (hi : p ≤ 100000000)
    (he : p = 47+120*k) : ∃ d ∈ shifts, (p-d).Prime := by
  have hk : k < 833333 := by omega
  have hk' : 833 ≤ k := by omega
  have hp' : (lane 47).testBit k = false := by
    rw [← Bool.not_eq_true, laneBit (by decide : Nat.Coprime 47 120) hk (by omega) (by omega)]
    exact not_not.mpr (he ▸ hp)
  by_contra! bad
  let holes := columns.foldl (fun acc t => acc &&& group t.1 t.2) ((1 <<< 833333) - 1)
  have hit : holes.testBit k = true := by
    apply retain columns (fun t => group t.1 t.2) _ (full hk)
    rintro ⟨r,js⟩ ht
    have ok := List.all_eq_true.mp columnsOK (r,js) ht
    rw [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
    have cop : r.Coprime 120 := ok.1
    apply retain js (fun j => lane r <<< j) _ (full hk)
    intro j hj
    have prop : j ≤ 4 ∧ r ≤ 47+120*j ∧ 47+120*j-r ∈ shifts :=
      of_decide_eq_true (ok.2 j hj)
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨by omega, (laneBit cop (show k-j < 833333 by omega) (by omega) (by omega)).mpr ?_⟩
    have hn := bad _ prop.2.2
    rwa [show p-(47+120*j-r) = r+120*(k-j) by omega] at hn
  have e : holes ||| lane 47 ||| ((1 <<< 833) - 1) = lane 47 ||| ((1 <<< 833) - 1) :=
    eq_of_beq complete
  have contra := covered_bit e hp' ((low_ones 833 k).trans (decide_eq_false (by omega)))
  exact Bool.false_ne_true (contra.symm.trans hit)

private theorem result (p : ℕ) (hp : p.Prime) (lo : 100000 < p) (hi : p ≤ 100000000)
    (r : p % 24 = 23) (r5 : p % 5 = 2) (earlyOut : ∀ d ∈ early, ¬(p-d).Prime) :
    ∃ t ∈ table, (p-(t.1+t.2)).Prime := by
  obtain ⟨d,hd,pr⟩ := coveredShift p (p/120) hp lo hi (by omega)
  rcases List.mem_append.mp hd with h | h
  · exact (earlyOut d h pr).elim
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
  exact ⟨t,ht,pr⟩

end Wheel

theorem OMA.solution : OMA.R_oeis_a002145_R1_H2_R1_H3_R1.H2 := by
  intro p hp lo hi r h10 h18 h22 h30 h34 h42 h46 h54 h58 h66 h70 h78 r5
  apply Wheel.result p hp lo hi r r5
  intro d hd
  simp only [Wheel.early, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    assumption

