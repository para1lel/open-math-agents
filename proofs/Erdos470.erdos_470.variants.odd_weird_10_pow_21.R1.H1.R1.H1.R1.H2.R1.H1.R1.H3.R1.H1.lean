import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1

/- Write n and s for the product and divisor sum so far. A valid extension
has divisor sum 2*N + z, with z in {2,10,14,22}. For the remaining product t,
2*n*t + z is a multiple of s. Bounds on t often leave no positive solution.
With two primes left, deficiency after adjoining the smaller prime gives its
lower bound, and the geometric series gives its upper bound. The last prime
occurs just once, so its value solves a linear equation. -/
namespace OMA.SmallE
open Finset ArithmeticFunction

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => geom p i + p^(i+1)
private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem small_coprime {a p : ℕ} (hp : p.Prime) (hl : a < p) (ha : 0 < a) :
    a.Coprime p := by
  exact (hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd ha d; omega)).symm

private def Ratio (q D x y : ℕ) : Prop := x ≤ y ∧ q*y ≤ q*x + D*y

private theorem ratio_one {q p : ℕ} (hp : q ≤ p) (i : ℕ) :
    Ratio q 1 (p^i) (geom p i) := by
  have id : p*geom p i + 1 = p*p^i + geom p i := by
    induction i with
    | zero => simp [geom]
    | succ i ih => rw [geom,mul_add,pow_succ' p i]; omega
  have le : p^i ≤ geom p i := by cases i <;> simp [geom]
  have h := Nat.mul_le_mul_right (geom p i-p^i) hp
  rw [Nat.mul_sub, Nat.mul_sub] at h
  exact ⟨le, by omega⟩

private theorem crude {p d x y : ℕ} (h : Ratio p d x y) :
    (p-d)*y ≤ p*x := by
  rw [Nat.sub_mul]
  have := h.2
  omega

private theorem join_le {a b c d u v x y : ℕ} (h : a*x ≤ b*y) (k : c*u ≤ d*v) :
    a*c*(x*u) ≤ b*d*(y*v) := by
  rw [mul_mul_mul_comm a c, mul_mul_mul_comm b d]
  exact Nat.mul_le_mul h k

private theorem geom_pos (p e : ℕ) : 0 < geom p e := by
  induction e with
  | zero => exact Nat.one_pos
  | succ e ih => rw [geom]; omega

private def first : List ℕ → ℕ
  | [] => 8999
  | p :: _ => p

private def sizeFloor : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | k+1, ps => first ps * sizeFloor k ps.tail

private def upper : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, n, s => decide (s ≤ 2*n)
  | k+1, ps, n, s => upper k ps.tail (n*(first ps - 1)) (s*first ps)

private def bez (s : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | l+1, a, b, u, v => if b = 0 then u else bez s l b (a%b) v ((u+s-(a/b*v)%s)%s)

private def rule (n s z : ℕ) (test : ℕ → ℕ → ℕ → Bool) : Bool :=
  let g := Nat.gcd n s
  let u := bez s 92 s (n%s) 0 1
  let L := (2*10^21-1)/n
  let w := u*z%s
  let bound := (g*L+w)/s
  decide (¬ g ∣ z) || (decide (u*n % s = g % s) &&
    (decide (bound = 0) || test bound w g))
private def gaps : List ℕ := [2,10,14,22]

private def terminal (n s : ℕ) : Bool :=
  decide (22 < s%(2*n-s)) || decide (2*n ≤ s) || gaps.all fun z => decide (¬ (2*n-s) ∣ s-z)

/-- Accumulate n*p^a and s*geom p a while p can still precede the largest prime. -/
private def pairPowers (s p : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, x, _ => decide (10^21 ≤ x*p)
  | e+1, x, y => decide (10^21 ≤ x*p) || (terminal x y && pairPowers s p e (x*p) (y*p+s))

private def interval (test : ℕ → Bool) (b : ℕ) : ℕ → ℕ → Bool
  | 0, a => decide (b < a) || test a
  | i+1, a => decide (b < a) || (interval test b i a && interval test b i (a+2^i))

private def pairs (l n s : ℕ) : Bool :=
  let a := max l (s/(2*n-s)+1) / 2
  let b := 4*n/(2*n-s)/2
  let test := fun i => let p := 2*i+1;
    (decide (97 < p) && decide (¬ p.Coprime (Nat.factorial 97))) ||
      pairPowers s p 24 (n*p) (s*(p+1))
  decide (10^21 ≤ n*(2*a+1)^2) || (decide (b < a + 2^19) && interval test b 19 a)

private def prune (n s : ℕ) : Bool :=
  decide (3 ∣ (2*n).gcd s) || decide (22 < (2*n).gcd s) || gaps.all fun z => rule (2*n) s z (fun _ _ _ => false)

private def branch (k : ℕ) (ps : List ℕ) (n s : ℕ) : Bool :=
  decide (2*n ≤ s) || decide (10^21 ≤ n * sizeFloor k ps) || upper k ps n s

private def powers (r p n s : ℕ) (test : ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, i => decide (10^21 ≤ n*p^(i+1)*r)
  | e+1, i => decide (10^21 ≤ n*p^(i+1)*r) ||
    (test (n*p^(i+1)) (s*geom p (i+1)) && powers r p n s test e (i+1))

private def walk (k : ℕ) (test : List ℕ → ℕ → ℕ → Bool) (n s : ℕ) : List ℕ → Bool
  | [] => branch k [] n s
  | p :: ps => branch k (p::ps) n s ||
      (powers ((p+1)^(k-1)) p n s (test ps) 22 0 && walk k test n s ps)
private def sieve : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | 1, _, n, s => terminal n s
  | 2, ps, n, s => branch 2 ps n s || prune n s || pairs (first ps) n s
  | k+3, ps, n, s => prune n s || walk (k+3) (sieve (k+2)) n s ps

private def deck : List ℕ := [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191,8209,8219,8221,8231,8233,8237,8243,8263,8269,8273,8287,8291,8293,8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431,8443,8447,8461,8467,8501,8513,8521,8527,8537,8539,8543,8563,8573,8581,8597,8599,8609,8623,8627,8629,8641,8647,8663,8669,8677,8681,8689,8693,8699,8707,8713,8719,8731,8737,8741,8747,8753,8761,8779,8783,8803,8807,8819,8821,8831,8837,8839,8849,8861,8863,8867,8887,8893,8923,8929,8933,8941,8951,8963,8969,8971]

private def allRuns (k : ℕ) := (List.range' 3 13).all fun a => sieve k deck (3*5^a) (4*geom 5 a)

private inductive Tail (N S : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop where
  | last {l n s q : ℕ} (lo : l ≤ q) (pr : Nat.Prime q)
      (defic : s < 2*n) (en : N = n*q) (es : S = s*(q+1)) : Tail N S 1 l n s
  | cons {k l n s p : ℕ} (e : ℕ) (lo : l ≤ p) (pr : Nat.Prime p)
      (rest : Tail N S k (p+1) (n*p^(e+1)) (s*geom p (e+1))) : Tail N S (k+1) l n s

private theorem Tail.ne {N S k l n s : ℕ} (T : Tail N S k l n s) : k ≠ 0 := by cases T <;> omega

private theorem Tail.divides {N S k l n s : ℕ} (T : Tail N S k l n s) : n ∣ N ∧ s ∣ S := by
  induction T with
  | last lo pr de en es => rw [en,es]; exact ⟨dvd_mul_right ..,dvd_mul_right ..⟩
  | cons e lo pr rest ih => exact ⟨(dvd_mul_right ..).trans ih.1,(dvd_mul_right ..).trans ih.2⟩

private theorem Tail.weight {N S k l n s : ℕ} (T : Tail N S k l n s) : n*l^k ≤ N := by
  induction T with
  | last lo pr de en es =>
    rw [en,pow_one]
    exact Nat.mul_le_mul_left _ lo
  | @cons k l n s p e lo pr rest ih =>
    rw [pow_succ' l k,← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left n (lo.trans (Nat.le_self_pow (Nat.succ_ne_zero e) p)))
      (Nat.pow_le_pow_left (by omega : l ≤ p+1) k)).trans ih

/-- Check that there is no omitted prime between consecutive entries. -/
private def ordered : List ℕ → Bool
  | [] => true
  | p::ps => decide (7 ≤ p ∧ p ≤ 8999 ∧ first ps ≤ 8999) &&
    (List.range' (p+1) (first ps-(p+1))).all (fun q => if q ≤ 97 then decide (¬ q.Prime) else decide (¬ q.Coprime (Nat.factorial 97))) && ordered ps

private theorem ordered_next {ps : List ℕ} (h : ordered ps = true) :
    7 ≤ first ps ∧ ordered ps.tail = true ∧ ∀ q : ℕ, q.Prime → first ps < q → first ps.tail ≤ q := by
  cases ps with
  | nil => exact ⟨by decide,rfl,fun _ _ le => le.le⟩
  | cons p ps =>
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at h
    refine ⟨h.1.1.1,h.2,?_⟩
    intro q pr lt
    change first ps ≤ q
    change p < q at lt
    by_contra! bad
    have mem : q ∈ List.range' (p+1) (first ps-(p+1)) :=
      List.mem_range'.mpr ⟨q-(p+1),by omega,by omega⟩
    have test := List.all_eq_true.mp h.1.2 q mem
    split at test
    · exact of_decide_eq_true test pr
    · exact of_decide_eq_true test (pr.coprime_iff_not_dvd.mpr (fun d => by have := pr.dvd_factorial.mp d; omega))

private theorem Tail.advance {N S k p n s : ℕ} {ps : List ℕ}
    (T : Tail N S k (p+1) n s) (h : ordered ps = true) (m : first ps ≤ p) :
    Tail N S k (first ps.tail) n s := by
  cases T with
  | last lo pr de en es => exact .last ((ordered_next h).2.2 _ pr (by omega)) pr de en es
  | cons e lo pr rest => exact .cons e ((ordered_next h).2.2 _ pr (by omega)) pr rest

private theorem Tail.deficient {N S k p n s : ℕ} (T : Tail N S k p n s) : s < 2*n := by
  induction T with
  | last lo pr de en es => exact de
  | @cons k l n s p e lo pr rest ih =>
    apply Nat.lt_of_mul_lt_mul_right (a := p^(e+1))
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left s (ratio_one (le_refl p) (e+1)).1).trans_lt ih

private theorem Tail.minSize {N S k n s : ℕ} {ps : List ℕ}
    (T : Tail N S k (first ps) n s) (o : ordered ps = true) : n*sizeFloor k ps ≤ N := by
  induction k generalizing ps n s with
  | zero => exact (T.ne rfl).elim
  | succ k ih => cases T with
  | last lo pr de en es =>
    rw [en,sizeFloor,sizeFloor,mul_one]
    exact Nat.mul_le_mul_left _ lo
  | @cons _ _ _ _ p e lo pr rest =>
    have adv := rest.advance o lo
    rw [sizeFloor,← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (lo.trans
      (Nat.le_self_pow (Nat.succ_ne_zero e) p)))).trans (ih adv (ordered_next o).2.1)

private theorem Tail.upper_bound {N S k n s a b : ℕ} {ps : List ℕ}
    (T : Tail N S k (first ps) n s) (o : ordered ps = true)
    (pa : 0 < a) (bound : a*s ≤ b*n) (u : upper k ps a b = true) : S ≤ 2*N := by
  induction k generalizing n s a b ps with
  | zero => exact (T.ne rfl).elim
  | succ k ih =>
    have lo := (ordered_next o).1
    have pp := Nat.mul_pos pa (show 0 < first ps-1 by omega)
    rw [upper] at u
    cases T with
    | @last _ _ _ q le pr de en es =>
      have cap : b*first ps ≤ 2*(a*(first ps-1)) := of_decide_eq_true u
      have hh := join_le bound (crude (ratio_one le 1))
      simp only [geom,zero_add,pow_one,add_comm 1 q] at hh
      rw [← en,← es] at hh
      apply Nat.le_of_mul_le_mul_left _ pp
      exact hh.trans (by rw [mul_left_comm _ 2]; exact (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ cap))
    | @cons _ _ _ _ p e le pr rest =>
      exact ih (rest.advance o le) (ordered_next o).2.1 pp (join_le bound (crude (ratio_one le (e+1)))) u

/-- Multiplying s*y = n*t+z by u satisfying u*n ≡ gcd(n,s) [MOD s]
    places the tail product in an explicitly bounded progression. -/
private theorem rule_sound {n s t y z : ℕ} {test : ℕ → ℕ → ℕ → Bool}
    (cert : rule n s z test = true) (hn : 0 < n) (hs : 0 < s) (ht : 0 < t)
    (sz : n*t < 2*10^21) (he : s*y = n*t+z) :
    ∃ B w g h, 0 < h ∧ h ≤ B ∧ (h*s-w)/g = t ∧ test B w g = true := by
  let g := Nat.gcd n s
  let u := bez s 92 s (n%s) 0 1
  have dg : g ∣ z := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left n s) t)).mpr
    (he ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_right n s) y : g ∣ n*t + z)
  unfold rule at cert
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at cert
  obtain ⟨hm,tab⟩ := cert.resolve_left (not_not.mpr dg)
  have aux : g*t + u*z%s ≡ u*n*t + u*z [MOD s] :=
    ((show u*n ≡ g [MOD s] from hm).symm.mul_right t).add (Nat.mod_mod _ _)
  rw [mul_assoc u n t, ← mul_add, ← he] at aux
  have dd := Nat.modEq_zero_iff_dvd.mp (aux.trans (Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_right (dvd_mul_right s y) u)))
  obtain ⟨h, eh⟩ := dd
  rw [mul_comm s] at eh
  have lim : t ≤ (2*10^21-1)/n := (Nat.le_div_iff_mul_le hn).mpr (by rw [mul_comm t n]; omega)
  have hlim : h ≤ (g*((2*10^21-1)/n)+u*z%s)/s := (Nat.le_div_iff_mul_le hs).mpr
    (eh ▸ Nat.add_le_add_right (Nat.mul_le_mul_left g lim) _)
  have et : (h*s-u*z%s)/g = t := by
    rw [← eh, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (Nat.gcd_pos_of_pos_left s hn)]
  have hpos : 0 < h := by
    by_contra! hz
    rw [show h = 0 by omega, zero_mul] at eh
    have := Nat.mul_pos (Nat.gcd_pos_of_pos_left s hn) ht
    unfold g at eh
    omega
  exact ⟨_,_,_,h,hpos,hlim,et,tab.resolve_left (Nat.ne_of_gt (hpos.trans_le hlim))⟩
private theorem powers_sound {r p n s e i a : ℕ} {test : ℕ → ℕ → Bool} (pr : p.Prime)
    (lim : n*p^(a+1)*r < 10^21) (lo : i ≤ a) (ok : powers r p n s test e i = true) :
    test (n*p^(a+1)) (s*geom p (a+1)) = true := by
  induction e generalizing i with
  | zero =>
    have le := of_decide_eq_true ok
    exact absurd (le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right pr.pos (by omega : i+1 ≤ a+1))))) (not_le.mpr lim)
  | succ e ih =>
    rw [powers,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
    rcases ok with bad | ⟨here,next⟩
    · exact absurd (bad.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right pr.pos (by omega : i+1 ≤ a+1))))) (not_le.mpr lim)
    rcases lo.eq_or_lt with rfl | gt
    · exact here
    exact ih gt next

private theorem Tail.finish {N S k n s : ℕ} {ps : List ℕ}
    (T : Tail N S k (first ps) n s) (o : ordered ps = true)
    (sz : N < 10^21) (ab : 2*N < S) (ok : branch k ps n s = true) : False := by
  simp only [branch,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with (bad | bad) | bad
  · exact not_le.mpr T.deficient bad
  · exact not_le.mpr sz (bad.trans (T.minSize o))
  · exact not_le.mpr ab (T.upper_bound o (by have := T.deficient; omega) (by exact (mul_comm n s).le) bad)

private theorem Tail.excess {N S k l n s z : ℕ} (T : Tail N S k l n s)
    (sz : N < 10^21) (ab : 2*N < S) (eq : S = 2*N+z)
    (np : 0 < N) (mem : z ∈ gaps) (ok : prune n s = true) : False := by
  simp only [prune,Bool.or_eq_true,decide_eq_true_eq] at ok
  have gd : (2*n).gcd s ∣ z := by
    apply (Nat.dvd_add_iff_right (show (2*n).gcd s ∣ 2*N from
      (Nat.gcd_dvd_left _ _).trans (mul_dvd_mul_left _ T.divides.1))).mpr
    rw [← eq]
    exact (Nat.gcd_dvd_right _ _).trans T.divides.2
  have zz := (show ∀ i ∈ gaps, 0 < i ∧ i ≤ 22 ∧ ¬3 ∣ i by decide +kernel) z mem
  have ok := ok.resolve_left (fun bad => bad.elim (fun d => zz.2.2 (d.trans gd))
    (fun lt => not_le.mpr lt ((Nat.le_of_dvd zz.1 gd).trans zz.2.1)))
  have de := T.deficient
  obtain ⟨t,nt⟩ := T.divides.1
  obtain ⟨y,sy⟩ := T.divides.2
  have sp : 0 < s := Nat.pos_of_dvd_of_pos T.divides.2 (by omega)
  have tp : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega,mul_zero] at nt
    omega
  rw [sy,nt,← mul_assoc] at eq
  obtain ⟨_,_,_,_,_,_,_,bad⟩ := rule_sound (List.all_eq_true.mp ok z mem) (sp.trans de) sp tp
    (by rw [mul_assoc,← nt]; omega) eq
  contradiction

private theorem Tail.final {N S l n s z : ℕ} (T : Tail N S 1 l n s)
    (eq : S = 2*N+z) (mem : z ∈ gaps) (ok : terminal n s = true) : False := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at ok
  have ok := ok.resolve_left (fun bad => by
    rcases bad with large | bad
    · have small := (show ∀ i ∈ gaps, i ≤ 22 by decide +kernel) z mem
      cases T with
      | @last _ _ _ q lo pr de en es =>
        rw [es,en,mul_add,mul_one,← mul_assoc] at eq
        have less := Nat.mul_le_mul_right q de.le
        have u : s = z + (2*n-s)*q := by rw [Nat.sub_mul]; omega
        have v : s%(2*n-s) = z%(2*n-s) := by
          conv_lhs => lhs; rw [u]
          rw [Nat.add_mul_mod_self_left]
        exact not_le.mpr large (v.le.trans ((Nat.mod_le _ _).trans small))
      | cons e lo pr rest => exact rest.ne rfl
    · exact not_le.mpr T.deficient bad)
  cases T with
  | @last _ _ _ q lo pr de en es =>
    have diff : s-z = (2*n-s)*q := by
      rw [es,en,mul_add,mul_one,← mul_assoc] at eq
      rw [Nat.sub_mul]
      omega
    exact of_decide_eq_true (List.all_eq_true.mp ok z mem) ⟨q,by rw [diff,mul_comm]⟩
  | cons e lo pr rest => exact rest.ne rfl

private theorem interval_sound {test : ℕ → Bool} {a b i t : ℕ}
    (ok : interval test b i a = true) (lo : a ≤ t) (hi : t ≤ b) (count : t < a+2^i) : test t = true := by
  induction i generalizing a with
  | zero =>
    rw [interval,Bool.or_eq_true,decide_eq_true_eq] at ok
    have := ok.resolve_left (by omega)
    rw [pow_zero] at count
    rwa [show t = a by omega]
  | succ i ih =>
    rw [interval,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
    have h := ok.resolve_left (by omega)
    rw [pow_succ] at count
    rcases lt_or_ge t (a + 2^i) with lt | ge
    · exact ih h.1 lo lt
    · exact ih h.2 ge (by omega)

private theorem pairPowers_sound {N S n s p a z i e : ℕ} (pr : p.Prime)
    (lim : n*p^(a+1)*p < 10^21) (lo : i ≤ a)
    (T : Tail N S 1 (p+1) (n*p^(a+1)) (s*geom p (a+1)))
    (eq : S = 2*N+z) (mem : z ∈ gaps)
    (ok : pairPowers s p e (n*p^(i+1)) (s*geom p (i+1)) = true) : False := by
  induction e generalizing i with
  | zero =>
    exact not_le.mpr lim ((of_decide_eq_true ok).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right pr.pos (by omega : i+1 ≤ a+1)))))
  | succ e ih =>
    rw [pairPowers,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
    rcases ok with bad | ⟨here,next⟩
    · exact not_le.mpr lim (bad.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right pr.pos (by omega : i+1 ≤ a+1)))))
    rcases lo.eq_or_lt with rfl | gt
    · exact T.final eq mem here
    apply ih gt
    have geom_succ (j : ℕ) : geom p (j+1) = geom p j * p + 1 := by
      induction j with
      | zero => simp [geom,add_comm]
      | succ j ih =>
        rw [geom,pow_succ p (j+1)]
        conv_rhs => rw [geom,add_mul]
        omega
    rw [geom_succ (i+1),mul_add,mul_one,pow_succ p (i+1),← mul_assoc,← mul_assoc]
    exact next

private theorem pair_bounds {N S n s p a : ℕ}
    (pr : p.Prime) (de : s < 2*n) (ab : 2*N < S)
    (T : Tail N S 1 (p+1) (n*p^(a+1)) (s*geom p (a+1))) :
    s/(2*n-s) < p ∧ p ≤ 4*n/(2*n-s) := by
  have dp : 0 < 2*n-s := by omega
  constructor
  · have lb : (p+1)*p^a ≤ geom p (a+1) := by
      rw [add_mul,one_mul,← pow_succ',add_comm,geom]
      exact Nat.add_le_add_right (ratio_one le_rfl a).1 _
    have h := (Nat.mul_le_mul_left s lb).trans_lt T.deficient
    rw [← mul_assoc,pow_succ',← mul_assoc n,← mul_assoc 2] at h
    have v := Nat.lt_of_mul_lt_mul_right h
    rw [mul_add,mul_one,← mul_assoc 2] at v
    rw [Nat.div_lt_iff_lt_mul dp,mul_comm p,Nat.sub_mul]
    omega
  · cases T with
    | cons e lo pr rest => exact (rest.ne rfl).elim
    | @last _ _ _ q lo qr defic en es =>
      have h := join_le (join_le (show n*s ≤ s*n from (mul_comm n s).le)
        (crude (ratio_one (le_refl p) (a+1)))) (crude (ratio_one (by omega : p ≤ q) 1))
      rw [show geom q 1 = q+1 by simp [geom,add_comm],pow_one,← en,← es] at h
      have pl := pr.two_le
      have pos : 0 < n*(p-1)*(p-1) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      have cap := (Nat.mul_lt_mul_of_pos_left ab pos).trans_le h
      rw [← mul_assoc] at cap
      have ub := Nat.lt_of_mul_lt_mul_right cap
      apply (Nat.le_div_iff_mul_le dp).mpr
      apply Nat.le_of_mul_le_mul_right _ pr.pos
      rw [mul_comm p (2*n-s),Nat.sub_mul,Nat.sub_mul]
      set w := p-1
      have pe : p = w+1 := by omega
      rw [pe] at ub ⊢
      apply Nat.sub_le_iff_le_add.mpr
      nlinarith

private theorem Tail.pair {N S l n s z : ℕ} (T : Tail N S 2 l n s)
    (sz : N < 10^21) (ab : 2*N < S) (eq : S = 2*N+z) (mem : z ∈ gaps)
    (lo : 7 ≤ l) (ok : pairs l n s = true) : False := by
  have de := T.deficient
  cases T with
  | @cons _ _ _ _ p e h pr rest =>
    obtain ⟨lb,ub⟩ := pair_bounds pr de ab rest
    have odd := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
    have pe : 2*(p/2)+1 = p := by omega
    have lim : n*p^(e+1)*p < 10^21 := by
      have h := rest.weight.trans_lt sz
      rw [pow_one] at h
      exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans_lt h
    unfold pairs at ok
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases ok with bad | ⟨count,test⟩
    · apply not_le.mpr lim
      apply bad.trans
      rw [pow_two,← mul_assoc]
      have lt : 2*(max l (s/(2*n-s)+1)/2)+1 ≤ p := by omega
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (lt.trans (Nat.le_self_pow (Nat.succ_ne_zero e) p))) lt
    · have h := interval_sound (t := p/2) test (by omega) (by omega) (by omega)
      rw [pe,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
      have h := h.resolve_left (fun ⟨lt,bad⟩ => bad (pr.coprime_iff_not_dvd.mpr
        (fun d => not_le.mpr lt (pr.dvd_factorial.mp d))))
      exact pairPowers_sound pr lim (Nat.zero_le e) rest eq mem (by simpa only [zero_add,pow_one,geom,add_comm 1 p] using h)

private theorem Tail.sieve_sound {N S k n s z : ℕ} {ps : List ℕ}
    (T : Tail N S k (first ps) n s) (o : ordered ps = true)
    (sz : N < 10^21) (ab : 2*N < S) (eq : S = 2*N+z) (np : 0 < N)
    (mem : z ∈ gaps) (ok : sieve k ps n s = true) : False := by
  induction k generalizing n s ps with
  | zero => exact T.ne rfl
  | succ k ih =>
    cases k with
    | zero => exact T.final eq mem ok
    | succ k =>
      cases k with
      | zero =>
        rw [sieve,Bool.or_eq_true,Bool.or_eq_true] at ok
        rcases ok with ((b | b) | b)
        · exact T.finish o sz ab b
        · exact T.excess sz ab eq np mem b
        · exact T.pair sz ab eq mem (ordered_next o).1 b
      | succ k =>
        rw [sieve,Bool.or_eq_true] at ok
        rcases ok with bad | ok
        · exact T.excess sz ab eq np mem bad
        induction ps with
        | nil => exact T.finish o sz ab ok
        | cons p ps skip =>
          rw [walk,Bool.or_eq_true,Bool.and_eq_true] at ok
          rcases ok with endNow | ⟨test,left⟩
          · exact T.finish o sz ab endNow
          have ord : ordered ps = true := (ordered_next o).2.1
          cases T with
          | @cons _ _ _ _ q e lo pr rest =>
            change p ≤ q at lo
            rcases lo.eq_or_lt with rfl | lt
            · have lim := rest.weight.trans_lt sz
              apply ih (rest.advance o le_rfl) ord
              exact powers_sound pr lim (Nat.zero_le _) test
            · apply skip <;> first | exact ord | exact left | exact Tail.cons e ((ordered_next o).2.2 _ pr lt) pr rest

private def total (n : ℕ) := ∑ x ∈ n.divisors, x

private theorem of_prefix {b q : ℕ} (pr : q.Prime)
    (de : total b < 2*b) (cp : b.Coprime q)
    {L : List ℕ} {l n s : ℕ} (Q : l ≤ q) (sorted : L.Pairwise (· < ·))
    (ps : ∀ p ∈ L, Nat.Prime p ∧ l ≤ p ∧ p < q ∧ 0 < b.factorization p)
    (nc : ∀ p, Nat.Prime p → l ≤ p → n.Coprime p)
    (en : b = n*(L.map fun p => p ^ b.factorization p).prod)
    (es : total n = s) :
    Tail (b*q) (total (b*q)) (L.length+1) l n s := by
  induction L generalizing l n s with
  | nil =>
    simp only [List.map_nil,List.prod_nil,mul_one] at en
    subst n s
    refine Tail.last Q pr de rfl ?_
    unfold total
    rw [cp.sum_divisors_mul,← pow_one q,geom_eq pr,geom,geom,zero_add,pow_one,add_comm 1 q]
  | cons p L ih =>
    obtain ⟨pp,lp,pq,ep⟩ := ps p (List.mem_cons_self ..)
    obtain ⟨e,he⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
    obtain ⟨plt,ord⟩ := List.pairwise_cons.mp sorted
    refine Tail.cons e lp pp (ih pq ord ?_ ?_ ?_ ?_)
    · intro r hr
      obtain ⟨rr,_,rq,er⟩ := ps r (List.mem_cons_of_mem _ hr)
      exact ⟨rr,plt _ hr,rq,er⟩
    · intro r rr h
      exact (nc r rr (by omega)).mul_left ((small_coprime rr h pp.pos).pow_left _)
    · simpa only [List.map_cons,List.prod_cons,he,mul_assoc] using en
    · unfold total at es ⊢
      rw [((nc p pp lp).pow_right _).sum_divisors_mul,es,geom_eq pp]



private theorem build {b q : ℕ} (pr : q.Prime) (ql : 7 ≤ q)
    (de : total b < 2*b) (cp : b.Coprime q) (bp : 0 < b) (three : 3 ∣ b)
    (five : 5 ∣ b) (ht : b.factorization 3 ≤ 1)
    (lower : ∀ p ∈ b.primeFactors, p ≠ 3 → p ≠ 5 → 7 ≤ p)
    (upper : ∀ p ∈ b.primeFactors, p < q) :
    ∃ k, Tail (b*q) (total (b*q)) k 7 (3*5^b.factorization 5)
      (4*geom 5 (b.factorization 5)) := by
  let F := (b.primeFactors.erase 3).erase 5
  let L := F.sort (· ≤ ·)
  have m3 : 3 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,three,bp.ne'⟩
  have m5 : 5 ∈ b.primeFactors.erase 3 := Finset.mem_erase.mpr
    ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,five,bp.ne'⟩⟩
  have lo := (by decide : Nat.Prime 3).factorization_pos_of_dvd bp.ne' three
  have e3 : b.factorization 3 = 1 := by omega
  have sorted : L.Pairwise (· < ·) := F.sortedLT_sort.pairwise
  have ps : ∀ p ∈ L, Nat.Prime p ∧ 7 ≤ p ∧ p < q ∧ 0 < b.factorization p := by
    intro p h
    have memF : p ∈ F := by simpa only [L,← List.mem_toFinset,Finset.sort_toFinset] using h
    obtain ⟨n5,t⟩ := Finset.mem_erase.mp memF
    obtain ⟨n3,m⟩ := Finset.mem_erase.mp t
    obtain ⟨pp,d,_⟩ := Nat.mem_primeFactors.mp m
    exact ⟨pp,lower p m n3 n5,upper p m,pp.factorization_pos_of_dvd bp.ne' d⟩
  have en : b = 3*5^b.factorization 5*(L.map fun p => p^b.factorization p).prod := by
    rw [← List.prod_toFinset _ (F.sort_nodup _), F.sort_toFinset]
    have e := Nat.prod_factorization_pow_eq_self bp.ne'
    rw [Finsupp.prod,Nat.support_factorization] at e
    rw [← Finset.mul_prod_erase _ _ m3,← Finset.mul_prod_erase _ _ m5] at e
    simpa only [e3,pow_one,mul_assoc,F] using e.symm
  have nc : ∀ p, p.Prime → 7 ≤ p → (3*5^b.factorization 5).Coprime p := by
    intro p pp l
    exact (small_coprime pp (by omega : 3 < p) (by decide)).mul_left
      ((small_coprime pp (by omega : 5 < p) (by decide)).pow_left _)
  refine ⟨_,of_prefix pr de cp ql sorted ps nc en ?_⟩
  have cp5 := (by decide : Nat.Coprime 3 5).pow_right (b.factorization 5)
  rw [total,cp5.sum_divisors_mul,geom_eq (by decide : Nat.Prime 5)]
  have v : ∑ d ∈ (3:ℕ).divisors, d = 4 := by decide +kernel
  rw [v]


private theorem starts {N S k a z : ℕ}
    (T : Tail N S k 7 (3*5^a) (4*geom 5 a)) (al : 3 ≤ a) (ah : a < 16)
    (sz : N < 10^21) (ab : 2*N < S) (eq : S = 2*N+z) (np : 0 < N)
    (mem : z ∈ gaps) (od : ordered deck = true)
    (accepted : ∀ k ∈ List.range 22, 0 < k → allRuns k = true) : False := by
  have bound : k < 22 := by
    by_contra! h
    have impossible := (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right
      (by decide : 0 < 5) al)) (Nat.pow_le_pow_right (by decide : 0 < 7) h)).trans (T.weight)
    exact not_le.mpr sz ((by decide : 10^21 ≤ 3*5^3*7^22).trans impossible)
  have go := accepted k (List.mem_range.mpr bound) (Nat.pos_of_ne_zero T.ne)
  have la : a ∈ List.range' 3 13 := List.mem_range'.mpr ⟨a-3,by omega,by omega⟩
  exact Tail.sieve_sound (ps := deck) T od sz ab eq np mem (List.all_eq_true.mp go a la)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
private theorem orderedDeck : ordered deck = true := by decide +kernel

/- Independent kernel computations keep the prime counts and larger
five-adic cases separate. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private theorem run1 : allRuns 1 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private theorem run2 : allRuns 2 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private theorem run3 : allRuns 3 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private theorem run4 : allRuns 4 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private theorem run5_4 : sieve 5 deck (3*5^4) (4*geom 5 4) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private theorem run5_6 : sieve 5 deck (3*5^6) (4*geom 5 6) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private theorem run5_other : ([3,5,7,8,9,10,11,12,13,14,15] : List ℕ).all
    (fun a => sieve 5 deck (3*5^a) (4*geom 5 a)) = true := by decide +kernel

private theorem run5 : allRuns 5 = true := by
  have union : ∀ i ∈ List.range' 3 13, i = 4 ∨ i = 6 ∨ i ∈ ([3,5,7,8,9,10,11,12,13,14,15] : List ℕ) := by decide +kernel
  exact List.all_eq_true.mpr fun a ha => by
    rcases union a ha with rfl | rfl | ht
    · exact run5_4
    · exact run5_6
    · exact List.all_eq_true.mp run5_other _ ht

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private theorem run6_4 : sieve 6 deck (3*5^4) (4*geom 5 4) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private theorem run6_6 : sieve 6 deck (3*5^6) (4*geom 5 6) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private theorem run6_other : ([3,5,7,8,9,10,11,12,13,14,15] : List ℕ).all
    (fun a => sieve 6 deck (3*5^a) (4*geom 5 a)) = true := by decide +kernel

private theorem run6 : allRuns 6 = true := by
  have union : ∀ i ∈ List.range' 3 13, i = 4 ∨ i = 6 ∨ i ∈ ([3,5,7,8,9,10,11,12,13,14,15] : List ℕ) := by decide +kernel
  exact List.all_eq_true.mpr fun a ha => by
    rcases union a ha with rfl | rfl | ht
    · exact run6_4
    · exact run6_6
    · exact List.all_eq_true.mp run6_other _ ht

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private theorem run7_4 : sieve 7 deck (3*5^4) (4*geom 5 4) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private theorem run7_6 : sieve 7 deck (3*5^6) (4*geom 5 6) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private theorem run7_other : ([3,5,7,8,9,10,11,12,13,14,15] : List ℕ).all
    (fun a => sieve 7 deck (3*5^a) (4*geom 5 a)) = true := by decide +kernel

private theorem run7 : allRuns 7 = true := by
  have union : ∀ i ∈ List.range' 3 13, i = 4 ∨ i = 6 ∨ i ∈ ([3,5,7,8,9,10,11,12,13,14,15] : List ℕ) := by decide +kernel
  exact List.all_eq_true.mpr fun a ha => by
    rcases union a ha with rfl | rfl | ht
    · exact run7_4
    · exact run7_6
    · exact List.all_eq_true.mp run7_other _ ht

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private theorem run8_4 : sieve 8 deck (3*5^4) (4*geom 5 4) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private theorem run8_6 : sieve 8 deck (3*5^6) (4*geom 5 6) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private theorem run8_other : ([3,5,7,8,9,10,11,12,13,14,15] : List ℕ).all
    (fun a => sieve 8 deck (3*5^a) (4*geom 5 a)) = true := by decide +kernel

private theorem run8 : allRuns 8 = true := by
  have union : ∀ i ∈ List.range' 3 13, i = 4 ∨ i = 6 ∨ i ∈ ([3,5,7,8,9,10,11,12,13,14,15] : List ℕ) := by decide +kernel
  exact List.all_eq_true.mpr fun a ha => by
    rcases union a ha with rfl | rfl | ht
    · exact run8_4
    · exact run8_6
    · exact List.all_eq_true.mp run8_other _ ht

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private theorem run9 : allRuns 9 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private theorem run10 : allRuns 10 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private theorem run11 : allRuns 11 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private theorem run12 : allRuns 12 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private theorem run13 : allRuns 13 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private theorem run14 : allRuns 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private theorem run15 : allRuns 15 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private theorem run16 : allRuns 16 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private theorem run17 : allRuns 17 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private theorem run18 : allRuns 18 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private theorem run19 : allRuns 19 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private theorem run20 : allRuns 20 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private theorem run21 : allRuns 21 = true := by decide +kernel

private theorem accepted : ∀ k ∈ List.range 22, 0 < k → allRuns k = true := by
  intro k hk pos
  have bound := List.mem_range.mp hk
  interval_cases k
  · exact run1
  · exact run2
  · exact run3
  · exact run4
  · exact run5
  · exact run6
  · exact run7
  · exact run8
  · exact run9
  · exact run10
  · exact run11
  · exact run12
  · exact run13
  · exact run14
  · exact run15
  · exact run16
  · exact run17
  · exact run18
  · exact run19
  · exact run20
  · exact run21

end OMA.SmallE

set_option maxHeartbeats 1000000 in
open OMA.SmallE ArithmeticFunction in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro b q ht hf al ah hb pr _ cp top n sz odd ab hd th _ E _ _ _ _ _ _ exc _
  have bp : 0 < b := by omega
  have q5 := top 5 (Nat.mem_primeFactors.mpr ⟨by decide,hf,bp.ne'⟩)
  have ql : 7 ≤ q := by
    by_contra! sm
    interval_cases q
    exact absurd pr (by decide)
  have three : 3 ∣ b := by
    have h3 : Nat.Prime 3 := by decide
    rcases h3.dvd_mul.mp th with d | d
    · exact d
    · exact absurd ((Nat.prime_dvd_prime_iff_eq h3 pr).mp d) (by omega)
  have low : ∀ p ∈ b.primeFactors, p ≠ 3 → p ≠ 5 → 7 ≤ p := by
    intro p m h3 e5
    obtain ⟨pp,d,_⟩ := Nat.mem_primeFactors.mp m
    by_contra! sm
    have smallPrimes : ∀ p ∈ List.range 7, p.Prime → p = 2 ∨ p = 3 ∨ p = 5 := by decide
    rcases smallPrimes p (List.mem_range.mpr sm) pp with rfl | rfl | rfl
    · have bad : 2 ∣ n := d.trans (dvd_mul_right ..)
      exact Nat.not_even_iff_odd.mpr odd (even_iff_two_dvd.mpr bad)
    · exact h3 rfl
    · exact e5 rfl
  have de : total b < 2*b := by
    have defb := hd b (Nat.mem_properDivisors.mpr ⟨dvd_mul_right ..,by have := Nat.mul_le_mul_left b pr.two_le; unfold n; omega⟩)
    change ∑ i ∈ b.properDivisors, i < b at defb
    rw [total,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  obtain ⟨k,T⟩ := build pr ql de cp bp three hf ht low top
  have abundant : 2*n < total n := by
    change n < ∑ x ∈ n.properDivisors, x at ab
    rw [total,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  let z := total n - 2*n
  have eq : total n = 2*n+z := by dsimp [z]; omega
  have ee : (z:ℤ) = E := by
    change (z:ℤ) = (sigma 1 n : ℤ)-2*n
    rw [sigma_one_apply]
    change (z:ℤ) = (total n : ℤ)-2*n
    omega
  have mem : z ∈ gaps := by
    simp [gaps]
    omega
  exact (starts T al ah sz abundant eq (Nat.mul_pos bp pr.pos) mem orderedDeck accepted).elim
