import OMAStatements.S_oeis_a232558

/-!
The exact greedy sequence has a certified prefix through index 1024.
For the tail the residue of the smaller prime is forced whenever the
index is not divisible by three and the smaller prime is above three.
-/

namespace OMA.R_oeis_a232558_R1

private def blocker : ℕ := 71168947243747441838927276793711536968235214767668176422286721624536377810802929304135312000

set_option maxRecDepth 12000 in
private theorem blocker_dvd_factorial : blocker ∣ Nat.factorial 211 := by decide

private theorem dvd_blocker (d : ℕ) (hd : 1 ≤ d) (hu : d ≤ 211) : d ∣ blocker := by
  interval_cases d <;> decide

private def primeTest (n : ℕ) : Bool :=
  if n ≤ 211 then decide n.Prime else decide (n < 212 ^ 2 ∧ n.gcd blocker = 1)

private theorem primeTest_sound {n : ℕ} (h : primeTest n = true) : n.Prime := by
  unfold primeTest at h
  split at h
  · exact of_decide_eq_true h
  · rename_i hsmall
    obtain ⟨hb, hg⟩ : n < 212 ^ 2 ∧ n.gcd blocker = 1 := of_decide_eq_true h
    by_contra hp
    have hf := Nat.minFac_sq_le_self (by omega : 0 < n) hp
    have hlo := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
    have hhi : n.minFac ≤ 211 := by
      by_contra! he
      have hs := Nat.pow_le_pow_left (show 212 ≤ n.minFac by omega) 2
      omega
    have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (dvd_blocker n.minFac (by omega) hhi)
    rw [hg] at hd
    have := Nat.dvd_one.mp hd
    omega

private theorem primeTest_complete {n : ℕ} (hn : n < 212 ^ 2) (hp : n.Prime) : primeTest n = true := by
  unfold primeTest
  split
  · exact decide_eq_true hp
  · rename_i hsmall
    exact decide_eq_true ⟨hn, (hp.coprime_factorial_of_lt (by omega : 211 < n)).coprime_dvd_right
      blocker_dvd_factorial⟩

private def Pair (n q : ℕ) : Prop := q.Prime ∧ (q - 2 * n).Prime

private instance (n q : ℕ) : Decidable (Pair n q) :=
  inferInstanceAs (Decidable (q.Prime ∧ (q - 2 * n).Prime))

private def pairTest (n q : ℕ) : Bool := primeTest q && primeTest (q - 2 * n)

private theorem pairTest_sound {n q : ℕ} (h : pairTest n q = true) : Pair n q := by
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨primeTest_sound h₁, primeTest_sound h₂⟩

private theorem pairTest_complete {n q : ℕ} (hb : q < 212 ^ 2) (h : Pair n q) : pairTest n q = true :=
  Bool.and_eq_true_iff.mpr ⟨primeTest_complete hb h.1, primeTest_complete (by omega) h.2⟩

private def values : Array (Array ℕ) := #[#[0, 5, 7, 11, 13, 17, 19, 31, 47, 59, 61, 83, 97, 109, 131, 137, 139, 173, 193, 211, 233, 239, 241, 257, 271, 277, 281, 283, 307, 389, 397, 409, 431, 433, 457, 467, 491, 523, 563, 569, 571, 653, 661, 673, 701, 709, 733, 821, 823, 859, 887, 911, 967, 983, 991, 997, 1019, 1021, 1063, 1109, 1117, 1153, 1163, 1187],
  #[1231, 1259, 1283, 1297, 1307, 1319, 1321, 1373, 1381, 1423, 1427, 1429, 1453, 1481, 1483, 1531, 1559, 1571, 1597, 1613, 1619, 1621, 1721, 1723, 1747, 1787, 1789, 1801, 1811, 1823, 1999, 2063, 2069, 2083, 2129, 2131, 2179, 2213, 2221, 2269, 2297, 2309, 2311, 2351, 2357, 2371, 2381, 2383, 2437, 2447, 2467, 2473, 2543, 2591, 2593, 2609, 2617, 2659, 2711, 2713, 2791, 2801, 2803, 2833],
  #[2903, 2917, 2953, 2969, 2971, 3019, 3119, 3121, 3169, 3191, 3203, 3217, 3251, 3253, 3307, 3323, 3329, 3331, 3359, 3361, 3433, 3461, 3463, 3469, 3491, 3527, 3529, 3539, 3541, 3571, 3617, 3631, 3643, 3779, 3793, 3853, 3911, 3923, 4003, 4007, 4013, 4057, 4073, 4111, 4177, 4253, 4259, 4261, 4271, 4273, 4357, 4409, 4451, 4519, 4523, 4567, 4597, 4643, 4721, 4723, 4733, 4751, 4789, 4889],
  #[4903, 4909, 4937, 4951, 5113, 5153, 5179, 5197, 5231, 5233, 5281, 5309, 5351, 5413, 5471, 5501, 5503, 5519, 5521, 5569, 5591, 5623, 5659, 5711, 5741, 5743, 5783, 5851, 5857, 5861, 5881, 5923, 5927, 5953, 6043, 6101, 6113, 6151, 6197, 6199, 6247, 6257, 6269, 6271, 6299, 6301, 6337, 6359, 6361, 6379, 6491, 6529, 6577, 6581, 6689, 6691, 6833, 6841, 6949, 6971, 6977, 6997, 7079, 7109],
  #[7213, 7247, 7253, 7297, 7349, 7351, 7393, 7433, 7477, 7489, 7499, 7517, 7537, 7577, 7583, 7621, 7673, 7723, 7741, 7757, 7759, 8011, 8093, 8117, 8167, 8231, 8233, 8269, 8291, 8293, 8329, 8363, 8369, 8419, 8447, 8461, 8467, 8513, 8521, 8527, 8543, 8647, 8677, 8699, 8747, 8821, 8837, 8839, 8971, 8999, 9001, 9043, 9059, 9157, 9283, 9311, 9323, 9433, 9467, 9479, 9601, 9677, 9679, 9697],
  #[9743, 9769, 9781, 9803, 9829, 9859, 9929, 9931, 9949, 10007, 10009, 10039, 10061, 10069, 10099, 10103, 10111, 10141, 10223, 10301, 10303, 10313, 10333, 10429, 10457, 10459, 10531, 10601, 10627, 10639, 10667, 10709, 10711, 10799, 10847, 10861, 10889, 10891, 10909, 11087, 11119, 11149, 11177, 11213, 11257, 11261, 11299, 11443, 11447, 11467, 11587, 11633, 11681, 11719, 11807, 11821, 11839, 11867, 11887, 11971, 12011, 12041, 12043, 12119],
  #[12161, 12163, 12239, 12241, 12373, 12479, 12497, 12583, 12611, 12613, 12619, 12653, 12659, 12697, 12893, 12899, 12907, 12911, 12917, 12919, 13049, 13063, 13093, 13103, 13159, 13219, 13229, 13259, 13297, 13313, 13331, 13399, 13421, 13487, 13627, 13679, 13681, 13759, 13763, 13799, 13807, 13829, 13831, 13903, 14033, 14087, 14173, 14243, 14281, 14323, 14537, 14549, 14551, 14561, 14563, 14629, 14639, 14713, 14767, 14897, 14939, 14947, 15173, 15187],
  #[15199, 15287, 15289, 15313, 15383, 15439, 15451, 15461, 15473, 15541, 15569, 15601, 15619, 15749, 15767, 15817, 15959, 15991, 16033, 16073, 16097, 16111, 16127, 16141, 16231, 16253, 16267, 16333, 16493, 16561, 16603, 16607, 16631, 16633, 16691, 16693, 16699, 16703, 16759, 16981, 17033, 17041, 17047, 17093, 17123, 17203, 17321, 17351, 17419, 17471, 17477, 17491, 17519, 17569, 17623, 17657, 17659, 17683, 17891, 17903, 17959, 17981, 18013, 18043],
  #[18077, 18119, 18121, 18233, 18289, 18367, 18413, 18427, 18433, 18443, 18461, 18517, 18539, 18541, 18661, 18713, 18793, 18979, 19031, 19051, 19141, 19163, 19211, 19213, 19289, 19381, 19387, 19391, 19421, 19423, 19463, 19483, 19489, 19541, 19543, 19597, 19853, 19891, 20011, 20021, 20023, 20107, 20117, 20123, 20143, 20183, 20297, 20407, 20507, 20509, 20551, 20627, 20681, 20707, 20849, 20873, 20887, 20897, 20899, 20983, 21011, 21013, 21061, 21143],
  #[21149, 21277, 21317, 21319, 21379, 21503, 21517, 21523, 21557, 21559, 21613, 21617, 21683, 21727, 21773, 21821, 21937, 22073, 22091, 22093, 22193, 22283, 22303, 22367, 22369, 22381, 22391, 22397, 22531, 22643, 22679, 22717, 22739, 22741, 22777, 22811, 22871, 22963, 23027, 23029, 23053, 23297, 23327, 23371, 23399, 23431, 23473, 23537, 23539, 23557, 23633, 23663, 23689, 23741, 23743, 23773, 23813, 23833, 23887, 23909, 23911, 23917, 23993, 24019],
  #[24049, 24203, 24247, 24373, 24419, 24421, 24481, 24767, 24793, 24847, 24923, 24971, 25057, 25073, 25097, 25111, 25169, 25171, 25189, 25229, 25237, 25303, 25343, 25349, 25357, 25373, 25409, 25411, 25439, 25447, 25453, 25463, 25523, 25717, 25847, 25849, 25903, 26153, 26177, 26209, 26237, 26251, 26317, 26399, 26479, 26497, 26561, 26627, 26683, 26687, 26701, 26731, 26921, 26927, 27031, 27107, 27109, 27127, 27143, 27191, 27241, 27431, 27457, 27583],
  #[27611, 27647, 27673, 27851, 27917, 27919, 28151, 28181, 28183, 28289, 28307, 28309, 28463, 28477, 28513, 28541, 28547, 28549, 28571, 28573, 28591, 28661, 28663, 28753, 28793, 28867, 28909, 28949, 29137, 29167, 29201, 29207, 29209, 29297, 29303, 29587, 29663, 29683, 29761, 29837, 29881, 29983, 30029, 30091, 30103, 30119, 30161, 30253, 30293, 30313, 30367, 30389, 30391, 30493, 30539, 30577, 30643, 30689, 30697, 30727, 30839, 30841, 30859, 30881],
  #[30937, 30949, 30977, 31069, 31081, 31307, 31337, 31387, 31469, 31481, 31567, 31649, 31657, 31699, 31751, 31769, 31771, 31793, 31891, 31963, 32003, 32009, 32029, 32051, 32077, 32083, 32117, 32119, 32299, 32321, 32323, 32371, 32381, 32411, 32413, 32423, 32467, 32479, 32561, 32563, 32587, 32687, 32771, 32803, 32843, 32933, 33211, 33287, 33289, 33301, 33359, 33409, 33457, 33533, 33601, 33619, 33629, 33641, 33679, 33713, 33739, 33757, 33851, 33923],
  #[33961, 34019, 34031, 34033, 34259, 34261, 34297, 34457, 34469, 34471, 34487, 34519, 34687, 34703, 34721, 34747, 34847, 34849, 35053, 35111, 35117, 35227, 35327, 35339, 35353, 35393, 35419, 35491, 35531, 35533, 35617, 35759, 35851, 35983, 35993, 36007, 36037, 36107, 36109, 36229, 36263, 36353, 36451, 36479, 36559, 36637, 36653, 36671, 36709, 36821, 36833, 36847, 36857, 36877, 36901, 36923, 36929, 36931, 37061, 37189, 37321, 37379, 37517, 37537],
  #[37589, 37591, 37633, 37649, 37663, 37699, 37781, 37783, 38149, 38153, 38201, 38281, 38453, 38461, 38569, 38603, 38611, 38713, 38729, 38749, 38851, 38873, 38923, 38977, 39041, 39043, 39097, 39119, 39157, 39163, 39191, 39217, 39367, 39419, 39439, 39451, 39521, 39679, 39937, 39953, 40039, 40063, 40163, 40177, 40213, 40253, 40277, 40387, 40499, 40519, 40531, 40697, 40699, 40759, 40823, 40879, 40897, 40949, 41011, 41017, 41051, 41077, 41143, 41231],
  #[41233, 41263, 41333, 41387, 41389, 41549, 41603, 41761, 41777, 41801, 41809, 41843, 41897, 41959, 42071, 42073, 42193, 42437, 42443, 42451, 42467, 42491, 42703, 42737, 42787, 42793, 42821, 42841, 42859, 42989, 43003, 43063, 43133, 43189, 43201, 43223, 43261, 43543, 43607, 43609, 43627, 43649, 43651, 43777, 43961, 43963, 43969, 43973, 43997, 44017, 44159, 44179, 44203, 44207, 44221, 44257, 44381, 44383, 44497, 44501, 44507, 44533, 44543, 44579],
  #[44617]]

private def entry (n : ℕ) : ℕ := (values[n / 64]!)[n % 64]!

private def checkStep (n : ℕ) : Bool :=
  let p := entry (n - 1)
  let q := entry n
  decide (p < q ∧ q < 212 ^ 2) && pairTest n q &&
    (List.range (q - p - 1)).all (fun j => !pairTest n (p + 1 + j))

private theorem step_sound {n : ℕ} (h : checkStep n = true) :
    IsLeast {q : ℕ | q.Prime ∧ entry (n - 1) < q ∧ (q - 2 * n).Prime} (entry n) := by
  simp only [checkStep, Bool.and_eq_true_iff] at h
  obtain ⟨⟨hord, hgood⟩, hnone⟩ := h
  obtain ⟨hlt, hb⟩ : entry (n - 1) < entry n ∧ entry n < 212 ^ 2 := of_decide_eq_true hord
  have hp := pairTest_sound hgood
  refine ⟨⟨hp.1, hlt, hp.2⟩, ?_⟩
  intro q hq
  change q.Prime ∧ entry (n - 1) < q ∧ (q - 2 * n).Prime at hq
  by_contra! he
  let j := q - entry (n - 1) - 1
  have hj : j < entry n - entry (n - 1) - 1 := by dsimp only [j]; omega
  have hqj : entry (n - 1) + 1 + j = q := by dsimp only [j]; omega
  have rejected := List.all_eq_true.mp hnone j (List.mem_range.mpr hj)
  rw [hqj, pairTest_complete (by omega) ⟨hq.1, hq.2.2⟩] at rejected
  contradiction

private def block (j : ℕ) : Bool :=
  (List.range 64).all fun i =>
    let n := j * 64 + i
    if 2 ≤ n ∧ n ≤ 1024 then checkStep n else true

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem block_0 : block 0 = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem block_1 : block 1 = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem block_2 : block 2 = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem block_3 : block 3 = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem block_4 : block 4 = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem block_5 : block 5 = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem block_6 : block 6 = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem block_7 : block 7 = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem block_8 : block 8 = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem block_9 : block 9 = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem block_10 : block 10 = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem block_11 : block 11 = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem block_12 : block 12 = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem block_13 : block 13 = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem block_14 : block 14 = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem block_15 : block 15 = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem block_16 : block 16 = true := by decide


private theorem checked {n : ℕ} (hlo : 2 ≤ n) (hhi : n ≤ 1024) : checkStep n = true := by
  have hj : n / 64 ≤ 16 := by omega
  have h : block (n / 64) = true := by
    interval_cases m : (n / 64)
    · exact block_0
    · exact block_1
    · exact block_2
    · exact block_3
    · exact block_4
    · exact block_5
    · exact block_6
    · exact block_7
    · exact block_8
    · exact block_9
    · exact block_10
    · exact block_11
    · exact block_12
    · exact block_13
    · exact block_14
    · exact block_15
    · exact block_16
  have hr := List.all_eq_true.mp h (n % 64) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have he : n / 64 * 64 + n % 64 = n := by omega
  have hbounds : 2 ≤ n ∧ n ≤ 1024 := ⟨hlo, hhi⟩
  simpa only [he, if_pos hbounds] using hr

/-- Once the smaller prime exceeds three, the nonzero residue of the index forces both residues. -/
theorem residues {n p : ℕ} (hn : n % 3 ≠ 0) (h₃ : 3 < p) (hp : p.Prime)
    (hq : (p + 2 * n).Prime) : p % 3 = 3 - n % 3 ∧ (p + 2 * n) % 3 = n % 3 := by
  have not_zero (k : ℕ) (hk : k.Prime) (hgt : 3 < k) : k % 3 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hk).mp (Nat.dvd_of_mod_eq_zero h) with e | e <;> omega
  have hpn := not_zero p hp h₃
  have hqn := not_zero (p + 2 * n) hq (by omega)
  have hm : (p + 2 * n) % 3 = (p % 3 + 2 * (n % 3)) % 3 := by
    have hmul : (2 * n) % 3 = (2 * (n % 3)) % 3 := by
      simpa only [show 2 % 3 = 2 by decide] using Nat.mul_mod 2 n 3
    calc
      _ = (p % 3 + (2 * n) % 3) % 3 := Nat.add_mod p (2 * n) 3
      _ = (p % 3 + (2 * (n % 3)) % 3) % 3 := congrArg (fun r => (p % 3 + r) % 3) hmul
      _ = _ := Nat.add_mod_mod _ _ _
  rw [hm] at hqn ⊢
  have hp' : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hn' : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hp' with hp' | hp' <;> rcases hn' with hn' | hn'
  · exact (hqn (by rw [hp', hn'])).elim
  · rw [hp', hn']; decide
  · rw [hp', hn']; decide
  · exact (hqn (by rw [hp', hn'])).elim

/-- Arbitrarily large prime pairs for tail indices divisible by three. -/
def H1 : Prop := ∀ n b : ℕ, 1024 < n → n % 3 = 0 →
  ∃ p : ℕ, b < p ∧ p.Prime ∧ (p + 2 * n).Prime

/-- Arbitrarily large prime pairs in the forced residue class for other tail indices. -/
def H2 : Prop := ∀ n b : ℕ, 1024 < n → n % 3 ≠ 0 →
  ∃ p : ℕ, b < p ∧ p % 3 = 3 - n % 3 ∧ p.Prime ∧ (p + 2 * n).Prime

/-- Either tail hypothesis gives a candidate beyond the preceding term. -/
theorem tail_exists (h₁ : H1) (h₂ : H2) {n : ℕ} (hn : 1024 < n) (b : ℕ) :
    ∃ q : ℕ, b < q ∧ Pair n q := by
  have h : ∃ p : ℕ, b < p ∧ p.Prime ∧ (p + 2 * n).Prime := by
    by_cases he : n % 3 = 0
    · exact h₁ n b hn he
    · obtain ⟨p, hb, _, hp, hq⟩ := h₂ n b hn he
      exact ⟨p, hb, hp, hq⟩
  obtain ⟨p, hb, hp, hq⟩ := h
  exact ⟨p + 2 * n, by omega, hq, by simpa only [Nat.add_sub_cancel] using hp⟩

private noncomputable def sequence (h₁ : H1) (h₂ : H2) (n : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | k + 1 => if h : 1024 < k + 1 then Nat.find (tail_exists h₁ h₂ h (sequence h₁ h₂ k))
      else entry (k + 1)

private theorem sequence_prefix (h₁ : H1) (h₂ : H2) {n : ℕ} (hlo : 1 ≤ n) (hhi : n ≤ 1024) :
    sequence h₁ h₂ n = entry n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [sequence, dif_neg (Nat.not_lt_of_ge hhi)]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a232558.main := by
  intro h₁ h₂
  refine ⟨sequence h₁ h₂, ?_, ?_⟩
  · rw [sequence_prefix h₁ h₂ (by decide) (by decide)]
    decide
  · intro n hn
    by_cases h : n ≤ 1024
    · rw [sequence_prefix h₁ h₂ (by omega) h, sequence_prefix h₁ h₂ (by omega) (by omega)]
      exact step_sound (checked (by omega) h)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have ht : 1024 < k + 1 := by omega
      rw [sequence, dif_pos ht, Nat.succ_sub_one]
      let hex := tail_exists h₁ h₂ ht (sequence h₁ h₂ k)
      have hp := Nat.find_spec hex
      exact ⟨⟨hp.2.1, hp.1, hp.2.2⟩, fun q hq => Nat.find_min' hex ⟨hq.2.1, hq.1, hq.2.2⟩⟩

end OMA.R_oeis_a232558_R1
