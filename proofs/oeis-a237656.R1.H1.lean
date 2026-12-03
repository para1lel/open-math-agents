import OMAReductions.R_oeis_a237656_R1

-- Step oeis-a237656.R1.H1: hypothesis H1 of reduction oeis-a237656.R1
-- Credit: @para1lel
-- H1 := ∀ n : ℕ, 0 < n → n ≤ 150 → ∀ r : ℕ, r < n → ∃ k : ℕ, 1 ≤ k ∧ k < 2 * Nat.nth Nat.Prime n - 2 ∧ Nat.primeCounting (k ^ 2) % n = r

namespace OMA.A237656Finite

private def wheel : ℕ := 53297858617623325429657339193330942931320836696583590099123659714413552537303185788464162778630219531986436239581904176621422680331124693839386284210872356825233820487987779740630380645706329428301667351537483951849880077754222141288176842871478586121947570919292724907603376560924109304431761595395995723131763160173428208658854989234970783013460642372042032836705710467003399217431470939518162842260299096121374117469170940098055070712354169023491587435797064701402670

private def wheelFlag (n : ℕ) : ℕ := (n.gcd wheel == 1).toNat

private def primeFlag (n : ℕ) : ℕ :=
  if n ≤ 1109 then (decide (2 ≤ n) && n.minFac == n).toNat else wheelFlag n

set_option maxRecDepth 10000 in
private theorem wheel_dvd : wheel ∣ Nat.factorial 1109 := by decide +kernel

private theorem wheel_covers {p : ℕ} (hp : p ≤ 1109) (h : p.Prime) : wheel % p = 0 := by
  have all : (List.range 1110).all (fun n => n.minFac != n || n < 2 || wheel % n == 0) = true := by decide +kernel
  simpa [h.minFac_eq, not_lt.mpr h.two_le] using (List.all_eq_true.mp all p (List.mem_range.mpr (by omega)))

private theorem flag_ok (n : ℕ) (hn : n ≤ 1109^2) : primeFlag n = if n.Prime then 1 else 0 := by
  unfold primeFlag
  by_cases hs : n ≤ 1109
  · by_cases h2 : 2 ≤ n <;> by_cases hm : n.minFac = n <;>
      simp [hs, h2, hm, Nat.prime_def_minFac]
  simp only [if_neg hs, wheelFlag]
  by_cases hp : n.Prime
  · have hg := (Nat.Prime.coprime_factorial_of_lt hp (by omega : 1109 < n)).coprime_dvd_right wheel_dvd
    simp [hp, Nat.coprime_iff_gcd_eq_one.mp hg]
  · have hg : n.gcd wheel ≠ 1 := by
      intro hg
      have hsmall := Nat.minFac_sq_le_self (n := n) (by omega) hp
      have hm : n.minFac ≤ 1109 := by nlinarith
      have hd := Nat.dvd_of_mod_eq_zero (wheel_covers hm (Nat.minFac_prime (by omega)))
      have hv := Nat.dvd_gcd (Nat.minFac_dvd n) hd
      rw [hg] at hv
      exact (Nat.minFac_prime (by omega : n ≠ 1)).ne_one (Nat.dvd_one.mp hv)
    simp [hp,hg]

private def spanDirect (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => spanDirect start k + primeFlag (start+k)

private theorem direct_ok (start len : ℕ) (h : start+len ≤ 1109^2+1) :
    Nat.primeCounting' start + spanDirect start len = Nat.primeCounting' (start+len) := by
  induction len with
  | zero => simp [spanDirect]
  | succ k ih =>
    rw [spanDirect,←Nat.add_assoc,ih (by omega),flag_ok _ (by omega)]
    exact (Nat.count_succ Nat.Prime (start+k)).symm

private def wheelBlock (start : ℕ) : ℕ :=
  wheelFlag (start+1) + wheelFlag (start+7) + wheelFlag (start+11) + wheelFlag (start+13) +
    wheelFlag (start+17) + wheelFlag (start+19) + wheelFlag (start+23) + wheelFlag (start+29)

private theorem wheelBlock_eq (q : ℕ) (hq : 1109 < 30*q) (h : 30*q+30 ≤ 1109^2+1) :
    wheelBlock (30*q) = spanDirect (30*q) 30 := by
  have composite (r d : ℕ) (hr : r < 30) (hd : 1 < d) (hbr : d < 30) (hdvd : d ∣ 30*q+r) :
      primeFlag (30*q+r) = 0 := by
    rw [flag_ok _ (by omega), if_neg]
    intro hp
    rcases (Nat.dvd_prime hp).mp hdvd with he | he <;> omega
  have z (r : ℕ) (hr : r < 30) (hd : r%2 = 0 ∨ r%3 = 0 ∨ r%5 = 0) :
      primeFlag (30*q+r) = 0 := by
    rcases hd with hd | hd | hd
    · exact composite r 2 hr (by decide) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
    · exact composite r 3 hr (by decide) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
    · exact composite r 5 hr (by decide) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
  have z0 : primeFlag (30*q) = 0 := z 0 (by decide) (by decide)
  have flag (r : ℕ) : wheelFlag (30*q+r) = primeFlag (30*q+r) := by
    rw [primeFlag, if_neg (by omega)]
  simp only [wheelBlock, flag, spanDirect, z0, z 2 (by decide) (by decide),
    z 3 (by decide) (by decide), z 4 (by decide) (by decide), z 5 (by decide) (by decide),
    z 6 (by decide) (by decide), z 8 (by decide) (by decide), z 9 (by decide) (by decide),
    z 10 (by decide) (by decide), z 12 (by decide) (by decide), z 14 (by decide) (by decide),
    z 15 (by decide) (by decide), z 16 (by decide) (by decide), z 18 (by decide) (by decide),
    z 20 (by decide) (by decide), z 21 (by decide) (by decide), z 22 (by decide) (by decide),
    z 24 (by decide) (by decide), z 25 (by decide) (by decide), z 26 (by decide) (by decide),
    z 27 (by decide) (by decide), z 28 (by decide) (by decide), Nat.zero_add, Nat.add_zero]

private def wheelBlocks (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => wheelBlocks q k + wheelBlock (30*(q+k))

private theorem wheelBlocks_ok (q n : ℕ) (hq : 1109 < 30*q) (h : 30*(q+n) ≤ 1109^2+1) :
    Nat.primeCounting' (30*q) + wheelBlocks q n = Nat.primeCounting' (30*(q+n)) := by
  induction n with
  | zero => simp [wheelBlocks]
  | succ k ih =>
    have he : 30*(q+(k+1)) = 30*(q+k)+30 := by omega
    rw [wheelBlocks, ← Nat.add_assoc, ih (by omega), he,
      wheelBlock_eq (q+k) (by omega) (by omega)]
    exact direct_ok (30*(q+k)) 30 (by omega)

-- Align full blocks at or above 1110, the first multiple of 30 above the wheel's primes.
private def spanCount (start len : ℕ) : ℕ :=
  let q := max 37 ((start + 29) / 30)
  let head := 30*q - start
  if head ≤ len then
    let rest := len - head
    let n := rest / 30
    spanDirect start head + wheelBlocks q n + spanDirect (30*(q+n)) (rest % 30)
  else spanDirect start len

private theorem span_ok (start len : ℕ) (h : start+len ≤ 1109^2+1) :
    Nat.primeCounting' start + spanCount start len = Nat.primeCounting' (start+len) := by
  dsimp only [spanCount]
  split
  next hh =>
    let q := max 37 ((start + 29) / 30)
    let rest := len - (30*q - start)
    let n := rest / 30
    let r := rest % 30
    change Nat.primeCounting' start + (spanDirect start (30*q - start) + wheelBlocks q n +
      spanDirect (30*(q+n)) r) = Nat.primeCounting' (start+len)
    have hq : 1109 < 30*q := by have : 37 ≤ q := le_max_left _ _; omega
    have ha : start ≤ 30*q := by have : (start + 29) / 30 ≤ q := le_max_right _ _; omega
    have hh' : start + (30*q - start) = 30*q := by omega
    have hend : 30*(q+n)+r = start+len := by dsimp [n,r,rest]; omega
    rw [← Nat.add_assoc, ← Nat.add_assoc, direct_ok _ _ (by omega), hh',
      wheelBlocks_ok q n hq (by omega), direct_ok _ _ (by omega), hend]
  next => exact direct_ok start len h
private def sqTable : Array ℕ := #[0, 0, 2, 4, 6, 9, 11, 15, 18, 22, 25, 30, 34, 39, 44, 48, 54, 61, 66, 72,
  78, 85, 92, 99, 105, 114, 122, 129, 137, 146, 154, 162, 172, 181, 191, 200, 210, 219, 228, 240,
  251, 263, 274, 283, 295, 306, 319, 329, 342, 357, 367, 378, 393, 409, 421, 434, 445, 457, 474, 487,
  503, 519, 532, 549, 564, 578, 594, 609, 624, 641, 654, 675, 690, 705, 722, 739, 757, 779, 793, 811,
  834, 847, 867, 886, 906, 923, 939, 960, 982, 1000, 1018, 1038, 1058, 1077, 1100, 1121, 1142, 1163, 1185, 1208,
  1229, 1252, 1274, 1294, 1315, 1336, 1357, 1381, 1400, 1423, 1447, 1471, 1498, 1523, 1547, 1572, 1594, 1617, 1646, 1667,
  1686, 1715, 1743, 1766, 1796, 1821, 1848, 1877, 1900, 1924, 1948, 1976, 2004, 2032, 2057, 2088, 2118, 2141, 2163, 2190,
  2223, 2248, 2281, 2310, 2334, 2366, 2392, 2426, 2456, 2489, 2515, 2547, 2580, 2607, 2637, 2672, 2702, 2729, 2757, 2788,
  2818, 2851, 2883, 2915, 2951, 2980, 3010, 3043, 3076, 3107, 3145, 3178, 3211, 3241, 3274, 3302, 3338, 3377, 3407, 3436,
  3476, 3512, 3551, 3585, 3625, 3656, 3695, 3731, 3765, 3795, 3834, 3868, 3908, 3945, 3986, 4018, 4052, 4089, 4127, 4164,
  4203, 4236, 4271, 4313, 4352, 4396, 4436, 4480, 4515, 4551, 4589, 4627, 4669, 4707, 4743, 4781, 4821, 4857, 4899, 4942,
  4978, 5022, 5065, 5106, 5152, 5191, 5229, 5274, 5318, 5356, 5397, 5442, 5483, 5522, 5570, 5611, 5652, 5698, 5743, 5792,
  5835, 5882, 5926, 5968, 6018, 6059, 6101, 6147, 6186, 6232, 6275, 6320, 6365, 6414, 6454, 6495, 6542, 6595, 6636, 6684,
  6735, 6783, 6823, 6869, 6910, 6960, 7007, 7057, 7108, 7161, 7206, 7252, 7300, 7351, 7399, 7450, 7499, 7544, 7594, 7650,
  7694, 7743, 7789, 7842, 7891, 7950, 7999, 8053, 8103, 8152, 8198, 8251, 8303, 8354, 8405, 8452, 8506, 8555, 8600, 8657,
  8713, 8769, 8821, 8870, 8928, 8985, 9041, 9089, 9147, 9205, 9260, 9309, 9361, 9416, 9466, 9525, 9580, 9631, 9685, 9745,
  9805, 9855, 9907, 9964, 10022, 10077, 10127, 10191, 10238, 10298, 10353, 10415, 10466, 10523, 10580, 10639, 10690, 10756, 10811, 10867,
  10921, 10987, 11041, 11098, 11159, 11214, 11274, 11335, 11399, 11460, 11522, 11578, 11641, 11701, 11762, 11823, 11882, 11936, 11998, 12064,
  12131, 12187, 12248, 12307, 12366, 12433, 12490, 12553, 12613, 12677, 12751, 12813, 12873, 12934, 12997, 13062, 13129, 13196, 13255, 13314,
  13372, 13435, 13499, 13566, 13631, 13692, 13756, 13829, 13895, 13960, 14034, 14100, 14164, 14228, 14293, 14360, 14420, 14490, 14552, 14615,
  14683, 14752, 14818, 14877, 14951, 15018, 15084, 15146, 15209, 15283, 15346, 15406, 15473, 15548, 15613, 15687, 15758, 15823, 15894, 15953,
  16030, 16104, 16165, 16242, 16318, 16393, 16449, 16522, 16594, 16667, 16735, 16813, 16886, 16964, 17027, 17097, 17175, 17243, 17317, 17388,
  17463, 17531, 17607, 17678, 17746, 17823, 17897, 17969, 18038, 18108, 18185, 18259, 18324, 18399, 18475, 18549, 18627, 18707, 18784, 18866,
  18942, 19012, 19084, 19157, 19231, 19304, 19373, 19451, 19530, 19614, 19688, 19765, 19836, 19918, 19993, 20074, 20148, 20224, 20301, 20385,
  20476, 20548, 20621, 20694, 20768, 20851, 20919, 20997, 21068, 21150, 21231, 21310, 21395, 21470, 21549, 21634, 21714, 21799, 21876, 21964,
  22044, 22115, 22204, 22282, 22363, 22441, 22529, 22599, 22679, 22765, 22845, 22925, 23000, 23079, 23168, 23247, 23332, 23415, 23511, 23594,
  23676, 23760, 23849, 23925, 24000, 24091, 24179, 24258, 24341, 24421, 24507, 24601, 24684, 24760, 24856, 24933, 25018, 25089, 25182, 25267,
  25356, 25438, 25516, 25602, 25684, 25775, 25855, 25936, 26020, 26112, 26193, 26290, 26380, 26476, 26565, 26646, 26734, 26820, 26906, 26992,
  27082, 27177, 27261, 27356, 27445, 27543, 27641, 27729, 27820, 27903, 27996, 28092, 28176, 28274, 28361, 28453, 28546, 28632, 28725, 28818,
  28904, 29001, 29096, 29178, 29269, 29361, 29454, 29544, 29636, 29731, 29827, 29914, 30010, 30103, 30201, 30294, 30397, 30482, 30568, 30667,
  30757, 30835, 30940, 31033, 31126, 31221, 31324, 31417, 31497, 31587, 31675, 31774, 31864, 31973, 32069, 32157, 32255, 32349, 32442, 32538,
  32637, 32736, 32830, 32917, 33013, 33118, 33216, 33326, 33427, 33525, 33613, 33713, 33813, 33910, 33996, 34094, 34193, 34286, 34373, 34478,
  34579, 34681, 34786, 34875, 34978, 35083, 35174, 35278, 35383, 35483, 35578, 35684, 35787, 35880, 35977, 36075, 36183, 36287, 36398, 36503,
  36615, 36714, 36806, 36903, 37011, 37115, 37227, 37339, 37430, 37525, 37619, 37728, 37837, 37933, 38030, 38136, 38236, 38337, 38442, 38538,
  38629, 38734, 38853, 38950, 39053, 39164, 39275, 39387, 39485, 39596, 39715, 39809, 39921, 40026, 40132, 40243, 40348, 40433, 40542, 40654,
  40766, 40874, 40978, 41084, 41202, 41306, 41412, 41527, 41643, 41737, 41840, 41957, 42065, 42169, 42275, 42385, 42486, 42602, 42701, 42820,
  42938, 43048, 43157, 43274, 43378, 43491, 43610, 43715, 43823, 43934, 44045, 44155, 44256, 44381, 44483, 44588, 44699, 44813, 44921, 45030,
  45137, 45251, 45364, 45481, 45589, 45704, 45805, 45922, 46029, 46158, 46257, 46369, 46487, 46596, 46706, 46821, 46940, 47064, 47173, 47287,
  47406, 47520, 47631, 47753, 47869, 47982, 48100, 48233, 48340, 48446, 48561, 48680, 48801, 48916, 49030, 49145, 49262, 49377, 49501, 49613,
  49733, 49857, 49968, 50086, 50203, 50327, 50458, 50568, 50685, 50799, 50916, 51035, 51145, 51256, 51367, 51489, 51609, 51730, 51854, 51967,
  52074, 52192, 52306, 52431, 52553, 52676, 52798, 52913, 53037, 53156, 53275, 53397, 53514, 53645, 53761, 53886, 54013, 54129, 54244, 54367,
  54495, 54614, 54738, 54858, 54979, 55114, 55234, 55356, 55477, 55602, 55729, 55851, 55969, 56100, 56222, 56350, 56465, 56585, 56707, 56836,
  56969, 57097, 57225, 57356, 57482, 57605, 57726, 57848, 57963, 58090, 58225, 58355, 58479, 58608, 58733, 58858, 58986, 59113, 59248, 59372,
  59502, 59622, 59746, 59862, 59981, 60105, 60236, 60364, 60490, 60629, 60749, 60872, 61008, 61145, 61269, 61408, 61539, 61670, 61802, 61929,
  62061, 62182, 62313, 62444, 62578, 62705, 62838, 62968, 63105, 63229, 63363, 63498, 63632, 63768, 63894, 64040, 64162, 64288, 64432, 64547,
  64683, 64820, 64950, 65077, 65215, 65335, 65479, 65616, 65755, 65895, 66032, 66156, 66296, 66436, 66557, 66692, 66824, 66950, 67090, 67230,
  67353, 67488, 67626, 67761, 67886, 68018, 68163, 68294, 68436, 68578, 68707, 68848, 68991, 69134, 69264, 69389, 69537, 69669, 69813, 69957,
  70089, 70221, 70361, 70503, 70633, 70774, 70913, 71052, 71194, 71319, 71454, 71583, 71727, 71879, 72035, 72170, 72291, 72426, 72568, 72709,
  72848, 72992, 73146, 73284, 73421, 73558, 73696, 73843, 73979, 74114, 74253, 74399, 74547, 74676, 74812, 74953, 75096, 75236, 75374, 75506,
  75647, 75795, 75943, 76082, 76223, 76366, 76520, 76656, 76806, 76938, 77072, 77214, 77354, 77497, 77637, 77780, 77928, 78060, 78208, 78359,
  78498, 78650, 78803, 78941, 79099, 79252, 79390, 79540, 79689, 79830, 79981, 80131, 80273, 80426, 80573, 80721, 80848, 81006, 81154, 81298,
  81433, 81588, 81737, 81880, 82025, 82174, 82314, 82462, 82606, 82755, 82896, 83030, 83190, 83334, 83483, 83637, 83782, 83936, 84084, 84231,
  84391, 84540, 84683, 84835, 84972, 85131, 85295, 85450, 85597, 85747, 85897, 86047, 86208, 86370, 86514, 86683, 86831, 86976, 87128, 87286,
  87419, 87572, 87724, 87883, 88038, 88195, 88349, 88494, 88644, 88792, 88943, 89093, 89241, 89405, 89559, 89705, 89873, 90025, 90187, 90359,
  90508, 90665, 90823, 90970, 91124, 91282, 91446, 91613, 91767, 91932, 92089, 92243, 92404, 92557, 92707, 92864, 93022, 93168, 93313, 93468,
  93614, 93779, 93944, 94102, 94264, 94419, 94573, 94726, 94883, 95042]
def sqCount (k : ℕ) : ℕ := sqTable[k]?.getD 0
private def rowCountOk (k : ℕ) : Bool := decide
  (sqCount k + spanCount (k^2+1) (2*k+1) = sqCount (k+1))

private theorem rowCount_sound (k : ℕ) (hk : k < 1109) (h : rowCountOk k = true)
    (ih : sqCount k = Nat.primeCounting (k^2)) : sqCount (k+1) = Nat.primeCounting ((k+1)^2) := by
  have he := of_decide_eq_true h
  have arith (x : ℕ) (hx : x < 1109) : x^2+1+(2*x+1) ≤ 1109^2+1 := by
    rw [show x^2+1+(2*x+1) = (x+1)^2+1 by ring]
    exact Nat.add_le_add_right (Nat.pow_le_pow_left (by omega : x+1 ≤ 1109) 2) 1
  have hspan := span_ok (k^2+1) (2*k+1) (arith k hk)
  rw [ih] at he
  simpa only [Nat.primeCounting, show k^2+1+(2*k+1) = (k+1)^2+1 by ring] using he.symm.trans hspan

private def Rows (lo hi : ℕ) : Prop := ∀ k, lo ≤ k → k < hi → rowCountOk k = true

private theorem rows_of_check (lo hi : ℕ)
    (hc : (List.range (hi-lo)).all (fun i => rowCountOk (lo+i)) = true) : Rows lo hi := by
  intro k hlo hhi
  have hg := List.all_eq_true.mp hc (k-lo) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hlo] using hg

private theorem rows_join {lo mid hi : ℕ} (a : Rows lo mid) (b : Rows mid hi) : Rows lo hi := by
  intro k hk ht
  by_cases hm : k < mid
  · exact a k hk hm
  · exact b k (by omega) ht

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem verifiedRows : Rows 0 1109 := by
  have rows0to8 : Rows 0 8 := rows_of_check _ _ (by decide +kernel)
  have rows8to16 : Rows 8 16 := rows_of_check _ _ (by decide +kernel)
  have rows16to24 : Rows 16 24 := rows_of_check _ _ (by decide +kernel)
  have rows24to32 : Rows 24 32 := rows_of_check _ _ (by decide +kernel)
  have rows32to40 : Rows 32 40 := rows_of_check _ _ (by decide +kernel)
  have rows40to48 : Rows 40 48 := rows_of_check _ _ (by decide +kernel)
  have rows48to56 : Rows 48 56 := rows_of_check _ _ (by decide +kernel)
  have rows56to64 : Rows 56 64 := rows_of_check _ _ (by decide +kernel)
  have rows64to72 : Rows 64 72 := rows_of_check _ _ (by decide +kernel)
  have rows72to80 : Rows 72 80 := rows_of_check _ _ (by decide +kernel)
  have rows80to88 : Rows 80 88 := rows_of_check _ _ (by decide +kernel)
  have rows88to96 : Rows 88 96 := rows_of_check _ _ (by decide +kernel)
  have rows96to104 : Rows 96 104 := rows_of_check _ _ (by decide +kernel)
  have rows104to112 : Rows 104 112 := rows_of_check _ _ (by decide +kernel)
  have rows112to120 : Rows 112 120 := rows_of_check _ _ (by decide +kernel)
  have rows120to128 : Rows 120 128 := rows_of_check _ _ (by decide +kernel)
  have rows128to136 : Rows 128 136 := rows_of_check _ _ (by decide +kernel)
  have rows136to144 : Rows 136 144 := rows_of_check _ _ (by decide +kernel)
  have rows144to152 : Rows 144 152 := rows_of_check _ _ (by decide +kernel)
  have rows152to160 : Rows 152 160 := rows_of_check _ _ (by decide +kernel)
  have rows160to168 : Rows 160 168 := rows_of_check _ _ (by decide +kernel)
  have rows168to176 : Rows 168 176 := rows_of_check _ _ (by decide +kernel)
  have rows176to184 : Rows 176 184 := rows_of_check _ _ (by decide +kernel)
  have rows184to192 : Rows 184 192 := rows_of_check _ _ (by decide +kernel)
  have rows192to200 : Rows 192 200 := rows_of_check _ _ (by decide +kernel)
  have rows200to208 : Rows 200 208 := rows_of_check _ _ (by decide +kernel)
  have rows208to216 : Rows 208 216 := rows_of_check _ _ (by decide +kernel)
  have rows216to224 : Rows 216 224 := rows_of_check _ _ (by decide +kernel)
  have rows224to232 : Rows 224 232 := rows_of_check _ _ (by decide +kernel)
  have rows232to240 : Rows 232 240 := rows_of_check _ _ (by decide +kernel)
  have rows240to248 : Rows 240 248 := rows_of_check _ _ (by decide +kernel)
  have rows248to256 : Rows 248 256 := rows_of_check _ _ (by decide +kernel)
  have rows256to264 : Rows 256 264 := rows_of_check _ _ (by decide +kernel)
  have rows264to272 : Rows 264 272 := rows_of_check _ _ (by decide +kernel)
  have rows272to280 : Rows 272 280 := rows_of_check _ _ (by decide +kernel)
  have rows280to288 : Rows 280 288 := rows_of_check _ _ (by decide +kernel)
  have rows288to296 : Rows 288 296 := rows_of_check _ _ (by decide +kernel)
  have rows296to304 : Rows 296 304 := rows_of_check _ _ (by decide +kernel)
  have rows304to312 : Rows 304 312 := rows_of_check _ _ (by decide +kernel)
  have rows312to320 : Rows 312 320 := rows_of_check _ _ (by decide +kernel)
  have rows320to328 : Rows 320 328 := rows_of_check _ _ (by decide +kernel)
  have rows328to336 : Rows 328 336 := rows_of_check _ _ (by decide +kernel)
  have rows336to344 : Rows 336 344 := rows_of_check _ _ (by decide +kernel)
  have rows344to352 : Rows 344 352 := rows_of_check _ _ (by decide +kernel)
  have rows352to360 : Rows 352 360 := rows_of_check _ _ (by decide +kernel)
  have rows360to368 : Rows 360 368 := rows_of_check _ _ (by decide +kernel)
  have rows368to376 : Rows 368 376 := rows_of_check _ _ (by decide +kernel)
  have rows376to384 : Rows 376 384 := rows_of_check _ _ (by decide +kernel)
  have rows384to392 : Rows 384 392 := rows_of_check _ _ (by decide +kernel)
  have rows392to400 : Rows 392 400 := rows_of_check _ _ (by decide +kernel)
  have rows400to408 : Rows 400 408 := rows_of_check _ _ (by decide +kernel)
  have rows408to416 : Rows 408 416 := rows_of_check _ _ (by decide +kernel)
  have rows416to424 : Rows 416 424 := rows_of_check _ _ (by decide +kernel)
  have rows424to432 : Rows 424 432 := rows_of_check _ _ (by decide +kernel)
  have rows432to440 : Rows 432 440 := rows_of_check _ _ (by decide +kernel)
  have rows440to448 : Rows 440 448 := rows_of_check _ _ (by decide +kernel)
  have rows448to456 : Rows 448 456 := rows_of_check _ _ (by decide +kernel)
  have rows456to464 : Rows 456 464 := rows_of_check _ _ (by decide +kernel)
  have rows464to472 : Rows 464 472 := rows_of_check _ _ (by decide +kernel)
  have rows472to480 : Rows 472 480 := rows_of_check _ _ (by decide +kernel)
  have rows480to488 : Rows 480 488 := rows_of_check _ _ (by decide +kernel)
  have rows488to496 : Rows 488 496 := rows_of_check _ _ (by decide +kernel)
  have rows496to504 : Rows 496 504 := rows_of_check _ _ (by decide +kernel)
  have rows504to512 : Rows 504 512 := rows_of_check _ _ (by decide +kernel)
  have rows512to520 : Rows 512 520 := rows_of_check _ _ (by decide +kernel)
  have rows520to528 : Rows 520 528 := rows_of_check _ _ (by decide +kernel)
  have rows528to536 : Rows 528 536 := rows_of_check _ _ (by decide +kernel)
  have rows536to544 : Rows 536 544 := rows_of_check _ _ (by decide +kernel)
  have rows544to552 : Rows 544 552 := rows_of_check _ _ (by decide +kernel)
  have rows552to560 : Rows 552 560 := rows_of_check _ _ (by decide +kernel)
  have rows560to568 : Rows 560 568 := rows_of_check _ _ (by decide +kernel)
  have rows568to576 : Rows 568 576 := rows_of_check _ _ (by decide +kernel)
  have rows576to584 : Rows 576 584 := rows_of_check _ _ (by decide +kernel)
  have rows584to592 : Rows 584 592 := rows_of_check _ _ (by decide +kernel)
  have rows592to600 : Rows 592 600 := rows_of_check _ _ (by decide +kernel)
  have rows600to608 : Rows 600 608 := rows_of_check _ _ (by decide +kernel)
  have rows608to616 : Rows 608 616 := rows_of_check _ _ (by decide +kernel)
  have rows616to624 : Rows 616 624 := rows_of_check _ _ (by decide +kernel)
  have rows624to632 : Rows 624 632 := rows_of_check _ _ (by decide +kernel)
  have rows632to640 : Rows 632 640 := rows_of_check _ _ (by decide +kernel)
  have rows640to648 : Rows 640 648 := rows_of_check _ _ (by decide +kernel)
  have rows648to656 : Rows 648 656 := rows_of_check _ _ (by decide +kernel)
  have rows656to664 : Rows 656 664 := rows_of_check _ _ (by decide +kernel)
  have rows664to672 : Rows 664 672 := rows_of_check _ _ (by decide +kernel)
  have rows672to680 : Rows 672 680 := rows_of_check _ _ (by decide +kernel)
  have rows680to688 : Rows 680 688 := rows_of_check _ _ (by decide +kernel)
  have rows688to696 : Rows 688 696 := rows_of_check _ _ (by decide +kernel)
  have rows696to704 : Rows 696 704 := rows_of_check _ _ (by decide +kernel)
  have rows704to712 : Rows 704 712 := rows_of_check _ _ (by decide +kernel)
  have rows712to720 : Rows 712 720 := rows_of_check _ _ (by decide +kernel)
  have rows720to728 : Rows 720 728 := rows_of_check _ _ (by decide +kernel)
  have rows728to736 : Rows 728 736 := rows_of_check _ _ (by decide +kernel)
  have rows736to744 : Rows 736 744 := rows_of_check _ _ (by decide +kernel)
  have rows744to752 : Rows 744 752 := rows_of_check _ _ (by decide +kernel)
  have rows752to760 : Rows 752 760 := rows_of_check _ _ (by decide +kernel)
  have rows760to768 : Rows 760 768 := rows_of_check _ _ (by decide +kernel)
  have rows768to776 : Rows 768 776 := rows_of_check _ _ (by decide +kernel)
  have rows776to784 : Rows 776 784 := rows_of_check _ _ (by decide +kernel)
  have rows784to792 : Rows 784 792 := rows_of_check _ _ (by decide +kernel)
  have rows792to800 : Rows 792 800 := rows_of_check _ _ (by decide +kernel)
  have rows800to808 : Rows 800 808 := rows_of_check _ _ (by decide +kernel)
  have rows808to816 : Rows 808 816 := rows_of_check _ _ (by decide +kernel)
  have rows816to824 : Rows 816 824 := rows_of_check _ _ (by decide +kernel)
  have rows824to832 : Rows 824 832 := rows_of_check _ _ (by decide +kernel)
  have rows832to840 : Rows 832 840 := rows_of_check _ _ (by decide +kernel)
  have rows840to848 : Rows 840 848 := rows_of_check _ _ (by decide +kernel)
  have rows848to856 : Rows 848 856 := rows_of_check _ _ (by decide +kernel)
  have rows856to864 : Rows 856 864 := rows_of_check _ _ (by decide +kernel)
  have rows864to872 : Rows 864 872 := rows_of_check _ _ (by decide +kernel)
  have rows872to880 : Rows 872 880 := rows_of_check _ _ (by decide +kernel)
  have rows880to888 : Rows 880 888 := rows_of_check _ _ (by decide +kernel)
  have rows888to896 : Rows 888 896 := rows_of_check _ _ (by decide +kernel)
  have rows896to904 : Rows 896 904 := rows_of_check _ _ (by decide +kernel)
  have rows904to912 : Rows 904 912 := rows_of_check _ _ (by decide +kernel)
  have rows912to920 : Rows 912 920 := rows_of_check _ _ (by decide +kernel)
  have rows920to928 : Rows 920 928 := rows_of_check _ _ (by decide +kernel)
  have rows928to936 : Rows 928 936 := rows_of_check _ _ (by decide +kernel)
  have rows936to944 : Rows 936 944 := rows_of_check _ _ (by decide +kernel)
  have rows944to952 : Rows 944 952 := rows_of_check _ _ (by decide +kernel)
  have rows952to960 : Rows 952 960 := rows_of_check _ _ (by decide +kernel)
  have rows960to968 : Rows 960 968 := rows_of_check _ _ (by decide +kernel)
  have rows968to976 : Rows 968 976 := rows_of_check _ _ (by decide +kernel)
  have rows976to984 : Rows 976 984 := rows_of_check _ _ (by decide +kernel)
  have rows984to992 : Rows 984 992 := rows_of_check _ _ (by decide +kernel)
  have rows992to1000 : Rows 992 1000 := rows_of_check _ _ (by decide +kernel)
  have rows1000to1008 : Rows 1000 1008 := rows_of_check _ _ (by decide +kernel)
  have rows1008to1016 : Rows 1008 1016 := rows_of_check _ _ (by decide +kernel)
  have rows1016to1024 : Rows 1016 1024 := rows_of_check _ _ (by decide +kernel)
  have rows1024to1032 : Rows 1024 1032 := rows_of_check _ _ (by decide +kernel)
  have rows1032to1040 : Rows 1032 1040 := rows_of_check _ _ (by decide +kernel)
  have rows1040to1048 : Rows 1040 1048 := rows_of_check _ _ (by decide +kernel)
  have rows1048to1056 : Rows 1048 1056 := rows_of_check _ _ (by decide +kernel)
  have rows1056to1064 : Rows 1056 1064 := rows_of_check _ _ (by decide +kernel)
  have rows1064to1072 : Rows 1064 1072 := rows_of_check _ _ (by decide +kernel)
  have rows1072to1080 : Rows 1072 1080 := rows_of_check _ _ (by decide +kernel)
  have rows1080to1088 : Rows 1080 1088 := rows_of_check _ _ (by decide +kernel)
  have rows1088to1096 : Rows 1088 1096 := rows_of_check _ _ (by decide +kernel)
  have rows1096to1104 : Rows 1096 1104 := rows_of_check _ _ (by decide +kernel)
  have rows1104to1109 : Rows 1104 1109 := rows_of_check _ _ (by decide +kernel)
  exact (rows_join (rows_join (rows_join (rows_join (rows_join (rows_join (rows_join (rows_join rows0to8 rows8to16) (rows_join rows16to24 rows24to32)) (rows_join (rows_join rows32to40 rows40to48) (rows_join rows48to56 rows56to64))) (rows_join (rows_join (rows_join rows64to72 rows72to80) (rows_join rows80to88 rows88to96)) (rows_join (rows_join rows96to104 rows104to112) (rows_join rows112to120 rows120to128)))) (rows_join (rows_join (rows_join (rows_join rows128to136 rows136to144) (rows_join rows144to152 rows152to160)) (rows_join (rows_join rows160to168 rows168to176) (rows_join rows176to184 rows184to192))) (rows_join (rows_join (rows_join rows192to200 rows200to208) (rows_join rows208to216 rows216to224)) (rows_join (rows_join rows224to232 rows232to240) (rows_join rows240to248 rows248to256))))) (rows_join (rows_join (rows_join (rows_join (rows_join rows256to264 rows264to272) (rows_join rows272to280 rows280to288)) (rows_join (rows_join rows288to296 rows296to304) (rows_join rows304to312 rows312to320))) (rows_join (rows_join (rows_join rows320to328 rows328to336) (rows_join rows336to344 rows344to352)) (rows_join (rows_join rows352to360 rows360to368) (rows_join rows368to376 rows376to384)))) (rows_join (rows_join (rows_join (rows_join rows384to392 rows392to400) (rows_join rows400to408 rows408to416)) (rows_join (rows_join rows416to424 rows424to432) (rows_join rows432to440 rows440to448))) (rows_join (rows_join (rows_join rows448to456 rows456to464) (rows_join rows464to472 rows472to480)) (rows_join (rows_join rows480to488 rows488to496) (rows_join rows496to504 rows504to512)))))) (rows_join (rows_join (rows_join (rows_join (rows_join (rows_join rows512to520 rows520to528) (rows_join rows528to536 rows536to544)) (rows_join (rows_join rows544to552 rows552to560) (rows_join rows560to568 rows568to576))) (rows_join (rows_join (rows_join rows576to584 rows584to592) (rows_join rows592to600 rows600to608)) (rows_join (rows_join rows608to616 rows616to624) (rows_join rows624to632 rows632to640)))) (rows_join (rows_join (rows_join (rows_join rows640to648 rows648to656) (rows_join rows656to664 rows664to672)) (rows_join (rows_join rows672to680 rows680to688) (rows_join rows688to696 rows696to704))) (rows_join (rows_join (rows_join rows704to712 rows712to720) (rows_join rows720to728 rows728to736)) (rows_join (rows_join rows736to744 rows744to752) (rows_join rows752to760 rows760to768))))) (rows_join (rows_join (rows_join (rows_join (rows_join rows768to776 rows776to784) (rows_join rows784to792 rows792to800)) (rows_join (rows_join rows800to808 rows808to816) (rows_join rows816to824 rows824to832))) (rows_join (rows_join (rows_join rows832to840 rows840to848) (rows_join rows848to856 rows856to864)) (rows_join (rows_join rows864to872 rows872to880) (rows_join rows880to888 rows888to896)))) (rows_join (rows_join (rows_join (rows_join rows896to904 rows904to912) (rows_join rows912to920 rows920to928)) (rows_join (rows_join rows928to936 rows936to944) (rows_join rows944to952 rows952to960))) (rows_join (rows_join (rows_join rows960to968 rows968to976) (rows_join rows976to984 rows984to992)) (rows_join (rows_join rows992to1000 rows1000to1008) (rows_join rows1008to1016 rows1016to1024))))))) (rows_join (rows_join (rows_join (rows_join rows1024to1032 rows1032to1040) (rows_join rows1040to1048 rows1048to1056)) (rows_join (rows_join rows1056to1064 rows1064to1072) (rows_join rows1072to1080 rows1080to1088))) (rows_join (rows_join rows1088to1096 rows1096to1104) rows1104to1109)))
private theorem allRows (k : ℕ) (hk : k < 1109) : rowCountOk k = true := verifiedRows k (Nat.zero_le _) hk
theorem sqCount_ok (k : ℕ) (hk : k ≤ 1109) : sqCount k = Nat.primeCounting (k^2) := by
  induction k with
  | zero => decide +kernel
  | succ k ih => exact rowCount_sound k (by omega) (allRows k (by omega)) (ih (by omega))

private def indexPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
    73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
    163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241,
    251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347,
    349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439,
    443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547,
    557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643,
    647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751,
    757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859,
    863, 877]

/-- The zero-indexed prime table through index 150, with default 0 beyond the table. -/
def primeBound (n : ℕ) : ℕ := indexPrimes.getD n 0

private theorem indexPrimes_eq :
    indexPrimes = (List.range 878).filter (fun p => decide (2 ≤ p) && p.minFac == p) := by
  decide +kernel

theorem primeBound_le (n : ℕ) (_hn : 0 < n) (hN : n ≤ 150) :
    primeBound n ≤ Nat.nth Nat.Prime n := by
  have hn : n < indexPrimes.length := by
    change n < 151
    exact Nat.lt_succ_of_le hN
  have mem_indexPrimes (p : ℕ) : p ∈ indexPrimes ↔ p < 878 ∧ Nat.Prime p := by
    rw [indexPrimes_eq]
    simp [Nat.prime_def_minFac]
  have hbound := ((mem_indexPrimes _).mp (List.getElem_mem (l := indexPrimes) hn)).1
  have hsorted : indexPrimes.Pairwise (· < ·) := by
    rw [indexPrimes_eq]
    exact List.pairwise_lt_range.filter _
  rw [primeBound, List.getD_eq_getElem _ _ hn]
  apply (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp
  rw [Nat.count_eq_card_filter_range]
  calc
    _ ≤ (indexPrimes.take n).toFinset.card := by
      apply Finset.card_le_card
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp
        ((mem_indexPrimes p).mpr ⟨hp.1.trans hbound, hp.2⟩)
      have hin : i < n := by
        by_contra! hni
        rcases hni.eq_or_lt with rfl | hni
        · exact (lt_irrefl _ hp.1)
        · exact (List.pairwise_iff_getElem.mp hsorted n i hn hi hni).not_gt hp.1
      rw [List.mem_toFinset]
      exact List.mem_iff_getElem.mpr ⟨i, by simpa using ⟨hin, hi⟩, List.getElem_take⟩
    _ ≤ (indexPrimes.take n).length := List.toFinset_card_le _
    _ ≤ n := by simp
namespace ResidueWitness

/-- Bit `r` is set when one of these prime counts gives residue `r` modulo `n`. -/
private def residueMask (n : ℕ) : List ℕ → ℕ
  | [] => 0
  | count :: counts => 2 ^ (count % n) ||| residueMask n counts

private theorem testBit_residueMask (n r : ℕ) (counts : List ℕ) :
    (residueMask n counts).testBit r = true ↔
      ∃ count ∈ counts, count % n = r := by
  induction counts with
  | nil => simp [residueMask]
  | cons count counts ih => simp [residueMask, Nat.testBit_two_pow, ih]

private def witnessLimit (n : ℕ) : ℕ := min 1109 (2 * primeBound n - 3)

private def witnessCounts (n : ℕ) : List ℕ :=
  (sqTable.toList.drop 1).take (witnessLimit n)

private def checkBlock (block : ℕ) : Bool :=
  (List.range' (10 * block + 1) 10).all
    (fun n => residueMask n (witnessCounts n) == 2 ^ n - 1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked (block : Fin 15) : checkBlock block = true := by
  fin_cases block <;> decide +kernel

theorem coverage
    (sqCount_ok : ∀ k : ℕ, k ≤ 1109 → sqCount k = Nat.primeCounting (k ^ 2))
    (primeBound_le : ∀ n : ℕ, 0 < n → n ≤ 150 → primeBound n ≤ Nat.nth Nat.Prime n) :
    ∀ n : ℕ, 0 < n → n ≤ 150 → ∀ r : ℕ, r < n → ∃ k : ℕ,
      1 ≤ k ∧ k < 2 * Nat.nth Nat.Prime n - 2 ∧ Nat.primeCounting (k ^ 2) % n = r := by
  intro n hn hN r hr
  let block : Fin 15 := ⟨(n - 1) / 10, by omega⟩
  have hmem : n ∈ List.range' (10 * (block : ℕ) + 1) 10 := by
    simp only [List.mem_range'_1, block]
    omega
  have hchecked := checked block
  unfold checkBlock at hchecked
  have hmask : residueMask n (witnessCounts n) = 2 ^ n - 1 :=
    beq_iff_eq.mp (List.all_eq_true.mp hchecked n hmem)
  have hbit : (residueMask n (witnessCounts n)).testBit r = true := by
    simp [hmask, hr]
  obtain ⟨count, hcount, hres⟩ := (testBit_residueMask n r (witnessCounts n)).mp hbit
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hcount
  have hiLength := of_getElem?_eq_some (c := witnessCounts n) (i := i) hi
  have hilim : i < witnessLimit n := hiLength.trans_le (List.length_take_le _ _)
  unfold witnessCounts at hi
  rw [List.getElem?_take_of_lt hilim, List.getElem?_drop, Array.getElem?_toList] at hi
  have hcountAt : sqCount (1 + i) = count := by
    simp [sqCount, hi]
  unfold witnessLimit at hilim
  have hkSquare : 1 + i ≤ 1109 := by omega
  have hprime := primeBound_le n hn hN
  exact ⟨1 + i, by omega, by omega, by rw [← sqCount_ok _ hkSquare, hcountAt, hres]⟩

end ResidueWitness

end OMA.A237656Finite

open OMA.A237656Finite in
theorem OMA.solution : OMA.R_oeis_a237656_R1.H1 := by
  exact ResidueWitness.coverage sqCount_ok primeBound_le
