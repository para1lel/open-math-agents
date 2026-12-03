import OMAReductions.R_oeis_a252666_R1

-- Step oeis-a252666.R1.H1: hypothesis H1 of reduction oeis-a252666.R1
-- Credit: @para1lel
-- H1 := ∀ n : ℕ, 3 ≤ n → n ≤ 800 → ∃ k : ℕ, pr n ∣ s k

namespace DecimalCertificate
open OMA.S_oeis_a252666

-- Compute the digit sum by splitting a block of 2^h decimal places into halves.
private def block : ℕ → ℕ → ℕ
  | 0, n => n
  | h+1, n => if n < 10 then n else
      let base := 10 ^ (2 ^ h)
      block h (n % base) + block h (n / base)

private lemma splitSum (n w : ℕ) :
    (Nat.digits 10 n).sum = (Nat.digits 10 (n % 10^w)).sum + (Nat.digits 10 (n / 10^w)).sum := by
  by_cases hq : n / 10^w = 0
  · have hlt : n < 10^w := (Nat.div_eq_zero_iff.mp hq).resolve_left (by positivity)
    simp [hq, Nat.mod_eq_of_lt hlt]
  have hl : (Nat.digits 10 (n%10^w)).length ≤ w := by
    by_cases hz : n % 10^w = 0
    · simp [hz]
    rw [Nat.length_digits _ _ (by decide) hz]
    exact Nat.log_lt_of_lt_pow hz (Nat.mod_lt _ (by positivity))
  have h := Nat.digits_append_zeroes_append_digits (b := 10) (m := n/10^w) (n := n%10^w)
    (k := w - (Nat.digits 10 (n%10^w)).length) (by decide) (Nat.pos_of_ne_zero hq)
  rw [Nat.add_sub_of_le hl, Nat.mod_add_div] at h
  rw [← h]
  simp

private theorem block_spec (h n : ℕ) (hn : n < 10^(2^h)) :
    block h n = (Nat.digits 10 n).sum := by
  have small {x : ℕ} (hx : x < 10) : (Nat.digits 10 x).sum = x := by
    by_cases hz : x = 0
    · simp [hz]
    · simp [Nat.digits_of_lt 10 x hz hx]
  induction h generalizing n with
  | zero => exact (small (x := n) (by simpa using hn)).symm
  | succ h ih =>
    simp only [block]
    split_ifs with hx
    · exact (small hx).symm
    rw [splitSum n (2^h), ih _ (Nat.mod_lt _ (by positivity)), ih]
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    simpa [pow_succ, pow_mul, sq] using hn

private lemma oddDivisor {p k : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (h : p ∣ (Nat.digits 10 (2^k)).sum) : p ∣ s k := by
  let d := (Nat.digits 10 (2^k)).sum
  have he := Nat.div_mul_cancel (pow_padicValNat_dvd (p := 2) (n := d))
  change p ∣ d / 2 ^ padicValNat 2 d
  change p ∣ d at h
  rw [← he] at h
  exact (hp.dvd_mul.mp h).resolve_right (fun hw => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hw)))

-- The largest prime in the certificate is below 80².
private def trial (q : ℕ) : Bool := decide (2 ≤ q) &&
  (List.range 78).all (fun t => decide (q < (t+2)*(t+2) ∨ q % (t+2) ≠ 0))

private theorem trial_iff {q : ℕ} (hbound : q < 80*80) : trial q = true ↔ q.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  rw [Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hs hd => ?_⟩
    have hb := Nat.sqrt_lt.mpr hbound
    have hv := h (m-2) (by omega)
    rw [Nat.sub_add_cancel hm] at hv
    exact hv.elim (Nat.not_lt.mpr (Nat.le_sqrt.mp hs)) (fun hn => hn (Nat.mod_eq_zero_of_dvd hd))
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun t _ => ?_⟩
    by_cases ht : q < (t+2)*(t+2)
    · exact Or.inl ht
    · exact Or.inr (fun hz => h _ (by omega) (Nat.le_sqrt.mpr (Nat.le_of_not_gt ht)) (Nat.dvd_of_mod_eq_zero hz))

private def primeDecision (q : ℕ) : Decidable q.Prime :=
  if h : q < 80*80 then decidable_of_iff (trial q = true) (trial_iff h) else inferInstance

-- A row contains the next prime and an exponent witnessing divisibility of its digit sum.
private def rowOK (prev q k : ℕ) : Bool :=
  decide (prev < q) && @decide q.Prime (primeDecision q) &&
    (List.range (q-prev-1)).all (fun t => !(@decide (prev+t+1).Prime (primeDecision _))) &&
    decide (k ≤ 30000) && (block 14 (2^k) % q == 0)

private def valid (prev : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (q,k) :: rows => rowOK prev q k && valid q rows

private def lastPrime (prev : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => prev
  | (q,_) :: rows => lastPrime q rows

private def Prefix (i p : ℕ) : Prop := Nat.nth Nat.Prime i = p ∧
  ∀ j, 1 < j → j ≤ i → ∃ k, Nat.nth Nat.Prime j ∣ s k

private theorem nextRow {i p q k : ℕ} (base : Prefix i p) (ok : rowOK p q k = true) :
    Prefix (i+1) q := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨hpq, hq⟩, hgap⟩, hk⟩, hsum⟩ := ok
  have hn : p < Nat.nth Nat.Prime (i+1) := base.1 ▸ Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
  have hnext : Nat.nth Nat.Prime (i+1) = q := by
    apply le_antisymm
    · by_contra! h
      exact hpq.not_ge (base.1 ▸ Nat.le_nth_of_lt_nth_succ h hq)
    · by_contra! h
      let z := Nat.nth Nat.Prime (i+1)
      have ht : z-p-1 ∈ List.range (q-p-1) := List.mem_range.mpr (by dsimp [z]; omega)
      have hfalse := List.all_eq_true.mp hgap (z-p-1) ht
      have heq : p+(z-p-1)+1 = z := by dsimp [z]; omega
      simp [heq, z, Nat.prime_nth_prime] at hfalse
  refine ⟨hnext, ?_⟩
  intro j hj hji
  by_cases h : j ≤ i
  · exact base.2 j hj h
  obtain rfl : j = i+1 := by omega
  rw [hnext]
  have h2 : q ≠ 2 := by have := Nat.add_two_le_nth_prime (i+1); omega
  have hb : 2^k < 10^(2^14) := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
    (by decide +kernel : 2^30000 < 10^(2^14))
  exact ⟨k, oddDivisor hq h2 (Nat.dvd_of_mod_eq_zero (by rwa [← block_spec 14 _ hb]))⟩

private theorem extend (rows : List (ℕ × ℕ)) {i p : ℕ} (base : Prefix i p)
    (cert : valid p rows = true) : Prefix (i+rows.length) (lastPrime p rows) := by
  induction rows generalizing i p with
  | nil => simpa [lastPrime] using base
  | cons row rows ih =>
    obtain ⟨q,k⟩ := row
    simp only [valid, Bool.and_eq_true] at cert
    obtain ⟨h, rest⟩ := cert
    simpa [lastPrime, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (nextRow base h) rest

private theorem start : Prefix 1 3 := ⟨Nat.nth_prime_one_eq_three, by omega⟩


-- Consecutive prime certificates, grouped so the kernel checks each block independently.
private theorem through13 : Prefix 13 43 :=
  extend [(5, 5), (7, 4), (11, 7), (13, 8), (17, 47), (19, 12), (23, 42), (29, 19), (31, 20), (37, 24), (41, 23), (43, 28)]
    start (by decide +kernel)

private theorem through25 : Prefix 25 101 :=
  extend [(47, 31), (53, 76), (59, 35), (61, 34), (67, 38), (71, 39), (73, 48), (79, 52), (83, 116), (89, 63), (97, 387), (101, 140)]
    through13 (by decide +kernel)

private theorem through37 : Prefix 37 163 :=
  extend [(103, 68), (107, 81), (109, 66), (113, 89), (127, 96), (131, 198), (137, 97), (139, 92), (149, 415), (151, 94), (157, 535), (163, 229)]
    through25 (by decide +kernel)

private theorem through49 : Prefix 49 229 :=
  extend [(167, 119), (173, 121), (179, 539), (181, 132), (191, 133), (193, 146), (197, 292), (199, 162), (211, 158), (223, 148), (227, 651), (229, 164)]
    through37 (by decide +kernel)

private theorem through61 : Prefix 61 293 :=
  extend [(233, 153), (239, 167), (241, 196), (251, 165), (257, 757), (263, 205), (269, 201), (271, 1013), (277, 184), (281, 175), (283, 206), (293, 432)]
    through49 (by decide +kernel)

private theorem through73 : Prefix 73 373 :=
  extend [(307, 252), (311, 215), (313, 214), (317, 235), (331, 238), (337, 236), (347, 269), (349, 220), (353, 259), (359, 273), (367, 996), (373, 266)]
    through61 (by decide +kernel)

private theorem through85 : Prefix 85 443 :=
  extend [(379, 288), (383, 281), (389, 578), (397, 565), (401, 582), (409, 290), (419, 624), (421, 599), (431, 604), (433, 312), (439, 316), (443, 325)]
    through73 (by decide +kernel)

private theorem through97 : Prefix 97 521 :=
  extend [(449, 1283), (457, 328), (461, 692), (463, 687), (467, 339), (479, 1467), (487, 384), (491, 744), (499, 362), (503, 381), (509, 353), (521, 345)]
    through85 (by decide +kernel)

private theorem through109 : Prefix 109 601 :=
  extend [(523, 342), (541, 396), (547, 400), (557, 399), (563, 792), (569, 860), (571, 2167), (577, 1700), (587, 463), (593, 429), (599, 443), (601, 1758)]
    through97 (by decide +kernel)

private theorem through121 : Prefix 121 673 :=
  extend [(607, 422), (613, 426), (617, 485), (619, 893), (631, 895), (641, 848), (643, 987), (647, 982), (653, 948), (659, 439), (661, 494), (673, 971)]
    through109 (by decide +kernel)

private theorem through133 : Prefix 133 757 :=
  extend [(677, 469), (683, 483), (691, 484), (701, 2636), (709, 478), (719, 477), (727, 550), (733, 512), (739, 2228), (743, 515), (751, 536), (757, 564)]
    through121 (by decide +kernel)

private theorem through145 : Prefix 145 839 :=
  extend [(761, 1080), (769, 590), (773, 543), (787, 656), (797, 569), (809, 591), (811, 570), (821, 601), (823, 572), (827, 597), (829, 600), (839, 1232)]
    through133 (by decide +kernel)

private theorem through157 : Prefix 157 929 :=
  extend [(853, 598), (857, 595), (859, 1263), (863, 645), (877, 680), (881, 663), (883, 618), (887, 659), (907, 652), (911, 679), (919, 660), (929, 721)]
    through145 (by decide +kernel)

private theorem through169 : Prefix 169 1013 :=
  extend [(937, 708), (941, 701), (947, 1412), (953, 699), (967, 716), (971, 711), (977, 1386), (983, 5117), (991, 696), (997, 718), (1009, 726), (1013, 761)]
    through157 (by decide +kernel)

private theorem through181 : Prefix 181 1091 :=
  extend [(1019, 1544), (1021, 2974), (1031, 803), (1033, 802), (1039, 728), (1049, 731), (1051, 1535), (1061, 723), (1063, 780), (1069, 730), (1087, 1595), (1091, 871)]
    through169 (by decide +kernel)

private theorem through193 : Prefix 193 1181 :=
  extend [(1093, 782), (1097, 807), (1103, 5673), (1109, 853), (1117, 822), (1123, 814), (1129, 812), (1151, 4094), (1153, 828), (1163, 1622), (1171, 1669), (1181, 865)]
    through181 (by decide +kernel)

private theorem through205 : Prefix 205 1277 :=
  extend [(1187, 849), (1193, 857), (1201, 818), (1213, 898), (1217, 925), (1223, 1864), (1229, 1854), (1231, 910), (1237, 1767), (1249, 988), (1259, 897), (1277, 969)]
    through193 (by decide +kernel)

private theorem through217 : Prefix 217 1361 :=
  extend [(1279, 942), (1283, 1926), (1289, 937), (1291, 956), (1297, 1831), (1301, 953), (1303, 976), (1307, 919), (1319, 947), (1321, 970), (1327, 1010), (1361, 1982)]
    through205 (by decide +kernel)

private theorem through229 : Prefix 229 1451 :=
  extend [(1367, 891), (1373, 1007), (1381, 2019), (1399, 980), (1409, 2010), (1423, 1026), (1427, 1025), (1429, 1006), (1433, 4263), (1439, 4253), (1447, 1096), (1451, 1027)]
    through217 (by decide +kernel)

private theorem through241 : Prefix 241 1531 :=
  extend [(1453, 1052), (1459, 1062), (1471, 1094), (1481, 4465), (1483, 2093), (1487, 1105), (1489, 1112), (1493, 1089), (1499, 1127), (1511, 1083), (1523, 1099), (1531, 2275)]
    through229 (by decide +kernel)

private theorem through253 : Prefix 253 1609 :=
  extend [(1543, 1142), (1549, 2251), (1553, 2238), (1559, 1141), (1567, 1140), (1571, 4489), (1579, 4624), (1583, 4685), (1597, 1130), (1601, 1221), (1607, 1145), (1609, 1168)]
    through241 (by decide +kernel)

private theorem through265 : Prefix 265 1699 :=
  extend [(1613, 1189), (1619, 1143), (1621, 1218), (1627, 1198), (1637, 1167), (1657, 1284), (1663, 1204), (1667, 1297), (1669, 1262), (1693, 1212), (1697, 2436), (1699, 1246)]
    through253 (by decide +kernel)

private theorem through277 : Prefix 277 1789 :=
  extend [(1709, 1245), (1721, 1315), (1723, 1202), (1733, 1223), (1741, 5164), (1747, 5024), (1753, 2639), (1759, 1292), (1777, 2547), (1783, 1302), (1787, 1295), (1789, 5346)]
    through265 (by decide +kernel)

private theorem through289 : Prefix 289 1889 :=
  extend [(1801, 1308), (1811, 1237), (1823, 1391), (1831, 1328), (1847, 2654), (1861, 2675), (1867, 1376), (1871, 1365), (1873, 1344), (1877, 2814), (1879, 1360), (1889, 1377)]
    through277 (by decide +kernel)

private theorem through301 : Prefix 301 1997 :=
  extend [(1901, 1441), (1907, 2794), (1913, 2844), (1931, 5695), (1933, 1390), (1949, 1379), (1951, 1414), (1973, 1387), (1979, 1407), (1987, 1384), (1993, 1454), (1997, 1401)]
    through289 (by decide +kernel)

private theorem through313 : Prefix 313 2083 :=
  extend [(1999, 1470), (2003, 6013), (2011, 1394), (2017, 1524), (2027, 1513), (2029, 1472), (2039, 1451), (2053, 1482), (2063, 1525), (2069, 1533), (2081, 1531), (2083, 3009)]
    through301 (by decide +kernel)

private theorem through325 : Prefix 325 2161 :=
  extend [(2087, 1545), (2089, 3049), (2099, 3050), (2111, 1571), (2113, 1450), (2129, 1481), (2131, 1606), (2137, 3135), (2141, 1641), (2143, 6266), (2153, 6507), (2161, 1572)]
    through313 (by decide +kernel)

private theorem through337 : Prefix 337 2273 :=
  extend [(2179, 1608), (2203, 6432), (2207, 1633), (2213, 3274), (2221, 3161), (2237, 3264), (2239, 6636), (2243, 1687), (2251, 6710), (2267, 1695), (2269, 3439), (2273, 1685)]
    through325 (by decide +kernel)

private theorem through349 : Prefix 349 2357 :=
  extend [(2281, 1706), (2287, 1668), (2293, 6642), (2297, 8424), (2309, 1637), (2311, 1666), (2333, 1681), (2339, 3448), (2341, 1674), (2347, 1732), (2351, 3344), (2357, 1725)]
    through337 (by decide +kernel)

private theorem through361 : Prefix 361 2441 :=
  extend [(2371, 3549), (2377, 1740), (2381, 1763), (2383, 1786), (2389, 3543), (2393, 1809), (2399, 1745), (2411, 1797), (2417, 1811), (2423, 8916), (2437, 1726), (2441, 1789)]
    through349 (by decide +kernel)

private theorem through373 : Prefix 373 2551 :=
  extend [(2447, 1881), (2459, 1807), (2467, 1800), (2473, 1750), (2477, 1801), (2503, 3751), (2521, 1830), (2531, 1825), (2539, 1884), (2543, 3792), (2549, 3626), (2551, 1868)]
    through361 (by decide +kernel)

private theorem through385 : Prefix 385 2663 :=
  extend [(2557, 2004), (2579, 1865), (2591, 3688), (2593, 13336), (2609, 1833), (2617, 1948), (2621, 1921), (2633, 3906), (2647, 1974), (2657, 1915), (2659, 1832), (2663, 1935)]
    through373 (by decide +kernel)

private theorem through397 : Prefix 397 2729 :=
  extend [(2671, 3959), (2677, 2018), (2683, 4033), (2687, 1919), (2689, 1978), (2693, 1903), (2699, 4024), (2707, 2038), (2711, 1957), (2713, 3951), (2719, 3931), (2729, 10098)]
    through385 (by decide +kernel)

private theorem through409 : Prefix 409 2819 :=
  extend [(2731, 1910), (2741, 10072), (2749, 1940), (2753, 3934), (2767, 2012), (2777, 2009), (2789, 1989), (2791, 2046), (2797, 2140), (2801, 2029), (2803, 2030), (2819, 2095)]
    through397 (by decide +kernel)

private theorem through421 : Prefix 421 2917 :=
  extend [(2833, 2152), (2837, 2131), (2843, 4186), (2851, 4097), (2857, 2138), (2861, 2223), (2879, 2133), (2887, 2056), (2897, 2169), (2903, 2075), (2909, 2227), (2917, 2076)]
    through409 (by decide +kernel)

private theorem through433 : Prefix 433 3023 :=
  extend [(2927, 2179), (2939, 2213), (2953, 2184), (2957, 2177), (2963, 4400), (2969, 2127), (2971, 4369), (2999, 2185), (3001, 2156), (3011, 4326), (3019, 4377), (3023, 8879)]
    through421 (by decide +kernel)

private theorem through445 : Prefix 445 3137 :=
  extend [(3037, 2210), (3041, 4492), (3049, 2176), (3061, 8960), (3067, 2260), (3079, 2280), (3083, 2267), (3089, 2173), (3109, 2234), (3119, 2369), (3121, 11301), (3137, 2339)]
    through433 (by decide +kernel)

private theorem through457 : Prefix 457 3251 :=
  extend [(3163, 2402), (3167, 2319), (3169, 4585), (3181, 2204), (3187, 4615), (3191, 2285), (3203, 4684), (3209, 2465), (3217, 2294), (3221, 19068), (3229, 9570), (3251, 2353)]
    through445 (by decide +kernel)

private theorem through469 : Prefix 469 3331 :=
  extend [(3253, 4803), (3257, 2373), (3259, 4891), (3271, 9796), (3299, 2423), (3301, 2530), (3307, 12019), (3313, 2466), (3319, 2434), (3323, 2467), (3329, 2511), (3331, 4951)]
    through457 (by decide +kernel)

private theorem through481 : Prefix 481 3449 :=
  extend [(3343, 2528), (3347, 2469), (3359, 2419), (3361, 2414), (3371, 5040), (3373, 4979), (3389, 2429), (3391, 2578), (3407, 2489), (3413, 2509), (3433, 4959), (3449, 20428)]
    through469 (by decide +kernel)

private theorem through493 : Prefix 493 3533 :=
  extend [(3457, 5113), (3461, 2555), (3463, 2560), (3467, 2635), (3469, 2474), (3491, 5092), (3499, 5249), (3511, 10526), (3517, 2548), (3527, 5176), (3529, 2646), (3533, 2543)]
    through481 (by decide +kernel)

private theorem through505 : Prefix 505 3617 :=
  extend [(3539, 2677), (3541, 2546), (3547, 2664), (3557, 2623), (3559, 2660), (3571, 2644), (3581, 5182), (3583, 5347), (3593, 2617), (3607, 5201), (3613, 2606), (3617, 2613)]
    through493 (by decide +kernel)

private theorem through517 : Prefix 517 3709 :=
  extend [(3623, 2615), (3631, 2624), (3637, 2580), (3643, 5351), (3659, 5562), (3671, 5338), (3673, 2754), (3677, 5406), (3691, 2604), (3697, 2746), (3701, 2629), (3709, 2724)]
    through505 (by decide +kernel)

private theorem through529 : Prefix 529 3821 :=
  extend [(3719, 2695), (3727, 2796), (3733, 2842), (3739, 2672), (3761, 2655), (3767, 5418), (3769, 2722), (3779, 13862), (3793, 2768), (3797, 19525), (3803, 2789), (3821, 19491)]
    through517 (by decide +kernel)

private theorem through541 : Prefix 541 3917 :=
  extend [(3823, 2770), (3833, 5626), (3847, 5763), (3851, 2871), (3853, 2808), (3863, 2791), (3877, 2854), (3881, 2851), (3889, 2934), (3907, 11594), (3911, 5820), (3917, 2863)]
    through529 (by decide +kernel)

private theorem through553 : Prefix 553 4013 :=
  extend [(3919, 5637), (3923, 2949), (3929, 2885), (3931, 2800), (3943, 2838), (3947, 14656), (3967, 2950), (3989, 2983), (4001, 2861), (4003, 5975), (4007, 2953), (4013, 3045)]
    through541 (by decide +kernel)

private theorem through565 : Prefix 565 4111 :=
  extend [(4019, 2957), (4021, 6041), (4027, 2834), (4049, 5926), (4051, 5977), (4057, 3034), (4073, 3083), (4079, 5792), (4091, 3029), (4093, 3010), (4099, 6081), (4111, 5897)]
    through553 (by decide +kernel)

private theorem through577 : Prefix 577 4219 :=
  extend [(4127, 3005), (4129, 3022), (4133, 2977), (4139, 3003), (4153, 3068), (4157, 3075), (4159, 3018), (4177, 6085), (4201, 3106), (4211, 6142), (4217, 3071), (4219, 3142)]
    through565 (by decide +kernel)

private theorem through589 : Prefix 589 4297 :=
  extend [(4229, 6238), (4231, 3120), (4241, 12321), (4243, 3206), (4253, 3119), (4259, 3121), (4261, 3014), (4271, 6216), (4273, 3232), (4283, 3105), (4289, 3107), (4297, 3218)]
    through577 (by decide +kernel)

private theorem through601 : Prefix 601 4423 :=
  extend [(4327, 3304), (4337, 12851), (4339, 3090), (4349, 6356), (4357, 3192), (4363, 3358), (4373, 6448), (4391, 3315), (4397, 3305), (4409, 3243), (4421, 3367), (4423, 6489)]
    through589 (by decide +kernel)

private theorem through613 : Prefix 613 4519 :=
  extend [(4441, 16393), (4447, 13388), (4451, 3287), (4457, 3271), (4463, 3255), (4481, 3387), (4483, 3294), (4493, 3307), (4507, 3280), (4513, 3374), (4517, 3279), (4519, 3288)]
    through601 (by decide +kernel)

private theorem through625 : Prefix 625 4639 :=
  extend [(4523, 3419), (4547, 3427), (4549, 6795), (4561, 6749), (4567, 6759), (4583, 3385), (4591, 3246), (4597, 6839), (4603, 6645), (4621, 3398), (4637, 13533), (4639, 6693)]
    through613 (by decide +kernel)

private theorem through637 : Prefix 637 4729 :=
  extend [(4643, 3489), (4649, 6678), (4651, 3406), (4657, 3332), (4663, 3498), (4673, 3451), (4679, 3483), (4691, 3493), (4703, 6804), (4721, 3527), (4723, 7097), (4729, 3452)]
    through625 (by decide +kernel)

private theorem through649 : Prefix 649 4831 :=
  extend [(4733, 3537), (4751, 6808), (4759, 14214), (4783, 3656), (4787, 3609), (4789, 3558), (4793, 3587), (4799, 3457), (4801, 3458), (4813, 7247), (4817, 3667), (4831, 28357)]
    through637 (by decide +kernel)

private theorem through661 : Prefix 661 4951 :=
  extend [(4861, 14288), (4871, 6962), (4877, 3477), (4889, 3523), (4903, 3628), (4909, 3704), (4919, 14449), (4931, 7246), (4933, 7159), (4937, 3575), (4943, 3631), (4951, 7435)]
    through649 (by decide +kernel)

private theorem through673 : Prefix 673 5023 :=
  extend [(4957, 3658), (4967, 3651), (4969, 3756), (4973, 3539), (4987, 14930), (4993, 3604), (4999, 7419), (5003, 14627), (5009, 3743), (5011, 3706), (5021, 7324), (5023, 3690)]
    through661 (by decide +kernel)

private theorem through685 : Prefix 685 5147 :=
  extend [(5039, 3627), (5051, 7454), (5059, 18611), (5077, 7585), (5081, 7338), (5087, 3625), (5099, 3767), (5101, 18669), (5107, 18739), (5113, 3684), (5119, 29887), (5147, 3717)]
    through673 (by decide +kernel)

private theorem through697 : Prefix 697 5261 :=
  extend [(5153, 7608), (5167, 3822), (5171, 3803), (5179, 3836), (5189, 15349), (5197, 3830), (5209, 3892), (5227, 3928), (5231, 7562), (5233, 3806), (5237, 7726), (5261, 7866)]
    through685 (by decide +kernel)

private theorem through709 : Prefix 709 5387 :=
  extend [(5273, 3795), (5279, 3899), (5281, 7829), (5297, 7854), (5303, 3847), (5309, 3765), (5323, 4010), (5333, 7836), (5347, 3948), (5351, 7776), (5381, 3939), (5387, 27903)]
    through697 (by decide +kernel)

private theorem through721 : Prefix 721 5471 :=
  extend [(5393, 7814), (5399, 15923), (5407, 3994), (5413, 4052), (5417, 3873), (5419, 4002), (5431, 7965), (5437, 3954), (5441, 8172), (5443, 8171), (5449, 15934), (5471, 8062)]
    through709 (by decide +kernel)

private theorem through733 : Prefix 733 5563 :=
  extend [(5477, 8178), (5479, 8075), (5483, 16305), (5501, 8078), (5503, 8175), (5507, 3933), (5519, 4045), (5521, 3944), (5527, 4146), (5531, 4061), (5557, 8337), (5563, 4008)]
    through721 (by decide +kernel)

private theorem through745 : Prefix 745 5659 :=
  extend [(5569, 4084), (5573, 4069), (5581, 4098), (5591, 4183), (5623, 4096), (5639, 8316), (5641, 4138), (5647, 4214), (5651, 4131), (5653, 8197), (5657, 4277), (5659, 4228)]
    through733 (by decide +kernel)

private theorem through757 : Prefix 757 5779 :=
  extend [(5669, 4197), (5683, 4166), (5689, 4254), (5693, 4163), (5701, 4274), (5711, 8370), (5717, 4165), (5737, 4142), (5741, 8506), (5743, 4308), (5749, 17010), (5779, 4278)]
    through745 (by decide +kernel)

private theorem through769 : Prefix 769 5857 :=
  extend [(5783, 4175), (5791, 8667), (5801, 4121), (5807, 17145), (5813, 17111), (5821, 4312), (5827, 4178), (5839, 4234), (5843, 21708), (5849, 8644), (5851, 4284), (5857, 4294)]
    through757 (by decide +kernel)

private theorem through781 : Prefix 781 5981 :=
  extend [(5861, 4315), (5867, 4233), (5869, 4176), (5879, 17001), (5881, 4346), (5897, 4381), (5903, 4407), (5923, 4416), (5927, 4397), (5939, 4437), (5953, 4430), (5981, 4301)]
    through769 (by decide +kernel)

private theorem through793 : Prefix 793 6089 :=
  extend [(5987, 4519), (6007, 4484), (6011, 4413), (6029, 4473), (6037, 4498), (6043, 4520), (6047, 4383), (6053, 4325), (6067, 4512), (6073, 8981), (6079, 8793), (6089, 8988)]
    through781 (by decide +kernel)

private theorem through799 : Prefix 799 6133 :=
  extend [(6091, 22239), (6101, 4479), (6113, 8858), (6121, 8983), (6131, 4651), (6133, 4496)]
    through793 (by decide +kernel)

end DecimalCertificate

theorem OMA.solution : OMA.R_oeis_a252666_R1.H1 := by
  intro n hn hupper
  exact DecimalCertificate.through799.2 (n-1) (by omega) (by omega)

