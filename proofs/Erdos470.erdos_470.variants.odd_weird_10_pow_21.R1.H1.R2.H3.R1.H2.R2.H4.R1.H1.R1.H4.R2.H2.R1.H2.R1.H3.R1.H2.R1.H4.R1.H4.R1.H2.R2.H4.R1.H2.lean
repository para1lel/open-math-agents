import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H4_R1

-- Credit: @para1lel

/-!
The divisors of 26325 have subset sums covering [12,10000].
For each new prime power, write a target sum in base p. Choose the units
from the original divisors and multiply the inductive representation of
the quotient by p. The units cannot overlap this scaled set. The bound
on n ensures that each new radix is small enough for the preceding interval.

The excess is at most 10000 times the product of the four large prime
powers by the geometric sum bound. Excesses 4, 6, 8 and 10 each have a
proper divisor pair. For t ∈ {479,487,491} the deficiency of 26325·t·p
forces p ≥ 1812. The size bound and reduction modulo 3 show that
excess 2 requires t = 487, all four large exponents equal to one,
and p ≡ 1 mod 6. Then p ≥ 1869 and the excess equation determines
q·r modulo 51253664·(p+1), which exceeds q·r itself. Each possible
residue either violates size or gives a quadratic without integer roots.
-/

namespace ThreeLeadingPrimes

open Finset ArithmeticFunction

private def Covers (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 12 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 48) : List ℕ :=
  [[3,9], [13], [1,13], [15], [1,15], [1,3,13],
    [3,15], [1,3,15], [5,15], [1,5,15], [9,13], [1,9,13],
    [9,15], [25], [1,25], [3,9,15], [3,25], [1,3,25],
    [5,25], [1,5,25], [1,3,13,15], [3,5,25], [9,25], [1,9,25],
    [3,5,13,15], [3,9,25], [13,25], [1,13,25], [15,25], [1,15,25],
    [1,3,13,25], [3,15,25], [1,3,15,25], [5,15,25], [1,5,15,25], [9,13,25],
    [1,9,13,25], [9,15,25], [1,9,15,25], [1,3,9,13,25], [3,9,15,25], [13,15,25],
    [1,13,15,25], [1,5,9,15,25], [3,13,15,25], [1,3,13,15,25], [5,13,15,25], [1,5,13,15,25]][i.val]!

private lemma seed_cover : Covers 26325 25 59 := by
  have check : ∀ i : Fin 48, (seed i).Nodup ∧
      (∀ d ∈ seed i, d ∣ 26325 ∧ d ≤ 25) ∧ (seed i).sum = i.val + 12 := by
    decide +kernel
  intro t hlo hhi
  let i : Fin 48 := ⟨t - 12, by omega⟩
  obtain ⟨hn, hd, hs⟩ := check i
  refine ⟨(seed i).toFinset, fun d h => hd d (List.mem_toFinset.mp h), ?_⟩
  change (seed i).toFinset.sum id = t
  rw [List.sum_toFinset id hn, List.map_id, hs]
  exact Nat.sub_add_cancel hlo

private lemma extend {m cap hi : ℕ} (h : Covers m cap hi) (a : ℕ)
    (ha : a ∣ m ∧ cap < a ∧ a + 11 ≤ hi) : Covers m a (hi + a) := by
  intro t hlo hhi
  by_cases ht : t ≤ hi
  · obtain ⟨s, hd, hs⟩ := h t hlo ht
    exact ⟨s, fun d hds => ⟨(hd d hds).1, (hd d hds).2.trans ha.2.1.le⟩, hs⟩
  obtain ⟨s, hd, hs⟩ := h (t - a) (by omega) (by omega)
  have hnot : a ∉ s := fun hm => ha.2.1.not_ge (hd a hm).2
  refine ⟨insert a s, ?_, ?_⟩
  · intro d hds
    rcases mem_insert.mp hds with rfl | hm
    · exact ⟨ha.1, le_rfl⟩
    · exact ⟨(hd d hm).1, (hd d hm).2.trans ha.2.1.le⟩
  · rw [sum_insert hnot, hs]
    omega

private lemma base_cover : Covers 26325 5265 10000 := by
  have h := extend seed_cover 45 (by decide)
  have h := extend h 81 (by decide)
  have h := extend h 135 (by decide)
  have h := extend h 225 (by decide)
  have h := extend h 405 (by decide)
  have h := extend h 675 (by decide)
  have h := extend h 1053 (by decide)
  have h := extend h 2025 (by decide)
  have h := extend h 2925 (by decide)
  have h := extend h 5265 (by decide)
  exact fun t hl hu => h t hl (le_trans hu (by decide))

private lemma scale {m cap hi p : ℕ} (h : Covers m cap hi) (hp : 0 < p)
    (hpm : ¬ p ∣ m) (hb : 12 * p + 12 ≤ hi) (e : ℕ) :
    Covers (m * p ^ e) (cap * p ^ e) (hi * p ^ e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    intro t hlo hhi
    have lift {d : ℕ} (hd : d ∣ m ∧ d ≤ cap) : d ∣ m * p ^ e * p ∧ d ≤ cap * p ^ e * p :=
      ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd.1 _) _,
        (hd.2.trans (Nat.le_mul_of_pos_right _ (pow_pos hp e))).trans
          (Nat.le_mul_of_pos_right _ hp)⟩
    by_cases hsmall : t ≤ hi
    · obtain ⟨s, hd, hs⟩ := h t hlo hsmall
      exact ⟨s, fun d hds => lift (hd d hds), hs⟩
    have hlo' : 12 ≤ (t - 12) / p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
    have hhi' : (t - 12) / p ≤ hi * p ^ e :=
      Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self _ _).trans (by omega)) hp
    have hr := Nat.mod_lt (t - 12) hp
    obtain ⟨s, hd, hs⟩ := h ((t - 12) % p + 12) (by omega) (by omega)
    obtain ⟨u, hu, hv⟩ := ih ((t - 12) / p) hlo' hhi'
    have hdisj : Disjoint s (u.image (· * p)) := by
      refine disjoint_left.mpr fun d hds hdu => ?_
      obtain ⟨a, _, rfl⟩ := mem_image.mp hdu
      exact hpm (dvd_trans (dvd_mul_left _ _) (hd _ hds).1)
    refine ⟨s ∪ u.image (· * p), ?_, ?_⟩
    · intro d hds
      rcases mem_union.mp hds with hm | hm
      · exact lift (hd d hm)
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hm
      exact ⟨Nat.mul_dvd_mul_right (hu a ha).1 p, Nat.mul_le_mul_right p (hu a ha).2⟩
    · rw [sum_union hdisj, sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right hp hab),
        ← sum_mul, hv, hs, mul_comm]
      have := Nat.mod_add_div (t - 12) p
      omega

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

private lemma sigma_mul {a b x y : ℕ} (h : a.Coprime b) (ha : sigma 1 a = x)
    (hb : sigma 1 b = y) : sigma 1 (a * b) = x * y := by
  rw [isMultiplicative_sigma.map_mul_of_coprime h, ha, hb]

private lemma sigma_base : sigma 1 26325 = 52514 := by
  have h₁ : sigma 1 (3 ^ 4) = 121 :=
    (sigma_one_apply_prime_pow (i := 4) (by decide : Nat.Prime 3)).trans (by decide)
  have h₂ : sigma 1 (5 ^ 2) = 31 :=
    (sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 5)).trans (by decide)
  have h₃ := sigma_mul (by decide : Nat.Coprime 81 25) h₁ h₂
  have h₄ := sigma_mul (by decide : Nat.Coprime 2025 13) h₃ (sigma_prime (by decide))
  exact h₄

private lemma coprime_base {p : ℕ} (hp : p.Prime) (pl : 479 ≤ p) :
    p.Coprime 26325 := by
  apply hp.coprime_iff_not_dvd.mpr
  change ¬p ∣ 81 * 25 * 13
  simp only [hp.dvd_mul]
  intro h
  rcases h with (h | h) | h <;> exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h

private lemma represented_excess {n t : ℕ} (hn : n.Weird) (h : sigma 1 n = 2 * n + t)
    {s : Finset ℕ} (hd : s ⊆ n.properDivisors) (hs : ∑ d ∈ s, d = t) : False := by
  apply hn.2
  refine ⟨hn.1.pos, n.properDivisors \ s, sdiff_subset, ?_⟩
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  have := sum_sdiff (f := fun d => d) hd
  omega

private lemma upper_one {p : ℕ} (hp : p.Prime) (pl : 479 ≤ p) (e : ℕ) :
    100 * sigma 1 (p ^ e) ≤ 101 * p ^ e := by
  have bound : sigma 1 (p ^ e) * (p - 1) ≤ p ^ e * p := by
    rw [sigma_one_apply_prime_pow hp, geom_sum_mul_of_one_le hp.one_le, pow_succ]
    exact Nat.sub_le _ _
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < p - 1)
  have coeff : 100 * p ≤ 101 * (p - 1) := by omega
  calc
    _ = 100 * (sigma 1 (p ^ e) * (p - 1)) := by ring
    _ ≤ 100 * (p ^ e * p) := Nat.mul_le_mul_left _ bound
    _ = 100 * p * p ^ e := by ring
    _ ≤ 101 * (p - 1) * p ^ e := Nat.mul_le_mul_right _ coeff
    _ = _ := by ring

private lemma upper {a b c d A B C D : ℕ}
    (ha : 100 * A ≤ 101 * a) (hb : 100 * B ≤ 101 * b)
    (hc : 100 * C ≤ 101 * c) (hd : 100 * D ≤ 101 * d) :
    52514 * A * B * C * D ≤ 2 * (26325 * a * b * c * d) + 10000 * a * b * c * d := by
  have aux := Nat.mul_le_mul (Nat.mul_le_mul ha hb) (Nat.mul_le_mul hc hd)
  linarith only [aux, Nat.zero_le (a * b * c * d)]

-- For each p = 1873 + 6i, z witnesses the unique possible qr modulo b.
-- For surviving products, w separates the discriminant from adjacent squares.
private abbrev certificate (p z w : ℕ) : Prop :=
  let a := 12820275 * p
  let b := 51253664 * (p + 1)
  let s := 4 * ((a * z + 1) / b) - z - 1
  b.gcd a ≠ 1 ∨ (z < b ∧ (a * z + 1) % b = 0 ∧
    (10^21 ≤ a * z ∨ s*s < 4*z ∨
      (w*w+4*z < s*s ∧ s*s < (w+1)*(w+1)+4*z)))

private def run (p : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (z, w)::xs => decide (certificate p z w) && run (p + 6) xs

private lemma run_sound (p : ℕ) (xs : List (ℕ × ℕ)) (h : run p xs = true)
    (i : ℕ) (hi : i < xs.length) : ∃ z w, certificate (p + 6*i) z w := by
  induction xs generalizing p i with
  | nil => simp at hi
  | cons pair xs ih =>
    obtain ⟨z, w⟩ := pair
    simp only [run, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => exact ⟨z, w, by simpa using h.1⟩
    | succ i =>
      rw [show p + 6 * (i + 1) = p + 6 + 6*i by omega]
      exact ih (p+6) h.2 i (by simpa using hi)

private def residues : List (ℕ × ℕ) :=
  [(34176234997,0), (0,0), (2323764041,0), (0,0), (0,0), (0,0),
   (0,0), (29641561343,179369), (4508216389,0), (57515895315,0), (6603186521,0), (0,0),
   (6385048781,0), (38615552475,784780), (24266765217,500647), (24636408207,554410), (0,0), (0,0),
   (0,0), (46844638231,0), (50619102621,0), (0,0), (37296129841,1306412), (47117155999,0),
   (56033012645,0), (0,0), (0,0), (0,0), (72464872685,0), (100535979003,0),
   (0,0), (0,0), (0,0), (96276383811,0), (0,0), (19399599543,1033890),
   (0,0), (87548672523,0), (0,0), (0,0), (65388300613,0), (0,0),
   (63452592345,0), (0,0), (31866133709,2115345), (9102991899,594889), (0,0), (57186794447,0),
   (77908772693,0), (0,0), (52842057385,0), (0,0), (35477693917,2727061), (0,0),
   (76870209457,0), (108612238815,0), (0,0), (25164578675,2084615), (59761150649,0), (55379527911,0),
   (0,0), (0,0), (75222641217,0), (15060495599,1348513), (0,0), (0,0),
   (0,0), (0,0), (66407740349,0), (0,0), (92926425937,0), (0,0),
   (96567752453,0), (110436521875,0), (0,0), (76813931655,0), (0,0), (18708642395,1982798),
   (47833112801,0), (66229060111,0), (107490000213,0), (0,0), (0,0), (86659787287,0),
   (28891348957,3292048), (94918324331,0), (0,0), (106158708895,0), (0,0), (86238922419,0),
   (1771194617,196758), (0,0), (40787836269,0), (0,0), (6262181185,766006), (0,0),
   (0,0), (111818648259,0), (101069748425,0), (2638661303,326988), (124517907581,0), (0,0),
   (0,0), (25206577983,3357642), (0,0), (110801351635,0), (0,0), (95859290951,0),
   (0,0), (0,0), (11907828001,1658201), (0,0), (28547043541,4048596), (25205371875,3596402),
   (33572674601,0), (0,0), (0,0), (26065186475,3815120), (79569299057,0), (53128178399,0),
   (86372584933,0), (0,0), (36886564793,0), (0,0), (81398986605,0), (0,0),
   (0,0), (0,0), (29073287989,4539928), (68121155075,0), (0,0), (0,0),
   (5773933245,911264), (97540367563,0), (0,0), (108121563519,0), (0,0), (0,0),
   (108089993689,0), (39815540103,0), (134796325197,0), (0,0), (78795653857,0), (82362424719,0),
   (0,0), (63133360163,0), (0,0), (0,0), (0,0), (123506457323,0),
   (80815237105,0), (0,0), (31462076645,0), (121023785011,0), (20324653561,3600598), (75700565799,0),
   (0,0), (44912467195,0), (0,0), (0,0), (0,0), (0,0),
   (50929623113,0), (131113075895,0), (44238227965,0), (0,0), (0,0), (40120887999,0),
   (84232649349,0), (116073572179,0), (0,0), (0,0), (0,0), (0,0),
   (142909993313,0), (33743937103,0), (0,0), (60160504163,0), (142070818345,0), (0,0),
   (133860217693,0), (0,0), (111637447665,0), (113189879647,0), (120219180197,0), (148150117235,0),
   (0,0), (46768379111,0), (96614011693,0), (0,0), (8977149249,1815511), (0,0),
   (0,0), (0,0), (62945896649,0), (49096244599,0), (0,0), (11078224715,2293499),
   (155493520977,0), (0,0), (0,0), (0,0), (61070660633,0), (0,0),
   (27523781325,0), (43853498203,0), (0,0), (0,0), (107851652565,0), (33916568227,0),
   (60930203049,0), (0,0), (0,0), (16239865195,3528980), (0,0), (664548639,136148),
   (0,0), (88616746675,0), (147910486393,0), (113777522471,0), (0,0), (0,0),
   (43682723265,0), (38535717167,0), (7596966645,1695669), (0,0), (0,0), (135195014711,0),
   (0,0), (132445198731,0), (42037758353,0), (0,0), (127716957765,0), (43127460051,0),
   (134937291161,0), (0,0), (0,0), (99402601371,0), (0,0), (121166250959,0),
   (30945657621,0), (0,0), (0,0), (103864066263,0), (108644360093,0), (135208408491,0),
   (0,0), (0,0), (32259691493,0), (0,0), (78934974201,0), (0,0),
   (60046325677,0), (93017571771,0), (121079909633,0), (14569943151,3508436), (0,0), (140858021891,0),
   (0,0), (78702522103,0), (15021982589,3656205), (0,0), (152034629713,0), (0,0),
   (0,0), (94149784851,0), (0,0), (147371954567,0), (153750730445,0), (0,0),
   (0,0), (0,0), (152718854613,0), (25905932579,0), (87874823209,0), (56991442071,0),
   (0,0), (0,0), (176450212721,0), (91388665119,0), (0,0), (0,0),
   (0,0), (165824061607,0), (0,0), (158955007483,0), (0,0), (16628756783,4266844),
   (61771227061,0), (125816293187,0), (0,0), (0,0), (47291551677,0), (123924881419,0),
   (9465158929,2455845), (90426250815,0), (0,0), (152717171027,0), (0,0), (177703302727,0),
   (159708078477,0), (0,0), (0,0), (0,0), (161182681493,0), (0,0),
   (0,0), (170293272663,0), (0,0), (178766001195,0), (26110166065,0), (0,0),
   (0,0), (0,0), (116831766201,0), (2104016231,559521), (0,0), (186163124795,0),
   (24546330817,0), (0,0), (125496820021,0), (0,0), (26294046473,0), (102110896375,0),
   (0,0), (57917244491,0), (0,0), (7118887551,1946623), (55451194501,0), (0,0),
   (129115562777,0), (0,0), (109293008973,0), (0,0), (42844745761,0), (0,0),
   (0,0), (0,0), (51490435497,0), (27695017239,0), (0,0), (0,0),
   (0,0), (318748831,82086), (0,0), (92133511859,0), (0,0), (0,0),
   (86933551725,0), (188501067387,0), (137610102849,0), (0,0), (114472429173,0), (17023909827,4839049),
   (0,0), (0,0), (0,0), (0,0), (167693232593,0), (57426441279,0),
   (70503094789,0), (0,0), (61227323737,0), (90807158599,0), (107356870413,0), (202794097819,0),
   (0,0), (165043376975,0), (0,0), (0,0), (36995115881,0), (0,0),
   (184789661341,0), (107738506411,0), (180623303281,0), (0,0), (0,0), (121905173491,0),
   (183310766137,0), (0,0), (147702952877,0), (0,0), (0,0), (17625399791,5201122),
   (94102427317,0), (152831185411,0), (0,0), (17429215479,5167094), (14222056829,4219902), (0,0),
   (0,0), (0,0), (148027533509,0), (194749714451,0), (0,0), (129424103047,0),
   (0,0), (23551426779,0), (188548205345,0), (25496422415,0), (158676990421,0), (0,0),
   (17355233001,5232144), (0,0), (194422061917,0), (166822791915,0), (0,0), (0,0),
   (79120866661,0), (7832003635,2375290), (0,0), (0,0), (0,0), (207449046779,0),
   (61720811073,0), (80179233327,0), (0,0), (0,0), (2752501513,838393), (142306283703,0),
   (0,0), (0,0), (216128882897,0), (0,0), (0,0), (61403663187,0),
   (0,0), (189432884167,0), (60401503181,0), (227763526939,0), (0,0), (0,0),
   (59880155733,0), (0,0), (0,0), (41200069335,0), (0,0), (0,0),
   (0,0), (184000620383,0), (140949087205,0), (0,0), (151542337721,0), (113061115367,0),
   (58413034541,0), (0,0), (0,0), (98863457647,0), (13586626741,4286751), (93316739,22308),
   (189568317705,0), (0,0), (0,0), (182349205835,0), (198291752529,0), (169021278463,0),
   (0,0), (153275032467,0), (104385102809,0), (0,0), (26741038477,0), (0,0),
   (231030144865,0), (109468779663,0), (177701516437,0), (113590815395,0), (0,0), (0,0),
   (0,0), (97980504939,0), (210102836081,0), (0,0), (0,0), (0,0),
   (77471712121,0), (171020238119,0), (0,0), (163369219963,0), (0,0), (129314225839,0),
   (0,0), (0,0), (76533101193,0), (114925808951,0), (138647062909,0), (0,0),
   (0,0), (0,0), (204840099589,0), (0,0), (223777192921,0), (0,0),
   (172691100621,0), (72898508187,0), (0,0), (193349384143,0), (0,0), (110756930531,0),
   (0,0), (0,0), (0,0), (0,0), (85491773233,0), (55012871007,0),
   (246916803429,0), (250583721715,0), (0,0), (65713381735,0), (0,0), (819258299,266124),
   (42206203329,0), (0,0), (210785777781,0), (15582139395,5186767), (4914944777,1633105), (0,0),
   (0,0), (227909570507,0), (106383601809,0), (40433961727,0), (107592096581,0), (0,0),
   (0,0), (11964729223,4010241), (0,0), (94754270683,0), (0,0), (134743521679,0),
   (242428174101,0), (0,0), (0,0), (0,0), (32945258845,0), (0,0),
   (134957924273,0), (114369612575,0), (0,0), (0,0), (201951383609,0), (77181806375,0),
   (248020871341,0), (0,0), (103275113537,0), (0,0), (0,0), (233871326531,0),
   (0,0), (131817295671,0), (60346875005,0), (190635965451,0), (0,0), (0,0),
   (0,0), (15299076179,0), (46891560665,0), (0,0), (0,0), (0,0),
   (256956254561,0), (92696071247,0), (122987530773,0), (0,0), (215370271337,0), (0,0),
   (0,0), (257616234539,0), (0,0), (183113290719,0), (104829796069,0), (56827517555,0),
   (138190385145,0), (0,0), (224037958829,0), (270184563771,0), (55532916609,0), (174066369391,0),
   (0,0), (0,0), (0,0), (149961827959,0), (58937970493,0), (0,0),
   (249405039441,0), (74170904063,0), (159639550533,0), (0,0), (0,0), (75296459143,0),
   (0,0), (0,0), (11992837217,4197695), (0,0), (0,0), (85904982435,0),
   (72402988969,0), (180352736279,0), (0,0), (26186282091,0), (205959381489,0), (0,0),
   (228267759397,0), (0,0), (0,0), (4945321127,1740606), (104489457069,0), (261076711547,0),
   (0,0), (162115507119,0), (19762330997,0), (271421034691,0), (0,0), (0,0),
   (27288606717,0), (0,0), (75940526353,0), (0,0), (0,0), (207819799507,0),
   (3718724377,1318440), (9160260551,3257701), (0,0), (0,0), (157595946273,0)]

set_option maxRecDepth 4096 in
private lemma residues_ok : run 1873 residues = true := by decide +kernel

private lemma bound_p {p q r : ℕ} (pq : p < q) (qr : q < r)
    (h : 25626832 * (p+1) * (q+1) * (r+1) = 2 * (12820275 * p * q * r) + 2) :
    p < 5609 := by
  by_contra! hl
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (by omega : 5609 * (p+1) ≤ 5610 * p)
    (by omega : 5609 * (q+1) ≤ 5610 * q)) (by omega : 5609 * (r+1) ≤ 5610 * r)
  linarith only [hm, h, Nat.zero_le (p*q*r)]

private lemma singular {a b z t : ℕ} (hz : z < b) (ht : t < b)
    (hdz : (a * z + 1) % b = 0) (hdt : b ∣ a * t + 1) (hc : b.gcd a = 1) : z = t := by
  have h₁ : a*z+1 ≡ 0 [MOD b] := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero hdz)
  have h₂ := Nat.modEq_zero_iff_dvd.mpr hdt
  have h₃ : a*z ≡ a*t [MOD b] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) (h₁.trans h₂.symm)
  exact (Nat.ModEq.cancel_left_of_coprime hc h₃).eq_of_lt_of_lt hz ht

private lemma no_square {q r w : ℕ} (qr : q < r)
    (h : (q+r)*(q+r) < 4*(q*r) ∨ (w*w + 4*(q*r) < (q+r)*(q+r) ∧
      (q+r)*(q+r) < (w+1)*(w+1) + 4*(q*r))) : False := by
  have eq : (q+r)*(q+r) = (r-q)*(r-q) + 4*(q*r) := by
    have := Nat.sub_add_cancel qr.le
    nlinarith [congrArg (fun a => a*a) this, congrArg (fun a => q*a) this]
  rw [eq] at h
  rcases h with h | ⟨hl, hu⟩
  · omega
  by_cases le : r-q ≤ w
  · have := Nat.mul_le_mul le le
    omega
  · have lt : w+1 ≤ r-q := by omega
    have := Nat.mul_le_mul lt lt
    omega

private lemma obstruction {p q r : ℕ} (pl : 1869 ≤ p) (pq : p < q) (qr : q < r)
    (hpm : p % 6 = 1) (hn : 12820275*p*q*r < 10^21) (hq : Odd q) (hr : Odd r)
    (h : 25626832 * (p+1) * (q+1) * (r+1) = 2 * (12820275 * p * q * r) + 2) : False := by
  have pu := bound_p pq qr h
  obtain ⟨i, hi, hpi⟩ : ∃ i : ℕ, i < 623 ∧ p = 1873 + 6*i :=
    ⟨p / 6 - 312, by omega, by omega⟩
  have len : residues.length = 623 := by decide +kernel
  obtain ⟨z,w,hw⟩ := run_sound 1873 residues residues_ok i (by omega)
  rw [← hpi] at hw
  let a := 12820275*p
  let b := 51253664*(p+1)
  have bp : 0 < b := by unfold b; positivity
  have nz : a*(q*r) < 10^21 := by simpa only [a, mul_assoc] using hn
  have bb : q*r < b := by
    by_contra! hh
    have h₁ : 12820275*1869 ≤ a := Nat.mul_le_mul_left _ pl
    have h₂ : 51253664*1870 ≤ b := Nat.mul_le_mul_left _ (by omega)
    exact (by decide : ¬12820275*1869*(51253664*1870) < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul h₁ (h₂.trans hh)) nz)
  obtain ⟨u, hu⟩ := hq
  obtain ⟨v, hv⟩ := hr
  have hq₁ : q + 1 = 2 * (u + 1) := by omega
  have hr₁ : r + 1 = 2 * (v + 1) := by omega
  have hdiv : a * (q*r) + 1 = b * ((u+1)*(v+1)) := by
    rw [hq₁, hr₁] at h
    unfold a b
    linarith only [h]
  have hd : b ∣ a*(q*r)+1 := ⟨_, hdiv⟩
  have hc : b.gcd a = 1 := by
    apply Nat.eq_one_of_dvd_one
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right b a) (q*r))).mpr
      ((Nat.gcd_dvd_left b a).trans hd)
  rcases hw with ng | ⟨hz, hdz, rest⟩
  · exact ng hc
  have hzt := singular hz bb hdz hd hc
  subst z
  have he : 4 * ((a*(q*r)+1) / b) - q*r - 1 = q+r := by
    rw [hdiv, Nat.mul_div_cancel_left _ bp]
    have hs : 4*((u+1)*(v+1)) = (q+1)*(r+1) := by rw [hq₁, hr₁]; ring
    rw [hs, show (q+1)*(r+1) = q*r+(q+r)+1 by ring]
    omega
  rcases rest with bad | rest
  · exact nz.not_ge bad
  · apply no_square (w := w) qr
    rw [← he]
    exact rest

private lemma cutoff {p t n : ℕ} (hp : p.Prime) (ht : t.Prime)
    (tc : t = 479 ∨ t = 487 ∨ t = 491) (pl : t < p)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hdiv : 26325 * t * p ∣ n) (hlt : 26325 * t * p < n) :
    1812 ≤ p ∧ (t = 487 → 1869 ≤ p) := by
  have h₁ := sigma_mul (coprime_base ht (by omega)).symm sigma_base (sigma_prime ht)
  have cp := (coprime_base hp (by omega)).mul_right ((Nat.coprime_primes hp ht).mpr pl.ne')
  have h₂ := sigma_mul cp.symm h₁ (sigma_prime hp)
  have h₃ := hd _ (Nat.mem_properDivisors.mpr ⟨hdiv, hlt⟩)
  unfold Nat.Deficient at h₃
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h₂
  rcases tc with rfl | rfl | rfl <;> omega

private lemma exponent_bounds {e t p q r i j k : ℕ}
    (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (tl : 479 ≤ t) (pl : 1812 ≤ p) (pq : p < q) (qr : q < r)
    (hn : 26325 * t ^ e * p ^ i * q ^ j * r ^ k < 10 ^ 21) :
    e = 1 ∧ i + j + k ≤ 4 ∨ e = 2 ∧ i = 1 ∧ j = 1 ∧ k = 1 := by
  have hb : 26325 * 479 ^ e * 1812 ^ (i + j + k) < 10 ^ 21 := by
    rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left tl e))
      (Nat.pow_le_pow_left pl i)) (Nat.pow_le_pow_left (by omega : 1812 ≤ q) j))
      (Nat.pow_le_pow_left (by omega : 1812 ≤ r) k)) hn
  have eu : e ≤ 2 := by
    by_contra! h
    exact (by decide : ¬26325 * 479 ^ 3 * 1812 ^ 3 < 10 ^ 21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h))
        (Nat.pow_le_pow_right (by decide) (by omega))) hb)
  by_cases ee : e = 1
  · refine .inl ⟨ee, ?_⟩
    by_contra! h
    exact (by decide : ¬26325 * 479 ^ 1 * 1812 ^ 5 < 10 ^ 21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he))
        (Nat.pow_le_pow_right (by decide) h)) hb)
  have tu : i + j + k ≤ 3 := by
    by_contra! h
    exact (by decide : ¬26325 * 479 ^ 2 * 1812 ^ 4 < 10 ^ 21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
        (Nat.pow_le_pow_right (by decide) h)) hb)
  omega

private lemma residue_prime {p : ℕ} (hp : p.Prime) (h : 3 < p) :
    (p + 1) % 3 = 0 ∨ (p + 1) % 3 = 2 := by
  have : ¬3 ∣ p := by rw [Nat.dvd_prime hp]; omega
  omega

private lemma square_mod {p : ℕ} (hp : p.Prime) :
    sigma 1 (p ^ 2) % 3 = 0 ∨ sigma 1 (p ^ 2) % 3 = 1 := by
  have hs : sigma 1 (p ^ 2) = 1 + p + p*p := by
    rw [sigma_one_apply_prime_pow hp]
    simp [sum_range_succ, pow_two]
  rw [hs, Nat.add_mod, Nat.mul_mod, Nat.add_mod 1 p]
  have : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases this with h | h | h <;> rw [h] <;> decide

private lemma repeated_mod {x y z : ℕ} (hx : x % 3 = 0 ∨ x % 3 = 1)
    (hy : y % 3 = 0 ∨ y % 3 = 2) (hz : z % 3 = 0 ∨ z % 3 = 2) :
    25626832 * x * y * z % 3 ≠ 2 := by
  rw [Nat.mul_mod, Nat.mul_mod _ y, Nat.mul_mod _ x]
  rcases hx with h₁ | h₁ <;> rcases hy with h₂ | h₂ <;> rcases hz with h₃ | h₃ <;>
    rw [h₁, h₂, h₃] <;> decide

private lemma leading_square {a x y z : ℕ} (ha : a % 3 = 0 ∨ a % 3 = 1)
    (hx : x % 3 = 0 ∨ x % 3 = 2) (hy : y % 3 = 0 ∨ y % 3 = 2)
    (hz : z % 3 = 0 ∨ z % 3 = 2) : 52514 * a * x * y * z % 3 ≠ 2 := by
  rw [Nat.mul_mod, Nat.mul_mod _ y, Nat.mul_mod _ x, Nat.mul_mod _ a]
  rcases ha with h₀ | h₀ <;> rcases hx with h₁ | h₁ <;> rcases hy with h₂ | h₂ <;>
    rcases hz with h₃ | h₃ <;> rw [h₀, h₁, h₂, h₃] <;> decide

private lemma no_two {e t p q r i j k : ℕ}
    (ht : t.Prime) (tc : t = 479 ∨ t = 487 ∨ t = 491)
    (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (op : Odd p) (oq : Odd q) (or' : Odd r)
    (pl : 1812 ≤ p) (pmid : t = 487 → 1869 ≤ p) (pq : p < q) (qr : q < r)
    (hn : 26325 * t ^ e * p ^ i * q ^ j * r ^ k < 10^21) :
    52514 * sigma 1 (t ^ e) * sigma 1 (p ^ i) * sigma 1 (q ^ j) * sigma 1 (r ^ k) ≠
      2 * (26325 * t ^ e * p ^ i * q ^ j * r ^ k) + 2 := by
  intro h
  have three : 3 ∣ 2 * (26325 * t ^ e * p ^ i * q ^ j * r ^ k) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (by decide) _) _) _) _) _
  have hm : 52514 * sigma 1 (t ^ e) * sigma 1 (p ^ i) * sigma 1 (q ^ j) * sigma 1 (r ^ k) % 3 = 2 := by
    rw [h]; omega
  have rsp := residue_prime hp (by omega)
  have rsq := residue_prime hq (by omega)
  have rsr := residue_prime hr (by omega)
  rcases exponent_bounds he hi hj hk (by omega) pl pq qr hn with
    ⟨rfl, iu⟩ | ⟨rfl, rfl, rfl, rfl⟩
  case inr =>
    simp only [pow_one, sigma_prime hp, sigma_prime hq, sigma_prime hr] at hm
    exact leading_square (square_mod ht) rsp rsq rsr hm
  rw [pow_one, sigma_prime ht] at hm h
  have mid : t = 487 := by
    by_contra bad
    have hd : 3 ∣ 52514 * (t+1) := by
      rcases (by omega : t = 479 ∨ t = 491) with rfl | rfl <;> decide
    have hmod : 3 ∣ 52514 * (t+1) * sigma 1 (p ^ i) * sigma 1 (q ^ j) * sigma 1 (r ^ k) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _
    omega
  subst t
  have cases : i = 1 ∧ j = 1 ∧ k = 1 ∨ i = 2 ∧ j = 1 ∧ k = 1 ∨
      i = 1 ∧ j = 2 ∧ k = 1 ∨ i = 1 ∧ j = 1 ∧ k = 2 := by omega
  rcases cases with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · simp only [pow_one, sigma_prime hp, sigma_prime hq, sigma_prime hr] at hm h hn
    change 25626832 * (p+1) * (q+1) * (r+1) % 3 = 2 at hm
    have pm : p % 6 = 1 := by
      obtain ⟨u,hu⟩ := op
      rcases rsp with rsp | rsp
      · have hd : 3 ∣ 25626832 * (p+1) * (q+1) * (r+1) :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
            (Nat.dvd_of_mod_eq_zero rsp) _) _) _
        omega
      · omega
    exact obstruction (pmid rfl) pq qr pm hn oq or' h
  · rw [pow_one, pow_one, sigma_prime hq, sigma_prime hr] at hm
    exact repeated_mod (square_mod hp) rsq rsr hm
  · rw [pow_one, pow_one, sigma_prime hp, sigma_prime hr, mul_right_comm _ (p+1)] at hm
    exact repeated_mod (square_mod hq) rsp rsr hm
  · rw [pow_one, pow_one, sigma_prime hp, sigma_prime hq,
      mul_right_comm _ (q+1), mul_right_comm _ (p+1)] at hm
    exact repeated_mod (square_mod hr) rsp rsq hm

private lemma contradict_weird {a b c d A B C D : ℕ}
    (ha : 100 * A ≤ 101 * a) (hb : 100 * B ≤ 101 * b)
    (hc : 100 * C ≤ 101 * c) (hd : 100 * D ≤ 101 * d)
    (hne : 52514 * A * B * C * D ≠ 2 * (26325 * a * b * c * d) + 2)
    (hpos : 0 < a * b * c * d)
    (hcover : Covers (26325 * a * b * c * d) (5265 * a * b * c * d) (10000 * a * b * c * d))
    (hsig : sigma 1 (26325 * a * b * c * d) = 52514 * A * B * C * D)
    (hw : (26325 * a * b * c * d).Weird) : False := by
  have hlu : 5265 * a * b * c * d < 26325 * a * b * c * d := by
    simpa only [mul_assoc] using Nat.mul_lt_mul_of_pos_right (by decide : 5265 < 26325) hpos
  have ha' : 26325 * a * b * c * d < ∑ x ∈ (26325 * a * b * c * d).properDivisors, x := hw.1
  obtain ⟨t, ht, he⟩ : ∃ t : ℕ, 0 < t ∧
      52514 * A * B * C * D = 2 * (26325 * a * b * c * d) + t := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsig
    exact ⟨52514 * A * B * C * D - 2 * (26325 * a * b * c * d), by omega, by omega⟩
  have tu : t ≤ 10000 * a * b * c * d := by
    have := upper ha hb hc hd
    omega
  by_cases hl : 12 ≤ t
  · obtain ⟨s, hdiv, hs⟩ := hcover t hl tu
    apply represented_excess hw (hsig.trans he) _ hs
    intro x hx
    exact Nat.mem_properDivisors.mpr ⟨(hdiv x hx).1, (hdiv x hx).2.trans_lt hlu⟩
  have even : 2 ∣ 52514 * A * B * C * D :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (by decide) _) _) _) _
  have rep : ∃ x y : ℕ, x < y ∧ x ∣ 26325 ∧ y ∣ 26325 ∧ y ≤ 9 ∧ x + y = t := by
    have : t = 4 ∨ t = 6 ∨ t = 8 ∨ t = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact ⟨1, 3, by decide⟩
    · exact ⟨1, 5, by decide⟩
    · exact ⟨3, 5, by decide⟩
    · exact ⟨1, 9, by decide⟩
  obtain ⟨x, y, xy, hx, hy, yl, hsum⟩ := rep
  have hlarge : 9 < 26325 * a * b * c * d := by
    have := Nat.le_mul_of_pos_right 26325 hpos
    simp only [← mul_assoc] at this
    omega
  have proper (z : ℕ) (h : z ∣ 26325) (hl : z ≤ 9) :
      z ∈ (26325 * a * b * c * d).properDivisors := by
    refine Nat.mem_properDivisors.mpr ⟨?_, hl.trans_lt hlarge⟩
    simpa only [mul_assoc] using dvd_mul_of_dvd_left h (a*b*c*d)
  apply represented_excess hw (hsig.trans he) (s := {x, y})
  · intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact proper _ hx (by omega)
    · exact proper _ hy yl
  · simpa only [sum_insert (show x ∉ ({y} : Finset ℕ) by simpa using xy.ne), sum_singleton]
      using hsum

private lemma size_bounds {a b c d p q r : ℕ}
    (ha : 479 ≤ a) (hb : p ≤ b) (hc : q ≤ c) (hd : r ≤ d)
    (pl : 1812 ≤ p) (pq : p < q) (qr : q < r)
    (hn : 26325 * a * b * c * d < 10 ^ 21) :
    q < 300000 ∧ r < 400000000 := by
  have lower {w x y z : ℕ} (hw : w ≤ a) (hx : x ≤ b) (hy : y ≤ c) (hz : z ≤ d) :
      26325 * w * x * y * z < 10 ^ 21 :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 26325 hw) hx) hy) hz) hn
  have mb : 1812 ≤ b := pl.trans hb
  have mc : 1812 ≤ c := (pl.trans pq.le).trans hc
  have md : 1812 ≤ d := ((pl.trans pq.le).trans qr.le).trans hd
  constructor
  · by_contra! h
    exact (by decide : ¬ 26325 * 479 * 1812 * 300000 * 300000 < 10 ^ 21)
      (lower ha mb (h.trans hc) ((h.trans qr.le).trans hd))
  · by_contra! h
    exact (by decide : ¬ 26325 * 479 * 1812 * 1812 * 400000000 < 10 ^ 21)
      (lower ha mb mc (h.trans hd))

private lemma radix_bounds {a b c p q r : ℕ}
    (ha : 479 ≤ a) (hb : 1812 ≤ b) (hc : 1812 ≤ c)
    (pq : p < q) (qh : q < 300000) (rh : r < 400000000) :
    12 * p + 12 ≤ 10000 * a ∧ 12 * q + 12 ≤ 10000 * a * b ∧
      12 * r + 12 ≤ 10000 * a * b * c := by
  have hb' := Nat.mul_le_mul (Nat.mul_le_mul_left 10000 ha) hb
  have hc' := Nat.mul_le_mul hb' hc
  omega

private lemma exclude {t e i j k p q r : ℕ}
    (hb : t.Prime) (tc : t = 479 ∨ t = 487 ∨ t = 491)
    (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (op : Odd p) (oq : Odd q) (or' : Odd r)
    (pl : t + 2 ≤ p) (pq : p < q) (qr : q < r)
    (hn : 26325 * t ^ e * p ^ i * q ^ j * r ^ k < 10 ^ 21)
    (hw : (26325 * t ^ e * p ^ i * q ^ j * r ^ k).Weird)
    (hd : ∀ d ∈ (26325 * t ^ e * p ^ i * q ^ j * r ^ k).properDivisors, d.Deficient) : False := by
  have tl : 479 ≤ t := by omega
  have ha := Nat.le_self_pow (by omega : e ≠ 0) t
  have pi' := Nat.le_self_pow hi.ne' p
  have qj := Nat.le_self_pow hj.ne' q
  have rk := Nat.le_self_pow hk.ne' r
  have cpp : 1812 ≤ p ∧ (t = 487 → 1869 ≤ p) := by
    apply cutoff hp hb tc (by omega) hd
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.mul_dvd_mul
        (Nat.mul_dvd_mul_left _ (dvd_pow_self t (by omega : e ≠ 0)))
          (dvd_pow_self p hi.ne')) _) _
    · have hp₀ : 0 < p := hp.pos
      have hq₀ : 0 < q := hq.pos
      have hr₀ : 0 < r := hr.pos
      have h₁ := Nat.mul_le_mul (Nat.mul_le_mul_left 26325 ha) pi'
      have h₂ : 1 < q ^ j * r ^ k := lt_of_lt_of_le (by omega : 1 < q ^ j)
        (Nat.le_mul_of_pos_right _ (by positivity))
      rw [mul_assoc _ (q ^ j) _]
      exact h₁.trans_lt (lt_mul_of_one_lt_right (by positivity) h₂)
  obtain ⟨pp, pmid⟩ := cpp
  obtain ⟨qh, rh⟩ := size_bounds (tl.trans ha) pi' qj rk pp pq qr hn
  obtain ⟨bp, bq, br⟩ := radix_bounds (tl.trans ha) (pp.trans pi') ((pp.trans pq.le).trans qj) pq qh rh
  have pb : t < p := by omega
  have qb := pb.trans pq
  have rb := qb.trans qr
  have cb := coprime_base hb tl
  have cp := (coprime_base hp (tl.trans pb.le)).mul_right (((Nat.coprime_primes hp hb).mpr pb.ne').pow_right e)
  have cq := ((coprime_base hq (tl.trans qb.le)).mul_right (((Nat.coprime_primes hq hb).mpr qb.ne').pow_right e)).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := (((coprime_base hr (tl.trans rb.le)).mul_right (((Nat.coprime_primes hr hb).mpr rb.ne').pow_right e)).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
      (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  have cov₁ := scale base_cover hb.pos (hb.coprime_iff_not_dvd.mp cb) (by omega) e
  have cov₂ := scale cov₁ hp.pos (hp.coprime_iff_not_dvd.mp cp) bp i
  have cov₃ := scale cov₂ hq.pos (hq.coprime_iff_not_dvd.mp cq) bq j
  have cov₄ := scale cov₃ hr.pos (hr.coprime_iff_not_dvd.mp cr) br k
  have sig₁ := sigma_mul (cb.pow_left e).symm sigma_base rfl
  have sig₂ := sigma_mul (cp.pow_left i).symm sig₁ rfl
  have sig₃ := sigma_mul (cq.pow_left j).symm sig₂ rfl
  have sig₄ := sigma_mul (cr.pow_left k).symm sig₃ rfl
  exact contradict_weird (upper_one hb tl e) (upper_one hp (tl.trans pb.le) i)
    (upper_one hq (tl.trans qb.le) j) (upper_one hr (tl.trans rb.le) k) (no_two hb tc he hi hj hk hp hq hr op oq or' pp pmid pq qr hn)
    (by have := hb.pos; have := hp.pos; have := hq.pos; have := hr.pos; positivity) cov₄ sig₄ hw

private lemma close_case {t : ℕ} (tc : t = 479 ∨ t = 487 ∨ t = 491) :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        ([(3,4,true),(5,2,true),(13,1,true),(t,1,false)] : List (ℕ × ℕ × Bool)) xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) (t + 2)) ∧ ys.length = 3 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys h _
  obtain ⟨slot, hy, hl⟩ := h
  obtain ⟨⟨p, i⟩, ⟨q, j⟩, ⟨r, k⟩, rfl⟩ := List.length_eq_three.mp hl
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨pl, _, hp, op, hi, pq, _, hq, oq, hj, qr, _, hr, or', hk, _⟩ := hy
  obtain ⟨⟨a, u⟩, xs, ha, s₁, rfl⟩ := List.forall₂_cons_left_iff.mp slot
  obtain ⟨⟨b, v⟩, xs, hb, s₂, rfl⟩ := List.forall₂_cons_left_iff.mp s₁
  obtain ⟨⟨c, w⟩, xs, hc, s₃, rfl⟩ := List.forall₂_cons_left_iff.mp s₂
  obtain ⟨⟨d, e⟩, xs, hd, s₄, rfl⟩ := List.forall₂_cons_left_iff.mp s₃
  have hx := List.forall₂_nil_left_iff.mp s₄
  obtain rfl := hx
  obtain rfl : 3 = a := ha.2.1
  obtain rfl : 5 = b := hb.2.1
  obtain rfl : 13 = c := hc.2.1
  have td : t = d := hd.2.1
  subst d
  obtain rfl : 4 = u := ha.2.2.2 rfl
  obtain rfl : 2 = v := hb.2.2.2 rfl
  obtain rfl : 1 = w := hc.2.2.2 rfl
  intro n hn hw hdef
  have hn' : n = 26325 * t ^ e * p ^ i * q ^ j * r ^ k := by
    simp only [n, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude hd.1 tc hd.2.2.1 hi hj hk hp hq hr op oq or' pl (by omega) (by omega) hn hw hdef

end ThreeLeadingPrimes

open ThreeLeadingPrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H4_R1.H2 := by
  exact ⟨close_case (t := 479) (.inl rfl), close_case (t := 487) (.inr (.inl rfl)),
    close_case (t := 491) (.inr (.inr rfl))⟩
