import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H4_R1_H3_R1

-- Credit: @para1lel

/-!
The divisors of 26325 have subset sums covering [12,10000].
For each new prime power, write a target sum in base p. Choose the units
from the original divisors and multiply the inductive representation of
the quotient by p. The units cannot overlap this scaled set. The bound
on n ensures that each new radix is small enough for the preceding interval.

The excess is at most 10000 times the product of the four large prime
powers by the geometric sum bound. Excesses 4, 6, 8 and 10 each have a
proper divisor pair. To exclude 2, deficiency of 26325·523·p forces
p ≥ 1479. Size and residues modulo 3 reduce to first powers of
523, p, q, r with p ≡ 1 mod 6. The excess equation then determines
q·r modulo 55034672·(p+1), greater than q·r itself. Each possible
residue either violates size or gives a quadratic without integer roots.
-/

namespace TripleResidues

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

private lemma coprime_base {p : ℕ} (hp : p.Prime) (pl : 523 ≤ p) :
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

private lemma upper_one {p : ℕ} (hp : p.Prime) (pl : 523 ≤ p) (e : ℕ) :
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

-- For each p = 1483 + 6i, z witnesses the unique possible qr modulo b.
-- For surviving products, w separates the discriminant from adjacent squares.
private abbrev certificate (p z w : ℕ) : Prop :=
  let a := 13767975 * p
  let b := 55034672 * (p + 1)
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
  [(40752862299,0), (0,0), (73084464575,0), (74384770429,0), (0,0), (37816825121,438413),
   (0,0), (60055172389,0), (50181882283,0), (38777533161,920160), (56503490831,0), (0,0),
   (20560567123,622572), (0,0), (37613409143,1385820), (0,0), (0,0), (0,0),
   (36726393311,1716205), (66715292957,0), (0,0), (0,0), (23806229959,1326676), (84372297061,0),
   (30592549131,1857357), (56485830953,0), (0,0), (0,0), (54511495411,0), (16582577201,1181149),
   (0,0), (0,0), (35377177051,2783071), (88964352153,0), (0,0), (81769530173,0),
   (0,0), (0,0), (71571097959,0), (67358049989,0), (80313092907,0), (0,0),
   (27651103055,2745587), (0,0), (44404666323,0), (40560367537,4277848), (0,0), (16167318389,1757054),
   (0,0), (16986452569,1912592), (77152408607,0), (0,0), (25794768675,3059902), (7265159873,863373),
   (5877504519,706333), (0,0), (0,0), (68327945225,0), (81916511855,0), (0,0),
   (7539334515,993549), (0,0), (0,0), (23173976149,3207367), (10763599323,1500723), (52609417241,0),
   (0,0), (83898155613,0), (0,0), (0,0), (0,0), (0,0),
   (83915864427,0), (52228364521,0), (53293585295,0), (39607057901,0), (0,0), (30896863377,4999870),
   (32951666679,5385412), (1824301909,289347), (39639797243,0), (0,0), (0,0), (0,0),
   (100198585699,0), (8723784833,1511696), (0,0), (48414236581,0), (4653921355,822236), (106758561929,0),
   (0,0), (0,0), (0,0), (84201189873,0), (87757505175,0), (0,0),
   (0,0), (0,0), (112218355839,0), (0,0), (75401175363,0), (0,0),
   (9535763943,1887772), (0,0), (0,0), (57975109257,0), (0,0), (44249613677,0),
   (0,0), (65269191665,0), (3187467575,658846), (0,0), (20828314299,4412641), (23858283737,5086726),
   (0,0), (49492887805,0), (0,0), (49889297505,0), (0,0), (6989956549,1536964),
   (110407723147,0), (0,0), (52265721967,0), (11509434509,2593385), (0,0), (0,0),
   (0,0), (55362602261,0), (15821944603,3663584), (59140865305,0), (0,0), (0,0),
   (0,0), (119660844641,0), (0,0), (126140838309,0), (0,0), (26355449833,6382985),
   (57859731599,0), (0,0), (32773492691,0), (0,0), (32818979959,0), (16203069845,4029315),
   (103852585339,0), (36106606009,0), (0,0), (0,0), (84261520099,0), (24675377121,6300193),
   (129231781319,0), (0,0), (58838086795,0), (0,0), (81445943343,0), (65075365517,0),
   (0,0), (26026681265,6862585), (0,0), (53829082613,0), (0,0), (0,0),
   (86522060927,0), (33582534429,0), (58416461891,0), (61630044097,0), (0,0), (0,0),
   (58460234219,0), (0,0), (118336397903,0), (0,0), (66857762579,0), (0,0),
   (0,0), (67941575445,0), (0,0), (30385995769,0), (60773402911,0), (91889889181,0),
   (0,0), (0,0), (90503013127,0), (13909487397,4011348), (116469046347,0), (102935277449,0),
   (0,0), (6615084845,1927775), (0,0), (72054813777,0), (136322940503,0), (0,0),
   (0,0), (33954518905,0), (138596329919,0), (0,0), (0,0), (60964107233,0),
   (41674971047,0), (0,0), (123556327467,0), (0,0), (0,0), (26741778765,8179113),
   (19298630163,5916620), (35966488561,0), (0,0), (51433022997,0), (10442059899,3232321), (0,0),
   (48928353119,0), (0,0), (0,0), (0,0), (110833844295,0), (109799689669,0),
   (0,0), (63758153321,0), (74468025647,0), (40479724589,0), (1943179123,614693), (0,0),
   (90341263255,0), (0,0), (0,0), (0,0), (0,0), (87481278525,0),
   (76974976259,0), (148460026433,0), (0,0), (0,0), (148293404267,0), (116556273417,0),
   (34421491535,0), (0,0), (0,0), (0,0), (0,0), (73738179509,0),
   (124890580027,0), (0,0), (88678709279,0), (81411214365,0), (0,0), (154029375425,0),
   (0,0), (16846123941,5706008), (39467752587,0), (14684091337,4992927), (71630698991,0), (0,0),
   (26974837171,0), (14814011185,5076997), (0,0), (0,0), (0,0), (0,0),
   (0,0), (99296086493,0), (143887672195,0), (0,0), (115913955623,0), (119603792293,0),
   (0,0), (0,0), (0,0), (46041579949,0), (0,0), (20567526417,7263705),
   (25408479095,0), (0,0), (0,0), (127803188473,0), (157837064799,0), (34046297533,0),
   (0,0), (0,0), (70745718727,0), (0,0), (159351754571,0), (0,0),
   (128632358319,0), (94338339309,0), (42841687475,0), (0,0), (0,0), (108810450933,0),
   (14086357979,5134672), (29557794521,0), (0,0), (0,0), (47613532867,0), (0,0),
   (147464667751,0), (57676354597,0), (0,0), (162459942761,0), (14185873743,5252112), (24521063117,0),
   (0,0), (0,0), (129345961655,0), (0,0), (40767213435,0), (145935024185,0),
   (0,0), (0,0), (153330876771,0), (10700691009,4025240), (145706476807,0), (0,0),
   (0,0), (49124316393,0), (0,0), (155947230189,0), (0,0), (71247822705,0),
   (22360875863,0), (28818161301,0), (29210215515,0), (0,0), (33893575487,0), (0,0),
   (171672028867,0), (34226645793,0), (0,0), (124388057029,0), (0,0), (0,0),
   (8121882511,3142611), (0,0), (36790354899,0), (61998622545,0), (0,0), (0,0),
   (0,0), (191164810873,0), (124192659167,0), (174453949597,0), (162136753379,0), (0,0),
   (0,0), (13355553157,5256058), (153615238603,0), (0,0), (0,0), (0,0),
   (90292571955,0), (0,0), (63159913623,0), (0,0), (16420035803,6532963), (175144306873,0),
   (113156367743,0), (0,0), (0,0), (34707021281,0), (35872679655,0), (163260575173,0),
   (61812276971,0), (0,0), (172715169359,0), (0,0), (144873004691,0), (39354136977,0),
   (0,0), (0,0), (0,0), (8828488569,3578082), (0,0), (0,0),
   (23824118179,0), (74640194625,0), (113839714951,0), (38821116837,0), (0,0), (0,0),
   (0,0), (59177449549,0), (22591697523,0), (0,0), (3943793111,1617751), (44866882933,0),
   (0,0), (121518225593,0), (0,0), (99515372925,0), (24161435267,0), (0,0),
   (207568686631,0), (0,0), (63861990635,0), (180997546185,0), (0,0), (60955578317,0),
   (0,0), (100176873585,0), (0,0), (85176596661,0), (0,0), (0,0),
   (181181728991,0), (206517219901,0), (139957961379,0), (0,0), (0,0), (0,0),
   (110069471179,0), (0,0), (77988569903,0), (0,0), (0,0), (164632075057,0),
   (3416409879,1444722), (81656147765,0), (0,0), (116124774905,0), (158786089215,0), (0,0),
   (0,0), (0,0), (0,0), (196786866021,0), (204174192683,0), (205787903753,0),
   (0,0), (108873779821,0), (60766769939,0), (63540141297,0), (135639959991,0), (0,0),
   (77745652283,0), (0,0), (136946477215,0), (221129353565,0), (0,0), (164147540001,0),
   (129670162439,0), (127930134757,0), (0,0), (0,0), (33638323951,0), (218909997869,0),
   (0,0), (32780589169,0), (0,0), (0,0), (134252419163,0), (113869530713,0),
   (0,0), (0,0), (199836037827,0), (5510162593,2410554), (0,0), (0,0),
   (0,0), (135726795753,0), (223497599119,0), (0,0), (177658576275,0), (0,0),
   (169732323063,0), (10814759733,4771871), (58446809851,0), (158981206969,0), (0,0), (75800751101,0),
   (0,0), (14202161185,6295888), (131840577863,0), (0,0), (0,0), (35929847113,0),
   (124898219311,0), (0,0), (0,0), (0,0), (140508148119,0), (143546707413,0),
   (198340733275,0), (0,0), (0,0), (54295655773,0), (241482419459,0), (0,0),
   (0,0), (222837661829,0), (0,0), (0,0), (116221444943,0), (0,0),
   (73545395731,0)]

set_option maxRecDepth 4096 in
private lemma residues_ok : run 1483 residues = true := by decide +kernel

private lemma bound_p {p q r : ℕ} (pq : p < q) (qr : q < r)
    (h : 27517336 * (p+1) * (q+1) * (r+1) = 2 * (13767975 * p * q * r) + 2) :
    p < 4441 := by
  by_contra! hl
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (by omega : 4441 * (p+1) ≤ 4442 * p)
    (by omega : 4441 * (q+1) ≤ 4442 * q)) (by omega : 4441 * (r+1) ≤ 4442 * r)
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

private lemma obstruction {p q r : ℕ} (pl : 1479 ≤ p) (pq : p < q) (qr : q < r)
    (hpm : p % 6 = 1) (hn : 13767975*p*q*r < 10^21) (hq : Odd q) (hr : Odd r)
    (h : 27517336 * (p+1) * (q+1) * (r+1) = 2 * (13767975 * p * q * r) + 2) : False := by
  have pu := bound_p pq qr h
  obtain ⟨i, hi, hpi⟩ : ∃ i : ℕ, i < 493 ∧ p = 1483 + 6*i :=
    ⟨p / 6 - 247, by omega, by omega⟩
  have len : residues.length = 493 := by decide +kernel
  obtain ⟨z,w,hw⟩ := run_sound 1483 residues residues_ok i (by omega)
  rw [← hpi] at hw
  let a := 13767975*p
  let b := 55034672*(p+1)
  have bp : 0 < b := by unfold b; positivity
  have nz : a*(q*r) < 10^21 := by simpa only [a, mul_assoc] using hn
  have bb : q*r < b := by
    by_contra! hh
    have h₁ : 13767975*1479 ≤ a := Nat.mul_le_mul_left _ pl
    have h₂ : 55034672*1480 ≤ b := Nat.mul_le_mul_left _ (by omega)
    exact (by decide : ¬13767975*1479*(55034672*1480) < 10^21)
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

private lemma cutoff {p n : ℕ} (hp : p.Prime) (pl : 525 ≤ p)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hdiv : 26325 * 523 * p ∣ n) (hlt : 26325 * 523 * p < n) : 1479 ≤ p := by
  have h₁ := sigma_mul (by decide : Nat.Coprime 26325 523) sigma_base
    (sigma_prime (by norm_num : Nat.Prime 523))
  have cp := (coprime_base hp (by omega)).mul_right
    ((Nat.coprime_primes hp (by norm_num : Nat.Prime 523)).mpr (by omega))
  have h₂ := sigma_mul cp.symm h₁ (sigma_prime hp)
  have h₃ := hd _ (Nat.mem_properDivisors.mpr ⟨hdiv, hlt⟩)
  unfold Nat.Deficient at h₃
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h₂
  omega

private lemma exponent_bounds {e p q r i j k : ℕ}
    (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (pl : 1479 ≤ p) (pq : p < q) (qr : q < r)
    (hn : 26325 * 523 ^ e * p ^ i * q ^ j * r ^ k < 10 ^ 21) :
    e ≤ 2 ∧ i + j + k ≤ 4 := by
  have hb : 26325 * 523 ^ e * 1479 ^ (i + j + k) < 10 ^ 21 := by
    rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left pl i)) (Nat.pow_le_pow_left (by omega : 1479 ≤ q) j))
        (Nat.pow_le_pow_left (by omega : 1479 ≤ r) k)) hn
  have eu : e ≤ 2 := by
    by_contra! h
    exact (by decide : ¬26325 * 523 ^ 3 * 1479 ^ 3 < 10 ^ 21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h))
        (Nat.pow_le_pow_right (by decide) (by omega))) hb)
  have tu : i + j + k ≤ 4 := by
    by_contra! h
    exact (by decide : ¬26325 * 523 ^ 1 * 1479 ^ 5 < 10 ^ 21) (lt_of_le_of_lt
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
    27517336 * x * y * z % 3 ≠ 2 := by
  rw [Nat.mul_mod, Nat.mul_mod _ y, Nat.mul_mod _ x]
  rcases hx with h₁ | h₁ <;> rcases hy with h₂ | h₂ <;> rcases hz with h₃ | h₃ <;>
    rw [h₁, h₂, h₃] <;> decide

private lemma no_two {e p q r i j k : ℕ}
    (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (op : Odd p) (oq : Odd q) (or' : Odd r)
    (pl : 1479 ≤ p) (pq : p < q) (qr : q < r)
    (hn : 26325 * 523 ^ e * p ^ i * q ^ j * r ^ k < 10^21) :
    52514 * sigma 1 (523 ^ e) * sigma 1 (p ^ i) * sigma 1 (q ^ j) * sigma 1 (r ^ k) ≠
      2 * (26325 * 523 ^ e * p ^ i * q ^ j * r ^ k) + 2 := by
  intro h
  obtain ⟨eu, iu⟩ := exponent_bounds he hi hj hk pl pq qr hn
  have three : 3 ∣ 2 * (26325 * 523 ^ e * p ^ i * q ^ j * r ^ k) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (by decide) _) _) _) _) _
  have hm : 52514 * sigma 1 (523 ^ e) * sigma 1 (p ^ i) * sigma 1 (q ^ j) * sigma 1 (r ^ k) % 3 = 2 := by
    rw [h]; omega
  have ht : Nat.Prime 523 := by norm_num
  rcases (by omega : e = 2 ∨ e = 1) with rfl | rfl
  · have hs : sigma 1 (523 ^ 2) = 274053 :=
      (sigma_one_apply_prime_pow (i := 2) ht).trans (by decide)
    rw [hs] at hm
    have hd : 3 ∣ 52514 * 274053 * sigma 1 (p ^ i) * sigma 1 (q ^ j) * sigma 1 (r ^ k) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _
    omega
  rw [pow_one, sigma_prime ht] at hm h
  have rsp := residue_prime hp (by omega)
  have rsq := residue_prime hq (by omega)
  have rsr := residue_prime hr (by omega)
  have cases : i = 1 ∧ j = 1 ∧ k = 1 ∨ i = 2 ∧ j = 1 ∧ k = 1 ∨
      i = 1 ∧ j = 2 ∧ k = 1 ∨ i = 1 ∧ j = 1 ∧ k = 2 := by omega
  rcases cases with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · simp only [pow_one, sigma_prime hp, sigma_prime hq, sigma_prime hr] at hm h hn
    change 27517336 * (p+1) * (q+1) * (r+1) % 3 = 2 at hm
    have pm : p % 6 = 1 := by
      obtain ⟨u,hu⟩ := op
      rcases rsp with rsp | rsp
      · have hd : 3 ∣ 27517336 * (p+1) * (q+1) * (r+1) :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
            (Nat.dvd_of_mod_eq_zero rsp) _) _) _
        omega
      · omega
    exact obstruction pl pq qr pm hn oq or' h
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
    (ha : 523 ≤ a) (hb : p ≤ b) (hc : q ≤ c) (hd : r ≤ d)
    (pl : 525 ≤ p) (pq : p < q) (qr : q < r)
    (hn : 26325 * a * b * c * d < 10 ^ 21) :
    q < 410000 ∧ r < 400000000 := by
  have lower {w x y z : ℕ} (hw : w ≤ a) (hx : x ≤ b) (hy : y ≤ c) (hz : z ≤ d) :
      26325 * w * x * y * z < 10 ^ 21 :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 26325 hw) hx) hy) hz) hn
  have mb : 525 ≤ b := pl.trans hb
  have mc : 525 ≤ c := (pl.trans pq.le).trans hc
  have md : 525 ≤ d := ((pl.trans pq.le).trans qr.le).trans hd
  constructor
  · by_contra! h
    exact (by decide : ¬ 26325 * 523 * 525 * 410000 * 410000 < 10 ^ 21)
      (lower ha mb (h.trans hc) ((h.trans qr.le).trans hd))
  · by_contra! h
    exact (by decide : ¬ 26325 * 523 * 525 * 525 * 400000000 < 10 ^ 21)
      (lower ha mb mc (h.trans hd))

private lemma radix_bounds {a b c p q r : ℕ}
    (ha : 523 ≤ a) (hb : 525 ≤ b) (hc : 525 ≤ c)
    (pq : p < q) (qh : q < 410000) (rh : r < 400000000) :
    12 * p + 12 ≤ 10000 * a ∧ 12 * q + 12 ≤ 10000 * a * b ∧
      12 * r + 12 ≤ 10000 * a * b * c := by
  have hb' := Nat.mul_le_mul (Nat.mul_le_mul_left 10000 ha) hb
  have hc' := Nat.mul_le_mul hb' hc
  omega

private lemma exclude {e i j k p q r : ℕ}
    (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (op : Odd p) (oq : Odd q) (or' : Odd r)
    (pl : 525 ≤ p) (pq : p < q) (qr : q < r)
    (hn : 26325 * 523 ^ e * p ^ i * q ^ j * r ^ k < 10 ^ 21)
    (hw : (26325 * 523 ^ e * p ^ i * q ^ j * r ^ k).Weird)
    (hd : ∀ d ∈ (26325 * 523 ^ e * p ^ i * q ^ j * r ^ k).properDivisors, d.Deficient) : False := by
  have hb : Nat.Prime 523 := by norm_num
  have ha := Nat.le_self_pow (by omega : e ≠ 0) 523
  have pi' := Nat.le_self_pow hi.ne' p
  have qj := Nat.le_self_pow hj.ne' q
  have rk := Nat.le_self_pow hk.ne' r
  have pp : 1479 ≤ p := by
    apply cutoff hp pl hd
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.mul_dvd_mul
        (Nat.mul_dvd_mul_left _ (dvd_pow_self 523 (by omega : e ≠ 0)))
          (dvd_pow_self p hi.ne')) _) _
    · have hp₀ : 0 < p := hp.pos
      have hq₀ : 0 < q := hq.pos
      have hr₀ : 0 < r := hr.pos
      have h₁ := Nat.mul_le_mul (Nat.mul_le_mul_left 26325 ha) pi'
      have h₂ : 1 < q ^ j * r ^ k := lt_of_lt_of_le (by omega : 1 < q ^ j)
        (Nat.le_mul_of_pos_right _ (by positivity))
      rw [mul_assoc _ (q ^ j) _]
      exact h₁.trans_lt (lt_mul_of_one_lt_right (by positivity) h₂)
  obtain ⟨qh, rh⟩ := size_bounds ha pi' qj rk pl pq qr hn
  obtain ⟨bp, bq, br⟩ := radix_bounds ha (pl.trans pi') ((pl.trans pq.le).trans qj) pq qh rh
  have pb : 523 < p := by omega
  have qb := pb.trans pq
  have rb := qb.trans qr
  have cb := coprime_base hb le_rfl
  have cp := (coprime_base hp pb.le).mul_right (((Nat.coprime_primes hp hb).mpr pb.ne').pow_right e)
  have cq := ((coprime_base hq qb.le).mul_right (((Nat.coprime_primes hq hb).mpr qb.ne').pow_right e)).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := (((coprime_base hr rb.le).mul_right (((Nat.coprime_primes hr hb).mpr rb.ne').pow_right e)).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
      (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  have cov₁ := scale base_cover hb.pos (hb.coprime_iff_not_dvd.mp cb) (by decide) e
  have cov₂ := scale cov₁ hp.pos (hp.coprime_iff_not_dvd.mp cp) bp i
  have cov₃ := scale cov₂ hq.pos (hq.coprime_iff_not_dvd.mp cq) bq j
  have cov₄ := scale cov₃ hr.pos (hr.coprime_iff_not_dvd.mp cr) br k
  have sig₁ := sigma_mul (cb.pow_left e).symm sigma_base rfl
  have sig₂ := sigma_mul (cp.pow_left i).symm sig₁ rfl
  have sig₃ := sigma_mul (cq.pow_left j).symm sig₂ rfl
  have sig₄ := sigma_mul (cr.pow_left k).symm sig₃ rfl
  exact contradict_weird (upper_one hb le_rfl e) (upper_one hp pb.le i)
    (upper_one hq qb.le j) (upper_one hr rb.le k) (no_two he hi hj hk hp hq hr op oq or' pp pq qr hn)
    (by have := hp.pos; have := hq.pos; have := hr.pos; positivity) cov₄ sig₄ hw

end TripleResidues

open TripleResidues

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H4_R1_H3_R1.H3 := by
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
  obtain rfl : 523 = d := hd.2.1
  obtain rfl : 4 = u := ha.2.2.2 rfl
  obtain rfl : 2 = v := hb.2.2.2 rfl
  obtain rfl : 1 = w := hc.2.2.2 rfl
  intro n hn hw hdef
  have hn' : n = 26325 * 523 ^ e * p ^ i * q ^ j * r ^ k := by
    simp only [n, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude hd.2.2.1 hi hj hk hp hq hr op oq or' pl (by omega) (by omega) hn hw hdef

