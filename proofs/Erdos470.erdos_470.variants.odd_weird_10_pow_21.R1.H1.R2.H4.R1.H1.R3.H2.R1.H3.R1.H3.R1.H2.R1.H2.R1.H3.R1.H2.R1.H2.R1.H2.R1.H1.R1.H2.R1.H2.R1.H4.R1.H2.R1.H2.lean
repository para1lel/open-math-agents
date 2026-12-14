import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib.Tactic

/- The proper divisors of 693 cover the interval through 480 except for
2, 5, 6, 26, 59. This gives the same initial interval for 2079. Two small
representatives in each residue class let us lift to additional powers
of 3 and 11. For each larger prime, round down to a multiple of four.
The fixed factor 7 ensures an even divisor sum, leaving 2, 6 and 26.

With 31, 37 and 79 fixed and four remaining primes from 81, ordered
prime floors leave 211 prefix products m. Multipliers modulo σ(m)
exclude all three excesses on 191 prefixes. For the other twenty,
solve for the remaining product x and check that no possible least
prime p of x satisfies p² ∣ x or p+1 ∣ σ(x). -/

namespace OMA.OddWeird2079At313779
open Finset

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | a+1 => geom p a + p^(a+1)

private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem sigma_lt {n d : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : ∑ x ∈ d.divisors, x < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd,lt⟩)
  unfold Nat.Deficient at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega

-- Compare the two proper divisors obtained by reducing the last exponent.
private theorem upper {u q j z : ℕ} (hu : 0 < u) (hq : q.Prime) (hc : u.Coprime q)
    (hd : ∀ x ∈ (u*q^(j+1)).properDivisors, x.Deficient)
    (hz : ∑ i ∈ (u*q^(j+1)).divisors, i = 2*(u*q^(j+1)) + z) : z ≤ 2*u*q^j := by
  have lt := lt_mul_of_one_lt_right hu (one_lt_pow₀ hq.one_lt (Nat.succ_ne_zero j))
  have s1 := sigma_lt hd (dvd_mul_right ..) lt
  have sublt : u*q^j < u*q^(j+1) := by
    rw [pow_succ, ← mul_assoc]
    exact lt_mul_of_one_lt_right (Nat.mul_pos hu (pow_pos hq.pos _)) hq.one_lt
  have s2 := sigma_lt hd (mul_dvd_mul_left u (pow_dvd_pow q (Nat.le_succ j))) sublt
  rw [(hc.pow_right j).sum_divisors_mul, geom_eq hq] at s2
  rw [(hc.pow_right (j+1)).sum_divisors_mul, geom_eq hq, geom, mul_add] at hz
  have t := Nat.mul_le_mul_right (q^(j+1)) s1.le
  rw [mul_assoc 2 u] at t
  rw [mul_assoc 2 u]
  omega

private theorem mul_bound {x n d m y a b c : ℕ} (h : x*d ≤ n*m) (r : y*b ≤ a*c) :
    x*y*(d*b) ≤ n*a*(m*c) := by
  rw [mul_mul_mul_comm x, mul_mul_mul_comm n]
  exact Nat.mul_le_mul h r


private theorem coprime_step {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (cm : m.Coprime q) (i : ℕ) : (m*p^i).Coprime q := by
  refine cm.mul_left (Nat.Coprime.pow_left i (hp.coprime_iff_not_dvd.mpr ?_))
  exact fun h => (ne_of_lt pq) ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

private def core (d e : ℕ) := 3^(d+3)*7*11^(e+1)
private def coef (d e : ℕ) := geom 3 (d+3)*8*geom 11 (e+1)

private def accept (k a x : ℕ) : Bool :=
  x%2 != 0 && x%3 != 0 && x%5 != 0 && x%7 != 0 && x%11 != 0 && x%13 != 0 &&
  (k*geom x (a+1))%7 != 0 && (k*geom x (a+1))%11 != 0 && (k*geom x (a+1))%9 != 0

private def seek (k a x : ℕ) : ℕ → ℕ
  | 0 => x
  | f+1 => if accept k a x then x else seek k a (x+1) f

private def floorAt (k a x : ℕ) := seek k a x 40

private structure View where
  u : ℕ
  t : ℕ
  s : ℕ
  r : ℕ
  live : Bool

private def scanWith (F : ℕ → ℕ → ℕ → ℕ) (d e a b c h i j l z₁ z₂ z₃ z₄ : ℕ) : View :=
  let k := coef d e
  let u := F k a (max 31 z₁)
  let t := F k b (max 37 z₂)
  let s := F k c (max 79 z₃)
  let r := F k h (max (s+1) z₄)
  let p := F k i (r+1)
  let q := F k j (p+1)
  let w := F k l (q+1)
  let n := core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)
  let g := coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)
  ⟨u,t,s,r,decide (s < 80 ∧ n < 10^21 ∧ 2*n < g)⟩

private def scan := scanWith floorAt

private def mult (m : ℕ) :=
  if m < 7544984685777 then
    if m < 2945013747291 then
      if m < 1836183009969 then
        if m < 1164780912141 then
          if m < 768043308879 then
            match m with
            | 29576355039 => 124518400
            | 50863795290 => 1687224320
            | 68006778147 => 1186201600
            | 523897091487 => 85589226269
            | 645970200183 => 75416082901
            | _ => 0
          else
            match m with
            | 768043308879 => 214489865997
            | 798561586053 => 3402465280
            | 829079863227 => 136327628889
            | 981671249097 => 96555466859
            | 1012189526271 => 227246576893
            | 1073226080619 => 295369001417
            | _ => 0
        else
          if m < 1469963683881 then
            match m with
            | 1164780912141 => 213225685583
            | 1297780317603 => 130414279201
            | 1373322472830 => 46103404544
            | 1378408852359 => 276201979557
            | 1408927129533 => 321305377471
            | 1439445406707 => 407586142129
            | _ => 0
          else
            match m with
            | 1469963683881 => 389470092363
            | 1492193046267 => 185912902809
            | 1571691274461 => 380335728223
            | 1592036792577 => 367596385539
            | 1683591624099 => 540498276897
            | 1714109901273 => 471629861691
            | _ => 0
      else
        if m < 2395684758159 then
          if m < 2080329227361 then
            match m with
            | 1836183009969 => 32412958720
            | 1866701287143 => 330928885381
            | 1921709539827 => 156993453489
            | 1927737841491 => 600243097233
            | 1937910600549 => 298813535047
            | 2019292673013 => 194591629591
            | _ => 0
          else
            match m with
            | 2080329227361 => 59447236323
            | 2141365781709 => 73181059087
            | 2304129926637 => 585359155119
            | 2324475444753 => 392087378131
            | 2347835113701 => 771424188103
            | 2354993721927 => 321102857829
            | _ => 0
        else
          if m < 2660176493667 then
            match m with
            | 2395684758159 => 10210508800
            | 2405480748363 => 218480682281
            | 2477066830623 => 567554763421
            | 2487239589681 => 104152968563
            | 2507585107797 => 397846686199
            | 2538103384971 => 833508338793
            | _ => 0
          else
            match m with
            | 2660176493667 => 513082470369
            | 2690694770841 => 42135071483
            | 2751731325189 => 271851135847
            | 2782249602363 => 113301294041
            | 2894903489709 => 139044941167
            | 2934840988233 => 607796887531
            | _ => 0
    else
      if m < 5142329703819 then
        if m < 3715506053721 then
          if m < 3209505482799 then
            match m with
            | 2945013747291 => 330317485433
            | 2995877542581 => 52827750400
            | 3036568578813 => 885014693631
            | 3087432374103 => 438469430581
            | 3117950651277 => 170572697039
            | 3148468928451 => 34024652800
            | _ => 0
          else
            match m with
            | 3209505482799 => 13609861120
            | 3219678241857 => 765773267779
            | 3232865151747 => 765739566849
            | 3441971865717 => 91995223959
            | 3494342736423 => 886338699461
            | 3578738959719 => 15191244800
            | _ => 0
        else
          if m < 4409891051643 then
            match m with
            | 3715506053721 => 876099277243
            | 4119967418490 => 138352394240
            | 4135226557077 => 956573674039
            | 4226781388599 => 603698811797
            | 4318336220121 => 534435069243
            | 4399341523731 => 1297586277713
            | _ => 0
          else
            match m with
            | 4409891051643 => 1412643050521
            | 4536108617733 => 398363801191
            | 4715073823383 => 1113184286581
            | 4776110377731 => 27228858113
            | 4809642805737 => 861251902219
            | 5050774872297 => 715003749899
            | _ => 0
      else
        if m < 6314080839759 then
          if m < 5783213524473 then
            match m with
            | 5142329703819 => 381324396137
            | 5219944087743 => 888483941821
            | 5253853284603 => 259963176601
            | 5508549029907 => 97268531200
            | 5600103861429 => 1741982139607
            | 5638157515683 => 604468113441
            | _ => 0
          else
            match m with
            | 5783213524473 => 769659323611
            | 5813731801647 => 1025357309549
            | 6057878019039 => 1879111491677
            | 6154519230090 => 205841367040
            | 6177313745757 => 1270146515679
            | 6240987682083 => 933018126241
            | _ => 0
        else
          if m < 7064981165781 then
            match m with
            | 6314080839759 => 814372834317
            | 6424097345127 => 945713629189
            | 6450847933761 => 1895331987523
            | 6587615027763 => 312678218481
            | 6912389779911 => 571053219813
            | 6973426334259 => 2242685580017
            | _ => 0
          else
            match m with
            | 7064981165781 => 299141273463
            | 7134683403771 => 228908599193
            | 7187054274477 => 30634639360
            | 7311011227443 => 307183911921
            | 7431200491869 => 1126231537887
            | 7461718769043 => 660196407761
            | _ => 0
  else
    if m < 38942640365013 then
      if m < 15152324616891 then
        if m < 10483028209269 then
          if m < 9049422719799 then
            match m with
            | 7544984685777 => 1088832545939
            | 7681751779779 => 981184318657
            | 8228820155787 => 144716595200
            | 8365587249789 => 1360772377727
            | 8639121437793 => 1823287135971
            | 8835041241873 => 77897069011
            | _ => 0
          else
            match m with
            | 9049422719799 => 817626722197
            | 9109705736439 => 2437032673877
            | 9322956907803 => 1823262361401
            | 9596491095807 => 2621172671229
            | 9659034725571 => 1309413927873
            | 9707261138883 => 54091330241
            | _ => 0
        else
          if m < 12680344165797 then
            match m with
            | 10483028209269 => 3475594286487
            | 10760706854667 => 774928748009
            | 11868407285427 => 2308139551089
            | 12359902255470 => 415099363328
            | 12405679671231 => 1250114402493
            | 12442603018923 => 2539775127561
            | _ => 0
          else
            match m with
            | 12680344165797 => 1695495243399
            | 12955008660363 => 2036040488041
            | 13229673154929 => 2932101334707
            | 13631685522147 => 122214809600
            | 14328331133193 => 959339493291
            | 14875022740347 => 3490053985049
            | _ => 0
      else
        if m < 28333582974081 then
          if m < 19653958884483 then
            match m with
            | 15152324616891 => 4262449674073
            | 15426989111457 => 4808434450979
            | 16172614673523 => 2203777638961
            | 16525647089721 => 291835248640
            | 18220730163867 => 3841964890809
            | 18646855737741 => 168348876800
            | _ => 0
          else
            match m with
            | 19653958884483 => 342926950400
            | 22991754162069 => 207198617600
            | 25324706906037 => 399991464919
            | 25826186250711 => 17109855484391
            | 26563522897989 => 540093218727
            | 27336652586397 => 246048358400
            | _ => 0
        else
          if m < 34940224828971 then
            match m with
            | 28333582974081 => 5131357112963
            | 28422877192479 => 3237478400
            | 29509101798561 => 265473228800
            | 31843938386799 => 21661117709199
            | 32753081631501 => 6493309127503
            | 34351335110169 => 8298062385787
            | _ => 0
          else
            match m with
            | 34940224828971 => 314035404800
            | 35040068575281 => 10472670816883
            | 36026449435053 => 323747840000
            | 37360211178213 => 621065285831
            | 37861690522887 => 25482772848823
            | 38198898647217 => 343172710400
            | _ => 0
    else
      if m < 67155468921387 then
        if m < 49897194795063 then
          if m < 42037419731769 then
            match m with
            | 38942640365013 => 1290272922231
            | 39366128556909 => 501342208000
            | 40289212249209 => 3361036247387
            | 40490030048391 => 170590208000
            | 40870566590931 => 38333283386971
            | 41457572465463 => 372310016000
            | _ => 0
          else
            match m with
            | 42037419731769 => 893872584987
            | 42435664410447 => 1578537991949
            | 43377963314301 => 10932685375103
            | 47891277416367 => 9443034992109
            | 48392756761041 => 45497958688561
            | 49774368148659 => 9769693071217
            | _ => 0
        else
          if m < 56917905620499 then
            match m with
            | 49897194795063 => 14368099829127
            | 51321757832037 => 17029961134919
            | 51886157575329 => 8907805855267
            | 52323586214823 => 3737867830341
            | 52906070863107 => 5002002851243
            | 54416537198793 => 7274824100971
            | _ => 0
          else
            match m with
            | 56917905620499 => 10485300540497
            | 57419384965173 => 12212157598237
            | 62211508019199 => 10754488115197
            | 63391548069927 => 21428027705029
            | 64683488470293 => 275724206080
            | 64947980205801 => 20759077645323
            | _ => 0
      else
        if m < 157031418429963 then
          if m < 100318663450467 then
            match m with
            | 67155468921387 => 14110450666889
            | 78162394222143 => 4030041990461
            | 79515371176857 => 15620106740219
            | 87287359097169 => 15965746929427
            | 92933240374359 => 15705077855797
            | 96625951912413 => 415100764160
            | _ => 0
          else
            match m with
            | 100318663450467 => 7448870096609
            | 105120205725843 => 13609816307921
            | 120867636747627 => 37575431878089
            | 121097842517421 => 5363208376943
            | 149314815531189 => 17226232512727
            | 155658472725987 => 10431546339169
            | _ => 0
        else
          if m < 232526854319067 then
            match m with
            | 157031418429963 => 44752696962281
            | 177531788544957 => 32462695782079
            | 180555358598307 => 53859205258529
            | 190174644209781 => 53677003347863
            | 194843940617403 => 22540303251801
            | 205852749762429 => 12716959131007
            | _ => 0
          else
            match m with
            | 232526854319067 => 15709030697209
            | 234487182666429 => 49850004726207
            | 291063170551923 => 3157116288561
            | 315360617177529 => 63173556878747
            | 362602910242881 => 79470997071683
            | 466975418177961 => 60940996939723
            | _ => 0

private def exceptional (m g : ℕ) : Prop :=
  (m = 19403595981 ∧ g = 38849740800) ∨
  (m = 23924822229 ∧ g = 47815065600) ∨
  (m = 28446048477 ∧ g = 56780390400) ∨
  (m = 30706661601 ∧ g = 61263052800) ∨
  (m = 36358194411 ∧ g = 72469708800) ∨
  (m = 37488500973 ∧ g = 74711040000) ∨
  (m = 39749114097 ∧ g = 79193702400) ∨
  (m = 43140033783 ∧ g = 85917696000) ∨
  (m = 51052179717 ∧ g = 101607014400) ∨
  (m = 52182486279 ∧ g = 103848345600) ∨
  (m = 53312792841 ∧ g = 106089676800) ∨
  (m = 54443099403 ∧ g = 108331008000) ∨
  (m = 58964325651 ∧ g = 117296332800) ∨
  (m = 62355245337 ∧ g = 124020326400) ∨
  (m = 63485551899 ∧ g = 126261657600) ∨
  (m = 69137084709 ∧ g = 137468313600) ∨
  (m = 71397697833 ∧ g = 141950976000) ∨
  (m = 74788617519 ∧ g = 148674969600) ∨
  (m = 77049230643 ∧ g = 153157632000) ∨
  (m = 79309843767 ∧ g = 157640294400)

private instance (m g : ℕ) : Decidable (exceptional m g) := by unfold exceptional; infer_instance

private def blocks (m s c z : ℕ) : Prop :=
  0 < (c*z)%s ∧ (c*(2*m))%s * (10^21/m) + (c*z)%s < s

private instance (m s c z : ℕ) : Decidable (blocks m s c z) := by unfold blocks; infer_instance

private def impossible (d e a b c h u t s r : ℕ) : Prop :=
  let m := core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)
  let g := coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)
  (blocks m g (mult m) 2 ∧ blocks m g (mult m) 6 ∧ blocks m g (mult m) 26) ∨ exceptional m g

private instance (d e a b c h u t s r : ℕ) : Decidable (impossible d e a b c h u t s r) := by
  unfold impossible; dsimp only; infer_instance

private def sweep (get : ℕ → View) (proj : View → ℕ) (ok : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => false
  | fuel+1 =>
    let y := get lo
    !(y.live && decide (y.u ≤ 31 ∧ y.t ≤ 37)) || (ok (proj y) && sweep get proj ok (proj y+1) fuel)

private def check (d e a b c h i j l : ℕ) : Bool :=
  let f := scan d e a b c h i j l
  let last := fun u t s r => decide (impossible d e a b c h u t s r)
  let level₃ := fun u t s => sweep (f u t s) View.r (last u t s) 0 39
  let level₂ := fun u t => sweep (fun z => f u t z 0) View.s (level₃ u t) 0 2
  let level₁ := fun u => sweep (fun z => f u z 0 0) View.t (level₂ u) 0 2
  sweep (fun z => f z 0 0 0) View.u level₁ 0 2

private def feasible (d e : ℕ) : Prop :=
  coef d e % 7 ≠ 0 ∧ coef d e % 11 ≠ 0 ∧ coef d e % 9 ≠ 0

private instance (d e : ℕ) : Decidable (feasible d e) := by unfold feasible; infer_instance

private def tails (d e : ℕ) : Prop :=
  ∀ a ∈ range 5, ∀ b ∈ range (5-a), ∀ c ∈ range (5-a-b), ∀ h ∈ range (5-a-b-c),
  ∀ i ∈ range (5-a-b-c-h), ∀ j ∈ range (5-a-b-c-h-i), ∀ l ∈ range (5-a-b-c-h-i-j),
    3^d*11^e*31^(a+b+c+h+i+j+l) ≤ 106771 → check d e a b c h i j l = true

private instance (d e : ℕ) : Decidable (tails d e) := by unfold tails; infer_instance

set_option maxRecDepth 4096 in
private theorem certificate : ∀ d ∈ range 11, ∀ e ∈ range 5,
    3^d*11^e ≤ 106771 → feasible d e → tails d e := by decide +kernel

private theorem seek_le {k a p x : ℕ} (low : x ≤ p) (ok : accept k a p = true) (fuel : ℕ) :
    seek k a x fuel ≤ p := by
  induction fuel generalizing x with
  | zero => exact low
  | succ fuel ih =>
    rw [seek]
    split
    · exact low
    · have : x ≠ p := by rintro rfl; contradiction
      exact ih (by omega)

private theorem floor_le {k a p x : ℕ} (low : x ≤ p) (ok : accept k a p = true) :
    floorAt k a x ≤ p := by
  unfold floorAt; exact seek_le low ok _

private theorem ratio {x y : ℕ} (le : x ≤ y) (a : ℕ) :
    geom y a * x^a ≤ y^a * geom x a := by
  induction a with
  | zero => simp [geom]
  | succ a ih =>
    rw [geom, geom, add_mul, mul_add]
    apply Nat.add_le_add_right
    rw [pow_succ,pow_succ, ← mul_assoc,mul_right_comm (y^a)]
    exact Nat.mul_le_mul ih le

private theorem pos_floor {k a p : ℕ} (p0 : 0 < p) : 0 < floorAt k a p := by
  unfold floorAt
  suffices ∀ f x, 0 < x → 0 < seek k a x f from this 40 p p0
  intro f
  induction f with
  | zero => exact fun _ h => h
  | succ f ih =>
    intro x hx
    rw [seek]; split
    · exact hx
    · exact ih _ (by omega)

private def eligible (d e a b c h i j l u t s r : ℕ) : Prop :=
  ∀ z₁ z₂ z₃ z₄ : ℕ, z₁ ≤ u → z₂ ≤ t → z₃ ≤ s → z₄ ≤ r →
    let x := scan d e a b c h i j l z₁ z₂ z₃ z₄
    x.live = true ∧ x.u ≤ u ∧ x.t ≤ t ∧ x.s ≤ s ∧ x.r ≤ r

private theorem compare_scan {d e a b c h i j l u t s r p q w : ℕ} {u₁ t₁ s₁ r₁ p₁ q₁ w₁ : ℕ}
    (hu : u₁ ≤ u) (ht : t₁ ≤ t) (hs : s₁ ≤ s) (hr : r₁ ≤ r) (hp : p₁ ≤ p) (hq : q₁ ≤ q) (hw : w₁ ≤ w)
    (u₀ : 0 < u₁) (t₀ : 0 < t₁) (s₀ : 0 < s₁) (r₀ : 0 < r₁) (p₀ : 0 < p₁) (q₀ : 0 < q₁) (w₀ : 0 < w₁)
    (small : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21)
    (ab : 2*(core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)) < coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)) :
    core d e*u₁^(a+1)*t₁^(b+1)*s₁^(c+1)*r₁^(h+1)*p₁^(i+1)*q₁^(j+1)*w₁^(l+1) < 10^21 ∧ 2*(core d e*u₁^(a+1)*t₁^(b+1)*s₁^(c+1)*r₁^(h+1)*p₁^(i+1)*q₁^(j+1)*w₁^(l+1)) < coef d e*geom u₁ (a+1)*geom t₁ (b+1)*geom s₁ (c+1)*geom r₁ (h+1)*geom p₁ (i+1)*geom q₁ (j+1)*geom w₁ (l+1) := by
  have p0 : 0 < core d e := by unfold core; positivity
  have less : core d e*u₁^(a+1)*t₁^(b+1)*s₁^(c+1)*r₁^(h+1)*p₁^(i+1)*q₁^(j+1)*w₁^(l+1) ≤ core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (core d e)) (Nat.pow_le_pow_left hu (a+1))) (Nat.pow_le_pow_left ht (b+1))) (Nat.pow_le_pow_left hs (c+1))) (Nat.pow_le_pow_left hr (h+1))) (Nat.pow_le_pow_left hp (i+1))) (Nat.pow_le_pow_left hq (j+1))) (Nat.pow_le_pow_left hw (l+1)))
  refine ⟨less.trans_lt small, ?_⟩
  have start : coef d e * core d e ≤ core d e * coef d e := le_of_eq (mul_comm ..)
  have y1 := mul_bound start (ratio hu (a+1))
  have y2 := mul_bound y1 (ratio ht (b+1))
  have y3 := mul_bound y2 (ratio hs (c+1))
  have y4 := mul_bound y3 (ratio hr (h+1))
  have y5 := mul_bound y4 (ratio hp (i+1))
  have y6 := mul_bound y5 (ratio hq (j+1))
  have y7 := mul_bound y6 (ratio hw (l+1))
  have final := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ab (by positivity)) y7
  rw [mul_assoc 2,mul_left_comm 2] at final
  exact Nat.lt_of_mul_lt_mul_left final

set_option maxHeartbeats 900000 in
private theorem valid_scan_with (F : ℕ → ℕ → ℕ → ℕ)
    (loF : ∀ {k a p x}, x ≤ p → accept k a p = true → F k a x ≤ p)
    (posF : ∀ {k a p}, 0 < p → 0 < F k a p)
    {d e a b c h i j l u t s r p q w : ℕ}
    (ul : 31 ≤ u) (tl : 37 ≤ t) (scut : s < 80) (ts : 79 ≤ s) (sr : s+2 ≤ r)
    (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qw : q+2 ≤ w)
    (fu : accept (coef d e) a u = true) (ft : accept (coef d e) b t = true)
    (fs : accept (coef d e) c s = true) (fr : accept (coef d e) h r = true)
    (fp : accept (coef d e) i p = true) (fq : accept (coef d e) j q = true)
    (fw : accept (coef d e) l w = true)
    (small : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21)
    (ab : 2*(core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)) < coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)) :
    ∀ z₁ z₂ z₃ z₄ : ℕ, z₁ ≤ u → z₂ ≤ t → z₃ ≤ s → z₄ ≤ r →
    let x := scanWith F d e a b c h i j l z₁ z₂ z₃ z₄
    x.live = true ∧ x.u ≤ u ∧ x.t ≤ t ∧ x.s ≤ s ∧ x.r ≤ r := by
  intro z₁ z₂ z₃ z₄ zu zt zs zr
  let k := coef d e
  let u₁ := F k a (max 31 z₁)
  have hu : u₁ ≤ u := loF (k:=k) (a:=a) (x:=(max 31 z₁)) (max_le ul zu) fu
  have u₀ : 0 < u₁ := posF (k:=k) (a:=a) (p:=(max 31 z₁)) (lt_of_lt_of_le (by decide : 0 < 31) (le_max_left _ _))
  let t₁ := F k b (max 37 z₂)
  have ht : t₁ ≤ t := loF (k:=k) (a:=b) (x:=(max 37 z₂)) (max_le tl zt) ft
  have t₀ : 0 < t₁ := posF (k:=k) (a:=b) (p:=(max 37 z₂)) (lt_of_lt_of_le (by decide : 0 < 37) (le_max_left _ _))
  let s₁ := F k c (max 79 z₃)
  have hs : s₁ ≤ s := loF (k:=k) (a:=c) (x:=(max 79 z₃)) (max_le ts zs) fs
  have s₀ : 0 < s₁ := posF (k:=k) (a:=c) (p:=(max 79 z₃)) (lt_of_lt_of_le (by decide : 0 < 79) (le_max_left _ _))
  let r₁ := F k h (max (s₁+1) z₄)
  have hr : r₁ ≤ r := loF (k:=k) (a:=h) (x:=(max (s₁+1) z₄)) (max_le (Nat.le_trans (Nat.succ_le_succ hs) ((Nat.le_succ _).trans sr)) zr) fr
  have r₀ : 0 < r₁ := posF (k:=k) (a:=h) (p:=(max (s₁+1) z₄)) (lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _))
  let p₁ := F k i (r₁+1)
  have hp : p₁ ≤ p := loF (k:=k) (a:=i) (x:=(r₁+1)) (Nat.le_trans (Nat.succ_le_succ hr) ((Nat.le_succ _).trans rp)) fp
  have p₀ : 0 < p₁ := posF (k:=k) (a:=i) (p:=(r₁+1)) (Nat.succ_pos _)
  let q₁ := F k j (p₁+1)
  have hq : q₁ ≤ q := loF (k:=k) (a:=j) (x:=(p₁+1)) (Nat.le_trans (Nat.succ_le_succ hp) ((Nat.le_succ _).trans pq)) fq
  have q₀ : 0 < q₁ := posF (k:=k) (a:=j) (p:=(p₁+1)) (Nat.succ_pos _)
  let w₁ := F k l (q₁+1)
  have hw : w₁ ≤ w := loF (k:=k) (a:=l) (x:=(q₁+1)) (Nat.le_trans (Nat.succ_le_succ hq) ((Nat.le_succ _).trans qw)) fw
  have w₀ : 0 < w₁ := posF (k:=k) (a:=l) (p:=(q₁+1)) (Nat.succ_pos _)
  refine ⟨?_,hu,ht,hs,hr⟩
  exact decide_eq_true ⟨hs.trans_lt scut, compare_scan hu ht hs hr hp hq hw u₀ t₀ s₀ r₀ p₀ q₀ w₀ small ab⟩

set_option maxHeartbeats 900000 in
private theorem valid_scan {d e a b c h i j l u t s r p q w : ℕ}
    (ul : 31 ≤ u) (tl : 37 ≤ t) (scut : s < 80) (ts : 79 ≤ s) (sr : s+2 ≤ r)
    (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qw : q+2 ≤ w)
    (fu : accept (coef d e) a u = true) (ft : accept (coef d e) b t = true)
    (fs : accept (coef d e) c s = true) (fr : accept (coef d e) h r = true)
    (fp : accept (coef d e) i p = true) (fq : accept (coef d e) j q = true)
    (fw : accept (coef d e) l w = true)
    (small : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21)
    (ab : 2*(core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)) < coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)) : eligible d e a b c h i j l u t s r := by
  exact valid_scan_with floorAt floor_le pos_floor ul tl scut ts sr rp pq qw
    fu ft fs fr fp fq fw small ab

private theorem hit {get : ℕ → View} {proj : View → ℕ} {ok : ℕ → Bool} {x lo fuel : ℕ}
    (h : ∀ z ≤ x, (get z).live = true ∧ ((get z).u ≤ 31 ∧ (get z).t ≤ 37) ∧ proj (get z) ≤ x)
    (low : lo ≤ x) (certificate₁ : sweep get proj ok lo fuel = true) : ok x = true := by
  induction fuel generalizing lo with
  | zero => contradiction
  | succ fuel ih =>
    obtain ⟨live,up,le⟩ := h lo low
    simp only [sweep,live,decide_eq_true up,Bool.and_self,Bool.not_true,Bool.false_or,
      Bool.and_eq_true] at certificate₁
    rcases le.eq_or_lt with e|lt
    · exact e ▸ certificate₁.1
    · exact ih lt certificate₁.2

private theorem narrow {d e a b c h i j l u t s r : ℕ}
    (ok : eligible d e a b c h i j l u t s r) (uu : u ≤ 31) (tu : t ≤ 37)
    (hc : check d e a b c h i j l = true) : impossible d e a b c h u t s r := by
  let f := scan d e a b c h i j l
  let last := fun u t s r => decide (impossible d e a b c h u t s r)
  let level₃ := fun u t s => sweep (f u t s) View.r (last u t s) 0 39
  let level₂ := fun u t => sweep (fun z => f u t z 0) View.s (level₃ u t) 0 2
  let level₁ := fun u => sweep (fun z => f u z 0 0) View.t (level₂ u) 0 2
  change sweep (fun z => f z 0 0 0) View.u level₁ 0 2 = true at hc
  have cu := hit (x:=u) (fun z hz => by
    have hy := ok z 0 0 0 hz (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    exact ⟨hy.1,⟨hy.2.1.trans uu,hy.2.2.1.trans tu⟩,hy.2.1⟩) (Nat.zero_le _) hc
  change sweep (fun z => f u z 0 0) View.t (level₂ u) 0 2 = true at cu
  have ct := hit (x:=t) (fun z hz => by
    have hy := ok u z 0 0 (le_refl _) hz (Nat.zero_le _) (Nat.zero_le _)
    exact ⟨hy.1,⟨hy.2.1.trans uu,hy.2.2.1.trans tu⟩,hy.2.2.1⟩) (Nat.zero_le _) cu
  change sweep (fun z => f u t z 0) View.s (level₃ u t) 0 2 = true at ct
  have cs := hit (x:=s) (fun z hz => by
    have hy := ok u t z 0 (le_refl _) (le_refl _) hz (Nat.zero_le _)
    exact ⟨hy.1,⟨hy.2.1.trans uu,hy.2.2.1.trans tu⟩,hy.2.2.2.1⟩) (Nat.zero_le _) ct
  change sweep (f u t s) View.r (last u t s) 0 39 = true at cs
  have cr := hit (x:=r) (fun z hz => by
    have hy := ok u t s z (le_refl _) (le_refl _) (le_refl _) hz
    exact ⟨hy.1,⟨hy.2.1.trans uu,hy.2.2.1.trans tu⟩,hy.2.2.2.2⟩) (Nat.zero_le _) cs
  exact of_decide_eq_true cr

private theorem reject {m s c z x : ℕ} (block : blocks m s c z)
    (pos : 0 < m) (lt : m*x < 10^21) (dv : s ∣ 2*(m*x)+z) : False := by
  have xu : x ≤ 10^21/m := (Nat.le_div_iff_mul_le pos).mpr (by rw [mul_comm]; exact lt.le)
  have hi := (Nat.add_le_add_right (Nat.mul_le_mul_left ((c*(2*m))%s) xu) ((c*z)%s)).trans_lt block.2
  have hm : s ∣ c*(2*(m*x)+z) := dvd_mul_of_dvd_right dv c
  rw [Nat.dvd_iff_mod_eq_zero,mul_add,← mul_assoc 2,← mul_assoc c, Nat.add_mod,
    Nat.mul_mod (c*(2*m)), Nat.mul_mod_mod, Nat.mod_add_mod, Nat.mod_eq_of_lt hi] at hm
  have := block.1
  omega

private def safe (y : ℕ) : Prop := y%7 ≠ 0 ∧ y%11 ≠ 0 ∧ y%9 ≠ 0

private theorem safe_of_dvd {x y : ℕ} (h : safe y) (d : x ∣ y) : safe x := by
  unfold safe at *
  simp only [ne_eq,← Nat.dvd_iff_mod_eq_zero] at *
  exact ⟨fun a => h.1 (a.trans d),fun a => h.2.1 (a.trans d),fun a => h.2.2 (a.trans d)⟩

private theorem accept_of {k a x : ℕ} (hp : x.Prime) (lo : 31 ≤ x)
    (h : safe (k*geom x (a+1))) : accept k a x = true := by
  have nd : ∀ p : ℕ, p.Prime → p < 31 → x%p ≠ 0 := by
    intro p hpl pl
    exact fun e => (pl.trans_le lo).ne ((Nat.prime_dvd_prime_iff_eq hpl hp).mp (Nat.dvd_iff_mod_eq_zero.mpr e))
  unfold accept
  simp only [Bool.and_eq_true,bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨nd 2 (by decide) (by decide),nd 3 (by decide) (by decide)⟩,
    nd 5 (by decide) (by decide)⟩,nd 7 (by decide) (by decide)⟩,nd 11 (by decide) (by decide)⟩,
    nd 13 (by decide) (by decide)⟩,h.1⟩,h.2.1⟩,h.2.2⟩


private theorem checked {d e a b c h i j l : ℕ}
    (ht : 3^d*11^e*31^(a+b+c+h+i+j+l) ≤ 106771) (ok : safe (coef d e)) :
    check d e a b c h i j l = true := by
  have hp : 0 < 3^d*11^e := by positivity
  have bk := (Nat.le_mul_of_pos_right _ (by positivity)).trans ht
  have d7 : d < 11 := by
    by_contra! hd
    exact (by decide : ¬3^11 ≤ 106771) ((Nat.pow_le_pow_right (by decide : 0 < 3) hd).trans
      ((Nat.le_mul_of_pos_right _ (by positivity)).trans bk))
  have e6 : e < 5 := by
    by_contra! he
    exact (by decide : ¬11^5 ≤ 106771) ((Nat.pow_le_pow_right (by decide : 0 < 11) he).trans
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans bk))
  have al : a+b+c+h+i+j+l < 5 := by
    by_contra! ha
    exact (by decide : ¬31^5 ≤ 106771) ((Nat.pow_le_pow_right (by decide : 0 < 31) ha).trans
      ((Nat.le_mul_of_pos_left _ hp).trans ht))
  exact certificate d (mem_range.mpr d7) e (mem_range.mpr e6) bk ok
    a (mem_range.mpr (by omega)) b (mem_range.mpr (by omega)) c (mem_range.mpr (by omega))
    h (mem_range.mpr (by omega)) i (mem_range.mpr (by omega)) j (mem_range.mpr (by omega)) l (mem_range.mpr (by omega)) ht

private theorem factor_size {d e a b c h i j l u t s r p q w : ℕ} :
    core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) = 2079*u*t*s*r*p*q*w*(3^d*11^e*(u^a*t^b*s^c*r^h*p^i*q^j*w^l)) := by
  unfold core; ring

private theorem bound_extra {d e a b c h i j l u t s r p q w : ℕ}
    (ul : 31 ≤ u) (ut : u+6 ≤ t) (ts : t+42 ≤ s) (sr : s+2 ≤ r)
    (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qw : q+2 ≤ w)
    (small : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21) : 3^d*11^e*31^(a+b+c+h+i+j+l) ≤ 106771 := by
  have lo : 2079*31*37*79*81*83*85*87 ≤ 2079*u*t*s*r*p*q*w :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2079) (by omega : 31 ≤ u)) (by omega : 37 ≤ t)) (by omega : 79 ≤ s)) (by omega : 81 ≤ r)) (by omega : 83 ≤ p)) (by omega : 85 ≤ q)) (by omega : 87 ≤ w))
  have he : 31^(a+b+c+h+i+j+l) ≤ u^a*t^b*s^c*r^h*p^i*q^j*w^l := by
    simp only [pow_add]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ul a) (Nat.pow_le_pow_left (by omega : 31 ≤ t) b)) (Nat.pow_le_pow_left (by omega : 31 ≤ s) c)) (Nat.pow_le_pow_left (by omega : 31 ≤ r) h)) (Nat.pow_le_pow_left (by omega : 31 ≤ p) i)) (Nat.pow_le_pow_left (by omega : 31 ≤ q) j)) (Nat.pow_le_pow_left (by omega : 31 ≤ w) l))
  rw [factor_size] at small
  have := (Nat.mul_le_mul lo (Nat.mul_le_mul_left (3^d*11^e) he)).trans_lt small
  omega

private def ruled (x y : ℕ) : Prop :=
  ∀ p ∈ Ico 83 4000, p ∣ x → ¬ p^2 ∣ x ∧ ¬ p+1 ∣ y

private instance (x y : ℕ) : Decidable (ruled x y) := by unfold ruled; infer_instance

private theorem progression {x y z : ℕ} (m g a b c d count : ℕ)
    (lt : 3*m*x < 10^21) (eq : 6*g*y = 2*(3*m*x)+z) (tiny : z = 2 ∨ z = 6 ∨ z = 26)
    (gpos : 0 < g) (pos : 0 < b) (inv : b*m = 1+a*g) (sum : c+b=g)
    (start : g*d = m*c+1) (top : 10^21 ≤ 3*m*(c+g*count))
    (check : ∀ i ∈ range count, ruled (c+g*i) (d+m*i)) : ruled x y := by
  have dz : 6 ∣ z := by
    have dl : 6 ∣ 2*(3*m*x) := ⟨m*x,by ring⟩
    exact (Nat.dvd_add_right dl).mp (eq ▸ dvd_mul_of_dvd_left (dvd_mul_right 6 g) y)
  have ez : z = 6 := by omega
  have eq' : g*y=m*x+1 := by linarith only [eq,ez]
  have eb : x+b+g*(a*x) = g*(b*y) := by
    calc
      _ = (1+a*g)*x+b := by ring
      _ = g*(b*y) := by rw [← inv, mul_left_comm g b,eq']; ring
  have dv : g ∣ x+b := by
    refine ⟨b*y-a*x, ?_⟩
    rw [Nat.mul_sub]; exact Nat.eq_sub_of_add_eq eb
  obtain ⟨j,hj⟩ := dv
  cases j with
  | zero => simp at hj; omega
  | succ i =>
    rw [mul_add, mul_one] at hj
    have hx : x = c+g*i := by omega
    have hy : y = d+m*i := by
      apply Nat.eq_of_mul_eq_mul_left gpos
      rw [eq',hx,mul_add g,start]; ring
    have bound : i < count := by
      by_contra! h
      rw [hx] at lt
      exact (not_le.mpr lt) (top.trans (Nat.mul_le_mul_left _
        (Nat.add_le_add_left (Nat.mul_le_mul_left g h) c)))
    rw [hx,hy]
    exact check _ (mem_range.mpr bound)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1700000 in
private theorem leftover {m g x y z : ℕ} (he : exceptional m g)
    (lt : m*x < 10^21) (eq : g*y = 2*(m*x)+z) (tiny : z = 2 ∨ z = 6 ∨ z = 26) : ruled x y := by
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact progression 6467865327 6474956800 5818109393 5824488463 650468337 649755934 8 lt eq tiny
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact progression 7974940743 7969177600 1505055245 1503967607 6465209993 6469885498 5 lt eq tiny
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact progression 9482016159 9463398400 2470431284 2465580639 6997817761 7011584875 3 lt eq tiny
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact progression 10235553867 10210508800 2516341964 2510184803 7700323997 7719211903 3 lt eq tiny
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact progression 12119398137 12078284800 2323369775 2315488073 9762796727 9796028362 2 lt eq tiny
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact progression 12496166991 12451840000 950676395 947304111 11504535889 11545490596 2 lt eq tiny
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact progression 13249704699 13198950400 5788935587 5766760499 7432189901 7460769112 2 lt eq tiny
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact progression 14380011261 14319616000 9238449323 9199648341 5119967659 5141561938 2 lt eq tiny
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact progression 17017393239 16934502400 7153963745 7119117159 9815385241 9863429494 1 lt eq tiny
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact progression 17394162093 17308057600 4362631433 4341035557 12967022043 13031530660 1 lt eq tiny
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact progression 17770930947 17681612800 4675976120 4652474283 13029138517 13094954827 1 lt eq tiny
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact progression 18147699801 18055168000 8530974077 8487476201 9567691799 9616725724 1 lt eq tiny
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact progression 19654775217 19549388800 16092246140 16005961553 3543427247 3562529077 1 lt eq tiny
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact progression 20785081779 20670054400 18584214911 18481367419 2188686981 2200866868 1 lt eq tiny
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact progression 21161850633 21043609600 16392395783 16300803897 4742805703 4769454850 1 lt eq tiny
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact progression 23045694903 22911385600 12312540314 12240783367 10670602233 10733154589 1 lt eq tiny
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact progression 23799232611 23658496000 2281745579 2268252491 21390243509 21517487032 0 lt eq tiny
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact progression 24929539173 24779161600 14507791142 14420278637 10358882963 10421748031 1 lt eq tiny
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact progression 25683076881 25526272000 16805710730 16703105521 8823166479 8877366151 1 lt eq tiny
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact progression 26436614589 26273382400 15993016775 15894268309 10379114091 10443597814 1 lt eq tiny
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)


private theorem residual {m g p q w i j l z : ℕ} (he : exceptional m g)
    (rp : 83 ≤ p) (pq : p+2 ≤ q) (qw : q+2 ≤ w)
    (tiny : z = 2 ∨ z = 6 ∨ z = 26)
    (lt : m*(p^(i+1)*q^(j+1)*w^(l+1)) < 10^21)
    (eq : g*(geom p (i+1)*geom q (j+1)*geom w (l+1)) = 2*(m*(p^(i+1)*q^(j+1)*w^(l+1)))+z) : False := by
  let x := p^(i+1)*q^(j+1)*w^(l+1)
  let y := geom p (i+1)*geom q (j+1)*geom w (l+1)
  change g*y = 2*(m*x)+z at eq
  have up : p < 4000 := by
    by_contra! h
    have ml : 19000000000 ≤ m := by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    have low (v e : ℕ) (hv : 4000 ≤ v) : 4000 ≤ v^(e+1) :=
      hv.trans (Nat.le_self_pow (by omega) v)
    have xx : 4000*4000*4000 ≤ x :=
      Nat.mul_le_mul (Nat.mul_le_mul (low p i h) (low q j (h.trans (by omega))))
        (low w l (h.trans (by omega)))
    exact (by decide : ¬19000000000*(4000*4000*4000) < 10^21) ((Nat.mul_le_mul ml xx).trans_lt lt)
  have hdiv : p ∣ x := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero i)) _) _
  have no := leftover he lt eq tiny
  obtain ⟨sq,succ⟩ := no p (mem_Ico.mpr ⟨rp,up⟩) hdiv
  by_cases hi : i = 0
  · apply succ
    unfold y
    rw [hi, show geom p (0+1) = p+1 by simp [geom,add_comm]]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · exact sq (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : 2 ≤ i+1)) _) _)

set_option maxHeartbeats 800000 in
private theorem no_small {d e a b c h i j l u t s r p q w : ℕ} {z : ℕ}
    (uu : u ≤ 31) (tu : t ≤ 37) (scut : s < 80) (hu : u.Prime) (ul : 31 ≤ u) (ht : t.Prime) (ut : u+6 ≤ t)
    (hs₀ : s.Prime) (ts : t+42 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (rp : r+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (hw₀ : w.Prime) (qw : q+2 ≤ w)
    (small : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21)
    (eq : coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1) = 2*(core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)) + z) (tiny : z=2 ∨ z=6 ∨ z=26) : False := by
  have ds : safe (coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)) := by
    have mul : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) = 2079*(u*t*s*r*p*q*w*(3^d*11^e*(u^a*t^b*s^c*r^h*p^i*q^j*w^l))) := by
      rw [factor_size]; ring
    rw [eq,mul]
    unfold safe
    omega
  have fu := accept_of hu (by omega) (k:=coef d e) (a:=a)
    (safe_of_dvd ds ⟨geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1),by ring⟩)
  have ft := accept_of ht (by omega) (k:=coef d e) (a:=b)
    (safe_of_dvd ds ⟨geom u (a+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1),by ring⟩)
  have fs := accept_of hs₀ (by omega) (k:=coef d e) (a:=c)
    (safe_of_dvd ds ⟨geom u (a+1)*geom t (b+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1),by ring⟩)
  have fr := accept_of hr (by omega) (k:=coef d e) (a:=h)
    (safe_of_dvd ds ⟨geom u (a+1)*geom t (b+1)*geom s (c+1)*geom p (i+1)*geom q (j+1)*geom w (l+1),by ring⟩)
  have fp := accept_of hp (by omega) (k:=coef d e) (a:=i)
    (safe_of_dvd ds ⟨geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom q (j+1)*geom w (l+1),by ring⟩)
  have fq := accept_of hq (by omega) (k:=coef d e) (a:=j)
    (safe_of_dvd ds ⟨geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom w (l+1),by ring⟩)
  have fw := accept_of hw₀ (by omega) (k:=coef d e) (a:=l)
    (safe_of_dvd ds ⟨geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1),by ring⟩)
  have ck := checked (bound_extra ul ut ts sr rp pq qw small) (safe_of_dvd ds
    ⟨geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1), by ring⟩)
  have narrowest := narrow (valid_scan ul (by omega) scut (by omega) sr rp pq qw
    fu ft fs fr fp fq fw small (by omega)) uu tu ck
  let m := core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)
  let y := coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)
  let x := p^(i+1)*q^(j+1)*w^(l+1)
  have pos : 0 < m := by
    have := hu.pos; have := ht.pos; have := hs₀.pos; have := hr.pos
    unfold m core; positivity
  have lt : m*x < 10^21 := by
    unfold m x; simpa only [mul_assoc] using small
  have dv : y ∣ 2*(m*x)+z := by
    have ort : m*x = core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) := by unfold m x; ring
    rw [ort, ← eq]
    exact ⟨geom p (i+1)*geom q (j+1)*geom w (l+1),by unfold y; ring⟩
  rcases narrowest with hh | he
  · rcases tiny with rfl|rfl|rfl
    · exact reject hh.1 pos lt dv
    · exact reject hh.2.1 pos lt dv
    · exact reject hh.2.2 pos lt dv
  · apply residual (p:=p) (i:=i) (j:=j) (l:=l) he (by omega) pq qw tiny lt
    simpa only [mul_assoc] using eq

private def allowed (z : ℕ) := z ≠ 2 ∧ z ≠ 5 ∧ z ≠ 6 ∧ z ≠ 26 ∧ z ≠ 59

private instance (z : ℕ) : Decidable (allowed z) := by unfold allowed; infer_instance

private theorem large {z : ℕ} (h : 59 < z) : allowed z := by unfold allowed; omega

private def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, z ≤ n → allowed z → ∃ T ⊆ A, ∑ x ∈ T, x = z

private theorem lift {A p n : ℕ} (ha : Covers A.properDivisors n)
    (hp : p.Prime) (hc : A.Coprime p) (gap : 4*p+59 ≤ n) (i : ℕ) :
    Covers (A*p^i).properDivisors (n*p^i) := by
  induction i with
  | zero => simpa using ha
  | succ i ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro z hi hall
    have sub : A.properDivisors ⊆ (A*p^i*p).properDivisors := by
      intro d hd
      obtain ⟨a,b⟩ := Nat.mem_properDivisors.mp hd
      exact Nat.mem_properDivisors.mpr ⟨(a.trans (dvd_mul_right ..)).trans (dvd_mul_right ..),
        b.trans_le ((Nat.le_mul_of_pos_right _ (pow_pos hp.pos i)).trans (Nat.le_mul_of_pos_right _ hp.pos))⟩
    by_cases hz : z ≤ n
    · obtain ⟨T,hT,eT⟩ := ha z hz hall
      exact ⟨T,hT.trans sub,eT⟩
    let b := (z-60)/p
    let y := 4*(b/4)
    have yt : y ≤ b ∧ b ≤ y+3 ∧ allowed y := by
      have br : b%4 + y = b := Nat.mod_add_div b 4
      have by4 : y%4 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_right ..)
      unfold allowed; omega
    have bh : b*p ≤ z-60 := Nat.div_mul_le_self _ _
    have bl : z-60 < b*p+p := Nat.lt_div_mul_add (a := z-60) hp.pos
    have yh := (Nat.mul_le_mul_right p yt.1).trans bh
    have yl := Nat.mul_le_mul_right p yt.2.1
    rw [add_mul, show 3*p = p+p+p by ring] at yl
    obtain ⟨T,hT,eT⟩ := ha (z-y*p) (by omega) (large (by omega))
    obtain ⟨U,hU,eU⟩ := ih y (Nat.le_of_mul_le_mul_right (by omega) hp.pos) yt.2.2
    have dis : Disjoint T (U.image (· * p)) := by
      refine disjoint_left.mpr ?_
      intro d hd h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact hp.coprime_iff_not_dvd.mp hc.symm
        ((dvd_mul_left ..).trans (Nat.mem_properDivisors.mp (hT hd)).1)
    refine ⟨T ∪ U.image (· * p),union_subset (hT.trans sub) ?_,?_⟩
    · intro d hd
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
      obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp (hU hx)
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dv p,Nat.mul_lt_mul_of_pos_right lt hp.pos⟩
    · rw [sum_union dis, sum_image, eT]
      · rw [← sum_mul, eU]; omega
      · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hp.pos e

private def choices : List ℕ → ℕ
  | [] => 1
  | d :: L => let bits := choices L; bits ||| (bits <<< d)

private def possible (L : List ℕ) (z : ℕ) := (choices L).testBit z

private theorem possible_sound {L : List ℕ} (hn : L.Nodup) {z : ℕ} (h : possible L z = true) :
    ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = z := by
  induction L generalizing z with
  | nil =>
    simp only [possible, choices, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨∅, empty_subset _, by simp [h]⟩
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp hn
    simp only [possible, choices, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h with h | ⟨le, h⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      exact ⟨T, ht.trans (subset_insert ..), et⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      refine ⟨insert d T, insert_subset_insert d ht, ?_⟩
      rw [sum_insert (fun hx => hd (List.mem_toFinset.mp (ht hx))), et]
      omega

private def seed : List ℕ := [1,3,7,9,11,21,33,63,77,99,231]

private theorem first : Covers (2079:ℕ).properDivisors 480 := by
  have cert : ∀ z ∈ range 481, allowed z → possible seed z = true := by decide +kernel
  intro z hz ok
  obtain ⟨T,hT,eT⟩ := possible_sound (by decide : seed.Nodup) (cert z (mem_range.mpr (by omega)) ok)
  exact ⟨T,hT.trans (by decide +kernel),eT⟩

private def reserve (p : ℕ) : List ℕ :=
  if p = 3 then [1,7,11] else [1,3,7,9,21,63]

private theorem shift {p : ℕ} (hp : p=3 ∨ p=11) :
    (reserve p).Nodup ∧ (∀ d ∈ reserve p, d ∣ 693 ∧ d < 693 ∧ ¬ p ∣ d) ∧
    (∀ r ∈ range p, ∃ j ∈ range 8, ∃ k ∈ range 8,
       j ≠ k ∧ possible (reserve p) (r+j*p) = true ∧ possible (reserve p) (r+k*p) = true) := by
  rcases hp with rfl|rfl <;> decide +kernel

private theorem repeat_base {A n p : ℕ} (hp : p=3 ∨ p=11)
    (dv : 693 ∣ A) (np : 0 < A) (nl : 480 ≤ n) (hc : Covers A.properDivisors n) :
    Covers (A*p).properDivisors (n*p) := by
  intro z hi ok
  have pp : 0 < p := by omega
  have sub : A.properDivisors ⊆ (A*p).properDivisors := by
    intro d hd
    obtain ⟨a,b⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨a.trans (dvd_mul_right ..),b.trans_le (Nat.le_mul_of_pos_right _ pp)⟩
  by_cases hz : z ≤ n
  · obtain ⟨T,hT,eT⟩ := hc z hz ok
    exact ⟨T,hT.trans sub,eT⟩
  obtain ⟨nd,rsv,sh⟩ := shift hp
  let r := z%p
  obtain ⟨j,hj,k,hk,jk,cj,ck⟩ := sh r (mem_range.mpr (Nat.mod_lt z pp))
  have yl : 43 ≤ z/p := (Nat.le_div_iff_mul_le pp).mpr (by omega)
  have yu : z/p ≤ n := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self z p).trans hi) pp
  have jb := mem_range.mp hj
  have kb := mem_range.mp hk
  obtain ⟨v,vb,c,neq⟩ : ∃ v < 8, possible (reserve p) (r+v*p) = true ∧ z/p-v ≠ 59 := by
    by_cases h : z/p-j = 59
    · exact ⟨k,kb,ck,by omega⟩
    · exact ⟨j,jb,cj,h⟩
  obtain ⟨T,hT,eT⟩ := possible_sound nd c
  let y := z/p-v
  obtain ⟨U,hU,eU⟩ := hc y (by unfold y; omega) (by unfold allowed y; omega)
  have dis : Disjoint T (U.image (· * p)) := by
    refine disjoint_left.mpr ?_
    intro d hd h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact (rsv _ (List.mem_toFinset.mp (hT hd))).2.2 (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * p),union_subset ?_ ?_,?_⟩
  · intro d hd
    obtain ⟨dd,dl,_⟩ := rsv d (List.mem_toFinset.mp (hT hd))
    exact sub (Nat.mem_properDivisors.mpr ⟨dd.trans dv,dl.trans_le (Nat.le_of_dvd np dv)⟩)
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨dve,lt⟩ := Nat.mem_properDivisors.mp (hU hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dve p,Nat.mul_lt_mul_of_pos_right lt pp⟩
  · rw [sum_union dis, sum_image, eT]
    · rw [← sum_mul,eU,add_assoc,← add_mul,show v+y=z/p by unfold y; omega,mul_comm _ p]
      exact Nat.mod_add_div z p
    · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right pp e

private theorem repeat_many {A n p : ℕ} (hp : p=3 ∨ p=11)
    (dv : 693 ∣ A) (np : 0 < A) (nl : 480 ≤ n) (hc : Covers A.properDivisors n) (i : ℕ) :
    Covers (A*p^i).properDivisors (n*p^i) := by
  have pp : 0 < p := by omega
  induction i with
  | zero => simpa using hc
  | succ i ih =>
    rw [pow_succ,← mul_assoc,← mul_assoc]
    exact repeat_base hp (dv.trans (dvd_mul_right ..)) (by positivity)
      (nl.trans (Nat.le_mul_of_pos_right _ (by positivity))) ih

private theorem core_cover (d e : ℕ) : Covers (core d e).properDivisors (480*3^d*11^e) := by
  rw [show core d e = 2079*3^d*11^e by unfold core; ring]
  have h := repeat_many (Or.inl rfl) (by decide : 693 ∣ 2079) (by decide) (le_refl 480) first d
  exact repeat_many (Or.inr rfl) ((by decide : 693 ∣ 2079).trans (dvd_mul_right ..))
    (by positivity) (Nat.le_mul_of_pos_right _ (by positivity)) h e

private theorem core_coprime (d e : ℕ) {u : ℕ} (hu : u.Prime) (ul : 31 ≤ u) : (core d e).Coprime u := by
  have step (p : ℕ) (hp : p.Prime) (pl : p < 31) : Nat.Coprime p u :=
    hp.coprime_iff_not_dvd.mpr (fun h => (pl.trans_le ul).ne ((Nat.prime_dvd_prime_iff_eq hp hu).mp h))
  exact (((step 3 (by decide) (by decide)).pow_left (d+3)).mul_left
    (step 7 (by decide) (by decide))).mul_left ((step 11 (by decide) (by decide)).pow_left (e+1))

private theorem core_sum (d e : ℕ) : (∑ x ∈ (core d e).divisors, x) = coef d e := by
  unfold core coef
  rw [((Nat.Coprime.mul_left ((by decide : Nat.Coprime 3 11).pow_left (d+3))
      (by decide : Nat.Coprime 7 11)).pow_right (e+1)).sum_divisors_mul,
    ((by decide : Nat.Coprime 3 7).pow_left (d+3)).sum_divisors_mul,
    geom_eq (by decide : Nat.Prime 11),geom_eq (by decide : Nat.Prime 3),
    show (∑ x ∈ (7:ℕ).divisors, x) = 8 by decide]

set_option maxHeartbeats 800000 in
private theorem limits {u t s r p q w : ℕ} (ul : 31 ≤ u)
    (ut : u+6 ≤ t) (ts : t+42 ≤ s) (sr : s+2 ≤ r) (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qw : q+2 ≤ w)
    (hs : 2079*u*t*s*r*p*q*w < 10^21) :
    t ≤ 610 ∧ s ≤ 1100 ∧ r ≤ 2400 ∧ p ≤ 9000 ∧ q ≤ 130000 ∧ w ≤ 320000000 := by
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 2079*31*610*610*610*610*610*610)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2079) (by omega : 31 ≤ u)) (by omega : 610 ≤ t)) (by omega : 610 ≤ s)) (by omega : 610 ≤ r)) (by omega : 610 ≤ p)) (by omega : 610 ≤ q)) (by omega : 610 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 2079*31*37*1100*1100*1100*1100*1100)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2079) (by omega : 31 ≤ u)) (by omega : 37 ≤ t)) (by omega : 1100 ≤ s)) (by omega : 1100 ≤ r)) (by omega : 1100 ≤ p)) (by omega : 1100 ≤ q)) (by omega : 1100 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 2079*31*37*43*2400*2400*2400*2400)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2079) (by omega : 31 ≤ u)) (by omega : 37 ≤ t)) (by omega : 43 ≤ s)) (by omega : 2400 ≤ r)) (by omega : 2400 ≤ p)) (by omega : 2400 ≤ q)) (by omega : 2400 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 2079*31*37*43*45*9000*9000*9000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2079) (by omega : 31 ≤ u)) (by omega : 37 ≤ t)) (by omega : 43 ≤ s)) (by omega : 45 ≤ r)) (by omega : 9000 ≤ p)) (by omega : 9000 ≤ q)) (by omega : 9000 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 2079*31*37*43*45*47*130000*130000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2079) (by omega : 31 ≤ u)) (by omega : 37 ≤ t)) (by omega : 43 ≤ s)) (by omega : 45 ≤ r)) (by omega : 47 ≤ p)) (by omega : 130000 ≤ q)) (by omega : 130000 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 2079*31*37*43*45*47*49*320000000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2079) (by omega : 31 ≤ u)) (by omega : 37 ≤ t)) (by omega : 43 ≤ s)) (by omega : 45 ≤ r)) (by omega : 47 ≤ p)) (by omega : 49 ≤ q)) (by omega : 320000000 ≤ w)))

private theorem first_power {p i : ℕ} (hp : p.Prime) : p ≤ p^(i+1) := by
  simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ i+1)

set_option maxHeartbeats 900000 in
private theorem scale {d e a b c h i j l u t s r p q w : ℕ}
    (low : u ≤ 31) (hu : u.Prime) (ul : 31 ≤ u) (ht : t.Prime) (ut : u+6 ≤ t)
    (hs₀ : s.Prime) (ts : t+42 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (rp : r+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (hw₀ : w.Prime) (qw : q+2 ≤ w)
    (hs : 2079*u*t*s*r*p*q*w < 10^21) :
    Covers (core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)).properDivisors
      (480*3^d*11^e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)) := by
  obtain ⟨tu,su,ru,pu,qu,wu⟩ := limits ul ut ts sr rp pq qw hs
  have h₀ := core_cover d e
  have cu := (core_coprime d e hu (by omega))
  have ct := (coprime_step hu ht (by omega) (core_coprime d e ht (by omega)) (a+1))
  have cs := (coprime_step ht hs₀ (by omega) (coprime_step hu hs₀ (by omega) (core_coprime d e hs₀ (by omega)) (a+1)) (b+1))
  have cr := (coprime_step hs₀ hr (by omega) (coprime_step ht hr (by omega) (coprime_step hu hr (by omega) (core_coprime d e hr (by omega)) (a+1)) (b+1)) (c+1))
  have cp := (coprime_step hr hp (by omega) (coprime_step hs₀ hp (by omega) (coprime_step ht hp (by omega) (coprime_step hu hp (by omega) (core_coprime d e hp (by omega)) (a+1)) (b+1)) (c+1)) (h+1))
  have cq := (coprime_step hp hq (by omega) (coprime_step hr hq (by omega) (coprime_step hs₀ hq (by omega) (coprime_step ht hq (by omega) (coprime_step hu hq (by omega) (core_coprime d e hq (by omega)) (a+1)) (b+1)) (c+1)) (h+1)) (i+1))
  have cw := (coprime_step hq hw₀ (by omega) (coprime_step hp hw₀ (by omega) (coprime_step hr hw₀ (by omega) (coprime_step hs₀ hw₀ (by omega) (coprime_step ht hw₀ (by omega) (coprime_step hu hw₀ (by omega) (core_coprime d e hw₀ (by omega)) (a+1)) (b+1)) (c+1)) (h+1)) (i+1)) (j+1))
  have lm₀ : 480 ≤ 480*3^d*11^e := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 3^d)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))
  have h1 := lift h₀ hu cu (by omega) (a+1)
  have lm1 := Nat.mul_le_mul lm₀ ((by omega : 31 ≤ u).trans (first_power (i:=a) hu))
  have h2 := lift h1 ht ct (by omega) (b+1)
  have lm2 := Nat.mul_le_mul lm1 ((by omega : 37 ≤ t).trans (first_power (i:=b) ht))
  have h3 := lift h2 hs₀ cs (by omega) (c+1)
  have lm3 := Nat.mul_le_mul lm2 ((by omega : 43 ≤ s).trans (first_power (i:=c) hs₀))
  have h4 := lift h3 hr cr (by omega) (h+1)
  have lm4 := Nat.mul_le_mul lm3 ((by omega : 45 ≤ r).trans (first_power (i:=h) hr))
  have h5 := lift h4 hp cp (by omega) (i+1)
  have lm5 := Nat.mul_le_mul lm4 ((by omega : 47 ≤ p).trans (first_power (i:=i) hp))
  have h6 := lift h5 hq cq (by omega) (j+1)
  have lm6 := Nat.mul_le_mul lm5 ((by omega : 49 ≤ q).trans (first_power (i:=j) hq))
  have h7 := lift h6 hw₀ cw (by omega) (l+1)
  exact h7

set_option maxHeartbeats 900000 in
private theorem not_weird {d e a b c h i j l u t s r p q w : ℕ}
    (uu : u ≤ 31) (tu : t ≤ 37) (scut : s < 80) (hu : u.Prime) (ul : 31 ≤ u) (ht : t.Prime) (ut : u+6 ≤ t)
    (hs₀ : s.Prime) (ts : t+42 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (rp : r+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (hw₀ : w.Prime) (qw : q+2 ≤ w)
    (hs : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21)
    (hw : Nat.Weird (core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)))
    (hd : ∀ x ∈ (core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)).properDivisors, x.Deficient) : False := by
  let n := core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)
  have u₀ := hu.pos
  have t₀ := ht.pos
  have s₀ := hs₀.pos
  have r₀ := hr.pos
  have p₀ := hp.pos
  have q₀ := hq.pos
  have w₀ := hw₀.pos
  have dv : 2079*u*t*s*r*p*q*w ∣ n := by
    unfold n
    rw [factor_size]; exact dvd_mul_right ..
  have le := Nat.le_of_dvd hw.pos dv
  have cu := (core_coprime d e hu (by omega))
  have ct := (coprime_step hu ht (by omega) (core_coprime d e ht (by omega)) (a+1))
  have cs := (coprime_step ht hs₀ (by omega) (coprime_step hu hs₀ (by omega) (core_coprime d e hs₀ (by omega)) (a+1)) (b+1))
  have cr := (coprime_step hs₀ hr (by omega) (coprime_step ht hr (by omega) (coprime_step hu hr (by omega) (core_coprime d e hr (by omega)) (a+1)) (b+1)) (c+1))
  have cp := (coprime_step hr hp (by omega) (coprime_step hs₀ hp (by omega) (coprime_step ht hp (by omega) (coprime_step hu hp (by omega) (core_coprime d e hp (by omega)) (a+1)) (b+1)) (c+1)) (h+1))
  have cq := (coprime_step hp hq (by omega) (coprime_step hr hq (by omega) (coprime_step hs₀ hq (by omega) (coprime_step ht hq (by omega) (coprime_step hu hq (by omega) (core_coprime d e hq (by omega)) (a+1)) (b+1)) (c+1)) (h+1)) (i+1))
  have cw := (coprime_step hq hw₀ (by omega) (coprime_step hp hw₀ (by omega) (coprime_step hr hw₀ (by omega) (coprime_step hs₀ hw₀ (by omega) (coprime_step ht hw₀ (by omega) (coprime_step hu hw₀ (by omega) (core_coprime d e hw₀ (by omega)) (a+1)) (b+1)) (c+1)) (h+1)) (i+1)) (j+1))
  have fact : ∑ x ∈ n.divisors, x =
      coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1) := by
    unfold n
    rw [(cw.pow_right (l+1)).sum_divisors_mul,
        (cq.pow_right (j+1)).sum_divisors_mul,
        (cp.pow_right (i+1)).sum_divisors_mul,
        (cr.pow_right (h+1)).sum_divisors_mul,
        (cs.pow_right (c+1)).sum_divisors_mul,
        (ct.pow_right (b+1)).sum_divisors_mul,
        (cu.pow_right (a+1)).sum_divisors_mul,
        geom_eq hu, geom_eq ht, geom_eq hs₀, geom_eq hr, geom_eq hp, geom_eq hq, geom_eq hw₀,core_sum]
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n+z+1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n+(z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have cov := scale (a:=a) (b:=b) (c:=c) (h:=h) (i:=i) (j:=j) (l:=l) (d:=d) (e:=e)
    uu hu ul ht ut hs₀ ts hr sr hp rp hq pq hw₀ qw (le.trans_lt hs)
  have bound : z+1 ≤ 480*3^d*11^e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) := by
    have pos : 0 < core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1) := by unfold core; positivity
    have ub := upper pos hw₀ cw hd excess
    unfold core at ub
    refine ub.trans ?_
    calc
      _ = (2*2079)*(3^d*11^e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^l) := by ring
      _ ≤ (480*w)*(3^d*11^e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^l) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have ok : allowed (z+1) := by
    have ev : 2 ∣ ∑ x ∈ n.divisors, x := by
      rw [fact]; unfold coef
      iterate 8 apply dvd_mul_of_dvd_left
      exact dvd_mul_of_dvd_right (by decide : 2 ∣ 8) _
    rw [excess] at ev
    by_contra bad
    have tiny : z+1=2 ∨ z+1=6 ∨ z+1=26 := by unfold allowed at bad;omega
    exact no_small uu tu scut hu ul ht ut hs₀ ts hr sr hp rp hq pq hw₀ qw hs (fact.symm.trans excess) tiny
  obtain ⟨T,hT,eT⟩ := cov (z+1) bound ok
  apply hw.2
  refine ⟨hw.pos,n.properDivisors \ T, sdiff_subset, ?_⟩
  have hh := sum_sdiff (f := fun x => x) hT
  change ∑ x ∈ n.properDivisors \ T, x = n
  change (∑ x ∈ n.properDivisors \ T, x) + ∑ x ∈ T, x = ∑ x ∈ n.properDivisors, x at hh
  omega

private def Fits (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private theorem fixed_slot {p t : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,t,true) :: L) xs) :
    ∃ ys, xs = (p,t) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  exact ⟨ys, by rw [show p = q from hf.2.1, show t = i from hf.2.2.2 rfl], hr⟩

private theorem free_slot {p t : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,t,false) :: L) xs) :
    ∃ e ys, xs = (p,e+t) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hi : t ≤ i := hf.2.2.1
  exact ⟨i-t, ys, by rw [show p = q from hf.2.1, Nat.sub_add_cancel hi], hr⟩

private def after (ys : List (ℕ × ℕ)) (cutoff : ℕ) :=
  ys.foldr (fun x rest k =>
    k ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
    (fun _ : ℕ => True) cutoff

private def excludes (zs : List (ℕ × ℕ)) :=
  ((∀ x ∈ zs, x.1.Prime) ∧ zs.Pairwise (fun x y => x.1 < y.1)) →
  let n := (zs.map fun (p,e) => p ^ e).prod
  n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private def closes (ss : List (ℕ × ℕ × Bool)) (k a : ℕ) :=
  ∀ xs ys : List (ℕ × ℕ), List.Forall₂ Fits ss xs ∧ after ys k ∧ ys.length = a → excludes (xs ++ ys)

end OMA.OddWeird2079At313779

open OMA.OddWeird2079At313779

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  change closes [(3,3,false),(7,1,true),(11,1,false),(31,1,false),(37,1,false),(79,1,false)] 81 4
  rintro xs ys ⟨hx,hy,hlen⟩
  obtain ⟨⟨r,h⟩,ys,rfl,len₁⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨p,i⟩,ys,rfl,len⟩ := List.length_eq_succ_iff.mp len₁
  obtain ⟨⟨q,j⟩,⟨w,l⟩,rfl⟩ := List.length_eq_two.mp len
  simp only [after, List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨sr, _, hr, _, hh,
      rp, _, hp, _, hi, pq, _, hq, _, hj, qw, _, hw₀, _, hl, _⟩ := hy
  obtain ⟨d,_,rfl,hx₁⟩ := free_slot hx
  obtain ⟨_,rfl,hx₂⟩ := fixed_slot hx₁
  obtain ⟨e,_,rfl,hx₃⟩ := free_slot hx₂
  obtain ⟨a,_,rfl,hx₄⟩ := free_slot hx₃
  obtain ⟨b,_,rfl,hx₅⟩ := free_slot hx₄
  obtain ⟨c,_,rfl,hx₆⟩ := free_slot hx₅
  obtain rfl := List.forall₂_nil_left_iff.mp hx₆
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  unfold excludes
  intro _
  dsimp only
  intro hs hw hd
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← mul_assoc] at hs hw hd
  exact not_weird (u:=31) (t:=37) (s:=79) le_rfl le_rfl (by decide) (by decide) le_rfl (by decide) le_rfl
    (by decide) le_rfl hr sr hp rp hq pq hw₀ qw (d:=d) (e:=e) (a:=a) (b:=b) (c:=c) (h:=h)
    (i:=i) (j:=j) (l:=l) hs hw hd
