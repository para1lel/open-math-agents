import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib.Tactic

/- The proper divisors of 693 cover the interval up to 480 except for
2, 5, 6, 26, 59. For extra factors of 7 or 11 there are two small residue
representatives in every class, so we can avoid the gap at 59. For each
larger prime round the quotient down to a multiple of four. Deleting
the largest prime bounds the excess by the lifted interval.

Parity and the 13 factor in σ(9) leave just 2 and 6. In these cases σ(n)
is divisible by none of 7, 11 and 9. Using these restrictions, compute
lower bounds for the ordered primes for each possible exponent pattern.
After 29 and 37 the two supplied upper cutoffs restrict the next prime
to less than 63, or less than 53 when 7 repeats. Raise the two following
lower bounds until size or deficiency excludes every further choice.
For each of the 236 residual prefixes m a modular multiplier applied to
σ(m) ∣ 2mx+z excludes both excesses for the entire residual range of x. -/

namespace OMA.OddWeird693At2937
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

private theorem geom_le {p c : ℕ} (cp : c ≤ p) (cp0 : 1 ≤ c) (i : ℕ) :
    geom p i * (c-1) ≤ p^i*c := by
  induction i with
  | zero => simp [geom]
  | succ i ih =>
    rw [geom, add_mul]
    have h : geom p i * (c-1) ≤ p^(i+1) := ih.trans (by rw [pow_succ]; exact Nat.mul_le_mul_left _ cp)
    calc
      _ ≤ p^(i+1)*1 + p^(i+1)*(c-1) := Nat.add_le_add_right (by simpa using h) _
      _ = p^(i+1)*c := by rw [← mul_add, show 1+(c-1)=c by omega]

private theorem mul_bound {x n d m y a b c : ℕ} (h : x*d ≤ n*m) (r : y*b ≤ a*c) :
    x*y*(d*b) ≤ n*a*(m*c) := by
  rw [mul_mul_mul_comm x, mul_mul_mul_comm n]
  exact Nat.mul_le_mul h r


private theorem coprime_step {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (cm : m.Coprime q) (i : ℕ) : (m*p^i).Coprime q := by
  refine cm.mul_left (Nat.Coprime.pow_left i (hp.coprime_iff_not_dvd.mpr ?_))
  exact fun h => (ne_of_lt pq) ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

private def core (d e : ℕ) := 3^2*7^(d+1)*11^(e+1)
private def coef (d e : ℕ) := 13*geom 7 (d+1)*geom 11 (e+1)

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
  let u := F k a (max 29 z₁)
  let t := F k b (max 37 z₂)
  let s := F k c (max 43 z₃)
  let r := F k h (max (s+1) z₄)
  let p := F k i (r+1)
  let q := F k j (p+1)
  let w := F k l (q+1)
  let n := core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)
  let g := coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)
  ⟨u,t,s,r,decide (s < (if d = 0 then 63 else 53) ∧ n < 10^21 ∧ 2*n < g)⟩

private def scan := scanWith floorAt

private def mult (m : ℕ) :=
  if m < 146481079082877 then
    if m < 9256822717527 then
      if m < 5907620528271 then
        if m < 3763169339391 then
          if m < 2905738350669 then
            match m with
            | 88132399047 => 433202432
            | 96024852693 => 853663616
            | 103917306339 => 20794986337
            | 135487120923 => 14656625209
            | 167056935507 => 27830885777
            | 2744485127307 => 305505408000
            | 2837518521453 => 315688921600
            | _ => 0
          else
            match m with
            | 2905738350669 => 426831808
            | 3116618703891 => 346239462400
            | 3191548680243 => 426215296
            | 3395718886329 => 10183513600
            | 3477359009817 => 31076109376
            | 3561991335441 => 394611152000
            | 3674819068767 => 407340544000
            | _ => 0
        else
          if m < 4698186404373 then
            match m with
            | 3763169339391 => 33595793920
            | 3912351138927 => 432799328000
            | 4044973211433 => 17478658891
            | 4262710942413 => 12729392000
            | 4407209618427 => 39461115200
            | 4578938523621 => 776082959879
            | 4613070745899 => 509175680000
            | _ => 0
          else
            match m with
            | 4698186404373 => 519359193600
            | 4769446025421 => 606240892943
            | 4791219798519 => 529542707200
            | 4906410657687 => 43674532096
            | 5029325919387 => 24741448576
            | 5256386769249 => 580460275200
            | 5479713315153 => 48755207488
            | 5897723358681 => 649198992000
            | _ => 0
      else
        if m < 7478703623853 then
          if m < 6598442965653 then
            match m with
            | 5907620528271 => 651744870400
            | 5930100710919 => 884996476197
            | 6014509959843 => 661928384000
            | 6049651975983 => 53753270272
            | 6097646184399 => 670838958400
            | 6218391653397 => 1424307407799
            | 6372787499001 => 702662438400
            | _ => 0
          else
            match m with
            | 6598442965653 => 725575344000
            | 6630976471581 => 581531694815
            | 6822118998387 => 749761188800
            | 6930987863877 => 763763520000
            | 7024021258023 => 773947033600
            | 7192893294279 => 63832008448
            | 7303121440461 => 804497574400
            | 7415949173787 => 814681088000
            | _ => 0
        else
          if m < 8700601786569 then
            match m with
            | 7478703623853 => 66351692992
            | 7582221622899 => 835048115200
            | 7667337281373 => 352253081311
            | 7731650293983 => 1102906675037
            | 7999882179597 => 878328048000
            | 8047388593629 => 30550540800
            | 8271064626363 => 907605649600
            | _ => 0
          else
            match m with
            | 8700601786569 => 954704400000
            | 8817388387731 => 967433792000
            | 8884689140943 => 977617305600
            | 8977722535089 => 987800819200
            | 8995537440351 => 986527880000
            | 9061852194549 => 2768641135447
            | 9116282909349 => 2263572295047
            | 9167748191217 => 1005621968000
            | _ => 0
    else
      if m < 82288037122137 then
        if m < 11269907012133 then
          if m < 10419354221661 then
            match m with
            | 9256822717527 => 1018351360000
            | 9478519316343 => 1487879227221
            | 9518107994703 => 1043810144000
            | 9533199877047 => 2353300598293
            | 9815023082403 => 1079452441600
            | 9840755723337 => 859835079019
            | 10102041000513 => 38188176000
            | _ => 0
          else
            match m with
            | 10419354221661 => 355910630623
            | 10444483068327 => 39461115200
            | 10559290235571 => 1160920550400
            | 10652323629717 => 1171104064000
            | 10664020284687 => 866404864
            | 11117490600447 => 1222021632000
            | 11153120410971 => 1222021632000
            | _ => 0
        else
          if m < 20213889196347 then
            match m with
            | 11269907012133 => 1234751024000
            | 11531192289309 => 1262755686400
            | 11619007175853 => 1707327232
            | 12573994067019 => 68293089280
            | 13418486607141 => 3206059229319
            | 16393941631683 => 88781016064
            | 16796456767629 => 5019370942671
            | _ => 0
          else
            match m with
            | 20213889196347 => 109268942848
            | 24033836761011 => 129756869632
            | 24988823652177 => 134878851328
            | 25943810543343 => 140000833024
            | 30718744999173 => 165610741504
            | 74119347598527 => 14270811250877
            | 79590068691903 => 8869840345600
            | 80756901114813 => 717960503936
            | _ => 0
      else
        if m < 127809078934383 then
          if m < 107969212774269 then
            match m with
            | 82288037122137 => 1100651757499
            | 86009372887977 => 9638695622400
            | 87394454631099 => 6050413394777
            | 90381942412839 => 450111301120
            | 98475847703541 => 886984034560
            | 103297748727789 => 31868613895727
            | 106569752994243 => 28604611273921
            | _ => 0
          else
            match m with
            | 107969212774269 => 12048369528000
            | 111629186088651 => 12449981845600
            | 113458183028883 => 562639126400
            | 113944668696243 => 11917800235889
            | 117304223131557 => 1744181291840
            | 120653254295343 => 593487331840
            | 122609106031797 => 13654818798400
            | 123618617329977 => 1108730043200
            | _ => 0
        else
          if m < 136247405726817 then
            match m with
            | 127809078934383 => 3437063133920
            | 128990800983429 => 388246456000
            | 131458023336717 => 1169519153920
            | 133363370508291 => 19730557600
            | 133589025974943 => 401612317600
            | 133779051631071 => 30754546918493
            | 134479771238043 => 15275270400000
            | _ => 0
          else
            match m with
            | 136247405726817 => 15078728587520
            | 138313934737209 => 101618886350089
            | 138945374157051 => 21112755566233
            | 139038407551197 => 15784446080000
            | 140494882761387 => 13215847407625
            | 142262792378091 => 30089905429833
            | 142381179182781 => 21341590400
            | 144568945918089 => 16064492704000
            | _ => 0
  else
    if m < 321726302145171 then
      if m < 217281471461901 then
        if m < 176831739347571 then
          if m < 166390225430121 then
            match m with
            | 146481079082877 => 1320037950400
            | 152435216308221 => 16852696656640
            | 152714316490659 => 17311973120000
            | 156385885331907 => 21310764800
            | 159598787657463 => 1436511887200
            | 161924622511113 => 18029910828800
            | 165817626207849 => 1487033828384
            | _ => 0
          else
            match m with
            | 166390225430121 => 509175680000
            | 170390591481033 => 1553805468800
            | 171033977401749 => 18848410734400
            | 171320995319859 => 9077230043377
            | 172716496232049 => 1552985824000
            | 173088629808633 => 19262115974400
            | 174420788835447 => 15450575668949
            | _ => 0
        else
          if m < 188488625690673 then
            match m with
            | 176831739347571 => 21610987877553
            | 180066134369583 => 20367027200000
            | 180333357948513 => 106238073390497
            | 184395297630159 => 1679789696000
            | 184810837471029 => 20400632794880
            | 184828652376291 => 20482228197600
            | 185481868543587 => 43153518379489
            | _ => 0
          else
            match m with
            | 188488625690673 => 20883840515200
            | 191354846003937 => 21065870820800
            | 197841450953223 => 16487282337861
            | 200998648052433 => 22174600864000
            | 203696616482667 => 44993554141129
            | 206788492262583 => 22891902103200
            | 210157488791019 => 45292843139337
            | 215062526039823 => 46438714816461
            | _ => 0
      else
        if m < 247050178154703 then
          if m < 231996583208313 then
            match m with
            | 217281471461901 => 24077644968000
            | 220814761005531 => 660018975200
            | 222352781159817 => 117338726688953
            | 225187330530393 => 2018881571200
            | 228700944709083 => 70949725747961
            | 230211133814277 => 25967959680000
            | 230828717196693 => 5311497550071
            | _ => 0
          else
            match m with
            | 231996583208313 => 25500790993600
            | 232408305463257 => 25703188326400
            | 234490669944993 => 26034152518400
            | 234769770127431 => 26477135360000
            | 239860874164527 => 19093282704429
            | 240128311897089 => 2147191178912
            | 240414122226663 => 2183726604800
            | 246743365897413 => 27287997630400
            | _ => 0
        else
          if m < 272171174008041 then
            match m with
            | 247050178154703 => 737668266400
            | 247887478702017 => 27510761990400
            | 250708172035167 => 27711249914400
            | 251499945602367 => 2253738853600
            | 252317451810501 => 27718251080000
            | 257562951693201 => 29023013760000
            | 268839786724047 => 802588165600
            | _ => 0
          else
            match m with
            | 272171174008041 => 60477290716683
            | 277658164828737 => 2484777318400
            | 289473405885279 => 32587243520000
            | 290936207550681 => 32103526624000
            | 294360628228821 => 32542690648000
            | 304338954609459 => 6053294182417
            | 311177898796149 => 34388452488000
            | 320453526135897 => 35504820166400
            | _ => 0
    else
      if m < 478212429966579 then
        if m < 379321890857217 then
          if m < 354856087630737 then
            match m with
            | 321726302145171 => 35534734237600
            | 327940656853887 => 1612379451904
            | 328157893405881 => 2928293387552
            | 332082700404147 => 36966382003200
            | 343339741095813 => 38198594736640
            | 347965678162179 => 38313560511200
            | 351594340430949 => 52073480576
            | _ => 0
          else
            match m with
            | 354856087630737 => 33607014331219
            | 357308476870653 => 3177335978752
            | 368458757515233 => 40790063724800
            | 371956417248339 => 40931996445600
            | 377110863170811 => 41895232936960
            | 377317270092609 => 3364198813664
            | 378400477009401 => 102106132432091
            | _ => 0
        else
          if m < 420760440187857 then
            match m with
            | 379321890857217 => 41734584611200
            | 386177390309403 => 51998266112
            | 386676296887419 => 99008237545497
            | 395626339321983 => 1945078919680
            | 402271447702509 => 44381025208000
            | 410881985245809 => 1232212733440
            | 415907767963611 => 8779941619673
            | _ => 0
          else
            match m with
            | 420760440187857 => 3791285343872
            | 431000951588361 => 47748243420800
            | 437675602759857 => 48407331897600
            | 444653107320807 => 49288509337600
            | 455343490066311 => 4098686858240
            | 462533333902101 => 50987579656000
            | 473394487810167 => 52369041171200
            | 474516826841673 => 52460370310400
            | _ => 0
      else
        if m < 615862264624299 then
          if m < 549422565166629 then
            match m with
            | 478212429966579 => 64906986761457
            | 485925195330729 => 4326718309472
            | 489441758583393 => 26357247585251
            | 493495639247457 => 54547990598400
            | 511716440000997 => 4550027073280
            | 515788024031973 => 1540265916800
            | 533272363829667 => 4774824342080
            | _ => 0
          else
            match m with
            | 549422565166629 => 60509164872000
            | 554051561358141 => 3022822864256
            | 558181560253779 => 61610636672000
            | 568047058901091 => 62526137034400
            | 568480554929133 => 62842849405440
            | 577102969075941 => 128004158710983
            | 595670059226781 => 65575462888000
            | 608548436245827 => 3018456726272
            | _ => 0
        else
          if m < 1094701197323349 then
            match m with
            | 615862264624299 => 120278545545097
            | 663045311133513 => 5948135313536
            | 802348153061301 => 4364782068608
            | 941358398666301 => 106965080976000
            | 973268852858379 => 110530583675200
            | 996668254279467 => 149444486776
            | 1069000215434613 => 121227091772800
            | _ => 0
          else
            match m with
            | 1094701197323349 => 149228630512
            | 1164731578010847 => 3565502699200
            | 2308111992065187 => 257235553536000
            | 2386353076541973 => 265810071987200
            | 2443725952912629 => 358980251968
            | 2494271813751333 => 279843462903680
            | 3131107170453801 => 349804328629600
            | 4042440525734919 => 12249175686800
            | _ => 0

private def blocks (m s c z : ℕ) : Prop :=
  0 < (c*z)%s ∧ (c*(2*m))%s * (10^21/m) + (c*z)%s < s

private instance (m s c z : ℕ) : Decidable (blocks m s c z) := by unfold blocks; infer_instance

private def impossible (d e a b c h u t s r : ℕ) : Prop :=
  let m := core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)
  let g := coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)
  blocks m g (mult m) 2 ∧ blocks m g (mult m) 6

private instance (d e a b c h u t s r : ℕ) : Decidable (impossible d e a b c h u t s r) := by
  unfold impossible; dsimp only; infer_instance

private def sweep (get : ℕ → View) (proj : View → ℕ) (ok : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => false
  | fuel+1 =>
    let y := get lo
    !(y.live && decide (y.u ≤ 29 ∧ y.t ≤ 37)) || (ok (proj y) && sweep get proj ok (proj y+1) fuel)

private def check (d e a b c h i j l : ℕ) : Bool :=
  let f := scan d e a b c h i j l
  let last := fun u t s r => decide (impossible d e a b c h u t s r)
  let level₃ := fun u t s => sweep (f u t s) View.r (last u t s) 0 23
  let level₂ := fun u t => sweep (fun z => f u t z 0) View.s (level₃ u t) 0 5
  let level₁ := fun u => sweep (fun z => f u z 0 0) View.t (level₂ u) 0 2
  sweep (fun z => f z 0 0 0) View.u level₁ 0 2

private def feasible (d e : ℕ) : Prop :=
  coef d e % 7 ≠ 0 ∧ coef d e % 11 ≠ 0 ∧ coef d e % 9 ≠ 0

private instance (d e : ℕ) : Decidable (feasible d e) := by unfold feasible; infer_instance

private def tails (d e : ℕ) : Prop :=
  ∀ a ∈ range 5, ∀ b ∈ range (5-a), ∀ c ∈ range (5-a-b), ∀ h ∈ range (5-a-b-c),
  ∀ i ∈ range (5-a-b-c-h), ∀ j ∈ range (5-a-b-c-h-i), ∀ l ∈ range (5-a-b-c-h-i-j),
    7^d*11^e*29^(a+b+c+h+i+j+l) ≤ 5917277 → check d e a b c h i j l = true

private instance (d e : ℕ) : Decidable (tails d e) := by unfold tails; infer_instance

set_option maxRecDepth 4096 in
private theorem certificate : ∀ d ∈ range 9, ∀ e ∈ range 7,
    7^d*11^e ≤ 5917277 → feasible d e → tails d e := by decide +kernel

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
    (ul : 29 ≤ u) (tl : 37 ≤ t) (scut : s < (if d = 0 then 63 else 53)) (ts : 43 ≤ s) (sr : s+2 ≤ r)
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
  let u₁ := F k a (max 29 z₁)
  have hu : u₁ ≤ u := loF (k:=k) (a:=a) (x:=(max 29 z₁)) (max_le ul zu) fu
  have u₀ : 0 < u₁ := posF (k:=k) (a:=a) (p:=(max 29 z₁)) (lt_of_lt_of_le (by decide : 0 < 29) (le_max_left _ _))
  let t₁ := F k b (max 37 z₂)
  have ht : t₁ ≤ t := loF (k:=k) (a:=b) (x:=(max 37 z₂)) (max_le tl zt) ft
  have t₀ : 0 < t₁ := posF (k:=k) (a:=b) (p:=(max 37 z₂)) (lt_of_lt_of_le (by decide : 0 < 37) (le_max_left _ _))
  let s₁ := F k c (max 43 z₃)
  have hs : s₁ ≤ s := loF (k:=k) (a:=c) (x:=(max 43 z₃)) (max_le ts zs) fs
  have s₀ : 0 < s₁ := posF (k:=k) (a:=c) (p:=(max 43 z₃)) (lt_of_lt_of_le (by decide : 0 < 43) (le_max_left _ _))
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
    (ul : 29 ≤ u) (tl : 37 ≤ t) (scut : s < (if d = 0 then 63 else 53)) (ts : 43 ≤ s) (sr : s+2 ≤ r)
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
    (h : ∀ z ≤ x, (get z).live = true ∧ ((get z).u ≤ 29 ∧ (get z).t ≤ 37) ∧ proj (get z) ≤ x)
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
    (ok : eligible d e a b c h i j l u t s r) (uu : u ≤ 29) (tu : t ≤ 37)
    (hc : check d e a b c h i j l = true) : impossible d e a b c h u t s r := by
  let f := scan d e a b c h i j l
  let last := fun u t s r => decide (impossible d e a b c h u t s r)
  let level₃ := fun u t s => sweep (f u t s) View.r (last u t s) 0 23
  let level₂ := fun u t => sweep (fun z => f u t z 0) View.s (level₃ u t) 0 5
  let level₁ := fun u => sweep (fun z => f u z 0 0) View.t (level₂ u) 0 2
  change sweep (fun z => f z 0 0 0) View.u level₁ 0 2 = true at hc
  have cu := hit (x:=u) (fun z hz => by
    have hy := ok z 0 0 0 hz (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    exact ⟨hy.1,⟨hy.2.1.trans uu,hy.2.2.1.trans tu⟩,hy.2.1⟩) (Nat.zero_le _) hc
  change sweep (fun z => f u z 0 0) View.t (level₂ u) 0 2 = true at cu
  have ct := hit (x:=t) (fun z hz => by
    have hy := ok u z 0 0 (le_refl _) hz (Nat.zero_le _) (Nat.zero_le _)
    exact ⟨hy.1,⟨hy.2.1.trans uu,hy.2.2.1.trans tu⟩,hy.2.2.1⟩) (Nat.zero_le _) cu
  change sweep (fun z => f u t z 0) View.s (level₃ u t) 0 5 = true at ct
  have cs := hit (x:=s) (fun z hz => by
    have hy := ok u t z 0 (le_refl _) (le_refl _) hz (Nat.zero_le _)
    exact ⟨hy.1,⟨hy.2.1.trans uu,hy.2.2.1.trans tu⟩,hy.2.2.2.1⟩) (Nat.zero_le _) ct
  change sweep (f u t s) View.r (last u t s) 0 23 = true at cs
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

private theorem accept_of {k a x : ℕ} (hp : x.Prime) (lo : 29 ≤ x)
    (h : safe (k*geom x (a+1))) : accept k a x = true := by
  have nd : ∀ p : ℕ, p.Prime → p < 29 → x%p ≠ 0 := by
    intro p hpl pl
    exact fun e => (pl.trans_le lo).ne ((Nat.prime_dvd_prime_iff_eq hpl hp).mp (Nat.dvd_iff_mod_eq_zero.mpr e))
  unfold accept
  simp only [Bool.and_eq_true,bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨nd 2 (by decide) (by decide),nd 3 (by decide) (by decide)⟩,
    nd 5 (by decide) (by decide)⟩,nd 7 (by decide) (by decide)⟩,nd 11 (by decide) (by decide)⟩,
    nd 13 (by decide) (by decide)⟩,h.1⟩,h.2.1⟩,h.2.2⟩

private theorem checked {d e a b c h i j l : ℕ}
    (ht : 7^d*11^e*29^(a+b+c+h+i+j+l) ≤ 5917277) (ok : safe (coef d e)) :
    check d e a b c h i j l = true := by
  have hp : 0 < 7^d*11^e := by positivity
  have bk := (Nat.le_mul_of_pos_right _ (by positivity)).trans ht
  have d7 : d < 9 := by
    by_contra! hd
    exact (by decide : ¬7^9 ≤ 5917277) ((Nat.pow_le_pow_right (by decide : 0 < 7) hd).trans
      ((Nat.le_mul_of_pos_right _ (by positivity)).trans bk))
  have e6 : e < 7 := by
    by_contra! he
    exact (by decide : ¬11^7 ≤ 5917277) ((Nat.pow_le_pow_right (by decide : 0 < 11) he).trans
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans bk))
  have al : a+b+c+h+i+j+l < 5 := by
    by_contra! ha
    exact (by decide : ¬29^5 ≤ 5917277) ((Nat.pow_le_pow_right (by decide : 0 < 29) ha).trans
      ((Nat.le_mul_of_pos_left _ hp).trans ht))
  exact certificate d (mem_range.mpr d7) e (mem_range.mpr e6) bk ok
    a (mem_range.mpr (by omega)) b (mem_range.mpr (by omega)) c (mem_range.mpr (by omega))
    h (mem_range.mpr (by omega)) i (mem_range.mpr (by omega)) j (mem_range.mpr (by omega)) l (mem_range.mpr (by omega)) ht

private theorem factor_size {d e a b c h i j l u t s r p q w : ℕ} :
    core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) = 693*u*t*s*r*p*q*w*(7^d*11^e*(u^a*t^b*s^c*r^h*p^i*q^j*w^l)) := by
  unfold core; ring

private theorem bound_extra {d e a b c h i j l u t s r p q w : ℕ}
    (ul : 29 ≤ u) (ut : u+8 ≤ t) (ts : t+6 ≤ s) (sr : s+2 ≤ r)
    (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qw : q+2 ≤ w)
    (small : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21) : 7^d*11^e*29^(a+b+c+h+i+j+l) ≤ 5917277 := by
  have lo : 693*29*37*43*45*47*49*51 ≤ 693*u*t*s*r*p*q*w :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 29 ≤ u)) (by omega : 37 ≤ t)) (by omega : 43 ≤ s)) (by omega : 45 ≤ r)) (by omega : 47 ≤ p)) (by omega : 49 ≤ q)) (by omega : 51 ≤ w))
  have he : 29^(a+b+c+h+i+j+l) ≤ u^a*t^b*s^c*r^h*p^i*q^j*w^l := by
    simp only [pow_add]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ul a) (Nat.pow_le_pow_left (by omega : 29 ≤ t) b)) (Nat.pow_le_pow_left (by omega : 29 ≤ s) c)) (Nat.pow_le_pow_left (by omega : 29 ≤ r) h)) (Nat.pow_le_pow_left (by omega : 29 ≤ p) i)) (Nat.pow_le_pow_left (by omega : 29 ≤ q) j)) (Nat.pow_le_pow_left (by omega : 29 ≤ w) l))
  rw [factor_size] at small
  have := (Nat.mul_le_mul lo (Nat.mul_le_mul_left (7^d*11^e) he)).trans_lt small
  omega

set_option maxHeartbeats 800000 in
private theorem no_small {d e a b c h i j l u t s r p q w : ℕ} {z : ℕ}
    (uu : u ≤ 29) (tu : t ≤ 37) (scut : s < (if d = 0 then 63 else 53)) (hu : u.Prime) (ul : 29 ≤ u) (ht : t.Prime) (ut : u+8 ≤ t)
    (hs₀ : s.Prime) (ts : t+6 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (rp : r+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (hw₀ : w.Prime) (qw : q+2 ≤ w)
    (small : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21)
    (eq : coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1) = 2*(core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)) + z) (tiny : z=2 ∨ z=6) : False := by
  have ds : safe (coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)) := by
    have mul : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) = 693*(u*t*s*r*p*q*w*(7^d*11^e*(u^a*t^b*s^c*r^h*p^i*q^j*w^l))) := by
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
  rcases tiny with rfl|rfl
  · exact reject narrowest.1 pos lt dv
  · exact reject narrowest.2 pos lt dv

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

private theorem first : Covers (693:ℕ).properDivisors 480 := by
  have cert : ∀ z ∈ range 481, allowed z → possible seed z = true := by decide +kernel
  intro z hz ok
  obtain ⟨T,hT,eT⟩ := possible_sound (by decide : seed.Nodup) (cert z (mem_range.mpr (by omega)) ok)
  exact ⟨T,hT.trans (by decide +kernel),eT⟩

private def reserve (p : ℕ) : List ℕ :=
  if p = 7 then [1,3,9,11,33,99] else [1,3,7,9,21,63]

private theorem shift {p : ℕ} (hp : p=7 ∨ p=11) :
    (reserve p).Nodup ∧ (∀ d ∈ reserve p, d ∣ 693 ∧ d < 693 ∧ ¬ p ∣ d) ∧
    (∀ r ∈ range p, ∃ j ∈ range 8, ∃ k ∈ range 8,
       j ≠ k ∧ possible (reserve p) (r+j*p) = true ∧ possible (reserve p) (r+k*p) = true) := by
  rcases hp with rfl|rfl <;> decide +kernel

private theorem repeat_base {A n p : ℕ} (hp : p=7 ∨ p=11)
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

private theorem repeat_many {A n p : ℕ} (hp : p=7 ∨ p=11)
    (dv : 693 ∣ A) (np : 0 < A) (nl : 480 ≤ n) (hc : Covers A.properDivisors n) (i : ℕ) :
    Covers (A*p^i).properDivisors (n*p^i) := by
  have pp : 0 < p := by omega
  induction i with
  | zero => simpa using hc
  | succ i ih =>
    rw [pow_succ,← mul_assoc,← mul_assoc]
    exact repeat_base hp (dv.trans (dvd_mul_right ..)) (by positivity)
      (nl.trans (Nat.le_mul_of_pos_right _ (by positivity))) ih

private theorem core_cover (d e : ℕ) : Covers (core d e).properDivisors (480*7^d*11^e) := by
  rw [show core d e = 693*7^d*11^e by unfold core; ring]
  have h := repeat_many (Or.inl rfl) (dvd_refl 693) (by decide) (le_refl 480) first d
  exact repeat_many (Or.inr rfl) (dvd_mul_right ..) (by positivity)
     (Nat.le_mul_of_pos_right _ (by positivity)) h e

private theorem core_coprime (d e : ℕ) {u : ℕ} (hu : u.Prime) (ul : 29 ≤ u) : (core d e).Coprime u := by
  exact coprime_step (by decide : Nat.Prime 11) hu (by omega)
    (coprime_step (by decide : Nat.Prime 7) hu (by omega)
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
      (fun h => (by omega : 3<u).ne ((Nat.prime_dvd_prime_iff_eq (by decide) hu).mp h)) |>.pow_left 2) (d+1)) (e+1)

private theorem core_sum (d e : ℕ) : (∑ x ∈ (core d e).divisors, x) = coef d e := by
  unfold core coef
  rw [((Nat.Coprime.mul_left (by decide : Nat.Coprime (3^2) 11)
       ((by decide : Nat.Coprime 7 11).pow_left (d+1))).pow_right (e+1)).sum_divisors_mul,
    ((by decide : Nat.Coprime (3^2) 7).pow_right (d+1)).sum_divisors_mul,
    geom_eq (by decide : Nat.Prime 11),geom_eq (by decide : Nat.Prime 7),
    show (∑ x ∈ (3^2:ℕ).divisors, x) = 13 by decide]

private theorem core_bound (d e : ℕ) : coef d e * (9*6*10) ≤ core d e * (13*7*11) := by
  have start : 13*9 ≤ 3^2*13 := by decide
  exact mul_bound (mul_bound start (geom_le (by decide : 7 ≤ 7) (by decide) (d+1)))
    (geom_le (by decide : 11 ≤ 11) (by decide) (e+1))

set_option maxHeartbeats 800000 in
private theorem limits {u t s r p q w : ℕ} (ul : 29 ≤ u)
    (ut : u+8 ≤ t) (ts : t+6 ≤ s) (sr : s+2 ≤ r) (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qw : q+2 ≤ w)
    (hs : 693*u*t*s*r*p*q*w < 10^21) :
    t ≤ 610 ∧ s ≤ 1100 ∧ r ≤ 2400 ∧ p ≤ 9000 ∧ q ≤ 130000 ∧ w ≤ 320000000 := by
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 693*29*610*610*610*610*610*610)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 29 ≤ u)) (by omega : 610 ≤ t)) (by omega : 610 ≤ s)) (by omega : 610 ≤ r)) (by omega : 610 ≤ p)) (by omega : 610 ≤ q)) (by omega : 610 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 693*29*37*1100*1100*1100*1100*1100)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 29 ≤ u)) (by omega : 37 ≤ t)) (by omega : 1100 ≤ s)) (by omega : 1100 ≤ r)) (by omega : 1100 ≤ p)) (by omega : 1100 ≤ q)) (by omega : 1100 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 693*29*37*43*2400*2400*2400*2400)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 29 ≤ u)) (by omega : 37 ≤ t)) (by omega : 43 ≤ s)) (by omega : 2400 ≤ r)) (by omega : 2400 ≤ p)) (by omega : 2400 ≤ q)) (by omega : 2400 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 693*29*37*43*45*9000*9000*9000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 29 ≤ u)) (by omega : 37 ≤ t)) (by omega : 43 ≤ s)) (by omega : 45 ≤ r)) (by omega : 9000 ≤ p)) (by omega : 9000 ≤ q)) (by omega : 9000 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 693*29*37*43*45*47*130000*130000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 29 ≤ u)) (by omega : 37 ≤ t)) (by omega : 43 ≤ s)) (by omega : 45 ≤ r)) (by omega : 47 ≤ p)) (by omega : 130000 ≤ q)) (by omega : 130000 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 693*29*37*43*45*47*49*320000000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 29 ≤ u)) (by omega : 37 ≤ t)) (by omega : 43 ≤ s)) (by omega : 45 ≤ r)) (by omega : 47 ≤ p)) (by omega : 49 ≤ q)) (by omega : 320000000 ≤ w)))

private theorem first_power {p i : ℕ} (hp : p.Prime) : p ≤ p^(i+1) := by
  simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ i+1)

set_option maxHeartbeats 900000 in
private theorem scale {d e a b c h i j l u t s r p q w : ℕ}
    (hu : u.Prime) (ul : 29 ≤ u) (ht : t.Prime) (ut : u+8 ≤ t)
    (hs₀ : s.Prime) (ts : t+6 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (rp : r+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (hw₀ : w.Prime) (qw : q+2 ≤ w)
    (hs : 693*u*t*s*r*p*q*w < 10^21)
    (ab : 2*(core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)) < coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)) :
    Covers (core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)).properDivisors
      (480*7^d*11^e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)) := by
  obtain ⟨tu,su,ru,pu,qu,wu⟩ := limits ul ut ts sr rp pq qw hs
  have low : u ≤ 92 := by
    by_contra! huge
    have a₀ := core_bound d e
    have a1 := mul_bound a₀ (geom_le (by omega : 93 ≤ u) (by decide) (a+1))
    have a2 := mul_bound a1 (geom_le (by omega : 93 ≤ t) (by decide) (b+1))
    have a3 := mul_bound a2 (geom_le (by omega : 93 ≤ s) (by decide) (c+1))
    have a4 := mul_bound a3 (geom_le (by omega : 93 ≤ r) (by decide) (h+1))
    have a5 := mul_bound a4 (geom_le (by omega : 93 ≤ p) (by decide) (i+1))
    have a6 := mul_bound a5 (geom_le (by omega : 93 ≤ q) (by decide) (j+1))
    have a7 := mul_bound a6 (geom_le (by omega : 93 ≤ w) (by decide) (l+1))
    omega
  have h₀ := core_cover d e
  have cu := (core_coprime d e hu (by omega))
  have ct := (coprime_step hu ht (by omega) (core_coprime d e ht (by omega)) (a+1))
  have cs := (coprime_step ht hs₀ (by omega) (coprime_step hu hs₀ (by omega) (core_coprime d e hs₀ (by omega)) (a+1)) (b+1))
  have cr := (coprime_step hs₀ hr (by omega) (coprime_step ht hr (by omega) (coprime_step hu hr (by omega) (core_coprime d e hr (by omega)) (a+1)) (b+1)) (c+1))
  have cp := (coprime_step hr hp (by omega) (coprime_step hs₀ hp (by omega) (coprime_step ht hp (by omega) (coprime_step hu hp (by omega) (core_coprime d e hp (by omega)) (a+1)) (b+1)) (c+1)) (h+1))
  have cq := (coprime_step hp hq (by omega) (coprime_step hr hq (by omega) (coprime_step hs₀ hq (by omega) (coprime_step ht hq (by omega) (coprime_step hu hq (by omega) (core_coprime d e hq (by omega)) (a+1)) (b+1)) (c+1)) (h+1)) (i+1))
  have cw := (coprime_step hq hw₀ (by omega) (coprime_step hp hw₀ (by omega) (coprime_step hr hw₀ (by omega) (coprime_step hs₀ hw₀ (by omega) (coprime_step ht hw₀ (by omega) (coprime_step hu hw₀ (by omega) (core_coprime d e hw₀ (by omega)) (a+1)) (b+1)) (c+1)) (h+1)) (i+1)) (j+1))
  have lm₀ : 480 ≤ 480*7^d*11^e := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 7^d)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))
  have h1 := lift h₀ hu cu (by omega) (a+1)
  have lm1 := Nat.mul_le_mul lm₀ ((by omega : 29 ≤ u).trans (first_power (i:=a) hu))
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

private theorem allow_of {n y z : ℕ} (eq : y = 2*n+z) (ev : 2 ∣ y) (n13 : ¬ 13 ∣ n)
    (ds : 13 ∣ y) (denied : z=2 ∨ z=6 → False) : allowed z := by
  refine ⟨fun h => denied (Or.inl h),by omega,fun h => denied (Or.inr h),?_,by omega⟩
  intro h
  rw [eq,h] at ds
  exact n13 ((by decide : Nat.Coprime 13 2).dvd_of_dvd_mul_left
    ((Nat.dvd_add_iff_left (by decide : 13 ∣ 26)).mpr ds))

private theorem geom_single (u : ℕ) : geom u (0+1) = u+1 := by simp [geom,add_comm]

private theorem prev_odd {p y a : ℕ} (hp : p.Prime) (pl : 29 ≤ p)
    (h : ¬ 2 ∣ y*geom p (a+1)) : ¬2 ∣ y ∧ 29^2 ≤ p^(a+1) := by
  refine ⟨fun dv => h (dvd_mul_of_dvd_left dv _), ?_⟩
  have hn : a ≠ 0 := by
    rintro rfl
    apply h
    apply dvd_mul_of_dvd_right
    rw [geom_single]
    obtain ⟨b,rfl⟩ := hp.odd_of_ne_two (by omega)
    omega
  exact (Nat.pow_le_pow_left pl 2).trans (Nat.pow_le_pow_right hp.pos (by omega))

private theorem even_sigma {d e a b c h i j l u t s r p q w : ℕ}
    (hu : u.Prime) (ul : 29 ≤ u) (ht : t.Prime) (ut : u+8 ≤ t)
    (hs₀ : s.Prime) (ts : t+6 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (rp : r+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (hw₀ : w.Prime) (qw : q+2 ≤ w)
    (small : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21) : 2 ∣ coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1) := by
  by_contra h7
  obtain ⟨h6,l6⟩ := prev_odd hw₀ (by omega) h7
  obtain ⟨h5,l5⟩ := prev_odd hq (by omega) h6
  obtain ⟨h4,l4⟩ := prev_odd hp (by omega) h5
  obtain ⟨h3,l3⟩ := prev_odd hr (by omega) h4
  obtain ⟨h2,l2⟩ := prev_odd hs₀ (by omega) h3
  obtain ⟨h1,l1⟩ := prev_odd ht (by omega) h2
  obtain ⟨_,l0⟩ := prev_odd hu (by omega) h1
  have base : 693 ≤ core d e := Nat.mul_le_mul
    (Nat.mul_le_mul_left (3^2) (first_power (i:=d) (by decide : Nat.Prime 7)))
    (first_power (i:=e) (by decide : Nat.Prime 11))
  exact small.not_ge (le_trans (by decide : 10^21 ≤ 693*29^2*29^2*29^2*29^2*29^2*29^2*29^2)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul base l0) l1) l2) l3) l4) l5) l6))

private theorem prime_cop {p : ℕ} (hp : p.Prime) (pl : 29 ≤ p) (e : ℕ) : Nat.Coprime 13 (p^e) := by
  apply Nat.Coprime.pow_right
  refine (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 13)).mpr ?_
  intro h
  exact (by omega : 13 < p).ne ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h)

set_option maxHeartbeats 650000 in
private theorem permitted {d e a b c h i j l u t s r p q w : ℕ} {z : ℕ}
    (uu : u ≤ 29) (tu : t ≤ 37) (scut : s < (if d = 0 then 63 else 53)) (hu : u.Prime) (ul : 29 ≤ u) (ht : t.Prime) (ut : u+8 ≤ t)
    (hs₀ : s.Prime) (ts : t+6 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (rp : r+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (hw₀ : w.Prime) (qw : q+2 ≤ w)
    (small : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21)
    (eq : coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1) = 2*(core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)) + z) : allowed z := by
  have ev := even_sigma hu ul ht ut hs₀ ts hr sr hp rp hq pq hw₀ qw small
  have c0 : Nat.Coprime 13 (core d e) := Nat.Coprime.mul_right
    (Nat.Coprime.mul_right (by decide : Nat.Coprime 13 (3^2))
      ((by decide : Nat.Coprime 13 7).pow_right (d+1)))
    ((by decide : Nat.Coprime 13 11).pow_right (e+1))
  have c1 := c0.mul_right (prime_cop hu (by omega) (a+1))
  have c2 := c1.mul_right (prime_cop ht (by omega) (b+1))
  have c3 := c2.mul_right (prime_cop hs₀ (by omega) (c+1))
  have c4 := c3.mul_right (prime_cop hr (by omega) (h+1))
  have c5 := c4.mul_right (prime_cop hp (by omega) (i+1))
  have c6 := c5.mul_right (prime_cop hq (by omega) (j+1))
  have c7 := c6.mul_right (prime_cop hw₀ (by omega) (l+1))
  have n13 := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 13)).mp c7
  have dc : 13 ∣ coef d e := dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have ds : 13 ∣ coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1) :=
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dc _) _) _) _) _) _) _)
  have denied := no_small uu tu scut hu ul ht ut hs₀ ts hr sr hp rp hq pq hw₀ qw small eq
  exact allow_of eq ev n13 ds denied

set_option maxHeartbeats 900000 in
private theorem not_weird {d e a b c h i j l u t s r p q w : ℕ}
    (uu : u ≤ 29) (tu : t ≤ 37) (scut : s < (if d = 0 then 63 else 53)) (hu : u.Prime) (ul : 29 ≤ u) (ht : t.Prime) (ut : u+8 ≤ t)
    (hs₀ : s.Prime) (ts : t+6 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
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
  have dv : 693*u*t*s*r*p*q*w ∣ n := by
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
  have ab : 2*n < ∑ x ∈ n.divisors, x := by omega
  rw [fact] at ab
  have cov := scale hu ul ht ut hs₀ ts hr sr hp rp hq pq hw₀ qw (le.trans_lt hs) ab
  have bound : z+1 ≤ 480*7^d*11^e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) := by
    have pos : 0 < core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1) := by unfold core; positivity
    have ub := upper pos hw₀ cw hd excess
    unfold core at ub
    refine ub.trans ?_
    calc
      _ = (2*693)*(7^d*11^e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^l) := by ring
      _ ≤ (480*w)*(7^d*11^e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^l) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have ok := permitted uu tu scut hu ul ht ut hs₀ ts hr sr hp rp hq pq hw₀ qw hs (fact.symm.trans excess)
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

end OMA.OddWeird693At2937

open OMA.OddWeird693At2937

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  change (_ ∧ closes [(3,2,true),(7,2,false),(11,1,false),(29,1,false),(37,1,false)] 53 5 ∧
    closes [(3,2,true),(7,1,true),(11,1,false),(29,1,false),(37,1,false)] 63 5) →
    closes [(3,2,true),(7,1,false),(11,1,false),(29,1,false),(37,1,false)] 43 5
  rintro ⟨_,cut53,cut63⟩ xs ys ⟨hx,hy,hlen⟩
  obtain ⟨_,rfl,hx₁⟩ := fixed_slot hx
  obtain ⟨d,_,rfl,hx₂⟩ := free_slot hx₁
  obtain ⟨⟨s,c⟩,ys,rfl,len₂⟩ := List.length_eq_succ_iff.mp hlen
  by_cases scut : ¬s < (if d = 0 then 63 else 53)
  · change 43 ≤ s ∧ 2 < s ∧ s.Prime ∧ Odd s ∧ 0 < c ∧ after ys (s+2) at hy
    have f : Fits (3,2,true) (3,2) := ⟨(by decide : Nat.Prime 3),rfl,le_rfl,fun _ => rfl⟩
    by_cases hd : d = 0
    · subst d
      have g : Fits (7,1,true) (7,0+1) := ⟨(by decide : Nat.Prime 7),rfl,le_rfl,fun _ => rfl⟩
      exact cut63 _ ((s,c)::ys) ⟨.cons f (.cons g hx₂),⟨by simpa using scut,hy.2⟩,hlen⟩
    · have g : Fits (7,2,false) (7,d+1) := ⟨(by decide : Nat.Prime 7),rfl,by change 2 ≤ d+1; omega,by simp⟩
      exact cut53 _ ((s,c)::ys) ⟨.cons f (.cons g hx₂),⟨by simpa [hd] using scut,hy.2⟩,hlen⟩
  replace scut := not_not.mp scut
  obtain ⟨⟨r,h⟩,ys,rfl,len₁⟩ := List.length_eq_succ_iff.mp len₂
  obtain ⟨⟨p,i⟩,ys,rfl,len⟩ := List.length_eq_succ_iff.mp len₁
  obtain ⟨⟨q,j⟩,⟨w,l⟩,rfl⟩ := List.length_eq_two.mp len
  simp only [after, List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨ts, _, hs₀, _, hc, sr, _, hr, _, hh,
      rp, _, hp, _, hi, pq, _, hq, _, hj, qw, _, hw₀, _, hl, _⟩ := hy
  obtain ⟨e,_,rfl,hx₃⟩ := free_slot hx₂
  obtain ⟨a,_,rfl,hx₄⟩ := free_slot hx₃
  obtain ⟨b,_,rfl,hx₅⟩ := free_slot hx₄
  obtain rfl := List.forall₂_nil_left_iff.mp hx₅
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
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
  exact not_weird (u:=29) (t:=37) le_rfl le_rfl scut (by decide) le_rfl (by decide) le_rfl
    hs₀ ts hr sr hp rp hq pq hw₀ qw (d:=d) (e:=e) (a:=a) (b:=b) (c:=c) (h:=h)
    (i:=i) (j:=j) (l:=l) hs hw hd
