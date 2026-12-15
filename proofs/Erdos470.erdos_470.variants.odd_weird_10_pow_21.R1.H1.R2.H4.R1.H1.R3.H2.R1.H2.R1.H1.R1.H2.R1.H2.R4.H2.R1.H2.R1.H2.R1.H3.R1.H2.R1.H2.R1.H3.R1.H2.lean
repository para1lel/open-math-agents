import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1

-- Credit: @para1lel
namespace FiveTail
open ArithmeticFunction Finset

private def ps (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => ps p e + p^(e+1)

private lemma ps_sigma {p : ℕ} (h : Nat.Prime p) (e : ℕ) : sigma 1 (p^e) = ps p e := by
  rw [sigma_one_apply_prime_pow h]
  induction e with
  | zero => simp [ps]
  | succ e ih => rw [sum_range_succ, ih, ps]

private lemma ps_bound {p k : ℕ} (h : k+1 ≤ p) (e : ℕ) : k * ps p e ≤ (k+1)*p^e := by
  induction e with
  | zero => simp [ps]
  | succ e ih =>
    rw [ps,pow_succ]
    have hi := Nat.mul_le_mul_right (p^e) h
    linarith only [ih,hi]

private lemma prod_sigma {a b : ℕ} (hc : a.Coprime b) : sigma 1 (a*b) = sigma 1 a * sigma 1 b :=
  isMultiplicative_sigma.map_mul_of_coprime hc

private lemma weak {n a : ℕ} (h : ∀ d ∈ n.properDivisors, d.Deficient)
    (ha : a ∣ n) (lt : a < n) : sigma 1 a < 2*a := by
  have defic := h a (Nat.mem_properDivisors.mpr ⟨ha,lt⟩)
  unfold Nat.Deficient at defic
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

-- A bit at index m*z+y records a possible simultaneous residue of
-- the product z and the divisor sum y of the last two prime powers.
-- The finite verification below checks every entry needed for soundness.
private abbrev Rule := ℕ × ℕ × List (ℕ × ℕ)
private def rules : List Rule := [
    (1,1,[(12,0x14511112490115550016db111041011fff),
      (25,0x10cc214a52948c6318c94210bdef7bd1c4210a5294a46318c6421285ef7bdec421185294a52318c63a10842f7bdef423086294a52918c6319094217bdef7a1086234a52948c6318c84212bffffff),
      (16,0x101555510017575010155550011dddd0101555510015757010155550011ffff),
      (7,0x9708f2754dff),
      (23,0xd198b7a2945f8969127891f8e56a47159a8d8e973ae607a22f0e1543fb4896f06fb077421779e03c86d8db7a924a01ddde31974932757d86e532cd3554fca8ffffff),
      (13,0x5e9703f8c5d3306d94cc51ea2a6ab9c9a58d0bffff),
      (19,0x123c4d6c368a7e5fc242ab18cf942a22e7c89e75256698cbd870d27572d7075ec51c0edb40baeccd262d1dfffff),
      (11,0x124d99a99ac223d55f072da17738fff),
      (27,0x4924925008100db6db6d24924920201806db6db6924924908840036fb7dbc924924a000281b6db6da4924924040101db6db6d24924921100047fbfdfe924924900205036db6db49249248000603b6db6da4924924021008fffffff),
      (37,0xdb73b6c166297a519af892d247c951e79e2a523f0c3f1f7d118622f27c53328cf792c48d30f86cad4d97f4c8cc4a1ac2b73b6b9ceb848794514fa1719414c6fddc4891dd2f725d2770336b06b66160e553837a1cd559c2fd4836095fe8aa72a8b9abc809eabd1d3065c6062fa2fa300d78f8f576ed0aa85cbd358a8d7606eb496a718e4e8b98a651d9cdc6db63c01d2c934ae3af0180f7af21e6784dd9a542a59dd8879e11bffffffffff),
      (17,0xc78dd4cadc30dda1652795561c89ce3e33a22fe413970742b6a967399a2e07acdb2bffff)]),
    (1,2,[(12,0x1a28444249101aaa040b6d111208044fff),
      (35,0x20c81304686142c687384c719020cc13146bd7af5ebe2018a120dad6b5ad62220c8130438c063879f3e7cf982628c83314ad6a50d062018a10e739ce73993264c9980c7090e34b1a16349982628c80c46394a78b162c58b39ce739ccc09124487180c709021ce131c6cd9b366cc7294e311c082142c4e739ce7386088832078f1e3c78c2638c873248d0b1248c7294e3024188062fffffffff),
      (16,0x101aaaa4400bbbb1010aaaa4400aaaa0101aaaa0044eeee1010aaaa0044ffff),
      (9,0x49a026892604d12489ff),
      (13,0x1c0fecabfc68f7357d9eee2cbe6cefb1ebde618bfff),
      (19,0x187e1eb7b2be8db719f32967deab9f36e37a8d73be0eee5cccf1f64b7b90fde973fbd1f7d7973d2a3e682afffff),
      (17,0x1b7b7bb17fb1f8bb1e3cf6cefb63d39dd0f1fd5cbde50bf33f94dd716ba91a8fc42fbffff),
      (29,0xf4edcbdeefc7477f3f5d0bdb548eeb7fea1939c3d9fc674fe95ef05bf1ae5acbd7dcbe5b5fa35179d1ff384fdaa17dffcc77044ffbbaa978def76c5fe62be4bccf19fdfee1d27adbef2717ee8a3f9edf5fa427d33dcafb2dccbe9dbd5bdb2bfbf829102729bfffffff),
      (23,0x1b36cdec5c9dbebbab699defa5fef23cfcedbbb38bf54ef5b533c7aef36bbf2a547ceb6bf21f3be7e7bb35c8bc3beaf9f612eaf9c7f6e2aef4edf63b39f08667fffff),
      (11,0x5a7ec63bbab69deb7f8f6d8f5237ff),
      (43,0x1bc7f24fe3dfe6bd5a717da6fa9cdb3afa1e03fab7dbadfe81eb8eda75d4f4f47c7efb7d35e9b772fc67f4ecf57a31f7bc2eee9dcf7dbeac9372f65772dddef987dd7e3d567c61a6ced76f989febf2a75767aa2d8f6c7b76ad7c15febe33fdd53697bdfe98ad1727ff67e666f4437ac9fd58b1eff67cbfefd934b5c57c2617fd7ee76f18b99fefb05f8f67b6ffbadd7f113e9f0fafcbd77b470bf5e77f675b474c3ff73c433ea7364bfa571d73ec3ed0f9af7caa5dfe21bc06efcc73560fd3f693bb7fdd19b96bff363cae3fc8249f5ed67ff84cfcfa33b3bc90d57ced293588122efffffffffff),
      (37,0xbdb61b6f5bfbfe8678e7fecaf40faecba23bf3df467e2f1df3b563cda75b12bd7adfb6468b961fb6b3ffda0d76b5f7a36d2fd650d65bff66aae5f76ff3db8a535e6b74ed2ffd718b3e62634bf3eff36cee9ad6b4ffe68f76c27dffce3d666bd5bf4c6dea7bebf9f23ce4f32dd5e3fe37a6ff31ddb6c76eaaeaa74fe7e7ef91cfc1bd5ceca7b3f6df6aae3d1d6d78e5c59e7b6fb33a85fd7f5ba7d6699dc69e6d3b6d8842a688bfffffffff)]),
    (1,3,[(8,0x1110111011101ff),
      (9,0x491092c92056492603ff),
      (35,0x8001004401842218085090a10a5080812b56ad5ab4200040008c6318c632040409020404294271e3c78f1842000401188420842101020215294a5294993264c99000210802010c2018ca1010242a508004290e1c3870e1084210844110060080852848142021424274e9d3a7420000210840218003294a5294a0481010265cb972e580010802118442180210008529428404080fffffffff),
      (13,0x1333bb0a0decaee196e59e5519a1b9a3dcb3e30bfff),
      (19,0x7a5e7fcd1fc8efe23eff9ca66b4ce766152e5f9b3945f6fa8e1facbcb9ef4ec6f68b3ef6372ab5a6d94d2fffff),
      (32,0x10001111111110100000111111111000100011111111100000101555555550001000111111111010000011111111100010001111111110000010133333333000100011111111101000001111111110001000111111111000001015555555500010001111111110100000111111111000100011111111100000101ffffffff),
      (17,0x9b6553c697ca6abc7db1fb08f9d7ef47df30b75f608b9aed526e8f9d315fd95e2a2bffff),
      (31,0x139ef79cf43d28bffff6b915abdf571aea7f4effe24ff71a7b7dcf956791ffbde5d357fea4bd8ff6e9a3f9827b27fbc3639b9ef17cf58d3b36475f663c1ceaf7a6eb57e9a2e799e576ed736deb863fdbe93eeeb9bb9e265aeeffe925bbf77bbfb27397b4bebdf037b53e963efad86a7c6e05654b2ffffffff),
      (41,0x1afc9fe4fd73b9adf38199fbac71d9fdb9f0a7e373deca68fdb9d5e17cefdca4bdd7bf3ae23379bdecef51fbcf6dde5cfbdb2bcee54eddf3dffa42836affb60edf7dcff5f6d5d94bc7f5d3bff0eb57b91c717f4f91d87d9341edfbca2fabadfbdca79f9567e2ba8dbbd45e5542bb554df49ae9fb64f37891a66ddf71dd936e5f3afbe5f31058a3c5f57eddf712e32e86fdb4d349af87e6d9c6dafd5a78aeb27f05dbaf3dfdf67c6d857baed7ab43efe17f1f6877eee606ee6bab6dd7da670975f4dcf7eb5fea4cdcc54c884571bffffffffff)]),
    (1,4,[(8,0x1884022108804ff),
      (15,0x621825292003b6d821082014a40529492484208c6200242527fff),
      (11,0x118ea5f83367274f8aabc72d6602fff),
      (9,0x49886d892a0db1240dff),
      (7,0x963bcb36a77f),
      (13,0x14cbfa6207f9d06ea9cb5e9b4e91393da24fb88dfff),
      (23,0xbf0fd663c71ff3929e39fb33a6dfb64bbeff7156961eee82df7db3bed4bfcec26b6cbfebe26afbcd515faeee5e3eb9eeb2d7a78f0b7ec71cdbdc37beaab2127fffff),
      (25,0x1084218c21082128420842908210862084210c610841094210421484108431042108630842084a108210a42084218821084318421042508410852104210c41084218c21082128420842909ffffff),
      (31,0xd3696cb7337f958f0fb27b7fde62e4aaa39774ff9ea63ca639dcbf7adf4e0fdb5fa1659e12bf4f3725f47dc2fdbf27befd875c4f3dfcbdeb550747aa77d7d1ef983e82f7e96ef9d292beb1966fe44f3bfeec567bcdf1befebb67c82fde95ab3bc6f9ecce3faff767996e95d626ecea27e1006a9bffffffff)]),
    (1,5,[(12,0x1041111249001555001249111041001fff),
      (27,0x100804100004904820100804020004024820120804020104020020120904020100820000920904020100804000804904024100804020804004024120804020104000124120804020100800100920804820100804100800fffffff)]),
    (2,2,[(12,0x28a00000000000028a00000028a28a),
      (7,0xf0154fcb),
      (16,0xa0a00000000000000000aaaa000000000a0aaaaa),
      (13,0xb3500054df73a00000000000003dbfe1800243e1bb),
      (27,0x10190800000000000000884082000000000000000002c140000000000000060320000000000000001100144000000000000000205821349a4d00000000c024200000000000000021028800000000000000040905269249a),
      (11,0x2ef000000003fa6beef40019d68e)]),
    (2,3,[(8,0x1001011010010bb),
      (9,0x4944000920a0012430db),
      (25,0xd6b5ad08421084210843109420000006b5ad6842108421084210862500000035ad6b4210842108421a842108000001ad6b5a10842108421084b1084000000d6b5ad0842108421084212863ffffff),
      (17,0x128530d6ea7f3a27db37b4fd96663b8360fc8b92bdb4ae3a1edcf98da37c402df20e2f2ff),
      (32,0x10001000000001010000000010001010001000000000010100000aaaaaaaa000100010000000000001010001000100100010000000000000010101111111100010001000000001010000001000100010001000000000010100000aaaaaaaa00010001000000000000101010001000010001000000000000001010bbbbbbbb),
      (27,0x4924925008004000000024924920205000000000124924908060004924924924924a0000880000000492492404080100000002492492100404104824112492490020110000000092492480014020000000492492400180836db6db),
      (13,0x1e14358ae4b5bc4743991cda7348d5aadc164375ff)]),
    (2,4,[(5,0xd0016f)]),
    (3,3,[(9,0x490000000000000102db)])]

private def possible (m mask z y : ℕ) : Bool :=
  decide ((mask >>> (m*(z%m)+y%m))%2 = 1)

private def valid (a b m mask : ℕ) : Prop :=
  0 < m ∧ ∀ x y : Fin m,
    possible m mask (x.val^a*y.val^b) (ps x.val a*ps y.val b) = true

private instance (a b m mask : ℕ) : Decidable (valid a b m mask) := by
  unfold valid
  infer_instance

set_option maxHeartbeats 4000000 in
private lemma masks_checked : (rules.all fun row => row.2.2.all fun f =>
    decide (valid row.1 row.2.1 f.1 f.2)) = true := by decide +kernel

private lemma ps_mod (x m a : ℕ) : ps (x%m) a ≡ ps x a [MOD m] := by
  induction a with
  | zero => exact Nat.ModEq.refl _
  | succ a ih =>
      have h : x%m ≡ x [MOD m] := Nat.mod_mod _ _
      exact ih.add (h.pow (a+1))

private def tailOK (B z y : ℕ) : Bool :=
  rules.all fun row => decide (z ≤ B^(row.1+row.2.1)) ||
    !(row.2.2.all fun f => possible f.1 f.2 z y)

private lemma tail_bad {B p q a b : ℕ} (bp : B < p) (bq : B < q)
    (a0 : 0 < a) (b0 : 0 < b) (len : a+b ≤ 6) (ab : a ≤ b) :
    tailOK B (p^a*q^b) (ps p a * ps q b) ≠ true := by
  have full : ∀ i j : Fin 6, i.val ≤ j.val → i.val+j.val ≤ 4 →
      (rules.any fun row => decide (row.1 = i.val+1 ∧ row.2.1 = j.val+1)) = true := by decide +kernel
  simp only [List.any_eq_true,decide_eq_true_eq] at full
  obtain ⟨row,hr,ha,hb⟩ := full ⟨a-1,by omega⟩ ⟨b-1,by omega⟩ (by dsimp; omega) (by dsimp; omega)
  dsimp only at ha hb
  rw [Nat.sub_add_cancel a0] at ha
  rw [Nat.sub_add_cancel b0] at hb
  intro ht
  have sound := masks_checked
  rw [List.all_eq_true] at sound
  have cert := sound row hr
  rw [List.all_eq_true] at cert
  rw [tailOK,List.all_eq_true] at ht
  have test := ht row hr
  rw [ha,hb,Bool.or_eq_true,decide_eq_true_eq] at test
  have low : B^(a+b) < p^a*q^b := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left bp a0.ne') (Nat.pow_lt_pow_left bq b0.ne')
  have bad := test.resolve_left low.not_ge
  have good : (row.2.2.all fun f => possible f.1 f.2 (p^a*q^b) (ps p a * ps q b)) = true := by
    rw [List.all_eq_true]
    intro f hf
    have v := of_decide_eq_true (cert f hf)
    rw [ha,hb] at v
    have check := v.2 ⟨_,Nat.mod_lt p v.1⟩ ⟨_,Nat.mod_lt q v.1⟩
    have h₁ : p%f.1 ≡ p [MOD f.1] := Nat.mod_mod _ _
    have h₂ : q%f.1 ≡ q [MOD f.1] := Nat.mod_mod _ _
    have hz := (h₁.pow a).mul (h₂.pow b)
    have hy := (ps_mod p f.1 a).mul (ps_mod q f.1 b)
    unfold Nat.ModEq at hz hy
    unfold possible at check ⊢
    dsimp only at check
    rwa [hz,hy] at check
  simp [good] at bad

-- Euclidean descent computes a candidate inverse. The check of k*(2*U)
-- modulo V below certifies it without trusting the recursion limit.
private def inverse : ℕ → ℕ → ℕ → ℕ
  | _, _, 0 => 0
  | x, m, n+1 =>
    let a := x % m
    if a ≤ 1 then a else m - (m*inverse m a n-1)/a

private lemma residue {U V Z Y d t : ℕ} (k : ℕ) (hk : k*(2*U) ≡ d [MOD V])
    (he : V*Y = 2*(U*Z)+d*t) : V ∣ d*(Z+k*t) := by
  have h : k*(V*Y) ≡ d*(Z+k*t) [MOD V] := by
    rw [he,← mul_assoc 2 U Z,mul_add,mul_add d,← mul_assoc k,← mul_assoc k d,
      mul_comm k d,mul_assoc d k]
    exact (hk.mul_right Z).add_right _
  exact (h.dvd_iff dvd_rfl).mp (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

private def scanOK (U V : ℕ) (test : ℕ → ℕ → Bool) : Prop :=
  let d := (2*U).gcd V
  ¬d ∣ 30 ∨
    (let w := V/d
     let k := inverse (2*U/d) w 120
     let a := k*(30/d)%w
     k*(2*U) ≡ d [MOD V] ∧
     ∀ i : Fin ((10^21/U+a)/w), a < w*(i.val+1) →
       let z := w*(i.val+1)-a
       test z ((2*(U*z)+30)/V) = true)

private instance (U V : ℕ) (test : ℕ → ℕ → Bool) : Decidable (scanOK U V test) := by
  unfold scanOK
  infer_instance

private lemma scan_sound {U V Z Y : ℕ} {test : ℕ → ℕ → Bool} (up : 0 < U)
    (zp : 0 < Z) (size : U*Z < 10^21) (eq : V*Y = 2*(U*Z)+30) (ok : scanOK U V test) :
    test Z Y = true := by
  let d := (2*U).gcd V
  have dp : 0 < d := Nat.gcd_pos_of_pos_left V (by omega : 0 < 2*U)
  have vp : 0 < V := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at eq; omega)
  have dv : d ∣ V := Nat.gcd_dvd_right _ _
  have dd : d ∣ 30 := by
    have h := dvd_mul_of_dvd_left dv Y
    rw [eq,←mul_assoc 2] at h
    have rest := Nat.dvd_sub h (dvd_mul_of_dvd_left (Nat.gcd_dvd_left (2*U) V) Z)
    rwa [Nat.add_sub_cancel_left] at rest
  let w := V/d
  let k := inverse (2*U/d) w 120
  let a := k*(30/d)%w
  have dw : d*w = V := Nat.mul_div_cancel' dv
  have wp : 0 < w := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at dw; omega)
  have cert := ok.resolve_left (not_not.mpr dd)
  have div : w ∣ Z+a := by
    have r := residue (t := 30/d) k cert.1 (Y := Y) (Z := Z) (by rw [Nat.mul_div_cancel' dd,eq])
    change V ∣ d * (Z + k * (30 / d)) at r
    rw [←dw] at r
    have s := Nat.dvd_of_mul_dvd_mul_left dp r
    unfold a
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod_mod]
    exact Nat.dvd_iff_mod_eq_zero.mp s
  obtain ⟨i,hi⟩ := div
  have ip : 0 < i := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hi; omega)
  have zl : Z ≤ 10^21/U := (Nat.le_div_iff_mul_le up).mpr ((mul_comm Z U).trans_le size.le)
  have il : i ≤ (10^21/U+a)/w := (Nat.le_div_iff_mul_le wp).mpr (by rw [mul_comm i,←hi];omega)
  have step := cert.2 ⟨i-1,by change i-1 < (10^21/U+a)/w; omega⟩
  dsimp only at step
  rw [Nat.sub_add_cancel ip] at step
  change a < w*i → test (w*i-a) ((2*(U*(w*i-a))+30)/V) = true at step
  rw [←hi,Nat.add_sub_cancel,←eq,Nat.mul_div_cancel_left _ vp] at step
  exact step (by omega)

private def skip (U V : ℕ) : Bool :=
  let d := (2*U).gcd V
  decide (¬d ∣ 30) ||
    (let w := V/d
     let k := inverse (2*U/d) w 120
     decide (k*(2*U) ≡ d [MOD V] ∧ 10^21/U+k*(30/d)%w < w))

private lemma skip_bad {U V Z Y : ℕ} (up : 0 < U) (zp : 0 < Z) (size : U*Z < 10^21)
    (eq : V*Y = 2*(U*Z)+30) : skip U V ≠ true := by
  intro hs
  rw [skip] at hs
  simp only [Bool.or_eq_true,decide_eq_true_eq] at hs
  have ok : scanOK U V (fun _ _ => false) := by
    rcases hs with h|⟨h,l⟩
    · exact .inl h
    · refine .inr ⟨h,?_⟩
      dsimp only
      rw [Nat.div_eq_of_lt l]
      intro i
      exact Fin.elim0 i
  exact Bool.false_ne_true (scan_sound up zp size eq ok)

private def feasible (U V x n : ℕ) : Prop :=
  ∀ r, 2 ≤ r → r ≤ x → 2*U*(r-1)^n < V*r^n

private abbrev wheel : ℕ := 2*3*5*7*11*13*17*19*23*29*31*37*41

private lemma away {p : ℕ} (pp : p.Prime) (pl : 43 ≤ p) : p.Coprime wheel := by
  have step (d : ℕ) (pos : 0 < d) (ds : d < 43) : p.Coprime d :=
    pp.coprime_iff_not_dvd.mpr (fun div => ds.not_ge ((Nat.le_of_dvd pos div).trans' pl))
  unfold wheel
  simp only [Nat.coprime_mul_iff_right]
  repeat' first | constructor | exact step _ (by decide) (by decide)

private def cell (U V B : ℕ) : Prop :=
  B.Coprime wheel → V*(B+1) < 2*U*B →
  ∀ g : Fin 5, let x := U*B^(g.val+1); let y := V*ps B (g.val+1);
               x*B^2 < 10^21 → y < 2*x → 2*x*(B-1)^2 < y*B^2 → scanOK x y (tailOK B)

private instance (U V B : ℕ) : Decidable (cell U V B) := by
  unfold cell
  infer_instance

private def run (U V : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | x, n+1 => if U*x^3 < 10^21 ∧ 2*U*(x-1)^3 < V*x^3 then decide (cell U V x) && run U V (x+2) n else true

private def triple (U V T : ℕ) : Bool :=
  skip U V || (decide (10^21 ≤ U*3000^3 ∨ V*3000^3 ≤ 2*U*2999^3) && run U V (T+2) 1500)

private def quarter (U V T : ℕ) : Prop :=
  U*T^4 < 10^21 → 2*U*(T-1)^4 < V*T^4 →
  ∀ f : Fin 6, let x := U*T^(f.val+1); let y := V*ps T (f.val+1);
               x*T^3 < 10^21 → y < 2*x → triple x y T = true

private instance (U V T : ℕ) : Decidable (quarter U V T) := by
  unfold quarter
  infer_instance

private def nextPrimes : List ℕ := [41, 43, 47, 53, 59, 61, 67, 71, 73,
    79, 83, 89, 97, 101, 103, 107, 109, 113,
    127, 131, 137, 139, 149, 151, 157, 163, 167,
    173, 179, 181, 191, 193, 197, 199, 211, 223,
    227, 229, 233, 239, 241]

private def four (U V A : ℕ) : Bool :=
  decide (¬(2*U).gcd V ∣ 30) || (decide (V*250^4 ≤ 2*U*249^4) &&
    nextPrimes.all fun T => decide (T ≤ A) || decide (quarter U V T))

private def K (b c d : ℕ) := 15*13^(b+1)*19^(c+1)*23^(d+1)
private def J (b c d : ℕ) := 24*ps 13 (b+1)*ps 19 (c+1)*ps 23 (d+1)

private def caseAt (A : ℕ) : Prop :=
  ∀ b : Fin 8, ∀ c d : Fin 7, let u := K b.val c.val d.val; let v := J b.val c.val d.val;
    u*A^5 < 10^21 → 2*u*(A-1)^5 < v*A^5 →
    ∀ e : Fin 6, let x := u*A^(e.val+1); let y := v*ps A (e.val+1);
                 x*A^4 < 10^21 → y < 2*x → four x y A = true

private instance (A : ℕ) : Decidable (caseAt A) := by
  unfold caseAt
  infer_instance


private lemma run_sound {U V x n : ℕ} (checked : run U V x n = true)
    {k : ℕ} (hk : k < n) (fit : U*(x+2*k)^3 < 10^21)
    (xl : 2 ≤ x) (ratio : feasible U V (x+2*k) 3) : cell U V (x+2*k) := by
  induction n generalizing x k with
  | zero => omega
  | succ n ih =>
    have less : U*x^3 < 10^21 := by
      apply lt_of_le_of_lt _ fit
      gcongr
      omega
    rw [run, if_pos (And.intro less (ratio x xl (by omega))), Bool.and_eq_true, decide_eq_true_eq] at checked
    cases k with
    | zero => simpa using checked.1
    | succ k =>
      rw [show x+2*(k+1) = x+2+2*k by omega] at fit ratio ⊢
      exact ih checked.2 (by omega) fit (by omega) ratio

private lemma triple_sound {U V T B g p q i j : ℕ}
    (up : 0 < U) (hp : B.Prime) (ot : Odd T) (tl : 41 ≤ T) (tb : T+2 ≤ B)
    (bp : B < p) (pq : p < q) (gs : g < 5) (lim : i+1+(j+1) ≤ 6)
    (ok : triple U V T = true)
    (ratio : feasible U V B 3) (ratio2 : feasible (U*B^(g+1)) (V*ps B (g+1)) p 2)
    (size : U*(B^(g+1)*(p^(i+1)*q^(j+1))) < 10^21)
    (eq : V*(ps B (g+1)*(ps p (i+1)*ps q (j+1))) = 2*(U*(B^(g+1)*(p^(i+1)*q^(j+1))))+30)
    (weak : V*ps B (g+1) < 2*(U*B^(g+1))) : False := by
  have bl : 43 ≤ B := by omega
  have pb := hp.pos
  have p₀ : 0 < p := by omega
  have q₀ : 0 < q := by omega
  have lp : B ≤ p^(i+1) := bp.le.trans (Nat.le_self_pow (by omega) _)
  have lq : B ≤ q^(j+1) := (bp.trans pq).le.trans (Nat.le_self_pow (by omega) _)
  have fit := (Nat.mul_le_mul_left U (Nat.mul_le_mul (Nat.le_self_pow (by omega : g+1 ≠ 0) B)
    (Nat.mul_le_mul lp lq))).trans_lt size
  rw [show B*(B*B) = B^3 by ring] at fit
  have tripleOK := ok
  rw [triple,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at tripleOK
  have cert := tripleOK.resolve_left (skip_bad up (by positivity) size eq)
  have bh : B < 3000 := by
    by_contra! ge
    rcases cert.1 with l|l
    · exact l.not_gt ((Nat.mul_le_mul_left U (Nat.pow_le_pow_left ge 3)).trans_lt fit)
    · exact l.not_gt (ratio 3000 (by decide) ge)
  have step : cell U V B := by
    obtain ⟨m,hm⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨n,hn⟩ := ot
    have val : B = T+2+2*(m-(n+1)) := by omega
    rw [val] at fit ratio ⊢
    exact run_sound cert.2 (by omega) fit (by omega) ratio
  have frac : V*(B+1) < 2*U*B := by
    have le' : (B+1)*B^g ≤ ps B (g+1) := by
      have ge : B^g ≤ ps B g := by cases g <;> simp [ps]
      rw [ps,pow_succ,add_mul,one_mul,mul_comm B,add_comm]
      exact Nat.add_le_add_right ge _
    suffices V*(B+1)*B^g < 2*U*B*B^g from Nat.lt_of_mul_lt_mul_right this
    rw [mul_assoc, mul_assoc (2*U), ←pow_succ']
    exact lt_of_le_of_lt (Nat.mul_le_mul_left V le') (by simpa only [mul_assoc] using weak)
  rw [←mul_assoc U] at size eq
  rw [←mul_assoc V] at eq
  have gt := step (away hp bl) frac ⟨g,gs⟩
    ((Nat.mul_le_mul_left _ (by rw [sq];exact Nat.mul_le_mul lp lq)).trans_lt size)
    weak (ratio2 B (by omega) bp.le)
  have hy := scan_sound (by positivity) (by positivity) size eq gt
  rcases le_total (i+1) (j+1) with h|h
  · exact tail_bad (a := i+1) (b := j+1) bp (bp.trans pq) (by omega) (by omega) lim h hy
  · rw [mul_comm (p^(i+1)),mul_comm (ps p (i+1))] at hy
    exact tail_bad (a := j+1) (b := i+1) (bp.trans pq) bp (by omega) (by omega) (by omega) h hy

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private lemma row37 : caseAt 37 := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private lemma row41 : caseAt 41 := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private lemma row47 : caseAt 47 := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private lemma row53 : caseAt 53 := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private lemma row59 : caseAt 59 := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private lemma row61 : caseAt 61 := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private lemma row67 : caseAt 67 := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private lemma row71 : caseAt 71 := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private lemma row73 : caseAt 73 := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private lemma row79 : caseAt 79 := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private lemma row83 : caseAt 83 := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private lemma row89 : caseAt 89 := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private lemma row97 : caseAt 97 := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private lemma row101 : caseAt 101 := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private lemma row103 : caseAt 103 := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private lemma row107 : caseAt 107 := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private lemma row109 : caseAt 109 := by decide +kernel

private lemma cases_at {A : ℕ} (hp : A.Prime) (lo : 37 ≤ A) (ne : A ≠ 43) (hi : A < 113) : caseAt A := by
  have all : ∀ i : Fin 76, (37+i.val).Prime → 37+i.val ≠ 43 →
      37+i.val = 37 ∨ 37+i.val = 41 ∨ 37+i.val = 47 ∨ 37+i.val = 53 ∨ 37+i.val = 59 ∨ 37+i.val = 61 ∨ 37+i.val = 67 ∨ 37+i.val = 71 ∨ 37+i.val = 73 ∨ 37+i.val = 79 ∨ 37+i.val = 83 ∨ 37+i.val = 89 ∨ 37+i.val = 97 ∨ 37+i.val = 101 ∨ 37+i.val = 103 ∨ 37+i.val = 107 ∨ 37+i.val = 109 := by decide +kernel
  have h := all ⟨A-37,by omega⟩
  dsimp only at h
  rw [show 37+(A-37) = A by omega] at h
  rcases h hp ne with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row37
  · exact row41
  · exact row47
  · exact row53
  · exact row59
  · exact row61
  · exact row67
  · exact row71
  · exact row73
  · exact row79
  · exact row83
  · exact row89
  · exact row97
  · exact row101
  · exact row103
  · exact row107
  · exact row109

private abbrev M : ℕ := 85215
private abbrev Div (a d : ℕ) := d ∣ a ∧ d < a
private abbrev Base := Div M

private def Covers (P : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ t, 50 ≤ t → t ≤ b → ∃ s : Finset ℕ, (∀ d ∈ s, P d) ∧ ∑ d ∈ s, d = t

private def extend : ℕ → ℕ → List ℕ → Bool
  | _, b, [] => decide (74000 ≤ b)
  | lo, b, x :: l => decide (lo < x ∧ x ∣ M ∧ x < M ∧ x + 49 ≤ b) && extend x (b+x) l

private lemma extend_sound (l : List ℕ) (lo b : ℕ)
    (h : Covers (fun d => Base d ∧ d ≤ lo) b) (ok : extend lo b l = true) :
    Covers (Base) 74000 := by
  induction l generalizing lo b with
  | nil =>
    have endpt : 74000 ≤ b := by simpa [extend] using ok
    intro t ht hu
    obtain ⟨s,hs,he⟩ := h t ht (hu.trans endpt)
    exact ⟨s,fun d hd => (hs d hd).1,he⟩
  | cons x l ih =>
    rw [extend, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨gt,dv,lt,gap⟩,tail⟩ := ok
    apply ih x (b+x) _ tail
    intro t ht hu
    by_cases small : t ≤ b
    · obtain ⟨s,hs,he⟩ := h t ht small
      exact ⟨s,fun d hd => ⟨(hs d hd).1,(hs d hd).2.trans gt.le⟩,he⟩
    obtain ⟨s,hs,he⟩ := h (t-x) (by omega) (by omega)
    have fresh : x ∉ s := fun hx => (not_le.mpr gt) (hs x hx).2
    refine ⟨insert x s, ?_, by rw [sum_insert fresh,he]; omega⟩
    intro d hd
    rcases mem_insert.mp hd with rfl|hd
    · exact ⟨⟨dv,lt⟩,le_rfl⟩
    · exact ⟨(hs d hd).1,(hs d hd).2.trans gt.le⟩

private def small : Finset ℕ := {1,3,5,13,15,19,23,39,57,65}

set_option maxHeartbeats 1000000 in
private lemma base_interval : Covers Base 74000 := by
  have box : ∀ i : Fin 141, ∃ s ∈ small.powerset, ∑ d ∈ s, d = i.val + 50 := by decide +kernel
  have good : ∀ d ∈ small, d ∣ M ∧ d < M ∧ d ≤ 65 := by decide
  let l := [69,95,115,195,247,285,299,345,437,741,897,1235,1311,1495,2185,
    3705,4485,5681,6555,17043,28405]
  apply extend_sound l 65 190 _ (by decide +kernel)
  intro t hl hu
  obtain ⟨s,hs,he⟩ := box ⟨t-50,by omega⟩
  refine ⟨s, ?_, he.trans (Nat.sub_add_cancel hl)⟩
  intro d hd
  exact and_assoc.mpr (good d (mem_powerset.mp hs hd))

-- The quotient gives the coefficient of the new copy. The remainder,
-- buffered by 50, is still in the old interval.
private lemma add_copy {X P : ℕ → Prop} {L : ℕ} (base : Covers X L) (len : 50 ≤ L) {b r : ℕ} (hc : Covers P b) (hr : 0 < r)
    (gap : 50 + r*50 ≤ b) (dis : ∀ d, X d → ¬P (r*d)) :
    Covers (fun d => P d ∨ ∃ a, X a ∧ d = r*a) (b+r*L) := by
  intro t ht hu
  by_cases low : t ≤ b
  · obtain ⟨s,hs,h⟩ := hc t ht low
    exact ⟨s,fun d hd => .inl (hs d hd),h⟩
  let k := min ((t-50)/r) L
  have kl : 50 ≤ k := by
    apply le_min _ len
    rw [Nat.le_div_iff_mul_le hr, mul_comm]
    omega
  have ku : k ≤ L := min_le_right _ _
  have upper : r*k ≤ t-50 := by
    apply le_trans (Nat.mul_le_mul_left _ (min_le_left _ _))
    exact Nat.mul_div_le _ _
  have lower : t-r*k ≤ b := by
    unfold k
    rcases le_total ((t-50)/r) L with hm|hm
    · rw [min_eq_left hm]
      have h := Nat.lt_mul_div_succ (t-50) hr
      rw [mul_add, mul_one] at h
      omega
    · rw [min_eq_right hm]; omega
  obtain ⟨s,hs,hse⟩ := hc (t-r*k) (by omega) lower
  obtain ⟨u,hu,hue⟩ := base k kl ku
  have hd : Disjoint s (u.image (r * ·)) := by
    refine disjoint_left.mpr ?_
    intro d hd hdu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hdu
    exact dis a (hu a ha) (hs _ hd)
  refine ⟨s ∪ u.image (r * ·), ?_, ?_⟩
  · intro d h
    rcases mem_union.mp h with hh|hh
    · exact .inl (hs d hh)
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hh
    exact .inr ⟨a,hu a ha,rfl⟩
  · rw [sum_union hd, hse, sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hr h),
      ← Finset.mul_sum, hue]
    omega

private lemma boost {m r b : ℕ} (hc : Covers (Div m) b)
    (hr : 0 < r) (gap : 50 + r*50 ≤ b) (dis : ¬r ∣ m) : Covers (Div (m*r)) (b*r) := by
  have sep : ∀ d, Div m d → ¬Div m (r*d) :=
    fun d _ h => dis (dvd_trans (dvd_mul_right r d) h.1)
  have both := add_copy hc (by omega) hc hr gap sep
  intro t ht hu
  obtain ⟨s,hs,he⟩ := both t ht (by rw [mul_comm b] at hu; omega)
  refine ⟨s, ?_,he⟩
  intro d hd
  rcases hs d hd with ha | ⟨a,ha,rfl⟩
  · exact ⟨dvd_mul_of_dvd_left ha.1 _,ha.2.trans_le (Nat.le_mul_of_pos_right m hr)⟩
  · rw [mul_comm r]
    exact ⟨Nat.mul_dvd_mul ha.1 (dvd_refl _), Nat.mul_lt_mul_of_pos_right ha.2 hr⟩

private lemma outside {p : ℕ} (hp : p.Prime) (lo : 37 ≤ p) : ¬ p ∣ M := by
  have step (d : ℕ) (pos : 0 < d) (ds : d < 37) : p.Coprime d :=
    hp.coprime_iff_not_dvd.mpr (fun div => ds.not_ge ((Nat.le_of_dvd pos div).trans' lo))
  apply hp.coprime_iff_not_dvd.mp
  change p.Coprime (3*5*13*19*23)
  simp only [Nat.coprime_mul_iff_right]
  repeat' first | constructor | exact step _ (by decide) (by decide)

private lemma coverage {A T B p q W : ℕ} (ha : A.Prime) (ht : T.Prime) (hb : B.Prime)
    (hp : p.Prime) (hq : q.Prime) (al : 37 ≤ A) (ah : A < 113) (lt : 41 ≤ T) (at' : A < T)
    (tb : T+2 ≤ B) (bp : B+2 ≤ p)
    (pq : p+2 ≤ q) (qw : q ≤ W) (qw' : q ∣ W)
    (size : M*A*T*B*p*W < 10^21) : Covers (Div (M*A*T*B*p*W)) (74000*A*T*B*p*W) := by
  have tl : T ≤ 10000 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left M al) h.le) (show 10000 ≤ B by omega)) (show 10000 ≤ p by omega))
      (show 10000 ≤ W by omega)).trans_lt size
    norm_num [M] at this
  have b₀ : 43 ≤ B := by omega
  have bl : B ≤ 100000 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left M al) lt) h.le) (show 100000 ≤ p by omega))
      (show 100000 ≤ W by omega)).trans_lt size
    norm_num [M] at this
  have pl : p ≤ 500000 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left M al) lt) b₀) h.le) (show 500000 ≤ W by omega)).trans_lt size
    norm_num [M] at this
  have wl : W ≤ 4000000000 := by
    have low := (Nat.mul_le_mul_right W (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left M al) lt) b₀) (show 45 ≤ p by omega))).trans_lt size
    unfold M at low
    omega
  have ca := boost base_interval ha.pos (by omega) (outside ha al)
  have ct := boost ca ht.pos (by omega) (show ¬T ∣ M*A from by
    intro h
    exact at'.not_ge (Nat.le_of_dvd ha.pos ((ht.dvd_mul.mp h).resolve_left (outside ht (by omega)))))
  have sp := Nat.mul_le_mul (Nat.mul_le_mul_left 74000 al) lt
  have cb := boost ct hb.pos (by omega) (show ¬B ∣ M*A*T from by
    intro h
    rcases hb.dvd_mul.mp h with d|d
    · have := Nat.le_of_dvd ha.pos ((hb.dvd_mul.mp d).resolve_left (outside hb (by omega)))
      omega
    · have := Nat.le_of_dvd ht.pos d
      omega)
  have sp' := Nat.mul_le_mul sp b₀
  have outside3 {r : ℕ} (hr : r.Prime) (br : B < r) : ¬r ∣ M*A*T*B := by
    intro h
    rcases hr.dvd_mul.mp h with d|d
    · rcases hr.dvd_mul.mp d with l|l
      · have := Nat.le_of_dvd ha.pos ((hr.dvd_mul.mp l).resolve_left (outside hr (by omega)))
        omega
      · have := Nat.le_of_dvd ht.pos l
        omega
    · have := Nat.le_of_dvd hb.pos d
      omega
  have cp := boost cb hp.pos (by omega) (outside3 hp (by omega))
  have sp'' := Nat.mul_le_mul sp' (show 45 ≤ p by omega)
  apply boost cp (by omega) (by omega)
  intro h
  have := Nat.le_of_dvd hp.pos ((hq.dvd_mul.mp (qw'.trans h)).resolve_left (outside3 hq (by omega)))
  omega

-- Source: submitted/f865a9ce5e76bcb0f4ba.lean (via LTS Wiki)
-- The complement of a set representing the excess sums to n.
private lemma tiny_excess {n L : ℕ} (weird : n.Weird) (hc : Covers (Div n) L) (mn : M ∣ n)
    (nn : 0 < n) (odd : Odd n) (dv : 24 ∣ sigma 1 n) (ub : sigma 1 n ≤ 2*n+L) :
    sigma 1 n = 2*n+30 := by
  have ab := Nat.abundant_iff_sum_divisors.mp weird.1
  rw [sigma_one_apply] at dv ub ⊢
  obtain ⟨k,hk⟩ := odd
  have div3 : 3 ∣ n := dvd_trans (by decide : 3 ∣ M) mn
  by_contra ne
  let t := (∑ d ∈ n.divisors, d) - 2*n
  have rep : ∃ s : Finset ℕ, (∀ d ∈ s, Div n d) ∧ ∑ d ∈ s, d = t := by
    by_cases h : 50 ≤ t
    · exact hc t h (by unfold t; omega)
    have ex : ∃ s ∈ small.powerset, ∑ d ∈ s, d = t := by
      have cases : t = 6 ∨ t = 18 ∨ t = 42 := by unfold t at *; omega
      rcases cases with hh|hh|hh <;> rw [hh] <;> decide +kernel
    obtain ⟨s,hs,he⟩ := ex
    refine ⟨s, ?_,he⟩
    intro d hd
    have g : ∀ d ∈ small, d ∣ M ∧ d < M := by decide
    have a := g d (mem_powerset.mp hs hd)
    exact ⟨a.1.trans mn,a.2.trans_le (Nat.le_of_dvd nn mn)⟩
  obtain ⟨s,hs,he⟩ := rep
  have subset : s ⊆ n.properDivisors := fun d hd => Nat.mem_properDivisors.mpr (hs d hd)
  refine weird.2 ⟨nn,n.properDivisors \ s,sdiff_subset,?_⟩
  have sub := sum_sdiff (f := fun d : ℕ => d) subset
  have tot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  unfold t at he
  omega

private lemma backward {U V p q h n : ℕ} (pq : p ≤ q)
    (fit : feasible (U*p^h) (V*ps p h) q n) : feasible U V p (n+1) := by
  intro r l u
  have pp : 0 < p := by omega
  have step := fit r l (u.trans pq)
  have bound := ps_bound (p := p) (k := r-1) (by omega) h
  rw [Nat.sub_add_cancel (show 1 ≤ r by omega)] at bound
  suffices 2*U*(r-1)^(n+1)*p^h < V*r^(n+1)*p^h from Nat.lt_of_mul_lt_mul_right this
  calc
    _ = 2*(U*p^h)*(r-1)^n*(r-1) := by ring
    _ < V*ps p h*r^n*(r-1) := Nat.mul_lt_mul_of_pos_right step (by omega)
    _ = V*r^n*((r-1)*ps p h) := by ring
    _ ≤ V*r^n*(r*p^h) := Nat.mul_le_mul_left _ bound
    _ = _ := by ring

private lemma less {U V p i : ℕ} (weak : V*ps p (i+1) < 2*(U*p^(i+1))) : V < 2*U := by
  have h : p^(i+1) ≤ ps p (i+1) := by rw [ps]; omega
  rw [←mul_assoc] at weak
  exact Nat.lt_of_mul_lt_mul_right ((Nat.mul_le_mul_left V h).trans_lt weak)

private lemma prefix_dvd {U V Z Y : ℕ} (eq : V*Y = 2*(U*Z)+30) : (2*U).gcd V ∣ 30 := by
  have a := dvd_mul_of_dvd_left (Nat.gcd_dvd_right (2*U) V) Y
  rw [eq,←mul_assoc 2] at a
  have h := Nat.dvd_sub a (dvd_mul_of_dvd_left (Nat.gcd_dvd_left (2*U) V) Z)
  rwa [Nat.add_sub_cancel_left] at h

private lemma cap {A b c d : ℕ} (al : 37 ≤ A) (feas : feasible (K b c d) (J b c d) A 5) : A < 113 := by
  by_contra! ge
  have bound := Nat.mul_le_mul (Nat.mul_le_mul
    (ps_bound (k := 12) (p := 13) (by decide) (b+1))
    (ps_bound (k := 18) (p := 19) (by decide) (c+1)))
    (ps_bound (k := 22) (p := 23) (by decide) (d+1))
  have high := feas 113 (by decide) ge
  unfold K J at high
  norm_num at high bound
  linarith only [high,bound,Nat.zero_le (13^(b+1)*19^(c+1)*23^(d+1))]

private lemma end_bound {x q j : ℕ} (hq : q.Prime) (lq : 47 ≤ q) (pos : 0 < x) (cop : x.Coprime q)
    (defic : ∀ d ∈ (x*q^(j+1)).properDivisors, d.Deficient) :
    sigma 1 (x*q^(j+1)) ≤ 2*(x*q^(j+1)) + x*q^(j+1)/20 := by
  have hq1 : 1 < q^(j+1) := (show 1 < q by omega).trans_le (Nat.le_self_pow (by omega) _)
  have use := weak defic (dvd_mul_right x _) (lt_mul_of_one_lt_right pos hq1)
  rw [prod_sigma (cop.pow_right _),ps_sigma hq]
  have more := Nat.mul_le_mul use.le (ps_bound (k := 46) lq (j+1))
  have cut : 46*(sigma 1 x*ps q (j+1)) ≤ 94*(x*q^(j+1)) := by linarith only [more]
  omega

private lemma sigK (b c d : ℕ) : sigma 1 (K b c d) = J b c d := by
  have rule (x y z : ℕ) (hc : x.Coprime y) (hy : Nat.Prime y) :
      sigma 1 (x * y^z) = sigma 1 x * ps y z := by rw [prod_sigma (hc.pow_right _),ps_sigma hy]
  have s : sigma 1 15 = 24 := by
    rw [show 15 = 3^1*5^1 by decide,prod_sigma (by decide),ps_sigma (by decide),ps_sigma (by decide)]
    decide
  unfold K J
  rw [rule,rule,rule,s]
  all_goals first
    | decide +kernel
    | simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
      decide +kernel

private lemma copK {r : ℕ} (hr : r.Prime) (rl : 37 ≤ r) (b c d : ℕ) : (K b c d).Coprime r := by
  have cop (x : ℕ) (xl : 0 < x) (xh : x < r) : x.Coprime r :=
    (hr.coprime_iff_not_dvd.mpr (fun h => xh.not_ge (Nat.le_of_dvd xl h))).symm
  simp only [K,Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
  repeat' first | constructor | exact cop _ (by decide) (by omega)

private lemma mulCop {x p q k : ℕ} (c : x.Coprime q) (hp : p.Prime) (hq : q.Prime)
    (lt : p < q) : (x*p^k).Coprime q :=
  c.mul_left (((Nat.coprime_primes hp hq).mpr lt.ne).pow_left _)

private def F (A T b c d e f : ℕ) := 13^b*19^c*23^d*A^e*T^f

private lemma factor (A T b c d e f : ℕ) : K b c d*A^(e+1)*T^(f+1) = M*A*T*F A T b c d e f := by
  unfold K M F
  ring

private lemma select {A T B p q b c d e f g i j : ℕ}
    (ha : A.Prime) (ht : T.Prime) (hb : B.Prime)
    (al : 37 ≤ A) (ne : A ≠ 43) (lt : 41 ≤ T) (at' : A < T)
    (tb : T+2 ≤ B) (bp : B+2 ≤ p) (pq : p+2 ≤ q)
    (fit : feasible (K b c d) (J b c d) A 5)
    (fit4 : feasible (K b c d*A^(e+1)) (J b c d*ps A (e+1)) T 4)
    (fit3 : feasible (K b c d*A^(e+1)*T^(f+1)) (J b c d*ps A (e+1)*ps T (f+1)) B 3)
    (fit2 : feasible (K b c d*A^(e+1)*T^(f+1)*B^(g+1)) (J b c d*ps A (e+1)*ps T (f+1)*ps B (g+1)) p 2)
    (w : J b c d*ps A (e+1)*ps T (f+1)*ps B (g+1) < 2*(K b c d*A^(e+1)*T^(f+1)*B^(g+1)))
    (size : K b c d*A^(e+1)*T^(f+1)*B^(g+1)*p^(i+1)*q^(j+1) < 10^21)
    (eq : J b c d*ps A (e+1)*ps T (f+1)*ps B (g+1)*ps p (i+1)*ps q (j+1) =
      2*(K b c d*A^(e+1)*T^(f+1)*B^(g+1)*p^(i+1)*q^(j+1))+30) : False := by
  let u := K b c d
  let v := J b c d
  let x := u*A^(e+1)
  let y := v*ps A (e+1)
  let X := x*T^(f+1)
  let Y := y*ps T (f+1)
  have a₀ := ha.pos
  have t₀ := ht.pos
  have b₀ := hb.pos
  have p₀ : 0 < p := by omega
  have q₀ : 0 < q := by omega
  have ka : M ≤ u := by
    unfold u K
    change 15*13*19*23 ≤ _
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega : b+1 ≠ 0) _))
      (Nat.le_self_pow (by omega : c+1 ≠ 0) _)) (Nat.le_self_pow (by omega : d+1 ≠ 0) _)
  have up : 0 < u := lt_of_lt_of_le (by decide) ka
  have xp : 0 < X := by unfold X x; positivity
  have ml : M*37*41 ≤ X := Nat.mul_le_mul
    (Nat.mul_le_mul ka (al.trans (Nat.le_self_pow (by omega) _))) (lt.trans (Nat.le_self_pow (by omega) _))
  have len : i+1+(j+1) ≤ 6 := by
    by_contra! hi
    have lo : 45^7 ≤ p^(i+1)*q^(j+1) := by
      apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 45) hi)
      rw [pow_add]
      gcongr <;> omega
    rw [mul_assoc _ (p^(i+1))] at size
    have := (Nat.mul_le_mul (Nat.mul_le_mul ml
      ((show 43 ≤ B by omega).trans (Nat.le_self_pow (by omega : g+1 ≠ 0) _))) lo).trans_lt size
    norm_num [M] at this
  have sizeB : X*B^(g+1)*B^2 < 10^21 := by
    rw [sq,←mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ ((show B ≤ p by omega).trans (Nat.le_self_pow (by omega : i+1 ≠ 0) p)))
      ((show B ≤ q by omega).trans (Nat.le_self_pow (by omega : j+1 ≠ 0) q))).trans_lt size
  have gl : g < 5 := by
    by_contra! hi
    have low : 43^8 ≤ B^(g+1)*B^2 := by rw [←pow_add]; gcongr <;> omega
    rw [mul_assoc] at sizeB
    have := (Nat.mul_le_mul ml low).trans_lt sizeB
    norm_num [M] at this
  have size3 : X*B^3 < 10^21 := by
    rw [show B^3 = B*B^2 by ring,←mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left X (Nat.le_self_pow (by omega : g+1 ≠ 0) B))).trans_lt sizeB
  have sizeT : X*T^3 < 10^21 := (Nat.mul_le_mul_left X (Nat.pow_le_pow_left (by omega : T ≤ B) 3)).trans_lt size3
  have size4 : x*T^4 < 10^21 := by
    rw [show T^4 = T*T^3 by ring,←mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left x (Nat.le_self_pow (by omega : f+1 ≠ 0) T))).trans_lt sizeT
  have sizeA : x*A^4 < 10^21 := (Nat.mul_le_mul_left x (Nat.pow_le_pow_left at'.le 4)).trans_lt size4
  have size5 : u*A^5 < 10^21 := by
    rw [show A^5 = A*A^4 by ring,←mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left u (Nat.le_self_pow (by omega : e+1 ≠ 0) A))).trans_lt sizeA
  have extras : F A T b c d e f < 169229212 := by
    unfold X x u at sizeT
    rw [factor,mul_assoc] at sizeT
    have low := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M al) lt)
      (Nat.mul_le_mul_left (F A T b c d e f) (Nat.pow_le_pow_left lt 3))).trans_lt sizeT
    unfold M at low
    omega
  have capExp {x r n : ℕ} (l : 0 < x) (lim : 169229212 ≤ x^n) (sm : x^r < 169229212) : r < n := by
    by_contra! large
    exact sm.not_ge (lim.trans (Nat.pow_le_pow_right l large))
  have both {x y : ℕ} (xl : 0 < x) (yl : 0 < y) (sm : x*y < 169229212) :
      x < 169229212 ∧ y < 169229212 :=
    ⟨(Nat.le_mul_of_pos_right _ yl).trans_lt sm,(Nat.le_mul_of_pos_left _ xl).trans_lt sm⟩
  unfold F at extras
  obtain ⟨l₁,l₀⟩ := both (by positivity) (by positivity) extras
  obtain ⟨l₃,l₂⟩ := both (by positivity) (by positivity) l₁
  obtain ⟨l₅,l₄⟩ := both (by positivity) (by positivity) l₃
  obtain ⟨l₇,l₆⟩ := both (by positivity) (by positivity) l₅
  have row := cases_at ha al ne (cap al fit) ⟨b,capExp (by decide) (by decide) l₇⟩
    ⟨c,capExp (by decide) (by decide) l₆⟩ ⟨d,capExp (by decide) (by decide) l₄⟩
    size5 (fit A (by omega) le_rfl) ⟨e,capExp a₀ ((show 169229212 ≤ 37^6 by decide).trans
      (Nat.pow_le_pow_left al 6)) l₂⟩ sizeA (less (less w))
  change four x y A = true at row
  have eq6 : y*(ps T (f+1)*(ps B (g+1)*(ps p (i+1)*ps q (j+1)))) =
      2*(x*(T^(f+1)*(B^(g+1)*(p^(i+1)*q^(j+1)))))+30 := by
    simpa only [x,y,u,v,mul_assoc] using eq
  rw [four,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,decide_eq_true_eq] at row
  have ok := row.resolve_left (not_not.mpr (prefix_dvd eq6))
  have th : T < 250 := by
    by_contra! bad
    exact ok.1.not_gt (fit4 250 (by decide) bad)
  have all : ∀ i : Fin 209, (41+i.val).Prime → 41+i.val ∈ nextPrimes := by decide +kernel
  have mem := all ⟨T-41,by omega⟩
  dsimp only at mem
  rw [show 41+(T-41) = T by omega] at mem
  have part := List.all_eq_true.mp ok.2 T (mem ht)
  rw [Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at part
  have tri := part.resolve_left (not_le.mpr at') size4 (fit4 T (by omega) le_rfl)
    ⟨f,capExp t₀ ((show 169229212 ≤ 41^6 by decide).trans (Nat.pow_le_pow_left lt 6)) l₀⟩ sizeT (less w)
  apply triple_sound (i := i) (j := j) (g := g) xp hb (ht.odd_of_ne_two (by omega)) lt tb
    (by omega : B < p) (by omega : p < q) gl len tri fit3 fit2 _ _ w
  · simpa only [X,x,u,mul_assoc] using size
  · simpa only [X,Y,x,y,u,v,mul_assoc] using eq

set_option maxHeartbeats 3000000 in
private lemma finish {A T B p q b c d e f g i j : ℕ} (ha : A.Prime) (ht : T.Prime) (hb : B.Prime)
    (hp : p.Prime) (hq : q.Prime) (al : 37 ≤ A) (ne : A ≠ 43) (lt : 41 ≤ T) (at' : A < T)
    (tb : T+2 ≤ B) (bp : B+2 ≤ p) (pq : p+2 ≤ q)
    (size : K b c d*A^(e+1)*T^(f+1)*B^(g+1)*p^(i+1)*q^(j+1) < 10^21)
    (weird : (K b c d*A^(e+1)*T^(f+1)*B^(g+1)*p^(i+1)*q^(j+1)).Weird)
    (defic : ∀ x ∈ (K b c d*A^(e+1)*T^(f+1)*B^(g+1)*p^(i+1)*q^(j+1)).properDivisors,
      x.Deficient) : False := by
  have a₀ := ha.pos
  have t₀ := ht.pos
  have b₀ := hb.pos
  have p₀ := hp.pos
  have q₀ := hq.pos
  let x := K b c d*A^(e+1)*T^(f+1)*B^(g+1)*p^(i+1)
  let y := J b c d*ps A (e+1)*ps T (f+1)*ps B (g+1)*ps p (i+1)
  have pos : 0 < x := by unfold x K; positivity
  have co : x.Coprime q := mulCop (mulCop (mulCop (mulCop (copK hq (by omega) b c d)
    ha hq (by omega)) ht hq (by omega)) hb hq (by omega)) hp hq (by omega)
  have sig : sigma 1 x = y := by
    have cp : (K b c d*A^(e+1)*T^(f+1)*B^(g+1)).Coprime p := mulCop (mulCop (mulCop
      (copK hp (by omega) b c d) ha hp (by omega)) ht hp (by omega)) hb hp (by omega)
    have cb : (K b c d*A^(e+1)*T^(f+1)).Coprime B := mulCop (mulCop
      (copK hb (by omega) b c d) ha hb (by omega)) ht hb (by omega)
    have ct : (K b c d*A^(e+1)).Coprime T := mulCop (copK ht (by omega) b c d) ha ht at'
    have ca := copK ha al b c d
    unfold x y
    rw [prod_sigma (cp.pow_right _),prod_sigma (cb.pow_right _),prod_sigma (ct.pow_right _),
      prod_sigma (ca.pow_right _),ps_sigma hp,ps_sigma hb,ps_sigma ht,ps_sigma ha,sigK]
  have split : sigma 1 (x*q^(j+1)) = y*ps q (j+1) := by rw [prod_sigma (co.pow_right _),sig,ps_sigma hq]
  have w := weak defic (dvd_mul_right x (q^(j+1))) (lt_mul_of_one_lt_right pos
    ((show 1 < q by omega).trans_le (Nat.le_self_pow (by omega) _)))
  rw [sig] at w
  have ab := Nat.abundant_iff_sum_divisors.mp weird.1
  rw [←sigma_one_apply,split] at ab
  have zero : feasible (x*q^(j+1)) (y*ps q (j+1)) q 0 := by
    intro r _ _
    simpa only [pow_zero,mul_one] using ab
  have fit1 := backward (by omega : q ≤ q) zero
  unfold x y at fit1
  have fit2 := backward (by omega : p ≤ q) fit1
  have fit3 := backward (by omega : B ≤ p) fit2
  have fit4 := backward (by omega : T ≤ B) fit3
  have fit5 := backward at'.le fit4
  have ah := cap al fit5
  let W := F A T b c d e f * B^g * p^i * q^(j+1)
  have ff : x*q^(j+1) = M*A*T*B*p*W := by unfold x W;rw [factor];ring
  have wp : 0 < W := by unfold W F; positivity
  have qw : q ∣ W := dvd_mul_of_dvd_right (dvd_pow_self q (Nat.succ_ne_zero j)) _
  have cover := coverage (W := W) ha ht hb hp hq al ah lt at' tb bp pq (Nat.le_of_dvd wp qw) qw (by rw [←ff]; exact size)
  rw [←ff] at cover
  have mn : M ∣ x*q^(j+1) := by
    rw [ff]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right M A) T) B) p) W
  have odd : Odd (x*q^(j+1)) := by
    have oa := ha.odd_of_ne_two (by omega)
    have ot := ht.odd_of_ne_two (by omega)
    have ob := hb.odd_of_ne_two (by omega)
    have op := hp.odd_of_ne_two (by omega)
    have oq := hq.odd_of_ne_two (by omega)
    unfold x K
    repeat' first | apply Odd.mul | apply Odd.pow | assumption | decide
  have dv : 24 ∣ sigma 1 (x*q^(j+1)) := by
    rw [split]
    unfold y J
    repeat' first | exact dvd_refl _ | apply dvd_mul_of_dvd_left
  have ub := end_bound (j := j) hq (by omega) pos co defic
  have high : sigma 1 (x*q^(j+1)) ≤ 2*(x*q^(j+1))+74000*A*T*B*p*W := by
    rw [ff] at ub ⊢
    unfold M at ub ⊢
    simp only [mul_assoc] at ub ⊢
    omega
  have ex := tiny_excess (n := x*q^(j+1)) weird cover mn (by positivity) odd dv high
  rw [split] at ex
  exact select ha ht hb al ne lt at' tb bp pq fit5 fit4 fit3 fit2 (less w) size ex

private abbrev Fit (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private lemma fixed {r m : ℕ} {s xs} (h : List.Forall₂ Fit ((r,m,true) :: s) xs) :
    ∃ ys, List.Forall₂ Fit s ys ∧ xs = (r,m)::ys := by
  obtain ⟨⟨a,b⟩,ys,hx,hy,rfl⟩ := List.forall₂_cons_left_iff.mp h
  exact ⟨ys,hy,by rw [show r = a from hx.2.1, show m = b from hx.2.2.2 rfl]⟩

private lemma flexible {r : ℕ} {s xs} (h : List.Forall₂ Fit ((r,1,false) :: s) xs) :
    ∃ k ys, List.Forall₂ Fit s ys ∧ xs = (r,k+1)::ys := by
  obtain ⟨⟨a,b⟩,ys,hx,hy,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hb : 1 ≤ b := hx.2.2.1
  exact ⟨b-1,ys,hy,by rw [show r = a from hx.2.1,Nat.sub_add_cancel hb]⟩

end FiveTail
open FiveTail

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
  refine ⟨?_,?_,?_⟩
  · intro xs ys input _
    obtain ⟨hx,hy,hsize⟩ := input
    obtain _ | ⟨⟨T,k⟩,ys⟩ := ys
    · simp at hsize
    obtain _ | ⟨⟨B,l⟩,ys⟩ := ys
    · simp at hsize
    have ln : ys.length = 2 := by simpa using hsize
    obtain ⟨⟨p,r⟩,⟨q,s⟩,rfl⟩ := List.length_eq_two.mp ln
    obtain ⟨lt,_,ht,_,hf,tb,_,hb,_,hg,bp,_,hp,_,hi,pq,_,hq,_,hj,_⟩ := hy
    obtain ⟨_,h1,rfl⟩ := fixed hx
    obtain ⟨_,h2,rfl⟩ := fixed h1
    obtain ⟨b,_,h3,rfl⟩ := flexible h2
    obtain ⟨c,_,h4,rfl⟩ := flexible h3
    obtain ⟨d,_,h5,rfl⟩ := flexible h4
    obtain ⟨e,_,h6,rfl⟩ := flexible h5
    rw [List.forall₂_nil_left_iff.mp h6]
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
    obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    change T+2 ≤ B at tb
    change B+2 ≤ p at bp
    change p+2 ≤ q at pq
    have tl : 41 ≤ T := by
      change 39 ≤ T at lt
      by_contra! low
      interval_cases T <;> norm_num at ht
    simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,pow_one]
    simpa only [K,mul_assoc,show (15 : ℕ) = 3*5 from rfl] using
      finish (A := 37) (b := b) (c := c) (d := d) (e := e) (f := f) (g := g) (i := i) (j := j)
        (by decide) ht hb hp hq (by omega) (by omega) (by omega) (by omega) tb bp pq
  · intro xs ys input _
    obtain ⟨hx,hy,hsize⟩ := input
    obtain _ | ⟨⟨T,k⟩,ys⟩ := ys
    · simp at hsize
    obtain _ | ⟨⟨B,l⟩,ys⟩ := ys
    · simp at hsize
    have ln : ys.length = 2 := by simpa using hsize
    obtain ⟨⟨p,r⟩,⟨q,s⟩,rfl⟩ := List.length_eq_two.mp ln
    obtain ⟨lt,_,ht,_,hf,tb,_,hb,_,hg,bp,_,hp,_,hi,pq,_,hq,_,hj,_⟩ := hy
    obtain ⟨_,h1,rfl⟩ := fixed hx
    obtain ⟨_,h2,rfl⟩ := fixed h1
    obtain ⟨b,_,h3,rfl⟩ := flexible h2
    obtain ⟨c,_,h4,rfl⟩ := flexible h3
    obtain ⟨d,_,h5,rfl⟩ := flexible h4
    obtain ⟨e,_,h6,rfl⟩ := flexible h5
    rw [List.forall₂_nil_left_iff.mp h6]
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
    obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    change T+2 ≤ B at tb
    change B+2 ≤ p at bp
    change p+2 ≤ q at pq
    change 43 ≤ T at lt
    simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,pow_one]
    simpa only [K,mul_assoc,show (15 : ℕ) = 3*5 from rfl] using
      finish (A := 41) (b := b) (c := c) (d := d) (e := e) (f := f) (g := g) (i := i) (j := j)
        (by decide) ht hb hp hq (by omega) (by omega) (by omega) (by omega) tb bp pq
  · intro xs ys input _
    obtain ⟨hx,hy,hsize⟩ := input
    obtain _ | ⟨⟨A,h⟩,ys⟩ := ys
    · simp at hsize
    obtain _ | ⟨⟨T,k⟩,ys⟩ := ys
    · simp at hsize
    obtain _ | ⟨⟨B,l⟩,ys⟩ := ys
    · simp at hsize
    have ln : ys.length = 2 := by simpa using hsize
    obtain ⟨⟨p,r⟩,⟨q,s⟩,rfl⟩ := List.length_eq_two.mp ln
    obtain ⟨al,_,ha,_,he,lt,_,ht,_,hf,tb,_,hb,_,hg,bp,_,hp,_,hi,pq,_,hq,_,hj,_⟩ := hy
    obtain ⟨_,h1,rfl⟩ := fixed hx
    obtain ⟨_,h2,rfl⟩ := fixed h1
    obtain ⟨b,_,h3,rfl⟩ := flexible h2
    obtain ⟨c,_,h4,rfl⟩ := flexible h3
    obtain ⟨d,_,h5,rfl⟩ := flexible h4
    rw [List.forall₂_nil_left_iff.mp h5]
    obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    change 45 ≤ A at al
    change A+2 ≤ T at lt
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
    obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    change T+2 ≤ B at tb
    change B+2 ≤ p at bp
    change p+2 ≤ q at pq
    simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,pow_one]
    simpa only [K,mul_assoc,show (15 : ℕ) = 3*5 from rfl] using
      finish (A := A) (b := b) (c := c) (d := d) (e := e) (f := f) (g := g) (i := i) (j := j)
        ha ht hb hp hq (by omega) (by omega) (by omega) (by omega) tb bp pq

