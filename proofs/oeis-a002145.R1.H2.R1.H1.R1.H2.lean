import OMAReductions.R_oeis_a002145_R1_H2_R1_H1_R1

-- Credit: @para1lel
/-
Cover the surviving primes by translating the two prime masks modulo six.
Each bit represents a possible index i in p = 6(a+i)+r. Windows overlap by
200 indices so every tested p has room for all shifts to its left.

Wheel sieve, proofs and packed inverse data adapted from @ksepehr, PR #272451.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ca629a8a8b4e614887d41d2c71a0dc2d2064008/proofs/OeisA238902.conjecture_1.R1.H1.R2.H2.lean (via LTS Wiki)
The initial sieve is by @Eloitor, PR #263289.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/57889e416bae2215a96fde189ed823321b3e04f6/reductions/OeisA238902.conjecture_1.R1.H1.R2.lean (via LTS Wiki)
-/
namespace PrimeWindows

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/OeisA238902.conjecture_2.R1.H1.lean (via LTS Wiki)
theorem geo_succ {q : ℕ} (hq : 2 ≤ q) (L : ℕ) :
    (q ^ (L + 1) - 1) / (q - 1) = q * ((q ^ L - 1) / (q - 1)) + 1 := by
  obtain ⟨s, hs⟩ : q - 1 ∣ q ^ L - 1 := by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 L
  have h1 : 1 ≤ q ^ L := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ q ^ (L + 1) := Nat.one_le_pow _ _ (by omega)
  have hpos : 0 < q - 1 := by omega
  have key : q ^ (L + 1) - 1 = (q - 1) * (q * s + 1) := by
    zify [h1, h2, (by omega : 1 ≤ q)] at hs ⊢
    rw [pow_succ]
    have hsm := congrArg (fun z : ℤ => (q : ℤ) * z) hs
    nlinarith only [hsm]
  rw [key, hs, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]

theorem stripe {d : ℕ} (hd : 0 < d) (L i : ℕ) (hi : i < d * L) :
    (((2^d)^L - 1) / (2^d - 1)).testBit i = true ↔ d ∣ i := by
  induction L generalizing i with
  | zero => simp at hi
  | succ L ih =>
    have h : 2 ≤ 2^d := (show 2 ≤ 2^1 by decide).trans (Nat.pow_le_pow_right (by decide) hd)
    rw [geo_succ h, Nat.testBit_two_pow_mul_add _ (show 1 < 2^d by omega)]
    rw [Nat.mul_succ] at hi
    split_ifs with hs
    · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      exact ⟨fun e => e.symm ▸ dvd_zero d, fun dv => Nat.eq_zero_of_dvd_of_lt dv hs⟩
    · rw [ih _ (by omega)]
      exact ⟨fun dv => by simpa [Nat.sub_add_cancel (by omega : d ≤ i)] using Nat.dvd_add dv (dvd_refl d),
         fun dv => Nat.dvd_sub dv (dvd_refl d)⟩

/-- Sieve the entire initial interval with one bit per integer. Each stripe begins at 2d. -/
theorem bit_sieve (N : ℕ) (ds : List ℕ)
    (hall : ∀ p : ℕ, p.Prime → p * p < N → p ∈ ds) (hds : ∀ d ∈ ds, 2 ≤ d)
    {i : ℕ} (hi : i < N) :
    (ds.foldl (fun B d =>
      let M := (((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^N-1) ^^^ 3)).testBit i = true ↔ i.Prime := by
  have aux (l : List ℕ) (hl : ∀ d ∈ l, 2 ≤ d) (B : ℕ) :
      (l.foldl (fun B d =>
        let M := (((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)
        B ^^^ (B &&& M)) B).testBit i = true ↔
      B.testBit i = true ∧ ∀ d ∈ l, ¬ (2*d ≤ i ∧ d ∣ i) := by
    induction l generalizing B with
    | nil => simp
    | cons d l ih =>
      have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) (hl d List.mem_cons_self)
      have bound := Nat.lt_mul_div_succ N hd
      have hm : ((((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)).testBit i = true ↔
          2*d ≤ i ∧ d ∣ i := by
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, stripe hd _ _ (by omega)]
        have dv : d ∣ 2*d := dvd_mul_left _ _
        exact ⟨fun ⟨a,b⟩ => ⟨a, by simpa [Nat.sub_add_cancel a] using Nat.dvd_add b dv⟩,
          fun ⟨a,b⟩ => ⟨a, Nat.dvd_sub b dv⟩⟩
      rw [List.foldl_cons, ih (fun e he => hl e (List.mem_cons_of_mem d he)),
        List.forall_mem_cons, ← hm, Nat.testBit_xor, Nat.testBit_land]
      cases B.testBit i <;> simp
      grind
  rw [aux ds hds]
  have hinit : ((2^N-1) ^^^ 3).testBit i = true ↔ 2 ≤ i := by
    rw [show (3:ℕ) = 2^2-1 by decide, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
      Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_xor, Bool.not_eq_true',
      decide_eq_false_iff_not]
    omega
  rw [hinit]
  constructor
  · rintro ⟨h2, hn⟩
    by_contra hc
    have hp := Nat.minFac_prime (show i ≠ 1 by omega)
    have hs := Nat.minFac_sq_le_self (show 0 < i by omega) hc
    rw [sq] at hs
    exact hn _ (hall _ hp (hs.trans_lt hi))
      ⟨(Nat.mul_le_mul_right _ hp.two_le).trans hs, Nat.minFac_dvd i⟩
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro d hd ⟨h, dv⟩
    have := hds d hd
    rcases hp.eq_one_or_self_of_dvd d dv with e | e <;> omega


/-- Double the number of repeats at every step. -/
def bands (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let x := bands d k
    x ||| (x <<< (d <<< k))

def stripeFor (n d : ℕ) := bands d ((n/d+1).log2+1)

theorem bands_bit {d : ℕ} (hd : 0 < d) (k j : ℕ) :
    (bands d k).testBit j = true ↔ j < d*2^k ∧ d ∣ j := by
  induction k generalizing j with
  | zero =>
    rw [bands,Nat.testBit_one_eq_true_iff_self_eq_zero,pow_zero,mul_one]
    exact ⟨fun e => e.symm ▸ ⟨hd,dvd_zero _⟩,fun h => Nat.eq_zero_of_dvd_of_lt h.2 h.1⟩
  | succ k ih =>
    rw [bands,Nat.testBit_or, Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_iff,Nat.shiftLeft_eq,ih,ih,pow_succ,← mul_assoc]
    have hdv : d ∣ d*2^k := dvd_mul_right _ _
    constructor
    · rintro (⟨a,b⟩|⟨a,b,c⟩)
      · exact ⟨by omega,b⟩
      · exact ⟨by omega,by simpa [Nat.sub_add_cancel a] using Nat.dvd_add c hdv⟩
    · rintro ⟨a,b⟩
      by_cases h : j < d*2^k
      · exact Or.inl ⟨h,b⟩
      · exact Or.inr ⟨by omega,by omega,Nat.dvd_sub b hdv⟩

lemma stripeFor_bit {d S x : ℕ} (hd : 0 < d) (hx : x < S+d) :
    (stripeFor S d).testBit x = true ↔ d ∣ x := by
  rw [stripeFor,bands_bit hd,and_iff_right_iff_imp]
  intro
  have h := Nat.lt_log2_self (n:=S/d+1)
  have h' := Nat.mul_le_mul_left d h
  rw [Nat.mul_succ,Nat.mul_succ] at h'
  exact hx.trans_le (by have := Nat.lt_mul_div_succ S hd; rw [Nat.mul_succ] at this; omega)

/-- A word stores a prime and the inverse of six modulo that prime. -/
def composites (ps : List ℕ) (a S r : ℕ) : ℕ :=
  ps.foldl (fun (B c : ℕ) =>
    let p := c%65536
    let v := c/65536
    let M := stripeFor S p >>> ((a + r*v)%p)
    B ||| M) 0

def correct (ps : List ℕ) (D : ℕ) : Prop :=
  (∀ p : ℕ, p.Prime → 5 ≤ p → p < D → ∃ c ∈ ps, p=c%65536) ∧
  (∀ c ∈ ps, 5 ≤ c%65536 ∧ c%65536 < D ∧ 6*(c/65536) ≡ 1 [MOD c%65536])

lemma progression {p v : ℕ} (he : 6*v ≡ 1 [MOD p]) (a r i : ℕ) :
    p ∣ (a+r*v)%p+i ↔ p ∣ 6*(a+i)+r := by
  have m : p ∣ (a+r*v)%p+i ↔ p ∣ a+r*v+i := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod,Nat.dvd_iff_mod_eq_zero]
  rw [m]
  have hm : 6*(a+r*v+i) ≡ 6*(a+i)+r [MOD p] := by
    convert (he.mul_left r).add_left (6*(a+i)) using 1 <;> ring
  have hn : (6*(a+i)+r)*v ≡ a+r*v+i [MOD p] := by
    convert (he.mul_left (a+i)).add_right (r*v) using 1 <;> ring
  constructor
  · intro h
    exact Nat.modEq_zero_iff_dvd.mp (hm.symm.trans (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_right h 6)))
  · intro h
    exact Nat.modEq_zero_iff_dvd.mp (hn.symm.trans (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left h v)))

lemma nonsmall {a i r p : ℕ} (hr : r=1 ∨ r=5) (hp : Nat.Prime p)
    (hd : p ∣ 6*(a+i)+r) : 5 ≤ p := by
  have := hp.two_le
  have h : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
  by_contra! e
  have h' : p = 2 ∨ p = 3 := by omega
  rcases h' with rfl|rfl <;> omega

end PrimeWindows

/- # Decoding the two residue classes of a wheel -/
namespace PrimeWindows

theorem comp_spec {ps : List ℕ} {D a S i r : ℕ} (hc : correct ps D)
    (ha : D ≤ 6*a) (hd : 6 ≤ D) (hb : 6*(a+S) ≤ D*D)
    (hr : r=1 ∨ r=5) (hi : i < S) :
    (composites ps a S r).testBit i = false ↔ Nat.Prime (6*(a+i)+r) := by
  have aux (l : List ℕ) (hl : ∀ c ∈ l, 5 ≤ c%65536 ∧ c%65536 < D ∧
      6*(c/65536) ≡ 1 [MOD c%65536]) (B : ℕ) :
      (l.foldl (fun (B c : ℕ) =>
        let p := c%65536
        let v := c/65536
        let M := stripeFor S p >>> ((a + r*v)%p)
        B ||| M) B).testBit i = false ↔
      B.testBit i = false ∧ ∀ c ∈ l, ¬ c%65536 ∣ 6*(a+i)+r := by
    induction l generalizing B with
    | nil => simp
    | cons c l ih =>
      obtain ⟨h5,_,he⟩ := hl c List.mem_cons_self
      have hp : 0 < c % 65536 := by omega
      have hs := Nat.mod_lt (a+r*(c/65536)) hp
      have hit : ((stripeFor S (c%65536)) >>> ((a+r*(c/65536))%(c%65536))).testBit i = true ↔
          c%65536 ∣ 6*(a+i)+r := by
        rw [Nat.testBit_shiftRight,stripeFor_bit hp (by omega),progression he]
      rw [List.foldl_cons,ih (by exact fun z hz => hl z (List.mem_cons_of_mem c hz)),
        List.forall_mem_cons,Nat.testBit_or,Bool.or_eq_false_iff,← hit]
      simp [and_assoc]
  unfold composites
  rw [aux ps hc.2, Nat.zero_testBit,eq_self,true_and]
  constructor
  · intro hn
    by_contra h
    have hlow : 2 ≤ 6*(a+i)+r := by omega
    have hp := Nat.minFac_prime (show 6*(a+i)+r ≠ 1 by omega)
    have hdiv := Nat.minFac_dvd (6*(a+i)+r)
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < 6*(a+i)+r) h
    have hlt : Nat.minFac (6*(a+i)+r) < D := by
      by_contra! hge
      have hm := Nat.mul_le_mul hge hge
      rw [sq] at hsq
      omega
    obtain ⟨c,hm,he⟩ := hc.1 _ hp (nonsmall hr hp hdiv) hlt
    exact hn c hm (he ▸ hdiv)
  · intro h c hm hv
    obtain ⟨h5,hD,_⟩ := hc.2 c hm
    rcases h.eq_one_or_self_of_dvd _ hv with he|he <;> omega

def primeBits (ps : List ℕ) (a S r : ℕ) : ℕ :=
  let m := 2^S-1
  m ^^^ (m &&& composites ps a S r)

lemma bits_spec {ps : List ℕ} {D a S i r : ℕ} (hc : correct ps D)
    (ha : D ≤ 6*a) (hd : 6 ≤ D) (hb : 6*(a+S) ≤ D*D)
    (hr : r=1 ∨ r=5) (hi : i < S) :
    (primeBits ps a S r).testBit i = true ↔ Nat.Prime (6*(a+i)+r) := by
  simp only [primeBits,Nat.testBit_xor,Nat.testBit_land,Nat.testBit_two_pow_sub_one,
    decide_eq_true hi,Bool.true_and,Bool.true_xor,Bool.not_eq_true']
  exact comp_spec hc ha hd hb hr hi

def hits (ps : List ℕ) : ℕ := ps.foldl (fun m c => m ||| (1 <<< (c%65536))) 12

lemma hits_spec {ps : List ℕ} {i : ℕ} (hi : 5 ≤ i)
    (hv : (hits ps).testBit i=true) : ∃ c ∈ ps, i=c%65536 := by
  have aux (l : List ℕ) (m : ℕ) (h : (l.foldl (fun m c => m ||| (1 <<< (c%65536))) m).testBit i=true) :
      m.testBit i=true ∨ ∃ c ∈ l, i=c%65536 := by
    induction l generalizing m with
    | nil => exact Or.inl h
    | cons c l ih =>
      rcases ih _ h with hm|⟨j,hj,he⟩
      · rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
          decide_eq_true_iff,Nat.testBit_one_eq_true_iff_self_eq_zero] at hm
        rcases hm with hm|⟨h₁,h₂⟩
        · exact Or.inl hm
        · exact Or.inr ⟨c,List.mem_cons_self,by omega⟩
      · exact Or.inr ⟨j,List.mem_cons_of_mem c hj,he⟩
  apply (aux ps 12 hv).resolve_left
  have hl : 12 < 2^i := lt_of_lt_of_le (by decide : 12 < 2^5)
    (Nat.pow_le_pow_right (by decide) hi)
  rw [Nat.testBit_eq_false_of_lt hl]
  decide

def basic (D : ℕ) : ℕ :=
  (List.range' 2 254).foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(D/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^D-1) ^^^ 3)

lemma supply {ps : List ℕ} {D : ℕ} (hl : D ≤ 65536) (hp : basic D = hits ps)
    (hv : ps.all (fun c => decide (5 ≤ c%65536 ∧ c%65536 < D ∧
      6*(c/65536) % (c%65536) = 1)) = true) : correct ps D := by
  constructor
  · intro p h h5 hD
    apply hits_spec h5
    rw [← hp]
    unfold basic
    apply (bit_sieve D (List.range' 2 254) _ _ hD).mpr h
    · intro q hq hsq
      have ht := hq.two_le
      have hx : q < 256 := by nlinarith
      exact List.mem_range'.mpr ⟨q-2, by omega, by omega⟩
    · intro q hq
      obtain ⟨i, _, rfl⟩ := List.mem_range'.mp hq
      omega
  · intro c hc
    obtain ⟨h₁,h₂,h₃⟩ := of_decide_eq_true (List.all_eq_true.mp hv c hc)
    exact ⟨h₁,h₂,h₃.trans (Nat.mod_eq_of_lt (by omega : 1 < c%65536)).symm⟩

/-- Field zero is least significant. The width is measured in bits. -/
def unpack (data width i : ℕ) := (data >>> (width*i)) % 2^width

def supplyList (data n : ℕ) := (List.range n).map (unpack data 32)

def primes := supplyList 0x207726f5207226ef206326dd067926d5205426cb067726c9067626c3204026b3203b26ad0670269f202c269b2022268f20182683066b2681066a267b0668266f066726691fff26651ff526591ff026530662264b0660263f1fdc263b1fd726351fcd2629065c2627065926150658260f1fb4260b1faf26051fa525f9065425f71f9125e1064f25d91f8225cf064d25cd1f7325bd1f6925b11f6425ab1f5a259f0645259d064425971f5025931f4b258d1f412581063e25730638254f1f14254b063625430635253d063325311ef62527062f2519062e2513062c2507062b2501062a24fb1ece24f7062924f51eba24df062524dd1eb524d9062424d71eab24cd062224cb062124c51e9c24bb1e9724b51e9224af061b24a1061a249b1e6f24851e6a247f0615247d1e6524790612246b1e5624670610245f060d244d1e382443060b24411e33243d060724291e152419060424170602240b0601240505ff23f905fe23f31df223ef1de823e31de323dd05f923d505f723c91dcf23c51dca23bf05f323b11dbb23ad1db623a71da723951da2238f1d9823831d84236b05e623631d7523591d70235305e3235105e123451d57233505de23331d52232f1d4d232905dc23271d34230b05d7230905d6230305d422f71d1b22ed05d122e51d1122e11d0c22db1cf322bd1cee22b705c622a31cda229f05c5229d05c322911cc6228705c1228505c0227f1cb7227505be227305bc22671ca8226305b8224f1c94224b1c85223905b3223105b2222b05b122251c7122211c6c221b1c62220f1c5d22091c58220305aa21fb05a921f51c4921f105a721e91c3f21e505a521dd05a421d71c2621c71c2121c11c1721b5059e21b31c1221af059b21a11bfe2197059921951bef21850595217d1be021730590215f1bcc215b058f21591bc2214f1bbd2149058b2141058921351b9021131b8b210d058020ff1b7c20fb1b7220ef057d20ed057c20e71b6820e31b4f20c5057620c31b4520b9057320b1057220ab1b3120a11b1d20891b13207d1b0e2077056720691aff2065056620631afa205f056320511aeb204d1ae62047055e2033055d202d1acd2029055c20271ac3201d055a201b1ab920111aaa1fff1aa01ff305521feb1a961fe71a911fe1054e1fd3054a1fbb05491fb505481faf1a5f1fa505451f9d1a551f9905441f9705431f9105411f851a3c1f7b1a371f75053c1f671a191f511a141f4b05371f491a051f3919ec1f1b19e21f0f052d1f0d052b1f0119d31efd19ce1ef705281eef05261ee305251edd05221ecb19a61ec705211ec519a11ec1199c1ebb051d1ead051b1ea105191e9505181e8f05171e8905131e71195b1e6d19421e4f050d1e4d193d1e4919331e3d05081e2f19241e2b191f1e2505041e1719101e1305021e0b19061e0719011e0104ff1df918f71df504fb1de104fa1ddb18de1dd718cf1dc504f41db718c01db318b61da704f11da504f01d9f04ef1d9918a71d95189d1d8904ec1d8718931d7d04ea1d7b04e91d7518891d7104e71d6904e61d6304e51d5d18701d5304e21d4b18611d4104e01d3f04df1d3918571d3518481d2304db1d2104da1d1b04d71d0918251cf918201cf318111ce117fd1cc917ee1cb704c91cb517df1ca504c61ca317d51c9917cb1c8d04c21c8b17c11c8104be1c7304b91c5504b81c4f17941c4b178f1c4504b51c3d17801c33177b1c2d04b21c2b17761c2704af1c1904ae1c13175d1c09174e1bf704a81bef17351bd904a41bd704a31bd104a11bc504a01bbf049c1ba717031b9d16f91b9104961b8316ea1b7f16e01b7304921b6b04911b65048f1b5916c71b5516c21b4f048c1b47048b1b41048a1b3b16ae1b3716a91b3104881b2f169f1b2504861b2304811b0504801aff167c1afb047e1af316681ae3165e1ad704791ad504781acf04771ac916451ab904731ab1163b1aad04721aab16361aa7046e1a93161d1a89046c1a8716131a7d046a1a7b16041a6b04671a6904631a5115eb1a4d04601a3f15d71a3515d21a2f045d1a2d15c81a23045b1a2115be1a1715b91a1115af1a0504561a03045519fd159b19ed158c19db158219cf044c19c7044919b5156919b1156419ab044719a9044619a315551999044419971550199315411981043f1979043a195b1519195104371949150f1945150019330433193114ec191b14e7191514d318fd042918f514c418eb14bf18e514ba18df14b518d9042418d7042318d114a618c714a118c1041f18b9041e18b3041d18ad041c18a71483189d041a189b0418188f146f1885146a187f0415187d04141877041318711456186714471855040d184d143d184914381843040a183b142e1837040918350405181d1410181314061807040017ff13f717f503fe17f313ed17e903fb17e103f917d513d417cb03f717c913ca17bf13c517b913c017b303f117a503f0179f13ac179b13a7179503ed178d03ea177b138e177703e6176303e5175d1361174103de173303dc17271348172303d8170f03d71709132516f903d416f7131b16ed03d216eb03d116e5131116e1130c16db03cf16d903ce16d3130216cf12f816c312f316bd03c916b503c816af03c716a912da169f03c4169712d0169312b7167512b2166f03bd166d12ad166903b9165503b8164f128f164503b5163d128516391280163303b11625126c161b03af16191267161503ae16131262160f125d160903ac1607124e15f703a415d7122b15cd03a115c5122115c1121c15bb121715b5039a159b11fe159711f915910398158f0396158311ea157f0395157d0392156b11d61567039115650390155f11bd154911b81543038b154111b3153d11ae153711a4152b03871529119f1525119a151f03841517038315110382150b03811505037c14e7116814e3037914d5115414cb037514bd037414b7037314b1113114a10370149f036f1499036d148d03691475110914710368146f1104146b10f5145910eb144d0361144510dc143b035e143310d2142f035b1421035a141b10aa13ff10a513f910a013f3109b13ed035213eb035013df034f13d9108713d5107813c3034a13bb034813af105a139f0345139d10501393034313910342138b1046138710411381103c137b033d136d102d1369033c13671023135d101e13570338134f03371349100f134503361343033413370ffb132d0ff61327032f1319032d130d032c13070fd312fd0fba12df032312d10fab12cd0fa112c1032012bf031f12b90f9712b5031e12b30f9212af0f7e12970318128f0315127d0f6512790f601273031312710310125f030e1253030c1247030b12410f2e12370f2912310f24122b03071229030612230f1a121f0305121d0f0b120d0efc11fb0ef711f50ef211ef02fc11e70ede11d70ed911d10ecf11c502f611c302f211ab0eb611a702f111a50eb111a10eac119b02ed118d0e98118302eb118102e8116f02e7116902e611630e7a115f0e7511590e66114702e1114502df113902dd112d02dc112702d911150e34110b0e2f110502d510fd0e2010f302d310f10e1610e70dfd10c902cb10c102ca10bb0de910b102c810af0ddf10a502c610a302c5109d0dd0109302c310910dc6108702c110850dbc107b02bf107902be10730dad10690d9910510d8a103f02b5103d0d85103902b2102b02b110250d71102102b0101f0d62100f0d5810030d530ffd02aa0ffb02a80fef02a70fe90d350fd90d300fd302a30fd10d1c0fbb0d170fb5029e0fb3029d0fad029c0fa70d080fa3029b0fa102990f950cea0f7f02920f6b0cd60f670ccc0f5b028f0f59028e0f530cc20f4f028d0f4d028c0f470cb80f430ca90f3102870f290c9f0f2502840f170c8b0f0d02820f0b0c860f07027f0ef90c720eef027d0eed027a0edb02790ed50c590ed102760ec30c450eb902740eb702730eb10c2c0e9b0c270e950c220e8f026c0e870c130e7d02690e750c090e710c040e6b02650e5d0bf50e5902640e5702620e4b0bdc0e3b0bd70e350bd20e2f025c0e27025b0e210bc30e1d0bbe0e1702570e090baa0dff02550dfd0ba00df30b960de702510de50b8c0ddb0b870dd5024e0dd3024d0dcd0b7d0dc9024c0dc70b730dbd0b6e0db70b640dab02460da30b4b0d8d02420d8b0b460d8702410d850b410d81023f0d790b2d0d6902390d5502380d4f0b0a0d3f02350d3d0afb0d2d02320d2b0af10d2102300d1f022e0d130ae20d0f0ad80d03022b0d01022a0cfb0ace0cf70ac90cf10ac40ceb0abf0ce502260ce30aa60cc70a9c0cbb021f0cb90a970cb5021e0cb30a830c9d02190c950a790c9102170c8902160c8302140c770a600c730a5b0c6d0a510c6102100c5f0a4c0c5b020b0c410a290c3102080c2f0a1f0c2502030c1102020c0b0a060c0709fc0bfb09f70bf509ed0be901fb0be109e30bdd01f80bcf09d40bcb01f60bc309c50bb901f40bb709ac0b9b01ef0b9901ee0b9301ed0b8d099d0b8901ea0b7b01e80b6f097f0b6501e50b5d01e40b5701e30b5109660b4701e00b3f01dd0b2d094d0b2909480b2301da0b1b01d90b1509390b1101d60b0309200af301d30af1091b0aed09160ae701d10ae501cf0ad909020acf01cb0ac108f30abd01c90ab508e40aab01c70aa908da0a9f08d50a9901c40a9708d00a9301c20a8b01c10a8508c10a8101c00a7f08bc0a7b08b70a7508b20a6f01bc0a6708a80a6301bb0a61089e0a5701b70a4901b50a3d08850a3901b30a3108710a2101b00a1f01ae0a13085309fd084e09f701a909f501a809ef084409eb01a609e3083509d9082609c7019d09ad080d09a9080809a3019a099b0198098f0197098907ef098501940977019309710192096b0190095f018f095907c7095507c2094f018d094d07bd094907b80943018909350188092f07a4092b079f0925018609230185091d0786090701810905017f08f9077708f5077208ef076d08e9017b08e1076308dd017a08db075408cb017608c3074a08bf017508bd073b08ad017108a50170089f072c089b07180883070908710167086906fa085f0165085d06f5085906f008530163085106e108410160083f015e083306cd0829015c082706c80823015b0821015908150158080f06af0805015407f7069b07ed015207eb069107e1068c07db014e07d3068207cf014d07cd067d07c9067807c3014a07bb014907b5065a079f0145079d064b078d0142078b013f0779013e0773013d076d013b0761061e075701390755061907510138074f0614074b060f07450134073705f607270130071f012e071305dd070905d306fd012a06fb05ce06f705c906f105ba06df05b506d905b006d305ab06cd012106c5059c06bb011f06b9011d06ad058806a3011b06a10583069d056f068501160683056a067f0565067901110665054c065b05470655010e0653010d064d053d0649010c0647010b06410533063d0108062f0524062b01060623051a061f0104061701030611050b060d0506060704fc05fb00fe05f300fc05e700fa05db00f905d504d905d100f805cf04d405cb00f705c904ca05bf04c005b304bb05ad00f205ab04b605a700f0059f00ef059904a7059500ee059304a2058f00eb0581048e0577047f056500e5055d00e4055700e305510452052f044d052900dc052700da051b043e051700d90515043905110434050b00d7050900d60503042a04ff00d504fd00d204eb041104e1040704d5040204cf00cd04cd00cc04c700cb04c103f304bd03e904b100c704a900c604a300c5049d03d0049300c2048b03c1048100c0047f03ad046903a8046303a3045d00b9045500b8044f00b70449038f044500b60443038a043f037b042d0376042700b10425036c041b00af04190362040f035d040900ac0407035303fd00aa03fb00a903f5034903f1033f03e5033a03df00a403d700a303d100a203cb032603c7009f03b9009e03b3009d03ad030d03a9009b03a102fe03970098038f02f4038b0094037702e003730093037102db036d0090035f02cc035b008f035902c70355008c034702b3033d008a033b02ae03370089033502a4032b008703290085031d029003130081030502810301007f02f9027702f5027202ef007c02e7026802e3026302dd025e02d7007802cf024f02c5007502bd024002b3007202ab007102a5023102a102270295006e0293006d028d006c028702180283006b0281020e02770204026b0067026901ff026501fa025f01f5025900640257006302510062024b01e1024101dc023b005f0239005e0233005d022d01c8022301c3021d01b4020b00570209005501fd005401f701a001f3005201eb019601e7005001df004e01d3018201cf004d01cd017d01c9004b01c1004a01bb016e01b7016901b1004801af015f01a5004601a30155019900430191014b018d004101850040017f013c017b013701750132016f003c0167003b01610123015d003a015b011901510114014b0035013d0105013900340137010001330031012500ec011b002f011900e7011500e2010f002d010d002c0107002b0101002a00fb00c900f1002800ef002700e900bf00e5002600e300ba00df00b000d300a600c7002100c500a100c1002000bf009700b5001e00b3001d00ad001c00a7008800a30083009d007e0097001900950074008b0017008900160083006a007f00130071005b006d0012006b005600670011006500510061000f0059000e00530042004f003d0049000c0047003800430033003d000a003b000900350008002f0024002b00070029001f0025001a001f0005001d000400170010001300030011000b000d0002000b0006000700010005 1227

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
theorem valid : correct primes 10001 := by
  apply supply (by decide) (by decide +kernel) (by decide +kernel)

/-- Index the two wheels by their residues. -/
def wheel (P Q r : ℕ) : ℕ := if r = 1 then P else if r = 5 then Q else 0

def shifted (P Q r s : ℕ) : ℕ :=
  let u := 1200 + r - s
  wheel P Q (u % 6) <<< (200 - u/6)

def unionMask (P Q r : ℕ) (shifts : List ℕ) : ℕ :=
  shifts.foldr (fun s acc => shifted P Q r s ||| acc) 0

lemma union_spec {P Q r i : ℕ} {l : List ℕ}
    (h : (unionMask P Q r l).testBit i = true) :
    ∃ s ∈ l, (shifted P Q r s).testBit i = true := by
  unfold unionMask at h
  induction l with
  | nil => simp at h
  | cons s l ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨s, List.mem_cons_self, h⟩
    obtain ⟨d, hd, hh⟩ := ih h
    exact ⟨d, List.mem_cons_of_mem _ hd, hh⟩

lemma wheel_spec {a S i r : ℕ} (ha : 10001 ≤ 6*a) (hb : 6*(a+S) ≤ 10001*10001)
    (hi : i < S)
    (h : (wheel (primeBits primes a S 1) (primeBits primes a S 5) r).testBit i = true) :
    (6*(a+i)+r).Prime := by
  unfold wheel at h
  split_ifs at h with h1 h5
  · subst r; exact (bits_spec valid ha (by decide) hb (Or.inl rfl) hi).mp h
  · subst r; exact (bits_spec valid ha (by decide) hb (Or.inr rfl) hi).mp h
  · simp at h

lemma shifted_spec {a S i r s : ℕ} (ha : 10001 ≤ 6*a) (hb : 6*(a+S) ≤ 10001*10001)
    (hi : i < S) (hr : r < 6) (hs : s ≤ 1200)
    (h : (shifted (primeBits primes a S 1) (primeBits primes a S 5) r s).testBit i = true) :
    (6*(a+i)+r-s).Prime := by
  unfold shifted at h
  dsimp only at h
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff] at h
  obtain ⟨hlo, h⟩ := h
  have hp := wheel_spec ha hb (by omega) h
  convert hp using 1
  omega

def start (j : ℕ) := 16460 + 500000*j
def size (a : ℕ) := min 500200 (16666667 - a)

def verify (r z : ℕ) (l : List ℕ) (j : ℕ) : Bool :=
  let a := start j
  let S := size a
  let P := primeBits primes a S 1
  let Q := primeBits primes a S 5
  let wanted := wheel P Q r &&& (stripeFor S 20 <<< z) &&& ((2^S-1) ^^^ (2^200-1))
  let covered := unionMask P Q r l
  decide (wanted &&& covered = wanted)

set_option maxRecDepth 80000 in
lemma verify_spec {r z p : ℕ} {l : List ℕ} (hr : r = 1 ∨ r = 5) (hz : z < 20)
    (hs : ∀ s ∈ l, s ≤ 1200)
    (cert : (List.range 34).all (verify r z l) = true)
    (hp : p.Prime) (hl : 100000 < p) (hu : p ≤ 100000000)
    (he : p = 6*(p/6)+r) (hzp : (p/6)%20 = z) :
    ∃ s ∈ l, (p-s).Prime := by
  let j := (p/6-16660)/500000
  let a := start j
  let i := p/6 - a
  let S := size a
  let P := primeBits primes a S 1
  let Q := primeBits primes a S 5
  have hj : j < 34 := by unfold j; omega
  have ha : 10001 ≤ 6*a := by unfold a start; omega
  have hb : 6*(a+S) ≤ 10001*10001 := by unfold S size a start; omega
  have hi : i < S := by unfold i S size a start j; omega
  have hi' : 200 ≤ i := by unfold i a start j; omega
  have ep : p = 6*(a+i)+r := by unfold i; omega
  have prime : (wheel P Q r).testBit i = true := by
    rw [ep] at hp
    rcases hr with rfl|rfl
    · exact (bits_spec valid ha (by decide) hb (Or.inl rfl) hi).mpr hp
    · exact (bits_spec valid ha (by decide) hb (Or.inr rfl) hi).mpr hp
  have stripeHit : (stripeFor S 20 <<< z).testBit i = true := by
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, stripeFor_bit (by decide) (by omega)]
    unfold i a start
    omega
  have want : (wheel P Q r &&& (stripeFor S 20 <<< z) &&& ((2^S-1) ^^^ (2^200-1))).testBit i = true := by
    rw [Nat.testBit_land, Nat.testBit_land, prime, stripeHit, Nat.testBit_xor,
      Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
      decide_eq_true hi, decide_eq_false hi'.not_gt] <;> rfl
  have chk := of_decide_eq_true (List.all_eq_true.mp cert j (List.mem_range.mpr hj))
  change (wheel P Q r &&& (stripeFor S 20 <<< z) &&& ((2^S-1) ^^^ (2^200-1))) &&&
    unionMask P Q r l = _ at chk
  have cover := congrArg (fun w : ℕ => w.testBit i) chk
  change (_ &&& unionMask P Q r l).testBit i = _ at cover
  rw [Nat.testBit_land, want, Bool.true_and] at cover
  obtain ⟨s, hs', hit⟩ := union_spec cover
  refine ⟨s, hs', ?_⟩
  rw [ep]
  exact shifted_spec ha hb hi (by omega) (hs s hs') hit

def excluded : List ℕ := [18, 26, 30, 42, 50, 54, 66, 74, 78, 86, 90, 98]

def pairs : List (ℕ × ℕ) :=
  [(13, 97), (5, 109), (13, 113), (37, 97), (29, 109), (37, 109), (13, 137),
    (61, 97), (13, 157), (17, 157), (5, 181), (13, 181), (5, 193), (13, 193),
    (13, 197), (37, 181), (37, 193), (5, 229), (5, 241), (13, 241), (17, 241),
    (37, 229), (13, 257), (37, 241), (13, 277), (13, 281), (13, 293), (5, 313),
    (13, 317), (61, 277), (13, 337)]

def shifts := excluded ++ pairs.map (fun t => t.1 + t.2)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 40000000 in
theorem checked : (List.range 34).all (verify 1 1 shifts) = true := by
  decide +kernel

end PrimeWindows
open PrimeWindows

theorem OMA.solution : OMA.R_oeis_a002145_R1_H2_R1_H1_R1.H2 := by
  intro p hp lo hi h24 h18 h26 h30 h42 h50 h54 h66 h74 h78 h86 h90 h98 h5
  obtain ⟨s, hs, hh⟩ := verify_spec (by decide) (by decide) (by decide) checked hp lo hi
    (by omega) (by omega)
  rcases List.mem_append.mp hs with hs|hs
  · simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
  exact ⟨t, ht, hh⟩
