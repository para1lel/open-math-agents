import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic
import Mathlib.Tactic.FinCases

/-
The odd term q has 384 divisors.  Since 3 divides q, neither q−2 nor q−4
has a prime divisor below 5.  Their required 96 and 24 divisors force
prime squares whose bases are at most 16381 and 65521 respectively.
We test both by two gcds with primorial remainders before peeling any
small primes.  A single increasing-prime tree handles every small-prime
part of q, and the two runs beginning at q−6 and q−5 share its tests.

The divisor chain, bitmap primorial certificates, residual tests and
exception witnesses are adapted from @joseantoniovegaruiz2, #181296
(the sibling case with 3 not dividing q).
-/
section

namespace A340230

/-- The factorization tree indexed by its exact divisor count. Its prime factors increase. -/
inductive DivisorChain : ℕ → ℕ → ℕ → Prop
  | one (lo : ℕ) : DivisorChain lo 1 1
  | step {lo p e t u : ℕ} (prime : p.Prime) (lower : lo ≤ p) (positive : 0 < e)
      (tail : DivisorChain (p+1) t u) :
      DivisorChain lo ((e+1)*t) (p^e*u)

/-- Peeling the entire power of the least prime gives every integer an entry in the tree. -/
theorem divisorChain_of_pos (n lo : ℕ) (hn : n ≠ 0)
    (rough : ∀ p : ℕ, p.Prime → p ∣ n → lo ≤ p) : DivisorChain lo n.divisors.card n := by
  induction n using Nat.strong_induction_on generalizing lo with
  | h n ih =>
    by_cases h1 : n=1
    · subst n
      simpa using DivisorChain.one lo
    let p := n.minFac
    let e := n.factorization p
    let u := n / p^e
    have hp : p.Prime := Nat.minFac_prime h1
    have hpn : p ∣ n := Nat.minFac_dvd n
    have he : 0 < e := hp.factorization_pos_of_dvd hn hpn
    have hu : 0 < u := Nat.ordCompl_pos p hn
    have hnot : ¬p ∣ u := Nat.not_dvd_ordCompl hp hn
    have hm : p^e*u = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have ht : n.divisors.card = (e+1)*u.divisors.card := by
      conv_lhs => rw [←hm]
      rw [((Nat.coprime_ordCompl hp hn).pow_left e).card_divisors_mul, Nat.divisors_prime_pow hp]
      simp [u,e]
    have hlt : u < n := by
      rw [←hm]
      have big : 1 < p^e := hp.one_lt.trans_le (Nat.le_self_pow he.ne' p)
      simpa using Nat.mul_lt_mul_of_pos_right big hu
    have htail (q : ℕ) (hq : q.Prime) (hd : q ∣ u) : p+1 ≤ q := by
      have le : p ≤ q := Nat.minFac_le_of_dvd hq.two_le (hd.trans (Nat.ordCompl_dvd n p))
      have ne : q ≠ p := by rintro rfl; exact hnot hd
      omega
    have c := DivisorChain.step hp (rough p hp hpn) he (ih u hlt (p+1) hu.ne' htail)
    rwa [←ht,hm] at c

/-- A single bound serves arbitrary multiplicative partitions, including 3 times a power of 2. -/
theorem DivisorChain.exponent_bound {lo t n : ℕ} (c : DivisorChain lo t n) :
    ∃ s : ℕ, t ≤ 2^s ∧ lo^s ≤ n := by
  induction c with
  | one => exact ⟨0,by simp,by simp⟩
  | @step lo p e t u hp hlo he tail ih =>
    obtain ⟨s,hd,hs⟩ := ih
    refine ⟨e+s,?_,?_⟩
    · rw [pow_add]
      exact Nat.mul_le_mul Nat.lt_two_pow_self hd
    · rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hlo _)
        ((Nat.pow_le_pow_left (by omega : lo ≤ p+1) _).trans hs)

/-- To demand h prime factors it suffices that h-1 factors could not supply t divisors. -/
theorem DivisorChain.rough_power {lo t n h : ℕ} (c : DivisorChain lo t n) (positive : 0 < lo)
    (needed : h = 0 ∨ 2^(h-1) < t) : lo^h ≤ n := by
  obtain ⟨s,ht,hn⟩ := c.exponent_bound
  have hle : h ≤ s := by
    rcases needed with h0 | hneed
    · omega
    · by_contra! hbad
      have rev := Nat.pow_le_pow_right (by decide : 0 < 2) (show s ≤ h-1 by omega)
      omega
  exact (Nat.pow_le_pow_right positive hle).trans hn

/-- A prime divisor of the divisor count forces a prime power in the integer. -/
theorem DivisorChain.forced_power {ℓ lo t n : ℕ} (hℓ : ℓ.Prime) (chain : DivisorChain lo t n)
    (hd : ℓ ∣ t) : ∃ p, p.Prime ∧ p^(ℓ-1) ∣ n := by
  induction chain with
  | one => exact False.elim (hℓ.not_dvd_one hd)
  | @step lo p e t r hp hlo he tail ih =>
    rcases hℓ.dvd_mul.mp hd with h | h
    · have lb := Nat.le_of_dvd (by omega : 0 < e+1) h
      exact ⟨p, hp, dvd_mul_of_dvd_left (pow_dvd_pow p (by omega : ℓ-1 ≤ e)) r⟩
    · obtain ⟨p, hp, hw⟩ := ih h
      exact ⟨p, hp, dvd_mul_of_dvd_right hw _⟩

end A340230
end

section

namespace A340230.ExactEnumeration

/-- Possible factors e+1 consumed from the divisor count when peeling p^e. -/
def divisorChoices (t : ℕ) : List ℕ :=
  (List.range (t+1)).filter fun d => decide (2 ≤ d) && t % d == 0

theorem mem_divisorChoices (d u : ℕ) (hd : 2 ≤ d) (hu : 0 < u) :
    d ∈ divisorChoices (d*u) := by
  apply List.mem_filter.mpr
  have h := Nat.mul_le_mul_left d hu
  refine ⟨List.mem_range.mpr (by omega), ?_⟩
  simp [hd]

/-- Number of prime factors forced by a divisor count t. -/
def needed (t : ℕ) : ℕ := if t ≤ 1 then 0 else (t-1).log2 + 1

theorem needed_bound (t : ℕ) : needed t=0 ∨ 2^(needed t-1)<t := by
  by_cases h : t ≤ 1
  · simp [needed,h]
  · right
    simp only [needed,if_neg h,Nat.add_sub_cancel]
    have := Nat.log2_self_le (show t-1 ≠ 0 by omega)
    omega

private theorem count_pos {lo t n : ℕ} (c : DivisorChain lo t n) : 0 < t := by
  induction c with
  | one => decide
  | step hp hlo he tail ih => exact Nat.mul_pos (by omega) ih

private theorem one_tail {lo t n : ℕ} (c : DivisorChain lo t n) (ht : t=1) : n=1 := by
  cases c with
  | one => rfl
  | @step lo p e t u hp hl he tail =>
    have h := Nat.mul_le_mul_left (e+1) (count_pos tail)
    have : e+1 ≤ (e+1)*t := by simpa using h
    omega

end A340230.ExactEnumeration
end

section

namespace A340230

theorem tau_le_two_pow_length {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card ≤ 2 ^ n.primeFactorsList.length := by
  have hf := ArithmeticFunction.cardFactors_eq_sum_factorization (n := n)
  simp only [ArithmeticFunction.cardFactors_apply, Finsupp.sum, Nat.support_factorization] at hf
  rw [Nat.card_divisors hn, hf]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, 2 ^ n.factorization p :=
      Finset.prod_le_prod' fun _ _ => Nat.lt_two_pow_self
    _ = _ := Finset.prod_pow_eq_pow_sum _ _ _

/-- Counts divisors from the list of prime factors. Used only for small smooth parts. -/
def smallTau (d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactorsList.toFinset, (d.primeFactorsList.count p + 1)

theorem smallTau_eq {d : ℕ} (hd : d ≠ 0) : smallTau d = d.divisors.card := by
  rw [Nat.card_divisors hd]
  simp only [smallTau, Nat.primeFactorsList_count_eq, Nat.primeFactors]


end A340230
end

section

namespace A340230.RoughSquareBound

open ExactEnumeration (needed needed_bound)

/-- A factor of three in the divisor count forces a square prime factor, with
room left for all other prime factors required by that divisor count. -/
theorem exists_prime_square {n r : ℕ} (hn : n ≠ 0) (hr : 0 < r)
    (rough : ∀ q : ℕ, q.Prime → q ∣ n → r ≤ q)
    (three : 3 ∣ n.divisors.card) :
    ∃ p : ℕ, p.Prime ∧ p^2 ∣ n ∧ p^2 * r^(needed n.divisors.card - 2) ≤ n := by
  have chain := divisorChain_of_pos n 0 hn (fun _ _ _ => Nat.zero_le _)
  obtain ⟨p, hp, ps⟩ := DivisorChain.forced_power Nat.prime_three chain three
  change p^2 ∣ n at ps
  refine ⟨p, hp, ps, ?_⟩
  obtain ⟨u, hu⟩ := ps
  have un : u ≠ 0 := fun h => hn (by simp [hu,h])
  have ud : u ∣ n := hu ▸ dvd_mul_left u _
  have lower (q : ℕ) (hq : q ∈ u.primeFactorsList) : r ≤ q :=
    rough q (Nat.prime_of_mem_primeFactorsList hq) ((Nat.dvd_of_mem_primeFactorsList hq).trans ud)
  have prod := u.primeFactorsList.pow_card_le_prod r lower
  rw [Nat.prod_primeFactorsList un] at prod
  have len : n.primeFactorsList.length = 2 + u.primeFactorsList.length := by
    change ArithmeticFunction.cardFactors n = 2 + ArithmeticFunction.cardFactors u
    rw [hu, ArithmeticFunction.cardFactors_mul (pow_ne_zero _ hp.ne_zero) un,
      ArithmeticFunction.cardFactors_apply_prime_pow hp]
  have enough : needed n.divisors.card ≤ n.primeFactorsList.length := by
    rcases needed_bound n.divisors.card with zero | low
    · omega
    · by_contra! bad
      have upper := tau_le_two_pow_length hn
      have lowerpow := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show n.primeFactorsList.length ≤ needed n.divisors.card - 1 by omega)
      omega
  exact (Nat.mul_le_mul_left (p^2)
    ((Nat.pow_le_pow_right hr (show needed n.divisors.card-2 ≤ u.primeFactorsList.length by omega)).trans prod)).trans_eq hu.symm

/-- A squarefree mask covers every candidate for the forced square when the
numerical bound is small. Divisibility of the gcd by the mask remainder then
rules out a factor of three in the divisor count. -/
theorem mask_excludes_three {n r cut mask : ℕ} (hn : n ≠ 0) (hr : 0 < r)
    (rough : ∀ q : ℕ, q.Prime → q ∣ n → r ≤ q) (hs : Squarefree mask)
    (covered : ∀ q : ℕ, q.Prime → q ≤ cut → q ∣ mask)
    (small : n < (cut+1)^2 * r^(needed n.divisors.card - 2))
    (hit : n.gcd (((mask%n)*(mask%n))%n) ∣ mask%n) : ¬3 ∣ n.divisors.card := by
  intro three
  obtain ⟨p,hp,ps,bound⟩ := exists_prime_square hn hr rough three
  have ple : p ≤ cut := by
    by_contra! high
    have low := Nat.mul_le_mul_right (r^(needed n.divisors.card-2))
      (Nat.pow_le_pow_left (by omega : cut+1≤p) 2)
    omega
  have pn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans ps
  have pa : p ∣ mask%n := (Nat.dvd_mod_iff pn).mpr (covered p hp ple)
  have p2n : p*p ∣ n := by simpa only [pow_two] using ps
  have pg : p*p ∣ n.gcd (((mask%n)*(mask%n))%n) :=
    Nat.dvd_gcd p2n ((Nat.dvd_mod_iff p2n).mpr (mul_dvd_mul pa pa))
  exact Nat.squarefree_iff_prime_squarefree.mp hs p hp ((Nat.dvd_mod_iff p2n).mp (pg.trans hit))

end A340230.RoughSquareBound
end

section

namespace A340230.StripCounts

/-- Divide out a small prime one copy at a time. The fallback makes the
operation exact even on inputs larger than the finite certification range. -/
def stripPow (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => p.maxPowDvdDiv n
  | k+1, n =>
    if n % p = 0 then
      let er := stripPow p k (n/p)
      (er.1+1, er.2)
    else (0,n)

theorem stripPow_eq (p k n : ℕ) (hp : 1 < p) (hn : n ≠ 0) :
    stripPow p k n = p.maxPowDvdDiv n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    by_cases hd : n%p=0
    · have d : p∣n := Nat.dvd_of_mod_eq_zero hd
      have eq := Nat.mul_div_cancel' d
      have nz : n/p ≠ 0 := fun h => hn (by simpa [h] using eq.symm)
      rw [stripPow,if_pos hd,ih _ nz]
      exact (eq ▸ Nat.maxPowDvdDiv_base_mul hp nz).symm
    · rw [stripPow,if_neg hd,Nat.maxPowDvdDiv_of_not_dvd (fun dv => hd (Nat.mod_eq_zero_of_dvd dv))]

/-- At each prime, the divisor-count factor must divide the advertised count. -/
def stripList : List ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | [], n, t => some (n,t)
  | p::ps, n, t =>
    let er := stripPow p 48 n
    if t % (er.1+1) = 0 then stripList ps er.2 (t/(er.1+1)) else none

def strip (n t : ℕ) : Option (ℕ × ℕ) := stripList [2,3,5,7] n t

theorem stripList_sound (ps : List ℕ) (n t : ℕ)
    (primes : ∀ p ∈ ps, Nat.Prime p) (hn : n ≠ 0) (ht : n.divisors.card=t) :
    ∃ r t', stripList ps n t = some (r,t') ∧ 0<r ∧ r.divisors.card=t' ∧
      r∣n ∧ ∀ p∈ps, ¬p∣r := by
  induction ps generalizing n t with
  | nil => exact ⟨n,t,rfl,Nat.pos_of_ne_zero hn,ht,dvd_rfl,by simp⟩
  | cons p ps ih =>
    have hp := primes p (by simp)
    let e := padicValNat p n
    let u := n.divMaxPow p
    have hprod : p^e*u = n := Nat.pow_padicValNat_mul_divMaxPow p n
    have ud : u∣n := hprod ▸ dvd_mul_left u _
    have un : u ≠ 0 := fun h => hn (by simpa [h] using hprod.symm)
    have pu : ¬p∣u := Nat.not_dvd_divMaxPow hp.one_lt hn
    have hfactor : (e+1)*u.divisors.card=t := by
      rw [←ht,←hprod,((hp.coprime_iff_not_dvd.mpr pu).pow_left e).card_divisors_mul,
        Nat.divisors_prime_pow hp]
      simp
    have hmod : t % (e+1) = 0 := Nat.mod_eq_zero_of_dvd ⟨_,hfactor.symm⟩
    have hcard : u.divisors.card=t/(e+1) := by
      rw [←hfactor,Nat.mul_div_cancel_left _ (by omega)]
    obtain ⟨r,t',ok,rpos,rt,ru,exclude⟩ := ih u (t/(e+1)) (fun q h => primes q (by simp [h])) un hcard
    refine ⟨r,t',?_,rpos,rt,ru.trans ud,?_⟩
    · simp only [stripList,stripPow_eq p 48 n hp.one_lt hn]
      change (if t%(e+1)=0 then stripList ps u (t/(e+1)) else none)=_
      rwa [if_pos hmod]
    · intro q hq hd
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact pu (hd.trans ru)
      · exact exclude q hmem hd

/-- An exact initial divisor count always survives peeling, and the remaining
integer has no prime divisor below eleven. -/
theorem strip_sound {n t : ℕ} (hn : n≠0) (ht : n.divisors.card=t) :
    ∃ r t', strip n t=some (r,t') ∧ 0<r ∧ r.divisors.card=t' ∧
      (∀ p : ℕ, p.Prime → p∣r → 11≤p) := by
  have primes : ∀ p∈([2,3,5,7] : List ℕ), Nat.Prime p := by decide
  obtain ⟨r,t',h,hr,hc,_,excluded⟩ := stripList_sound _ n t primes hn ht
  refine ⟨r,t',h,hr,hc,?_⟩
  intro p hp hd
  by_contra! small
  have cases : ∀ q : Fin 11, q.val.Prime → q.val ∈ ([2,3,5,7] : List ℕ) := by decide
  exact excluded p (cases ⟨p,small⟩ hp) hd

end A340230.StripCounts
end

section



namespace A340230.SmallSquarefreeMasks

/-- Inclusive cutoffs for the six squarefree masks. -/
def cut (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 53
  | 1 => 251
  | 2 => 997
  | 3 => 4093
  | 4 => 16381
  | _ => 65521

/-- Products of all primes up to the corresponding inclusive cutoff. -/
def value (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 0x1c443f2f861d29c3a
  | 1 => 0x75876a8b2c6d3039b0cd06a3aab1d037bd5fdf2eab001d7b6d95221389e29429d5b3ca94ca545d023e06
  | 2 => 0xbe0f0c31d0243c3e18b15e7eb8fd4a97f3ae4a5a61753efe596658ed204dbc89152cce4f6d45ff31e75e47af0d9ee0769cc2359ed51b3d07670fa3841bfb1ab25c81a32286bc76a00d1099cda6579441ac501c02fc26f0af5f8cc3be08a0bf94463ca1907448cce8674a9e295c0ae0e69e87c82733ac3152cbb92ef1bcbd031323b19855bf71377f659746fb77fab5061f6f26bf8cac3eb81bfac313af73f48414820594f2bbfa1772ed42696
  | 3 => 0x4fe43c99ab1d4b82fb62181608cdf254da35e2509ca1ed2c61a2bc632b4ab01e7665bdc31494e92728925dd7211e8f94b33cf972e2da39b982cb3198b48b74f444d48c40a4286b87bea0b342dd5b00cfd3fe713196fe1a8ef91bfdb256567e83d0f5e4ef8f6f9ff93a21acff3cb617353bc083f1ab635e8507d26ee4308e43ea5d24dde0b1c0b54c1ae384925f2bc1b4283dd5a1d6818e43ed2055fb92d7615f7aeeeb20453336aede273f9dbc43147355bed9561b3167d47f61365a5992721e1c3cd5e6b1b79446b05bc870771d736d4107df5b51059b9a3bff8319130832b54f6820037de9ea7b9cf653b6d1c0d9a37e82d299f2b2116364710c914889f6c5c434731116567cef6d762085c1ce7e7f208db9f843b93d4478594a76af1793d223c27d0702cd452d627568648bad61b1ef7ec587d8ee97c3ad83eef04dd264c0ea1dad1adea22ae802a68734da7e4a1312de6e133630b46620919769a561060cc0caedfd396a9ade2550c1603d29840d68d64c2926fe0d7d245f1819f8ec09ed98e718eb0c68415bd6dbcceb2ae3a354611db9601f72512100a679c9baadc7e2ef50684dae00f67df611174a37f0e0d4ab9828a78c8e5d7a07fd94fd92813231964f0475240b9a774bf08d679d0ff0f27ba0923366a8e3d56f04134f2f87b6acb0e79f4806136de2f7443a0a3d2f3a4716ec861f62dcfc63f58a181987d26ec1c05015a9223b822688cd18e8934197b55f94bd3fbbf956d93c74cb54193fa4235492be0371bac7c60c03b2d3ab16fac739a8b664739ac4334684779568f7ba8358664e5012ef9447d20db63182edebe75ec48aa62444146a198b25836d74d954225debb8bde3fd1fc702db92d856c497cf39a316cdb72d61f205a8eeffbbf4e1c08e4fdc500a6931ff93603bdb5302749b6faa6674a337c963c027a1af07146ea2a7db8fb555d5fc9a6c63def4697757c11e623c79733d1a9e1ed585af2fe3667580230c2bfdb9bb81938dbf0a7cbf93ef619c08baa76
  | 4 => 0x8c8adb36af6569a95372224afa6da5e9f7501a21daf44994283fd93c9928ff0472b37b16bd0f2938b4c7a7074b686bb867da86dc734fd61429733b6502c3789c29a37c433893c067b34c9cebb7cbf10e1d522c8c6743ab6b89b086d703cd88b3ae7627078e12a50f457af020bf21024dc42651e6116efcd649c122ec536dbbaff3289118d8c5a30d4e689a12e829b711ec7571e4702a79d15e52ea9cabe7cb7ad77f016d16db34bb559c53a1a6fe088c18a0d2b252a40f70a1a891f54e9c078d4447cf31b1aec3e49b95db90047e3b6ddd1d5b8f672e72c6cdbca823b35267959a71c0ee8774347c2892d6b4052f05ad3d4f7ccb469f114e4182da9eff9e61a9ebec0cf963430ebdd89296e941a547eda6ef7b814d202d4f5cf61d4d1c0f4b67cb9d13b53148151848762f3b5ca0a067c3e93a5a5b33b3808b19c61e81d571b79deeaa6245ac6fb91299b7b73705cfa16580b4ee9dc6fe1a158b662e6679050a5fb25752872516aff93f840e95d2f1a68b8d499ecef4521d7069b6a2ef0c45fa8f2cfbeaf2beec4a0b0787ea11b529adfdc3828124aac248571edd2f337b6918bfd2bdd3ed24897bcd1970b13ae244d644bdb9a06c7f800cef01aed1393aa63b93477593f54226e80a824104dc5ac72440be06ea0e2bb67fdca846f83410d2ec825f660d813e733c1cc68ea0d0865d4cad4e38c99897f54ed628e6f801624549ec72b171eabf9af5b9b227a2dcc73bfdabbf48147bfaed86fdcceb94a5c8abd392fc04dca04dc799bd5276616c36e3626abfa8ced9a685dc65dd231eab0e57f5a60ee2fc46bb0a3cd2b5ff170de6c80e91854cf8e1a2c79f2395965c33a1e23996d9a91fb8dc5f838f099e8c0327d45f08670c28b9e520b32c15a81dc62a245ded473078720a6a9a595c76a40ab87ca792a09f2c4f564267708bfde96fa7acc97744010619736afd70a44158cbac991ad0364ebb3887d5a72a2b0e3c0fa2df5d4f0249dff1379a482a66899ff8c73cc33d195a2b2916f1941df16cb2d5d57cc4a27646012656b6b5c1e096d919118df5a0adca81b6c08d570da1f8c23a110c4e12765b8b037ee785347452636cbb93ebcf5c650e551a559615b40a791040aeec4a695117dc1c4e2b426e60d1be5494aba0f9bcaeaa1a324891f07b2d23bf64dcacb23d329e2f3c5166ef502d4289284b2f4b13afd7eb97849d26250adaf96e6b850c315bf9a7df0fb8765ccc8a05d198a6e510c47fd515d1b2e98a52cd40b1ea231cd9e34218f3bc3b4c2d8cdcf3ae60c2cbebb8a50d7f41c2fe5f9269ca4b967d38aba99f7972948d3d8bf801af18224dd4d6af8645eea822523ed4e50126e62048cbd4f029ed89a058d0a937e761cb9d9d8633a35f6a87fc85653ddaf880a6a29a4ca100f2891b5162c5c7fd45fef2393997fb9a3c2d3f1d46f599a376a6a3676af79387ef4a6d8cd7d6171785eb8d42291531afcc0942899fdaa9ca8b70fb960c7967fc7537a3cffb2b426e0f3fc9b0eb4694a5ff6365a481c6133c0acb3c20e262cfcd3e0707b0407f5266d09bb2626190c28db2ccffa0254f6a21c16d9efae081bf0d9b9e70a4b78fc226e8f6805db9466ac4fb8747d4eaabbeb1a4dfd9b2f8d8fc4b733807bbd4054fbdff024780a7a1de8b476dd165250286a22d2563f6d786957489807f5200a4e4493f239555bf93ca515d5f183ff08c5c12eda23f9887a655a312bed9d3ad969add6fdb8e34e4bed5d1567b44f45a0057307021aabbef3929cf8996576f0029785dda3718cb7481e897f348fa4efc445de15533c3502104eda177c96da11748422ba332502f7d5dffcb944f53be3623c87e8d6131d8922161220d4af7dcb59236ad663e7a85d6dd49390f7b702233f9be052f7e659d9fae62dc1041744681d2fd4671abb7666b03641cd8367f9c514c58eaefd5410198d89a31773f8b45a710f99008a7c595195b518cec9ff3ee02e91e493069c6e91c8f73ca350e3ef3a4f7f4bc854b370b0c6293ba0c8777e6b4c55afb46c82ef1bf0174bc99b16a8e91fb663f8feb31209ea35a2f3c36ab972ed4e11c4fd3a3a43333a86f4f4bb10576d1f14ff81f4d3d22063e4c4313893f487d404518e04fe771ba18f10597ee160e1a4dc8ad0ea329ab5cfa3d2ba1a06b413c6de8fcdc182b2452e3ac895afef18c62d3e4b4d2c134500515990def467cf31d6a47d86e22dd9aed7a6ab778618cf70a9673e159442002933d0cfb0d77b8105a7a24ac83db9cfc5dc2826bd7c4c22395180c289d65badb31a6d690ade53bae43de95b6ed9302e7cc0382d145dbdc764d3beadb48a31b9040f5a53629bad66ec5b116f3277c95f667ccc8ac8b49373cdffdec8256d62fa392f39cd863aa39582f9ef082054f8b7115c5fa772f4322e371b1d82c4f086ed1b1d879c56762bf361cbfb2cf30fcad2f6a1b3825011d7019cd3e238706f50e5fe77103c5e7175e5d99736e26cf63bf7e29740d9089ef78c90cb60f882fb9a1e417a16de56f3a5d2395e83bd658708a4d0299814070a2961bbade9138a1fc4936f74adad188dc24cb28e57e6009149987301bd4bb49b9ceeb633891e93a17a8b185f454ac197c38cb12429c5a38d2280fae3bf39d80353247d94046a1fcb64873843d7a57dcdac1caae98ba0c5123dac69c942792b73b85472822680a51aaeac2b9542ef0a51f5e93c8ec4a0e967f32c8a0c5e350446b127ce528d6538f567a689d6cb8a14a528c21af79ccc0aa0b7606dfb768f46ddfe5f9581b578b4a26ea15008e633175ae2bfb98ace643a9d60064b808949861482b147a3adc400fb3acbe59d65314e8b0391f747c70a3d220cb046ce4ca60c41f4e9f0a63d5bea3181ef83cbab20b74f1a7cfe7dce0e57f2e930a53c2599cf10686711aa29c59cfb8dcf3c2bfbc7c2809a6e5ca277902bcc1d1defff69875199411e42e808e8cb3563791022962ae7dc0ba55f7d9a025b1fb6f4833129c2356ac954edb3b8b161b514b79af81a4867e2ae25c7fff1bae251b41c1386f1506e9902c30e938b7578444726f20998c01dcdf64c4d61bb4046a51522e82a283298da25f010f36b162750ea6ff241c8bc4fd49dc8aefe21f556cd4c8e20c57ba044135e4e2599c2aea0306161962f07eb1fec12819940c4cddb6b4a56cf891c75198f94a2392d2cd04edb49280c32a25ff21b70401f93bed118e9107b7acdf4a3e51d78cb5deb321d14aaef369232b4c92b917c1a39f1a31b8d6abe215bb793cfdb2dd5c696290b6dde0332cf5fcdf5a28570481329c77fa35047393544d290dc16ed5f6132aaef70b4e6035b7966aa0456897ca756d421c9776d08ed3b296fcf98b711aa4790ec9ce5d412217386f09cb27819ba4f45864b0857d3c0bbd4e022a65ccff7d0777a619a082375f1d243b831d13c433f6ffff4448728ecc81b0951e9d966edc4dd6bb0c546dba09258b3558cc25147ae8270ed39a365845174afe674acb687be74f28478ce1a956f34f0acc02a43be894f98287b782fe5e3a0203cd9b9523b9a29cffbbd9c5317543cba6333543f9315765b78f3f9c4914d46795b2d6bf9e523d70cc4036fef44d7cd82668b8b2b3bf1a93eeb7d866745f95767fe38f14e8fdcaad7657cfbf40718e6946f2384b8b3fb89f02cc5247e4604dc01a0694366605af6f493ef83d1841590908a3168c8a359732f4e8c3ca7dbc07344a234f93888c13781516853bc26859bde283e7ba8a0bdab01a8f75329a6fb43331a26cb127c54db43d22dfad4e0c5a2872e625e8ceefe4069422964194a4e11c339763abb1718f4571682ff140624686978f61b4620dac0ce274069bd2d8d05cd88fa455166cf4183ca988f8bbb1f76fc45e296d95ab4184ee17df540ec720f8e6d95cdacfadeddd1a8a284a2a5a3498332839f9058da07f9a481c1a920398b06d76ce432d760af696a4a1b07b70dca2e31cad5a3ffd83ab5b6db2766927617df5c8ffb90f6e145256e85e76a3f62d06e2c862f9678084a6afbd061519f77267a7367abc67c3392aca512497e68a307844faf07879902f95e10984c64aa741561742aa4620d99676380a1f5dc7a0386af6a2bdc767b8085762da40a334c35e4ecfb78b7d931159ddae4462e44d293f2
  | _ => 0x5ffa2bad4ea35a04327da80510a0f881646a47a75969c3b945c8e9522b2061dcb451dabd24fb2d6801e6381c36dee9569c3c504b10f2cee045ed71e339ac972cee688c7307d728eaa30064c689f6b4a3cbf86fc15ac3e9c53d4979b510a203d9fbd16e8e95521adc2e769d5b2521197dec038475f99bdd51384f1c798857164d2d96e98ae22acfb7d265015663c7c0a18985ee0b572d79f33b0362174aa177b393418b3f4de82b84c0c862bbc615c8e9119274f91b691dd411094a8f7f28eadd7a631c5630c99e37e72e68304239d68512e36938ce9d194a2aec74f303e055c66929c91d841f20223ecf61ef37e01ce18c55f91f4b8c0b9e747eeae9e62ea636bcfe7c5ef9963bf0029efbf1db10abe8412756595847eacce0ce6a2faaa4e91a364e78637781afc8c8936be524556fddd3800d88d2841e320fb0042bdf29dc74e95463c3c1d0409ae7c68c0bd7b76087923391071ee5a3fe90cf9e60e3dcaa1922c92811bd14d2ce1439f61f6dd19cc1c75c179cac2bae6d94cff694c53a87b8e1c972051c2cd0b15f1cc5018aad164720b7810aef0930819e79512e9d6dd97b9a04ac147b6ac8001e66d0a09838d8ad25b88de1cc8339069d743a49f847ebed2e26c041c4d1036761cbf38855e21ed804219845fafb068554c80e092a5862869c6d70ca7ed81922e936de433cb874b6d21a99fcd595e4fc4c9cc31fc24e78483bc712bd9fb5a456fe307fe5001f2f5920d54a5f91f528e69cd2e4e5f10d06eb23495a346e32a8f068fab67a59848b66f93657aa838bb43771d61a4ec66e3d33d364dc162db635e4e2d41ba4d0676acdf88406e29fc62c554e690aedf5712335e26f0445368e1e20fcc78b7e688bab4e08c312c4224e649ac809d14293a8d507e0b7eb3d6e2feaa4c2787f110b2d7b2f30c840738d2a5036b77cecf75a42b64ac92ee46032eca3bd8f818eec4579a6513efbd0aff4f9039894265fb344ffe3fce1ed7546cd371e125eab19558ea7b407ca3ed23b7c7e620f9a58d08ae5210e2bd66cc08967d418755fa0d0905377a313614fdd0f65e775b6f2920dd675b2b3e528fd47d7397721a5abdd78b96b7f3333c2fd7ef960ef2d9608c4e12f6d108a8e21435e8e9625c7d9f1523e15aae6b12118bd2769433c3859cdbf3914305defbc0b697f6d7544fc8285a6c73ccd01dcf50d1d2abdb895dc43501aafd7aa956dc86beaaaf7c1c2620fb898f8e3daa4999296a2ad9d156c6658123ee9c1e176334d51bfb324a56cf96d04fd98551f73ab8ed58bdcd7302ea7faa2db3a59264e4ef95b5fc19bc52f9bf3e301d5e7495676f21ac1a6c4d559736aea364aeae585d06173a0ec39401542615cb2dccf72f6f28190d829567ee10aa2857cea784476652dc97664a0113041d3c2db3e59304443bb7ff6187bb74da965b77630962b1e15f52733f339edeb79a720e78e85472be4794d547750f86b32d635b8afd594ef36ccb7b824ada73883ea2fe4f699a5ddcc79c6d2ba5aed22736bd9e76470871f08d54856cdda78c9c2e949a18f2b9763036551f010fc7c8aca95d23e3a20ae7e8137910f5398dee1fbbf5b0dca316cf5c1b8d389fe168f5165872a32830f8fbef3467e35eb120f78a7a1dc75fe55cdd420889240bfc188e9d01e9574f69a7e5b6e5ffddc010787f178dc7bd6f9c9284367b14fcaae69bb178a0f55115c596aafae28c1109fbd8929ea4ecf101b41c0c2bca6d0a0cdec36f32c63e478eff00d6a0a9b72c2d475a04fd6bb09941093c9ed57c2850e76a8c127dbcc7f095306c4ebeb82ab2418548ca5b581579f550fda7488ec8446a68b99ae0a7bd97618dff22e84133e839a3854b34a4bf609561f31cc02747d6a8a5e7832132480fd9f770cc079aa73659267b076245b03c08de616b53ea0a26a1945f93213d4026efc487aedfa75e8322d9a3027c7ea36506e309d36a426b5d33720004c4f491100ad6dcb99ea121687a32667b11077322435660d7467979e455b0382e963d769def4c4976f47fb62c24cbb8b2365104a77b2ddd24be97ed2c476b294282485fe7278b80042d5ddc6fb7921aad40c234b73784db7113ae81b7077a7fa5c2d6e0e7ffcb87d18454fd37aea2420102900ce305c67785cdd843fc6d464c679dc429aabb90b0fc5a001e1a6e2c02862c849c8e0ab975d7ad281f41e7582de111d5aa8e20606cd1ce35faa4c9bcd73d7488619282b110e7b32686bfd9d1da022eae02f25140770c2119da55f309cd49c365c56a263d633b1c2db127f2bd5a0f724875cb4d50112554b8cff93200ee28c726cf421f25c3e5c255b1ab41ee41063bc27a10380b6deef8724c830e6e1d127f25d4b90714fb22f0318e9ba60be9baff96575a1782019572601a4c9a9de182e66987e9ab127fdb56d60070873035ded72ab02adcd871206159b55a8339ab2e18c3217a4efd476c84ca83e77faea6fcd2dfb531b97b106d4be290422d031ce4cf41bff81e32514a3499e117315865c590ec7532ce2f01032e9074775432df7a54a8ca43c653f09859c1525a482f789dd535ab417003ddd2078b9ef5f792d21d9b121e07a126594777635e3adcbe098566caf81283243843564a0c75d3db5a21218e760e90e7430d882b27d056eb5b40a9e95d5af602c221eb263c0e2f4d92403b0686c61c4dc781286ed0aeef8e3e8d316a7193d3b9dd14e700778a56dcf11409750d1d1c7dec4b1206c6cfb699fd9798dc76008a54b10d1058580084b521bef07949657efe929bc02210ab52278f8738a3c77f6a9ce2fb5b0413e6a39683481befeab322a1023f31d1c00369363d6442966fecdb215426d47b2fac28ec73d273a6af7b3e29fffc329e48b9925f0de9a378f2dc19cd687daaef751c0d97675119f493492f232e802187e965112062773b64a44c99e61e66cbcbdd9f6f7fa57f7370b7eb82346ba4dcd0c13950267632539b567078d488d1a96562d094f58bea92da8157959fee309602208aa411fd8b9f38aad362ce27a613a02939fd9a5dd77719d06b0fddc6975404c1c7b34a17fe98c4ca22393d6b0148f3a1ddb48e63ade13c3efb778229b6aeb7675c819d50f8a0a2f4e76fe0d48cf4f9bb7aea2e6e8cefa08fec4f2615eca86370c4acb8ca17c1d43afcb5f9b84aab024be7b1cfc4ab2c97d646e6b9a15967cca92a40d19437677669e8ec11e7690cbc965480635c419b64414eb4a4434deac0e0f6c9689eee5af6ca6959a67fb6dfc45f9de06dcc2a38e01e7b880ce151c8885aeb9e5b513fac57aa5dbb2ec8f92110b96347e5debd710929b15973f41e5cd33e59297fea93a0b45f173c9753fcdc33828271c2f9dd7e142ee045f09fe3e185ef0ecd7192239e683a57c5cfb9e25f5dc3bd9b8f6fc066d006f6abe78bbaa44dd140cfe03b6dc1b5e23ee8ce667f65be32928b5d9fa4492d308d570877efb55fe16ce00503e1bf6956629e5e0e328a9fb37950f72953b97fcd8a8bfcd51ef53786b0e9df1b82b51afde944e315fd1d3cc11c9742a7d7734ec8ad702561c51c7ae39d55218c3b23a5c0af2ac36f4275e6b1f3cde75290940e163c428cd66f1111ea6b0a82e733284829bb3fae1a7d6a75eae04d9b17b8d749d33cf113fb4db1e61178ee54029d620a268b3f008771cbc51da3016c7786ad811f2fb030578e126271d94a712a4ec0f6ad16bd1445dc5bd699f539abb661f9de42abf84370bfa39553f013c5cfad64b6605deb76f80960f5062248ab189f8eb1c6f7d01ac77ea88c2bc9218e45070f66aec323020e1cf916510049304c953e63dff6474a58f2d3fb4c9c373df453522cfa09eff6f2b9ab174d803694bcd1869b5c67a701078e6fe487b2bce0bd6b7f96bdfb1d9d7d22b2884220eddbf3fc5142788c7b2f54b7a636cbf417939ac3799186bf08c8cde9f7cf6161c7ea11460bbc72c979b654a485f29cb4ae63838b1a0bf624dc50791a8152e0dfbb7fd86fa7909e025ef1dacac38a6c3e4d2a3fa6816c4911c4086e9cb0f624c4aa278103c93d27fe69c2f1f11766b6995d443bed969bd049f0e3c7a1e82cee5e70414701984490c95631b5231eac7133637065dfaf508bee710869d51586fb32739257bb90b9223d7a561d43f72a0b74ec9ea5d12bd0fd763c84a17a3c9faf1b445c777123c03a1681822348b95f0e8c52f6b1227ec85297aca38fb55641b5f22059c383dab220e3dcb69db51670ff6aef897a5965e82b6834c0038f7ab4c6cfa3aa7e373ca49cc5087314768be5b8d5858216c959d67f0037792f06ec8293e77411782ea6f087c6c17f9b577ec89ceda7cb88efcc6f7513909f458c1c6a2cf010b1800e69daa1a6586e7c6d47ca4e8f53a933313bbcfa7b2a8f641902204fa98fd29f61f4093bc51082857197c40daa6346d5869c3a8065fda21cfbddb16ed1087d1d2b8efb07bd2fa8f748eca86a2b2e5dc1b20f902b240892520ff335ef2664239b349a92741d273641e640b77a1ed2bb81aef87c69d453543408dd783ff72e809a68288dbf1fa0d99de6d98f913aab9db760b10bf739b49bf703c417bce3c63a522f5c0305e84ce4c755b1f9755c513f7f99b1e1ff00de2d19361a58d42e96b41c40dcf0a3a876f20780047afd000bbf1e61574568730692829b58f180089a4de0ea339c4840aad6c517e269ecb3036eebffaa19ebf039b990b924299310edf4be97c58b150596bf30c84b8bb6a27a21a22b1b901f45c4107af5a1620094443d404a93cdf142ebe32ecfff812a6020fd1db4124a2a2784a1893ba98f715dbbe3a3724a0cb9aa912212ee6511ce527c7050b350f1f8e41670c3fd6a1627a64dc0ead5eb4cbdc68ec613ae2a3cf647e91ae16698e2e07547e4a3288f64aa9ae8e33ece554d6087c25f52f7ca4588aaeefd92ee2d48ca6a3c0b44755a80a8659aebf4930d94638556e399ce516f4eb934d894d08faecb9bb22cdfca0428e941d962736abdd0ef300b1de958196f25b7fbde635e4db0cf4c26ceeb0348b928ca8b6e4c0e9b7e7e7a2a88760e7ffd532439da9900be1a2182b198a07aa55593637901fbdbad4dbe549bca9dda9347dc9ad533b5c9bd4b40d774b5bbde0057d9521748fd8387c2c6078143f7311a8ae37c8477154ae71e1464b330320c4d00356658d317f3e7264260d423b33256128a57a63007413cdc5361262d246a2a4662aaa43b779f342e5b0ae849f948a79e88e216d501727a5da7b407bba7136c396c34990a465566816d637fa9deaa176beda8fc41335a6072e9ab887b174bdc1927ea65dea778bdc14d9be61994bb75fb0eebd1c8d7d1efc1888d2d43b575928c784cb39ffdf98d0ca1aeea66a77508d165c41281affd39b78053affc8059e7d3545e211460562637ed263195b647f256701c23042acfa77984a485204c5c03ff6beb44ddfcaa3052809d3c0f6bb3458aae2633789d69e04b5d8bef0fd3e33aa4f5e4bf42b9c259572295bd17dee69a5dcfd95111fcd2a22b35aa6e0e97090f01c87becaa0b2050f9a1b23c3b8890a8264226bcf69c46d57d6dfc56285fe798892a9346ecf53efe533616e90d980a43dc5d3248b9b2e5250941f7a45050c0090bade2a8748fa53eab924939ef966c434c3e289d56cea316612c6a93916957b79cba71491f44b88327148a278aac64668e37bfe8e84dc21c55898488098b2aaab605ec863784c696cf7c15efbbcae986983c35113a5ebdeed43424a5bca08edc9aa2d7ea288713c1d2ffd696062f7e26889de7739e05fec3a2d90e14f42831fff082bf575c96247871cda3dc64dbff6710220ab45eb4f326d5212f97a61be38b872fda7259ed6040c82c1e8a4cd11ce78862eedb37df0a478680458fbcc9525ddd9e10fa0c59f64b52c163a295c45fd8d793e3a10fcc86d90357471b2ca1555fc819debf0731c2adaf823df232b937eb301459c31f95383c67fbe3b5ccff9982c02799e97dda63630eb11c0f568197d4f61d6cc7705c0339aba7f4e1fd97ef30b078de3c99fcce317b0d29e355feb4353b604e7b6f4ca2ec265786b137c8a2eb232352df43b257ea9120b18875298146449283685bd406b1682d802bdf31543deeee24e25534ba5af1a82e231e08408ba92baecfa90ab87bd92b25d048ccd9637620d55e12aaa17aebacc8054532b05a26fc2ac57c591b5697e6b2c984acb22742132f84615c74d5e2f85fe3243b979b9cfeb7816db8f284d67ebb8169a1641588590e9c39c2a70d47ebb643fe520d88ddbdcee75341cfd6cf9d7d7ace664d55b51d0ff65de714ba802744180dc106989adc71165b1bb53e99e4498a301fed19a1819c9f84d4a4c25273e9e5411822f51315e20a751d072cace5936ffb280aac42cd97f0bbbc678597d64e460e01ca0a18eda94bab35941dc4c1f5c1afa7d6c583fcc02887f820b9b1b0efa682cab79d4c01749fe1cc2021fd1b903656a89946c1f041cfcc6e90b3c64cc4d4e8406fdff1283824fbf085136e3c74f1a11c98fa1c4f0d2eef4ff370f28fd99900c2eb1ab4a00cb26c606cc263d90442ac64566d56e28c48d88d54182890d8a7cc31346ee14457d9bf593904945f6c2b98e9a09da8b9fe5431bb4280f0956afafc9a68a18e6282d54716f27802000bb3ce9902df771f263b0745c0795d5570ba830b8b61b9d9a0e3ec5fb4ddc886672d2a4bb917e9f7eb8865ffee133fa09997189f423f11df0e962b780f38d7eeaf9c140e1a6afa77bf61155a643392a1e6832c220e21ea4b6f53f524e9e18dcfa10504b3e3efbe3f6108207178750e3ce66edd660e23ad15eb1e0b0d75bbb9a6971d181ce6cbe1e2bff84693ad55864d303890a756e7481f90f01846e692a92a940c3fa54a499be34086a46dd332de054b7234e581c48c1b8c47ed1ef040dce1d8f05ee79c5494b7508df4179c4069979c705b96021825f1e4a9ccd2cbea8e660befaaf595d17dca0051c56ed96259f0c34f0f7edd748e2eebeb78af4c2425cadbc55e774f1a7f5565288c0953bd6f40c57aeafaa0e952ca6948a58abcee25330a69fef2d4e190a29bdba6ae7be26abb2c63f6decb80f357dfb943ed124fd42cc716a1164457ea6af845de0bf7452cfbaeba802045ec40914827d8e5fc621b183e2528dbdaf132a7dfd35948c0ae9f453b17e66141ff047f74b9a83e6101406b9c55594293c4b847e587c51d01308f0251d31f325f350a9367850d6e4633a47017979601e1cce155d9dd358e00a3d134d1a3aab6f8d807ff6cf4461bcd1632ef3ead0964dd39afd9f984c53dc30fd8121e0271f907108c192fb99c33c2c44509272479feae46630eb76dcc63e80aae7e9557892b3fcd2c7bb22c7c238a631a65bde3ceb07f9f011222608bf39a37b0fc310050710bcd549ef767f25152dde712c3d4f82fed65a2098ddbf7277b00bbadc81280f5c49a4d6256509a076c53482648cce25aa2c191c9e98497f253a23ff1579b6c150d0b800bb4048f31673a3f636bc17689bf22c5bbcef2cd4f27779c3d27e9926666c3df354811f6baea1932c73d89d2b755e474c72a561a841028cf4d4e2dcdc8271e28045cf7030a4f6ea382032c7d1312a6f9a4931e1e61637d4227c9d3916b010888d7218978bc251ea1debf96701b274337001105c1605c6c34ad4f3d83328ac4db18ba0d62a73cf8b0b461f153a5bf1e1dc6fdd33efae820d5ada69c194a73bcc809d28f202db46e78fc23aec9f871f068c89485373c2376808ee45082c326f4d87a4c4b6ef0ffba3aa0105c6b03998dd5c207185f48c4e6e63c3be86cbb6d6e28ffcfd1f09fcd18493bf6678de7601be77a5d37390a78bc890eb39cb4b6f0c47ff021d3a308f1bb470161ed540f375655e89e4ba5a5eab57dbd9072c0ca2c7b231ecb5cd0cf07a1231b98de57b7f258215ae7fcd8db04ca4fa9acfa7b49dd2dd1eee953a9f119c847e229e3eecb1d825ee7ef66ada2e6618bd758ecd093f03949ae207dfa8ab7de1dbb7195772a35b6788a9a77dc8cfd252d3c7b40f58601de184fe4e33bd1be23139deddd851fb0b709899c557ce08be9d4afacde5e5f8508acba619df8e6ed138a253c571c0e9d9c71c4b7f99d1ee9a705b606596dde932b31d79b7521ed6ce12a20fca304b8a652014e3a5452d1d70de95d1eba154365fff6fc1011ef7ca8e5fe6a109e20a4173f9918c3a68626416bf9c5b0a94a37908f3ba810c8e4e968f0778fd98258b8b8f346700c89001d726d56fb73dc9d3cbba4d1208c01f73ec2065ce539bd6ff996759d4a35bd51767a9373745fa06387a12ea6fb859cb2c601c2cd8615f08a82aec3addd0110d581a96db0b3cb39808bba18f1ab61568be2960c4641d245dc1568ac6348dcf3843c7b3665556847c8fe0ffaec3002c493d9495c380199b13aa7bf900d11f0305f6b9c6a45b371bf8437edc73aa16d29379c2691dd1109d5255c024e2d8da3932334e85754169ac4927cc8af1f80efaa04ebb7b1efce49fca2c5c64dc3ef9120c6df5a7cd70737c7d223f6977ea127a3e5f31d0445232e310642772ce18f622c4d846b85cce11d211b0ed19cbf2deebb1acc4c9c48672a3792fa35e7dd6d2b5f3b30445a475603dcdda179c093deacd8f71d36a48ba43e08036cc6b0f4aaf6a237e68bed05d94b90b59a8b2e16700d8a01649c83e2762ae132fe435fbada501a19c38fe22a78c68c42e5540092e5b9f68fd0309ccf1aef2d4fdbf1e407a1f13f5468c9c0cfc8c62f0adb18484dbb5d91d150b6ccf3c57d6fe416feddd440503b4b9a1447b938e6990e4d217d498ccb4064c637bcb18595b9ab8246712d2bb9069ea2b02f1b8c43211b637cee2127799e9d51ccc4ccb3c6f87ab50559be364346c49a72c3c598f9c1cd79afa812bde64123248ae2e444223ef29eba3bf96578f57e02fa3d72516fc9b2bf5280debc1b5e0af763f63459d93e061d78aaaf3bf78a0714e0bcfb1a03063a65c9a20ed1daa0f18f89d0494e4c75c7d520d39407608f475ab468f8116110e1f9a77b27145ab71ae06ce7689485a01577a38be07dbcad44fe121705f4921fd49e404bb24e62d6ef068ad91ae16eb5f8f55f282062d50dccea18984554f4141bd295454b298a468e2f92cc82e9d62bce8be68975d74ec198a7a2844ffa4f94de1849a14752911c85412d1d506d6e6ed28525ab641a4996ecaafe26190486581bcb1bcf3cb136060d1cf649c121e3041d84257c90af17cb514276aeb0e39339c746a739bf4a769bc5a7e27165d6f39b142745274e9c672453cddb3b613cf227f66c20316e45ee72beb7e5ac8bd69c19591e9d1a669837533f3852bbd841dec4c8e41cc32fe17acefb26fe57fa91321ad113872406db3eb72697544c7df709b9129944b9d99f6afe904181d5ec61d05e73eef170db7e46d264b1380c4189a0ca5e76a0b5b8712964064fd41bf706d9c834905d23a31ab5a039385d38e370fec63df0b86d876ebe3aaf011d3fdf93d7c663519737d32d71f7b5af4044a91d2c5c7eb0625886edca8a0295f4d2e8ead2b0d290b3b855d3e49880286cf720e5076299a10a7dc43cc6bd236fb47d28e5d249171be047fd000e89d08e065521e65955aacb118e071ca3193352072047c6ad97e92f7cf9d1a00384573de2440e946288cb2e8274539139d594a2116f747ccb03274763151adeeb946fefb4ee0ee85a4099f7152be87640163fcdb9a5769aa0cd19c16d8ea5ab883787ecdcd4531363c7f853b9206eeec6a5dad41afe757bccfc7b3c8a4f94b4218c9091ac1b2114aca5a45ee1d8feb57c66db2d467aed04c9310b5a1720d737ea1cc136bbbf6c8e629fd440f8457ba1ee728e72d8fcfa674b6a502d04b38175386a87cc0ad07ad08254be0108873dac1f80fdb92c69db8f9a80caec42c07145635efdf670dcaa89029a48e81cb3072ddc031307d743127ca6d484ee4bbbb657a00381de992c3d8ce01f68fb6ae1957190717e37b9bea454092e69ea72c8c13f2840d4a41d2b70e039b85f8d9219cefdc7dc90d2a516e8008a27ddb2f06c11614b70371fee3ddc84c9aab34d681f63b34a0dc81e82fad464cf2a0a734504d4f0263cd8c5d4c621363e3426b7af3ec4dc0a04ddc3d98ede9c6deec4d1afcd2a7e7861bcba72019f0b84d97b37154b1c7a7f456a6ac499098771214675670ee34af1171384552842583461ad35c0afcd1421a42059b9ed0786b99288dd516d132e8bcf6793908487ed8f15c8446cc35030749312b14445ed1dc6fc94f4e52eaee65d4c63155761c90d4e81c70d1f92d0339637eb3cf0d15d9c8464df9c87777f38a80aca3ba790f4d08da4390997ed24bbae43ae989d6758ac0cc3234dcac8443e80f0c512899f6ec2ecf425cc29107a3a2f1099feac2204aa9c11317e127d80255943855167bbbb4bbfee78b559d1eeb4611ec6cf7432c2505b396f5cc3788b78cb2003a1f2686834c3f791d6ef37d7a875575e09eb77ae4a0adfdea7a6efbad193079a7f8366b1566be8ab2f1f2aa63b8ba9a4db0b3b1b099a4947562e342d77498f17e4c1b7550c20b47e05cc851e31d5aeb576249787e8ed07f62f4dcef0fe457bb9fd85d6697f98e5ba5d4d9e221b06f6594ef7d83b7b34a3a310151e436f2ab06fe3b47ffa750d0c5e0f456db3de45a064af194eae3e37fc01e4d00da7157a89bac83da0d6547cc569da6f3ce41be8f48c546daf2d6b060ae0e1ac66e9ee2e1eaf767577242fbc7bfd0d4a0fcea6bb5e0f816e84ddda33f7c54f714f0c389877c8f91485e7bed31701a1a1bef244bdd508b48ed7bc3292f0f45948a0edbe8573a9269d1c79f662caf407f02ee57374a76b2e719a43e51f3e409d5c7d944e1e9598b488499c065159bd11f3754acfe44d913b25f40a8f35e1740d6e5badfecaf067c0e7396f19ae0559cf5db3ab5c24082268e2f274b1d514489b4de0aa446d48aed8dc94051e4c520c6cb49b3123a6a6fe47f1d540c0e654b3eb951874b7ad7f70ed85e27140e5900477de94222517f9632127f567e1af1412b6a897f8252ccceeba8736b2b7681a25f953488bdc5622b843f02711c5f5c6861488ea927ac20d6ede2379f97250840262f9f42dd7402bc99e7d61879d8ea2882d60da8c3c38c556c8be30ac86d396b71b16bd07480f60ab462a7a9e6008438bf4d8602e474b6e62698169243159ae0a717f309878119fed2f8db42f4d345fa1d861e12585ee2f731083db9f378e2ed0e5fa84a42981dc87c5761d4919d7fc43c667974700a2b82a5306dddf637e207c5b2c539de8c9f7af4b34ecfc1bdd1b697d24e85d3161951d728f773b1c84355c7811013fbcbec1f9329b6c72797b751e0c27026d9e434e51733eb0593231d259a4ab6aa41db3b64f9c91b6ef40a8d76c7ba514d5f76fac515962098494dd56d43a0af0d9f646650b4adac58f84577f68aaa95cb7fa88086dd5c0d8332914540b022ae16fb55c4bd65b10abf012d9dd9e362a2f33fe071af582c27cf6ac35bc9bb4ce5cfd3c9543560635857fd8e9ab02089b535fb9a2e2223131755e4aa139cd964a6bdd430d8ff1bb2ca504fcda20d47bbfe1c710204bc0d8c36094a55e4194f41dce95652f26b25fa25fe5c03e0b68158a39d20a04f8c0bf8497d4ab20157a7536f56e07620fdfaacd310a6b4a8e4fb3276eaf487a43e463bdd2dcf8e04838d0374ec52d81933b477a083e26ce37349090be0a3a862193744955857d0bdab339d87b185b9af67742cbc313828b1e8831f7f30522f668a3bb56c3cc45f5e7d48885e56a13b14bebbd82e1fa500aea45aa3584e2c740821ba4e9c45c655f9c5e6c71ae910f725efd9d7166306e1fc103767696c10cf8bb78ef69cbd294c45d87b03457e66716208ca251241e4277dff8c17f6af7c2ee19eda81b4e9bfc21ec7b68a2d1dcdba5a0e69e6be76ee51e5449c39e083666111640781a348d4e512104e488a3a9e85e1f58fe25e65eff4e42545f71d69c92d2b71ea3948f4af7e5bd5a1f3cd87f0bb474896b623f48b6328e2430df70a4eed5d6d36d0a922f8400d5ca70cf7edbf46802a05121b5ebb4f80ea9056f4bbd6cfe621839eafc9773ae3b66899edb16b7ed7ff3063bcceb868bcb4643afdf1e880de5be407f84b779cc85a3237fdc48819a20aa9b4cb6c8c9b75667bc0584f134beaef3e96a9403040132e505aca4a04b7dc294fb31aff3e0a23eaca698f111022ef05257776d52ff949730e4bd8fa5807d1e976468380bf090a52200cb28c821698ecb99e5badd6648c4887eaadbfa42bd927c1d014fb4ad0b5b2a6ce423a7253f9b5664cdb4e0e5108f51cb5544d75be698ce676313193113f22af8b3fdf9f7c689f4ad492ad508518c345709834e3def26fad6ad474cdceb194360ba7a87a6595d80a7f09d2e75dfdb2f9ad89569462b3e8162912d3aaf8ef65cb641b6efec746405420d3228d2d7d090701b55e76c87eebc70579a83e429524be664c10411d4e76497d13afda0a2299ba17e6da685aeeb1607a0bc6fd6820d663635e58d2789ada460562e1a314f03bc4d7e842de1c1518cdc73f70115e669988cb5e0e55b9449ebeb9afbf762cc82e4ac84fe6272564e9eb62f1a1eff3989200b4ed2eae16853e14d7cac2cb9e8af564e705c899a499b452ebfc419980100c708bd00cd0f633c773abeabf35a5d70186c63c7e43b9a4cdbcba1be99f047fa2e53e7194af3247bd2f9f0556a06346f296717812f635203e24408a4525cfaacbfadf3d30f38384d95e301b287f62f0a593210f673f78df0d44a9e6d09e3791c4e42dcc562aeaca2aa77fb0a491aa87f47f947aa83be3a46cf7d09ad14f6c8b50cecb5a4f03d027f10e1e1c9356133e963d65777954e26dc3d58be0652a42a6b8381c01ce55f7435e6957fe9b1951e2c01539292497f59fb074bbcc98e82375e4d40ce89ae9a0dd12f4799e343f73444c8ccb0680706c95628a086bcf01aea3265f17ade8a07c1905040316753b2661465ca91485d2d14a8480fd2add5b7d0be99f5d3105d8473f432b87543790083a7da9b6d5d084938c926d61703c722f3eeb6a279f148e762ed9c88c3c18d382515b0b5a63fa01c2d607eb06aafd35c8aef247bab1a6082bfe329ef8a94b636cd8660499fec8e09cf14250c964f80d497182a3e1989f6d5b78389e96ea85d7b67842680ebfde46d978dd8ba33fe97652396c14b532c9c387fb3630fc5e5678b5ed7c7bfed5c237170fea0f758670280d371d67b47ff6c50f1289dc736f801c4b8819531600c41726e0a40810db7e86ee49b3d6c4daf2a063ee207934cad84db0e010a78152feb8f1c9e9eb48ced9c4323aa960a32eb01b5b1c4db2b7d5abbacba7f46241a3023c08bd70bf283b7e3027ed6c2d3e06388ce14992eedd21cc5943a5c795c890b677b71597deeee39957e8362b47e8c74e58039b4e0e175a54a853bbd049ac964ebc6c458e4c5dfd65c68d36a0987d913d406d59a6db74d437fd5290a6c7acb8382b835a730684a58bd3c4809b6ec21de46ac5da55ee4612c16364fd89a85f8a06aea34eca714489d44eeda6239b6b8d8c85900d2575c9140503ef21f897eaf5e80e3ee40ddce6f1d1f35934dc2b542cc28253e6dc9d971b6460ce85b8cea1a833baa3ce78c6f78ce290f88d7d37a053e1d51419a3ea3b1687cd818de85e2f3ed21478d687f609009061ce21b768cff47ed9647c60ef12cfd28b82e7f1aaefeeb29e126845d2369e4f01a6a21be63f7d3e07d18096be3e26ba8a06defdc28ce90b0576f57984d6db477d3bec4d697eff34e9fb36a378a0d9ab2796eb4a036fb35624112388ffd6252adf53942d3bba3ed321d65d3d8205fd45263102fede7b00950516228a8b5318ee29c51c2fbe2d624016c296d3cb42adf941ef555ac38e8d6feaa55def4b89b7d1b10e303298e24743275c58fd6c7b472e5d6b74787cd826f18125f8bfe5268872732cf77f7e99862d7d4564805fd28235890ae2f70d4ce1d3d88ba74e03c717de6f513f5c7e2c3fd41c76ae63a1091924cb17727c194a30fdf5056c9f3ac939129c3770400479b158d7403721c7a12ee81ca453affe24fc1b42fe3e5de0b6240d0eadb2d04ad34ab86c33ba8b6e1b1f9125ae8c1456ba0950b716c12a33900c8fbcfffc4eec6b4ca0c4a2fdc33e0ca0deeff01cb5e7f5291eb6185aee662027e4ad95ef3f2b329aaa3719d6eff1b01c6294c5721d57ae41fc0f604bd5a98b8ebaa4b7c751600aeaf097146938e8b901f6bbf88af531c7db6da7e7c9d26f95b53c57006a53d940c3e94a8f9638ace9ba7769569add350952cf6a3c8974a47104439be8a9cd7789a456aad434a5ba4aad4667093b914c954f0b5260222c7d1e48b7d4ad7ea09016666c11499e4083dcb31e16fd98af93f7987e7735119e73c0082d88c63ed0613f3baa6efca9cc1369d6a8e262c30b580aff74296d5d386697c8d1398b1f3b8d1eb025cb4cacefa83b7cb9cfc5d2f3a9bead719d03c4742930a773d0556e9533e11dc6688cea408114ecad5cbc87430ae4913bdd0680399c643a54d5e117d796bc5b860c33a6d558ffae0ff7a98f87d04f3544d6b472bd33bd10a0ae5800f24cc14e73573f2163ef753d6c3e9f361cb02e3153f0d652eada6ad61e776166a7dd1d43bce16179efb3a29ccfd8f1e842818c1788915aaeae0635c8dec3aecbb0bdec7d9ba08045ca0f3b91224093ab06dd6390d42f2213079760afd19ad1c18e4101e432e5d19def57c791865dcb02e6050671ac11bdbd4c52cdc7d4e0f5d4f87ff4e7a734cb3ed0f0fbf4dec2d69f553a2316f75c763327695ee1c87d8ef13900be669dcb36bc400fbb57fcad39f5f3152b0e8cf519c7f63d3694e7050c6b8b564269aa42964d89c4a71dd3b9412c5a344846bebc1dedbe7e17801c8d2f2129c9b4185b26b120b579fd0612051adcc8937fd016f1dc6c9d89a483bf045436f32300f12ef53e981bb07c50453cbc1f4352c9ebe1a7f05a555614adc6d47d85e51df5acebeb66c4d6b26f8d01f1bde67486592d8eb646ac81d67f6cc2fcbacbd2034e3090ca0709f0defba2d8e94c81c99362ebe0aaaaf4d7cbca108cfd75d7029a113095c3a17a05490ab5cb0dadec734e2ffacc5fbb743b98a704060b628458fe930a6073b0f7a9b056312ccc3d6c919571e596c6a7df8c4b4fee8dd6cf4e40d5d48ef9e100e6f5a6f8b2280e5f7a4d48f6ac7260567183248d027a672db86cb695a9b92c5a0b6a9482c4a9961456c4b7de6ddbf5cbb897bf9411739edc4f5ec8a1faa424bd09310ef27e86a1bc3642efe1f5a121be175d6b68d4c2e1c56a51a63972543aa32aa967715b26e39b72b8d9b4f60a91ceaa3da5fdae47b8dbf6e56a6eda40e1943ae5e8d71346f278b7a5e5dcdeb7220ca27388fa608ebf5644ad1bdc5d445e1ba1d32d83902837c6e900fbe932bf2ba71b84753f5149b03b735c1a8cc37c9b79c7f4881d28c319e25edea46f2ac6986ae907a7e595d4fe151609e19069211c9c0a88ae4c65b32f71b183c391f83f781d869568b67774927c72de71c98157cbdf2d3b56de569418d23b0004d8f09ace0b7684d6f9ad4433cc7ca471a8bdbd4b4b396fabd9db448e983e8a699949e10e6f18118c5f04fc90b150309dfe40fbb7cfae057e99a9d6e508c9449c59c5e6d133620934577a470e006bf7454b79a11d6fe232ab7dbc83296d7d31414a85ef055fd79f665dfd9001f68acf97920d0c7ec01f12ad24af68ba7988f4305b82925e68442dbb69ac7e07a5c295121537ad12ce64949ca350873a0ddae726610f46a6ccaaee0d89514c3c7d964d642359323bafa732fd39861d0eb1792cb5d29e9e67379ab2631571661028a6b32ab7b7d2fb3d5162a5061eede9ad2ab2dc8e75fd7d3cff6cb209f86ee322af01c03c19d03647cf1718e0235d0c08d1f74437b0147672b4feeef311e62b36896284066c4913c9ed12b956bd0e3b486025c292f26d6f706d211e64f3648c91ea63cff91046ed3a7257dd3d2c6873fb6614dda46ca626c88faa5ea793a7ce0712bd77a7445bd51c6dbcbe3b736bcd969d4bcad019007cf738549e1c6f90c535800790e11eee6215bf8052a61fa4db261f3b36bb0f6f44ff84a683eefdb679bbc6af3c4ff74d491b9b814c8e7f37690fdbf01fbadd989e6019ad978e5121e26b1d4bdc4c1f5faf1c533656b9c17ac5c31f5dfed3785a71b14c2f29245951b253afa2cdb6866f51245ad6fe690393515f129558b049272cacd52f412ea20600a51100e6d528fd7d37f683377a2e69dd36ec3ebd87ffd278bb948075eff51477404104643c1736a28839f8369b185349d5a8e10d9f9688c74ed10848442f5155d128f36b8b1e5088dd7c74fd63ec6e66d2de68956234e899b1136d1d9ddabb35a70690b71fe5d362e89f09f8c0e5f1337ea83369888b726806add4c2bd94e81b7baf9f4dc348d70db03998bc14b59daa253693293a11d1fec6b242000da70dfaec80aafa0154ce2ea8d922bfd94cdd67796c5a24bc7ac91f11e00f639ef1d034a0409e285823e7893bf9ba5f9e14adcb84611c7a08d9aec66ecf48d15cf65f008f32c0c3b0cb9e40db87cba1517256cc1d2

end A340230.SmallSquarefreeMasks

/-! Squarefree masks for the bounded divisor-chain search. A periodic binary word
marks all proper multiples of each eligible divisor. The word is proved correct for
the entire search interval. Numerical checks multiply disjoint slices of this word
in a balanced tree and identify each of the six constants with its primorial. -/


namespace A340230.SmallSquarefreeMasks.PeriodicBits

/-- A finite periodic mask, evaluated by a single geometric quotient. -/
def repeatBits (d k : ℕ) : ℕ := (2 ^ (d * k) - 1) / (2 ^ d - 1)

private def bitSum (d k : ℕ) : ℕ := ∑ i ∈ Finset.range k, 2 ^ (d * i)

private theorem bitSum_succ (d k : ℕ) :
    bitSum d (k + 1) = bitSum d k + 2 ^ (d * k) := by
  simp [bitSum, Finset.sum_range_succ]

private theorem bitSum_lt {d : ℕ} (hd : 0 < d) (k : ℕ) :
    bitSum d k < 2 ^ (d * k) := by
  induction k with
  | zero => simp [bitSum]
  | succ k ih =>
    have hexp : d * k + 1 ≤ d * (k + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [bitSum_succ]
    calc
      bitSum d k + 2 ^ (d * k) < 2 ^ (d * k) + 2 ^ (d * k) := by omega
      _ = 2 ^ (d * k + 1) := by rw [pow_succ, Nat.mul_two]
      _ ≤ 2 ^ (d * (k + 1)) := Nat.pow_le_pow_right (by decide) hexp

/-- The fast quotient is exactly the sum of separated one-bits. -/
theorem repeatBits_eq_sum {d : ℕ} (hd : 0 < d) (k : ℕ) :
    repeatBits d k = ∑ i ∈ Finset.range k, 2 ^ (d * i) := by
  have hpow : 2 ≤ 2 ^ d := by
    have h := Nat.one_lt_two_pow (Nat.ne_of_gt hd)
    omega
  simpa only [repeatBits, ← pow_mul] using (Nat.geomSum_eq (m := 2 ^ d) hpow k).symm

private theorem bitSum_testBit {d : ℕ} (hd : 0 < d) (k n : ℕ) :
    (bitSum d k).testBit n = true ↔ ∃ j < k, d * j = n := by
  induction k with
  | zero => simp [bitSum]
  | succ k ih =>
    rw [bitSum_succ, ← Nat.or_two_pow_eq_add_of_lt (bitSum_lt hd k), Nat.testBit_or]
    simp only [Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro (⟨j, hj, he⟩ | he)
      · exact ⟨j, Nat.lt_succ_of_lt hj, he⟩
      · exact ⟨k, Nat.lt_succ_self k, he⟩
    · rintro ⟨j, hj, he⟩
      by_cases h : j < k
      · exact Or.inl ⟨j, h, he⟩
      · have heq : j = k := by omega
        exact Or.inr (heq ▸ he)

/-- Bit n of the finite periodic mask is set exactly at the first k multiples
of d, including zero. No assertion is made for the degenerate period d=0. -/
theorem testBit_repeatBits {d : ℕ} (hd : 0 < d) (k n : ℕ) :
    (repeatBits d k).testBit n = true ↔ n < k * d ∧ d ∣ n := by
  rw [repeatBits_eq_sum hd]
  change (bitSum d k).testBit n = true ↔ _
  rw [bitSum_testBit hd]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨by simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left hj hd, ⟨j, rfl⟩⟩
  · rintro ⟨hn, ⟨j, rfl⟩⟩
    refine ⟨j, (Nat.mul_lt_mul_left hd).mp ?_, rfl⟩
    simpa [Nat.mul_comm] using hn

end A340230.SmallSquarefreeMasks.PeriodicBits

namespace A340230.SmallSquarefreeMasks

/-- The inclusive primorial after adjoining one more possible prime. -/
private theorem primorial_step (n : ℕ) :
    primorial (n+1) = primorial n * (if (n+1).Prime then n+1 else 1) := by
  classical
  unfold primorial
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> simp [*, mul_comm]

/-- Product of the next n integers whose corresponding bitmap bit is zero. -/
def intervalProduct : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k+1, a, flags =>
    (if flags.testBit 0 then 1 else a+1) * intervalProduct k (a+1) (flags >>> 1)

theorem intervalProduct_correct (n a flags : ℕ)
    (h : ∀ j < n, flags.testBit j = false ↔ (a + (j + 1)).Prime) :
    primorial (a+n) = primorial a * intervalProduct n a flags := by
  induction n generalizing a flags with
  | zero => simp [intervalProduct]
  | succ k ih =>
    have hs (j : ℕ) (hj : j < k) :
        (flags >>> 1).testBit j = false ↔ (a+1+(j+1)).Prime := by
      rw [Nat.testBit_shiftRight]
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using h (1+j) (by omega)
    have h0 := h 0 (by omega)
    simp only [Nat.zero_add] at h0
    rw [show a+(k+1)=a+1+k by omega, ih (a+1) (flags >>> 1) hs, primorial_step a, intervalProduct]
    cases hb : flags.testBit 0 <;> simp_all [mul_assoc]

end A340230.SmallSquarefreeMasks

namespace A340230.SmallSquarefreeMasks

/-- Setting every second and later multiple of d leaves the divisor itself unmarked. -/
def multiples (d : ℕ) : ℕ :=
  A340230.SmallSquarefreeMasks.PeriodicBits.repeatBits d (65521 / d + 1) <<< (2*d)

private theorem multiples_spec {d n : ℕ} (hd : 0 < d) (hn : n ≤ 65521) :
    (multiples d).testBit n = true ↔ 2*d ≤ n ∧ d ∣ n := by
  rw [multiples, Nat.testBit_shiftLeft]
  by_cases hdn : 2*d ≤ n
  · simp only [hdn, decide_true, Bool.true_and, true_and]
    rw [A340230.SmallSquarefreeMasks.PeriodicBits.testBit_repeatBits hd]
    have lower : 65521 < (65521 / d + 1)*d := by simpa only [Nat.mul_comm d] using Nat.lt_mul_div_succ 65521 hd
    have hdiv : d ∣ 2*d := by simp
    simpa only [show n-2*d < (65521/d+1)*d by omega, true_and] using
      (Nat.dvd_sub_iff_left hdn hdiv)
  · simp [hdn]

/-- The wheel visits all primes as well as some harmless composite divisors. -/
def qualified (d : ℕ) : Bool := (2 ≤ d) && (d == 2 || d % 2 != 0) &&
    (d == 3 || d % 3 != 0) && (d == 5 || d % 5 != 0) && (d == 7 || d % 7 != 0)

private theorem qualified_two_le {d : ℕ} (h : qualified d = true) : 2 ≤ d := by
  simp only [qualified, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1

private theorem qualified_prime {d : ℕ} (hd : d.Prime) : qualified d = true := by
  have keep (q : ℕ) (hq : 2 ≤ q) : (d == q || d % q != 0) = true := by
    by_cases h : d % q = 0
    · rcases (Nat.dvd_prime hd).mp (Nat.dvd_of_mod_eq_zero h) with hq' | rfl
      · omega
      · simp
    · simp [h]
  simp only [qualified, hd.two_le, decide_true, keep 2 (by decide), keep 3 (by decide),
    keep 5 (by decide), keep 7 (by decide), Bool.and_self]

/-- The bitmap begins with the two nonprimes 0 and 1. -/
def flags : ℕ → ℕ
  | 0 => 3
  | k+1 => if qualified (k+1) then flags k ||| multiples (k+1) else flags k

private theorem flags_spec {n : ℕ} (hn : n ≤ 65521) (k : ℕ) :
    (flags k).testBit n = true ↔ n < 2 ∨
        ∃ d : ℕ, qualified d = true ∧ d ≤ k ∧ 2*d ≤ n ∧ d ∣ n := by
  induction k with
  | zero =>
    have tiny : (3:ℕ).testBit n = true ↔ n < 2 := by
      change ((2:ℕ)^2-1).testBit n = true ↔ _
      rw [Nat.testBit_two_pow_sub_one]
      simp
    simpa [flags,qualified] using tiny
  | succ k ih =>
    rw [flags]
    by_cases p : qualified (k+1) = true
    · simp only [p, if_true, Nat.testBit_or, Bool.or_eq_true, ih, multiples_spec (by have := qualified_two_le p; omega : 0 < k+1) hn]
      constructor
      · rintro ((h|⟨d,hd,hdk,hs,hv⟩)|⟨hs,hv⟩)
        · exact Or.inl h
        · exact Or.inr ⟨d,hd,by omega,hs,hv⟩
        · exact Or.inr ⟨k+1,p,by omega,hs,hv⟩
      · rintro (h|⟨d,hd,hdk,hs,hv⟩)
        · exact Or.inl (Or.inl h)
        · rcases Nat.lt_or_eq_of_le hdk with h|rfl
          · exact Or.inl (Or.inr ⟨d,hd,by omega,hs,hv⟩)
          · exact Or.inr ⟨hs,hv⟩
    · rw [if_neg p, ih]
      constructor
      · rintro (h|⟨d,hd,hdk,hs,hv⟩)
        · exact Or.inl h
        · exact Or.inr ⟨d,hd,by omega,hs,hv⟩
      · rintro (h|⟨d,hd,hdk,hs,hv⟩)
        · exact Or.inl h
        · have hne : d ≠ k+1 := by rintro rfl; exact p hd
          exact Or.inr ⟨d,hd,by omega,hs,hv⟩

theorem flags_prime {n : ℕ} (hn : n ≤ 65521) :
    (flags 255).testBit n = false ↔ n.Prime := by
  rw [Bool.eq_false_iff]
  change (¬ (flags 255).testBit n = true) ↔ _
  rw [flags_spec hn]
  constructor
  · intro h
    by_contra nh
    have hn2 : 2 ≤ n := by by_contra! small; exact h (Or.inl small)
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hd := hp.two_le
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) nh
    have bound : n.minFac ≤ 255 := by
      by_contra! hx
      have := Nat.pow_le_pow_left (by omega : 256 ≤ n.minFac) 2
      omega
    exact h (Or.inr ⟨n.minFac,qualified_prime hp,bound,(Nat.mul_le_mul_right _ hd).trans
      (by simpa [pow_two] using hsq),Nat.minFac_dvd _⟩)
  · rintro hp (h|⟨d,hd,_,hs,hv⟩)
    · have := hp.two_le; omega
    · exact (Nat.prime_def_lt'.mp hp).2 d (qualified_two_le hd) (by have := qualified_two_le hd; omega) hv

end A340230.SmallSquarefreeMasks

namespace A340230.SmallSquarefreeMasks

/-- Split the bitmap before multiplying so both the extracted words and the product
    tree stay bounded by the size of their own interval. -/
def balancedProduct : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, n, bits => intervalProduct n a bits
  | h+1, a, n, bits =>
    let k := n / 2
    balancedProduct h a k (bits % 2^k) *
      balancedProduct h (a+k) (n-k) (bits >>> k)

theorem balancedProduct_correct (h a n bits : ℕ)
    (good : ∀ j < n, bits.testBit j = false ↔ (a+(j+1)).Prime) :
    primorial (a+n) = primorial a * balancedProduct h a n bits := by
  induction h generalizing a n bits with
  | zero => exact intervalProduct_correct n a bits good
  | succ h ih =>
    let k := n / 2
    have hk : k ≤ n := Nat.div_le_self _ _
    have left (j : ℕ) (hj : j < k) :
        (bits % 2^k).testBit j = false ↔ (a+(j+1)).Prime := by
      simpa only [Nat.testBit_mod_two_pow, hj, decide_true, Bool.true_and] using good j (by omega)
    have right (j : ℕ) (hj : j < n-k) :
        (bits >>> k).testBit j = false ↔ (a+k+(j+1)).Prime := by
      rw [Nat.testBit_shiftRight]
      simpa only [Nat.add_assoc] using good (k+j) (by omega)
    rw [show a+n = a+k+(n-k) by omega, ih (a+k) (n-k) _ right, ih a k _ left]
    exact Nat.mul_assoc _ _ _

/-- Evaluate a checked slice of a given global nonprime bitmap. -/
def piece (bits depth start len : ℕ) : ℕ :=
  balancedProduct depth start len ((bits >>> (start+1)) % 2^len)

theorem primorial_piece (bits depth start len : ℕ)
    (hb : ∀ n ≤ 65521, bits.testBit n = false ↔ n.Prime)
    (hr : start+len ≤ 65521) :
    primorial (start+len) = primorial start * piece bits depth start len := by
  apply balancedProduct_correct
  intro j hj
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp only [hj, decide_true, Bool.true_and]
  have := hb (start+1+j) (by omega)
  simpa only [Nat.add_assoc, Nat.add_comm 1 j] using this

end A340230.SmallSquarefreeMasks


namespace A340230.SmallSquarefreeMasks


private def window (a len : ℕ) := piece (flags 255) 9 a len

private theorem window_correct (a len : ℕ) (hr : a + len ≤ 65521) :
    primorial (a + len) = primorial a * window a len :=
  primorial_piece _ _ _ _ (fun _ hn => flags_prime hn) hr

private theorem advance (a len x y : ℕ) (hr : a + len ≤ 65521)
    (prior : primorial a = x) (step : x * window a len = y) :
    primorial (a + len) = y := by
  rw [window_correct a len hr, prior, step]

private theorem tier0 : primorial 53 = value 0 :=
  advance 0 53 1 (value 0) (by decide) primorial_zero (by decide +kernel)

private theorem tier1 : primorial 251 = value 1 :=
  advance 53 198 (value 0) (value 1) (by decide) tier0 (by decide +kernel)

private theorem tier2 : primorial 997 = value 2 :=
  advance 251 746 (value 1) (value 2) (by decide) tier1 (by decide +kernel)

private theorem tier3 : primorial 4093 = value 3 :=
  advance 997 3096 (value 2) (value 3) (by decide) tier2 (by decide +kernel)

private theorem tier4 : primorial 16381 = value 4 :=
  advance 4093 12288 (value 3) (value 4) (by decide) tier3 (by decide +kernel)

private theorem tier5 : primorial 65521 = value 5 :=
  advance 16381 49140 (value 4) (value 5) (by decide) tier4 (by decide +kernel)


theorem value_eq_primorial (i : Fin 6) : value i = primorial (cut i) := by
  fin_cases i
  · exact tier0.symm
  · exact tier1.symm
  · exact tier2.symm
  · exact tier3.symm
  · exact tier4.symm
  · exact tier5.symm

theorem value_squarefree (i : Fin 6) : Squarefree (value i) := by
  rw [value_eq_primorial]
  exact squarefree_primorial _

theorem prime_dvd (i : Fin 6) {p : ℕ} (hp : p.Prime) (h : p ≤ cut i) :
    p ∣ value i := by
  rw [value_eq_primorial]
  exact hp.dvd_primorial_iff.mpr h

end A340230.SmallSquarefreeMasks
end

section

namespace A340230.SquarefulExceptions

/-- Starting value, initial count, offset and exact coprime divisor. -/

private def witnesses : List (ℕ × ℕ × ℕ × ℕ) := [
  (85148666950, 12, 1, 85148666951),
  (197273879644, 12, 0, 306532),
  (182924541339, 6, 0, 123),
  (126814717023, 6, 2, 88126975),
  (174894357471, 6, 1, 10144),
  (165370584219, 6, 1, 860),
  (114832113819, 6, 0, 237),
  (124683605469, 6, 1, 1370),
  (124683605470, 12, 0, 1370),
  (213057829671, 6, 0, 123),
  (115348492869, 6, 1, 130),
  (115348492870, 12, 0, 130),
  (100072142619, 6, 1, 86980),
  (116833393671, 6, 1, 776),
  (204110183649, 6, 1, 1850),
  (85148666949, 6, 0, 573),
  (83563051449, 6, 1, 1150),
  (154227533223, 6, 1, 632),
  (115752327321, 6, 0, 16257),
  (115752327322, 12, 3, 115752327325),
  (100893821673, 6, 0, 46239),
  (208217540721, 6, 1, 25978),
  (151077000369, 6, 0, 489),
  (70274865369, 6, 1, 170),
  (70274865370, 12, 0, 170),
  (208837990929, 6, 1, 1030),
  (197273879643, 6, 0, 237),
  (185782352673, 6, 5, 185782352678),
  (131440234647, 6, 1, 56872),
  (128043923547, 6, 3, 6252450),
  (139513532889, 6, 1, 260830),
  (139513532890, 12, 0, 260830)]

def knownBad (m K : ℕ) : Bool := witnesses.any (fun w => w.1 == m && w.2.1 == K)

private def valid (w : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let j := w.2.2.1
  let d := w.2.2.2
  let n := w.1+j
  let u := n/d
  let t := smallTau d
  let target := 2^j*w.2.1
  decide (j<7 ∧ d≠0 ∧ d*u=n ∧ d.gcd u=1 ∧
    ((u=1 ∧ t≠target) ∨ (1<u ∧ (target%t≠0 ∨ target<2*t))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : witnesses.all valid = true := by decide +kernel

private theorem two_le_tau {u : ℕ} (h : 1<u) : 2 ≤ u.divisors.card := by
  have subs : ({1,u} : Finset ℕ) ⊆ u.divisors := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz|hz <;> rw [hz] <;> apply Nat.mem_divisors.mpr
    · exact ⟨one_dvd _,by omega⟩
    · exact ⟨dvd_rfl,by omega⟩
  have c := Finset.card_le_card subs
  simpa [ne_of_lt h] using c

theorem knownBad_sound (m K : ℕ) (hk : knownBad m K = true) :
    ¬ (∀ i : ℕ, i<7 → (m+i).divisors.card=2^i*K) := by
  intro run
  obtain ⟨⟨a,k,j,d⟩,mem,h⟩ := List.any_eq_true.mp hk
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨rfl,rfl⟩ := h
  let u := (a+j)/d
  have hv := List.all_eq_true.mp checked (a,k,j,d) mem
  change decide (j<7 ∧ d≠0 ∧ d*u=a+j ∧ d.gcd u=1 ∧
    ((u=1 ∧ smallTau d≠2^j*k) ∨ (1<u ∧ (2^j*k%smallTau d≠0 ∨ 2^j*k<2*smallTau d)))) = true at hv
  obtain ⟨hj,hd,hm,co,bad⟩ := of_decide_eq_true hv
  have cop : d.Coprime u := co
  rw [smallTau_eq hd] at bad
  have val : d.divisors.card*u.divisors.card=2^j*k :=
    (cop.card_divisors_mul.symm.trans (congrArg (fun x : ℕ => x.divisors.card) hm)).trans (run j hj)
  rcases bad with ⟨hu,wrong⟩|⟨hu,rem|below⟩
  · exact wrong (by simpa [hu] using val)
  · exact rem (Nat.mod_eq_zero_of_dvd ⟨_,val.symm⟩)
  · have greater := Nat.mul_le_mul_left d.divisors.card (two_le_tau hu)
    rw [val] at greater
    omega

end A340230.SquarefulExceptions
end

section

namespace A340230.ReducedCheck
open ExactEnumeration

/-- The largest selected cutoff is 65,521. -/
def rows : List (ℕ×ℕ) := [0,1,2,3,4,5].map fun i : Fin 6 => (SmallSquarefreeMasks.cut i, SmallSquarefreeMasks.value i)

private def Valid (z : ℕ×ℕ) := Squarefree z.2 ∧ ∀ p, Nat.Prime p → p≤z.1 → p∣z.2

private theorem rows_valid (z : ℕ×ℕ) (h : z∈rows) : Valid z := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact ⟨SmallSquarefreeMasks.value_squarefree i, fun _ hp h => SmallSquarefreeMasks.prime_dvd i hp h⟩

/-- Once the size inequality holds, exactly one gcd tests all squares up to the cutoff. -/
def testMask (n weight : ℕ) : List (ℕ×ℕ) → Bool
  | [] => false
  | (c,p)::rest => if n < (c+1)^2 * weight then
      let a := p%n
      a % (n.gcd ((a*a)%n)) == 0
    else testMask n weight rest

private theorem testMask_false {n : ℕ} (hn : n≠0)
    (hr : ∀ p : ℕ, p.Prime → p∣n → 11≤p) (h3 : 3∣n.divisors.card)
    (xs : List (ℕ×ℕ)) (hv : ∀ z∈xs, Valid z) :
    testMask n (11^(needed n.divisors.card-2)) xs=false := by
  induction xs with
  | nil => rfl
  | cons z tail ih =>
    obtain ⟨c,p⟩ := z
    simp only [testMask]
    split
    · rename_i hsmall
      have hrow := hv (c,p) (by simp)
      by_contra! h
      have hd : n.gcd (((p%n)*(p%n))%n)∣p%n := Nat.dvd_of_mod_eq_zero (by simpa using h)
      exact RoughSquareBound.mask_excludes_three hn (by decide : 0<11) hr hrow.1 hrow.2 hsmall hd h3
    · exact ih fun r rh => hv r (by simp [rh])

def term (n t : ℕ) : Bool := match StripCounts.strip n t with
  | none => true
  | some (u,v) => if v==1 then u != 1 else
      decide (u<11^needed v) || ((v%3 == 0) && testMask u (11^(needed v-2)) rows)

theorem term_false {n t : ℕ} (hn : n≠0) (ht : n.divisors.card=t) : term n t=false := by
  obtain ⟨u,v,hs,hu,hv,rough⟩ := StripCounts.strip_sound hn ht
  simp only [term,hs]
  by_cases one : v=1
  · have h1 := (Nat.divisors_card_eq_one_iff u).mp (hv.trans one)
    simp [one,h1]
  · have c := divisorChain_of_pos u 11 (by omega) rough
    have low := c.rough_power (by decide : 0<11) (needed_bound _)
    rw [hv] at low
    simp only [one,beq_iff_eq,if_false,not_lt_of_ge low,decide_false,Bool.false_or]
    by_cases div : 3∣u.divisors.card
    · rw [←hv,testMask_false (by omega) rough div rows rows_valid,Bool.and_false]
    · have hmod : v%3≠0 := by simpa [Nat.dvd_iff_mod_eq_zero,hv] using div
      simp [hmod]

def runOffsets (m K : ℕ) (is : List ℕ) : Bool := is.any fun i => term (m+i) (2^i*K)

private theorem offsets_false {m K : ℕ} (hm : 0 < m) (h : ∀ i<7, (m+i).divisors.card=2^i*K)
    (is : List ℕ) (hi : ∀ i∈is, i<7) : runOffsets m K is=false := by
  simp only [runOffsets,List.any_eq_false]
  intro i hmem yes
  simp [term_false (by omega : m+i≠0) (h i (hi i hmem))] at yes

private theorem except_false {m K : ℕ} (h : ∀ i<7, (m+i).divisors.card=2^i*K) :
    SquarefulExceptions.knownBad m K=false := by
  by_contra! hn
  exact SquarefulExceptions.knownBad_sound m K (by simpa using hn) h


def paired (l K : ℕ) : Bool := runOffsets l K [5,4,3,2,1] ||
  ((term l K || SquarefulExceptions.knownBad l K) &&
    (term (l+7) (128*K) || SquarefulExceptions.knownBad (l+1) (2*K)))


theorem paired_left_false {l K : ℕ} (hl : 0<l) (h : ∀ i<7, (l+i).divisors.card=2^i*K) : paired l K=false := by
  have hi (i : ℕ) (hh : i∈[5,4,3,2,1]) : i<7 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hh; omega
  have start : l.divisors.card=K := by simpa using h 0 (by decide)
  simp [paired,offsets_false hl h _ hi,term_false (by omega : l≠0) start,except_false h]

theorem paired_right_false {l K : ℕ} (h : ∀ i<7, (l+1+i).divisors.card=2^i*(2*K)) : paired l K=false := by
  have common : runOffsets l K [5,4,3,2,1]=false := by
    simp only [runOffsets,List.any_eq_false]
    intro i hi yes
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    have hi1 : 1 ≤ i := by omega
    have eq := h (i-1) (by omega)
    have power : 2^(i-1)*(2*K)=2^i*K := by rw [←Nat.mul_assoc,←Nat.pow_succ,show (i-1).succ=i by omega]
    rw [show l+1+(i-1)=l+i by omega,power] at eq
    simp [term_false (by omega : l+i≠0) eq] at yes
  have last : (l+7).divisors.card=128*K := by simpa [Nat.add_assoc,←Nat.mul_assoc] using h 6 (by decide)
  simp [paired,common,term_false (by omega : l+7≠0) last,except_false h]

end A340230.ReducedCheck
end

namespace A340230.PairedThree
open ExactEnumeration SmallSquarefreeMasks

private def noSquare (n P : ℕ) : Bool :=
  let a := P % n
  a % n.gcd ((a*a)%n) == 0

private def reject (q : ℕ) : Bool :=
  noSquare (q-2) (value 4) || noSquare (q-4) (value 5) ||
    q % 3 != 0 || ReducedCheck.paired (q-6) 6

private theorem noSquare_false (i : Fin 6) (n : ℕ) (hn : 0 < n) (h2 : n % 2 = 1)
    (h3 : n % 3 ≠ 0) (ht : 3 ∣ n.divisors.card)
    (hb : n < (cut i+1)^2 * 5^(needed n.divisors.card-2)) :
    noSquare n (value i) = false := by
  have rough (p : ℕ) (hp : p.Prime) (hd : p ∣ n) : 5 ≤ p := by
    have := hp.two_le
    have hm := Nat.mod_eq_zero_of_dvd hd
    by_contra! high
    interval_cases p <;> norm_num at * <;> omega
  by_contra! bad
  have hit : n.gcd (((value i%n)*(value i%n))%n) ∣ value i%n :=
    Nat.dvd_of_mod_eq_zero (by simpa [noSquare] using bad)
  exact RoughSquareBound.mask_excludes_three hn.ne' (by decide : 0 < 5)
    rough (value_squarefree i) (fun _ hp h => prime_dvd i hp h) hb hit ht

private theorem slow {q : ℕ} (h : reject q = true) (lo : 5 < q) (hi : q ≤ 213536830506)
    (odd : q % 2 = 1) (div : 3 ∣ q) (two : (q-2).divisors.card = 96)
    (four : (q-4).divisors.card = 24) : ReducedCheck.paired (q-6) 6 = true := by
  have h3 := Nat.mod_eq_zero_of_dvd div
  have a := noSquare_false 4 (q-2) (by omega) (by omega) (by omega)
    (by rw [two]; decide) (by rw [two]; exact Nat.lt_of_le_of_lt (by omega : q-2 ≤ 213536830506) (by decide))
  have b := noSquare_false 5 (q-4) (by omega) (by omega) (by omega)
    (by rw [four]; decide) (by rw [four]; exact Nat.lt_of_le_of_lt (by omega : q-4 ≤ 213536830506) (by decide))
  simpa [reject,a,b,h3] using h

/-- Every prime from the running lower bound to 18999 is reached.
The tail after each chosen prime is itself a complete search list. -/
private def Covered : List ℕ → ℕ → Prop
  | [], l => 19000 ≤ l
  | p :: ps, l => (∀ r : ℕ, r.Prime → l ≤ r → r < 19000 → p ≤ r) ∧ Covered ps (p+1)

private def gapOK : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, l => (flags 255).testBit l && gapOK k (l+1)

private theorem gap_sound (r k l : ℕ) (hr : r.Prime) (hs : r < 19000)
    (hl : l ≤ r) (hh : gapOK k l = true) : l+k ≤ r := by
  induction k generalizing l with
  | zero => omega
  | succ k ih =>
    simp only [gapOK,Bool.and_eq_true] at hh
    have ne : l ≠ r := by
      rintro rfl
      have x := (flags_prime (by omega : l ≤ 65521)).mpr hr
      simp [x] at hh
    have := ih (l+1) (by omega) hh.2
    omega

private def full : List ℕ → ℕ → Bool
  | [], l => decide (19000 ≤ l)
  | p :: ps, l => gapOK (p-l) l && full ps (p+1)

private theorem full_sound (ps : List ℕ) (l : ℕ) (ok : full ps l = true) : Covered ps l := by
  induction ps generalizing l with
  | nil => simpa [full,Covered] using ok
  | cons p ps ih =>
    simp only [full,Bool.and_eq_true] at ok
    rw [Covered]
    refine ⟨?_, ih _ ok.2⟩
    intro r hr hl hs
    have := gap_sound r (p-l) l hr hs hl ok.1
    omega

private def primes35 : List ℕ := 18341 :: 18353 :: 18367 :: 18371 :: 18379 :: 18397 :: 18401 :: 18413 :: 18427 :: 18433 :: 18439 :: 18443 :: 18451 :: 18457 :: 18461 :: 18481 :: 18493 :: 18503 :: 18517 :: 18521 :: 18523 :: 18539 :: 18541 :: 18553 :: 18583 :: 18587 :: 18593 :: 18617 :: 18637 :: 18661 :: 18671 :: 18679 :: 18691 :: 18701 :: 18713 :: 18719 :: 18731 :: 18743 :: 18749 :: 18757 :: 18773 :: 18787 :: 18793 :: 18797 :: 18803 :: 18839 :: 18859 :: 18869 :: 18899 :: 18911 :: 18913 :: 18917 :: 18919 :: 18947 :: 18959 :: 18973 :: 18979 :: 19000 :: []
private def primes34 : List ℕ := 17791 :: 17807 :: 17827 :: 17837 :: 17839 :: 17851 :: 17863 :: 17881 :: 17891 :: 17903 :: 17909 :: 17911 :: 17921 :: 17923 :: 17929 :: 17939 :: 17957 :: 17959 :: 17971 :: 17977 :: 17981 :: 17987 :: 17989 :: 18013 :: 18041 :: 18043 :: 18047 :: 18049 :: 18059 :: 18061 :: 18077 :: 18089 :: 18097 :: 18119 :: 18121 :: 18127 :: 18131 :: 18133 :: 18143 :: 18149 :: 18169 :: 18181 :: 18191 :: 18199 :: 18211 :: 18217 :: 18223 :: 18229 :: 18233 :: 18251 :: 18253 :: 18257 :: 18269 :: 18287 :: 18289 :: 18301 :: 18307 :: 18311 :: 18313 :: 18329 :: primes35
private def primes33 : List ℕ := 17207 :: 17209 :: 17231 :: 17239 :: 17257 :: 17291 :: 17293 :: 17299 :: 17317 :: 17321 :: 17327 :: 17333 :: 17341 :: 17351 :: 17359 :: 17377 :: 17383 :: 17387 :: 17389 :: 17393 :: 17401 :: 17417 :: 17419 :: 17431 :: 17443 :: 17449 :: 17467 :: 17471 :: 17477 :: 17483 :: 17489 :: 17491 :: 17497 :: 17509 :: 17519 :: 17539 :: 17551 :: 17569 :: 17573 :: 17579 :: 17581 :: 17597 :: 17599 :: 17609 :: 17623 :: 17627 :: 17657 :: 17659 :: 17669 :: 17681 :: 17683 :: 17707 :: 17713 :: 17729 :: 17737 :: 17747 :: 17749 :: 17761 :: 17783 :: 17789 :: primes34
private def primes32 : List ℕ := 16619 :: 16631 :: 16633 :: 16649 :: 16651 :: 16657 :: 16661 :: 16673 :: 16691 :: 16693 :: 16699 :: 16703 :: 16729 :: 16741 :: 16747 :: 16759 :: 16763 :: 16787 :: 16811 :: 16823 :: 16829 :: 16831 :: 16843 :: 16871 :: 16879 :: 16883 :: 16889 :: 16901 :: 16903 :: 16921 :: 16927 :: 16931 :: 16937 :: 16943 :: 16963 :: 16979 :: 16981 :: 16987 :: 16993 :: 17011 :: 17021 :: 17027 :: 17029 :: 17033 :: 17041 :: 17047 :: 17053 :: 17077 :: 17093 :: 17099 :: 17107 :: 17117 :: 17123 :: 17137 :: 17159 :: 17167 :: 17183 :: 17189 :: 17191 :: 17203 :: primes33
private def primes31 : List ℕ := 15991 :: 16001 :: 16007 :: 16033 :: 16057 :: 16061 :: 16063 :: 16067 :: 16069 :: 16073 :: 16087 :: 16091 :: 16097 :: 16103 :: 16111 :: 16127 :: 16139 :: 16141 :: 16183 :: 16187 :: 16189 :: 16193 :: 16217 :: 16223 :: 16229 :: 16231 :: 16249 :: 16253 :: 16267 :: 16273 :: 16301 :: 16319 :: 16333 :: 16339 :: 16349 :: 16361 :: 16363 :: 16369 :: 16381 :: 16411 :: 16417 :: 16421 :: 16427 :: 16433 :: 16447 :: 16451 :: 16453 :: 16477 :: 16481 :: 16487 :: 16493 :: 16519 :: 16529 :: 16547 :: 16553 :: 16561 :: 16567 :: 16573 :: 16603 :: 16607 :: primes32
private def primes30 : List ℕ := 15427 :: 15439 :: 15443 :: 15451 :: 15461 :: 15467 :: 15473 :: 15493 :: 15497 :: 15511 :: 15527 :: 15541 :: 15551 :: 15559 :: 15569 :: 15581 :: 15583 :: 15601 :: 15607 :: 15619 :: 15629 :: 15641 :: 15643 :: 15647 :: 15649 :: 15661 :: 15667 :: 15671 :: 15679 :: 15683 :: 15727 :: 15731 :: 15733 :: 15737 :: 15739 :: 15749 :: 15761 :: 15767 :: 15773 :: 15787 :: 15791 :: 15797 :: 15803 :: 15809 :: 15817 :: 15823 :: 15859 :: 15877 :: 15881 :: 15887 :: 15889 :: 15901 :: 15907 :: 15913 :: 15919 :: 15923 :: 15937 :: 15959 :: 15971 :: 15973 :: primes31
private def primes29 : List ℕ := 14869 :: 14879 :: 14887 :: 14891 :: 14897 :: 14923 :: 14929 :: 14939 :: 14947 :: 14951 :: 14957 :: 14969 :: 14983 :: 15013 :: 15017 :: 15031 :: 15053 :: 15061 :: 15073 :: 15077 :: 15083 :: 15091 :: 15101 :: 15107 :: 15121 :: 15131 :: 15137 :: 15139 :: 15149 :: 15161 :: 15173 :: 15187 :: 15193 :: 15199 :: 15217 :: 15227 :: 15233 :: 15241 :: 15259 :: 15263 :: 15269 :: 15271 :: 15277 :: 15287 :: 15289 :: 15299 :: 15307 :: 15313 :: 15319 :: 15329 :: 15331 :: 15349 :: 15359 :: 15361 :: 15373 :: 15377 :: 15383 :: 15391 :: 15401 :: 15413 :: primes30
private def primes28 : List ℕ := 14341 :: 14347 :: 14369 :: 14387 :: 14389 :: 14401 :: 14407 :: 14411 :: 14419 :: 14423 :: 14431 :: 14437 :: 14447 :: 14449 :: 14461 :: 14479 :: 14489 :: 14503 :: 14519 :: 14533 :: 14537 :: 14543 :: 14549 :: 14551 :: 14557 :: 14561 :: 14563 :: 14591 :: 14593 :: 14621 :: 14627 :: 14629 :: 14633 :: 14639 :: 14653 :: 14657 :: 14669 :: 14683 :: 14699 :: 14713 :: 14717 :: 14723 :: 14731 :: 14737 :: 14741 :: 14747 :: 14753 :: 14759 :: 14767 :: 14771 :: 14779 :: 14783 :: 14797 :: 14813 :: 14821 :: 14827 :: 14831 :: 14843 :: 14851 :: 14867 :: primes29
private def primes27 : List ℕ := 13711 :: 13721 :: 13723 :: 13729 :: 13751 :: 13757 :: 13759 :: 13763 :: 13781 :: 13789 :: 13799 :: 13807 :: 13829 :: 13831 :: 13841 :: 13859 :: 13873 :: 13877 :: 13879 :: 13883 :: 13901 :: 13903 :: 13907 :: 13913 :: 13921 :: 13931 :: 13933 :: 13963 :: 13967 :: 13997 :: 13999 :: 14009 :: 14011 :: 14029 :: 14033 :: 14051 :: 14057 :: 14071 :: 14081 :: 14083 :: 14087 :: 14107 :: 14143 :: 14149 :: 14153 :: 14159 :: 14173 :: 14177 :: 14197 :: 14207 :: 14221 :: 14243 :: 14249 :: 14251 :: 14281 :: 14293 :: 14303 :: 14321 :: 14323 :: 14327 :: primes28
private def primes26 : List ℕ := 13127 :: 13147 :: 13151 :: 13159 :: 13163 :: 13171 :: 13177 :: 13183 :: 13187 :: 13217 :: 13219 :: 13229 :: 13241 :: 13249 :: 13259 :: 13267 :: 13291 :: 13297 :: 13309 :: 13313 :: 13327 :: 13331 :: 13337 :: 13339 :: 13367 :: 13381 :: 13397 :: 13399 :: 13411 :: 13417 :: 13421 :: 13441 :: 13451 :: 13457 :: 13463 :: 13469 :: 13477 :: 13487 :: 13499 :: 13513 :: 13523 :: 13537 :: 13553 :: 13567 :: 13577 :: 13591 :: 13597 :: 13613 :: 13619 :: 13627 :: 13633 :: 13649 :: 13669 :: 13679 :: 13681 :: 13687 :: 13691 :: 13693 :: 13697 :: 13709 :: primes27
private def primes25 : List ℕ := 12577 :: 12583 :: 12589 :: 12601 :: 12611 :: 12613 :: 12619 :: 12637 :: 12641 :: 12647 :: 12653 :: 12659 :: 12671 :: 12689 :: 12697 :: 12703 :: 12713 :: 12721 :: 12739 :: 12743 :: 12757 :: 12763 :: 12781 :: 12791 :: 12799 :: 12809 :: 12821 :: 12823 :: 12829 :: 12841 :: 12853 :: 12889 :: 12893 :: 12899 :: 12907 :: 12911 :: 12917 :: 12919 :: 12923 :: 12941 :: 12953 :: 12959 :: 12967 :: 12973 :: 12979 :: 12983 :: 13001 :: 13003 :: 13007 :: 13009 :: 13033 :: 13037 :: 13043 :: 13049 :: 13063 :: 13093 :: 13099 :: 13103 :: 13109 :: 13121 :: primes26
private def primes24 : List ℕ := 12041 :: 12043 :: 12049 :: 12071 :: 12073 :: 12097 :: 12101 :: 12107 :: 12109 :: 12113 :: 12119 :: 12143 :: 12149 :: 12157 :: 12161 :: 12163 :: 12197 :: 12203 :: 12211 :: 12227 :: 12239 :: 12241 :: 12251 :: 12253 :: 12263 :: 12269 :: 12277 :: 12281 :: 12289 :: 12301 :: 12323 :: 12329 :: 12343 :: 12347 :: 12373 :: 12377 :: 12379 :: 12391 :: 12401 :: 12409 :: 12413 :: 12421 :: 12433 :: 12437 :: 12451 :: 12457 :: 12473 :: 12479 :: 12487 :: 12491 :: 12497 :: 12503 :: 12511 :: 12517 :: 12527 :: 12539 :: 12541 :: 12547 :: 12553 :: 12569 :: primes25
private def primes23 : List ℕ := 11467 :: 11471 :: 11483 :: 11489 :: 11491 :: 11497 :: 11503 :: 11519 :: 11527 :: 11549 :: 11551 :: 11579 :: 11587 :: 11593 :: 11597 :: 11617 :: 11621 :: 11633 :: 11657 :: 11677 :: 11681 :: 11689 :: 11699 :: 11701 :: 11717 :: 11719 :: 11731 :: 11743 :: 11777 :: 11779 :: 11783 :: 11789 :: 11801 :: 11807 :: 11813 :: 11821 :: 11827 :: 11831 :: 11833 :: 11839 :: 11863 :: 11867 :: 11887 :: 11897 :: 11903 :: 11909 :: 11923 :: 11927 :: 11933 :: 11939 :: 11941 :: 11953 :: 11959 :: 11969 :: 11971 :: 11981 :: 11987 :: 12007 :: 12011 :: 12037 :: primes24
private def primes22 : List ℕ := 10867 :: 10883 :: 10889 :: 10891 :: 10903 :: 10909 :: 10937 :: 10939 :: 10949 :: 10957 :: 10973 :: 10979 :: 10987 :: 10993 :: 11003 :: 11027 :: 11047 :: 11057 :: 11059 :: 11069 :: 11071 :: 11083 :: 11087 :: 11093 :: 11113 :: 11117 :: 11119 :: 11131 :: 11149 :: 11159 :: 11161 :: 11171 :: 11173 :: 11177 :: 11197 :: 11213 :: 11239 :: 11243 :: 11251 :: 11257 :: 11261 :: 11273 :: 11279 :: 11287 :: 11299 :: 11311 :: 11317 :: 11321 :: 11329 :: 11351 :: 11353 :: 11369 :: 11383 :: 11393 :: 11399 :: 11411 :: 11423 :: 11437 :: 11443 :: 11447 :: primes23
private def primes21 : List ℕ := 10289 :: 10301 :: 10303 :: 10313 :: 10321 :: 10331 :: 10333 :: 10337 :: 10343 :: 10357 :: 10369 :: 10391 :: 10399 :: 10427 :: 10429 :: 10433 :: 10453 :: 10457 :: 10459 :: 10463 :: 10477 :: 10487 :: 10499 :: 10501 :: 10513 :: 10529 :: 10531 :: 10559 :: 10567 :: 10589 :: 10597 :: 10601 :: 10607 :: 10613 :: 10627 :: 10631 :: 10639 :: 10651 :: 10657 :: 10663 :: 10667 :: 10687 :: 10691 :: 10709 :: 10711 :: 10723 :: 10729 :: 10733 :: 10739 :: 10753 :: 10771 :: 10781 :: 10789 :: 10799 :: 10831 :: 10837 :: 10847 :: 10853 :: 10859 :: 10861 :: primes22
private def primes20 : List ℕ := 9743 :: 9749 :: 9767 :: 9769 :: 9781 :: 9787 :: 9791 :: 9803 :: 9811 :: 9817 :: 9829 :: 9833 :: 9839 :: 9851 :: 9857 :: 9859 :: 9871 :: 9883 :: 9887 :: 9901 :: 9907 :: 9923 :: 9929 :: 9931 :: 9941 :: 9949 :: 9967 :: 9973 :: 10007 :: 10009 :: 10037 :: 10039 :: 10061 :: 10067 :: 10069 :: 10079 :: 10091 :: 10093 :: 10099 :: 10103 :: 10111 :: 10133 :: 10139 :: 10141 :: 10151 :: 10159 :: 10163 :: 10169 :: 10177 :: 10181 :: 10193 :: 10211 :: 10223 :: 10243 :: 10247 :: 10253 :: 10259 :: 10267 :: 10271 :: 10273 :: primes21
private def primes19 : List ℕ := 9209 :: 9221 :: 9227 :: 9239 :: 9241 :: 9257 :: 9277 :: 9281 :: 9283 :: 9293 :: 9311 :: 9319 :: 9323 :: 9337 :: 9341 :: 9343 :: 9349 :: 9371 :: 9377 :: 9391 :: 9397 :: 9403 :: 9413 :: 9419 :: 9421 :: 9431 :: 9433 :: 9437 :: 9439 :: 9461 :: 9463 :: 9467 :: 9473 :: 9479 :: 9491 :: 9497 :: 9511 :: 9521 :: 9533 :: 9539 :: 9547 :: 9551 :: 9587 :: 9601 :: 9613 :: 9619 :: 9623 :: 9629 :: 9631 :: 9643 :: 9649 :: 9661 :: 9677 :: 9679 :: 9689 :: 9697 :: 9719 :: 9721 :: 9733 :: 9739 :: primes20
private def primes18 : List ℕ := 8689 :: 8693 :: 8699 :: 8707 :: 8713 :: 8719 :: 8731 :: 8737 :: 8741 :: 8747 :: 8753 :: 8761 :: 8779 :: 8783 :: 8803 :: 8807 :: 8819 :: 8821 :: 8831 :: 8837 :: 8839 :: 8849 :: 8861 :: 8863 :: 8867 :: 8887 :: 8893 :: 8923 :: 8929 :: 8933 :: 8941 :: 8951 :: 8963 :: 8969 :: 8971 :: 8999 :: 9001 :: 9007 :: 9011 :: 9013 :: 9029 :: 9041 :: 9043 :: 9049 :: 9059 :: 9067 :: 9091 :: 9103 :: 9109 :: 9127 :: 9133 :: 9137 :: 9151 :: 9157 :: 9161 :: 9173 :: 9181 :: 9187 :: 9199 :: 9203 :: primes19
private def primes17 : List ℕ := 8123 :: 8147 :: 8161 :: 8167 :: 8171 :: 8179 :: 8191 :: 8209 :: 8219 :: 8221 :: 8231 :: 8233 :: 8237 :: 8243 :: 8263 :: 8269 :: 8273 :: 8287 :: 8291 :: 8293 :: 8297 :: 8311 :: 8317 :: 8329 :: 8353 :: 8363 :: 8369 :: 8377 :: 8387 :: 8389 :: 8419 :: 8423 :: 8429 :: 8431 :: 8443 :: 8447 :: 8461 :: 8467 :: 8501 :: 8513 :: 8521 :: 8527 :: 8537 :: 8539 :: 8543 :: 8563 :: 8573 :: 8581 :: 8597 :: 8599 :: 8609 :: 8623 :: 8627 :: 8629 :: 8641 :: 8647 :: 8663 :: 8669 :: 8677 :: 8681 :: primes18
private def primes16 : List ℕ := 7577 :: 7583 :: 7589 :: 7591 :: 7603 :: 7607 :: 7621 :: 7639 :: 7643 :: 7649 :: 7669 :: 7673 :: 7681 :: 7687 :: 7691 :: 7699 :: 7703 :: 7717 :: 7723 :: 7727 :: 7741 :: 7753 :: 7757 :: 7759 :: 7789 :: 7793 :: 7817 :: 7823 :: 7829 :: 7841 :: 7853 :: 7867 :: 7873 :: 7877 :: 7879 :: 7883 :: 7901 :: 7907 :: 7919 :: 7927 :: 7933 :: 7937 :: 7949 :: 7951 :: 7963 :: 7993 :: 8009 :: 8011 :: 8017 :: 8039 :: 8053 :: 8059 :: 8069 :: 8081 :: 8087 :: 8089 :: 8093 :: 8101 :: 8111 :: 8117 :: primes17
private def primes15 : List ℕ := 7013 :: 7019 :: 7027 :: 7039 :: 7043 :: 7057 :: 7069 :: 7079 :: 7103 :: 7109 :: 7121 :: 7127 :: 7129 :: 7151 :: 7159 :: 7177 :: 7187 :: 7193 :: 7207 :: 7211 :: 7213 :: 7219 :: 7229 :: 7237 :: 7243 :: 7247 :: 7253 :: 7283 :: 7297 :: 7307 :: 7309 :: 7321 :: 7331 :: 7333 :: 7349 :: 7351 :: 7369 :: 7393 :: 7411 :: 7417 :: 7433 :: 7451 :: 7457 :: 7459 :: 7477 :: 7481 :: 7487 :: 7489 :: 7499 :: 7507 :: 7517 :: 7523 :: 7529 :: 7537 :: 7541 :: 7547 :: 7549 :: 7559 :: 7561 :: 7573 :: primes16
private def primes14 : List ℕ := 6491 :: 6521 :: 6529 :: 6547 :: 6551 :: 6553 :: 6563 :: 6569 :: 6571 :: 6577 :: 6581 :: 6599 :: 6607 :: 6619 :: 6637 :: 6653 :: 6659 :: 6661 :: 6673 :: 6679 :: 6689 :: 6691 :: 6701 :: 6703 :: 6709 :: 6719 :: 6733 :: 6737 :: 6761 :: 6763 :: 6779 :: 6781 :: 6791 :: 6793 :: 6803 :: 6823 :: 6827 :: 6829 :: 6833 :: 6841 :: 6857 :: 6863 :: 6869 :: 6871 :: 6883 :: 6899 :: 6907 :: 6911 :: 6917 :: 6947 :: 6949 :: 6959 :: 6961 :: 6967 :: 6971 :: 6977 :: 6983 :: 6991 :: 6997 :: 7001 :: primes15
private def primes13 : List ℕ := 5981 :: 5987 :: 6007 :: 6011 :: 6029 :: 6037 :: 6043 :: 6047 :: 6053 :: 6067 :: 6073 :: 6079 :: 6089 :: 6091 :: 6101 :: 6113 :: 6121 :: 6131 :: 6133 :: 6143 :: 6151 :: 6163 :: 6173 :: 6197 :: 6199 :: 6203 :: 6211 :: 6217 :: 6221 :: 6229 :: 6247 :: 6257 :: 6263 :: 6269 :: 6271 :: 6277 :: 6287 :: 6299 :: 6301 :: 6311 :: 6317 :: 6323 :: 6329 :: 6337 :: 6343 :: 6353 :: 6359 :: 6361 :: 6367 :: 6373 :: 6379 :: 6389 :: 6397 :: 6421 :: 6427 :: 6449 :: 6451 :: 6469 :: 6473 :: 6481 :: primes14
private def primes12 : List ℕ := 5471 :: 5477 :: 5479 :: 5483 :: 5501 :: 5503 :: 5507 :: 5519 :: 5521 :: 5527 :: 5531 :: 5557 :: 5563 :: 5569 :: 5573 :: 5581 :: 5591 :: 5623 :: 5639 :: 5641 :: 5647 :: 5651 :: 5653 :: 5657 :: 5659 :: 5669 :: 5683 :: 5689 :: 5693 :: 5701 :: 5711 :: 5717 :: 5737 :: 5741 :: 5743 :: 5749 :: 5779 :: 5783 :: 5791 :: 5801 :: 5807 :: 5813 :: 5821 :: 5827 :: 5839 :: 5843 :: 5849 :: 5851 :: 5857 :: 5861 :: 5867 :: 5869 :: 5879 :: 5881 :: 5897 :: 5903 :: 5923 :: 5927 :: 5939 :: 5953 :: primes13
private def primes11 : List ℕ := 4951 :: 4957 :: 4967 :: 4969 :: 4973 :: 4987 :: 4993 :: 4999 :: 5003 :: 5009 :: 5011 :: 5021 :: 5023 :: 5039 :: 5051 :: 5059 :: 5077 :: 5081 :: 5087 :: 5099 :: 5101 :: 5107 :: 5113 :: 5119 :: 5147 :: 5153 :: 5167 :: 5171 :: 5179 :: 5189 :: 5197 :: 5209 :: 5227 :: 5231 :: 5233 :: 5237 :: 5261 :: 5273 :: 5279 :: 5281 :: 5297 :: 5303 :: 5309 :: 5323 :: 5333 :: 5347 :: 5351 :: 5381 :: 5387 :: 5393 :: 5399 :: 5407 :: 5413 :: 5417 :: 5419 :: 5431 :: 5437 :: 5441 :: 5443 :: 5449 :: primes12
private def primes10 : List ℕ := 4423 :: 4441 :: 4447 :: 4451 :: 4457 :: 4463 :: 4481 :: 4483 :: 4493 :: 4507 :: 4513 :: 4517 :: 4519 :: 4523 :: 4547 :: 4549 :: 4561 :: 4567 :: 4583 :: 4591 :: 4597 :: 4603 :: 4621 :: 4637 :: 4639 :: 4643 :: 4649 :: 4651 :: 4657 :: 4663 :: 4673 :: 4679 :: 4691 :: 4703 :: 4721 :: 4723 :: 4729 :: 4733 :: 4751 :: 4759 :: 4783 :: 4787 :: 4789 :: 4793 :: 4799 :: 4801 :: 4813 :: 4817 :: 4831 :: 4861 :: 4871 :: 4877 :: 4889 :: 4903 :: 4909 :: 4919 :: 4931 :: 4933 :: 4937 :: 4943 :: primes11
private def primes9 : List ℕ := 3917 :: 3919 :: 3923 :: 3929 :: 3931 :: 3943 :: 3947 :: 3967 :: 3989 :: 4001 :: 4003 :: 4007 :: 4013 :: 4019 :: 4021 :: 4027 :: 4049 :: 4051 :: 4057 :: 4073 :: 4079 :: 4091 :: 4093 :: 4099 :: 4111 :: 4127 :: 4129 :: 4133 :: 4139 :: 4153 :: 4157 :: 4159 :: 4177 :: 4201 :: 4211 :: 4217 :: 4219 :: 4229 :: 4231 :: 4241 :: 4243 :: 4253 :: 4259 :: 4261 :: 4271 :: 4273 :: 4283 :: 4289 :: 4297 :: 4327 :: 4337 :: 4339 :: 4349 :: 4357 :: 4363 :: 4373 :: 4391 :: 4397 :: 4409 :: 4421 :: primes10
private def primes8 : List ℕ := 3449 :: 3457 :: 3461 :: 3463 :: 3467 :: 3469 :: 3491 :: 3499 :: 3511 :: 3517 :: 3527 :: 3529 :: 3533 :: 3539 :: 3541 :: 3547 :: 3557 :: 3559 :: 3571 :: 3581 :: 3583 :: 3593 :: 3607 :: 3613 :: 3617 :: 3623 :: 3631 :: 3637 :: 3643 :: 3659 :: 3671 :: 3673 :: 3677 :: 3691 :: 3697 :: 3701 :: 3709 :: 3719 :: 3727 :: 3733 :: 3739 :: 3761 :: 3767 :: 3769 :: 3779 :: 3793 :: 3797 :: 3803 :: 3821 :: 3823 :: 3833 :: 3847 :: 3851 :: 3853 :: 3863 :: 3877 :: 3881 :: 3889 :: 3907 :: 3911 :: primes9
private def primes7 : List ℕ := 2917 :: 2927 :: 2939 :: 2953 :: 2957 :: 2963 :: 2969 :: 2971 :: 2999 :: 3001 :: 3011 :: 3019 :: 3023 :: 3037 :: 3041 :: 3049 :: 3061 :: 3067 :: 3079 :: 3083 :: 3089 :: 3109 :: 3119 :: 3121 :: 3137 :: 3163 :: 3167 :: 3169 :: 3181 :: 3187 :: 3191 :: 3203 :: 3209 :: 3217 :: 3221 :: 3229 :: 3251 :: 3253 :: 3257 :: 3259 :: 3271 :: 3299 :: 3301 :: 3307 :: 3313 :: 3319 :: 3323 :: 3329 :: 3331 :: 3343 :: 3347 :: 3359 :: 3361 :: 3371 :: 3373 :: 3389 :: 3391 :: 3407 :: 3413 :: 3433 :: primes8
private def primes6 : List ℕ := 2441 :: 2447 :: 2459 :: 2467 :: 2473 :: 2477 :: 2503 :: 2521 :: 2531 :: 2539 :: 2543 :: 2549 :: 2551 :: 2557 :: 2579 :: 2591 :: 2593 :: 2609 :: 2617 :: 2621 :: 2633 :: 2647 :: 2657 :: 2659 :: 2663 :: 2671 :: 2677 :: 2683 :: 2687 :: 2689 :: 2693 :: 2699 :: 2707 :: 2711 :: 2713 :: 2719 :: 2729 :: 2731 :: 2741 :: 2749 :: 2753 :: 2767 :: 2777 :: 2789 :: 2791 :: 2797 :: 2801 :: 2803 :: 2819 :: 2833 :: 2837 :: 2843 :: 2851 :: 2857 :: 2861 :: 2879 :: 2887 :: 2897 :: 2903 :: 2909 :: primes7
private def primes5 : List ℕ := 1997 :: 1999 :: 2003 :: 2011 :: 2017 :: 2027 :: 2029 :: 2039 :: 2053 :: 2063 :: 2069 :: 2081 :: 2083 :: 2087 :: 2089 :: 2099 :: 2111 :: 2113 :: 2129 :: 2131 :: 2137 :: 2141 :: 2143 :: 2153 :: 2161 :: 2179 :: 2203 :: 2207 :: 2213 :: 2221 :: 2237 :: 2239 :: 2243 :: 2251 :: 2267 :: 2269 :: 2273 :: 2281 :: 2287 :: 2293 :: 2297 :: 2309 :: 2311 :: 2333 :: 2339 :: 2341 :: 2347 :: 2351 :: 2357 :: 2371 :: 2377 :: 2381 :: 2383 :: 2389 :: 2393 :: 2399 :: 2411 :: 2417 :: 2423 :: 2437 :: primes6
private def primes4 : List ℕ := 1531 :: 1543 :: 1549 :: 1553 :: 1559 :: 1567 :: 1571 :: 1579 :: 1583 :: 1597 :: 1601 :: 1607 :: 1609 :: 1613 :: 1619 :: 1621 :: 1627 :: 1637 :: 1657 :: 1663 :: 1667 :: 1669 :: 1693 :: 1697 :: 1699 :: 1709 :: 1721 :: 1723 :: 1733 :: 1741 :: 1747 :: 1753 :: 1759 :: 1777 :: 1783 :: 1787 :: 1789 :: 1801 :: 1811 :: 1823 :: 1831 :: 1847 :: 1861 :: 1867 :: 1871 :: 1873 :: 1877 :: 1879 :: 1889 :: 1901 :: 1907 :: 1913 :: 1931 :: 1933 :: 1949 :: 1951 :: 1973 :: 1979 :: 1987 :: 1993 :: primes5
private def primes3 : List ℕ := 1091 :: 1093 :: 1097 :: 1103 :: 1109 :: 1117 :: 1123 :: 1129 :: 1151 :: 1153 :: 1163 :: 1171 :: 1181 :: 1187 :: 1193 :: 1201 :: 1213 :: 1217 :: 1223 :: 1229 :: 1231 :: 1237 :: 1249 :: 1259 :: 1277 :: 1279 :: 1283 :: 1289 :: 1291 :: 1297 :: 1301 :: 1303 :: 1307 :: 1319 :: 1321 :: 1327 :: 1361 :: 1367 :: 1373 :: 1381 :: 1399 :: 1409 :: 1423 :: 1427 :: 1429 :: 1433 :: 1439 :: 1447 :: 1451 :: 1453 :: 1459 :: 1471 :: 1481 :: 1483 :: 1487 :: 1489 :: 1493 :: 1499 :: 1511 :: 1523 :: primes4
private def primes2 : List ℕ := 673 :: 677 :: 683 :: 691 :: 701 :: 709 :: 719 :: 727 :: 733 :: 739 :: 743 :: 751 :: 757 :: 761 :: 769 :: 773 :: 787 :: 797 :: 809 :: 811 :: 821 :: 823 :: 827 :: 829 :: 839 :: 853 :: 857 :: 859 :: 863 :: 877 :: 881 :: 883 :: 887 :: 907 :: 911 :: 919 :: 929 :: 937 :: 941 :: 947 :: 953 :: 967 :: 971 :: 977 :: 983 :: 991 :: 997 :: 1009 :: 1013 :: 1019 :: 1021 :: 1031 :: 1033 :: 1039 :: 1049 :: 1051 :: 1061 :: 1063 :: 1069 :: 1087 :: primes3
private def primes1 : List ℕ := 293 :: 307 :: 311 :: 313 :: 317 :: 331 :: 337 :: 347 :: 349 :: 353 :: 359 :: 367 :: 373 :: 379 :: 383 :: 389 :: 397 :: 401 :: 409 :: 419 :: 421 :: 431 :: 433 :: 439 :: 443 :: 449 :: 457 :: 461 :: 463 :: 467 :: 479 :: 487 :: 491 :: 499 :: 503 :: 509 :: 521 :: 523 :: 541 :: 547 :: 557 :: 563 :: 569 :: 571 :: 577 :: 587 :: 593 :: 599 :: 601 :: 607 :: 613 :: 617 :: 619 :: 631 :: 641 :: 643 :: 647 :: 653 :: 659 :: 661 :: primes2
private def primes0 : List ℕ := 3 :: 5 :: 7 :: 11 :: 13 :: 17 :: 19 :: 23 :: 29 :: 31 :: 37 :: 41 :: 43 :: 47 :: 53 :: 59 :: 61 :: 67 :: 71 :: 73 :: 79 :: 83 :: 89 :: 97 :: 101 :: 103 :: 107 :: 109 :: 113 :: 127 :: 131 :: 137 :: 139 :: 149 :: 151 :: 157 :: 163 :: 167 :: 173 :: 179 :: 181 :: 191 :: 193 :: 197 :: 199 :: 211 :: 223 :: 227 :: 229 :: 233 :: 239 :: 241 :: 251 :: 257 :: 263 :: 269 :: 271 :: 277 :: 281 :: 283 :: primes1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem fullList : Covered primes0 3 := full_sound _ _ (by decide +kernel)

private def suffix (l : ℕ) : List ℕ → List ℕ
  | [] => []
  | p :: ps => if p < l then suffix l ps else p :: ps

private theorem cover_suffix (l k : ℕ) (ps : List ℕ) (h : Covered ps k) (le : k ≤ l) :
    Covered (suffix l ps) l := by
  induction ps generalizing k with
  | nil => simp only [suffix,Covered] at *; omega
  | cons p ps ih =>
    rw [Covered] at h
    rw [suffix]
    split
    · exact ih (p+1) h.2 (by omega)
    · rw [Covered]
      exact ⟨fun r hr hl hs => h.1 r hr (le.trans hl) hs,h.2⟩

private def walk (f : ℕ → List ℕ → Bool) (cap e : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => if p^e ≤ cap then f p ps && walk f cap e ps else true

private theorem walk_sound {l p cap e : ℕ} (ps : List ℕ) (f : ℕ → List ℕ → Bool)
    (hc : Covered ps l) (h : walk f cap e ps = true) (hp : p.Prime)
    (hl : l ≤ p) (bound : p^e ≤ cap) (high : cap < 19000^e) :
    ∃ rest, Covered rest (p+1) ∧ f p rest = true := by
  have small : p < 19000 := by
    by_contra! huge
    exact (not_lt_of_ge ((Nat.pow_le_pow_left huge e).trans bound)) high
  induction ps generalizing l with
  | nil => rw [Covered] at hc; omega
  | cons r rs ih =>
    rw [Covered] at hc
    have le := hc.1 p hp hl small
    rw [walk, if_pos ((Nat.pow_le_pow_left le e).trans bound), Bool.and_eq_true] at h
    rcases le.eq_or_lt with rfl | lt
    · exact ⟨rs, hc.2, h.1⟩
    · exact ih hc.2 h.2 (by omega)

/-- The hot branch consists of a single last prime. -/
private def lastPrime (b cap : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => if p ≤ cap then reject (b*p) && lastPrime b cap ps else true

private theorem lastPrime_walk (b cap : ℕ) (ps : List ℕ) :
    lastPrime b cap ps = walk (fun p _ => reject (b*p)) cap 1 ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [lastPrime,walk,pow_one,ih]

private def B : ℕ := 213536830506

private def branch (next : ℕ → ℕ → ℕ → List ℕ → Bool) (b t : ℕ) (ps : List ℕ) (d : ℕ) : Bool :=
  let e := d-1
  let u := t/d
  let h := e+needed u
  let cap := B/b
  decide (cap < 19000^h) &&
    (if u=1 then
      if e=1 then lastPrime b cap ps else walk (fun p _ => reject (b*p^e)) cap h ps
    else walk (fun p tail => next (b*p^e) u (p+1) tail) cap h ps)

private def tree (hint : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, b, t, _, _ => t == 1 && reject b
  | k+1, b, t, l, ps => hint b t l ||
    if t=1 then reject b else (divisorChoices t).all (branch (tree hint k) b t ps)

private def Row (b t l : ℕ) : Prop :=
  ∀ n, DivisorChain l t n → b*n ≤ B → reject (b*n) = true

private def Correct (hint : ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ b t l, hint b t l = true → Row b t l

private theorem tree_sound {hint : ℕ → ℕ → ℕ → Bool} (good : Correct hint)
    (k b t l : ℕ) (ps : List ℕ) (positive : 0 < b) (hc : Covered ps l)
    (checked : tree hint k b t l ps = true) : Row b t l := by
  intro n chain bound
  induction k generalizing b t l ps n with
  | zero =>
    simp only [tree,Bool.and_eq_true,beq_iff_eq] at checked
    simpa only [one_tail chain checked.1,mul_one] using checked.2
  | succ k ih =>
    rw [tree,Bool.or_eq_true] at checked
    rcases checked with done | chk
    · exact good b t l done n chain bound
    cases chain with
    | one => simpa using chk
    | @step l p e u v hp hl he tail =>
      have hu := count_pos tail
      have ne : (e+1)*u ≠ 1 := by
        have := Nat.mul_le_mul_left (e+1) hu
        omega
      rw [if_neg ne,List.all_eq_true] at chk
      have br := chk (e+1) (mem_divisorChoices (e+1) u (by omega) hu)
      have estimate : p^(needed u) ≤ v := (Nat.pow_le_pow_left (by omega : p ≤ p+1) _).trans
        (tail.rough_power (by omega) (needed_bound u))
      have le : p^(e+needed u) ≤ B/b := by
        apply (Nat.le_div_iff_mul_le positive).mpr
        rw [pow_add,Nat.mul_comm _ b]
        exact (Nat.mul_le_mul_left b (Nat.mul_le_mul_left _ estimate)).trans bound
      have eu : ((e+1)*u)/(e+1) = u := Nat.mul_div_cancel_left _ (by omega)
      simp only [branch,eu,Nat.add_sub_cancel,Bool.and_eq_true,decide_eq_true_eq] at br
      rcases br with ⟨hi,ch⟩
      by_cases last : u=1
      · have hv := one_tail tail last
        have hs : needed u = 0 := by rw [last]; rfl
        subst v
        rw [if_pos last] at ch
        simp only [hs,Nat.add_zero] at le hi ch
        rw [Nat.mul_one]
        by_cases e1 : e=1
        · subst e
          rw [if_pos rfl,lastPrime_walk] at ch
          obtain ⟨_,_,h⟩ := walk_sound ps _ hc ch hp hl le hi
          simpa only [pow_one] using h
        · rw [if_neg e1] at ch
          obtain ⟨_,_,h⟩ := walk_sound ps _ hc ch hp hl le hi
          exact h
      · rw [if_neg last] at ch
        obtain ⟨rs,covered,h⟩ := walk_sound ps _ hc ch hp hl le hi
        rw [← Nat.mul_assoc] at bound ⊢
        exact ih _ _ _ rs (Nat.mul_pos positive (pow_pos hp.pos e)) covered h v tail bound

private def skip (_ _ _ : ℕ) := false

private theorem zeroHint : Correct skip := by simp [Correct,skip]

private def add (b t l : ℕ) (tail : ℕ → ℕ → ℕ → Bool) (x y z : ℕ) :=
  (x == b && y == t && z == l) || tail x y z

private theorem useRow {b t l : ℕ} {tail : ℕ → ℕ → ℕ → Bool}
    (checked : Row b t l) (other : Correct tail) : Correct (add b t l tail) := by
  intro x y z ok
  simp only [add,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  rcases ok with ⟨⟨rfl,rfl⟩,rfl⟩ | h
  · exact checked
  · exact other _ _ _ h

private theorem check (b t l : ℕ) {hint : ℕ → ℕ → ℕ → Bool}
    (good : Correct hint) (hb : 0 < b) (hl : 3 ≤ l)
    (cert : tree hint 10 b t l (suffix l primes0) = true) : Row b t l :=
  tree_sound good _ _ _ _ _ hb (cover_suffix _ _ _ fullList hl) cert

open OMA.S_oeis_a340230

private theorem finalTerm {q : ℕ} (lo : 5 < q) (hi : q ≤ 213536830506)
    (ho : q%2 = 1) (hd : 3 ∣ q) (ht : q.divisors.card = 384)
    (h2 : (q-2).divisors.card = 96) (h4 : (q-4).divisors.card = 24)
    (ch : Row 1 384 3) : ReducedCheck.paired (q-6) 6 = true := by
  have chain := divisorChain_of_pos q 3 (by omega) (by
    intro p hp hpn
    have := hp.two_le
    have := Nat.mod_eq_zero_of_dvd hpn
    by_contra! bad
    have : p = 2 := by omega
    subst p
    omega)
  rw [ht] at chain
  have h := ch q chain (by simpa [B] using hi)
  rw [one_mul] at h
  exact slow h lo hi ho hd h2 h4

private theorem result (ch : Row 1 384 3) : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro m hm kind good
  by_contra! small
  rcases kind with ⟨odd,k,div⟩ | ⟨even,k,div⟩
  · have h : ∀ i<7,(m+i).divisors.card=2^i*6 := by simpa only [Good,k] using good
    have v := finalTerm (q:=m+6) (by omega) (by omega) (by omega) div
      (by simpa using h 6 (by decide)) (by simpa using h 4 (by decide))
      (by simpa using h 2 (by decide)) ch
    simp [ReducedCheck.paired_left_false hm h] at v
  · have h : ∀ i<7,(m+i).divisors.card=2^i*12 := by simpa only [Good,k] using good
    have v := finalTerm (q:=m+5) (by omega) (by omega) (by omega) div
      (by simpa using h 5 (by decide)) (by simpa using h 3 (by decide))
      (by simpa using h 1 (by decide)) ch
    have eq : m+5-6+1=m := by omega
    have h' : ∀ i<7,(m+5-6+1+i).divisors.card=2^i*(2*6) := by simpa only [eq] using h
    rw [ReducedCheck.paired_right_false h'] at v
    exact Bool.noConfusion v

/- The prefixes are listed bottom up. Each row excludes all continuations
of a prefix using only the rows explicitly listed in its proof. The last
row starts at the empty prefix and requires 384 divisors. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v0 : Row 4339335 4 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v1 : Row 15015 12 14 :=
  check _ _ _ (useRow v0 zeroHint) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v2 : Row 19635 12 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v3 : Row 21945 12 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v4 : Row 3318315 4 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v5 : Row 3708705 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v6 : Row 195195 8 14 :=
  check _ _ _ (useRow v5 (useRow v4 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v7 : Row 333795 8 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v8 : Row 416955 8 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v9 : Row 1155 24 12 :=
  check _ _ _ (useRow v8 (useRow v7 (useRow v6 (useRow v3 (useRow v2 (useRow v1 zeroHint)))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v10 : Row 23205 12 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v11 : Row 25935 12 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v12 : Row 394485 8 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v13 : Row 492765 8 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v14 : Row 1365 24 14 :=
  check _ _ _ (useRow v13 (useRow v12 (useRow v11 (useRow v10 zeroHint)))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v15 : Row 1785 24 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v16 : Row 1995 24 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v17 : Row 2807805 4 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v18 : Row 3138135 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v19 : Row 3798795 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v20 : Row 165165 8 14 :=
  check _ _ _ (useRow v19 (useRow v18 (useRow v17 zeroHint))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v21 : Row 215985 8 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v22 : Row 241395 8 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v23 : Row 292215 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v24 : Row 368445 8 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v25 : Row 12705 16 12 :=
  check _ _ _ (useRow v24 (useRow v23 (useRow v22 (useRow v21 (useRow v20 zeroHint))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v26 : Row 301665 8 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v27 : Row 337155 8 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v28 : Row 408135 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v29 : Row 17745 16 14 :=
  check _ _ _ (useRow v28 (useRow v27 (useRow v26 zeroHint))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v30 : Row 30345 16 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v31 : Row 105 48 8 :=
  check _ _ _ (useRow v30 (useRow v29 (useRow v25 (useRow v16 (useRow v15 (useRow v14 (useRow v9 zeroHint))))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v32 : Row 36465 12 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v33 : Row 619905 8 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v34 : Row 2145 24 14 :=
  check _ _ _ (useRow v33 (useRow v32 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v35 : Row 2805 24 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v36 : Row 27885 16 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v37 : Row 47685 16 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v38 : Row 165 48 12 :=
  check _ _ _ (useRow v37 (useRow v36 (useRow v35 (useRow v34 zeroHint)))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v39 : Row 195 48 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v40 : Row 1786785 4 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v41 : Row 1996995 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v42 : Row 2417415 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v43 : Row 3048045 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v44 : Row 3258255 4 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v45 : Row 105105 8 14 :=
  check _ _ _ (useRow v44 (useRow v43 (useRow v42 (useRow v41 (useRow v40 zeroHint))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v46 : Row 2611455 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v47 : Row 3161235 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v48 : Row 3985905 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v49 : Row 137445 8 18 :=
  check _ _ _ (useRow v48 (useRow v47 (useRow v46 zeroHint))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v50 : Row 3533145 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v51 : Row 153615 8 20 :=
  check _ _ _ (useRow v50 zeroHint) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v52 : Row 185955 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v53 : Row 234465 8 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v54 : Row 250635 8 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v55 : Row 8085 16 12 :=
  check _ _ _ (useRow v54 (useRow v53 (useRow v52 (useRow v51 (useRow v49 (useRow v45 zeroHint)))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v56 : Row 3086265 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v57 : Row 3736005 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v58 : Row 162435 8 18 :=
  check _ _ _ (useRow v57 (useRow v56 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v59 : Row 181545 8 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v60 : Row 219765 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v61 : Row 277095 8 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v62 : Row 296205 8 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v63 : Row 9555 16 14 :=
  check _ _ _ (useRow v62 (useRow v61 (useRow v60 (useRow v59 (useRow v58 zeroHint))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v64 : Row 237405 8 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v65 : Row 287385 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v66 : Row 362355 8 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v67 : Row 12495 16 18 :=
  check _ _ _ (useRow v66 (useRow v65 (useRow v64 zeroHint))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v68 : Row 13965 16 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v69 : Row 16905 16 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v70 : Row 978285 8 12 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v71 : Row 735 32 8 :=
  check _ _ _ (useRow v70 (useRow v69 (useRow v68 (useRow v67 (useRow v63 (useRow v55 zeroHint)))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v72 : Row 401115 8 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v73 : Row 448305 8 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v74 : Row 23595 16 14 :=
  check _ _ _ (useRow v73 (useRow v72 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v75 : Row 30855 16 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v76 : Row 1815 32 12 :=
  check _ _ _ (useRow v75 (useRow v74 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v77 : Row 2535 32 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v78 : Row 56595 12 12 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v79 : Row 66885 12 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v80 : Row 622545 8 12 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v81 : Row 869505 8 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v82 : Row 5145 24 8 :=
  check _ _ _ (useRow v81 (useRow v80 (useRow v79 (useRow v78 zeroHint)))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v83 : Row 15 96 6 :=
  check _ _ _ (useRow v82 (useRow v77 (useRow v76 (useRow v71 (useRow v39 (useRow v38 (useRow v31 zeroHint))))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v84 : Row 3003 24 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v85 : Row 3927 24 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v86 : Row 39039 16 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v87 : Row 231 48 12 :=
  check _ _ _ (useRow v86 (useRow v85 (useRow v84 zeroHint))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v88 : Row 273 48 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v89 : Row 33033 16 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v90 : Row 43197 16 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v91 : Row 2541 32 12 :=
  check _ _ _ (useRow v90 (useRow v89 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v92 : Row 3549 32 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v93 : Row 21 96 8 :=
  check _ _ _ (useRow v92 (useRow v91 (useRow v88 (useRow v87 zeroHint)))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v94 : Row 33 96 12 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v95 : Row 1276275 4 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v96 : Row 1426425 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v97 : Row 1726725 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v98 : Row 2177175 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v99 : Row 2327325 4 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v100 : Row 2777775 4 38 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v101 : Row 3078075 4 42 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v102 : Row 3228225 4 44 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v103 : Row 75075 8 14 :=
  check _ _ _ (useRow v102 (useRow v101 (useRow v100 (useRow v99 (useRow v98 (useRow v97 (useRow v96 (useRow v95 zeroHint)))))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v104 : Row 1865325 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v105 : Row 2258025 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v106 : Row 2847075 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v107 : Row 3043425 4 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v108 : Row 3632475 4 38 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v109 : Row 98175 8 18 :=
  check _ _ _ (useRow v108 (useRow v107 (useRow v106 (useRow v105 (useRow v104 zeroHint))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v110 : Row 2523675 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v111 : Row 3182025 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v112 : Row 3401475 4 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v113 : Row 109725 8 20 :=
  check _ _ _ (useRow v112 (useRow v111 (useRow v110 zeroHint))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v114 : Row 3851925 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v115 : Row 132825 8 24 :=
  check _ _ _ (useRow v114 zeroHint) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v116 : Row 167475 8 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v117 : Row 179025 8 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v118 : Row 213675 8 38 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v119 : Row 5775 16 12 :=
  check _ _ _ (useRow v118 (useRow v117 (useRow v116 (useRow v115 (useRow v113 (useRow v109 (useRow v103 zeroHint))))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v120 : Row 2204475 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v121 : Row 2668575 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v122 : Row 3364725 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v123 : Row 3596775 4 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v124 : Row 116025 8 18 :=
  check _ _ _ (useRow v123 (useRow v122 (useRow v121 (useRow v120 zeroHint)))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v125 : Row 2982525 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v126 : Row 3760575 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v127 : Row 129675 8 20 :=
  check _ _ _ (useRow v126 (useRow v125 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v128 : Row 156975 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v129 : Row 197925 8 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v130 : Row 211575 8 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v131 : Row 252525 8 38 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v132 : Row 6825 16 14 :=
  check _ _ _ (useRow v131 (useRow v130 (useRow v129 (useRow v128 (useRow v127 (useRow v124 zeroHint)))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v133 : Row 3900225 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v134 : Row 169575 8 20 :=
  check _ _ _ (useRow v133 zeroHint) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v135 : Row 205275 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v136 : Row 258825 8 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v137 : Row 276675 8 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v138 : Row 8925 16 18 :=
  check _ _ _ (useRow v137 (useRow v136 (useRow v135 (useRow v134 zeroHint)))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v139 : Row 229425 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v140 : Row 289275 8 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v141 : Row 309225 8 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v142 : Row 9975 16 20 :=
  check _ _ _ (useRow v141 (useRow v140 (useRow v139 zeroHint))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v143 : Row 12075 16 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v144 : Row 15225 16 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v145 : Row 698775 8 12 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v146 : Row 525 32 8 :=
  check _ _ _ (useRow v145 (useRow v144 (useRow v143 (useRow v142 (useRow v138 (useRow v132 (useRow v119 zeroHint))))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v147 : Row 3464175 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v148 : Row 4193475 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v149 : Row 182325 8 18 :=
  check _ _ _ (useRow v148 (useRow v147 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v150 : Row 203775 8 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v151 : Row 246675 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v152 : Row 311025 8 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v153 : Row 10725 16 14 :=
  check _ _ _ (useRow v152 (useRow v151 (useRow v150 (useRow v149 zeroHint)))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v154 : Row 266475 8 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v155 : Row 322575 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v156 : Row 14025 16 18 :=
  check _ _ _ (useRow v155 (useRow v154 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v157 : Row 15675 16 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v158 : Row 18975 16 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v159 : Row 825 32 12 :=
  check _ _ _ (useRow v158 (useRow v157 (useRow v156 (useRow v153 zeroHint)))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v160 : Row 314925 8 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v161 : Row 381225 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v162 : Row 16575 16 18 :=
  check _ _ _ (useRow v161 (useRow v160 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v163 : Row 18525 16 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v164 : Row 22425 16 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v165 : Row 975 32 14 :=
  check _ _ _ (useRow v164 (useRow v163 (useRow v162 zeroHint))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v166 : Row 1275 32 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v167 : Row 3678675 4 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v168 : Row 4810575 4 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v169 : Row 282975 8 12 :=
  check _ _ _ (useRow v168 (useRow v167 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v170 : Row 334425 8 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v171 : Row 437325 8 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v172 : Row 488775 8 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v173 : Row 25725 16 8 :=
  check _ _ _ (useRow v172 (useRow v171 (useRow v170 (useRow v169 zeroHint)))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v174 : Row 99825 16 12 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v175 : Row 75 64 6 :=
  check _ _ _ (useRow v174 (useRow v173 (useRow v166 (useRow v165 (useRow v159 (useRow v146 zeroHint)))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v176 : Row 357357 8 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v177 : Row 399399 8 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v178 : Row 21021 16 14 :=
  check _ _ _ (useRow v177 (useRow v176 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v179 : Row 27489 16 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v180 : Row 30723 16 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v181 : Row 1617 32 12 :=
  check _ _ _ (useRow v180 (useRow v179 (useRow v178 zeroHint))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v182 : Row 1911 32 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v183 : Row 147 64 8 :=
  check _ _ _ (useRow v182 (useRow v181 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v184 : Row 363 64 12 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v185 : Row 28875 12 12 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v186 : Row 34125 12 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v187 : Row 44625 12 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v188 : Row 4129125 4 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v189 : Row 317625 8 12 :=
  check _ _ _ (useRow v188 zeroHint) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v190 : Row 443625 8 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v191 : Row 758625 8 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v192 : Row 2625 24 8 :=
  check _ _ _ (useRow v191 (useRow v190 (useRow v189 (useRow v187 (useRow v186 (useRow v185 zeroHint)))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v193 : Row 53625 12 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v194 : Row 697125 8 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v195 : Row 4125 24 12 :=
  check _ _ _ (useRow v194 (useRow v193 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v196 : Row 4875 24 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v197 : Row 2627625 4 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v198 : Row 3436125 4 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v199 : Row 3840375 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v200 : Row 202125 8 12 :=
  check _ _ _ (useRow v199 (useRow v198 (useRow v197 zeroHint))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v201 : Row 4060875 4 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v202 : Row 4538625 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v203 : Row 238875 8 14 :=
  check _ _ _ (useRow v202 (useRow v201 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v204 : Row 312375 8 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v205 : Row 349125 8 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v206 : Row 422625 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v207 : Row 18375 16 8 :=
  check _ _ _ (useRow v206 (useRow v205 (useRow v204 (useRow v203 (useRow v200 zeroHint))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v208 : Row 45375 16 12 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v209 : Row 63375 16 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v210 : Row 128625 12 8 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v211 : Row 375 48 6 :=
  check _ _ _ (useRow v210 (useRow v209 (useRow v208 (useRow v207 (useRow v196 (useRow v195 (useRow v192 zeroHint))))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v212 : Row 1029 48 8 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v213 : Row 65625 16 8 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v214 : Row 103125 16 12 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v215 : Row 9375 32 6 :=
  check _ _ _ (useRow v214 (useRow v213 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v216 : Row 3 192 4 :=
  check _ _ _ (useRow v215 (useRow v212 (useRow v211 (useRow v184 (useRow v183 (useRow v175 (useRow v94 (useRow v93 (useRow v83 zeroHint))))))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v217 : Row 385 48 12 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v218 : Row 4235 32 12 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v219 : Row 35 96 8 :=
  check _ _ _ (useRow v218 (useRow v217 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v220 : Row 35035 16 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v221 : Row 45815 16 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v222 : Row 2695 32 12 :=
  check _ _ _ (useRow v221 (useRow v220 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v223 : Row 3185 32 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v224 : Row 245 64 8 :=
  check _ _ _ (useRow v223 (useRow v222 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v225 : Row 1715 48 8 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v226 : Row 5 192 6 :=
  check _ _ _ (useRow v225 (useRow v224 (useRow v219 zeroHint))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v227 : Row 7 192 8 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v228 : Row 14549535 2 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v229 : Row 17612595 2 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v230 : Row 22207185 2 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v231 : Row 23738715 2 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v232 : Row 28333305 2 38 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v233 : Row 31396365 2 42 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v234 : Row 32927895 2 44 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v235 : Row 765765 4 18 :=
  check _ _ _ (useRow v234 (useRow v233 (useRow v232 (useRow v231 (useRow v230 (useRow v229 (useRow v228 zeroHint))))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v236 : Row 19684665 2 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v237 : Row 24819795 2 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v238 : Row 26531505 2 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v239 : Row 31666635 2 38 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v240 : Row 855855 4 20 :=
  check _ _ _ (useRow v239 (useRow v238 (useRow v237 (useRow v236 zeroHint)))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v241 : Row 1036035 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v242 : Row 1306305 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v243 : Row 1396395 4 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v244 : Row 1666665 4 38 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v245 : Row 1846845 4 42 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v246 : Row 1936935 4 44 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v247 : Row 2117115 4 48 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v248 : Row 2387385 4 54 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v249 : Row 2657655 4 60 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v250 : Row 2747745 4 62 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v251 : Row 45045 8 14 :=
  check _ _ _ (useRow v250 (useRow v249 (useRow v248 (useRow v247 (useRow v246 (useRow v245 (useRow v244 (useRow v243 (useRow v242 (useRow v241 (useRow v240 (useRow v235 zeroHint)))))))))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v252 : Row 1119195 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v253 : Row 1354815 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v254 : Row 1708245 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v255 : Row 1826055 4 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v256 : Row 2179485 4 38 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v257 : Row 2415105 4 42 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v258 : Row 2532915 4 44 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v259 : Row 2768535 4 48 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v260 : Row 3121965 4 54 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v261 : Row 58905 8 18 :=
  check _ _ _ (useRow v260 (useRow v259 (useRow v258 (useRow v257 (useRow v256 (useRow v255 (useRow v254 (useRow v253 (useRow v252 zeroHint))))))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v262 : Row 1514205 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v263 : Row 1909215 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v264 : Row 2040885 4 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v265 : Row 2435895 4 38 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v266 : Row 2699235 4 42 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v267 : Row 2830905 4 44 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v268 : Row 3094245 4 48 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v269 : Row 65835 8 20 :=
  check _ _ _ (useRow v268 (useRow v267 (useRow v266 (useRow v265 (useRow v264 (useRow v263 (useRow v262 zeroHint))))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v270 : Row 2311155 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v271 : Row 2470545 4 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v272 : Row 2948715 4 38 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v273 : Row 3267495 4 42 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v274 : Row 79695 8 24 :=
  check _ _ _ (useRow v273 (useRow v272 (useRow v271 (useRow v270 zeroHint)))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v275 : Row 3115035 4 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v276 : Row 3717945 4 38 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v277 : Row 100485 8 30 :=
  check _ _ _ (useRow v276 (useRow v275 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v278 : Row 107415 8 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v279 : Row 128205 8 38 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v280 : Row 142065 8 42 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v281 : Row 148995 8 44 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v282 : Row 162855 8 48 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v283 : Row 3465 16 12 :=
  check _ _ _ (useRow v282 (useRow v281 (useRow v280 (useRow v279 (useRow v278 (useRow v277 (useRow v274 (useRow v269 (useRow v261 (useRow v251 zeroHint)))))))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v284 : Row 1322685 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v285 : Row 1601145 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v286 : Row 2018835 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v287 : Row 2158065 4 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v288 : Row 2575755 4 38 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v289 : Row 2854215 4 42 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v290 : Row 2993445 4 44 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v291 : Row 69615 8 18 :=
  check _ _ _ (useRow v290 (useRow v289 (useRow v288 (useRow v287 (useRow v286 (useRow v285 (useRow v284 zeroHint))))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v292 : Row 1789515 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v293 : Row 2256345 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v294 : Row 2411955 4 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v295 : Row 2878785 4 38 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v296 : Row 3190005 4 42 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v297 : Row 3345615 4 44 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v298 : Row 77805 8 20 :=
  check _ _ _ (useRow v297 (useRow v296 (useRow v295 (useRow v294 (useRow v293 (useRow v292 zeroHint)))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v299 : Row 2731365 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v300 : Row 2919735 4 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v301 : Row 3484845 4 38 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v302 : Row 94185 8 24 :=
  check _ _ _ (useRow v301 (useRow v300 (useRow v299 zeroHint))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v303 : Row 3681405 4 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v304 : Row 118755 8 30 :=
  check _ _ _ (useRow v303 zeroHint) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v305 : Row 126945 8 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v306 : Row 151515 8 38 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v307 : Row 167895 8 42 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v308 : Row 176085 8 44 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v309 : Row 4095 16 14 :=
  check _ _ _ (useRow v308 (useRow v307 (useRow v306 (useRow v305 (useRow v304 (useRow v302 (useRow v298 (useRow v291 zeroHint)))))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v310 : Row 2340135 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v311 : Row 2950605 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v312 : Row 3154095 4 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v313 : Row 3764565 4 38 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v314 : Row 101745 8 20 :=
  check _ _ _ (useRow v313 (useRow v312 (useRow v311 (useRow v310 zeroHint)))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v315 : Row 3571785 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v316 : Row 123165 8 24 :=
  check _ _ _ (useRow v315 zeroHint) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v317 : Row 155295 8 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v318 : Row 166005 8 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v319 : Row 198135 8 38 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v320 : Row 219555 8 42 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v321 : Row 5355 16 18 :=
  check _ _ _ (useRow v320 (useRow v319 (useRow v318 (useRow v317 (useRow v316 (useRow v314 zeroHint)))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v322 : Row 3991995 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v323 : Row 137655 8 24 :=
  check _ _ _ (useRow v322 zeroHint) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v324 : Row 173565 8 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v325 : Row 185535 8 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v326 : Row 221445 8 38 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v327 : Row 5985 16 20 :=
  check _ _ _ (useRow v326 (useRow v325 (useRow v324 (useRow v323 zeroHint)))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v328 : Row 210105 8 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v329 : Row 224595 8 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v330 : Row 268065 8 38 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v331 : Row 7245 16 24 :=
  check _ _ _ (useRow v330 (useRow v329 (useRow v328 zeroHint))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v332 : Row 9135 16 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v333 : Row 9765 16 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v334 : Row 419265 8 12 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v335 : Row 692055 8 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v336 : Row 315 32 8 :=
  check _ _ _ (useRow v335 (useRow v334 (useRow v333 (useRow v332 (useRow v331 (useRow v327 (useRow v321 (useRow v309 (useRow v283 zeroHint))))))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v337 : Row 2078505 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v338 : Row 2516085 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v339 : Row 3172455 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v340 : Row 3391245 4 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v341 : Row 109395 8 18 :=
  check _ _ _ (useRow v340 (useRow v339 (useRow v338 (useRow v337 zeroHint)))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v342 : Row 2812095 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v343 : Row 3545685 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v344 : Row 122265 8 20 :=
  check _ _ _ (useRow v343 (useRow v342 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v345 : Row 148005 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v346 : Row 186615 8 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v347 : Row 199485 8 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v348 : Row 238095 8 38 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v349 : Row 6435 16 14 :=
  check _ _ _ (useRow v348 (useRow v347 (useRow v346 (useRow v345 (useRow v344 (useRow v341 zeroHint)))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v350 : Row 3677355 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v351 : Row 159885 8 20 :=
  check _ _ _ (useRow v350 zeroHint) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v352 : Row 193545 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v353 : Row 244035 8 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v354 : Row 260865 8 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v355 : Row 8415 16 18 :=
  check _ _ _ (useRow v354 (useRow v353 (useRow v352 (useRow v351 zeroHint)))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v356 : Row 216315 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v357 : Row 272745 8 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v358 : Row 291555 8 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v359 : Row 9405 16 20 :=
  check _ _ _ (useRow v358 (useRow v357 (useRow v356 zeroHint))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v360 : Row 11385 16 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v361 : Row 14355 16 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v362 : Row 495 32 12 :=
  check _ _ _ (useRow v361 (useRow v360 (useRow v359 (useRow v355 (useRow v349 zeroHint))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v363 : Row 188955 8 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v364 : Row 228735 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v365 : Row 288405 8 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v366 : Row 308295 8 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v367 : Row 9945 16 18 :=
  check _ _ _ (useRow v366 (useRow v365 (useRow v364 (useRow v363 zeroHint)))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v368 : Row 255645 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v369 : Row 322335 8 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v370 : Row 11115 16 20 :=
  check _ _ _ (useRow v369 (useRow v368 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v371 : Row 13455 16 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v372 : Row 16965 16 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v373 : Row 585 32 14 :=
  check _ _ _ (useRow v372 (useRow v371 (useRow v370 (useRow v367 zeroHint)))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v374 : Row 14535 16 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v375 : Row 17595 16 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v376 : Row 765 32 18 :=
  check _ _ _ (useRow v375 (useRow v374 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v377 : Row 855 32 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v378 : Row 2207205 4 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v379 : Row 2886345 4 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v380 : Row 3225915 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v381 : Row 3905055 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v382 : Row 169785 8 12 :=
  check _ _ _ (useRow v381 (useRow v380 (useRow v379 (useRow v378 zeroHint)))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v383 : Row 3411135 4 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v384 : Row 3812445 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v385 : Row 200655 8 14 :=
  check _ _ _ (useRow v384 (useRow v383 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v386 : Row 262395 8 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v387 : Row 293265 8 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v388 : Row 355005 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v389 : Row 15435 16 8 :=
  check _ _ _ (useRow v388 (useRow v387 (useRow v386 (useRow v385 (useRow v382 zeroHint))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v390 : Row 59895 16 12 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v391 : Row 45 64 6 :=
  check _ _ _ (useRow v390 (useRow v389 (useRow v377 (useRow v376 (useRow v373 (useRow v362 (useRow v336 zeroHint))))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v392 : Row 2909907 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v393 : Row 3522519 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v394 : Row 153153 8 18 :=
  check _ _ _ (useRow v393 (useRow v392 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v395 : Row 3936933 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v396 : Row 171171 8 20 :=
  check _ _ _ (useRow v395 zeroHint) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v397 : Row 207207 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v398 : Row 261261 8 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v399 : Row 279279 8 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v400 : Row 9009 16 14 :=
  check _ _ _ (useRow v399 (useRow v398 (useRow v397 (useRow v396 (useRow v394 zeroHint))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v401 : Row 223839 8 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v402 : Row 270963 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v403 : Row 341649 8 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v404 : Row 11781 16 18 :=
  check _ _ _ (useRow v403 (useRow v402 (useRow v401 zeroHint))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v405 : Row 13167 16 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v406 : Row 15939 16 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v407 : Row 693 32 12 :=
  check _ _ _ (useRow v406 (useRow v405 (useRow v404 (useRow v400 zeroHint)))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v408 : Row 264537 8 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v409 : Row 320229 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v410 : Row 13923 16 18 :=
  check _ _ _ (useRow v409 (useRow v408 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v411 : Row 15561 16 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v412 : Row 18837 16 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v413 : Row 819 32 14 :=
  check _ _ _ (useRow v412 (useRow v411 (useRow v410 zeroHint))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v414 : Row 1071 32 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v415 : Row 1197 32 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v416 : Row 83853 16 12 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v417 : Row 63 64 8 :=
  check _ _ _ (useRow v416 (useRow v415 (useRow v414 (useRow v413 (useRow v407 zeroHint))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v418 : Row 21879 16 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v419 : Row 24453 16 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v420 : Row 1287 32 14 :=
  check _ _ _ (useRow v419 (useRow v418 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v421 : Row 1683 32 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v422 : Row 99 64 12 :=
  check _ _ _ (useRow v421 (useRow v420 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v423 : Row 117 64 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v424 : Row 19144125 2 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v425 : Row 21396375 2 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v426 : Row 1126125 4 14 :=
  check _ _ _ (useRow v425 (useRow v424 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v427 : Row 1472625 4 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v428 : Row 1645875 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v429 : Row 1992375 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v430 : Row 2512125 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v431 : Row 2685375 4 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v432 : Row 3205125 4 38 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v433 : Row 3551625 4 42 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v434 : Row 86625 8 12 :=
  check _ _ _ (useRow v433 (useRow v432 (useRow v431 (useRow v430 (useRow v429 (useRow v428 (useRow v427 (useRow v426 zeroHint)))))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v435 : Row 1740375 4 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v436 : Row 1945125 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v437 : Row 2354625 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v438 : Row 2968875 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v439 : Row 3173625 4 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v440 : Row 3787875 4 38 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v441 : Row 102375 8 14 :=
  check _ _ _ (useRow v440 (useRow v439 (useRow v438 (useRow v437 (useRow v436 (useRow v435 zeroHint)))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v442 : Row 2543625 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v443 : Row 3079125 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v444 : Row 3882375 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v445 : Row 133875 8 18 :=
  check _ _ _ (useRow v444 (useRow v443 (useRow v442 zeroHint))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v446 : Row 3441375 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v447 : Row 149625 8 20 :=
  check _ _ _ (useRow v446 zeroHint) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v448 : Row 181125 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v449 : Row 228375 8 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v450 : Row 244125 8 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v451 : Row 7875 16 8 :=
  check _ _ _ (useRow v450 (useRow v449 (useRow v448 (useRow v447 (useRow v445 (useRow v441 (useRow v434 zeroHint))))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v452 : Row 2734875 4 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v453 : Row 3056625 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v454 : Row 3700125 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v455 : Row 160875 8 14 :=
  check _ _ _ (useRow v454 (useRow v453 (useRow v452 zeroHint))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v456 : Row 3997125 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v457 : Row 210375 8 18 :=
  check _ _ _ (useRow v456 zeroHint) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v458 : Row 235125 8 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v459 : Row 284625 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v460 : Row 358875 8 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v461 : Row 12375 16 12 :=
  check _ _ _ (useRow v460 (useRow v459 (useRow v458 (useRow v457 (useRow v455 zeroHint))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v462 : Row 248625 8 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v463 : Row 277875 8 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v464 : Row 336375 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v465 : Row 14625 16 14 :=
  check _ _ _ (useRow v464 (useRow v463 (useRow v462 zeroHint))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v466 : Row 19125 16 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v467 : Row 21375 16 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v468 : Row 4244625 4 12 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v469 : Row 5016375 4 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v470 : Row 385875 8 8 :=
  check _ _ _ (useRow v469 (useRow v468 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v471 : Row 1125 32 6 :=
  check _ _ _ (useRow v470 (useRow v467 (useRow v466 (useRow v465 (useRow v461 (useRow v451 zeroHint)))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v472 : Row 441441 8 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v473 : Row 577269 8 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v474 : Row 33957 16 12 :=
  check _ _ _ (useRow v473 (useRow v472 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v475 : Row 40131 16 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v476 : Row 52479 16 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v477 : Row 3087 32 8 :=
  check _ _ _ (useRow v476 (useRow v475 (useRow v474 zeroHint))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v478 : Row 9 128 4 :=
  check _ _ _ (useRow v477 (useRow v471 (useRow v423 (useRow v422 (useRow v417 (useRow v391 zeroHint)))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v479 : Row 425425 8 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v480 : Row 475475 8 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v481 : Row 25025 16 14 :=
  check _ _ _ (useRow v480 (useRow v479 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v482 : Row 32725 16 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v483 : Row 1925 32 12 :=
  check _ _ _ (useRow v482 (useRow v481 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v484 : Row 2275 32 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v485 : Row 175 64 8 :=
  check _ _ _ (useRow v484 (useRow v483 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v486 : Row 275 64 12 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v487 : Row 8575 32 8 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v488 : Row 25 128 6 :=
  check _ _ _ (useRow v487 (useRow v486 (useRow v485 zeroHint))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v489 : Row 135135 6 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v490 : Row 1756755 4 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v491 : Row 3004155 4 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v492 : Row 3752595 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v493 : Row 176715 6 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v494 : Row 10395 12 12 :=
  check _ _ _ (useRow v493 (useRow v492 (useRow v491 (useRow v490 (useRow v489 zeroHint))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v495 : Row 3550365 4 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v496 : Row 4434885 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v497 : Row 12285 12 14 :=
  check _ _ _ (useRow v496 (useRow v495 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v498 : Row 16065 12 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v499 : Row 17955 12 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v500 : Row 21735 12 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v501 : Row 1486485 4 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v502 : Row 1943865 4 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v503 : Row 2172555 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v504 : Row 2629935 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v505 : Row 3316005 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v506 : Row 3544695 4 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v507 : Row 114345 8 12 :=
  check _ _ _ (useRow v506 (useRow v505 (useRow v504 (useRow v503 (useRow v502 (useRow v501 zeroHint)))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v508 : Row 2714985 4 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v509 : Row 3034395 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v510 : Row 3673215 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v511 : Row 159705 8 14 :=
  check _ _ _ (useRow v510 (useRow v509 (useRow v508 zeroHint))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v512 : Row 273105 8 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v513 : Row 341145 8 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v514 : Row 945 24 8 :=
  check _ _ _ (useRow v513 (useRow v512 (useRow v511 (useRow v507 (useRow v500 (useRow v499 (useRow v498 (useRow v497 (useRow v494 zeroHint))))))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v515 : Row 19305 12 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v516 : Row 25245 12 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v517 : Row 28215 12 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v518 : Row 4266405 4 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v519 : Row 4768335 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v520 : Row 250965 8 14 :=
  check _ _ _ (useRow v519 (useRow v518 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v521 : Row 429165 8 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v522 : Row 536085 8 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v523 : Row 1485 24 12 :=
  check _ _ _ (useRow v522 (useRow v521 (useRow v520 (useRow v517 (useRow v516 (useRow v515 zeroHint)))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v524 : Row 29835 12 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v525 : Row 507195 8 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v526 : Row 1755 24 14 :=
  check _ _ _ (useRow v525 (useRow v524 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v527 : Row 2295 24 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v528 : Row 16081065 2 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v529 : Row 17972955 2 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v530 : Row 21756735 2 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v531 : Row 27432405 2 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v532 : Row 945945 4 14 :=
  check _ _ _ (useRow v531 (useRow v530 (useRow v529 (useRow v528 zeroHint)))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v533 : Row 1237005 4 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v534 : Row 1382535 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v535 : Row 1673595 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v536 : Row 2110185 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v537 : Row 2255715 4 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v538 : Row 2692305 4 38 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v539 : Row 2983365 4 42 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v540 : Row 3128895 4 44 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v541 : Row 72765 8 12 :=
  check _ _ _ (useRow v540 (useRow v539 (useRow v538 (useRow v537 (useRow v536 (useRow v535 (useRow v534 (useRow v533 (useRow v532 zeroHint))))))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v542 : Row 1461915 4 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v543 : Row 1633905 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v544 : Row 1977885 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v545 : Row 2493855 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v546 : Row 2665845 4 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v547 : Row 3181815 4 38 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v548 : Row 3525795 4 42 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v549 : Row 85995 8 14 :=
  check _ _ _ (useRow v548 (useRow v547 (useRow v546 (useRow v545 (useRow v544 (useRow v543 (useRow v542 zeroHint))))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v550 : Row 2136645 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v551 : Row 2586465 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v552 : Row 3261195 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v553 : Row 3486105 4 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v554 : Row 112455 8 18 :=
  check _ _ _ (useRow v553 (useRow v552 (useRow v551 (useRow v550 zeroHint)))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v555 : Row 2890755 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v556 : Row 3644865 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v557 : Row 125685 8 20 :=
  check _ _ _ (useRow v556 (useRow v555 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v558 : Row 152145 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v559 : Row 191835 8 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v560 : Row 205065 8 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v561 : Row 244755 8 38 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v562 : Row 6615 16 8 :=
  check _ _ _ (useRow v561 (useRow v560 (useRow v559 (useRow v558 (useRow v557 (useRow v554 (useRow v549 (useRow v541 zeroHint)))))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v563 : Row 3610035 4 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v564 : Row 4034745 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v565 : Row 212355 8 14 :=
  check _ _ _ (useRow v564 (useRow v563 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v566 : Row 277695 8 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v567 : Row 310365 8 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v568 : Row 375705 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v569 : Row 16335 16 12 :=
  check _ _ _ (useRow v568 (useRow v567 (useRow v566 (useRow v565 zeroHint)))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v570 : Row 387855 8 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v571 : Row 433485 8 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v572 : Row 22815 16 14 :=
  check _ _ _ (useRow v571 (useRow v570 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v573 : Row 39015 16 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v574 : Row 46305 12 8 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v575 : Row 135 48 6 :=
  check _ _ _ (useRow v574 (useRow v573 (useRow v572 (useRow v569 (useRow v562 (useRow v527 (useRow v526 (useRow v523 (useRow v514 zeroHint))))))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v576 : Row 27027 12 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v577 : Row 35343 12 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v578 : Row 351351 8 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v579 : Row 600831 8 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v580 : Row 2079 24 12 :=
  check _ _ _ (useRow v579 (useRow v578 (useRow v577 (useRow v576 zeroHint)))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v581 : Row 2457 24 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v582 : Row 3213 24 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v583 : Row 297297 8 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v584 : Row 388773 8 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v585 : Row 434511 8 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v586 : Row 22869 16 12 :=
  check _ _ _ (useRow v585 (useRow v584 (useRow v583 zeroHint))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v587 : Row 31941 16 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v588 : Row 189 48 8 :=
  check _ _ _ (useRow v587 (useRow v586 (useRow v582 (useRow v581 (useRow v580 zeroHint))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v589 : Row 3861 24 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v590 : Row 50193 16 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v591 : Row 297 48 12 :=
  check _ _ _ (useRow v590 (useRow v589 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v592 : Row 351 48 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v593 : Row 11486475 2 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v594 : Row 12837825 2 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v595 : Row 15540525 2 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v596 : Row 19594575 2 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v597 : Row 20945925 2 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v598 : Row 24999975 2 38 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v599 : Row 27702675 2 42 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v600 : Row 29054025 2 44 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v601 : Row 31756725 2 48 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v602 : Row 35810775 2 54 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v603 : Row 39864825 2 60 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v604 : Row 675675 4 14 :=
  check _ _ _ (useRow v603 (useRow v602 (useRow v601 (useRow v600 (useRow v599 (useRow v598 (useRow v597 (useRow v596 (useRow v595 (useRow v594 (useRow v593 zeroHint))))))))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v605 : Row 16787925 2 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v606 : Row 20322225 2 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v607 : Row 25623675 2 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v608 : Row 27390825 2 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v609 : Row 883575 4 18 :=
  check _ _ _ (useRow v608 (useRow v607 (useRow v606 (useRow v605 zeroHint)))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v610 : Row 22713075 2 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v611 : Row 987525 4 20 :=
  check _ _ _ (useRow v610 zeroHint) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v612 : Row 1195425 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v613 : Row 1507275 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v614 : Row 1611225 4 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v615 : Row 1923075 4 38 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v616 : Row 2130975 4 42 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v617 : Row 2234925 4 44 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v618 : Row 2442825 4 48 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v619 : Row 2754675 4 54 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v620 : Row 3066525 4 60 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v621 : Row 51975 8 12 :=
  check _ _ _ (useRow v620 (useRow v619 (useRow v618 (useRow v617 (useRow v616 (useRow v615 (useRow v614 (useRow v613 (useRow v612 (useRow v611 (useRow v609 (useRow v604 zeroHint)))))))))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v622 : Row 19840275 2 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v623 : Row 24017175 2 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v624 : Row 1044225 4 18 :=
  check _ _ _ (useRow v623 (useRow v622 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v625 : Row 1167075 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v626 : Row 1412775 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v627 : Row 1781325 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v628 : Row 1904175 4 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v629 : Row 2272725 4 38 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v630 : Row 2518425 4 42 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v631 : Row 2641275 4 44 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v632 : Row 2886975 4 48 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v633 : Row 61425 8 14 :=
  check _ _ _ (useRow v632 (useRow v631 (useRow v630 (useRow v629 (useRow v628 (useRow v627 (useRow v626 (useRow v625 (useRow v624 zeroHint))))))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v634 : Row 1526175 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v635 : Row 1847475 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v636 : Row 2329425 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v637 : Row 2490075 4 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v638 : Row 2972025 4 38 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v639 : Row 3293325 4 42 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v640 : Row 80325 8 18 :=
  check _ _ _ (useRow v639 (useRow v638 (useRow v637 (useRow v636 (useRow v635 (useRow v634 zeroHint)))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v641 : Row 2064825 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v642 : Row 2603475 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v643 : Row 2783025 4 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v644 : Row 3321675 4 38 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v645 : Row 3680775 4 42 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v646 : Row 89775 8 20 :=
  check _ _ _ (useRow v645 (useRow v644 (useRow v643 (useRow v642 (useRow v641 zeroHint))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v647 : Row 3151575 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v648 : Row 3368925 4 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v649 : Row 108675 8 24 :=
  check _ _ _ (useRow v648 (useRow v647 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v650 : Row 137025 8 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v651 : Row 146475 8 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v652 : Row 174825 8 38 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v653 : Row 193725 8 42 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v654 : Row 6288975 4 12 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v655 : Row 4725 16 8 :=
  check _ _ _ (useRow v654 (useRow v653 (useRow v652 (useRow v651 (useRow v650 (useRow v649 (useRow v646 (useRow v640 (useRow v633 (useRow v621 zeroHint)))))))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v656 : Row 1640925 4 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v657 : Row 1833975 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v658 : Row 2220075 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v659 : Row 2799225 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v660 : Row 2992275 4 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v661 : Row 3571425 4 38 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v662 : Row 96525 8 14 :=
  check _ _ _ (useRow v661 (useRow v660 (useRow v659 (useRow v658 (useRow v657 (useRow v656 zeroHint)))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v663 : Row 2398275 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v664 : Row 2903175 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v665 : Row 3660525 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v666 : Row 126225 8 18 :=
  check _ _ _ (useRow v665 (useRow v664 (useRow v663 zeroHint))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v667 : Row 3244725 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v668 : Row 4091175 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v669 : Row 141075 8 20 :=
  check _ _ _ (useRow v668 (useRow v667 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v670 : Row 170775 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v671 : Row 215325 8 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v672 : Row 230175 8 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v673 : Row 7425 16 12 :=
  check _ _ _ (useRow v672 (useRow v671 (useRow v670 (useRow v669 (useRow v666 (useRow v662 zeroHint)))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v674 : Row 2834325 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v675 : Row 3431025 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v676 : Row 149175 8 18 :=
  check _ _ _ (useRow v675 (useRow v674 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v677 : Row 3834675 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v678 : Row 166725 8 20 :=
  check _ _ _ (useRow v677 zeroHint) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v679 : Row 201825 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v680 : Row 254475 8 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v681 : Row 272025 8 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v682 : Row 8775 16 14 :=
  check _ _ _ (useRow v681 (useRow v680 (useRow v679 (useRow v678 (useRow v676 zeroHint))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v683 : Row 218025 8 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v684 : Row 263925 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v685 : Row 332775 8 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v686 : Row 11475 16 18 :=
  check _ _ _ (useRow v685 (useRow v684 (useRow v683 zeroHint))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v687 : Row 12825 16 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v688 : Row 15525 16 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v689 : Row 2546775 4 12 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v690 : Row 3009825 4 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v691 : Row 3935925 4 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v692 : Row 4398975 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v693 : Row 231525 8 8 :=
  check _ _ _ (useRow v692 (useRow v691 (useRow v690 (useRow v689 zeroHint)))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v694 : Row 898425 8 12 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v695 : Row 675 32 6 :=
  check _ _ _ (useRow v694 (useRow v693 (useRow v688 (useRow v687 (useRow v686 (useRow v682 (useRow v673 (useRow v655 zeroHint)))))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v696 : Row 3216213 4 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v697 : Row 3594591 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v698 : Row 4351347 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v699 : Row 189189 8 14 :=
  check _ _ _ (useRow v698 (useRow v697 (useRow v696 zeroHint))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v700 : Row 247401 8 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v701 : Row 276507 8 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v702 : Row 334719 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v703 : Row 14553 16 12 :=
  check _ _ _ (useRow v702 (useRow v701 (useRow v700 (useRow v699 zeroHint)))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v704 : Row 292383 8 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v705 : Row 326781 8 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v706 : Row 395577 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v707 : Row 17199 16 14 :=
  check _ _ _ (useRow v706 (useRow v705 (useRow v704 zeroHint))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v708 : Row 22491 16 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v709 : Row 25137 16 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v710 : Row 1323 32 8 :=
  check _ _ _ (useRow v709 (useRow v708 (useRow v707 (useRow v703 zeroHint)))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v711 : Row 3267 32 12 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v712 : Row 259875 6 12 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v713 : Row 2858625 4 12 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v714 : Row 3992625 4 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v715 : Row 23625 12 8 :=
  check _ _ _ (useRow v714 (useRow v713 (useRow v712 zeroHint))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v716 : Row 37125 12 12 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v717 : Row 43875 12 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v718 : Row 1819125 4 12 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v719 : Row 2149875 4 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v720 : Row 2811375 4 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v721 : Row 3142125 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v722 : Row 3803625 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v723 : Row 165375 8 8 :=
  check _ _ _ (useRow v722 (useRow v721 (useRow v720 (useRow v719 (useRow v718 zeroHint))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v724 : Row 408375 8 12 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v725 : Row 570375 8 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v726 : Row 3375 24 6 :=
  check _ _ _ (useRow v725 (useRow v724 (useRow v723 (useRow v717 (useRow v716 (useRow v715 zeroHint)))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v727 : Row 9261 24 8 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v728 : Row 590625 8 8 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v729 : Row 928125 8 12 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v730 : Row 84375 16 6 :=
  check _ _ _ (useRow v729 (useRow v728 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v731 : Row 27 96 4 :=
  check _ _ _ (useRow v730 (useRow v727 (useRow v726 (useRow v711 (useRow v710 (useRow v695 (useRow v592 (useRow v591 (useRow v588 (useRow v575 zeroHint)))))))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v732 : Row 875 48 8 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v733 : Row 6125 32 8 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v734 : Row 125 96 6 :=
  check _ _ _ (useRow v733 (useRow v732 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v735 : Row 20675655 2 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v736 : Row 1216215 4 14 :=
  check _ _ _ (useRow v735 zeroHint) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v737 : Row 1590435 4 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v738 : Row 1777545 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v739 : Row 2151765 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v740 : Row 2713095 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v741 : Row 2900205 4 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v742 : Row 3461535 4 38 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v743 : Row 93555 8 12 :=
  check _ _ _ (useRow v742 (useRow v741 (useRow v740 (useRow v739 (useRow v738 (useRow v737 (useRow v736 zeroHint))))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v744 : Row 1879605 4 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v745 : Row 2100735 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v746 : Row 2542995 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v747 : Row 3206385 4 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v748 : Row 3427515 4 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v749 : Row 110565 8 14 :=
  check _ _ _ (useRow v748 (useRow v747 (useRow v746 (useRow v745 (useRow v744 zeroHint))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v750 : Row 2747115 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v751 : Row 3325455 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v752 : Row 144585 8 18 :=
  check _ _ _ (useRow v751 (useRow v750 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v753 : Row 3716685 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v754 : Row 161595 8 20 :=
  check _ _ _ (useRow v753 zeroHint) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v755 : Row 195615 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v756 : Row 246645 8 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v757 : Row 263655 8 32 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v758 : Row 8505 16 8 :=
  check _ _ _ (useRow v757 (useRow v756 (useRow v755 (useRow v754 (useRow v752 (useRow v749 (useRow v743 zeroHint))))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v759 : Row 2953665 4 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v760 : Row 3301155 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v761 : Row 3996135 4 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v762 : Row 173745 8 14 :=
  check _ _ _ (useRow v761 (useRow v760 (useRow v759 zeroHint))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v763 : Row 227205 8 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v764 : Row 253935 8 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v765 : Row 307395 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v766 : Row 387585 8 30 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v767 : Row 13365 16 12 :=
  check _ _ _ (useRow v766 (useRow v765 (useRow v764 (useRow v763 (useRow v762 zeroHint))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v768 : Row 268515 8 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v769 : Row 300105 8 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v770 : Row 363285 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v771 : Row 15795 16 14 :=
  check _ _ _ (useRow v770 (useRow v769 (useRow v768 zeroHint))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v772 : Row 20655 16 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v773 : Row 23085 16 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v774 : Row 4584195 4 12 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v775 : Row 5417685 4 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v776 : Row 416745 8 8 :=
  check _ _ _ (useRow v775 (useRow v774 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v777 : Row 1215 32 6 :=
  check _ _ _ (useRow v776 (useRow v773 (useRow v772 (useRow v771 (useRow v767 (useRow v758 zeroHint)))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v778 : Row 4135131 4 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v779 : Row 4621617 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v780 : Row 243243 8 14 :=
  check _ _ _ (useRow v779 (useRow v778 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v781 : Row 318087 8 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v782 : Row 355509 8 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v783 : Row 430353 8 24 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v784 : Row 18711 16 12 :=
  check _ _ _ (useRow v783 (useRow v782 (useRow v781 (useRow v780 zeroHint)))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v785 : Row 375921 8 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v786 : Row 420147 8 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v787 : Row 22113 16 14 :=
  check _ _ _ (useRow v786 (useRow v785 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v788 : Row 28917 16 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v789 : Row 32319 16 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v790 : Row 1701 32 8 :=
  check _ _ _ (useRow v789 (useRow v788 (useRow v787 (useRow v784 zeroHint)))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v791 : Row 34749 16 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v792 : Row 45441 16 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v793 : Row 2673 32 12 :=
  check _ _ _ (useRow v792 (useRow v791 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v794 : Row 3159 32 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v795 : Row 2338875 4 12 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v796 : Row 2764125 4 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v797 : Row 3614625 4 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v798 : Row 4039875 4 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v799 : Row 212625 8 8 :=
  check _ _ _ (useRow v798 (useRow v797 (useRow v796 (useRow v795 zeroHint)))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v800 : Row 4343625 4 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v801 : Row 334125 8 12 :=
  check _ _ _ (useRow v800 zeroHint) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v802 : Row 394875 8 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v803 : Row 516375 8 18 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v804 : Row 577125 8 20 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v805 : Row 30375 16 6 :=
  check _ _ _ (useRow v804 (useRow v803 (useRow v802 (useRow v801 (useRow v799 zeroHint))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v806 : Row 83349 16 8 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v807 : Row 243 64 4 :=
  check _ _ _ (useRow v806 (useRow v805 (useRow v794 (useRow v793 (useRow v790 (useRow v777 zeroHint)))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v808 : Row 3125 64 6 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v809 : Row 76545 12 8 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v810 : Row 120285 12 12 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v811 : Row 535815 8 8 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v812 : Row 1323135 8 12 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v813 : Row 10935 24 6 :=
  check _ _ _ (useRow v812 (useRow v811 (useRow v810 (useRow v809 zeroHint)))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v814 : Row 15309 24 8 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v815 : Row 4209975 4 12 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v816 : Row 4975425 4 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v817 : Row 382725 8 8 :=
  check _ _ _ (useRow v816 (useRow v815 zeroHint)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v818 : Row 601425 8 12 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v819 : Row 710775 8 14 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v820 : Row 54675 16 6 :=
  check _ _ _ (useRow v819 (useRow v818 (useRow v817 zeroHint))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v821 : Row 107163 16 8 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v822 : Row 273375 12 6 :=
  check _ _ _ zeroHint (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v823 : Row 2187 48 4 :=
  check _ _ _ (useRow v822 (useRow v821 (useRow v820 (useRow v814 (useRow v813 zeroHint))))) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v824 : Row 1 384 3 :=
  check _ _ _ (useRow v823 (useRow v808 (useRow v807 (useRow v734 (useRow v731 (useRow v488 (useRow v478 (useRow v227 (useRow v226 (useRow v216 zeroHint)))))))))) (by decide) (by decide) (by decide +kernel)

end A340230.PairedThree

theorem OMA.solution : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1.H2 :=
  A340230.PairedThree.result A340230.PairedThree.v824
