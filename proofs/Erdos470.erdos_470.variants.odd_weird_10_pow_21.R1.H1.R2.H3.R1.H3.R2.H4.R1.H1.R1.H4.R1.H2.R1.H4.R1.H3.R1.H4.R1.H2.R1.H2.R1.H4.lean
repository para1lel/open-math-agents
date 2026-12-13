import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1
import Mathlib.Tactic.Ring

-- Credit: @para1lel
/- Let D = 3^4 · 5^2 · 17^2 · 73 and p < q < r < s be the four new primes.
Deficiency through r forces q ≥ 700 and r ≥ 1124. Consequently no
exponent can increase. The subset sums of divisors of D contain a long
interval starting at 12, which carries through the four primes. The only
exceptional excess is 2. This forces each new prime plus one to be
coprime to D. A finite remainder test rules out this last case. -/
namespace Tail73
open Finset ArithmeticFunction

private def Rep (n t : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ n) ∧ ∑ i ∈ s, i = t

private def Span (P : ℕ → Prop) (l u : ℕ) : Prop :=
  ∀ t, l ≤ t → t ≤ u → P t

private lemma zero (n : ℕ) : Rep n 0 := ⟨∅,by simp,by simp⟩

private lemma enlarge {n m a : ℕ} (h : Rep n a) (d : n ∣ m) : Rep m a := by
  obtain ⟨s,hs,he⟩ := h
  exact ⟨s,fun i hi => (hs i hi).trans d, he⟩

private lemma join {n p a b : ℕ} (hp : 0 < p) (fresh : ¬ p ∣ n)
    (ha : Rep n a) (hb : Rep n b) : Rep (n*p) (a+b*p) := by
  obtain ⟨s,hs,he⟩ := ha
  obtain ⟨t,ht,hf⟩ := hb
  have dis : Disjoint s (t.image (· * p)) := by
    refine disjoint_left.mpr ?_
    intro i hi him
    obtain ⟨j,_,rfl⟩ := mem_image.mp him
    exact fresh ((Nat.dvd_mul_left p j).trans (hs _ hi))
  refine ⟨s ∪ t.image (· * p), ?_, ?_⟩
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact (hs i hi).trans (Nat.dvd_mul_right _ _)
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mul_dvd_mul_right (ht j hj) p
  · rw [sum_union dis, sum_image (fun _ _ _ _ h => Nat.mul_right_cancel hp h),
        ← sum_mul, he, hf]

private def reachable : List ℕ → ℕ → Bool
  | [], t => t == 0
  | d :: ds, t => reachable ds t || (decide (d ≤ t) && reachable ds (t-d))

private lemma reachable_sound {ds : List ℕ} {t : ℕ} (nd : ds.Nodup)
    (h : reachable ds t = true) : ∃ s : Finset ℕ, (∀ i ∈ s, i ∈ ds) ∧ ∑ i ∈ s, i = t := by
  induction ds generalizing t with
  | nil => simp [reachable] at h; exact ⟨∅, by simp, by simp [h]⟩
  | cons d ds ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp nd
    simp only [reachable, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hle,h⟩
    · obtain ⟨s,hs,he⟩ := ih hn h
      exact ⟨s,fun i hi => List.mem_cons_of_mem _ (hs i hi),he⟩
    · obtain ⟨s,hs,he⟩ := ih hn h
      refine ⟨insert d s, ?_, ?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl|hi
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hs i hi)
      · rw [sum_insert (fun hm => hd (hs d hm)), he, Nat.add_sub_of_le hle]

private def initial : List ℕ := [1,3,5,9,15,17,25,27]

private def Window (b u : ℕ) : Prop := ∀ t, 12 ≤ t → t ≤ u →
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ 42721425 ∧ i ≤ b) ∧ ∑ i ∈ s, i = t

set_option maxHeartbeats 2000000 in
private lemma start : Window 27 90 := by
  have cert : ∀ t : Fin 91, 12 ≤ t.val → reachable initial t.val = true := by decide +kernel
  have sound : ∀ i ∈ initial, i ∣ 42721425 ∧ i ≤ 27 := by decide
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := initial) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

/-- The next weight must make the original and translated intervals touch or overlap. -/
private def certificate : List ℕ → ℕ → ℕ → Bool
  | [], b, u => decide (b < 42721425 ∧ 40000000 ≤ u)
  | d :: ds, b, u => decide (b < d ∧ d ∣ 42721425 ∧ d + 11 ≤ u) && certificate ds d (u+d)

private lemma extend {ds : List ℕ} {b u : ℕ} (w : Window b u)
    (h : certificate ds b u = true) : Window 42721424 40000000 := by
  induction ds generalizing b u with
  | nil =>
    simp only [certificate, decide_eq_true_eq] at h
    intro t lo hi
    obtain ⟨s,hs,he⟩ := w t lo (hi.trans h.2)
    exact ⟨s, fun i hi => ⟨(hs i hi).1, by have := (hs i hi).2; omega⟩, he⟩
  | cons d ds ih =>
    simp only [certificate, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hbd,hd,hdu⟩,hc⟩ := h
    apply ih _ hc
    intro t lo hi
    by_cases ht : t ≤ u
    · obtain ⟨s,hs,he⟩ := w t lo ht
      exact ⟨s,fun i hi => ⟨(hs i hi).1,(hs i hi).2.trans hbd.le⟩,he⟩
    obtain ⟨s,hs,he⟩ := w (t-d) (by omega) (by omega)
    refine ⟨insert d s,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact ⟨hd,le_rfl⟩
      · exact ⟨(hs i hi).1,(hs i hi).2.trans hbd.le⟩
    · rw [sum_insert (fun hm => hbd.not_ge (hs d hm).2),he]
      omega

private lemma initial_span : Window 42721424 40000000 :=
  extend (ds := [45,51,73,75,81,85,135,153,219,225,255,289,365,405,
    425,459,657,675,765,867,1095,1241,1275,1377,1445,1825,1971,2025,
    2295,2601,3285,3723,3825,4335,5475,5913,6205,6885,7225,7803,9855,11169,
    11475,13005,16425,18615,21097,21675,23409,29565,31025,33507,34425,39015,49275,55845,
    63291,65025,93075,100521,105485,117045,147825,167535,189873,195075,279225,316455,502605,527425,
    569619,585225,837675,949365,1582275,1708857,2513025,2848095,4746825,8544285,14240475]) start (by decide)

private lemma low : Span (Rep 42721425) 12 40000000 := by
  intro t lo hi
  obtain ⟨s,h,e⟩ := initial_span t lo hi
  exact ⟨s, fun i hi => (h i hi).1, e⟩

private lemma small {x : ℕ} (hx : x < 12) (even : 2 ∣ x)
    (h2 : x ≠ 2) : Rep 42721425 x := by
  have check : ∀ t : Fin 12, 2 ∣ t.val → t.val ≠ 2 →
      reachable initial t.val = true := by decide +kernel
  have sound : ∀ i ∈ initial, i ∣ 42721425 := by decide
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := initial) (by decide) (check ⟨x,hx⟩ even h2)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

/-- Consecutive translates touch whenever the step fits in the width. -/
private lemma sweep {P : ℕ → Prop} {l u d a b : ℕ} (ab : a ≤ b) (width : l+d ≤ u+1)
    (hit : ∀ k, a ≤ k → k ≤ b → ∀ t, l ≤ t → t ≤ u → P (t+k*d)) :
    Span P (l+a*d) (u+b*d) := by
  induction b, ab using Nat.le_induction with
  | base =>
    intro t lo hi
    have h := hit a le_rfl le_rfl (t-a*d) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega : a*d ≤ t)] at h
  | succ k hk ih =>
    intro t lo hi
    by_cases ht : t ≤ u+k*d
    · exact ih (fun i ha hb => hit i ha (by omega)) t lo ht
    rw [Nat.succ_mul] at hi
    have h := hit (k+1) (by omega) le_rfl (t-(k*d+d)) (by omega) (by omega)
    rwa [Nat.succ_mul,Nat.sub_add_cancel (by omega : k*d+d ≤ t)] at h

private lemma lift {n p u : ℕ} (h : Span (Rep n) 12 u) (hp : 0 < p) (fresh : ¬ p ∣ n)
    (wide : 12+12*p ≤ u) : Span (Rep (n*p)) 12 (u*(p+1)) := by
  intro t lo hi
  by_cases small : t ≤ u
  · exact enlarge (h t lo small) (Nat.dvd_mul_right n p)
  rw [mul_add,mul_one,add_comm] at hi
  exact sweep (d := p) (by omega : 12 ≤ u) (by omega : 12+p ≤ u+1)
    (fun k hk hk' x hx hx' => join hp fresh (h x hx hx') (h k hk hk')) t (by omega) hi

private lemma append_prime {n p : ℕ} (hp : p.Prime) (hc : ¬ p ∣ n) :
    sigma 1 (n*p) = sigma 1 n * (p+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hc).symm.gcd_eq_one,
      sigma_one_apply p, hp.divisors]
  simp [Ne.symm hp.ne_one,add_comm]

private lemma fresh {p n q : ℕ} (pp : p.Prime) (h : ¬ p ∣ n) (hq : 0 < q) (qp : q < p) :
    ¬ p ∣ n*q := by
  rw [pp.dvd_mul]
  exact not_or_intro h (Nat.not_dvd_of_pos_of_lt hq qp)

private lemma contradict_weird {n x : ℕ} (hw : n.Weird) (hn : 0 < n)
    (he : (∑ i ∈ n.properDivisors, i) = n+x) (hx : x < n) (h : Rep n x) : False := by
  obtain ⟨s,hs,hsum⟩ := h
  have sub : s ⊆ n.properDivisors := by
    intro i hi
    have hle : i ≤ ∑ j ∈ s, j := single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _) hi
    exact Nat.mem_properDivisors.mpr ⟨hs i hi,by omega⟩
  have hd := sum_sdiff sub (f := fun i => i)
  exact hw.2 ⟨hn,n.properDivisors \ s,sdiff_subset,by omega⟩

private lemma sigma_mul {n p s t F S : ℕ} (hn : sigma 1 n = s) (hp : sigma 1 p = t)
    (cop : Nat.Coprime n p) (factor : F = n*p) (value : S = s*t) : sigma 1 F = S := by
  rw [factor,isMultiplicative_sigma.map_mul_of_coprime cop.gcd_eq_one,hn,hp,value]

private lemma proper_bound {n f g : ℕ} (pos : 0 < n) (primitive : ∀ k ∈ n.properDivisors, k.Deficient)
    (hf : 0 < f) (hg : 1 < g) (dv : f*g ∣ n) : sigma 1 f < 2*f := by
  have sub : f < n := by
    apply lt_of_lt_of_le _ (Nat.le_of_dvd pos dv)
    simpa using Nat.mul_lt_mul_of_pos_left hg hf
  have de := primitive _ (Nat.mem_properDivisors.mpr ⟨(Nat.dvd_mul_right _ g).trans dv,sub⟩)
  unfold Nat.Deficient at de
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma sum81 : sigma 1 81 = 121 := by
  rw [sigma_one_apply, show Nat.divisors 81 = {1,3,9,27,81} by decide +kernel]
  decide +kernel

private lemma sum25 : sigma 1 25 = 31 := by
  rw [sigma_one_apply, show Nat.divisors 25 = {1,5,25} by decide +kernel]
  decide +kernel

private lemma sum289 : sigma 1 289 = 307 := by
  rw [sigma_one_apply, show Nat.divisors 289 = {1,17,289} by decide +kernel]
  decide +kernel

private lemma sum73 : sigma 1 73 = 74 := by
  rw [sigma_one_apply, show Nat.divisors 73 = {1,73} by decide +kernel]
  decide +kernel

private lemma normal : sigma 1 42721425 = 85215218 := by
  have h₁ : sigma 1 2025 = 3751 := sigma_mul sum81 sum25 (by decide) rfl rfl
  have h₂ : sigma 1 585225 = 1151557 := sigma_mul h₁ sum289 (by decide) rfl rfl
  exact sigma_mul h₂ sum73 (by decide) rfl rfl

private lemma prime_free {p : ℕ} (pp : p.Prime) (hp : 465 ≤ p) : ¬ p ∣ 42721425 := by
  rw [show 42721425 = 81*25*289*73 by decide,pp.dvd_mul,pp.dvd_mul,pp.dvd_mul]
  simp only [not_or]
  exact ⟨⟨⟨Nat.not_dvd_of_pos_of_lt (by decide) (by omega),
    Nat.not_dvd_of_pos_of_lt (by decide) (by omega)⟩,
    Nat.not_dvd_of_pos_of_lt (by decide) (by omega)⟩,
    Nat.not_dvd_of_pos_of_lt (by decide) (by omega)⟩

private lemma step {a p V W D E : ℕ} (h : W*D ≤ E*V) (ha : a ≤ p) :
    W*(p+1)*(D*a) ≤ E*(a+1)*(V*p) := by
  have H : (p+1)*a ≤ (a+1)*p := by
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm p]
    simpa only [one_mul] using Nat.add_le_add_left ha (a*p)
  rw [mul_mul_mul_comm W, mul_mul_mul_comm E]
  exact Nat.mul_le_mul h H

private lemma deficient {p q r s : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime)
    (hp : 465 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (_rs : r+2 ≤ s) {n : ℕ} (pos : 0 < n)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient) (dvd : 42721425*p*q*r*s ∣ n) :
    85215218*(p+1)*(q+1)*(r+1) < 85442850*p*q*r := by
  have fp : ¬ p ∣ 42721425 :=
    prime_free pp (by omega)
  have fq : ¬ q ∣ 42721425*p :=
    fresh qp (prime_free qp (by omega)) pp.pos (by omega)
  have fr : ¬ r ∣ 42721425*p*q :=
    fresh rp (fresh rp (prime_free rp (by omega)) pp.pos (by omega)) qp.pos (by omega)
  have h := proper_bound pos primitive
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) pp.pos) qp.pos) rp.pos) sp.one_lt dvd
  rw [append_prime rp fr,append_prime qp fq,append_prime pp fp,normal] at h
  simpa only [← mul_assoc,show 2*42721425 = 85442850 by decide] using h

private lemma bounds {p q r : ℕ} (hp : 465 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r)
    (hd : 85215218*(p+1)*(q+1)*(r+1) < 85442850*p*q*r) : 700 ≤ q ∧ 1124 ≤ r := by
  have base : 85215218*(p+1)*(q+1) < 85442850*p*q := by
    by_contra! bad
    exact hd.not_ge (Nat.mul_le_mul bad (Nat.le_succ r))
  constructor
  · by_contra! hh
    have h := step (step (show 1*1 ≤ 1*1 by decide) (show p ≤ 700 by omega)) hh.le
    simp only [one_mul] at h
    rw [mul_assoc,mul_assoc 85442850] at base
    omega
  by_contra! hh
  have h := step (step (step (show 1*1 ≤ 1*1 by decide)
    (show p ≤ 1124 by omega)) (show q ≤ 1124 by omega)) hh.le
  simp only [one_mul] at h
  rw [mul_assoc 85215218 (p+1) (q+1),mul_assoc 85215218,
    mul_assoc 85442850 p q,mul_assoc 85442850] at hd
  omega

private lemma powers {p q r s e i j k l : ℕ} (hp : 465 ≤ p) (hq : 700 ≤ q)
    (hr : 1124 ≤ r) (rs : r+2 ≤ s) (he : 0 < e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hl : 0 < l) (size : 585225*73^e*p^i*q^j*r^k*s^l < 10^21) :
    e = 1 ∧ i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1 := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  have lim : 42721425*p*q*r*s*(73^e*p^i*q^j*r^k*s^l) < 10^21 := by
    rw [show 42721425 = 585225*73 by decide]
    simpa only [pow_succ,mul_assoc,mul_comm,mul_left_comm] using size
  have bound : 73^e*p^i*q^j*r^k*s^l < 73 := by
    by_contra! h
    have h₁ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 42721425 hp) hq) hr) (show 1124 ≤ s by omega)
    exact (show ¬42721425*465*700*1124*1124*73 < 10^21 by decide)
      ((Nat.mul_le_mul h₁ h).trans_lt lim)
  have aux {a b j : ℕ} (ha : 73 ≤ a) (hb : 0 < b) (h : b*a^j < 73) : b < 73 ∧ j = 0 := by
    cases j with
    | zero => simpa only [pow_zero,mul_one,and_true] using h
    | succ j =>
      rw [pow_succ,← mul_assoc] at h
      exact False.elim (h.not_ge (ha.trans (Nat.le_mul_of_pos_left _
        (Nat.mul_pos hb (pow_pos (by omega) _)))))
  have h₀ : 0 < 73^e := pow_pos (by decide) _
  have h₁ := Nat.mul_pos h₀ (pow_pos (by omega : 0 < p) i)
  have h₂ := Nat.mul_pos h₁ (pow_pos (by omega : 0 < q) j)
  have h₃ := Nat.mul_pos h₂ (pow_pos (by omega : 0 < r) k)
  obtain ⟨b₄,rfl⟩ := aux (by omega) h₃ bound
  obtain ⟨b₃,rfl⟩ := aux (by omega) h₂ b₄
  obtain ⟨b₂,rfl⟩ := aux (by omega) h₁ b₃
  obtain ⟨b₁,rfl⟩ := aux (by omega) h₀ b₂
  obtain ⟨_,rfl⟩ := aux (a := 73) (b := 1) (j := e) le_rfl (by decide) (by simpa using b₁)
  simp

private def allowed (a : ℕ) : Bool :=
  a.gcd (Nat.factorial 92) == 1 && (a+1)%3 != 0 && (a+1)%5 != 0 &&
    (a+1)%17 != 0 && (a+1)%73 != 0

private def primes : List ℕ :=
  [487,523,541,547,571,601,607,613,631,643,661,673,691,727,733,751,757,787,811,
   823,853,877,907,937,967,991,997,1033,1051,1063,1093,1117,1123,1153,1171,1201,1213,1231,
   1237,1297,1303,1321,1327,1381,1423,1447,1453,1471,1483,1531,1543,1567,1621,1627,1657,1663,1693,
   1723,1741,1747,1753,1777,1783,1831,1861,1867,1873,1933,1951,1987,1993,2011,2017,2053,2083,2113,
   2131,2137,2143,2161,2203,2221,2251,2281,2287,2293,2341,2347,2371,2377,2383,2437,2467,2473,2503,
   2521,2551,2557,2593,2647,2671,2677,2683,2707,2713,2731,2767,2791,2797,2803,2833,2851,2857,2887,
   2917,2953,2971,3001,3037,3061,3067,3121,3163,3181,3187,3217,3253,3271,3301,3307,3313,3343,3361,
   3373,3391,3457,3463,3511,3517,3541,3547,3571,3583,3607,3613,3631,3643,3673,3691,3697,3727,3733,
   3793,3823,3847,3853,3877,3907,3931,3967,4003,4021,4027,4051,4057,4093,4111,4153,4177,4201,4231,
   4243,4261,4273,4297,4327,4357,4363,4423,4441,4447,4483,4507,4513,4561,4567,4591,4597,4603,4621,
   4651,4663,4723,4783,4801,4813,4831,4903,4933,4951,4957,4987,4993,5011,5023,5077,5101,5107,5113,
   5197,5227,5233,5281,5323,5347,5407,5413,5431,5437,5443,5503,5521,5527,5557,5563,5581,5623,5641,
   5647,5653,5683,5701,5737,5743,5791,5821,5827,5851,5857,5923,5953,6007,6037,6043,6067,6073,6091,
   6121,6133,6151,6163,6211,6217,6247,6271,6301,6337,6343,6361,6367,6373,6397,6421,6427,6451,6481,
   6547,6553,6571,6577,6607,6637,6661,6673,6691,6703,6733,6763,6781,6793,6823,6841,6871,6883,6907,
   6961,6967,6991,6997,7027,7057,7177,7213,7237,7243,7297,7321,7333,7351,7393,7417,7477,7507,7537,
   7561,7573,7603,7621,7681,7687,7723,7741,7753,7867,7873,7927,7933,7951,7963,7993,8011,8017,8053,
   8101,8161,8167,8191,8221,8233,8263,8287,8293,8311,8317,8353,8377,8443,8461]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 18000 in
private lemma prime_list : primes = (List.range' 465 (8500-465)).filter allowed := by
  decide +kernel

/-- T is the running divisor sum and M twice the running integer.
The last prime s would give T=(M−T)s+x, so test the residue of T. -/
private def last (T M : ℕ) : Bool :=
  decide (M ≤ T) || T%(M-T) != 2%(M-T)

private def walk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, v, T, M => decide (M ≤ T) || primes.all fun t => decide (t ≤ v) || last (T*(t+1)) (M*t)
  | k+1, v, T, M => primes.all fun p => decide (p ≤ v) ||
    decide (T*(p+1)^(k+3) ≤ M*p^(k+3)) || decide (2*10^21 ≤ M*p^(k+3)) ||
    walk k p (T*(p+1)) (M*p)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 18000000 in
private lemma certificate_ok : walk 2 464 85215218 85442850 = true := by decide +kernel

private lemma candidate {x : ℕ} (xp : x.Prime) (lo : 465 ≤ x) (hi : x < 8500)
    (h3 : ¬ 3 ∣ x+1) (h5 : ¬ 5 ∣ x+1)
    (h17 : ¬ 17 ∣ x+1) (h73 : ¬ 73 ∣ x+1) : x ∈ primes := by
  rw [prime_list,List.mem_filter]
  have cop := (xp.coprime_factorial_of_lt (show 92 < x by omega)).gcd_eq_one
  have c₃ : (x+1)%3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
  have c₅ : (x+1)%5 ≠ 0 := fun h => h5 (Nat.dvd_of_mod_eq_zero h)
  have c₁₇ : (x+1)%17 ≠ 0 := fun h => h17 (Nat.dvd_of_mod_eq_zero h)
  have c₇₃ : (x+1)%73 ≠ 0 := fun h => h73 (Nat.dvd_of_mod_eq_zero h)
  exact ⟨List.mem_range'.mpr ⟨x-465,by omega,by omega⟩, by simp [allowed,cop,c₃,c₅,c₁₇,c₇₃]⟩

private lemma advance {k v p T M W V : ℕ} (h : walk (k+1) v T M = true)
    (ord : v < p) (mem : p ∈ primes) (ab : M*V < T*W) (size : M*V < 2*10^21)
    (ratio : W*p^(k+3) ≤ (p+1)^(k+3)*V) (low : p^(k+3) ≤ V) :
    walk k p (T*(p+1)) (M*p) = true := by
  have hi : M*p^(k+3) < T*(p+1)^(k+3) := by
    have pos : 0 < p^(k+3) := pow_pos (by omega) _
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le V)
    calc
      M*p^(k+3)*V = M*V*p^(k+3) := by ring
      _ < T*W*p^(k+3) := Nat.mul_lt_mul_of_pos_right ab pos
      _ ≤ T*(p+1)^(k+3)*V := by simpa only [mul_assoc] using Nat.mul_le_mul_left T ratio
  have lo : M*p^(k+3) < 2*10^21 := (Nat.mul_le_mul_left M low).trans_lt size
  rw [walk,List.all_eq_true] at h
  simpa only [Bool.or_eq_true,decide_eq_true_eq,ord.not_ge,hi.not_ge,lo.not_ge,false_or] using h p mem

private lemma terminal {T M s : ℕ} (eq : T*(s+1) = M*s+2) (hd : T < M)
    (chk : last T M = true) : False := by
  have ht := Nat.mul_le_mul_right s hd.le
  have he : T = (M-T)*s+2 := by rw [Nat.sub_mul]; rw [mul_add,mul_one] at eq; omega
  have hr : T%(M-T) = 2%(M-T) := by
    conv_lhs => lhs; rw [he]
    rw [Nat.mul_add_mod_self_left]
  simp only [last,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne] at chk
  exact chk.resolve_left hd.not_ge hr

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private lemma avoid {p q r s : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (_sp : s.Prime)
    (hp : 465 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s)
    (hq : 700 ≤ q) (hd : 85215218*(p+1)*(q+1)*(r+1) < 85442850*p*q*r)
    (size : 85442850*p*q*r*s < 2*10^21) (eq : 85215218*(p+1)*(q+1)*(r+1)*(s+1) = 85442850*p*q*r*s+2) : False := by
  have ab : 85442850*p*q*r*s < 85215218*(p+1)*(q+1)*(r+1)*(s+1) := by rw [eq]; omega
  have lim : r < 8500 := by
    by_contra! hh
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 85442850 hp) hq)
      hh) (show 8500 ≤ s by omega)
    exact (show ¬85442850*465*700*8500*8500 < 2*10^21 by decide) (h.trans_lt size)
  have h3 : ¬3 ∣ 85215218*(p+1)*(q+1)*(r+1)*(s+1) := by
    rw [eq,Nat.dvd_add_right (by
      repeat apply dvd_mul_of_dvd_left
      decide)]
    decide
  simp only [(show Nat.Prime 3 by decide).dvd_mul,not_or] at h3
  obtain ⟨⟨⟨⟨_,p3⟩,q3⟩,r3⟩,_⟩ := h3
  have h5 : ¬5 ∣ 85215218*(p+1)*(q+1)*(r+1)*(s+1) := by
    rw [eq,Nat.dvd_add_right (by
      repeat apply dvd_mul_of_dvd_left
      decide)]
    decide
  simp only [(show Nat.Prime 5 by decide).dvd_mul,not_or] at h5
  obtain ⟨⟨⟨⟨_,p5⟩,q5⟩,r5⟩,_⟩ := h5
  have h17 : ¬17 ∣ 85215218*(p+1)*(q+1)*(r+1)*(s+1) := by
    rw [eq,Nat.dvd_add_right (by
      repeat apply dvd_mul_of_dvd_left
      decide)]
    decide
  simp only [(show Nat.Prime 17 by decide).dvd_mul,not_or] at h17
  obtain ⟨⟨⟨⟨_,p17⟩,q17⟩,r17⟩,_⟩ := h17
  have h73 : ¬73 ∣ 85215218*(p+1)*(q+1)*(r+1)*(s+1) := by
    rw [eq,Nat.dvd_add_right (by
      repeat apply dvd_mul_of_dvd_left
      decide)]
    decide
  simp only [(show Nat.Prime 73 by decide).dvd_mul,not_or] at h73
  obtain ⟨⟨⟨⟨_,p73⟩,q73⟩,r73⟩,_⟩ := h73
  have mp := candidate pp (by omega) (by omega) p3 p5 p17 p73
  have mq := candidate qp (by omega) (by omega) q3 q5 q17 q73
  have mr := candidate rp (by omega) (by omega) r3 r5 r17 r73
  have a1 : walk 1 p (85215218*(p+1)) (85442850*p) = true := by
    apply advance (v := 464) (T := 85215218) (M := 85442850) (V := p*q*r*s) (W := (p+1)*(q+1)*(r+1)*(s+1)) certificate_ok (by omega) mp
    · simpa only [mul_assoc] using ab
    · simpa only [mul_assoc] using size
    · have b1 := step (show 1*1 ≤ 1*1 by decide) (show p ≤ p by omega)
      have b2 := step b1 (show p ≤ q by omega)
      have b3 := step b2 (show p ≤ r by omega)
      have b4 := step b3 (show p ≤ s by omega)
      simpa only [pow_succ,pow_zero,one_mul,mul_one,show 1+3 = 4 by decide] using b4
    · change p^4 ≤ _
      simp only [pow_succ,pow_zero,one_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl p) (by omega : p ≤ q))
        (by omega : p ≤ r)) (by omega : p ≤ s)
  have a2 : walk 0 q (85215218*(p+1)*(q+1)) (85442850*p*q) = true := by
    apply advance (v := p) (T := 85215218*(p+1)) (M := 85442850*p) (V := q*r*s) (W := (q+1)*(r+1)*(s+1)) a1 (by omega) mq
    · simpa only [mul_assoc] using ab
    · simpa only [mul_assoc] using size
    · have b1 := step (show 1*1 ≤ 1*1 by decide) (show q ≤ q by omega)
      have b2 := step b1 (show q ≤ r by omega)
      have b3 := step b2 (show q ≤ s by omega)
      simpa only [pow_succ,pow_zero,one_mul,mul_one,show 0+3 = 3 by decide] using b3
    · change q^3 ≤ _
      simp only [pow_succ,pow_zero,one_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl q) (by omega : q ≤ r)) (by omega : q ≤ s)
  have h₂ : 85215218*(p+1)*(q+1) < 85442850*p*q := by
    by_contra! bad
    exact hd.not_ge (Nat.mul_le_mul bad (Nat.le_succ r))
  rw [walk,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at a2
  have chk := a2.resolve_left h₂.not_ge r mr
  simp only [Bool.or_eq_true,decide_eq_true_eq] at chk
  exact terminal eq hd (chk.resolve_left (by omega))

set_option maxHeartbeats 1800000 in
private lemma impossible {p q r s : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime)
    (hp : 465 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s)
    (hq : 700 ≤ q) (hd : 85215218*(p+1)*(q+1)*(r+1) < 85442850*p*q*r)
    (size : 42721425*p*q*r*s < 10^21) (hw : (42721425*p*q*r*s).Weird) : False := by
  have fp : ¬ p ∣ 42721425 :=
    prime_free pp (by omega)
  have fq : ¬ q ∣ 42721425*p :=
    fresh qp (prime_free qp (by omega)) pp.pos (by omega)
  have fr : ¬ r ∣ 42721425*p*q :=
    fresh rp (fresh rp (prime_free rp (by omega)) pp.pos (by omega)) qp.pos (by omega)
  have fs : ¬ s ∣ 42721425*p*q*r :=
    fresh sp (fresh sp (fresh sp (prime_free sp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
  have total : (∑ a ∈ (42721425*p*q*r*s).properDivisors, a) + 42721425*p*q*r*s =
      85215218*(p+1)*(q+1)*(r+1)*(s+1) := by
    rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self,← sigma_one_apply,
      append_prime sp fs,append_prime rp fr,append_prime qp fq,append_prime pp fp,normal]
  have h := hw.1
  unfold Nat.Abundant at h
  obtain ⟨x,he⟩ := Nat.exists_eq_add_of_le h.le
  have eq : 85215218*(p+1)*(q+1)*(r+1)*(s+1) = 2*(42721425*p*q*r*s)+x := by omega
  have cap : s < 233000 := by
    by_contra! hh
    have ub := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 42721425 hp)
      (show 465 ≤ q by omega)) (show 465 ≤ r by omega)) hh
    exact (show ¬42721425*465*465*465*233000 < 10^21 by decide) (ub.trans_lt size)
  have ub : x < 40000000*(p*q*r*s) := by
    have h1 := step (show 1*1 ≤ 1*1 by decide) hp
    have h2 := step h1 (show 465 ≤ q by omega)
    have h3 := step h2 (show 465 ≤ r by omega)
    have h4 := step h3 (show 465 ≤ s by omega)
    simp only [one_mul] at h4
    have eq' : 85215218*((p+1)*(q+1)*(r+1)*(s+1)) = (2*42721425)*(p*q*r*s)+x := by
      simpa only [mul_assoc] using eq
    omega
  have hn : 0 < 42721425*p*q*r*s :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) pp.pos) qp.pos) rp.pos) sp.pos
  have xlt : x < 42721425*p*q*r*s := by
    apply ub.trans_le
    simpa only [mul_assoc] using Nat.mul_le_mul_right (p*q*r*s) (show 40000000 ≤ 42721425 by decide)
  apply contradict_weird hw hn he xlt
  by_cases xs : x < 12
  · have ne : x ≠ 2 := by
      intro hx
      apply avoid pp qp rp sp hp pq qr rs hq hd
      · simpa only [← mul_assoc,show 2*42721425 = 85442850 by decide] using
          Nat.mul_lt_mul_of_pos_left size (show 0 < 2 by decide)
      · simpa only [← mul_assoc,show 2*42721425 = 85442850 by decide,hx] using eq
    have even : 2 ∣ x := by
      apply (Nat.dvd_add_right (Nat.dvd_mul_right 2 (42721425*p*q*r*s))).mp
      rw [← eq]
      repeat apply dvd_mul_of_dvd_left
      decide
    apply enlarge (small xs even ne)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (Nat.dvd_mul_right _ _) _) _) _
  have h₁ := lift low pp.pos fp (by omega)
  have h₂ := lift h₁ qp.pos fq (by omega)
  have h₃ := lift h₂ rp.pos fr (by
    have hu : 40000000 ≤ 40000000*(p+1)*(q+1) :=
      (Nat.le_mul_of_pos_right _ (by omega : 0 < p+1)).trans (Nat.le_mul_of_pos_right _ (by omega))
    omega)
  have h₄ := lift h₃ sp.pos fs (by
    have hu : 40000000 ≤ 40000000*(p+1)*(q+1)*(r+1) :=
      ((Nat.le_mul_of_pos_right _ (by omega : 0 < p+1)).trans
        (Nat.le_mul_of_pos_right _ (by omega : 0 < q+1))).trans (Nat.le_mul_of_pos_right _ (by omega))
    omega)
  apply h₄ x (by omega)
  apply ub.le.trans
  rw [← mul_assoc,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 40000000)
    (Nat.le_succ p)) (Nat.le_succ q)) (Nat.le_succ r)) (Nat.le_succ s)

end Tail73

open Tail73 in
set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1.H4 := by
  intro xs ys ⟨hxs,hys,hlen⟩ _
  obtain ⟨⟨p,i⟩,ys₃,rfl,h₃⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨q,j⟩,⟨r,k⟩,⟨s,l⟩,rfl⟩ := List.length_eq_three.mp h₃
  simp only [List.foldr,and_true] at hys
  obtain ⟨hp,_,pp,_,hi,pq,_,qp,_,hj,qr,_,rp,_,hk,rs,_,sp,_,hl⟩ := hys
  simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨a,ea⟩,_,⟨_,rfl,_,ha⟩,⟨⟨b,eb⟩,_,⟨_,rfl,_,hb⟩,
    ⟨⟨c,ec⟩,_,⟨_,rfl,_,hc⟩,⟨⟨d,ed⟩,_,⟨_,rfl,hd,_⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hxs
  obtain rfl : 4 = ea := ha trivial
  obtain rfl : 2 = eb := hb trivial
  obtain rfl : 2 = ec := hc trivial
  change 1 ≤ ed at hd
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← mul_assoc]
  intro bound hw primitive
  have pos : 0 < 585225*73^ed*p^i*q^j*r^k*s^l :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide)
      (pow_pos (by decide) ed)) (pow_pos pp.pos i)) (pow_pos qp.pos j))
      (pow_pos rp.pos k)) (pow_pos sp.pos l)
  have dvd : 42721425*p*q*r*s ∣ 585225*73^ed*p^i*q^j*r^k*s^l := by
    have one {a b : ℕ} (h : 0 < b) : a ∣ a^b := by
      simpa using Nat.pow_dvd_pow a (show 1 ≤ b from h)
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (dvd_refl 585225) (one hd)) (one hi)) (one hj)) (one hk)) (one hl)
  have h := deficient pp qp rp sp hp pq qr rs pos primitive dvd
  obtain ⟨hq,hr⟩ := bounds hp pq qr h
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := powers hp hq hr rs hd hi hj hk hl bound
  simp only [pow_one] at bound hw
  exact impossible pp qp rp sp hp pq qr rs hq h bound hw
