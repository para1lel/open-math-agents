import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3: hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @para1lel
-- H3 := ∀ b q j : ℕ, (b.factorization 3 = 2 ∨ (b.factorization 3 ≤ 1 ∧ ¬ 5 ∣ b)) →     ¬ 5 ∣ b → ((b.factorization 3 = 2 ∧ 7 ∣ b) ∨ (¬ 7 ∣ b ∧ 11 ∣ b)) →     1 < b → q.Prime → 3 ≤ q → b.Coprime q →     (∀ p ∈ b.primeFactors, p < q) →     let n := b*q^(j+2)     n < 10^21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →     5 < n.primeFactors.card →     let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)     let P := ∑ d ∈ b.properDivisors, (d : ℤ)     let D := (b : ℤ)-P     let r := (2*P)%D     let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x     let G : ℤ := Nat.gcd (sigma 1 b) (2*b)     0 < D → 0 < r → (q : ℤ) = (2*P)/D+2 →     r*(q:ℤ)^(j+1) < 2*P+D → 2*P+D < r*(q:ℤ)^(j+2) →     (¬ ∃ s ⊆ b.divisors, (∑ d ∈ s, (d : ℤ)) = E) →     G ∣ E → 0 < E →     (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2*g+1)*(2*L+8*g+8) ≤ P →       (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →       (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →       E < L ∧ G < L) →     ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E

/- Coordinate estimates adapt the high-valuation branches and AndrewRegnier's
   PR #15985. Divide according to whether the power of 3 in n is 3 or 9.
   In the first case the next prime is 11. In the second case it is 7 or 11.
   The repeated largest prime gives an extra size factor in the Euler bound
   and deficiency after removing one copy bounds the excess by n/4.
   The resulting 137 cases use seeds 33*p*q*r and 9*p*q*r. Lift each
   seed's quarter interval, except for certified gaps, by shifting residues
   at each new prime. Exclude any remaining gap z from the excess via
   σ(m) ∣ 2*m*y+z for successively longer prefixes m of n=m*y. -/

namespace OMA.MixedSevenEleven
open Finset
abbrev Coordinates := List (ℕ × ℕ)

def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

def tailUpper : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r + 1 => limitingIndex p * tailUpper (p + 2) r

theorem index_le_limitingIndex {p e : ℕ} (hp : 1 < p) :
    index p e ≤ limitingIndex p := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  unfold index limitingIndex
  rw [powerSum_eq_sum]
  push_cast
  rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
  linarith

theorem limitingIndex_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) :
    limitingIndex q ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold limitingIndex
  rw [div_le_div_iff₀ (sub_pos.mpr (hp'.trans_le hpq')) (sub_pos.mpr hp')]
  nlinarith

theorem index_nonneg (p e : ℕ) : 0 ≤ index p e := by unfold index; positivity

theorem limitingIndex_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)

theorem coordinate_index_eq (xs : Coordinates) :
    (xs.map fun x => index x.1 x.2).prod = (divisorSum xs : ℚ) / (number xs : ℚ) := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [index, divisorSum, number, List.map_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, div_mul_div_comm]

theorem coordinate_prod_nonneg (xs : Coordinates) :
    0 ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => norm_num
  | cons x xs ih => exact mul_nonneg (index_nonneg _ _) ih

theorem tailUpper_nonneg {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 ≤ tailUpper p r := by
  induction r generalizing p with
  | zero => simp [tailUpper]
  | succ r ih => exact mul_nonneg (limitingIndex_nonneg hp) (ih (by omega))

theorem tailUpper_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) (r : ℕ) :
    tailUpper q r ≤ tailUpper p r := by
  induction r generalizing p q with
  | zero => simp [tailUpper]
  | succ r ih =>
    exact mul_le_mul (limitingIndex_antitone hp hpq) (ih (by omega) (by omega))
      (tailUpper_nonneg (show 1 < q + 2 by omega) r) (limitingIndex_nonneg hp)

theorem tail_prod_upper {p : ℕ} {xs : Coordinates} (hp : 1 < p) (h : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ tailUpper p xs.length := by
  induction xs generalizing p with
  | nil => simp [tailUpper]
  | cons x xs ih =>
    rcases x with ⟨q, e⟩
    obtain ⟨hpq, _, hq, _, _, ht⟩ := h
    simp only [List.map_cons, List.prod_cons, List.length_cons, tailUpper]
    exact mul_le_mul ((index_le_limitingIndex hq.one_lt).trans (limitingIndex_antitone hp hpq))
      ((ih (show 1 < q + 2 by omega) ht).trans
        (tailUpper_antitone (show 1 < p + 2 by omega) (by omega) xs.length))
      (coordinate_prod_nonneg xs) (limitingIndex_nonneg hp)

theorem tailFits_of_sorted {xs : Coordinates} {p : ℕ}
    (hp : 2 < p)
    (hlo : ∀ x ∈ xs, p ≤ x.1)
    (hlocal : ∀ x ∈ xs, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2)
    (horder : xs.Pairwise (fun x y => x.1 < y.1)) : TailFits p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    have hq := hlo (q, e) (by simp)
    obtain ⟨hprime, hodd, he⟩ := hlocal (q, e) (by simp)
    change p ≤ q at hq
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp horder
    refine ⟨hq, by omega, hprime, hodd, he, ih (by omega) ?_ ?_ htail⟩
    · intro z hz
      have hlt := horder z hz
      have hzodd := (hlocal z (List.mem_cons_of_mem _ hz)).2.1
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := hzodd
      change q < z.1 at hlt
      omega
    · intro z hz
      exact hlocal z (List.mem_cons_of_mem _ hz)

def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [number_cons, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
    change powerSum x.1 x.2 * divisorSum xs = _
    rw [powerSum_eq_sum]

theorem deficient_iff_divisorSum_lt {xs : Coordinates} (hs : PrimeCoordinates xs) :
    (number xs).Deficient ↔ divisorSum xs < 2 * number xs := by
  rw [divisorSum_eq hs, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

def LastRepeated : Coordinates → Prop
  | [] => True
  | [x] => 2 ≤ x.2
  | _ :: y :: ys => LastRepeated (y :: ys)

def tailMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, 1 => p * p
  | p, r + 2 => p * tailMinimum (p + 2) (r + 1)

theorem tailMinimum_mono {p q : ℕ} (h : p ≤ q) (r : ℕ) :
    tailMinimum p r ≤ tailMinimum q r := by
  induction r using Nat.twoStepInduction generalizing p q with
  | zero => simp [tailMinimum]
  | one => exact Nat.mul_le_mul h h
  | more r ih₁ ih₂ =>
    exact Nat.mul_le_mul h (ih₂ (by omega))

theorem tailMinimum_le_number {p : ℕ} {xs : Coordinates}
    (h : TailFits p xs) (rep : LastRepeated xs) : tailMinimum p xs.length ≤ number xs := by
  induction xs generalizing p with
  | nil => simp [tailMinimum,number]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,hq,hprime,hodd,he,ht⟩ := h
    cases xs with
    | nil =>
      have hx : p^2 ≤ q^e :=
        (Nat.pow_le_pow_left hpq 2).trans (Nat.pow_le_pow_right (by omega) rep)
      simpa [tailMinimum, number, pow_two] using hx
    | cons y ys =>
      have first : p ≤ q^e := hpq.trans (Nat.le_self_pow he.ne' q)
      have rest := (tailMinimum_mono (p:=p+2) (q:=q+2) (by omega) (y::ys).length).trans (ih ht rep)
      exact Nat.mul_le_mul first rest

def tailNum : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,r+1 => p*tailNum (p+2) r

def tailDen : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,r+1 => (p-1)*tailDen (p+2) r

theorem tailDen_pos {p : ℕ} (hp : 1<p) (r : ℕ) : 0<tailDen p r := by
  induction r generalizing p with
  | zero => simp [tailDen]
  | succ r ih => exact Nat.mul_pos (by omega) (ih (by omega))

theorem tailUpper_eq {p : ℕ} (hp : 1<p) (r : ℕ) :
    tailUpper p r = (tailNum p r:ℚ)/(tailDen p r:ℚ) := by
  induction r generalizing p with
  | zero => simp [tailUpper,tailNum,tailDen]
  | succ r ih =>
    rw [tailUpper,ih (by omega)]
    simp only [limitingIndex,tailNum,tailDen,Nat.cast_mul,Nat.cast_sub (by omega : 1≤p),Nat.cast_one,
      div_mul_div_comm]

theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))
def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (fun p => (p, n.factorization p))

theorem mem_primeCoordinates {n p a : ℕ} :
    (p, a) ∈ primeCoordinates n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [primeCoordinates, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

theorem primeCoordinates_pairwise (n : ℕ) :
    (primeCoordinates n).Pairwise (fun x y => x.1 < y.1) := by
  simpa only [primeCoordinates, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

theorem primeCoordinates_length (n : ℕ) :
    (primeCoordinates n).length = n.primeFactors.card := by
  simp [primeCoordinates, Finset.length_sort]

theorem primeCoordinates_prime_pos {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mem_primeCoordinates.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

theorem primeCoordinates_odd {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1)

theorem primeCoordinates_prod_map (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((primeCoordinates n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [primeCoordinates, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

theorem primeCoordinates_prod {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => x.1 ^ x.2)).prod = n := by
  rw [primeCoordinates_prod_map]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

theorem primeCoordinates_three {n : ℕ} (hodd : Odd n) (hthree : 3 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, n.factorization 3) :: xs ∧
      ∀ x ∈ xs, 5 ≤ x.1 := by
  have hp : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, hthree, hodd.pos.ne'⟩
  let tail := n.primeFactors.erase 3
  have htail (p : ℕ) (hp' : p ∈ tail) : 5 ≤ p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp'
    have hmin := (Nat.prime_of_mem_primeFactors hmem).one_lt
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)
    omega
  have hlo : ∀ p ∈ tail, 3 ≤ p := fun p hp' => (show 3 ≤ 5 by decide).trans (htail p hp')
  have hn3 : 3 ∉ tail := Finset.notMem_erase _ _
  refine ⟨tail.sort.map (fun p => (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp, Finset.sort_insert (· ≤ ·) hlo hn3]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact htail p ((Finset.mem_sort (· ≤ ·)).mp hp)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem lastRepeated_of_max {xs : Coordinates} {q e : ℕ}
    (ho : xs.Pairwise (fun x y => x.1<y.1)) (mem : (q,e)∈xs)
    (max : ∀ x∈xs, x.1≤q) (rep : 2≤e) : LastRepeated xs := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    cases xs with
    | nil =>
      have h : (q,e)=x := by simpa using mem
      simpa [LastRepeated,←h] using rep
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp ho
      have rest : (q,e)∈y::ys := by
        rcases List.mem_cons.mp mem with eq|h
        · have a := head y (by simp)
          have b := max y (by simp)
          rw [←eq] at a
          omega
        · exact h
      exact ih tail rest (fun z hz => max z (by simp [hz]))

theorem powerSum_succ_mul (p e : ℕ) : powerSum p (e+1)=p*powerSum p e+1 := by
  induction e with
  | zero => simp [powerSum,Nat.add_comm]
  | succ e ih =>
    calc
      powerSum p (e+1+1)=powerSum p (e+1)+p^(e+1+1) := rfl
      _=p*powerSum p e+1+p^(e+1)*p := by rw [ih,pow_succ]
      _=p*(powerSum p e+p^(e+1))+1 := by ring
      _=p*powerSum p (e+1)+1 := rfl

def multiplier (n m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if m%n = 0 then 1 else
    let u := multiplier (m%n) n k
    m - m*u/n

def sieve (m s z : ℕ) (next : ℕ → ℕ → ℕ → Bool) : Bool :=
  decide (¬ Nat.gcd (2*m) s ∣ z) ||
  (let c := multiplier (2*m) s 105
   let a := (c*(2*m))%s
   let b := (c*z)%s
   decide (0 < a ∧ 0 < b) && next a b ((a*(10^21/m)+b)/s))


def powLoop (p cap : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k+1, m, s, s₀ =>
    let x := m*p
    let y := s*p+s₀
    decide (cap ≤ x) || (f x y && powLoop p cap f k x y s₀)

def powers (p cap m s : ℕ) (f : ℕ → ℕ → Bool) : Bool := powLoop p cap f 30 m s s

def ceiling (m u : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if m*(i*u)^(i+2) < 10^21 then (i+1)*u else ceiling m u i

def rough (p : ℕ) : Bool :=
  if p ≤ 101 then decide (Nat.gcd p 210 = 1) else decide (Nat.gcd p (Nat.factorial 101) = 1)

def testRange (lo hi : ℕ) (f : ℕ → Bool) := (List.range (hi-lo)).all fun i => f (lo+i)

def noSuffix (s lo a b top : ℕ) : Bool :=
  decide (top ≤ 4) && (List.range top).all fun j =>
    let y := (s*(j+1)-b)/a
    decide (y < lo^3 ∨ Nat.gcd y (min (lo-1) 101).factorial ≠ 1)

def step (z : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q m s : ℕ) : Bool :=
  decide (10^21 ≤ m*q^2 ∨ 2*m ≤ s) ||
  (let a := s/(2*m-s)+1
   let lo := max q a
   (decide (a < q) || !(rough a) || powers a (10^21) m s (fun x y => decide (y ≠ 2*x+z))) &&
   (decide (10^21 ≤ m*lo^3) || sieve m s z (noSuffix s lo) ||
    testRange lo (ceiling m (a+1) 12) fun t =>
      !(rough t) || powers t ((10^21-1)/t^2+1) m s (next (t+2))))

def walk (z : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | k+1, q, m, s => step z (walk z k) q m s

structure Case where
  d : ℕ
  p : ℕ
  q : ℕ
  r : ℕ
  gaps : List ℕ

def bootstrap : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    decide (140000000 ≤ m ∨ 2*m ≤ s) ||
    (decide (9009 ≤ m ∧ s+88 ≤ 2*m ∧ (4200000 ≤ m ∨ s+528 ≤ 2*m)) &&
     (List.range (140000000/m+1-b)).all fun j =>
       let t := b+j
       !(rough t) || powers t 140000000 m s (bootstrap i (t+2)))

def startNum (d h : ℕ) := if d=1 then 3*11^h else 9

def startSum (d h : ℕ) := if d=1 then 4*powerSum 11 h else 13

def startCases (d cap : ℕ) (f : ℕ → ℕ → Bool) :=
  if d=1 then powers 11 cap 3 4 f else f 9 13

def Case.core (C : Case) := if C.d=1 then [11,C.p,C.q,C.r] else [C.p,C.q,C.r]

def scan (C : Case) :=
  let cap := (10^21-1)/(C.r^2)+1
  startCases C.d cap fun m s =>
  powers C.p cap m s fun m s =>
  powers C.q cap m s fun m s =>
  powers C.r cap m s fun m s =>
    let zs := C.gaps.filter (fun z => s%4 != 0 || z%4 == 2)
    let a := (2*m-s)*(C.r+2)/(2*m)
    decide (12 ≤ a ∨ 10^21 ≤ m*(C.r+2)^(a+2)) ||
      (bootstrap 5 (C.r+2) m s &&
       (zs.all fun z => decide (¬Nat.gcd (2*m) s ∣ z) || walk z 12 (C.r+2) m s))

theorem sieve_sound {m s z y : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (ob : sieve m s z next = true)
    (hm : 0 < m) (hs : 0 < s) (lt : m*y < 10^21) (dv : s ∣ 2*(m*y)+z) :
    ∃ a b top j : ℕ, next a b top = true ∧ j < top ∧ (s*(j+1)-b)/a = y := by
  simp only [sieve,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ob
  rcases ob with bad|⟨⟨ap,bp⟩,rest⟩
  · exfalso
    apply bad
    have aux := (Nat.gcd_dvd_right (2*m) s).trans dv
    rw [← mul_assoc 2] at aux
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left (2*m) s) y)).mpr aux
  let c := multiplier (2*m) s 105
  let a := (c*(2*m))%s
  let b := (c*z)%s
  change 0 < a at ap
  change 0 < b at bp
  have hm' : s ∣ a*y+b := by
    have h := dvd_mul_of_dvd_right dv c
    rw [Nat.dvd_iff_mod_eq_zero,mul_add,← mul_assoc 2,← mul_assoc c, Nat.add_mod,
      Nat.mul_mod (c*(2*m)), Nat.mul_mod_mod, Nat.mod_add_mod] at h
    rw [Nat.dvd_iff_mod_eq_zero]
    exact h
  obtain ⟨j,ej⟩ := hm'
  have xu : y ≤ 10^21/m := (Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; exact lt.le)
  have jl : 1 ≤ j := by by_contra! hj; rw [show j=0 by omega,mul_zero] at ej; omega
  have ju : j ≤ (a*(10^21/m)+b)/s := (Nat.le_div_iff_mul_le hs).mpr (by
    rw [mul_comm,← ej]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ xu) _)
  refine ⟨a,b,(a*(10^21/m)+b)/s,j-1,rest,by omega,?_⟩
  rw [show j-1+1=j by omega,← ej, Nat.add_sub_cancel,Nat.mul_div_cancel_left _ ap]

theorem sPos {p : ℕ} (hp : 0 < p) (e : ℕ) : 0 < powerSum p e := by
  cases e with
  | zero => simp [powerSum]
  | succ e => rw [powerSum]; exact Nat.add_pos_right _ (pow_pos hp _)
theorem pow_le_sum (p e : ℕ) : p^e ≤ powerSum p e := by
  cases e with
  | zero => exact le_rfl
  | succ e => exact Nat.le_add_left ..

theorem tail_pos {b : ℕ} {xs : Coordinates} (fit : TailFits b xs) : 0 < number xs := by
  induction xs generalizing b with
  | nil => exact Nat.zero_lt_one
  | cons x xs ih =>
    obtain ⟨p,e⟩ := x
    exact Nat.mul_pos (pow_pos fit.2.2.1.pos _) (ih fit.2.2.2.2.2)

theorem sum_large (xs : Coordinates) : number xs ≤ divisorSum xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact Nat.mul_le_mul (pow_le_sum x.1 x.2) ih

theorem strict_sum {p e b : ℕ} {xs : Coordinates} (fit : TailFits b ((p,e)::xs)) :
    number ((p,e)::xs) < divisorSum ((p,e)::xs) := by
  obtain ⟨_,_,pr,_,ep,tl⟩ := fit
  cases e with
  | zero => omega
  | succ e =>
    have lt : p^(e+1) < powerSum p (e+1) := Nat.lt_add_of_pos_left (sPos pr.pos e)
    exact (Nat.mul_lt_mul_of_pos_right lt (tail_pos tl)).trans_le
      (Nat.mul_le_mul_left _ (sum_large xs))

/-- Compare each geometric factor with p/(p-1), then sum the losses. -/
theorem slope {p : ℕ} {xs : Coordinates} (fit : TailFits p xs) :
    p*divisorSum xs ≤ p*number xs + xs.length*divisorSum xs := by
  induction xs generalizing p with
  | nil => simp [number, divisorSum]
  | cons x xs ih =>
    obtain ⟨t,e⟩ := x
    obtain ⟨pt,_,_,_,_,tl⟩ := fit
    have h : p * powerSum t e ≤ p*t^e + powerSum t e := by
      have eq := powerSum_succ_mul t e
      rw [powerSum,pow_succ] at eq
      obtain ⟨k,ek⟩ := Nat.exists_eq_add_of_le pt
      nlinarith only [eq, Nat.mul_le_mul_left k (pow_le_sum t e),
        congrArg (fun v => v * powerSum t e) ek,congrArg (fun v => v * t^e) ek]
    have ht : p*divisorSum xs ≤ p*number xs + xs.length*divisorSum xs := by
      have sub : TailFits p xs := by
        cases xs with
        | nil => trivial
        | cons x xs => obtain ⟨u,f⟩ := x; exact ⟨by have := tl.1; omega,tl.2⟩
      exact ih sub
    change p*(powerSum t e*divisorSum xs) ≤ p*(t^e*number xs) + (xs.length+1)*(powerSum t e*divisorSum xs)
    nlinarith only [Nat.mul_le_mul_right (divisorSum xs) h, Nat.mul_le_mul_left (t^e) ht,
      Nat.mul_le_mul_right (xs.length*divisorSum xs) (pow_le_sum t e)]

theorem next_bound {m s b t e : ℕ} {xs : Coordinates}
    (fit : TailFits b ((t,e)::xs)) (defic : s < 2*m)
    (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs)) :
    (2*m-s)*t < 2*m*(xs.length+1) := by
  have r := slope (p:=t) (xs:=(t,e)::xs) ⟨le_rfl,fit.2⟩
  rw [List.length_cons] at r
  have h := Nat.mul_lt_mul_of_pos_left ab fit.2.2.1.pos
  have hs := Nat.mul_le_mul_left (2*m) r
  suffices hb : (2*m-s)*t*divisorSum ((t,e)::xs)<2*m*(xs.length+1)*divisorSum ((t,e)::xs) from
    Nat.lt_of_mul_lt_mul_right hb
  nlinarith only [h,hs,congrArg (fun x => x*t*divisorSum ((t,e)::xs)) (Nat.sub_add_cancel defic.le)]

theorem pow_loop {k p cap s₀ m₀ d e : ℕ} {f : ℕ → ℕ → Bool}
    (hp : 1 ≤ p) (low : d<e) (hi : e≤d+k) (bound : m₀*p^e < cap)
    (ok : powLoop p cap f k (m₀*p^d) (s₀*powerSum p d) s₀ = true) :
    f (m₀*p^e) (s₀*powerSum p e) = true := by
  induction k generalizing d with
  | zero => omega
  | succ k ih =>
    have lt : m₀*p^(d+1) < cap :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp low)).trans_lt bound
    rw [powLoop, mul_assoc m₀, ← pow_succ, show s₀*powerSum p d*p+s₀ = s₀*powerSum p (d+1) by
      rw [powerSum_succ_mul]; ring] at ok
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,not_le.mpr lt,false_or] at ok
    rcases (show d+1≤e from low).eq_or_lt with h|h
    · simpa only [h] using ok.1
    · exact ih h (by omega) ok.2

theorem powers_sound {p cap m s e : ℕ} {f : ℕ → ℕ → Bool}
    (hp : 5≤p) (ep : 0<e) (mp : 0 < m) (capH : cap≤10^21) (ub : m*p^e<cap)
    (ok : powers p cap m s f = true) : f (m*p^e) (s*powerSum p e) = true := by
  have eu : e ≤ 30 := by
    by_contra! bad
    have lt : 5^31 ≤ m*p^e := (Nat.pow_le_pow_left hp _).trans
      ((Nat.pow_le_pow_right (by omega : 0<p) bad).trans (Nat.le_mul_of_pos_left _ mp))
    exact (by decide : ¬5^31<10^21) (lt.trans_lt (ub.trans_le capH))
  apply pow_loop (k:=30) (d:=0) (f:=f) (by omega) ep eu ub
  simpa [powers, powerSum] using ok

theorem rough_sound {p : ℕ} (hp : p.Prime) (lb : 7 < p) : rough p = true := by
  unfold rough
  split <;> simp only [decide_eq_true_eq,hp.coprime_iff_not_dvd]
  · have dv : 210 ∣ Nat.factorial 7 := by decide
    exact fun h => (not_le.mpr lb) (hp.dvd_factorial.mp (h.trans dv))
  · exact fun h => by have := hp.dvd_factorial.mp h; omega

theorem ceiling_bound {t m u l k : ℕ} (lk : l≤k)
    (size : m*t^(l+1)<10^21) (lt : t<l*u) : t<ceiling m u k := by
  induction k generalizing l with
  | zero => simp only [show l=0 by omega,zero_mul] at lt;omega
  | succ k ih =>
    rw [ceiling]
    split
    · exact lt.trans_le (Nat.mul_le_mul_right u lk)
    · rename_i bad
      by_cases h : l≤k
      · exact ih h size lt
      have eq : l=k+1 := by omega
      subst l
      have hl : t<k*u := by
        by_contra! h
        exact bad ((Nat.mul_le_mul_left m (Nat.pow_le_pow_left h _)).trans_lt size)
      apply ih (l:=k) le_rfl _ hl
      rcases Nat.eq_zero_or_pos t with rfl|tp
      · simp
      exact (Nat.mul_le_mul_left m (Nat.pow_le_pow_right tp (Nat.le_succ _))).trans_lt size

theorem power_lower {p e b : ℕ} {xs : Coordinates}
    (fit : TailFits b ((p,e+1)::xs)) (rep : LastRepeated ((p,e+1)::xs)) :
    (p+1)*p^e*number xs < divisorSum ((p,e+1)::xs) := by
  change _ < powerSum p (e+1)*divisorSum xs
  have le : (p+1)*p^e ≤ powerSum p (e+1) := by
    rw [powerSum, pow_succ];nlinarith only [pow_le_sum p e]
  cases xs with
  | nil =>
    have ep : 2 ≤ e+1 := rep
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e≠0)
    simp only [number,divisorSum,List.map_nil,List.prod_nil,mul_one]
    rw [Nat.succ_eq_add_one d,powerSum,powerSum,pow_succ p (d+1)]
    nlinarith only [sPos fit.2.2.1.pos d]
  | cons x xs =>
    obtain ⟨q,f⟩ := x
    exact (Nat.mul_lt_mul_of_pos_left (strict_sum fit.2.2.2.2.2) (by have := fit.2.2.1.pos; positivity : 0<(p+1)*p^e)).trans_le (Nat.mul_le_mul_right _ le)

theorem first_lower {p e b s m z : ℕ} {xs : Coordinates}
    (fit : TailFits b ((p,e+1)::xs)) (rep : LastRepeated ((p,e+1)::xs))
    (sz : z<s) (eq : s*divisorSum ((p,e+1)::xs) = 2*(m*number ((p,e+1)::xs))+z) :
    s<2*m ∧ s/(2*m-s)+1≤p := by
  have lower := Nat.mul_le_mul_left s (Nat.succ_le_of_lt (power_lower fit rep))
  rw [eq,Nat.succ_eq_add_one,mul_add,mul_one, number_cons] at lower
  dsimp only at lower
  have pl : s*(p+1)<2*m*p := by
    by_contra! bad
    have v := Nat.mul_le_mul_right (p^e*number xs) bad
    rw [pow_succ] at lower
    nlinarith only [lower,sz,v]
  have lt : s<2*m := by nlinarith only [pl, Nat.zero_le s]
  refine ⟨lt, (Nat.div_lt_iff_lt_mul (by omega : 0<2*m-s)).mpr ?_⟩
  nlinarith only [pl, congrArg (fun x => p*x) (Nat.sub_add_cancel lt.le)]

theorem power_min {b p e : ℕ} {xs : Coordinates}
    (fit : TailFits b ((p,e)::xs)) (rep : LastRepeated ((p,e)::xs)) :
    p^(xs.length+2) ≤ number ((p,e)::xs) := by
  induction xs generalizing b p e with
  | nil => simpa [number] using Nat.pow_le_pow_right fit.2.2.1.pos (show 2≤e from rep)
  | cons x xs ih =>
    obtain ⟨t,k⟩ := x
    have ht := fit.2.2.2.2.2
    have tb := ht.1
    rw [List.length_cons,show xs.length+1+2=xs.length+2+1 by omega,pow_succ']
    exact Nat.mul_le_mul (Nat.le_self_pow fit.2.2.2.2.1.ne' p)
      ((Nat.pow_le_pow_left (by omega : p≤t) _).trans (ih ht rep))

theorem single_upper {m s t b e r : ℕ} {xs : Coordinates}
    (fit : TailFits b ((t,e)::xs)) (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs))
    (df : s<2*m) (er : r=xs.length+1) : t < r*(s/(2*m-s)+1+1) ∧ (r=1 → t ≤ s / (2*m-s)+1) := by
  have bound := next_bound fit df ab
  rw [←er] at bound
  have dp : 0<2*m-s := by omega
  have v : s < (s/(2*m-s)+1)*(2*m-s) := (Nat.div_lt_iff_lt_mul dp).mp (by omega)
  have q : 2*m < (s/(2*m-s)+1+1)*(2*m-s) := by rw [add_mul,one_mul];omega
  have u := bound.trans (Nat.mul_lt_mul_of_pos_right q (by omega : 0<r))
  have l : t < r*(s/(2*m-s)+1+1) := by
    have e : (s/(2*m-s)+1+1)*(2*m-s)*r=(2*m-s)*(r*(s/(2*m-s)+1+1)) := by ring
    rw [e] at u
    exact Nat.lt_of_mul_lt_mul_left u
  exact ⟨l,fun hr => by rw [hr,one_mul] at l;omega⟩

theorem range_sound {lo hi t : ℕ} {f : ℕ → Bool} (ok : testRange lo hi f = true)
    (lb : lo ≤ t) (ub : t < hi) : f t = true := by
  have h := List.all_eq_true.mp ok (t-lo) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le lb] using h

theorem coprime_suffix {b d : ℕ} {xs : Coordinates} (fit : TailFits b xs) (lt : d < b) :
    (number xs).Coprime d.factorial := by
  induction xs generalizing b with
  | nil => simp [number]
  | cons x xs ih =>
    obtain ⟨t,e⟩ := x
    obtain ⟨bt,_,tp,_,_,tl⟩ := fit
    have cp := tp.coprime_iff_not_dvd.mpr (fun dv : t ∣ d.factorial => (lt.trans_le bt).not_ge (tp.dvd_factorial.mp dv))
    rw [number_cons]
    exact (cp.pow_left _).mul_left (ih tl (by omega))

theorem walk_sound {z k b m s t e : ℕ} {xs : Coordinates}
    (ok : walk z k b m s = true) (lb : 7<b) (mp : 0 < m) (sz : z<s) (zp : 0<z)
    (fit : TailFits b ((t,e)::xs)) (rep : LastRepeated ((t,e)::xs))
    (len : xs.length+1≤12) (fuel : xs.length+1≤k)
    (lt : m*number ((t,e)::xs)<10^21)
    (eq : s*divisorSum ((t,e)::xs) = 2*(m*number ((t,e)::xs))+z) : False := by
  induction k generalizing b m s t e xs with
  | zero => omega
  | succ k ih =>
    have ep := fit.2.2.2.2.1
    have tp := fit.2.2.1.pos
    have bt := fit.1
    have tl := fit.2.2.2.2.2
    have minpow := power_min fit rep
    have ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs) := by omega
    have lo : b^2≤number ((t,e)::xs) := (Nat.pow_le_pow_left bt _).trans
      ((Nat.pow_le_pow_right tp (by omega : 2≤xs.length+2)).trans minpow)
    have cap := (Nat.mul_le_mul_left m lo).trans_lt lt
    obtain ⟨df,low⟩ : s<2*m ∧ s/(2*m-s)+1≤t := by
      cases e with
      | zero => omega
      | succ e => exact first_lower fit rep sz eq
    have us := single_upper fit ab df (r:=xs.length+1) rfl
    simp only [walk,step,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases ok with (bad|bad)|⟨single,many⟩
    · omega
    · omega
    cases xs with
    | nil =>
      have t' : s/(2*m-s)+1=t := le_antisymm low (us.2 rfl)
      rw [t'] at single
      rcases single with (bad|bad)|single
      · omega
      · simp only [rough_sound fit.2.2.1 (by omega)] at bad; contradiction
      have h := powers_sound (by omega) ep mp le_rfl (by simpa [number] using lt) single
      simp only [decide_eq_true_eq] at h
      exact h (by simpa [divisorSum,number] using eq)
    | cons x xs =>
      obtain ⟨p,j⟩ := x
      simp only [List.length_cons] at minpow len fuel us
      have ll : max b (s/(2*m-s)+1) ≤ t := max_le bt low
      have powlim : m*t^(xs.length+1+2)<10^21 := (Nat.mul_le_mul_left _ minpow).trans_lt lt
      have cube := (Nat.mul_le_mul_left m ((Nat.pow_le_pow_left ll 3).trans
        (Nat.pow_le_pow_right tp (by omega : 3≤xs.length+1+2)))).trans_lt powlim
      rcases many with (bad|inv)|ok
      · omega
      · obtain ⟨a,c,top,v,h,hv,he⟩ := sieve_sound inv mp (by omega) lt (dvd_of_mul_right_eq _ eq)
        simp only [noSuffix,Bool.and_eq_true] at h
        have w := List.all_eq_true.mp h.2 v (List.mem_range.mpr hv)
        simp only [decide_eq_true_eq,he] at w
        have low3 : (max b (s/(2*m-s)+1))^3 ≤ number ((t,e)::(p,j)::xs) :=
          (Nat.pow_le_pow_left ll 3).trans ((Nat.pow_le_pow_right tp (by omega : 3≤xs.length+1+2)).trans minpow)
        exact (w.resolve_left low3.not_gt) (coprime_suffix (b:=t) ⟨le_refl _,fit.2⟩ (by omega))
      have up := ceiling_bound len powlim us.1
      have next := range_sound ok ll up
      simp only [Bool.or_eq_true,rough_sound fit.2.2.1 (by omega)] at next
      replace next := next.resolve_left (by decide)
      have t2 := pow_pos tp 2
      have limit : (10^21-1)/t^2+1 ≤ 10^21 := by have := Nat.div_le_self (10^21-1) (t^2);omega
      have lt' : m*t^e*number ((p,j)::xs)<10^21 := by simpa only [number_cons,mul_assoc] using lt
      have pt := tl.1
      have power : t^2 ≤ number ((p,j)::xs) := (Nat.pow_le_pow_left (by omega : t≤p) _).trans
        ((Nat.pow_le_pow_right tl.2.2.1.pos (by omega : 2≤xs.length+2)).trans (power_min tl rep))
      have l : m*t^e<(10^21-1)/t^2+1 := by
        apply Nat.lt_succ_of_le
        apply (Nat.le_div_iff_mul_le t2).mpr
        have := (Nat.mul_le_mul_left (m*t^e) power).trans_lt lt'
        omega
      have child := powers_sound (by omega) ep mp limit l next
      exact ih child (by omega) (Nat.mul_pos mp (pow_pos tp _))
        (sz.trans_le (Nat.le_mul_of_pos_right _ (sPos tp e))) tl rep (by omega) (by omega) lt'
        (by simpa only [number,divisorSum,List.map_cons,List.prod_cons,mul_assoc] using eq)

/-- The prefix has exactly this divisor sum and contains only primes below b. -/
structure Prefix (b m s : ℕ) : Prop where
  eq : s = ∑ d ∈ m.divisors, d
  lt : ∀ t : ℕ, t.Prime → t ∣ m → t<b

theorem Prefix.extend {m s b p j : ℕ} (h : Prefix b m s) (bp : b≤p) (hp : p.Prime) :
    Prefix (p+2) (m*p^j) (s*powerSum p j) := by
  have cp : m.Coprime (p^j) := (hp.coprime_iff_not_dvd.mpr (fun d => (not_lt.mpr bp) (h.lt _ hp d))).symm.pow_right _
  constructor
  · rw [cp.sum_divisors_mul,h.eq, ← ArithmeticFunction.sigma_one_apply (p^j),
      ArithmeticFunction.sigma_one_apply_prime_pow hp,powerSum_eq_sum]
  · intro t tp dv
    rcases tp.dvd_mul.mp dv with d|d
    · have := h.lt _ tp d; omega
    · have := (Nat.prime_dvd_prime_iff_eq tp hp).mp (tp.dvd_of_dvd_pow d);omega

theorem Prefix.small {m s b n : ℕ} (h : Prefix b m s)
    (prim : ∀ d∈n.properDivisors,d.Deficient) (dv : m ∣ n) (lt : m<n) : s<2*m := by
  have defic := prim m (Nat.mem_properDivisors.mpr ⟨dv,lt⟩)
  rw [h.eq,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at defic
  omega
theorem bootstrap_bound {b m s i : ℕ} (ok : bootstrap i b m s = true) (df : s<2*m)
    (h : m<140000000) : 9009 ≤ m ∧ s+88≤2*m ∧ (4200000 ≤ m ∨ s+528 ≤ 2*m) := by
  cases i with
  | zero => simp [bootstrap] at ok
  | succ i =>
    simp only [bootstrap,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact (ok.resolve_left (by omega)).1

theorem bootstrap_extend {b m s i t e : ℕ} (ok : bootstrap i b m s = true) (df : s<2*m)
    (h : m<140000000) (mp : 0 < m) (tlo : b≤t) (prime : t.Prime) (ep : 0<e) (tp : 7<t)
    (le : m*t^e<140000000) : bootstrap (i-1) (t+2) (m*t^e) (s*powerSum t e) = true := by
  cases i with
  | zero => simp [bootstrap] at ok
  | succ i =>
    simp only [bootstrap,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    have ub : t≤140000000/m := (Nat.le_div_iff_mul_le mp).mpr (by
      rw [mul_comm]; exact (Nat.mul_le_mul_left _ (Nat.le_self_pow ep.ne' t)).trans le.le)
    have v := List.all_eq_true.mp (ok.resolve_left (by omega)).2 (t-b) (List.mem_range.mpr (by omega))
    simp only [Nat.add_sub_of_le tlo,Bool.or_eq_true] at v
    have nt : ¬(!rough t) = true := by rw [rough_sound prime tp];decide
    exact powers_sound (by omega) ep mp (by decide) le (v.resolve_left nt)
def Case.base (C : Case) := startNum C.d 1*C.p*C.q*C.r

def Covers (C : Case) (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, z ≤ n → z ∉ C.gaps → ∃ T ⊆ A, ∑ x ∈ T, x = z

def Scaled (C : Case) (m : ℕ) := ∃ n : ℕ, m ≤ 4*n ∧ Covers C m.properDivisors n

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

private def grow (g m t : ℕ) : ℕ → ℕ → List ℕ → Bool
  | n, _, [] => decide (t ≤ n)
  | n, prev, d :: L => decide (prev < d ∧ d ∣ m ∧ d < m ∧ d+g ≤ n) && grow g m t (n+d) d L

private theorem enlarge {C : Case} {g : ℕ} (gb : ∀ z ∈ C.gaps, z ≤ g) {n m t last : ℕ} {S : Finset ℕ} {L : List ℕ}
    (sub : S ⊆ m.properDivisors) (ub : ∀ x ∈ S, x ≤ last)
    (cov : Covers C S n) (h : grow g m t n last L = true) : Covers C m.properDivisors t := by
  induction L generalizing n last S with
  | nil =>
    simp only [grow,decide_eq_true_eq] at h
    intro z hz ok
    obtain ⟨T,ht,e⟩ := cov z (hz.trans h) ok
    exact ⟨T,ht.trans sub,e⟩
  | cons a L ih =>
    simp only [grow,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨la,dv,lt,gap⟩,h⟩ := h
    have add : insert a S ⊆ m.properDivisors := insert_subset (Nat.mem_properDivisors.mpr ⟨dv,lt⟩) sub
    refine ih add ?_ ?_ h
    · intro x hx
      rcases mem_insert.mp hx with rfl|hm
      · exact le_rfl
      · exact (ub x hm).trans la.le
    · intro z hz ok
      by_cases hz₀ : z ≤ n
      · obtain ⟨T,ht,e⟩ := cov z hz₀ ok
        exact ⟨T,ht.trans (subset_insert ..),e⟩
      obtain ⟨T,ht,e⟩ := cov (z-a) (by omega) (fun hz => by have := gb _ hz; omega)
      refine ⟨insert a T,insert_subset_insert _ ht,?_⟩
      rw [sum_insert (fun hh => (not_le.mpr la) (ub _ (ht hh))),e]; omega

private def bank (B : List ℕ) (p : ℕ) := B.filter (fun d => decide (¬p ∣ d))

private def bankOK (B : List ℕ) (m p : ℕ) :=
  (bank B p).Nodup ∧ (∀ d ∈ bank B p, d ∣ m ∧ d < m ∧ ¬p ∣ d) ∧
  ∀ r ∈ List.range p, ∃ j ∈ List.range 9, possible (bank B p) (r+j*p) = true

private instance (B : List ℕ) (m p : ℕ) : Decidable (bankOK B m p) := by
  unfold bankOK; infer_instance

structure Seeded (C : Case) : Prop where
  lower : 7 ≤ C.p ∧ 11 ≤ C.q ∧ 13 ≤ C.r
  small : ∀ z ∈ C.gaps, z ≤ 325
  safe : ∀ z ∈ C.gaps, ∀ p ∈ C.core, 4*((z+9)*p) ≤ C.base
  tiny : ∀ z ∈ C.gaps, z < 11*(C.r+2)
  sparse : ∀ z ∈ C.gaps, ∃ i ∈ List.range 8, z+i ∉ C.gaps
  seed : Scaled C C.base
  bank : ∃ B, ∀ p ∈ C.core, 40*p ≤ C.base ∧ bankOK B C.base p

private def seedCheck (C : Case) (g k n last : ℕ) (L D : List ℕ) : Prop :=
  (7 ≤ C.p ∧ 11 ≤ C.q ∧ 13 ≤ C.r) ∧ g ≤ 325 ∧ (∀ z ∈ C.gaps, z ≤ g) ∧
  (∀ z ∈ C.gaps, ∀ p ∈ C.core, 4*((z+9)*p) ≤ C.base) ∧
  (∀ z ∈ C.gaps, z < 11*(C.r+2)) ∧ (∀ z ∈ C.gaps, ∃ i ∈ List.range 8, z+i ∉ C.gaps) ∧
  L.Nodup ∧ (∀ d ∈ L, d ∣ C.base ∧ d < C.base ∧ d ≤ last) ∧
  (List.range (k+1)).all (fun z => decide (z ∈ C.gaps) || possible L z) = true ∧
  grow g C.base n k last D = true ∧ C.base ≤ 4*n ∧
  ∀ p ∈ C.core, 40*p ≤ C.base ∧ bankOK ((L++D).take 11) C.base p

private instance (C : Case) (g k n last : ℕ) (L D : List ℕ) :
    Decidable (seedCheck C g k n last L D) := by unfold seedCheck; infer_instance

private theorem start {C : Case} {g k n last : ℕ} {L D : List ℕ}
    (check : seedCheck C g k n last L D) : Seeded C := by
  obtain ⟨low,gg,gb,safe,tiny,sparse,nd,h,ok,cert,le,bank⟩ := check
  have init : Covers C L.toFinset k := by
    intro z hz s
    have a := List.all_eq_true.mp ok z (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true,decide_eq_true_eq] at a
    exact possible_sound nd (a.resolve_left s)
  refine ⟨low,fun z hz => (gb z hz).trans gg,safe,tiny,sparse,⟨n,le,enlarge gb ?_ ?_ init cert⟩,⟨_,bank⟩⟩
  · intro d hd
    obtain ⟨a,b,_⟩ := h _ (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨a,b⟩
  · exact fun d hd => (h d (List.mem_toFinset.mp hd)).2.2

def Reserve (C : Case) (B p : ℕ) : Prop :=
  ∀ z : ℕ, B ≤ 4*z → ∃ v : ℕ, v ≤ z/p ∧ z/p-v ∉ C.gaps ∧
    ∃ T ⊆ B.properDivisors, (∀ d ∈ T, ¬p ∣ d) ∧ ∑ d ∈ T, d = z%p+v*p

private theorem small_reserve {C : Case} {p : ℕ} (hm : Seeded C) (hp : p.Prime)
    (mem : p ∈ C.core) : Reserve C C.base p := by
  intro z le
  obtain ⟨B,bb⟩ := hm.bank
  obtain ⟨low,nd,facts,sh⟩ := bb p mem
  have ub : 10≤z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  obtain ⟨v,hv,c⟩ := sh (z%p) (List.mem_range.mpr (Nat.mod_lt _ hp.pos))
  obtain ⟨T,hT,eT⟩ := possible_sound nd c
  have := List.mem_range.mp hv
  refine ⟨v,by omega,?_,T,?_,?_,eT⟩
  · intro h
    have w := hm.safe _ h p mem
    have x : z/p-v+9 ≤ z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
    omega
  · intro d hd
    obtain ⟨a,b,_⟩ := facts d (List.mem_toFinset.mp (hT hd))
    exact Nat.mem_properDivisors.mpr ⟨a,b⟩
  · exact fun d hd dv => (facts d (List.mem_toFinset.mp (hT hd))).2.2 dv

private theorem reserve_at {C : Case} {p B a : ℕ} (hm : Seeded C) (sc : Scaled C B)
    (hp : p.Prime) (size : 4*((a+8)*p) ≤ B) (nd : ¬p ∣ B)
    (tiny : ∀ z ∈ C.gaps, z < a*p) : Reserve C B p := by
  intro z le
  have ub : a+8 ≤ z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  obtain ⟨i,ii,out⟩ : ∃ i ∈ List.range 8, z/p-(a+7)+i ∉ C.gaps := by
    by_cases h : z/p-(a+7) ∈ C.gaps
    · exact hm.sparse _ h
    · exact ⟨0,by decide,h⟩
  have := List.mem_range.mp ii
  have vmin := Nat.mul_le_mul_right p (show a≤a+7-i by omega)
  have vmax := Nat.mul_le_mul_right p (show a+7-i≤a+7 by omega)
  have rem := Nat.mod_lt z hp.pos
  obtain ⟨n,hi,cov⟩ := sc
  have sz : a*p+8*p ≤ n := by rw [add_mul] at size;omega
  rw [add_mul] at vmax
  obtain ⟨T,sub,eq⟩ := cov (z%p+(a+7-i)*p) (by omega) (fun h => by have := tiny _ h;omega)
  refine ⟨a+7-i,by omega,?_,T,sub,?_,eq⟩
  · rwa [show z/p-(a+7-i)=z/p-(a+7)+i by omega]
  · exact fun d hd dv => nd (dv.trans (Nat.mem_properDivisors.mp (sub hd)).1)

private theorem large_reserve {C : Case} {p B : ℕ} (hm : Seeded C) (sc : Scaled C B)
    (hp : p.Prime) (pl : C.r+2≤p) (size : 9009 ≤ B ∧ 44*p ≤ B) (nd : ¬p ∣ B) : Reserve C B p := by
  by_cases h : 108 < p
  · exact reserve_at (a:=3) hm sc hp (by omega) nd (fun z hz => by have := hm.small z hz;omega)
  · exact reserve_at (a:=11) hm sc hp (by omega) nd (fun z hz => by have := hm.tiny z hz;omega)

private theorem lift {C : Case} {A B p : ℕ} (dv : B ∣ A) (np : 0 < A)
    (sc : Scaled C A) (hp : p.Prime) (reserve : Reserve C B p) : Scaled C (A*p) := by
  obtain ⟨n,le,hc⟩ := sc
  have pp := hp.pos
  refine ⟨n*p,by rw [← mul_assoc 4]; exact Nat.mul_le_mul_right _ le,?_⟩
  intro z hi ok
  have sub : A.properDivisors ⊆ (A*p).properDivisors := by
    intro d hd
    obtain ⟨a,b⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨a.trans (dvd_mul_right ..),b.trans_le (Nat.le_mul_of_pos_right _ pp)⟩
  by_cases hz : z ≤ n
  · obtain ⟨T,hT,eT⟩ := hc z hz ok
    exact ⟨T,hT.trans sub,eT⟩
  have lb := Nat.le_of_dvd np dv
  obtain ⟨v,vb,out,T,hT,rsv,eT⟩ := reserve z (by omega)
  have yu : z/p ≤ n := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self z p).trans hi) pp
  let y := z/p-v
  obtain ⟨U,hU,eU⟩ := hc y (by unfold y; omega) out
  have dis : Disjoint T (U.image (· * p)) := by
    refine disjoint_left.mpr ?_
    intro d hd h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact rsv _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * p),union_subset ?_ ?_,?_⟩
  · intro d hd
    obtain ⟨dd,dl⟩ := Nat.mem_properDivisors.mp (hT hd)
    exact sub (Nat.mem_properDivisors.mpr ⟨dd.trans dv,dl.trans_le (Nat.le_of_dvd np dv)⟩)
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨dve,lt⟩ := Nat.mem_properDivisors.mp (hU hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dve p,Nat.mul_lt_mul_of_pos_right lt pp⟩
  · rw [sum_union dis, sum_image, eT]
    · rw [← sum_mul,eU,add_assoc,← add_mul,show v+y=z/p by unfold y; omega,mul_comm _ p]
      exact Nat.mod_add_div z p
    · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right pp e

private theorem lift_powers {C : Case} {A B p : ℕ} (dv : B ∣ A) (np : 0 < A)
    (sc : Scaled C A) (hp : p.Prime) (reserve : Reserve C B p) (e : ℕ) : Scaled C (A*p^e) := by
  induction e with
  | zero => simpa using sc
  | succ e ih =>
    rw [pow_succ,←mul_assoc]
    exact lift (dvd_mul_of_dvd_left dv _) (Nat.mul_pos np (pow_pos hp.pos _)) ih hp reserve

def case9_7_11_13 : Case := ⟨2,7,11,13,[2, 5, 6]⟩
def case9_7_11_17 : Case := ⟨2,7,11,17,[2, 5, 6]⟩
def case9_7_11_19 : Case := ⟨2,7,11,19,[2, 5, 6]⟩
def case9_7_11_23 : Case := ⟨2,7,11,23,[2, 5, 6]⟩
def case9_7_11_29 : Case := ⟨2,7,11,29,[2, 5, 6, 26]⟩
def case9_7_11_31 : Case := ⟨2,7,11,31,[2, 5, 6, 26]⟩
def case9_7_11_37 : Case := ⟨2,7,11,37,[2, 5, 6, 26]⟩
def case9_7_11_41 : Case := ⟨2,7,11,41,[2, 5, 6, 26]⟩
def case9_7_11_43 : Case := ⟨2,7,11,43,[2, 5, 6, 26]⟩
def case9_7_11_47 : Case := ⟨2,7,11,47,[2, 5, 6, 26]⟩
def case9_7_11_53 : Case := ⟨2,7,11,53,[2, 5, 6, 26, 59]⟩
def case9_7_11_59 : Case := ⟨2,7,11,59,[2, 5, 6, 26]⟩
def case9_7_11_61 : Case := ⟨2,7,11,61,[2, 5, 6, 26, 59]⟩
def case9_7_11_67 : Case := ⟨2,7,11,67,[2, 5, 6, 26, 59]⟩
def case9_7_11_71 : Case := ⟨2,7,11,71,[2, 5, 6, 26, 59]⟩
def case9_7_11_73 : Case := ⟨2,7,11,73,[2, 5, 6, 26, 59]⟩
def case9_7_11_79 : Case := ⟨2,7,11,79,[2, 5, 6, 26, 59]⟩
def case9_7_11_83 : Case := ⟨2,7,11,83,[2, 5, 6, 26, 59]⟩
def case9_7_11_89 : Case := ⟨2,7,11,89,[2, 5, 6, 26, 59]⟩
def case9_7_13_17 : Case := ⟨2,7,13,17,[2, 5, 6, 15]⟩
def case9_7_13_19 : Case := ⟨2,7,13,19,[2, 5, 6, 15, 18]⟩
def case9_7_13_23 : Case := ⟨2,7,13,23,[2, 5, 6, 15, 18]⟩
def case9_7_13_29 : Case := ⟨2,7,13,29,[2, 5, 6, 15, 18, 27]⟩
def case9_7_13_31 : Case := ⟨2,7,13,31,[2, 5, 6, 15, 18, 27, 36]⟩
def case9_7_13_37 : Case := ⟨2,7,13,37,[2, 5, 6, 15, 18, 27, 36]⟩
def case9_7_13_41 : Case := ⟨2,7,13,41,[2, 5, 6, 15, 18, 27, 36]⟩
def case9_7_13_43 : Case := ⟨2,7,13,43,[2, 5, 6, 15, 18, 27, 36]⟩
def case9_7_13_47 : Case := ⟨2,7,13,47,[2, 5, 6, 15, 18, 27, 36]⟩
def case9_7_13_53 : Case := ⟨2,7,13,53,[2, 5, 6, 15, 18, 27, 36]⟩
def case9_7_13_59 : Case := ⟨2,7,13,59,[2, 5, 6, 15, 18, 27, 36, 57]⟩
def case9_7_13_61 : Case := ⟨2,7,13,61,[2, 5, 6, 15, 18, 27, 36, 57]⟩
def case9_7_13_67 : Case := ⟨2,7,13,67,[2, 5, 6, 15, 18, 27, 36, 57]⟩
def case9_7_13_71 : Case := ⟨2,7,13,71,[2, 5, 6, 15, 18, 27, 36, 57]⟩
def case9_7_13_73 : Case := ⟨2,7,13,73,[2, 5, 6, 15, 18, 27, 36, 57, 78]⟩
def case9_7_13_79 : Case := ⟨2,7,13,79,[2, 5, 6, 15, 18, 27, 36, 57, 78]⟩
def case9_7_17_19 : Case := ⟨2,7,17,19,[2, 5, 6, 14, 15]⟩
def case9_7_17_23 : Case := ⟨2,7,17,23,[2, 5, 6, 14, 15]⟩
def case9_7_17_29 : Case := ⟨2,7,17,29,[2, 5, 6, 14, 15, 23, 35, 43, 44]⟩
def case9_7_17_31 : Case := ⟨2,7,17,31,[2, 5, 6, 14, 15, 23]⟩
def case9_7_17_37 : Case := ⟨2,7,17,37,[2, 5, 6, 14, 15, 23, 35, 43]⟩
def case9_7_17_41 : Case := ⟨2,7,17,41,[2, 5, 6, 14, 15, 23, 35, 43, 56]⟩
def case9_7_17_43 : Case := ⟨2,7,17,43,[2, 5, 6, 14, 15, 23, 35, 86]⟩
def case9_7_17_47 : Case := ⟨2,7,17,47,[2, 5, 6, 14, 15, 23, 35, 43, 44, 53]⟩
def case9_7_17_53 : Case := ⟨2,7,17,53,[2, 5, 6, 14, 15, 23, 35, 43, 44]⟩
def case9_7_17_59 : Case := ⟨2,7,17,59,[2, 5, 6, 14, 15, 23, 35, 43, 44, 53, 56, 65]⟩
def case9_7_17_61 : Case := ⟨2,7,17,61,[2, 5, 6, 14, 15, 23, 35, 43, 44, 53, 56]⟩
def case9_7_19_23 : Case := ⟨2,7,19,23,[2, 5, 6, 14, 15, 18]⟩
def case9_7_19_29 : Case := ⟨2,7,19,29,[2, 5, 6, 14, 15, 18]⟩
def case9_7_19_31 : Case := ⟨2,7,19,31,[2, 5, 6, 14, 15, 18, 45, 46]⟩
def case9_7_19_37 : Case := ⟨2,7,19,37,[2, 5, 6, 14, 15, 18, 42, 55]⟩
def case9_7_19_41 : Case := ⟨2,7,19,41,[2, 5, 6, 14, 15, 18, 46, 55]⟩
def case9_7_19_43 : Case := ⟨2,7,19,43,[2, 5, 6, 14, 15, 18, 42, 45]⟩
def case9_7_19_47 : Case := ⟨2,7,19,47,[2, 5, 6, 14, 15, 18, 42, 45, 46, 62]⟩
def case9_7_19_53 : Case := ⟨2,7,19,53,[2, 5, 6, 14, 15, 18, 42, 45, 46, 55]⟩
def case9_7_19_59 : Case := ⟨2,7,19,59,[2, 5, 6, 14, 15, 18, 42, 45, 46, 54, 55]⟩
def case9_7_19_61 : Case := ⟨2,7,19,61,[2, 5, 6, 14, 15, 18, 42, 45, 46, 54, 55]⟩
def case9_7_23_29 : Case := ⟨2,7,23,29,[2, 5, 6, 14, 15, 18]⟩
def case9_7_23_31 : Case := ⟨2,7,23,31,[2, 5, 6, 14, 15, 18, 46, 49]⟩
def case9_7_23_37 : Case := ⟨2,7,23,37,[2, 5, 6, 14, 15, 18]⟩
def case9_7_23_41 : Case := ⟨2,7,23,41,[2, 5, 6, 14, 15, 18, 46, 59]⟩
def case9_7_23_43 : Case := ⟨2,7,23,43,[2, 5, 6, 14, 15, 18, 49, 58]⟩
def case9_7_23_47 : Case := ⟨2,7,23,47,[2, 5, 6, 14, 15, 18, 46, 49, 62, 65]⟩
def case9_7_23_53 : Case := ⟨2,7,23,53,[2, 5, 6, 14, 15, 18, 46, 49, 50, 58, 59, 68]⟩
def case9_7_29_31 : Case := ⟨2,7,29,31,[2, 5, 6, 14, 15, 18, 23, 26, 27, 78, 86]⟩
def case9_7_29_37 : Case := ⟨2,7,29,37,[2, 5, 6, 14, 15, 18, 23, 26, 27, 35, 43, 52, 55, 81, 89]⟩
def case9_7_29_41 : Case := ⟨2,7,29,41,[2, 5, 6, 14, 15, 18, 23, 26, 27, 35, 43, 47, 55, 56, 68]⟩
def case9_7_29_43 : Case := ⟨2,7,29,43,[2, 5, 6, 14, 15, 18, 23, 26, 27, 35, 78, 86]⟩
def case9_7_29_47 : Case := ⟨2,7,29,47,[2, 5, 6, 14, 15, 18, 23, 26, 27, 35, 43, 44, 52, 65]⟩
def case9_7_31_37 : Case := ⟨2,7,31,37,[2, 5, 6, 14, 15, 18, 23, 26, 27, 36, 86]⟩
def case9_7_31_41 : Case := ⟨2,7,31,41,[2, 5, 6, 14, 15, 18, 23, 26, 27, 36, 46, 77, 86, 90, 99]⟩
def case9_7_31_43 : Case := ⟨2,7,31,43,[2, 5, 6, 14, 15, 18, 23, 26, 27, 36, 45, 49, 57, 58, 89, 120]⟩
def case9_7_31_47 : Case := ⟨2,7,31,47,[2, 5, 6, 14, 15, 18, 23, 26, 27, 36, 45, 46, 49]⟩
def case9_7_37_41 : Case := ⟨2,7,37,41,[2, 5, 6, 14, 15, 18, 23, 26, 27, 35, 36, 39, 43, 55, 146]⟩
def case9_7_37_43 : Case := ⟨2,7,37,43,[2, 5, 6, 14, 15, 18, 23, 26, 27, 35, 36, 39, 42, 86, 98]⟩
def case9_7_37_47 : Case := ⟨2,7,37,47,[2, 5, 6, 14, 15, 18, 23, 26, 27, 35, 36, 39, 42, 43, 52, 86, 89, 90, 98, 99, 102, 146, 294]⟩
def case9_7_41_43 : Case := ⟨2,7,41,43,[2, 5, 6, 14, 15, 18, 23, 26, 27, 35, 36, 39, 86, 89, 90, 98, 99, 102]⟩
def case9_7_41_47 : Case := ⟨2,7,41,47,[2, 5, 6, 14, 15, 18, 23, 26, 27, 35, 36, 39, 43, 46, 86, 90, 102, 106, 146, 310]⟩
def case9_7_43_47 : Case := ⟨2,7,43,47,[2, 5, 6, 14, 15, 18, 23, 26, 27, 35, 36, 39, 42, 45, 49, 61, 86, 89, 105, 108, 155, 168, 296]⟩
def case9_11_13_17 : Case := ⟨2,11,13,17,[2, 5, 6, 7, 8, 19, 35]⟩
def case9_11_13_19 : Case := ⟨2,11,13,19,[2, 5, 6, 7, 8, 18, 38]⟩
def case9_11_13_23 : Case := ⟨2,11,13,23,[2, 5, 6, 7, 8, 18, 19, 29, 30, 31, 41]⟩
def case9_11_13_29 : Case := ⟨2,11,13,29,[2, 5, 6, 7, 8, 18, 19, 31, 35]⟩
def case9_11_13_31 : Case := ⟨2,11,13,31,[2, 5, 6, 7, 8, 18, 19, 29, 30, 38]⟩
def case9_11_13_37 : Case := ⟨2,11,13,37,[2, 5, 6, 7, 8, 18, 19, 29, 30, 31, 32, 35, 68, 78]⟩
def case9_11_13_41 : Case := ⟨2,11,13,41,[2, 5, 6, 7, 8, 18, 19, 29, 30, 31, 32, 35, 38, 71, 79]⟩
def case9_11_13_43 : Case := ⟨2,11,13,43,[2, 5, 6, 7, 8, 18, 19, 29, 30, 31, 32, 35, 38, 41, 74, 78]⟩
def case9_11_13_47 : Case := ⟨2,11,13,47,[2, 5, 6, 7, 8, 18, 19, 29, 30, 31, 32, 35, 38, 41, 77, 78, 79]⟩
def case9_11_17_19 : Case := ⟨2,11,17,19,[2, 5, 6, 7, 8, 16, 25, 35]⟩
def case9_11_17_23 : Case := ⟨2,11,17,23,[2, 5, 6, 7, 8, 16, 19, 22, 25, 39, 58]⟩
def case9_11_17_29 : Case := ⟨2,11,17,29,[2, 5, 6, 7, 8, 16, 19, 22, 25, 35]⟩
def case9_11_17_31 : Case := ⟨2,11,17,31,[2, 5, 6, 7, 8, 16, 19, 22, 25, 39]⟩
def case9_11_17_37 : Case := ⟨2,11,17,37,[2, 5, 6, 7, 8, 16, 19, 22, 25, 35, 39, 76, 86]⟩
def case9_11_17_41 : Case := ⟨2,11,17,41,[2, 5, 6, 7, 8, 16, 19, 22, 25, 35, 39, 49, 76, 90]⟩
def case9_11_17_43 : Case := ⟨2,11,17,43,[2, 5, 6, 7, 8, 16, 19, 22, 25, 35, 39, 49]⟩
def case9_11_19_23 : Case := ⟨2,11,19,23,[2, 5, 6, 7, 8, 16, 17, 18, 25, 41, 49, 50, 74]⟩
def case9_11_19_29 : Case := ⟨2,11,19,29,[2, 5, 6, 7, 8, 16, 17, 18, 25, 26, 27, 35]⟩
def case9_11_19_31 : Case := ⟨2,11,19,31,[2, 5, 6, 7, 8, 16, 17, 18, 25, 26, 27, 38, 49, 82]⟩
def case9_11_19_37 : Case := ⟨2,11,19,37,[2, 5, 6, 7, 8, 16, 17, 18, 25, 26, 27, 35]⟩
def case9_11_19_41 : Case := ⟨2,11,19,41,[2, 5, 6, 7, 8, 16, 17, 18, 25, 26, 27, 35, 38, 49, 59, 82, 92, 115, 125, 148, 158]⟩
def case9_11_19_43 : Case := ⟨2,11,19,43,[2, 5, 6, 7, 8, 16, 17, 18, 25, 26, 27, 35, 38, 41, 49, 50, 51, 59, 84, 92, 117, 125, 126]⟩
def case9_11_23_29 : Case := ⟨2,11,23,29,[2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25, 28, 31, 51, 58]⟩
def case9_11_23_31 : Case := ⟨2,11,23,31,[2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25, 28, 29, 30, 39, 49, 50, 61, 62, 86, 118]⟩
def case9_11_23_37 : Case := ⟨2,11,23,37,[2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25, 28, 29, 30, 31, 39, 55, 62, 86, 87, 88, 98, 197, 198, 199]⟩
def case9_11_23_41 : Case := ⟨2,11,23,41,[2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25, 28, 29, 30, 31, 39, 40, 49, 58, 63, 91, 162]⟩
def case9_11_29_31 : Case := ⟨2,11,29,31,[2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25, 26, 27, 28, 58, 59, 89, 92, 95, 115, 188, 208]⟩
def case9_11_29_37 : Case := ⟨2,11,29,37,[2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25, 26, 27, 28, 31, 35, 55, 59, 64, 68, 92, 95, 104, 105, 106, 118, 203, 217, 316, 325]⟩
def case9_11_31_37 : Case := ⟨2,11,31,37,[2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25, 26, 27, 28, 29, 30, 39, 59, 62, 63, 66, 86, 95, 98, 118]⟩
def case3_13_17_19 : Case := ⟨1,13,17,19,[2, 5, 6, 7, 8, 9, 10, 26, 38]⟩
def case3_13_17_23 : Case := ⟨1,13,17,23,[2, 5, 6, 7, 8, 9, 10, 19, 22]⟩
def case3_13_17_29 : Case := ⟨1,13,17,29,[2, 5, 6, 7, 8, 9, 10, 19, 22, 23, 26, 35, 38]⟩
def case3_13_17_31 : Case := ⟨1,13,17,31,[2, 5, 6, 7, 8, 9, 10, 19, 22, 23, 26, 38]⟩
def case3_13_17_37 : Case := ⟨1,13,17,37,[2, 5, 6, 7, 8, 9, 10, 19, 22, 23, 26, 35]⟩
def case3_13_17_41 : Case := ⟨1,13,17,41,[2, 5, 6, 7, 8, 9, 10, 19, 22, 23, 26, 35, 38]⟩
def case3_13_17_43 : Case := ⟨1,13,17,43,[2, 5, 6, 7, 8, 9, 10, 19, 22, 23, 26, 35, 38]⟩
def case3_13_19_23 : Case := ⟨1,13,19,23,[2, 5, 6, 7, 8, 9, 10, 18, 21, 29, 41]⟩
def case3_13_19_29 : Case := ⟨1,13,19,29,[2, 5, 6, 7, 8, 9, 10, 18, 21, 26, 38]⟩
def case3_13_19_31 : Case := ⟨1,13,19,31,[2, 5, 6, 7, 8, 9, 10, 18, 21, 26, 29, 38, 41]⟩
def case3_13_19_37 : Case := ⟨1,13,19,37,[2, 5, 6, 7, 8, 9, 10, 18, 21, 26, 29, 78]⟩
def case3_13_19_41 : Case := ⟨1,13,19,41,[2, 5, 6, 7, 8, 9, 10, 18, 21, 26, 29, 38]⟩
def case3_13_23_29 : Case := ⟨1,13,23,29,[2, 5, 6, 7, 8, 9, 10, 18, 19, 20, 21, 22, 31]⟩
def case3_13_23_31 : Case := ⟨1,13,23,31,[2, 5, 6, 7, 8, 9, 10, 18, 19, 20, 21, 22, 29, 30, 41]⟩
def case3_13_23_37 : Case := ⟨1,13,23,37,[2, 5, 6, 7, 8, 9, 10, 18, 19, 20, 21, 22, 29, 30, 31, 32]⟩
def case3_13_23_41 : Case := ⟨1,13,23,41,[2, 5, 6, 7, 8, 9, 10, 18, 19, 20, 21, 22, 29, 30, 31, 32]⟩
def case3_13_29_31 : Case := ⟨1,13,29,31,[2, 5, 6, 7, 8, 9, 10, 18, 19, 20, 21, 22, 23, 26, 38]⟩
def case3_13_29_37 : Case := ⟨1,13,29,37,[2, 5, 6, 7, 8, 9, 10, 18, 19, 20, 21, 22, 23, 26, 31, 35, 59, 107]⟩
def case3_13_31_37 : Case := ⟨1,13,31,37,[2, 5, 6, 7, 8, 9, 10, 18, 19, 20, 21, 22, 23, 26, 29, 30]⟩
def case3_17_19_23 : Case := ⟨1,17,19,23,[2, 5, 6, 7, 8, 9, 10, 13, 16, 25, 49]⟩
def case3_17_19_29 : Case := ⟨1,17,19,29,[2, 5, 6, 7, 8, 9, 10, 13, 16, 24, 25, 26, 27, 35, 38, 42]⟩
def case3_17_19_31 : Case := ⟨1,17,19,31,[2, 5, 6, 7, 8, 9, 10, 13, 16, 24, 25, 26, 27, 38, 41]⟩
def case3_17_19_37 : Case := ⟨1,17,19,37,[2, 5, 6, 7, 8, 9, 10, 13, 16, 24, 25, 26, 27, 35, 42, 43, 46]⟩
def case3_17_23_29 : Case := ⟨1,17,23,29,[2, 5, 6, 7, 8, 9, 10, 13, 16, 19, 22, 25, 39, 42]⟩
def case3_17_23_31 : Case := ⟨1,17,23,31,[2, 5, 6, 7, 8, 9, 10, 13, 16, 19, 22, 25, 30, 39]⟩
def case3_17_29_31 : Case := ⟨1,17,29,31,[2, 5, 6, 7, 8, 9, 10, 13, 16, 19, 22, 23, 24, 25, 26, 27, 38, 39, 56, 70, 106]⟩
def case3_19_23_29 : Case := ⟨1,19,23,29,[2, 5, 6, 7, 8, 9, 10, 13, 16, 17, 18, 21, 25, 28, 39, 50]⟩
def case3_19_23_31 : Case := ⟨1,19,23,31,[2, 5, 6, 7, 8, 9, 10, 13, 16, 17, 18, 21, 25, 28, 29, 39, 40, 41, 49, 82, 258]⟩
def case3_19_29_31 : Case := ⟨1,19,29,31,[2, 5, 6, 7, 8, 9, 10, 13, 16, 17, 18, 21, 24, 25, 26, 27, 28, 38, 39, 70, 114]⟩
def case3_23_29_31 : Case := ⟨1,23,29,31,[2, 5, 6, 7, 8, 9, 10, 13, 16, 17, 18, 19, 20, 21, 22, 25, 28, 39, 49, 50, 51, 82]⟩

def casesList := [case9_7_11_13, case9_7_11_17, case9_7_11_19, case9_7_11_23, case9_7_11_29, case9_7_11_31, case9_7_11_37, case9_7_11_41, case9_7_11_43, case9_7_11_47, case9_7_11_53, case9_7_11_59, case9_7_11_61, case9_7_11_67, case9_7_11_71, case9_7_11_73, case9_7_11_79, case9_7_11_83, case9_7_11_89, case9_7_13_17, case9_7_13_19, case9_7_13_23, case9_7_13_29, case9_7_13_31, case9_7_13_37, case9_7_13_41, case9_7_13_43, case9_7_13_47, case9_7_13_53, case9_7_13_59, case9_7_13_61, case9_7_13_67, case9_7_13_71, case9_7_13_73, case9_7_13_79, case9_7_17_19, case9_7_17_23, case9_7_17_29, case9_7_17_31, case9_7_17_37, case9_7_17_41, case9_7_17_43, case9_7_17_47, case9_7_17_53, case9_7_17_59, case9_7_17_61, case9_7_19_23, case9_7_19_29, case9_7_19_31, case9_7_19_37, case9_7_19_41, case9_7_19_43, case9_7_19_47, case9_7_19_53, case9_7_19_59, case9_7_19_61, case9_7_23_29, case9_7_23_31, case9_7_23_37, case9_7_23_41, case9_7_23_43, case9_7_23_47, case9_7_23_53, case9_7_29_31, case9_7_29_37, case9_7_29_41, case9_7_29_43, case9_7_29_47, case9_7_31_37, case9_7_31_41, case9_7_31_43, case9_7_31_47, case9_7_37_41, case9_7_37_43, case9_7_37_47, case9_7_41_43, case9_7_41_47, case9_7_43_47, case9_11_13_17, case9_11_13_19, case9_11_13_23, case9_11_13_29, case9_11_13_31, case9_11_13_37, case9_11_13_41, case9_11_13_43, case9_11_13_47, case9_11_17_19, case9_11_17_23, case9_11_17_29, case9_11_17_31, case9_11_17_37, case9_11_17_41, case9_11_17_43, case9_11_19_23, case9_11_19_29, case9_11_19_31, case9_11_19_37, case9_11_19_41, case9_11_19_43, case9_11_23_29, case9_11_23_31, case9_11_23_37, case9_11_23_41, case9_11_29_31, case9_11_29_37, case9_11_31_37, case3_13_17_19, case3_13_17_23, case3_13_17_29, case3_13_17_31, case3_13_17_37, case3_13_17_41, case3_13_17_43, case3_13_19_23, case3_13_19_29, case3_13_19_31, case3_13_19_37, case3_13_19_41, case3_13_23_29, case3_13_23_31, case3_13_23_37, case3_13_23_41, case3_13_29_31, case3_13_29_37, case3_13_31_37, case3_17_19_23, case3_17_19_29, case3_17_19_31, case3_17_19_37, case3_17_23_29, case3_17_23_31, case3_17_29_31, case3_19_23_29, case3_19_23_31, case3_19_29_31, case3_23_29_31]

theorem width {m s t e b i : ℕ} {xs : Coordinates}
    (ok : m<140000000 → bootstrap i b m s = true) (df : s < 2*m)
    (fit : TailFits b ((t,e)::xs)) (rep : LastRepeated ((t,e)::xs))
    (len : xs.length+1≤12) (nlt : m*number ((t,e)::xs)<10^21)
    (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs)) : 9009 ≤ m ∧ 44*t ≤ m := by
  have tp := fit.2.2.1.pos
  have minpow := power_min fit rep
  have slope' := next_bound fit df ab
  have low : 9009 ≤ m := by
    by_cases h : m < 140000000
    · exact (bootstrap_bound (ok h) df h).1
    omega
  refine ⟨low,?_⟩
  by_contra! bad
  have h : m<140000000 := by
    by_contra! big
    have t2 := (Nat.pow_le_pow_right tp (by omega : 2≤xs.length+2)).trans minpow
    have x := Nat.mul_le_mul big ((Nat.pow_le_pow_left (big.trans bad.le) 2).trans
      (show (44*t)^2 ≤ 44^2*number ((t,e)::xs) by rw [mul_pow];exact Nat.mul_le_mul_left _ t2))
    nlinarith only [x,nlt]
  obtain ⟨_,a,w⟩ := bootstrap_bound (ok h) df h
  have short : xs.length=0 := by
    by_contra! pos
    have h' : m<4200000 := by
      by_contra! big
      have t3 := (Nat.pow_le_pow_right tp (by omega : 3≤xs.length+2)).trans minpow
      have x := Nat.mul_le_mul big ((Nat.pow_le_pow_left (big.trans bad.le) 3).trans
        (show (44*t)^3 ≤ 44^3*number ((t,e)::xs) by rw [mul_pow];exact Nat.mul_le_mul_left _ t3))
      nlinarith only [x,nlt]
    have len6 : xs.length+1 ≤ 6 := by
      by_contra! far
      have t8 := (Nat.pow_le_pow_right tp (by omega : 8≤xs.length+2)).trans minpow
      have big : 9009*205^8 ≤ m*number ((t,e)::xs) := Nat.mul_le_mul low
        ((Nat.pow_le_pow_left (by omega : 205≤t) 8).trans t8)
      exact (by decide : ¬9009*205^8 < 10^21) (big.trans_lt nlt)
    have d : 528≤2*m-s := by omega
    nlinarith only [slope',bad,Nat.mul_le_mul_right t d, Nat.mul_le_mul_left (2*m) len6]
  rw [short] at slope'
  nlinarith only [slope',bad,Nat.mul_le_mul_right t (show 88≤2*m-s by omega)]

theorem scale_tail {C : Case} {xs : Coordinates} {b m s i : ℕ}
    (hm : Seeded C) (sc : Scaled C m) (mp : 0 < m) (pp : Prefix b m s) (ql : C.r+2≤b)
    (fit : TailFits b xs) (rep : LastRepeated xs) (len : xs.length≤12)
    (fuel : 140000000 ≤ m*9^i) (ok : m<140000000 → bootstrap i b m s = true)
    (nlt : m*number xs<10^21) (ab : 2*(m*number xs) < s*divisorSum xs)
    (prim : ∀ d∈(m*number xs).properDivisors,d.Deficient) : Scaled C (m*number xs) := by
  induction xs generalizing b m s i with
  | nil => simpa [number] using sc
  | cons x xs ih =>
    obtain ⟨t,e⟩ := x
    have ⟨bt,_,tp,_odd,ep,tl⟩ := fit
    have lb := hm.lower.2.2
    have tlow := ql.trans bt
    have powL : 9≤t^e := (show 9≤t by omega).trans (Nat.le_self_pow ep.ne' _)
    have df := pp.small prim (dvd_mul_right ..) (lt_mul_of_one_lt_right mp
      (show 1 < number ((t,e)::xs) from (show 1<t^e by omega).trans_le (Nat.le_mul_of_pos_right _ (tail_pos tl))))
    have w := width ok df fit rep len nlt ab
    have bank := large_reserve hm sc tp tlow w (fun dv => (pp.lt _ tp dv).not_ge bt)
    have st := lift_powers (dvd_refl _) mp sc tp bank e
    have rp := Nat.mul_pos mp (pow_pos tp.pos e)
    have more : 140000000 ≤ m*t^e*9^(i-1) := by
      rcases i with _|j
      · simpa only [Nat.zero_sub,pow_zero,mul_one] using fuel.trans (Nat.mul_le_mul_right (9^0) (Nat.le_mul_of_pos_right _ (pow_pos tp.pos e)))
      · rw [pow_succ',←mul_assoc] at fuel
        exact fuel.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ powL))
    have safe : m*t^e<140000000 → bootstrap (i-1) (t+2) (m*t^e) (s*powerSum t e) = true := by
      intro sm
      have h := (Nat.le_mul_of_pos_right m (pow_pos tp.pos e)).trans_lt sm
      exact bootstrap_extend (ok h) df h mp bt tp ep (by omega) sm
    rw [number_cons,←mul_assoc] at nlt prim ⊢
    have rep' : LastRepeated xs := by cases xs <;> trivial
    exact ih st rp (pp.extend bt tp) (by omega) tl rep' (by simp only [List.length_cons] at len;omega)
      more safe nlt (by simpa only [number,divisorSum,List.map_cons,List.prod_cons,mul_assoc] using ab) prim

def limSize (d : ℕ) := if d=1 then 30303030303030303030 else 111111111111111111111

def numer (d : ℕ) := if d=1 then 30 else 18

def denom (d : ℕ) := if d=1 then 22 else 13

def possibleTriple (d a b c r : ℕ) := ∃ l ∈ List.range 13, d ≤ l ∧
    a*b*c*tailMinimum r l ≤ limSize d ∧
    numer d*((a-1)*((b-1)*((c-1)*tailDen r l))) < denom d*(a*(b*(c*tailNum r l)))

instance (d a b c r : ℕ) : Decidable (possibleTriple d a b c r) := by unfold possibleTriple; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem window {u p q r i j k : ℕ} {xs : Coordinates}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (ip : 0 < i) (jp : 0 < j) (kp : 0 < k)
    (rep : LastRepeated xs) (len : u ≤ xs.length) (lu : xs.length < 13)
    (pos : 0 < number ((p,i)::(q,j)::(r,k)::xs))
    (cap : number ((p,i)::(q,j)::(r,k)::xs) ≤ limSize u)
    (hi : numer u*number ((p,i)::(q,j)::(r,k)::xs) < denom u*divisorSum ((p,i)::(q,j)::(r,k)::xs))
    {a b c d : ℕ} (ap : 1 < a) (aq : 1 < b) (ar : 1 < c) (ad : 1 < d)
    (pl : a ≤ p) (ql : b ≤ q) (rl : c ≤ r) (fit : TailFits d xs) : possibleTriple u a b c d := by
  refine ⟨xs.length,List.mem_range.mpr lu,len,?_,?_⟩
  · change p^i*(q^j*(r^k*number xs)) ≤ _ at cap
    simp only [←mul_assoc] at cap
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (pl.trans (Nat.le_self_pow ip.ne' _))
      (ql.trans (Nat.le_self_pow jp.ne' _))) (rl.trans (Nat.le_self_pow kp.ne' _)))
      (tailMinimum_le_number fit rep)) cap
  let ys := (p,i)::(q,j)::(r,k)::xs
  have dt : 0 < (denom u:ℚ) := by unfold denom; split <;> norm_num
  have low : (numer u:ℚ)/denom u < (divisorSum ys:ℚ)/number ys := by
    rw [div_lt_div_iff₀ dt (by exact_mod_cast pos)]
    exact_mod_cast (by rw [mul_comm _ (denom u)];exact hi : numer u*number ys < divisorSum ys*denom u)
  rw [← coordinate_index_eq] at low
  have limR := mul_le_mul ((index_le_limitingIndex (e:=k) rp.one_lt).trans (limitingIndex_antitone ar rl))
    (tail_prod_upper ad fit) (coordinate_prod_nonneg xs) (limitingIndex_nonneg ar)
  have limQ := mul_le_mul ((index_le_limitingIndex (e:=j) qp.one_lt).trans (limitingIndex_antitone aq ql))
    limR (coordinate_prod_nonneg ((r,k)::xs)) (limitingIndex_nonneg aq)
  have limP := mul_le_mul ((index_le_limitingIndex (e:=i) pp.one_lt).trans (limitingIndex_antitone ap pl))
    limQ (coordinate_prod_nonneg ((q,j)::(r,k)::xs)) (limitingIndex_nonneg ap)
  have bound := lt_of_lt_of_le low limP
  rw [tailUpper_eq ad] at bound
  have hp : 0 < (↑(a-1):ℚ)*(↑(b-1)*(↑(c-1)*↑(tailDen d xs.length))) := by
    exact_mod_cast Nat.mul_pos (by omega : 0<a-1)
      (Nat.mul_pos (by omega : 0<b-1) (Nat.mul_pos (by omega : 0<c-1) (tailDen_pos ad xs.length)))
  have ub : (numer u:ℚ)/denom u < (↑a*(↑b*(↑c*↑(tailNum d xs.length))))/
      (↑(a-1)*(↑(b-1)*(↑(c-1)*↑(tailDen d xs.length)))) := by
    simpa only [limitingIndex,Nat.cast_sub (by omega : 1≤a),Nat.cast_sub (by omega : 1≤b),
      Nat.cast_sub (by omega : 1≤c),Nat.cast_one,div_mul_div_comm] using bound
  rw [div_lt_div_iff₀ dt hp,mul_comm _ (denom u:ℚ)] at ub
  exact_mod_cast ub

def listed (u p q r : ℕ) := ∃ C ∈ casesList, u=C.d ∧ p=C.p ∧ q=C.q ∧ r=C.r

instance (u p q r : ℕ) : Decidable (listed u p q r) := by unfold listed;infer_instance

def afterTwo (u p q : ℕ) := ∀ r ∈ List.range 97, q+2 ≤ r → r.Prime →
    possibleTriple u p q r (r+2) → listed u p q r

instance (u p q : ℕ) : Decidable (afterTwo u p q) := by unfold afterTwo;infer_instance

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem candidates : ∀ u ∈ [1,2], ∀ p ∈ List.range 28, 7 ≤ p → p.Prime →
    ∀ q ∈ List.range 47, p+2 ≤ q → 11 ≤ q → q.Prime →
    (u=1 ∧ 13≤p ∨ u=2 ∧ (p=7 ∨ p=11)) →
    afterTwo u p q := by decide +kernel

theorem chooseCase {u p q r : ℕ} (h : u=1 ∧ 13≤p ∨ u=2 ∧ (p=7 ∨ p=11))
    (pp : p.Prime) (pq : p+2 ≤ q) (ql : 11 ≤ q) (qp : q.Prime) (qr : q+2 ≤ r) (rp : r.Prime)
    (poss : ∀ a b c d : ℕ, 1<a → 1<b → 1<c → 1<d → a ≤ p → b ≤ q → c ≤ r → d ≤ r+2 → possibleTriple u a b c d) :
    ∃ C ∈ casesList, u=C.d ∧ p=C.p ∧ q=C.q ∧ r=C.r := by
  have um : u ∈ [1,2] := by simp only [List.mem_cons,List.not_mem_nil,or_false];omega
  have pu : p < 28 := by
    by_contra! bad
    have no : ¬ possibleTriple u 28 30 32 34 := by rw [show u=1 by omega];decide +kernel
    exact no (poss _ _ _ _ (by decide) (by decide) (by decide) (by decide) bad (by omega) (by omega) (by omega))
  have qu : q < 47 := by
    by_contra! bad
    rcases h with ⟨rfl,pl⟩|⟨rfl,pl⟩
    · exact (by decide +kernel : ¬ possibleTriple 1 13 47 49 51)
        (poss _ _ _ _ (by decide) (by decide) (by decide) (by decide) pl bad (by omega) (by omega))
    · exact (by decide +kernel : ¬ possibleTriple 2 7 47 49 51)
        (poss _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by omega) bad (by omega) (by omega))
  have ru : r < 97 := by
    by_contra! bad
    rcases h with ⟨rfl,pl⟩|⟨rfl,pl⟩
    · exact (by decide +kernel : ¬ possibleTriple 1 13 15 97 99)
        (poss _ _ _ _ (by decide) (by decide) (by decide) (by decide) pl (by omega) bad (by omega))
    · exact (by decide +kernel : ¬ possibleTriple 2 7 11 97 99)
        (poss _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by omega) ql bad (by omega))
  exact candidates u um p (List.mem_range.mpr pu) (by omega) pp q (List.mem_range.mpr qu) pq ql qp h r
    (List.mem_range.mpr ru) qr rp
    (poss p q r _ (by omega) (by omega) (by omega) (by omega) le_rfl le_rfl le_rfl le_rfl)

theorem initial_size (d a : ℕ) : 3 ≤ startNum d a ∧ 4 ≤ startSum d a := by
  unfold startNum startSum
  split
  · have h := (show 0<11^a by positivity).trans_le (pow_le_sum 11 a)
    have : 0 < 11^a := by positivity
    omega
  · decide

set_option maxHeartbeats 1500000 in
theorem first_lift {C : Case} {a i j k : ℕ} (hm : Seeded C) (pp : C.p.Prime) (qp : C.q.Prime)
    (rp : C.r.Prime) (ap : 0 < a) (ip : 0 < i) (jp : 0 < j) (kp : 0 < k) :
    Scaled C (startNum C.d a*C.p^i*C.q^j*C.r^k) := by
  have bp : 0<C.base := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (show 0<startNum C.d 1 by have := initial_size C.d 1; omega) pp.pos) qp.pos) rp.pos
  obtain ⟨f,hf,fe,sf⟩ : ∃ f : ℕ, 0 < f ∧ startNum C.d a=startNum C.d 1*f ∧ Scaled C (C.base*f) := by
    by_cases h : C.d=1
    · refine ⟨11^(a-1),by positivity,?_,lift_powers (dvd_refl _) bp hm.seed (by decide : Nat.Prime 11)
        (small_reserve hm (by decide) (by simp [Case.core,h])) (a-1)⟩
      simp only [startNum,h,if_true,pow_one,mul_assoc,← pow_succ',show a-1+1=a by omega]
    · exact ⟨1,by decide,by simp [startNum,h],by simpa using hm.seed⟩
  have sp := lift_powers (dvd_mul_right C.base f) (Nat.mul_pos bp hf) sf pp
    (small_reserve hm pp (by unfold Case.core;split <;> simp)) (i-1)
  have sq := lift_powers (dvd_mul_of_dvd_left (dvd_mul_right C.base f) _)
    (Nat.mul_pos (Nat.mul_pos bp hf) (pow_pos pp.pos _)) sp qp
    (small_reserve hm qp (by unfold Case.core;split <;> simp)) (j-1)
  have sr := lift_powers (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right C.base f) _) _)
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos bp hf) (pow_pos pp.pos _)) (pow_pos qp.pos _)) sq rp
    (small_reserve hm rp (by unfold Case.core;split <;> simp)) (k-1)
  have ep : C.p^i=C.p*C.p^(i-1) := by rw [←pow_succ',show i-1+1=i by omega]
  have eq : C.q^j=C.q*C.q^(j-1) := by rw [←pow_succ',show j-1+1=j by omega]
  have er : C.r^k=C.r*C.r^(k-1) := by rw [←pow_succ',show k-1+1=k by omega]
  rw [fe,ep,eq,er]
  unfold Case.base at sr
  convert sr using 1
  ring

theorem slope_filter {b m s t e : ℕ} {xs : Coordinates} (mp : 0 < m) (df : s < 2*m)
    (fit : TailFits b ((t,e)::xs)) (rep : LastRepeated ((t,e)::xs)) (lu : xs.length+1 ≤ 12)
    (lt : m*number ((t,e)::xs)<10^21) (ab : 2*(m*number ((t,e)::xs))<s*divisorSum ((t,e)::xs)) :
    ¬ (12 ≤ (2*m-s)*b/(2*m) ∨ 10^21 ≤ m*b^((2*m-s)*b/(2*m)+2)) := by
  have nb := (Nat.mul_le_mul_left (2*m-s) fit.1).trans_lt (next_bound fit df ab)
  rw [mul_comm (2*m)] at nb
  have low := (Nat.div_lt_iff_lt_mul (by omega : 0<2*m)).mpr nb
  have sm := (Nat.mul_le_mul_left m ((Nat.pow_le_pow_left fit.1 _).trans
    ((Nat.pow_le_pow_right fit.2.2.1.pos
      (by omega : (2*m-s)*b/(2*m)+2≤xs.length+2)).trans (power_min fit rep)))).trans_lt lt
  omega

theorem start_sound {d a cap : ℕ} {f : ℕ → ℕ → Bool} (ap : 0<a) (capH : cap ≤ 10^21)
    (ub : startNum d a < cap) (ok : startCases d cap f = true) :
    f (startNum d a) (startSum d a) = true := by
  unfold startCases at ok
  unfold startNum at ub ⊢
  unfold startSum
  split <;> rename_i h
  · rw [if_pos h] at ok ub
    exact powers_sound (by decide) ap (by decide) capH ub ok
  · rwa [if_neg h] at ok

set_option maxHeartbeats 1200000 in
theorem scan_extract {C : Case} {a i j k : ℕ} (hm : Seeded C) (ok : scan C = true)
    (ap : 0 < a) (ip : 0 < i) (jp : 0 < j) (kp : 0 < k)
    (lt : startNum C.d a*C.p^i*C.q^j*C.r^k*C.r^2 < 10^21) :
    let m := startNum C.d a*C.p^i*C.q^j*C.r^k
    let s := startSum C.d a*powerSum C.p i*powerSum C.q j*powerSum C.r k
    ¬ (12 ≤ (2*m-s)*(C.r+2)/(2*m) ∨ 10^21 ≤ m*(C.r+2)^((2*m-s)*(C.r+2)/(2*m)+2)) →
    bootstrap 5 (C.r+2) m s = true ∧
    ∀ z ∈ C.gaps, (4 ∣ s → z%4=2) → Nat.gcd (2*m) s ∣ z → walk z 12 (C.r+2) m s = true := by
  intro m s safe
  obtain ⟨pl,ql,rl⟩ := hm.lower
  have g : 0 < startNum C.d a := by have := initial_size C.d a; omega
  have rpow : 0<C.r^2 := by positivity
  have cap : (10^21-1)/C.r^2+1≤10^21 := by have := Nat.div_le_self (10^21-1) (C.r^2);omega
  have small : startNum C.d a*C.p^i*C.q^j*C.r^k < (10^21-1)/C.r^2+1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le rpow).mpr (by omega))
  have s3 := (Nat.le_mul_of_pos_right _ (show 0<C.r^k by positivity)).trans_lt small
  have s2 := (Nat.le_mul_of_pos_right _ (show 0<C.q^j by positivity)).trans_lt s3
  have s1 := (Nat.le_mul_of_pos_right _ (show 0<C.p^i by positivity)).trans_lt s2
  have a₁ := start_sound ap cap s1 ok
  have a₂ := powers_sound (by omega) ip (by positivity) cap s2 a₁
  have a₃ := powers_sound (by omega) jp (by positivity) cap s3 a₂
  have a₄ := powers_sound (by omega) kp (by positivity) cap small a₃
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at a₄
  have v := a₄.resolve_left safe
  refine ⟨v.1,?_⟩
  intro z hz mod4 dvd
  have flag : (s%4 != 0 || z%4 == 2) = true := by
    by_cases h : s%4=0
    · simp [mod4 (Nat.dvd_iff_mod_eq_zero.mpr h)]
    · simp [h]
  have x := List.all_eq_true.mp v.2 z (List.mem_filter.mpr ⟨hz,flag⟩)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at x
  exact x.resolve_left (not_not.mpr dvd)

theorem excess_quarter {b q j : ℕ} (hb : 1 < b) (hq : q.Prime) (ql : 3 ≤ q) (cop : b.Coprime q)
    (prim : ∀ d∈(b*q^(j+2)).properDivisors,d.Deficient) :
    4*((∑ d∈(b*q^(j+2)).divisors,d)-2*(b*q^(j+2))) ≤ b*q^(j+2) := by
  have bp : 0 < b := by omega
  have qp := hq.pos
  have p1 : 1 < q^(j+1) := one_lt_pow₀ hq.one_lt (by omega : j+1≠0)
  have q2 : 9 ≤ q^(j+2) := (Nat.pow_le_pow_left ql 2).trans (Nat.pow_le_pow_right qp (by omega))
  have sb := prim b (Nat.mem_properDivisors.mpr ⟨dvd_mul_right ..,lt_mul_of_one_lt_right bp (by omega)⟩)
  have prev := prim (b*q^(j+1)) (by
    rw [Nat.mem_properDivisors,pow_succ q (j+1),←mul_assoc]
    exact ⟨dvd_mul_right ..,lt_mul_of_one_lt_right (by positivity) hq.one_lt⟩)
  let s := ∑ d∈b.divisors,d
  have h : ∀ k : ℕ, (∑ d∈(b*q^k).divisors,d) = s*powerSum q k := by
    intro k
    rw [(cop.pow_right _).sum_divisors_mul,← ArithmeticFunction.sigma_one_apply (q^k),
      ArithmeticFunction.sigma_one_apply_prime_pow hq,powerSum_eq_sum]
  have s1 : s<2*b := by
    unfold s
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at sb
    omega
  have prev' : s*powerSum q (j+1)<2*(b*q^(j+1)) := by
    rw [←h,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at prev
    omega
  have lim : s*powerSum q (j+2)<2*(b*q^(j+2))+s := by
    rw [powerSum_succ_mul,pow_succ q (j+1)]
    nlinarith only [Nat.mul_lt_mul_of_pos_left prev' qp]
  rw [h]
  have := Nat.mul_le_mul_left b q2
  omega

set_option maxHeartbeats 1600000 in
theorem apply_case {C : Case} {a i j k t e z : ℕ} {xs : Coordinates}
    (hm : Seeded C) (scanOK : scan C = true) (pp : C.p.Prime) (qp : C.q.Prime) (rp : C.r.Prime)
    (low : C.d=1 → 13≤C.p) (pq : C.p+2 ≤ C.q) (qr : C.q+2 ≤ C.r) (ap : 0 < a) (ip : 0 < i) (jp : 0 < j) (kp : 0 < k)
    (fit : TailFits (C.r+2) ((t,e)::xs)) (rep : LastRepeated ((t,e)::xs))
    (lu : xs.length+1 ≤ 12) (zp : 0<z) (odd : Odd (startNum C.d a*C.p^i*C.q^j*C.r^k*number ((t,e)::xs))) :
    let m := startNum C.d a*C.p^i*C.q^j*C.r^k
    let s := startSum C.d a*powerSum C.p i*powerSum C.q j*powerSum C.r k
    let n := m*number ((t,e)::xs)
    n<10^21 → (∀ d∈n.properDivisors,d.Deficient) → s*divisorSum ((t,e)::xs)=2*n+z →
    4*z ≤ n → ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = z := by
  intro m s n lt prim eq half
  obtain ⟨pl,ql,rl⟩ := hm.lower
  obtain ⟨mi,si⟩ := initial_size C.d a
  have initPos : 0 < startNum C.d a := by omega
  have mp : 0 < m := by dsimp only [m];positivity
  have inv : Prefix (C.r+2) m s := by
    have h : Prefix C.p (startNum C.d a) (startSum C.d a) := by
      unfold startNum startSum
      by_cases h : C.d=1
      · rw [if_pos h,if_pos h]
        have pre : Prefix 5 3 4 := by
          constructor
          · decide
          · intro t tp td
            exact (Nat.le_of_dvd (by decide) td).trans_lt (by decide)
        have big := pre.extend (j:=a) (by decide : 5≤11) (by decide)
        exact ⟨big.eq,fun t tp td => (big.lt _ tp td).trans_le (low h)⟩
      · rw [if_neg h,if_neg h]
        constructor
        · decide
        · intro t tp td
          have e := tp.dvd_of_dvd_pow (show t ∣ 3^2 from td)
          exact (Nat.le_of_dvd (by decide) e).trans_lt (by omega)
    exact (((h.extend (j:=i) le_rfl pp).extend (j:=j) pq qp).extend (j:=k) qr rp)
  have pc : C.r^2 ≤ number ((t,e)::xs) :=
    (Nat.pow_le_pow_left (by have := fit.1;omega : C.r≤t) 2).trans
      ((Nat.pow_le_pow_right fit.2.2.1.pos (by omega : 2≤xs.length+2)).trans (power_min fit rep))
  have cap : m*C.r^2<10^21 := (Nat.mul_le_mul_left _ pc).trans_lt lt
  have ab : 2*n < s*divisorSum ((t,e)::xs) := by omega
  have df := inv.small prim (dvd_mul_right ..) (lt_mul_of_one_lt_right mp
    ((one_lt_pow₀ (by omega : 1<C.r) (by decide : 2≠0)).trans_le pc))
  obtain ⟨boot,checks⟩ := scan_extract hm scanOK ap ip jp kp cap (slope_filter mp df fit rep lu lt ab)
  have init := first_lift hm pp qp rp ap ip jp kp
  have enough : 140000000 ≤ m*9^5 := by
    have h : 3003 ≤ m := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      mi
      (pl.trans (Nat.le_self_pow ip.ne' _))) (ql.trans (Nat.le_self_pow jp.ne' _)))
      (rl.trans (Nat.le_self_pow kp.ne' _))
    omega
  obtain ⟨u,uh,cov⟩ := scale_tail hm init mp inv le_rfl fit rep lu enough (fun _ => boot) lt ab prim
  apply cov z (by have h : n ≤ 4*u := uh;omega)
  intro gap
  have sz : z < s := by
    have h : 4004 ≤ s := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      si
      ((pl.trans (Nat.le_self_pow ip.ne' _)).trans (pow_le_sum _ _)))
      ((ql.trans (Nat.le_self_pow jp.ne' _)).trans (pow_le_sum _ _)))
      ((rl.trans (Nat.le_self_pow kp.ne' _)).trans (pow_le_sum _ _))
    have := hm.small _ gap
    omega
  have gd : Nat.gcd (2*m) s ∣ z := by
    have div := (Nat.gcd_dvd_right (2*m) s).trans (dvd_of_mul_right_eq _ eq)
    dsimp only [n] at div
    rw [←mul_assoc 2 m (number ((t,e)::xs))] at div
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)).mpr div
  have mod4 : 4 ∣ s → z%4=2 := by
    intro h
    obtain ⟨v,hv⟩ := dvd_mul_of_dvd_left h (divisorSum ((t,e)::xs))
    obtain ⟨u,hu⟩ : Odd n := odd
    omega
  exact walk_sound (checks z gap mod4 gd) (by omega) mp sz zp fit rep lu lu lt eq
theorem initial_quotient {d a y s : ℕ} (ap : 0 < a) (lt : startNum d a*y<10^21)
    (ab : 2*(startNum d a*y)<startSum d a*s) :
    y ≤ limSize d ∧ numer d*y < denom d*s := by
  unfold startNum at lt ab
  unfold startSum at ab
  unfold limSize numer denom
  by_cases h : d=1
  · simp only [h,if_true] at lt ab ⊢
    have lo := Nat.mul_le_mul_right y (show 33≤3*11^a by
      have := Nat.le_self_pow ap.ne' 11;omega)
    have bound : ∀ t : ℕ, 10*powerSum 11 t ≤ 11*11^t := by
      intro t
      induction t with
      | zero => decide
      | succ t ih =>
        rw [powerSum,pow_succ]
        nlinarith only [ih]
    refine ⟨by norm_num at lt; omega, ?_⟩
    suffices 11^a*(30*y)<11^a*(22*s) from Nat.lt_of_mul_lt_mul_left this
    nlinarith only [ab,Nat.mul_le_mul_right s (bound a)]
  · simp only [h,if_false] at lt ab ⊢
    norm_num at lt
    omega

set_option maxHeartbeats 1600000 in
theorem select_case (certificate : ∀ C ∈ casesList, Seeded C ∧ scan C = true)
    {n u p q r t a i j k e : ℕ} {xs : Coordinates}
    (hn : n<10^21) (odd : Odd n) (ha : n.Abundant) (prim : ∀ d∈n.properDivisors,d.Deficient)
    (head : u=1 ∧ 13≤p ∨ u=2 ∧ (p=7 ∨ p=11)) (ap : 0<a)
    (ne : n=startNum u a*number ((p,i)::(q,j)::(r,k)::(t,e)::xs))
    (sv : (∑ d∈n.divisors,d)=startSum u a*divisorSum ((p,i)::(q,j)::(r,k)::(t,e)::xs))
    (fit : TailFits 5 ((p,i)::(q,j)::(r,k)::(t,e)::xs)) (rep : LastRepeated ((t,e)::xs))
    (len : u ≤ xs.length+1) (half : 4*((∑ d∈n.divisors,d)-2*n) ≤ n) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors,d) - 2*n := by
  let ys := (p,i)::(q,j)::(r,k)::(t,e)::xs
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have positive : 0 < number ys := by
    have h := ha.pos
    rw [ne] at h
    exact Nat.pos_of_mul_pos_left h
  obtain ⟨cap,high⟩ := initial_quotient (d:=u) (y:=number ys) (s:=divisorSum ys) ap
    (by rwa [← ne]) (by rwa [←ne,←sv])
  have lu : xs.length+1 < 13 := by
    by_contra! bad
    have ub := tailMinimum_le_number fit rep
    have ld : 16≤((p,i)::(q,j)::(r,k)::(t,e)::xs).length := by simp only [List.length_cons];omega
    have h := (tailMinimum_mono_length (by decide : 1≤5) ld).trans (ub.trans cap)
    have c : limSize u ≤ 111111111111111111111 := by unfold limSize; split <;> decide
    exact (by decide +kernel : ¬ tailMinimum 5 16≤111111111111111111111) (h.trans c)
  obtain ⟨_,_,pp,_,ip,pq,_,qp,qo,jp,qr,_,rp,_,kp,tl⟩ := fit
  have ql : 11 ≤ q := by
    have nq : q≠9 := by rintro rfl;exact (by decide : ¬ Nat.Prime 9) qp
    obtain ⟨w,hw⟩ := qo
    omega
  have poss : ∀ b c d f : ℕ, 1<b → 1<c → 1<d → 1<f → b ≤ p → c ≤ q → d ≤ r → f ≤ r+2 → possibleTriple u b c d f := by
    intro b c d f hb hc hd hf bp cq dr ft
    exact window (xs:=(t,e)::xs) pp qp rp ip jp kp rep len lu positive cap high hb hc hd hf
      bp cq dr ⟨ft.trans tl.1,tl.2⟩
  obtain ⟨C,mem,rfl,rfl,rfl,rfl⟩ := chooseCase head pp pq ql qp qr rp poss
  obtain ⟨hm,hc⟩ := certificate C mem
  let z := (∑ d ∈ n.divisors,d) - 2*n
  have zp : 0<z := Nat.sub_pos_of_lt ab
  have eq : (∑ d ∈ n.divisors,d) = 2*n+z := (Nat.add_sub_of_le ab.le).symm
  have nform : n=startNum C.d a*C.p^i*C.q^j*C.r^k*number ((t,e)::xs) := by
    simpa only [ys,number_cons,mul_assoc] using ne
  have h := apply_case hm hc pp qp rp (by omega) pq qr ap ip jp kp tl rep (by omega) zp (by rwa [←nform])
  dsimp only at h
  rw [←nform] at h
  exact h hn prim (by rw [←eq,sv];simp only [divisorSum,List.map_cons,List.prod_cons,mul_assoc]) half

set_option maxHeartbeats 2200000 in
theorem represent (certificate : ∀ C ∈ casesList, Seeded C ∧ scan C = true)
    (b q j : ℕ) (hb : 1<b) (hq : q.Prime)
    (largest : ∀ p∈b.primeFactors,p<q) (exp3 : b.factorization 3=2 ∨ (b.factorization 3≤1 ∧ ¬5∣b)) (no5 : ¬ 5∣b)
    (branch : (b.factorization 3=2 ∧ 7∣b) ∨ (¬7∣b ∧ 11∣b)) (cop : b.Coprime q) (three : 3∣b*q^(j+2))
    (bound : b*q^(j+2)<10^21) (odd : Odd (b*q^(j+2)))
    (abundant : (b*q^(j+2)).Abundant)
    (primitive : ∀ d∈(b*q^(j+2)).properDivisors,d.Deficient)
    (many : 5<(b*q^(j+2)).primeFactors.card) :
    let n := b*q^(j+2)
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors,d) - 2*n := by
  let n := b*q^(j+2)
  change 5<n.primeFactors.card at many
  have np : 0<n := abundant.pos
  have bp : b≠0 := by omega
  change 3∣n at three
  have q7 : 7<q := by
    rcases branch with ⟨_,dv⟩|⟨_,dv⟩
    · exact largest 7 (Nat.mem_primeFactors.mpr ⟨by decide,dv,bp⟩)
    · exact lt_trans (by decide : 7 < 11) (largest 11 (Nat.mem_primeFactors.mpr ⟨by decide,dv,bp⟩))
  have q3 : 3 < q := by omega
  have exp : n.factorization 3 = b.factorization 3 := by
    dsimp [n]
    rw [Nat.factorization_mul bp (pow_ne_zero _ hq.ne_zero),Nat.factorization_pow,hq.factorization]
    simp [q3.ne]
  have ep := (Nat.prime_three.dvd_iff_one_le_factorization np.ne').mp three
  obtain ⟨xs,coords,hfive⟩ := primeCoordinates_three odd three
  have factorQ : 2≤n.factorization q := by
    apply (hq.pow_dvd_iff_le_factorization np.ne').mp
    exact dvd_mul_of_dvd_right (pow_dvd_pow q (show 2≤j+2 by omega)) b
  have qmem : (q,n.factorization q)∈xs := by
    have h : (q,n.factorization q)∈primeCoordinates n :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,
        (hq.dvd_iff_one_le_factorization np.ne').mpr (by omega),np.ne'⟩,rfl⟩
    rw [coords] at h
    rcases List.mem_cons.mp h with h|h
    · have := congrArg Prod.fst h
      change q=3 at this
      omega
    · exact h
  have xmax : ∀ x∈xs,x.1≤q := by
    intro x hx
    have mem : x∈primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hx
    have prime := (primeCoordinates_prime_pos mem).1
    have div := Nat.dvd_of_mem_primeFactors ((mem_primeCoordinates.mp mem).1)
    rcases prime.dvd_mul.mp div with h|h
    · exact (largest x.1 (Nat.mem_primeFactors.mpr ⟨prime,h,bp⟩)).le
    · exact ((Nat.prime_dvd_prime_iff_eq prime hq).mp (prime.dvd_of_dvd_pow h)).le
  have sorted : xs.Pairwise (fun x y => x.1<y.1) := by
    have h := primeCoordinates_pairwise n
    rw [coords] at h
    exact (List.pairwise_cons.mp h).2
  have repeated :=  lastRepeated_of_max sorted qmem xmax factorQ
  have tail : TailFits 5 xs := tailFits_of_sorted (by decide) hfive (by
    intro x hx
    have mem : x∈primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hx
    exact ⟨(primeCoordinates_prime_pos mem).1,primeCoordinates_odd odd mem,
      (primeCoordinates_prime_pos mem).2⟩) sorted
  have len : 5≤xs.length := by
    have h := primeCoordinates_length n
    rw [coords,List.length_cons] at h
    omega
  obtain _|⟨⟨u,a⟩,xs⟩ := xs
  · simp at len
  have hu := tail.1
  have du : u∣b := by
    have mem : (u,a)∈primeCoordinates n := by rw [coords];simp
    have dv := Nat.dvd_of_mem_primeFactors ((mem_primeCoordinates.mp mem).1)
    rcases tail.2.2.1.dvd_mul.mp dv with h|h
    · exact h
    · have e := (Nat.prime_dvd_prime_iff_eq tail.2.2.1 hq).mp (tail.2.2.1.dvd_of_dvd_pow h)
      obtain _|⟨x,ys⟩ := xs
      · simp at len
      have lv : u<x.1 := (List.pairwise_cons.mp sorted).1 x (by simp)
      have xv := xmax x (by simp)
      omega
  have u5 : u≠5 := by rintro rfl;exact no5 du
  have u9 : u≠9 := by rintro rfl;exact (by decide : ¬Nat.Prime 9) tail.2.2.1
  have min : ∀ r : ℕ, r.Prime → 5≤r → r∣b → u≤r := by
    intro r rp lo dv
    have mem : (r,n.factorization r)∈primeCoordinates n :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨rp,dvd_mul_of_dvd_left dv _,np.ne'⟩,rfl⟩
    rw [coords] at mem
    rcases List.mem_cons.mp mem with bad|mem
    · have e : r=3 := congrArg Prod.fst bad;omega
    rcases List.mem_cons.mp mem with eq|hm
    · exact (show r=u from congrArg Prod.fst eq).symm.le
    · exact ((List.pairwise_cons.mp sorted).1 _ hm).le
  have split : (n.factorization 3=1 ∧ u=11) ∨ (n.factorization 3=2 ∧ (u=7 ∨ u=11)) := by
    obtain ⟨w,hw⟩ := tail.2.2.2.1
    rcases branch with ⟨de,dv⟩|⟨nd,dv⟩
    · have := min 7 (by decide) (by decide) dv
      omega
    · have := min 11 (by decide) (by decide) dv
      have u7 : u≠7 := by rintro rfl;exact nd du
      omega
  obtain _|⟨⟨p,i⟩,xs⟩ := xs
  · simp at len
  obtain _|⟨⟨v,l⟩,xs⟩ := xs
  · simp at len
  obtain _|⟨⟨w,k⟩,xs⟩ := xs
  · simp at len
  obtain _|⟨⟨t,e⟩,ys⟩ := xs
  · simp at len
  have ne := primeCoordinates_prod (n:=n) np.ne'
  change number (primeCoordinates n) = n at ne
  have sv := divisorSum_eq (xs:=primeCoordinates n)
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1,primeCoordinates_pairwise n⟩
  rw [ne] at sv
  rw [coords] at ne sv
  have half := excess_quarter hb hq (by omega) cop primitive
  rcases split with ⟨ee,ue⟩|⟨ee,ue⟩
  · subst u
    rw [ee] at ne sv
    have tl := tail.2.2.2.2.2
    refine select_case certificate (u:=1) (a:=a) (p:=p) (q:=v) (r:=w) (t:=t) (i:=i) (j:=l) (k:=k) (e:=e)
      (xs:=ys) bound odd abundant primitive (Or.inl ⟨rfl,tl.1⟩) tail.2.2.2.2.1 ?_ ?_
      ⟨(by have := tl.1;omega),tl.2⟩ repeated (by omega) half
    · rw [startNum,if_pos rfl,mul_assoc]
      exact ne.symm
    · rw [startSum,if_pos rfl,mul_assoc]
      exact sv.symm
  · rw [ee] at ne sv
    exact select_case certificate (u:=2) (a:=1) bound odd abundant primitive (Or.inr ⟨rfl,ue⟩)
      (by decide) ne.symm sv.symm tail repeated (by simp only [List.length_cons];omega) half

set_option maxHeartbeats 0 in
theorem seed9_7_11_13 : Seeded case9_7_11_13 :=
  start (g:=6) (k:=1224) (n:=2253) (last:=273)
    (L:=[1, 3, 7, 9, 11, 13, 21, 33, 39, 63, 77, 91, 99, 117, 143, 231, 273]) (D:=[429, 693]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_11_17 : Seeded case9_7_11_17 :=
  start (g:=6) (k:=1432) (n:=2946) (last:=357)
    (L:=[1, 3, 7, 9, 11, 17, 21, 33, 51, 63, 77, 99, 119, 153, 187, 231, 357]) (D:=[561, 693, 1071]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_11_19 : Seeded case9_7_11_19 :=
  start (g:=6) (k:=1536) (n:=3292) (last:=399)
    (L:=[1, 3, 7, 9, 11, 19, 21, 33, 57, 63, 77, 99, 133, 171, 209, 231, 399]) (D:=[627, 693, 1197]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_11_23 : Seeded case9_7_11_23 :=
  start (g:=6) (k:=1261) (n:=3985) (last:=253)
    (L:=[1, 3, 7, 9, 11, 21, 23, 33, 63, 69, 77, 99, 161, 207, 231, 253]) (D:=[483, 693, 759, 1449]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_11_29 : Seeded case9_7_11_29 :=
  start (g:=26) (k:=1427) (n:=5025) (last:=319)
    (L:=[1, 3, 7, 9, 11, 21, 29, 33, 63, 77, 87, 99, 203, 231, 261, 319]) (D:=[609, 693, 957, 1827]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_11_31 : Seeded case9_7_11_31 :=
  start (g:=26) (k:=1489) (n:=5371) (last:=341)
    (L:=[1, 3, 7, 9, 11, 21, 31, 33, 63, 77, 93, 99, 217, 231, 279, 341]) (D:=[651, 693, 1023, 1953]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_11_37 : Seeded case9_7_11_37 :=
  start (g:=26) (k:=1268) (n:=6411) (last:=333)
    (L:=[1, 3, 7, 9, 11, 21, 33, 37, 63, 77, 99, 111, 231, 259, 333]) (D:=[407, 693, 777, 1221, 2331]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_11_41 : Seeded case9_7_11_41 :=
  start (g:=26) (k:=1348) (n:=7104) (last:=369)
    (L:=[1, 3, 7, 9, 11, 21, 33, 41, 63, 77, 99, 123, 231, 287, 369]) (D:=[451, 693, 861, 1353, 2583]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_11_43 : Seeded case9_7_11_43 :=
  start (g:=26) (k:=1388) (n:=7450) (last:=387)
    (L:=[1, 3, 7, 9, 11, 21, 33, 43, 63, 77, 99, 129, 231, 301, 387]) (D:=[473, 693, 903, 1419, 2709]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_11_47 : Seeded case9_7_11_47 :=
  start (g:=26) (k:=1468) (n:=8143) (last:=423)
    (L:=[1, 3, 7, 9, 11, 21, 33, 47, 63, 77, 99, 141, 231, 329, 423]) (D:=[517, 693, 987, 1551, 2961]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_11_53 : Seeded case9_7_11_53 :=
  start (g:=59) (k:=1555) (n:=9183) (last:=477)
    (L:=[1, 3, 7, 9, 11, 21, 33, 53, 63, 77, 99, 159, 231, 371, 477]) (D:=[583, 693, 1113, 1749, 3339, 4081]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_11_59 : Seeded case9_7_11_59 :=
  start (g:=26) (k:=1177) (n:=10222) (last:=413)
    (L:=[1, 3, 7, 9, 11, 21, 33, 59, 63, 77, 99, 177, 231, 413]) (D:=[531, 649, 693, 1239, 1947, 3717, 4543]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_11_61 : Seeded case9_7_11_61 :=
  start (g:=59) (k:=1166) (n:=10569) (last:=427)
    (L:=[1, 3, 7, 9, 11, 21, 33, 61, 63, 77, 99, 183, 231, 427]) (D:=[549, 671, 693, 1281, 2013, 3843, 4697]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_11_67 : Seeded case9_7_11_67 :=
  start (g:=59) (k:=1232) (n:=11608) (last:=469)
    (L:=[1, 3, 7, 9, 11, 21, 33, 63, 67, 77, 99, 201, 231, 469]) (D:=[603, 693, 737, 1407, 2211, 4221, 5159]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_11_71 : Seeded case9_7_11_71 :=
  start (g:=59) (k:=1276) (n:=12301) (last:=497)
    (L:=[1, 3, 7, 9, 11, 21, 33, 63, 71, 77, 99, 213, 231, 497]) (D:=[639, 693, 781, 1491, 2343, 4473, 5467]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_11_73 : Seeded case9_7_11_73 :=
  start (g:=59) (k:=1298) (n:=12648) (last:=511)
    (L:=[1, 3, 7, 9, 11, 21, 33, 63, 73, 77, 99, 219, 231, 511]) (D:=[657, 693, 803, 1533, 2409, 4599, 5621]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_11_79 : Seeded case9_7_11_79 :=
  start (g:=59) (k:=1364) (n:=13687) (last:=553)
    (L:=[1, 3, 7, 9, 11, 21, 33, 63, 77, 79, 99, 231, 237, 553]) (D:=[693, 711, 869, 1659, 2607, 4977, 6083]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_11_83 : Seeded case9_7_11_83 :=
  start (g:=59) (k:=1408) (n:=14380) (last:=581)
    (L:=[1, 3, 7, 9, 11, 21, 33, 63, 77, 83, 99, 231, 249, 581]) (D:=[693, 747, 913, 1743, 2739, 5229, 6391]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_11_89 : Seeded case9_7_11_89 :=
  start (g:=59) (k:=1474) (n:=15420) (last:=623)
    (L:=[1, 3, 7, 9, 11, 21, 33, 63, 77, 89, 99, 231, 267, 623]) (D:=[693, 801, 979, 1869, 2937, 5607, 6853]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_13_17 : Seeded case9_7_13_17 :=
  start (g:=15) (k:=1539) (n:=3481) (last:=357)
    (L:=[1, 3, 7, 9, 13, 17, 21, 39, 51, 63, 91, 117, 119, 153, 221, 273, 357]) (D:=[663, 819, 1071]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_13_19 : Seeded case9_7_13_19 :=
  start (g:=18) (k:=1245) (n:=3891) (last:=273)
    (L:=[1, 3, 7, 9, 13, 19, 21, 39, 57, 63, 91, 117, 133, 171, 247, 273]) (D:=[399, 741, 819, 1197]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_13_23 : Seeded case9_7_13_23 :=
  start (g:=18) (k:=1377) (n:=4710) (last:=299)
    (L:=[1, 3, 7, 9, 13, 21, 23, 39, 63, 69, 91, 117, 161, 207, 273, 299]) (D:=[483, 819, 897, 1449]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_13_29 : Seeded case9_7_13_29 :=
  start (g:=27) (k:=1189) (n:=5938) (last:=273)
    (L:=[1, 3, 7, 9, 13, 21, 29, 39, 63, 87, 91, 117, 203, 261, 273]) (D:=[377, 609, 819, 1131, 1827]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_13_31 : Seeded case9_7_13_31 :=
  start (g:=36) (k:=1220) (n:=6348) (last:=279)
    (L:=[1, 3, 7, 9, 13, 21, 31, 39, 63, 91, 93, 117, 217, 273, 279]) (D:=[403, 651, 819, 1209, 1953, 2821]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_13_37 : Seeded case9_7_13_37 :=
  start (g:=36) (k:=1340) (n:=7576) (last:=333)
    (L:=[1, 3, 7, 9, 13, 21, 37, 39, 63, 91, 111, 117, 259, 273, 333]) (D:=[481, 777, 819, 1443, 2331, 3367]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_13_41 : Seeded case9_7_13_41 :=
  start (g:=36) (k:=1420) (n:=8395) (last:=369)
    (L:=[1, 3, 7, 9, 13, 21, 39, 41, 63, 91, 117, 123, 273, 287, 369]) (D:=[533, 819, 861, 1599, 2583, 3731]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_13_43 : Seeded case9_7_13_43 :=
  start (g:=36) (k:=1460) (n:=8805) (last:=387)
    (L:=[1, 3, 7, 9, 13, 21, 39, 43, 63, 91, 117, 129, 273, 301, 387]) (D:=[559, 819, 903, 1677, 2709, 3913]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_13_47 : Seeded case9_7_13_47 :=
  start (g:=36) (k:=1540) (n:=9624) (last:=423)
    (L:=[1, 3, 7, 9, 13, 21, 39, 47, 63, 91, 117, 141, 273, 329, 423]) (D:=[611, 819, 987, 1833, 2961, 4277]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_13_53 : Seeded case9_7_13_53 :=
  start (g:=36) (k:=1183) (n:=10852) (last:=371)
    (L:=[1, 3, 7, 9, 13, 21, 39, 53, 63, 91, 117, 159, 273, 371]) (D:=[477, 689, 819, 1113, 2067, 3339, 4823]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_13_59 : Seeded case9_7_13_59 :=
  start (g:=57) (k:=1228) (n:=12081) (last:=413)
    (L:=[1, 3, 7, 9, 13, 21, 39, 59, 63, 91, 117, 177, 273, 413]) (D:=[531, 767, 819, 1239, 2301, 3717, 5369]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_13_61 : Seeded case9_7_13_61 :=
  start (g:=57) (k:=1250) (n:=12490) (last:=427)
    (L:=[1, 3, 7, 9, 13, 21, 39, 61, 63, 91, 117, 183, 273, 427]) (D:=[549, 793, 819, 1281, 2379, 3843, 5551]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_13_67 : Seeded case9_7_13_67 :=
  start (g:=57) (k:=1316) (n:=13719) (last:=469)
    (L:=[1, 3, 7, 9, 13, 21, 39, 63, 67, 91, 117, 201, 273, 469]) (D:=[603, 819, 871, 1407, 2613, 4221, 6097]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_13_71 : Seeded case9_7_13_71 :=
  start (g:=57) (k:=1360) (n:=14538) (last:=497)
    (L:=[1, 3, 7, 9, 13, 21, 39, 63, 71, 91, 117, 213, 273, 497]) (D:=[639, 819, 923, 1491, 2769, 4473, 6461]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_13_73 : Seeded case9_7_13_73 :=
  start (g:=78) (k:=1361) (n:=14947) (last:=511)
    (L:=[1, 3, 7, 9, 13, 21, 39, 63, 73, 91, 117, 219, 273, 511]) (D:=[657, 819, 949, 1533, 2847, 4599, 6643]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_13_79 : Seeded case9_7_13_79 :=
  start (g:=78) (k:=1427) (n:=16176) (last:=553)
    (L:=[1, 3, 7, 9, 13, 21, 39, 63, 79, 91, 117, 237, 273, 553]) (D:=[711, 819, 1027, 1659, 3081, 4977, 7189]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_17_19 : Seeded case9_7_17_19 :=
  start (g:=15) (k:=1488) (n:=5088) (last:=357)
    (L:=[1, 3, 7, 9, 17, 19, 21, 51, 57, 63, 119, 133, 153, 171, 323, 357]) (D:=[399, 969, 1071, 1197]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_17_23 : Seeded case9_7_17_23 :=
  start (g:=15) (k:=1245) (n:=6159) (last:=357)
    (L:=[1, 3, 7, 9, 17, 21, 23, 51, 63, 69, 119, 153, 161, 207, 357]) (D:=[391, 483, 1071, 1173, 1449, 2737]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_17_29 : Seeded case9_7_17_29 :=
  start (g:=44) (k:=1336) (n:=7765) (last:=357)
    (L:=[1, 3, 7, 9, 17, 21, 29, 51, 63, 87, 119, 153, 203, 261, 357]) (D:=[493, 609, 1071, 1479, 1827, 3451]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_17_31 : Seeded case9_7_17_31 :=
  start (g:=23) (k:=1397) (n:=8301) (last:=357)
    (L:=[1, 3, 7, 9, 17, 21, 31, 51, 63, 93, 119, 153, 217, 279, 357]) (D:=[527, 651, 1071, 1581, 1953, 3689]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_17_37 : Seeded case9_7_17_37 :=
  start (g:=43) (k:=1497) (n:=9907) (last:=357)
    (L:=[1, 3, 7, 9, 17, 21, 37, 51, 63, 111, 119, 153, 259, 333, 357]) (D:=[629, 777, 1071, 1887, 2331, 4403]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_17_41 : Seeded case9_7_17_41 :=
  start (g:=56) (k:=1195) (n:=10978) (last:=357)
    (L:=[1, 3, 7, 9, 17, 21, 41, 51, 63, 119, 123, 153, 287, 357]) (D:=[369, 697, 861, 1071, 2091, 2583, 4879]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_17_43 : Seeded case9_7_17_43 :=
  start (g:=86) (k:=1187) (n:=11514) (last:=357)
    (L:=[1, 3, 7, 9, 17, 21, 43, 51, 63, 119, 129, 153, 301, 357]) (D:=[387, 731, 903, 1071, 2193, 2709, 5117]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_17_47 : Seeded case9_7_17_47 :=
  start (g:=53) (k:=1264) (n:=12585) (last:=357)
    (L:=[1, 3, 7, 9, 17, 21, 47, 51, 63, 119, 141, 153, 329, 357]) (D:=[423, 799, 987, 1071, 2397, 2961, 5593]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_17_53 : Seeded case9_7_17_53 :=
  start (g:=44) (k:=1339) (n:=14191) (last:=371)
    (L:=[1, 3, 7, 9, 17, 21, 51, 53, 63, 119, 153, 159, 357, 371]) (D:=[477, 901, 1071, 1113, 2703, 3339, 6307]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_17_59 : Seeded case9_7_17_59 :=
  start (g:=65) (k:=1384) (n:=15798) (last:=413)
    (L:=[1, 3, 7, 9, 17, 21, 51, 59, 63, 119, 153, 177, 357, 413]) (D:=[531, 1003, 1071, 1239, 3009, 3717, 7021]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_17_61 : Seeded case9_7_17_61 :=
  start (g:=56) (k:=1415) (n:=16333) (last:=427)
    (L:=[1, 3, 7, 9, 17, 21, 51, 61, 63, 119, 153, 183, 357, 427]) (D:=[549, 1037, 1071, 1281, 3111, 3843, 7259]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_19_23 : Seeded case9_7_19_23 :=
  start (g:=18) (k:=1324) (n:=6883) (last:=399)
    (L:=[1, 3, 7, 9, 19, 21, 23, 57, 63, 69, 133, 161, 171, 207, 399]) (D:=[437, 483, 1197, 1311, 1449, 3059]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_19_29 : Seeded case9_7_19_29 :=
  start (g:=18) (k:=1444) (n:=8679) (last:=399)
    (L:=[1, 3, 7, 9, 19, 21, 29, 57, 63, 87, 133, 171, 203, 261, 399]) (D:=[551, 609, 1197, 1653, 1827, 3857]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_19_31 : Seeded case9_7_19_31 :=
  start (g:=46) (k:=1456) (n:=9277) (last:=399)
    (L:=[1, 3, 7, 9, 19, 21, 31, 57, 63, 93, 133, 171, 217, 279, 399]) (D:=[589, 651, 1197, 1767, 1953, 4123]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_19_37 : Seeded case9_7_19_37 :=
  start (g:=55) (k:=1168) (n:=11073) (last:=333)
    (L:=[1, 3, 7, 9, 19, 21, 37, 57, 63, 111, 133, 171, 259, 333]) (D:=[399, 703, 777, 1197, 2109, 2331, 4921]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_19_41 : Seeded case9_7_19_41 :=
  start (g:=55) (k:=1248) (n:=12270) (last:=369)
    (L:=[1, 3, 7, 9, 19, 21, 41, 57, 63, 123, 133, 171, 287, 369]) (D:=[399, 779, 861, 1197, 2337, 2583, 5453]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_19_43 : Seeded case9_7_19_43 :=
  start (g:=45) (k:=1298) (n:=12868) (last:=387)
    (L:=[1, 3, 7, 9, 19, 21, 43, 57, 63, 129, 133, 171, 301, 387]) (D:=[399, 817, 903, 1197, 2451, 2709, 5719]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_19_47 : Seeded case9_7_19_47 :=
  start (g:=62) (k:=1337) (n:=14065) (last:=399)
    (L:=[1, 3, 7, 9, 19, 21, 47, 57, 63, 133, 141, 171, 329, 399]) (D:=[423, 893, 987, 1197, 2679, 2961, 6251]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_19_53 : Seeded case9_7_19_53 :=
  start (g:=55) (k:=1410) (n:=15861) (last:=399)
    (L:=[1, 3, 7, 9, 19, 21, 53, 57, 63, 133, 159, 171, 371, 399]) (D:=[477, 1007, 1113, 1197, 3021, 3339, 7049]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_19_59 : Seeded case9_7_19_59 :=
  start (g:=55) (k:=1476) (n:=17656) (last:=413)
    (L:=[1, 3, 7, 9, 19, 21, 57, 59, 63, 133, 171, 177, 399, 413]) (D:=[531, 1121, 1197, 1239, 3363, 3717, 7847]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_19_61 : Seeded case9_7_19_61 :=
  start (g:=55) (k:=1498) (n:=18255) (last:=427)
    (L:=[1, 3, 7, 9, 19, 21, 57, 61, 63, 133, 171, 183, 399, 427]) (D:=[549, 1159, 1197, 1281, 3477, 3843, 8113]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_23_29 : Seeded case9_7_23_29 :=
  start (g:=18) (k:=1608) (n:=10506) (last:=483)
    (L:=[1, 3, 7, 9, 21, 23, 29, 63, 69, 87, 161, 203, 207, 261, 483]) (D:=[609, 667, 1449, 1827, 2001, 4669]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_23_31 : Seeded case9_7_23_31 :=
  start (g:=49) (k:=1617) (n:=11230) (last:=483)
    (L:=[1, 3, 7, 9, 21, 23, 31, 63, 69, 93, 161, 207, 217, 279, 483]) (D:=[651, 713, 1449, 1953, 2139, 4991]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_23_37 : Seeded case9_7_23_37 :=
  start (g:=18) (k:=1285) (n:=13404) (last:=333)
    (L:=[1, 3, 7, 9, 21, 23, 37, 63, 69, 111, 161, 207, 259, 333]) (D:=[483, 777, 851, 1449, 2331, 2553, 5957]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_23_41 : Seeded case9_7_23_41 :=
  start (g:=59) (k:=1324) (n:=14853) (last:=369)
    (L:=[1, 3, 7, 9, 21, 23, 41, 63, 69, 123, 161, 207, 287, 369]) (D:=[483, 861, 943, 1449, 2583, 2829, 6601]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_23_43 : Seeded case9_7_23_43 :=
  start (g:=58) (k:=1365) (n:=15577) (last:=387)
    (L:=[1, 3, 7, 9, 21, 23, 43, 63, 69, 129, 161, 207, 301, 387]) (D:=[483, 903, 989, 1449, 2709, 2967, 6923]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_23_47 : Seeded case9_7_23_47 :=
  start (g:=65) (k:=1438) (n:=17026) (last:=423)
    (L:=[1, 3, 7, 9, 21, 23, 47, 63, 69, 141, 161, 207, 329, 423]) (D:=[483, 987, 1081, 1449, 2961, 3243, 7567]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_23_53 : Seeded case9_7_23_53 :=
  start (g:=68) (k:=1555) (n:=19200) (last:=477)
    (L:=[1, 3, 7, 9, 21, 23, 53, 63, 69, 159, 161, 207, 371, 477]) (D:=[483, 1113, 1219, 1449, 3339, 3657, 8533]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_29_31 : Seeded case9_7_29_31 :=
  start (g:=86) (k:=1217) (n:=14160) (last:=279)
    (L:=[1, 3, 7, 9, 21, 29, 31, 63, 87, 93, 203, 217, 261, 279]) (D:=[609, 651, 899, 1827, 1953, 2697, 6293]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_29_37 : Seeded case9_7_29_37 :=
  start (g:=89) (k:=1334) (n:=16900) (last:=333)
    (L:=[1, 3, 7, 9, 21, 29, 37, 63, 87, 111, 203, 259, 261, 333]) (D:=[609, 777, 1073, 1827, 2331, 3219, 7511]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_29_41 : Seeded case9_7_29_41 :=
  start (g:=68) (k:=1435) (n:=18727) (last:=369)
    (L:=[1, 3, 7, 9, 21, 29, 41, 63, 87, 123, 203, 261, 287, 369]) (D:=[609, 861, 1189, 1827, 2583, 3567, 8323]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_29_43 : Seeded case9_7_29_43 :=
  start (g:=86) (k:=1457) (n:=19641) (last:=387)
    (L:=[1, 3, 7, 9, 21, 29, 43, 63, 87, 129, 203, 261, 301, 387]) (D:=[609, 903, 1247, 1827, 2709, 3741, 8729]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_29_47 : Seeded case9_7_29_47 :=
  start (g:=65) (k:=1135) (n:=21468) (last:=329)
    (L:=[1, 3, 7, 9, 21, 29, 47, 63, 87, 141, 203, 261, 329]) (D:=[423, 609, 987, 1363, 1827, 2961, 4089, 9541]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_31_37 : Seeded case9_7_31_37 :=
  start (g:=86) (k:=1377) (n:=18066) (last:=333)
    (L:=[1, 3, 7, 9, 21, 31, 37, 63, 93, 111, 217, 259, 279, 333]) (D:=[651, 777, 1147, 1953, 2331, 3441, 8029]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_31_41 : Seeded case9_7_31_41 :=
  start (g:=99) (k:=1444) (n:=20019) (last:=369)
    (L:=[1, 3, 7, 9, 21, 31, 41, 63, 93, 123, 217, 279, 287, 369]) (D:=[651, 861, 1271, 1953, 2583, 3813, 8897]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_31_43 : Seeded case9_7_31_43 :=
  start (g:=120) (k:=1463) (n:=20995) (last:=387)
    (L:=[1, 3, 7, 9, 21, 31, 43, 63, 93, 129, 217, 279, 301, 387]) (D:=[651, 903, 1333, 1953, 2709, 3999, 9331]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_31_47 : Seeded case9_7_31_47 :=
  start (g:=49) (k:=1191) (n:=22948) (last:=329)
    (L:=[1, 3, 7, 9, 21, 31, 47, 63, 93, 141, 217, 279, 329]) (D:=[423, 651, 987, 1457, 1953, 2961, 4371, 10199]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_37_41 : Seeded case9_7_37_41 :=
  start (g:=146) (k:=1148) (n:=23893) (last:=333)
    (L:=[1, 3, 7, 9, 21, 37, 41, 63, 111, 123, 259, 287, 333]) (D:=[369, 777, 861, 1517, 2331, 2583, 4551, 10619]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_37_43 : Seeded case9_7_37_43 :=
  start (g:=98) (k:=1218) (n:=25059) (last:=333)
    (L:=[1, 3, 7, 9, 21, 37, 43, 63, 111, 129, 259, 301, 333]) (D:=[387, 777, 903, 1591, 2331, 2709, 4773, 11137]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_37_47 : Seeded case9_7_37_47 :=
  start (g:=294) (k:=1066) (n:=27390) (last:=333)
    (L:=[1, 3, 7, 9, 21, 37, 47, 63, 111, 141, 259, 329, 333]) (D:=[423, 777, 987, 1739, 2331, 2961, 5217, 12173]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_41_43 : Seeded case9_7_41_43 :=
  start (g:=102) (k:=1294) (n:=27768) (last:=369)
    (L:=[1, 3, 7, 9, 21, 41, 43, 63, 123, 129, 287, 301, 369]) (D:=[387, 861, 903, 1763, 2583, 2709, 5289, 12341]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_41_47 : Seeded case9_7_41_47 :=
  start (g:=310) (k:=1130) (n:=30351) (last:=369)
    (L:=[1, 3, 7, 9, 21, 41, 47, 63, 123, 141, 287, 329, 369]) (D:=[423, 861, 987, 1927, 2583, 2961, 5781, 13489, 17343]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_7_43_47 : Seeded case9_7_43_47 :=
  start (g:=296) (k:=1184) (n:=31831) (last:=387)
    (L:=[1, 3, 7, 9, 21, 43, 47, 63, 129, 141, 301, 329, 387]) (D:=[423, 903, 987, 2021, 2709, 2961, 6063, 14147, 18189]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_11_13_17 : Seeded case9_11_13_17 :=
  start (g:=35) (k:=1490) (n:=5470) (last:=429)
    (L:=[1, 3, 9, 11, 13, 17, 33, 39, 51, 99, 117, 143, 153, 187, 221, 429]) (D:=[561, 663, 1287, 1683]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_11_13_19 : Seeded case9_11_13_19 :=
  start (g:=38) (k:=1561) (n:=6114) (last:=429)
    (L:=[1, 3, 9, 11, 13, 19, 33, 39, 57, 99, 117, 143, 171, 209, 247, 429]) (D:=[627, 741, 1287, 1881, 2223]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_11_13_23 : Seeded case9_11_13_23 :=
  start (g:=41) (k:=1277) (n:=7401) (last:=299)
    (L:=[1, 3, 9, 11, 13, 23, 33, 39, 69, 99, 117, 143, 207, 253, 299]) (D:=[429, 759, 897, 1287, 2277, 2691]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_11_13_29 : Seeded case9_11_13_29 :=
  start (g:=35) (k:=1505) (n:=9331) (last:=377)
    (L:=[1, 3, 9, 11, 13, 29, 33, 39, 87, 99, 117, 143, 261, 319, 377]) (D:=[429, 957, 1131, 1287, 2871, 3393]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_11_13_31 : Seeded case9_11_13_31 :=
  start (g:=38) (k:=1173) (n:=9975) (last:=341)
    (L:=[1, 3, 9, 11, 13, 31, 33, 39, 93, 99, 117, 143, 279, 341]) (D:=[403, 429, 1023, 1209, 1287, 3069, 3627]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_11_13_37 : Seeded case9_11_13_37 :=
  start (g:=78) (k:=1277) (n:=11905) (last:=407)
    (L:=[1, 3, 9, 11, 13, 33, 37, 39, 99, 111, 117, 143, 333, 407]) (D:=[429, 481, 1221, 1287, 1443, 3663, 4329]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_11_13_41 : Seeded case9_11_13_41 :=
  start (g:=79) (k:=1350) (n:=13192) (last:=429)
    (L:=[1, 3, 9, 11, 13, 33, 39, 41, 99, 117, 123, 143, 369, 429]) (D:=[451, 533, 1287, 1353, 1599, 4059, 4797]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_11_13_43 : Seeded case9_11_13_43 :=
  start (g:=78) (k:=1377) (n:=13836) (last:=429)
    (L:=[1, 3, 9, 11, 13, 33, 39, 43, 99, 117, 129, 143, 387, 429]) (D:=[473, 559, 1287, 1419, 1677, 4257, 5031]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_11_13_47 : Seeded case9_11_13_47 :=
  start (g:=79) (k:=1428) (n:=15123) (last:=429)
    (L:=[1, 3, 9, 11, 13, 33, 39, 47, 99, 117, 141, 143, 423, 429]) (D:=[517, 611, 1287, 1551, 1833, 4653, 5499]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_11_17_19 : Seeded case9_11_17_19 :=
  start (g:=35) (k:=1307) (n:=7995) (last:=323)
    (L:=[1, 3, 9, 11, 17, 19, 33, 51, 57, 99, 153, 171, 187, 209, 323]) (D:=[561, 627, 969, 1683, 1881, 2907]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_11_17_23 : Seeded case9_11_17_23 :=
  start (g:=58) (k:=1448) (n:=9678) (last:=391)
    (L:=[1, 3, 9, 11, 17, 23, 33, 51, 69, 99, 153, 187, 207, 253, 391]) (D:=[561, 759, 1173, 1683, 2277, 3519]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_11_17_29 : Seeded case9_11_17_29 :=
  start (g:=35) (k:=1224) (n:=12202) (last:=319)
    (L:=[1, 3, 9, 11, 17, 29, 33, 51, 87, 99, 153, 187, 261, 319]) (D:=[493, 561, 957, 1479, 1683, 2871, 4437]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_11_17_31 : Seeded case9_11_17_31 :=
  start (g:=39) (k:=1268) (n:=13044) (last:=341)
    (L:=[1, 3, 9, 11, 17, 31, 33, 51, 93, 99, 153, 187, 279, 341]) (D:=[527, 561, 1023, 1581, 1683, 3069, 4743]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_11_17_37 : Seeded case9_11_17_37 :=
  start (g:=86) (k:=1365) (n:=15568) (last:=407)
    (L:=[1, 3, 9, 11, 17, 33, 37, 51, 99, 111, 153, 187, 333, 407]) (D:=[561, 629, 1221, 1683, 1887, 3663, 5661]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_11_17_41 : Seeded case9_11_17_41 :=
  start (g:=90) (k:=1457) (n:=17251) (last:=451)
    (L:=[1, 3, 9, 11, 17, 33, 41, 51, 99, 123, 153, 187, 369, 451]) (D:=[561, 697, 1353, 1683, 2091, 4059, 6273]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_11_17_43 : Seeded case9_11_17_43 :=
  start (g:=49) (k:=1546) (n:=18093) (last:=473)
    (L:=[1, 3, 9, 11, 17, 33, 43, 51, 99, 129, 153, 187, 387, 473]) (D:=[561, 731, 1419, 1683, 2193, 4257, 6579]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_11_19_23 : Seeded case9_11_19_23 :=
  start (g:=74) (k:=1526) (n:=10816) (last:=437)
    (L:=[1, 3, 9, 11, 19, 23, 33, 57, 69, 99, 171, 207, 209, 253, 437]) (D:=[627, 759, 1311, 1881, 2277, 3933]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_11_19_29 : Seeded case9_11_19_29 :=
  start (g:=35) (k:=1272) (n:=13638) (last:=319)
    (L:=[1, 3, 9, 11, 19, 29, 33, 57, 87, 99, 171, 209, 261, 319]) (D:=[551, 627, 957, 1653, 1881, 2871, 4959]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_11_19_31 : Seeded case9_11_19_31 :=
  start (g:=82) (k:=1273) (n:=14578) (last:=341)
    (L:=[1, 3, 9, 11, 19, 31, 33, 57, 93, 99, 171, 209, 279, 341]) (D:=[589, 627, 1023, 1767, 1881, 3069, 5301]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_11_19_37 : Seeded case9_11_19_37 :=
  start (g:=35) (k:=1464) (n:=17400) (last:=407)
    (L:=[1, 3, 9, 11, 19, 33, 37, 57, 99, 111, 171, 209, 333, 407]) (D:=[627, 703, 1221, 1881, 2109, 3663, 6327]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_11_19_41 : Seeded case9_11_19_41 :=
  start (g:=158) (k:=1437) (n:=19281) (last:=451)
    (L:=[1, 3, 9, 11, 19, 33, 41, 57, 99, 123, 171, 209, 369, 451]) (D:=[627, 779, 1353, 1881, 2337, 4059, 7011]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_11_19_43 : Seeded case9_11_19_43 :=
  start (g:=126) (k:=1517) (n:=20221) (last:=473)
    (L:=[1, 3, 9, 11, 19, 33, 43, 57, 99, 129, 171, 209, 387, 473]) (D:=[627, 817, 1419, 1881, 2451, 4257, 7353]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_11_23_29 : Seeded case9_11_23_29 :=
  start (g:=58) (k:=1345) (n:=16509) (last:=319)
    (L:=[1, 3, 9, 11, 23, 29, 33, 69, 87, 99, 207, 253, 261, 319]) (D:=[667, 759, 957, 2001, 2277, 2871, 6003]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_11_23_31 : Seeded case9_11_23_31 :=
  start (g:=118) (k:=1333) (n:=17647) (last:=341)
    (L:=[1, 3, 9, 11, 23, 31, 33, 69, 93, 99, 207, 253, 279, 341]) (D:=[713, 759, 1023, 2139, 2277, 3069, 6417]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_11_23_37 : Seeded case9_11_23_37 :=
  start (g:=199) (k:=1396) (n:=21063) (last:=407)
    (L:=[1, 3, 9, 11, 23, 33, 37, 69, 99, 111, 207, 253, 333, 407]) (D:=[759, 851, 1221, 2277, 2553, 3663, 7659, 9361]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_11_23_41 : Seeded case9_11_23_41 :=
  start (g:=162) (k:=1078) (n:=23340) (last:=369)
    (L:=[1, 3, 9, 11, 23, 33, 41, 69, 99, 123, 207, 253, 369]) (D:=[451, 759, 943, 1353, 2277, 2829, 4059, 8487, 10373]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_11_29_31 : Seeded case9_11_29_31 :=
  start (g:=208) (k:=1046) (n:=22251) (last:=319)
    (L:=[1, 3, 9, 11, 29, 31, 33, 87, 93, 99, 261, 279, 319]) (D:=[341, 899, 957, 1023, 2697, 2871, 3069, 8091, 9889]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_11_29_37 : Seeded case9_11_29_37 :=
  start (g:=325) (k:=1007) (n:=26557) (last:=333)
    (L:=[1, 3, 9, 11, 29, 33, 37, 87, 99, 111, 261, 319, 333]) (D:=[407, 957, 1073, 1221, 2871, 3219, 3663, 9657, 11803]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed9_11_31_37 : Seeded case9_11_31_37 :=
  start (g:=118) (k:=1262) (n:=28389) (last:=341)
    (L:=[1, 3, 9, 11, 31, 33, 37, 93, 99, 111, 279, 333, 341]) (D:=[407, 1023, 1147, 1221, 3069, 3441, 3663, 10323, 12617]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed3_13_17_19 : Seeded case3_13_17_19 :=
  start (g:=38) (k:=1212) (n:=34642) (last:=247)
    (L:=[1, 3, 11, 13, 17, 19, 33, 39, 51, 57, 143, 187, 209, 221, 247]) (D:=[323, 429, 561, 627, 663, 741, 969, 2431, 2717, 3553, 4199, 7293, 8151, 10659]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed3_13_17_23 : Seeded case3_13_17_23 :=
  start (g:=22) (k:=1340) (n:=41935) (last:=299)
    (L:=[1, 3, 11, 13, 17, 23, 33, 39, 51, 69, 143, 187, 221, 253, 299]) (D:=[391, 429, 561, 663, 759, 897, 1173, 2431, 3289, 4301, 5083, 7293, 9867, 12903]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed3_13_17_29 : Seeded case3_13_17_29 :=
  start (g:=38) (k:=1492) (n:=52875) (last:=377)
    (L:=[1, 3, 11, 13, 17, 29, 33, 39, 51, 87, 143, 187, 221, 319, 377]) (D:=[429, 493, 561, 663, 957, 1131, 1479, 2431, 4147, 5423, 6409, 7293, 12441, 16269]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed3_13_17_31 : Seeded case3_13_17_31 :=
  start (g:=38) (k:=1548) (n:=56521) (last:=403)
    (L:=[1, 3, 11, 13, 17, 31, 33, 39, 51, 93, 143, 187, 221, 341, 403]) (D:=[429, 527, 561, 663, 1023, 1209, 1581, 2431, 4433, 5797, 6851, 7293, 13299, 17391]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed3_13_17_37 : Seeded case3_13_17_37 :=
  start (g:=35) (k:=1238) (n:=67461) (last:=407)
    (L:=[1, 3, 11, 13, 17, 33, 37, 39, 51, 111, 143, 187, 221, 407]) (D:=[429, 481, 561, 629, 663, 1221, 1443, 1887, 2431, 5291, 6919, 7293, 8177, 15873, 20757]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed3_13_17_41 : Seeded case3_13_17_41 :=
  start (g:=38) (k:=1273) (n:=74754) (last:=429)
    (L:=[1, 3, 11, 13, 17, 33, 39, 41, 51, 123, 143, 187, 221, 429]) (D:=[451, 533, 561, 663, 697, 1353, 1599, 2091, 2431, 5863, 7293, 7667, 9061, 17589, 23001]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed3_13_17_43 : Seeded case3_13_17_43 :=
  start (g:=38) (k:=1281) (n:=78400) (last:=429)
    (L:=[1, 3, 11, 13, 17, 33, 39, 43, 51, 129, 143, 187, 221, 429]) (D:=[473, 559, 561, 663, 731, 1419, 1677, 2193, 2431, 6149, 7293, 8041, 9503, 18447, 24123]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed3_13_19_23 : Seeded case3_13_19_23 :=
  start (g:=41) (k:=1377) (n:=46869) (last:=299)
    (L:=[1, 3, 11, 13, 19, 23, 33, 39, 57, 69, 143, 209, 247, 253, 299]) (D:=[429, 437, 627, 741, 759, 897, 1311, 2717, 3289, 4807, 5681, 8151, 9867, 14421]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed3_13_19_29 : Seeded case3_13_19_29 :=
  start (g:=38) (k:=1171) (n:=59095) (last:=319)
    (L:=[1, 3, 11, 13, 19, 29, 33, 39, 57, 87, 143, 209, 247, 319]) (D:=[377, 429, 551, 627, 741, 957, 1131, 1653, 2717, 4147, 6061, 7163, 8151, 12441, 18183]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed3_13_19_31 : Seeded case3_13_19_31 :=
  start (g:=41) (k:=1198) (n:=63171) (last:=341)
    (L:=[1, 3, 11, 13, 19, 31, 33, 39, 57, 93, 143, 209, 247, 341]) (D:=[403, 429, 589, 627, 741, 1023, 1209, 1767, 2717, 4433, 6479, 7657, 8151, 13299, 19437]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed3_13_19_37 : Seeded case3_13_19_37 :=
  start (g:=78) (k:=1251) (n:=75397) (last:=407)
    (L:=[1, 3, 11, 13, 19, 33, 37, 39, 57, 111, 143, 209, 247, 407]) (D:=[429, 481, 627, 703, 741, 1221, 1443, 2109, 2717, 5291, 7733, 8151, 9139, 15873, 23199]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed3_13_19_41 : Seeded case3_13_19_41 :=
  start (g:=38) (k:=1329) (n:=83548) (last:=429)
    (L:=[1, 3, 11, 13, 19, 33, 39, 41, 57, 123, 143, 209, 247, 429]) (D:=[451, 533, 627, 741, 779, 1353, 1599, 2337, 2717, 5863, 8151, 8569, 10127, 17589, 25707]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed3_13_23_29 : Seeded case3_13_23_29 :=
  start (g:=31) (k:=1290) (n:=71536) (last:=319)
    (L:=[1, 3, 11, 13, 23, 29, 33, 39, 69, 87, 143, 253, 299, 319]) (D:=[377, 429, 667, 759, 897, 957, 1131, 2001, 3289, 4147, 7337, 8671, 9867, 12441, 22011]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed3_13_23_31 : Seeded case3_13_23_31 :=
  start (g:=41) (k:=1310) (n:=76470) (last:=341)
    (L:=[1, 3, 11, 13, 23, 31, 33, 39, 69, 93, 143, 253, 299, 341]) (D:=[403, 429, 713, 759, 897, 1023, 1209, 2139, 3289, 4433, 7843, 9269, 9867, 13299, 23529]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed3_13_23_37 : Seeded case3_13_23_37 :=
  start (g:=32) (k:=1409) (n:=91270) (last:=407)
    (L:=[1, 3, 11, 13, 23, 33, 37, 39, 69, 111, 143, 253, 299, 407]) (D:=[429, 481, 759, 851, 897, 1221, 1443, 2553, 3289, 5291, 9361, 9867, 11063, 15873, 28083]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed3_13_23_41 : Seeded case3_13_23_41 :=
  start (g:=32) (k:=1447) (n:=101137) (last:=429)
    (L:=[1, 3, 11, 13, 23, 33, 39, 41, 69, 123, 143, 253, 299, 429]) (D:=[451, 533, 759, 897, 943, 1353, 1599, 2829, 3289, 5863, 9867, 10373, 12259, 17589, 31119]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed3_13_29_31 : Seeded case3_13_29_31 :=
  start (g:=38) (k:=1481) (n:=96418) (last:=377)
    (L:=[1, 3, 11, 13, 29, 31, 33, 39, 87, 93, 143, 319, 341, 377]) (D:=[403, 429, 899, 957, 1023, 1131, 1209, 2697, 4147, 4433, 9889, 11687, 12441, 13299, 29667, 35061]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed3_13_29_37 : Seeded case3_13_29_37 :=
  start (g:=107) (k:=1095) (n:=115080) (last:=377)
    (L:=[1, 3, 11, 13, 29, 33, 37, 39, 87, 111, 143, 319, 377]) (D:=[407, 429, 481, 957, 1073, 1131, 1221, 1443, 3219, 4147, 5291, 11803, 12441, 13949, 15873, 35409, 41847]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed3_13_31_37 : Seeded case3_13_31_37 :=
  start (g:=30) (k:=1228) (n:=123016) (last:=403)
    (L:=[1, 3, 11, 13, 31, 33, 37, 39, 93, 111, 143, 341, 403]) (D:=[407, 429, 481, 1023, 1147, 1209, 1221, 1443, 3441, 4433, 5291, 12617, 13299, 14911, 15873, 37851, 44733]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed3_17_19_23 : Seeded case3_17_19_23 :=
  start (g:=49) (k:=1206) (n:=61290) (last:=323)
    (L:=[1, 3, 11, 17, 19, 23, 33, 51, 57, 69, 187, 209, 253, 323]) (D:=[391, 437, 561, 627, 759, 969, 1173, 1311, 3553, 4301, 4807, 7429, 10659, 12903, 14421]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed3_17_19_29 : Seeded case3_17_19_29 :=
  start (g:=42) (k:=1303) (n:=77278) (last:=323)
    (L:=[1, 3, 11, 17, 19, 29, 33, 51, 57, 87, 187, 209, 319, 323]) (D:=[493, 551, 561, 627, 957, 969, 1479, 1653, 3553, 5423, 6061, 9367, 10659, 16269, 18183]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed3_17_19_31 : Seeded case3_17_19_31 :=
  start (g:=41) (k:=1334) (n:=82608) (last:=341)
    (L:=[1, 3, 11, 17, 19, 31, 33, 51, 57, 93, 187, 209, 323, 341]) (D:=[527, 561, 589, 627, 969, 1023, 1581, 1767, 3553, 5797, 6479, 10013, 10659, 17391, 19437, 30039]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed3_17_19_37 : Seeded case3_17_19_37 :=
  start (g:=46) (k:=1419) (n:=98596) (last:=407)
    (L:=[1, 3, 11, 17, 19, 33, 37, 51, 57, 111, 187, 209, 323, 407]) (D:=[561, 627, 629, 703, 969, 1221, 1887, 2109, 3553, 6919, 7733, 10659, 11951, 20757, 23199, 35853]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed3_17_23_29 : Seeded case3_17_23_29 :=
  start (g:=42) (k:=1431) (n:=93547) (last:=391)
    (L:=[1, 3, 11, 17, 23, 29, 33, 51, 69, 87, 187, 253, 319, 391]) (D:=[493, 561, 667, 759, 957, 1173, 1479, 2001, 4301, 5423, 7337, 11339, 12903, 16269, 22011, 34017]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed3_17_23_31 : Seeded case3_17_23_31 :=
  start (g:=39) (k:=1464) (n:=99999) (last:=391)
    (L:=[1, 3, 11, 17, 23, 31, 33, 51, 69, 93, 187, 253, 341, 391]) (D:=[527, 561, 713, 759, 1023, 1173, 1581, 2139, 4301, 5797, 7843, 12121, 12903, 17391, 23529, 36363]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed3_17_29_31 : Seeded case3_17_29_31 :=
  start (g:=106) (k:=1096) (n:=126085) (last:=341)
    (L:=[1, 3, 11, 17, 29, 31, 33, 51, 87, 93, 187, 319, 341]) (D:=[493, 527, 561, 899, 957, 1023, 1479, 1581, 2697, 5423, 5797, 9889, 15283, 16269, 17391, 29667, 45849]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed3_19_23_29 : Seeded case3_19_23_29 :=
  start (g:=50) (k:=1499) (n:=104553) (last:=437)
    (L:=[1, 3, 11, 19, 23, 29, 33, 57, 69, 87, 209, 253, 319, 437]) (D:=[551, 627, 667, 759, 957, 1311, 1653, 2001, 4807, 6061, 7337, 12673, 14421, 18183, 22011, 38019]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed3_19_23_31 : Seeded case3_19_23_31 :=
  start (g:=258) (k:=1321) (n:=111763) (last:=437)
    (L:=[1, 3, 11, 19, 23, 31, 33, 57, 69, 93, 209, 253, 341, 437]) (D:=[589, 627, 713, 759, 1023, 1311, 1767, 2139, 4807, 6479, 7843, 13547, 14421, 19437, 23529, 40641]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed3_19_29_31 : Seeded case3_19_29_31 :=
  start (g:=114) (k:=1118) (n:=140919) (last:=341)
    (L:=[1, 3, 11, 19, 29, 31, 33, 57, 87, 93, 209, 319, 341]) (D:=[551, 589, 627, 899, 957, 1023, 1653, 1767, 2697, 6061, 6479, 9889, 17081, 18183, 19437, 29667, 51243]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed3_23_29_31 : Seeded case3_23_29_31 :=
  start (g:=82) (k:=1210) (n:=170586) (last:=341)
    (L:=[1, 3, 11, 23, 29, 31, 33, 69, 87, 93, 253, 319, 341]) (D:=[667, 713, 759, 899, 957, 1023, 2001, 2139, 2697, 7337, 7843, 9889, 20677, 22011, 23529, 29667, 62031]) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_11_13 : scan case9_7_11_13 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_11_17 : scan case9_7_11_17 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_11_19 : scan case9_7_11_19 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_11_23 : scan case9_7_11_23 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_11_29 : scan case9_7_11_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_11_31 : scan case9_7_11_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_11_37 : scan case9_7_11_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_11_41 : scan case9_7_11_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_11_43 : scan case9_7_11_43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_11_47 : scan case9_7_11_47 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_11_53 : scan case9_7_11_53 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_11_59 : scan case9_7_11_59 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_11_61 : scan case9_7_11_61 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_11_67 : scan case9_7_11_67 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_11_71 : scan case9_7_11_71 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_11_73 : scan case9_7_11_73 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_11_79 : scan case9_7_11_79 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_11_83 : scan case9_7_11_83 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_11_89 : scan case9_7_11_89 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_13_17 : scan case9_7_13_17 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_13_19 : scan case9_7_13_19 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_13_23 : scan case9_7_13_23 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_13_29 : scan case9_7_13_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_13_31 : scan case9_7_13_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_13_37 : scan case9_7_13_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_13_41 : scan case9_7_13_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_13_43 : scan case9_7_13_43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_13_47 : scan case9_7_13_47 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_13_53 : scan case9_7_13_53 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_13_59 : scan case9_7_13_59 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_13_61 : scan case9_7_13_61 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_13_67 : scan case9_7_13_67 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_13_71 : scan case9_7_13_71 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_13_73 : scan case9_7_13_73 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_13_79 : scan case9_7_13_79 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_17_19 : scan case9_7_17_19 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_17_23 : scan case9_7_17_23 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_17_29 : scan case9_7_17_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_17_31 : scan case9_7_17_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_17_37 : scan case9_7_17_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_17_41 : scan case9_7_17_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_17_43 : scan case9_7_17_43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_17_47 : scan case9_7_17_47 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_17_53 : scan case9_7_17_53 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_17_59 : scan case9_7_17_59 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_17_61 : scan case9_7_17_61 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_19_23 : scan case9_7_19_23 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_19_29 : scan case9_7_19_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_19_31 : scan case9_7_19_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_19_37 : scan case9_7_19_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_19_41 : scan case9_7_19_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_19_43 : scan case9_7_19_43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_19_47 : scan case9_7_19_47 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_19_53 : scan case9_7_19_53 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_19_59 : scan case9_7_19_59 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_19_61 : scan case9_7_19_61 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_23_29 : scan case9_7_23_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_23_31 : scan case9_7_23_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_23_37 : scan case9_7_23_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_23_41 : scan case9_7_23_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_23_43 : scan case9_7_23_43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_23_47 : scan case9_7_23_47 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_23_53 : scan case9_7_23_53 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_29_31 : scan case9_7_29_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_29_37 : scan case9_7_29_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_29_41 : scan case9_7_29_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_29_43 : scan case9_7_29_43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_29_47 : scan case9_7_29_47 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_31_37 : scan case9_7_31_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_31_41 : scan case9_7_31_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_31_43 : scan case9_7_31_43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_31_47 : scan case9_7_31_47 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_37_41 : scan case9_7_37_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_37_43 : scan case9_7_37_43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_37_47 : scan case9_7_37_47 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_41_43 : scan case9_7_41_43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_41_47 : scan case9_7_41_47 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_7_43_47 : scan case9_7_43_47 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_11_13_17 : scan case9_11_13_17 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_11_13_19 : scan case9_11_13_19 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_11_13_23 : scan case9_11_13_23 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_11_13_29 : scan case9_11_13_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_11_13_31 : scan case9_11_13_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_11_13_37 : scan case9_11_13_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_11_13_41 : scan case9_11_13_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_11_13_43 : scan case9_11_13_43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_11_13_47 : scan case9_11_13_47 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_11_17_19 : scan case9_11_17_19 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_11_17_23 : scan case9_11_17_23 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_11_17_29 : scan case9_11_17_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_11_17_31 : scan case9_11_17_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_11_17_37 : scan case9_11_17_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_11_17_41 : scan case9_11_17_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_11_17_43 : scan case9_11_17_43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_11_19_23 : scan case9_11_19_23 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_11_19_29 : scan case9_11_19_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_11_19_31 : scan case9_11_19_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_11_19_37 : scan case9_11_19_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_11_19_41 : scan case9_11_19_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_11_19_43 : scan case9_11_19_43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_11_23_29 : scan case9_11_23_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_11_23_31 : scan case9_11_23_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_11_23_37 : scan case9_11_23_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_11_23_41 : scan case9_11_23_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_11_29_31 : scan case9_11_29_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_11_29_37 : scan case9_11_29_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan9_11_31_37 : scan case9_11_31_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan3_13_17_19 : scan case3_13_17_19 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan3_13_17_23 : scan case3_13_17_23 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan3_13_17_29 : scan case3_13_17_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan3_13_17_31 : scan case3_13_17_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan3_13_17_37 : scan case3_13_17_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan3_13_17_41 : scan case3_13_17_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan3_13_17_43 : scan case3_13_17_43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan3_13_19_23 : scan case3_13_19_23 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan3_13_19_29 : scan case3_13_19_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan3_13_19_31 : scan case3_13_19_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan3_13_19_37 : scan case3_13_19_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan3_13_19_41 : scan case3_13_19_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan3_13_23_29 : scan case3_13_23_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan3_13_23_31 : scan case3_13_23_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan3_13_23_37 : scan case3_13_23_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan3_13_23_41 : scan case3_13_23_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan3_13_29_31 : scan case3_13_29_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan3_13_29_37 : scan case3_13_29_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan3_13_31_37 : scan case3_13_31_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan3_17_19_23 : scan case3_17_19_23 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan3_17_19_29 : scan case3_17_19_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan3_17_19_31 : scan case3_17_19_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan3_17_19_37 : scan case3_17_19_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan3_17_23_29 : scan case3_17_23_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan3_17_23_31 : scan case3_17_23_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan3_17_29_31 : scan case3_17_29_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan3_19_23_29 : scan case3_19_23_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan3_19_23_31 : scan case3_19_23_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan3_19_29_31 : scan case3_19_29_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan3_23_29_31 : scan case3_23_29_31 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem verified : ∀ C ∈ casesList, Seeded C ∧ scan C = true := by
  simp only [casesList,List.forall_mem_cons]
  exact ⟨⟨seed9_7_11_13,scan9_7_11_13⟩,
    ⟨seed9_7_11_17,scan9_7_11_17⟩,
    ⟨seed9_7_11_19,scan9_7_11_19⟩,
    ⟨seed9_7_11_23,scan9_7_11_23⟩,
    ⟨seed9_7_11_29,scan9_7_11_29⟩,
    ⟨seed9_7_11_31,scan9_7_11_31⟩,
    ⟨seed9_7_11_37,scan9_7_11_37⟩,
    ⟨seed9_7_11_41,scan9_7_11_41⟩,
    ⟨seed9_7_11_43,scan9_7_11_43⟩,
    ⟨seed9_7_11_47,scan9_7_11_47⟩,
    ⟨seed9_7_11_53,scan9_7_11_53⟩,
    ⟨seed9_7_11_59,scan9_7_11_59⟩,
    ⟨seed9_7_11_61,scan9_7_11_61⟩,
    ⟨seed9_7_11_67,scan9_7_11_67⟩,
    ⟨seed9_7_11_71,scan9_7_11_71⟩,
    ⟨seed9_7_11_73,scan9_7_11_73⟩,
    ⟨seed9_7_11_79,scan9_7_11_79⟩,
    ⟨seed9_7_11_83,scan9_7_11_83⟩,
    ⟨seed9_7_11_89,scan9_7_11_89⟩,
    ⟨seed9_7_13_17,scan9_7_13_17⟩,
    ⟨seed9_7_13_19,scan9_7_13_19⟩,
    ⟨seed9_7_13_23,scan9_7_13_23⟩,
    ⟨seed9_7_13_29,scan9_7_13_29⟩,
    ⟨seed9_7_13_31,scan9_7_13_31⟩,
    ⟨seed9_7_13_37,scan9_7_13_37⟩,
    ⟨seed9_7_13_41,scan9_7_13_41⟩,
    ⟨seed9_7_13_43,scan9_7_13_43⟩,
    ⟨seed9_7_13_47,scan9_7_13_47⟩,
    ⟨seed9_7_13_53,scan9_7_13_53⟩,
    ⟨seed9_7_13_59,scan9_7_13_59⟩,
    ⟨seed9_7_13_61,scan9_7_13_61⟩,
    ⟨seed9_7_13_67,scan9_7_13_67⟩,
    ⟨seed9_7_13_71,scan9_7_13_71⟩,
    ⟨seed9_7_13_73,scan9_7_13_73⟩,
    ⟨seed9_7_13_79,scan9_7_13_79⟩,
    ⟨seed9_7_17_19,scan9_7_17_19⟩,
    ⟨seed9_7_17_23,scan9_7_17_23⟩,
    ⟨seed9_7_17_29,scan9_7_17_29⟩,
    ⟨seed9_7_17_31,scan9_7_17_31⟩,
    ⟨seed9_7_17_37,scan9_7_17_37⟩,
    ⟨seed9_7_17_41,scan9_7_17_41⟩,
    ⟨seed9_7_17_43,scan9_7_17_43⟩,
    ⟨seed9_7_17_47,scan9_7_17_47⟩,
    ⟨seed9_7_17_53,scan9_7_17_53⟩,
    ⟨seed9_7_17_59,scan9_7_17_59⟩,
    ⟨seed9_7_17_61,scan9_7_17_61⟩,
    ⟨seed9_7_19_23,scan9_7_19_23⟩,
    ⟨seed9_7_19_29,scan9_7_19_29⟩,
    ⟨seed9_7_19_31,scan9_7_19_31⟩,
    ⟨seed9_7_19_37,scan9_7_19_37⟩,
    ⟨seed9_7_19_41,scan9_7_19_41⟩,
    ⟨seed9_7_19_43,scan9_7_19_43⟩,
    ⟨seed9_7_19_47,scan9_7_19_47⟩,
    ⟨seed9_7_19_53,scan9_7_19_53⟩,
    ⟨seed9_7_19_59,scan9_7_19_59⟩,
    ⟨seed9_7_19_61,scan9_7_19_61⟩,
    ⟨seed9_7_23_29,scan9_7_23_29⟩,
    ⟨seed9_7_23_31,scan9_7_23_31⟩,
    ⟨seed9_7_23_37,scan9_7_23_37⟩,
    ⟨seed9_7_23_41,scan9_7_23_41⟩,
    ⟨seed9_7_23_43,scan9_7_23_43⟩,
    ⟨seed9_7_23_47,scan9_7_23_47⟩,
    ⟨seed9_7_23_53,scan9_7_23_53⟩,
    ⟨seed9_7_29_31,scan9_7_29_31⟩,
    ⟨seed9_7_29_37,scan9_7_29_37⟩,
    ⟨seed9_7_29_41,scan9_7_29_41⟩,
    ⟨seed9_7_29_43,scan9_7_29_43⟩,
    ⟨seed9_7_29_47,scan9_7_29_47⟩,
    ⟨seed9_7_31_37,scan9_7_31_37⟩,
    ⟨seed9_7_31_41,scan9_7_31_41⟩,
    ⟨seed9_7_31_43,scan9_7_31_43⟩,
    ⟨seed9_7_31_47,scan9_7_31_47⟩,
    ⟨seed9_7_37_41,scan9_7_37_41⟩,
    ⟨seed9_7_37_43,scan9_7_37_43⟩,
    ⟨seed9_7_37_47,scan9_7_37_47⟩,
    ⟨seed9_7_41_43,scan9_7_41_43⟩,
    ⟨seed9_7_41_47,scan9_7_41_47⟩,
    ⟨seed9_7_43_47,scan9_7_43_47⟩,
    ⟨seed9_11_13_17,scan9_11_13_17⟩,
    ⟨seed9_11_13_19,scan9_11_13_19⟩,
    ⟨seed9_11_13_23,scan9_11_13_23⟩,
    ⟨seed9_11_13_29,scan9_11_13_29⟩,
    ⟨seed9_11_13_31,scan9_11_13_31⟩,
    ⟨seed9_11_13_37,scan9_11_13_37⟩,
    ⟨seed9_11_13_41,scan9_11_13_41⟩,
    ⟨seed9_11_13_43,scan9_11_13_43⟩,
    ⟨seed9_11_13_47,scan9_11_13_47⟩,
    ⟨seed9_11_17_19,scan9_11_17_19⟩,
    ⟨seed9_11_17_23,scan9_11_17_23⟩,
    ⟨seed9_11_17_29,scan9_11_17_29⟩,
    ⟨seed9_11_17_31,scan9_11_17_31⟩,
    ⟨seed9_11_17_37,scan9_11_17_37⟩,
    ⟨seed9_11_17_41,scan9_11_17_41⟩,
    ⟨seed9_11_17_43,scan9_11_17_43⟩,
    ⟨seed9_11_19_23,scan9_11_19_23⟩,
    ⟨seed9_11_19_29,scan9_11_19_29⟩,
    ⟨seed9_11_19_31,scan9_11_19_31⟩,
    ⟨seed9_11_19_37,scan9_11_19_37⟩,
    ⟨seed9_11_19_41,scan9_11_19_41⟩,
    ⟨seed9_11_19_43,scan9_11_19_43⟩,
    ⟨seed9_11_23_29,scan9_11_23_29⟩,
    ⟨seed9_11_23_31,scan9_11_23_31⟩,
    ⟨seed9_11_23_37,scan9_11_23_37⟩,
    ⟨seed9_11_23_41,scan9_11_23_41⟩,
    ⟨seed9_11_29_31,scan9_11_29_31⟩,
    ⟨seed9_11_29_37,scan9_11_29_37⟩,
    ⟨seed9_11_31_37,scan9_11_31_37⟩,
    ⟨seed3_13_17_19,scan3_13_17_19⟩,
    ⟨seed3_13_17_23,scan3_13_17_23⟩,
    ⟨seed3_13_17_29,scan3_13_17_29⟩,
    ⟨seed3_13_17_31,scan3_13_17_31⟩,
    ⟨seed3_13_17_37,scan3_13_17_37⟩,
    ⟨seed3_13_17_41,scan3_13_17_41⟩,
    ⟨seed3_13_17_43,scan3_13_17_43⟩,
    ⟨seed3_13_19_23,scan3_13_19_23⟩,
    ⟨seed3_13_19_29,scan3_13_19_29⟩,
    ⟨seed3_13_19_31,scan3_13_19_31⟩,
    ⟨seed3_13_19_37,scan3_13_19_37⟩,
    ⟨seed3_13_19_41,scan3_13_19_41⟩,
    ⟨seed3_13_23_29,scan3_13_23_29⟩,
    ⟨seed3_13_23_31,scan3_13_23_31⟩,
    ⟨seed3_13_23_37,scan3_13_23_37⟩,
    ⟨seed3_13_23_41,scan3_13_23_41⟩,
    ⟨seed3_13_29_31,scan3_13_29_31⟩,
    ⟨seed3_13_29_37,scan3_13_29_37⟩,
    ⟨seed3_13_31_37,scan3_13_31_37⟩,
    ⟨seed3_17_19_23,scan3_17_19_23⟩,
    ⟨seed3_17_19_29,scan3_17_19_29⟩,
    ⟨seed3_17_19_31,scan3_17_19_31⟩,
    ⟨seed3_17_19_37,scan3_17_19_37⟩,
    ⟨seed3_17_23_29,scan3_17_23_29⟩,
    ⟨seed3_17_23_31,scan3_17_23_31⟩,
    ⟨seed3_17_29_31,scan3_17_29_31⟩,
    ⟨seed3_19_23_29,scan3_19_23_29⟩,
    ⟨seed3_19_23_31,scan3_19_23_31⟩,
    ⟨seed3_19_29_31,scan3_19_29_31⟩,
    ⟨seed3_23_29_31,scan3_23_29_31⟩, by simp⟩

theorem filtered {n : ℕ} (ha : n.Abundant)
    (h : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors,d) - 2*n) :
    let E : ℤ := (ArithmeticFunction.sigma 1 n : ℤ) - 2*(n:ℤ)
    ∃ T ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ T, (d : ℤ)) = E := by
  obtain ⟨T,sub,s⟩ := h
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have val : (∑ d ∈ T, (d:ℤ)) = (ArithmeticFunction.sigma 1 n:ℤ) - 2*(n:ℤ) := by
    rw [ArithmeticFunction.sigma_one_apply,← Nat.cast_sum,s,Nat.cast_sub ab.le]
    push_cast
    rfl
  refine ⟨T,?_,val⟩
  intro d hd
  refine mem_filter.mpr ⟨sub hd,?_⟩
  rw [← val]
  exact single_le_sum (fun x _ => Int.natCast_nonneg x) hd

end OMA.MixedSevenEleven

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro b q j low no5 branch hb hq _hq3 cop largest _n bound odd abundant primitive three many
  intro _E _P _D _r _R _G _hd _hr _eq _lo _hi _gap _dvd _pos _cover
  exact OMA.MixedSevenEleven.filtered abundant (OMA.MixedSevenEleven.represent OMA.MixedSevenEleven.verified
    b q j hb hq largest low no5 branch cop three bound odd abundant primitive many)

