import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Tactic

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3: hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1
-- Credit: @para1lel
-- H3 := ∀ b q j : ℕ, b.factorization 3 ≤ 1 → 5 ∣ b → 3 ≤ b.factorization 5 → b.factorization 5 < 16 →     1 < b → q.Prime → 3 ≤ q → b.Coprime q →     (∀ p ∈ b.primeFactors, p < q) →     let n := b*q^(j+2)     n < 10^21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →     5 < n.primeFactors.card →     let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)     let P := ∑ d ∈ b.properDivisors, (d : ℤ)     let D := (b : ℤ)-P     let r := (2*P)%D     let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x     let G : ℤ := Nat.gcd (sigma 1 b) (2*b)     0 < D → 0 < r → (q : ℤ) = (2*P)/D+2 →     r*(q:ℤ)^(j+1) < 2*P+D → 2*P+D < r*(q:ℤ)^(j+2) →     (¬ ∃ s ⊆ b.divisors, (∑ d ∈ s, (d : ℤ)) = E) →     G ∣ E → 0 < E →     (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2*g+1)*(2*L+8*g+8) ≤ P →       (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →       (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →       E < L ∧ G < L) →     ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E

/- The coordinate and geometric bounds adapt the neighboring ≥20 valuation
   proof and AndrewRegnier's PR #15985. As in the 14–19 branch, a table of
   seeds supplies subset sums and a modular certificate excludes small gaps.
   Here each seed is 3·5³·p·q. Primitive deficiency forces each later prime
   below one thirty-second of the preceding product. This allows a block of
   six residue shifts in lifting, even when the later primes exceed the seed.
   The sieve uses the next-prime slope bound and the repeated largest prime
   to narrow its search at every recursive step. -/

namespace OMA.FiveThree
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

def powers (p cap m s : ℕ) (f : ℕ → ℕ → Bool) : Bool := powLoop p cap f 26 m s s

def ceiling (m u : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if m*(i*u)^(i+2) < 10^21 then (i+1)*u else ceiling m u i

def rough (p : ℕ) : Bool :=
  if p ≤ 101 then decide (Nat.gcd p 2310 = 1) else decide (Nat.gcd p (Nat.factorial 101) = 1)

def testRange (lo hi : ℕ) (f : ℕ → Bool) := (List.range (hi-lo)).all fun i => f (lo+i)

def step (z : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q m s : ℕ) : Bool :=
  decide (10^21 ≤ m*q^2 ∨ 2*m ≤ s) ||
  sieve m s z (fun _ _ k => decide (k = 0)) ||
  (let a := s/(2*m-s)+1
   let lo := max q a
   (decide (a < q) || powers a (10^21) m s (fun x y => decide (y ≠ 2*x+z))) &&
   (decide (10^21 ≤ m*lo^3) || testRange lo (ceiling m (a+1) 11) fun t =>
      !(rough t) || powers t ((10^21-1)/t^2+1) m s (next (t+2))))

def walk (z : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | k+1, q, m, s => step z (walk z k) q m s

structure Case where
  p : ℕ
  q : ℕ
  gaps : List ℕ

def bootstrap : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    decide (110000000 ≤ m ∨ 2*m ≤ s) ||
    (decide (s+64 ≤ 2*m ∧ (2500000 ≤ m ∨ s+704 ≤ 2*m)) &&
     (List.range (110000000/m+1-b)).all fun j =>
       let t := b+j
       decide (t%2=0) || powers t 110000000 m s (bootstrap i (t+2)))

def scan (C : Case) := (List.range 13).all fun a =>
  let h := 5^(a+3)
  let cap := (10^21-1)/(C.q^3)+1
  powers C.p cap (3*h) (4*powerSum 5 (a+3)) fun m s =>
  powers C.q cap m s fun m s =>
    bootstrap 5 (C.q+2) m s &&
    (C.gaps.all fun z => decide (z%4≠2) || decide (¬Nat.gcd (2*m) s ∣ z) || walk z 11 (C.q+2) m s)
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
    (hp : 7≤p) (ep : 0<e) (mp : 0 < m) (capH : cap≤10^21) (ub : m*p^e<cap)
    (ok : powers p cap m s f = true) : f (m*p^e) (s*powerSum p e) = true := by
  have eu : e ≤ 26 := by
    by_contra! bad
    have lt : 7^27 ≤ m*p^e := (Nat.pow_le_pow_left hp _).trans
      ((Nat.pow_le_pow_right (by omega : 0<p) bad).trans (Nat.le_mul_of_pos_left _ mp))
    exact (by decide : ¬7^27<10^21) (lt.trans_lt (ub.trans_le capH))
  apply pow_loop (k:=26) (d:=0) (f:=f) (by omega) ep eu ub
  simpa [powers, powerSum] using ok

theorem rough_sound {p : ℕ} (hp : p.Prime) (lb : 11 < p) : rough p = true := by
  unfold rough
  split <;> simp only [decide_eq_true_eq,hp.coprime_iff_not_dvd]
  · have dv : 2310 ∣ Nat.factorial 11 := by decide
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

theorem walk_sound {z k b m s t e : ℕ} {xs : Coordinates}
    (ok : walk z k b m s = true) (lb : 11<b) (mp : 0 < m) (sz : z<s) (zp : 0<z)
    (fit : TailFits b ((t,e)::xs)) (rep : LastRepeated ((t,e)::xs))
    (len : xs.length+1≤11) (fuel : xs.length+1≤k)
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
    rcases ok with ((bad|bad)|inv)|⟨single,many⟩
    · omega
    · omega
    · obtain ⟨a,c,j,v,h,hv,_⟩ := sieve_sound inv mp (by omega) lt (dvd_of_mul_right_eq _ eq)
      simp only [decide_eq_true_eq] at h
      omega
    cases xs with
    | nil =>
      have t' : s/(2*m-s)+1=t := le_antisymm low (us.2 rfl)
      rw [t'] at single
      rcases single with bad|single
      · omega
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
      rcases many with bad|ok
      · omega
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
    (h : m<110000000) : s+64≤2*m ∧ (2500000 ≤ m ∨ s+704 ≤ 2*m) := by
  cases i with
  | zero => simp [bootstrap] at ok
  | succ i =>
    simp only [bootstrap,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact (ok.resolve_left (by omega)).1

theorem bootstrap_extend {b m s i t e : ℕ} (ok : bootstrap i b m s = true) (df : s<2*m)
    (h : m<110000000) (mp : 0 < m) (tlo : b≤t) (to' : Odd t) (ep : 0<e) (tp : 7≤t)
    (le : m*t^e<110000000) : bootstrap (i-1) (t+2) (m*t^e) (s*powerSum t e) = true := by
  cases i with
  | zero => simp [bootstrap] at ok
  | succ i =>
    simp only [bootstrap,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    have ub : t≤110000000/m := (Nat.le_div_iff_mul_le mp).mpr (by
      rw [mul_comm]; exact (Nat.mul_le_mul_left _ (Nat.le_self_pow ep.ne' t)).trans le.le)
    have v := List.all_eq_true.mp (ok.resolve_left (by omega)).2 (t-b) (List.mem_range.mpr (by omega))
    simp only [Nat.add_sub_of_le tlo,Bool.or_eq_true,decide_eq_true_eq] at v
    have nt : t%2≠0 := by obtain ⟨d,hd⟩ := to';omega
    exact powers_sound tp ep mp (by decide) le (v.resolve_left nt)
def Case.base (C : Case) := 375*C.p*C.q

def Covers (C : Case) (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, z ≤ n → z ∉ C.gaps → ∃ T ⊆ A, ∑ x ∈ T, x = z

def Scaled (C : Case) (m : ℕ) := ∃ n : ℕ, m ≤ 2*n ∧ Covers C m.properDivisors n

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
  lower : 7 ≤ C.p ∧ 11 ≤ C.q
  small : ∀ z ∈ C.gaps, z ≤ 114
  tiny : ∀ z ∈ C.gaps, z < 3*(C.q+2)
  sparse : ∀ z ∈ C.gaps, ∃ i ∈ List.range 6, z+i ∉ C.gaps
  seed : Scaled C C.base
  bank : ∃ B, ∀ p ∈ [5,C.p,C.q], bankOK B C.base p

private def seedCheck (C : Case) (g k n last : ℕ) (L D : List ℕ) : Prop :=
  (7 ≤ C.p ∧ 11 ≤ C.q) ∧ g ≤ 114 ∧ (∀ z ∈ C.gaps, z ≤ g) ∧
  (∀ z ∈ C.gaps, z < 3*(C.q+2)) ∧ (∀ z ∈ C.gaps, ∃ i ∈ List.range 6, z+i ∉ C.gaps) ∧
  L.Nodup ∧ (∀ d ∈ L, d ∣ C.base ∧ d < C.base ∧ d ≤ last) ∧
  (List.range (k+1)).all (fun z => decide (z ∈ C.gaps) || possible L z) = true ∧
  grow g C.base n k last D = true ∧ C.base ≤ 2*n ∧
  ∀ p ∈ [5,C.p,C.q], bankOK ((L++D).take 10) C.base p

private instance (C : Case) (g k n last : ℕ) (L D : List ℕ) :
    Decidable (seedCheck C g k n last L D) := by unfold seedCheck; infer_instance

private theorem start {C : Case} {g k n last : ℕ} {L D : List ℕ}
    (check : seedCheck C g k n last L D) : Seeded C := by
  obtain ⟨low,gg,gb,tiny,sparse,nd,h,ok,cert,le,bank⟩ := check
  have init : Covers C L.toFinset k := by
    intro z hz s
    have a := List.all_eq_true.mp ok z (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true,decide_eq_true_eq] at a
    exact possible_sound nd (a.resolve_left s)
  refine ⟨low,fun z hz => (gb z hz).trans gg,tiny,sparse,⟨n,le,enlarge gb ?_ ?_ init cert⟩,⟨_,bank⟩⟩
  · intro d hd
    obtain ⟨a,b,_⟩ := h _ (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨a,b⟩
  · exact fun d hd => (h d (List.mem_toFinset.mp hd)).2.2

def Reserve (C : Case) (B p : ℕ) : Prop :=
  ∀ z : ℕ, B ≤ 2*z → ∃ v : ℕ, v ≤ z/p ∧ z/p-v ∉ C.gaps ∧
    ∃ T ⊆ B.properDivisors, (∀ d ∈ T, ¬p ∣ d) ∧ ∑ d ∈ T, d = z%p+v*p

private theorem small_reserve {C : Case} {p : ℕ} (hm : Seeded C) (hp : p.Prime)
    (mem : p ∈ [5,C.p,C.q]) : Reserve C C.base p := by
  intro z le
  have low : 246*p ≤ C.base := by
    have pl := hm.lower.1
    have ql := hm.lower.2
    unfold Case.base
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> nlinarith
  have ub : 123≤z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  obtain ⟨B,bb⟩ := hm.bank
  obtain ⟨nd,facts,sh⟩ := bb p mem
  obtain ⟨v,hv,c⟩ := sh (z%p) (List.mem_range.mpr (Nat.mod_lt _ hp.pos))
  obtain ⟨T,hT,eT⟩ := possible_sound nd c
  have := List.mem_range.mp hv
  refine ⟨v,by omega,fun h => by have := hm.small _ h;omega,T,?_,?_,eT⟩
  · intro d hd
    obtain ⟨a,b,_⟩ := facts d (List.mem_toFinset.mp (hT hd))
    exact Nat.mem_properDivisors.mpr ⟨a,b⟩
  · exact fun d hd dv => (facts d (List.mem_toFinset.mp (hT hd))).2.2 dv

private theorem large_reserve {C : Case} {p B : ℕ} (hm : Seeded C) (sc : Scaled C B)
    (hp : p.Prime) (pl : C.q+2≤p) (size : 32*p ≤ B) (nd : ¬p ∣ B) : Reserve C B p := by
  intro z le
  have ub : 16≤z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  have choose : ∃ i ∈ List.range 6, z/p-8+i ∉ C.gaps := by
    by_cases h : z/p-8 ∈ C.gaps
    · exact hm.sparse _ h
    · exact ⟨0,by decide,h⟩
  obtain ⟨i,ii,out⟩ := choose
  have := List.mem_range.mp ii
  have vmin := Nat.mul_le_mul_right p (show 3≤8-i by omega)
  have vmax := Nat.mul_le_mul_right p (show 8-i≤8 by omega)
  have rem := Nat.mod_lt z hp.pos
  obtain ⟨n,hi,cov⟩ := sc
  obtain ⟨T,sub,eq⟩ := cov (z%p+(8-i)*p) (by omega) (fun h => by have := hm.tiny _ h;omega)
  refine ⟨8-i,by omega,?_,T,sub,?_,eq⟩
  · rwa [show z/p-(8-i)=z/p-8+i by omega]
  · exact fun d hd dv => nd (dv.trans (Nat.mem_properDivisors.mp (sub hd)).1)

private theorem lift {C : Case} {A B p : ℕ} (dv : B ∣ A) (np : 0 < A)
    (sc : Scaled C A) (hp : p.Prime) (reserve : Reserve C B p) : Scaled C (A*p) := by
  obtain ⟨n,le,hc⟩ := sc
  have pp := hp.pos
  refine ⟨n*p,by rw [← mul_assoc 2]; exact Nat.mul_le_mul_right _ le,?_⟩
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
def case7_11 : Case := ⟨7,11,[2]⟩
def case7_13 : Case := ⟨7,13,[2]⟩
def case7_17 : Case := ⟨7,17,[2, 14]⟩
def case7_19 : Case := ⟨7,19,[2, 14, 17]⟩
def case7_23 : Case := ⟨7,23,[2, 14, 17]⟩
def case7_29 : Case := ⟨7,29,[2, 14, 17]⟩
def case7_31 : Case := ⟨7,31,[2, 14, 17]⟩
def case7_37 : Case := ⟨7,37,[2, 14, 17]⟩
def case7_41 : Case := ⟨7,41,[2, 14, 17]⟩
def case7_43 : Case := ⟨7,43,[2, 14, 17]⟩
def case7_47 : Case := ⟨7,47,[2, 14, 17]⟩
def case7_53 : Case := ⟨7,53,[2, 14, 17]⟩
def case7_59 : Case := ⟨7,59,[2, 14, 17]⟩
def case7_61 : Case := ⟨7,61,[2, 14, 17]⟩
def case7_67 : Case := ⟨7,67,[2, 14, 17]⟩
def case7_71 : Case := ⟨7,71,[2, 14, 17]⟩
def case7_73 : Case := ⟨7,73,[2, 14, 17]⟩
def case7_79 : Case := ⟨7,79,[2, 14, 17]⟩
def case7_83 : Case := ⟨7,83,[2, 14, 17]⟩
def case7_89 : Case := ⟨7,89,[2, 14, 17]⟩
def case7_97 : Case := ⟨7,97,[2, 14, 17]⟩
def case7_101 : Case := ⟨7,101,[2, 14, 17]⟩
def case7_103 : Case := ⟨7,103,[2, 14, 17]⟩
def case7_107 : Case := ⟨7,107,[2, 14, 17]⟩
def case7_109 : Case := ⟨7,109,[2, 14, 17]⟩
def case7_113 : Case := ⟨7,113,[2, 14, 17]⟩
def case7_127 : Case := ⟨7,127,[2, 14, 17]⟩
def case7_131 : Case := ⟨7,131,[2, 14, 17]⟩
def case7_137 : Case := ⟨7,137,[2, 14, 17]⟩
def case7_139 : Case := ⟨7,139,[2, 14, 17]⟩
def case7_149 : Case := ⟨7,149,[2, 14, 17]⟩
def case7_151 : Case := ⟨7,151,[2, 14, 17]⟩
def case7_157 : Case := ⟨7,157,[2, 14, 17]⟩
def case7_163 : Case := ⟨7,163,[2, 14, 17]⟩
def case7_167 : Case := ⟨7,167,[2, 14, 17]⟩
def case7_173 : Case := ⟨7,173,[2, 14, 17]⟩
def case7_179 : Case := ⟨7,179,[2, 14, 17]⟩
def case7_181 : Case := ⟨7,181,[2, 14, 17]⟩
def case7_191 : Case := ⟨7,191,[2, 14, 17]⟩
def case7_193 : Case := ⟨7,193,[2, 14, 17]⟩
def case7_197 : Case := ⟨7,197,[2, 14, 17]⟩
def case7_199 : Case := ⟨7,199,[2, 14, 17]⟩
def case11_13 : Case := ⟨11,13,[2, 7, 10]⟩
def case11_17 : Case := ⟨11,17,[2, 7, 10, 13]⟩
def case11_19 : Case := ⟨11,19,[2, 7, 10, 13]⟩
def case11_23 : Case := ⟨11,23,[2, 7, 10, 13, 22]⟩
def case11_29 : Case := ⟨11,29,[2, 7, 10, 13, 22]⟩
def case11_31 : Case := ⟨11,31,[2, 7, 10, 13, 22]⟩
def case11_37 : Case := ⟨11,37,[2, 7, 10, 13, 22]⟩
def case11_41 : Case := ⟨11,41,[2, 7, 10, 13, 22]⟩
def case11_43 : Case := ⟨11,43,[2, 7, 10, 13, 22]⟩
def case11_47 : Case := ⟨11,47,[2, 7, 10, 13, 22]⟩
def case11_53 : Case := ⟨11,53,[2, 7, 10, 13, 22]⟩
def case11_59 : Case := ⟨11,59,[2, 7, 10, 13, 22]⟩
def case11_61 : Case := ⟨11,61,[2, 7, 10, 13, 22]⟩
def case11_67 : Case := ⟨11,67,[2, 7, 10, 13, 22]⟩
def case11_71 : Case := ⟨11,71,[2, 7, 10, 13, 22]⟩
def case11_73 : Case := ⟨11,73,[2, 7, 10, 13, 22]⟩
def case13_17 : Case := ⟨13,17,[2, 7, 10, 11, 12, 27]⟩
def case13_19 : Case := ⟨13,19,[2, 7, 10, 11, 12]⟩
def case13_23 : Case := ⟨13,23,[2, 7, 10, 11, 12, 35, 50]⟩
def case13_29 : Case := ⟨13,29,[2, 7, 10, 11, 12, 27]⟩
def case13_31 : Case := ⟨13,31,[2, 7, 10, 11, 12, 27]⟩
def case13_37 : Case := ⟨13,37,[2, 7, 10, 11, 12, 27, 35]⟩
def case13_41 : Case := ⟨13,41,[2, 7, 10, 11, 12, 27, 35, 51]⟩
def case13_43 : Case := ⟨13,43,[2, 7, 10, 11, 12, 27, 35, 50]⟩
def case13_47 : Case := ⟨13,47,[2, 7, 10, 11, 12, 27, 35]⟩
def case13_53 : Case := ⟨13,53,[2, 7, 10, 11, 12, 27, 35, 50, 51]⟩
def case13_59 : Case := ⟨13,59,[2, 7, 10, 11, 12, 27, 35, 50, 51]⟩
def case13_61 : Case := ⟨13,61,[2, 7, 10, 11, 12, 27, 35, 50, 51]⟩
def case13_67 : Case := ⟨13,67,[2, 7, 10, 11, 12, 27, 35, 50, 51]⟩
def case13_71 : Case := ⟨13,71,[2, 7, 10, 11, 12, 27, 35, 50, 51]⟩
def case17_19 : Case := ⟨17,19,[2, 7, 10, 11, 12, 13, 14]⟩
def case17_23 : Case := ⟨17,23,[2, 7, 10, 11, 12, 13, 14]⟩
def case17_29 : Case := ⟨17,29,[2, 7, 10, 11, 12, 13, 14, 27, 39]⟩
def case17_31 : Case := ⟨17,31,[2, 7, 10, 11, 12, 13, 14, 27]⟩
def case17_37 : Case := ⟨17,37,[2, 7, 10, 11, 12, 13, 14, 27, 39, 64]⟩
def case17_41 : Case := ⟨17,41,[2, 7, 10, 11, 12, 13, 14, 27, 39, 53]⟩
def case17_43 : Case := ⟨17,43,[2, 7, 10, 11, 12, 13, 14, 27, 39, 53]⟩
def case17_47 : Case := ⟨17,47,[2, 7, 10, 11, 12, 13, 14, 27, 39]⟩
def case17_53 : Case := ⟨17,53,[2, 7, 10, 11, 12, 13, 14, 27, 39, 64]⟩
def case17_59 : Case := ⟨17,59,[2, 7, 10, 11, 12, 13, 14, 27, 39, 53]⟩
def case19_23 : Case := ⟨19,23,[2, 7, 10, 11, 12, 13, 14, 17, 36, 55]⟩
def case19_29 : Case := ⟨19,29,[2, 7, 10, 11, 12, 13, 14, 17, 36]⟩
def case19_31 : Case := ⟨19,31,[2, 7, 10, 11, 12, 13, 14, 17]⟩
def case19_37 : Case := ⟨19,37,[2, 7, 10, 11, 12, 13, 14, 17, 32, 36, 51, 54, 69]⟩
def case19_41 : Case := ⟨19,41,[2, 7, 10, 11, 12, 13, 14, 17, 32, 36, 51, 54, 55]⟩
def case19_43 : Case := ⟨19,43,[2, 7, 10, 11, 12, 13, 14, 17, 32, 36, 54, 55, 56]⟩
def case19_47 : Case := ⟨19,47,[2, 7, 10, 11, 12, 13, 14, 17, 32, 36, 54]⟩
def case19_53 : Case := ⟨19,53,[2, 7, 10, 11, 12, 13, 14, 17, 32, 36, 51, 55, 70, 89]⟩
def case23_29 : Case := ⟨23,29,[2, 7, 10, 11, 12, 13, 14, 17, 22, 36, 65]⟩
def case23_31 : Case := ⟨23,31,[2, 7, 10, 11, 12, 13, 14, 17, 22, 86]⟩
def case23_37 : Case := ⟨23,37,[2, 7, 10, 11, 12, 13, 14, 17, 22, 35, 36, 50, 59]⟩
def case23_41 : Case := ⟨23,41,[2, 7, 10, 11, 12, 13, 14, 17, 22, 35, 36, 37, 55, 58]⟩
def case23_43 : Case := ⟨23,43,[2, 7, 10, 11, 12, 13, 14, 17, 22, 35, 36, 37, 50, 55, 60, 65]⟩
def case23_47 : Case := ⟨23,47,[2, 7, 10, 11, 12, 13, 14, 17, 22, 35, 36, 37, 58, 59, 60, 61, 82]⟩
def case29_31 : Case := ⟨29,31,[2, 7, 10, 11, 12, 13, 14, 17, 22, 27, 42, 67, 82]⟩
def case29_37 : Case := ⟨29,37,[2, 7, 10, 11, 12, 13, 14, 17, 22, 27, 36, 39, 51, 64]⟩
def case29_41 : Case := ⟨29,41,[2, 7, 10, 11, 12, 13, 14, 17, 22, 27, 36, 39, 51, 68, 97]⟩
def case29_43 : Case := ⟨29,43,[2, 7, 10, 11, 12, 13, 14, 17, 22, 27, 36, 39, 42, 56, 65, 82, 85, 114]⟩
def case29_47 : Case := ⟨29,47,[2, 7, 10, 11, 12, 13, 14, 17, 22, 27, 36, 39, 42, 61, 64, 86, 89, 114]⟩
def case31_37 : Case := ⟨31,37,[2, 7, 10, 11, 12, 13, 14, 17, 22, 27]⟩
def case31_41 : Case := ⟨31,41,[2, 7, 10, 11, 12, 13, 14, 17, 22, 27, 38, 53, 58, 63, 68]⟩
def case31_43 : Case := ⟨31,43,[2, 7, 10, 11, 12, 13, 14, 17, 22, 27, 38, 42, 53, 70, 85]⟩
def case31_47 : Case := ⟨31,47,[2, 7, 10, 11, 12, 13, 14, 17, 22, 27, 38, 42, 58, 69, 85, 89]⟩
def case37_41 : Case := ⟨37,41,[2, 7, 10, 11, 12, 13, 14, 17, 22, 27, 32, 35, 36, 39, 51, 54, 73, 88, 92, 110]⟩
def case37_43 : Case := ⟨37,43,[2, 7, 10, 11, 12, 13, 14, 17, 22, 27, 32, 35, 36, 39, 50, 54, 97, 102, 107]⟩
def case41_43 : Case := ⟨41,43,[2, 7, 10, 11, 12, 13, 14, 17, 22, 27, 32, 35, 36, 37, 38, 39, 53, 54, 55, 97, 111]⟩

def casesList : List Case := [case7_11, case7_13, case7_17, case7_19, case7_23, case7_29, case7_31, case7_37, case7_41, case7_43, case7_47, case7_53, case7_59, case7_61, case7_67, case7_71, case7_73, case7_79, case7_83, case7_89, case7_97, case7_101, case7_103, case7_107, case7_109, case7_113, case7_127, case7_131, case7_137, case7_139, case7_149, case7_151, case7_157, case7_163, case7_167, case7_173, case7_179, case7_181, case7_191, case7_193, case7_197, case7_199, case11_13, case11_17, case11_19, case11_23, case11_29, case11_31, case11_37, case11_41, case11_43, case11_47, case11_53, case11_59, case11_61, case11_67, case11_71, case11_73, case13_17, case13_19, case13_23, case13_29, case13_31, case13_37, case13_41, case13_43, case13_47, case13_53, case13_59, case13_61, case13_67, case13_71, case17_19, case17_23, case17_29, case17_31, case17_37, case17_41, case17_43, case17_47, case17_53, case17_59, case19_23, case19_29, case19_31, case19_37, case19_41, case19_43, case19_47, case19_53, case23_29, case23_31, case23_37, case23_41, case23_43, case23_47, case29_31, case29_37, case29_41, case29_43, case29_47, case31_37, case31_41, case31_43, case31_47, case37_41, case37_43, case41_43]

theorem width {m s t e b i : ℕ} {xs : Coordinates}
    (ok : m<110000000 → bootstrap i b m s = true) (df : s < 2*m)
    (fit : TailFits b ((t,e)::xs)) (rep : LastRepeated ((t,e)::xs))
    (len : xs.length+1≤11) (nlt : m*number ((t,e)::xs)<10^21)
    (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs)) : 32*t ≤ m := by
  have tp := fit.2.2.1.pos
  have minpow := power_min fit rep
  have slope' := next_bound fit df ab
  by_contra! bad
  have h : m<110000000 := by
    by_contra! big
    have t2 := (Nat.pow_le_pow_right tp (by omega : 2≤xs.length+2)).trans minpow
    have x := Nat.mul_le_mul big ((Nat.pow_le_pow_left (big.trans bad.le) 2).trans
      (show (32*t)^2 ≤ 32^2*number ((t,e)::xs) by rw [mul_pow];exact Nat.mul_le_mul_left _ t2))
    nlinarith only [x,nlt]
  obtain ⟨a,w⟩ := bootstrap_bound (ok h) df h
  have short : xs.length=0 := by
    by_contra! pos
    have h' : m<2500000 := by
      by_contra! big
      have t3 := (Nat.pow_le_pow_right tp (by omega : 3≤xs.length+2)).trans minpow
      have x := Nat.mul_le_mul big ((Nat.pow_le_pow_left (big.trans bad.le) 3).trans
        (show (32*t)^3 ≤ 32^3*number ((t,e)::xs) by rw [mul_pow];exact Nat.mul_le_mul_left _ t3))
      nlinarith only [x,nlt]
    have d : 704≤2*m-s := by omega
    nlinarith only [slope',bad,Nat.mul_le_mul_right t d, Nat.mul_le_mul_left (2*m) len]
  rw [short] at slope'
  nlinarith only [slope',bad,Nat.mul_le_mul_right t (show 64≤2*m-s by omega)]

theorem scale_tail {C : Case} {xs : Coordinates} {b m s i : ℕ}
    (hm : Seeded C) (sc : Scaled C m) (mp : 0 < m) (pp : Prefix b m s) (ql : C.q+2≤b)
    (fit : TailFits b xs) (rep : LastRepeated xs) (len : xs.length≤11)
    (fuel : 110000000 ≤ m*13^i) (ok : m<110000000 → bootstrap i b m s = true)
    (nlt : m*number xs<10^21) (ab : 2*(m*number xs) < s*divisorSum xs)
    (prim : ∀ d∈(m*number xs).properDivisors,d.Deficient) : Scaled C (m*number xs) := by
  induction xs generalizing b m s i with
  | nil => simpa [number] using sc
  | cons x xs ih =>
    obtain ⟨t,e⟩ := x
    have ⟨bt,_,tp,odd,ep,tl⟩ := fit
    have lb := hm.lower.2
    have tlow := ql.trans bt
    have powL : 13≤t^e := (show 13≤t by omega).trans (Nat.le_self_pow ep.ne' _)
    have df := pp.small prim (dvd_mul_right ..) (lt_mul_of_one_lt_right mp
      (show 1 < number ((t,e)::xs) from (show 1<t^e by omega).trans_le (Nat.le_mul_of_pos_right _ (tail_pos tl))))
    have w := width ok df fit rep len nlt ab
    have bank := large_reserve hm sc tp tlow w (fun dv => (pp.lt _ tp dv).not_ge bt)
    have st := lift_powers (dvd_refl _) mp sc tp bank e
    have rp := Nat.mul_pos mp (pow_pos tp.pos e)
    have more : 110000000 ≤ m*t^e*13^(i-1) := by
      rcases i with _|j
      · simpa only [Nat.zero_sub,pow_zero,mul_one] using fuel.trans (Nat.mul_le_mul_right (13^0) (Nat.le_mul_of_pos_right _ (pow_pos tp.pos e)))
      · rw [pow_succ',←mul_assoc] at fuel
        exact fuel.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ powL))
    have safe : m*t^e<110000000 → bootstrap (i-1) (t+2) (m*t^e) (s*powerSum t e) = true := by
      intro sm
      have h := (Nat.le_mul_of_pos_right m (pow_pos tp.pos e)).trans_lt sm
      exact bootstrap_extend (ok h) df h mp bt odd ep (by omega) sm
    rw [number_cons,←mul_assoc] at nlt prim ⊢
    have rep' : LastRepeated xs := by cases xs <;> trivial
    exact ih st rp (pp.extend bt tp) (by omega) tl rep' (by simp only [List.length_cons] at len;omega)
      more safe nlt (by simpa only [number,divisorSum,List.map_cons,List.prod_cons,mul_assoc] using ab) prim

def possiblePair (a b c : ℕ) := ∃ r ∈ List.range 12, 2 ≤ r ∧
    a*b*tailMinimum c r ≤ 2666666666666666666 ∧
    6*((a-1)*(b-1)*tailDen c r) < 5*(a*b*tailNum c r)

instance (a b c : ℕ) : Decidable (possiblePair a b c) := by unfold possiblePair; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem window {p q i j : ℕ} {xs : Coordinates}
    (pp : p.Prime) (qp : q.Prime) (ip : 0 < i) (jp : 0 < j)
    (rep : LastRepeated xs) (len : 2 ≤ xs.length) (lu : xs.length < 12)
    (pos : 0 < number ((p,i)::(q,j)::xs))
    (cap : number ((p,i)::(q,j)::xs) ≤ 2666666666666666666)
    (hi : 6*number ((p,i)::(q,j)::xs) < 5*divisorSum ((p,i)::(q,j)::xs))
    {a b c : ℕ} (ap : 1 < a) (aq : 1 < b) (ac : 1 < c)
    (pl : a ≤ p) (ql : b ≤ q) (fit : TailFits c xs) : possiblePair a b c := by
  refine ⟨xs.length,List.mem_range.mpr lu,len,?_,?_⟩
  · change p^i*(q^j*number xs) ≤ _ at cap
    rw [← mul_assoc] at cap
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul (pl.trans (Nat.le_self_pow ip.ne' p))
      (ql.trans (Nat.le_self_pow jp.ne' q))) (tailMinimum_le_number fit rep)) cap
  let ys := (p,i)::(q,j)::xs
  have low : (6:ℚ)/5 < (divisorSum ys:ℚ)/number ys := by
    rw [div_lt_div_iff₀ (by norm_num) (by exact_mod_cast pos)]
    exact_mod_cast (by rw [mul_comm _ 5]; exact hi : 6*number ys < divisorSum ys*5)
  rw [← coordinate_index_eq] at low
  have lim := mul_le_mul ((index_le_limitingIndex (e:=i) pp.one_lt).trans
    (limitingIndex_antitone ap pl))
    (mul_le_mul ((index_le_limitingIndex (e:=j) qp.one_lt).trans (limitingIndex_antitone aq ql))
      (tail_prod_upper ac fit) (coordinate_prod_nonneg xs) (limitingIndex_nonneg aq))
    (mul_nonneg (index_nonneg _ _) (coordinate_prod_nonneg xs)) (limitingIndex_nonneg ap)
  have bound := lt_of_lt_of_le low lim
  rw [← mul_assoc, tailUpper_eq ac] at bound
  have hp : 0 < (↑(a-1):ℚ)*↑(b-1)*↑(tailDen c xs.length) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega : 0<a-1) (by omega : 0<b-1)) (tailDen_pos ac xs.length)
  have ub : (6:ℚ)/5 < (↑a*↑b*↑(tailNum c xs.length))/(↑(a-1)*↑(b-1)*↑(tailDen c xs.length)) := by
    simpa only [limitingIndex,Nat.cast_sub (by omega : 1≤a),Nat.cast_sub (by omega : 1≤b),
      Nat.cast_one,div_mul_div_comm] using bound
  rw [div_lt_div_iff₀ (by norm_num) hp,mul_comm _ (5:ℚ)] at ub
  exact_mod_cast ub

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem candidates : ∀ p ∈ List.range 43, 7 ≤ p → p.Prime →
    ∀ q ∈ List.range 209, p+2 ≤ q → q.Prime →
      possiblePair p q (q+2) →
      ∃ C ∈ casesList, p=C.p ∧ q=C.q := by decide +kernel

theorem chooseCase {p q : ℕ} (pl : 7 ≤ p) (pp : p.Prime) (pq : p+2 ≤ q) (qp : q.Prime)
    (poss : ∀ a b c : ℕ, 1<a → 1<b → 1<c → a ≤ p → b ≤ q → c ≤ q+2 → possiblePair a b c) :
    ∃ C ∈ casesList, p=C.p ∧ q=C.q := by
  have pu : p < 43 := by
    by_contra! bad
    exact (by decide +kernel : ¬possiblePair 43 45 47) (poss 43 45 47 (by decide) (by decide) (by decide)
      bad (by omega) (by omega))
  have qu : q < 209 := by
    by_contra! bad
    exact (by decide +kernel : ¬possiblePair 7 209 211) (poss 7 209 211 (by decide) (by decide) (by decide)
      pl bad (by omega))
  exact candidates p (List.mem_range.mpr pu) pl pp q (List.mem_range.mpr qu)
    pq qp (poss p q _ (by omega) (by omega) (by omega) le_rfl le_rfl le_rfl)

theorem fiveSum (a : ℕ) : 4*powerSum 5 a+1=5^(a+1) := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [powerSum_succ_mul,pow_succ]
    omega

theorem cofactor_facts {n a : ℕ} (hn : n<10^21) (ha : n.Abundant)
    (hprim : ∀ d∈n.properDivisors,d.Deficient) (a3 : 3≤a) {xs : Coordinates}
    (coords : primeCoordinates n=(3,1)::(5,a)::xs) :
    n = 3*5^a*number xs ∧
    0 < number xs ∧ number xs ≤ 2666666666666666666 ∧ 6*number xs < 5*divisorSum xs ∧
    (∑ d ∈ n.divisors,d) = 4*powerSum 5 a*divisorSum xs ∧
    2*((∑ d ∈ n.divisors,d) - 2*n) ≤ n := by
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1,primeCoordinates_pairwise n⟩
  rw [coords] at valid
  have validTail : PrimeCoordinates xs := by
    exact ⟨fun x hx => valid.1 x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)),
      (List.pairwise_cons.mp (List.pairwise_cons.mp valid.2).2).2⟩
  have validPrev : PrimeCoordinates ((3,1)::(5,a-1)::xs) := by
    simpa only [PrimeCoordinates,List.mem_cons,forall_eq_or_imp,List.pairwise_cons] using valid
  have mp : 0<number xs := number_pos validTail.1
  have nEq : n=3*5^a*number xs := by
    have h := primeCoordinates_prod (n:=n) ha.pos.ne'
    change number (primeCoordinates n)=n at h
    rw [coords,number_cons,number_cons] at h
    simpa only [pow_one,mul_assoc] using h.symm
  have sigmaEq : (∑ d∈n.divisors,d)=4*powerSum 5 a*divisorSum xs := by
    have h := divisorSum_eq valid
    change 4*(powerSum 5 a*divisorSum xs)=(∑ d∈(3*(5^a*number xs)).divisors,d) at h
    rw [←mul_assoc,←mul_assoc 3,←nEq] at h
    exact h.symm
  have abundant := Nat.abundant_iff_sum_divisors.mp ha
  rw [sigmaEq] at abundant
  have powRel : 5^a=5*5^(a-1) := by
    rw [←pow_succ',show a-1+1=a by omega]
  have mBound := Nat.mul_le_mul_right (number xs) (Nat.pow_le_pow_right (by decide : 0<5) a3)
  norm_num at mBound hn
  have nlarge : 375*number xs ≤ n := by nlinarith only [nEq,mBound]
  have low : 6*number xs<5*divisorSum xs := by
    by_contra! bad
    have v := Nat.mul_le_mul_left (5^a) bad
    have eq := congrArg (fun z => z*divisorSum xs) (fiveSum a)
    rw [pow_succ] at eq
    nlinarith only [v,eq,nEq,abundant,Nat.zero_le (divisorSum xs)]
  refine ⟨nEq,mp,by omega,low,sigmaEq,?_⟩
  let d := number ((3,1)::(5,a-1)::xs)
  have dp : 0<d := number_pos validPrev.1
  have nPrev : n=5*d := by
    rw [nEq,powRel]
    dsimp [d,number_cons]
    ring
  have proper : d∈n.properDivisors := by
    rw [Nat.mem_properDivisors,nPrev]
    exact ⟨dvd_mul_left d 5,by omega⟩
  have deficient := (deficient_iff_divisorSum_lt validPrev).mp (hprim d proper)
  change 4*(powerSum 5 (a-1)*divisorSum xs)<2*d at deficient
  have ex : 4*powerSum 5 a * divisorSum xs < 2*n+4*divisorSum xs := by
    rw [show powerSum 5 a = 5*powerSum 5 (a-1)+1 by rw [←powerSum_succ_mul,show a-1+1=a by omega],nPrev]
    nlinarith only [deficient]
  have small : divisorSum xs < 2*number xs := by
    apply (deficient_iff_divisorSum_lt validTail).mp
    apply hprim
    rw [Nat.mem_properDivisors,nEq]
    exact ⟨dvd_mul_left ..,by omega⟩
  rw [sigmaEq]
  omega

theorem first_lift {C : Case} {a i j : ℕ} (hm : Seeded C) (pp : C.p.Prime) (qp : C.q.Prime)
    (a3 : 3≤a) (ip : 0 < i) (jp : 0 < j) : Scaled C (3*5^a*C.p^i*C.q^j) := by
  have bp : 0<C.base := Nat.mul_pos (Nat.mul_pos (by decide) pp.pos) qp.pos
  have sf := lift_powers (dvd_refl _) bp hm.seed (by decide : Nat.Prime 5)
    (small_reserve hm (by decide) (by simp)) (a-3)
  have sp := lift_powers (dvd_mul_right C.base (5^(a-3))) (Nat.mul_pos bp (by positivity)) sf pp
    (small_reserve hm pp (by simp)) (i-1)
  have sq := lift_powers (dvd_mul_of_dvd_left (dvd_mul_right C.base (5^(a-3))) _)
    (Nat.mul_pos (Nat.mul_pos bp (by positivity)) (pow_pos pp.pos _)) sp qp
    (small_reserve hm qp (by simp)) (j-1)
  have e5 : 5^a=125*5^(a-3) := by
    rw [show (125:ℕ)=5^3 by decide,←pow_add,show 3+(a-3)=a by omega]
  have ep : C.p^i=C.p*C.p^(i-1) := by rw [←pow_succ',show i-1+1=i by omega]
  have eq : C.q^j=C.q*C.q^(j-1) := by rw [←pow_succ',show j-1+1=j by omega]
  rw [e5,ep,eq]
  unfold Case.base at sq
  convert sq using 1
  ring

theorem scan_extract {C : Case} {a i j : ℕ} (hm : Seeded C) (ok : scan C = true)
    (a3 : 3≤a) (au : a<16) (ip : 0 < i) (jp : 0 < j)
    (lt : 3*5^a*C.p^i*C.q^j*C.q^3 < 10^21) :
    let m := 3*5^a*C.p^i*C.q^j
    let s := 4*powerSum 5 a*powerSum C.p i*powerSum C.q j
    bootstrap 5 (C.q+2) m s = true ∧
    ∀ z ∈ C.gaps, z%4=2 → Nat.gcd (2*m) s ∣ z → walk z 11 (C.q+2) m s = true := by
  obtain ⟨pl,ql⟩ := hm.lower
  have h := List.all_eq_true.mp ok (a-3) (List.mem_range.mpr (by omega))
  simp only [show a-3+3=a by omega] at h
  have qpow : 0<C.q^3 := by positivity
  have cap : (10^21-1)/C.q^3+1≤10^21 := by have := Nat.div_le_self (10^21-1) (C.q^3);omega
  have small : 3*5^a*C.p^i*C.q^j < (10^21-1)/C.q^3+1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le qpow).mpr (by omega))
  have qpos : 0<C.q^j := by positivity
  have ppos : 0<C.p^i := by positivity
  have a₁ := powers_sound pl ip (by positivity) cap ((Nat.le_mul_of_pos_right _ qpos).trans_lt small) h
  have a₂ := powers_sound (by omega) jp (by positivity) cap small a₁
  simp only [Bool.and_eq_true] at a₂
  refine ⟨a₂.1,?_⟩
  intro z hz mod4 dvd
  have x := List.all_eq_true.mp a₂.2 z hz
  simpa only [Bool.or_eq_true,decide_eq_true_eq,ne_eq,mod4,not_true_eq_false,dvd,false_or] using x

set_option maxHeartbeats 1200000 in
theorem apply_case {C : Case} {a i j t e z : ℕ} {xs : Coordinates}
    (hm : Seeded C) (scanOK : scan C = true) (pp : C.p.Prime) (qp : C.q.Prime)
    (pq : C.p+2 ≤ C.q) (a3 : 3≤a) (au : a<16) (ip : 0 < i) (jp : 0 < j)
    (fit : TailFits (C.q+2) ((t,e)::xs)) (rep : LastRepeated ((t,e)::xs))
    (ll : 2≤xs.length+1) (lu : xs.length+1 ≤ 11) (zp : 0<z) (mod4 : z%4=2) :
    let m := 3*5^a*C.p^i*C.q^j
    let s := 4*powerSum 5 a*powerSum C.p i*powerSum C.q j
    let n := m*number ((t,e)::xs)
    n<10^21 → (∀ d∈n.properDivisors,d.Deficient) → s*divisorSum ((t,e)::xs)=2*n+z →
    2*z≤n → ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = z := by
  intro m s n lt prim eq half
  obtain ⟨pl,ql⟩ := hm.lower
  have mp : 0 < m := by dsimp only [m];positivity
  have inv : Prefix (C.q+2) m s := by
    have h : Prefix 3 1 1 := by
      constructor
      · decide
      · intro t tp td
        have := Nat.eq_one_of_dvd_one td;omega
    have h₃ := h.extend (j:=1) le_rfl Nat.prime_three
    have h₅ := h₃.extend (j:=a) le_rfl (by decide : Nat.Prime 5)
    simpa only [one_mul,pow_one, show powerSum 3 1=4 by decide] using
      ((h₅.extend (j:=i) pl pp).extend (j:=j) pq qp)
  have cap : m*C.q^3<10^21 := by
    have lb := fit.1
    have pc : C.q^3 ≤ number ((t,e)::xs) :=
      (Nat.pow_le_pow_left (by omega : C.q≤t) 3).trans
        ((Nat.pow_le_pow_right fit.2.2.1.pos (by omega : 3≤xs.length+2)).trans (power_min fit rep))
    exact (Nat.mul_le_mul_left _ pc).trans_lt lt
  obtain ⟨boot,checks⟩ := scan_extract hm scanOK a3 au ip jp cap
  have init := first_lift hm pp qp a3 ip jp
  have enough : 110000000 ≤ m*13^5 := by
    have v : 375≤3*5^a := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide : 0<5) a3)
    have h : 28875 ≤ m := Nat.mul_le_mul (Nat.mul_le_mul v (pl.trans (Nat.le_self_pow ip.ne' _)))
      (ql.trans (Nat.le_self_pow jp.ne' _))
    omega
  have ab : 2*n < s*divisorSum ((t,e)::xs) := by omega
  obtain ⟨u,uh,cov⟩ := scale_tail hm init mp inv le_rfl fit rep lu enough (fun _ => boot) lt ab prim
  apply cov z (by have h : n ≤ 2*u := uh;omega)
  intro gap
  have sz : z < s := by
    have p1 : 125≤powerSum 5 a := (Nat.pow_le_pow_right (by decide : 0<5) a3).trans (pow_le_sum _ _)
    have p2 := Nat.le_mul_of_pos_right (4*powerSum 5 a) (sPos pp.pos i)
    have p3 := Nat.le_mul_of_pos_right (4*powerSum 5 a*powerSum C.p i) (sPos qp.pos j)
    have := hm.small _ gap
    unfold s
    omega
  have gd : Nat.gcd (2*m) s ∣ z := by
    have div := (Nat.gcd_dvd_right (2*m) s).trans (dvd_of_mul_right_eq _ eq)
    dsimp only [n] at div
    rw [←mul_assoc 2 m (number ((t,e)::xs))] at div
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)).mpr div
  exact walk_sound (checks z gap mod4 gd) (by omega) mp sz zp fit rep lu lu lt eq

set_option maxHeartbeats 1400000 in
theorem select_case (certificate : ∀ C ∈ casesList, Seeded C ∧ scan C = true)
    {n a p q t i j e : ℕ} {xs : Coordinates} (a3 : 3≤a) (au : a<16)
    (hn : n<10^21) (odd : Odd n) (ha : n.Abundant) (prim : ∀ d∈n.properDivisors,d.Deficient)
    (coords : primeCoordinates n=(3,1)::(5,a)::(p,i)::(q,j)::(t,e)::xs)
    (fit : TailFits 7 ((p,i)::(q,j)::(t,e)::xs)) (rep : LastRepeated ((t,e)::xs))
    (len : 2 ≤ xs.length+1) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors,d) - 2*n := by
  obtain ⟨ne,positive,cap,high,sv,half⟩ := cofactor_facts hn ha prim a3 coords
  have lu : xs.length+1 < 12 := by
    by_contra! bad
    have ub := tailMinimum_le_number fit rep
    have ld : 14≤((p,i)::(q,j)::(t,e)::xs).length := by simp only [List.length_cons];omega
    have h := (tailMinimum_mono_length (by decide : 1≤7) ld).trans (ub.trans cap)
    exact (by decide +kernel : ¬ tailMinimum 7 14≤2666666666666666666) h
  obtain ⟨pl,_,pp,_,ip,pq,_,qp,_,jp,tl⟩ := fit
  have poss : ∀ a b c : ℕ, 1<a → 1<b → 1<c → a ≤ p → b ≤ q → c ≤ q+2 → possiblePair a b c := by
    intro d f g hd hf hg dp fq gt
    exact window (xs:=(t,e)::xs) pp qp ip jp rep len lu positive cap high hd hf hg dp fq
      ⟨gt.trans tl.1,tl.2⟩
  obtain ⟨C,mem,rfl,rfl⟩ := chooseCase pl pp pq qp poss
  obtain ⟨hm,hc⟩ := certificate C mem
  let z := (∑ d ∈ n.divisors,d) - 2*n
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have zp : 0<z := Nat.sub_pos_of_lt ab
  have eq : (∑ d ∈ n.divisors,d) = 2*n+z := (Nat.add_sub_of_le ab.le).symm
  have mod4 : z%4=2 := by
    obtain ⟨k,h⟩ := odd
    have val : (∑ d ∈ n.divisors,d) = 4 * (powerSum 5 a*divisorSum ((C.p,i)::(C.q,j)::(t,e)::xs)) := by rw [sv,mul_assoc]
    omega
  have nform : n=3*5^a*C.p^i*C.q^j*number ((t,e)::xs) := by
    simpa only [number_cons,mul_assoc] using ne
  have r := apply_case hm hc pp qp pq a3 au ip jp tl rep len (by omega) zp mod4
  dsimp only at r
  rw [←nform] at r
  exact r hn prim (by rw [←eq,sv];simp only [divisorSum,List.map_cons,List.prod_cons,mul_assoc]) half

set_option maxHeartbeats 1400000 in
theorem represent (certificate : ∀ C ∈ casesList, Seeded C ∧ scan C = true)
    (b q j : ℕ) (hb : 1<b) (hq : q.Prime)
    (largest : ∀ p∈b.primeFactors,p<q) (exp3 : b.factorization 3≤1)
    (five : 5 ∣ b) (exp5 : 3≤b.factorization 5) (expU : b.factorization 5<16)
    (bound : b*q^(j+2)<10^21) (odd : Odd (b*q^(j+2)))
    (abundant : (b*q^(j+2)).Abundant)
    (primitive : ∀ d∈(b*q^(j+2)).properDivisors,d.Deficient)
    (three : 3 ∣ b*q^(j+2)) (many : 5<(b*q^(j+2)).primeFactors.card) :
    let n := b*q^(j+2)
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors,d) - 2*n := by
  let n := b*q^(j+2)
  change 5<n.primeFactors.card at many
  have np : 0<n := abundant.pos
  have bp : b≠0 := by omega
  have fiveP : Nat.Prime 5 := by decide
  have q5 := largest 5 (Nat.mem_primeFactors.mpr ⟨fiveP,five,bp⟩)
  have q3 : 3<q := by omega
  have e3 : n.factorization 3=1 := by
    have lower := (Nat.prime_three.dvd_iff_one_le_factorization np.ne').mp three
    apply le_antisymm _ lower
    dsimp [n]
    rw [Nat.factorization_mul bp (pow_ne_zero _ hq.ne_zero),Nat.factorization_pow,hq.factorization]
    simpa [q3.ne,q3.ne'] using exp3
  have e5 : n.factorization 5=b.factorization 5 := by
    dsimp [n]
    rw [Nat.factorization_mul bp (pow_ne_zero _ hq.ne_zero),Nat.factorization_pow,hq.factorization]
    simp [q5.ne]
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
  have fmem : (5,n.factorization 5)∈xs := by
    have h : (5,n.factorization 5)∈primeCoordinates n :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨fiveP,dvd_mul_of_dvd_left five _,np.ne'⟩,rfl⟩
    rw [coords] at h
    exact (List.mem_cons.mp h).resolve_left (by simp)
  obtain _|⟨⟨u,a⟩,xs⟩ := xs
  · simp at len
  obtain _|⟨⟨p,i⟩,xs⟩ := xs
  · simp at len
  obtain _|⟨⟨v,l⟩,xs⟩ := xs
  · simp at len
  obtain _|⟨⟨t,e⟩,ys⟩ := xs
  · simp at len
  have eq : (5,n.factorization 5)=(u,a) := by
    rcases List.mem_cons.mp fmem with h|h
    · exact h
    have hl := (List.pairwise_cons.mp sorted).1 _ h
    have lr := tail.1
    change u<5 at hl
    omega
  have hu : 5=u := congrArg Prod.fst eq
  have ha : b.factorization 5=a := e5.symm.trans (congrArg Prod.snd eq)
  subst u a
  rw [e3] at coords
  exact select_case certificate exp5 expU bound odd abundant primitive coords tail.2.2.2.2.2
    repeated (by simp only [List.length_cons] at len;omega)

set_option maxHeartbeats 0 in
theorem seed7_11 : Seeded case7_11 :=
  start (g:=2) (k:=13) (n:=14438) (last:=7)
    (L:=[1, 3, 5, 7]) (D:=[11, 15, 21, 25, 33, 35, 55, 75, 77, 105, 125, 165, 175, 231, 275, 375, 385, 525, 825, 875, 1155, 1375, 1925, 2625, 4125]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_13 : Seeded case7_13 :=
  start (g:=2) (k:=26) (n:=17063) (last:=13)
    (L:=[1, 3, 5, 7, 13]) (D:=[15, 21, 25, 35, 39, 65, 75, 91, 105, 125, 175, 195, 273, 325, 375, 455, 525, 875, 975, 1365, 1625, 2275, 2625, 4875]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_17 : Seeded case7_17 :=
  start (g:=14) (k:=54) (n:=22313) (last:=21)
    (L:=[1, 3, 5, 7, 15, 17, 21]) (D:=[25, 35, 51, 75, 85, 105, 119, 125, 175, 255, 357, 375, 425, 525, 595, 875, 1275, 1785, 2125, 2625, 2975, 6375, 8925]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_19 : Seeded case7_19 :=
  start (g:=17) (k:=53) (n:=24938) (last:=21)
    (L:=[1, 3, 5, 7, 15, 19, 21]) (D:=[25, 35, 57, 75, 95, 105, 125, 133, 175, 285, 375, 399, 475, 525, 665, 875, 1425, 1995, 2375, 2625, 3325, 7125, 9975]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_23 : Seeded case7_23 :=
  start (g:=17) (k:=57) (n:=30188) (last:=23)
    (L:=[1, 3, 5, 7, 15, 21, 23]) (D:=[25, 35, 69, 75, 105, 115, 125, 161, 175, 345, 375, 483, 525, 575, 805, 875, 1725, 2415, 2625, 2875, 4025, 8625, 12075]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_29 : Seeded case7_29 :=
  start (g:=17) (k:=59) (n:=38063) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[29, 35, 75, 87, 105, 125, 145, 175, 203, 375, 435, 525, 609, 725, 875, 1015, 2175, 2625, 3045, 3625, 5075, 10875, 15225]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_31 : Seeded case7_31 :=
  start (g:=17) (k:=59) (n:=40688) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[31, 35, 75, 93, 105, 125, 155, 175, 217, 375, 465, 525, 651, 775, 875, 1085, 2325, 2625, 3255, 3875, 5425, 11625, 16275]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_37 : Seeded case7_37 :=
  start (g:=17) (k:=59) (n:=48563) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 37, 75, 105, 111, 125, 175, 185, 259, 375, 525, 555, 777, 875, 925, 1295, 2625, 2775, 3885, 4625, 6475, 13875, 19425]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_41 : Seeded case7_41 :=
  start (g:=17) (k:=59) (n:=53813) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 41, 75, 105, 123, 125, 175, 205, 287, 375, 525, 615, 861, 875, 1025, 1435, 2625, 3075, 4305, 5125, 7175, 15375, 21525]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_43 : Seeded case7_43 :=
  start (g:=17) (k:=59) (n:=56438) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 43, 75, 105, 125, 129, 175, 215, 301, 375, 525, 645, 875, 903, 1075, 1505, 2625, 3225, 4515, 5375, 7525, 16125, 22575]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_47 : Seeded case7_47 :=
  start (g:=17) (k:=59) (n:=61688) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 47, 75, 105, 125, 141, 175, 235, 329, 375, 525, 705, 875, 987, 1175, 1645, 2625, 3525, 4935, 5875, 8225, 17625, 24675]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_53 : Seeded case7_53 :=
  start (g:=17) (k:=59) (n:=69563) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 53, 75, 105, 125, 159, 175, 265, 371, 375, 525, 795, 875, 1113, 1325, 1855, 2625, 3975, 5565, 6625, 9275, 19875, 27825]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_59 : Seeded case7_59 :=
  start (g:=17) (k:=59) (n:=77438) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 59, 75, 105, 125, 175, 177, 295, 375, 413, 525, 875, 885, 1239, 1475, 2065, 2625, 4425, 6195, 7375, 10325, 22125, 30975]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_61 : Seeded case7_61 :=
  start (g:=17) (k:=59) (n:=80063) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 61, 75, 105, 125, 175, 183, 305, 375, 427, 525, 875, 915, 1281, 1525, 2135, 2625, 4575, 6405, 7625, 10675, 22875, 32025]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_67 : Seeded case7_67 :=
  start (g:=17) (k:=59) (n:=87938) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 67, 75, 105, 125, 175, 201, 335, 375, 469, 525, 875, 1005, 1407, 1675, 2345, 2625, 5025, 7035, 8375, 11725, 25125, 35175]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_71 : Seeded case7_71 :=
  start (g:=17) (k:=59) (n:=93188) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 71, 75, 105, 125, 175, 213, 355, 375, 497, 525, 875, 1065, 1491, 1775, 2485, 2625, 5325, 7455, 8875, 12425, 26625, 37275]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_73 : Seeded case7_73 :=
  start (g:=17) (k:=59) (n:=95813) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 73, 75, 105, 125, 175, 219, 365, 375, 511, 525, 875, 1095, 1533, 1825, 2555, 2625, 5475, 7665, 9125, 12775, 27375, 38325]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_79 : Seeded case7_79 :=
  start (g:=17) (k:=59) (n:=103688) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 75, 79, 105, 125, 175, 237, 375, 395, 525, 553, 875, 1185, 1659, 1975, 2625, 2765, 5925, 8295, 9875, 13825, 29625, 41475]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_83 : Seeded case7_83 :=
  start (g:=17) (k:=59) (n:=108938) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 75, 83, 105, 125, 175, 249, 375, 415, 525, 581, 875, 1245, 1743, 2075, 2625, 2905, 6225, 8715, 10375, 14525, 31125, 43575]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_89 : Seeded case7_89 :=
  start (g:=17) (k:=59) (n:=116813) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 75, 89, 105, 125, 175, 267, 375, 445, 525, 623, 875, 1335, 1869, 2225, 2625, 3115, 6675, 9345, 11125, 15575, 33375, 46725]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_97 : Seeded case7_97 :=
  start (g:=17) (k:=59) (n:=127313) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 75, 97, 105, 125, 175, 291, 375, 485, 525, 679, 875, 1455, 2037, 2425, 2625, 3395, 7275, 10185, 12125, 16975, 36375, 50925]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_101 : Seeded case7_101 :=
  start (g:=17) (k:=59) (n:=132563) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 75, 101, 105, 125, 175, 303, 375, 505, 525, 707, 875, 1515, 2121, 2525, 2625, 3535, 7575, 10605, 12625, 17675, 37875, 53025]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_103 : Seeded case7_103 :=
  start (g:=17) (k:=59) (n:=135188) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 75, 103, 105, 125, 175, 309, 375, 515, 525, 721, 875, 1545, 2163, 2575, 2625, 3605, 7725, 10815, 12875, 18025, 38625, 54075]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_107 : Seeded case7_107 :=
  start (g:=17) (k:=59) (n:=140438) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 75, 105, 107, 125, 175, 321, 375, 525, 535, 749, 875, 1605, 2247, 2625, 2675, 3745, 8025, 11235, 13375, 18725, 40125, 56175]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_109 : Seeded case7_109 :=
  start (g:=17) (k:=59) (n:=143063) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 75, 105, 109, 125, 175, 327, 375, 525, 545, 763, 875, 1635, 2289, 2625, 2725, 3815, 8175, 11445, 13625, 19075, 40875, 57225]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_113 : Seeded case7_113 :=
  start (g:=17) (k:=59) (n:=148313) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 75, 105, 113, 125, 175, 339, 375, 525, 565, 791, 875, 1695, 2373, 2625, 2825, 3955, 8475, 11865, 14125, 19775, 42375, 59325]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_127 : Seeded case7_127 :=
  start (g:=17) (k:=59) (n:=166688) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 75, 105, 125, 127, 175, 375, 381, 525, 635, 875, 889, 1905, 2625, 2667, 3175, 4445, 9525, 13335, 15875, 22225, 47625, 66675]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_131 : Seeded case7_131 :=
  start (g:=17) (k:=59) (n:=171938) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 75, 105, 125, 131, 175, 375, 393, 525, 655, 875, 917, 1965, 2625, 2751, 3275, 4585, 9825, 13755, 16375, 22925, 49125, 68775]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_137 : Seeded case7_137 :=
  start (g:=17) (k:=59) (n:=179813) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 75, 105, 125, 137, 175, 375, 411, 525, 685, 875, 959, 2055, 2625, 2877, 3425, 4795, 10275, 14385, 17125, 23975, 51375, 71925]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_139 : Seeded case7_139 :=
  start (g:=17) (k:=59) (n:=182438) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 75, 105, 125, 139, 175, 375, 417, 525, 695, 875, 973, 2085, 2625, 2919, 3475, 4865, 10425, 14595, 17375, 24325, 52125, 72975]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_149 : Seeded case7_149 :=
  start (g:=17) (k:=59) (n:=195563) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 75, 105, 125, 149, 175, 375, 447, 525, 745, 875, 1043, 2235, 2625, 3129, 3725, 5215, 11175, 15645, 18625, 26075, 55875, 78225]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_151 : Seeded case7_151 :=
  start (g:=17) (k:=59) (n:=198188) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 75, 105, 125, 151, 175, 375, 453, 525, 755, 875, 1057, 2265, 2625, 3171, 3775, 5285, 11325, 15855, 18875, 26425, 56625, 79275]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_157 : Seeded case7_157 :=
  start (g:=17) (k:=59) (n:=206063) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 75, 105, 125, 157, 175, 375, 471, 525, 785, 875, 1099, 2355, 2625, 3297, 3925, 5495, 11775, 16485, 19625, 27475, 58875, 82425]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_163 : Seeded case7_163 :=
  start (g:=17) (k:=59) (n:=213938) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 75, 105, 125, 163, 175, 375, 489, 525, 815, 875, 1141, 2445, 2625, 3423, 4075, 5705, 12225, 17115, 20375, 28525, 61125, 85575]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_167 : Seeded case7_167 :=
  start (g:=17) (k:=59) (n:=219188) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 75, 105, 125, 167, 175, 375, 501, 525, 835, 875, 1169, 2505, 2625, 3507, 4175, 5845, 12525, 17535, 20875, 29225, 62625, 87675]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_173 : Seeded case7_173 :=
  start (g:=17) (k:=59) (n:=227063) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 75, 105, 125, 173, 175, 375, 519, 525, 865, 875, 1211, 2595, 2625, 3633, 4325, 6055, 12975, 18165, 21625, 30275, 64875, 90825]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_179 : Seeded case7_179 :=
  start (g:=17) (k:=59) (n:=234938) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 75, 105, 125, 175, 179, 375, 525, 537, 875, 895, 1253, 2625, 2685, 3759, 4475, 6265, 13425, 18795, 22375, 31325, 67125, 93975]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_181 : Seeded case7_181 :=
  start (g:=17) (k:=59) (n:=237563) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 75, 105, 125, 175, 181, 375, 525, 543, 875, 905, 1267, 2625, 2715, 3801, 4525, 6335, 13575, 19005, 22625, 31675, 67875, 95025]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_191 : Seeded case7_191 :=
  start (g:=17) (k:=59) (n:=250688) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 75, 105, 125, 175, 191, 375, 525, 573, 875, 955, 1337, 2625, 2865, 4011, 4775, 6685, 14325, 20055, 23875, 33425, 71625, 100275]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_193 : Seeded case7_193 :=
  start (g:=17) (k:=59) (n:=253313) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 75, 105, 125, 175, 193, 375, 525, 579, 875, 965, 1351, 2625, 2895, 4053, 4825, 6755, 14475, 20265, 24125, 33775, 72375, 101325]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_197 : Seeded case7_197 :=
  start (g:=17) (k:=59) (n:=258563) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 75, 105, 125, 175, 197, 375, 525, 591, 875, 985, 1379, 2625, 2955, 4137, 4925, 6895, 14775, 20685, 24625, 34475, 73875, 103425]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_199 : Seeded case7_199 :=
  start (g:=17) (k:=59) (n:=261188) (last:=25)
    (L:=[1, 3, 5, 7, 15, 21, 25]) (D:=[35, 75, 105, 125, 175, 199, 375, 525, 597, 875, 995, 1393, 2625, 2985, 4179, 4975, 6965, 14925, 20895, 24875, 34825, 74625, 104475]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_13 : Seeded case11_13 :=
  start (g:=10) (k:=37) (n:=26813) (last:=15)
    (L:=[1, 3, 5, 11, 13, 15]) (D:=[25, 33, 39, 55, 65, 75, 125, 143, 165, 195, 275, 325, 375, 429, 715, 825, 975, 1375, 1625, 2145, 3575, 4125, 4875, 10725]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_17 : Seeded case11_17 :=
  start (g:=13) (k:=38) (n:=35063) (last:=17)
    (L:=[1, 3, 5, 11, 15, 17]) (D:=[25, 33, 51, 55, 75, 85, 125, 165, 187, 255, 275, 375, 425, 561, 825, 935, 1275, 1375, 2125, 2805, 4125, 4675, 6375, 14025]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_19 : Seeded case11_19 :=
  start (g:=13) (k:=40) (n:=39188) (last:=19)
    (L:=[1, 3, 5, 11, 15, 19]) (D:=[25, 33, 55, 57, 75, 95, 125, 165, 209, 275, 285, 375, 475, 627, 825, 1045, 1375, 1425, 2375, 3135, 4125, 5225, 7125, 15675]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_23 : Seeded case11_23 :=
  start (g:=22) (k:=60) (n:=47438) (last:=25)
    (L:=[1, 3, 5, 11, 15, 23, 25]) (D:=[33, 55, 69, 75, 115, 125, 165, 253, 275, 345, 375, 575, 759, 825, 1265, 1375, 1725, 2875, 3795, 4125, 6325, 8625, 18975]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_29 : Seeded case11_29 :=
  start (g:=22) (k:=66) (n:=59813) (last:=29)
    (L:=[1, 3, 5, 11, 15, 25, 29]) (D:=[33, 55, 75, 87, 125, 145, 165, 275, 319, 375, 435, 725, 825, 957, 1375, 1595, 2175, 3625, 4125, 4785, 7975, 10875, 23925]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_31 : Seeded case11_31 :=
  start (g:=22) (k:=101) (n:=63938) (last:=33)
    (L:=[1, 3, 5, 11, 15, 25, 31, 33]) (D:=[55, 75, 93, 125, 155, 165, 275, 341, 375, 465, 775, 825, 1023, 1375, 1705, 2325, 3875, 4125, 5115, 8525, 11625, 25575]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_37 : Seeded case11_37 :=
  start (g:=22) (k:=70) (n:=76313) (last:=33)
    (L:=[1, 3, 5, 11, 15, 25, 33]) (D:=[37, 55, 75, 111, 125, 165, 185, 275, 375, 407, 555, 825, 925, 1221, 1375, 2035, 2775, 4125, 4625, 6105, 10175, 13875, 30525]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_41 : Seeded case11_41 :=
  start (g:=22) (k:=70) (n:=84563) (last:=33)
    (L:=[1, 3, 5, 11, 15, 25, 33]) (D:=[41, 55, 75, 123, 125, 165, 205, 275, 375, 451, 615, 825, 1025, 1353, 1375, 2255, 3075, 4125, 5125, 6765, 11275, 15375, 33825]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_43 : Seeded case11_43 :=
  start (g:=22) (k:=70) (n:=88688) (last:=33)
    (L:=[1, 3, 5, 11, 15, 25, 33]) (D:=[43, 55, 75, 125, 129, 165, 215, 275, 375, 473, 645, 825, 1075, 1375, 1419, 2365, 3225, 4125, 5375, 7095, 11825, 16125, 35475]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_47 : Seeded case11_47 :=
  start (g:=22) (k:=70) (n:=96938) (last:=33)
    (L:=[1, 3, 5, 11, 15, 25, 33]) (D:=[47, 55, 75, 125, 141, 165, 235, 275, 375, 517, 705, 825, 1175, 1375, 1551, 2585, 3525, 4125, 5875, 7755, 12925, 17625, 38775]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_53 : Seeded case11_53 :=
  start (g:=22) (k:=123) (n:=109313) (last:=53)
    (L:=[1, 3, 5, 11, 15, 25, 33, 53]) (D:=[55, 75, 125, 159, 165, 265, 275, 375, 583, 795, 825, 1325, 1375, 1749, 2915, 3975, 4125, 6625, 8745, 14575, 19875, 43725]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_59 : Seeded case11_59 :=
  start (g:=22) (k:=125) (n:=121688) (last:=55)
    (L:=[1, 3, 5, 11, 15, 25, 33, 55]) (D:=[59, 75, 125, 165, 177, 275, 295, 375, 649, 825, 885, 1375, 1475, 1947, 3245, 4125, 4425, 7375, 9735, 16225, 22125, 48675]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_61 : Seeded case11_61 :=
  start (g:=22) (k:=125) (n:=125813) (last:=55)
    (L:=[1, 3, 5, 11, 15, 25, 33, 55]) (D:=[61, 75, 125, 165, 183, 275, 305, 375, 671, 825, 915, 1375, 1525, 2013, 3355, 4125, 4575, 7625, 10065, 16775, 22875, 50325]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_67 : Seeded case11_67 :=
  start (g:=22) (k:=125) (n:=138188) (last:=55)
    (L:=[1, 3, 5, 11, 15, 25, 33, 55]) (D:=[67, 75, 125, 165, 201, 275, 335, 375, 737, 825, 1005, 1375, 1675, 2211, 3685, 4125, 5025, 8375, 11055, 18425, 25125, 55275]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_71 : Seeded case11_71 :=
  start (g:=22) (k:=125) (n:=146438) (last:=55)
    (L:=[1, 3, 5, 11, 15, 25, 33, 55]) (D:=[71, 75, 125, 165, 213, 275, 355, 375, 781, 825, 1065, 1375, 1775, 2343, 3905, 4125, 5325, 8875, 11715, 19525, 26625, 58575]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_73 : Seeded case11_73 :=
  start (g:=22) (k:=125) (n:=150563) (last:=55)
    (L:=[1, 3, 5, 11, 15, 25, 33, 55]) (D:=[73, 75, 125, 165, 219, 275, 365, 375, 803, 825, 1095, 1375, 1825, 2409, 4015, 4125, 5475, 9125, 12045, 20075, 27375, 60225]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_17 : Seeded case13_17 :=
  start (g:=27) (k:=90) (n:=41438) (last:=39)
    (L:=[1, 3, 5, 13, 15, 17, 25, 39]) (D:=[51, 65, 75, 85, 125, 195, 221, 255, 325, 375, 425, 663, 975, 1105, 1275, 1625, 2125, 3315, 4875, 5525, 6375, 16575]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_19 : Seeded case13_19 :=
  start (g:=12) (k:=68) (n:=46313) (last:=25)
    (L:=[1, 3, 5, 13, 15, 19, 25]) (D:=[39, 57, 65, 75, 95, 125, 195, 247, 285, 325, 375, 475, 741, 975, 1235, 1425, 1625, 2375, 3705, 4875, 6175, 7125, 18525]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_23 : Seeded case13_23 :=
  start (g:=50) (k:=138) (n:=56063) (last:=65)
    (L:=[1, 3, 5, 13, 15, 23, 25, 39, 65]) (D:=[69, 75, 115, 125, 195, 299, 325, 345, 375, 575, 897, 975, 1495, 1625, 1725, 2875, 4485, 4875, 7475, 8625, 22425]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_29 : Seeded case13_29 :=
  start (g:=27) (k:=102) (n:=70688) (last:=39)
    (L:=[1, 3, 5, 13, 15, 25, 29, 39]) (D:=[65, 75, 87, 125, 145, 195, 325, 375, 377, 435, 725, 975, 1131, 1625, 1885, 2175, 3625, 4875, 5655, 9425, 10875, 28275]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_31 : Seeded case13_31 :=
  start (g:=27) (k:=169) (n:=75563) (last:=65)
    (L:=[1, 3, 5, 13, 15, 25, 31, 39, 65]) (D:=[75, 93, 125, 155, 195, 325, 375, 403, 465, 775, 975, 1209, 1625, 2015, 2325, 3875, 4875, 6045, 10075, 11625, 30225]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_37 : Seeded case13_37 :=
  start (g:=35) (k:=102) (n:=90188) (last:=39)
    (L:=[1, 3, 5, 13, 15, 25, 37, 39]) (D:=[65, 75, 111, 125, 185, 195, 325, 375, 481, 555, 925, 975, 1443, 1625, 2405, 2775, 4625, 4875, 7215, 12025, 13875, 36075]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_41 : Seeded case13_41 :=
  start (g:=51) (k:=155) (n:=99938) (last:=65)
    (L:=[1, 3, 5, 13, 15, 25, 39, 41, 65]) (D:=[75, 123, 125, 195, 205, 325, 375, 533, 615, 975, 1025, 1599, 1625, 2665, 3075, 4875, 5125, 7995, 13325, 15375, 39975]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_43 : Seeded case13_43 :=
  start (g:=50) (k:=158) (n:=104813) (last:=65)
    (L:=[1, 3, 5, 13, 15, 25, 39, 43, 65]) (D:=[75, 125, 129, 195, 215, 325, 375, 559, 645, 975, 1075, 1625, 1677, 2795, 3225, 4875, 5375, 8385, 13975, 16125, 41925]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_47 : Seeded case13_47 :=
  start (g:=35) (k:=177) (n:=114563) (last:=65)
    (L:=[1, 3, 5, 13, 15, 25, 39, 47, 65]) (D:=[75, 125, 141, 195, 235, 325, 375, 611, 705, 975, 1175, 1625, 1833, 3055, 3525, 4875, 5875, 9165, 15275, 17625, 45825, 76375]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_53 : Seeded case13_53 :=
  start (g:=51) (k:=167) (n:=129188) (last:=65)
    (L:=[1, 3, 5, 13, 15, 25, 39, 53, 65]) (D:=[75, 125, 159, 195, 265, 325, 375, 689, 795, 975, 1325, 1625, 2067, 3445, 3975, 4875, 6625, 10335, 17225, 19875, 51675, 86125]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_59 : Seeded case13_59 :=
  start (g:=51) (k:=173) (n:=143813) (last:=65)
    (L:=[1, 3, 5, 13, 15, 25, 39, 59, 65]) (D:=[75, 125, 177, 195, 295, 325, 375, 767, 885, 975, 1475, 1625, 2301, 3835, 4425, 4875, 7375, 11505, 19175, 22125, 57525, 95875]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_61 : Seeded case13_61 :=
  start (g:=51) (k:=175) (n:=148688) (last:=65)
    (L:=[1, 3, 5, 13, 15, 25, 39, 61, 65]) (D:=[75, 125, 183, 195, 305, 325, 375, 793, 915, 975, 1525, 1625, 2379, 3965, 4575, 4875, 7625, 11895, 19825, 22875, 59475, 99125]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_67 : Seeded case13_67 :=
  start (g:=51) (k:=181) (n:=163313) (last:=67)
    (L:=[1, 3, 5, 13, 15, 25, 39, 65, 67]) (D:=[75, 125, 195, 201, 325, 335, 375, 871, 975, 1005, 1625, 1675, 2613, 4355, 4875, 5025, 8375, 13065, 21775, 25125, 65325, 108875]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_71 : Seeded case13_71 :=
  start (g:=51) (k:=185) (n:=173063) (last:=71)
    (L:=[1, 3, 5, 13, 15, 25, 39, 65, 71]) (D:=[75, 125, 195, 213, 325, 355, 375, 923, 975, 1065, 1625, 1775, 2769, 4615, 4875, 5325, 8875, 13845, 23075, 26625, 69225, 115375]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed17_19 : Seeded case17_19 :=
  start (g:=14) (k:=70) (n:=60563) (last:=25)
    (L:=[1, 3, 5, 15, 17, 19, 25]) (D:=[51, 57, 75, 85, 95, 125, 255, 285, 323, 375, 425, 475, 969, 1275, 1425, 1615, 2125, 2375, 4845, 6375, 7125, 8075, 24225]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed17_23 : Seeded case17_23 :=
  start (g:=14) (k:=74) (n:=73313) (last:=25)
    (L:=[1, 3, 5, 15, 17, 23, 25]) (D:=[51, 69, 75, 85, 115, 125, 255, 345, 375, 391, 425, 575, 1173, 1275, 1725, 1955, 2125, 2875, 5865, 6375, 8625, 9775, 29325]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed17_29 : Seeded case17_29 :=
  start (g:=39) (k:=181) (n:=92438) (last:=75)
    (L:=[1, 3, 5, 15, 17, 25, 29, 51, 75]) (D:=[85, 87, 125, 145, 255, 375, 425, 435, 493, 725, 1275, 1479, 2125, 2175, 2465, 3625, 6375, 7395, 10875, 12325, 36975, 61625]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed17_31 : Seeded case17_31 :=
  start (g:=27) (k:=120) (n:=98813) (last:=51)
    (L:=[1, 3, 5, 15, 17, 25, 31, 51]) (D:=[75, 85, 93, 125, 155, 255, 375, 425, 465, 527, 775, 1275, 1581, 2125, 2325, 2635, 3875, 6375, 7905, 11625, 13175, 39525, 65875]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed17_37 : Seeded case17_37 :=
  start (g:=64) (k:=164) (n:=117938) (last:=75)
    (L:=[1, 3, 5, 15, 17, 25, 37, 51, 75]) (D:=[85, 111, 125, 185, 255, 375, 425, 555, 629, 925, 1275, 1887, 2125, 2775, 3145, 4625, 6375, 9435, 13875, 15725, 47175, 78625]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed17_41 : Seeded case17_41 :=
  start (g:=53) (k:=179) (n:=130688) (last:=75)
    (L:=[1, 3, 5, 15, 17, 25, 41, 51, 75]) (D:=[85, 123, 125, 205, 255, 375, 425, 615, 697, 1025, 1275, 2091, 2125, 3075, 3485, 5125, 6375, 10455, 15375, 17425, 52275, 87125]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed17_43 : Seeded case17_43 :=
  start (g:=53) (k:=181) (n:=137063) (last:=75)
    (L:=[1, 3, 5, 15, 17, 25, 43, 51, 75]) (D:=[85, 125, 129, 215, 255, 375, 425, 645, 731, 1075, 1275, 2125, 2193, 3225, 3655, 5375, 6375, 10965, 16125, 18275, 54825, 91375]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed17_47 : Seeded case17_47 :=
  start (g:=39) (k:=124) (n:=149813) (last:=51)
    (L:=[1, 3, 5, 15, 17, 25, 47, 51]) (D:=[75, 85, 125, 141, 235, 255, 375, 425, 705, 799, 1175, 1275, 2125, 2397, 3525, 3995, 5875, 6375, 11985, 17625, 19975, 59925, 99875]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed17_53 : Seeded case17_53 :=
  start (g:=64) (k:=180) (n:=168938) (last:=75)
    (L:=[1, 3, 5, 15, 17, 25, 51, 53, 75]) (D:=[85, 125, 159, 255, 265, 375, 425, 795, 901, 1275, 1325, 2125, 2703, 3975, 4505, 6375, 6625, 13515, 19875, 22525, 67575, 112625]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed17_59 : Seeded case17_59 :=
  start (g:=53) (k:=197) (n:=188063) (last:=75)
    (L:=[1, 3, 5, 15, 17, 25, 51, 59, 75]) (D:=[85, 125, 177, 255, 295, 375, 425, 885, 1003, 1275, 1475, 2125, 3009, 4425, 5015, 6375, 7375, 15045, 22125, 25075, 75225, 125375]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed19_23 : Seeded case19_23 :=
  start (g:=55) (k:=161) (n:=81938) (last:=69)
    (L:=[1, 3, 5, 15, 19, 23, 25, 57, 69]) (D:=[75, 95, 115, 125, 285, 345, 375, 437, 475, 575, 1311, 1425, 1725, 2185, 2375, 2875, 6555, 7125, 8625, 10925, 32775, 54625]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed19_29 : Seeded case19_29 :=
  start (g:=36) (k:=117) (n:=103313) (last:=57)
    (L:=[1, 3, 5, 15, 19, 25, 29, 57]) (D:=[75, 87, 95, 125, 145, 285, 375, 435, 475, 551, 725, 1425, 1653, 2175, 2375, 2755, 3625, 7125, 8265, 10875, 13775, 41325, 68875]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed19_31 : Seeded case19_31 :=
  start (g:=17) (k:=81) (n:=110438) (last:=31)
    (L:=[1, 3, 5, 15, 19, 25, 31]) (D:=[57, 75, 93, 95, 125, 155, 285, 375, 465, 475, 589, 775, 1425, 1767, 2325, 2375, 2945, 3875, 7125, 8835, 11625, 14725, 44175, 73625]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed19_37 : Seeded case19_37 :=
  start (g:=69) (k:=262) (n:=131813) (last:=95)
    (L:=[1, 3, 5, 15, 19, 25, 37, 57, 75, 95]) (D:=[111, 125, 185, 285, 375, 475, 555, 703, 925, 1425, 2109, 2375, 2775, 3515, 4625, 7125, 10545, 13875, 17575, 52725, 87875]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed19_41 : Seeded case19_41 :=
  start (g:=55) (k:=280) (n:=146063) (last:=95)
    (L:=[1, 3, 5, 15, 19, 25, 41, 57, 75, 95]) (D:=[123, 125, 205, 285, 375, 475, 615, 779, 1025, 1425, 2337, 2375, 3075, 3895, 5125, 7125, 11685, 15375, 19475, 58425, 97375]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed19_43 : Seeded case19_43 :=
  start (g:=56) (k:=186) (n:=153188) (last:=75)
    (L:=[1, 3, 5, 15, 19, 25, 43, 57, 75]) (D:=[95, 125, 129, 215, 285, 375, 475, 645, 817, 1075, 1425, 2375, 2451, 3225, 4085, 5375, 7125, 12255, 16125, 20425, 61275, 102125]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed19_47 : Seeded case19_47 :=
  start (g:=54) (k:=192) (n:=167438) (last:=75)
    (L:=[1, 3, 5, 15, 19, 25, 47, 57, 75]) (D:=[95, 125, 141, 235, 285, 375, 475, 705, 893, 1175, 1425, 2375, 2679, 3525, 4465, 5875, 7125, 13395, 17625, 22325, 66975, 111625]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed19_53 : Seeded case19_53 :=
  start (g:=89) (k:=258) (n:=188813) (last:=95)
    (L:=[1, 3, 5, 15, 19, 25, 53, 57, 75, 95]) (D:=[125, 159, 265, 285, 375, 475, 795, 1007, 1325, 1425, 2375, 3021, 3975, 5035, 6625, 7125, 15105, 19875, 25175, 75525, 125875]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed23_29 : Seeded case23_29 :=
  start (g:=65) (k:=179) (n:=125063) (last:=75)
    (L:=[1, 3, 5, 15, 23, 25, 29, 69, 75]) (D:=[87, 115, 125, 145, 345, 375, 435, 575, 667, 725, 1725, 2001, 2175, 2875, 3335, 3625, 8625, 10005, 10875, 16675, 50025, 83375]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed23_31 : Seeded case23_31 :=
  start (g:=86) (k:=253) (n:=133688) (last:=93)
    (L:=[1, 3, 5, 15, 23, 25, 31, 69, 75, 93]) (D:=[115, 125, 155, 345, 375, 465, 575, 713, 775, 1725, 2139, 2325, 2875, 3565, 3875, 8625, 10695, 11625, 17825, 53475, 89125]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed23_37 : Seeded case23_37 :=
  start (g:=59) (k:=193) (n:=159563) (last:=75)
    (L:=[1, 3, 5, 15, 23, 25, 37, 69, 75]) (D:=[111, 115, 125, 185, 345, 375, 555, 575, 851, 925, 1725, 2553, 2775, 2875, 4255, 4625, 8625, 12765, 13875, 21275, 63825, 106375]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed23_41 : Seeded case23_41 :=
  start (g:=58) (k:=198) (n:=176813) (last:=75)
    (L:=[1, 3, 5, 15, 23, 25, 41, 69, 75]) (D:=[115, 123, 125, 205, 345, 375, 575, 615, 943, 1025, 1725, 2829, 2875, 3075, 4715, 5125, 8625, 14145, 15375, 23575, 70725, 117875]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed23_43 : Seeded case23_43 :=
  start (g:=65) (k:=193) (n:=185438) (last:=75)
    (L:=[1, 3, 5, 15, 23, 25, 43, 69, 75]) (D:=[115, 125, 129, 215, 345, 375, 575, 645, 989, 1075, 1725, 2875, 2967, 3225, 4945, 5375, 8625, 14835, 16125, 24725, 74175, 123625]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed23_47 : Seeded case23_47 :=
  start (g:=82) (k:=295) (n:=202688) (last:=115)
    (L:=[1, 3, 5, 15, 23, 25, 47, 69, 75, 115]) (D:=[125, 141, 235, 345, 375, 575, 705, 1081, 1175, 1725, 2875, 3243, 3525, 5405, 5875, 8625, 16215, 17625, 27025, 81075, 135125]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed29_31 : Seeded case29_31 :=
  start (g:=82) (k:=281) (n:=168563) (last:=93)
    (L:=[1, 3, 5, 15, 25, 29, 31, 75, 87, 93]) (D:=[125, 145, 155, 375, 435, 465, 725, 775, 899, 2175, 2325, 2697, 3625, 3875, 4495, 10875, 11625, 13485, 22475, 67425, 112375]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed29_37 : Seeded case29_37 :=
  start (g:=64) (k:=323) (n:=201188) (last:=111)
    (L:=[1, 3, 5, 15, 25, 29, 37, 75, 87, 111]) (D:=[125, 145, 185, 375, 435, 555, 725, 925, 1073, 2175, 2775, 3219, 3625, 4625, 5365, 10875, 13875, 16095, 26825, 80475, 134125]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed29_41 : Seeded case29_41 :=
  start (g:=97) (k:=306) (n:=222938) (last:=123)
    (L:=[1, 3, 5, 15, 25, 29, 41, 75, 87, 123]) (D:=[125, 145, 205, 375, 435, 615, 725, 1025, 1189, 2175, 3075, 3567, 3625, 5125, 5945, 10875, 15375, 17835, 29725, 89175, 148625]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed29_43 : Seeded case29_43 :=
  start (g:=114) (k:=293) (n:=233813) (last:=125)
    (L:=[1, 3, 5, 15, 25, 29, 43, 75, 87, 125]) (D:=[129, 145, 215, 375, 435, 645, 725, 1075, 1247, 2175, 3225, 3625, 3741, 5375, 6235, 10875, 16125, 18705, 31175, 93525, 155875]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed29_47 : Seeded case29_47 :=
  start (g:=114) (k:=297) (n:=255563) (last:=125)
    (L:=[1, 3, 5, 15, 25, 29, 47, 75, 87, 125]) (D:=[141, 145, 235, 375, 435, 705, 725, 1175, 1363, 2175, 3525, 3625, 4089, 5875, 6815, 10875, 17625, 20445, 34075, 102225, 170375]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed31_37 : Seeded case31_37 :=
  start (g:=27) (k:=164) (n:=215063) (last:=75)
    (L:=[1, 3, 5, 15, 25, 31, 37, 75]) (D:=[93, 111, 125, 155, 185, 375, 465, 555, 775, 925, 1147, 2325, 2775, 3441, 3875, 4625, 5735, 11625, 13875, 17205, 28675, 86025, 143375]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed31_41 : Seeded case31_41 :=
  start (g:=68) (k:=220) (n:=238313) (last:=93)
    (L:=[1, 3, 5, 15, 25, 31, 41, 75, 93]) (D:=[123, 125, 155, 205, 375, 465, 615, 775, 1025, 1271, 2325, 3075, 3813, 3875, 5125, 6355, 11625, 15375, 19065, 31775, 95325, 158875]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed31_43 : Seeded case31_43 :=
  start (g:=85) (k:=330) (n:=249938) (last:=125)
    (L:=[1, 3, 5, 15, 25, 31, 43, 75, 93, 125]) (D:=[129, 155, 215, 375, 465, 645, 775, 1075, 1333, 2325, 3225, 3875, 3999, 5375, 6665, 11625, 16125, 19995, 33325, 99975, 166625]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed31_47 : Seeded case31_47 :=
  start (g:=89) (k:=626) (n:=273188) (last:=155)
    (L:=[1, 3, 5, 15, 25, 31, 47, 75, 93, 125, 141, 155]) (D:=[235, 375, 465, 705, 775, 1175, 1457, 2325, 3525, 3875, 4371, 5875, 7285, 11625, 17625, 21855, 36425, 109275, 182125]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed37_41 : Seeded case37_41 :=
  start (g:=110) (k:=325) (n:=284438) (last:=123)
    (L:=[1, 3, 5, 15, 25, 37, 41, 75, 111, 123]) (D:=[125, 185, 205, 375, 555, 615, 925, 1025, 1517, 2775, 3075, 4551, 4625, 5125, 7585, 13875, 15375, 22755, 37925, 113775, 189625]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed37_43 : Seeded case37_43 :=
  start (g:=107) (k:=332) (n:=298313) (last:=125)
    (L:=[1, 3, 5, 15, 25, 37, 43, 75, 111, 125]) (D:=[129, 185, 215, 375, 555, 645, 925, 1075, 1591, 2775, 3225, 4625, 4773, 5375, 7955, 13875, 16125, 23865, 39775, 119325, 198875]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed41_43 : Seeded case41_43 :=
  start (g:=111) (k:=344) (n:=330563) (last:=125)
    (L:=[1, 3, 5, 15, 25, 41, 43, 75, 123, 125]) (D:=[129, 205, 215, 375, 615, 645, 1025, 1075, 1763, 3075, 3225, 5125, 5289, 5375, 8815, 15375, 16125, 26445, 44075, 132225, 220375]) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_11 : scan case7_11 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_13 : scan case7_13 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_17 : scan case7_17 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_19 : scan case7_19 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_23 : scan case7_23 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_29 : scan case7_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_31 : scan case7_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_37 : scan case7_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_41 : scan case7_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_43 : scan case7_43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_47 : scan case7_47 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_53 : scan case7_53 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_59 : scan case7_59 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_61 : scan case7_61 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_67 : scan case7_67 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_71 : scan case7_71 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_73 : scan case7_73 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_79 : scan case7_79 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_83 : scan case7_83 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_89 : scan case7_89 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_97 : scan case7_97 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_101 : scan case7_101 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_103 : scan case7_103 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_107 : scan case7_107 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_109 : scan case7_109 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_113 : scan case7_113 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_127 : scan case7_127 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_131 : scan case7_131 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_137 : scan case7_137 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_139 : scan case7_139 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_149 : scan case7_149 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_151 : scan case7_151 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_157 : scan case7_157 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_163 : scan case7_163 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_167 : scan case7_167 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_173 : scan case7_173 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_179 : scan case7_179 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_181 : scan case7_181 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_191 : scan case7_191 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_193 : scan case7_193 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_197 : scan case7_197 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_199 : scan case7_199 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_13 : scan case11_13 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_17 : scan case11_17 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_19 : scan case11_19 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_23 : scan case11_23 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_29 : scan case11_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_31 : scan case11_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_37 : scan case11_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_41 : scan case11_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_43 : scan case11_43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_47 : scan case11_47 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_53 : scan case11_53 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_59 : scan case11_59 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_61 : scan case11_61 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_67 : scan case11_67 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_71 : scan case11_71 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_73 : scan case11_73 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_17 : scan case13_17 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_19 : scan case13_19 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_23 : scan case13_23 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_29 : scan case13_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_31 : scan case13_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_37 : scan case13_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_41 : scan case13_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_43 : scan case13_43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_47 : scan case13_47 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_53 : scan case13_53 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_59 : scan case13_59 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_61 : scan case13_61 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_67 : scan case13_67 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_71 : scan case13_71 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_19 : scan case17_19 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_23 : scan case17_23 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_29 : scan case17_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_31 : scan case17_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_37 : scan case17_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_41 : scan case17_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_43 : scan case17_43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_47 : scan case17_47 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_53 : scan case17_53 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_59 : scan case17_59 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan19_23 : scan case19_23 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan19_29 : scan case19_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan19_31 : scan case19_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan19_37 : scan case19_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan19_41 : scan case19_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan19_43 : scan case19_43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan19_47 : scan case19_47 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan19_53 : scan case19_53 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan23_29 : scan case23_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan23_31 : scan case23_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan23_37 : scan case23_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan23_41 : scan case23_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan23_43 : scan case23_43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan23_47 : scan case23_47 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan29_31 : scan case29_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan29_37 : scan case29_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan29_41 : scan case29_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan29_43 : scan case29_43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan29_47 : scan case29_47 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan31_37 : scan case31_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan31_41 : scan case31_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan31_43 : scan case31_43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan31_47 : scan case31_47 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan37_41 : scan case37_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan37_43 : scan case37_43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan41_43 : scan case41_43 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem verified : ∀ C ∈ casesList, Seeded C ∧ scan C = true := by
  simp only [casesList,List.forall_mem_cons]
  exact ⟨⟨seed7_11,scan7_11⟩,
    ⟨seed7_13,scan7_13⟩,
    ⟨seed7_17,scan7_17⟩,
    ⟨seed7_19,scan7_19⟩,
    ⟨seed7_23,scan7_23⟩,
    ⟨seed7_29,scan7_29⟩,
    ⟨seed7_31,scan7_31⟩,
    ⟨seed7_37,scan7_37⟩,
    ⟨seed7_41,scan7_41⟩,
    ⟨seed7_43,scan7_43⟩,
    ⟨seed7_47,scan7_47⟩,
    ⟨seed7_53,scan7_53⟩,
    ⟨seed7_59,scan7_59⟩,
    ⟨seed7_61,scan7_61⟩,
    ⟨seed7_67,scan7_67⟩,
    ⟨seed7_71,scan7_71⟩,
    ⟨seed7_73,scan7_73⟩,
    ⟨seed7_79,scan7_79⟩,
    ⟨seed7_83,scan7_83⟩,
    ⟨seed7_89,scan7_89⟩,
    ⟨seed7_97,scan7_97⟩,
    ⟨seed7_101,scan7_101⟩,
    ⟨seed7_103,scan7_103⟩,
    ⟨seed7_107,scan7_107⟩,
    ⟨seed7_109,scan7_109⟩,
    ⟨seed7_113,scan7_113⟩,
    ⟨seed7_127,scan7_127⟩,
    ⟨seed7_131,scan7_131⟩,
    ⟨seed7_137,scan7_137⟩,
    ⟨seed7_139,scan7_139⟩,
    ⟨seed7_149,scan7_149⟩,
    ⟨seed7_151,scan7_151⟩,
    ⟨seed7_157,scan7_157⟩,
    ⟨seed7_163,scan7_163⟩,
    ⟨seed7_167,scan7_167⟩,
    ⟨seed7_173,scan7_173⟩,
    ⟨seed7_179,scan7_179⟩,
    ⟨seed7_181,scan7_181⟩,
    ⟨seed7_191,scan7_191⟩,
    ⟨seed7_193,scan7_193⟩,
    ⟨seed7_197,scan7_197⟩,
    ⟨seed7_199,scan7_199⟩,
    ⟨seed11_13,scan11_13⟩,
    ⟨seed11_17,scan11_17⟩,
    ⟨seed11_19,scan11_19⟩,
    ⟨seed11_23,scan11_23⟩,
    ⟨seed11_29,scan11_29⟩,
    ⟨seed11_31,scan11_31⟩,
    ⟨seed11_37,scan11_37⟩,
    ⟨seed11_41,scan11_41⟩,
    ⟨seed11_43,scan11_43⟩,
    ⟨seed11_47,scan11_47⟩,
    ⟨seed11_53,scan11_53⟩,
    ⟨seed11_59,scan11_59⟩,
    ⟨seed11_61,scan11_61⟩,
    ⟨seed11_67,scan11_67⟩,
    ⟨seed11_71,scan11_71⟩,
    ⟨seed11_73,scan11_73⟩,
    ⟨seed13_17,scan13_17⟩,
    ⟨seed13_19,scan13_19⟩,
    ⟨seed13_23,scan13_23⟩,
    ⟨seed13_29,scan13_29⟩,
    ⟨seed13_31,scan13_31⟩,
    ⟨seed13_37,scan13_37⟩,
    ⟨seed13_41,scan13_41⟩,
    ⟨seed13_43,scan13_43⟩,
    ⟨seed13_47,scan13_47⟩,
    ⟨seed13_53,scan13_53⟩,
    ⟨seed13_59,scan13_59⟩,
    ⟨seed13_61,scan13_61⟩,
    ⟨seed13_67,scan13_67⟩,
    ⟨seed13_71,scan13_71⟩,
    ⟨seed17_19,scan17_19⟩,
    ⟨seed17_23,scan17_23⟩,
    ⟨seed17_29,scan17_29⟩,
    ⟨seed17_31,scan17_31⟩,
    ⟨seed17_37,scan17_37⟩,
    ⟨seed17_41,scan17_41⟩,
    ⟨seed17_43,scan17_43⟩,
    ⟨seed17_47,scan17_47⟩,
    ⟨seed17_53,scan17_53⟩,
    ⟨seed17_59,scan17_59⟩,
    ⟨seed19_23,scan19_23⟩,
    ⟨seed19_29,scan19_29⟩,
    ⟨seed19_31,scan19_31⟩,
    ⟨seed19_37,scan19_37⟩,
    ⟨seed19_41,scan19_41⟩,
    ⟨seed19_43,scan19_43⟩,
    ⟨seed19_47,scan19_47⟩,
    ⟨seed19_53,scan19_53⟩,
    ⟨seed23_29,scan23_29⟩,
    ⟨seed23_31,scan23_31⟩,
    ⟨seed23_37,scan23_37⟩,
    ⟨seed23_41,scan23_41⟩,
    ⟨seed23_43,scan23_43⟩,
    ⟨seed23_47,scan23_47⟩,
    ⟨seed29_31,scan29_31⟩,
    ⟨seed29_37,scan29_37⟩,
    ⟨seed29_41,scan29_41⟩,
    ⟨seed29_43,scan29_43⟩,
    ⟨seed29_47,scan29_47⟩,
    ⟨seed31_37,scan31_37⟩,
    ⟨seed31_41,scan31_41⟩,
    ⟨seed31_43,scan31_43⟩,
    ⟨seed31_47,scan31_47⟩,
    ⟨seed37_41,scan37_41⟩,
    ⟨seed37_43,scan37_43⟩,
    ⟨seed41_43,scan41_43⟩, by simp⟩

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

end OMA.FiveThree

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro b q j threelow five low high hb hq _hq3 _cop largest _n bound odd abundant primitive three many
  intro _E _P _D _r _R _G _hd _hr _eq _lo _hi _gap _dvd _pos _cover
  exact OMA.FiveThree.filtered abundant (OMA.FiveThree.represent OMA.FiveThree.verified
    b q j hb hq largest threelow five low high bound odd abundant primitive three many)

