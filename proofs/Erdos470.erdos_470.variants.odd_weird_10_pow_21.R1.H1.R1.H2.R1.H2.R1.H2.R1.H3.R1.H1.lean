import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Tactic

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1
-- Credit: @para1lel
-- H1 := ∀ b q j : ℕ, b.factorization 3 = 3 →     1 < b → q.Prime → 3 ≤ q → b.Coprime q →     (∀ p ∈ b.primeFactors, p < q) →     let n := b*q^(j+2)     n < 10^21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →     5 < n.primeFactors.card →     let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)     let P := ∑ d ∈ b.properDivisors, (d : ℤ)     let D := (b : ℤ)-P     let r := (2*P)%D     let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x     let G : ℤ := Nat.gcd (sigma 1 b) (2*b)     0 < D → 0 < r → (q : ℤ) = (2*P)/D+2 →     r*(q:ℤ)^(j+1) < 2*P+D → 2*P+D < r*(q:ℤ)^(j+2) →     (¬ ∃ s ⊆ b.divisors, (∑ d ∈ s, (d : ℤ)) = E) →     G ∣ E → 0 < E →     (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2*g+1)*(2*L+8*g+8) ≤ P →       (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →       (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →       E < L ∧ G < L) →     ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E

/- Coordinate estimates adapt the high-valuation branches and AndrewRegnier's
   PR #15985. Removing a copy of 3 bounds the excess by n/4. The Euler ratio
   of 27 is 40/27. Combining this with the extra factor of the largest prime
   in the size bound restricts the initial primes to a finite list.
   For 15 pairs the small divisors of 27*p*q cover half that seed apart from
   short gaps. Otherwise include a third prime and cover a quarter of the
   larger seed. To lift the interval, reserve divisors representing each
   residue and shift the quotient past its gaps. A slope and size check
   guarantees the necessary width at each prefix. Finally, any remaining
   gap z must satisfy σ(m) ∣ 2*m*y+z at every prefix m of n=m*y. Bound the
   least remaining prime on both sides and test terminal powers directly. -/

namespace OMA.CubicRepeated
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
  p : ℕ
  q : ℕ
  r : ℕ
  gaps : List ℕ
  g : ℕ
  run : ℕ
  jump : ℕ

def Case.core (C : Case) := if C.p=1 then [C.q,C.r] else [C.p,C.q,C.r]

def Case.scale (C : Case) := if C.p=1 then 2 else 4

def Case.width (C : Case) := C.scale*(C.jump+C.run)

def Case.thin (C : Case) := C.scale*(1+C.run)

def startNum (p a : ℕ) := 27*p^a

def startSum (p a : ℕ) := if p=1 then 40 else 40*powerSum p a

def startCases (p cap : ℕ) (f : ℕ → ℕ → Bool) :=
  if p=1 then f 27 40 else powers p cap 27 40 f

def outOfRange (t m s : ℕ) :=
  let a := (2*m-s)*t/(2*m)
  12 ≤ a ∨ 10^21 ≤ m*t^(a+2)

instance (t m s : ℕ) : Decidable (outOfRange t m s) := by unfold outOfRange;infer_instance

def past (w m s : ℕ) := outOfRange (m/w+1) m s

instance (w m s : ℕ) : Decidable (past w m s) := by unfold past;infer_instance

def bootstrap (C : Case) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    decide (140000000 ≤ m ∨ 2*m ≤ s) ||
    (decide (past C.width m s ∨ C.width*C.g ≤ m ∧ past C.thin m s) &&
     (List.range (140000000/m+1-b)).all fun j =>
       let t := b+j
       !(rough t) || powers t 140000000 m s (bootstrap C i (t+2)))

def scan (C : Case) :=
  let cap := (10^21-1)/(C.r^3)+1
  let zs := C.gaps.filter (fun z => z%4 == 2)
  startCases C.p cap fun m s =>
  powers C.q cap m s fun m s =>
  powers C.r cap m s fun m s =>
    decide (outOfRange (C.r+2) m s) ||
      (bootstrap C 6 (C.r+2) m s &&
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
theorem bootstrap_bound {C : Case} {b m s i : ℕ} (ok : bootstrap C i b m s = true) (df : s<2*m)
    (h : m<140000000) : past C.width m s ∨ C.width*C.g ≤ m ∧ past C.thin m s := by
  cases i with
  | zero => simp [bootstrap] at ok
  | succ i =>
    simp only [bootstrap,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact (ok.resolve_left (by omega)).1

theorem bootstrap_extend {C : Case} {b m s i t e : ℕ} (ok : bootstrap C i b m s = true) (df : s<2*m)
    (h : m<140000000) (mp : 0 < m) (tlo : b≤t) (prime : t.Prime) (ep : 0<e) (tp : 7<t)
    (le : m*t^e<140000000) : bootstrap C (i-1) (t+2) (m*t^e) (s*powerSum t e) = true := by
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
def Case.base (C : Case) := 27*C.p*C.q*C.r

def Covers (C : Case) (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, z ≤ n → z ∉ C.gaps → ∃ T ⊆ A, ∑ x ∈ T, x = z

def Scaled (C : Case) (m : ℕ) := ∃ n : ℕ, m ≤ C.scale*n ∧ Covers C m.properDivisors n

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
  lower : (C.p=1 ∨ 5 ≤ C.p) ∧ 5 ≤ C.q ∧ 7 ≤ C.r
  small : ∀ z ∈ C.gaps, z ≤ C.g
  safe : ∀ z ∈ C.gaps, ∀ p ∈ C.core, C.scale*((z+9)*p) ≤ C.base
  tiny : 0 < C.run ∧ C.width ≤ 52 ∧ C.g ≤ 325 ∧ C.g < C.jump*(C.r+2)
  sparse : ∀ z ∈ C.gaps, ∃ i ∈ List.range C.run, z+i ∉ C.gaps
  seed : Scaled C C.base
  bank : ∃ B, ∀ p ∈ C.core, C.scale*(9*p) ≤ C.base ∧ bankOK B C.base p

private def seedCheck (C : Case) (k n last : ℕ) (L D : List ℕ) : Prop :=
  ((C.p=1 ∨ 5 ≤ C.p) ∧ 5 ≤ C.q ∧ 7 ≤ C.r) ∧ (∀ z ∈ C.gaps, z ≤ C.g) ∧
  (∀ z ∈ C.gaps, ∀ p ∈ C.core, C.scale*((z+9)*p) ≤ C.base) ∧
  (0 < C.run ∧ C.width ≤ 52 ∧ C.g ≤ 325 ∧ C.g < C.jump*(C.r+2)) ∧
  (∀ z ∈ C.gaps, ∃ i ∈ List.range C.run, z+i ∉ C.gaps) ∧
  L.Nodup ∧ (∀ d ∈ L, d ∣ C.base ∧ d < C.base ∧ d ≤ last) ∧
  (List.range (k+1)).all (fun z => decide (z ∈ C.gaps) || possible L z) = true ∧
  grow C.g C.base n k last D = true ∧ C.base ≤ C.scale*n ∧
  ∀ p ∈ C.core, C.scale*(9*p) ≤ C.base ∧ bankOK ((L++D).take 11) C.base p

private instance (C : Case) (k n last : ℕ) (L D : List ℕ) :
    Decidable (seedCheck C k n last L D) := by unfold seedCheck; infer_instance

private theorem start {C : Case} {k n last : ℕ} {L D : List ℕ}
    (check : seedCheck C k n last L D) : Seeded C := by
  obtain ⟨low,gb,safe,tiny,sparse,nd,h,ok,cert,le,bank⟩ := check
  have init : Covers C L.toFinset k := by
    intro z hz s
    have a := List.all_eq_true.mp ok z (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true,decide_eq_true_eq] at a
    exact possible_sound nd (a.resolve_left s)
  refine ⟨low,gb,safe,tiny,sparse,⟨n,le,enlarge gb ?_ ?_ init cert⟩,⟨_,bank⟩⟩
  · intro d hd
    obtain ⟨a,b,_⟩ := h _ (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨a,b⟩
  · exact fun d hd => (h d (List.mem_toFinset.mp hd)).2.2

def Reserve (C : Case) (B p : ℕ) : Prop :=
  ∀ z : ℕ, B ≤ C.scale*z → ∃ v : ℕ, v ≤ z/p ∧ z/p-v ∉ C.gaps ∧
    ∃ T ⊆ B.properDivisors, (∀ d ∈ T, ¬p ∣ d) ∧ ∑ d ∈ T, d = z%p+v*p

private theorem small_reserve {C : Case} {p : ℕ} (hm : Seeded C) (hp : p.Prime)
    (mem : p ∈ C.core) : Reserve C C.base p := by
  intro z le
  obtain ⟨B,bb⟩ := hm.bank
  obtain ⟨low,nd,facts,sh⟩ := bb p mem
  have sp : 0 < C.scale := by unfold Case.scale;split <;> decide
  have ub : 9≤z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (Nat.le_of_mul_le_mul_left (low.trans le) sp)
  obtain ⟨v,hv,c⟩ := sh (z%p) (List.mem_range.mpr (Nat.mod_lt _ hp.pos))
  obtain ⟨T,hT,eT⟩ := possible_sound nd c
  have := List.mem_range.mp hv
  refine ⟨v,by omega,?_,T,?_,?_,eT⟩
  · intro h
    have w := hm.safe _ h p mem
    have low := Nat.le_of_mul_le_mul_left (w.trans le) sp
    have x : z/p-v+9 ≤ z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
    omega
  · intro d hd
    obtain ⟨a,b,_⟩ := facts d (List.mem_toFinset.mp (hT hd))
    exact Nat.mem_properDivisors.mpr ⟨a,b⟩
  · exact fun d hd dv => (facts d (List.mem_toFinset.mp (hT hd))).2.2 dv

private theorem reserve_at {C : Case} {p B a : ℕ} (hm : Seeded C) (sc : Scaled C B)
    (hp : p.Prime) (size : C.scale*((a+C.run)*p) ≤ B) (nd : ¬p ∣ B)
    (tiny : ∀ z ∈ C.gaps, z < a*p) : Reserve C B p := by
  intro z le
  have sp : 0<C.scale := by unfold Case.scale;split <;> decide
  have ub : a+C.run ≤ z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (Nat.le_of_mul_le_mul_left (size.trans le) sp)
  obtain ⟨i,ii,out⟩ : ∃ i ∈ List.range C.run, z/p-(a+C.run-1)+i ∉ C.gaps := by
    by_cases h : z/p-(a+C.run-1) ∈ C.gaps
    · exact hm.sparse _ h
    · exact ⟨0,List.mem_range.mpr hm.tiny.1,h⟩
  have := List.mem_range.mp ii
  let v := a+C.run-1-i
  have vmin := Nat.mul_le_mul_right p (show a≤v by unfold v;omega)
  have vmax := Nat.mul_le_mul_right p (show v+1≤a+C.run by unfold v;omega)
  rw [add_mul,one_mul] at vmax
  have rem := Nat.mod_lt z hp.pos
  obtain ⟨n,hi,cov⟩ := sc
  have lo := Nat.le_of_mul_le_mul_left (size.trans hi) sp
  obtain ⟨T,sub,eq⟩ := cov (z%p+v*p) (by omega) (fun h => by have := tiny _ h;omega)
  refine ⟨v,by unfold v;omega,?_,T,sub,?_,eq⟩
  · rwa [show z/p-v=z/p-(a+C.run-1)+i by unfold v;omega]
  · exact fun d hd dv => nd (dv.trans (Nat.mem_properDivisors.mp (sub hd)).1)

private theorem large_reserve {C : Case} {p B : ℕ} (hm : Seeded C) (sc : Scaled C B)
    (hp : p.Prime) (pl : C.r+2≤p) (size : C.width*p ≤ B ∨ C.g<p ∧ C.thin*p ≤ B)
    (nd : ¬p ∣ B) : Reserve C B p := by
  rcases size with l | ⟨g,l⟩
  · exact reserve_at (a:=C.jump) hm sc hp (by rw [←mul_assoc];exact l) nd
      (fun z hz => ((hm.small z hz).trans_lt hm.tiny.2.2.2).trans_le (Nat.mul_le_mul_left _ pl))
  · exact reserve_at (a:=1) hm sc hp (by rw [←mul_assoc];exact l) nd
      (fun z hz => by simpa using (hm.small z hz).trans_lt g)

private theorem lift {C : Case} {A B p : ℕ} (dv : B ∣ A) (np : 0 < A)
    (sc : Scaled C A) (hp : p.Prime) (reserve : Reserve C B p) : Scaled C (A*p) := by
  obtain ⟨n,le,hc⟩ := sc
  have pp := hp.pos
  refine ⟨n*p,by rw [← mul_assoc C.scale]; exact Nat.mul_le_mul_right _ le,?_⟩
  intro z hi ok
  have sub : A.properDivisors ⊆ (A*p).properDivisors := by
    intro d hd
    obtain ⟨a,b⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨a.trans (dvd_mul_right ..),b.trans_le (Nat.le_mul_of_pos_right _ pp)⟩
  by_cases hz : z ≤ n
  · obtain ⟨T,hT,eT⟩ := hc z hz ok
    exact ⟨T,hT.trans sub,eT⟩
  have lb := Nat.le_of_dvd np dv
  obtain ⟨v,vb,out,T,hT,rsv,eT⟩ := reserve z (lb.trans (le.trans (Nat.mul_le_mul_left _ (by omega))))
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

def case5_31 : Case := ⟨1,5,31,[2, 7, 11, 22, 26, 38],38,2,2⟩
def case7_17 : Case := ⟨1,7,17,[2, 5, 6, 14, 15, 23],23,3,2⟩
def case5_11 : Case := ⟨1,5,11,[2, 7, 22],22,2,2⟩
def case7_23 : Case := ⟨1,7,23,[2, 5, 6, 14, 15, 18],18,3,1⟩
def case11_13 : Case := ⟨1,11,13,[2, 5, 6, 7, 8, 18, 19, 29, 32, 35, 68, 101, 104, 107],107,5,8⟩
def case11_19 : Case := ⟨1,11,19,[2, 5, 6, 7, 8, 16, 17, 18, 25, 26, 35, 125, 134],134,5,7⟩
def case5_17 : Case := ⟨1,5,17,[2, 7, 11],11,2,1⟩
def case5_23 : Case := ⟨1,5,23,[2, 7, 11, 22, 34],34,2,2⟩
def case5_7 : Case := ⟨1,5,7,[2],2,2,1⟩
def case5_13 : Case := ⟨1,5,13,[2, 7, 11],11,2,1⟩
def case7_13 : Case := ⟨1,7,13,[2, 5, 6, 15, 18],18,3,2⟩
def case7_19 : Case := ⟨1,7,19,[2, 5, 6, 14, 15, 18, 42, 45],45,3,3⟩
def case7_29 : Case := ⟨1,7,29,[2, 5, 6, 14, 15, 18, 23, 26],26,3,1⟩
def case5_19 : Case := ⟨1,5,19,[2, 7, 11, 26],26,2,2⟩
def case7_11 : Case := ⟨1,7,11,[2, 5, 6, 26],26,3,3⟩
def case5_29_31 : Case := ⟨5,29,31,[2, 7, 11, 22, 26],26,2,1⟩
def case5_29_37 : Case := ⟨5,29,37,[2, 7, 11, 22, 26],26,2,1⟩
def case5_29_41 : Case := ⟨5,29,41,[2, 7, 11, 22, 26, 67],67,2,2⟩
def case5_29_43 : Case := ⟨5,29,43,[2, 7, 11, 22, 26],26,2,1⟩
def case5_29_47 : Case := ⟨5,29,47,[2, 7, 11, 22, 26],26,2,1⟩
def case5_29_53 : Case := ⟨5,29,53,[2, 7, 11, 22, 26],26,2,1⟩
def case5_29_59 : Case := ⟨5,29,59,[2, 7, 11, 22, 26],26,2,1⟩
def case5_29_61 : Case := ⟨5,29,61,[2, 7, 11, 22, 26],26,2,1⟩
def case5_29_67 : Case := ⟨5,29,67,[2, 7, 11, 22, 26],26,2,1⟩
def case5_29_71 : Case := ⟨5,29,71,[2, 7, 11, 22, 26, 67],67,2,1⟩
def case5_29_73 : Case := ⟨5,29,73,[2, 7, 11, 22, 26, 67],67,2,1⟩
def case5_29_79 : Case := ⟨5,29,79,[2, 7, 11, 22, 26, 67],67,2,1⟩
def case5_29_83 : Case := ⟨5,29,83,[2, 7, 11, 22, 26, 67],67,2,1⟩
def case5_29_89 : Case := ⟨5,29,89,[2, 7, 11, 22, 26, 67],67,2,1⟩
def case5_29_97 : Case := ⟨5,29,97,[2, 7, 11, 22, 26, 67],67,2,1⟩
def case5_29_101 : Case := ⟨5,29,101,[2, 7, 11, 22, 26, 67],67,2,1⟩
def case5_29_103 : Case := ⟨5,29,103,[2, 7, 11, 22, 26, 67],67,2,1⟩
def case5_29_107 : Case := ⟨5,29,107,[2, 7, 11, 22, 26, 67],67,2,1⟩
def case5_29_109 : Case := ⟨5,29,109,[2, 7, 11, 22, 26, 67],67,2,1⟩
def case5_29_113 : Case := ⟨5,29,113,[2, 7, 11, 22, 26, 67],67,2,1⟩
def case5_29_127 : Case := ⟨5,29,127,[2, 7, 11, 22, 26, 67],67,2,1⟩
def case5_29_131 : Case := ⟨5,29,131,[2, 7, 11, 22, 26, 67],67,2,1⟩
def case5_29_137 : Case := ⟨5,29,137,[2, 7, 11, 22, 26, 67],67,2,1⟩
def case5_29_139 : Case := ⟨5,29,139,[2, 7, 11, 22, 26, 67],67,2,1⟩
def case5_37_41 : Case := ⟨5,37,41,[2, 7, 11, 22, 26, 34],34,2,1⟩
def case5_37_43 : Case := ⟨5,37,43,[2, 7, 11, 22, 26, 34],34,2,1⟩
def case5_37_47 : Case := ⟨5,37,47,[2, 7, 11, 22, 26, 34],34,2,1⟩
def case5_37_53 : Case := ⟨5,37,53,[2, 7, 11, 22, 26, 34],34,2,1⟩
def case5_37_59 : Case := ⟨5,37,59,[2, 7, 11, 22, 26, 34],34,2,1⟩
def case5_37_61 : Case := ⟨5,37,61,[2, 7, 11, 22, 26, 34],34,2,1⟩
def case5_37_67 : Case := ⟨5,37,67,[2, 7, 11, 22, 26, 34],34,2,1⟩
def case5_37_71 : Case := ⟨5,37,71,[2, 7, 11, 22, 26, 34],34,2,1⟩
def case5_37_73 : Case := ⟨5,37,73,[2, 7, 11, 22, 26, 34, 71],71,2,1⟩
def case5_37_79 : Case := ⟨5,37,79,[2, 7, 11, 22, 26, 34, 71],71,2,1⟩
def case5_37_83 : Case := ⟨5,37,83,[2, 7, 11, 22, 26, 34, 71],71,2,1⟩
def case5_37_89 : Case := ⟨5,37,89,[2, 7, 11, 22, 26, 34, 71],71,2,1⟩
def case5_37_97 : Case := ⟨5,37,97,[2, 7, 11, 22, 26, 34, 71, 108],108,2,2⟩
def case5_37_101 : Case := ⟨5,37,101,[2, 7, 11, 22, 26, 34, 71, 108],108,2,2⟩
def case5_37_103 : Case := ⟨5,37,103,[2, 7, 11, 22, 26, 34, 71],71,2,1⟩
def case5_37_107 : Case := ⟨5,37,107,[2, 7, 11, 22, 26, 34, 71],71,2,1⟩
def case5_37_109 : Case := ⟨5,37,109,[2, 7, 11, 22, 26, 34, 71, 108],108,2,1⟩
def case5_37_113 : Case := ⟨5,37,113,[2, 7, 11, 22, 26, 34, 71, 108],108,2,1⟩
def case5_37_127 : Case := ⟨5,37,127,[2, 7, 11, 22, 26, 34, 71, 108],108,2,1⟩
def case5_37_131 : Case := ⟨5,37,131,[2, 7, 11, 22, 26, 34, 71, 108],108,2,1⟩
def case5_41_43 : Case := ⟨5,41,43,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_41_47 : Case := ⟨5,41,47,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_41_53 : Case := ⟨5,41,53,[2, 7, 11, 22, 26, 34, 38, 79, 120, 161],161,2,3⟩
def case5_41_59 : Case := ⟨5,41,59,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_41_61 : Case := ⟨5,41,61,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_41_67 : Case := ⟨5,41,67,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_41_71 : Case := ⟨5,41,71,[2, 7, 11, 22, 26, 34, 38, 67],67,2,1⟩
def case5_41_73 : Case := ⟨5,41,73,[2, 7, 11, 22, 26, 34, 38, 67],67,2,1⟩
def case5_41_79 : Case := ⟨5,41,79,[2, 7, 11, 22, 26, 34, 38, 67],67,2,1⟩
def case5_41_83 : Case := ⟨5,41,83,[2, 7, 11, 22, 26, 34, 38, 67, 79],79,2,1⟩
def case5_41_89 : Case := ⟨5,41,89,[2, 7, 11, 22, 26, 34, 38, 67, 79],79,2,1⟩
def case5_41_97 : Case := ⟨5,41,97,[2, 7, 11, 22, 26, 34, 38, 67, 79, 108],108,2,2⟩
def case5_41_101 : Case := ⟨5,41,101,[2, 7, 11, 22, 26, 34, 38, 67, 79, 108, 112],112,2,2⟩
def case5_41_103 : Case := ⟨5,41,103,[2, 7, 11, 22, 26, 34, 38, 67, 79],79,2,1⟩
def case5_41_107 : Case := ⟨5,41,107,[2, 7, 11, 22, 26, 34, 38, 67, 79],79,2,1⟩
def case5_41_109 : Case := ⟨5,41,109,[2, 7, 11, 22, 26, 34, 38, 67, 79, 108, 120],120,2,2⟩
def case5_41_113 : Case := ⟨5,41,113,[2, 7, 11, 22, 26, 34, 38, 67, 79, 108, 112, 120],120,2,2⟩
def case5_41_127 : Case := ⟨5,41,127,[2, 7, 11, 22, 26, 34, 38, 67, 79, 108, 112, 120, 161, 284],284,2,3⟩
def case5_43_47 : Case := ⟨5,43,47,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_43_53 : Case := ⟨5,43,53,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_43_59 : Case := ⟨5,43,59,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_43_61 : Case := ⟨5,43,61,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_43_67 : Case := ⟨5,43,67,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_43_71 : Case := ⟨5,43,71,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_43_73 : Case := ⟨5,43,73,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_43_79 : Case := ⟨5,43,79,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_43_83 : Case := ⟨5,43,83,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_43_89 : Case := ⟨5,43,89,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_43_97 : Case := ⟨5,43,97,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_43_101 : Case := ⟨5,43,101,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_43_103 : Case := ⟨5,43,103,[2, 7, 11, 22, 26, 34, 38, 110, 114],114,2,2⟩
def case5_43_107 : Case := ⟨5,43,107,[2, 7, 11, 22, 26, 34, 38, 114],114,2,2⟩
def case5_43_109 : Case := ⟨5,43,109,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_43_113 : Case := ⟨5,43,113,[2, 7, 11, 22, 26, 34, 38, 110],110,2,1⟩
def case5_47_53 : Case := ⟨5,47,53,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_47_59 : Case := ⟨5,47,59,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_47_61 : Case := ⟨5,47,61,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_47_67 : Case := ⟨5,47,67,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_47_71 : Case := ⟨5,47,71,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_47_73 : Case := ⟨5,47,73,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_47_79 : Case := ⟨5,47,79,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_47_83 : Case := ⟨5,47,83,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_47_89 : Case := ⟨5,47,89,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_47_97 : Case := ⟨5,47,97,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_47_101 : Case := ⟨5,47,101,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_47_103 : Case := ⟨5,47,103,[2, 7, 11, 22, 26, 34, 38, 114],114,2,2⟩
def case5_47_107 : Case := ⟨5,47,107,[2, 7, 11, 22, 26, 34, 38, 114, 118],118,2,2⟩
def case5_47_109 : Case := ⟨5,47,109,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_47_113 : Case := ⟨5,47,113,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_53_59 : Case := ⟨5,53,59,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_53_61 : Case := ⟨5,53,61,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_53_67 : Case := ⟨5,53,67,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_53_71 : Case := ⟨5,53,71,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_53_73 : Case := ⟨5,53,73,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_53_79 : Case := ⟨5,53,79,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_53_83 : Case := ⟨5,53,83,[2, 7, 11, 22, 26, 34, 38, 79],79,2,1⟩
def case5_53_89 : Case := ⟨5,53,89,[2, 7, 11, 22, 26, 34, 38, 79],79,2,1⟩
def case5_53_97 : Case := ⟨5,53,97,[2, 7, 11, 22, 26, 34, 38, 79],79,2,1⟩
def case5_53_101 : Case := ⟨5,53,101,[2, 7, 11, 22, 26, 34, 38, 79],79,2,1⟩
def case5_53_103 : Case := ⟨5,53,103,[2, 7, 11, 22, 26, 34, 38, 79],79,2,1⟩
def case5_53_107 : Case := ⟨5,53,107,[2, 7, 11, 22, 26, 34, 38, 79],79,2,1⟩
def case5_53_109 : Case := ⟨5,53,109,[2, 7, 11, 22, 26, 34, 38, 79, 120],120,2,2⟩
def case5_53_113 : Case := ⟨5,53,113,[2, 7, 11, 22, 26, 34, 38, 79, 120, 124],124,2,2⟩
def case5_59_61 : Case := ⟨5,59,61,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_59_67 : Case := ⟨5,59,67,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_59_71 : Case := ⟨5,59,71,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_59_73 : Case := ⟨5,59,73,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_59_79 : Case := ⟨5,59,79,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_59_83 : Case := ⟨5,59,83,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_59_89 : Case := ⟨5,59,89,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_59_97 : Case := ⟨5,59,97,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_59_101 : Case := ⟨5,59,101,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_59_103 : Case := ⟨5,59,103,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_59_107 : Case := ⟨5,59,107,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_59_109 : Case := ⟨5,59,109,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_61_67 : Case := ⟨5,61,67,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_61_71 : Case := ⟨5,61,71,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_61_73 : Case := ⟨5,61,73,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_61_79 : Case := ⟨5,61,79,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_61_83 : Case := ⟨5,61,83,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_61_89 : Case := ⟨5,61,89,[2, 7, 11, 22, 26, 34, 38, 83],83,2,1⟩
def case5_61_97 : Case := ⟨5,61,97,[2, 7, 11, 22, 26, 34, 38, 83],83,2,1⟩
def case5_61_101 : Case := ⟨5,61,101,[2, 7, 11, 22, 26, 34, 38, 83],83,2,1⟩
def case5_61_103 : Case := ⟨5,61,103,[2, 7, 11, 22, 26, 34, 38, 83],83,2,1⟩
def case5_61_107 : Case := ⟨5,61,107,[2, 7, 11, 22, 26, 34, 38, 83],83,2,1⟩
def case5_61_109 : Case := ⟨5,61,109,[2, 7, 11, 22, 26, 34, 38, 83],83,2,1⟩
def case5_67_71 : Case := ⟨5,67,71,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_67_73 : Case := ⟨5,67,73,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_67_79 : Case := ⟨5,67,79,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_67_83 : Case := ⟨5,67,83,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_67_89 : Case := ⟨5,67,89,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_67_97 : Case := ⟨5,67,97,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_67_101 : Case := ⟨5,67,101,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_67_103 : Case := ⟨5,67,103,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_67_107 : Case := ⟨5,67,107,[2, 7, 11, 22, 26, 34, 38],38,2,1⟩
def case5_71_73 : Case := ⟨5,71,73,[2, 7, 11, 22, 26, 34, 38, 67],67,2,1⟩
def case5_71_79 : Case := ⟨5,71,79,[2, 7, 11, 22, 26, 34, 38, 67],67,2,1⟩
def case5_71_83 : Case := ⟨5,71,83,[2, 7, 11, 22, 26, 34, 38, 67, 109],109,2,2⟩
def case5_71_89 : Case := ⟨5,71,89,[2, 7, 11, 22, 26, 34, 38, 67],67,2,1⟩
def case5_71_97 : Case := ⟨5,71,97,[2, 7, 11, 22, 26, 34, 38, 67],67,2,1⟩
def case5_71_101 : Case := ⟨5,71,101,[2, 7, 11, 22, 26, 34, 38, 67],67,2,1⟩
def case5_71_103 : Case := ⟨5,71,103,[2, 7, 11, 22, 26, 34, 38, 67],67,2,1⟩
def case5_73_79 : Case := ⟨5,73,79,[2, 7, 11, 22, 26, 34, 38, 67, 71],71,2,1⟩
def case5_73_83 : Case := ⟨5,73,83,[2, 7, 11, 22, 26, 34, 38, 67, 71],71,2,1⟩
def case5_73_89 : Case := ⟨5,73,89,[2, 7, 11, 22, 26, 34, 38, 67, 71, 111],111,2,2⟩
def case5_73_97 : Case := ⟨5,73,97,[2, 7, 11, 22, 26, 34, 38, 67, 71],71,2,1⟩
def case5_73_101 : Case := ⟨5,73,101,[2, 7, 11, 22, 26, 34, 38, 67, 71],71,2,1⟩
def case5_73_103 : Case := ⟨5,73,103,[2, 7, 11, 22, 26, 34, 38, 67, 71],71,2,1⟩
def case5_79_83 : Case := ⟨5,79,83,[2, 7, 11, 22, 26, 34, 38, 67, 71, 117],117,2,2⟩
def case5_79_89 : Case := ⟨5,79,89,[2, 7, 11, 22, 26, 34, 38, 67, 71, 202, 206],206,2,3⟩
def case5_79_97 : Case := ⟨5,79,97,[2, 7, 11, 22, 26, 34, 38, 67, 71],71,2,1⟩
def case5_79_101 : Case := ⟨5,79,101,[2, 7, 11, 22, 26, 34, 38, 67, 71],71,2,1⟩
def case5_79_103 : Case := ⟨5,79,103,[2, 7, 11, 22, 26, 34, 38, 67, 71],71,2,1⟩
def case5_83_89 : Case := ⟨5,83,89,[2, 7, 11, 22, 26, 34, 38, 67, 71, 79, 206],206,2,3⟩
def case5_83_97 : Case := ⟨5,83,97,[2, 7, 11, 22, 26, 34, 38, 67, 71, 79, 94, 206, 214],214,2,3⟩
def case5_83_101 : Case := ⟨5,83,101,[2, 7, 11, 22, 26, 34, 38, 67, 71, 79, 94],94,2,1⟩
def case5_89_97 : Case := ⟨5,89,97,[2, 7, 11, 22, 26, 34, 38, 67, 71, 79, 83, 123],123,2,2⟩
def case5_89_101 : Case := ⟨5,89,101,[2, 7, 11, 22, 26, 34, 38, 67, 71, 79, 83, 123, 127],127,2,2⟩
def case7_31_37 : Case := ⟨7,31,37,[2, 5, 6, 14, 15, 18, 23, 26],26,3,1⟩
def case7_31_41 : Case := ⟨7,31,41,[2, 5, 6, 14, 15, 18, 23, 26],26,3,1⟩
def case7_31_43 : Case := ⟨7,31,43,[2, 5, 6, 14, 15, 18, 23, 26, 45],45,3,2⟩
def case7_31_47 : Case := ⟨7,31,47,[2, 5, 6, 14, 15, 18, 23, 26, 45],45,3,1⟩
def case7_31_53 : Case := ⟨7,31,53,[2, 5, 6, 14, 15, 18, 23, 26, 45],45,3,1⟩
def case7_31_59 : Case := ⟨7,31,59,[2, 5, 6, 14, 15, 18, 23, 26, 45, 54],54,3,1⟩
def case7_31_61 : Case := ⟨7,31,61,[2, 5, 6, 14, 15, 18, 23, 26, 45, 54],54,3,1⟩
def case7_37_41 : Case := ⟨7,37,41,[2, 5, 6, 14, 15, 18, 23, 26],26,3,1⟩
def case7_37_43 : Case := ⟨7,37,43,[2, 5, 6, 14, 15, 18, 23, 26, 42],42,3,1⟩
def case7_37_47 : Case := ⟨7,37,47,[2, 5, 6, 14, 15, 18, 23, 26, 42],42,3,1⟩
def case7_37_53 : Case := ⟨7,37,53,[2, 5, 6, 14, 15, 18, 23, 26, 42],42,3,1⟩
def case7_37_59 : Case := ⟨7,37,59,[2, 5, 6, 14, 15, 18, 23, 26, 42],42,3,1⟩
def case7_37_61 : Case := ⟨7,37,61,[2, 5, 6, 14, 15, 18, 23, 26, 42],42,3,1⟩
def case7_41_43 : Case := ⟨7,41,43,[2, 5, 6, 14, 15, 18, 23, 26],26,3,1⟩
def case7_41_47 : Case := ⟨7,41,47,[2, 5, 6, 14, 15, 18, 23, 26],26,3,1⟩
def case7_41_53 : Case := ⟨7,41,53,[2, 5, 6, 14, 15, 18, 23, 26],26,3,1⟩
def case7_41_59 : Case := ⟨7,41,59,[2, 5, 6, 14, 15, 18, 23, 26],26,3,1⟩
def case7_43_47 : Case := ⟨7,43,47,[2, 5, 6, 14, 15, 18, 23, 26, 42, 45],45,3,1⟩
def case7_43_53 : Case := ⟨7,43,53,[2, 5, 6, 14, 15, 18, 23, 26, 42, 45],45,3,1⟩
def case7_43_59 : Case := ⟨7,43,59,[2, 5, 6, 14, 15, 18, 23, 26, 42, 45],45,3,1⟩
def case7_47_53 : Case := ⟨7,47,53,[2, 5, 6, 14, 15, 18, 23, 26, 42, 45],45,3,1⟩
def case11_17_19 : Case := ⟨11,17,19,[2, 5, 6, 7, 8, 16, 25, 35],35,5,2⟩
def case11_17_23 : Case := ⟨11,17,23,[2, 5, 6, 7, 8, 16, 19, 22, 25],25,5,2⟩
def case11_17_29 : Case := ⟨11,17,29,[2, 5, 6, 7, 8, 16, 19, 22, 25, 35],35,5,2⟩
def case11_17_31 : Case := ⟨11,17,31,[2, 5, 6, 7, 8, 16, 19, 22, 25],25,5,1⟩
def case11_17_37 : Case := ⟨11,17,37,[2, 5, 6, 7, 8, 16, 19, 22, 25, 35],35,5,1⟩
def case11_17_41 : Case := ⟨11,17,41,[2, 5, 6, 7, 8, 16, 19, 22, 25, 35, 49, 76],76,5,2⟩
def case11_17_43 : Case := ⟨11,17,43,[2, 5, 6, 7, 8, 16, 19, 22, 25, 35, 49],49,5,2⟩
def case11_17_47 : Case := ⟨11,17,47,[2, 5, 6, 7, 8, 16, 19, 22, 25, 35, 49],49,5,2⟩
def case11_23_29 : Case := ⟨11,23,29,[2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25, 58],58,5,2⟩
def case11_23_31 : Case := ⟨11,23,31,[2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25, 29, 49],49,5,2⟩
def case11_23_37 : Case := ⟨11,23,37,[2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25, 29, 55],55,5,2⟩
def case11_23_41 : Case := ⟨11,23,41,[2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25, 29, 49, 58],58,5,2⟩
def case11_23_43 : Case := ⟨11,23,43,[2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25, 29, 49],49,5,2⟩
def case11_29_31 : Case := ⟨11,29,31,[2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25, 26],26,5,1⟩
def case11_29_37 : Case := ⟨11,29,37,[2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25, 26, 35, 55, 95],95,5,3⟩
def case11_29_41 : Case := ⟨11,29,41,[2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25, 26, 35, 58],58,5,2⟩
def case11_31_37 : Case := ⟨11,31,37,[2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25, 26, 29, 66, 86],86,5,3⟩
def case11_31_41 : Case := ⟨11,31,41,[2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25, 26, 29, 49, 66, 90],90,5,3⟩
def case11_37_41 : Case := ⟨11,37,41,[2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25, 26, 29, 32, 35, 59, 66, 96],96,5,3⟩
def case13_17_19 : Case := ⟨13,17,19,[2, 5, 6, 7, 8, 11, 15, 24, 38],38,5,2⟩
def case13_17_23 : Case := ⟨13,17,23,[2, 5, 6, 7, 8, 11, 15, 19, 38],38,5,2⟩
def case13_17_29 : Case := ⟨13,17,29,[2, 5, 6, 7, 8, 11, 15, 19, 24, 35],35,5,2⟩
def case13_17_31 : Case := ⟨13,17,31,[2, 5, 6, 7, 8, 11, 15, 19, 24, 38, 46],46,5,2⟩
def case13_17_37 : Case := ⟨13,17,37,[2, 5, 6, 7, 8, 11, 15, 19, 24, 32, 35],35,5,1⟩
def case13_17_41 : Case := ⟨13,17,41,[2, 5, 6, 7, 8, 11, 15, 19, 24, 32, 35, 38, 46, 155],155,5,4⟩
def case13_17_43 : Case := ⟨13,17,43,[2, 5, 6, 7, 8, 11, 15, 19, 24, 32, 35, 38],38,5,1⟩
def case13_19_23 : Case := ⟨13,19,23,[2, 5, 6, 7, 8, 11, 15, 18, 21, 34, 38],38,5,2⟩
def case13_19_29 : Case := ⟨13,19,29,[2, 5, 6, 7, 8, 11, 15, 18, 21, 24, 34],34,5,2⟩
def case13_19_31 : Case := ⟨13,19,31,[2, 5, 6, 7, 8, 11, 15, 18, 21, 24, 38],38,5,2⟩
def case13_19_37 : Case := ⟨13,19,37,[2, 5, 6, 7, 8, 11, 15, 18, 21, 24, 34],34,5,1⟩
def case13_19_41 : Case := ⟨13,19,41,[2, 5, 6, 7, 8, 11, 15, 18, 21, 24, 34, 38],38,5,1⟩
def case13_19_43 : Case := ⟨13,19,43,[2, 5, 6, 7, 8, 11, 15, 18, 21, 24, 34, 38, 54],54,5,2⟩
def case13_23_29 : Case := ⟨13,23,29,[2, 5, 6, 7, 8, 11, 15, 18, 19, 20, 21, 34, 47, 58],58,5,2⟩
def case13_23_31 : Case := ⟨13,23,31,[2, 5, 6, 7, 8, 11, 15, 18, 19, 20, 21, 29, 38],38,5,2⟩
def case13_23_37 : Case := ⟨13,23,37,[2, 5, 6, 7, 8, 11, 15, 18, 19, 20, 21, 29, 34, 57, 58],58,5,2⟩
def case13_23_41 : Case := ⟨13,23,41,[2, 5, 6, 7, 8, 11, 15, 18, 19, 20, 21, 29, 34, 38, 47],47,5,2⟩
def case13_29_31 : Case := ⟨13,29,31,[2, 5, 6, 7, 8, 11, 15, 18, 19, 20, 21, 24],24,5,1⟩
def case13_29_37 : Case := ⟨13,29,37,[2, 5, 6, 7, 8, 11, 15, 18, 19, 20, 21, 24, 34, 35, 58],58,5,2⟩
def case13_29_41 : Case := ⟨13,29,41,[2, 5, 6, 7, 8, 11, 15, 18, 19, 20, 21, 24, 34, 35, 47],47,5,2⟩
def case13_31_37 : Case := ⟨13,31,37,[2, 5, 6, 7, 8, 11, 15, 18, 19, 20, 21, 24, 29, 33],33,5,1⟩
def case13_31_41 : Case := ⟨13,31,41,[2, 5, 6, 7, 8, 11, 15, 18, 19, 20, 21, 24, 29, 33, 38, 46, 60, 104],104,5,3⟩
def case17_19_23 : Case := ⟨17,19,23,[2, 5, 6, 7, 8, 11, 14, 15, 16, 25, 34, 38, 65],65,5,3⟩
def case17_19_29 : Case := ⟨17,19,29,[2, 5, 6, 7, 8, 11, 14, 15, 16, 24, 25, 34, 35, 43, 62],62,5,3⟩
def case17_19_31 : Case := ⟨17,19,31,[2, 5, 6, 7, 8, 11, 14, 15, 16, 24, 25, 33, 38, 42, 65],65,5,2⟩
def case17_19_37 : Case := ⟨17,19,37,[2, 5, 6, 7, 8, 11, 14, 15, 16, 24, 25, 33, 34, 35, 42, 43, 62],62,5,2⟩
def case17_19_41 : Case := ⟨17,19,41,[2, 5, 6, 7, 8, 11, 14, 15, 16, 24, 25, 33, 34, 35, 38, 43, 65],65,5,2⟩
def case17_23_29 : Case := ⟨17,23,29,[2, 5, 6, 7, 8, 11, 14, 15, 16, 19, 22, 25, 34],34,5,2⟩
def case17_23_31 : Case := ⟨17,23,31,[2, 5, 6, 7, 8, 11, 14, 15, 16, 19, 22, 25, 38, 42, 46, 65],65,5,2⟩
def case17_23_37 : Case := ⟨17,23,37,[2, 5, 6, 7, 8, 11, 14, 15, 16, 19, 22, 25, 34, 42],42,5,2⟩
def case17_29_31 : Case := ⟨17,29,31,[2, 5, 6, 7, 8, 11, 14, 15, 16, 19, 22, 23, 24, 25],25,5,1⟩
def case17_29_37 : Case := ⟨17,29,37,[2, 5, 6, 7, 8, 11, 14, 15, 16, 19, 22, 23, 24, 25, 34, 35, 43, 62],62,5,2⟩
def case19_23_29 : Case := ⟨19,23,29,[2, 5, 6, 7, 8, 11, 14, 15, 16, 17, 18, 21, 25, 34, 44],44,6,2⟩
def case19_23_31 : Case := ⟨19,23,31,[2, 5, 6, 7, 8, 11, 14, 15, 16, 17, 18, 21, 25, 38, 48, 65, 75],75,6,3⟩
def case19_23_37 : Case := ⟨19,23,37,[2, 5, 6, 7, 8, 11, 14, 15, 16, 17, 18, 21, 25, 34, 44, 48, 71, 75],75,6,2⟩
def case19_29_31 : Case := ⟨19,29,31,[2, 5, 6, 7, 8, 11, 14, 15, 16, 17, 18, 21, 24, 25, 26, 45, 74],74,6,3⟩
def case23_29_31 : Case := ⟨23,29,31,[2, 5, 6, 7, 8, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 45, 46, 47, 48, 49, 74, 75, 76, 77],77,10,3⟩

def casesList := [case5_31, case7_17, case5_11, case7_23, case11_13, case11_19, case5_17, case5_23, case5_7, case5_13, case7_13, case7_19, case7_29, case5_19, case7_11, case5_29_31, case5_29_37, case5_29_41, case5_29_43, case5_29_47, case5_29_53, case5_29_59, case5_29_61, case5_29_67, case5_29_71, case5_29_73, case5_29_79, case5_29_83, case5_29_89, case5_29_97, case5_29_101, case5_29_103, case5_29_107, case5_29_109, case5_29_113, case5_29_127, case5_29_131, case5_29_137, case5_29_139, case5_37_41, case5_37_43, case5_37_47, case5_37_53, case5_37_59, case5_37_61, case5_37_67, case5_37_71, case5_37_73, case5_37_79, case5_37_83, case5_37_89, case5_37_97, case5_37_101, case5_37_103, case5_37_107, case5_37_109, case5_37_113, case5_37_127, case5_37_131, case5_41_43, case5_41_47, case5_41_53, case5_41_59, case5_41_61, case5_41_67, case5_41_71, case5_41_73, case5_41_79, case5_41_83, case5_41_89, case5_41_97, case5_41_101, case5_41_103, case5_41_107, case5_41_109, case5_41_113, case5_41_127, case5_43_47, case5_43_53, case5_43_59, case5_43_61, case5_43_67, case5_43_71, case5_43_73, case5_43_79, case5_43_83, case5_43_89, case5_43_97, case5_43_101, case5_43_103, case5_43_107, case5_43_109, case5_43_113, case5_47_53, case5_47_59, case5_47_61, case5_47_67, case5_47_71, case5_47_73, case5_47_79, case5_47_83, case5_47_89, case5_47_97, case5_47_101, case5_47_103, case5_47_107, case5_47_109, case5_47_113, case5_53_59, case5_53_61, case5_53_67, case5_53_71, case5_53_73, case5_53_79, case5_53_83, case5_53_89, case5_53_97, case5_53_101, case5_53_103, case5_53_107, case5_53_109, case5_53_113, case5_59_61, case5_59_67, case5_59_71, case5_59_73, case5_59_79, case5_59_83, case5_59_89, case5_59_97, case5_59_101, case5_59_103, case5_59_107, case5_59_109, case5_61_67, case5_61_71, case5_61_73, case5_61_79, case5_61_83, case5_61_89, case5_61_97, case5_61_101, case5_61_103, case5_61_107, case5_61_109, case5_67_71, case5_67_73, case5_67_79, case5_67_83, case5_67_89, case5_67_97, case5_67_101, case5_67_103, case5_67_107, case5_71_73, case5_71_79, case5_71_83, case5_71_89, case5_71_97, case5_71_101, case5_71_103, case5_73_79, case5_73_83, case5_73_89, case5_73_97, case5_73_101, case5_73_103, case5_79_83, case5_79_89, case5_79_97, case5_79_101, case5_79_103, case5_83_89, case5_83_97, case5_83_101, case5_89_97, case5_89_101, case7_31_37, case7_31_41, case7_31_43, case7_31_47, case7_31_53, case7_31_59, case7_31_61, case7_37_41, case7_37_43, case7_37_47, case7_37_53, case7_37_59, case7_37_61, case7_41_43, case7_41_47, case7_41_53, case7_41_59, case7_43_47, case7_43_53, case7_43_59, case7_47_53, case11_17_19, case11_17_23, case11_17_29, case11_17_31, case11_17_37, case11_17_41, case11_17_43, case11_17_47, case11_23_29, case11_23_31, case11_23_37, case11_23_41, case11_23_43, case11_29_31, case11_29_37, case11_29_41, case11_31_37, case11_31_41, case11_37_41, case13_17_19, case13_17_23, case13_17_29, case13_17_31, case13_17_37, case13_17_41, case13_17_43, case13_19_23, case13_19_29, case13_19_31, case13_19_37, case13_19_41, case13_19_43, case13_23_29, case13_23_31, case13_23_37, case13_23_41, case13_29_31, case13_29_37, case13_29_41, case13_31_37, case13_31_41, case17_19_23, case17_19_29, case17_19_31, case17_19_37, case17_19_41, case17_23_29, case17_23_31, case17_23_37, case17_29_31, case17_29_37, case19_23_29, case19_23_31, case19_23_37, case19_29_31, case23_29_31]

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

theorem width {C : Case} {m s t e b i : ℕ} {xs : Coordinates}
    (hm : Seeded C) (mp : 0 < m) (ok : m<140000000 → bootstrap C i b m s = true) (df : s < 2*m)
    (fit : TailFits b ((t,e)::xs)) (rep : LastRepeated ((t,e)::xs))
    (len : xs.length+1≤12) (nlt : m*number ((t,e)::xs)<10^21)
    (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs)) :
    C.width*t ≤ m ∨ C.g<t ∧ C.thin*t ≤ m := by
  by_cases wide : C.width*t ≤ m
  · exact Or.inl wide
  have h : m<140000000 := by
    by_contra! big
    have t2 := (Nat.pow_le_pow_right fit.2.2.1.pos (by omega : 2≤xs.length+2)).trans (power_min fit rep)
    have a : 140000000 ≤ 52*t := (big.trans (not_le.mp wide).le).trans (Nat.mul_le_mul_right t hm.tiny.2.1)
    have x := Nat.mul_le_mul big ((Nat.pow_le_pow_left a 2).trans
      (show (52*t)^2 ≤ 52^2*number ((t,e)::xs) by rw [mul_pow];exact Nat.mul_le_mul_left _ t2))
    nlinarith only [x,nlt]
  have bound : ∀ w : ℕ, 0<w → past w m s → w*t ≤ m := by
    intro w wp past
    by_contra! bad
    have lt : m/w<t := (Nat.div_lt_iff_lt_mul wp).mpr (by rwa [mul_comm])
    have more : TailFits (m/w+1) ((t,e)::xs) := ⟨lt,fit.2⟩
    exact (slope_filter mp df more rep len nlt ab) past
  have sp : 0<C.scale := by unfold Case.scale;split <;> decide
  have ru := hm.tiny.1
  rcases bootstrap_bound (ok h) df h with w|⟨g,v⟩
  · exact Or.inl (bound C.width (Nat.mul_pos sp (by omega : 0<C.jump+C.run)) w)
  · refine Or.inr ⟨?_,bound C.thin (Nat.mul_pos sp (by omega : 0<1+C.run)) v⟩
    by_contra! low
    exact wide ((Nat.mul_le_mul_left _ low).trans g)

theorem scale_tail {C : Case} {xs : Coordinates} {b m s i : ℕ}
    (hm : Seeded C) (sc : Scaled C m) (mp : 0 < m) (pp : Prefix b m s) (ql : C.r+2≤b)
    (fit : TailFits b xs) (rep : LastRepeated xs) (len : xs.length≤12)
    (fuel : 140000000 ≤ m*9^i) (ok : m<140000000 → bootstrap C i b m s = true)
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
    have w := width hm mp ok df fit rep len nlt ab
    have bank := large_reserve hm sc tp tlow w (fun dv => (pp.lt _ tp dv).not_ge bt)
    have st := lift_powers (dvd_refl _) mp sc tp bank e
    have rp := Nat.mul_pos mp (pow_pos tp.pos e)
    have more : 140000000 ≤ m*t^e*9^(i-1) := by
      rcases i with _|j
      · simpa only [Nat.zero_sub,pow_zero,mul_one] using fuel.trans (Nat.mul_le_mul_right (9^0) (Nat.le_mul_of_pos_right _ (pow_pos tp.pos e)))
      · rw [pow_succ',←mul_assoc] at fuel
        exact fuel.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ powL))
    have safe : m*t^e<140000000 → bootstrap C (i-1) (t+2) (m*t^e) (s*powerSum t e) = true := by
      intro sm
      have h := (Nat.le_mul_of_pos_right m (pow_pos tp.pos e)).trans_lt sm
      exact bootstrap_extend (ok h) df h mp bt tp ep (by omega) sm
    rw [number_cons,←mul_assoc] at nlt prim ⊢
    have rep' : LastRepeated xs := by cases xs <;> trivial
    exact ih st rp (pp.extend bt tp) (by omega) tl rep' (by simp only [List.length_cons] at len;omega)
      more safe nlt (by simpa only [number,divisorSum,List.map_cons,List.prod_cons,mul_assoc] using ab) prim
def possiblePair (a b c : ℕ) := ∃ r ∈ List.range 13, 3 ≤ r ∧
    a*b*tailMinimum c r ≤ 37037037037037037037 ∧
    27*((a-1)*(b-1)*tailDen c r) < 20*(a*b*tailNum c r)

instance (a b c : ℕ) : Decidable (possiblePair a b c) := by unfold possiblePair; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem pair_window {p q i j : ℕ} {xs : Coordinates}
    (pp : p.Prime) (qp : q.Prime) (ip : 0 < i) (jp : 0 < j)
    (rep : LastRepeated xs) (len : 3 ≤ xs.length) (lu : xs.length < 13)
    (pos : 0 < number ((p,i)::(q,j)::xs))
    (cap : number ((p,i)::(q,j)::xs) ≤ 37037037037037037037)
    (hi : 27*number ((p,i)::(q,j)::xs) < 20*divisorSum ((p,i)::(q,j)::xs))
    {a b c : ℕ} (ap : 1 < a) (aq : 1 < b) (ac : 1 < c)
    (pl : a ≤ p) (ql : b ≤ q) (fit : TailFits c xs) : possiblePair a b c := by
  refine ⟨xs.length,List.mem_range.mpr lu,len,?_,?_⟩
  · change p^i*(q^j*number xs) ≤ _ at cap
    rw [← mul_assoc] at cap
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul (pl.trans (Nat.le_self_pow ip.ne' p))
      (ql.trans (Nat.le_self_pow jp.ne' q))) (tailMinimum_le_number fit rep)) cap
  let ys := (p,i)::(q,j)::xs
  have low : (27:ℚ)/20 < (divisorSum ys:ℚ)/number ys := by
    rw [div_lt_div_iff₀ (by norm_num) (by exact_mod_cast pos)]
    exact_mod_cast (by rw [mul_comm _ 20]; exact hi : 27*number ys < divisorSum ys*20)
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
  have ub : (27:ℚ)/20 < (↑a*↑b*↑(tailNum c xs.length))/(↑(a-1)*↑(b-1)*↑(tailDen c xs.length)) := by
    simpa only [limitingIndex,Nat.cast_sub (by omega : 1≤a),Nat.cast_sub (by omega : 1≤b),
      Nat.cast_one,div_mul_div_comm] using bound
  rw [div_lt_div_iff₀ (by norm_num) hp,mul_comm _ (20:ℚ)] at ub
  exact_mod_cast ub

def possibleTriple (a b c r : ℕ) := ∃ l ∈ List.range 13, 2 ≤ l ∧
    a*b*c*tailMinimum r l ≤ 37037037037037037037 ∧
    27*((a-1)*((b-1)*((c-1)*tailDen r l))) < 20*(a*(b*(c*tailNum r l)))

instance (a b c r : ℕ) : Decidable (possibleTriple a b c r) := by unfold possibleTriple; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem triple_window {p q r i j k : ℕ} {xs : Coordinates}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (ip : 0 < i) (jp : 0 < j) (kp : 0 < k)
    (rep : LastRepeated xs) (len : 2 ≤ xs.length) (lu : xs.length < 13)
    (pos : 0 < number ((p,i)::(q,j)::(r,k)::xs))
    (cap : number ((p,i)::(q,j)::(r,k)::xs) ≤ 37037037037037037037)
    (hi : 27*number ((p,i)::(q,j)::(r,k)::xs) < 20*divisorSum ((p,i)::(q,j)::(r,k)::xs))
    {a b c d : ℕ} (ap : 1 < a) (aq : 1 < b) (ar : 1 < c) (ad : 1 < d)
    (pl : a ≤ p) (ql : b ≤ q) (rl : c ≤ r) (fit : TailFits d xs) : possibleTriple a b c d := by
  refine ⟨xs.length,List.mem_range.mpr lu,len,?_,?_⟩
  · change p^i*(q^j*(r^k*number xs)) ≤ _ at cap
    simp only [←mul_assoc] at cap
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (pl.trans (Nat.le_self_pow ip.ne' _))
      (ql.trans (Nat.le_self_pow jp.ne' _))) (rl.trans (Nat.le_self_pow kp.ne' _)))
      (tailMinimum_le_number fit rep)) cap
  let ys := (p,i)::(q,j)::(r,k)::xs
  have dt : 0 < (20:ℚ) := by norm_num
  have low : (27:ℚ)/20 < (divisorSum ys:ℚ)/number ys := by
    rw [div_lt_div_iff₀ dt (by exact_mod_cast pos)]
    exact_mod_cast (by rw [mul_comm _ (20)];exact hi : 27*number ys < divisorSum ys*20)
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
  have ub : (27:ℚ)/20 < (↑a*(↑b*(↑c*↑(tailNum d xs.length))))/
      (↑(a-1)*(↑(b-1)*(↑(c-1)*↑(tailDen d xs.length)))) := by
    simpa only [limitingIndex,Nat.cast_sub (by omega : 1≤a),Nat.cast_sub (by omega : 1≤b),
      Nat.cast_sub (by omega : 1≤c),Nat.cast_one,div_mul_div_comm] using bound
  rw [div_lt_div_iff₀ dt hp,mul_comm _ (20:ℚ)] at ub
  exact_mod_cast ub

def listed (p q r : ℕ) := ∃ C ∈ casesList, p=C.p ∧ q=C.q ∧ r=C.r

instance (p q r : ℕ) : Decidable (listed p q r) := by unfold listed; infer_instance

def longer (p q : ℕ) := (29≤q ∨ 11≤p ∧ 17≤q) ∧
  ∀ r ∈ List.range 144, q+2≤r → r.Prime → possibleTriple p q r (r+2) → listed p q r

instance (p q : ℕ) : Decidable (longer p q) := by unfold longer;infer_instance

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem candidates : ∀ p ∈ List.range 29, 5 ≤ p → p.Prime →
    ∀ q ∈ List.range 98, p+2 ≤ q → q.Prime → possiblePair p q (q+2) →
      listed 1 p q ∨ longer p q := by decide +kernel

theorem chooseCase {p q r : ℕ} (pl : 5 ≤ p) (pp : p.Prime) (pq : p+2 ≤ q) (qp : q.Prime)
    (qr : q+2 ≤ r) (rp : r.Prime)
    (two : ∀ a b c : ℕ, 1<a → 1<b → 1<c → a ≤ p → b ≤ q → c ≤ q+2 → possiblePair a b c)
    (three : ∀ a b c d : ℕ, 1<a → 1<b → 1<c → 1<d → a ≤ p → b ≤ q → c ≤ r → d ≤ r+2 → possibleTriple a b c d) :
    listed 1 p q ∨ listed p q r := by
  have pu : p < 29 := by
    by_contra! bad
    exact (by decide +kernel : ¬possiblePair 29 31 33) (two 29 31 33 (by decide) (by decide) (by decide)
      bad (by omega) (by omega))
  have qu : q < 98 := by
    by_contra! bad
    exact (by decide +kernel : ¬possiblePair 5 98 100) (two 5 98 100 (by decide) (by decide) (by decide)
      pl bad (by omega))
  rcases candidates p (List.mem_range.mpr pu) pl pp q (List.mem_range.mpr qu) pq qp
    (two p q _ (by omega) (by omega) (by omega) le_rfl le_rfl le_rfl) with pair|⟨size,rs⟩
  · exact Or.inl pair
  have ru : r < 144 := by
    by_contra! bad
    rcases size with ql|⟨a,b⟩
    · exact (by decide +kernel : ¬ possibleTriple 5 29 144 146)
        (three _ _ _ _ (by decide) (by decide) (by decide) (by decide) pl ql bad (by omega))
    · exact (by decide +kernel : ¬ possibleTriple 11 17 144 146)
        (three _ _ _ _ (by decide) (by decide) (by decide) (by decide) a b bad (by omega))
  exact Or.inr (rs r (List.mem_range.mpr ru) qr rp
    (three p q r _ (by omega) (by omega) (by omega) (by omega) le_rfl le_rfl le_rfl le_rfl))

theorem start_sound {p a cap : ℕ} {f : ℕ → ℕ → Bool} (pp : p=1 ∨ 5≤p) (ap : 0<a) (capH : cap ≤ 10^21)
    (ub : startNum p a < cap) (ok : startCases p cap f = true) :
    f (startNum p a) (startSum p a) = true := by
  rcases pp with rfl|pl
  · simpa [startNum,startSum,startCases] using ok
  have h : p≠1 := by omega
  rw [startCases,if_neg h] at ok
  rw [startSum,if_neg h]
  exact powers_sound pl ap (by decide) capH ub ok

set_option maxHeartbeats 1400000 in
theorem first_lift {C : Case} {a i j : ℕ} (hm : Seeded C) (pp : C.p=1 ∨ C.p.Prime)
    (qp : C.q.Prime) (rp : C.r.Prime) (ap : 0 < a) (ip : 0 < i) (jp : 0 < j) :
    Scaled C (startNum C.p a*C.q^i*C.r^j) := by
  have ppos : 0<C.p := by have := hm.lower.1;omega
  have bp : 0<C.base := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) ppos) qp.pos) rp.pos
  have sp : Scaled C (C.base*C.p^(a-1)) := by
    rcases pp with one|p
    · rw [one,one_pow,mul_one];exact hm.seed
    · exact lift_powers (dvd_refl _) bp hm.seed p (small_reserve hm p (by simp [Case.core,p.ne_one])) (a-1)
  have sq := lift_powers (dvd_mul_right C.base _) (Nat.mul_pos bp (pow_pos ppos _)) sp qp
    (small_reserve hm qp (by unfold Case.core;split <;> simp)) (i-1)
  have sr := lift_powers (dvd_mul_of_dvd_left (dvd_mul_right C.base _) _)
    (Nat.mul_pos (Nat.mul_pos bp (pow_pos ppos _)) (pow_pos qp.pos _)) sq rp
    (small_reserve hm rp (by unfold Case.core;split <;> simp)) (j-1)
  have ep : C.p^a=C.p*C.p^(a-1) := by rw [←pow_succ',show a-1+1=a by omega]
  have eq : C.q^i=C.q*C.q^(i-1) := by rw [←pow_succ',show i-1+1=i by omega]
  have er : C.r^j=C.r*C.r^(j-1) := by rw [←pow_succ',show j-1+1=j by omega]
  rw [startNum,ep,eq,er]
  unfold Case.base at sr
  convert sr using 1
  ring

set_option maxHeartbeats 1400000 in
theorem scan_extract {C : Case} {a i j : ℕ} (hm : Seeded C) (ok : scan C = true)
    (ap : 0 < a) (ip : 0 < i) (jp : 0 < j)
    (lt : startNum C.p a*C.q^i*C.r^j*C.r^3 < 10^21) :
    let m := startNum C.p a*C.q^i*C.r^j
    let s := startSum C.p a*powerSum C.q i*powerSum C.r j
    ¬ outOfRange (C.r+2) m s →
    bootstrap C 6 (C.r+2) m s = true ∧
    ∀ z ∈ C.gaps, z%4=2 → Nat.gcd (2*m) s ∣ z → walk z 12 (C.r+2) m s = true := by
  intro m s safe
  obtain ⟨pl,ql,rl⟩ := hm.lower
  have ppos : 0<C.p := by omega
  have pos : 0 < startNum C.p a := by unfold startNum;positivity
  have rpow : 0<C.r^3 := by positivity
  have cap : (10^21-1)/C.r^3+1≤10^21 := by have := Nat.div_le_self (10^21-1) (C.r^3);omega
  have small : startNum C.p a*C.q^i*C.r^j < (10^21-1)/C.r^3+1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le rpow).mpr (by omega))
  have s2 := (Nat.le_mul_of_pos_right _ (show 0<C.r^j by positivity)).trans_lt small
  have s1 := (Nat.le_mul_of_pos_right _ (show 0<C.q^i by positivity)).trans_lt s2
  have a₁ := start_sound pl ap cap s1 ok
  have a₂ := powers_sound ql ip pos cap s2 a₁
  have a₃ := powers_sound (by omega) jp (by positivity) cap small a₂
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at a₃
  have v := a₃.resolve_left safe
  refine ⟨v.1,?_⟩
  intro z hz mod4 dvd
  have x := List.all_eq_true.mp v.2 z (List.mem_filter.mpr ⟨hz,by simp [mod4]⟩)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at x
  exact x.resolve_left (not_not.mpr dvd)

theorem cofactor_facts {n : ℕ} (hn : n<10^21)
    (ha : n.Abundant) (hprim : ∀ d∈n.properDivisors,d.Deficient)
    {xs : Coordinates} (coords : primeCoordinates n=(3,3)::xs) :
    n = 27*number xs ∧ 0 < number xs ∧ number xs ≤ 37037037037037037037 ∧
    27*number xs < 20*divisorSum xs ∧ (∑ d ∈ n.divisors,d) = 40*divisorSum xs ∧
    4*((∑ d ∈ n.divisors,d) - 2*n) ≤ n := by
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1,primeCoordinates_pairwise n⟩
  rw [coords] at valid
  have validTail : PrimeCoordinates xs := by
    exact ⟨fun x hx => valid.1 x (List.mem_cons_of_mem _ hx),(List.pairwise_cons.mp valid.2).2⟩
  have validPrev : PrimeCoordinates ((3,2)::xs) := by
    simpa only [PrimeCoordinates,List.mem_cons,forall_eq_or_imp,List.pairwise_cons] using valid
  have mp : 0<number xs := number_pos validTail.1
  have nEq : n=27*number xs := by
    have h := primeCoordinates_prod (n:=n) ha.pos.ne'
    change number (primeCoordinates n)=n at h
    rw [coords,number_cons] at h
    exact h.symm
  have sigmaEq : (∑ d∈n.divisors,d)=40*divisorSum xs := by
    have h := divisorSum_eq valid
    change 40*divisorSum xs=(∑ d∈(27*number xs).divisors,d) at h
    rw [←nEq] at h
    exact h.symm
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have pd : number ((3,2)::xs) ∈ n.properDivisors := by
    change 9*number xs ∈ n.properDivisors
    rw [Nat.mem_properDivisors,nEq]
    exact ⟨mul_dvd_mul_right (by decide : 9 ∣ 27) _,by omega⟩
  have deficient := (deficient_iff_divisorSum_lt validPrev).mp (hprim _ pd)
  change 13*divisorSum xs < 2*(9*number xs) at deficient
  exact ⟨nEq,mp,by omega,by omega,sigmaEq,by omega⟩
set_option maxHeartbeats 1800000 in
theorem apply_case {C : Case} {a i j t e z : ℕ} {xs : Coordinates}
    (hm : Seeded C) (scanOK : scan C = true) (pp : C.p=1 ∨ C.p.Prime) (qp : C.q.Prime) (rp : C.r.Prime)
    (pq : C.p+2 ≤ C.q) (qr : C.q+2 ≤ C.r) (ap : 0 < a) (ip : 0 < i) (jp : 0 < j)
    (fit : TailFits (C.r+2) ((t,e)::xs)) (rep : LastRepeated ((t,e)::xs))
    (ll : 2 ≤ xs.length+1) (lu : xs.length+1 ≤ 12) (zp : 0<z)
    (odd : Odd (startNum C.p a*C.q^i*C.r^j*number ((t,e)::xs))) :
    let m := startNum C.p a*C.q^i*C.r^j
    let s := startSum C.p a*powerSum C.q i*powerSum C.r j
    let n := m*number ((t,e)::xs)
    n<10^21 → (∀ d∈n.properDivisors,d.Deficient) → s*divisorSum ((t,e)::xs)=2*n+z →
    4*z ≤ n → ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = z := by
  intro m s n lt prim eq half
  obtain ⟨pl,ql,rl⟩ := hm.lower
  have ppos : 0<C.p := by omega
  have mp : 0 < m := by dsimp only [m,startNum];positivity
  have inv : Prefix (C.r+2) m s := by
    have h : Prefix 5 27 40 := by
      constructor
      · decide
      · intro t tp td
        have e := tp.dvd_of_dvd_pow (show t ∣ 3^3 from td)
        exact (Nat.le_of_dvd (by decide) e).trans_lt (by decide)
    have pre : Prefix C.q (startNum C.p a) (startSum C.p a) := by
      rcases pl with one|p
      · simp only [startNum,startSum,one,one_pow,mul_one,if_true]
        exact ⟨h.eq,fun t tp td => (h.lt _ tp td).trans_le ql⟩
      · rw [startSum,if_neg (by omega : C.p≠1)]
        have hp := h.extend (j:=a) p (pp.resolve_left (by omega))
        exact ⟨hp.eq,fun t tp td => (hp.lt _ tp td).trans_le pq⟩
    exact (pre.extend (j:=i) le_rfl qp).extend qr rp
  have pc : C.r^3 ≤ number ((t,e)::xs) :=
    (Nat.pow_le_pow_left (by have := fit.1;omega : C.r≤t) 3).trans
      ((Nat.pow_le_pow_right fit.2.2.1.pos (by omega : 3≤xs.length+2)).trans (power_min fit rep))
  have cap : m*C.r^3<10^21 := (Nat.mul_le_mul_left _ pc).trans_lt lt
  have ab : 2*n < s*divisorSum ((t,e)::xs) := by omega
  have df := inv.small prim (dvd_mul_right ..) (lt_mul_of_one_lt_right mp
    ((one_lt_pow₀ (by omega : 1<C.r) (by decide : 3≠0)).trans_le pc))
  obtain ⟨boot,checks⟩ := scan_extract hm scanOK ap ip jp cap (slope_filter mp df fit rep lu lt ab)
  have init := first_lift hm pp qp rp ap ip jp
  have enough : 140000000 ≤ m*9^6 := by
    have h : 945 ≤ m := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_mul_of_pos_right 27 (pow_pos ppos a))
      (ql.trans (Nat.le_self_pow ip.ne' _))) (rl.trans (Nat.le_self_pow jp.ne' _))
    exact (by decide : 140000000 ≤ 945*9^6).trans (Nat.mul_le_mul_right _ h)
  obtain ⟨w,wb,cov⟩ := scale_tail hm init mp inv le_rfl fit rep lu enough (fun _ => boot) lt ab prim
  by_cases gap : z ∈ C.gaps
  case neg =>
    change n ≤ C.scale*w at wb
    have : z≤w := by unfold Case.scale at wb;split at wb <;> omega
    exact cov z this gap
  have large : 1400 ≤ s := by
    have h : 40 ≤ startSum C.p a := by
      unfold startSum
      split
      · exact le_rfl
      · exact Nat.le_mul_of_pos_right _ ((pow_pos ppos a).trans_le (pow_le_sum _ _))
    exact Nat.mul_le_mul (Nat.mul_le_mul h
      (ql.trans ((Nat.le_self_pow ip.ne' _).trans (pow_le_sum _ _))))
      (rl.trans ((Nat.le_self_pow jp.ne' _).trans (pow_le_sum _ _)))
  have four : 4 ∣ s := by
    have u : 4 ∣ startSum C.p a := by
      unfold startSum
      split
      · decide
      · exact dvd_mul_of_dvd_left (by decide) _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left u _) _
  have gd : Nat.gcd (2*m) s ∣ z := by
    have div := (Nat.gcd_dvd_right (2*m) s).trans (dvd_of_mul_right_eq _ eq)
    dsimp only [n] at div
    rw [←mul_assoc 2 m (number ((t,e)::xs))] at div
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)).mpr div
  have mod4 : z%4=2 := by
    obtain ⟨v,hv⟩ := dvd_mul_of_dvd_left four (divisorSum ((t,e)::xs))
    obtain ⟨u,hu⟩ : Odd n := odd
    omega
  have sz : z < s := by have := hm.small z gap; have := hm.tiny.2.2.1; omega
  exfalso
  exact walk_sound (checks z gap mod4 gd) (by omega) mp sz zp fit rep lu lu lt eq


set_option maxHeartbeats 2100000 in
theorem select_case (certificate : ∀ C ∈ casesList, Seeded C ∧ scan C = true)
    {n p q r t i j k e : ℕ} {xs : Coordinates}
    (hn : n<10^21) (odd : Odd n) (ha : n.Abundant) (prim : ∀ d∈n.properDivisors,d.Deficient)
    (coords : primeCoordinates n=(3,3)::(p,i)::(q,j)::(r,k)::(t,e)::xs)
    (fit : TailFits 5 ((p,i)::(q,j)::(r,k)::(t,e)::xs)) (rep : LastRepeated ((t,e)::xs))
    (len : 2 ≤ xs.length+1) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors,d) - 2*n := by
  obtain ⟨ne,positive,cap,high,sv,half⟩ := cofactor_facts hn ha prim coords
  have lu : xs.length+2 < 13 := by
    by_contra! bad
    have ub := tailMinimum_le_number fit rep
    have ld : 15≤((p,i)::(q,j)::(r,k)::(t,e)::xs).length := by simp only [List.length_cons];omega
    have h := (tailMinimum_mono_length (by decide : 1≤5) ld).trans (ub.trans cap)
    exact (by decide +kernel : ¬ tailMinimum 5 15≤37037037037037037037) h
  obtain ⟨pl,_,pp,_,ip,pq,_,qp,_,jp,rfit⟩ := fit
  have ⟨qr,_,rp,_,kp,tl⟩ := rfit
  have two : ∀ a b c : ℕ, 1<a → 1<b → 1<c → a ≤ p → b ≤ q → c ≤ q+2 → possiblePair a b c := by
    intro d f g hd hf hg dp fq gt
    exact pair_window (xs:=(r,k)::(t,e)::xs) pp qp ip jp rep (by simp only [List.length_cons];omega)
      lu positive cap high hd hf hg dp fq ⟨gt.trans qr,rfit.2⟩
  have three : ∀ a b c d : ℕ, 1<a → 1<b → 1<c → 1<d → a ≤ p → b ≤ q → c ≤ r → d ≤ r+2 → possibleTriple a b c d := by
    intro a b c d ha hb hc hd bp cq dr ft
    exact triple_window (xs:=(t,e)::xs) pp qp rp ip jp kp rep len (by simp only [List.length_cons];omega)
      positive cap high ha hb hc hd bp cq dr ⟨ft.trans tl.1,tl.2⟩
  let z := (∑ d ∈ n.divisors,d) - 2*n
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have zp : 0<z := Nat.sub_pos_of_lt ab
  have eq : (∑ d ∈ n.divisors,d) = 2*n+z := (Nat.add_sub_of_le ab.le).symm
  rcases chooseCase pl pp pq qp qr rp two three with ⟨C,mem,one,rfl,rfl⟩|⟨C,mem,rfl,rfl,rfl⟩
  · obtain ⟨hm,hc⟩ := certificate C mem
    have nform : n=startNum C.p 1*C.q^i*C.r^j*number ((r,k)::(t,e)::xs) := by
      simpa only [startNum,←one,one_pow,mul_one,number_cons,mul_assoc] using ne
    have useCase := apply_case (a:=1) (xs:=(t,e)::xs) (t:=r) (e:=k) hm hc (Or.inl one.symm)
      pp qp (by omega) pq (by decide) ip jp ⟨qr,rfit.2⟩ rep (by simp only [List.length_cons];omega)
      (by simp only [List.length_cons];omega) zp (by rwa [←nform])
    dsimp only at useCase
    rw [←nform] at useCase
    exact useCase hn prim (by rw [←eq,sv];simp only [startSum,←one,if_true,divisorSum,List.map_cons,List.prod_cons,mul_assoc]) half
  · obtain ⟨hm,hc⟩ := certificate C mem
    have nform : n=startNum C.p i*C.q^j*C.r^k*number ((t,e)::xs) := by
      simpa only [startNum,number_cons,mul_assoc] using ne
    have useCase := apply_case hm hc (Or.inr pp) qp rp pq qr ip jp kp tl rep len (by omega) zp (by rwa [←nform])
    dsimp only at useCase
    rw [←nform] at useCase
    exact useCase hn prim (by rw [←eq,sv];simp only [startSum,if_neg pp.ne_one,divisorSum,List.map_cons,List.prod_cons,mul_assoc]) half

theorem represent (certificate : ∀ C ∈ casesList, Seeded C ∧ scan C = true)
    (b q j : ℕ) (hb : 1<b) (hq : q.Prime)
    (largest : ∀ p∈b.primeFactors,p<q) (exp3 : b.factorization 3=3)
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
  have threeb : 3∣b := (Nat.prime_three.dvd_iff_one_le_factorization bp).mpr (by omega)
  have three : 3∣n := dvd_mul_of_dvd_left threeb _
  have q3 : 3<q := largest 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,threeb,bp⟩)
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
  have eu : n.factorization 3 = 3 := by
    dsimp [n]
    rw [Nat.factorization_mul bp (pow_ne_zero _ hq.ne_zero),Nat.factorization_pow,hq.factorization]
    simpa [q3.ne] using exp3
  obtain _|⟨⟨p,i⟩,xs⟩ := xs
  · simp at len
  obtain _|⟨⟨v,l⟩,xs⟩ := xs
  · simp at len
  obtain _|⟨⟨w,k⟩,xs⟩ := xs
  · simp at len
  obtain _|⟨⟨t,e⟩,ys⟩ := xs
  · simp at len
  rw [eu] at coords
  exact select_case certificate bound odd abundant primitive coords tail
    repeated (by simp only [List.length_cons] at len;omega)


set_option maxHeartbeats 0 in
theorem seed5_31 : Seeded case5_31 :=
  start (k:=190) (n:=2093) (last:=93)
    (L:=[1, 3, 5, 9, 15, 27, 31, 45, 93]) (D:=[135, 155, 279, 465, 837, 1395]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_17 : Seeded case7_17 :=
  start (k:=112) (n:=1607) (last:=51)
    (L:=[1, 3, 7, 9, 17, 21, 27, 51]) (D:=[63, 119, 153, 189, 357, 459, 1071]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_11 : Seeded case5_11 :=
  start (k:=81) (n:=743) (last:=33)
    (L:=[1, 3, 5, 9, 11, 15, 27, 33]) (D:=[45, 55, 99, 135, 165, 297]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_23 : Seeded case7_23 :=
  start (k:=204) (n:=2174) (last:=69)
    (L:=[1, 3, 7, 9, 21, 23, 27, 63, 69]) (D:=[161, 189, 207, 483, 621, 1449]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_13 : Seeded case11_13 :=
  start (k:=684) (n:=1931) (last:=297)
    (L:=[1, 3, 9, 11, 13, 27, 33, 39, 99, 117, 143, 297]) (D:=[351, 429, 1287]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_19 : Seeded case11_19 :=
  start (k:=3822) (n:=2822) (last:=1881)
    (L:=[1, 3, 9, 11, 19, 27, 33, 57, 99, 171, 209, 297, 513, 627, 1881]) (D:=[]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_17 : Seeded case5_17 :=
  start (k:=38) (n:=1148) (last:=17)
    (L:=[1, 3, 5, 9, 15, 17]) (D:=[27, 45, 51, 85, 135, 153, 255, 459]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_23 : Seeded case5_23 :=
  start (k:=162) (n:=1553) (last:=69)
    (L:=[1, 3, 5, 9, 15, 23, 27, 45, 69]) (D:=[115, 135, 207, 345, 621]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_7 : Seeded case5_7 :=
  start (k:=13) (n:=473) (last:=7)
    (L:=[1, 3, 5, 7]) (D:=[9, 15, 21, 27, 35, 45, 63, 105, 135, 189]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_13 : Seeded case5_13 :=
  start (k:=61) (n:=878) (last:=27)
    (L:=[1, 3, 5, 9, 13, 15, 27]) (D:=[39, 45, 65, 117, 135, 195, 351]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_13 : Seeded case7_13 :=
  start (k:=62) (n:=1229) (last:=27)
    (L:=[1, 3, 7, 9, 13, 21, 27]) (D:=[39, 63, 91, 117, 189, 273, 351, 819]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_19 : Seeded case7_19 :=
  start (k:=294) (n:=1796) (last:=133)
    (L:=[1, 3, 7, 9, 19, 21, 27, 57, 63, 133]) (D:=[171, 189, 399, 513, 1197]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_29 : Seeded case7_29 :=
  start (k:=133) (n:=2741) (last:=63)
    (L:=[1, 3, 7, 9, 21, 27, 29, 63]) (D:=[87, 189, 203, 261, 609, 783, 1827]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_19 : Seeded case5_19 :=
  start (k:=97) (n:=1283) (last:=45)
    (L:=[1, 3, 5, 9, 15, 19, 27, 45]) (D:=[57, 95, 135, 171, 285, 513]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_11 : Seeded case7_11 :=
  start (k:=148) (n:=1040) (last:=63)
    (L:=[1, 3, 7, 9, 11, 21, 27, 33, 63]) (D:=[77, 99, 189, 231, 297]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_29_31 : Seeded case5_29_31 :=
  start (k:=62) (n:=30342) (last:=29)
    (L:=[1, 3, 5, 9, 15, 27, 29]) (D:=[31, 45, 87, 93, 135, 145, 155, 261, 279, 435, 465, 783, 837, 899, 1305, 1395, 2697, 3915, 4185, 4495, 8091]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_29_37 : Seeded case5_29_37 :=
  start (k:=144) (n:=36214) (last:=45)
    (L:=[1, 3, 5, 9, 15, 27, 29, 37, 45]) (D:=[87, 111, 135, 145, 185, 261, 333, 435, 555, 783, 999, 1073, 1305, 1665, 3219, 3915, 4995, 5365, 9657, 16095]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_29_41 : Seeded case5_29_41 :=
  start (k:=194) (n:=40129) (last:=87)
    (L:=[1, 3, 5, 9, 15, 27, 29, 41, 45, 87]) (D:=[123, 135, 145, 205, 261, 369, 435, 615, 783, 1107, 1189, 1305, 1845, 3567, 3915, 5535, 5945, 10701, 17835]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_29_43 : Seeded case5_29_43 :=
  start (k:=105) (n:=42087) (last:=43)
    (L:=[1, 3, 5, 9, 15, 27, 29, 43]) (D:=[45, 87, 129, 135, 145, 215, 261, 387, 435, 645, 783, 1161, 1247, 1305, 1935, 3741, 3915, 5805, 6235, 11223, 18705]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_29_47 : Seeded case5_29_47 :=
  start (k:=154) (n:=46002) (last:=47)
    (L:=[1, 3, 5, 9, 15, 27, 29, 45, 47]) (D:=[87, 135, 141, 145, 235, 261, 423, 435, 705, 783, 1269, 1305, 1363, 2115, 3915, 4089, 6345, 6815, 12267, 20445]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_29_53 : Seeded case5_29_53 :=
  start (k:=160) (n:=51874) (last:=53)
    (L:=[1, 3, 5, 9, 15, 27, 29, 45, 53]) (D:=[87, 135, 145, 159, 261, 265, 435, 477, 783, 795, 1305, 1431, 1537, 2385, 3915, 4611, 7155, 7685, 13833, 23055]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_29_59 : Seeded case5_29_59 :=
  start (k:=166) (n:=57747) (last:=59)
    (L:=[1, 3, 5, 9, 15, 27, 29, 45, 59]) (D:=[87, 135, 145, 177, 261, 295, 435, 531, 783, 885, 1305, 1593, 1711, 2655, 3915, 5133, 7965, 8555, 15399, 25665]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_29_61 : Seeded case5_29_61 :=
  start (k:=168) (n:=59704) (last:=61)
    (L:=[1, 3, 5, 9, 15, 27, 29, 45, 61]) (D:=[87, 135, 145, 183, 261, 305, 435, 549, 783, 915, 1305, 1647, 1769, 2745, 3915, 5307, 8235, 8845, 15921, 26535]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_29_67 : Seeded case5_29_67 :=
  start (k:=174) (n:=65577) (last:=67)
    (L:=[1, 3, 5, 9, 15, 27, 29, 45, 67]) (D:=[87, 135, 145, 201, 261, 335, 435, 603, 783, 1005, 1305, 1809, 1943, 3015, 3915, 5829, 9045, 9715, 17487, 29145]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_29_71 : Seeded case5_29_71 :=
  start (k:=224) (n:=69492) (last:=87)
    (L:=[1, 3, 5, 9, 15, 27, 29, 45, 71, 87]) (D:=[135, 145, 213, 261, 355, 435, 639, 783, 1065, 1305, 1917, 2059, 3195, 3915, 6177, 9585, 10295, 18531, 30885]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_29_73 : Seeded case5_29_73 :=
  start (k:=226) (n:=71449) (last:=87)
    (L:=[1, 3, 5, 9, 15, 27, 29, 45, 73, 87]) (D:=[135, 145, 219, 261, 365, 435, 657, 783, 1095, 1305, 1971, 2117, 3285, 3915, 6351, 9855, 10585, 19053, 31755]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_29_79 : Seeded case5_29_79 :=
  start (k:=232) (n:=77322) (last:=87)
    (L:=[1, 3, 5, 9, 15, 27, 29, 45, 79, 87]) (D:=[135, 145, 237, 261, 395, 435, 711, 783, 1185, 1305, 2133, 2291, 3555, 3915, 6873, 10665, 11455, 20619, 34365]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_29_83 : Seeded case5_29_83 :=
  start (k:=236) (n:=81237) (last:=87)
    (L:=[1, 3, 5, 9, 15, 27, 29, 45, 83, 87]) (D:=[135, 145, 249, 261, 415, 435, 747, 783, 1245, 1305, 2241, 2407, 3735, 3915, 7221, 11205, 12035, 21663, 36105]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_29_89 : Seeded case5_29_89 :=
  start (k:=242) (n:=87109) (last:=89)
    (L:=[1, 3, 5, 9, 15, 27, 29, 45, 87, 89]) (D:=[135, 145, 261, 267, 435, 445, 783, 801, 1305, 1335, 2403, 2581, 3915, 4005, 7743, 12015, 12905, 23229, 38715]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_29_97 : Seeded case5_29_97 :=
  start (k:=250) (n:=94939) (last:=97)
    (L:=[1, 3, 5, 9, 15, 27, 29, 45, 87, 97]) (D:=[135, 145, 261, 291, 435, 485, 783, 873, 1305, 1455, 2619, 2813, 3915, 4365, 8439, 13095, 14065, 25317, 42195]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_29_101 : Seeded case5_29_101 :=
  start (k:=254) (n:=98854) (last:=101)
    (L:=[1, 3, 5, 9, 15, 27, 29, 45, 87, 101]) (D:=[135, 145, 261, 303, 435, 505, 783, 909, 1305, 1515, 2727, 2929, 3915, 4545, 8787, 13635, 14645, 26361, 43935]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_29_103 : Seeded case5_29_103 :=
  start (k:=256) (n:=100812) (last:=103)
    (L:=[1, 3, 5, 9, 15, 27, 29, 45, 87, 103]) (D:=[135, 145, 261, 309, 435, 515, 783, 927, 1305, 1545, 2781, 2987, 3915, 4635, 8961, 13905, 14935, 26883, 44805]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_29_107 : Seeded case5_29_107 :=
  start (k:=260) (n:=104727) (last:=107)
    (L:=[1, 3, 5, 9, 15, 27, 29, 45, 87, 107]) (D:=[135, 145, 261, 321, 435, 535, 783, 963, 1305, 1605, 2889, 3103, 3915, 4815, 9309, 14445, 15515, 27927, 46545]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_29_109 : Seeded case5_29_109 :=
  start (k:=262) (n:=106684) (last:=109)
    (L:=[1, 3, 5, 9, 15, 27, 29, 45, 87, 109]) (D:=[135, 145, 261, 327, 435, 545, 783, 981, 1305, 1635, 2943, 3161, 3915, 4905, 9483, 14715, 15805, 28449, 47415]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_29_113 : Seeded case5_29_113 :=
  start (k:=266) (n:=110599) (last:=113)
    (L:=[1, 3, 5, 9, 15, 27, 29, 45, 87, 113]) (D:=[135, 145, 261, 339, 435, 565, 783, 1017, 1305, 1695, 3051, 3277, 3915, 5085, 9831, 15255, 16385, 29493, 49155]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_29_127 : Seeded case5_29_127 :=
  start (k:=280) (n:=124302) (last:=127)
    (L:=[1, 3, 5, 9, 15, 27, 29, 45, 87, 127]) (D:=[135, 145, 261, 381, 435, 635, 783, 1143, 1305, 1905, 3429, 3683, 3915, 5715, 11049, 17145, 18415, 33147, 55245]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_29_131 : Seeded case5_29_131 :=
  start (k:=284) (n:=128217) (last:=131)
    (L:=[1, 3, 5, 9, 15, 27, 29, 45, 87, 131]) (D:=[135, 145, 261, 393, 435, 655, 783, 1179, 1305, 1965, 3537, 3799, 3915, 5895, 11397, 17685, 18995, 34191, 56985]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_29_137 : Seeded case5_29_137 :=
  start (k:=288) (n:=134089) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 29, 45, 87, 135]) (D:=[137, 145, 261, 411, 435, 685, 783, 1233, 1305, 2055, 3699, 3915, 3973, 6165, 11919, 18495, 19865, 35757, 59595]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_29_139 : Seeded case5_29_139 :=
  start (k:=288) (n:=136047) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 29, 45, 87, 135]) (D:=[139, 145, 261, 417, 435, 695, 783, 1251, 1305, 2085, 3753, 3915, 4031, 6255, 12093, 18765, 20155, 36279, 60465]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_37_41 : Seeded case5_37_41 :=
  start (k:=148) (n:=51199) (last:=45)
    (L:=[1, 3, 5, 9, 15, 27, 37, 41, 45]) (D:=[111, 123, 135, 185, 205, 333, 369, 555, 615, 999, 1107, 1517, 1665, 1845, 4551, 4995, 5535, 7585, 13653, 22755]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_37_43 : Seeded case5_37_43 :=
  start (k:=105) (n:=53697) (last:=43)
    (L:=[1, 3, 5, 9, 15, 27, 37, 43]) (D:=[45, 111, 129, 135, 185, 215, 333, 387, 555, 645, 999, 1161, 1591, 1665, 1935, 4773, 4995, 5805, 7955, 14319, 23865]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_37_47 : Seeded case5_37_47 :=
  start (k:=154) (n:=58692) (last:=47)
    (L:=[1, 3, 5, 9, 15, 27, 37, 45, 47]) (D:=[111, 135, 141, 185, 235, 333, 423, 555, 705, 999, 1269, 1665, 1739, 2115, 4995, 5217, 6345, 8695, 15651, 26085]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_37_53 : Seeded case5_37_53 :=
  start (k:=160) (n:=66184) (last:=53)
    (L:=[1, 3, 5, 9, 15, 27, 37, 45, 53]) (D:=[111, 135, 159, 185, 265, 333, 477, 555, 795, 999, 1431, 1665, 1961, 2385, 4995, 5883, 7155, 9805, 17649, 29415]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_37_59 : Seeded case5_37_59 :=
  start (k:=166) (n:=73677) (last:=59)
    (L:=[1, 3, 5, 9, 15, 27, 37, 45, 59]) (D:=[111, 135, 177, 185, 295, 333, 531, 555, 885, 999, 1593, 1665, 2183, 2655, 4995, 6549, 7965, 10915, 19647, 32745]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_37_61 : Seeded case5_37_61 :=
  start (k:=168) (n:=76174) (last:=61)
    (L:=[1, 3, 5, 9, 15, 27, 37, 45, 61]) (D:=[111, 135, 183, 185, 305, 333, 549, 555, 915, 999, 1647, 1665, 2257, 2745, 4995, 6771, 8235, 11285, 20313, 33855]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_37_67 : Seeded case5_37_67 :=
  start (k:=174) (n:=83667) (last:=67)
    (L:=[1, 3, 5, 9, 15, 27, 37, 45, 67]) (D:=[111, 135, 185, 201, 333, 335, 555, 603, 999, 1005, 1665, 1809, 2479, 3015, 4995, 7437, 9045, 12395, 22311, 37185]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_37_71 : Seeded case5_37_71 :=
  start (k:=178) (n:=88662) (last:=71)
    (L:=[1, 3, 5, 9, 15, 27, 37, 45, 71]) (D:=[111, 135, 185, 213, 333, 355, 555, 639, 999, 1065, 1665, 1917, 2627, 3195, 4995, 7881, 9585, 13135, 23643, 39405]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_37_73 : Seeded case5_37_73 :=
  start (k:=254) (n:=91159) (last:=111)
    (L:=[1, 3, 5, 9, 15, 27, 37, 45, 73, 111]) (D:=[135, 185, 219, 333, 365, 555, 657, 999, 1095, 1665, 1971, 2701, 3285, 4995, 8103, 9855, 13505, 24309, 40515]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_37_79 : Seeded case5_37_79 :=
  start (k:=260) (n:=98652) (last:=111)
    (L:=[1, 3, 5, 9, 15, 27, 37, 45, 79, 111]) (D:=[135, 185, 237, 333, 395, 555, 711, 999, 1185, 1665, 2133, 2923, 3555, 4995, 8769, 10665, 14615, 26307, 43845]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_37_83 : Seeded case5_37_83 :=
  start (k:=264) (n:=103647) (last:=111)
    (L:=[1, 3, 5, 9, 15, 27, 37, 45, 83, 111]) (D:=[135, 185, 249, 333, 415, 555, 747, 999, 1245, 1665, 2241, 3071, 3735, 4995, 9213, 11205, 15355, 27639, 46065]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_37_89 : Seeded case5_37_89 :=
  start (k:=270) (n:=111139) (last:=111)
    (L:=[1, 3, 5, 9, 15, 27, 37, 45, 89, 111]) (D:=[135, 185, 267, 333, 445, 555, 801, 999, 1335, 1665, 2403, 3293, 4005, 4995, 9879, 12015, 16465, 29637, 49395]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_37_97 : Seeded case5_37_97 :=
  start (k:=376) (n:=121129) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 37, 45, 97, 111, 135]) (D:=[185, 291, 333, 485, 555, 873, 999, 1455, 1665, 2619, 3589, 4365, 4995, 10767, 13095, 17945, 32301, 53835]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_37_101 : Seeded case5_37_101 :=
  start (k:=245) (n:=126124) (last:=111)
    (L:=[1, 3, 5, 9, 15, 27, 37, 45, 101, 111]) (D:=[135, 185, 303, 333, 505, 555, 909, 999, 1515, 1665, 2727, 3737, 4545, 4995, 11211, 13635, 18685, 33633, 56055]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_37_103 : Seeded case5_37_103 :=
  start (k:=284) (n:=128622) (last:=111)
    (L:=[1, 3, 5, 9, 15, 27, 37, 45, 103, 111]) (D:=[135, 185, 309, 333, 515, 555, 927, 999, 1545, 1665, 2781, 3811, 4635, 4995, 11433, 13905, 19055, 34299, 57165]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_37_107 : Seeded case5_37_107 :=
  start (k:=288) (n:=133617) (last:=111)
    (L:=[1, 3, 5, 9, 15, 27, 37, 45, 107, 111]) (D:=[135, 185, 321, 333, 535, 555, 963, 999, 1605, 1665, 2889, 3959, 4815, 4995, 11877, 14445, 19795, 35631, 59385]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_37_109 : Seeded case5_37_109 :=
  start (k:=253) (n:=136114) (last:=111)
    (L:=[1, 3, 5, 9, 15, 27, 37, 45, 109, 111]) (D:=[135, 185, 327, 333, 545, 555, 981, 999, 1635, 1665, 2943, 4033, 4905, 4995, 12099, 14715, 20165, 36297, 60495]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_37_113 : Seeded case5_37_113 :=
  start (k:=257) (n:=141109) (last:=113)
    (L:=[1, 3, 5, 9, 15, 27, 37, 45, 111, 113]) (D:=[135, 185, 333, 339, 555, 565, 999, 1017, 1665, 1695, 3051, 4181, 4995, 5085, 12543, 15255, 20905, 37629, 62715]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_37_127 : Seeded case5_37_127 :=
  start (k:=271) (n:=158592) (last:=127)
    (L:=[1, 3, 5, 9, 15, 27, 37, 45, 111, 127]) (D:=[135, 185, 333, 381, 555, 635, 999, 1143, 1665, 1905, 3429, 4699, 4995, 5715, 14097, 17145, 23495, 42291, 70485]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_37_131 : Seeded case5_37_131 :=
  start (k:=275) (n:=163587) (last:=131)
    (L:=[1, 3, 5, 9, 15, 27, 37, 45, 111, 131]) (D:=[135, 185, 333, 393, 555, 655, 999, 1179, 1665, 1965, 3537, 4847, 4995, 5895, 14541, 17685, 24235, 43623, 72705]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_41_43 : Seeded case5_41_43 :=
  start (k:=273) (n:=59502) (last:=123)
    (L:=[1, 3, 5, 9, 15, 27, 41, 43, 45, 123]) (D:=[129, 135, 205, 215, 369, 387, 615, 645, 1107, 1161, 1763, 1845, 1935, 5289, 5535, 5805, 8815, 15867, 26445]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_41_47 : Seeded case5_41_47 :=
  start (k:=277) (n:=65037) (last:=123)
    (L:=[1, 3, 5, 9, 15, 27, 41, 45, 47, 123]) (D:=[135, 141, 205, 235, 369, 423, 615, 705, 1107, 1269, 1845, 1927, 2115, 5535, 5781, 6345, 9635, 17343, 28905]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_41_53 : Seeded case5_41_53 :=
  start (k:=454) (n:=73339) (last:=159)
    (L:=[1, 3, 5, 9, 15, 27, 41, 45, 53, 123, 135, 159]) (D:=[205, 265, 369, 477, 615, 795, 1107, 1431, 1845, 2173, 2385, 5535, 6519, 7155, 10865, 19557, 32595]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_41_59 : Seeded case5_41_59 :=
  start (k:=166) (n:=81642) (last:=59)
    (L:=[1, 3, 5, 9, 15, 27, 41, 45, 59]) (D:=[123, 135, 177, 205, 295, 369, 531, 615, 885, 1107, 1593, 1845, 2419, 2655, 5535, 7257, 7965, 12095, 21771, 36285]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_41_61 : Seeded case5_41_61 :=
  start (k:=168) (n:=84409) (last:=61)
    (L:=[1, 3, 5, 9, 15, 27, 41, 45, 61]) (D:=[123, 135, 183, 205, 305, 369, 549, 615, 915, 1107, 1647, 1845, 2501, 2745, 5535, 7503, 8235, 12505, 22509, 37515]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_41_67 : Seeded case5_41_67 :=
  start (k:=174) (n:=92712) (last:=67)
    (L:=[1, 3, 5, 9, 15, 27, 41, 45, 67]) (D:=[123, 135, 201, 205, 335, 369, 603, 615, 1005, 1107, 1809, 1845, 2747, 3015, 5535, 8241, 9045, 13735, 24723, 41205]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_41_71 : Seeded case5_41_71 :=
  start (k:=272) (n:=98247) (last:=123)
    (L:=[1, 3, 5, 9, 15, 27, 41, 45, 71, 123]) (D:=[135, 205, 213, 355, 369, 615, 639, 1065, 1107, 1845, 1917, 2911, 3195, 5535, 8733, 9585, 14555, 26199, 43665]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_41_73 : Seeded case5_41_73 :=
  start (k:=274) (n:=101014) (last:=123)
    (L:=[1, 3, 5, 9, 15, 27, 41, 45, 73, 123]) (D:=[135, 205, 219, 365, 369, 615, 657, 1095, 1107, 1845, 1971, 2993, 3285, 5535, 8979, 9855, 14965, 26937, 44895]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_41_79 : Seeded case5_41_79 :=
  start (k:=280) (n:=109317) (last:=123)
    (L:=[1, 3, 5, 9, 15, 27, 41, 45, 79, 123]) (D:=[135, 205, 237, 369, 395, 615, 711, 1107, 1185, 1845, 2133, 3239, 3555, 5535, 9717, 10665, 16195, 29151, 48585]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_41_83 : Seeded case5_41_83 :=
  start (k:=272) (n:=114852) (last:=123)
    (L:=[1, 3, 5, 9, 15, 27, 41, 45, 83, 123]) (D:=[135, 205, 249, 369, 415, 615, 747, 1107, 1245, 1845, 2241, 3403, 3735, 5535, 10209, 11205, 17015, 30627, 51045]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_41_89 : Seeded case5_41_89 :=
  start (k:=278) (n:=123154) (last:=123)
    (L:=[1, 3, 5, 9, 15, 27, 41, 45, 89, 123]) (D:=[135, 205, 267, 369, 445, 615, 801, 1107, 1335, 1845, 2403, 3649, 4005, 5535, 10947, 12015, 18245, 32841, 54735]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_41_97 : Seeded case5_41_97 :=
  start (k:=257) (n:=134224) (last:=123)
    (L:=[1, 3, 5, 9, 15, 27, 41, 45, 97, 123]) (D:=[135, 205, 291, 369, 485, 615, 873, 1107, 1455, 1845, 2619, 3977, 4365, 5535, 11931, 13095, 19885, 35793, 59655]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_41_101 : Seeded case5_41_101 :=
  start (k:=257) (n:=139759) (last:=123)
    (L:=[1, 3, 5, 9, 15, 27, 41, 45, 101, 123]) (D:=[135, 205, 303, 369, 505, 615, 909, 1107, 1515, 1845, 2727, 4141, 4545, 5535, 12423, 13635, 20705, 37269, 62115]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_41_103 : Seeded case5_41_103 :=
  start (k:=292) (n:=142527) (last:=123)
    (L:=[1, 3, 5, 9, 15, 27, 41, 45, 103, 123]) (D:=[135, 205, 309, 369, 515, 615, 927, 1107, 1545, 1845, 2781, 4223, 4635, 5535, 12669, 13905, 21115, 38007, 63345]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_41_107 : Seeded case5_41_107 :=
  start (k:=296) (n:=148062) (last:=123)
    (L:=[1, 3, 5, 9, 15, 27, 41, 45, 107, 123]) (D:=[135, 205, 321, 369, 535, 615, 963, 1107, 1605, 1845, 2889, 4387, 4815, 5535, 13161, 14445, 21935, 39483, 65805]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_41_109 : Seeded case5_41_109 :=
  start (k:=257) (n:=150829) (last:=123)
    (L:=[1, 3, 5, 9, 15, 27, 41, 45, 109, 123]) (D:=[135, 205, 327, 369, 545, 615, 981, 1107, 1635, 1845, 2943, 4469, 4905, 5535, 13407, 14715, 22345, 40221, 67035]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_41_113 : Seeded case5_41_113 :=
  start (k:=261) (n:=156364) (last:=123)
    (L:=[1, 3, 5, 9, 15, 27, 41, 45, 113, 123]) (D:=[135, 205, 339, 369, 565, 615, 1017, 1107, 1695, 1845, 3051, 4633, 5085, 5535, 13899, 15255, 23165, 41697, 69495]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_41_127 : Seeded case5_41_127 :=
  start (k:=820) (n:=175737) (last:=369)
    (L:=[1, 3, 5, 9, 15, 27, 41, 45, 123, 127, 135, 205, 369]) (D:=[381, 615, 635, 1107, 1143, 1845, 1905, 3429, 5207, 5535, 5715, 15621, 17145, 26035, 46863, 78105]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_43_47 : Seeded case5_43_47 :=
  start (k:=285) (n:=68209) (last:=129)
    (L:=[1, 3, 5, 9, 15, 27, 43, 45, 47, 129]) (D:=[135, 141, 215, 235, 387, 423, 645, 705, 1161, 1269, 1935, 2021, 2115, 5805, 6063, 6345, 10105, 18189, 30315]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_43_53 : Seeded case5_43_53 :=
  start (k:=426) (n:=76917) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 43, 45, 53, 129, 135]) (D:=[159, 215, 265, 387, 477, 645, 795, 1161, 1431, 1935, 2279, 2385, 5805, 6837, 7155, 11395, 20511, 34185]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_43_59 : Seeded case5_43_59 :=
  start (k:=109) (n:=85624) (last:=45)
    (L:=[1, 3, 5, 9, 15, 27, 43, 45]) (D:=[59, 129, 135, 177, 215, 295, 387, 531, 645, 885, 1161, 1593, 1935, 2537, 2655, 5805, 7611, 7965, 12685, 22833, 38055]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_43_61 : Seeded case5_43_61 :=
  start (k:=109) (n:=88527) (last:=45)
    (L:=[1, 3, 5, 9, 15, 27, 43, 45]) (D:=[61, 129, 135, 183, 215, 305, 387, 549, 645, 915, 1161, 1647, 1935, 2623, 2745, 5805, 7869, 8235, 13115, 23607, 39345]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_43_67 : Seeded case5_43_67 :=
  start (k:=109) (n:=97234) (last:=45)
    (L:=[1, 3, 5, 9, 15, 27, 43, 45]) (D:=[67, 129, 135, 201, 215, 335, 387, 603, 645, 1005, 1161, 1809, 1935, 2881, 3015, 5805, 8643, 9045, 14405, 25929, 43215]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_43_71 : Seeded case5_43_71 :=
  start (k:=109) (n:=103039) (last:=45)
    (L:=[1, 3, 5, 9, 15, 27, 43, 45]) (D:=[71, 129, 135, 213, 215, 355, 387, 639, 645, 1065, 1161, 1917, 1935, 3053, 3195, 5805, 9159, 9585, 15265, 27477, 45795]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_43_73 : Seeded case5_43_73 :=
  start (k:=182) (n:=105942) (last:=73)
    (L:=[1, 3, 5, 9, 15, 27, 43, 45, 73]) (D:=[129, 135, 215, 219, 365, 387, 645, 657, 1095, 1161, 1935, 1971, 3139, 3285, 5805, 9417, 9855, 15695, 28251, 47085]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_43_79 : Seeded case5_43_79 :=
  start (k:=188) (n:=114649) (last:=79)
    (L:=[1, 3, 5, 9, 15, 27, 43, 45, 79]) (D:=[129, 135, 215, 237, 387, 395, 645, 711, 1161, 1185, 1935, 2133, 3397, 3555, 5805, 10191, 10665, 16985, 30573, 50955]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_43_83 : Seeded case5_43_83 :=
  start (k:=192) (n:=120454) (last:=83)
    (L:=[1, 3, 5, 9, 15, 27, 43, 45, 83]) (D:=[129, 135, 215, 249, 387, 415, 645, 747, 1161, 1245, 1935, 2241, 3569, 3735, 5805, 10707, 11205, 17845, 32121, 53535]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_43_89 : Seeded case5_43_89 :=
  start (k:=198) (n:=129162) (last:=89)
    (L:=[1, 3, 5, 9, 15, 27, 43, 45, 89]) (D:=[129, 135, 215, 267, 387, 445, 645, 801, 1161, 1335, 1935, 2403, 3827, 4005, 5805, 11481, 12015, 19135, 34443, 57405]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_43_97 : Seeded case5_43_97 :=
  start (k:=206) (n:=140772) (last:=97)
    (L:=[1, 3, 5, 9, 15, 27, 43, 45, 97]) (D:=[129, 135, 215, 291, 387, 485, 645, 873, 1161, 1455, 1935, 2619, 4171, 4365, 5805, 12513, 13095, 20855, 37539, 62565]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_43_101 : Seeded case5_43_101 :=
  start (k:=210) (n:=146577) (last:=101)
    (L:=[1, 3, 5, 9, 15, 27, 43, 45, 101]) (D:=[129, 135, 215, 303, 387, 505, 645, 909, 1161, 1515, 1935, 2727, 4343, 4545, 5805, 13029, 13635, 21715, 39087, 65145]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_43_103 : Seeded case5_43_103 :=
  start (k:=265) (n:=149479) (last:=129)
    (L:=[1, 3, 5, 9, 15, 27, 43, 45, 103, 129]) (D:=[135, 215, 309, 387, 515, 645, 927, 1161, 1545, 1935, 2781, 4429, 4635, 5805, 13287, 13905, 22145, 39861, 66435]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_43_107 : Seeded case5_43_107 :=
  start (k:=269) (n:=155284) (last:=129)
    (L:=[1, 3, 5, 9, 15, 27, 43, 45, 107, 129]) (D:=[135, 215, 321, 387, 535, 645, 963, 1161, 1605, 1935, 2889, 4601, 4815, 5805, 13803, 14445, 23005, 41409, 69015]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_43_109 : Seeded case5_43_109 :=
  start (k:=218) (n:=158187) (last:=109)
    (L:=[1, 3, 5, 9, 15, 27, 43, 45, 109]) (D:=[129, 135, 215, 327, 387, 545, 645, 981, 1161, 1635, 1935, 2943, 4687, 4905, 5805, 14061, 14715, 23435, 42183, 70305]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_43_113 : Seeded case5_43_113 :=
  start (k:=414) (n:=163992) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 43, 45, 113, 129, 135]) (D:=[215, 339, 387, 565, 645, 1017, 1161, 1695, 1935, 3051, 4859, 5085, 5805, 14577, 15255, 24295, 43731, 72885]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_47_53 : Seeded case5_47_53 :=
  start (k:=301) (n:=84072) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 45, 47, 53, 135]) (D:=[141, 159, 235, 265, 423, 477, 705, 795, 1269, 1431, 2115, 2385, 2491, 6345, 7155, 7473, 12455, 22419, 37365]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_47_59 : Seeded case5_47_59 :=
  start (k:=448) (n:=93589) (last:=141)
    (L:=[1, 3, 5, 9, 15, 27, 45, 47, 59, 135, 141]) (D:=[177, 235, 295, 423, 531, 705, 885, 1269, 1593, 2115, 2655, 2773, 6345, 7965, 8319, 13865, 24957, 41595]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_47_61 : Seeded case5_47_61 :=
  start (k:=113) (n:=96762) (last:=47)
    (L:=[1, 3, 5, 9, 15, 27, 45, 47]) (D:=[61, 135, 141, 183, 235, 305, 423, 549, 705, 915, 1269, 1647, 2115, 2745, 2867, 6345, 8235, 8601, 14335, 25803, 43005]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_47_67 : Seeded case5_47_67 :=
  start (k:=113) (n:=106279) (last:=47)
    (L:=[1, 3, 5, 9, 15, 27, 45, 47]) (D:=[67, 135, 141, 201, 235, 335, 423, 603, 705, 1005, 1269, 1809, 2115, 3015, 3149, 6345, 9045, 9447, 15745, 28341, 47235]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_47_71 : Seeded case5_47_71 :=
  start (k:=113) (n:=112624) (last:=47)
    (L:=[1, 3, 5, 9, 15, 27, 45, 47]) (D:=[71, 135, 141, 213, 235, 355, 423, 639, 705, 1065, 1269, 1917, 2115, 3195, 3337, 6345, 9585, 10011, 16685, 30033, 50055]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_47_73 : Seeded case5_47_73 :=
  start (k:=113) (n:=115797) (last:=47)
    (L:=[1, 3, 5, 9, 15, 27, 45, 47]) (D:=[73, 135, 141, 219, 235, 365, 423, 657, 705, 1095, 1269, 1971, 2115, 3285, 3431, 6345, 9855, 10293, 17155, 30879, 51465]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_47_79 : Seeded case5_47_79 :=
  start (k:=192) (n:=125314) (last:=79)
    (L:=[1, 3, 5, 9, 15, 27, 45, 47, 79]) (D:=[135, 141, 235, 237, 395, 423, 705, 711, 1185, 1269, 2115, 2133, 3555, 3713, 6345, 10665, 11139, 18565, 33417, 55695]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_47_83 : Seeded case5_47_83 :=
  start (k:=196) (n:=131659) (last:=83)
    (L:=[1, 3, 5, 9, 15, 27, 45, 47, 83]) (D:=[135, 141, 235, 249, 415, 423, 705, 747, 1245, 1269, 2115, 2241, 3735, 3901, 6345, 11205, 11703, 19505, 35109, 58515]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_47_89 : Seeded case5_47_89 :=
  start (k:=202) (n:=141177) (last:=89)
    (L:=[1, 3, 5, 9, 15, 27, 45, 47, 89]) (D:=[135, 141, 235, 267, 423, 445, 705, 801, 1269, 1335, 2115, 2403, 4005, 4183, 6345, 12015, 12549, 20915, 37647, 62745]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_47_97 : Seeded case5_47_97 :=
  start (k:=210) (n:=153867) (last:=97)
    (L:=[1, 3, 5, 9, 15, 27, 45, 47, 97]) (D:=[135, 141, 235, 291, 423, 485, 705, 873, 1269, 1455, 2115, 2619, 4365, 4559, 6345, 13095, 13677, 22795, 41031, 68385]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_47_101 : Seeded case5_47_101 :=
  start (k:=214) (n:=160212) (last:=101)
    (L:=[1, 3, 5, 9, 15, 27, 45, 47, 101]) (D:=[135, 141, 235, 303, 423, 505, 705, 909, 1269, 1515, 2115, 2727, 4545, 4747, 6345, 13635, 14241, 23735, 42723, 71205]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_47_103 : Seeded case5_47_103 :=
  start (k:=275) (n:=163384) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 45, 47, 103, 135]) (D:=[141, 235, 309, 423, 515, 705, 927, 1269, 1545, 2115, 2781, 4635, 4841, 6345, 13905, 14523, 24205, 43569, 72615]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_47_107 : Seeded case5_47_107 :=
  start (k:=275) (n:=169729) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 45, 47, 107, 135]) (D:=[141, 235, 321, 423, 535, 705, 963, 1269, 1605, 2115, 2889, 4815, 5029, 6345, 14445, 15087, 25145, 45261, 75435]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_47_109 : Seeded case5_47_109 :=
  start (k:=222) (n:=172902) (last:=109)
    (L:=[1, 3, 5, 9, 15, 27, 45, 47, 109]) (D:=[135, 141, 235, 327, 423, 545, 705, 981, 1269, 1635, 2115, 2943, 4905, 5123, 6345, 14715, 15369, 25615, 46107, 76845]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_47_113 : Seeded case5_47_113 :=
  start (k:=226) (n:=179247) (last:=113)
    (L:=[1, 3, 5, 9, 15, 27, 45, 47, 113]) (D:=[135, 141, 235, 339, 423, 565, 705, 1017, 1269, 1695, 2115, 3051, 5085, 5311, 6345, 15255, 15933, 26555, 47799, 79665]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_53_59 : Seeded case5_53_59 :=
  start (k:=178) (n:=105537) (last:=59)
    (L:=[1, 3, 5, 9, 15, 27, 45, 53, 59]) (D:=[135, 159, 177, 265, 295, 477, 531, 795, 885, 1431, 1593, 2385, 2655, 3127, 7155, 7965, 9381, 15635, 28143, 46905]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_53_61 : Seeded case5_53_61 :=
  start (k:=180) (n:=109114) (last:=61)
    (L:=[1, 3, 5, 9, 15, 27, 45, 53, 61]) (D:=[135, 159, 183, 265, 305, 477, 549, 795, 915, 1431, 1647, 2385, 2745, 3233, 7155, 8235, 9699, 16165, 29097, 48495]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_53_67 : Seeded case5_53_67 :=
  start (k:=186) (n:=119847) (last:=67)
    (L:=[1, 3, 5, 9, 15, 27, 45, 53, 67]) (D:=[135, 159, 201, 265, 335, 477, 603, 795, 1005, 1431, 1809, 2385, 3015, 3551, 7155, 9045, 10653, 17755, 31959, 53265]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_53_71 : Seeded case5_53_71 :=
  start (k:=190) (n:=127002) (last:=71)
    (L:=[1, 3, 5, 9, 15, 27, 45, 53, 71]) (D:=[135, 159, 213, 265, 355, 477, 639, 795, 1065, 1431, 1917, 2385, 3195, 3763, 7155, 9585, 11289, 18815, 33867, 56445]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_53_73 : Seeded case5_53_73 :=
  start (k:=192) (n:=130579) (last:=73)
    (L:=[1, 3, 5, 9, 15, 27, 45, 53, 73]) (D:=[135, 159, 219, 265, 365, 477, 657, 795, 1095, 1431, 1971, 2385, 3285, 3869, 7155, 9855, 11607, 19345, 34821, 58035]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_53_79 : Seeded case5_53_79 :=
  start (k:=198) (n:=141312) (last:=79)
    (L:=[1, 3, 5, 9, 15, 27, 45, 53, 79]) (D:=[135, 159, 237, 265, 395, 477, 711, 795, 1185, 1431, 2133, 2385, 3555, 4187, 7155, 10665, 12561, 20935, 37683, 62805]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_53_83 : Seeded case5_53_83 :=
  start (k:=296) (n:=148467) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 45, 53, 83, 135]) (D:=[159, 249, 265, 415, 477, 747, 795, 1245, 1431, 2241, 2385, 3735, 4399, 7155, 11205, 13197, 21995, 39591, 65985]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_53_89 : Seeded case5_53_89 :=
  start (k:=302) (n:=159199) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 45, 53, 89, 135]) (D:=[159, 265, 267, 445, 477, 795, 801, 1335, 1431, 2385, 2403, 4005, 4717, 7155, 12015, 14151, 23585, 42453, 70755]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_53_97 : Seeded case5_53_97 :=
  start (k:=310) (n:=173509) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 45, 53, 97, 135]) (D:=[159, 265, 291, 477, 485, 795, 873, 1431, 1455, 2385, 2619, 4365, 5141, 7155, 13095, 15423, 25705, 46269, 77115]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_53_101 : Seeded case5_53_101 :=
  start (k:=314) (n:=180664) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 45, 53, 101, 135]) (D:=[159, 265, 303, 477, 505, 795, 909, 1431, 1515, 2385, 2727, 4545, 5353, 7155, 13635, 16059, 26765, 48177, 80295]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_53_103 : Seeded case5_53_103 :=
  start (k:=316) (n:=184242) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 45, 53, 103, 135]) (D:=[159, 265, 309, 477, 515, 795, 927, 1431, 1545, 2385, 2781, 4635, 5459, 7155, 13905, 16377, 27295, 49131, 81885]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_53_107 : Seeded case5_53_107 :=
  start (k:=320) (n:=191397) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 45, 53, 107, 135]) (D:=[159, 265, 321, 477, 535, 795, 963, 1431, 1605, 2385, 2889, 4815, 5671, 7155, 14445, 17013, 28355, 51039, 85065]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_53_109 : Seeded case5_53_109 :=
  start (k:=281) (n:=194974) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 45, 53, 109, 135]) (D:=[159, 265, 327, 477, 545, 795, 981, 1431, 1635, 2385, 2943, 4905, 5777, 7155, 14715, 17331, 28885, 51993, 86655]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_53_113 : Seeded case5_53_113 :=
  start (k:=440) (n:=202129) (last:=159)
    (L:=[1, 3, 5, 9, 15, 27, 45, 53, 113, 135, 159]) (D:=[265, 339, 477, 565, 795, 1017, 1431, 1695, 2385, 3051, 5085, 5989, 7155, 15255, 17967, 29945, 53901, 89835]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_59_61 : Seeded case5_59_61 :=
  start (k:=125) (n:=121467) (last:=59)
    (L:=[1, 3, 5, 9, 15, 27, 45, 59]) (D:=[61, 135, 177, 183, 295, 305, 531, 549, 885, 915, 1593, 1647, 2655, 2745, 3599, 7965, 8235, 10797, 17995, 32391, 53985]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_59_67 : Seeded case5_59_67 :=
  start (k:=125) (n:=133414) (last:=59)
    (L:=[1, 3, 5, 9, 15, 27, 45, 59]) (D:=[67, 135, 177, 201, 295, 335, 531, 603, 885, 1005, 1593, 1809, 2655, 3015, 3953, 7965, 9045, 11859, 19765, 35577, 59295]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_59_71 : Seeded case5_59_71 :=
  start (k:=125) (n:=141379) (last:=59)
    (L:=[1, 3, 5, 9, 15, 27, 45, 59]) (D:=[71, 135, 177, 213, 295, 355, 531, 639, 885, 1065, 1593, 1917, 2655, 3195, 4189, 7965, 9585, 12567, 20945, 37701, 62835]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_59_73 : Seeded case5_59_73 :=
  start (k:=125) (n:=145362) (last:=59)
    (L:=[1, 3, 5, 9, 15, 27, 45, 59]) (D:=[73, 135, 177, 219, 295, 365, 531, 657, 885, 1095, 1593, 1971, 2655, 3285, 4307, 7965, 9855, 12921, 21535, 38763, 64605]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_59_79 : Seeded case5_59_79 :=
  start (k:=125) (n:=157309) (last:=59)
    (L:=[1, 3, 5, 9, 15, 27, 45, 59]) (D:=[79, 135, 177, 237, 295, 395, 531, 711, 885, 1185, 1593, 2133, 2655, 3555, 4661, 7965, 10665, 13983, 23305, 41949, 69915]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_59_83 : Seeded case5_59_83 :=
  start (k:=125) (n:=165274) (last:=59)
    (L:=[1, 3, 5, 9, 15, 27, 45, 59]) (D:=[83, 135, 177, 249, 295, 415, 531, 747, 885, 1245, 1593, 2241, 2655, 3735, 4897, 7965, 11205, 14691, 24485, 44073, 73455]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_59_89 : Seeded case5_59_89 :=
  start (k:=214) (n:=177222) (last:=89)
    (L:=[1, 3, 5, 9, 15, 27, 45, 59, 89]) (D:=[135, 177, 267, 295, 445, 531, 801, 885, 1335, 1593, 2403, 2655, 4005, 5251, 7965, 12015, 15753, 26255, 47259, 78765]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_59_97 : Seeded case5_59_97 :=
  start (k:=222) (n:=193152) (last:=97)
    (L:=[1, 3, 5, 9, 15, 27, 45, 59, 97]) (D:=[135, 177, 291, 295, 485, 531, 873, 885, 1455, 1593, 2619, 2655, 4365, 5723, 7965, 13095, 17169, 28615, 51507, 85845]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_59_101 : Seeded case5_59_101 :=
  start (k:=226) (n:=201117) (last:=101)
    (L:=[1, 3, 5, 9, 15, 27, 45, 59, 101]) (D:=[135, 177, 295, 303, 505, 531, 885, 909, 1515, 1593, 2655, 2727, 4545, 5959, 7965, 13635, 17877, 29795, 53631, 89385]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_59_103 : Seeded case5_59_103 :=
  start (k:=228) (n:=205099) (last:=103)
    (L:=[1, 3, 5, 9, 15, 27, 45, 59, 103]) (D:=[135, 177, 295, 309, 515, 531, 885, 927, 1545, 1593, 2655, 2781, 4635, 6077, 7965, 13905, 18231, 30385, 54693, 91155]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_59_107 : Seeded case5_59_107 :=
  start (k:=232) (n:=213064) (last:=107)
    (L:=[1, 3, 5, 9, 15, 27, 45, 59, 107]) (D:=[135, 177, 295, 321, 531, 535, 885, 963, 1593, 1605, 2655, 2889, 4815, 6313, 7965, 14445, 18939, 31565, 56817, 94695]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_59_109 : Seeded case5_59_109 :=
  start (k:=234) (n:=217047) (last:=109)
    (L:=[1, 3, 5, 9, 15, 27, 45, 59, 109]) (D:=[135, 177, 295, 327, 531, 545, 885, 981, 1593, 1635, 2655, 2943, 4905, 6431, 7965, 14715, 19293, 32155, 57879, 96465]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_61_67 : Seeded case5_61_67 :=
  start (k:=194) (n:=137937) (last:=67)
    (L:=[1, 3, 5, 9, 15, 27, 45, 61, 67]) (D:=[135, 183, 201, 305, 335, 549, 603, 915, 1005, 1647, 1809, 2745, 3015, 4087, 8235, 9045, 12261, 20435, 36783, 61305]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_61_71 : Seeded case5_61_71 :=
  start (k:=198) (n:=146172) (last:=71)
    (L:=[1, 3, 5, 9, 15, 27, 45, 61, 71]) (D:=[135, 183, 213, 305, 355, 549, 639, 915, 1065, 1647, 1917, 2745, 3195, 4331, 8235, 9585, 12993, 21655, 38979, 64965]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_61_73 : Seeded case5_61_73 :=
  start (k:=200) (n:=150289) (last:=73)
    (L:=[1, 3, 5, 9, 15, 27, 45, 61, 73]) (D:=[135, 183, 219, 305, 365, 549, 657, 915, 1095, 1647, 1971, 2745, 3285, 4453, 8235, 9855, 13359, 22265, 40077, 66795]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_61_79 : Seeded case5_61_79 :=
  start (k:=206) (n:=162642) (last:=79)
    (L:=[1, 3, 5, 9, 15, 27, 45, 61, 79]) (D:=[135, 183, 237, 305, 395, 549, 711, 915, 1185, 1647, 2133, 2745, 3555, 4819, 8235, 10665, 14457, 24095, 43371, 72285]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_61_83 : Seeded case5_61_83 :=
  start (k:=210) (n:=170877) (last:=83)
    (L:=[1, 3, 5, 9, 15, 27, 45, 61, 83]) (D:=[135, 183, 249, 305, 415, 549, 747, 915, 1245, 1647, 2241, 2745, 3735, 5063, 8235, 11205, 15189, 25315, 45567, 75945]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_61_89 : Seeded case5_61_89 :=
  start (k:=306) (n:=183229) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 45, 61, 89, 135]) (D:=[183, 267, 305, 445, 549, 801, 915, 1335, 1647, 2403, 2745, 4005, 5429, 8235, 12015, 16287, 27145, 48861, 81435]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_61_97 : Seeded case5_61_97 :=
  start (k:=314) (n:=199699) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 45, 61, 97, 135]) (D:=[183, 291, 305, 485, 549, 873, 915, 1455, 1647, 2619, 2745, 4365, 5917, 8235, 13095, 17751, 29585, 53253, 88755]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_61_101 : Seeded case5_61_101 :=
  start (k:=318) (n:=207934) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 45, 61, 101, 135]) (D:=[183, 303, 305, 505, 549, 909, 915, 1515, 1647, 2727, 2745, 4545, 6161, 8235, 13635, 18483, 30805, 55449, 92415]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_61_103 : Seeded case5_61_103 :=
  start (k:=320) (n:=212052) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 45, 61, 103, 135]) (D:=[183, 305, 309, 515, 549, 915, 927, 1545, 1647, 2745, 2781, 4635, 6283, 8235, 13905, 18849, 31415, 56547, 94245]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_61_107 : Seeded case5_61_107 :=
  start (k:=324) (n:=220287) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 45, 61, 107, 135]) (D:=[183, 305, 321, 535, 549, 915, 963, 1605, 1647, 2745, 2889, 4815, 6527, 8235, 14445, 19581, 32635, 58743, 97905]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_61_109 : Seeded case5_61_109 :=
  start (k:=326) (n:=224404) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 45, 61, 109, 135]) (D:=[183, 305, 327, 545, 549, 915, 981, 1635, 1647, 2745, 2943, 4905, 6649, 8235, 14715, 19947, 33245, 59841, 99735]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_67_71 : Seeded case5_67_71 :=
  start (k:=133) (n:=160549) (last:=67)
    (L:=[1, 3, 5, 9, 15, 27, 45, 67]) (D:=[71, 135, 201, 213, 335, 355, 603, 639, 1005, 1065, 1809, 1917, 3015, 3195, 4757, 9045, 9585, 14271, 23785, 42813, 71355]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_67_73 : Seeded case5_67_73 :=
  start (k:=133) (n:=165072) (last:=67)
    (L:=[1, 3, 5, 9, 15, 27, 45, 67]) (D:=[73, 135, 201, 219, 335, 365, 603, 657, 1005, 1095, 1809, 1971, 3015, 3285, 4891, 9045, 9855, 14673, 24455, 44019, 73365]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_67_79 : Seeded case5_67_79 :=
  start (k:=133) (n:=178639) (last:=67)
    (L:=[1, 3, 5, 9, 15, 27, 45, 67]) (D:=[79, 135, 201, 237, 335, 395, 603, 711, 1005, 1185, 1809, 2133, 3015, 3555, 5293, 9045, 10665, 15879, 26465, 47637, 79395]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_67_83 : Seeded case5_67_83 :=
  start (k:=133) (n:=187684) (last:=67)
    (L:=[1, 3, 5, 9, 15, 27, 45, 67]) (D:=[83, 135, 201, 249, 335, 415, 603, 747, 1005, 1245, 1809, 2241, 3015, 3735, 5561, 9045, 11205, 16683, 27805, 50049, 83415]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_67_89 : Seeded case5_67_89 :=
  start (k:=133) (n:=201252) (last:=67)
    (L:=[1, 3, 5, 9, 15, 27, 45, 67]) (D:=[89, 135, 201, 267, 335, 445, 603, 801, 1005, 1335, 1809, 2403, 3015, 4005, 5963, 9045, 12015, 17889, 29815, 53667, 89445]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_67_97 : Seeded case5_67_97 :=
  start (k:=230) (n:=219342) (last:=97)
    (L:=[1, 3, 5, 9, 15, 27, 45, 67, 97]) (D:=[135, 201, 291, 335, 485, 603, 873, 1005, 1455, 1809, 2619, 3015, 4365, 6499, 9045, 13095, 19497, 32495, 58491, 97485]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_67_101 : Seeded case5_67_101 :=
  start (k:=234) (n:=228387) (last:=101)
    (L:=[1, 3, 5, 9, 15, 27, 45, 67, 101]) (D:=[135, 201, 303, 335, 505, 603, 909, 1005, 1515, 1809, 2727, 3015, 4545, 6767, 9045, 13635, 20301, 33835, 60903, 101505]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_67_103 : Seeded case5_67_103 :=
  start (k:=236) (n:=232909) (last:=103)
    (L:=[1, 3, 5, 9, 15, 27, 45, 67, 103]) (D:=[135, 201, 309, 335, 515, 603, 927, 1005, 1545, 1809, 2781, 3015, 4635, 6901, 9045, 13905, 20703, 34505, 62109, 103515]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_67_107 : Seeded case5_67_107 :=
  start (k:=240) (n:=241954) (last:=107)
    (L:=[1, 3, 5, 9, 15, 27, 45, 67, 107]) (D:=[135, 201, 321, 335, 535, 603, 963, 1005, 1605, 1809, 2889, 3015, 4815, 7169, 9045, 14445, 21507, 35845, 64521, 107535]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_71_73 : Seeded case5_71_73 :=
  start (k:=316) (n:=174927) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 45, 71, 73, 135]) (D:=[213, 219, 355, 365, 639, 657, 1065, 1095, 1917, 1971, 3195, 3285, 5183, 9585, 9855, 15549, 25915, 46647, 77745]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_71_79 : Seeded case5_71_79 :=
  start (k:=322) (n:=189304) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 45, 71, 79, 135]) (D:=[213, 237, 355, 395, 639, 711, 1065, 1185, 1917, 2133, 3195, 3555, 5609, 9585, 10665, 16827, 28045, 50481, 84135]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_71_83 : Seeded case5_71_83 :=
  start (k:=497) (n:=198889) (last:=213)
    (L:=[1, 3, 5, 9, 15, 27, 45, 71, 83, 135, 213]) (D:=[249, 355, 415, 639, 747, 1065, 1245, 1917, 2241, 3195, 3735, 5893, 9585, 11205, 17679, 29465, 53037, 88395]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_71_89 : Seeded case5_71_89 :=
  start (k:=332) (n:=213267) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 45, 71, 89, 135]) (D:=[213, 267, 355, 445, 639, 801, 1065, 1335, 1917, 2403, 3195, 4005, 6319, 9585, 12015, 18957, 31595, 56871, 94785]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_71_97 : Seeded case5_71_97 :=
  start (k:=205) (n:=232437) (last:=97)
    (L:=[1, 3, 5, 9, 15, 27, 45, 71, 97]) (D:=[135, 213, 291, 355, 485, 639, 873, 1065, 1455, 1917, 2619, 3195, 4365, 6887, 9585, 13095, 20661, 34435, 61983, 103305]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_71_101 : Seeded case5_71_101 :=
  start (k:=209) (n:=242022) (last:=101)
    (L:=[1, 3, 5, 9, 15, 27, 45, 71, 101]) (D:=[135, 213, 303, 355, 505, 639, 909, 1065, 1515, 1917, 2727, 3195, 4545, 7171, 9585, 13635, 21513, 35855, 64539, 107565]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_71_103 : Seeded case5_71_103 :=
  start (k:=211) (n:=246814) (last:=103)
    (L:=[1, 3, 5, 9, 15, 27, 45, 71, 103]) (D:=[135, 213, 309, 355, 515, 639, 927, 1065, 1545, 1917, 2781, 3195, 4635, 7313, 9585, 13905, 21939, 36565, 65817, 109695]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_73_79 : Seeded case5_73_79 :=
  start (k:=320) (n:=194637) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 45, 73, 79, 135]) (D:=[219, 237, 365, 395, 657, 711, 1095, 1185, 1971, 2133, 3285, 3555, 5767, 9855, 10665, 17301, 28835, 51903, 86505]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_73_83 : Seeded case5_73_83 :=
  start (k:=324) (n:=204492) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 45, 73, 83, 135]) (D:=[219, 249, 365, 415, 657, 747, 1095, 1245, 1971, 2241, 3285, 3735, 6059, 9855, 11205, 18177, 30295, 54531, 90885]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_73_89 : Seeded case5_73_89 :=
  start (k:=509) (n:=219274) (last:=219)
    (L:=[1, 3, 5, 9, 15, 27, 45, 73, 89, 135, 219]) (D:=[267, 365, 445, 657, 801, 1095, 1335, 1971, 2403, 3285, 4005, 6497, 9855, 12015, 19491, 32485, 58473, 97455]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_73_97 : Seeded case5_73_97 :=
  start (k:=338) (n:=238984) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 45, 73, 97, 135]) (D:=[219, 291, 365, 485, 657, 873, 1095, 1455, 1971, 2619, 3285, 4365, 7081, 9855, 13095, 21243, 35405, 63729, 106215]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_73_101 : Seeded case5_73_101 :=
  start (k:=207) (n:=248839) (last:=101)
    (L:=[1, 3, 5, 9, 15, 27, 45, 73, 101]) (D:=[135, 219, 303, 365, 505, 657, 909, 1095, 1515, 1971, 2727, 3285, 4545, 7373, 9855, 13635, 22119, 36865, 66357, 110595]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_73_103 : Seeded case5_73_103 :=
  start (k:=209) (n:=253767) (last:=103)
    (L:=[1, 3, 5, 9, 15, 27, 45, 73, 103]) (D:=[135, 219, 309, 365, 515, 657, 927, 1095, 1545, 1971, 2781, 3285, 4635, 7519, 9855, 13905, 22557, 37595, 67671, 112785]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_79_83 : Seeded case5_79_83 :=
  start (k:=521) (n:=221299) (last:=237)
    (L:=[1, 3, 5, 9, 15, 27, 45, 79, 83, 135, 237]) (D:=[249, 395, 415, 711, 747, 1185, 1245, 2133, 2241, 3555, 3735, 6557, 10665, 11205, 19671, 32785, 59013, 98355]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_79_89 : Seeded case5_79_89 :=
  start (k:=705) (n:=237297) (last:=267)
    (L:=[1, 3, 5, 9, 15, 27, 45, 79, 89, 135, 237, 267]) (D:=[395, 445, 711, 801, 1185, 1335, 2133, 2403, 3555, 4005, 7031, 10665, 12015, 21093, 35155, 63279, 105465]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_79_97 : Seeded case5_79_97 :=
  start (k:=209) (n:=258627) (last:=97)
    (L:=[1, 3, 5, 9, 15, 27, 45, 79, 97]) (D:=[135, 237, 291, 395, 485, 711, 873, 1185, 1455, 2133, 2619, 3555, 4365, 7663, 10665, 13095, 22989, 38315, 68967, 114945]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_79_101 : Seeded case5_79_101 :=
  start (k:=213) (n:=269292) (last:=101)
    (L:=[1, 3, 5, 9, 15, 27, 45, 79, 101]) (D:=[135, 237, 303, 395, 505, 711, 909, 1185, 1515, 2133, 2727, 3555, 4545, 7979, 10665, 13635, 23937, 39895, 71811, 119685]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_79_103 : Seeded case5_79_103 :=
  start (k:=215) (n:=274624) (last:=103)
    (L:=[1, 3, 5, 9, 15, 27, 45, 79, 103]) (D:=[135, 237, 309, 395, 515, 711, 927, 1185, 1545, 2133, 2781, 3555, 4635, 8137, 10665, 13905, 24411, 40685, 73233, 122055]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_83_89 : Seeded case5_83_89 :=
  start (k:=721) (n:=249312) (last:=267)
    (L:=[1, 3, 5, 9, 15, 27, 45, 83, 89, 135, 249, 267]) (D:=[415, 445, 747, 801, 1245, 1335, 2241, 2403, 3735, 4005, 7387, 11205, 12015, 22161, 36935, 66483, 110805]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_83_97 : Seeded case5_83_97 :=
  start (k:=745) (n:=271722) (last:=291)
    (L:=[1, 3, 5, 9, 15, 27, 45, 83, 97, 135, 249, 291]) (D:=[415, 485, 747, 873, 1245, 1455, 2241, 2619, 3735, 4365, 8051, 11205, 13095, 24153, 40255, 72459, 120765]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_83_101 : Seeded case5_83_101 :=
  start (k:=578) (n:=282927) (last:=249)
    (L:=[1, 3, 5, 9, 15, 27, 45, 83, 101, 135, 249]) (D:=[303, 415, 505, 747, 909, 1245, 1515, 2241, 2727, 3735, 4545, 8383, 11205, 13635, 25149, 41915, 75447, 125745]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_89_97 : Seeded case5_89_97 :=
  start (k:=569) (n:=291364) (last:=267)
    (L:=[1, 3, 5, 9, 15, 27, 45, 89, 97, 135, 267]) (D:=[291, 445, 485, 801, 873, 1335, 1455, 2403, 2619, 4005, 4365, 8633, 12015, 13095, 25899, 43165, 77697, 129495]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed5_89_101 : Seeded case5_89_101 :=
  start (k:=569) (n:=303379) (last:=267)
    (L:=[1, 3, 5, 9, 15, 27, 45, 89, 101, 135, 267]) (D:=[303, 445, 505, 801, 909, 1335, 1515, 2403, 2727, 4005, 4545, 8989, 12015, 13635, 26967, 44945, 80901, 134835]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_31_37 : Seeded case7_31_37 :=
  start (k:=109) (n:=54196) (last:=37)
    (L:=[1, 3, 7, 9, 21, 27, 31, 37]) (D:=[63, 93, 111, 189, 217, 259, 279, 333, 651, 777, 837, 999, 1147, 1953, 2331, 3441, 5859, 6993, 8029, 10323, 24087]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_31_41 : Seeded case7_31_41 :=
  start (k:=113) (n:=60055) (last:=41)
    (L:=[1, 3, 7, 9, 21, 27, 31, 41]) (D:=[63, 93, 123, 189, 217, 279, 287, 369, 651, 837, 861, 1107, 1271, 1953, 2583, 3813, 5859, 7749, 8897, 11439, 26691]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_31_43 : Seeded case7_31_43 :=
  start (k:=159) (n:=62985) (last:=63)
    (L:=[1, 3, 7, 9, 21, 27, 31, 43, 63]) (D:=[93, 129, 189, 217, 279, 301, 387, 651, 837, 903, 1161, 1333, 1953, 2709, 3999, 5859, 8127, 9331, 11997, 27993]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_31_47 : Seeded case7_31_47 :=
  start (k:=163) (n:=68844) (last:=63)
    (L:=[1, 3, 7, 9, 21, 27, 31, 47, 63]) (D:=[93, 141, 189, 217, 279, 329, 423, 651, 837, 987, 1269, 1457, 1953, 2961, 4371, 5859, 8883, 10199, 13113, 30597]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_31_53 : Seeded case7_31_53 :=
  start (k:=169) (n:=77632) (last:=63)
    (L:=[1, 3, 7, 9, 21, 27, 31, 53, 63]) (D:=[93, 159, 189, 217, 279, 371, 477, 651, 837, 1113, 1431, 1643, 1953, 3339, 4929, 5859, 10017, 11501, 14787, 34503]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_31_59 : Seeded case7_31_59 :=
  start (k:=166) (n:=86421) (last:=63)
    (L:=[1, 3, 7, 9, 21, 27, 31, 59, 63]) (D:=[93, 177, 189, 217, 279, 413, 531, 651, 837, 1239, 1593, 1829, 1953, 3717, 5487, 5859, 11151, 12803, 16461, 38409]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_31_61 : Seeded case7_31_61 :=
  start (k:=168) (n:=89350) (last:=63)
    (L:=[1, 3, 7, 9, 21, 27, 31, 61, 63]) (D:=[93, 183, 189, 217, 279, 427, 549, 651, 837, 1281, 1647, 1891, 1953, 3843, 5673, 5859, 11529, 13237, 17019, 39711]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_37_41 : Seeded case7_37_41 :=
  start (k:=119) (n:=71679) (last:=41)
    (L:=[1, 3, 7, 9, 21, 27, 37, 41]) (D:=[63, 111, 123, 189, 259, 287, 333, 369, 777, 861, 999, 1107, 1517, 2331, 2583, 4551, 6993, 7749, 10619, 13653, 31857]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_37_43 : Seeded case7_37_43 :=
  start (k:=105) (n:=75175) (last:=43)
    (L:=[1, 3, 7, 9, 21, 27, 37, 43]) (D:=[63, 111, 129, 189, 259, 301, 333, 387, 777, 903, 999, 1161, 1591, 2331, 2709, 4773, 6993, 8127, 11137, 14319, 33411]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_37_47 : Seeded case7_37_47 :=
  start (k:=109) (n:=82168) (last:=47)
    (L:=[1, 3, 7, 9, 21, 27, 37, 47]) (D:=[63, 111, 141, 189, 259, 329, 333, 423, 777, 987, 999, 1269, 1739, 2331, 2961, 5217, 6993, 8883, 12173, 15651, 36519]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_37_53 : Seeded case7_37_53 :=
  start (k:=178) (n:=92658) (last:=63)
    (L:=[1, 3, 7, 9, 21, 27, 37, 53, 63]) (D:=[111, 159, 189, 259, 333, 371, 477, 777, 999, 1113, 1431, 1961, 2331, 3339, 5883, 6993, 10017, 13727, 17649, 41181]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_37_59 : Seeded case7_37_59 :=
  start (k:=184) (n:=103147) (last:=63)
    (L:=[1, 3, 7, 9, 21, 27, 37, 59, 63]) (D:=[111, 177, 189, 259, 333, 413, 531, 777, 999, 1239, 1593, 2183, 2331, 3717, 6549, 6993, 11151, 15281, 19647, 45843]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_37_61 : Seeded case7_37_61 :=
  start (k:=186) (n:=106644) (last:=63)
    (L:=[1, 3, 7, 9, 21, 27, 37, 61, 63]) (D:=[111, 183, 189, 259, 333, 427, 549, 777, 999, 1281, 1647, 2257, 2331, 3843, 6771, 6993, 11529, 15799, 20313, 47397]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_41_43 : Seeded case7_41_43 :=
  start (k:=82) (n:=83302) (last:=41)
    (L:=[1, 3, 7, 9, 21, 27, 41]) (D:=[43, 63, 123, 129, 189, 287, 301, 369, 387, 861, 903, 1107, 1161, 1763, 2583, 2709, 5289, 7749, 8127, 12341, 15867, 37023]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_41_47 : Seeded case7_41_47 :=
  start (k:=82) (n:=91051) (last:=41)
    (L:=[1, 3, 7, 9, 21, 27, 41]) (D:=[47, 63, 123, 141, 189, 287, 329, 369, 423, 861, 987, 1107, 1269, 1927, 2583, 2961, 5781, 7749, 8883, 13489, 17343, 40467]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_41_53 : Seeded case7_41_53 :=
  start (k:=82) (n:=102675) (last:=41)
    (L:=[1, 3, 7, 9, 21, 27, 41]) (D:=[53, 63, 123, 159, 189, 287, 369, 371, 477, 861, 1107, 1113, 1431, 2173, 2583, 3339, 6519, 7749, 10017, 15211, 19557, 45633]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_41_59 : Seeded case7_41_59 :=
  start (k:=141) (n:=114298) (last:=59)
    (L:=[1, 3, 7, 9, 21, 27, 41, 59]) (D:=[63, 123, 177, 189, 287, 369, 413, 531, 861, 1107, 1239, 1593, 2419, 2583, 3717, 7257, 7749, 11151, 16933, 21771, 50799]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_43_47 : Seeded case7_43_47 :=
  start (k:=112) (n:=95493) (last:=47)
    (L:=[1, 3, 7, 9, 21, 27, 43, 47]) (D:=[63, 129, 141, 189, 301, 329, 387, 423, 903, 987, 1161, 1269, 2021, 2709, 2961, 6063, 8127, 8883, 14147, 18189, 42441]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_43_53 : Seeded case7_43_53 :=
  start (k:=118) (n:=107683) (last:=53)
    (L:=[1, 3, 7, 9, 21, 27, 43, 53]) (D:=[63, 129, 159, 189, 301, 371, 387, 477, 903, 1113, 1161, 1431, 2279, 2709, 3339, 6837, 8127, 10017, 15953, 20511, 47859]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_43_59 : Seeded case7_43_59 :=
  start (k:=187) (n:=119874) (last:=63)
    (L:=[1, 3, 7, 9, 21, 27, 43, 59, 63]) (D:=[129, 177, 189, 301, 387, 413, 531, 903, 1161, 1239, 1593, 2537, 2709, 3717, 7611, 8127, 11151, 17759, 22833, 53277]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed7_47_53 : Seeded case7_47_53 :=
  start (k:=485) (n:=117700) (last:=159)
    (L:=[1, 3, 7, 9, 21, 27, 47, 53, 63, 141, 159]) (D:=[189, 329, 371, 423, 477, 987, 1113, 1269, 1431, 2491, 2961, 3339, 7473, 8883, 10017, 17437, 22419, 52311]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_17_19 : Seeded case11_17_19 :=
  start (k:=135) (n:=23983) (last:=51)
    (L:=[1, 3, 9, 11, 17, 19, 27, 33, 51]) (D:=[57, 99, 153, 171, 187, 209, 297, 323, 459, 513, 561, 627, 969, 1683, 1881, 2907, 3553, 5049, 5643]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_17_23 : Seeded case11_17_23 :=
  start (k:=65) (n:=29032) (last:=27)
    (L:=[1, 3, 9, 11, 17, 23, 27]) (D:=[33, 51, 69, 99, 153, 187, 207, 253, 297, 391, 459, 561, 621, 759, 1173, 1683, 2277, 3519, 4301, 5049, 6831]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_17_29 : Seeded case11_17_29 :=
  start (k:=94) (n:=36606) (last:=33)
    (L:=[1, 3, 9, 11, 17, 27, 29, 33]) (D:=[51, 87, 99, 153, 187, 261, 297, 319, 459, 493, 561, 783, 957, 1479, 1683, 2871, 4437, 5049, 5423, 8613, 13311]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_17_31 : Seeded case11_17_31 :=
  start (k:=157) (n:=39130) (last:=51)
    (L:=[1, 3, 9, 11, 17, 27, 31, 33, 51]) (D:=[93, 99, 153, 187, 279, 297, 341, 459, 527, 561, 837, 1023, 1581, 1683, 3069, 4743, 5049, 5797, 9207, 14229]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_17_37 : Seeded case11_17_37 :=
  start (k:=102) (n:=46704) (last:=37)
    (L:=[1, 3, 9, 11, 17, 27, 33, 37]) (D:=[51, 99, 111, 153, 187, 297, 333, 407, 459, 561, 629, 999, 1221, 1683, 1887, 3663, 5049, 5661, 6919, 10989, 16983]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_17_41 : Seeded case11_17_41 :=
  start (k:=215) (n:=51753) (last:=99)
    (L:=[1, 3, 9, 11, 17, 27, 33, 41, 51, 99]) (D:=[123, 153, 187, 297, 369, 451, 459, 561, 697, 1107, 1353, 1683, 2091, 4059, 5049, 6273, 7667, 12177, 18819]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_17_43 : Seeded case11_17_43 :=
  start (k:=244) (n:=54277) (last:=99)
    (L:=[1, 3, 9, 11, 17, 27, 33, 43, 51, 99]) (D:=[129, 153, 187, 297, 387, 459, 473, 561, 731, 1161, 1419, 1683, 2193, 4257, 5049, 6579, 8041, 12771, 19737]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_17_47 : Seeded case11_17_47 :=
  start (k:=149) (n:=59326) (last:=51)
    (L:=[1, 3, 9, 11, 17, 27, 33, 47, 51]) (D:=[99, 141, 153, 187, 297, 423, 459, 517, 561, 799, 1269, 1551, 1683, 2397, 4653, 5049, 7191, 8789, 13959, 21573]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_23_29 : Seeded case11_23_29 :=
  start (k:=146) (n:=49525) (last:=69)
    (L:=[1, 3, 9, 11, 23, 27, 29, 33, 69]) (D:=[87, 99, 207, 253, 261, 297, 319, 621, 667, 759, 783, 957, 2001, 2277, 2871, 6003, 6831, 7337, 8613, 18009]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_23_31 : Seeded case11_23_31 :=
  start (k:=157) (n:=52941) (last:=69)
    (L:=[1, 3, 9, 11, 23, 27, 31, 33, 69]) (D:=[93, 99, 207, 253, 279, 297, 341, 621, 713, 759, 837, 1023, 2139, 2277, 3069, 6417, 6831, 7843, 9207, 19251]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_23_37 : Seeded case11_23_37 :=
  start (k:=157) (n:=63187) (last:=69)
    (L:=[1, 3, 9, 11, 23, 27, 33, 37, 69]) (D:=[99, 111, 207, 253, 297, 333, 407, 621, 759, 851, 999, 1221, 2277, 2553, 3663, 6831, 7659, 9361, 10989, 22977]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_23_41 : Seeded case11_23_41 :=
  start (k:=158) (n:=70018) (last:=69)
    (L:=[1, 3, 9, 11, 23, 27, 33, 41, 69]) (D:=[99, 123, 207, 253, 297, 369, 451, 621, 759, 943, 1107, 1353, 2277, 2829, 4059, 6831, 8487, 10373, 12177, 25461]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_23_43 : Seeded case11_23_43 :=
  start (k:=169) (n:=73434) (last:=69)
    (L:=[1, 3, 9, 11, 23, 27, 33, 43, 69]) (D:=[99, 129, 207, 253, 297, 387, 473, 621, 759, 989, 1161, 1419, 2277, 2967, 4257, 6831, 8901, 10879, 12771, 26703]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_29_31 : Seeded case11_29_31 :=
  start (k:=84) (n:=66751) (last:=31)
    (L:=[1, 3, 9, 11, 27, 29, 31]) (D:=[33, 87, 93, 99, 261, 279, 297, 319, 341, 783, 837, 899, 957, 1023, 2697, 2871, 3069, 8091, 8613, 9207, 9889, 24273]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_29_37 : Seeded case11_29_37 :=
  start (k:=612) (n:=79671) (last:=261)
    (L:=[1, 3, 9, 11, 27, 29, 33, 37, 87, 99, 111, 261]) (D:=[297, 319, 333, 407, 783, 957, 999, 1073, 1221, 2871, 3219, 3663, 8613, 9657, 10989, 11803, 28971]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_29_41 : Seeded case11_29_41 :=
  start (k:=182) (n:=88284) (last:=87)
    (L:=[1, 3, 9, 11, 27, 29, 33, 41, 87]) (D:=[99, 123, 261, 297, 319, 369, 451, 783, 957, 1107, 1189, 1353, 2871, 3567, 4059, 8613, 10701, 12177, 13079, 32103]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_31_37 : Seeded case11_31_37 :=
  start (k:=257) (n:=85165) (last:=99)
    (L:=[1, 3, 9, 11, 27, 31, 33, 37, 93, 99]) (D:=[111, 279, 297, 333, 341, 407, 837, 999, 1023, 1147, 1221, 3069, 3441, 3663, 9207, 10323, 10989, 12617, 30969]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_31_41 : Seeded case11_31_41 :=
  start (k:=257) (n:=94372) (last:=99)
    (L:=[1, 3, 9, 11, 27, 31, 33, 41, 93, 99]) (D:=[123, 279, 297, 341, 369, 451, 837, 1023, 1107, 1271, 1353, 3069, 3813, 4059, 9207, 11439, 12177, 13981, 34317]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed11_37_41 : Seeded case11_37_41 :=
  start (k:=275) (n:=112638) (last:=111)
    (L:=[1, 3, 9, 11, 27, 33, 37, 41, 99, 111]) (D:=[123, 297, 333, 369, 407, 451, 999, 1107, 1221, 1353, 1517, 3663, 4059, 4551, 10989, 12177, 13653, 16687, 40959]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_17_19 : Seeded case13_17_19 :=
  start (k:=89) (n:=28344) (last:=39)
    (L:=[1, 3, 9, 13, 17, 19, 27, 39]) (D:=[51, 57, 117, 153, 171, 221, 247, 323, 351, 459, 513, 663, 741, 969, 1989, 2223, 2907, 4199, 5967, 6669]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_17_23 : Seeded case13_17_23 :=
  start (k:=93) (n:=34311) (last:=39)
    (L:=[1, 3, 9, 13, 17, 23, 27, 39]) (D:=[51, 69, 117, 153, 207, 221, 299, 351, 391, 459, 621, 663, 897, 1173, 1989, 2691, 3519, 5083, 5967, 8073, 10557]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_17_29 : Seeded case13_17_29 :=
  start (k:=102) (n:=43261) (last:=39)
    (L:=[1, 3, 9, 13, 17, 27, 29, 39]) (D:=[51, 87, 117, 153, 221, 261, 351, 377, 459, 493, 663, 783, 1131, 1479, 1989, 3393, 4437, 5967, 6409, 10179, 13311]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_17_31 : Seeded case13_17_31 :=
  start (k:=144) (n:=46245) (last:=51)
    (L:=[1, 3, 9, 13, 17, 27, 31, 39, 51]) (D:=[93, 117, 153, 221, 279, 351, 403, 459, 527, 663, 837, 1209, 1581, 1989, 3627, 4743, 5967, 6851, 10881, 14229]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_17_37 : Seeded case13_17_37 :=
  start (k:=110) (n:=55195) (last:=39)
    (L:=[1, 3, 9, 13, 17, 27, 37, 39]) (D:=[51, 111, 117, 153, 221, 333, 351, 459, 481, 629, 663, 999, 1443, 1887, 1989, 4329, 5661, 5967, 8177, 12987, 16983]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_17_41 : Seeded case13_17_41 :=
  start (k:=438) (n:=61162) (last:=153)
    (L:=[1, 3, 9, 13, 17, 27, 39, 41, 51, 117, 123, 153]) (D:=[221, 351, 369, 459, 533, 663, 697, 1107, 1599, 1989, 2091, 4797, 5967, 6273, 9061, 14391, 18819]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_17_43 : Seeded case13_17_43 :=
  start (k:=113) (n:=64146) (last:=43)
    (L:=[1, 3, 9, 13, 17, 27, 39, 43]) (D:=[51, 117, 129, 153, 221, 351, 387, 459, 559, 663, 731, 1161, 1677, 1989, 2193, 5031, 5967, 6579, 9503, 15093, 19737]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_19_23 : Seeded case13_19_23 :=
  start (k:=152) (n:=38347) (last:=57)
    (L:=[1, 3, 9, 13, 19, 23, 27, 39, 57]) (D:=[69, 117, 171, 207, 247, 299, 351, 437, 513, 621, 741, 897, 1311, 2223, 2691, 3933, 5681, 6669, 8073, 11799]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_19_29 : Seeded case13_19_29 :=
  start (k:=105) (n:=48351) (last:=39)
    (L:=[1, 3, 9, 13, 19, 27, 29, 39]) (D:=[57, 87, 117, 171, 247, 261, 351, 377, 513, 551, 741, 783, 1131, 1653, 2223, 3393, 4959, 6669, 7163, 10179, 14877]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_19_31 : Seeded case13_19_31 :=
  start (k:=103) (n:=51685) (last:=39)
    (L:=[1, 3, 9, 13, 19, 27, 31, 39]) (D:=[57, 93, 117, 171, 247, 279, 351, 403, 513, 589, 741, 837, 1209, 1767, 2223, 3627, 5301, 6669, 7657, 10881, 15903]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_19_37 : Seeded case13_19_37 :=
  start (k:=113) (n:=61689) (last:=39)
    (L:=[1, 3, 9, 13, 19, 27, 37, 39]) (D:=[57, 111, 117, 171, 247, 333, 351, 481, 513, 703, 741, 999, 1443, 2109, 2223, 4329, 6327, 6669, 9139, 12987, 18981]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_19_41 : Seeded case13_19_41 :=
  start (k:=113) (n:=68358) (last:=41)
    (L:=[1, 3, 9, 13, 19, 27, 39, 41]) (D:=[57, 117, 123, 171, 247, 351, 369, 513, 533, 741, 779, 1107, 1599, 2223, 2337, 4797, 6669, 7011, 10127, 14391, 21033]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_19_43 : Seeded case13_19_43 :=
  start (k:=273) (n:=71692) (last:=117)
    (L:=[1, 3, 9, 13, 19, 27, 39, 43, 57, 117]) (D:=[129, 171, 247, 351, 387, 513, 559, 741, 817, 1161, 1677, 2223, 2451, 5031, 6669, 7353, 10621, 15093, 22059]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_23_29 : Seeded case13_23_29 :=
  start (k:=154) (n:=58530) (last:=69)
    (L:=[1, 3, 9, 13, 23, 27, 29, 39, 69]) (D:=[87, 117, 207, 261, 299, 351, 377, 621, 667, 783, 897, 1131, 2001, 2691, 3393, 6003, 8073, 8671, 10179, 18009]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_23_31 : Seeded case13_23_31 :=
  start (k:=107) (n:=62566) (last:=39)
    (L:=[1, 3, 9, 13, 23, 27, 31, 39]) (D:=[69, 93, 117, 207, 279, 299, 351, 403, 621, 713, 837, 897, 1209, 2139, 2691, 3627, 6417, 8073, 9269, 10881, 19251]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_23_37 : Seeded case13_23_37 :=
  start (k:=273) (n:=74676) (last:=111)
    (L:=[1, 3, 9, 13, 23, 27, 37, 39, 69, 111]) (D:=[117, 207, 299, 333, 351, 481, 621, 851, 897, 999, 1443, 2553, 2691, 4329, 7659, 8073, 11063, 12987, 22977]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_23_41 : Seeded case13_23_41 :=
  start (k:=177) (n:=82749) (last:=69)
    (L:=[1, 3, 9, 13, 23, 27, 39, 41, 69]) (D:=[117, 123, 207, 299, 351, 369, 533, 621, 897, 943, 1107, 1599, 2691, 2829, 4797, 8073, 8487, 12259, 14391, 25461]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_29_31 : Seeded case13_29_31 :=
  start (k:=88) (n:=78888) (last:=31)
    (L:=[1, 3, 9, 13, 27, 29, 31]) (D:=[39, 87, 93, 117, 261, 279, 351, 377, 403, 783, 837, 899, 1131, 1209, 2697, 3393, 3627, 8091, 10179, 10881, 11687, 24273]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_29_37 : Seeded case13_29_37 :=
  start (k:=186) (n:=94156) (last:=87)
    (L:=[1, 3, 9, 13, 27, 29, 37, 39, 87]) (D:=[111, 117, 261, 333, 351, 377, 481, 783, 999, 1073, 1131, 1443, 3219, 3393, 4329, 9657, 10179, 12987, 13949, 28971]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_29_41 : Seeded case13_29_41 :=
  start (k:=201) (n:=104335) (last:=87)
    (L:=[1, 3, 9, 13, 27, 29, 39, 41, 87]) (D:=[117, 123, 261, 351, 369, 377, 533, 783, 1107, 1131, 1189, 1599, 3393, 3567, 4797, 10179, 10701, 14391, 15457, 32103, 46371]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_31_37 : Seeded case13_31_37 :=
  start (k:=126) (n:=100650) (last:=39)
    (L:=[1, 3, 9, 13, 27, 31, 37, 39]) (D:=[93, 111, 117, 279, 333, 351, 403, 481, 837, 999, 1147, 1209, 1443, 3441, 3627, 4329, 10323, 10881, 12987, 14911, 30969, 44733]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed13_31_41 : Seeded case13_31_41 :=
  start (k:=269) (n:=111531) (last:=117)
    (L:=[1, 3, 9, 13, 27, 31, 39, 41, 93, 117]) (D:=[123, 279, 351, 369, 403, 533, 837, 1107, 1209, 1271, 1599, 3627, 3813, 4797, 10881, 11439, 14391, 16523, 34317, 49569]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed17_19_23 : Seeded case17_19_23 :=
  start (k:=363) (n:=50146) (last:=153)
    (L:=[1, 3, 9, 17, 19, 23, 27, 51, 57, 69, 153]) (D:=[171, 207, 323, 391, 437, 459, 513, 621, 969, 1173, 1311, 2907, 3519, 3933, 7429, 8721, 10557, 11799]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed17_19_29 : Seeded case17_19_29 :=
  start (k:=150) (n:=63228) (last:=57)
    (L:=[1, 3, 9, 17, 19, 27, 29, 51, 57]) (D:=[87, 153, 171, 261, 323, 459, 493, 513, 551, 783, 969, 1479, 1653, 2907, 4437, 4959, 8721, 9367, 13311, 14877]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed17_19_31 : Seeded case17_19_31 :=
  start (k:=242) (n:=67588) (last:=93)
    (L:=[1, 3, 9, 17, 19, 27, 31, 51, 57, 93]) (D:=[153, 171, 279, 323, 459, 513, 527, 589, 837, 969, 1581, 1767, 2907, 4743, 5301, 8721, 10013, 14229, 15903]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed17_19_37 : Seeded case17_19_37 :=
  start (k:=269) (n:=80670) (last:=111)
    (L:=[1, 3, 9, 17, 19, 27, 37, 51, 57, 111]) (D:=[153, 171, 323, 333, 459, 513, 629, 703, 969, 999, 1887, 2109, 2907, 5661, 6327, 8721, 11951, 16983, 18981]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed17_19_41 : Seeded case17_19_41 :=
  start (k:=282) (n:=89391) (last:=123)
    (L:=[1, 3, 9, 17, 19, 27, 41, 51, 57, 123]) (D:=[153, 171, 323, 369, 459, 513, 697, 779, 969, 1107, 2091, 2337, 2907, 6273, 7011, 8721, 13243, 18819, 21033, 39729]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed17_23_29 : Seeded case17_23_29 :=
  start (k:=125) (n:=76539) (last:=51)
    (L:=[1, 3, 9, 17, 23, 27, 29, 51]) (D:=[69, 87, 153, 207, 261, 391, 459, 493, 621, 667, 783, 1173, 1479, 2001, 3519, 4437, 6003, 10557, 11339, 13311, 18009, 34017]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed17_23_31 : Seeded case17_23_31 :=
  start (k:=165) (n:=81817) (last:=69)
    (L:=[1, 3, 9, 17, 23, 27, 31, 51, 69]) (D:=[93, 153, 207, 279, 391, 459, 527, 621, 713, 837, 1173, 1581, 2139, 3519, 4743, 6417, 10557, 12121, 14229, 19251, 36363]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed17_23_37 : Seeded case17_23_37 :=
  start (k:=125) (n:=97653) (last:=51)
    (L:=[1, 3, 9, 17, 23, 27, 37, 51]) (D:=[69, 111, 153, 207, 333, 391, 459, 621, 629, 851, 999, 1173, 1887, 2553, 3519, 5661, 7659, 10557, 14467, 16983, 22977, 43401]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed17_29_31 : Seeded case17_29_31 :=
  start (k:=91) (n:=103161) (last:=31)
    (L:=[1, 3, 9, 17, 27, 29, 31]) (D:=[51, 87, 93, 153, 261, 279, 459, 493, 527, 783, 837, 899, 1479, 1581, 2697, 4437, 4743, 8091, 13311, 14229, 15283, 24273, 45849]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed17_29_37 : Seeded case17_29_37 :=
  start (k:=309) (n:=123127) (last:=111)
    (L:=[1, 3, 9, 17, 27, 29, 37, 51, 87, 111]) (D:=[153, 261, 333, 459, 493, 629, 783, 999, 1073, 1479, 1887, 3219, 4437, 5661, 9657, 13311, 16983, 18241, 28971, 54723]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed19_23_29 : Seeded case19_23_29 :=
  start (k:=123) (n:=85543) (last:=57)
    (L:=[1, 3, 9, 19, 23, 27, 29, 57]) (D:=[69, 87, 171, 207, 261, 437, 513, 551, 621, 667, 783, 1311, 1653, 2001, 3933, 4959, 6003, 11799, 12673, 14877, 18009, 38019]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed19_23_31 : Seeded case19_23_31 :=
  start (k:=256) (n:=91443) (last:=93)
    (L:=[1, 3, 9, 19, 23, 27, 31, 57, 69, 93]) (D:=[171, 207, 279, 437, 513, 589, 621, 713, 837, 1311, 1767, 2139, 3933, 5301, 6417, 11799, 13547, 15903, 19251, 40641]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed19_23_37 : Seeded case19_23_37 :=
  start (k:=280) (n:=109141) (last:=111)
    (L:=[1, 3, 9, 19, 23, 27, 37, 57, 69, 111]) (D:=[171, 207, 333, 437, 513, 621, 703, 851, 999, 1311, 2109, 2553, 3933, 6327, 7659, 11799, 16169, 18981, 22977, 48507]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed19_29_31 : Seeded case19_29_31 :=
  start (k:=281) (n:=115297) (last:=93)
    (L:=[1, 3, 9, 19, 27, 29, 31, 57, 87, 93]) (D:=[171, 261, 279, 513, 551, 589, 783, 837, 899, 1653, 1767, 2697, 4959, 5301, 8091, 14877, 15903, 17081, 24273, 51243]) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem seed23_29_31 : Seeded case23_29_31 :=
  start (k:=201) (n:=139570) (last:=87)
    (L:=[1, 3, 9, 23, 27, 29, 31, 69, 87]) (D:=[93, 207, 261, 279, 621, 667, 713, 783, 837, 899, 2001, 2139, 2697, 6003, 6417, 8091, 18009, 19251, 20677, 24273, 62031]) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_31 : scan case5_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_17 : scan case7_17 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_11 : scan case5_11 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_23 : scan case7_23 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_13 : scan case11_13 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_19 : scan case11_19 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_17 : scan case5_17 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_23 : scan case5_23 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_7 : scan case5_7 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_13 : scan case5_13 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_13 : scan case7_13 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_19 : scan case7_19 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_29 : scan case7_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_19 : scan case5_19 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_11 : scan case7_11 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_29_31 : scan case5_29_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_29_37 : scan case5_29_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_29_41 : scan case5_29_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_29_43 : scan case5_29_43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_29_47 : scan case5_29_47 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_29_53 : scan case5_29_53 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_29_59 : scan case5_29_59 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_29_61 : scan case5_29_61 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_29_67 : scan case5_29_67 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_29_71 : scan case5_29_71 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_29_73 : scan case5_29_73 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_29_79 : scan case5_29_79 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_29_83 : scan case5_29_83 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_29_89 : scan case5_29_89 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_29_97 : scan case5_29_97 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_29_101 : scan case5_29_101 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_29_103 : scan case5_29_103 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_29_107 : scan case5_29_107 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_29_109 : scan case5_29_109 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_29_113 : scan case5_29_113 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_29_127 : scan case5_29_127 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_29_131 : scan case5_29_131 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_29_137 : scan case5_29_137 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_29_139 : scan case5_29_139 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_37_41 : scan case5_37_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_37_43 : scan case5_37_43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_37_47 : scan case5_37_47 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_37_53 : scan case5_37_53 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_37_59 : scan case5_37_59 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_37_61 : scan case5_37_61 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_37_67 : scan case5_37_67 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_37_71 : scan case5_37_71 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_37_73 : scan case5_37_73 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_37_79 : scan case5_37_79 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_37_83 : scan case5_37_83 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_37_89 : scan case5_37_89 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_37_97 : scan case5_37_97 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_37_101 : scan case5_37_101 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_37_103 : scan case5_37_103 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_37_107 : scan case5_37_107 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_37_109 : scan case5_37_109 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_37_113 : scan case5_37_113 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_37_127 : scan case5_37_127 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_37_131 : scan case5_37_131 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_41_43 : scan case5_41_43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_41_47 : scan case5_41_47 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_41_53 : scan case5_41_53 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_41_59 : scan case5_41_59 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_41_61 : scan case5_41_61 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_41_67 : scan case5_41_67 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_41_71 : scan case5_41_71 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_41_73 : scan case5_41_73 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_41_79 : scan case5_41_79 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_41_83 : scan case5_41_83 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_41_89 : scan case5_41_89 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_41_97 : scan case5_41_97 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_41_101 : scan case5_41_101 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_41_103 : scan case5_41_103 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_41_107 : scan case5_41_107 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_41_109 : scan case5_41_109 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_41_113 : scan case5_41_113 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_41_127 : scan case5_41_127 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_43_47 : scan case5_43_47 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_43_53 : scan case5_43_53 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_43_59 : scan case5_43_59 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_43_61 : scan case5_43_61 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_43_67 : scan case5_43_67 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_43_71 : scan case5_43_71 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_43_73 : scan case5_43_73 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_43_79 : scan case5_43_79 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_43_83 : scan case5_43_83 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_43_89 : scan case5_43_89 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_43_97 : scan case5_43_97 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_43_101 : scan case5_43_101 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_43_103 : scan case5_43_103 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_43_107 : scan case5_43_107 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_43_109 : scan case5_43_109 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_43_113 : scan case5_43_113 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_47_53 : scan case5_47_53 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_47_59 : scan case5_47_59 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_47_61 : scan case5_47_61 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_47_67 : scan case5_47_67 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_47_71 : scan case5_47_71 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_47_73 : scan case5_47_73 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_47_79 : scan case5_47_79 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_47_83 : scan case5_47_83 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_47_89 : scan case5_47_89 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_47_97 : scan case5_47_97 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_47_101 : scan case5_47_101 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_47_103 : scan case5_47_103 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_47_107 : scan case5_47_107 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_47_109 : scan case5_47_109 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_47_113 : scan case5_47_113 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_53_59 : scan case5_53_59 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_53_61 : scan case5_53_61 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_53_67 : scan case5_53_67 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_53_71 : scan case5_53_71 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_53_73 : scan case5_53_73 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_53_79 : scan case5_53_79 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_53_83 : scan case5_53_83 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_53_89 : scan case5_53_89 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_53_97 : scan case5_53_97 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_53_101 : scan case5_53_101 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_53_103 : scan case5_53_103 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_53_107 : scan case5_53_107 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_53_109 : scan case5_53_109 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_53_113 : scan case5_53_113 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_59_61 : scan case5_59_61 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_59_67 : scan case5_59_67 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_59_71 : scan case5_59_71 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_59_73 : scan case5_59_73 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_59_79 : scan case5_59_79 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_59_83 : scan case5_59_83 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_59_89 : scan case5_59_89 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_59_97 : scan case5_59_97 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_59_101 : scan case5_59_101 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_59_103 : scan case5_59_103 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_59_107 : scan case5_59_107 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_59_109 : scan case5_59_109 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_61_67 : scan case5_61_67 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_61_71 : scan case5_61_71 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_61_73 : scan case5_61_73 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_61_79 : scan case5_61_79 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_61_83 : scan case5_61_83 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_61_89 : scan case5_61_89 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_61_97 : scan case5_61_97 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_61_101 : scan case5_61_101 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_61_103 : scan case5_61_103 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_61_107 : scan case5_61_107 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_61_109 : scan case5_61_109 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_67_71 : scan case5_67_71 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_67_73 : scan case5_67_73 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_67_79 : scan case5_67_79 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_67_83 : scan case5_67_83 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_67_89 : scan case5_67_89 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_67_97 : scan case5_67_97 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_67_101 : scan case5_67_101 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_67_103 : scan case5_67_103 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_67_107 : scan case5_67_107 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_71_73 : scan case5_71_73 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_71_79 : scan case5_71_79 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_71_83 : scan case5_71_83 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_71_89 : scan case5_71_89 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_71_97 : scan case5_71_97 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_71_101 : scan case5_71_101 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_71_103 : scan case5_71_103 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_73_79 : scan case5_73_79 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_73_83 : scan case5_73_83 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_73_89 : scan case5_73_89 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_73_97 : scan case5_73_97 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_73_101 : scan case5_73_101 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_73_103 : scan case5_73_103 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_79_83 : scan case5_79_83 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_79_89 : scan case5_79_89 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_79_97 : scan case5_79_97 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_79_101 : scan case5_79_101 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_79_103 : scan case5_79_103 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_83_89 : scan case5_83_89 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_83_97 : scan case5_83_97 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_83_101 : scan case5_83_101 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_89_97 : scan case5_89_97 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan5_89_101 : scan case5_89_101 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_31_37 : scan case7_31_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_31_41 : scan case7_31_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_31_43 : scan case7_31_43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_31_47 : scan case7_31_47 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_31_53 : scan case7_31_53 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_31_59 : scan case7_31_59 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_31_61 : scan case7_31_61 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_37_41 : scan case7_37_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_37_43 : scan case7_37_43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_37_47 : scan case7_37_47 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_37_53 : scan case7_37_53 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_37_59 : scan case7_37_59 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_37_61 : scan case7_37_61 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_41_43 : scan case7_41_43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_41_47 : scan case7_41_47 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_41_53 : scan case7_41_53 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_41_59 : scan case7_41_59 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_43_47 : scan case7_43_47 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_43_53 : scan case7_43_53 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_43_59 : scan case7_43_59 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan7_47_53 : scan case7_47_53 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_17_19 : scan case11_17_19 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_17_23 : scan case11_17_23 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_17_29 : scan case11_17_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_17_31 : scan case11_17_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_17_37 : scan case11_17_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_17_41 : scan case11_17_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_17_43 : scan case11_17_43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_17_47 : scan case11_17_47 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_23_29 : scan case11_23_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_23_31 : scan case11_23_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_23_37 : scan case11_23_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_23_41 : scan case11_23_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_23_43 : scan case11_23_43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_29_31 : scan case11_29_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_29_37 : scan case11_29_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_29_41 : scan case11_29_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_31_37 : scan case11_31_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_31_41 : scan case11_31_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_37_41 : scan case11_37_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_17_19 : scan case13_17_19 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_17_23 : scan case13_17_23 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_17_29 : scan case13_17_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_17_31 : scan case13_17_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_17_37 : scan case13_17_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_17_41 : scan case13_17_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_17_43 : scan case13_17_43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_19_23 : scan case13_19_23 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_19_29 : scan case13_19_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_19_31 : scan case13_19_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_19_37 : scan case13_19_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_19_41 : scan case13_19_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_19_43 : scan case13_19_43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_23_29 : scan case13_23_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_23_31 : scan case13_23_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_23_37 : scan case13_23_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_23_41 : scan case13_23_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_29_31 : scan case13_29_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_29_37 : scan case13_29_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_29_41 : scan case13_29_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_31_37 : scan case13_31_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_31_41 : scan case13_31_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_19_23 : scan case17_19_23 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_19_29 : scan case17_19_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_19_31 : scan case17_19_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_19_37 : scan case17_19_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_19_41 : scan case17_19_41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_23_29 : scan case17_23_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_23_31 : scan case17_23_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_23_37 : scan case17_23_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_29_31 : scan case17_29_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_29_37 : scan case17_29_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan19_23_29 : scan case19_23_29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan19_23_31 : scan case19_23_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan19_23_37 : scan case19_23_37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan19_29_31 : scan case19_29_31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan23_29_31 : scan case23_29_31 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem verified : ∀ C ∈ casesList, Seeded C ∧ scan C = true := by
  simp only [casesList,List.forall_mem_cons]
  exact ⟨⟨seed5_31,scan5_31⟩,
    ⟨seed7_17,scan7_17⟩,
    ⟨seed5_11,scan5_11⟩,
    ⟨seed7_23,scan7_23⟩,
    ⟨seed11_13,scan11_13⟩,
    ⟨seed11_19,scan11_19⟩,
    ⟨seed5_17,scan5_17⟩,
    ⟨seed5_23,scan5_23⟩,
    ⟨seed5_7,scan5_7⟩,
    ⟨seed5_13,scan5_13⟩,
    ⟨seed7_13,scan7_13⟩,
    ⟨seed7_19,scan7_19⟩,
    ⟨seed7_29,scan7_29⟩,
    ⟨seed5_19,scan5_19⟩,
    ⟨seed7_11,scan7_11⟩,
    ⟨seed5_29_31,scan5_29_31⟩,
    ⟨seed5_29_37,scan5_29_37⟩,
    ⟨seed5_29_41,scan5_29_41⟩,
    ⟨seed5_29_43,scan5_29_43⟩,
    ⟨seed5_29_47,scan5_29_47⟩,
    ⟨seed5_29_53,scan5_29_53⟩,
    ⟨seed5_29_59,scan5_29_59⟩,
    ⟨seed5_29_61,scan5_29_61⟩,
    ⟨seed5_29_67,scan5_29_67⟩,
    ⟨seed5_29_71,scan5_29_71⟩,
    ⟨seed5_29_73,scan5_29_73⟩,
    ⟨seed5_29_79,scan5_29_79⟩,
    ⟨seed5_29_83,scan5_29_83⟩,
    ⟨seed5_29_89,scan5_29_89⟩,
    ⟨seed5_29_97,scan5_29_97⟩,
    ⟨seed5_29_101,scan5_29_101⟩,
    ⟨seed5_29_103,scan5_29_103⟩,
    ⟨seed5_29_107,scan5_29_107⟩,
    ⟨seed5_29_109,scan5_29_109⟩,
    ⟨seed5_29_113,scan5_29_113⟩,
    ⟨seed5_29_127,scan5_29_127⟩,
    ⟨seed5_29_131,scan5_29_131⟩,
    ⟨seed5_29_137,scan5_29_137⟩,
    ⟨seed5_29_139,scan5_29_139⟩,
    ⟨seed5_37_41,scan5_37_41⟩,
    ⟨seed5_37_43,scan5_37_43⟩,
    ⟨seed5_37_47,scan5_37_47⟩,
    ⟨seed5_37_53,scan5_37_53⟩,
    ⟨seed5_37_59,scan5_37_59⟩,
    ⟨seed5_37_61,scan5_37_61⟩,
    ⟨seed5_37_67,scan5_37_67⟩,
    ⟨seed5_37_71,scan5_37_71⟩,
    ⟨seed5_37_73,scan5_37_73⟩,
    ⟨seed5_37_79,scan5_37_79⟩,
    ⟨seed5_37_83,scan5_37_83⟩,
    ⟨seed5_37_89,scan5_37_89⟩,
    ⟨seed5_37_97,scan5_37_97⟩,
    ⟨seed5_37_101,scan5_37_101⟩,
    ⟨seed5_37_103,scan5_37_103⟩,
    ⟨seed5_37_107,scan5_37_107⟩,
    ⟨seed5_37_109,scan5_37_109⟩,
    ⟨seed5_37_113,scan5_37_113⟩,
    ⟨seed5_37_127,scan5_37_127⟩,
    ⟨seed5_37_131,scan5_37_131⟩,
    ⟨seed5_41_43,scan5_41_43⟩,
    ⟨seed5_41_47,scan5_41_47⟩,
    ⟨seed5_41_53,scan5_41_53⟩,
    ⟨seed5_41_59,scan5_41_59⟩,
    ⟨seed5_41_61,scan5_41_61⟩,
    ⟨seed5_41_67,scan5_41_67⟩,
    ⟨seed5_41_71,scan5_41_71⟩,
    ⟨seed5_41_73,scan5_41_73⟩,
    ⟨seed5_41_79,scan5_41_79⟩,
    ⟨seed5_41_83,scan5_41_83⟩,
    ⟨seed5_41_89,scan5_41_89⟩,
    ⟨seed5_41_97,scan5_41_97⟩,
    ⟨seed5_41_101,scan5_41_101⟩,
    ⟨seed5_41_103,scan5_41_103⟩,
    ⟨seed5_41_107,scan5_41_107⟩,
    ⟨seed5_41_109,scan5_41_109⟩,
    ⟨seed5_41_113,scan5_41_113⟩,
    ⟨seed5_41_127,scan5_41_127⟩,
    ⟨seed5_43_47,scan5_43_47⟩,
    ⟨seed5_43_53,scan5_43_53⟩,
    ⟨seed5_43_59,scan5_43_59⟩,
    ⟨seed5_43_61,scan5_43_61⟩,
    ⟨seed5_43_67,scan5_43_67⟩,
    ⟨seed5_43_71,scan5_43_71⟩,
    ⟨seed5_43_73,scan5_43_73⟩,
    ⟨seed5_43_79,scan5_43_79⟩,
    ⟨seed5_43_83,scan5_43_83⟩,
    ⟨seed5_43_89,scan5_43_89⟩,
    ⟨seed5_43_97,scan5_43_97⟩,
    ⟨seed5_43_101,scan5_43_101⟩,
    ⟨seed5_43_103,scan5_43_103⟩,
    ⟨seed5_43_107,scan5_43_107⟩,
    ⟨seed5_43_109,scan5_43_109⟩,
    ⟨seed5_43_113,scan5_43_113⟩,
    ⟨seed5_47_53,scan5_47_53⟩,
    ⟨seed5_47_59,scan5_47_59⟩,
    ⟨seed5_47_61,scan5_47_61⟩,
    ⟨seed5_47_67,scan5_47_67⟩,
    ⟨seed5_47_71,scan5_47_71⟩,
    ⟨seed5_47_73,scan5_47_73⟩,
    ⟨seed5_47_79,scan5_47_79⟩,
    ⟨seed5_47_83,scan5_47_83⟩,
    ⟨seed5_47_89,scan5_47_89⟩,
    ⟨seed5_47_97,scan5_47_97⟩,
    ⟨seed5_47_101,scan5_47_101⟩,
    ⟨seed5_47_103,scan5_47_103⟩,
    ⟨seed5_47_107,scan5_47_107⟩,
    ⟨seed5_47_109,scan5_47_109⟩,
    ⟨seed5_47_113,scan5_47_113⟩,
    ⟨seed5_53_59,scan5_53_59⟩,
    ⟨seed5_53_61,scan5_53_61⟩,
    ⟨seed5_53_67,scan5_53_67⟩,
    ⟨seed5_53_71,scan5_53_71⟩,
    ⟨seed5_53_73,scan5_53_73⟩,
    ⟨seed5_53_79,scan5_53_79⟩,
    ⟨seed5_53_83,scan5_53_83⟩,
    ⟨seed5_53_89,scan5_53_89⟩,
    ⟨seed5_53_97,scan5_53_97⟩,
    ⟨seed5_53_101,scan5_53_101⟩,
    ⟨seed5_53_103,scan5_53_103⟩,
    ⟨seed5_53_107,scan5_53_107⟩,
    ⟨seed5_53_109,scan5_53_109⟩,
    ⟨seed5_53_113,scan5_53_113⟩,
    ⟨seed5_59_61,scan5_59_61⟩,
    ⟨seed5_59_67,scan5_59_67⟩,
    ⟨seed5_59_71,scan5_59_71⟩,
    ⟨seed5_59_73,scan5_59_73⟩,
    ⟨seed5_59_79,scan5_59_79⟩,
    ⟨seed5_59_83,scan5_59_83⟩,
    ⟨seed5_59_89,scan5_59_89⟩,
    ⟨seed5_59_97,scan5_59_97⟩,
    ⟨seed5_59_101,scan5_59_101⟩,
    ⟨seed5_59_103,scan5_59_103⟩,
    ⟨seed5_59_107,scan5_59_107⟩,
    ⟨seed5_59_109,scan5_59_109⟩,
    ⟨seed5_61_67,scan5_61_67⟩,
    ⟨seed5_61_71,scan5_61_71⟩,
    ⟨seed5_61_73,scan5_61_73⟩,
    ⟨seed5_61_79,scan5_61_79⟩,
    ⟨seed5_61_83,scan5_61_83⟩,
    ⟨seed5_61_89,scan5_61_89⟩,
    ⟨seed5_61_97,scan5_61_97⟩,
    ⟨seed5_61_101,scan5_61_101⟩,
    ⟨seed5_61_103,scan5_61_103⟩,
    ⟨seed5_61_107,scan5_61_107⟩,
    ⟨seed5_61_109,scan5_61_109⟩,
    ⟨seed5_67_71,scan5_67_71⟩,
    ⟨seed5_67_73,scan5_67_73⟩,
    ⟨seed5_67_79,scan5_67_79⟩,
    ⟨seed5_67_83,scan5_67_83⟩,
    ⟨seed5_67_89,scan5_67_89⟩,
    ⟨seed5_67_97,scan5_67_97⟩,
    ⟨seed5_67_101,scan5_67_101⟩,
    ⟨seed5_67_103,scan5_67_103⟩,
    ⟨seed5_67_107,scan5_67_107⟩,
    ⟨seed5_71_73,scan5_71_73⟩,
    ⟨seed5_71_79,scan5_71_79⟩,
    ⟨seed5_71_83,scan5_71_83⟩,
    ⟨seed5_71_89,scan5_71_89⟩,
    ⟨seed5_71_97,scan5_71_97⟩,
    ⟨seed5_71_101,scan5_71_101⟩,
    ⟨seed5_71_103,scan5_71_103⟩,
    ⟨seed5_73_79,scan5_73_79⟩,
    ⟨seed5_73_83,scan5_73_83⟩,
    ⟨seed5_73_89,scan5_73_89⟩,
    ⟨seed5_73_97,scan5_73_97⟩,
    ⟨seed5_73_101,scan5_73_101⟩,
    ⟨seed5_73_103,scan5_73_103⟩,
    ⟨seed5_79_83,scan5_79_83⟩,
    ⟨seed5_79_89,scan5_79_89⟩,
    ⟨seed5_79_97,scan5_79_97⟩,
    ⟨seed5_79_101,scan5_79_101⟩,
    ⟨seed5_79_103,scan5_79_103⟩,
    ⟨seed5_83_89,scan5_83_89⟩,
    ⟨seed5_83_97,scan5_83_97⟩,
    ⟨seed5_83_101,scan5_83_101⟩,
    ⟨seed5_89_97,scan5_89_97⟩,
    ⟨seed5_89_101,scan5_89_101⟩,
    ⟨seed7_31_37,scan7_31_37⟩,
    ⟨seed7_31_41,scan7_31_41⟩,
    ⟨seed7_31_43,scan7_31_43⟩,
    ⟨seed7_31_47,scan7_31_47⟩,
    ⟨seed7_31_53,scan7_31_53⟩,
    ⟨seed7_31_59,scan7_31_59⟩,
    ⟨seed7_31_61,scan7_31_61⟩,
    ⟨seed7_37_41,scan7_37_41⟩,
    ⟨seed7_37_43,scan7_37_43⟩,
    ⟨seed7_37_47,scan7_37_47⟩,
    ⟨seed7_37_53,scan7_37_53⟩,
    ⟨seed7_37_59,scan7_37_59⟩,
    ⟨seed7_37_61,scan7_37_61⟩,
    ⟨seed7_41_43,scan7_41_43⟩,
    ⟨seed7_41_47,scan7_41_47⟩,
    ⟨seed7_41_53,scan7_41_53⟩,
    ⟨seed7_41_59,scan7_41_59⟩,
    ⟨seed7_43_47,scan7_43_47⟩,
    ⟨seed7_43_53,scan7_43_53⟩,
    ⟨seed7_43_59,scan7_43_59⟩,
    ⟨seed7_47_53,scan7_47_53⟩,
    ⟨seed11_17_19,scan11_17_19⟩,
    ⟨seed11_17_23,scan11_17_23⟩,
    ⟨seed11_17_29,scan11_17_29⟩,
    ⟨seed11_17_31,scan11_17_31⟩,
    ⟨seed11_17_37,scan11_17_37⟩,
    ⟨seed11_17_41,scan11_17_41⟩,
    ⟨seed11_17_43,scan11_17_43⟩,
    ⟨seed11_17_47,scan11_17_47⟩,
    ⟨seed11_23_29,scan11_23_29⟩,
    ⟨seed11_23_31,scan11_23_31⟩,
    ⟨seed11_23_37,scan11_23_37⟩,
    ⟨seed11_23_41,scan11_23_41⟩,
    ⟨seed11_23_43,scan11_23_43⟩,
    ⟨seed11_29_31,scan11_29_31⟩,
    ⟨seed11_29_37,scan11_29_37⟩,
    ⟨seed11_29_41,scan11_29_41⟩,
    ⟨seed11_31_37,scan11_31_37⟩,
    ⟨seed11_31_41,scan11_31_41⟩,
    ⟨seed11_37_41,scan11_37_41⟩,
    ⟨seed13_17_19,scan13_17_19⟩,
    ⟨seed13_17_23,scan13_17_23⟩,
    ⟨seed13_17_29,scan13_17_29⟩,
    ⟨seed13_17_31,scan13_17_31⟩,
    ⟨seed13_17_37,scan13_17_37⟩,
    ⟨seed13_17_41,scan13_17_41⟩,
    ⟨seed13_17_43,scan13_17_43⟩,
    ⟨seed13_19_23,scan13_19_23⟩,
    ⟨seed13_19_29,scan13_19_29⟩,
    ⟨seed13_19_31,scan13_19_31⟩,
    ⟨seed13_19_37,scan13_19_37⟩,
    ⟨seed13_19_41,scan13_19_41⟩,
    ⟨seed13_19_43,scan13_19_43⟩,
    ⟨seed13_23_29,scan13_23_29⟩,
    ⟨seed13_23_31,scan13_23_31⟩,
    ⟨seed13_23_37,scan13_23_37⟩,
    ⟨seed13_23_41,scan13_23_41⟩,
    ⟨seed13_29_31,scan13_29_31⟩,
    ⟨seed13_29_37,scan13_29_37⟩,
    ⟨seed13_29_41,scan13_29_41⟩,
    ⟨seed13_31_37,scan13_31_37⟩,
    ⟨seed13_31_41,scan13_31_41⟩,
    ⟨seed17_19_23,scan17_19_23⟩,
    ⟨seed17_19_29,scan17_19_29⟩,
    ⟨seed17_19_31,scan17_19_31⟩,
    ⟨seed17_19_37,scan17_19_37⟩,
    ⟨seed17_19_41,scan17_19_41⟩,
    ⟨seed17_23_29,scan17_23_29⟩,
    ⟨seed17_23_31,scan17_23_31⟩,
    ⟨seed17_23_37,scan17_23_37⟩,
    ⟨seed17_29_31,scan17_29_31⟩,
    ⟨seed17_29_37,scan17_29_37⟩,
    ⟨seed19_23_29,scan19_23_29⟩,
    ⟨seed19_23_31,scan19_23_31⟩,
    ⟨seed19_23_37,scan19_23_37⟩,
    ⟨seed19_29_31,scan19_29_31⟩,
    ⟨seed23_29_31,scan23_29_31⟩, by simp⟩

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

end OMA.CubicRepeated

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro b q j exp3 hb hq _hq3 _cop largest _n bound odd abundant primitive _three many
  intro _E _P _D _r _R _G _hd _hr _eq _lo _hi _gap _dvd _pos _cover
  exact OMA.CubicRepeated.filtered abundant (OMA.CubicRepeated.represent OMA.CubicRepeated.verified
    b q j hb hq largest exp3 bound odd abundant primitive many)

