import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @para1lel
-- H1 := ∀ b q j : ℕ, b.factorization 3 ≤ 1 → ¬ 5 ∣ b → 7 ∣ b →     1 < b → q.Prime → 3 ≤ q → b.Coprime q →     (∀ p ∈ b.primeFactors, p < q) →     let n := b*q^(j+2)     n < 10^21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →     5 < n.primeFactors.card →     let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)     let P := ∑ d ∈ b.properDivisors, (d : ℤ)     let D := (b : ℤ)-P     let r := (2*P)%D     let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x     let G : ℤ := Nat.gcd (sigma 1 b) (2*b)     0 < D → 0 < r → (q : ℤ) = (2*P)/D+2 →     r*(q:ℤ)^(j+1) < 2*P+D → 2*P+D < r*(q:ℤ)^(j+2) →     (¬ ∃ s ⊆ b.divisors, (∑ d ∈ s, (d : ℤ)) = E) →     G ∣ E → 0 < E →     (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2*g+1)*(2*L+8*g+8) ≤ P →       (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →       (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →       E < L ∧ G < L) →     ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E

/- Coordinate estimates adapt the high-valuation branches and AndrewRegnier's
   PR #15985. In this branch the power of 3 is exactly 3, and deficiency
   after removing one copy of the repeated largest prime bounds the excess
   by n/4. Euler products and the size limit restrict the first three primes
   p,q,r after 7 to 154 triples. For each, cover a quarter of 21*p*q*r with
   subset sums outside a list of gaps. Residue shifts lift that interval to
   larger exponents and additional primes. For any surviving gap z and
   prefix m, the suffix y must satisfy σ(m) ∣ 2*m*y+z. Bound its first
   prime from both sides and check the final prime power separately. -/
namespace OMA.ThreeSevenRep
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

def bootstrap : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    decide (140000000 ≤ m ∨ 2*m ≤ s) ||
    (decide (13365 ≤ m ∧ s+96 ≤ 2*m ∧ (4200000 ≤ m ∨ s+480 ≤ 2*m)) &&
     (List.range (140000000/m+1-b)).all fun j =>
       let t := b+j
       !(rough t) || powers t 140000000 m s (bootstrap i (t+2)))

def scan (C : Case) :=
  let cap := (10^21-1)/(C.r^2)+1
  let zs := C.gaps.filter (fun z => z%4 == 2)
  powers 7 cap 3 4 fun m s =>
  powers C.p cap m s fun m s =>
  powers C.q cap m s fun m s =>
  powers C.r cap m s fun m s =>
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
    (h : m<140000000) : 13365 ≤ m ∧ s+96≤2*m ∧ (4200000 ≤ m ∨ s+480 ≤ 2*m) := by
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
def Case.base (C : Case) := 21*C.p*C.q*C.r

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
  lower : 11 ≤ C.p ∧ 13 ≤ C.q ∧ 17 ≤ C.r
  small : ∀ z ∈ C.gaps, z ≤ 310
  safe : ∀ z ∈ C.gaps, ∀ p ∈ [7,C.p,C.q,C.r], 4*((z+9)*p) ≤ C.base
  tiny : ∀ z ∈ C.gaps, z < 11*(C.r+2)
  sparse : ∀ z ∈ C.gaps, ∃ i ∈ List.range 10, z+i ∉ C.gaps
  seed : Scaled C C.base
  bank : ∃ B, ∀ p ∈ [7,C.p,C.q,C.r], bankOK B C.base p

private def seedCheck (C : Case) (g k n last : ℕ) (L D : List ℕ) : Prop :=
  (11 ≤ C.p ∧ 13 ≤ C.q ∧ 17 ≤ C.r) ∧ g ≤ 310 ∧ (∀ z ∈ C.gaps, z ≤ g) ∧
  (∀ z ∈ C.gaps, ∀ p ∈ [7,C.p,C.q,C.r], 4*((z+9)*p) ≤ C.base) ∧
  (∀ z ∈ C.gaps, z < 11*(C.r+2)) ∧ (∀ z ∈ C.gaps, ∃ i ∈ List.range 10, z+i ∉ C.gaps) ∧
  L.Nodup ∧ (∀ d ∈ L, d ∣ C.base ∧ d < C.base ∧ d ≤ last) ∧
  (List.range (k+1)).all (fun z => decide (z ∈ C.gaps) || possible L z) = true ∧
  grow g C.base n k last D = true ∧ C.base ≤ 4*n ∧
  ∀ p ∈ [7,C.p,C.q,C.r], bankOK ((L++D).take 11) C.base p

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
    (mem : p ∈ [7,C.p,C.q,C.r]) : Reserve C C.base p := by
  intro z le
  have low : 1215*p ≤ C.base := by
    have pl := hm.lower.1
    obtain ⟨ql,rl⟩ := hm.lower.2
    unfold Case.base
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    have a := Nat.mul_le_mul pl ql
    have b := Nat.mul_le_mul pl rl
    have c := Nat.mul_le_mul ql rl
    have d := Nat.mul_le_mul a rl
    rcases mem with rfl|rfl|rfl|rfl <;> nlinarith
  have ub : 303≤z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  obtain ⟨B,bb⟩ := hm.bank
  obtain ⟨nd,facts,sh⟩ := bb p mem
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
    (hp : p.Prime) (size : 4*((a+10)*p) ≤ B) (nd : ¬p ∣ B)
    (tiny : ∀ z ∈ C.gaps, z < a*p) : Reserve C B p := by
  intro z le
  have ub : a+10 ≤ z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  obtain ⟨i,ii,out⟩ : ∃ i ∈ List.range 10, z/p-(a+9)+i ∉ C.gaps := by
    by_cases h : z/p-(a+9) ∈ C.gaps
    · exact hm.sparse _ h
    · exact ⟨0,by decide,h⟩
  have := List.mem_range.mp ii
  have vmin := Nat.mul_le_mul_right p (show a≤a+9-i by omega)
  have vmax := Nat.mul_le_mul_right p (show a+9-i≤a+9 by omega)
  have rem := Nat.mod_lt z hp.pos
  obtain ⟨n,hi,cov⟩ := sc
  have sz : a*p+10*p ≤ n := by rw [add_mul] at size;omega
  rw [add_mul] at vmax
  obtain ⟨T,sub,eq⟩ := cov (z%p+(a+9-i)*p) (by omega) (fun h => by have := tiny _ h;omega)
  refine ⟨a+9-i,by omega,?_,T,sub,?_,eq⟩
  · rwa [show z/p-(a+9-i)=z/p-(a+9)+i by omega]
  · exact fun d hd dv => nd (dv.trans (Nat.mem_properDivisors.mp (sub hd)).1)

private theorem large_reserve {C : Case} {p B : ℕ} (hm : Seeded C) (sc : Scaled C B)
    (hp : p.Prime) (pl : C.r+2≤p) (size : 13365 ≤ B ∧ 48*p ≤ B) (nd : ¬p ∣ B) : Reserve C B p := by
  by_cases h : 155 < p
  · exact reserve_at (a:=2) hm sc hp (by omega) nd (fun z hz => by have := hm.small z hz;omega)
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

def case11_13_17 : Case := ⟨11,13,17,[2, 5, 6, 9, 26]⟩
def case11_13_19 : Case := ⟨11,13,19,[2, 5, 6, 9]⟩
def case11_13_23 : Case := ⟨11,13,23,[2, 5, 6, 9]⟩
def case11_13_29 : Case := ⟨11,13,29,[2, 5, 6, 9, 26]⟩
def case11_13_31 : Case := ⟨11,13,31,[2, 5, 6, 9, 26, 30]⟩
def case11_13_37 : Case := ⟨11,13,37,[2, 5, 6, 9, 26, 30]⟩
def case11_13_41 : Case := ⟨11,13,41,[2, 5, 6, 9, 26, 30]⟩
def case11_13_43 : Case := ⟨11,13,43,[2, 5, 6, 9, 26, 30]⟩
def case11_13_47 : Case := ⟨11,13,47,[2, 5, 6, 9, 26, 30]⟩
def case11_13_53 : Case := ⟨11,13,53,[2, 5, 6, 9, 26, 30]⟩
def case11_13_59 : Case := ⟨11,13,59,[2, 5, 6, 9, 26, 30]⟩
def case11_13_61 : Case := ⟨11,13,61,[2, 5, 6, 9, 26, 30]⟩
def case11_13_67 : Case := ⟨11,13,67,[2, 5, 6, 9, 26, 30]⟩
def case11_13_71 : Case := ⟨11,13,71,[2, 5, 6, 9, 26, 30]⟩
def case11_13_73 : Case := ⟨11,13,73,[2, 5, 6, 9, 26, 30]⟩
def case11_13_79 : Case := ⟨11,13,79,[2, 5, 6, 9, 26, 30]⟩
def case11_13_83 : Case := ⟨11,13,83,[2, 5, 6, 9, 26, 30]⟩
def case11_17_19 : Case := ⟨11,17,19,[2, 5, 6, 9, 13, 16]⟩
def case11_17_23 : Case := ⟨11,17,23,[2, 5, 6, 9, 13, 16]⟩
def case11_17_29 : Case := ⟨11,17,29,[2, 5, 6, 9, 13, 16, 23, 26]⟩
def case11_17_31 : Case := ⟨11,17,31,[2, 5, 6, 9, 13, 16, 23, 26, 30]⟩
def case11_17_37 : Case := ⟨11,17,37,[2, 5, 6, 9, 13, 16, 23, 26, 30, 67]⟩
def case11_17_41 : Case := ⟨11,17,41,[2, 5, 6, 9, 13, 16, 23, 26, 30, 67]⟩
def case11_17_43 : Case := ⟨11,17,43,[2, 5, 6, 9, 13, 16, 23, 26, 30]⟩
def case11_17_47 : Case := ⟨11,17,47,[2, 5, 6, 9, 13, 16, 23, 26, 30]⟩
def case11_17_53 : Case := ⟨11,17,53,[2, 5, 6, 9, 13, 16, 23, 26, 30]⟩
def case11_17_59 : Case := ⟨11,17,59,[2, 5, 6, 9, 13, 16, 23, 26, 30]⟩
def case11_17_61 : Case := ⟨11,17,61,[2, 5, 6, 9, 13, 16, 23, 26, 30, 67]⟩
def case11_17_67 : Case := ⟨11,17,67,[2, 5, 6, 9, 13, 16, 23, 26, 30]⟩
def case11_17_71 : Case := ⟨11,17,71,[2, 5, 6, 9, 13, 16, 23, 26, 30, 67]⟩
def case11_17_73 : Case := ⟨11,17,73,[2, 5, 6, 9, 13, 16, 23, 26, 30, 67]⟩
def case11_19_23 : Case := ⟨11,19,23,[2, 5, 6, 9, 13, 16, 17]⟩
def case11_19_29 : Case := ⟨11,19,29,[2, 5, 6, 9, 13, 16, 17, 46]⟩
def case11_19_31 : Case := ⟨11,19,31,[2, 5, 6, 9, 13, 16, 17]⟩
def case11_19_37 : Case := ⟨11,19,37,[2, 5, 6, 9, 13, 16, 17, 46]⟩
def case11_19_41 : Case := ⟨11,19,41,[2, 5, 6, 9, 13, 16, 17, 46]⟩
def case11_19_43 : Case := ⟨11,19,43,[2, 5, 6, 9, 13, 16, 17, 49]⟩
def case11_19_47 : Case := ⟨11,19,47,[2, 5, 6, 9, 13, 16, 17, 46, 49]⟩
def case11_19_53 : Case := ⟨11,19,53,[2, 5, 6, 9, 13, 16, 17, 46, 49]⟩
def case11_19_59 : Case := ⟨11,19,59,[2, 5, 6, 9, 13, 16, 17, 46, 49]⟩
def case11_19_61 : Case := ⟨11,19,61,[2, 5, 6, 9, 13, 16, 17, 46, 49]⟩
def case11_19_67 : Case := ⟨11,19,67,[2, 5, 6, 9, 13, 16, 17, 46, 49]⟩
def case11_19_71 : Case := ⟨11,19,71,[2, 5, 6, 9, 13, 16, 17, 46, 49]⟩
def case11_23_29 : Case := ⟨11,23,29,[2, 5, 6, 9, 13, 16, 17, 20, 46, 49, 82]⟩
def case11_23_31 : Case := ⟨11,23,31,[2, 5, 6, 9, 13, 16, 17, 20]⟩
def case11_23_37 : Case := ⟨11,23,37,[2, 5, 6, 9, 13, 16, 17, 20, 46, 50, 53, 86]⟩
def case11_23_41 : Case := ⟨11,23,41,[2, 5, 6, 9, 13, 16, 17, 20, 46, 50]⟩
def case11_23_43 : Case := ⟨11,23,43,[2, 5, 6, 9, 13, 16, 17, 20, 49]⟩
def case11_23_47 : Case := ⟨11,23,47,[2, 5, 6, 9, 13, 16, 17, 20, 46, 49, 53]⟩
def case11_23_53 : Case := ⟨11,23,53,[2, 5, 6, 9, 13, 16, 17, 20, 46, 49, 50]⟩
def case11_23_59 : Case := ⟨11,23,59,[2, 5, 6, 9, 13, 16, 17, 20, 46, 49, 50, 53]⟩
def case11_23_61 : Case := ⟨11,23,61,[2, 5, 6, 9, 13, 16, 17, 20, 46, 49, 50, 53]⟩
def case11_29_31 : Case := ⟨11,29,31,[2, 5, 6, 9, 13, 16, 17, 20, 23, 26, 27]⟩
def case11_29_37 : Case := ⟨11,29,37,[2, 5, 6, 9, 13, 16, 17, 20, 23, 26, 27, 46]⟩
def case11_29_41 : Case := ⟨11,29,41,[2, 5, 6, 9, 13, 16, 17, 20, 23, 26, 27, 38, 46, 67, 79, 100]⟩
def case11_29_43 : Case := ⟨11,29,43,[2, 5, 6, 9, 13, 16, 17, 20, 23, 26, 27, 38, 49, 56, 59]⟩
def case11_29_47 : Case := ⟨11,29,47,[2, 5, 6, 9, 13, 16, 17, 20, 23, 26, 27, 38, 46, 49, 56, 67, 103]⟩
def case11_29_53 : Case := ⟨11,29,53,[2, 5, 6, 9, 13, 16, 17, 20, 23, 26, 27, 38, 46, 49, 59, 79]⟩
def case11_29_59 : Case := ⟨11,29,59,[2, 5, 6, 9, 13, 16, 17, 20, 23, 26, 27, 38, 46, 49, 56, 79, 82]⟩
def case11_31_37 : Case := ⟨11,31,37,[2, 5, 6, 9, 13, 16, 17, 20, 23, 26, 27, 30]⟩
def case11_31_41 : Case := ⟨11,31,41,[2, 5, 6, 9, 13, 16, 17, 20, 23, 26, 27, 30]⟩
def case11_31_43 : Case := ⟨11,31,43,[2, 5, 6, 9, 13, 16, 17, 20, 23, 26, 27, 30]⟩
def case11_31_47 : Case := ⟨11,31,47,[2, 5, 6, 9, 13, 16, 17, 20, 23, 26, 27, 30]⟩
def case11_31_53 : Case := ⟨11,31,53,[2, 5, 6, 9, 13, 16, 17, 20, 23, 26, 27, 30]⟩
def case11_37_41 : Case := ⟨11,37,41,[2, 5, 6, 9, 13, 16, 17, 20, 23, 26, 27, 30, 46, 50, 67, 104]⟩
def case11_37_43 : Case := ⟨11,37,43,[2, 5, 6, 9, 13, 16, 17, 20, 23, 26, 27, 30, 60, 63, 93]⟩
def case11_37_47 : Case := ⟨11,37,47,[2, 5, 6, 9, 13, 16, 17, 20, 23, 26, 27, 30, 46, 53, 60, 63, 67, 93, 97, 100, 107, 137, 248]⟩
def case11_37_53 : Case := ⟨11,37,53,[2, 5, 6, 9, 13, 16, 17, 20, 23, 26, 27, 30, 46, 50, 83]⟩
def case11_41_43 : Case := ⟨11,41,43,[2, 5, 6, 9, 13, 16, 17, 20, 23, 26, 27, 30, 38]⟩
def case11_41_47 : Case := ⟨11,41,47,[2, 5, 6, 9, 13, 16, 17, 20, 23, 26, 27, 30, 38, 46, 67, 97]⟩
def case11_41_53 : Case := ⟨11,41,53,[2, 5, 6, 9, 13, 16, 17, 20, 23, 26, 27, 30, 38, 46, 50, 79]⟩
def case11_43_47 : Case := ⟨11,43,47,[2, 5, 6, 9, 13, 16, 17, 20, 23, 26, 27, 30, 38, 49, 56, 60, 63, 70, 103]⟩
def case11_43_53 : Case := ⟨11,43,53,[2, 5, 6, 9, 13, 16, 17, 20, 23, 26, 27, 30, 38, 49, 59, 70]⟩
def case11_47_53 : Case := ⟨11,47,53,[2, 5, 6, 9, 13, 16, 17, 20, 23, 26, 27, 30, 38, 46, 49, 70]⟩
def case13_17_19 : Case := ⟨13,17,19,[2, 5, 6, 9, 12, 15]⟩
def case13_17_23 : Case := ⟨13,17,23,[2, 5, 6, 9, 12, 15, 19]⟩
def case13_17_29 : Case := ⟨13,17,29,[2, 5, 6, 9, 12, 15, 19, 26]⟩
def case13_17_31 : Case := ⟨13,17,31,[2, 5, 6, 9, 12, 15, 19, 26, 36]⟩
def case13_17_37 : Case := ⟨13,17,37,[2, 5, 6, 9, 12, 15, 19, 26, 36]⟩
def case13_17_41 : Case := ⟨13,17,41,[2, 5, 6, 9, 12, 15, 19, 26, 36]⟩
def case13_17_43 : Case := ⟨13,17,43,[2, 5, 6, 9, 12, 15, 19, 26, 36]⟩
def case13_17_47 : Case := ⟨13,17,47,[2, 5, 6, 9, 12, 15, 19, 26, 36]⟩
def case13_17_53 : Case := ⟨13,17,53,[2, 5, 6, 9, 12, 15, 19, 26, 36]⟩
def case13_17_59 : Case := ⟨13,17,59,[2, 5, 6, 9, 12, 15, 19, 26, 36]⟩
def case13_17_61 : Case := ⟨13,17,61,[2, 5, 6, 9, 12, 15, 19, 26, 36]⟩
def case13_19_23 : Case := ⟨13,19,23,[2, 5, 6, 9, 12, 15, 18]⟩
def case13_19_29 : Case := ⟨13,19,29,[2, 5, 6, 9, 12, 15, 18]⟩
def case13_19_31 : Case := ⟨13,19,31,[2, 5, 6, 9, 12, 15, 18]⟩
def case13_19_37 : Case := ⟨13,19,37,[2, 5, 6, 9, 12, 15, 18]⟩
def case13_19_41 : Case := ⟨13,19,41,[2, 5, 6, 9, 12, 15, 18]⟩
def case13_19_43 : Case := ⟨13,19,43,[2, 5, 6, 9, 12, 15, 18]⟩
def case13_19_47 : Case := ⟨13,19,47,[2, 5, 6, 9, 12, 15, 18]⟩
def case13_19_53 : Case := ⟨13,19,53,[2, 5, 6, 9, 12, 15, 18]⟩
def case13_19_59 : Case := ⟨13,19,59,[2, 5, 6, 9, 12, 15, 18]⟩
def case13_19_61 : Case := ⟨13,19,61,[2, 5, 6, 9, 12, 15, 18]⟩
def case13_23_29 : Case := ⟨13,23,29,[2, 5, 6, 9, 12, 15, 18, 19]⟩
def case13_23_31 : Case := ⟨13,23,31,[2, 5, 6, 9, 12, 15, 18, 19]⟩
def case13_23_37 : Case := ⟨13,23,37,[2, 5, 6, 9, 12, 15, 18, 19]⟩
def case13_23_41 : Case := ⟨13,23,41,[2, 5, 6, 9, 12, 15, 18, 19]⟩
def case13_23_43 : Case := ⟨13,23,43,[2, 5, 6, 9, 12, 15, 18, 19]⟩
def case13_23_47 : Case := ⟨13,23,47,[2, 5, 6, 9, 12, 15, 18, 19]⟩
def case13_23_53 : Case := ⟨13,23,53,[2, 5, 6, 9, 12, 15, 18, 19]⟩
def case13_29_31 : Case := ⟨13,29,31,[2, 5, 6, 9, 12, 15, 18, 19, 26, 27]⟩
def case13_29_37 : Case := ⟨13,29,37,[2, 5, 6, 9, 12, 15, 18, 19, 26, 27]⟩
def case13_29_41 : Case := ⟨13,29,41,[2, 5, 6, 9, 12, 15, 18, 19, 26, 27]⟩
def case13_29_43 : Case := ⟨13,29,43,[2, 5, 6, 9, 12, 15, 18, 19, 26, 27, 48]⟩
def case13_29_47 : Case := ⟨13,29,47,[2, 5, 6, 9, 12, 15, 18, 19, 26, 27, 65]⟩
def case13_31_37 : Case := ⟨13,31,37,[2, 5, 6, 9, 12, 15, 18, 19, 26, 27, 30, 33, 36]⟩
def case13_31_41 : Case := ⟨13,31,41,[2, 5, 6, 9, 12, 15, 18, 19, 26, 27, 30, 33, 36]⟩
def case13_31_43 : Case := ⟨13,31,43,[2, 5, 6, 9, 12, 15, 18, 19, 26, 27, 30, 33, 36, 58, 79]⟩
def case13_31_47 : Case := ⟨13,31,47,[2, 5, 6, 9, 12, 15, 18, 19, 26, 27, 30, 33, 36]⟩
def case13_37_41 : Case := ⟨13,37,41,[2, 5, 6, 9, 12, 15, 18, 19, 26, 27, 30, 33, 36]⟩
def case13_37_43 : Case := ⟨13,37,43,[2, 5, 6, 9, 12, 15, 18, 19, 26, 27, 30, 33, 36]⟩
def case13_37_47 : Case := ⟨13,37,47,[2, 5, 6, 9, 12, 15, 18, 19, 26, 27, 30, 33, 36]⟩
def case13_41_43 : Case := ⟨13,41,43,[2, 5, 6, 9, 12, 15, 18, 19, 26, 27, 30, 33, 36]⟩
def case13_41_47 : Case := ⟨13,41,47,[2, 5, 6, 9, 12, 15, 18, 19, 26, 27, 30, 33, 36]⟩
def case13_43_47 : Case := ⟨13,43,47,[2, 5, 6, 9, 12, 15, 18, 19, 26, 27, 30, 33, 36]⟩
def case17_19_23 : Case := ⟨17,19,23,[2, 5, 6, 9, 12, 13, 14, 15, 16, 35, 56]⟩
def case17_19_29 : Case := ⟨17,19,29,[2, 5, 6, 9, 12, 13, 14, 15, 16, 34, 35, 63]⟩
def case17_19_31 : Case := ⟨17,19,31,[2, 5, 6, 9, 12, 13, 14, 15, 16, 33, 66]⟩
def case17_19_37 : Case := ⟨17,19,37,[2, 5, 6, 9, 12, 13, 14, 15, 16, 33, 34, 35, 53]⟩
def case17_19_41 : Case := ⟨17,19,41,[2, 5, 6, 9, 12, 13, 14, 15, 16, 33, 34, 35, 53, 56]⟩
def case17_19_43 : Case := ⟨17,19,43,[2, 5, 6, 9, 12, 13, 14, 15, 16, 33, 34, 35, 56]⟩
def case17_19_47 : Case := ⟨17,19,47,[2, 5, 6, 9, 12, 13, 14, 15, 16, 33, 34, 35, 53, 56, 63, 110, 113]⟩
def case17_23_29 : Case := ⟨17,23,29,[2, 5, 6, 9, 12, 13, 14, 15, 16, 19, 35, 66]⟩
def case17_23_31 : Case := ⟨17,23,31,[2, 5, 6, 9, 12, 13, 14, 15, 16, 19, 36, 37, 66, 67, 88]⟩
def case17_23_37 : Case := ⟨17,23,37,[2, 5, 6, 9, 12, 13, 14, 15, 16, 19, 35, 36, 53, 56, 104, 125]⟩
def case17_23_41 : Case := ⟨17,23,41,[2, 5, 6, 9, 12, 13, 14, 15, 16, 19, 35, 36, 37, 53, 56, 57, 60, 104, 176]⟩
def case17_23_43 : Case := ⟨17,23,43,[2, 5, 6, 9, 12, 13, 14, 15, 16, 19, 35, 36, 37, 56, 57]⟩
def case17_23_47 : Case := ⟨17,23,47,[2, 5, 6, 9, 12, 13, 14, 15, 16, 19, 35, 36, 37, 53, 56, 60, 63, 66, 104, 135]⟩
def case17_29_31 : Case := ⟨17,29,31,[2, 5, 6, 9, 12, 13, 14, 15, 16, 19, 23, 26, 43, 44, 65, 66]⟩
def case17_29_37 : Case := ⟨17,29,37,[2, 5, 6, 9, 12, 13, 14, 15, 16, 19, 23, 26, 34, 35, 43, 63, 103]⟩
def case17_29_41 : Case := ⟨17,29,41,[2, 5, 6, 9, 12, 13, 14, 15, 16, 19, 23, 26, 34, 35, 43, 64, 85, 106]⟩
def case17_29_43 : Case := ⟨17,29,43,[2, 5, 6, 9, 12, 13, 14, 15, 16, 19, 23, 26, 34, 35, 66, 86, 106]⟩
def case17_31_37 : Case := ⟨17,31,37,[2, 5, 6, 9, 12, 13, 14, 15, 16, 19, 23, 26, 30, 33, 36, 43, 50, 67, 74, 81, 84, 87]⟩
def case17_31_41 : Case := ⟨17,31,41,[2, 5, 6, 9, 12, 13, 14, 15, 16, 19, 23, 26, 30, 33, 36, 37, 40, 43, 47, 50, 57, 64, 67, 74, 81, 84, 88, 91, 98, 105, 108]⟩
def case17_31_43 : Case := ⟨17,31,43,[2, 5, 6, 9, 12, 13, 14, 15, 16, 19, 23, 26, 30, 33, 36, 37, 40, 57, 66, 87, 108, 159]⟩
def case17_37_41 : Case := ⟨17,37,41,[2, 5, 6, 9, 12, 13, 14, 15, 16, 19, 23, 26, 30, 33, 34, 35, 36, 43, 50, 53, 56, 60, 67, 74, 77, 84, 94, 101, 104, 125]⟩
def case19_23_29 : Case := ⟨19,23,29,[2, 5, 6, 9, 12, 13, 14, 15, 16, 17, 18, 35, 38]⟩
def case19_23_31 : Case := ⟨19,23,31,[2, 5, 6, 9, 12, 13, 14, 15, 16, 17, 18, 36, 37]⟩
def case19_23_37 : Case := ⟨19,23,37,[2, 5, 6, 9, 12, 13, 14, 15, 16, 17, 18, 35, 36, 39, 75]⟩
def case19_23_41 : Case := ⟨19,23,41,[2, 5, 6, 9, 12, 13, 14, 15, 16, 17, 18, 35, 36, 37, 38, 39, 56, 59]⟩
def case19_23_43 : Case := ⟨19,23,43,[2, 5, 6, 9, 12, 13, 14, 15, 16, 17, 18, 35, 36, 37, 38, 39, 56, 59]⟩
def case19_29_31 : Case := ⟨19,29,31,[2, 5, 6, 9, 12, 13, 14, 15, 16, 17, 18, 45, 46, 66, 102]⟩
def case19_29_37 : Case := ⟨19,29,37,[2, 5, 6, 9, 12, 13, 14, 15, 16, 17, 18, 34, 35, 42, 46, 71, 75, 99, 103]⟩
def case19_29_41 : Case := ⟨19,29,41,[2, 5, 6, 9, 12, 13, 14, 15, 16, 17, 18, 34, 35, 38, 46, 75, 103]⟩
def case19_29_43 : Case := ⟨19,29,43,[2, 5, 6, 9, 12, 13, 14, 15, 16, 17, 18, 34, 35, 38, 42, 45]⟩
def case19_31_37 : Case := ⟨19,31,37,[2, 5, 6, 9, 12, 13, 14, 15, 16, 17, 18, 33, 36, 46, 49, 70, 73, 106]⟩
def case19_31_41 : Case := ⟨19,31,41,[2, 5, 6, 9, 12, 13, 14, 15, 16, 17, 18, 33, 36, 37, 46, 90]⟩
def case19_37_41 : Case := ⟨19,37,41,[2, 5, 6, 9, 12, 13, 14, 15, 16, 17, 18, 33, 34, 35, 36, 39, 46, 53, 54, 55, 74, 75, 90, 93, 96]⟩
def case23_29_31 : Case := ⟨23,29,31,[2, 5, 6, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 43, 46, 49, 66]⟩
def case23_29_37 : Case := ⟨23,29,37,[2, 5, 6, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 35, 42, 43, 46, 49, 75, 78, 86, 104]⟩
def case23_31_37 : Case := ⟨23,31,37,[2, 5, 6, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 36, 43, 46, 49, 50, 74, 87, 105]⟩
def case29_31_37 : Case := ⟨29,31,37,[2, 5, 6, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 26, 27, 43, 46, 49, 80, 83, 86, 102, 106, 110, 113]⟩
def casesList := [case11_13_17, case11_13_19, case11_13_23, case11_13_29, case11_13_31, case11_13_37, case11_13_41, case11_13_43, case11_13_47, case11_13_53, case11_13_59, case11_13_61, case11_13_67, case11_13_71, case11_13_73, case11_13_79, case11_13_83, case11_17_19, case11_17_23, case11_17_29, case11_17_31, case11_17_37, case11_17_41, case11_17_43, case11_17_47, case11_17_53, case11_17_59, case11_17_61, case11_17_67, case11_17_71, case11_17_73, case11_19_23, case11_19_29, case11_19_31, case11_19_37, case11_19_41, case11_19_43, case11_19_47, case11_19_53, case11_19_59, case11_19_61, case11_19_67, case11_19_71, case11_23_29, case11_23_31, case11_23_37, case11_23_41, case11_23_43, case11_23_47, case11_23_53, case11_23_59, case11_23_61, case11_29_31, case11_29_37, case11_29_41, case11_29_43, case11_29_47, case11_29_53, case11_29_59, case11_31_37, case11_31_41, case11_31_43, case11_31_47, case11_31_53, case11_37_41, case11_37_43, case11_37_47, case11_37_53, case11_41_43, case11_41_47, case11_41_53, case11_43_47, case11_43_53, case11_47_53, case13_17_19, case13_17_23, case13_17_29, case13_17_31, case13_17_37, case13_17_41, case13_17_43, case13_17_47, case13_17_53, case13_17_59, case13_17_61, case13_19_23, case13_19_29, case13_19_31, case13_19_37, case13_19_41, case13_19_43, case13_19_47, case13_19_53, case13_19_59, case13_19_61, case13_23_29, case13_23_31, case13_23_37, case13_23_41, case13_23_43, case13_23_47, case13_23_53, case13_29_31, case13_29_37, case13_29_41, case13_29_43, case13_29_47, case13_31_37, case13_31_41, case13_31_43, case13_31_47, case13_37_41, case13_37_43, case13_37_47, case13_41_43, case13_41_47, case13_43_47, case17_19_23, case17_19_29, case17_19_31, case17_19_37, case17_19_41, case17_19_43, case17_19_47, case17_23_29, case17_23_31, case17_23_37, case17_23_41, case17_23_43, case17_23_47, case17_29_31, case17_29_37, case17_29_41, case17_29_43, case17_31_37, case17_31_41, case17_31_43, case17_37_41, case19_23_29, case19_23_31, case19_23_37, case19_23_41, case19_23_43, case19_29_31, case19_29_37, case19_29_41, case19_29_43, case19_31_37, case19_31_41, case19_37_41, case23_29_31, case23_29_37, case23_31_37, case29_31_37]

theorem width {m s t e b i : ℕ} {xs : Coordinates}
    (ok : m<140000000 → bootstrap i b m s = true) (df : s < 2*m)
    (fit : TailFits b ((t,e)::xs)) (rep : LastRepeated ((t,e)::xs))
    (len : xs.length+1≤12) (nlt : m*number ((t,e)::xs)<10^21)
    (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs)) : 13365 ≤ m ∧ 48*t ≤ m := by
  have tp := fit.2.2.1.pos
  have minpow := power_min fit rep
  have slope' := next_bound fit df ab
  have low : 13365 ≤ m := by
    by_cases h : m < 140000000
    · exact (bootstrap_bound (ok h) df h).1
    omega
  refine ⟨low,?_⟩
  by_contra! bad
  have h : m<140000000 := by
    by_contra! big
    have t2 := (Nat.pow_le_pow_right tp (by omega : 2≤xs.length+2)).trans minpow
    have x := Nat.mul_le_mul big ((Nat.pow_le_pow_left (big.trans bad.le) 2).trans
      (show (48*t)^2 ≤ 48^2*number ((t,e)::xs) by rw [mul_pow];exact Nat.mul_le_mul_left _ t2))
    nlinarith only [x,nlt]
  obtain ⟨_,a,w⟩ := bootstrap_bound (ok h) df h
  have short : xs.length=0 := by
    by_contra! pos
    have h' : m<4200000 := by
      by_contra! big
      have t3 := (Nat.pow_le_pow_right tp (by omega : 3≤xs.length+2)).trans minpow
      have x := Nat.mul_le_mul big ((Nat.pow_le_pow_left (big.trans bad.le) 3).trans
        (show (48*t)^3 ≤ 48^3*number ((t,e)::xs) by rw [mul_pow];exact Nat.mul_le_mul_left _ t3))
      nlinarith only [x,nlt]
    have len5 : xs.length+1 ≤ 5 := by
      by_contra! far
      have t7 := (Nat.pow_le_pow_right tp (by omega : 7≤xs.length+2)).trans minpow
      have big : 13365*279^7 ≤ m*number ((t,e)::xs) := Nat.mul_le_mul low
        ((Nat.pow_le_pow_left (by omega : 279≤t) 7).trans t7)
      exact (by decide : ¬13365*279^7 < 10^21) (big.trans_lt nlt)
    have d : 480≤2*m-s := by omega
    nlinarith only [slope',bad,Nat.mul_le_mul_right t d, Nat.mul_le_mul_left (2*m) len5]
  rw [short] at slope'
  nlinarith only [slope',bad,Nat.mul_le_mul_right t (show 96≤2*m-s by omega)]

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


def possibleTriple (a b c d : ℕ) := ∃ l ∈ List.range 13, 1 ≤ l ∧
    7*a*b*c*tailMinimum d l ≤ 333333333333333333333 ∧
    3*(6*((a-1)*((b-1)*((c-1)*tailDen d l)))) < 2*(7*(a*(b*(c*tailNum d l))))

instance (a b c d : ℕ) : Decidable (possibleTriple a b c d) := by unfold possibleTriple; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem window {p q r h i j k : ℕ} {xs : Coordinates}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (ep : 0 < h) (ip : 0 < i) (jp : 0 < j) (kp : 0 < k)
    (rep : LastRepeated xs) (len : 1 ≤ xs.length) (lu : xs.length < 13)
    (pos : 0 < number ((7,h)::(p,i)::(q,j)::(r,k)::xs))
    (cap : number ((7,h)::(p,i)::(q,j)::(r,k)::xs) ≤ 333333333333333333333)
    (hi : 3*number ((7,h)::(p,i)::(q,j)::(r,k)::xs) < 2*divisorSum ((7,h)::(p,i)::(q,j)::(r,k)::xs))
    {a b c d : ℕ} (ap : 1 < a) (aq : 1 < b) (ar : 1 < c) (ad : 1 < d)
    (pl : a ≤ p) (ql : b ≤ q) (rl : c ≤ r) (fit : TailFits d xs) : possibleTriple a b c d := by
  refine ⟨xs.length,List.mem_range.mpr lu,len,?_,?_⟩
  · change 7^h*(p^i*(q^j*(r^k*number xs))) ≤ _ at cap
    simp only [←mul_assoc] at cap
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.le_self_pow ep.ne' 7) (pl.trans (Nat.le_self_pow ip.ne' _)))
      (ql.trans (Nat.le_self_pow jp.ne' _))) (rl.trans (Nat.le_self_pow kp.ne' _)))
      (tailMinimum_le_number fit rep)) cap
  let ys := (7,h)::(p,i)::(q,j)::(r,k)::xs
  have low : (3:ℚ)/2 < (divisorSum ys:ℚ)/number ys := by
    rw [div_lt_div_iff₀ (by norm_num) (by exact_mod_cast pos)]
    exact_mod_cast (by rw [mul_comm _ 2];exact hi : 3*number ys < divisorSum ys*2)
  rw [← coordinate_index_eq] at low
  have limR := mul_le_mul ((index_le_limitingIndex (e:=k) rp.one_lt).trans (limitingIndex_antitone ar rl))
    (tail_prod_upper ad fit) (coordinate_prod_nonneg xs) (limitingIndex_nonneg ar)
  have limQ := mul_le_mul ((index_le_limitingIndex (e:=j) qp.one_lt).trans (limitingIndex_antitone aq ql))
    limR (coordinate_prod_nonneg ((r,k)::xs)) (limitingIndex_nonneg aq)
  have limP := mul_le_mul ((index_le_limitingIndex (e:=i) pp.one_lt).trans (limitingIndex_antitone ap pl))
    limQ (coordinate_prod_nonneg ((q,j)::(r,k)::xs)) (limitingIndex_nonneg ap)
  have lim := mul_le_mul (index_le_limitingIndex (p:=7) (e:=h) (by decide))
    limP (coordinate_prod_nonneg ((p,i)::(q,j)::(r,k)::xs)) (limitingIndex_nonneg (by decide : 1<7))
  have bound := lt_of_lt_of_le low lim
  rw [tailUpper_eq ad] at bound
  have hp : 0 < (6:ℚ)*(↑(a-1)*(↑(b-1)*(↑(c-1)*↑(tailDen d xs.length)))) := by
    exact_mod_cast Nat.mul_pos (by decide : 0<6) (Nat.mul_pos (by omega : 0<a-1)
      (Nat.mul_pos (by omega : 0<b-1) (Nat.mul_pos (by omega : 0<c-1) (tailDen_pos ad xs.length))))
  have ub : (3:ℚ)/2 < (7*(↑a*(↑b*(↑c*↑(tailNum d xs.length)))))/
      (6*(↑(a-1)*(↑(b-1)*(↑(c-1)*↑(tailDen d xs.length))))) := by
    simpa only [limitingIndex,Nat.cast_sub (by omega : 1≤a),Nat.cast_sub (by omega : 1≤b),
      Nat.cast_sub (by omega : 1≤c),Nat.cast_one,Nat.cast_ofNat,show (7:ℚ)-1=6 by norm_num,
      div_mul_div_comm] using bound
  rw [div_lt_div_iff₀ (by norm_num) hp,mul_comm _ (2:ℚ)] at ub
  exact_mod_cast ub

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem candidates : ∀ p ∈ List.range 34, 11 ≤ p → p.Prime →
    ∀ q ∈ List.range 51, p+2 ≤ q → q.Prime →
    ∀ r ∈ List.range 87, q+2 ≤ r → r.Prime → possibleTriple p q r (r+2) →
      ∃ C ∈ casesList, p=C.p ∧ q=C.q ∧ r=C.r := by decide +kernel

theorem chooseCase {p q r : ℕ} (pl : 11 ≤ p) (pp : p.Prime) (pq : p+2 ≤ q) (qp : q.Prime)
    (qr : q+2 ≤ r) (rp : r.Prime)
    (poss : ∀ a b c d : ℕ, 1<a → 1<b → 1<c → 1<d → a ≤ p → b ≤ q → c ≤ r → d ≤ r+2 → possibleTriple a b c d) :
    ∃ C ∈ casesList, p=C.p ∧ q=C.q ∧ r=C.r := by
  have pu : p < 34 := by
    by_contra! bad
    exact (by decide +kernel : ¬possibleTriple 34 36 38 40)
      (poss 34 36 38 40 (by decide) (by decide) (by decide) (by decide) bad (by omega) (by omega) (by omega))
  have qu : q < 51 := by
    by_contra! bad
    exact (by decide +kernel : ¬possibleTriple 11 51 53 55)
      (poss 11 51 53 55 (by decide) (by decide) (by decide) (by decide) pl bad (by omega) (by omega))
  have ru : r < 87 := by
    by_contra! bad
    exact (by decide +kernel : ¬possibleTriple 11 13 87 89)
      (poss 11 13 87 89 (by decide) (by decide) (by decide) (by decide) pl (by omega) bad (by omega))
  exact candidates p (List.mem_range.mpr pu) pl pp q (List.mem_range.mpr qu) pq qp r
    (List.mem_range.mpr ru) qr rp
    (poss p q r _ (by omega) (by omega) (by omega) (by omega) le_rfl le_rfl le_rfl le_rfl)

theorem first_lift {C : Case} {a i j k : ℕ} (hm : Seeded C) (pp : C.p.Prime) (qp : C.q.Prime)
    (rp : C.r.Prime) (ap : 0 < a) (ip : 0 < i) (jp : 0 < j) (kp : 0 < k) :
    Scaled C (3*7^a*C.p^i*C.q^j*C.r^k) := by
  have bp : 0<C.base := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) pp.pos) qp.pos) rp.pos
  have sf := lift_powers (dvd_refl _) bp hm.seed (by decide : Nat.Prime 7)
    (small_reserve hm (by decide) (by simp)) (a-1)
  have sp := lift_powers (dvd_mul_right C.base (7^(a-1))) (Nat.mul_pos bp (by positivity)) sf pp
    (small_reserve hm pp (by simp)) (i-1)
  have sq := lift_powers (dvd_mul_of_dvd_left (dvd_mul_right C.base (7^(a-1))) _)
    (Nat.mul_pos (Nat.mul_pos bp (by positivity)) (pow_pos pp.pos _)) sp qp
    (small_reserve hm qp (by simp)) (j-1)
  have sr := lift_powers (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right C.base (7^(a-1))) _) _)
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos bp (by positivity)) (pow_pos pp.pos _)) (pow_pos qp.pos _)) sq rp
    (small_reserve hm rp (by simp)) (k-1)
  have e7 : 7^a=7*7^(a-1) := by rw [←pow_succ',show a-1+1=a by omega]
  have ep : C.p^i=C.p*C.p^(i-1) := by rw [←pow_succ',show i-1+1=i by omega]
  have eq : C.q^j=C.q*C.q^(j-1) := by rw [←pow_succ',show j-1+1=j by omega]
  have er : C.r^k=C.r*C.r^(k-1) := by rw [←pow_succ',show k-1+1=k by omega]
  rw [e7,ep,eq,er]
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

set_option maxHeartbeats 1200000 in
theorem scan_extract {C : Case} {a i j k : ℕ} (hm : Seeded C) (ok : scan C = true)
    (ap : 0 < a) (ip : 0 < i) (jp : 0 < j) (kp : 0 < k)
    (lt : 3*7^a*C.p^i*C.q^j*C.r^k*C.r^2 < 10^21) :
    let m := 3*7^a*C.p^i*C.q^j*C.r^k
    let s := 4*powerSum 7 a*powerSum C.p i*powerSum C.q j*powerSum C.r k
    ¬ (12 ≤ (2*m-s)*(C.r+2)/(2*m) ∨ 10^21 ≤ m*(C.r+2)^((2*m-s)*(C.r+2)/(2*m)+2)) →
    bootstrap 5 (C.r+2) m s = true ∧
    ∀ z ∈ C.gaps, z%4=2 → Nat.gcd (2*m) s ∣ z → walk z 12 (C.r+2) m s = true := by
  intro m s safe
  obtain ⟨pl,ql,rl⟩ := hm.lower
  have rpow : 0<C.r^2 := by positivity
  have cap : (10^21-1)/C.r^2+1≤10^21 := by have := Nat.div_le_self (10^21-1) (C.r^2);omega
  have small : 3*7^a*C.p^i*C.q^j*C.r^k < (10^21-1)/C.r^2+1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le rpow).mpr (by omega))
  have s3 := (Nat.le_mul_of_pos_right _ (show 0<C.r^k by positivity)).trans_lt small
  have s2 := (Nat.le_mul_of_pos_right _ (show 0<C.q^j by positivity)).trans_lt s3
  have s1 := (Nat.le_mul_of_pos_right _ (show 0<C.p^i by positivity)).trans_lt s2
  have a₁ := powers_sound (by decide) ap (by decide) cap s1 ok
  have a₂ := powers_sound (by omega) ip (by positivity) cap s2 a₁
  have a₃ := powers_sound (by omega) jp (by positivity) cap s3 a₂
  have a₄ := powers_sound (by omega) kp (by positivity) cap small a₃
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at a₄
  have v := a₄.resolve_left safe
  refine ⟨v.1,?_⟩
  intro z hz mod4 dvd
  have x := List.all_eq_true.mp v.2 z (List.mem_filter.mpr ⟨hz,by simp [mod4]⟩)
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
    (pq : C.p+2 ≤ C.q) (qr : C.q+2 ≤ C.r) (ap : 0 < a) (ip : 0 < i) (jp : 0 < j) (kp : 0 < k)
    (fit : TailFits (C.r+2) ((t,e)::xs)) (rep : LastRepeated ((t,e)::xs))
    (lu : xs.length+1 ≤ 12) (zp : 0<z) (odd : Odd (3*7^a*C.p^i*C.q^j*C.r^k*number ((t,e)::xs))) :
    let m := 3*7^a*C.p^i*C.q^j*C.r^k
    let s := 4*powerSum 7 a*powerSum C.p i*powerSum C.q j*powerSum C.r k
    let n := m*number ((t,e)::xs)
    n<10^21 → (∀ d∈n.properDivisors,d.Deficient) → s*divisorSum ((t,e)::xs)=2*n+z →
    4*z ≤ n → ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = z := by
  intro m s n lt prim eq half
  obtain ⟨pl,ql,rl⟩ := hm.lower
  have mp : 0 < m := by dsimp only [m];positivity
  have inv : Prefix (C.r+2) m s := by
    have h : Prefix 5 3 4 := by
      constructor
      · decide
      · intro t tp td
        exact (Nat.le_of_dvd (by decide) td).trans_lt (by decide)
    have h₇ := h.extend (j:=a) (by decide : 5≤7) (by decide)
    exact (((h₇.extend (j:=i) (by omega) pp).extend (j:=j) pq qp).extend (j:=k) qr rp)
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
    have h : 51051 ≤ m := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (by decide : 3≤3) (Nat.le_self_pow ap.ne' 7))
      (pl.trans (Nat.le_self_pow ip.ne' _))) (ql.trans (Nat.le_self_pow jp.ne' _)))
      (rl.trans (Nat.le_self_pow kp.ne' _))
    omega
  obtain ⟨u,uh,cov⟩ := scale_tail hm init mp inv le_rfl fit rep lu enough (fun _ => boot) lt ab prim
  apply cov z (by have h : n ≤ 4*u := uh;omega)
  intro gap
  have sz : z < s := by
    have h : 68068 ≤ s := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (by decide : 4≤4) ((Nat.le_self_pow ap.ne' 7).trans (pow_le_sum _ _)))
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
  have mod4 : z%4=2 := by
    have h : 4 ∣ s := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _
    obtain ⟨v,hv⟩ := dvd_mul_of_dvd_left h (divisorSum ((t,e)::xs))
    obtain ⟨u,hu⟩ : Odd n := odd
    omega
  exact walk_sound (checks z gap mod4 gd) (by omega) mp sz zp fit rep lu lu lt eq
set_option maxHeartbeats 1600000 in
theorem select_case (certificate : ∀ C ∈ casesList, Seeded C ∧ scan C = true)
    {n p q r t a i j k e : ℕ} {xs : Coordinates}
    (hn : n<10^21) (odd : Odd n) (ha : n.Abundant) (prim : ∀ d∈n.properDivisors,d.Deficient)
    (coords : primeCoordinates n=(3,1)::(7,a)::(p,i)::(q,j)::(r,k)::(t,e)::xs)
    (fit : TailFits 5 ((7,a)::(p,i)::(q,j)::(r,k)::(t,e)::xs)) (rep : LastRepeated ((t,e)::xs))
    (half : 4*((∑ d∈n.divisors,d)-2*n) ≤ n) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors,d) - 2*n := by
  let ys := (7,a)::(p,i)::(q,j)::(r,k)::(t,e)::xs
  have ne : n=3*number ys := by
    have h := primeCoordinates_prod (n:=n) ha.pos.ne'
    change number (primeCoordinates n)=n at h
    rw [coords,number_cons] at h
    exact h.symm
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1,primeCoordinates_pairwise n⟩
  rw [coords] at valid
  have sv : (∑ d ∈ n.divisors,d)=4*divisorSum ys := by
    have h := divisorSum_eq valid
    change 4*divisorSum ys=(∑ d∈(3*number ys).divisors,d) at h
    rw [←ne] at h
    exact h.symm
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have positive : 0 < number ys := by have := ha.pos;omega
  have cap : number ys ≤ 333333333333333333333 := by norm_num at hn;omega
  have high : 3*number ys < 2*divisorSum ys := by omega
  have lu : xs.length+1 < 13 := by
    by_contra! bad
    have ub := tailMinimum_le_number fit rep
    have ld : 17≤((7,a)::(p,i)::(q,j)::(r,k)::(t,e)::xs).length := by simp only [List.length_cons];omega
    have h := (tailMinimum_mono_length (by decide : 1≤5) ld).trans (ub.trans cap)
    exact (by decide +kernel : ¬ tailMinimum 5 17≤333333333333333333333) h
  obtain ⟨_,_,_,_,ap,pl,_,pp,po,ip,pq,_,qp,_,jp,qr,_,rp,_,kp,tl⟩ := fit
  have p11 : 11≤p := by
    have ne9 : p≠9 := by rintro rfl;exact (by decide : ¬ Nat.Prime 9) pp
    obtain ⟨w,hw⟩ := po
    omega
  have poss : ∀ b c d f : ℕ, 1<b → 1<c → 1<d → 1<f → b ≤ p → c ≤ q → d ≤ r → f ≤ r+2 → possibleTriple b c d f := by
    intro b c d f hb hc hd hf bp cq dr ft
    exact window (xs:=(t,e)::xs) pp qp rp ap ip jp kp rep (by simp) lu positive cap high hb hc hd hf
      bp cq dr ⟨ft.trans tl.1,tl.2⟩
  obtain ⟨C,mem,rfl,rfl,rfl⟩ := chooseCase p11 pp pq qp qr rp poss
  obtain ⟨hm,hc⟩ := certificate C mem
  let z := (∑ d ∈ n.divisors,d) - 2*n
  have zp : 0<z := Nat.sub_pos_of_lt ab
  have eq : (∑ d ∈ n.divisors,d) = 2*n+z := (Nat.add_sub_of_le ab.le).symm
  have nform : n=3*7^a*C.p^i*C.q^j*C.r^k*number ((t,e)::xs) := by
    simpa only [ys,number_cons,mul_assoc] using ne
  have h := apply_case hm hc pp qp rp pq qr ap ip jp kp tl rep (by omega) zp (by rwa [←nform])
  dsimp only at h
  rw [←nform] at h
  exact h hn prim (by rw [←eq,sv];simp only [ys,divisorSum,List.map_cons,List.prod_cons,mul_assoc]) half

set_option maxHeartbeats 2000000 in
theorem represent (certificate : ∀ C ∈ casesList, Seeded C ∧ scan C = true)
    (b q j : ℕ) (hb : 1<b) (hq : q.Prime)
    (largest : ∀ p∈b.primeFactors,p<q) (exp3 : b.factorization 3≤1) (no5 : ¬ 5∣b)
    (seven : 7∣b) (cop : b.Coprime q) (three : 3∣b*q^(j+2))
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
  have q7 : 7<q := largest 7 (Nat.mem_primeFactors.mpr ⟨by decide,seven,bp⟩)
  have q3 : 3 < q := by omega
  have exp : n.factorization 3 = 1 := by
    have h := (Nat.prime_three.dvd_iff_one_le_factorization np.ne').mp three
    have hu : n.factorization 3 ≤ 1 := by
      dsimp [n]
      rw [Nat.factorization_mul bp (pow_ne_zero _ hq.ne_zero),Nat.factorization_pow,hq.factorization]
      simpa [q3.ne,q3.ne'] using exp3
    omega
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
  have sn : 7∣n := dvd_mul_of_dvd_left seven _
  have mem7 : (7,n.factorization 7)∈primeCoordinates n :=
    mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,sn,np.ne'⟩,rfl⟩
  obtain _|⟨⟨u,a⟩,xs⟩ := xs
  · simp at len
  have u7 : u=7 := by
    have hu := tail.1
    have nu : u≠5 := by
      rintro rfl
      have mem5 : (5,a)∈primeCoordinates n := by rw [coords];simp
      have dv := Nat.dvd_of_mem_primeFactors ((mem_primeCoordinates.mp mem5).1)
      have prime : Nat.Prime 5 := by decide
      rcases prime.dvd_mul.mp dv with d|d
      · exact no5 d
      · have := (Nat.prime_dvd_prime_iff_eq prime hq).mp (prime.dvd_of_dvd_pow d)
        omega
    have ge : 7≤u := by obtain ⟨v,hv⟩ := tail.2.2.2.1;omega
    rw [coords] at mem7
    rcases List.mem_cons.mp mem7 with bad|mem7
    · simp at bad
    rcases List.mem_cons.mp mem7 with h|h
    · exact (congrArg Prod.fst h).symm
    have lt : u < 7 := (List.pairwise_cons.mp sorted).1 _ h
    omega
  subst u
  obtain _|⟨⟨p,i⟩,xs⟩ := xs
  · simp at len
  obtain _|⟨⟨v,l⟩,xs⟩ := xs
  · simp at len
  obtain _|⟨⟨w,k⟩,xs⟩ := xs
  · simp at len
  obtain _|⟨⟨t,e⟩,ys⟩ := xs
  · simp at len
  rw [exp] at coords
  exact select_case certificate bound odd abundant primitive coords tail repeated
    (excess_quarter hb hq (by omega) cop primitive)

set_option maxHeartbeats 0 in
theorem seed11_13_17 : Seeded case11_13_17 :=
  start (g:=26) (k:=1238) (n:=12763) (last:=231)
    (L:=[1, 3, 7, 11, 13, 17, 21, 33, 39, 51, 77, 91, 119, 143, 187, 221, 231]) (D:=[273, 357, 429, 561, 663, 1001, 1309, 1547, 2431, 3003, 3927, 4641, 7293, 17017]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_13_17 : scan case11_13_17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_13_19 : Seeded case11_13_19 :=
  start (g:=9) (k:=1325) (n:=14265) (last:=247)
    (L:=[1, 3, 7, 11, 13, 19, 21, 33, 39, 57, 77, 91, 133, 143, 209, 231, 247]) (D:=[273, 399, 429, 627, 741, 1001, 1463, 1729, 2717, 3003, 4389, 5187, 8151, 19019]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_13_19 : scan case11_13_19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_13_23 : Seeded case11_13_23 :=
  start (g:=9) (k:=1439) (n:=17268) (last:=273)
    (L:=[1, 3, 7, 11, 13, 21, 23, 33, 39, 69, 77, 91, 143, 161, 231, 253, 273]) (D:=[299, 429, 483, 759, 897, 1001, 1771, 2093, 3003, 3289, 5313, 6279, 9867, 23023]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_13_23 : scan case11_13_23 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_13_29 : Seeded case11_13_29 :=
  start (g:=26) (k:=1235) (n:=21772) (last:=273)
    (L:=[1, 3, 7, 11, 13, 21, 29, 33, 39, 77, 87, 91, 143, 203, 231, 273]) (D:=[319, 377, 429, 609, 957, 1001, 1131, 2233, 2639, 3003, 4147, 6699, 7917, 12441, 29029]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_13_29 : scan case11_13_29 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_13_31 : Seeded case11_13_31 :=
  start (g:=30) (k:=1253) (n:=23274) (last:=273)
    (L:=[1, 3, 7, 11, 13, 21, 31, 33, 39, 77, 91, 93, 143, 217, 231, 273]) (D:=[341, 403, 429, 651, 1001, 1023, 1209, 2387, 2821, 3003, 4433, 7161, 8463, 13299, 31031]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_13_31 : scan case11_13_31 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_13_37 : Seeded case11_13_37 :=
  start (g:=30) (k:=1319) (n:=27778) (last:=273)
    (L:=[1, 3, 7, 11, 13, 21, 33, 37, 39, 77, 91, 111, 143, 231, 259, 273]) (D:=[407, 429, 481, 777, 1001, 1221, 1443, 2849, 3003, 3367, 5291, 8547, 10101, 15873, 37037]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_13_37 : scan case11_13_37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_13_41 : Seeded case11_13_41 :=
  start (g:=30) (k:=1363) (n:=30781) (last:=287)
    (L:=[1, 3, 7, 11, 13, 21, 33, 39, 41, 77, 91, 123, 143, 231, 273, 287]) (D:=[429, 451, 533, 861, 1001, 1353, 1599, 3003, 3157, 3731, 5863, 9471, 11193, 17589, 41041]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_13_41 : scan case11_13_41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_13_43 : Seeded case11_13_43 :=
  start (g:=30) (k:=1385) (n:=32283) (last:=301)
    (L:=[1, 3, 7, 11, 13, 21, 33, 39, 43, 77, 91, 129, 143, 231, 273, 301]) (D:=[429, 473, 559, 903, 1001, 1419, 1677, 3003, 3311, 3913, 6149, 9933, 11739, 18447, 43043]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_13_43 : scan case11_13_43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_13_47 : Seeded case11_13_47 :=
  start (g:=30) (k:=1429) (n:=35286) (last:=329)
    (L:=[1, 3, 7, 11, 13, 21, 33, 39, 47, 77, 91, 141, 143, 231, 273, 329]) (D:=[429, 517, 611, 987, 1001, 1551, 1833, 3003, 3619, 4277, 6721, 10857, 12831, 20163, 47047]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_13_47 : scan case11_13_47 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_13_53 : Seeded case11_13_53 :=
  start (g:=30) (k:=1495) (n:=39790) (last:=371)
    (L:=[1, 3, 7, 11, 13, 21, 33, 39, 53, 77, 91, 143, 159, 231, 273, 371]) (D:=[429, 583, 689, 1001, 1113, 1749, 2067, 3003, 4081, 4823, 7579, 12243, 14469, 22737, 53053]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_13_53 : scan case11_13_53 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_13_59 : Seeded case11_13_59 :=
  start (g:=30) (k:=1561) (n:=44295) (last:=413)
    (L:=[1, 3, 7, 11, 13, 21, 33, 39, 59, 77, 91, 143, 177, 231, 273, 413]) (D:=[429, 649, 767, 1001, 1239, 1947, 2301, 3003, 4543, 5369, 8437, 13629, 16107, 25311, 59059]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_13_59 : scan case11_13_59 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_13_61 : Seeded case11_13_61 :=
  start (g:=30) (k:=1583) (n:=45796) (last:=427)
    (L:=[1, 3, 7, 11, 13, 21, 33, 39, 61, 77, 91, 143, 183, 231, 273, 427]) (D:=[429, 671, 793, 1001, 1281, 2013, 2379, 3003, 4697, 5551, 8723, 14091, 16653, 26169, 61061]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_13_61 : scan case11_13_61 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_13_67 : Seeded case11_13_67 :=
  start (g:=30) (k:=1180) (n:=50301) (last:=273)
    (L:=[1, 3, 7, 11, 13, 21, 33, 39, 67, 77, 91, 143, 201, 231, 273]) (D:=[429, 469, 737, 871, 1001, 1407, 2211, 2613, 3003, 5159, 6097, 9581, 15477, 18291, 28743, 67067]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_13_67 : scan case11_13_67 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_13_71 : Seeded case11_13_71 :=
  start (g:=30) (k:=1196) (n:=53304) (last:=273)
    (L:=[1, 3, 7, 11, 13, 21, 33, 39, 71, 77, 91, 143, 213, 231, 273]) (D:=[429, 497, 781, 923, 1001, 1491, 2343, 2769, 3003, 5467, 6461, 10153, 16401, 19383, 30459, 71071]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_13_71 : scan case11_13_71 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_13_73 : Seeded case11_13_73 :=
  start (g:=30) (k:=1204) (n:=54805) (last:=273)
    (L:=[1, 3, 7, 11, 13, 21, 33, 39, 73, 77, 91, 143, 219, 231, 273]) (D:=[429, 511, 803, 949, 1001, 1533, 2409, 2847, 3003, 5621, 6643, 10439, 16863, 19929, 31317, 73073]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_13_73 : scan case11_13_73 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_13_79 : Seeded case11_13_79 :=
  start (g:=30) (k:=1228) (n:=59310) (last:=273)
    (L:=[1, 3, 7, 11, 13, 21, 33, 39, 77, 79, 91, 143, 231, 237, 273]) (D:=[429, 553, 869, 1001, 1027, 1659, 2607, 3003, 3081, 6083, 7189, 11297, 18249, 21567, 33891, 79079]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_13_79 : scan case11_13_79 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_13_83 : Seeded case11_13_83 :=
  start (g:=30) (k:=1244) (n:=62313) (last:=273)
    (L:=[1, 3, 7, 11, 13, 21, 33, 39, 77, 83, 91, 143, 231, 249, 273]) (D:=[429, 581, 913, 1001, 1079, 1743, 2739, 3003, 3237, 6391, 7553, 11869, 19173, 22659, 35607, 83083]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_13_83 : scan case11_13_83 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_17_19 : Seeded case11_17_19 :=
  start (g:=16) (k:=1482) (n:=18654) (last:=323)
    (L:=[1, 3, 7, 11, 17, 19, 21, 33, 51, 57, 77, 119, 133, 187, 209, 231, 323]) (D:=[357, 399, 561, 627, 969, 1309, 1463, 2261, 3553, 3927, 4389, 6783, 10659, 24871]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_17_19 : scan case11_17_19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_17_23 : Seeded case11_17_23 :=
  start (g:=16) (k:=1247) (n:=22581) (last:=253)
    (L:=[1, 3, 7, 11, 17, 21, 23, 33, 51, 69, 77, 119, 161, 187, 231, 253]) (D:=[357, 391, 483, 561, 759, 1173, 1309, 1771, 2737, 3927, 4301, 5313, 8211, 12903, 30107]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_17_23 : scan case11_17_23 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_17_29 : Seeded case11_17_29 :=
  start (g:=26) (k:=1369) (n:=28471) (last:=319)
    (L:=[1, 3, 7, 11, 17, 21, 29, 33, 51, 77, 87, 119, 187, 203, 231, 319]) (D:=[357, 493, 561, 609, 957, 1309, 1479, 2233, 3451, 3927, 5423, 6699, 10353, 16269, 37961]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_17_29 : scan case11_17_29 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_17_31 : Seeded case11_17_31 :=
  start (g:=30) (k:=1409) (n:=30435) (last:=341)
    (L:=[1, 3, 7, 11, 17, 21, 31, 33, 51, 77, 93, 119, 187, 217, 231, 341]) (D:=[357, 527, 561, 651, 1023, 1309, 1581, 2387, 3689, 3927, 5797, 7161, 11067, 17391, 40579]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_17_31 : scan case11_17_31 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_17_37 : Seeded case11_17_37 :=
  start (g:=67) (k:=1454) (n:=36325) (last:=357)
    (L:=[1, 3, 7, 11, 17, 21, 33, 37, 51, 77, 111, 119, 187, 231, 259, 357]) (D:=[407, 561, 629, 777, 1221, 1309, 1887, 2849, 3927, 4403, 6919, 8547, 13209, 20757, 48433]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_17_37 : scan case11_17_37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_17_41 : Seeded case11_17_41 :=
  start (g:=67) (k:=1141) (n:=40252) (last:=287)
    (L:=[1, 3, 7, 11, 17, 21, 33, 41, 51, 77, 119, 123, 187, 231, 287]) (D:=[357, 451, 561, 697, 861, 1309, 1353, 2091, 3157, 3927, 4879, 7667, 9471, 14637, 23001, 53669]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_17_41 : scan case11_17_41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_17_43 : Seeded case11_17_43 :=
  start (g:=30) (k:=1200) (n:=42216) (last:=301)
    (L:=[1, 3, 7, 11, 17, 21, 33, 43, 51, 77, 119, 129, 187, 231, 301]) (D:=[357, 473, 561, 731, 903, 1309, 1419, 2193, 3311, 3927, 5117, 8041, 9933, 15351, 24123, 56287]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_17_43 : scan case11_17_43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_17_47 : Seeded case11_17_47 :=
  start (g:=30) (k:=1244) (n:=46143) (last:=329)
    (L:=[1, 3, 7, 11, 17, 21, 33, 47, 51, 77, 119, 141, 187, 231, 329]) (D:=[357, 517, 561, 799, 987, 1309, 1551, 2397, 3619, 3927, 5593, 8789, 10857, 16779, 26367, 61523]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_17_47 : scan case11_17_47 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_17_53 : Seeded case11_17_53 :=
  start (g:=30) (k:=1296) (n:=52033) (last:=357)
    (L:=[1, 3, 7, 11, 17, 21, 33, 51, 53, 77, 119, 159, 187, 231, 357]) (D:=[371, 561, 583, 901, 1113, 1309, 1749, 2703, 3927, 4081, 6307, 9911, 12243, 18921, 29733, 69377]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_17_53 : scan case11_17_53 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_17_59 : Seeded case11_17_59 :=
  start (g:=30) (k:=1320) (n:=57924) (last:=357)
    (L:=[1, 3, 7, 11, 17, 21, 33, 51, 59, 77, 119, 177, 187, 231, 357]) (D:=[413, 561, 649, 1003, 1239, 1309, 1947, 3009, 3927, 4543, 7021, 11033, 13629, 21063, 33099, 77231]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_17_59 : scan case11_17_59 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_17_61 : Seeded case11_17_61 :=
  start (g:=67) (k:=1291) (n:=59887) (last:=357)
    (L:=[1, 3, 7, 11, 17, 21, 33, 51, 61, 77, 119, 183, 187, 231, 357]) (D:=[427, 561, 671, 1037, 1281, 1309, 2013, 3111, 3927, 4697, 7259, 11407, 14091, 21777, 34221, 79849]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_17_61 : scan case11_17_61 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_17_67 : Seeded case11_17_67 :=
  start (g:=30) (k:=1352) (n:=65778) (last:=357)
    (L:=[1, 3, 7, 11, 17, 21, 33, 51, 67, 77, 119, 187, 201, 231, 357]) (D:=[469, 561, 737, 1139, 1309, 1407, 2211, 3417, 3927, 5159, 7973, 12529, 15477, 23919, 37587, 87703]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_17_67 : scan case11_17_67 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_17_71 : Seeded case11_17_71 :=
  start (g:=67) (k:=1331) (n:=69705) (last:=357)
    (L:=[1, 3, 7, 11, 17, 21, 33, 51, 71, 77, 119, 187, 213, 231, 357]) (D:=[497, 561, 781, 1207, 1309, 1491, 2343, 3621, 3927, 5467, 8449, 13277, 16401, 25347, 39831, 92939]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_17_71 : scan case11_17_71 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_17_73 : Seeded case11_17_73 :=
  start (g:=67) (k:=1339) (n:=71668) (last:=357)
    (L:=[1, 3, 7, 11, 17, 21, 33, 51, 73, 77, 119, 187, 219, 231, 357]) (D:=[511, 561, 803, 1241, 1309, 1533, 2409, 3723, 3927, 5621, 8687, 13651, 16863, 26061, 40953, 95557]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_17_73 : scan case11_17_73 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_19_23 : Seeded case11_19_23 :=
  start (g:=17) (k:=1290) (n:=25237) (last:=253)
    (L:=[1, 3, 7, 11, 19, 21, 23, 33, 57, 69, 77, 133, 161, 209, 231, 253]) (D:=[399, 437, 483, 627, 759, 1311, 1463, 1771, 3059, 4389, 4807, 5313, 9177, 14421, 33649]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_19_23 : scan case11_19_23 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_19_29 : Seeded case11_19_29 :=
  start (g:=46) (k:=1393) (n:=31821) (last:=319)
    (L:=[1, 3, 7, 11, 19, 21, 29, 33, 57, 77, 87, 133, 203, 209, 231, 319]) (D:=[399, 551, 609, 627, 957, 1463, 1653, 2233, 3857, 4389, 6061, 6699, 11571, 18183, 42427]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_19_29 : scan case11_19_29 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_19_31 : Seeded case11_19_31 :=
  start (g:=17) (k:=1466) (n:=34015) (last:=341)
    (L:=[1, 3, 7, 11, 19, 21, 31, 33, 57, 77, 93, 133, 209, 217, 231, 341]) (D:=[399, 589, 627, 651, 1023, 1463, 1767, 2387, 4123, 4389, 6479, 7161, 12369, 19437, 45353]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_19_31 : scan case11_19_31 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_19_37 : Seeded case11_19_37 :=
  start (g:=46) (k:=1162) (n:=40599) (last:=259)
    (L:=[1, 3, 7, 11, 19, 21, 33, 37, 57, 77, 111, 133, 209, 231, 259]) (D:=[399, 407, 627, 703, 777, 1221, 1463, 2109, 2849, 4389, 4921, 7733, 8547, 14763, 23199, 54131]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_19_37 : scan case11_19_37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_19_41 : Seeded case11_19_41 :=
  start (g:=46) (k:=1206) (n:=44988) (last:=287)
    (L:=[1, 3, 7, 11, 19, 21, 33, 41, 57, 77, 123, 133, 209, 231, 287]) (D:=[399, 451, 627, 779, 861, 1353, 1463, 2337, 3157, 4389, 5453, 8569, 9471, 16359, 25707, 59983]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_19_41 : scan case11_19_41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_19_43 : Seeded case11_19_43 :=
  start (g:=49) (k:=1225) (n:=47182) (last:=301)
    (L:=[1, 3, 7, 11, 19, 21, 33, 43, 57, 77, 129, 133, 209, 231, 301]) (D:=[399, 473, 627, 817, 903, 1419, 1463, 2451, 3311, 4389, 5719, 8987, 9933, 17157, 26961, 62909]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_19_43 : scan case11_19_43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_19_47 : Seeded case11_19_47 :=
  start (g:=49) (k:=1269) (n:=51571) (last:=329)
    (L:=[1, 3, 7, 11, 19, 21, 33, 47, 57, 77, 133, 141, 209, 231, 329]) (D:=[399, 517, 627, 893, 987, 1463, 1551, 2679, 3619, 4389, 6251, 9823, 10857, 18753, 29469, 68761]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_19_47 : scan case11_19_47 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_19_53 : Seeded case11_19_53 :=
  start (g:=49) (k:=1335) (n:=58155) (last:=371)
    (L:=[1, 3, 7, 11, 19, 21, 33, 53, 57, 77, 133, 159, 209, 231, 371]) (D:=[399, 583, 627, 1007, 1113, 1463, 1749, 3021, 4081, 4389, 7049, 11077, 12243, 21147, 33231, 77539]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_19_53 : scan case11_19_53 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_19_59 : Seeded case11_19_59 :=
  start (g:=49) (k:=1387) (n:=64738) (last:=399)
    (L:=[1, 3, 7, 11, 19, 21, 33, 57, 59, 77, 133, 177, 209, 231, 399]) (D:=[413, 627, 649, 1121, 1239, 1463, 1947, 3363, 4389, 4543, 7847, 12331, 13629, 23541, 36993, 86317]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_19_59 : scan case11_19_59 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_19_61 : Seeded case11_19_61 :=
  start (g:=49) (k:=1395) (n:=66933) (last:=399)
    (L:=[1, 3, 7, 11, 19, 21, 33, 57, 61, 77, 133, 183, 209, 231, 399]) (D:=[427, 627, 671, 1159, 1281, 1463, 2013, 3477, 4389, 4697, 8113, 12749, 14091, 24339, 38247, 89243]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_19_61 : scan case11_19_61 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_19_67 : Seeded case11_19_67 :=
  start (g:=49) (k:=1419) (n:=73516) (last:=399)
    (L:=[1, 3, 7, 11, 19, 21, 33, 57, 67, 77, 133, 201, 209, 231, 399]) (D:=[469, 627, 737, 1273, 1407, 1463, 2211, 3819, 4389, 5159, 8911, 14003, 15477, 26733, 42009, 98021]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_19_67 : scan case11_19_67 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_19_71 : Seeded case11_19_71 :=
  start (g:=49) (k:=1435) (n:=77905) (last:=399)
    (L:=[1, 3, 7, 11, 19, 21, 33, 57, 71, 77, 133, 209, 213, 231, 399]) (D:=[497, 627, 781, 1349, 1463, 1491, 2343, 4047, 4389, 5467, 9443, 14839, 16401, 28329, 44517, 103873]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_19_71 : scan case11_19_71 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_23_29 : Seeded case11_23_29 :=
  start (g:=82) (k:=1126) (n:=38520) (last:=253)
    (L:=[1, 3, 7, 11, 21, 23, 29, 33, 69, 77, 87, 161, 203, 231, 253]) (D:=[319, 483, 609, 667, 759, 957, 1771, 2001, 2233, 4669, 5313, 6699, 7337, 14007, 22011, 51359]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_23_29 : scan case11_23_29 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_23_31 : Seeded case11_23_31 :=
  start (g:=20) (k:=1210) (n:=41176) (last:=253)
    (L:=[1, 3, 7, 11, 21, 23, 31, 33, 69, 77, 93, 161, 217, 231, 253]) (D:=[341, 483, 651, 713, 759, 1023, 1771, 2139, 2387, 4991, 5313, 7161, 7843, 14973, 23529, 54901]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_23_31 : scan case11_23_31 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_23_37 : Seeded case11_23_37 :=
  start (g:=86) (k:=1210) (n:=49146) (last:=259)
    (L:=[1, 3, 7, 11, 21, 23, 33, 37, 69, 77, 111, 161, 231, 253, 259]) (D:=[407, 483, 759, 777, 851, 1221, 1771, 2553, 2849, 5313, 5957, 8547, 9361, 17871, 28083, 65527]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_23_37 : scan case11_23_37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_23_41 : Seeded case11_23_41 :=
  start (g:=50) (k:=1290) (n:=54459) (last:=287)
    (L:=[1, 3, 7, 11, 21, 23, 33, 41, 69, 77, 123, 161, 231, 253, 287]) (D:=[451, 483, 759, 861, 943, 1353, 1771, 2829, 3157, 5313, 6601, 9471, 10373, 19803, 31119, 72611]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_23_41 : scan case11_23_41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_23_43 : Seeded case11_23_43 :=
  start (g:=49) (k:=1313) (n:=57115) (last:=301)
    (L:=[1, 3, 7, 11, 21, 23, 33, 43, 69, 77, 129, 161, 231, 253, 301]) (D:=[473, 483, 759, 903, 989, 1419, 1771, 2967, 3311, 5313, 6923, 9933, 10879, 20769, 32637, 76153]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_23_43 : scan case11_23_43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_23_47 : Seeded case11_23_47 :=
  start (g:=53) (k:=1353) (n:=62428) (last:=329)
    (L:=[1, 3, 7, 11, 21, 23, 33, 47, 69, 77, 141, 161, 231, 253, 329]) (D:=[483, 517, 759, 987, 1081, 1551, 1771, 3243, 3619, 5313, 7567, 10857, 11891, 22701, 35673, 83237]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_23_47 : scan case11_23_47 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_23_53 : Seeded case11_23_53 :=
  start (g:=50) (k:=1422) (n:=70398) (last:=371)
    (L:=[1, 3, 7, 11, 21, 23, 33, 53, 69, 77, 159, 161, 231, 253, 371]) (D:=[483, 583, 759, 1113, 1219, 1749, 1771, 3657, 4081, 5313, 8533, 12243, 13409, 25599, 40227, 93863]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_23_53 : scan case11_23_53 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_23_59 : Seeded case11_23_59 :=
  start (g:=53) (k:=1485) (n:=78367) (last:=413)
    (L:=[1, 3, 7, 11, 21, 23, 33, 59, 69, 77, 161, 177, 231, 253, 413]) (D:=[483, 649, 759, 1239, 1357, 1771, 1947, 4071, 4543, 5313, 9499, 13629, 14927, 28497, 44781, 104489]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_23_59 : scan case11_23_59 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_23_61 : Seeded case11_23_61 :=
  start (g:=53) (k:=1507) (n:=81024) (last:=427)
    (L:=[1, 3, 7, 11, 21, 23, 33, 61, 69, 77, 161, 183, 231, 253, 427]) (D:=[483, 671, 759, 1281, 1403, 1771, 2013, 4209, 4697, 5313, 9821, 14091, 15433, 29463, 46299, 108031]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_23_61 : scan case11_23_61 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_29_31 : Seeded case11_29_31 :=
  start (g:=27) (k:=1335) (n:=51918) (last:=319)
    (L:=[1, 3, 7, 11, 21, 29, 31, 33, 77, 87, 93, 203, 217, 231, 319]) (D:=[341, 609, 651, 899, 957, 1023, 2233, 2387, 2697, 6293, 6699, 7161, 9889, 18879, 29667, 69223]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_29_31 : scan case11_29_31 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_29_37 : Seeded case11_29_37 :=
  start (g:=46) (k:=1382) (n:=61966) (last:=319)
    (L:=[1, 3, 7, 11, 21, 29, 33, 37, 77, 87, 111, 203, 231, 259, 319]) (D:=[407, 609, 777, 957, 1073, 1221, 2233, 2849, 3219, 6699, 7511, 8547, 11803, 22533, 35409, 82621]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_29_37 : scan case11_29_37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_29_41 : Seeded case11_29_41 :=
  start (g:=100) (k:=1372) (n:=68665) (last:=319)
    (L:=[1, 3, 7, 11, 21, 29, 33, 41, 77, 87, 123, 203, 231, 287, 319]) (D:=[451, 609, 861, 957, 1189, 1353, 2233, 3157, 3567, 6699, 8323, 9471, 13079, 24969, 39237, 91553]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_29_41 : scan case11_29_41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_29_43 : Seeded case11_29_43 :=
  start (g:=59) (k:=1435) (n:=72015) (last:=319)
    (L:=[1, 3, 7, 11, 21, 29, 33, 43, 77, 87, 129, 203, 231, 301, 319]) (D:=[473, 609, 903, 957, 1247, 1419, 2233, 3311, 3741, 6699, 8729, 9933, 13717, 26187, 41151, 96019]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_29_43 : scan case11_29_43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_29_47 : Seeded case11_29_47 :=
  start (g:=103) (k:=1106) (n:=78714) (last:=319)
    (L:=[1, 3, 7, 11, 21, 29, 33, 47, 77, 87, 141, 203, 231, 319]) (D:=[329, 517, 609, 957, 987, 1363, 1551, 2233, 3619, 4089, 6699, 9541, 10857, 14993, 28623, 44979, 104951]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_29_47 : scan case11_29_47 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_29_53 : Seeded case11_29_53 :=
  start (g:=79) (k:=1154) (n:=88762) (last:=319)
    (L:=[1, 3, 7, 11, 21, 29, 33, 53, 77, 87, 159, 203, 231, 319]) (D:=[371, 583, 609, 957, 1113, 1537, 1749, 2233, 4081, 4611, 6699, 10759, 12243, 16907, 32277, 50721, 118349]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_29_53 : scan case11_29_53 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_29_59 : Seeded case11_29_59 :=
  start (g:=82) (k:=1175) (n:=98811) (last:=319)
    (L:=[1, 3, 7, 11, 21, 29, 33, 59, 77, 87, 177, 203, 231, 319]) (D:=[413, 609, 649, 957, 1239, 1711, 1947, 2233, 4543, 5133, 6699, 11977, 13629, 18821, 35931, 56463, 131747]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_29_59 : scan case11_29_59 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_31_37 : Seeded case11_31_37 :=
  start (g:=30) (k:=1442) (n:=66240) (last:=341)
    (L:=[1, 3, 7, 11, 21, 31, 33, 37, 77, 93, 111, 217, 231, 259, 341]) (D:=[407, 651, 777, 1023, 1147, 1221, 2387, 2849, 3441, 7161, 8029, 8547, 12617, 24087, 37851, 88319]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_31_37 : scan case11_31_37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_31_41 : Seeded case11_31_41 :=
  start (g:=30) (k:=1486) (n:=73401) (last:=341)
    (L:=[1, 3, 7, 11, 21, 31, 33, 41, 77, 93, 123, 217, 231, 287, 341]) (D:=[451, 651, 861, 1023, 1271, 1353, 2387, 3157, 3813, 7161, 8897, 9471, 13981, 26691, 41943, 97867]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_31_41 : scan case11_31_41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_31_43 : Seeded case11_31_43 :=
  start (g:=30) (k:=1508) (n:=76981) (last:=341)
    (L:=[1, 3, 7, 11, 21, 31, 33, 43, 77, 93, 129, 217, 231, 301, 341]) (D:=[473, 651, 903, 1023, 1333, 1419, 2387, 3311, 3999, 7161, 9331, 9933, 14663, 27993, 43989, 102641]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_31_43 : scan case11_31_43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_31_47 : Seeded case11_31_47 :=
  start (g:=30) (k:=1211) (n:=84142) (last:=329)
    (L:=[1, 3, 7, 11, 21, 31, 33, 47, 77, 93, 141, 217, 231, 329]) (D:=[341, 517, 651, 987, 1023, 1457, 1551, 2387, 3619, 4371, 7161, 10199, 10857, 16027, 30597, 48081, 112189]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_31_47 : scan case11_31_47 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_31_53 : Seeded case11_31_53 :=
  start (g:=30) (k:=1247) (n:=94884) (last:=341)
    (L:=[1, 3, 7, 11, 21, 31, 33, 53, 77, 93, 159, 217, 231, 341]) (D:=[371, 583, 651, 1023, 1113, 1643, 1749, 2387, 4081, 4929, 7161, 11501, 12243, 18073, 34503, 54219, 126511]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_31_53 : scan case11_31_53 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_37_41 : Seeded case11_37_41 :=
  start (g:=104) (k:=1137) (n:=87607) (last:=287)
    (L:=[1, 3, 7, 11, 21, 33, 37, 41, 77, 111, 123, 231, 259, 287]) (D:=[407, 451, 777, 861, 1221, 1353, 1517, 2849, 3157, 4551, 8547, 9471, 10619, 16687, 31857, 50061, 116809]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_37_41 : scan case11_37_41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_37_43 : Seeded case11_37_43 :=
  start (g:=93) (k:=1170) (n:=91881) (last:=301)
    (L:=[1, 3, 7, 11, 21, 33, 37, 43, 77, 111, 129, 231, 259, 301]) (D:=[407, 473, 777, 903, 1221, 1419, 1591, 2849, 3311, 4773, 8547, 9933, 11137, 17501, 33411, 52503, 122507]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_37_43 : scan case11_37_43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_37_47 : Seeded case11_37_47 :=
  start (g:=248) (k:=1059) (n:=100428) (last:=329)
    (L:=[1, 3, 7, 11, 21, 33, 37, 47, 77, 111, 141, 231, 259, 329]) (D:=[407, 517, 777, 987, 1221, 1551, 1739, 2849, 3619, 5217, 8547, 10857, 12173, 19129, 36519, 57387, 133903]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_37_47 : scan case11_37_47 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_37_53 : Seeded case11_37_53 :=
  start (g:=83) (k:=1290) (n:=113248) (last:=371)
    (L:=[1, 3, 7, 11, 21, 33, 37, 53, 77, 111, 159, 231, 259, 371]) (D:=[407, 583, 777, 1113, 1221, 1749, 1961, 2849, 4081, 5883, 8547, 12243, 13727, 21571, 41181, 64713, 150997]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_37_53 : scan case11_37_53 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_41_43 : Seeded case11_41_43 :=
  start (g:=38) (k:=1269) (n:=101814) (last:=301)
    (L:=[1, 3, 7, 11, 21, 33, 41, 43, 77, 123, 129, 231, 287, 301]) (D:=[451, 473, 861, 903, 1353, 1419, 1763, 3157, 3311, 5289, 9471, 9933, 12341, 19393, 37023, 58179, 135751]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_41_43 : scan case11_41_43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_41_47 : Seeded case11_41_47 :=
  start (g:=97) (k:=1254) (n:=111285) (last:=329)
    (L:=[1, 3, 7, 11, 21, 33, 41, 47, 77, 123, 141, 231, 287, 329]) (D:=[451, 517, 861, 987, 1353, 1551, 1927, 3157, 3619, 5781, 9471, 10857, 13489, 21197, 40467, 63591, 148379]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_41_47 : scan case11_41_47 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_41_53 : Seeded case11_41_53 :=
  start (g:=79) (k:=1338) (n:=125491) (last:=371)
    (L:=[1, 3, 7, 11, 21, 33, 41, 53, 77, 123, 159, 231, 287, 371]) (D:=[451, 583, 861, 1113, 1353, 1749, 2173, 3157, 4081, 6519, 9471, 12243, 15211, 23903, 45633, 71709, 167321]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_41_53 : scan case11_41_53 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_43_47 : Seeded case11_43_47 :=
  start (g:=103) (k:=1270) (n:=116713) (last:=329)
    (L:=[1, 3, 7, 11, 21, 33, 43, 47, 77, 129, 141, 231, 301, 329]) (D:=[473, 517, 903, 987, 1419, 1551, 2021, 3311, 3619, 6063, 9933, 10857, 14147, 22231, 42441, 66693, 155617]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_43_47 : scan case11_43_47 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_43_53 : Seeded case11_43_53 :=
  start (g:=70) (k:=1369) (n:=131613) (last:=371)
    (L:=[1, 3, 7, 11, 21, 33, 43, 53, 77, 129, 159, 231, 301, 371]) (D:=[473, 583, 903, 1113, 1419, 1749, 2279, 3311, 4081, 6837, 9933, 12243, 15953, 25069, 47859, 75207, 175483]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_43_53 : scan case11_43_53 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed11_47_53 : Seeded case11_47_53 :=
  start (g:=70) (k:=1413) (n:=143856) (last:=371)
    (L:=[1, 3, 7, 11, 21, 33, 47, 53, 77, 141, 159, 231, 329, 371]) (D:=[517, 583, 987, 1113, 1551, 1749, 2491, 3619, 4081, 7473, 10857, 12243, 17437, 27401, 52311, 82203, 191807]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan11_47_53 : scan case11_47_53 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_17_19 : Seeded case13_17_19 :=
  start (g:=15) (k:=1296) (n:=22045) (last:=273)
    (L:=[1, 3, 7, 13, 17, 19, 21, 39, 51, 57, 91, 119, 133, 221, 247, 273]) (D:=[323, 357, 399, 663, 741, 969, 1547, 1729, 2261, 4199, 4641, 5187, 6783, 12597, 29393]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_17_19 : scan case13_17_19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_17_23 : Seeded case13_17_23 :=
  start (g:=19) (k:=1388) (n:=26686) (last:=299)
    (L:=[1, 3, 7, 13, 17, 21, 23, 39, 51, 69, 91, 119, 161, 221, 273, 299]) (D:=[357, 391, 483, 663, 897, 1173, 1547, 2093, 2737, 4641, 5083, 6279, 8211, 15249, 35581]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_17_23 : scan case13_17_23 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_17_29 : Seeded case13_17_29 :=
  start (g:=26) (k:=1505) (n:=33648) (last:=357)
    (L:=[1, 3, 7, 13, 17, 21, 29, 39, 51, 87, 91, 119, 203, 221, 273, 357]) (D:=[377, 493, 609, 663, 1131, 1479, 1547, 2639, 3451, 4641, 6409, 7917, 10353, 19227, 44863]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_17_29 : scan case13_17_29 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_17_31 : Seeded case13_17_31 :=
  start (g:=36) (k:=1517) (n:=35968) (last:=357)
    (L:=[1, 3, 7, 13, 17, 21, 31, 39, 51, 91, 93, 119, 217, 221, 273, 357]) (D:=[403, 527, 651, 663, 1209, 1547, 1581, 2821, 3689, 4641, 6851, 8463, 11067, 20553, 47957]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_17_31 : scan case13_17_31 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_17_37 : Seeded case13_17_37 :=
  start (g:=36) (k:=1226) (n:=42930) (last:=273)
    (L:=[1, 3, 7, 13, 17, 21, 37, 39, 51, 91, 111, 119, 221, 259, 273]) (D:=[357, 481, 629, 663, 777, 1443, 1547, 1887, 3367, 4403, 4641, 8177, 10101, 13209, 24531, 57239]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_17_37 : scan case13_17_37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_17_41 : Seeded case13_17_41 :=
  start (g:=36) (k:=1270) (n:=47571) (last:=287)
    (L:=[1, 3, 7, 13, 17, 21, 39, 41, 51, 91, 119, 123, 221, 273, 287]) (D:=[357, 533, 663, 697, 861, 1547, 1599, 2091, 3731, 4641, 4879, 9061, 11193, 14637, 27183, 63427]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_17_41 : scan case13_17_41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_17_43 : Seeded case13_17_43 :=
  start (g:=36) (k:=1292) (n:=49891) (last:=301)
    (L:=[1, 3, 7, 13, 17, 21, 39, 43, 51, 91, 119, 129, 221, 273, 301]) (D:=[357, 559, 663, 731, 903, 1547, 1677, 2193, 3913, 4641, 5117, 9503, 11739, 15351, 28509, 66521]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_17_43 : scan case13_17_43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_17_47 : Seeded case13_17_47 :=
  start (g:=36) (k:=1336) (n:=54532) (last:=329)
    (L:=[1, 3, 7, 13, 17, 21, 39, 47, 51, 91, 119, 141, 221, 273, 329]) (D:=[357, 611, 663, 799, 987, 1547, 1833, 2397, 4277, 4641, 5593, 10387, 12831, 16779, 31161, 72709]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_17_47 : scan case13_17_47 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_17_53 : Seeded case13_17_53 :=
  start (g:=36) (k:=1388) (n:=61494) (last:=357)
    (L:=[1, 3, 7, 13, 17, 21, 39, 51, 53, 91, 119, 159, 221, 273, 357]) (D:=[371, 663, 689, 901, 1113, 1547, 2067, 2703, 4641, 4823, 6307, 11713, 14469, 18921, 35139, 81991]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_17_53 : scan case13_17_53 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_17_59 : Seeded case13_17_59 :=
  start (g:=36) (k:=1412) (n:=68455) (last:=357)
    (L:=[1, 3, 7, 13, 17, 21, 39, 51, 59, 91, 119, 177, 221, 273, 357]) (D:=[413, 663, 767, 1003, 1239, 1547, 2301, 3009, 4641, 5369, 7021, 13039, 16107, 21063, 39117, 91273]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_17_59 : scan case13_17_59 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_17_61 : Seeded case13_17_61 :=
  start (g:=36) (k:=1420) (n:=70776) (last:=357)
    (L:=[1, 3, 7, 13, 17, 21, 39, 51, 61, 91, 119, 183, 221, 273, 357]) (D:=[427, 663, 793, 1037, 1281, 1547, 2379, 3111, 4641, 5551, 7259, 13481, 16653, 21777, 40443, 94367]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_17_61 : scan case13_17_61 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_19_23 : Seeded case13_19_23 :=
  start (g:=18) (k:=1437) (n:=29826) (last:=299)
    (L:=[1, 3, 7, 13, 19, 21, 23, 39, 57, 69, 91, 133, 161, 247, 273, 299]) (D:=[399, 437, 483, 741, 897, 1311, 1729, 2093, 3059, 5187, 5681, 6279, 9177, 17043, 39767]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_19_23 : scan case13_19_23 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_19_29 : Seeded case13_19_29 :=
  start (g:=18) (k:=1204) (n:=37606) (last:=273)
    (L:=[1, 3, 7, 13, 19, 21, 29, 39, 57, 87, 91, 133, 203, 247, 273]) (D:=[377, 399, 551, 609, 741, 1131, 1653, 1729, 2639, 3857, 5187, 7163, 7917, 11571, 21489, 50141]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_19_29 : scan case13_19_29 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_19_31 : Seeded case13_19_31 :=
  start (g:=18) (k:=1226) (n:=40200) (last:=273)
    (L:=[1, 3, 7, 13, 19, 21, 31, 39, 57, 91, 93, 133, 217, 247, 273]) (D:=[399, 403, 589, 651, 741, 1209, 1729, 1767, 2821, 4123, 5187, 7657, 8463, 12369, 22971, 53599]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_19_31 : scan case13_19_31 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_19_37 : Seeded case13_19_37 :=
  start (g:=18) (k:=1292) (n:=47980) (last:=273)
    (L:=[1, 3, 7, 13, 19, 21, 37, 39, 57, 91, 111, 133, 247, 259, 273]) (D:=[399, 481, 703, 741, 777, 1443, 1729, 2109, 3367, 4921, 5187, 9139, 10101, 14763, 27417, 63973]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_19_37 : scan case13_19_37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_19_41 : Seeded case13_19_41 :=
  start (g:=18) (k:=1336) (n:=53167) (last:=287)
    (L:=[1, 3, 7, 13, 19, 21, 39, 41, 57, 91, 123, 133, 247, 273, 287]) (D:=[399, 533, 741, 779, 861, 1599, 1729, 2337, 3731, 5187, 5453, 10127, 11193, 16359, 30381, 70889]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_19_41 : scan case13_19_41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_19_43 : Seeded case13_19_43 :=
  start (g:=18) (k:=1358) (n:=55761) (last:=301)
    (L:=[1, 3, 7, 13, 19, 21, 39, 43, 57, 91, 129, 133, 247, 273, 301]) (D:=[399, 559, 741, 817, 903, 1677, 1729, 2451, 3913, 5187, 5719, 10621, 11739, 17157, 31863, 74347]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_19_43 : scan case13_19_43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_19_47 : Seeded case13_19_47 :=
  start (g:=18) (k:=1402) (n:=60948) (last:=329)
    (L:=[1, 3, 7, 13, 19, 21, 39, 47, 57, 91, 133, 141, 247, 273, 329]) (D:=[399, 611, 741, 893, 987, 1729, 1833, 2679, 4277, 5187, 6251, 11609, 12831, 18753, 34827, 81263]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_19_47 : scan case13_19_47 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_19_53 : Seeded case13_19_53 :=
  start (g:=18) (k:=1468) (n:=68728) (last:=371)
    (L:=[1, 3, 7, 13, 19, 21, 39, 53, 57, 91, 133, 159, 247, 273, 371]) (D:=[399, 689, 741, 1007, 1113, 1729, 2067, 3021, 4823, 5187, 7049, 13091, 14469, 21147, 39273, 91637]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_19_53 : scan case13_19_53 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_19_59 : Seeded case13_19_59 :=
  start (g:=18) (k:=1520) (n:=76509) (last:=399)
    (L:=[1, 3, 7, 13, 19, 21, 39, 57, 59, 91, 133, 177, 247, 273, 399]) (D:=[413, 741, 767, 1121, 1239, 1729, 2301, 3363, 5187, 5369, 7847, 14573, 16107, 23541, 43719, 102011]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_19_59 : scan case13_19_59 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_19_61 : Seeded case13_19_61 :=
  start (g:=18) (k:=1528) (n:=79102) (last:=399)
    (L:=[1, 3, 7, 13, 19, 21, 39, 57, 61, 91, 133, 183, 247, 273, 399]) (D:=[427, 741, 793, 1159, 1281, 1729, 2379, 3477, 5187, 5551, 8113, 15067, 16653, 24339, 45201, 105469]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_19_61 : scan case13_19_61 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_23_29 : Seeded case13_23_29 :=
  start (g:=19) (k:=1299) (n:=45523) (last:=299)
    (L:=[1, 3, 7, 13, 21, 23, 29, 39, 69, 87, 91, 161, 203, 273, 299]) (D:=[377, 483, 609, 667, 897, 1131, 2001, 2093, 2639, 4669, 6279, 7917, 8671, 14007, 26013, 60697]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_23_29 : scan case13_23_29 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_23_31 : Seeded case13_23_31 :=
  start (g:=19) (k:=1321) (n:=48663) (last:=299)
    (L:=[1, 3, 7, 13, 21, 23, 31, 39, 69, 91, 93, 161, 217, 273, 299]) (D:=[403, 483, 651, 713, 897, 1209, 2093, 2139, 2821, 4991, 6279, 8463, 9269, 14973, 27807, 64883]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_23_31 : scan case13_23_31 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_23_37 : Seeded case13_23_37 :=
  start (g:=19) (k:=1387) (n:=58081) (last:=299)
    (L:=[1, 3, 7, 13, 21, 23, 37, 39, 69, 91, 111, 161, 259, 273, 299]) (D:=[481, 483, 777, 851, 897, 1443, 2093, 2553, 3367, 5957, 6279, 10101, 11063, 17871, 33189, 77441]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_23_37 : scan case13_23_37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_23_41 : Seeded case13_23_41 :=
  start (g:=19) (k:=1431) (n:=64360) (last:=299)
    (L:=[1, 3, 7, 13, 21, 23, 39, 41, 69, 91, 123, 161, 273, 287, 299]) (D:=[483, 533, 861, 897, 943, 1599, 2093, 2829, 3731, 6279, 6601, 11193, 12259, 19803, 36777, 85813]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_23_41 : scan case13_23_41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_23_43 : Seeded case13_23_43 :=
  start (g:=19) (k:=1453) (n:=67500) (last:=301)
    (L:=[1, 3, 7, 13, 21, 23, 39, 43, 69, 91, 129, 161, 273, 299, 301]) (D:=[483, 559, 897, 903, 989, 1677, 2093, 2967, 3913, 6279, 6923, 11739, 12857, 20769, 38571, 89999]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_23_43 : scan case13_23_43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_23_47 : Seeded case13_23_47 :=
  start (g:=19) (k:=1497) (n:=73779) (last:=329)
    (L:=[1, 3, 7, 13, 21, 23, 39, 47, 69, 91, 141, 161, 273, 299, 329]) (D:=[483, 611, 897, 987, 1081, 1833, 2093, 3243, 4277, 6279, 7567, 12831, 14053, 22701, 42159, 98371]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_23_47 : scan case13_23_47 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_23_53 : Seeded case13_23_53 :=
  start (g:=19) (k:=1192) (n:=83197) (last:=299)
    (L:=[1, 3, 7, 13, 21, 23, 39, 53, 69, 91, 159, 161, 273, 299]) (D:=[371, 483, 689, 897, 1113, 1219, 2067, 2093, 3657, 4823, 6279, 8533, 14469, 15847, 25599, 47541, 110929]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_23_53 : scan case13_23_53 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_29_31 : Seeded case13_29_31 :=
  start (g:=27) (k:=1457) (n:=61357) (last:=377)
    (L:=[1, 3, 7, 13, 21, 29, 31, 39, 87, 91, 93, 203, 217, 273, 377]) (D:=[403, 609, 651, 899, 1131, 1209, 2639, 2697, 2821, 6293, 7917, 8463, 11687, 18879, 35061, 81809]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_29_31 : scan case13_29_31 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_29_37 : Seeded case13_29_37 :=
  start (g:=27) (k:=1523) (n:=73233) (last:=377)
    (L:=[1, 3, 7, 13, 21, 29, 37, 39, 87, 91, 111, 203, 259, 273, 377]) (D:=[481, 609, 777, 1073, 1131, 1443, 2639, 3219, 3367, 7511, 7917, 10101, 13949, 22533, 41847, 97643]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_29_37 : scan case13_29_37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_29_41 : Seeded case13_29_41 :=
  start (g:=27) (k:=1190) (n:=81150) (last:=287)
    (L:=[1, 3, 7, 13, 21, 29, 39, 41, 87, 91, 123, 203, 273, 287]) (D:=[377, 533, 609, 861, 1131, 1189, 1599, 2639, 3567, 3731, 7917, 8323, 11193, 15457, 24969, 46371, 108199]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_29_41 : scan case13_29_41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_29_43 : Seeded case13_29_43 :=
  start (g:=48) (k:=1191) (n:=85108) (last:=301)
    (L:=[1, 3, 7, 13, 21, 29, 39, 43, 87, 91, 129, 203, 273, 301]) (D:=[377, 559, 609, 903, 1131, 1247, 1677, 2639, 3741, 3913, 7917, 8729, 11739, 16211, 26187, 48633, 113477]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_29_43 : scan case13_29_43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_29_47 : Seeded case13_29_47 :=
  start (g:=65) (k:=1218) (n:=93025) (last:=329)
    (L:=[1, 3, 7, 13, 21, 29, 39, 47, 87, 91, 141, 203, 273, 329]) (D:=[377, 609, 611, 987, 1131, 1363, 1833, 2639, 4089, 4277, 7917, 9541, 12831, 17719, 28623, 53157, 124033]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_29_47 : scan case13_29_47 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_31_37 : Seeded case13_31_37 :=
  start (g:=36) (k:=1562) (n:=78283) (last:=403)
    (L:=[1, 3, 7, 13, 21, 31, 37, 39, 91, 93, 111, 217, 259, 273, 403]) (D:=[481, 651, 777, 1147, 1209, 1443, 2821, 3367, 3441, 8029, 8463, 10101, 14911, 24087, 44733, 104377]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_31_37 : scan case13_31_37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_31_41 : Seeded case13_31_41 :=
  start (g:=36) (k:=1203) (n:=86746) (last:=287)
    (L:=[1, 3, 7, 13, 21, 31, 39, 41, 91, 93, 123, 217, 273, 287]) (D:=[403, 533, 651, 861, 1209, 1271, 1599, 2821, 3731, 3813, 8463, 8897, 11193, 16523, 26691, 49569, 115661]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_31_41 : scan case13_31_41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_31_43 : Seeded case13_31_43 :=
  start (g:=79) (k:=1182) (n:=90978) (last:=301)
    (L:=[1, 3, 7, 13, 21, 31, 39, 43, 91, 93, 129, 217, 273, 301]) (D:=[403, 559, 651, 903, 1209, 1333, 1677, 2821, 3913, 3999, 8463, 9331, 11739, 17329, 27993, 51987, 121303]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_31_43 : scan case13_31_43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_31_47 : Seeded case13_31_47 :=
  start (g:=36) (k:=1269) (n:=99441) (last:=329)
    (L:=[1, 3, 7, 13, 21, 31, 39, 47, 91, 93, 141, 217, 273, 329]) (D:=[403, 611, 651, 987, 1209, 1457, 1833, 2821, 4277, 4371, 8463, 10199, 12831, 18941, 30597, 56823, 132587]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_31_47 : scan case13_31_47 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_37_41 : Seeded case13_37_41 :=
  start (g:=36) (k:=1269) (n:=103536) (last:=287)
    (L:=[1, 3, 7, 13, 21, 37, 39, 41, 91, 111, 123, 259, 273, 287]) (D:=[481, 533, 777, 861, 1443, 1517, 1599, 3367, 3731, 4551, 10101, 10619, 11193, 19721, 31857, 59163, 138047]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_37_41 : scan case13_37_41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_37_43 : Seeded case13_37_43 :=
  start (g:=36) (k:=1291) (n:=108586) (last:=301)
    (L:=[1, 3, 7, 13, 21, 37, 39, 43, 91, 111, 129, 259, 273, 301]) (D:=[481, 559, 777, 903, 1443, 1591, 1677, 3367, 3913, 4773, 10101, 11137, 11739, 20683, 33411, 62049, 144781]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_37_43 : scan case13_37_43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_37_47 : Seeded case13_37_47 :=
  start (g:=36) (k:=1335) (n:=118687) (last:=329)
    (L:=[1, 3, 7, 13, 21, 37, 39, 47, 91, 111, 141, 259, 273, 329]) (D:=[481, 611, 777, 987, 1443, 1739, 1833, 3367, 4277, 5217, 10101, 12173, 12831, 22607, 36519, 67821, 158249]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_37_47 : scan case13_37_47 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_41_43 : Seeded case13_41_43 :=
  start (g:=36) (k:=1335) (n:=120325) (last:=301)
    (L:=[1, 3, 7, 13, 21, 39, 41, 43, 91, 123, 129, 273, 287, 301]) (D:=[533, 559, 861, 903, 1599, 1677, 1763, 3731, 3913, 5289, 11193, 11739, 12341, 22919, 37023, 68757, 160433]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_41_43 : scan case13_41_43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_41_47 : Seeded case13_41_47 :=
  start (g:=36) (k:=1379) (n:=131518) (last:=329)
    (L:=[1, 3, 7, 13, 21, 39, 41, 47, 91, 123, 141, 273, 287, 329]) (D:=[533, 611, 861, 987, 1599, 1833, 1927, 3731, 4277, 5781, 11193, 12831, 13489, 25051, 40467, 75153, 175357]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_41_47 : scan case13_41_47 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed13_43_47 : Seeded case13_43_47 :=
  start (g:=36) (k:=1401) (n:=137934) (last:=329)
    (L:=[1, 3, 7, 13, 21, 39, 43, 47, 91, 129, 141, 273, 301, 329]) (D:=[559, 611, 903, 987, 1677, 1833, 2021, 3913, 4277, 6063, 11739, 12831, 14147, 26273, 42441, 78819, 183911]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan13_43_47 : scan case13_43_47 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed17_19_23 : Seeded case17_19_23 :=
  start (g:=56) (k:=1304) (n:=39003) (last:=357)
    (L:=[1, 3, 7, 17, 19, 21, 23, 51, 57, 69, 119, 133, 161, 323, 357]) (D:=[391, 399, 437, 483, 969, 1173, 1311, 2261, 2737, 3059, 6783, 7429, 8211, 9177, 22287, 52003]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_19_23 : scan case17_19_23 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed17_19_29 : Seeded case17_19_29 :=
  start (g:=63) (k:=1363) (n:=49177) (last:=357)
    (L:=[1, 3, 7, 17, 19, 21, 29, 51, 57, 87, 119, 133, 203, 323, 357]) (D:=[399, 493, 551, 609, 969, 1479, 1653, 2261, 3451, 3857, 6783, 9367, 10353, 11571, 28101, 65569]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_19_29 : scan case17_19_29 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed17_19_31 : Seeded case17_19_31 :=
  start (g:=66) (k:=1382) (n:=52569) (last:=357)
    (L:=[1, 3, 7, 17, 19, 21, 31, 51, 57, 93, 119, 133, 217, 323, 357]) (D:=[399, 527, 589, 651, 969, 1581, 1767, 2261, 3689, 4123, 6783, 10013, 11067, 12369, 30039, 70091]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_19_31 : scan case17_19_31 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed17_19_37 : Seeded case17_19_37 :=
  start (g:=53) (k:=1461) (n:=62743) (last:=357)
    (L:=[1, 3, 7, 17, 19, 21, 37, 51, 57, 111, 119, 133, 259, 323, 357]) (D:=[399, 629, 703, 777, 969, 1887, 2109, 2261, 4403, 4921, 6783, 11951, 13209, 14763, 35853, 83657]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_19_37 : scan case17_19_37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed17_19_41 : Seeded case17_19_41 :=
  start (g:=56) (k:=1145) (n:=69526) (last:=323)
    (L:=[1, 3, 7, 17, 19, 21, 41, 51, 57, 119, 123, 133, 287, 323]) (D:=[357, 399, 697, 779, 861, 969, 2091, 2261, 2337, 4879, 5453, 6783, 13243, 14637, 16359, 39729, 92701]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_19_41 : scan case17_19_41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed17_19_43 : Seeded case17_19_43 :=
  start (g:=56) (k:=1167) (n:=72918) (last:=323)
    (L:=[1, 3, 7, 17, 19, 21, 43, 51, 57, 119, 129, 133, 301, 323]) (D:=[357, 399, 731, 817, 903, 969, 2193, 2261, 2451, 5117, 5719, 6783, 13889, 15351, 17157, 41667, 97223]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_19_43 : scan case17_19_43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed17_19_47 : Seeded case17_19_47 :=
  start (g:=113) (k:=1154) (n:=79701) (last:=329)
    (L:=[1, 3, 7, 17, 19, 21, 47, 51, 57, 119, 133, 141, 323, 329]) (D:=[357, 399, 799, 893, 969, 987, 2261, 2397, 2679, 5593, 6251, 6783, 15181, 16779, 18753, 45543, 106267]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_19_47 : scan case17_19_47 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed17_23_29 : Seeded case17_23_29 :=
  start (g:=66) (k:=1472) (n:=59530) (last:=391)
    (L:=[1, 3, 7, 17, 21, 23, 29, 51, 69, 87, 119, 161, 203, 357, 391]) (D:=[483, 493, 609, 667, 1173, 1479, 2001, 2737, 3451, 4669, 8211, 10353, 11339, 14007, 34017, 79373]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_23_29 : scan case17_23_29 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed17_23_31 : Seeded case17_23_31 :=
  start (g:=88) (k:=1472) (n:=63636) (last:=391)
    (L:=[1, 3, 7, 17, 21, 23, 31, 51, 69, 93, 119, 161, 217, 357, 391]) (D:=[483, 527, 651, 713, 1173, 1581, 2139, 2737, 3689, 4991, 8211, 11067, 12121, 14973, 36363, 84847]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_23_31 : scan case17_23_31 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed17_23_37 : Seeded case17_23_37 :=
  start (g:=125) (k:=1110) (n:=75952) (last:=357)
    (L:=[1, 3, 7, 17, 21, 23, 37, 51, 69, 111, 119, 161, 259, 357]) (D:=[391, 483, 629, 777, 851, 1173, 1887, 2553, 2737, 4403, 5957, 8211, 13209, 14467, 17871, 43401, 101269]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_23_37 : scan case17_23_37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed17_23_41 : Seeded case17_23_41 :=
  start (g:=176) (k:=1103) (n:=84163) (last:=357)
    (L:=[1, 3, 7, 17, 21, 23, 41, 51, 69, 119, 123, 161, 287, 357]) (D:=[391, 483, 697, 861, 943, 1173, 2091, 2737, 2829, 4879, 6601, 8211, 14637, 16031, 19803, 48093, 112217]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_23_41 : scan case17_23_41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed17_23_43 : Seeded case17_23_43 :=
  start (g:=57) (k:=1244) (n:=88269) (last:=357)
    (L:=[1, 3, 7, 17, 21, 23, 43, 51, 69, 119, 129, 161, 301, 357]) (D:=[391, 483, 731, 903, 989, 1173, 2193, 2737, 2967, 5117, 6923, 8211, 15351, 16813, 20769, 50439, 117691]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_23_43 : scan case17_23_43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed17_23_47 : Seeded case17_23_47 :=
  start (g:=135) (k:=1210) (n:=96480) (last:=357)
    (L:=[1, 3, 7, 17, 21, 23, 47, 51, 69, 119, 141, 161, 329, 357]) (D:=[391, 483, 799, 987, 1081, 1173, 2397, 2737, 3243, 5593, 7567, 8211, 16779, 18377, 22701, 55131, 128639]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_23_47 : scan case17_23_47 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed17_29_31 : Seeded case17_29_31 :=
  start (g:=66) (k:=1169) (n:=80236) (last:=357)
    (L:=[1, 3, 7, 17, 21, 29, 31, 51, 87, 93, 119, 203, 217, 357]) (D:=[493, 527, 609, 651, 899, 1479, 1581, 2697, 3451, 3689, 6293, 10353, 11067, 15283, 18879, 45849, 106981]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_29_31 : scan case17_29_31 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed17_29_37 : Seeded case17_29_37 :=
  start (g:=103) (k:=1198) (n:=95766) (last:=357)
    (L:=[1, 3, 7, 17, 21, 29, 37, 51, 87, 111, 119, 203, 259, 357]) (D:=[493, 609, 629, 777, 1073, 1479, 1887, 3219, 3451, 4403, 7511, 10353, 13209, 18241, 22533, 54723, 127687]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_29_37 : scan case17_29_37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed17_29_41 : Seeded case17_29_41 :=
  start (g:=106) (k:=1239) (n:=106119) (last:=357)
    (L:=[1, 3, 7, 17, 21, 29, 41, 51, 87, 119, 123, 203, 287, 357]) (D:=[493, 609, 697, 861, 1189, 1479, 2091, 3451, 3567, 4879, 8323, 10353, 14637, 20213, 24969, 60639, 141491]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_29_41 : scan case17_29_41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed17_29_43 : Seeded case17_29_43 :=
  start (g:=106) (k:=1261) (n:=111295) (last:=357)
    (L:=[1, 3, 7, 17, 21, 29, 43, 51, 87, 119, 129, 203, 301, 357]) (D:=[493, 609, 731, 903, 1247, 1479, 2193, 3451, 3741, 5117, 8729, 10353, 15351, 21199, 26187, 63597, 148393]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_29_43 : scan case17_29_43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed17_31_37 : Seeded case17_31_37 :=
  start (g:=87) (k:=1236) (n:=102370) (last:=357)
    (L:=[1, 3, 7, 17, 21, 31, 37, 51, 93, 111, 119, 217, 259, 357]) (D:=[527, 629, 651, 777, 1147, 1581, 1887, 3441, 3689, 4403, 8029, 11067, 13209, 19499, 24087, 58497, 136493]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_31_37 : scan case17_31_37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed17_31_41 : Seeded case17_31_41 :=
  start (g:=108) (k:=1259) (n:=113437) (last:=357)
    (L:=[1, 3, 7, 17, 21, 31, 41, 51, 93, 119, 123, 217, 287, 357]) (D:=[527, 651, 697, 861, 1271, 1581, 2091, 3689, 3813, 4879, 8897, 11067, 14637, 21607, 26691, 64821, 151249]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_31_41 : scan case17_31_41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed17_31_43 : Seeded case17_31_43 :=
  start (g:=159) (k:=1230) (n:=118971) (last:=357)
    (L:=[1, 3, 7, 17, 21, 31, 43, 51, 93, 119, 129, 217, 301, 357]) (D:=[527, 651, 731, 903, 1333, 1581, 2193, 3689, 3999, 5117, 9331, 11067, 15351, 22661, 27993, 67983, 158627]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_31_43 : scan case17_31_43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed17_37_41 : Seeded case17_37_41 :=
  start (g:=125) (k:=1308) (n:=135393) (last:=357)
    (L:=[1, 3, 7, 17, 21, 37, 41, 51, 111, 119, 123, 259, 287, 357]) (D:=[629, 697, 777, 861, 1517, 1887, 2091, 4403, 4551, 4879, 10619, 13209, 14637, 25789, 31857, 77367, 180523]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan17_37_41 : scan case17_37_41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed19_23_29 : Seeded case19_23_29 :=
  start (g:=38) (k:=1173) (n:=66534) (last:=399)
    (L:=[1, 3, 7, 19, 21, 23, 29, 57, 69, 87, 133, 161, 203, 399]) (D:=[437, 483, 551, 609, 667, 1311, 1653, 2001, 3059, 3857, 4669, 9177, 11571, 12673, 14007, 38019, 88711]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan19_23_29 : scan case19_23_29 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed19_23_31 : Seeded case19_23_31 :=
  start (g:=37) (k:=1196) (n:=71122) (last:=399)
    (L:=[1, 3, 7, 19, 21, 23, 31, 57, 69, 93, 133, 161, 217, 399]) (D:=[437, 483, 589, 651, 713, 1311, 1767, 2139, 3059, 4123, 4991, 9177, 12369, 13547, 14973, 40641, 94829]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan19_23_31 : scan case19_23_31 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed19_23_37 : Seeded case19_23_37 :=
  start (g:=75) (k:=1224) (n:=84888) (last:=399)
    (L:=[1, 3, 7, 19, 21, 23, 37, 57, 69, 111, 133, 161, 259, 399]) (D:=[437, 483, 703, 777, 851, 1311, 2109, 2553, 3059, 4921, 5957, 9177, 14763, 16169, 17871, 48507, 113183]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan19_23_37 : scan case19_23_37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed19_23_41 : Seeded case19_23_41 :=
  start (g:=59) (k:=1284) (n:=94065) (last:=399)
    (L:=[1, 3, 7, 19, 21, 23, 41, 57, 69, 123, 133, 161, 287, 399]) (D:=[437, 483, 779, 861, 943, 1311, 2337, 2829, 3059, 5453, 6601, 9177, 16359, 17917, 19803, 53751, 125419]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan19_23_41 : scan case19_23_41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed19_23_43 : Seeded case19_23_43 :=
  start (g:=59) (k:=1306) (n:=98653) (last:=399)
    (L:=[1, 3, 7, 19, 21, 23, 43, 57, 69, 129, 133, 161, 301, 399]) (D:=[437, 483, 817, 903, 989, 1311, 2451, 2967, 3059, 5719, 6923, 9177, 17157, 18791, 20769, 56373, 131537]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan19_23_43 : scan case19_23_43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed19_29_31 : Seeded case19_29_31 :=
  start (g:=102) (k:=1197) (n:=89676) (last:=399)
    (L:=[1, 3, 7, 19, 21, 29, 31, 57, 87, 93, 133, 203, 217, 399]) (D:=[551, 589, 609, 651, 899, 1653, 1767, 2697, 3857, 4123, 6293, 11571, 12369, 17081, 18879, 51243, 119567]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan19_29_31 : scan case19_29_31 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed19_29_37 : Seeded case19_29_37 :=
  start (g:=103) (k:=1262) (n:=107032) (last:=399)
    (L:=[1, 3, 7, 19, 21, 29, 37, 57, 87, 111, 133, 203, 259, 399]) (D:=[551, 609, 703, 777, 1073, 1653, 2109, 3219, 3857, 4921, 7511, 11571, 14763, 20387, 22533, 61161, 142709]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan19_29_37 : scan case19_29_37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed19_29_41 : Seeded case19_29_41 :=
  start (g:=103) (k:=1306) (n:=118603) (last:=399)
    (L:=[1, 3, 7, 19, 21, 29, 41, 57, 87, 123, 133, 203, 287, 399]) (D:=[551, 609, 779, 861, 1189, 1653, 2337, 3567, 3857, 5453, 8323, 11571, 16359, 22591, 24969, 67773, 158137]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan19_29_41 : scan case19_29_41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed19_29_43 : Seeded case19_29_43 :=
  start (g:=45) (k:=1386) (n:=124389) (last:=399)
    (L:=[1, 3, 7, 19, 21, 29, 43, 57, 87, 129, 133, 203, 301, 399]) (D:=[551, 609, 817, 903, 1247, 1653, 2451, 3741, 3857, 5719, 8729, 11571, 17157, 23693, 26187, 71079, 165851]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan19_29_43 : scan case19_29_43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed19_31_37 : Seeded case19_31_37 :=
  start (g:=106) (k:=1281) (n:=114414) (last:=399)
    (L:=[1, 3, 7, 19, 21, 31, 37, 57, 93, 111, 133, 217, 259, 399]) (D:=[589, 651, 703, 777, 1147, 1767, 2109, 3441, 4123, 4921, 8029, 12369, 14763, 21793, 24087, 65379, 152551]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan19_31_37 : scan case19_31_37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed19_31_41 : Seeded case19_31_41 :=
  start (g:=90) (k:=1341) (n:=126783) (last:=399)
    (L:=[1, 3, 7, 19, 21, 31, 41, 57, 93, 123, 133, 217, 287, 399]) (D:=[589, 651, 779, 861, 1271, 1767, 2337, 3813, 4123, 5453, 8897, 12369, 16359, 24149, 26691, 72447, 169043]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan19_31_41 : scan case19_31_41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed19_37_41 : Seeded case19_37_41 :=
  start (g:=96) (k:=1401) (n:=151321) (last:=399)
    (L:=[1, 3, 7, 19, 21, 37, 41, 57, 111, 123, 133, 259, 287, 399]) (D:=[703, 777, 779, 861, 1517, 2109, 2337, 4551, 4921, 5453, 10619, 14763, 16359, 28823, 31857, 86469, 201761]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan19_37_41 : scan case19_37_41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed23_29_31 : Seeded case23_29_31 :=
  start (g:=66) (k:=1361) (n:=108555) (last:=483)
    (L:=[1, 3, 7, 21, 23, 29, 31, 69, 87, 93, 161, 203, 217, 483]) (D:=[609, 651, 667, 713, 899, 2001, 2139, 2697, 4669, 4991, 6293, 14007, 14973, 18879, 20677, 62031, 144739]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan23_29_31 : scan case23_29_31 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed23_29_37 : Seeded case23_29_37 :=
  start (g:=104) (k:=1389) (n:=129565) (last:=483)
    (L:=[1, 3, 7, 21, 23, 29, 37, 69, 87, 111, 161, 203, 259, 483]) (D:=[609, 667, 777, 851, 1073, 2001, 2553, 3219, 4669, 5957, 7511, 14007, 17871, 22533, 24679, 74037, 172753]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan23_29_37 : scan case23_29_37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed23_31_37 : Seeded case23_31_37 :=
  start (g:=105) (k:=1410) (n:=138501) (last:=483)
    (L:=[1, 3, 7, 21, 23, 31, 37, 69, 93, 111, 161, 217, 259, 483]) (D:=[651, 713, 777, 851, 1147, 2139, 2553, 3441, 4991, 5957, 8029, 14973, 17871, 24087, 26381, 79143, 184667]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan23_31_37 : scan case23_31_37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem seed29_31_37 : Seeded case29_31_37 :=
  start (g:=113) (k:=1594) (n:=174631) (last:=609)
    (L:=[1, 3, 7, 21, 29, 31, 37, 87, 93, 111, 203, 217, 259, 609]) (D:=[651, 777, 899, 1073, 1147, 2697, 3219, 3441, 6293, 7511, 8029, 18879, 22533, 24087, 33263, 99789, 232841]) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem scan29_31_37 : scan case29_31_37 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem verified : ∀ C ∈ casesList, Seeded C ∧ scan C = true := by
  simp only [casesList,List.forall_mem_cons]
  exact ⟨⟨seed11_13_17,scan11_13_17⟩,
    ⟨seed11_13_19,scan11_13_19⟩,
    ⟨seed11_13_23,scan11_13_23⟩,
    ⟨seed11_13_29,scan11_13_29⟩,
    ⟨seed11_13_31,scan11_13_31⟩,
    ⟨seed11_13_37,scan11_13_37⟩,
    ⟨seed11_13_41,scan11_13_41⟩,
    ⟨seed11_13_43,scan11_13_43⟩,
    ⟨seed11_13_47,scan11_13_47⟩,
    ⟨seed11_13_53,scan11_13_53⟩,
    ⟨seed11_13_59,scan11_13_59⟩,
    ⟨seed11_13_61,scan11_13_61⟩,
    ⟨seed11_13_67,scan11_13_67⟩,
    ⟨seed11_13_71,scan11_13_71⟩,
    ⟨seed11_13_73,scan11_13_73⟩,
    ⟨seed11_13_79,scan11_13_79⟩,
    ⟨seed11_13_83,scan11_13_83⟩,
    ⟨seed11_17_19,scan11_17_19⟩,
    ⟨seed11_17_23,scan11_17_23⟩,
    ⟨seed11_17_29,scan11_17_29⟩,
    ⟨seed11_17_31,scan11_17_31⟩,
    ⟨seed11_17_37,scan11_17_37⟩,
    ⟨seed11_17_41,scan11_17_41⟩,
    ⟨seed11_17_43,scan11_17_43⟩,
    ⟨seed11_17_47,scan11_17_47⟩,
    ⟨seed11_17_53,scan11_17_53⟩,
    ⟨seed11_17_59,scan11_17_59⟩,
    ⟨seed11_17_61,scan11_17_61⟩,
    ⟨seed11_17_67,scan11_17_67⟩,
    ⟨seed11_17_71,scan11_17_71⟩,
    ⟨seed11_17_73,scan11_17_73⟩,
    ⟨seed11_19_23,scan11_19_23⟩,
    ⟨seed11_19_29,scan11_19_29⟩,
    ⟨seed11_19_31,scan11_19_31⟩,
    ⟨seed11_19_37,scan11_19_37⟩,
    ⟨seed11_19_41,scan11_19_41⟩,
    ⟨seed11_19_43,scan11_19_43⟩,
    ⟨seed11_19_47,scan11_19_47⟩,
    ⟨seed11_19_53,scan11_19_53⟩,
    ⟨seed11_19_59,scan11_19_59⟩,
    ⟨seed11_19_61,scan11_19_61⟩,
    ⟨seed11_19_67,scan11_19_67⟩,
    ⟨seed11_19_71,scan11_19_71⟩,
    ⟨seed11_23_29,scan11_23_29⟩,
    ⟨seed11_23_31,scan11_23_31⟩,
    ⟨seed11_23_37,scan11_23_37⟩,
    ⟨seed11_23_41,scan11_23_41⟩,
    ⟨seed11_23_43,scan11_23_43⟩,
    ⟨seed11_23_47,scan11_23_47⟩,
    ⟨seed11_23_53,scan11_23_53⟩,
    ⟨seed11_23_59,scan11_23_59⟩,
    ⟨seed11_23_61,scan11_23_61⟩,
    ⟨seed11_29_31,scan11_29_31⟩,
    ⟨seed11_29_37,scan11_29_37⟩,
    ⟨seed11_29_41,scan11_29_41⟩,
    ⟨seed11_29_43,scan11_29_43⟩,
    ⟨seed11_29_47,scan11_29_47⟩,
    ⟨seed11_29_53,scan11_29_53⟩,
    ⟨seed11_29_59,scan11_29_59⟩,
    ⟨seed11_31_37,scan11_31_37⟩,
    ⟨seed11_31_41,scan11_31_41⟩,
    ⟨seed11_31_43,scan11_31_43⟩,
    ⟨seed11_31_47,scan11_31_47⟩,
    ⟨seed11_31_53,scan11_31_53⟩,
    ⟨seed11_37_41,scan11_37_41⟩,
    ⟨seed11_37_43,scan11_37_43⟩,
    ⟨seed11_37_47,scan11_37_47⟩,
    ⟨seed11_37_53,scan11_37_53⟩,
    ⟨seed11_41_43,scan11_41_43⟩,
    ⟨seed11_41_47,scan11_41_47⟩,
    ⟨seed11_41_53,scan11_41_53⟩,
    ⟨seed11_43_47,scan11_43_47⟩,
    ⟨seed11_43_53,scan11_43_53⟩,
    ⟨seed11_47_53,scan11_47_53⟩,
    ⟨seed13_17_19,scan13_17_19⟩,
    ⟨seed13_17_23,scan13_17_23⟩,
    ⟨seed13_17_29,scan13_17_29⟩,
    ⟨seed13_17_31,scan13_17_31⟩,
    ⟨seed13_17_37,scan13_17_37⟩,
    ⟨seed13_17_41,scan13_17_41⟩,
    ⟨seed13_17_43,scan13_17_43⟩,
    ⟨seed13_17_47,scan13_17_47⟩,
    ⟨seed13_17_53,scan13_17_53⟩,
    ⟨seed13_17_59,scan13_17_59⟩,
    ⟨seed13_17_61,scan13_17_61⟩,
    ⟨seed13_19_23,scan13_19_23⟩,
    ⟨seed13_19_29,scan13_19_29⟩,
    ⟨seed13_19_31,scan13_19_31⟩,
    ⟨seed13_19_37,scan13_19_37⟩,
    ⟨seed13_19_41,scan13_19_41⟩,
    ⟨seed13_19_43,scan13_19_43⟩,
    ⟨seed13_19_47,scan13_19_47⟩,
    ⟨seed13_19_53,scan13_19_53⟩,
    ⟨seed13_19_59,scan13_19_59⟩,
    ⟨seed13_19_61,scan13_19_61⟩,
    ⟨seed13_23_29,scan13_23_29⟩,
    ⟨seed13_23_31,scan13_23_31⟩,
    ⟨seed13_23_37,scan13_23_37⟩,
    ⟨seed13_23_41,scan13_23_41⟩,
    ⟨seed13_23_43,scan13_23_43⟩,
    ⟨seed13_23_47,scan13_23_47⟩,
    ⟨seed13_23_53,scan13_23_53⟩,
    ⟨seed13_29_31,scan13_29_31⟩,
    ⟨seed13_29_37,scan13_29_37⟩,
    ⟨seed13_29_41,scan13_29_41⟩,
    ⟨seed13_29_43,scan13_29_43⟩,
    ⟨seed13_29_47,scan13_29_47⟩,
    ⟨seed13_31_37,scan13_31_37⟩,
    ⟨seed13_31_41,scan13_31_41⟩,
    ⟨seed13_31_43,scan13_31_43⟩,
    ⟨seed13_31_47,scan13_31_47⟩,
    ⟨seed13_37_41,scan13_37_41⟩,
    ⟨seed13_37_43,scan13_37_43⟩,
    ⟨seed13_37_47,scan13_37_47⟩,
    ⟨seed13_41_43,scan13_41_43⟩,
    ⟨seed13_41_47,scan13_41_47⟩,
    ⟨seed13_43_47,scan13_43_47⟩,
    ⟨seed17_19_23,scan17_19_23⟩,
    ⟨seed17_19_29,scan17_19_29⟩,
    ⟨seed17_19_31,scan17_19_31⟩,
    ⟨seed17_19_37,scan17_19_37⟩,
    ⟨seed17_19_41,scan17_19_41⟩,
    ⟨seed17_19_43,scan17_19_43⟩,
    ⟨seed17_19_47,scan17_19_47⟩,
    ⟨seed17_23_29,scan17_23_29⟩,
    ⟨seed17_23_31,scan17_23_31⟩,
    ⟨seed17_23_37,scan17_23_37⟩,
    ⟨seed17_23_41,scan17_23_41⟩,
    ⟨seed17_23_43,scan17_23_43⟩,
    ⟨seed17_23_47,scan17_23_47⟩,
    ⟨seed17_29_31,scan17_29_31⟩,
    ⟨seed17_29_37,scan17_29_37⟩,
    ⟨seed17_29_41,scan17_29_41⟩,
    ⟨seed17_29_43,scan17_29_43⟩,
    ⟨seed17_31_37,scan17_31_37⟩,
    ⟨seed17_31_41,scan17_31_41⟩,
    ⟨seed17_31_43,scan17_31_43⟩,
    ⟨seed17_37_41,scan17_37_41⟩,
    ⟨seed19_23_29,scan19_23_29⟩,
    ⟨seed19_23_31,scan19_23_31⟩,
    ⟨seed19_23_37,scan19_23_37⟩,
    ⟨seed19_23_41,scan19_23_41⟩,
    ⟨seed19_23_43,scan19_23_43⟩,
    ⟨seed19_29_31,scan19_29_31⟩,
    ⟨seed19_29_37,scan19_29_37⟩,
    ⟨seed19_29_41,scan19_29_41⟩,
    ⟨seed19_29_43,scan19_29_43⟩,
    ⟨seed19_31_37,scan19_31_37⟩,
    ⟨seed19_31_41,scan19_31_41⟩,
    ⟨seed19_37_41,scan19_37_41⟩,
    ⟨seed23_29_31,scan23_29_31⟩,
    ⟨seed23_29_37,scan23_29_37⟩,
    ⟨seed23_31_37,scan23_31_37⟩,
    ⟨seed29_31_37,scan29_31_37⟩, by simp⟩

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

end OMA.ThreeSevenRep

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro b q j low no5 seven hb hq _hq3 cop largest _n bound odd abundant primitive three many
  intro _E _P _D _r _R _G _hd _hr _eq _lo _hi _gap _dvd _pos _cover
  exact OMA.ThreeSevenRep.filtered abundant (OMA.ThreeSevenRep.represent OMA.ThreeSevenRep.verified
    b q j hb hq largest low no5 seven cop three bound odd abundant primitive many)

