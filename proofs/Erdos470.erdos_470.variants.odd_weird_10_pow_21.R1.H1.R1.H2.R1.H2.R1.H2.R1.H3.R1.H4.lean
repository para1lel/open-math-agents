import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Tactic

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H4: hypothesis H4 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1
-- Credit: @para1lel
-- H4 := ∀ b q j : ℕ, 14 ≤ b.factorization 3 → b.factorization 3 < 20 →     1 < b → q.Prime → 3 ≤ q → b.Coprime q →     (∀ p ∈ b.primeFactors, p < q) →     let n := b*q^(j+2)     n < 10^21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →     5 < n.primeFactors.card →     let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)     let P := ∑ d ∈ b.properDivisors, (d : ℤ)     let D := (b : ℤ)-P     let r := (2*P)%D     let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x     let G : ℤ := Nat.gcd (sigma 1 b) (2*b)     0 < D → 0 < r → (q : ℤ) = (2*P)/D+2 →     r*(q:ℤ)^(j+1) < 2*P+D → 2*P+D < r*(q:ℤ)^(j+2) →     (¬ ∃ s ⊆ b.divisors, (∑ d ∈ s, (d : ℤ)) = E) →     G ∣ E → 0 < E →     (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2*g+1)*(2*L+8*g+8) ≤ P →       (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →       (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →       E < L ∧ G < L) →     ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E

/- The prime-coordinate and geometric bounds are adapted from the adjacent
   high-three certificate (the ≥20 case) and AndrewRegnier's PR #15985.
   The seed lifting and Bézout congruence arguments adapt our earlier
   odd-weird branch with the 3,7,19,23,31,59 prefix. Here there are many
   possible seeds. We first bound the smallest three primes after 3, then
   apply a two-stage sieve to the gaps left by each seed. -/

namespace OMA.Three14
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

theorem powerSum_three (a : ℕ) : 2*powerSum 3 a+1=3^(a+1) := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [powerSum_succ_mul,pow_succ]
    omega

structure Case where
  p : ℕ
  q : ℕ
  stop : ℕ
  gaps : List ℕ

def commonMultiple : ℕ := 126147007079657949488352243149850666556582028735863641426702211832157256251766796756394384162675059749397230609000136117051534355907416104442762494901427903649060227567648605193722895290031395107408918590213169909913363118528803691365279088550014534723711223906933908599407202718496204111724424064739168957847340164384568399184526125289978443906058502056133256474490955798198216836762251071073371161176151742852634560642001868194997365426390465856448426836674061871781187383435437230086089102842346442384957342389031620056282045276103336655655901157714416334597789138590138877033126303097078709740873634712688232293530817574049394370095009322900065535581489558709410161752027800950796404918937058445268973891878406979285454233750755690267371653035915973037865482790480983903055051700601436462841582583450595814742257802508230820525135452664786255947253551653831199259926322977739168321439087754391385202284871426313206400298488679935061377246577751738425201092731157561348971355909554515183777593065850133260379967782303236757029265587687852077209023611197490079448194634831042875291029796494478953981284311171931492967202894142803028942059502997900385133270846352877691417630266861264560459259854037497725175214573790693931246910961255022150893188890283322696329589226971190751227387126903463036509435687913299653196139855115016354902870181651185208723943728897581858714228518843431027327185175006298090468045979674091936190343097059266803403437020420929158012638021977610369633187046363375758908401075127642999038937174121421954907757832110887328563800947349039049036893788289722514645024054307105984546202730147497889133059979854583168318270442868461750430921288636168866506481687880605529512326722244881320916766152077204598977410265861709583576436421863566512093644682143620697600000

-- Either there is no possible smallest remaining prime, or a prime factor
-- is too small or forces a missing divisor of the remaining divisor sum.
def witnesses : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 61, 73, 97, 101, 109, 113, 127, 131, 149, 163, 179, 227, 233, 239, 241, 251, 263, 269, 313, 337, 349, 383, 397, 439, 467, 499, 571, 587, 607, 643, 661, 751, 877, 1151, 1153, 1567, 1597, 1801, 1823, 1933, 2131, 2477, 2609, 2741, 3089, 3559, 3701, 4051]

def reject (t w d : ℕ) : Bool :=
  decide (w < 4101^3 ∧ Nat.gcd w commonMultiple = 1) ||
  witnesses.any (fun h => decide (h ∣ w) &&
      (decide (h < t+2) || decide (¬ h^2 ∣ w ∧ ¬(h+1) ∣ d) ||
       decide (h^2 ∣ w ∧ ¬ h^3 ∣ w ∧ ¬(h^2+h+1) ∣ d)))

-- Compute one modular multiplier. Soundness only uses its value through
-- ordinary modular arithmetic, so no inverse-correctness assumption is needed.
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

def endScan (t m s z : ℕ) : Bool :=
  sieve m s z fun a b top => (List.range top).all fun i =>
    let w := (s*(i+1)-b)/a
    reject t w ((2*(m*w)+z)/s)

def third (C : Case) (m s z : ℕ) : Bool :=
  if 190 < C.stop then endScan C.q m s z else
  sieve m s z fun _ _ top => decide (top = 0) ||
    (List.range (C.stop-(C.q+2))).all fun u =>
      let t := C.q+2+u
      decide (¬Nat.Prime t) ||
      (List.range 9).all fun k =>
        let v := m*t^(k+1)
        decide (10^21 ≤ v*(t+2)^3) || endScan t v (s*powerSum t (k+1)) z

def scan (C : Case) : Bool :=
  (List.range 6).all fun u =>
  (List.range 13).all fun i =>
  (List.range 10).all fun j =>
    let a := 14+u
    let m := 3^a*C.p^(i+1)*C.q^(j+1)
    decide (10^21 ≤ m*(C.q+2)^4) ||
    (let s := powerSum 3 a * powerSum C.p (i+1) * powerSum C.q (j+1)
     C.gaps.all fun z => third C m s z)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem witness_prime : ∀ h ∈ witnesses, Nat.Prime h := by
  have good : witnesses.all (fun h => decide (2 ≤ h ∧ h < 4096) &&
    (List.range 62).all (fun u => decide (h < (u+2)^2 ∨ ¬(u+2) ∣ h))) = true := by decide +kernel
  intro h mem
  have elem := List.all_eq_true.mp good h mem
  simp only [Bool.and_eq_true,decide_eq_true_eq] at elem
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨elem.1.1,?_⟩
  intro m ml ms
  have sq := Nat.le_sqrt.mp ms
  have hi : m < 64 := by
    by_contra! ge
    have := Nat.mul_le_mul ge ge
    have := elem.1.2
    omega
  have d := of_decide_eq_true (List.all_eq_true.mp elem.2 (m-2) (List.mem_range.mpr (by omega)))
  rw [Nat.sub_add_cancel ml,pow_two] at d
  exact d.resolve_left (not_lt.mpr sq)

theorem minTail {p : ℕ} {xs : Coordinates} (fit : TailFits p xs) (rep : LastRepeated xs)
    {k : ℕ} (hk : k+1 ≤ xs.length) (hp : 0 < p) : p^(k+2) ≤ number xs := by
  refine le_trans ?_ ((tailMinimum_mono_length hp hk).trans (tailMinimum_le_number fit rep))
  clear fit rep hk xs
  induction k generalizing p with
  | zero => simp [tailMinimum, pow_two]
  | succ k ih =>
    rw [pow_succ',tailMinimum]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega : p ≤ p+2) (k+2)).trans (ih (by omega)))

theorem hit {p h : ℕ} {xs : Coordinates} (fit : TailFits p xs) (ph : Nat.Prime h)
    (dv : h ∣ number xs) : p ≤ h ∧ ∃ e, 0 < e ∧ h^e ∣ number xs ∧
      powerSum h e ∣ divisorSum xs ∧ (h^2 ∣ number xs → 2 ≤ e) := by
  induction xs generalizing p with
  | nil => exact (ph.not_dvd_one dv).elim
  | cons x xs ih =>
    obtain ⟨q,e⟩ := x
    obtain ⟨pq,_,qq,_,he,t⟩ := fit
    change h ∣ q^e * number xs at dv
    change p ≤ h ∧ ∃ j, 0 < j ∧ h^j ∣ q^e * number xs ∧
      powerSum h j ∣ powerSum q e * divisorSum xs ∧ (h^2 ∣ q^e * number xs → 2 ≤ j)
    by_cases eq : h = q
    · subst q
      refine ⟨pq,e,he,dvd_mul_right ..,dvd_mul_right ..,?_⟩
      intro hv
      by_contra! small
      rw [show e=1 by omega,pow_one,pow_two] at hv
      have := (ih t ((Nat.mul_dvd_mul_iff_left ph.pos).mp hv)).1
      omega
    have cop := (Nat.coprime_primes ph qq).mpr eq
    obtain ⟨le,j,jp,jd,js,hi⟩ := ih t ((cop.pow_right e).dvd_of_dvd_mul_left dv)
    exact ⟨by omega,j,jp,dvd_mul_of_dvd_right jd _,dvd_mul_of_dvd_right js _,
      fun hv => hi (((cop.pow_right e).pow_left 2).dvd_of_dvd_mul_left hv)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem allsmall : ∀ h ∈ Icc 2 4100, Nat.Prime h → h ∣ commonMultiple := by
  have H : (List.range 4099).all (fun i => decide (i+2 ∣ commonMultiple)) = true := by decide +kernel
  intro h hx _
  obtain ⟨lo,hi⟩ := mem_Icc.mp hx
  have r := of_decide_eq_true (List.all_eq_true.mp H (h-2) (List.mem_range.mpr (by omega)))
  rwa [Nat.sub_add_cancel lo] at r

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem reject_sound {t : ℕ} {xs : Coordinates} (fit : TailFits (t+2) xs)
    (rep : LastRepeated xs) (len : 2 ≤ xs.length)
    (bad : reject t (number xs) (divisorSum xs) = true) : False := by
  simp only [reject, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at bad
  rcases bad with ⟨lt,cop⟩|⟨h,mem,dv,fail⟩
  · cases xs with
    | nil => simp at len
    | cons x xs =>
      obtain ⟨p,e⟩ := x
      have p3 : p^3 ≤ number ((p,e)::xs) := minTail (p:=p) (k:=1) (xs:=(p,e)::xs)
        ⟨le_rfl,fit.2⟩ rep len fit.2.2.1.pos
      have sm : p ≤ 4100 := by
        by_contra! low
        exact not_lt.mpr ((Nat.pow_le_pow_left low 3).trans p3) lt
      have dv : p ∣ number ((p,e)::xs) := dvd_mul_of_dvd_left (dvd_pow_self _ fit.2.2.2.2.1.ne') _
      have one := Nat.dvd_gcd dv (allsmall p (mem_Icc.mpr ⟨fit.2.2.1.two_le,sm⟩) fit.2.2.1)
      rw [cop] at one
      exact fit.2.2.1.not_dvd_one one
  have ph := witness_prime h mem
  obtain ⟨lo,e,ep,eh,es,ee⟩ := hit fit ph dv
  rcases fail with (s | ⟨s,block⟩) | ⟨sq,s,block⟩
  · omega
  · have en : e = 1 := by
      by_contra! ne
      exact s ((pow_dvd_pow h (show 2≤e by omega)).trans eh)
    apply block
    simpa [en,powerSum,add_comm] using es
  · have en : e = 2 := by
      have := ee sq
      by_contra! ne
      exact s ((pow_dvd_pow h (show 3≤e by omega)).trans eh)
    apply block
    rw [en,show powerSum h 2 = h^2+h+1 by simp [powerSum]; ring] at es
    exact es

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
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

theorem end_sound {t m s z : ℕ} {xs : Coordinates}
    (en : endScan t m s z = true) (hm : 0 < m) (hs : 0 < s)
    (tf : TailFits (t+2) xs) (rep : LastRepeated xs) (len : 2 ≤ xs.length)
    (lt : m*number xs < 10^21)
    (eq : s*divisorSum xs = 2*(m*number xs)+z) : False := by
  unfold endScan at en
  obtain ⟨a,b,r,j,all,jl,y⟩ := sieve_sound en hm hs lt (dvd_of_mul_right_eq _ eq)
  have rej := List.all_eq_true.mp all j (List.mem_range.mpr jl)
  dsimp only at rej
  rw [y,← eq,Nat.mul_div_cancel_left _ hs] at rej
  exact reject_sound tf rep len rej

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem third_sound {C : Case} {m s z t k : ℕ} {xs : Coordinates}
    (chk : third C m s z = true) (hm : 0 < m) (hs : 0 < s)
    (t2 : 2 < t) (tq : C.q+2 ≤ t) (tu : t < C.stop) (tp : Nat.Prime t) (ku : k < 9)
    (tf : TailFits (t+2) xs) (rep : LastRepeated xs) (len : 2 ≤ xs.length)
    (lt : m*(t^(k+1)*number xs) < 10^21)
    (eq : s*(powerSum t (k+1)*divisorSum xs) = 2*(m*(t^(k+1)*number xs))+z) : False := by
  unfold third at chk
  split at chk
  · apply end_sound (xs:=(t,k+1)::xs) chk hm hs ⟨tq,by omega,tp,?_,by omega,tf⟩ ?_ (by simp; omega) lt eq
    · exact tp.odd_of_ne_two (by omega)
    · cases xs with
      | nil => simp at len
      | cons => exact rep
  obtain ⟨_,_,top,u,check,ul,_⟩ := sieve_sound chk hm hs lt (dvd_of_mul_right_eq _ eq)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at check
  rcases check with h | check
  · omega
  have ch := check (t-(C.q+2)) (List.mem_range.mpr (by omega))
  rw [show C.q+2+(t-(C.q+2))=t by omega] at ch
  have en := (ch.resolve_left (not_not.mpr tp)) k (List.mem_range.mpr ku)
  rw [← mul_assoc] at lt
  rw [← mul_assoc,← mul_assoc m] at eq
  rcases en with bad | en
  · exact not_lt.mpr (bad.trans (Nat.mul_le_mul_left _ (minTail tf rep (k:=1) len (by omega)))) lt
  exact end_sound en (Nat.mul_pos hm (pow_pos tp.pos _))
    (Nat.mul_pos hs (sPos tp.pos (k+1))) tf rep len lt eq

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem scan_sound {C : Case} {u i j k t z : ℕ} {xs : Coordinates}
    (ok : scan C = true) (gap : z ∈ C.gaps) (pl : 5 ≤ C.p) (ql : 11 ≤ C.q)
    (tq : C.q+2 ≤ t) (tu : t < C.stop) (tp : Nat.Prime t) (ul : u < 6)
    (tf : TailFits (t+2) xs) (rep : LastRepeated xs) (len : 2 ≤ xs.length)
    (lt : 3^(14+u)*C.p^(i+1)*C.q^(j+1)*(t^(k+1)*number xs) < 10^21)
    (eq : powerSum 3 (14+u) * powerSum C.p (i+1) * powerSum C.q (j+1) *
      (powerSum t (k+1)*divisorSum xs) =
      2*(3^(14+u)*C.p^(i+1)*C.q^(j+1)*(t^(k+1)*number xs))+z) : False := by
  have tl := minTail tf rep (k:=1) len (by omega)
  have ml : (C.q+2)^4 ≤ t^(k+1)*number xs := by
    rw [pow_succ']
    exact Nat.mul_le_mul (tq.trans (Nat.le_self_pow (by omega) _))
      ((Nat.pow_le_pow_left (by omega : C.q+2 ≤ t+2) 3).trans tl)
  have sz := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) lt
  have ap := Nat.pow_le_pow_right (by decide : 0 < 3) (show 14 ≤ 14+u by omega)
  have pp := pl.trans (Nat.le_self_pow (by omega : i+1 ≠ 0) _)
  have qp := ql.trans (Nat.le_self_pow (by omega : j+1 ≠ 0) _)
  have xl := Nat.pow_le_pow_left (by omega : 13 ≤ C.q+2) 4
  have il : i < 13 := by
    by_contra! bad
    have ib := (Nat.pow_le_pow_left pl 13).trans (Nat.pow_le_pow_right (by omega) (by omega : 13 ≤ i+1))
    exact not_lt.mpr (le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ap ib) qp) xl)) sz
  have jl : j < 10 := by
    by_contra! bad
    have jb := (Nat.pow_le_pow_left ql 10).trans (Nat.pow_le_pow_right (by omega) (by omega : 10 ≤ j+1))
    exact not_lt.mpr (le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ap pp) jb) xl)) sz
  have kl : k < 9 := by
    by_contra! bad
    have kb := (Nat.pow_le_pow_left (by omega : 13 ≤ t) 10).trans
      (Nat.pow_le_pow_right (by omega) (by omega : 10 ≤ k+1))
    have tb := (Nat.pow_le_pow_left (by omega : 15 ≤ t+2) 3).trans tl
    exact not_lt.mpr (le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ap pp) qp)
      (Nat.mul_le_mul kb tb))) lt
  unfold scan at ok
  have ca := List.all_eq_true.mp ok u (List.mem_range.mpr ul)
  have ci := List.all_eq_true.mp ca i (List.mem_range.mpr il)
  have cj := List.all_eq_true.mp ci j (List.mem_range.mpr jl)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at cj
  have check := List.all_eq_true.mp (cj.resolve_left (not_le.mpr sz)) z gap
  exact third_sound check (by positivity)
    (Nat.mul_pos (Nat.mul_pos (sPos (by decide) _) (sPos (by omega) _)) (sPos (by omega) _))
    (by omega) tq tu tp kl tf rep len lt eq

def Case.base (C : Case) := 3^14*C.p*C.q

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
  ∀ r ∈ List.range p, ∃ j ∈ List.range 7, possible (bank B p) (r+j*p) = true

private instance (B : List ℕ) (m p : ℕ) : Decidable (bankOK B m p) := by
  unfold bankOK; infer_instance

structure Seeded (C : Case) : Prop where
  lower : 5 ≤ C.p ∧ 11 ≤ C.q
  small : ∀ z ∈ C.gaps, z ≤ 146
  seed : Scaled C C.base
  bank : ∃ B, ∀ p ∈ [3,C.p,C.q], bankOK B C.base p

private def seedCheck (C : Case) (g k n last : ℕ) (L D : List ℕ) : Prop :=
  (5 ≤ C.p ∧ 11 ≤ C.q) ∧ g ≤ 146 ∧ (∀ z ∈ C.gaps, z ≤ g) ∧
  L.Nodup ∧ (∀ d ∈ L, d ∣ C.base ∧ d < C.base ∧ d ≤ last) ∧
  (List.range (k+1)).all (fun z => decide (z ∈ C.gaps) || possible L z) = true ∧
  grow g C.base n k last D = true ∧ C.base ≤ 2*n ∧
  ∀ p ∈ [3,C.p,C.q], bankOK ((L++D).take 9) C.base p

private instance (C : Case) (g k n last : ℕ) (L D : List ℕ) :
    Decidable (seedCheck C g k n last L D) := by unfold seedCheck; infer_instance

private theorem start {C : Case} {g k n last : ℕ} {L D : List ℕ}
    (check : seedCheck C g k n last L D) : Seeded C := by
  obtain ⟨low,gg,gb,nd,h,ok,cert,le,bank⟩ := check
  have init : Covers C L.toFinset k := by
    intro z hz s
    have a := List.all_eq_true.mp ok z (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true,decide_eq_true_eq] at a
    exact possible_sound nd (a.resolve_left s)
  refine ⟨low,fun z hz => (gb z hz).trans gg,⟨n,le,enlarge gb ?_ ?_ init cert⟩,⟨_,bank⟩⟩
  · intro d hd
    obtain ⟨a,b,_⟩ := h _ (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨a,b⟩
  · exact fun d hd => (h d (List.mem_toFinset.mp hd)).2.2

private theorem base_lb {C : Case} (hm : Seeded C) : 263063295 ≤ C.base :=
  Nat.mul_le_mul (Nat.mul_le_mul_left (3^14) hm.lower.1) hm.lower.2

private theorem reserve {C : Case} {p r : ℕ} (hm : Seeded C) (pp : C.p.Prime) (qp : C.q.Prime) (hp : p.Prime) (ub : p ≤ 590000) (hr : r < p) :
    ∃ j : ℕ, j ≤ 74 ∧ ∃ T ⊆ C.base.properDivisors, (∀ d ∈ T, ¬ p ∣ d) ∧ ∑ d ∈ T, d = r+j*p := by
  by_cases h : p ∣ C.base
  · have mem : p ∈ [3,C.p,C.q] := by
      unfold Case.base at h
      simp only [hp.dvd_mul] at h
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rcases h with (a|a)|a
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow a))
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp pp).mp a))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp qp).mp a))
    obtain ⟨B,bb⟩ := hm.bank
    obtain ⟨nd,facts,sh⟩ := bb p mem
    obtain ⟨v,hv,c⟩ := sh r (List.mem_range.mpr hr)
    obtain ⟨T,hT,eT⟩ := possible_sound nd c
    refine ⟨v,by have := List.mem_range.mp hv; omega,T,?_,?_,eT⟩
    · intro d hd
      obtain ⟨a,b,_⟩ := facts d (List.mem_toFinset.mp (hT hd))
      exact Nat.mem_properDivisors.mpr ⟨a,b⟩
    · exact fun d hd dv => (facts d (List.mem_toFinset.mp (hT hd))).2.2 dv
  · obtain ⟨n,le,c⟩ := hm.seed
    have : 2 ≤ p := hp.two_le
    have lb := base_lb hm
    obtain ⟨T,hT,eT⟩ := c (r+74*p) (by omega) (fun x => by have := hm.small _ x; omega)
    exact ⟨74,le_rfl,T,hT,fun d hd dv => h (dv.trans (Nat.mem_properDivisors.mp (hT hd)).1),eT⟩

private theorem lift {C : Case} {A p : ℕ} (hm : Seeded C) (p₁ : C.p.Prime) (p₂ : C.q.Prime) (dv : C.base ∣ A) (np : 0 < A)
    (sc : Scaled C A) (hp : p.Prime) (ub : p ≤ 590000) : Scaled C (A*p) := by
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
  obtain ⟨v,vb,T,hT,rsv,eT⟩ := reserve hm p₁ p₂ hp ub (Nat.mod_lt z pp)
  have lb := (base_lb hm).trans (Nat.le_of_dvd np dv)
  have yl : 221 ≤ z/p := (Nat.le_div_iff_mul_le pp).mpr (by omega)
  have yu : z/p ≤ n := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self z p).trans hi) pp
  let y := z/p-v
  obtain ⟨U,hU,eU⟩ := hc y (by unfold y; omega) (fun hd => by have := hm.small _ hd; unfold y at this; omega)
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

private theorem all_lifts {C : Case} {b : ℕ} (hm : Seeded C) (p₁ : C.p.Prime) (p₂ : C.q.Prime) (dv : C.base ∣ b) (bp : 0 < b)
    (ub : ∀ p : ℕ, p.Prime → p ∣ b → p ≤ 590000) : Scaled C b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    obtain ⟨k,rfl⟩ := dv
    by_cases h : k=1
    · simpa [h] using hm.seed
    obtain ⟨p,hp,r,hr⟩ := Nat.exists_prime_and_dvd h
    have pe := ub p hp (dvd_mul_of_dvd_right (show p ∣ k from ⟨r,hr⟩) C.base)
    rw [hr,mul_comm p r,← mul_assoc] at bp ub ih ⊢
    have rp : 0 < C.base*r := Nat.pos_of_mul_pos_right bp
    have ml := lt_mul_of_one_lt_right rp hp.one_lt
    exact lift hm p₁ p₂ (dvd_mul_right ..) rp (ih _ ml (dvd_mul_right ..) rp
      fun t ht td => ub t ht (dvd_mul_of_dvd_left td p)) hp pe

/-- A necessary lower bound on the index and upper bound on the size,
    when the first two primes are at least a and b and the rest start at c. -/
def possiblePair (a b c : ℕ) := ∃ r ∈ List.range 10, 3 ≤ r ∧
    a*b*tailMinimum c r ≤ 209075158128768 ∧
    4*((a-1)*(b-1)*tailDen c r) < 3*(a*b*tailNum c r)

instance (a b c : ℕ) : Decidable (possiblePair a b c) := by unfold possiblePair; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem window {p q i j : ℕ} {xs : Coordinates}
    (pp : p.Prime) (qp : q.Prime) (ip : 0 < i) (jp : 0 < j)
    (rep : LastRepeated xs) (len : 3 ≤ xs.length) (lu : xs.length < 10)
    (pos : 0 < number ((p,i)::(q,j)::xs))
    (cap : number ((p,i)::(q,j)::xs) ≤ 209075158128768)
    (hi : 4*number ((p,i)::(q,j)::xs) < 3*divisorSum ((p,i)::(q,j)::xs))
    {a b c : ℕ} (ap : 1 < a) (aq : 1 < b) (ac : 1 < c)
    (pl : a ≤ p) (ql : b ≤ q) (fit : TailFits c xs) : possiblePair a b c := by
  refine ⟨xs.length,List.mem_range.mpr lu,len,?_,?_⟩
  · change p^i*(q^j*number xs) ≤ _ at cap
    rw [← mul_assoc] at cap
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul (pl.trans (Nat.le_self_pow ip.ne' p))
      (ql.trans (Nat.le_self_pow jp.ne' q))) (tailMinimum_le_number fit rep)) cap
  let ys := (p,i)::(q,j)::xs
  have low : (4:ℚ)/3 < (divisorSum ys:ℚ)/number ys := by
    rw [div_lt_div_iff₀ (by norm_num) (by exact_mod_cast pos)]
    exact_mod_cast (by rw [mul_comm _ 3]; exact hi : 4*number ys < divisorSum ys*3)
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
  have ub : (4:ℚ)/3 < (↑a*↑b*↑(tailNum c xs.length))/(↑(a-1)*↑(b-1)*↑(tailDen c xs.length)) := by
    simpa only [limitingIndex,Nat.cast_sub (by omega : 1≤a),Nat.cast_sub (by omega : 1≤b),
      Nat.cast_one,div_mul_div_comm] using bound
  rw [div_lt_div_iff₀ (by norm_num) hp,mul_comm _ (3:ℚ)] at ub
  exact_mod_cast ub

def case5_11 : Case := ⟨5, 11, 1403, [2, 7, 22]⟩
def case5_13 : Case := ⟨5, 13, 1403, [2, 7, 11]⟩
def case5_17 : Case := ⟨5, 17, 767, [2, 7, 11]⟩
def case5_19 : Case := ⟨5, 19, 291, [2, 7, 11, 26]⟩
def case5_23 : Case := ⟨5, 23, 197, [2, 7, 11, 22, 34]⟩
def case5_29 : Case := ⟨5, 29, 135, [2, 7, 11, 22, 26, 67]⟩
def case5_31 : Case := ⟨5, 31, 125, [2, 7, 11, 22, 26, 38]⟩
def case5_37 : Case := ⟨5, 37, 107, [2, 7, 11, 22, 26, 34, 71]⟩
def case5_41 : Case := ⟨5, 41, 99, [2, 7, 11, 22, 26, 34, 38, 67, 79]⟩
def case5_43 : Case := ⟨5, 43, 97, [2, 7, 11, 22, 26, 34, 38]⟩
def case5_47 : Case := ⟨5, 47, 95, [2, 7, 11, 22, 26, 34, 38]⟩
def case5_53 : Case := ⟨5, 53, 93, [2, 7, 11, 22, 26, 34, 38, 79]⟩
def case5_59 : Case := ⟨5, 59, 91, [2, 7, 11, 22, 26, 34, 38]⟩
def case5_61 : Case := ⟨5, 61, 91, [2, 7, 11, 22, 26, 34, 38, 83]⟩
def case5_67 : Case := ⟨5, 67, 89, [2, 7, 11, 22, 26, 34, 38]⟩
def case5_71 : Case := ⟨5, 71, 87, [2, 7, 11, 22, 26, 34, 38, 67]⟩
def case5_73 : Case := ⟨5, 73, 87, [2, 7, 11, 22, 26, 34, 38, 67, 71, 107]⟩
def case5_79 : Case := ⟨5, 79, 87, [2, 7, 11, 22, 26, 34, 38, 67, 71]⟩
def case7_11 : Case := ⟨7, 11, 115, [2, 5, 6, 26]⟩
def case7_13 : Case := ⟨7, 13, 91, [2, 5, 6, 15, 18]⟩
def case7_17 : Case := ⟨7, 17, 67, [2, 5, 6, 14, 15, 23]⟩
def case7_19 : Case := ⟨7, 19, 61, [2, 5, 6, 14, 15, 18, 42, 45]⟩
def case7_23 : Case := ⟨7, 23, 53, [2, 5, 6, 14, 15, 18]⟩
def case7_29 : Case := ⟨7, 29, 49, [2, 5, 6, 14, 15, 18, 23, 26]⟩
def case7_31 : Case := ⟨7, 31, 47, [2, 5, 6, 14, 15, 18, 23, 26, 45, 54]⟩
def case7_37 : Case := ⟨7, 37, 45, [2, 5, 6, 14, 15, 18, 23, 26, 42]⟩
def case7_41 : Case := ⟨7, 41, 45, [2, 5, 6, 14, 15, 18, 23, 26, 86]⟩
def case11_13 : Case := ⟨11, 13, 51, [2, 5, 6, 7, 8, 18, 19, 29, 32, 35, 68]⟩
def case11_17 : Case := ⟨11, 17, 43, [2, 5, 6, 7, 8, 16, 19, 22, 25, 35, 49, 76]⟩
def case11_19 : Case := ⟨11, 19, 41, [2, 5, 6, 7, 8, 16, 17, 18, 25, 26, 35]⟩
def case11_23 : Case := ⟨11, 23, 37, [2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25, 29, 49, 52, 55, 58, 88]⟩
def case11_29 : Case := ⟨11, 29, 35, [2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25, 26, 35, 55, 58, 78, 106]⟩
def case11_31 : Case := ⟨11, 31, 35, [2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25, 26, 29, 49, 66, 86, 89, 98]⟩
def case13_17 : Case := ⟨13, 17, 37, [2, 5, 6, 7, 8, 11, 15, 19, 24, 32, 35, 38, 46]⟩
def case13_19 : Case := ⟨13, 19, 35, [2, 5, 6, 7, 8, 11, 15, 18, 21, 24, 34, 38, 54]⟩
def case13_23 : Case := ⟨13, 23, 33, [2, 5, 6, 7, 8, 11, 15, 18, 19, 20, 21, 29, 34, 38, 47, 57, 58, 68, 77]⟩
def case17_19 : Case := ⟨17, 19, 31, [2, 5, 6, 7, 8, 11, 14, 15, 16, 24, 25, 33, 34, 35, 38, 41, 42, 43, 62, 65, 92, 119, 122, 143, 146]⟩

def casesList : List Case := [case5_11, case5_13, case5_17, case5_19, case5_23, case5_29, case5_31, case5_37, case5_41, case5_43, case5_47, case5_53, case5_59, case5_61, case5_67, case5_71, case5_73, case5_79, case7_11, case7_13, case7_17, case7_19, case7_23, case7_29, case7_31, case7_37, case7_41, case11_13, case11_17, case11_19, case11_23, case11_29, case11_31, case13_17, case13_19, case13_23, case17_19]

def startAt (q : ℕ) := if q = 23 then 29 else q+2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem candidates : ∀ p ∈ List.range 23, 5 ≤ p → p.Prime →
    ∀ q ∈ List.range 89, p+2 ≤ q → q.Prime → ¬ (p=5 ∧ q=7) →
      possiblePair p q (startAt q) →
      ∃ C ∈ casesList, p=C.p ∧ q=C.q ∧ ¬ possiblePair p q C.stop := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem chooseCase {p q t : ℕ} (pl : 5 ≤ p) (pp : p.Prime) (pq : p+2 ≤ q)
    (qp : q.Prime) (tq : q+2 ≤ t) (tp : t.Prime) (avoid : ¬ (p=5 ∧ q=7))
    (poss : ∀ a b c : ℕ, 1<a → 1<b → 1<c → a ≤ p → b ≤ q → c ≤ t → possiblePair a b c) :
    ∃ C ∈ casesList, p=C.p ∧ q=C.q ∧ t<C.stop := by
  have pu : p < 23 := by
    by_contra! bad
    exact (by decide +kernel : ¬possiblePair 23 25 27) (poss 23 25 27 (by decide) (by decide) (by decide)
      bad (by omega) (by omega))
  have qu : q < 89 := by
    by_contra! bad
    exact (by decide +kernel : ¬possiblePair 5 89 91) (poss 5 89 91 (by decide) (by decide) (by decide)
      pl bad (by omega))
  have st : startAt q ≤ t := by
    unfold startAt
    split
    · by_contra! small
      have : t = 25 ∨ t = 26 ∨ t = 27 ∨ t = 28 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> contradiction
    · exact tq
  obtain ⟨C,mem,hp,hq,bad⟩ := candidates p (List.mem_range.mpr pu) pl pp q (List.mem_range.mpr qu)
    pq qp avoid (poss p q _ (by omega) (by omega) (by unfold startAt; split <;> omega) le_rfl le_rfl st)
  refine ⟨C,mem,hp,hq,?_⟩
  have hs : 1<C.stop := by
    have aux : ∀ D ∈ casesList, 1<D.stop := by decide +kernel
    exact aux C mem
  exact lt_of_not_ge (fun h => bad (poss p q C.stop (by omega) (by omega) hs le_rfl le_rfl h))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem square_bound {p : ℕ} {x : ℕ × ℕ} {xs : Coordinates}
    (fit : TailFits p xs) (rep : LastRepeated xs) (mem : x ∈ xs) (pl : 0 < p) :
    p^(xs.length-1)*x.1^2 ≤ number xs := by
  induction xs generalizing p with
  | nil => simp at mem
  | cons y ys ih =>
    obtain ⟨q,e⟩ := y
    rcases List.mem_cons.mp mem with rfl|mem
    · have h := minTail (p:=q) (k:=ys.length) (xs:=(q,e)::ys)
        ⟨le_rfl,fit.2⟩ rep le_rfl fit.2.2.1.pos
      rw [pow_add] at h
      exact le_trans (Nat.mul_le_mul_right (q^2) (Nat.pow_le_pow_left fit.1 ys.length)) h
    · obtain ⟨pq,_,_,_,ep,tail⟩ := fit
      have rest : LastRepeated ys := by cases ys with
        | nil => trivial
        | cons => exact rep
      have le := ih tail rest mem (by omega)
      have yp : 0 < ys.length := List.length_pos_of_mem mem
      rw [List.length_cons,Nat.add_sub_cancel,show ys.length=ys.length-1+1 by omega,pow_succ',mul_assoc]
      exact Nat.mul_le_mul (pq.trans (Nat.le_self_pow ep.ne' _))
        (le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : p ≤ q+2) _)) le)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem cofactor_facts {n : ℕ} (hn : n<10^21) (_ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d∈n.properDivisors,d.Deficient)
    (hexp : 14≤n.factorization 3) {xs : Coordinates}
    (coords : primeCoordinates n=(3,n.factorization 3)::xs) :
    n = 3^(n.factorization 3)*number xs ∧
    0 < number xs ∧ number xs ≤ 209075158128768 ∧ 4*number xs < 3*divisorSum xs ∧
    (∑ d ∈ n.divisors,d) = powerSum 3 (n.factorization 3)*divisorSum xs ∧
    2*((∑ d ∈ n.divisors,d) - 2*n) ≤ n := by
  let a := n.factorization 3
  have a14 : 14≤a := hexp
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1,primeCoordinates_pairwise n⟩
  rw [coords] at valid
  have validTail : PrimeCoordinates xs := by
    exact ⟨fun x hx => valid.1 x (List.mem_cons_of_mem _ hx),(List.pairwise_cons.mp valid.2).2⟩
  have validPrev : PrimeCoordinates ((3,a-1)::xs) := by
    simpa only [PrimeCoordinates,List.mem_cons,forall_eq_or_imp,List.pairwise_cons] using valid
  have mp : 0<number xs := number_pos validTail.1
  have nEq : n=3^a*number xs := by
    have h := primeCoordinates_prod (n:=n) ha.pos.ne'
    change number (primeCoordinates n)=n at h
    rw [coords,number_cons] at h
    exact h.symm
  have sigmaEq : (∑ d∈n.divisors,d)=powerSum 3 a*divisorSum xs := by
    have h := divisorSum_eq valid
    change powerSum 3 a*divisorSum xs=(∑ d∈(3^a*number xs).divisors,d) at h
    rw [←nEq] at h
    exact h.symm
  have abundant : 2*(3^a*number xs)<powerSum 3 a*divisorSum xs := by
    have h := (Nat.abundant_iff_sum_divisors).mp ha
    rwa [sigmaEq,nEq] at h
  have powRel : 3^a=3*3^(a-1) := by
    rw [←pow_succ']
    congr 1
    omega
  let d := number ((3,a-1)::xs)
  have dp : 0<d := number_pos validPrev.1
  have nPrev : n=3*d := by
    rw [nEq,powRel]
    dsimp [d,number_cons]
    ring
  have proper : d∈n.properDivisors := by
    rw [Nat.mem_properDivisors,nPrev]
    exact ⟨dvd_mul_left d 3,by omega⟩
  have deficient := (deficient_iff_divisorSum_lt validPrev).mp (hprim d proper)
  change powerSum 3 (a-1)*divisorSum xs<2*(3^(a-1)*number xs) at deficient
  have g := powerSum_three a
  have gp := powerSum_three (a-1)
  rw [show a-1+1=a by omega] at gp
  rw [pow_succ] at g
  rw [powRel] at gp
  have low : 4*number xs<3*divisorSum xs := by
    by_contra! bad
    have v := Nat.mul_le_mul_left (3^a) bad
    have eq := congrArg (fun z => z*divisorSum xs) g
    nlinarith
  have powCap : 4782969 ≤ 3^a := Nat.pow_le_pow_right (by decide : 0<3) a14
  have mBound := Nat.mul_le_mul_right (number xs) powCap
  rw [←nEq] at mBound
  have small : divisorSum xs < 2*number xs := by
    apply (deficient_iff_divisorSum_lt validTail).mp
    apply hprim
    rw [Nat.mem_properDivisors,nEq]
    exact ⟨dvd_mul_left ..,by omega⟩
  refine ⟨nEq,mp,by norm_num at hn; omega,low,sigmaEq,?_⟩
  have ex : powerSum 3 a * divisorSum xs < 2*n+divisorSum xs := by
    have e : powerSum 3 a = 3*powerSum 3 (a-1)+1 := by
      rw [← powerSum_succ_mul,show a-1+1=a by omega]
    rw [e,nEq,powRel]
    nlinarith
  rw [sigmaEq]
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem core {n u p q t i j k z : ℕ} {xs : Coordinates}
    (cert : ∀ C ∈ casesList, Seeded C ∧ scan C = true)
    (ub : ∀ h, Nat.Prime h → h ∣ n → h ≤ 590000)
    (up : u < 6) (np : 0<n) (bound : n < 10^21) (prim : ∀ d ∈ n.properDivisors,d.Deficient)
    (fit : TailFits 5 ((p,i+1)::(q,j+1)::(t,k+1)::xs))
    (rep : LastRepeated ((p,i+1)::(q,j+1)::(t,k+1)::xs))
    (len : 2 ≤ xs.length) (lu : ((t,k+1)::xs).length < 10)
    (pos : 0 < number ((p,i+1)::(q,j+1)::(t,k+1)::xs))
    (cap : number ((p,i+1)::(q,j+1)::(t,k+1)::xs) ≤ 209075158128768)
    (hi : 4*number ((p,i+1)::(q,j+1)::(t,k+1)::xs) <
      3*divisorSum ((p,i+1)::(q,j+1)::(t,k+1)::xs))
    (nEq : n = 3^(14+u)*number ((p,i+1)::(q,j+1)::(t,k+1)::xs))
    (sumEq : powerSum 3 (14+u)*divisorSum ((p,i+1)::(q,j+1)::(t,k+1)::xs) = 2*n+z)
    (small : 2*z ≤ n) : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = z := by
  obtain ⟨pl,_,pp,_,_,pq,_,qp,_,_,tq,tt,tp,to',tk,tf⟩ := fit
  change n = 3^(14+u)*(p^(i+1)*(q^(j+1)*(t^(k+1)*number xs))) at nEq
  rw [← mul_assoc,← mul_assoc] at nEq
  have dv : 3^14*p*q ∣ n := by
    rw [nEq]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (pow_dvd_pow 3 (by omega : 14 ≤ 14+u)) (dvd_pow_self p (by omega))) (dvd_pow_self q (by omega))) _
  have avoid : ¬ (p=5 ∧ q=7) := by
    rintro ⟨rfl,rfl⟩
    have d : 945 ∣ n := dvd_trans (by decide : 945 ∣ 3^14*5*7) dv
    have lt := Nat.le_of_dvd np dv
    exact (by decide +kernel : ¬ Nat.Deficient 945) (prim 945 (Nat.mem_properDivisors.mpr ⟨d,by omega⟩))
  have poss : ∀ a b c : ℕ, 1<a → 1<b → 1<c → a ≤ p → b ≤ q → c ≤ t → possiblePair a b c := by
    intro a b c ha hb hc l₁ l₂ l₃
    exact window (i:=i+1) (j:=j+1) (xs:=(t,k+1)::xs) pp qp (by omega) (by omega) rep
      (by simp only [List.length_cons]; omega) lu pos cap hi ha hb hc l₁ l₂
      ⟨l₃,tt,tp,to',tk,tf⟩
  obtain ⟨C,mem,rfl,rfl,tu⟩ := chooseCase pl pp pq qp tq tp avoid poss
  obtain ⟨seed,scanOK⟩ := cert C mem
  obtain ⟨N,le,cov⟩ := all_lifts seed pp qp dv np ub
  apply cov z (by omega)
  intro bad
  have rr : LastRepeated xs := by
    cases xs with
    | nil => simp at len
    | cons => exact rep
  change powerSum 3 (14+u)*(powerSum C.p (i+1)*(powerSum C.q (j+1)*
    (powerSum t (k+1)*divisorSum xs))) = 2*n+z at sumEq
  rw [← mul_assoc,← mul_assoc,nEq] at sumEq
  rw [nEq] at bound
  exact scan_sound scanOK bad pl seed.lower.2 tq tu tp up tf rr len bound sumEq

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem represent (certificate : ∀ C ∈ casesList, Seeded C ∧ scan C = true)
    (b q j : ℕ) (hb : 1<b) (hq : q.Prime)
    (largest : ∀ p∈b.primeFactors,p<q) (exp3 : 14≤b.factorization 3) (expU : b.factorization 3<20)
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
  have ep : 14≤n.factorization 3 := exp3.trans
    (Nat.factorization_le_factorization_mul_left (pow_ne_zero _ hq.ne_zero) 3)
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
  have eu : n.factorization 3 < 20 := by
    dsimp [n]
    rw [Nat.factorization_mul bp (pow_ne_zero _ hq.ne_zero),Nat.factorization_pow,hq.factorization]
    simpa [q3.ne,q3.ne'] using expU
  obtain ⟨ne,mp,cap,hi,se,small⟩ := cofactor_facts bound odd abundant primitive ep coords
  have lu : xs.length < 12 := by
    by_contra! bad
    have v := le_trans ((tailMinimum_mono_length (by decide : 1 ≤ 5)) bad)
      ((tailMinimum_le_number tail repeated).trans cap)
    exact (by decide +kernel : ¬ tailMinimum 5 12 ≤ 209075158128768) v
  have qu : q ≤ 590000 := by
    have sq := square_bound tail repeated qmem (by decide)
    change 5^(xs.length-1)*q^2 ≤ number xs at sq
    by_contra! bad
    have v := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<5) (by omega : 4 ≤ xs.length-1))
      (Nat.pow_le_pow_left bad.le 2)
    exact (by decide : ¬5^4*590000^2 ≤ 209075158128768) (v.trans (sq.trans cap))
  have ub : ∀ h, Nat.Prime h → h ∣ n → h ≤ 590000 := by
    intro h ph dv
    rcases ph.dvd_mul.mp dv with left|right
    · exact (largest h (Nat.mem_primeFactors.mpr ⟨ph,left,bp⟩)).le.trans qu
    · exact ((Nat.prime_dvd_prime_iff_eq ph hq).mp (ph.dvd_of_dvd_pow right)).le.trans qu
  have ab : 2*n < ∑ d ∈ n.divisors,d := Nat.abundant_iff_sum_divisors.mp abundant
  let z := (∑ d ∈ n.divisors,d) - 2*n
  have eq : powerSum 3 (n.factorization 3)*divisorSum xs = 2*n+z := by
    rw [←se]
    exact (Nat.add_sub_of_le ab.le).symm
  obtain ⟨u,au⟩ := Nat.exists_eq_add_of_le ep
  rw [au] at ne eq
  obtain _ | ⟨⟨p,i⟩, _ | ⟨⟨r,l⟩, _ | ⟨⟨t,k⟩,ys⟩⟩⟩ := xs <;> simp only [List.length_cons,List.length_nil] at len lu
  all_goals try omega
  have ip := tail.2.2.2.2.1
  have lp := tail.2.2.2.2.2.2.2.2.2.1
  have kp := tail.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  cases i with
  | zero => contradiction
  | succ i =>
    cases l with
    | zero => contradiction
    | succ l =>
      cases k with
      | zero => contradiction
      | succ k =>
        exact core (u:=u) (xs:=ys) (i:=i) (j:=l) (k:=k) (p:=p) (q:=r) (t:=t) (z:=z)
          certificate ub (by omega) np bound primitive tail repeated (by omega)
          (by simp only [List.length_cons]; omega) mp cap hi ne eq small

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed5_11 : Seeded case5_11 :=
  start (g:=22) (k:=67) (n:=165809519) (last:=33)
    (L:=[1, 3, 5, 9, 11, 15, 27, 33])
    (D:=[45, 55, 81, 99, 135, 165, 243, 297, 405, 495, 729, 891, 1215, 1485, 2187, 2673, 3645, 4455, 6561, 8019, 10935, 13365, 19683, 24057, 32805, 40095, 59049, 72171, 98415, 120285, 177147, 216513, 295245, 360855, 531441, 649539, 885735, 1082565, 1594323, 1948617, 2657205, 3247695, 4782969, 5845851, 7971615, 9743085, 17537553, 23914845, 29229255, 52612659]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed5_13 : Seeded case5_13 :=
  start (g:=11) (k:=50) (n:=188130049) (last:=27)
    (L:=[1, 3, 5, 9, 13, 15, 27])
    (D:=[39, 45, 65, 81, 117, 135, 195, 243, 351, 405, 585, 729, 1053, 1215, 1755, 2187, 3159, 3645, 5265, 6561, 9477, 10935, 15795, 19683, 28431, 32805, 47385, 59049, 85293, 98415, 142155, 177147, 255879, 295245, 426465, 531441, 767637, 885735, 1279395, 1594323, 2302911, 2657205, 3838185, 4782969, 6908733, 7971615, 11514555, 20726199, 23914845, 34543665, 62178597]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed5_17 : Seeded case5_17 :=
  start (g:=11) (k:=38) (n:=232771092) (last:=17)
    (L:=[1, 3, 5, 9, 15, 17])
    (D:=[27, 45, 51, 81, 85, 135, 153, 243, 255, 405, 459, 729, 765, 1215, 1377, 2187, 2295, 3645, 4131, 6561, 6885, 10935, 12393, 19683, 20655, 32805, 37179, 59049, 61965, 98415, 111537, 177147, 185895, 295245, 334611, 531441, 557685, 885735, 1003833, 1594323, 1673055, 2657205, 3011499, 4782969, 5019165, 7971615, 9034497, 15057495, 23914845, 27103491, 45172485, 81310473]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed5_19 : Seeded case5_19 :=
  start (g:=26) (k:=83) (n:=255091579) (last:=45)
    (L:=[1, 3, 5, 9, 15, 19, 27, 45])
    (D:=[57, 81, 95, 135, 171, 243, 285, 405, 513, 729, 855, 1215, 1539, 2187, 2565, 3645, 4617, 6561, 7695, 10935, 13851, 19683, 23085, 32805, 41553, 59049, 69255, 98415, 124659, 177147, 207765, 295245, 373977, 531441, 623295, 885735, 1121931, 1594323, 1869885, 2657205, 3365793, 4782969, 5609655, 7971615, 10097379, 16828965, 23914845, 30292137, 50486895, 90876411]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed5_23 : Seeded case5_23 :=
  start (g:=34) (k:=115) (n:=299732570) (last:=69)
    (L:=[1, 3, 5, 9, 15, 23, 27, 45, 69])
    (D:=[81, 115, 135, 207, 243, 345, 405, 621, 729, 1035, 1215, 1863, 2187, 3105, 3645, 5589, 6561, 9315, 10935, 16767, 19683, 27945, 32805, 50301, 59049, 83835, 98415, 150903, 177147, 251505, 295245, 452709, 531441, 754515, 885735, 1358127, 1594323, 2263545, 2657205, 4074381, 4782969, 6790635, 7971615, 12223143, 20371905, 23914845, 36669429, 61115715, 110008287]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed5_29 : Seeded case5_29 :=
  start (g:=67) (k:=202) (n:=366694100) (last:=87)
    (L:=[1, 3, 5, 9, 15, 27, 29, 45, 81, 87])
    (D:=[135, 145, 243, 261, 405, 435, 729, 783, 1215, 1305, 2187, 2349, 3645, 3915, 6561, 7047, 10935, 11745, 19683, 21141, 32805, 35235, 59049, 63423, 98415, 105705, 177147, 190269, 295245, 317115, 531441, 570807, 885735, 951345, 1594323, 1712421, 2657205, 2854035, 4782969, 5137263, 7971615, 8562105, 15411789, 23914845, 25686315, 46235367, 77058945, 138706101]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed5_31 : Seeded case5_31 :=
  start (g:=38) (k:=131) (n:=389014630) (last:=81)
    (L:=[1, 3, 5, 9, 15, 27, 31, 45, 81])
    (D:=[93, 135, 155, 243, 279, 405, 465, 729, 837, 1215, 1395, 2187, 2511, 3645, 4185, 6561, 7533, 10935, 12555, 19683, 22599, 32805, 37665, 59049, 67797, 98415, 112995, 177147, 203391, 295245, 338985, 531441, 610173, 885735, 1016955, 1594323, 1830519, 2657205, 3050865, 4782969, 5491557, 7971615, 9152595, 16474671, 23914845, 27457785, 49424013, 82373355, 148272039]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed5_37 : Seeded case5_37 :=
  start (g:=71) (k:=206) (n:=455976136) (last:=111)
    (L:=[1, 3, 5, 9, 15, 27, 37, 45, 81, 111])
    (D:=[135, 185, 243, 333, 405, 555, 729, 999, 1215, 1665, 2187, 2997, 3645, 4995, 6561, 8991, 10935, 14985, 19683, 26973, 32805, 44955, 59049, 80919, 98415, 134865, 177147, 242757, 295245, 404595, 531441, 728271, 885735, 1213785, 1594323, 2184813, 2657205, 3641355, 4782969, 6554439, 7971615, 10924065, 19663317, 23914845, 32772195, 58989951, 98316585, 176969853]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed5_41 : Seeded case5_41 :=
  start (g:=79) (k:=214) (n:=500617160) (last:=123)
    (L:=[1, 3, 5, 9, 15, 27, 41, 45, 81, 123])
    (D:=[135, 205, 243, 369, 405, 615, 729, 1107, 1215, 1845, 2187, 3321, 3645, 5535, 6561, 9963, 10935, 16605, 19683, 29889, 32805, 49815, 59049, 89667, 98415, 149445, 177147, 269001, 295245, 448335, 531441, 807003, 885735, 1345005, 1594323, 2421009, 2657205, 4035015, 4782969, 7263027, 7971615, 12105045, 21789081, 23914845, 36315135, 65367243, 108945405, 196101729]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed5_43 : Seeded case5_43 :=
  start (g:=38) (k:=167) (n:=522937750) (last:=81)
    (L:=[1, 3, 5, 9, 15, 27, 43, 45, 81])
    (D:=[129, 135, 215, 243, 387, 405, 645, 729, 1161, 1215, 1935, 2187, 3483, 3645, 5805, 6561, 10449, 10935, 17415, 19683, 31347, 32805, 52245, 59049, 94041, 98415, 156735, 177147, 282123, 295245, 470205, 531441, 846369, 885735, 1410615, 1594323, 2539107, 2657205, 4231845, 4782969, 7617321, 7971615, 12695535, 22851963, 23914845, 38086605, 68555889, 114259815, 205667667]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed5_47 : Seeded case5_47 :=
  start (g:=38) (k:=173) (n:=567578784) (last:=81)
    (L:=[1, 3, 5, 9, 15, 27, 45, 47, 81])
    (D:=[135, 141, 235, 243, 405, 423, 705, 729, 1215, 1269, 2115, 2187, 3645, 3807, 6345, 6561, 10935, 11421, 19035, 19683, 32805, 34263, 57105, 59049, 98415, 102789, 171315, 177147, 295245, 308367, 513945, 531441, 885735, 925101, 1541835, 1594323, 2657205, 2775303, 4625505, 4782969, 7971615, 8325909, 13876515, 23914845, 24977727, 41629545, 74933181, 124888635, 224799543]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed5_53 : Seeded case5_53 :=
  start (g:=79) (k:=238) (n:=634540256) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 45, 53, 81, 135])
    (D:=[159, 243, 265, 405, 477, 729, 795, 1215, 1431, 2187, 2385, 3645, 4293, 6561, 7155, 10935, 12879, 19683, 21465, 32805, 38637, 59049, 64395, 98415, 115911, 177147, 193185, 295245, 347733, 531441, 579555, 885735, 1043199, 1594323, 1738665, 2657205, 3129597, 4782969, 5215995, 7971615, 9388791, 15647985, 23914845, 28166373, 46943955, 84499119, 140831865, 253497357]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed5_59 : Seeded case5_59 :=
  start (g:=38) (k:=119) (n:=1171827180) (last:=59)
    (L:=[1, 3, 5, 9, 15, 27, 45, 59])
    (D:=[81, 135, 177, 243, 295, 405, 531, 729, 885, 1215, 1593, 2187, 2655, 3645, 4779, 6561, 7965, 10935, 14337, 19683, 23895, 32805, 43011, 59049, 71685, 98415, 129033, 177147, 215055, 295245, 387099, 531441, 645165, 885735, 1161297, 1594323, 1935495, 2657205, 3483891, 4782969, 5806485, 7971615, 10451673, 17419455, 23914845, 31355019, 52258365, 94065057, 156775095, 282195171, 470325285]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed5_61 : Seeded case5_61 :=
  start (g:=83) (k:=266) (n:=1210090855) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 45, 61, 81, 135])
    (D:=[183, 243, 305, 405, 549, 729, 915, 1215, 1647, 2187, 2745, 3645, 4941, 6561, 8235, 10935, 14823, 19683, 24705, 32805, 44469, 59049, 74115, 98415, 133407, 177147, 222345, 295245, 400221, 531441, 667035, 885735, 1200663, 1594323, 2001105, 2657205, 3601989, 4782969, 6003315, 7971615, 10805967, 18009945, 23914845, 32417901, 54029835, 97253703, 162089505, 291761109, 486268515]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed5_67 : Seeded case5_67 :=
  start (g:=38) (k:=119) (n:=1324882156) (last:=67)
    (L:=[1, 3, 5, 9, 15, 27, 45, 67])
    (D:=[81, 135, 201, 243, 335, 405, 603, 729, 1005, 1215, 1809, 2187, 3015, 3645, 5427, 6561, 9045, 10935, 16281, 19683, 27135, 32805, 48843, 59049, 81405, 98415, 146529, 177147, 244215, 295245, 439587, 531441, 732645, 885735, 1318761, 1594323, 2197935, 2657205, 3956283, 4782969, 6593805, 7971615, 11868849, 19781415, 23914845, 35606547, 59344245, 106819641, 178032735, 320458923, 534098205]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed5_71 : Seeded case5_71 :=
  start (g:=67) (k:=280) (n:=1401409589) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 45, 71, 81, 135])
    (D:=[213, 243, 355, 405, 639, 729, 1065, 1215, 1917, 2187, 3195, 3645, 5751, 6561, 9585, 10935, 17253, 19683, 28755, 32805, 51759, 59049, 86265, 98415, 155277, 177147, 258795, 295245, 465831, 531441, 776385, 885735, 1397493, 1594323, 2329155, 2657205, 4192479, 4782969, 6987465, 7971615, 12577437, 20962395, 23914845, 37732311, 62887185, 113196933, 188661555, 339590799, 565984665]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed5_73 : Seeded case5_73 :=
  start (g:=107) (k:=350) (n:=1439673184) (last:=219)
    (L:=[1, 3, 5, 9, 15, 27, 45, 73, 81, 135, 219])
    (D:=[243, 365, 405, 657, 729, 1095, 1215, 1971, 2187, 3285, 3645, 5913, 6561, 9855, 10935, 17739, 19683, 29565, 32805, 53217, 59049, 88695, 98415, 159651, 177147, 266085, 295245, 478953, 531441, 798255, 885735, 1436859, 1594323, 2394765, 2657205, 4310577, 4782969, 7184295, 7971615, 12931731, 21552885, 23914845, 38795193, 64658655, 116385579, 193975965, 349156737, 581927895]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed5_79 : Seeded case5_79 :=
  start (g:=71) (k:=308) (n:=1554464593) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 45, 79, 81, 135])
    (D:=[237, 243, 395, 405, 711, 729, 1185, 1215, 2133, 2187, 3555, 3645, 6399, 6561, 10665, 10935, 19197, 19683, 31995, 32805, 57591, 59049, 95985, 98415, 172773, 177147, 287955, 295245, 518319, 531441, 863865, 885735, 1554957, 1594323, 2591595, 2657205, 4664871, 4782969, 7774785, 7971615, 13994613, 23324355, 23914845, 41983839, 69973065, 125951517, 209919195, 377854551, 629757585]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed7_11 : Seeded case7_11 :=
  start (g:=26) (k:=103) (n:=197695932) (last:=63)
    (L:=[1, 3, 7, 9, 11, 21, 27, 33, 63])
    (D:=[77, 81, 99, 189, 231, 243, 297, 567, 693, 729, 891, 1701, 2079, 2187, 2673, 5103, 6237, 6561, 8019, 15309, 18711, 19683, 24057, 45927, 56133, 59049, 72171, 137781, 168399, 177147, 216513, 413343, 505197, 531441, 649539, 1240029, 1515591, 1594323, 1948617, 3720087, 4546773, 4782969, 5845851, 11160261, 13640319, 17537553, 33480783, 40920957, 52612659]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed7_13 : Seeded case7_13 :=
  start (g:=18) (k:=57) (n:=223205140) (last:=27)
    (L:=[1, 3, 7, 9, 13, 21, 27])
    (D:=[39, 63, 81, 91, 117, 189, 243, 273, 351, 567, 729, 819, 1053, 1701, 2187, 2457, 3159, 5103, 6561, 7371, 9477, 15309, 19683, 22113, 28431, 45927, 59049, 66339, 85293, 137781, 177147, 199017, 255879, 413343, 531441, 597051, 767637, 1240029, 1594323, 1791153, 2302911, 3720087, 4782969, 5373459, 6908733, 11160261, 16120377, 20726199, 33480783, 48361131, 62178597]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed7_17 : Seeded case7_17 :=
  start (g:=23) (k:=86) (n:=463947871) (last:=51)
    (L:=[1, 3, 7, 9, 17, 21, 27, 51])
    (D:=[63, 81, 119, 153, 189, 243, 357, 459, 567, 729, 1071, 1377, 1701, 2187, 3213, 4131, 5103, 6561, 9639, 12393, 15309, 19683, 28917, 37179, 45927, 59049, 86751, 111537, 137781, 177147, 260253, 334611, 413343, 531441, 780759, 1003833, 1240029, 1594323, 2342277, 3011499, 3720087, 4782969, 7026831, 9034497, 11160261, 21080493, 27103491, 33480783, 63241479, 81310473, 189724437]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed7_19 : Seeded case7_19 :=
  start (g:=45) (k:=126) (n:=511777522) (last:=63)
    (L:=[1, 3, 7, 9, 19, 21, 27, 57, 63])
    (D:=[81, 133, 171, 189, 243, 399, 513, 567, 729, 1197, 1539, 1701, 2187, 3591, 4617, 5103, 6561, 10773, 13851, 15309, 19683, 32319, 41553, 45927, 59049, 96957, 124659, 137781, 177147, 290871, 373977, 413343, 531441, 872613, 1121931, 1240029, 1594323, 2617839, 3365793, 3720087, 4782969, 7853517, 10097379, 11160261, 23560551, 30292137, 33480783, 70681653, 90876411, 212044959]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed7_23 : Seeded case7_23 :=
  start (g:=18) (k:=99) (n:=607436843) (last:=69)
    (L:=[1, 3, 7, 9, 21, 23, 27, 63, 69])
    (D:=[81, 161, 189, 207, 243, 483, 567, 621, 729, 1449, 1701, 1863, 2187, 4347, 5103, 5589, 6561, 13041, 15309, 16767, 19683, 39123, 45927, 50301, 59049, 117369, 137781, 150903, 177147, 352107, 413343, 452709, 531441, 1056321, 1240029, 1358127, 1594323, 3168963, 3720087, 4074381, 4782969, 9506889, 11160261, 12223143, 28520667, 33480783, 36669429, 85562001, 110008287, 256686003]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed7_29 : Seeded case7_29 :=
  start (g:=26) (k:=107) (n:=750925960) (last:=63)
    (L:=[1, 3, 7, 9, 21, 27, 29, 63])
    (D:=[81, 87, 189, 203, 243, 261, 567, 609, 729, 783, 1701, 1827, 2187, 2349, 5103, 5481, 6561, 7047, 15309, 16443, 19683, 21141, 45927, 49329, 59049, 63423, 137781, 147987, 177147, 190269, 413343, 443961, 531441, 570807, 1240029, 1331883, 1594323, 1712421, 3720087, 3995649, 4782969, 5137263, 11160261, 11986947, 15411789, 33480783, 35960841, 46235367, 107882523, 138706101, 323647569]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed7_31 : Seeded case7_31 :=
  start (g:=54) (k:=150) (n:=798755602) (last:=81)
    (L:=[1, 3, 7, 9, 21, 27, 31, 63, 81])
    (D:=[93, 189, 217, 243, 279, 567, 651, 729, 837, 1701, 1953, 2187, 2511, 5103, 5859, 6561, 7533, 15309, 17577, 19683, 22599, 45927, 52731, 59049, 67797, 137781, 158193, 177147, 203391, 413343, 474579, 531441, 610173, 1240029, 1423737, 1594323, 1830519, 3720087, 4271211, 4782969, 5491557, 11160261, 12813633, 16474671, 33480783, 38440899, 49424013, 115322697, 148272039, 345968091]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed7_37 : Seeded case7_37 :=
  start (g:=42) (k:=123) (n:=942244696) (last:=63)
    (L:=[1, 3, 7, 9, 21, 27, 37, 63])
    (D:=[81, 111, 189, 243, 259, 333, 567, 729, 777, 999, 1701, 2187, 2331, 2997, 5103, 6561, 6993, 8991, 15309, 19683, 20979, 26973, 45927, 59049, 62937, 80919, 137781, 177147, 188811, 242757, 413343, 531441, 566433, 728271, 1240029, 1594323, 1699299, 2184813, 3720087, 4782969, 5097897, 6554439, 11160261, 15293691, 19663317, 33480783, 45881073, 58989951, 137643219, 176969853, 412929657]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed7_41 : Seeded case7_41 :=
  start (g:=86) (k:=275) (n:=1037904004) (last:=123)
    (L:=[1, 3, 7, 9, 21, 27, 41, 63, 81, 123])
    (D:=[189, 243, 287, 369, 567, 729, 861, 1107, 1701, 2187, 2583, 3321, 5103, 6561, 7749, 9963, 15309, 19683, 23247, 29889, 45927, 59049, 69741, 89667, 137781, 177147, 209223, 269001, 413343, 531441, 627669, 807003, 1240029, 1594323, 1883007, 2421009, 3720087, 4782969, 5649021, 7263027, 11160261, 16947063, 21789081, 33480783, 50841189, 65367243, 152523567, 196101729, 457570701]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed11_13 : Seeded case11_13 :=
  start (g:=68) (k:=185) (n:=521343406) (last:=99)
    (L:=[1, 3, 9, 11, 13, 27, 33, 39, 81, 99])
    (D:=[117, 143, 243, 297, 351, 429, 729, 891, 1053, 1287, 2187, 2673, 3159, 3861, 6561, 8019, 9477, 11583, 19683, 24057, 28431, 34749, 59049, 72171, 85293, 104247, 177147, 216513, 255879, 312741, 531441, 649539, 767637, 938223, 1594323, 1948617, 2302911, 2814669, 4782969, 5845851, 6908733, 8444007, 17537553, 20726199, 25332021, 52612659, 62178597, 75996063, 227988189]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed11_17 : Seeded case11_17 :=
  start (g:=76) (k:=229) (n:=655266542) (last:=99)
    (L:=[1, 3, 9, 11, 17, 27, 33, 51, 81, 99])
    (D:=[153, 187, 243, 297, 459, 561, 729, 891, 1377, 1683, 2187, 2673, 4131, 5049, 6561, 8019, 12393, 15147, 19683, 24057, 37179, 45441, 59049, 72171, 111537, 136323, 177147, 216513, 334611, 408969, 531441, 649539, 1003833, 1226907, 1594323, 1948617, 3011499, 3680721, 4782969, 5845851, 9034497, 11042163, 17537553, 27103491, 33126489, 52612659, 81310473, 99379467, 298138401]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed11_19 : Seeded case11_19 :=
  start (g:=35) (k:=116) (n:=722228155) (last:=57)
    (L:=[1, 3, 9, 11, 19, 27, 33, 57])
    (D:=[81, 99, 171, 209, 243, 297, 513, 627, 729, 891, 1539, 1881, 2187, 2673, 4617, 5643, 6561, 8019, 13851, 16929, 19683, 24057, 41553, 50787, 59049, 72171, 124659, 152361, 177147, 216513, 373977, 457083, 531441, 649539, 1121931, 1371249, 1594323, 1948617, 3365793, 4113747, 4782969, 5845851, 10097379, 12341241, 17537553, 30292137, 37023723, 52612659, 90876411, 111071169, 333213507]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed11_23 : Seeded case11_23 :=
  start (g:=88) (k:=331) (n:=856151075) (last:=207)
    (L:=[1, 3, 9, 11, 23, 27, 33, 69, 81, 99, 207])
    (D:=[243, 253, 297, 621, 729, 759, 891, 1863, 2187, 2277, 2673, 5589, 6561, 6831, 8019, 16767, 19683, 20493, 24057, 50301, 59049, 61479, 72171, 150903, 177147, 184437, 216513, 452709, 531441, 553311, 649539, 1358127, 1594323, 1659933, 1948617, 4074381, 4782969, 4979799, 5845851, 12223143, 14939397, 17537553, 36669429, 44818191, 52612659, 110008287, 134454573, 403363719]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed11_29 : Seeded case11_29 :=
  start (g:=106) (k:=367) (n:=1057035713) (last:=243)
    (L:=[1, 3, 9, 11, 27, 29, 33, 81, 87, 99, 243])
    (D:=[261, 297, 319, 729, 783, 891, 957, 2187, 2349, 2673, 2871, 6561, 7047, 8019, 8613, 19683, 21141, 24057, 25839, 59049, 63423, 72171, 77517, 177147, 190269, 216513, 232551, 531441, 570807, 649539, 697653, 1594323, 1712421, 1948617, 2092959, 4782969, 5137263, 5845851, 6278877, 15411789, 17537553, 18836631, 46235367, 52612659, 56509893, 138706101, 169529679, 508589037]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed11_31 : Seeded case11_31 :=
  start (g:=98) (k:=377) (n:=1123997269) (last:=243)
    (L:=[1, 3, 9, 11, 27, 31, 33, 81, 93, 99, 243])
    (D:=[279, 297, 341, 729, 837, 891, 1023, 2187, 2511, 2673, 3069, 6561, 7533, 8019, 9207, 19683, 22599, 24057, 27621, 59049, 67797, 72171, 82863, 177147, 203391, 216513, 248589, 531441, 610173, 649539, 745767, 1594323, 1830519, 1948617, 2237301, 4782969, 5491557, 5845851, 6711903, 16474671, 17537553, 20135709, 49424013, 52612659, 60407127, 148272039, 181221381, 543664143]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed13_17 : Seeded case13_17 :=
  start (g:=46) (k:=163) (n:=750925929) (last:=81)
    (L:=[1, 3, 9, 13, 17, 27, 39, 51, 81])
    (D:=[117, 153, 221, 243, 351, 459, 663, 729, 1053, 1377, 1989, 2187, 3159, 4131, 5967, 6561, 9477, 12393, 17901, 19683, 28431, 37179, 53703, 59049, 85293, 111537, 161109, 177147, 255879, 334611, 483327, 531441, 767637, 1003833, 1449981, 1594323, 2302911, 3011499, 4349943, 4782969, 6908733, 9034497, 13049829, 20726199, 27103491, 39149487, 62178597, 81310473, 117448461, 352345383]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed13_19 : Seeded case13_19 :=
  start (g:=54) (k:=171) (n:=827453419) (last:=81)
    (L:=[1, 3, 9, 13, 19, 27, 39, 57, 81])
    (D:=[117, 171, 243, 247, 351, 513, 729, 741, 1053, 1539, 2187, 2223, 3159, 4617, 6561, 6669, 9477, 13851, 19683, 20007, 28431, 41553, 59049, 60021, 85293, 124659, 177147, 180063, 255879, 373977, 531441, 540189, 767637, 1121931, 1594323, 1620567, 2302911, 3365793, 4782969, 4861701, 6908733, 10097379, 14585103, 20726199, 30292137, 43755309, 62178597, 90876411, 131265927, 393797781]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed13_23 : Seeded case13_23 :=
  start (g:=77) (k:=284) (n:=980508379) (last:=117)
    (L:=[1, 3, 9, 13, 23, 27, 39, 69, 81, 117])
    (D:=[207, 243, 299, 351, 621, 729, 897, 1053, 1863, 2187, 2691, 3159, 5589, 6561, 8073, 9477, 16767, 19683, 24219, 28431, 50301, 59049, 72657, 85293, 150903, 177147, 217971, 255879, 452709, 531441, 653913, 767637, 1358127, 1594323, 1961739, 2302911, 4074381, 4782969, 5885217, 6908733, 12223143, 17655651, 20726199, 36669429, 52966953, 62178597, 110008287, 158900859, 476702577]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed17_19 : Seeded case17_19 :=
  start (g:=146) (k:=389) (n:=1037903893) (last:=171)
    (L:=[1, 3, 9, 17, 19, 27, 51, 57, 81, 153, 171])
    (D:=[243, 323, 459, 513, 729, 969, 1377, 1539, 2187, 2907, 4131, 4617, 6561, 8721, 12393, 13851, 19683, 26163, 37179, 41553, 59049, 78489, 111537, 124659, 177147, 235467, 334611, 373977, 531441, 706401, 1003833, 1121931, 1594323, 2119203, 3011499, 3365793, 4782969, 6357609, 9034497, 10097379, 19072827, 27103491, 30292137, 57218481, 81310473, 90876411, 171655443, 514966329]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan5_11 : scan case5_11 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan5_13 : scan case5_13 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan5_17 : scan case5_17 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan5_19 : scan case5_19 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan5_23 : scan case5_23 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan5_29 : scan case5_29 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan5_31 : scan case5_31 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan5_37 : scan case5_37 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan5_41 : scan case5_41 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan5_43 : scan case5_43 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan5_47 : scan case5_47 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan5_53 : scan case5_53 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan5_59 : scan case5_59 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan5_61 : scan case5_61 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan5_67 : scan case5_67 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan5_71 : scan case5_71 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan5_73 : scan case5_73 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan5_79 : scan case5_79 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan7_11 : scan case7_11 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan7_13 : scan case7_13 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan7_17 : scan case7_17 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan7_19 : scan case7_19 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan7_23 : scan case7_23 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan7_29 : scan case7_29 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan7_31 : scan case7_31 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan7_37 : scan case7_37 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan7_41 : scan case7_41 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan11_13 : scan case11_13 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan11_17 : scan case11_17 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan11_19 : scan case11_19 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan11_23 : scan case11_23 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan11_29 : scan case11_29 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan11_31 : scan case11_31 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan13_17 : scan case13_17 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan13_19 : scan case13_19 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan13_23 : scan case13_23 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan17_19 : scan case17_19 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem verified : ∀ C ∈ casesList, Seeded C ∧ scan C = true := by
  simp only [casesList,List.forall_mem_cons]
  exact ⟨⟨seed5_11,scan5_11⟩,
    ⟨seed5_13,scan5_13⟩,
    ⟨seed5_17,scan5_17⟩,
    ⟨seed5_19,scan5_19⟩,
    ⟨seed5_23,scan5_23⟩,
    ⟨seed5_29,scan5_29⟩,
    ⟨seed5_31,scan5_31⟩,
    ⟨seed5_37,scan5_37⟩,
    ⟨seed5_41,scan5_41⟩,
    ⟨seed5_43,scan5_43⟩,
    ⟨seed5_47,scan5_47⟩,
    ⟨seed5_53,scan5_53⟩,
    ⟨seed5_59,scan5_59⟩,
    ⟨seed5_61,scan5_61⟩,
    ⟨seed5_67,scan5_67⟩,
    ⟨seed5_71,scan5_71⟩,
    ⟨seed5_73,scan5_73⟩,
    ⟨seed5_79,scan5_79⟩,
    ⟨seed7_11,scan7_11⟩,
    ⟨seed7_13,scan7_13⟩,
    ⟨seed7_17,scan7_17⟩,
    ⟨seed7_19,scan7_19⟩,
    ⟨seed7_23,scan7_23⟩,
    ⟨seed7_29,scan7_29⟩,
    ⟨seed7_31,scan7_31⟩,
    ⟨seed7_37,scan7_37⟩,
    ⟨seed7_41,scan7_41⟩,
    ⟨seed11_13,scan11_13⟩,
    ⟨seed11_17,scan11_17⟩,
    ⟨seed11_19,scan11_19⟩,
    ⟨seed11_23,scan11_23⟩,
    ⟨seed11_29,scan11_29⟩,
    ⟨seed11_31,scan11_31⟩,
    ⟨seed13_17,scan13_17⟩,
    ⟨seed13_19,scan13_19⟩,
    ⟨seed13_23,scan13_23⟩,
    ⟨seed17_19,scan17_19⟩,by simp⟩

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

end OMA.Three14

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro b q j low high hb hq _hq3 _cop largest _n bound odd abundant primitive _three many
  intro _E _P _D _r _R _G _hd _hr _eq _lo _hi _gap _dvd _pos _cover
  exact OMA.Three14.filtered abundant (OMA.Three14.represent OMA.Three14.verified
    b q j hb hq largest low high bound odd abundant primitive many)

