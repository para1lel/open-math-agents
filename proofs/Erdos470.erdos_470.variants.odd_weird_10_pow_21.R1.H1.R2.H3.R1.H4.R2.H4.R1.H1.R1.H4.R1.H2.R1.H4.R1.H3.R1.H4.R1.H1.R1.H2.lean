import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1

/-
A nine-prime integer can be treated using just the first four distinct primes.
At each possible prefix we compute a central interval of proper-divisor sums.
The remaining five primes are handled symbolically, using the size cap until
the last one, where deficiency of the prefix supplies a stronger lower bound.
For small missing sums we use congruences and a separate check at excess 42.

Coordinate, ranked prime bounds, subset sum and lifting lemmas adapted from
@tic-top PR #272421, its cited sibling at
https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H3.lean
and our earlier seven-prime proof.
-/

namespace OddWeirdSubproblems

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

structure Slot where
  prime : ℕ
  exponent : ℕ
  fixed : Bool

def Slot.Fits (s : Slot) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.prime = x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

def Slot.upper (s : Slot) : ℚ :=
  if s.fixed then index s.prime s.exponent else limitingIndex s.prime

def Slot.minimum (s : Slot) : ℕ × ℕ := (s.prime, s.exponent)

def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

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

theorem slot_index_le {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) :
    index x.1 x.2 ≤ s.upper := by
  obtain ⟨hp, hs, _, he⟩ := h
  cases hf : s.fixed
  · simpa [Slot.upper, hf, hs] using (index_le_limitingIndex (e := x.2) hp.one_lt)
  · simp [Slot.upper, hf, hs, he hf]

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

theorem slot_prod_upper {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ss.map Slot.upper).prod := by
  induction h with
  | nil => simp
  | cons h₁ _ ih =>
    simp only [List.map_cons, List.prod_cons]
    refine mul_le_mul (slot_index_le h₁) ih ?_ ((index_nonneg _ _).trans (slot_index_le h₁))
    exact coordinate_prod_nonneg _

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

theorem exists_fit_of_mem {s : Slot} {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hm : s ∈ ss) : ∃ x ∈ xs, s.Fits x := by
  induction h with
  | nil => simp at hm
  | @cons t x ts xs hfit ht ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨x, by simp, hfit⟩
    · obtain ⟨y, hy, hsy⟩ := ih hm
      exact ⟨y, List.mem_cons_of_mem _ hy, hsy⟩

theorem minimum_valid {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hxs : PrimeCoordinates xs) :
    PrimeCoordinates (ss.map Slot.minimum) := by
  induction h with
  | nil => simp [PrimeCoordinates]
  | @cons s x ss xs hfit ht ih =>
    obtain ⟨hp, hpw⟩ := hxs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hpw
    obtain ⟨htp, htw⟩ := ih ⟨fun y hy => hp y (List.mem_cons_of_mem _ hy), htail⟩
    constructor
    · simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨by simpa only [Slot.minimum, hfit.2.1] using hfit.1, htp⟩
    · simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, htw⟩
      intro y hy
      obtain ⟨t, htmem, rfl⟩ := List.mem_map.mp hy
      obtain ⟨z, hzmem, hzfit⟩ := exists_fit_of_mem ht htmem
      simpa only [Slot.minimum, hfit.2.1, hzfit.2.1] using horder z hzmem

structure Box where
  slots : List Slot
  next : ℕ
  remaining : ℕ

def Box.Matches (b : Box) (xs ys : Coordinates) : Prop :=
  List.Forall₂ Slot.Fits b.slots xs ∧ TailFits b.next ys ∧ ys.length = b.remaining

def Box.minimum (b : Box) : Coordinates := b.slots.map Slot.minimum

def Slot.upperNum (s : Slot) : ℕ :=
  if s.fixed then powerSum s.prime s.exponent else s.prime

def Slot.upperDen (s : Slot) : ℕ :=
  if s.fixed then s.prime ^ s.exponent else s.prime - 1

theorem Slot.upper_eq (s : Slot) (hp : 1 < s.prime) :
    s.upper = (s.upperNum : ℚ) / (s.upperDen : ℚ) := by
  cases hs : s.fixed
  · have h : 1 ≤ s.prime := by omega
    simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, limitingIndex, Nat.cast_sub h]
  · simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, index]

theorem slot_upper_eq {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    (ss.map Slot.upper).prod = ((ss.map Slot.upperNum).prod : ℚ) /
      ((ss.map Slot.upperDen).prod : ℚ) := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [s.upper_eq (h s (by simp)), ih (fun t ht => h t (by simp [ht])), div_mul_div_comm]

theorem Slot.upperDen_pos (s : Slot) (hp : 1 < s.prime) : 0 < s.upperDen := by
  unfold Slot.upperDen
  split
  · exact pow_pos (by omega) _
  · omega

theorem slot_den_pos {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    0 < (ss.map Slot.upperDen).prod := by
  induction ss with
  | nil => decide
  | cons s ss ih =>
    exact Nat.mul_pos (s.upperDen_pos (h s (by simp))) (ih (fun t ht => h t (by simp [ht])))

theorem primeCoordinates_left {xs ys : Coordinates} (h : PrimeCoordinates (xs ++ ys)) :
    PrimeCoordinates xs :=
  ⟨fun x hx => h.1 x (List.mem_append_left _ hx), (List.pairwise_append.mp h.2).1⟩

def tightlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: as => decide (a < b) && tightlySorted (b :: as)

theorem tightlySorted_pairwise {ds : List ℕ} (h : tightlySorted ds = true) :
    ds.Pairwise (· < ·) := by
  induction ds with
  | nil => exact .nil
  | cons a ds ih =>
    cases ds with
    | nil => exact .cons (by simp) .nil
    | cons b ds =>
      simp only [tightlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      refine .cons ?_ hpw
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

theorem tightlySorted_nodup {ds : List ℕ} (h : tightlySorted ds = true) : ds.Nodup :=
  (tightlySorted_pairwise h).imp Nat.ne_of_lt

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

def RankFloor : List ℕ → Coordinates → Prop
  | [], _ => True
  | _ :: _, [] => True
  | p :: ps, x :: xs => p ≤ x.1 ∧ RankFloor ps xs

theorem tailFits_weaken {p q : ℕ} {xs : Coordinates} (hp : p ≤ q) (h : TailFits q xs) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨r, e⟩ := x
    obtain ⟨hlo, hpos, hprime, hodd, he, ht⟩ := h
    exact ⟨hp.trans hlo, hpos, hprime, hodd, he, ht⟩

theorem one_le_limitingIndex {p : ℕ} (hp : 1 < p) : 1 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  unfold limitingIndex
  rw [le_div_iff₀ (sub_pos.mpr hp')]
  linarith

theorem floorIndex_ge_one {ps : List ℕ} (hp : ∀ p ∈ ps, 1 < p) :
    1 ≤ (ps.map limitingIndex).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (one_le_limitingIndex (hp p (by simp)))
      (ih (fun q hq => hp q (by simp [hq])))

theorem floorIndex_upper {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : xs.length ≤ ps.length)
    (hp : ∀ p ∈ ps, 1 < p) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ps.map limitingIndex).prod := by
  induction ps generalizing xs with
  | nil =>
    have hn : xs = [] := by simpa using hlen
    simp [hn]
  | cons p ps ih =>
    cases xs with
    | nil => exact floorIndex_ge_one hp
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hpq, ht⟩ := hr
      have hp' := hp p (by simp)
      have hq : 1 < q := hp'.trans_le hpq
      exact mul_le_mul ((index_le_limitingIndex hq).trans (limitingIndex_antitone hp' hpq))
        (ih ht (by simpa using hlen) (fun r hr => hp r (by simp [hr])))
        (coordinate_prod_nonneg _) (limitingIndex_nonneg hp')

theorem subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ} (hv : v ∉ D)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (htouch : a + v ≤ b + 1) :
    ∀ x, a ≤ x → x ≤ b + v → ∃ t ⊆ insert v D, ∑ d ∈ t, d = x := by
  intro x ha hb
  by_cases hx : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x ha hx
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    refine ⟨insert v t, Finset.insert_subset_insert _ ht, ?_⟩
    rw [Finset.sum_insert (fun h => hv (ht h)), hs]
    omega

theorem subsetSumIntervalReflect {D : Finset ℕ} {a b : ℕ}
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (hab : a ≤ b) (hb : b ≤ ∑ d ∈ D, d) :
    ∀ x, (∑ d ∈ D, d) - b ≤ x → x ≤ (∑ d ∈ D, d) - a →
      ∃ t ⊆ D, ∑ d ∈ t, d = x := by
  intro x hlow hhigh
  obtain ⟨t, ht, hs⟩ := hcover ((∑ d ∈ D, d) - x) (by omega) (by omega)
  refine ⟨D \ t, Finset.sdiff_subset, ?_⟩
  have htotal := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  omega

def hasOddFactor (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if n < d * d then false
    else if n % d = 0 then true
    else hasOddFactor n fuel (d + 2)

theorem hasOddFactor_false_of_prime {n : ℕ} (hp : n.Prime) (fuel d : ℕ)
    (hd : 2 ≤ d) : hasOddFactor n fuel d = false := by
  induction fuel generalizing d with
  | zero => rfl
  | succ fuel ih =>
    rw [hasOddFactor]
    split
    · rfl
    · next h =>
      have hlt : d < n := by
        have h₂ := Nat.mul_le_mul_right d hd
        omega
      have hmod : n % d ≠ 0 := by
        intro hmod
        rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h₁ | hn
        · omega
        · omega
      exact (if_neg hmod).trans (ih (d + 2) (by omega))

def mayBeOddPrime (n : ℕ) : Bool := !hasOddFactor n n 3

theorem mayBeOddPrime_of_prime {n : ℕ} (hp : n.Prime) : mayBeOddPrime n = true := by
  simp [mayBeOddPrime, hasOddFactor_false_of_prime hp]

def firstAllowedOdd (p : ℕ) : ℕ → ℕ
  | 0 => p
  | fuel + 1 => if mayBeOddPrime p then p else firstAllowedOdd (p + 2) fuel

theorem firstAllowedOdd_ge (p fuel : ℕ) : p ≤ firstAllowedOdd p fuel := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · rfl
    · exact (Nat.le_add_right _ _).trans (ih _)

theorem firstAllowedOdd_odd {p : ℕ} (hp : Odd p) (fuel : ℕ) : Odd (firstAllowedOdd p fuel) := by
  induction fuel generalizing p with
  | zero => exact hp
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hp
    · exact ih (by obtain ⟨k, hk⟩ := hp; exact ⟨k + 1, by omega⟩)

theorem firstAllowedOdd_le_prime {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (hprime : q.Prime) (hle : p ≤ q) (fuel : ℕ) : firstAllowedOdd p fuel ≤ q := by
  induction fuel generalizing p with
  | zero => exact hle
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hle
    · next h =>
      have hneq : p ≠ q := by
        intro he
        subst q
        exact h (mayBeOddPrime_of_prime hprime)
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ih ⟨a + 1, by omega⟩ (by omega)

def tailPrimeFloor (p : ℕ) : ℕ → List ℕ
  | 0 => []
  | r + 1 =>
    let q := firstAllowedOdd p 32
    q :: tailPrimeFloor (q + 2) r

theorem tailPrimeFloor_length (p r : ℕ) : (tailPrimeFloor p r).length = r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [tailPrimeFloor, List.length_cons, ih]

theorem tailPrimeFloor_gt_one {p : ℕ} (hp : 1 < p) (r : ℕ) :
    ∀ q ∈ tailPrimeFloor p r, 1 < q := by
  induction r generalizing p with
  | zero => simp [tailPrimeFloor]
  | succ r ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp.trans_le (firstAllowedOdd_ge _ _)
    · apply ih (hp.trans_le ((firstAllowedOdd_ge _ _).trans (Nat.le_add_right _ _))) _ hq

theorem tailPrimeFloor_correct {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    (r : ℕ) : RankFloor (tailPrimeFloor p r) xs := by
  induction r generalizing p xs with
  | zero => trivial
  | succ r ih =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hlo, _, hprime, hodd, _, ht'⟩ := ht
      have hfirst := firstAllowedOdd_le_prime hp hodd hprime hlo 32
      have hodd' : Odd (firstAllowedOdd p 32 + 2) := by
        obtain ⟨k, hk⟩ := firstAllowedOdd_odd hp 32
        exact ⟨k + 1, by omega⟩
      exact ⟨hfirst, ih hodd' (tailFits_weaken (by omega) ht')⟩

def rankedUpperNum (b : Box) : ℕ :=
  (b.slots.map Slot.upperNum).prod * (tailPrimeFloor b.next b.remaining).prod

def rankedUpperDen (b : Box) : ℕ :=
  (b.slots.map Slot.upperDen).prod * ((tailPrimeFloor b.next b.remaining).map (· - 1)).prod

private theorem ranked_indices_eq {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    (ps.map limitingIndex).prod = (ps.prod : ℚ) / (((ps.map (· - 1)).prod : ℕ) : ℚ) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp : 1 ≤ p := (h p (by simp)).le.trans (by omega)
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [ih (fun q hq => h q (by simp [hq])), ← div_mul_div_comm, limitingIndex, Nat.cast_sub hp]
    simp

private theorem ranked_floor_den_pos {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    0 < (ps.map (· - 1)).prod := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have hp := h p (by simp)
    exact Nat.mul_pos (by omega : 0 < p - 1) (ih (fun q hq => h q (by simp [hq])))

def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

theorem testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [sum_insert hnot, hs]
      omega

def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := 2 ^ (b + 1 - a) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

theorem cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb

def growIntervalOk (a : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, w :: ws => decide (a + w ≤ b + 1) && growIntervalOk a (b + w) ws

theorem cover_of_growIntervalOk {ds ws : List ℕ} {a b : ℕ}
    (hnodup : (ds ++ ws).Nodup) (hcover : Covered ds.toFinset a b)
    (h : growIntervalOk a b ws = true) :
    Covered (ds ++ ws).toFinset a (b + ws.sum) := by
  induction ws generalizing ds b with
  | nil => simpa using hcover
  | cons w ws ih =>
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have heq : ds ++ w :: ws = (ds ++ [w]) ++ ws := by simp [List.append_assoc]
    rw [heq] at hnodup ⊢
    rw [List.sum_cons, ← Nat.add_assoc]
    apply ih hnodup _ h.2
    have hnot : w ∉ ds.toFinset := by
      intro hw
      have hnd : (ds ++ [w]).Nodup := (List.nodup_append.mp hnodup).1
      exact (List.nodup_append.mp hnd).2.2 _ (List.mem_toFinset.mp hw) _ (by simp) rfl
    have heq' : (ds ++ [w]).toFinset = insert w ds.toFinset := by
      ext d
      simp
    rw [heq']
    exact subsetSumIntervalInsert hnot hcover h.1

theorem cover_mono {D E : Finset ℕ} {a b : ℕ} (hDE : D ⊆ E)
    (h : Covered D a b) : Covered E a b := by
  intro x hx hy
  obtain ⟨t, ht, hs⟩ := h x hx hy
  exact ⟨t, ht.trans hDE, hs⟩

def divisorListOk (n : ℕ) (ds : List ℕ) : Bool :=
  tightlySorted ds && ds.all (fun d => decide (d ∣ n ∧ d < n))

theorem divisorListOk_sound {n : ℕ} {ds : List ℕ} (h : divisorListOk n ds = true) :
    ds.Nodup ∧ ds.toFinset ⊆ n.properDivisors := by
  simp only [divisorListOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨tightlySorted_nodup h.1, fun d hd => Nat.mem_properDivisors.mpr (h.2 d (List.mem_toFinset.mp hd))⟩

theorem cover_of_validated_growth {n a b : ℕ} {ds ws : List ℕ}
    (hd : divisorListOk n (ds ++ ws) = true)
    (hb : bitIntervalOk ds a b = true) (hg : growIntervalOk a b ws = true) :
    Covered n.properDivisors a (b + ws.sum) := by
  obtain ⟨hnodup, hsub⟩ := divisorListOk_sound hd
  exact cover_mono hsub (cover_of_growIntervalOk hnodup
    (cover_of_bitIntervalOk (List.nodup_append.mp hnodup).1 hb) hg)

def divisorsFromCoordinates : Coordinates → List ℕ
  | [] => [1]
  | (p, e) :: fs =>
    let ds := divisorsFromCoordinates fs
    (List.range (e + 1)).flatMap (fun i => ds.map (fun d => d * p ^ i))

def mergeDivisors : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeDivisors fuel xs (y :: ys)
    else y :: mergeDivisors fuel (x :: xs) ys

def sortDivisors : ℕ → List ℕ → List ℕ
  | 0, ds => ds
  | fuel + 1, ds =>
    if ds.length < 2 then ds
    else
      let mid := ds.length / 2
      mergeDivisors ds.length (sortDivisors fuel (ds.take mid)) (sortDivisors fuel (ds.drop mid))

def sortedDivisors (fs : Coordinates) : List ℕ :=
  sortDivisors 30 (divisorsFromCoordinates fs)

def smallPrefix : ℕ → List ℕ → List ℕ
  | _, [] => []
  | room, d :: ds => if d ≤ room then d :: smallPrefix (room - d) ds else []

def GapUpTo (n g : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ g + ∑ x ∈ n.properDivisors.filter (· < d), x

def HasSubsetSum (D : Finset ℕ) (x : ℕ) : Prop := ∃ t ⊆ D, ∑ d ∈ t, d = x

def DenseLowSums (D : Finset ℕ) (C G : ℕ) : Prop :=
  ∀ j, j + G ≤ C → ∃ x, j ≤ x ∧ x < j + G ∧ HasSubsetSum D x

theorem DenseLowSums.mono {D E : Finset ℕ} {C G : ℕ} (h : DenseLowSums D C G)
    (hsub : D ⊆ E) : DenseLowSums E C G := by
  intro j hj
  obtain ⟨x, hx, hy, t, ht, hs⟩ := h j hj
  exact ⟨x, hx, hy, t, ht.trans hsub, hs⟩

theorem gapUpTo_of_central_and_low {n C G : ℕ}
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ n.properDivisors, d)
    (hcovered : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hlow : DenseLowSums n.properDivisors C G) : GapUpTo n G := by
  intro d hd
  let D := n.properDivisors
  let T := ∑ v ∈ D, v
  let S := ∑ v ∈ D.filter (· < d), v
  change d ≤ G + S
  by_contra! hgap
  have hdT : d ≤ T := single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
  have hC' : 2 * C ≤ T := hC
  have hgap' : S + G < d := by omega
  obtain ⟨x, hx, hx', t, hsub, hsum⟩ : ∃ x, S < x ∧ x ≤ S + G ∧ HasSubsetSum D x := by
    by_cases hS : S < C
    · by_cases hspace : S + 1 + G ≤ C
      · obtain ⟨x, hx, hx', hp⟩ := hlow (S + 1) hspace
        exact ⟨x, by omega, by omega, hp⟩
      · have hc := hcovered C le_rfl (by omega : C ≤ T - C)
        exact ⟨C, hS, by omega, hc⟩
    · by_cases hS' : S < T - C
      · have hc := hcovered (S + 1) (by omega) (by omega : S + 1 ≤ T - C)
        exact ⟨S + 1, by omega, by omega, hc⟩
      · let j := T - (S + G)
        have hj : j + G ≤ C := by dsimp [j]; omega
        obtain ⟨z, hz, hz', t, ht, hs⟩ := hlow j hj
        have ht' := sum_sdiff (f := fun v : ℕ => v) ht
        change (∑ v ∈ D \ t, v) + (∑ v ∈ t, v) = T at ht'
        refine ⟨T - z, ?_, ?_, D \ t, sdiff_subset, ?_⟩
        · dsimp [j] at hz'
          omega
        · dsimp [j] at hz
          omega
        · omega
  have hsmall : t ⊆ D.filter (· < d) := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨hsub hv, ?_⟩
    have hle : v ≤ ∑ k ∈ t, k := single_le_sum (f := fun k : ℕ => k) (fun _ _ => Nat.zero_le _) hv
    omega
  have hle : (∑ v ∈ t, v) ≤ S := sum_le_sum_of_subset hsmall
  omega

theorem cover_of_fresh_finset_steps {D E : Finset ℕ} {C T : ℕ}
    (hcover : Covered D C (T - C)) (hdis : Disjoint D E)
    (hstep : ∀ d ∈ E, d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1) :
    Covered (D ∪ E) C (T + (∑ x ∈ E, x) - C) := by
  induction E using Finset.induction_on_max with
  | empty => simpa using hcover
  | insert d E hlt ih =>
    have hnd : d ∉ E := fun hd => (lt_irrefl d) (hlt d hd)
    have hfilter (x : ℕ) (hx : x ≤ d) : (insert d E).filter (· < x) = E.filter (· < x) := by
      rw [Finset.filter_insert, if_neg (not_lt_of_ge hx)]
    have hc := ih (hdis.mono_right (Finset.subset_insert _ _)) (fun x hx => by
      have h := hstep x (Finset.mem_insert_of_mem hx)
      rwa [hfilter x (hlt x hx).le] at h)
    have hb := hstep d (Finset.mem_insert_self _ _)
    rw [hfilter d le_rfl, Finset.filter_true_of_mem hlt] at hb
    have hnot : d ∉ D ∪ E := by
      have hdD : d ∉ D := fun hd =>
        (Finset.disjoint_left.mp hdis) hd (Finset.mem_insert_self _ _)
      simp [hdD, hnd]
    have hc' := subsetSumIntervalInsert hnot hc (by omega : C + d ≤ T + (∑ x ∈ E, x) - C + 1)
    rw [Finset.sum_insert hnd, Finset.union_insert]
    rw [show T + (d + ∑ x ∈ E, x) - C = T + (∑ x ∈ E, x) - C + d by omega]
    exact hc'

theorem cover_raise_existing_prime {u q a C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (ha : 0 < a) :
    let n := u * q ^ a
    let T := ∑ d ∈ n.properDivisors, d
    GapUpTo n G → Covered n.properDivisors C (T - C) →
    q * G + 2 * C ≤ (∑ d ∈ u.divisors, d) + 1 →
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  intro n T hgap hcover hbound
  let D := n.properDivisors
  let E := (n * q).properDivisors \ D
  have hn : 0 < n := Nat.mul_pos hu (pow_pos hq.pos a)
  have hnlt : n < n * q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hn
  have hDn : D ⊆ (n * q).properDivisors := by
    intro d hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdiv.trans (dvd_mul_right n q), hlt.trans hnlt⟩
  have hDis : Disjoint D E := Finset.sdiff_disjoint.symm
  have hUnion : D ∪ E = (n * q).properDivisors := by
    exact (Finset.union_comm D E).trans (Finset.sdiff_union_of_subset hDn)
  have hqn : q ∣ n := by
    have hqa : q ∣ q ^ a := by
      simpa only [pow_one] using pow_dvd_pow q ha
    exact dvd_mul_of_dvd_right hqa u
  have hU : u.divisors ⊆ D := by
    have hpow : 1 < q ^ a := by
      simpa only [pow_zero] using pow_lt_pow_right₀ hq.one_lt ha
    have hult : u < n := by
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hpow hu
    intro d hd
    have hdu := Nat.dvd_of_mem_divisors hd
    exact Nat.mem_properDivisors.mpr
      ⟨hdu.trans (dvd_mul_right u (q ^ a)), (Nat.le_of_dvd hu hdu).trans_lt hult⟩
  have hstep (d : ℕ) (hd : d ∈ E) :
      d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1 := by
    obtain ⟨hdnq, hdn⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hdnq
    have hqd : q ∣ d := by
      by_contra hnot
      have hcop := (hq.coprime_iff_not_dvd.mpr hnot).symm
      have hdiv' := hcop.dvd_of_dvd_mul_right hdiv
      have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdiv')
        (fun heq => hnot (heq.symm ▸ hqn))
      exact hdn (Nat.mem_properDivisors.mpr ⟨hdiv', hdlt⟩)
    obtain ⟨w, rfl⟩ := hqd
    have hw : w ∈ D := Nat.mem_properDivisors.mpr
      ⟨(Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa only [mul_comm n q] using hdiv),
        (Nat.mul_lt_mul_left hq.pos).mp (by simpa only [mul_comm n q] using hlt)⟩
    let I := (D.filter (· < w)).image (q * ·)
    have hscale : I ⊆ D ∪ E.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyd, hyn⟩ := Nat.mem_properDivisors.mp hyD
      by_cases hmem : q * y ∈ D
      · exact Finset.mem_union_left _ hmem
      · have hnew : q * y ∈ (n * q).properDivisors := by
          rw [mul_comm n q]
          exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left q hyd, Nat.mul_lt_mul_of_pos_left hyn hq.pos⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hnew, hmem⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩)
    have hIU : Disjoint u.divisors I := by
      apply Finset.disjoint_left.mpr
      intro x hx hxI
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxI
      exact hqu ((dvd_mul_right q y).trans (Nat.dvd_of_mem_divisors hx))
    have htot := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x)
      (Finset.union_subset (hU.trans Finset.subset_union_left) hscale)
    rw [Finset.sum_union hIU, Finset.sum_union (hDis.mono_right (Finset.filter_subset _ _))] at htot
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    have hIsum : (∑ x ∈ I, x) = q * (∑ x ∈ D.filter (· < w), x) := by
      unfold I
      rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
    change _ ≤ q * G + q * (∑ x ∈ D.filter (· < w), x) at hgw
    rw [← hIsum] at hgw
    change _ ≤ T + (∑ x ∈ E.filter (· < q * w), x) at htot
    omega
  have hf := cover_of_fresh_finset_steps hcover hDis hstep
  change Covered (D ∪ E) C (((∑ x ∈ D, x) + ∑ x ∈ E, x) - C) at hf
  rw [← Finset.sum_union hDis, hUnion] at hf
  exact hf

private theorem properDivisorSubsetOfDvd {n m : ℕ} (hm : 0 < m) (h : n ∣ m) :
    n.properDivisors ⊆ m.properDivisors := by
  intro d hd
  obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdvd.trans h, hdlt.trans_le (Nat.le_of_dvd hm h)⟩

theorem cover_mul_existing_prime_factors {u k C G : ℕ} (hu : 0 < u) (hk : 0 < k)
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hcovered : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C))
    (hlow : DenseLowSums u.properDivisors C G)
    (hprimes : ∀ q : ℕ, q.Prime → q ∣ k →
      q ∣ u ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] u).divisors, d) + 1) :
    Covered (u * k).properDivisors C ((∑ d ∈ (u * k).properDivisors, d) - C) := by
  revert hk hprimes
  induction k using induction_on_primes with
  | zero => omega
  | one =>
    intro _ _
    simpa using hcovered
  | prime_mul q k hq ih =>
    intro hkq hprimes
    have hk : 0 < k := Nat.pos_of_mul_pos_left hkq
    have hcov := ih hk (fun p hp hpk => hprimes p hp (dvd_mul_of_dvd_right hpk q))
    let n := u * k
    have hn : 0 < n := Nat.mul_pos hu hk
    have hun : u ∣ n := dvd_mul_right u k
    have hsub := properDivisorSubsetOfDvd hn hun
    have hgap : GapUpTo n G :=
      gapUpTo_of_central_and_low hG (hC.trans (Finset.sum_le_sum_of_subset hsub))
        hcov (hlow.mono hsub)
    obtain ⟨hqu, hbound⟩ := hprimes q hq (dvd_mul_right q k)
    let v := ordCompl[q] n
    have hv : 0 < v := Nat.ordCompl_pos q hn.ne'
    have hqv : ¬ q ∣ v := hq.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hq hn.ne')
    have hqn : q ∣ n := dvd_mul_of_dvd_left hqu k
    have ha : 0 < n.factorization q := hq.factorization_pos_of_dvd hn.ne' hqn
    have hvn : v * q ^ n.factorization q = n :=
      (mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self n q)
    have hsubv : (ordCompl[q] u).divisors ⊆ v.divisors :=
      Nat.divisors_subset_of_dvd hv.ne' (Nat.ordCompl_dvd_ordCompl_of_dvd hun q)
    have hbudget : q * G + 2 * C ≤ (∑ d ∈ v.divisors, d) + 1 :=
      hbound.trans (Nat.add_le_add_right (Finset.sum_le_sum_of_subset hsubv) 1)
    have hlift := cover_raise_existing_prime (C := C) (G := G) hv hq hqv ha
      (by simpa only [hvn] using hgap) (by simpa only [hvn] using hcov) hbudget
    simpa only [hvn, n, Nat.mul_assoc, mul_comm k q] using hlift

theorem coprime_coordinateProduct {p : ℕ} {xs : Coordinates} (hp : p.Prime)
    (hv : ∀ x ∈ xs, x.1.Prime) (hf : ∀ x ∈ xs, p ≠ x.1) : p.Coprime (number xs) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  rw [← pow_one p]
  exact Nat.coprime_pow_primes _ _ hp (hv x hx) (hf x hx)

theorem erase_coordinate {fs : Coordinates} {p e : ℕ}
    (hv : PrimeCoordinates fs) (hm : (p, e) ∈ fs) :
    let rest := fs.erase (p, e)
    PrimeCoordinates rest ∧ p.Prime ∧ ¬p ∣ number rest ∧ number fs = number rest * p ^ e := by
  intro rest
  have hrest : PrimeCoordinates rest :=
    ⟨fun x hx => hv.1 x (List.erase_subset hx), hv.2.erase (p, e)⟩
  have hp := hv.1 (p, e) hm
  have hpw : (fs.map Prod.fst).Pairwise (· ≠ ·) :=
    List.pairwise_map.mpr (hv.2.imp fun h => Nat.ne_of_lt h)
  have hperm := List.perm_cons_erase hm
  have hn : p ∉ rest.map Prod.fst := by
    have hd := (hperm.map Prod.fst).nodup_iff.mp hpw
    exact (List.nodup_cons.mp hd).1
  have hfresh (x : ℕ × ℕ) (hx : x ∈ rest) : p ≠ x.1 := by
    intro he
    apply hn
    rw [he]
    exact List.mem_map_of_mem hx
  refine ⟨hrest, hp, hp.coprime_iff_not_dvd.mp (coprime_coordinateProduct hp hrest.1 hfresh), ?_⟩
  have hnum := (hperm.map (fun x => x.1 ^ x.2)).prod_nat
  simpa [number, Nat.mul_comm] using hnum

theorem cover_proper_central {n lo hi : ℕ}
    (h : Covered n.properDivisors lo hi) (hlo : lo ≤ hi)
    (hhi : hi ≤ ∑ d ∈ n.properDivisors, d)
    (hmid : (∑ d ∈ n.properDivisors, d) / 2 ≤ hi) :
    Covered n.properDivisors lo ((∑ d ∈ n.properDivisors, d) - lo) := by
  intro x hx hy
  by_cases hx' : x ≤ hi
  · exact h x hx hx'
  · exact subsetSumIntervalReflect h hlo hhi x (by omega) hy

structure CentralCoverData where
  seed : List ℕ
  growth : List ℕ
  low : ℕ
  seedHigh : ℕ

def CentralCoverData.ok (data : CentralCoverData) (n total : ℕ) : Bool :=
  let high := data.seedHigh + data.growth.sum
  divisorListOk n (data.seed ++ data.growth) &&
    bitIntervalOk data.seed data.low data.seedHigh &&
    growIntervalOk data.low data.seedHigh data.growth &&
    decide (data.low ≤ high ∧ high ≤ total ∧ total / 2 ≤ high)

theorem CentralCoverData.sound {data : CentralCoverData} {n total : ℕ}
    (hsum : ∑ d ∈ n.properDivisors, d = total) (h : data.ok n total = true) :
    Covered n.properDivisors data.low (total - data.low) := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← hsum]
  exact cover_proper_central (cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2)
    h.2.1 (hsum.symm ▸ h.2.2.1) (hsum.symm ▸ h.2.2.2)

def CentralCoverData.growUntil (low target : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | high, d :: ds =>
    if high < target && low + d ≤ high + 1 then
      d :: CentralCoverData.growUntil low target (high + d) ds
    else []

private theorem number_of_fits_mul {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    ∃ k : ℕ, 0 < k ∧ number xs = number (ss.map Slot.minimum) * k ∧
      ∀ q, q.Prime → q ∣ k → ∃ s ∈ ss, s.fixed = false ∧ s.prime = q := by
  induction h with
  | nil =>
    refine ⟨1, Nat.one_pos, by simp [number], ?_⟩
    exact fun q hq hd => (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | @cons s x ss xs hx htail ih =>
    obtain ⟨hq, he, hle, hfix⟩ := hx
    obtain ⟨k, hk, hnumber, hprimes⟩ := ih
    let extra := x.2 - s.exponent
    refine ⟨s.prime ^ extra * k, Nat.mul_pos (pow_pos (he ▸ hq.pos) _) hk, ?_, ?_⟩
    · simp only [number_cons, List.map_cons, Slot.minimum, hnumber]
      rw [← he, ← Nat.add_sub_of_le hle, pow_add]
      dsimp [extra]
      ac_rfl
    · intro p hp hd
      rcases hp.dvd_mul.mp hd with h | h
      · have hf : s.fixed = false := by
          cases hf : s.fixed
          · rfl
          · have hzero : extra = 0 := by dsimp [extra]; rw [hfix hf]; simp
            rw [hzero, pow_zero] at h
            exact (hp.ne_one (Nat.dvd_one.mp h)).elim
        have hs : s.prime.Prime := he ▸ hq
        rcases (Nat.dvd_prime hs).mp (hp.dvd_of_dvd_pow h) with h | hp'
        · exact (hp.ne_one h).elim
        · exact ⟨s, by simp, hf, hp'.symm⟩
      · obtain ⟨t, ht, hfix', heq⟩ := hprimes p hp h
        exact ⟨t, List.mem_cons_of_mem _ ht, hfix', heq⟩

theorem properSum_of_validCoordinates {fs : Coordinates} (hv : PrimeCoordinates fs) :
    ∑ d ∈ (number fs).properDivisors, d = divisorSum fs - number fs := by
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number fs)
  rw [← divisorSum_eq hv] at hs
  omega

theorem sum_toFinset_of_nodup {ds : List ℕ} (h : ds.Nodup) :
    ∑ d ∈ ds.toFinset, d = ds.sum := by
  simpa using List.sum_toFinset (fun x : ℕ => x) h
def PrefixGapBound : ℕ → List ℕ → Prop
  | _, [] => True
  | G, d :: ds => d ≤ G ∧ PrefixGapBound (G + d) ds

theorem PrefixGapBound.scale {G : ℕ} {ds : List ℕ} (h : PrefixGapBound G ds) (v : ℕ) :
    PrefixGapBound (v * G) (ds.map (v * ·)) := by
  induction ds generalizing G with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨hd, hs⟩ := h
    exact ⟨Nat.mul_le_mul_left v hd, by simpa only [Nat.mul_add] using ih hs⟩

private theorem growIntervalOk_of_prefixGapBound {C T G : ℕ} {ws : List ℕ}
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    growIntervalOk C (T - C) ws = true := by
  induction ws generalizing T G with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw, htail⟩ := hgap
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    rw [show T - C + w = T + w - C by omega]
    exact ih htail (by omega)

theorem cover_of_fresh_prefixGapBound {D : Finset ℕ} {ws : List ℕ} {C T G : ℕ}
    (hcover : Covered D C (T - C)) (hnd : ws.Nodup) (hfresh : Disjoint D ws.toFinset)
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    Covered (D ∪ ws.toFinset) C (T + ws.sum - C) := by
  have hnodup : (D.toList ++ ws).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨Finset.nodup_toList _, hnd, ?_⟩
    intro d hd d' hd' h
    subst d'
    exact (Finset.disjoint_left.mp hfresh) (Finset.mem_toList.mp hd) (List.mem_toFinset.mpr hd')
  have hg := cover_of_growIntervalOk hnodup (by simpa using hcover)
    (growIntervalOk_of_prefixGapBound hgap hwidth)
  simpa only [List.toFinset_append, Finset.toList_toFinset, show T - C + ws.sum = T + ws.sum - C by omega]
    using hg

private theorem sumDivisors_coprime_prime_power {u p : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u)
    (b : ℕ) : (∑ d ∈ (u * p ^ b).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (b + 1), p ^ j := by
  rw [((hp.coprime_iff_not_dvd.mpr hpu).symm.pow_right b).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hp]

private theorem sumProperDivisors_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) =
      (∑ d ∈ (u * p ^ a).properDivisors, d) + p ^ (a + 1) * (∑ d ∈ u.properDivisors, d) + u * p ^ a := by
  let hsum := sumDivisors_coprime_prime_power hp hpu
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      (∑ d ∈ (u * p ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * p ^ (a + 1) := by
    rw [hsum, hsum, sum_range_succ, Nat.mul_add]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)), Nat.add_mul,
    mul_comm (∑ d ∈ u.properDivisors, d)] at h
  omega

theorem cover_raise_coprime_prime_power {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let n := u * p ^ (a + 1)
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m n v T U hcover hscaled hlast
  let ws := ds.map (v * ·)
  have hv : 0 < v := pow_pos hp.pos _
  have hm : 0 < m := Nat.mul_pos hu (pow_pos hp.pos _)
  have hn : n = m * p := by simp only [n, m, pow_succ, mul_assoc]
  have hvnot : ¬ v ∣ m := by
    intro hvm
    apply hpu
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos a)).mp
    simpa only [v, m, pow_succ, mul_comm p, mul_comm u] using hvm
  have hval {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, d = v * e := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    exact ⟨e, hds ▸ List.mem_toFinset.mpr he, heq.symm⟩
  have hfresh : Disjoint m.properDivisors ws.toFinset := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, _, rfl⟩ := hval hd'
    exact hvnot ((dvd_mul_right v e).trans (Nat.mem_properDivisors.mp hd).1)
  have hws : ws.Nodup := hnd.map (mul_right_injective₀ hv.ne')
  have hsum : ws.sum = v * U := by
    unfold U
    rw [← hds, sum_toFinset_of_nodup hnd]
    simpa only [List.map_id, ws, id_eq] using List.sum_map_mul_left ds id v
  have hc := cover_of_fresh_prefixGapBound hcover hws hfresh (hgap.scale v) hscaled
  rw [hsum] at hc
  have hnot : m ∉ m.properDivisors ∪ ws.toFinset := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact Nat.self_notMem_properDivisors h
    · obtain ⟨e, _, he⟩ := hval h
      exact hvnot ⟨e, he⟩
  have hmore := subsetSumIntervalInsert hnot hc (by omega : C + m ≤ T + v * U - C + 1)
  have hsub : insert m (m.properDivisors ∪ ws.toFinset) ⊆ n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m p
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_properDivisors.mpr ⟨hmdvd, hmlt⟩
    rcases Finset.mem_union.mp hd with hd | hd
    · exact Nat.mem_properDivisors.mpr
        ⟨(Nat.mem_properDivisors.mp hd).1.trans hmdvd, (Nat.mem_properDivisors.mp hd).2.trans hmlt⟩
    · obtain ⟨e, he, rfl⟩ := hval hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [mul_comm u v]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
  have htotal : (∑ d ∈ n.properDivisors, d) = T + v * U + m :=
    sumProperDivisors_raise_coprime_prime_power (a := a) hp hpu
  rw [htotal, show T + v * U + m - C = T + v * U - C + m by omega]
  exact cover_mono hsub hmore

private theorem mul_sumProperDivisors_le_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    p * (∑ d ∈ (u * p ^ a).properDivisors, d) ≤ (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) := by
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      p * (∑ d ∈ (u * p ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_coprime_prime_power hp hpu (a + 1), sumDivisors_coprime_prime_power hp hpu a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hm : u * p ^ (a + 1) = p * (u * p ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [hm]
  omega

theorem cover_raise_coprime_prime_power_add {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hC : 0 < C) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    ∀ j : ℕ, let n := u * p ^ (a + j)
      Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m v T U hcover hscaled hlast j
  let M (b : ℕ) := u * p ^ b
  let V (b : ℕ) := p ^ (b + 1)
  let S (b : ℕ) := ∑ d ∈ (M b).properDivisors, d
  have hpush {x y : ℕ} (h : x + 2 * C ≤ y + 1) :
      p * x + 2 * C ≤ p * y + 1 := by
    have hm := Nat.mul_le_mul_left p (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Nat.le_mul_of_pos_left (2 * C - 1) hp.pos
    omega
  have hstep (b : ℕ) (hc : Covered (M b).properDivisors C (S b - C))
      (hs : V b * G + 2 * C ≤ S b + 1) (hl : M b + 2 * C ≤ S b + V b * U + 1) :
      Covered (M (b + 1)).properDivisors C (S (b + 1) - C) ∧
      V (b + 1) * G + 2 * C ≤ S (b + 1) + 1 ∧
      M (b + 1) + 2 * C ≤ S (b + 1) + V (b + 1) * U + 1 := by
    have hM : M (b + 1) = p * M b := by
      unfold M
      rw [pow_succ]
      ac_rfl
    have hV : V (b + 1) = p * V b := by simp only [V, pow_succ']
    have hS : p * S b ≤ S (b + 1) := mul_sumProperDivisors_le_raise_coprime_prime_power hp hpu
    refine ⟨cover_raise_coprime_prime_power (a := b) hu hp hpu hnd hds hgap hc hs hl, ?_, ?_⟩
    · rw [hV, mul_assoc]
      exact (hpush hs).trans (Nat.add_le_add_right hS 1)
    · rw [hM, hV, mul_assoc p (V b) U]
      have hh := hpush hl
      rw [Nat.mul_add] at hh
      exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hS _) 1)
  have hall (i : ℕ) : Covered (M (a + i)).properDivisors C (S (a + i) - C) ∧
      V (a + i) * G + 2 * C ≤ S (a + i) + 1 ∧
      M (a + i) + 2 * C ≤ S (a + i) + V (a + i) * U + 1 := by
    induction i with
    | zero => exact ⟨hcover, hscaled, hlast⟩
    | succ i ih => exact hstep (a + i) ih.1 ih.2.1 ih.2.2
  exact (hall j).1
private theorem sum_filtered_toFinset_eq_listSum {ds : List ℕ} (hnd : ds.Nodup) (d : ℕ) :
    (∑ x ∈ ds.toFinset.filter (· < d), x) = (ds.filter (fun x => decide (x < d))).sum := by
  rw [← sum_toFinset_of_nodup (hnd.filter (fun x => decide (x < d))), List.toFinset_filter]
  simp

private theorem prefixGapBound_of_sortedLT {ds : List ℕ} {g : ℕ} (hs : ds.SortedLT)
    (hg : ∀ d ∈ ds, d ≤ g + (ds.filter (fun x => decide (x < d))).sum) :
    PrefixGapBound g ds := by
  induction ds generalizing g with
  | nil => trivial
  | cons w ds ih =>
    obtain ⟨hsmall, htail⟩ := List.pairwise_cons.mp hs.pairwise
    refine ⟨?_, ih htail.sortedLT ?_⟩
    · have hnil : ds.filter (fun d => decide (d < w)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro d hd
        simpa only [decide_eq_true_eq] using not_lt_of_gt (hsmall d hd)
      have hw := hg w List.mem_cons_self
      simpa [List.filter_cons, hnil] using hw
    · intro d hd
      have hh := hg d (List.mem_cons_of_mem _ hd)
      simpa [List.filter_cons, hsmall d hd, Nat.add_assoc] using hh

theorem GapUpTo.prefixGapBound_sort {n g : ℕ} (hg : GapUpTo n g) :
    PrefixGapBound g n.properDivisors.sort := by
  let ds := n.properDivisors.sort
  have hd : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  apply prefixGapBound_of_sortedLT (Finset.sortedLT_sort n.properDivisors)
  intro d hmem
  rw [← sum_filtered_toFinset_eq_listSum (Finset.sort_nodup _ _) d, hd]

  exact hg d (hd ▸ List.mem_toFinset.mpr hmem)


def Exclude42 (n s : ℕ) : Prop := n < 10 ^ 21 → s ≠ 2 * n + 42

def residues : ℕ → List Slot → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | _ + 1, [], n, s => decide (s ≠ 2*n + 42)
  | fuel+1, t :: ts, n, s =>
    let m := n * t.prime ^ t.exponent
    decide (10 ^ 21 ≤ m) ||
      (residues fuel ts m (s * powerSum t.prime t.exponent) &&
        (t.fixed || residues fuel ({t with exponent := t.exponent + 1} :: ts) n s))

theorem primes_of_fit {ss : List Slot} {xs : Coordinates} (hf : List.Forall₂ Slot.Fits ss xs) :
    ∀ y ∈ xs, y.1.Prime := by
  induction hf with
  | nil => simp
  | cons h _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · exact ih _ hy

theorem residues_sound {fuel : ℕ} {ss : List Slot} {xs : Coordinates} {n s : ℕ}
    (hf : List.Forall₂ Slot.Fits ss xs) (h : residues fuel ss n s = true) :
    Exclude42 (n * number xs) (s * divisorSum xs) := by
  induction fuel generalizing ss xs n s with
  | zero => simp [residues] at h
  | succ fuel ih =>
    cases hf with
    | nil =>
      simp only [residues, decide_eq_true_eq] at h
      simp only [number, divisorSum, List.map_nil, List.prod_nil, mul_one]
      exact fun _ => h
    | @cons t x ts xs ht hts =>
      simp only [residues, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpos := number_pos (primes_of_fit hts)
      rcases h with hbig | ⟨hrec,hraise⟩
      · have hnum : n * t.prime ^ t.exponent ≤ n * number (x :: xs) := by
          rw [number_cons, ht.2.1]
          apply Nat.mul_le_mul_left
          exact (Nat.pow_le_pow_right ht.1.pos ht.2.2.1).trans (Nat.le_mul_of_pos_right _ hpos)
        exact fun hlt => False.elim (hlt.not_ge (hbig.trans hnum))
      by_cases he : t.exponent = x.2
      · have hnum : number (x :: xs) = t.prime ^ t.exponent * number xs := by
          rw [number_cons, ht.2.1, he]
        have hsum : divisorSum (x :: xs) = powerSum t.prime t.exponent * divisorSum xs := by
          rw [ht.2.1, he]
          rfl
        rw [hnum, hsum, ← mul_assoc, ← mul_assoc]
        exact ih hts hrec
      · have hfix : t.fixed ≠ true := fun e => he (ht.2.2.2 e)
        exact ih (ss := {t with exponent := t.exponent + 1} :: ts)
          (.cons ⟨ht.1, ht.2.1, Nat.lt_of_le_of_ne ht.2.2.1 he,
          fun e => False.elim (hfix e)⟩ hts) (hraise.resolve_left hfix)


/-- `stop` is the number of as-yet unspecified primes. -/
def search (stop : ℕ) (ok : Box → Bool) : ℕ → Box → Bool
  | 0, _ => false
  | fuel+1, b =>
    decide (rankedUpperNum b ≤ 2 * rankedUpperDen b) ||
    if b.remaining = stop then ok b else
    match b.remaining with
    | 0 => false
    | r+1 =>
      search stop ok fuel ⟨b.slots, b.next+2, r+1⟩ &&
      (!mayBeOddPrime b.next ||
        search stop ok fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next+2, r⟩)

def no42 (b : Box) : Bool := search 0 (fun u => residues 20 u.slots 1 1) 64 b

def weight (s : Slot) : ℕ :=
  if s.exponent = 1 ∧ 2 < s.prime then s.prime * min 33 s.prime
  else s.prime ^ s.exponent

def mod4test (b : Box) : Bool :=
  decide (33 ≤ b.next ∧ 33 * 10 ^ 21 ≤ (b.slots.map weight).prod * 33 ^ (2*b.remaining))

def mod6test (b : Box) : Bool := b.slots.any (fun t => t.fixed && decide (6 ∣ powerSum t.prime t.exponent)) &&
  b.slots.any (fun t => decide (3 ∣ t.prime^t.exponent))

def seed (fs : Coordinates) : CentralCoverData :=
  let n := number fs
  let total := divisorSum fs - n
  let ds := (sortedDivisors fs).takeWhile (· < n)
  let d := smallPrefix 2048 ds
  let low := 150
  let high := d.sum - low
  let growth := CentralCoverData.growUntil low (total / 2) high (ds.drop d.length)
  ⟨d, growth, low, high⟩

def lowTest (bits G : ℕ) (b : Box) : Bool :=
  let a := mod4test b
  let c := mod6test b
  (List.range 150).all fun e =>
    ((List.range G).any fun d => bits.testBit (e+d)) &&
    (bits.testBit e || decide (e ≤ 33) || (a && decide (e%4 ≠ 2)) ||
     (c && decide (e%6 ≠ 0)) || (decide (e = 42) && no42 b))

def radBound (k m s : ℕ) : Prop :=
  45 * 39 ^ k * (40 ^ k * 78 * m) ^ 40 ≤ m * (39 ^ k * 45 * s) ^ 40

instance (k m s : ℕ) : Decidable (radBound k m s) := by unfold radBound; infer_instance

def gap (T : ℕ) := if T < 11500 then 2 else 4

def leaf (b : Box) : Bool :=
  let fs := b.minimum
  let n := number fs
  let T := divisorSum fs - n
  let G := gap T
  decide (6400 ≤ n ∧ 5900 ≤ T ∧ 45 ∣ n ∧ 15 ≤ b.next ∧ radBound 2 n (divisorSum fs)) &&
    (seed fs).ok n T &&
    b.slots.all (fun s => s.fixed || decide (0 < s.exponent ∧
      s.prime * G + 300 ≤ divisorSum (fs.erase s.minimum) + 1)) &&
    lowTest (subsetBits (seed fs).seed) G b

def startA : Box := ⟨[⟨3,2,true⟩,⟨5,1,true⟩],11,7⟩
def startB : Box := ⟨[⟨3,2,true⟩,⟨5,2,false⟩],11,7⟩

-- Bernoulli's inequality, tangent at 39.
set_option maxHeartbeats 1500000 in
theorem tangent (p : ℕ) (hp : 0 < p) :
    39 * (40*p)^40 ≤ p * (39*(p+1))^40 := by
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hb := one_add_mul_le_pow (a := (39 - (p:ℚ)) / (40*p))
    (by rw [le_div_iff₀ (by positivity)]; linarith) 40
  rw [show (1 : ℚ) + (↑(40:ℕ)) * ((39 - p) / (40*p)) = 39 / p by
    push_cast; field_simp; ring,
    show (1 : ℚ) + (39 - p) / (40*p) = 39*(p+1)/(40*p) by field_simp; ring,
    div_pow, div_le_div_iff₀ hp' (by positivity), mul_comm ((39*((p:ℚ)+1))^40) (p:ℚ)] at hb
  exact_mod_cast hb

private theorem combine {A B C p t u : ℕ}
    (h : A * B ^ t ≤ u * C ^ t) (h' : 39 * (40*p)^t ≤ p * (39*(p+1))^t) :
    A * 39 * (B * (40*p)) ^ t ≤ u * p * (C * (39*(p+1))) ^ t := by
  rw [mul_pow B, mul_pow C, mul_mul_mul_comm, mul_mul_mul_comm u]
  exact Nat.mul_le_mul h h'

theorem radBound.step {k m s p : ℕ} (h : radBound k m s) (hp : 0 < p) :
    radBound (k+1) (m*p) (s*(p+1)) := by
  unfold radBound at h ⊢
  have ht := combine h (tangent p hp)
  rw [pow_succ 39 k, pow_succ 40 k]
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using ht

def Minorant (k u : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m ∣ u ∧ radBound k m (∑ d ∈ m.divisors, d)

theorem Minorant.step {k u p e : ℕ} (h : Minorant k u) (hp : p.Prime)
    (hpu : ¬p ∣ u) (he : 0 < e) : Minorant (k+1) (u * p^e) := by
  obtain ⟨m,hm,hd,hr⟩ := h
  have hc : m.Coprime p := (hp.coprime_iff_not_dvd.mpr (fun h => hpu (h.trans hd))).symm
  refine ⟨m*p, Nat.mul_pos hm hp.pos, mul_dvd_mul hd (dvd_pow_self p he.ne'), ?_⟩
  rw [hc.sum_divisors_mul, show (∑ d ∈ p.divisors, d) = p + 1 by
    rw [hp.divisors]; simp [hp.ne_one.symm, Nat.add_comm]]
  exact hr.step hp.pos

/-- A deficient proper prefix containing six additional primes is already large. -/
theorem Minorant.large {u n : ℕ} (h : Minorant 6 u)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) (hu : u ∈ n.properDivisors) :
    10^11 ≤ u := by
  obtain ⟨m,hm,hd,hr⟩ := h
  obtain ⟨hud,hult⟩ := Nat.mem_properDivisors.mp hu
  have hmu := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hud (by omega : 0 < n)) hd
  have hD := hprim m (Nat.mem_properDivisors.mpr ⟨hd.trans hud, hmu.trans_lt hult⟩)
  let s := ∑ d ∈ m.divisors, d
  have hs : s < 2*m := by
    unfold s
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at hD
    omega
  have hratio : 39^6 * 45 * s ≤ 40^6 * 78 * m := by omega
  have hh := Nat.mul_le_mul_left m (Nat.pow_le_pow_left hratio 40)
  have hl := (Nat.mul_le_mul_right_iff (pow_pos (show 0 < 40^6 * 78 * m by positivity) 40)).mp
    (le_trans hr hh)
  omega

theorem partial_sum_lower {u : ℕ} (hu : 0 < u) (h45 : 45 ∣ u) :
    33*u ≤ 45 * (∑ d ∈ u.properDivisors, d) := by
  have h := Nat.abundancyIndex_le_of_dvd hu.ne' h45
  rw [show Nat.abundancyIndex 45 = 78/45 by
    rw [Nat.abundancyIndex, show (∑ d ∈ Nat.divisors 45, d) = 78 by decide +kernel]
    norm_num, Nat.abundancyIndex,
    div_le_div_iff₀ (by norm_num) (by positivity)] at h
  have hs : 78*u ≤ (∑ d ∈ u.divisors, d)*45 := by exact_mod_cast h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
  omega

theorem budget {u T p G r : ℕ} (hur : 6400 * 17^(5-r) ≤ u)
    (hl : r = 1 → 10^11 ≤ u) (ht : 33*u ≤ 45*T)
    (hg : G ≤ 4) (hsize : 5900 ≤ T) (hg4 : 11500 ≤ T ∨ G ≤ 2)
    (hr : r ≤ 5) (hrp : 0 < r) (hcap : u * p ^ r < 10^21) :
    p * G + 300 ≤ T + 1 := by
  have hx {m b : ℕ} (hm : m ≤ u) (hb : 10^21 ≤ m * b^r) : p < b := by
    by_contra! hn
    exact hcap.not_ge (hb.trans (Nat.mul_le_mul hm (Nat.pow_le_pow_left hn r)))
  have hpg := Nat.mul_le_mul_left p hg
  interval_cases r
  · have h := hl rfl
    have := hx (b := 10^10) h (by decide)
    omega
  · have := hx (b := 5700000) hur (by decide)
    omega
  · have := hx (b := 82000) hur (by decide)
    omega
  · have := hx (b := 10000) hur (by decide)
    omega
  · have := hx (b := 2750) hur (by decide)
    rcases hg4 with h|h
    · omega
    · have := Nat.mul_le_mul_left p h
      omega

private theorem tail_min {xs : Coordinates} {q : ℕ} (h : TailFits q xs) :
    q ^ xs.length ≤ number xs := by
  induction xs generalizing q with
  | nil => simp [number]
  | cons x xs ih =>
    obtain ⟨p,e⟩ := x
    obtain ⟨hqp,_,hp,_,he,hrest⟩ := h
    rw [List.length_cons, pow_succ', number_cons]
    have hpe : p ≤ p^e := by simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ e from he)
    exact Nat.mul_le_mul (hqp.trans hpe) (ih (tailFits_weaken (by omega : q ≤ p+2) hrest))

theorem lift_tail {ys : Coordinates} {u G : ℕ} (hu : 0 < u) (h45 : 45 ∣ u)
    (hv : PrimeCoordinates ys) (htail : TailFits 15 ys) (hr : ys.length ≤ 5)
    (hcop : u.Coprime (number ys)) (hcap : u * number ys < 10^21)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsize : 6400 * 17^(5-ys.length) ≤ u) (hminor : Minorant (7-ys.length) u)
    (hG : 0 < G) (hG' : G ≤ 4)
    (hT : 5900 ≤ ∑ d ∈ u.properDivisors, d)
    (hT' : 11500 ≤ (∑ d ∈ u.properDivisors, d) ∨ G ≤ 2)
    (hlow : DenseLowSums u.properDivisors 150 G)
    (hcover : Covered u.properDivisors 150 ((∑ d ∈ u.properDivisors, d)-150)) :
    Covered (u * number ys).properDivisors 150
      ((∑ d ∈ (u * number ys).properDivisors, d)-150) := by
  induction ys generalizing u with
  | nil => simpa [number] using hcover
  | cons y ys ih =>
    obtain ⟨p,e⟩ := y
    obtain ⟨hp15,hp2,hp,ho,he,ht⟩ := htail
    have hp17 : 17 ≤ p := by
      have h1 : p ≠ 15 := fun he => (by decide : ¬ Nat.Prime 15) (he ▸ hp)
      have h2 : p ≠ 16 := fun he => (by decide : ¬ Nat.Prime 16) (he ▸ hp)
      omega
    have hpmin : p ^ ((p,e)::ys).length ≤ number ((p,e)::ys) :=
      tail_min (q := p) ⟨le_rfl,hp2,hp,ho,he,ht⟩
    have hlt : 1 < number ((p,e)::ys) := hp.one_lt.trans_le
      ((show p ≤ p ^ ((p,e)::ys).length by
        simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ ((p,e)::ys).length by simp)).trans hpmin)
    have hulast (h : ((p,e)::ys).length = 1) : 10^11 ≤ u := by
      rw [h] at hminor
      exact hminor.large hprim (Nat.mem_properDivisors.mpr
        ⟨dvd_mul_right _ _, by simpa using Nat.mul_lt_mul_of_pos_left hlt hu⟩)
    have hs := partial_sum_lower hu h45
    have hbudget := budget hsize hulast hs hG' hT hT' hr (by simp)
      (lt_of_le_of_lt (Nat.mul_le_mul_left u hpmin) hcap)
    have hpu : u.Coprime p := by
      apply hcop.of_dvd_right
      rw [number_cons]
      exact (dvd_pow_self p he.ne').trans (dvd_mul_right _ _)
    have hnd := hp.coprime_iff_not_dvd.mp hpu.symm
    have hg := gapUpTo_of_central_and_low hG (by omega) hcover hlow
    have ha := cover_raise_coprime_prime_power_add (a := 0) (C := 150) hu hp hnd
      (by decide) (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _) hg.prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at ha
    have hbig : u + 2*150 ≤ (∑ d ∈ u.properDivisors, d) +
        p * (∑ d ∈ u.properDivisors, d) + 1 := by
      have := Nat.mul_le_mul_right (∑ d ∈ u.properDivisors, d) hp17
      omega
    have hc := ha hcover hbudget hbig e
    let v := u*p^e
    have hpos : 0 < v := Nat.mul_pos hu (pow_pos hp.pos _)
    have hd : u ∣ v := dvd_mul_right _ _
    have hsub := properDivisorSubsetOfDvd hpos hd
    have hm := sum_le_sum_of_subset (f := fun i : ℕ => i) hsub
    have hnum : u * number ((p,e)::ys) = v * number ys := by rw [number_cons, Nat.mul_assoc]
    have hv' : PrimeCoordinates ys :=
      ⟨fun x hx => hv.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp hv.2).2⟩
    rw [hnum] at hcap hprim ⊢
    simp only [List.length_cons] at hr hsize hminor
    refine ih hpos (h45.trans hd) hv' (tailFits_weaken (by omega) ht) (by omega) ?_
      hcap hprim ?_ ?_ (hT.trans hm) (hT'.imp_left (fun h => h.trans hm)) (hlow.mono hsub) hc
    · apply Nat.Coprime.mul_left
      · apply hcop.of_dvd_right
        rw [number_cons]
        exact dvd_mul_left _ _
      · apply Nat.Coprime.pow_left
        exact coprime_coordinateProduct hp hv'.1
          (fun x hx => ((List.pairwise_cons.mp hv.2).1 x hx).ne)
    · rw [show 5 - ys.length = (5-(ys.length+1))+1 by omega, pow_succ, ← Nat.mul_assoc]
      apply Nat.mul_le_mul hsize
      exact hp17.trans (by simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ e from he))
    · rw [show 7 - ys.length = (7-(ys.length+1))+1 by omega]
      exact hminor.step hp hnd he

/-- The first two powers of two in the divisor sum, or a lower bound on
    the size required to avoid them. -/
def Cost (w n s : ℕ) : Prop :=
  w ≤ n ∨ (w ≤ 33 * n ∧ 2 ∣ s) ∨ 4 ∣ s

theorem Cost.mul {w n s v m t : ℕ} (h : Cost w n s) (h' : Cost v m t) :
    Cost (w*v) (n*m) (s*t) := by
  rcases h with h|⟨h,hd⟩|h
  · rcases h' with h'|⟨h',hd'⟩|h'
    · exact Or.inl (Nat.mul_le_mul h h')
    · exact Or.inr (Or.inl ⟨by simpa [mul_left_comm] using Nat.mul_le_mul h h',
        dvd_mul_of_dvd_right hd' _⟩)
    · exact Or.inr (Or.inr (dvd_mul_of_dvd_right h' _))
  · rcases h' with h'|⟨_,hd'⟩|h'
    · exact Or.inr (Or.inl ⟨by simpa [mul_assoc] using Nat.mul_le_mul h h',
        dvd_mul_of_dvd_left hd _⟩)
    · exact Or.inr (Or.inr (mul_dvd_mul hd hd'))
    · exact Or.inr (Or.inr (dvd_mul_of_dvd_right h' _))
  · exact Or.inr (Or.inr (dvd_mul_of_dvd_left h _))

theorem cost_prime {p e : ℕ} (hp : 2 < p) (hh : p.Prime) (he : 0 < e) :
    Cost (p * min 33 p) (p^e) (powerSum p e) := by
  by_cases h : e = 1
  · subst e
    obtain ⟨k,hk⟩ := hh.odd_of_ne_two hp.ne'
    refine Or.inr (Or.inl ⟨?_,?_⟩)
    · simpa [mul_comm] using Nat.mul_le_mul_left p (min_le_left 33 p)
    · refine ⟨k+1, ?_⟩
      rw [powerSum, powerSum, Nat.zero_add, pow_one]
      omega
  · exact Or.inl ((Nat.mul_le_mul_left p (min_le_right 33 p)).trans
      (by rw [← pow_two]; exact Nat.pow_le_pow_right hh.pos (by omega)))

theorem cost_tail {xs : Coordinates} {q : ℕ} (h : TailFits q xs) (hq : 33 ≤ q) :
    Cost (33 ^ (2*xs.length)) (number xs) (divisorSum xs) := by
  induction xs generalizing q with
  | nil => exact Or.inl (by decide)
  | cons x xs ih =>
    obtain ⟨p,e⟩ := x
    obtain ⟨hq',hp,hh,_,he,ht⟩ := h
    have hl := cost_prime hp hh he
    rw [min_eq_left (hq.trans hq')] at hl
    have ha := hl.mul (ih ht (by omega))
    have hu : 33 ^ (2*((p,e)::xs).length) ≤ p*33*33^(2*xs.length) := by
      rw [List.length_cons, Nat.mul_succ, pow_add, pow_two, mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 33 (by omega))
    unfold Cost at *
    change _ ≤ p^e * number xs ∨ (_ ≤ 33 * (p^e * number xs) ∧
      2 ∣ powerSum p e * divisorSum xs) ∨ 4 ∣ powerSum p e * divisorSum xs
    exact ha.imp (hu.trans ·) (fun h => h.imp_left (fun ⟨hc,hd⟩ => ⟨hu.trans hc, hd⟩))

theorem cost_prefix {xs : Coordinates} {ss : List Slot} (h : List.Forall₂ Slot.Fits ss xs) :
    Cost (ss.map weight).prod (number xs) (divisorSum xs) := by
  induction h with
  | nil => exact Or.inl (by decide)
  | @cons s x ss xs hx _ ih =>
    have ha : Cost (weight s) (x.1 ^ x.2) (powerSum x.1 x.2) := by
      unfold weight
      rw [hx.2.1]
      split
      · next he => exact cost_prime he.2 hx.1 (by have := hx.2.2.1; omega)
      · exact Or.inl (Nat.pow_le_pow_right hx.1.pos hx.2.2.1)
    exact ha.mul ih

theorem mod4test_sound {xs ys : Coordinates} {b : Box} (h : b.Matches xs ys)
    (ht : mod4test b = true) (hn : number (xs ++ ys) < 10^21) :
    4 ∣ divisorSum (xs ++ ys) := by
  simp only [mod4test, decide_eq_true_eq, ← h.2.2] at ht
  have hc := (cost_prefix h.1).mul (cost_tail h.2.1 ht.1)
  simp only [number, divisorSum, List.map_append, List.prod_append] at hn ⊢
  simp only [Cost, number, divisorSum] at hc
  rcases hc with hc|⟨hc,_⟩|hc
  · omega
  · omega
  · exact hc

theorem mod6test_sound {xs ys : Coordinates} {b : Box} (h : b.Matches xs ys)
    (ht : mod6test b = true) : 6 ∣ divisorSum (xs ++ ys) ∧ 3 ∣ number (xs ++ ys) := by
  simp only [mod6test, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨s,hs,hfix,hd⟩,t,ht,hd'⟩ := ht
  obtain ⟨x,hx,hfx⟩ := exists_fit_of_mem h.1 hs
  obtain ⟨y,hy,hfy⟩ := exists_fit_of_mem h.1 ht
  rw [hfx.2.1, hfx.2.2.2 hfix] at hd
  rw [hfy.2.1] at hd'
  constructor
  · apply hd.trans
    exact List.dvd_prod (List.mem_map_of_mem (f := fun a : ℕ × ℕ => powerSum a.1 a.2)
      (List.mem_append_left ys hx))
  · apply (hd'.trans (pow_dvd_pow _ hfy.2.2.1)).trans
    exact List.dvd_prod (List.mem_map_of_mem (f := fun a : ℕ × ℕ => a.1 ^ a.2)
      (List.mem_append_left ys hy))

def Box.Proves (b : Box) (P : ℕ → ℕ → Prop) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    (number (xs ++ ys)).Abundant → P (number (xs ++ ys)) (divisorSum (xs ++ ys))

variable {P : ℕ → ℕ → Prop}
theorem close_of_ranked_upper {b : Box} (hnext : 1 < b.next) (hodd : Odd b.next)
    (hbound : rankedUpperNum b ≤ 2 * rankedUpperDen b) : b.Proves P := by
  intro xs ys ⟨hslots, htail, hlen⟩ hvalid hw
  let ps := tailPrimeFloor b.next b.remaining
  have hp : ∀ q ∈ ps, 1 < q := tailPrimeFloor_gt_one hnext _
  have hslot (s : Slot) (hs : s ∈ b.slots) : 1 < s.prime := by
    obtain ⟨x, _, hx⟩ := exists_fit_of_mem hslots hs
    rw [hx.2.1]
    exact hx.1.one_lt
  have hden : 0 < rankedUpperDen b := Nat.mul_pos (slot_den_pos hslot) (ranked_floor_den_pos hp)
  have hupper : (b.slots.map Slot.upper).prod * (ps.map limitingIndex).prod ≤ 2 := by
    rw [slot_upper_eq hslot, ranked_indices_eq hp, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
    change (rankedUpperNum b : ℚ) / (rankedUpperDen b : ℚ) ≤ 2
    rw [div_le_iff₀ (by exact_mod_cast hden)]
    exact_mod_cast hbound
  have hrat := floorIndex_upper (tailPrimeFloor_correct hodd htail b.remaining)
    (by simpa only [tailPrimeFloor_length] using hlen.le) hp
  have hle : ((xs ++ ys).map (fun x => index x.1 x.2)).prod ≤ 2 := by
    rw [List.map_append, List.prod_append]
    exact (mul_le_mul (slot_prod_upper hslots) hrat (coordinate_prod_nonneg _)
      ((coordinate_prod_nonneg _).trans (slot_prod_upper hslots))).trans hupper
  rw [coordinate_index_eq, divisorSum_eq hvalid, ← Nat.abundancyIndex] at hle
  exact False.elim <| (Nat.abundant_iff_two_lt_abundancyIndex.mp hw).not_ge hle

theorem split_next {ss : List Slot} {p r : ℕ} (hodd : Odd p)
    (hskip : (⟨ss, p + 2, r + 1⟩ : Box).Proves P)
    (htake : p.Prime → (⟨ss ++ [⟨p, 1, false⟩], p + 2, r⟩ : Box).Proves P) :
    (⟨ss, p, r + 1⟩ : Box).Proves P := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hw
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    change p ≤ q at hpq
    by_cases heq : q = p
    · subst q
      have hfit : Slot.Fits ⟨p, 1, false⟩ (p, e) := ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (p, e) :: ys = (xs ++ [(p, e)]) ++ ys := by simp [List.append_assoc]
      rw [eq] at hcoord hw ⊢
      exact htake hq (xs ++ [(p, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hw
    · have hqmin : p + 2 ≤ q := by
        obtain ⟨a, ha⟩ := hodd
        obtain ⟨b, hb⟩ := hqodd
        omega
      exact hskip xs ((q, e) :: ys) ⟨hx, ⟨hqmin, hqlo, hq, hqodd, he, ht⟩, hlen⟩
        hcoord hw

theorem search_sound {stop fuel : ℕ} {b : Box} {ok : Box → Bool}
    (hleaf : ∀ u : Box, 1 < u.next → Odd u.next → u.remaining = stop → ok u = true → u.Proves P)
    (hlo : 1 < b.next) (hodd : Odd b.next) (h : search stop ok fuel b = true) : b.Proves P := by
  induction fuel generalizing b with
  | zero => simp [search] at h
  | succ fuel ih =>
    rw [search, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with hu | h
    · exact close_of_ranked_upper hlo hodd hu
    split at h
    · exact hleaf b hlo hodd (by assumption) h
    obtain ⟨ss,p,(_|r)⟩ := b
    · contradiction
    · have hp : 1 < p + 2 := by omega
      have ho : Odd (p + 2) := by
        obtain ⟨k,hk⟩ := hodd
        exact ⟨k+1, by dsimp at hk; omega⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      refine split_next hodd (ih hp ho h.1) ?_
      intro hpr
      apply ih hp ho
      exact h.2.resolve_left (by simp [mayBeOddPrime_of_prime hpr])

theorem no42_sound {b : Box} (hlo : 1 < b.next) (ho : Odd b.next) (h : no42 b = true) :
    b.Proves Exclude42 := by
  refine search_sound ?_ hlo ho h
  intro u _ _ hzero hslot xs ys hm _ _
  have hy := List.length_eq_zero_iff.mp (hm.2.2.trans hzero)
  subst ys
  simpa only [List.append_nil, one_mul] using residues_sound hm.1 hslot

def Conclusion (n s : ℕ) : Prop :=
  n < 10^21 → Odd n → (∀ d ∈ n.properDivisors, d.Deficient) →
    33 < s - 2*n → HasSubsetSum n.properDivisors (s-2*n)

set_option maxHeartbeats 1600000 in
theorem leaf_sound (b : Box) (hlo : 1 < b.next) (hodd : Odd b.next)
    (hr : b.remaining = 5) (h : leaf b = true) : b.Proves Conclusion := by
  intro xs ys hmatch hv hA hcap ho hprim he
  have hlen := hmatch.2.2.trans hr
  have hxs := primeCoordinates_left hv
  have hbase := minimum_valid hmatch.1 hxs
  let n := number b.minimum
  let u := number xs

  let G := gap (divisorSum b.minimum - n)
  have hg : 0 < G := by unfold G gap; split <;> decide
  have hg4 : G ≤ 4 := by unfold G gap; split <;> decide
  simp only [leaf, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hn0,ht0,h45,hnxt,hrb⟩, hok⟩, hslots⟩, hlow⟩ := h
  have hbaseT := properSum_of_validCoordinates hbase
  let T := ∑ d ∈ n.properDivisors, d
  have hT : T = divisorSum b.minimum - n := hbaseT
  have hcert : Covered n.properDivisors 150 (T - 150) := by
    rw [hT]
    exact CentralCoverData.sound hbaseT hok
  have hsize : 5900 ≤ T := by rw [hT]; exact ht0
  have hG : 11500 ≤ T ∨ G ≤ 2 := by rw [hT]; unfold G gap; split <;> omega
  have hbits : ∀ i, (subsetBits (seed b.minimum).seed).testBit i = true →
      HasSubsetSum n.properDivisors i := by
    intro i hi
    simp only [CentralCoverData.ok, Bool.and_eq_true] at hok
    have hd := divisorListOk_sound hok.1.1.1
    obtain ⟨w,hw,hs⟩ := testBit_subsetBits (List.nodup_append.mp hd.1).1 hi
    refine ⟨w,?_,hs⟩
    exact hw.trans (fun d h => hd.2 (List.mem_toFinset.mpr
      (List.mem_append_left _ (List.mem_toFinset.mp h))))
  simp only [lowTest, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hlow
  have hfixedLow : DenseLowSums n.properDivisors 150 G := by
    intro j hj
    obtain ⟨d,hd,hit⟩ := (hlow j (by omega)).1
    change d < G at hd
    exact ⟨j+d, by omega, by omega, hbits _ hit⟩
  have hn : 0 < n := number_pos hbase.1
  have hu : 0 < u := number_pos hxs.1
  obtain ⟨k, hk, heq, hprimes⟩ := number_of_fits_mul hmatch.1
  have heq' : u = n * k := heq
  have hnU : n ∣ u := ⟨k, heq'⟩
  have hsub := properDivisorSubsetOfDvd hu hnU
  have hcofactor (q : ℕ) (hp : q.Prime) (hd : q ∣ k) :
      q ∣ n ∧ q * G + 2 * 150 ≤ (∑ d ∈ (ordCompl[q] n).divisors, d) + 1 := by
    obtain ⟨s, hs, hfix, hp'⟩ := hprimes q hp hd
    obtain ⟨he, hbudget⟩ := (hslots s hs).resolve_left (by simp [hfix])
    have hsm : (q, s.exponent) ∈ b.minimum := by
      exact List.mem_map.mpr ⟨s, hs, by simp [Slot.minimum, hp']⟩
    let rest := b.minimum.erase (q, s.exponent)
    obtain ⟨hrest, hq, hnot, hnumber⟩ := erase_coordinate hbase hsm
    have hrest' : PrimeCoordinates rest := hrest
    have hnot' : ¬ q ∣ number rest := hnot
    have hnumber' : n = number rest * q ^ s.exponent := hnumber
    have hc : ordCompl[q] n = number rest := by
      rw [hnumber', Nat.mul_comm, Nat.ordCompl_pow_mul_of_not_dvd _ hq hnot']
    constructor
    · have hdvd : q ^ s.exponent ∣ n := by
        rw [hnumber']
        exact dvd_mul_left _ _
      exact (dvd_pow_self q he.ne').trans hdvd
    · rw [hc, ← divisorSum_eq hrest']
      simpa only [Slot.minimum, hp'] using hbudget

  have hxy : number (xs ++ ys) = u * number ys := by simp [number, u]
  have hys : PrimeCoordinates ys :=
    ⟨fun x hx => hv.1 _ (List.mem_append_right xs hx), (List.pairwise_append.mp hv.2).2.1⟩
  have hp : 0 < number ys := number_pos hys.1
  have hsub' := properDivisorSubsetOfDvd (Nat.mul_pos hu hp) (dvd_mul_right u (number ys))
  by_cases hsmall : divisorSum (xs ++ ys) - 2*number (xs ++ ys) < 150
  · rcases (hlow _ hsmall).2 with (((hit|hle)|⟨h4,hn4⟩)|⟨h6,hn6⟩)|⟨heq,hex⟩
    · obtain ⟨w,hw,hs⟩ := hbits _ hit
      refine ⟨w, ?_, hs⟩
      rw [hxy]
      exact hw.trans (hsub.trans hsub')
    · omega
    · have := mod4test_sound hmatch h4 hcap
      obtain ⟨k,hk⟩ := ho
      omega
    · obtain ⟨_,_⟩ := mod6test_sound hmatch h6
      omega
    · exact False.elim (no42_sound hlo hodd hex xs ys hmatch hv hA hcap (by omega))
  have hcover : Covered u.properDivisors 150 ((∑ d ∈ u.properDivisors, d)-150) := by
    rw [heq']
    exact cover_mul_existing_prime_factors hn hk hg (show 2 * 150 ≤ T by omega)
      hcert hfixedLow hcofactor
  have hcop : u.Coprime (number ys) := by
    apply Nat.coprime_list_prod_left_iff.mpr
    intro v hv'
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv'
    exact (coprime_coordinateProduct (hxs.1 x hx) hys.1
      (fun y hy => ((List.pairwise_append.mp hv.2).2.2 x hx y hy).ne)).pow_left _
  have hminor : Minorant (7-ys.length) u := by
    rw [hlen]
    refine ⟨n,hn,hnU,?_⟩
    rw [show (∑ d ∈ n.divisors, d) = divisorSum b.minimum from (divisorSum_eq hbase).symm]
    exact hrb
  have hc := lift_tail hu (h45.trans hnU) hys (tailFits_weaken hnxt hmatch.2.1)
    hlen.le hcop (hxy ▸ hcap) (hxy ▸ hprim)
    (by rw [hlen]; exact hn0.trans (Nat.le_of_dvd hu hnU)) hminor hg hg4
    (hsize.trans (sum_le_sum_of_subset hsub))
    (hG.imp_left (fun hx => hx.trans (sum_le_sum_of_subset hsub))) (hfixedLow.mono hsub) hcover
  rw [← hxy] at hc
  apply hc _ (by omega)
  rw [properSum_of_validCoordinates hv]
  have hnsmall : 6400 ≤ number (xs ++ ys) := hxy.symm ▸
    hn0.trans ((Nat.le_of_dvd hu hnU).trans (Nat.le_mul_of_pos_right _ hp))
  omega
theorem of_prefix {n next remaining : ℕ} {ss : List Slot}
    (root : Box.Proves ⟨ss, next, remaining⟩ Conclusion)
    (ho : Odd n) (ha : n.Abundant)
    (hfits : List.Forall₂ Slot.Fits ss ((ss.map Slot.prime).map (fun p => (p, n.factorization p))))
    (hnext : 2 < next)
    (hcard : n.primeFactors.card = ss.length + remaining)
    (hsorted : (ss.map Slot.prime).Pairwise (· < ·))
    (hprefix : n.primeFactors.filter (· < next) = (ss.map Slot.prime).toFinset) :
    Conclusion n (∑ d ∈ n.divisors, d) := by
  let tailPrimes := n.primeFactors.filter (next ≤ ·)
  have memSmall (p : ℕ) : p ∈ ss.map Slot.prime ↔ p ∈ n.primeFactors ∧ p < next := by
    rw [← List.mem_toFinset, ← hprefix, Finset.mem_filter]
  have memLarge (p : ℕ) : p ∈ tailPrimes.sort ↔ p ∈ n.primeFactors ∧ next ≤ p := by
    simp only [tailPrimes, Finset.mem_sort, Finset.mem_filter]
  have hsort : n.primeFactors.sort = (ss.map Slot.prime) ++ tailPrimes.sort := by
    apply n.primeFactors.sortedLT_sort.pairwise.eq_of_mem_iff
    · refine List.pairwise_append.mpr ⟨hsorted, tailPrimes.sortedLT_sort.pairwise, ?_⟩
      intro p hp q hq
      exact ((memSmall p).mp hp).2.trans_le ((memLarge q).mp hq).2
    · intro p
      rw [Finset.mem_sort, List.mem_append, memSmall, memLarge]
      constructor
      · intro hp
        by_cases hlt : p < next
        · exact Or.inl ⟨hp, hlt⟩
        · exact Or.inr ⟨hp, Nat.le_of_not_gt hlt⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  let xs : Coordinates := (ss.map Slot.prime).map (fun p => (p, n.factorization p))
  let ys : Coordinates := tailPrimes.sort.map (fun p => (p, n.factorization p))
  have hcoords : primeCoordinates n = xs ++ ys := by
    rw [primeCoordinates, hsort, List.map_append]
  have hvalid : PrimeCoordinates (xs ++ ys) := by
    rw [← hcoords]
    exact ⟨fun x hx => (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  have htail : TailFits next ys := by
    apply tailFits_of_sorted hnext _ _ (List.pairwise_append.mp hvalid.2).2.1
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact ((memLarge p).mp hp).2
    · intro x hx
      have hmem : x ∈ primeCoordinates n := hcoords.symm ▸ List.mem_append_right xs hx
      exact ⟨(primeCoordinates_prime_pos hmem).1, primeCoordinates_odd ho hmem,
        (primeCoordinates_prime_pos hmem).2⟩
  have hlength : ys.length = remaining := by
    have hlen := primeCoordinates_length n
    rw [hcoords, List.length_append, hcard] at hlen
    have hxs : xs.length = ss.length := by simp [xs]
    omega
  have hnumber : number (xs ++ ys) = n := by
    rw [← hcoords]
    exact primeCoordinates_prod ho.pos.ne'
  have hresult := root xs ys ⟨hfits, htail, hlength⟩ hvalid (hnumber.symm ▸ ha)
  rw [divisorSum_eq hvalid, hnumber] at hresult
  exact hresult

set_option maxRecDepth 12000 in
set_option maxHeartbeats 64000000 in
private theorem scanA : search 5 leaf 512 startA = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 64000000 in
private theorem scanB : search 5 leaf 512 startB = true := by decide +kernel

theorem of_nine {n : ℕ} (ho : Odd n) (ha : n.Abundant) (h3 : 3 ∣ n)
    (hc : n.primeFactors.card = 9) (h5 : 5 ∣ n) (h7 : ¬ 7 ∣ n) (he3 : n.factorization 3 = 2) :
    Conclusion n (∑ d ∈ n.divisors, d) := by
  have hn := ho.pos.ne'
  have hprefix : n.primeFactors.filter (· < 11) = {3,5} := by
    ext p
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hp11⟩
      have small : ∀ t : Fin 11, t.val.Prime → t.val = 2 ∨ t.val = 3 ∨ t.val = 5 ∨ t.val = 7 := by decide
      have hd := Nat.dvd_of_mem_primeFactors hp
      have h2 : ¬ 2 ∣ n := fun h => Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr h)
      rcases small ⟨p,hp11⟩ (Nat.prime_of_mem_primeFactors hp) with h|h|h|h
      · exact False.elim (h2 (by rwa [← show p = 2 from h]))
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (h7 (by rwa [← show p = 7 from h]))
    · rintro (rfl | rfl)
      · exact ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3,hn⟩, by decide⟩
      · exact ⟨Nat.mem_primeFactors.mpr ⟨by decide,h5,hn⟩, by decide⟩
  have he5 := ((by decide : Nat.Prime 5).dvd_iff_one_le_factorization hn).mp h5
  by_cases he : n.factorization 5 = 1
  · exact of_prefix (search_sound leaf_sound (b := startA) (by decide) (by decide) scanA)
      ho ha (.cons ⟨Nat.prime_three,rfl,he3.ge,fun _ => he3.symm⟩
        (.cons ⟨(by decide : Nat.Prime 5),rfl,he.ge,fun _ => he.symm⟩ .nil))
      (by decide) hc (by decide) (by simpa using hprefix)
  · exact of_prefix (search_sound leaf_sound (b := startB) (by decide) (by decide) scanB)
      ho ha (.cons ⟨Nat.prime_three,rfl,he3.ge,fun _ => he3.symm⟩
        (.cons ⟨(by decide : Nat.Prime 5),rfl,(show 2 ≤ n.factorization 5 by omega),
          fun h => False.elim (Bool.false_ne_true h)⟩ .nil))
      (by decide) hc (by decide) (by simpa using hprefix)

end OddWeirdSubproblems

open OddWeirdSubproblems Finset

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro n hn ho ha hp h3 hc h5 h7 he3 e hbig
  have hx := of_nine ho ha h3 hc h5 h7 he3 hn ho hp
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self,
    show (∑ i ∈ n.properDivisors, i) + n - 2*n = e by unfold e; omega] at hx
  obtain ⟨w,hw,hs⟩ := hx hbig
  let D : Finset ℕ := {1,3,5,9,15}
  have possible : ∀ s ∈ D.powerset, (∑ x ∈ s, x) ≤ 33 ∧
      (∑ x ∈ s, x) ∉ ({2,7,11,22,26,31} : Finset ℕ) := by unfold D; decide +kernel
  have hpair := sum_sdiff (f := fun x : ℕ => x) (inter_subset_left : w ∩ D ⊆ w)
  rw [show w \ (w ∩ D) = w \ D by ext; simp, hs] at hpair
  refine ⟨w \ D, sdiff_subset_sdiff hw (Subset.refl _), by omega, ?_⟩
  rw [show e - ∑ x ∈ w \ D, x = ∑ x ∈ w ∩ D, x by omega]
  exact possible _ (mem_powerset.mpr inter_subset_right)
