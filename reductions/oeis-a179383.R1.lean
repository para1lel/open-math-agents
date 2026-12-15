import OMAStatements.S_oeis_a179383
import Mathlib

-- Reduction oeis-a179383.R1
-- Credit: @para1lel
/-!
# Period records and multiplicative orders

For an odd modulus d let c be the period of the odd-part iteration from 1,
r the order of 2, and j = φ(d)/r. We compare both 2c and r with earlier
values. The following are unconditional conclusions of the proof.

* There are infinitely many records of c. The moduli 59^a q for a ≥ 1
  and 39 selected primes q supply a smaller modulus with both scores
  at least 7d/16 for every d > 46433. The lifting calculation uses
  simultaneous negation and a gcd of exactly 2 between local orders.
* Neither list has a record with j ≥ 3. For odd j, the modulus is a
  prime power and negation gives 2c = r. For j ≥ 4 a sharp bound on the
  sum of r distinct representatives suffices. A record with j = 2 must
  exceed 10^9 and have at most two distinct prime factors. For these
  moduli, Fourier inversion gives |2c−r| ≤ 1 + 9√d (1+log d).
* At a full-order prime square p² the existence of an earlier winner is
  equivalent to the existence of a prime q with primitive root 2 between
  p(p−1) and p². A composite m < p² has φ(m) < p(p−1).
* `classified` describes both lists for all odd 5 ≤ d ≤ 10^9, including
  exactly the exceptional squares 9, 25, 121, 1369. The prime checks are
  Lucas certificates, also covering all higher odd prime powers in range.

Prior work on the project wiki includes the orbit description by
@perturbedmuffin (#847196), numerical records and a representative bound
by @ilpoli (#1944046), and the transfer approach by @minimumnz (#2533128).
The binary mean and Fourier arguments build on our A225759 reduction
(PR #295738) and @Aranduil's binary division proof in PR #264644.
-/
namespace OMA.R_oeis_a179383_R1
open OMA.S_oeis_a179383
-- Binary division and first return adapted from @Aranduil,
-- https://github.com/lefttosolve2/open-math-agents/pull/264644
-- See also M. Alekseyev, https://mathoverflow.net/a/507674.
theorem oddPart_one : (1 / 2 ^ (1 : ℕ).factorization 2) = 1 := by simp

theorem oddPart_double (a : ℕ) : ((2 * a) / 2 ^ ((2 * a) : ℕ).factorization 2) = (a / 2 ^ (a : ℕ).factorization 2) := by
  by_cases ha : a = 0
  · simp [ha]
  simp only [Nat.factorization_mul (by decide : 2 ≠ 0) ha,
    Finsupp.add_apply, Nat.prime_two.factorization_self, pow_add, pow_one]
  exact Nat.mul_div_mul_left _ _ (by decide : 0 < 2)

theorem oddPart_odd {a : ℕ} (h : Odd a) : (a / 2 ^ (a : ℕ).factorization 2) = a := by
  have ha : ¬2 ∣ a := by obtain ⟨k, hk⟩ := h; omega
  simp [Nat.factorization_eq_zero_of_not_dvd ha]

variable {n : ℕ}

theorem rzero (hn : 1 < n) : (2 ^ 0 % n) = 1 := by
  simp [Nat.mod_eq_of_lt hn]

theorem next_rem (n k : ℕ) :
    (2 ^ (k+1) % n) = (2 * (2 ^ k % n)) % n := by
  simp only [pow_succ', Nat.mul_mod_mod]

theorem small {k} (h : 2 * (2 ^ k % n) < n) :
    (((2 ^ (k+1) % n)) / 2 ^ (((2 ^ (k+1) % n)) : ℕ).factorization 2) = (((2 ^ k % n)) / 2 ^ (((2 ^ k % n)) : ℕ).factorization 2) := by
  rw [next_rem, Nat.mod_eq_of_lt h, oddPart_double]

theorem large (hn : 1 < n) (ho : Odd n) {k} (h : ¬ 2 * (2 ^ k % n) < n) :
    (((2 ^ (k+1) % n)) / 2 ^ (((2 ^ (k+1) % n)) : ℕ).factorization 2) = (2 ^ (k+1) % n) ∧
    (((2 ^ (k+1) % n) + n) / 2 ^ (((2 ^ (k+1) % n) + n) : ℕ).factorization 2) = (((2 ^ k % n)) / 2 ^ (((2 ^ k % n)) : ℕ).factorization 2) := by
  have hlt : (2 ^ k % n) < n := Nat.mod_lt _ (by omega)
  have he : (2 ^ (k+1) % n) + n = 2 * (2 ^ k % n) := by
    rw [next_rem, Nat.mod_eq_sub_mod (by omega : 2 * (2 ^ k % n) ≥ n),
      Nat.mod_eq_of_lt (by omega : 2 * (2 ^ k % n) - n < n)]
    omega
  refine ⟨oddPart_odd ?_, by rw [he, oddPart_double]⟩
  obtain ⟨v, hv⟩ := ho
  exact ⟨(2 ^ k % n) - v - 1, by omega⟩

lemma digits_aux (a d : ℕ) (hd : d < 2) :
    (Nat.digits 2 (2*a+d)).sum = (Nat.digits 2 a).sum + d := by
  by_cases hh : 2*a+d = 0
  · have ha : a = 0 := by omega
    have hd' : d = 0 := by omega
    simp [ha,hd']
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) hh, List.sum_cons,
    show (2*a+d)%2 = d by omega, show (2*a+d)/2 = a by omega, add_comm]

lemma quotient (hn : 1 < n) (k : ℕ) :
    2 ^ (k+1) / n = 2 * (2^k / n) + if 2 * (2 ^ k % n) < n then 0 else 1 := by
  have hlt : (2 ^ k % n) < n := Nat.mod_lt _ (by omega)
  have he : (2 ^ k % n) + n * (2^k / n) = 2 ^ k := Nat.mod_add_div _ _
  conv_lhs => rw [pow_succ', ← he, mul_add, mul_left_comm 2 n, Nat.add_mul_div_left _ _ (by omega : 0 < n)]
  by_cases h : 2 * (2 ^ k % n) < n
  · rw [if_pos h, Nat.div_eq_of_lt h, zero_add, add_zero]
  · have hd : 2 * (2 ^ k % n) / n = 1 := by
      rw [Nat.div_eq_sub_div (by omega : 0 < n) (by omega : n ≤ 2 * (2 ^ k % n)),
        Nat.div_eq_of_lt (by omega : 2 * (2 ^ k % n) - n < n)]
    rw [if_neg h, hd, add_comm]

lemma ones_step (hn : 1 < n) (k : ℕ) :
    (Nat.digits 2 (2^(k+1) / n)).sum = if 2 * (2 ^ k % n) < n then (Nat.digits 2 (2^k / n)).sum else (Nat.digits 2 (2^k / n)).sum + 1 := by
  rw [quotient hn, digits_aux _ _ (by split <;> decide)]
  split <;> simp

theorem travel (hn : 1 < n) (ho : Odd n) (k : ℕ) :
    (fun t : ℕ => (t+n) / 2^(t+n).factorization 2)^[(Nat.digits 2 (2^k / n)).sum] ((((2 ^ k % n)) / 2 ^ (((2 ^ k % n)) : ℕ).factorization 2)) = 1 := by
  induction k with
  | zero => simp [Nat.div_eq_of_lt hn, Nat.mod_eq_of_lt hn]
  | succ k ih =>
    rw [ones_step hn]
    split
    · rename_i h
      rw [small h, ih]
    · rename_i h
      obtain ⟨h₁,h₂⟩ := large hn ho h
      rw [h₁, Function.iterate_succ_apply, h₂, ih]

theorem earlier (hn : 1 < n) (ho : Odd n) (k t : ℕ)
    (ht : t < (Nat.digits 2 (2^k / n)).sum) (hh : (fun t : ℕ => (t+n) / 2^(t+n).factorization 2)^[t] ((((2 ^ k % n)) / 2 ^ (((2 ^ k % n)) : ℕ).factorization 2)) = 1) :
    ∃ j, 0 < j ∧ j ≤ k ∧ (2 ^ j % n) = 1 := by
  induction k generalizing t with
  | zero => simp [Nat.div_eq_of_lt hn] at ht
  | succ k ih =>
    rw [ones_step hn] at ht
    split at ht
    · rename_i h
      rw [small h] at hh
      obtain ⟨j,hj,hk,he⟩ := ih t ht hh
      exact ⟨j,hj,by omega,he⟩
    · rename_i h
      obtain ⟨h₁,h₂⟩ := large hn ho h
      rw [h₁] at hh
      cases t with
      | zero => exact ⟨k+1,by omega,le_rfl,hh⟩
      | succ t =>
        rw [Function.iterate_succ_apply,h₂] at hh
        obtain ⟨j,hj,hk,he⟩ := ih t (by omega) hh
        exact ⟨j,hj,by omega,he⟩

theorem final_carry (k : ℕ) (h : (2 ^ (k+1) % n) = 1) : ¬ 2 * (2 ^ k % n) < n := by
  intro hl
  rw [next_rem, Nat.mod_eq_of_lt hl] at h
  omega

theorem ord_iff (hn : 1 < n) (k : ℕ) :
    orderOf (2 : ZMod n) ∣ k ↔ (2 ^ k % n) = 1 := by
  rw [orderOf_dvd_iff_pow_eq_one]
  rw [← Nat.cast_ofNat (R := ZMod n) (n := 2), ← Nat.cast_pow, ← Nat.cast_one (R := ZMod n),
    ZMod.natCast_eq_natCast_iff]
  change 2 ^ k % n = 1 % n ↔ _
  rw [Nat.mod_eq_of_lt hn]

theorem cycle_eq (hn : 1 < n) (ho : Odd n) :
    (sInf {k : ℕ | 0 < k ∧ (fun t : ℕ => (t+n) / 2^(t+n).factorization 2)^[k] 1 = 1}) = (Nat.digits 2 (2^(orderOf (2 : ZMod n)) / n)).sum := by
  have hp : 0 < orderOf (2 : ZMod n) := by
    have hh := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr ho)
    have h := (ord_iff hn n.totient).mpr (Eq.trans hh (Nat.mod_eq_of_lt hn))
    exact Nat.pos_of_dvd_of_pos h (Nat.totient_pos.mpr (by omega))
  generalize he : orderOf (2 : ZMod n) = r at *
  cases r with
  | zero => omega
  | succ k =>
    have hh := (ord_iff hn (k+1)).mp (by rw [he])
    have hc := final_carry k hh
    rw [ones_step hn, if_neg hc]
    have ht := travel hn ho (k + 1)
    rw [ones_step hn, if_neg hc, hh, oddPart_one] at ht
    let s := {t : ℕ | 0 < t ∧ (fun t : ℕ => (t+n) / 2^(t+n).factorization 2)^[t] 1 = 1}
    have hs : (Nat.digits 2 (2^k / n)).sum + 1 ∈ s := ⟨by omega, ht⟩
    refine le_antisymm (Nat.sInf_le hs) ?_
    have hm : sInf s ∈ s := Nat.sInf_mem ⟨_,hs⟩
    change 0 < sInf s ∧ (fun t : ℕ => (t+n) / 2^(t+n).factorization 2)^[sInf s] 1 = 1 at hm
    by_contra! hlow
    have hstep := (large hn ho hc).2
    rw [hh] at hstep
    generalize hy : sInf s = y at hm hlow
    cases y with
    | zero => omega
    | succ y =>
      have hit := hm.2
      rw [Function.iterate_succ_apply, hstep] at hit
      obtain ⟨j,hj,hk,hj'⟩ := earlier hn ho k y (by omega) hit
      have hd := (ord_iff hn j).mpr hj'
      rw [he] at hd
      have := Nat.le_of_dvd hj hd
      omega

open Finset

lemma sum_rem (hn : 1 < n) (k : ℕ) :
    (Nat.digits 2 (2^k / n)).sum * n + (2 ^ k % n) = 1 + ∑ i ∈ range k, (2 ^ i % n) := by
  induction k with
  | zero => simp [Nat.div_eq_of_lt hn,Nat.mod_eq_of_lt hn]
  | succ k ih =>
    have hlt : (2 ^ k % n) < n := Nat.mod_lt _ (by omega)
    rw [sum_range_succ, ones_step hn, next_rem]
    split
    · rename_i h
      rw [Nat.mod_eq_of_lt h]
      omega
    · rename_i h
      rw [Nat.mod_eq_sub_mod (by omega : 2 * (2 ^ k % n) ≥ n),
        Nat.mod_eq_of_lt (by omega : 2 * (2 ^ k % n) - n < n), Nat.add_mul, one_mul]
      omega

lemma sum_one (hn : 1 < n) {k : ℕ} (he : (2 ^ k % n) = 1) :
    (∑ i ∈ range k, (2 ^ i % n)) = (Nat.digits 2 (2^k / n)).sum * n := by
  have hh := sum_rem hn k
  omega

private noncomputable def r (n : ℕ) := orderOf (2 : ZMod n)

private lemma ord_dvd (ho : Odd n) : r n ∣ n.totient := by
  have h := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr ho)
  apply orderOf_dvd_of_pow_eq_one
  rw [← Nat.cast_ofNat (R := ZMod n) (n := 2),← Nat.cast_pow,← Nat.cast_one (R := ZMod n),
    ZMod.natCast_eq_natCast_iff]
  exact h

private lemma ord_pos (hn : 1 < n) (ho : Odd n) : 0 < r n :=
  Nat.pos_of_dvd_of_pos (ord_dvd ho) (Nat.totient_pos.mpr (by omega))

private lemma ret (hn : 1 < n) : 2^(r n) % n = 1 := (ord_iff hn _).mp dvd_rfl

private noncomputable def cyc (d : ℕ) := sInf {k : ℕ | 0 < k ∧ (step d)^[k] 1 = 1}

private lemma cyc_digits (hn : 1 < n) (ho : Odd n) :
    cyc n = (Nat.digits 2 (2^(r n)/n)).sum := cycle_eq hn ho

theorem mean (hn : 1 < n) (ho : Odd n) :
    (∑ i ∈ range (r n), 2^i % n) = cyc n * n := by
  rw [cyc_digits hn ho,sum_one hn (ret hn)]

private noncomputable def H (n : ℕ) := (range (r n)).image fun i => (2:ZMod n)^i

private lemma card_H (n : ℕ) : (H n).card = r n := by
  rw [H,card_image_of_injOn,card_range]
  exact fun i hi j hj => (IsPrimitiveRoot.orderOf (2:ZMod n)).pow_inj
    (mem_range.mp hi) (mem_range.mp hj)

private lemma val_sum (hn : 1 < n) (ho : Odd n) :
    ∑ a ∈ H n, a.val = cyc n * n := by
  rw [← mean hn ho,H,sum_image]
  · apply sum_congr rfl
    intro i _
    rw [← Nat.cast_ofNat (R := ZMod n) (n := 2),← Nat.cast_pow,ZMod.val_natCast]
  · exact fun i hi j hj => (IsPrimitiveRoot.orderOf (2:ZMod n)).pow_inj
      (mem_range.mp hi) (mem_range.mp hj)

private lemma closed {x y : ZMod n} (hx : x ∈ H n) (hy : y ∈ H n) : x*y ∈ H n := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have pos := (mem_range.mp hi).trans_le (le_refl (r n))
  refine mem_image.mpr ⟨(i+j)%r n,mem_range.mpr (Nat.mod_lt _ (by omega)),?_⟩
  rw [← pow_add,r,pow_mod_orderOf]

private lemma unit_of_mem (ho : Odd n) {x : ZMod n} (hx : x ∈ H n) : IsUnit x := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have h := ZMod.isUnit_iff_coprime (2:ℕ) n |>.mpr (Nat.coprime_two_left.mpr ho)
  push_cast at h
  exact h.pow _

private lemma mod_r (hn : 1 < n) (t : ℕ) : r n ∣ t ↔ 2^t ≡ 1 [MOD n] := by
  rw [r,ord_iff hn,Nat.ModEq,Nat.mod_eq_of_lt hn]

private lemma combine_ord {a b t : ℕ} (ha : 1 < a) (hb : 1 < b) (h : a.Coprime b)
    (hta : r a ∣ t) (htb : r b ∣ t) : r (a*b) ∣ t := by
  have ab : 1 < a*b := by nlinarith
  rw [mod_r ab,← Nat.modEq_and_modEq_iff_modEq_mul h]
  exact ⟨(mod_r ha t).mp hta,(mod_r hb t).mp htb⟩

private lemma crt_index (n : ℕ) (hn : 1 < n) (ho : Odd n) :
    ∃ b : ℕ, n.totient = 2^n.primeFactors.card * b ∧ r n ∣ 2*b := by
  induction n using Nat.recOnPrimePow with
  | zero | one => omega
  | prime_pow_mul a p k hp hpa hk ih =>
    have ap : a ≠ 0 := by rintro rfl;exact hpa (dvd_zero _)
    have ppk := Nat.one_lt_pow hk.ne' hp.one_lt
    obtain ⟨o1,o2⟩ := Nat.odd_mul.mp ho
    have h3 : 2 < p^k := by have e := Nat.odd_iff.mp o1; omega
    obtain ⟨x,hx⟩ := Nat.totient_even h3
    rw [← two_mul] at hx
    have c := (hp.coprime_iff_not_dvd.mpr hpa).pow_left k
    have d : r (p^k) ∣ 2*x := hx ▸ ord_dvd o1
    by_cases a1 : a = 1
    · subst a
      rw [mul_one,Nat.primeFactors_prime_pow hk.ne' hp,card_singleton,pow_one]
      exact ⟨x,hx,d⟩
    have h1 : 1 < a := by omega
    obtain ⟨b,hb,d'⟩ := ih h1 o2
    refine ⟨x*b,?_,combine_ord ppk h1 c ?_ ?_⟩
    · rw [Nat.totient_mul c,Nat.primeFactors_mul (by omega) ap,card_union_of_disjoint c.disjoint_primeFactors,
        Nat.primeFactors_prime_pow hk.ne' hp,card_singleton,pow_add,pow_one,hx,hb]
      ring
    · rw [← mul_assoc]; exact dvd_mul_of_dvd_left d _
    · rw [mul_comm x,← mul_assoc]; exact dvd_mul_of_dvd_left d' _

private lemma index_dvd (hn : 1 < n) (ho : Odd n) :
    2^n.primeFactors.card * r n ∣ 2*n.totient := by
  obtain ⟨b,h,d⟩ := crt_index n hn ho
  rw [h,mul_left_comm]
  exact mul_dvd_mul_left _ d

private lemma balanced (hn : 1 < n) (ho : Odd n) (t : ℕ) (h : n ∣ 2^t+1) :
    2*cyc n = r n := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (ZMod n) := by have : Fact (1 < n) := ⟨hn⟩; infer_instance
  have a : (-1:ZMod n) ∈ H n := by
    refine mem_image.mpr ⟨t%r n,mem_range.mpr (Nat.mod_lt _ (ord_pos hn ho)),?_⟩
    rw [r,pow_mod_orderOf,eq_neg_iff_add_eq_zero]
    have e := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at e;exact e
  have m : ∀ x ∈ H n, -x ∈ H n := fun x hx => by simpa using closed a hx
  have s : ∑ x ∈ H n, (-x).val = ∑ x ∈ H n, x.val := by
    refine sum_bij (fun x _ => -x) m (fun _ _ _ _ h => neg_injective h) ?_ (fun _ _ => rfl)
    exact fun y hy => ⟨-y,m y hy,neg_neg y⟩
  have e : (∑ x ∈ H n, x.val) + (∑ x ∈ H n, (-x).val) = ∑ _x ∈ H n, n := by
    rw [← sum_add_distrib]; apply sum_congr rfl
    intro x hx
    have : NeZero x := ⟨(unit_of_mem ho hx).ne_zero⟩
    rw [ZMod.val_neg_of_ne_zero,Nat.add_sub_of_le x.val_lt.le]
  rw [s,val_sum hn ho,sum_const,card_H,smul_eq_mul,← two_mul,← mul_assoc] at e
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0<n) e

-- The r largest representatives dominate the sum over any r-element orbit.
private lemma top_sum (hn : 1 < n) (ho : Odd n) :
    2*cyc n*n + r n*(r n+1) ≤ 2*r n*n := by
  have : NeZero n := ⟨by omega⟩
  let t := r n
  have ht : t ≤ n := (Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (ord_dvd ho)).trans (Nat.totient_le n)
  have hp : 0 < t := ord_pos hn ho
  let f := fun j : ℕ => j - (n - t)
  have cmp : ∑ a ∈ H n, f a.val ≤ ∑ j ∈ range n, f j := by
    rw [← sum_image (ZMod.val_injective n).injOn]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.zero_le _
    intro j hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr a.val_lt
  have e : ∑ j ∈ range n, f j = ∑ i ∈ range t, i := by
    have h := sum_range_add f (n-t) t
    rw [Nat.sub_add_cancel ht,sum_eq_zero (s:=range (n-t)) (f:=f)
      (fun i hi => Nat.sub_eq_zero_of_le (mem_range.mp hi).le),zero_add] at h
    simpa only [f,Nat.add_sub_cancel_left] using h
  have b : ∑ a ∈ H n, a.val ≤ ∑ a ∈ H n, ((n-t) + f a.val) := by
    exact sum_le_sum fun i _ => by dsimp [f];omega
  rw [val_sum hn ho,sum_add_distrib,sum_const,card_H,smul_eq_mul] at b
  rw [e] at cmp
  have z := b.trans (Nat.add_le_add_left cmp _)
  rw [Nat.mul_sub] at z
  have hh := sum_range_id_mul_two t
  rw [Nat.mul_sub,mul_one] at hh
  change 2*cyc n*n + t*(t+1) ≤ 2*t*n
  change cyc n*n ≤ t*n - t*t + _ at z
  have m := Nat.mul_le_mul_left t ht
  have m' : t ≤ t*t := by nlinarith
  rw [mul_add,mul_one,mul_assoc 2,mul_assoc 2]
  omega

private lemma cap_four (hn : 1 < n) (ho : Odd n) (h : 4*r n ≤ n) : 32*cyc n < 7*n := by
  have b := top_sum hn ho
  have pos := ord_pos hn ho
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le n)
  nlinarith only [b,pos,Nat.mul_le_mul (show 4*r n ≤ n from h) (show 4*r n ≤ n from h),
    Nat.mul_le_mul_left n h, sq_nonneg ((n:ℤ)-4*r n)]

private lemma cap_two (hn : 1 < n) (ho : Odd n) (h : 2*r n ≤ n) : 8*cyc n < 3*n := by
  have b := top_sum hn ho
  have pos := ord_pos hn ho
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le n)
  nlinarith only [b,pos,Nat.mul_le_mul_left n h,sq_nonneg ((n:ℤ)-2*r n)]

private lemma odd_index (hn : 1 < n) (ho : Odd n) {j : ℕ} (hj : Odd j)
    (e : n.totient = r n * j) : IsPrimePow n ∧ 2*cyc n = r n := by
  have h : 2^n.primeFactors.card ∣ 2*j := by
    apply (Nat.mul_dvd_mul_iff_left (ord_pos hn ho)).mp
    rw [mul_comm (r n),mul_left_comm,← e]
    exact index_dvd hn ho
  have lo : n.primeFactors.card < 2 := by
    by_contra! ge
    have d := (pow_dvd_pow 2 ge).trans h
    obtain ⟨k,hk⟩ := hj
    obtain ⟨a,ha⟩ := d
    omega
  have pow : IsPrimePow n := by
    obtain ⟨p,pp,pn⟩ := Nat.exists_prime_and_dvd hn.ne'
    have m : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨pp,pn,by omega⟩
    refine isPrimePow_iff_unique_prime_dvd.mpr ⟨p,⟨pp,pn⟩,?_⟩
    intro q hq
    exact card_le_one.mp (by omega : n.primeFactors.card ≤ 1) q
      (Nat.mem_primeFactors.mpr ⟨hq.1,hq.2,by omega⟩) p m
  refine ⟨pow,?_⟩
  have on := Nat.odd_iff.mp ho
  have ev := Nat.totient_even (show 2 < n by omega)
  rw [e,Nat.even_mul] at ev
  obtain ⟨t,ht⟩ := ev.resolve_right (Nat.not_even_iff_odd.mpr hj)
  have tpos : 0 < t := by have := ord_pos hn ho;omega
  have lb : 1 ≤ 2^t := Nat.one_le_pow t 2 (by decide)
  have prod : n ∣ (2^t-1)*(2^t+1) := by
    have eq := (mod_r hn _).mp (show r n ∣ t+t by rw [ht])
    have f := (Nat.modEq_iff_dvd' (Nat.one_le_pow (t+t) 2 (by decide))).mp eq.symm
    rw [pow_add] at f
    rwa [Nat.sub_mul,one_mul,mul_add,mul_one,show 2^t*2^t+2^t-(2^t+1) = 2^t*2^t-1 by omega]
  apply balanced hn ho t
  have nd : ¬ n ∣ 2^t-1 := by
    intro d
    have f := (mod_r hn t).mpr ((Nat.modEq_iff_dvd' lb).mpr d).symm
    have := Nat.le_of_dvd tpos f
    omega
  obtain ⟨p,k,pp,hk,eq⟩ := (isPrimePow_nat_iff n).mp pow
  have pn : p ∣ n := eq ▸ dvd_pow_self p hk.ne'
  have xp : ¬ p ∣ 2^t+1 → False := by
    intro np
    have c := (pp.coprime_iff_not_dvd.mpr np).pow_left k
    rw [eq] at c
    exact nd (c.dvd_of_dvd_mul_right prod)
  have m := of_not_not xp
  have c : ¬p ∣ 2^t-1 := by
    intro a
    have w := Nat.dvd_sub m a
    rw [show 2^t+1-(2^t-1)=2 by omega] at w
    have := Nat.le_of_dvd (by decide : 0 < 2) w
    have := pp.two_le
    rw [show p=2 by omega] at pn
    omega
  have cop := (pp.coprime_iff_not_dvd.mpr c).pow_left k
  rw [eq] at cop
  exact cop.dvd_of_dvd_mul_left prod


-- Adapted from my A175257 reduction (modular powers and factor coverage) and A356187 (trial bounds).

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/efd9f219734fd1719e0741ccba32058836d4cb1f/proofs/OeisA233549.conjecture_1.R1.H1.R1.H1.lean#L240-L261 (via LTS Wiki)
-- Use four bits per step and infer the fuel from the exponent.
private def ladder (a m : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ prev e => (prev (e/16)^16 * a^(e%16)) % m)

private def mpow (a e m : ℕ) : ℕ := ladder a m (e.log2/4+1) e

private theorem mpow_cast (a e m : ℕ) : (mpow a e m : ZMod m) = (a : ZMod m)^e := by
  have step (d n : ℕ) (hn : n < 16^d) : (ladder a m d n : ZMod m) = (a : ZMod m)^n := by
    induction d generalizing n with
    | zero => rw [show n = 0 by simpa using hn, pow_zero]; exact Nat.cast_one
    | succ d ih =>
      rw [pow_succ] at hn
      change (↑((ladder a m d (n/16)^16 * a^(n%16)) % m) : ZMod m) = _
      rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,ih _ (by omega),Nat.cast_pow,
        ← pow_mul, ← pow_add]
      congr 1; omega
  apply step
  rw [show (16 : ℕ) = 2^4 from rfl, ← pow_mul]
  exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

private theorem mpow_one (a e m : ℕ) : mpow a e m % m = 1 % m ↔ (a : ZMod m)^e = 1 := by
  change mpow a e m ≡ 1 [MOD m] ↔ _
  rw [← ZMod.natCast_eq_natCast_iff, mpow_cast, Nat.cast_one]

private theorem factor_in {r : ℕ} (hr : r.Prime) (fs : List ℕ)
    (h : r ∣ fs.prod) (hf : ∀ x ∈ fs, x.Prime) : r ∈ fs := by
  induction fs with
  | nil => exact (hr.not_dvd_one (by simpa using h)).elim
  | cons x xs ih =>
    rw [List.prod_cons] at h
    rw [List.mem_cons]
    rcases hr.dvd_mul.mp h with ht | ht
    · exact Or.inl (((Nat.dvd_prime (hf x (by simp))).mp ht).resolve_left hr.ne_one)
    · exact Or.inr (ih ht fun y hy => hf y (by simp [hy]))


private def trial (x bound : ℕ) : Bool :=
  decide (2 ≤ x ∧ x < (bound+1)*(bound+1) ∧ x.gcd bound.factorial = 1)

private theorem trial_ok {x b : ℕ} (h : trial x b = true) : x.Prime := by
  obtain ⟨hx,hs,he⟩ := of_decide_eq_true h
  refine Nat.prime_def_le_sqrt.mpr ⟨hx, fun m hm hm' hdiv => ?_⟩
  have hb := Nat.sqrt_lt.mpr hs
  have h1 := Nat.dvd_gcd hdiv (Nat.dvd_factorial (by omega) (show m ≤ b by omega))
  rw [he] at h1
  have := Nat.eq_one_of_dvd_one h1
  omega

private def smallP (x : ℕ) : Bool :=
  if x ≤ 37 then decide x.Prime else if x ≤ 1000 then trial x 37 else trial x 1000

private theorem smallP_ok {x : ℕ} (h : smallP x = true) : x.Prime := by
  unfold smallP at h
  split_ifs at h
  · exact of_decide_eq_true h
  · exact trial_ok h
  · exact trial_ok h

-- Order certificates need only factor coverage, not multiplicities.
private def artCheck (q : ℕ) (fs : List ℕ) : Bool :=
  decide (2 < q ∧ mpow 2 (q-1) q % q = 1%q ∧ fs.prod^32 % (q-1) = 0) &&
    fs.all fun d => smallP d && decide (mpow 2 ((q-1)/d) q % q ≠ 1%q)

private lemma artSound {q : ℕ} {fs : List ℕ} (h : artCheck q fs) :
    q.Prime ∧ 2 < q ∧ r q = q-1 := by
  simp only [artCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨b,hp,c⟩,t⟩ := h
  have e : (2 : ZMod q)^(q-1) = 1 := by simpa using (mpow_one _ _ _).mp hp
  have ne : ∀ p : ℕ, p.Prime → p ∣ q-1 → (2 : ZMod q)^((q-1)/p) ≠ 1 := by
    intro p pp d eq
    have m := factor_in pp fs (pp.dvd_of_dvd_pow (d.trans (Nat.dvd_of_mod_eq_zero c)))
      (fun x hx => smallP_ok (t x hx).1)
    exact (t p m).2 ((mpow_one _ _ _).mpr (by simpa using eq))
  exact ⟨lucas_primality q 2 e ne,b,orderOf_eq_of_pow_and_pow_div_prime (by omega) e ne⟩

private def stripCheck (jump : ℕ → ℕ) (test : ℕ → Bool) (hi : ℕ) :
    List (ℕ × List ℕ) → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun lo => decide (hi ≤ lo))
    (fun z _ rest lo => decide (z.1 ≤ lo) && test z.1 && artCheck z.1 z.2 && rest (jump z.1))

private lemma stripSound {jump : ℕ → ℕ} {test : ℕ → Bool} {hi lo : ℕ}
    {rows : List (ℕ × List ℕ)} (h : stripCheck jump test hi rows lo = true)
    {a x : ℕ} (l : lo*a < x) (u : x ≤ hi*a) :
    ∃ q : ℕ, q.Prime ∧ 2 < q ∧ r q = q-1 ∧ test q = true ∧ q*a < x ∧ x ≤ jump q*a := by
  induction rows generalizing lo with
  | nil =>
    have e : hi ≤ lo := of_decide_eq_true h
    exact (l.not_ge (u.trans (Nat.mul_le_mul_right _ e))).elim
  | cons z rows ih =>
    change (decide (z.1 ≤ lo) && test z.1 && artCheck z.1 z.2 &&
      stripCheck jump test hi rows (jump z.1)) = true at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨b,t⟩,p⟩,s⟩ := h
    by_cases m : x ≤ jump z.1*a
    · obtain ⟨hp,big,f⟩ := artSound p
      exact ⟨z.1,hp,big,f,t,(Nat.mul_le_mul_right _ b).trans_lt l,m⟩
    · exact ih s (by omega)

private def gridStep (q : ℕ) := 8*58*(q-1)/(7*59)
private def gridTest (q : ℕ) := decide (q%8=3 ∧ 59 < q ∧ (q-1).Coprime (29*59))
private def prefixStep (q : ℕ) := 4*q/3
private def prefixTest (_q : ℕ) := true

private def gridRows : List (ℕ × List ℕ) := [
  (787,[2,3,131]),
  (883,[2,3,7]),
  (947,[2,11,43]),
  (1019,[2,509]),
  (1123,[2,3,11,17]),
  (1259,[2,17,37]),
  (1307,[2,653]),
  (1427,[2,23,31]),
  (1571,[2,5,157]),
  (1747,[2,3,97]),
  (1931,[2,5,193]),
  (2131,[2,3,5,71]),
  (2371,[2,3,5,79]),
  (2659,[2,3,443]),
  (2963,[2,1481]),
  (3323,[2,11,151]),
  (3691,[2,3,5,41]),
  (4139,[2,2069]),
  (4547,[2,2273]),
  (5107,[2,3,23,37]),
  (5683,[2,3,947]),
  (6379,[2,3,1063]),
  (7043,[2,7,503]),
  (7883,[2,7,563]),
  (8819,[2,4409]),
  (9883,[2,3,61]),
  (11083,[2,3,1847]),
  (12379,[2,3,2063]),
  (13883,[2,11,631]),
  (15443,[2,7,1103]),
  (17299,[2,3,31]),
  (19427,[2,11,883]),
  (21803,[2,11,991]),
  (24443,[2,11,101]),
  (27299,[2,13649]),
  (30643,[2,3,5107]),
  (34403,[2,103,167]),
  (38603,[2,19301]),
  (43331,[2,5,7,619])]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private lemma gridRows_checked : stripCheck gridStep gridTest 46433 gridRows 787 = true := by decide +kernel

private def firstRows : List (ℕ × List ℕ) := [
  (53,[2,13]),
  (67,[2,3,11]),
  (83,[2,41]),
  (107,[2,53]),
  (139,[2,3,23]),
  (181,[2,3,5]),
  (227,[2,113]),
  (293,[2,73]),
  (389,[2,97]),
  (509,[2,127]),
  (677,[2,13]),
  (883,[2,3,7]),
  (1171,[2,3,5,13]),
  (1549,[2,3,43]),
  (2053,[2,3,19]),
  (2707,[2,3,11,41]),
  (3581,[2,5,179]),
  (4723,[2,3,787]),
  (6277,[2,3,523]),
  (8363,[2,37,113]),
  (11131,[2,3,5,7,53]),
  (14827,[2,3,7,353]),
  (19763,[2,41,241]),
  (26339,[2,13,1013]),
  (35117,[2,8779]),
  (46819,[2,3,17]),
  (62323,[2,3,13,17,47]),
  (83093,[2,20773]),
  (110771,[2,5,11,19,53]),
  (147629,[2,13,17,167]),
  (196837,[2,3,47,349]),
  (262349,[2,65587]),
  (349787,[2,174893]),
  (466373,[2,116593]),
  (621821,[2,5,31091]),
  (829093,[2,3,11,571]),
  (1105427,[2,7,23,3433]),
  (1473869,[2,11,19,41,43]),
  (1965109,[2,3,83,1973]),
  (2620139,[2,19,191]),
  (3493507,[2,3,582251]),
  (4657997,[2,7,166357]),
  (6210499,[2,3,7,67,2207]),
  (8280653,[2,593,3491]),
  (11040853,[2,3,43,21397]),
  (14721101,[2,5,147211]),
  (19628027,[2,11,19,46957]),
  (26170523,[2,7,307,6089]),
  (34893949,[2,3,113,25733]),
  (46525261,[2,3,5,17,45613]),
  (62033677,[2,3,761,6793]),
  (82711483,[2,3,7,53,73,509]),
  (110281931,[2,5,11,269,3727]),
  (147042563,[2,71,307,3373]),
  (196056701,[2,5,7,379,739]),
  (261408883,[2,3,7,173,35977]),
  (348544981,[2,3,5,7,276623]),
  (464726629,[2,3,43,83,3617]),
  (619635493,[2,3,7,881,2791]),
  (826180517,[2,7,23,113,11353])]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private lemma firstRows_checked : stripCheck prefixStep prefixTest 1000000000 firstRows 53 = true := by decide +kernel


private lemma grid_restrict {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (d : a ∣ b) : r a ∣ r b :=
  (mod_r ha _).mpr (((mod_r hb (r b)).mp dvd_rfl).of_dvd d)

private lemma grid_lcm {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (h : a.Coprime b) :
    r (a*b) = Nat.lcm (r a) (r b) := by
  have hab : 1 < a*b := by nlinarith
  exact Nat.dvd_antisymm (combine_ord ha hb h (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _))
    (Nat.lcm_dvd (grid_restrict ha hab (dvd_mul_right _ _)) (grid_restrict hb hab (dvd_mul_left _ _)))

private lemma grid_base : r 59 = 58 := by
  have ht := ord_iff (by decide : 1 < (59 : ℕ))
  have d : r 59 ∣ 2*29 := (ht _).mpr (by decide)
  refine Nat.dvd_antisymm d ((show Nat.Coprime 2 29 by decide).mul_dvd_of_dvd_of_dvd ?_ ?_)
  · by_contra h
    have e := (Nat.prime_two.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left d
    exact (by decide : 2^29 % 59 ≠ 1) ((ht 29).mp e)
  · by_contra h
    have p : Nat.Prime 29 := by decide
    have e := (p.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_right d
    exact (by decide : 2^2 % 59 ≠ 1) ((ht 2).mp e)

private lemma grid_odd : Odd (59 : ℕ) := Nat.odd_iff.mpr (by decide)

private lemma grid_pow (i : ℕ) : r (59^(i+1)) = 58*59^i := by
  have p : Nat.Prime 59 := by decide
  have : Fact (Nat.Prime 59) := ⟨p⟩
  have hn : 1 < 59^(i+1) := Nat.one_lt_pow (by omega) p.one_lt
  apply Nat.dvd_antisymm
  · have d := ord_dvd (n := 59^(i+1)) grid_odd.pow
    rw [Nat.totient_prime_pow_succ p, mul_comm] at d
    exact d
  have d := grid_restrict p.one_lt hn (dvd_pow_self _ (by omega))
  rw [grid_base] at d
  obtain ⟨t, ht⟩ := d
  have pos := ord_pos hn grid_odd.pow
  have e := (mod_r hn (r (59^(i+1)))).mp dvd_rfl
  rw [ht] at pos e ⊢
  have ht0 : t ≠ 0 := by omega
  have hlt : 1 < (2^58)^t := Nat.one_lt_pow ht0 (by decide)
  rw [pow_mul] at e
  have v := (Nat.pow_dvd_iff_le_padicValNat p.ne_one (Nat.sub_pos_of_lt hlt).ne').mp
    ((Nat.modEq_iff_dvd' hlt.le).mp e.symm)
  have lte := padicValNat.pow_sub_pow grid_odd (by decide : 1 < 2^58) (by decide) (by decide) ht0
  rw [one_pow] at lte
  have small : padicValNat 59 (2^58-1) < 2 := by
    rw [← not_le, ← Nat.pow_dvd_iff_le_padicValNat p.ne_one (by decide)]
    decide
  exact mul_dvd_mul_left 58 ((Nat.pow_dvd_iff_le_padicValNat p.ne_one ht0).mpr (by omega))

private lemma grid_plus (i : ℕ) : 59^(i+1) ∣ 2^(29*59^i)+1 := by
  have : Fact (Nat.Prime 59) := ⟨by decide⟩
  have d : 59 ∣ 2^29+1 := by decide
  have lte := padicValNat.pow_add_pow grid_odd d (by decide) (grid_odd.pow (n := i))
  rw [one_pow, padicValNat.prime_pow] at lte
  have := one_le_padicValNat_of_dvd (by decide) d
  rw [pow_mul, Nat.pow_dvd_iff_le_padicValNat (by decide) (by positivity)]
  omega

private lemma grid_prime_plus {q : ℕ} (hp : q.Prime) (big : 59 < q) (hq : r q = q-1)
    (half : q-1 = 2*(q/2)) : q ∣ 2^(q/2)+1 := by
  have : Fact q.Prime := ⟨hp⟩
  have hs : ((2 : ZMod q)^(q/2))^2 = 1 := by
    rw [← pow_mul, mul_comm, ← half, ← hq, r, pow_orderOf_eq_one]
  rcases sq_eq_one_iff.mp hs with e | e
  · have d : r q ∣ q/2 := orderOf_dvd_of_pow_eq_one e
    rw [hq] at d
    have := Nat.le_of_dvd (by omega : 0 < q/2) d
    omega
  · rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [e, neg_add_cancel]

private lemma grid_extend {m t v : ℕ} (ht : m ∣ 2^t+1) (hv : Odd v) : m ∣ 2^(t*v)+1 := by
  apply ht.trans
  simpa only [pow_mul, one_pow] using hv.nat_add_dvd_pow_add_pow (2^t) 1

private lemma grid_lift {q : ℕ} (hp : q.Prime) (a : q%8=3) (big : 59 < q)
    (cop : (q-1).Coprime (29*59)) (hq : r q = q-1) (i : ℕ) :
    let m := 59^(i+1)*q
    2*r m = 59^i*58*(q-1) ∧ 2*cyc m = r m := by
  have p : Nat.Prime 59 := by decide
  have hn : 1 < 59^(i+1) := Nat.one_lt_pow (by omega) p.one_lt
  have c := ((Nat.coprime_primes p hp).mpr big.ne).pow_left (i+1)
  have half : q-1 = 2*(q/2) := by omega
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hv : Odd (q/2) := Nat.odd_iff.mpr (by omega)
  have hu : Odd (29*59^i) := (show Odd (29 : ℕ) from Nat.odd_iff.mpr (by decide)).mul grid_odd.pow
  obtain ⟨c₁,c₂⟩ := Nat.coprime_mul_iff_right.mp cop
  have hc : Nat.Coprime (29*59^i) (q/2) := by
    apply Nat.Coprime.of_dvd_right (b₂ := q-1)
    · rw [half]; exact dvd_mul_left _ _
    · exact (Nat.coprime_mul_iff_right.mpr ⟨c₁,c₂.pow_right i⟩).symm
  dsimp only
  constructor
  · rw [grid_lcm hn hp.one_lt c, grid_pow, hq, half, show 58*59^i = 2*(29*59^i) by ring,
        Nat.lcm_mul_left, hc.lcm_eq_mul]
    ring
  · refine balanced (by nlinarith) (grid_odd.pow.mul hqodd) ((29*59^i)*(q/2))
      (c.mul_dvd_of_dvd_of_dvd (grid_extend (grid_plus i) hv) ?_)
    rw [mul_comm (29*59^i)]
    exact grid_extend (grid_prime_plus hp big hq half) hu
private lemma scale_band (hn : 46433 < n) :
    ∃ i : ℕ, 787*59^(i+1) < n ∧ n ≤ 46433*59^(i+1) := by
  have ex : ∃ i : ℕ, n ≤ 46433*59^(i+1) := by
    refine ⟨n,?_⟩
    have h : n < 59^n := Nat.lt_pow_self (by decide)
    rw [pow_succ]; omega
  let i := Nat.find ex
  have b : n ≤ 46433*59^(i+1) := Nat.find_spec ex
  refine ⟨i,?_,b⟩
  have m : ∀ j, j < i → ¬ n ≤ 46433*59^(j+1) := fun _ => Nat.find_min ex
  generalize i = k at m ⊢
  cases k with
  | zero => exact hn
  | succ i =>
    have f := m i (by omega)
    rw [pow_succ 59 (i+1)];omega

-- The same finite cover recurs at each scale, because lifting adds a factor 59.
private theorem competitor (hn : 46433 < n) :
    ∃ m : ℕ, Odd m ∧ 1 < m ∧ m < n ∧ 7*n ≤ 32*cyc m ∧ 7*n ≤ 16*r m := by
  obtain ⟨i,l,u⟩ := scale_band hn
  obtain ⟨q,pp,_,e,test,hlt,hub⟩ := stripSound gridRows_checked l u
  obtain ⟨a,b,c⟩ := of_decide_eq_true test
  have odd := Nat.odd_iff.mpr (show q%2=1 by omega)
  have m := grid_lift pp a b c e i
  dsimp only at m
  rw [mul_comm] at hlt
  refine ⟨59^(i+1)*q,(show Odd 59 by decide).pow.mul odd,
    one_lt_mul_of_lt_of_le (Nat.one_lt_pow (by omega) (by decide)) (by omega),hlt,?_⟩
  have le : 7*59*gridStep q ≤ 8*58*(q-1) := Nat.mul_div_le _ _
  have z : 7*n ≤ 8*(59^i*58*(q-1)) := by
    refine (Nat.mul_le_mul_left 7 hub).trans ?_
    rw [pow_succ]
    linarith only [Nat.mul_le_mul_right (59^i) le]
  omega

private noncomputable def score (n : ℕ) := max (2*cyc n) (r n)

private def Beats (n : ℕ) :=
  ∃ m : ℕ, 1 < m ∧ Odd m ∧ m < n ∧ score n ≤ 2*cyc m ∧ score n ≤ r m

private lemma full_data (hn : 1 < n) (ho : Odd n) (e : r n = n.totient) :
    IsPrimePow n ∧ 2*cyc n = r n :=
  odd_index hn ho (show Odd 1 by decide) (by rw [mul_one,e])

private lemma art_beats {q : ℕ} (p : q.Prime) (b : 2 < q) (e : r q = q-1)
    (lt : q < n) (f : score n < q) : Beats n := by
  have o := p.odd_of_ne_two (by omega)
  have s := (full_data p.one_lt o (by rw [Nat.totient_prime p,e])).2
  exact ⟨q,p.one_lt,o,lt,by omega,by omega⟩

private lemma proper (hn : 1 < n) (ho : Odd n) (e : r n ≠ n.totient) :
    2*r n ≤ n.totient ∧ 4*score n < 3*n := by
  have lt := Nat.totient_lt n hn
  have t : 2*r n ≤ n.totient := by
    obtain ⟨j,h⟩ := ord_dvd ho
    have pos := Nat.totient_pos.mpr (by omega : 0 < n)
    have u : 2 ≤ j := by
      by_contra! a
      interval_cases j <;> simp_all
    rw [mul_comm,h];exact Nat.mul_le_mul_left _ u
  have s := cap_two hn ho (by omega)
  unfold score;omega

private lemma scores_lt (hn : 1 < n) (ho : Odd n) : score n < n := by
  by_cases e : r n = n.totient
  · rw [score,(full_data hn ho e).2,max_self,e];exact Nat.totient_lt n hn
  have := (proper hn ho e).2;omega

private lemma small_return {a t : ℕ} (b : 1 < a) (tp : 0 < t) (h : 2^t%a = 1)
    (min : ∀ s : ℕ, s < t → s ≠ 0 → 2^s%a ≠ 1) : r a = t := by
  have d : r a ∣ t := (ord_iff b _).mpr h
  have p := Nat.pos_of_dvd_of_pos d tp
  exact (Nat.le_of_dvd tp d).eq_of_not_lt fun z => min _ z p.ne' (ret b)

private lemma initial (b : 5 ≤ n) (ho : Odd n) (u : n ≤ 53) (e : r n ≠ n.totient) :
    Beats n := by
  have h : 1 < n := by omega
  have odd := Nat.odd_iff.mp ho
  have cap := (proper h ho e).2
  have cases' : n = 7 ∨ n = 51 ∨ (∃ q : ℕ, 2 < q ∧ q.Prime ∧ q < n ∧ 3*n ≤ 4*q ∧
      (2^(q-1))%q = 1 ∧ ∀ t : ℕ, t < q-1 → t ≠ 0 → 2^t%q ≠ 1) ∨ r n = n.totient := by
    have check : ∀ a : ℕ, a < 54 → 5 ≤ a → a%2 = 1 → a ≠ 7 → a ≠ 51 →
        ((∃ q : ℕ, q < a ∧ 2 < q ∧ q.Prime ∧ 3*a ≤ 4*q ∧ (2^(q-1))%q = 1 ∧
          ∀ t : ℕ, t < q-1 → t ≠ 0 → 2^t%q ≠ 1) ∨
        (2^a.totient%a = 1 ∧ ∀ t : ℕ, t < a.totient → t ≠ 0 → 2^t%a ≠ 1)) := by
      set_option synthInstance.maxSize 4096 in decide +kernel
    by_cases x : n=7
    · exact .inl x
    by_cases y : n=51
    · exact .inr (.inl y)
    rcases check n (by omega) b odd x y with ⟨q,l,v,p,f,eq,t⟩|⟨eq,t⟩
    · exact .inr (.inr (.inl ⟨q,v,p,l,f,eq,t⟩))
    · exact .inr (.inr (.inr (small_return h (Nat.totient_pos.mpr (by omega)) eq t)))
  rcases cases' with h7|h51|⟨q,v,p,l,f,eq,t⟩|z
  · subst n
    have val : r 7 = 3 := small_return (by decide) (by decide) (by decide) (by decide)
    refine art_beats (q:=5) (by decide) (by decide)
      (small_return (by decide) (by decide) (by decide) (by decide)) (by decide) ?_
    have := top_sum h ho
    unfold score;rw [val] at *;omega
  · subst n
    have val : r 51 = 8 := small_return (by decide) (by decide) (by decide) (by decide)
    refine art_beats (q:=37) (by decide) (by decide)
      (small_return (by decide) (by decide) (by decide) (by decide)) (by decide) ?_
    have := top_sum h ho
    unfold score;rw [val] at *;omega
  · exact art_beats p v (small_return p.one_lt (by omega) eq t) l (by omega)
  · exact (e z).elim

private lemma prefix_beats (b : 5 ≤ n) (ho : Odd n) (u : n ≤ 10^9) (e : r n ≠ n.totient) :
    Beats n := by
  by_cases s : n ≤ 53
  · exact initial b ho s e
  obtain ⟨q,p,big,eq,_,l,h⟩ := stripSound firstRows_checked (a:=1) (x:=n) (by omega) (by omega)
  have cap := (proper (by omega) ho e).2
  unfold prefixStep at h
  exact art_beats p big eq (by omega) (by omega)


-- Fourier estimates adapted from https://github.com/lefttosolve2/open-math-agents/pull/295738.
namespace grid_rec

open scoped ComplexConjugate
open ZMod (stdAddChar)
section
variable [NeZero n]

private noncomputable def freq (a : ZMod n) := ∑ h ∈ H n, stdAddChar (a*h)

private lemma ortho (b : ZMod n) :
    ∑ a : ZMod n, stdAddChar (a*b) = if b = 0 then (n:ℂ) else 0 := by
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar _),ZMod.card]
  split <;> simp

private lemma parseval (n : ℕ) [NeZero n] :
    ∑ a : ZMod n, ‖freq a‖^2 = (r n:ℝ)*n := by
  have eq (a : ZMod n) : ((‖freq a‖^2 : ℝ) : ℂ) =
      ∑ u ∈ H n, ∑ v ∈ H n, stdAddChar (a*(u-v)) := by
    rw [Complex.sq_norm,← Complex.mul_conj]
    simp only [freq,map_sum,Finset.sum_mul,Finset.mul_sum,← AddChar.map_neg_eq_conj,
      ← AddChar.map_add_eq_mul,sub_eq_add_neg,mul_add,mul_neg]
    rw [sum_comm]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [eq]
  rw [sum_comm]
  calc
    _ = ∑ _u ∈ H n, (n:ℂ) := by
      refine sum_congr rfl fun u hu => ?_
      rw [sum_comm]
      simp only [ortho,sub_eq_zero,sum_ite_eq_of_mem _ _ _ hu]
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_H];push_cast; rfl

private lemma same_freq (ho : Odd n) (k : ZMod n) {x : ZMod n} (hx : x ∈ H n) :
    freq (k*x) = freq k := by
  have inj : Function.Injective (x * ·) := (unit_of_mem ho hx).mul_right_injective
  have eq : (H n).image (x * ·) = H n := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr (fun _ hu => closed hx hu)
    · rw [card_image_of_injective _ inj]
  unfold freq
  conv_rhs => rw [← eq,sum_image inj.injOn]
  simp only [mul_assoc]

private lemma bound_mult (k b : ZMod n) :
    ((H n).filter fun x => k*x = b).card ≤ n.gcd k.val := by
  let T := (H n).filter fun x => k*x = b
  let d := n.gcd k.val
  let m := n/d
  have np : 0 < n := NeZero.pos n
  have dm : m*d=n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have mp : 0 < m := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) np
  apply le_trans (b := (range d).card) _ (card_range _).le
  apply card_le_card_of_injOn (fun x : ZMod n => x.val / m)
  · intro x _;rw [mem_coe,mem_range,Nat.div_lt_iff_lt_mul mp,mul_comm,dm];exact x.val_lt
  · intro x hx y hy h
    have e : k*x = k*y := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have modEq : k.val*x.val ≡ k.val*y.val [MOD n] := by
      rw [Nat.ModEq,← ZMod.val_mul,← ZMod.val_mul,e]
    have he : x.val % m = y.val % m := Nat.ModEq.cancel_left_div_gcd np modEq
    apply ZMod.val_injective _
    change x.val/m = y.val/m at h
    rw [← Nat.mod_add_div x.val m,he,h,Nat.mod_add_div]

end

section
variable [NeZero n]

private lemma freq_sq (hn : 1 < n) (ho : Odd n) (k : ZMod n) :
    ‖freq k‖^2 ≤ (n.gcd k.val:ℝ) * n := by
  have rp : 0 < (r n : ℝ) := by exact_mod_cast ord_pos hn ho
  apply le_of_mul_le_mul_left _ rp
  calc
    _ = ∑ x ∈ H n, ‖freq (k*x)‖^2 := by
      rw [sum_congr rfl (g := fun _ => ‖freq k‖^2) (fun x hx => by rw [same_freq ho k hx]),
        sum_const,nsmul_eq_mul,card_H]
    _ ≤ ∑ b : ZMod n, (n.gcd k.val:ℝ) * ‖freq b‖^2 := by
      rw [← sum_fiberwise (H n) (k * ·)]
      apply sum_le_sum
      intro b _
      rw [sum_congr rfl (g := fun _ => ‖freq b‖^2)
        (fun x hx => by rw [show k * x = b from (mem_filter.mp hx).2]),sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast bound_mult k b) (sq_nonneg _)
    _ = _ := by rw [← mul_sum,parseval];ring

private lemma freq_le (hn : 1 < n) (ho : Odd n) (k : ZMod n) :
    ‖freq k‖ ≤ Real.sqrt (n.gcd k.val) * Real.sqrt n := by
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.le_sqrt_of_sq_le (freq_sq hn ho k)

end

section
variable [NeZero n]

private noncomputable def saw (a : ZMod n) : ℂ :=
  ∑ b : ZMod n, (b.val:ℂ) * stdAddChar (a*b)

private lemma cross (hn : 1 < n) (ho : Odd n) :
    ∑ a : ZMod n, saw a * freq (-a) = (cyc n:ℂ)*n^2 := by
  have term (a : ZMod n) : saw a * freq (-a) =
      ∑ h ∈ H n, ∑ b : ZMod n, (b.val:ℂ) * stdAddChar (a*(b-h)) := by
    unfold saw freq
    rw [mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [sum_mul]
    simp only [mul_assoc,← AddChar.map_add_eq_mul,neg_mul,sub_eq_add_neg,mul_add,mul_neg]
  simp_rw [term]
  rw [sum_comm]
  calc
    _ = ∑ h ∈ H n, (h.val:ℂ) * n := by
      refine sum_congr rfl fun h _ => ?_
      rw [sum_comm]
      simp only [← mul_sum,ortho,sub_eq_zero,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
    _ = _ := by rw [← sum_mul,← Nat.cast_sum,val_sum hn ho,Nat.cast_mul];ring

private lemma zero_saw (n : ℕ) [NeZero n] :
    2*saw (0:ZMod n) = (n:ℂ)*(n-1) := by
  have neg (x : ZMod n) : (x.val:ℂ) + (-x).val = if x = 0 then 0 else (n:ℂ) := by
    rw [ZMod.neg_val]
    split
    · subst x;simp
    · rw [Nat.cast_sub x.val_lt.le]; ring
  have s : saw (0:ZMod n) = ∑ x : ZMod n, (x.val:ℂ) := by simp [saw]
  have t : saw (0:ZMod n) = ∑ x : ZMod n, ((-x).val:ℂ) := by
    rw [s]
    exact (Equiv.sum_comp (Equiv.neg (ZMod n)) (fun x => (x.val:ℂ))).symm
  rw [two_mul]
  conv_lhs => lhs; rw [s]
  rw [t,← sum_add_distrib]
  simp only [neg]
  simp_rw [show ∀ x : ZMod n, (if x = 0 then (0:ℂ) else n) = n - (if x = 0 then (n:ℂ) else 0)
    from fun x => by split <;> simp]
  simp only [sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_ite_eq',mem_univ,ite_true]
  ring

private lemma saw_neg (a : ZMod n) : saw (-a) = conj (saw a) := by
  simp only [saw,neg_mul,AddChar.map_neg_eq_conj,map_sum,map_mul,map_natCast]

private lemma freq_neg (a : ZMod n) : freq (-a) = conj (freq a) := by
  simp [freq,neg_mul,AddChar.map_neg_eq_conj]

private lemma derivative (hn : 1 < n) (a : ZMod n) (ha : a ≠ 0) :
    (stdAddChar a - 1)*saw a = (n:ℂ) := by
  have : Fact (1<n) := ⟨hn⟩
  have shift (b : ZMod n) : ((b-1).val:ℂ) = b.val - 1 + if b = 0 then (n:ℂ) else 0 := by
    by_cases hb : b = 0
    · subst b
      rw [zero_sub,ZMod.neg_val,if_neg one_ne_zero,ZMod.val_one,ZMod.val_zero,if_pos rfl,
        Nat.cast_sub (by omega : 1 ≤ n)];push_cast; ring
    · have hb' : 1 ≤ b.val := Nat.one_le_iff_ne_zero.mpr (mt (ZMod.val_eq_zero b).mp hb)
      rw [if_neg hb,ZMod.val_sub (by rwa [ZMod.val_one]),ZMod.val_one,Nat.cast_sub hb',Nat.cast_one,add_zero]
  have e : stdAddChar a * saw a = ∑ b : ZMod n, ((b-1).val:ℂ)*stdAddChar (a*b) := by
    unfold saw
    rw [mul_sum]
    apply Fintype.sum_equiv (Equiv.addRight (1:ZMod n))
    intro b
    have shift_b : Equiv.addRight (1:ZMod n) b = b + 1 := rfl
    rw [shift_b,add_sub_cancel_right,mul_add,mul_one,AddChar.map_add_eq_mul]
    ring
  have z : ∑ b : ZMod n, stdAddChar (a*b) = 0 := by
    simp_rw [mul_comm a];rw [ortho, if_neg ha]
  rw [sub_mul,one_mul,e]
  simp only [shift,add_mul,sub_mul,one_mul,ite_mul,zero_mul,sum_add_distrib,sum_sub_distrib,z,
    sum_ite_eq',mem_univ,ite_true,mul_zero,AddChar.map_zero_eq_one,mul_one]
  unfold saw
  ring

end

private lemma chord (x : ℝ) (h : 0 ≤ x) (hx : x ≤ Real.pi / 2) :
    4 / Real.pi * x ≤ ‖Complex.exp (2 * (x:ℂ) * Complex.I) - 1‖ := by
  have decomp : (Complex.exp (2 * (x:ℂ) * Complex.I)-1) * Complex.exp ((↑(-x):ℂ) * Complex.I) =
      2 * (Real.sin x:ℂ) * Complex.I := by
    rw [sub_mul,← Complex.exp_add,one_mul,Complex.ofReal_neg,
      show 2 * (x:ℂ) * Complex.I + -(x:ℂ) * Complex.I = x * Complex.I by ring,
      Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,Complex.ofReal_sin]
    ring
  have hx' := Real.mul_le_sin h hx
  have e := congrArg norm decomp
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,norm_mul,Complex.norm_I,mul_one,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,show ‖(2:ℂ)‖ = 2 by norm_num] at e
  rw [e,show (4:ℝ)/Real.pi*x = 2*(2/Real.pi*x) by ring]
  exact mul_le_mul_of_nonneg_left (hx'.trans (le_abs_self _)) (by norm_num)

section
variable [NeZero n]

private lemma coef (hn : 1 < n) (a : ZMod n) (ha : a ≠ 0) (low : 2*a.val ≤ n) :
    ‖saw a‖ * (4*a.val) ≤ (n:ℝ)^2 := by
  have cn : (0:ℝ) < n := by positivity
  have b : 4 * (a.val:ℝ) / n ≤ ‖stdAddChar a - 1‖ := by
    have l : 2*(a.val:ℝ) ≤ n := by exact_mod_cast low
    have hd : Real.pi * a.val / n ≤ Real.pi / 2 := by
      rw [div_le_iff₀ cn]
      nlinarith [mul_le_mul_of_nonneg_left l Real.pi_pos.le]
    have h := chord _ (by positivity) hd
    rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply]
    rw [show (4:ℝ)/Real.pi*(Real.pi*a.val/n) = 4*a.val/n by field_simp] at h
    push_cast at h
    convert h using 4
    ring
  have eq := congrArg norm (derivative hn a ha)
  rw [norm_mul,Complex.norm_natCast] at eq
  have h := (mul_le_mul_of_nonneg_right b (norm_nonneg (saw a))).trans_eq eq
  rw [div_mul_eq_mul_div,div_le_iff₀ cn] at h
  rw [mul_comm,sq];exact h

end

section
variable [NeZero n]

private noncomputable def weight (a : ZMod n) : ℝ := Real.sqrt (n.gcd a.val) / a.val

omit [NeZero n] in
private lemma pos_val {a : ZMod n} (ha : a ≠ 0) : 0 < a.val :=
  Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero a).mp ha)

private lemma weight_sum (hn : 1 < n) :
    ∑ a ∈ (univ : Finset (ZMod n)).erase 0, weight a ≤
      (∑ d ∈ n.divisors, (Real.sqrt d)⁻¹) * (1 + Real.log n) := by
  let T := (univ : Finset (ZMod n)).erase 0
  let D (a : ZMod n) := n.gcd a.val
  have hm : ∀ a ∈ T, D a ∈ n.divisors := fun a _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,by omega⟩
  rw [← sum_fiberwise_of_maps_to hm, sum_mul]
  refine sum_le_sum fun d hd => ?_
  let A := T.filter fun x => D x = d
  have dp : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (by omega)
  have dv {a : ZMod n} (ha : a ∈ A) : d ∣ a.val := by
    rw [← (mem_filter.mp ha).2]; exact Nat.gcd_dvd_right _ _
  let f (a : ZMod n) := a.val / d
  have inj : Set.InjOn f A := by
    intro a ha b hb h
    apply ZMod.val_injective _
    exact (Nat.div_mul_cancel (dv ha)).symm.trans ((congrArg (· * d) h).trans (Nat.div_mul_cancel (dv hb)))
  have sub : A.image f ⊆ Icc 1 n := by
    intro k hk
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hk
    have ap := pos_val (mem_erase.mp (mem_filter.mp ha).1).1
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ap (dv ha)) dp, (Nat.div_le_self _ _).trans a.val_lt.le⟩
  calc
    _ = (Real.sqrt d)⁻¹ * ∑ k ∈ A.image f, (k:ℝ)⁻¹ := by
      rw [sum_image inj, mul_sum]
      refine sum_congr rfl fun a ha => ?_
      have de : n.gcd a.val = d := (mem_filter.mp ha).2
      have prod : (a.val:ℝ) = (f a:ℝ)*d := by exact_mod_cast (Nat.div_mul_cancel (dv ha)).symm
      rw [weight,de,prod,div_mul_eq_div_div,div_right_comm,Real.sqrt_div_self,div_eq_mul_inv]
    _ ≤ (Real.sqrt d)⁻¹ * ∑ k ∈ Icc 1 n, (k:ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
        (by positivity)
    _ ≤ _ := by
      have h := harmonic_le_one_add_log n
      rw [harmonic_eq_sum_Icc] at h
      push_cast at h
      exact mul_le_mul_of_nonneg_left h (by positivity)

end

section
variable [NeZero n]

private lemma low_term (hn : 1 < n) (ho : Odd n) {a : ZMod n} (ha : a ≠ 0) (low : 2*a.val ≤ n) :
    4 * ‖saw a * freq (-a)‖ ≤ (n:ℝ)^2 * Real.sqrt n * weight a := by
  have ap : (0:ℝ) < a.val := by exact_mod_cast pos_val ha
  rw [norm_mul,freq_neg,Complex.norm_conj,weight,← mul_div_assoc,le_div_iff₀ ap]
  calc
    _ = ‖saw a‖ * (4*a.val) * ‖freq a‖ := by ring
    _ ≤ (n:ℝ)^2 * (Real.sqrt (n.gcd a.val) * Real.sqrt n) :=
      mul_le_mul (coef hn a ha low) (freq_le hn ho a) (norm_nonneg _) (sq_nonneg _)
    _ = _ := by ring

private lemma both_terms (hn : 1 < n) (ho : Odd n) {a : ZMod n} (ha : a ≠ 0) :
    4 * ‖saw a * freq (-a)‖ ≤ (n:ℝ)^2 * Real.sqrt n * (weight a + weight (-a)) := by
  have wp (x : ZMod n) : 0 ≤ weight x := by unfold weight; positivity
  have mp : 0 ≤ (n:ℝ)^2 * Real.sqrt n := by positivity
  by_cases h : 2*a.val ≤ n
  · exact (low_term hn ho ha h).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (wp _)) mp)
  · have l : 2*(-a).val ≤ n := by rw [ZMod.neg_val,if_neg ha];omega
    have b := low_term hn ho (neg_ne_zero.mpr ha) l
    rw [neg_neg,saw_neg,norm_mul,Complex.norm_conj] at b
    rw [norm_mul,freq_neg,Complex.norm_conj]
    exact b.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (wp _)) mp)

private lemma off_zero (hn : 1 < n) (ho : Odd n) :
    4 * ‖∑ a ∈ (univ : Finset (ZMod n)).erase 0, saw a * freq (-a)‖ ≤
      (n:ℝ)^2 * Real.sqrt n * (2 * (∑ d ∈ n.divisors, (Real.sqrt d)⁻¹) * (1 + Real.log n)) := by
  let T := (univ : Finset (ZMod n)).erase 0
  have t : ∑ a ∈ T, weight (-a) = ∑ a ∈ T, weight a := by
    refine sum_bij' (fun x _ => -x) (fun x _ => -x) ?_ ?_ (fun _ _ => neg_neg _)
      (fun _ _ => neg_neg _) (fun _ _ => rfl)
    all_goals intro x hx; simpa [T] using hx
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun a ha => both_terms hn ho (mem_erase.mp ha).1).trans ?_
  rw [← mul_sum,sum_add_distrib,t,← two_mul,mul_assoc 2]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (weight_sum hn) (by norm_num)) (by positivity)

end

private noncomputable def cost (n : ℕ) : ℝ :=
  Real.sqrt n * (∑ d ∈ n.divisors, (Real.sqrt d)⁻¹) * (1 + Real.log n)

private lemma weighted_bound (hn : 1 < n) (ho : Odd n) :
    |(2*(cyc n:ℝ) - r n) * n + r n| ≤ n * cost n := by
  have : NeZero n := ⟨by omega⟩
  let U := (univ : Finset (ZMod n)).erase 0
  let err : ℝ := (2*(cyc n:ℝ) - r n) * n + r n
  have e : 2 * (∑ a ∈ U, saw a * freq (-a)) = (n:ℂ) * (err:ℂ) := by
    have z : freq (0:ZMod n) = (r n:ℂ) := by simp [freq,card_H]
    rw [show U = univ.erase 0 from rfl,sum_erase_eq_sub (mem_univ _),cross hn ho,
      neg_zero,z,mul_sub,← mul_assoc 2 (saw _),zero_saw]
    unfold err;push_cast;ring
  have ne := congrArg norm e
  rw [norm_mul,Complex.norm_two,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs] at ne
  have c : 0 < (n:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ (show 0 < 2*(n:ℝ) by positivity)
  change 2*(n:ℝ) * |err| ≤ _
  rw [mul_assoc,← ne]
  calc
    _ = 4 * ‖∑ a ∈ U, saw a * freq (-a)‖ := by ring
    _ ≤ _ := (off_zero hn ho).trans_eq (by unfold cost;ring)

private lemma cycle_discrepancy (hn : 1 < n) (ho : Odd n) :
    |2*(cyc n:ℝ) - r n| ≤ 1 + Real.sqrt n * (∑ d ∈ n.divisors, (Real.sqrt d)⁻¹) *
      (1 + Real.log n) := by
  have rn : (r n:ℝ) ≤ n := by
    exact_mod_cast (Nat.le_of_dvd (Nat.totient_pos.mpr (by omega : 0 < n)) (ord_dvd ho)).trans (Nat.totient_le _)
  have np : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  apply le_of_mul_le_mul_right _ np
  rw [← abs_of_pos np] -- replace the magnitude of the positive scaling factor below
  nth_rw 1 [← abs_mul]
  rw [abs_of_pos np,abs_le]
  have h := abs_le.mp (weighted_bound hn ho)
  change -((1+cost n)*n) ≤ _ ∧ _ ≤ (1+cost n)*n
  constructor <;> linarith [h.1,h.2,show (0:ℝ) ≤ r n by positivity]

private lemma root_mul {a b : ℕ} (hc : a.Coprime b) :
    (∑ d ∈ (a*b).divisors, (Real.sqrt d)⁻¹) =
      (∑ d ∈ a.divisors, (Real.sqrt d)⁻¹) * (∑ d ∈ b.divisors, (Real.sqrt d)⁻¹) := by
  rw [hc.divisors_mul, sum_map]
  change (∑ x ∈ (a.divisors ×ˢ b.divisors).attach, (Real.sqrt ↑(x.val.1*x.val.2))⁻¹) = _
  rw [sum_attach _ (fun x : ℕ × ℕ => (Real.sqrt ↑(x.1*x.2))⁻¹), sum_product, sum_mul_sum]
  simp only [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv]

private lemma root_pow {p : ℕ} (hp : p.Prime) (ho : Odd p) (k : ℕ) :
    (∑ d ∈ (p^k).divisors, (Real.sqrt d)⁻¹) ≤ 3 := by
  have p3 : (3 : ℝ) ≤ p := by
    have := hp.two_le
    rw [Nat.odd_iff] at ho
    exact_mod_cast (by omega : 3 ≤ p)
  have ratio : (Real.sqrt p)⁻¹ ≤ (2:ℝ)/3 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    exact Real.le_sqrt_of_sq_le (by linarith)
  rw [Nat.sum_divisors_prime_pow hp]
  generalize k + 1 = m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ']
    simp only [pow_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv,
      ← sum_mul, pow_zero, Nat.cast_one, Real.sqrt_one, inv_one]
    linarith only [mul_le_mul ih ratio (by positivity) (by norm_num)]

private lemma root_bound (ho : Odd n) :
    (∑ d ∈ n.divisors, (Real.sqrt d)⁻¹) ≤ (3:ℝ)^n.primeFactors.card := by
  induction n using Nat.recOnPrimePow with
  | zero => rw [Nat.odd_iff] at ho; omega
  | one => simp
  | prime_pow_mul a p k hp hpa hk ih =>
    have ap : a ≠ 0 := by rintro rfl; exact hpa (dvd_zero _)
    have c := (hp.coprime_iff_not_dvd.mpr hpa).pow_left k
    obtain ⟨o₁,o₂⟩ := Nat.odd_mul.mp ho
    rw [root_mul c, Nat.primeFactors_mul (pow_ne_zero k hp.ne_zero) ap,
      card_union_of_disjoint c.disjoint_primeFactors, Nat.primeFactors_prime_pow hk.ne' hp,
      card_singleton, pow_add, pow_one]
    exact mul_le_mul (root_pow hp (o₁.of_dvd_nat (dvd_pow_self p hk.ne')) k) (ih o₂)
      (by positivity) (by norm_num)

end grid_rec

private lemma rec_error (hn : 1 < n) (ho : Odd n) (small : n.primeFactors.card ≤ 2) :
    |2*(cyc n:ℝ) - r n| ≤ 1 + 9 * Real.sqrt n * (1 + Real.log n) := by
  have bound : (∑ d ∈ n.divisors, (Real.sqrt d)⁻¹) ≤ 9 := by
    exact (grid_rec.root_bound ho).trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) small).trans
      (by norm_num))
  have log := Real.log_nonneg (x := n) (Nat.one_le_cast.mpr hn.le)
  refine (grid_rec.cycle_discrepancy hn ho).trans ?_
  rw [mul_comm (9:ℝ)]
  gcongr

-- Neither record list can have an entry of index three or more.
private theorem at_most_two (b : 5 ≤ n) (ho : Odd n) (h : ¬Beats n) (e : r n ≠ n.totient) :
    10^9 < n ∧ 2*r n = n.totient ∧ n.primeFactors.card ≤ 2 := by
  have hn : 1 < n := by omega
  have high : 10^9 < n := lt_of_not_ge fun u => h (prefix_beats b ho u e)
  have lt := Nat.totient_lt n hn
  have pos := ord_pos hn ho
  have low := (proper hn ho e).1
  have eq : 2*r n = n.totient := by
    by_contra bad
    obtain ⟨m,mo,mh,ml,mc,mr⟩ := competitor (show 46433 < n by omega)
    obtain ⟨j,t⟩ := ord_dvd ho
    have ge : 3 ≤ j := by
      by_contra! sj
      interval_cases j <;> norm_num at t <;> omega
    have r3 : 3*r n ≤ n.totient := by rw [t,mul_comm 3]; exact Nat.mul_le_mul_left _ ge
    have c : 32*cyc n < 7*n := by
      rcases ge.eq_or_lt with je|jg
      · subst j;have := (odd_index hn ho (show Odd 3 by decide) t).2;omega
      · have r4 : 4*r n ≤ n.totient := by rw [t,mul_comm 4];exact Nat.mul_le_mul_left _ jg
        exact cap_four hn ho (by omega)
    apply h; refine ⟨m,mh,mo,ml,?_⟩;unfold score;omega
  refine ⟨high,eq,?_⟩
  have f := Nat.le_of_dvd (Nat.mul_pos (by decide) (Nat.totient_pos.mpr (by omega : 0 < n)))
    (index_dvd hn ho)
  by_contra! large
  have v := Nat.mul_le_mul_right (r n) (Nat.pow_le_pow_right (by decide : 0 < 2) large)
  norm_num at v;omega

private lemma index_interval (b : 5 ≤ n) (ho : Odd n) (h : ¬Beats n) (e : r n ≠ n.totient) :
    10^9 < n ∧ 2*r n = n.totient ∧
    (score n:ℝ) ≤ (n.totient:ℝ)/2 + 1 + 9 * Real.sqrt n * (1 + Real.log n) := by
  obtain ⟨big,eq,small⟩ := at_most_two b ho h e
  refine ⟨big,eq,?_⟩
  have ub := (abs_le.mp (rec_error (by omega) ho small)).2
  have l := Real.log_nonneg (x:=n) (Nat.one_le_cast.mpr (by omega))
  rw [score,Nat.cast_max,← eq]
  push_cast
  exact max_le (by linarith) (by linarith [show 0 ≤ 9*Real.sqrt n*(1+Real.log n) by positivity])

-- Ignore modulus 1 for a moment. Reinstate it when passing to the OEIS offsets.
private def RecordAt (f : ℕ → ℕ) (a : ℕ) := ∀ m, 1 < m → Odd m → m < a → f m < f a
private noncomputable def twice (a : ℕ) := 2*cyc a

private lemma not_beaten (h : RecordAt twice n ∨ RecordAt r n) : ¬ Beats n := by
  rintro ⟨m,b,o,l,c,t⟩
  unfold score at c t
  rcases h with h|h
  · have := h _ b o l;unfold twice at this;omega
  · have := h _ b o l;omega

private lemma both_of_max (b : 1 < n) (o : Odd n) (e : r n = n.totient)
    (lt : ∀ m, 1 < m → Odd m → m < n → score m < n.totient) :
    RecordAt twice n ∧ RecordAt r n := by
  have z := (full_data b o e).2
  constructor <;> intro m mb mo ml <;> have v := lt m mb mo ml <;>
    simp only [score,twice] at * <;> omega

private lemma prime_record (b : 2 < n) (p : n.Prime) (u : r n = n-1) :
    RecordAt twice n ∧ RecordAt r n := by
  apply both_of_max p.one_lt (p.odd_of_ne_two (by omega)) (by rwa [Nat.totient_prime p])
  intro m mb mo ml
  rw [Nat.totient_prime p]
  have := scores_lt mb mo
  omega

private lemma three : r 3 = 2 ∧ twice 3 = 2 := by
  have e : r 3 = 2 := small_return (by decide) (by decide) (by decide) (by decide)
  exact ⟨e,((full_data (n:=3) (by decide) (by decide) (by rw [Nat.totient_prime (by decide),e])).2.trans e)⟩

private lemma one_cycle : cyc 1 = 1 := by
  let S := {k : ℕ | 0 < k ∧ (step 1)^[k] 1 = 1}
  have m : 1 ∈ S := by
    change 0 < 1 ∧ (step 1)^[1] 1 = 1
    rw [Function.iterate_one];exact ⟨by decide,(oddPart_double 1).trans oddPart_one⟩
  have t := Nat.sInf_le m
  have u : 0 < sInf S := (show sInf S ∈ S from Nat.sInf_mem ⟨1,m⟩).1
  change sInf S = 1;omega

private lemma start_rec : IsRecP 1 := ⟨by decide,by intros;omega⟩

private lemma skip_rec : ¬IsRecP 2 := by
  intro h
  have lt : cyc 1 < cyc 3 := h.2 1 (by decide) (by decide)
  have := three.2
  unfold twice at this
  rw [one_cycle] at lt;omega

private lemma rec_cycle {k : ℕ} (b : 3 ≤ k) : IsRecP k ↔ RecordAt twice (2*k-1) := by
  constructor
  · intro h m mb mo ml
    have om := Nat.odd_iff.mp mo
    have a : 2*(m/2+1)-1=m := by omega
    have t : cyc (2*(m/2+1)-1) < cyc (2*k-1) := h.2 _ (by omega) (by omega)
    rw [a] at t
    unfold twice;omega
  intro h
  refine ⟨by omega,?_⟩
  intro j jl ju
  change cyc (2*j-1) < cyc (2*k-1)
  by_cases e : j=1
  · subst j
    have t := h 3 (by decide) (by decide) (by omega)
    rw [three.2] at t
    change cyc 1 < _
    rw [one_cycle];unfold twice at t;omega
  have t := h (2*j-1) (by omega) (Nat.odd_iff.mpr (by omega)) (by omega)
  unfold twice at t;omega

private lemma rec_order {j : ℕ} (b : 2 ≤ j) : IsRecOrd j ↔ RecordAt r (2*j+1) := by
  constructor
  · intro h m mb mo ml
    have om := Nat.odd_iff.mp mo
    have t : r (2*(m/2)+1) < r (2*j+1) := h _ (by omega)
    rwa [show 2*(m/2)+1=m by omega] at t
  intro h i hi
  change r (2*i+1) < r (2*j+1)
  by_cases z : i = 0
  · subst i
    have := h 3 (by decide) (by decide) (by omega)
    have t : r 1 = 1 := by simp [r,Subsingleton.elim (2 : ZMod 1) 1]
    change r 1 < _;rw [three.1] at this;omega
  exact h _ (by omega) (Nat.odd_iff.mpr (by omega)) (by omega)

private lemma missed {p : ℕ} (hp : p ∈ n.primeFactors) :
    n.totient * p + n ≤ n*p := by
  have pos : 0 < ∏ q ∈ n.primeFactors.erase p, q := by
    apply prod_pos;intro q hq;exact (Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2).pos
  apply Nat.le_of_mul_le_mul_right _ pos
  have eq := Nat.totient_mul_prod_primeFactors n
  rw [← mul_prod_erase _ _ hp,← mul_prod_erase _ (fun q => q-1) hp] at eq
  have sub : (∏ q ∈ n.primeFactors.erase p, (q-1)) ≤ (∏ q ∈ n.primeFactors.erase p, q) :=
    prod_le_prod' (fun _ _ => Nat.sub_le _ _)
  rw [add_mul,mul_assoc n.totient,eq]
  have h := (Nat.prime_of_mem_primeFactors hp).pos
  have e : p - 1 + 1 = p := by omega
  calc
    _ ≤ n * ((p-1) * (∏ q ∈ n.primeFactors.erase p,q)) + n * (∏ q ∈ n.primeFactors.erase p,q) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sub)) _
    _ = _ := by rw [← mul_add,← add_one_mul (p-1) _,e,mul_assoc]

private lemma below_square {m p : ℕ} (hm : 1 < m) (hp : p.Prime) (np : ¬m.Prime)
    (lt : m < p^2) : m.totient < (p^2).totient := by
  have u := Nat.minFac_sq_le_self (by omega : 0 < m) np
  have ll : m.minFac ≤ p := by nlinarith
  have v := missed (n:=m) (p:=m.minFac)
    (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hm.ne',Nat.minFac_dvd _,by omega⟩)
  have a := Nat.totient_lt m hm
  have v' : m.totient*p + m ≤ m*p := by nlinarith
  rw [Nat.totient_prime_pow_succ hp 1,pow_one]
  have h := hp.one_lt
  have b := Nat.mul_lt_mul_of_pos_right lt (show 0 < p-1 by omega)
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le p)
  have c : m*(p-1)+m = m*p := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hp.pos]
  linarith only [c,b,v']

private def Gap (d : ℕ) := ∃ q : ℕ, q.Prime ∧ 2 < q ∧ r q = q-1 ∧ d.totient < q ∧ q < d

private lemma gap_defeats (hn : 1 < n) (ho : Odd n) (e : r n = n.totient) (h : Gap n) : Beats n := by
  obtain ⟨q,p,b,eq,lo,hi⟩ := h
  apply art_beats p b eq hi
  rwa [score,(full_data hn ho e).2,max_self,e]

-- At a full prime square even necessity can be decided by an Artin-prime interval.
private theorem square_iff {p : ℕ} (hp : p.Prime) (b : 3 ≤ p) (e : r (p^2) = (p^2).totient) :
    (RecordAt twice (p^2) ∨ RecordAt r (p^2)) ↔ ¬Gap (p^2) := by
  have o : Odd (p^2) := (hp.odd_of_ne_two (by omega)).pow
  have h : 1 < p^2 := by nlinarith
  refine ⟨fun r gap => not_beaten r (gap_defeats h o e gap),?_⟩
  intro ng
  apply Or.inl
  suffices ∀ m, 1 < m → Odd m → m < p^2 → score m < (p^2).totient from
    (both_of_max h o e this).1
  intro m mb mo ml
  by_cases f : r m = m.totient
  · rw [score,(full_data mb mo f).2,max_self,f]
    by_cases pm : m.Prime
    · rw [Nat.totient_prime pm]
      by_contra! low
      have := Nat.odd_iff.mp mo
      exact ng ⟨m,pm,by omega,by rw [f,Nat.totient_prime pm],by omega,ml⟩
    exact below_square mb hp pm ml
  have u := (proper mb mo f).2
  rw [Nat.totient_prime_pow_succ hp 1,pow_one]
  have c : p*(p-1)+p = p*p := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hp.pos]
  by_cases four : 4 ≤ p
  · linarith only [u,ml,c,Nat.mul_le_mul_right p four]
  have := Nat.odd_iff.mp mo
  rw [show p = 3 by omega] at ml ⊢;omega

-- Use first crossings to obtain infinitely many records, without any Artin hypothesis.
private theorem infinitely_many : (Set.ofPred IsRecP).Infinite := by
  classical
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨m,mb,mo,_,mc,_⟩ := competitor (show 46433 < 46434 + 64*a by omega)
  have ex : ∃ k : ℕ, 1 ≤ k ∧ 2*a < P k := by
    refine ⟨m/2+1,by omega,?_⟩
    change 2*a < cyc (2*(m/2+1)-1)
    rw [show 2*(m/2+1)-1=m by have := Nat.odd_iff.mp mb;omega];omega
  let k := Nat.find ex
  obtain ⟨kp,gt⟩ : 1 ≤ k ∧ 2*a < P k := Nat.find_spec ex
  refine ⟨k,show IsRecP k from ⟨kp,?_⟩,?_⟩
  · intro j jp jl
    have h := Nat.find_min ex jl
    exact lt_of_le_of_lt (le_of_not_gt fun x => h ⟨jp,x⟩) gt
  change 2*a < cyc (2*k-1) at gt
  by_cases e : k = 1
  · rw [e,show 2*1-1=1 from rfl,one_cycle] at gt;omega
  have t := scores_lt (show 1 < 2*k-1 by omega) (Nat.odd_iff.mpr (by omega))
  unfold score at t;omega

private def FullTo (N : ℕ) :=
  ∀ d : ℕ, 5 ≤ d → d ≤ N → Odd d → ¬ Beats d → r d = d.totient

private lemma shadow {N : ℕ} (h : FullTo N) (a : ℕ) (hb : 1 < a) (ho : Odd a) (hi : a ≤ N) :
    ∃ m, 1 < m ∧ Odd m ∧ m ≤ a ∧ score a ≤ twice m ∧ score a ≤ r m := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases beaten : Beats a
    · obtain ⟨u,b,o,l,s,t⟩ := beaten
      obtain ⟨m,mb,mo,ml,mc,mr⟩ := ih u l b o (by omega)
      have w : score a ≤ score u := s.trans (le_max_left _ _)
      exact ⟨m,mb,mo,by omega,w.trans mc,w.trans mr⟩
    refine ⟨a,hb,ho,le_rfl,?_⟩
    have b : twice a = r a := by
      by_cases ge : 5 ≤ a
      · exact (full_data hb ho (h a ge hi ho beaten)).2
      have := Nat.odd_iff.mp ho
      rw [show a=3 by omega,three.2,three.1]
    change max (twice a) (r a) ≤ _ ∧ max (twice a) (r a) ≤ _
    simp only [b,max_self,le_refl,and_self]

private theorem same_records {N : ℕ} (h : FullTo N) (b : 5 ≤ n) (o : Odd n) (u : n ≤ N) :
    RecordAt twice n ↔ RecordAt r n := by
  suffices RecordAt twice n ∨ RecordAt r n → RecordAt twice n ∧ RecordAt r n from
    ⟨fun x => (this (.inl x)).2,fun x => (this (.inr x)).1⟩
  intro x
  have e := h n b u o (not_beaten x)
  have t : twice n = r n := (full_data (by omega) o e).2
  apply both_of_max (by omega) o e
  intro m mb mo ml
  obtain ⟨j,jb,jo,jl,jc,jr⟩ := shadow h m mb mo (by omega)
  rcases x with x|x
  · exact jc.trans_lt ((x _ jb jo (by omega)).trans_eq (t.trans e))
  · exact jr.trans_lt ((x _ jb jo (by omega)).trans_eq e)

private lemma match_shift (h : ∀ N, FullTo N) (j : ℕ) : IsRecOrd j ↔ j = 1 ∨ IsRecP (j+1) := by
  by_cases u : 2 ≤ j
  · rw [rec_order u,or_iff_right (by omega : j ≠ 1),rec_cycle (by omega),
      show 2*(j+1)-1=2*j+1 by omega]
    exact (same_records (h _) (by omega) (Nat.odd_iff.mpr (by omega)) le_rfl).symm
  interval_cases j
  · exact iff_of_true (by intro k hk;omega) (.inr start_rec)
  · refine iff_of_true ?_ (.inl rfl)
    intro k hk
    have t : r 1 = 1 := by simp [r,Subsingleton.elim (2 : ZMod 1) 1]
    rw [show k = 0 by omega]
    change r 1 < r 3
    rw [t,three.1];decide

private def Exceptional (d : ℕ) := d = 9 ∨ d = 25 ∨ d = 121 ∨ d = 1369

private lemma small_sq {p : ℕ} (hp : p.Prime) (po : Odd p) (u : p ≤ 47)
    (f : r (p^2) = (p^2).totient) (ng : ¬Gap (p^2)) : Exceptional (p^2) := by
  have c : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨
      p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 := by
    clear f ng;interval_cases p <;> revert hp po <;> decide
  have forbid (t : ℕ) (l : 0 < t) (b : t < p*(p-1)) (e : 2^t % p^2 = 1) : False := by
    have d : r (p^2) ∣ t := (ord_iff (Nat.one_lt_pow (by decide) hp.one_lt) t).mpr e
    rw [f,Nat.totient_prime_pow_succ hp 1,pow_one] at d
    exact b.not_ge (Nat.le_of_dvd l d)
  have useq (q : ℕ) (fs : List ℕ) (ch : artCheck q fs = true)
      (l : p*(p-1) < q) (b : q < p^2) : False := by
    obtain ⟨qp,t,e⟩ := artSound ch
    exact ng ⟨q,qp,t,e,by rwa [Nat.totient_prime_pow_succ hp 1,pow_one],b⟩
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact (forbid 21 (by decide) (by decide) (by decide)).elim
  · exact .inr (.inr (.inl rfl))
  · exact (useq 163 [2,3] (by decide +kernel) (by decide) (by decide)).elim
  · exact (forbid 136 (by decide) (by decide) (by decide)).elim
  · exact (useq 347 [2,173] (by decide +kernel) (by decide) (by decide)).elim
  · exact (forbid 253 (by decide) (by decide) (by decide)).elim
  · exact (useq 821 [2,5,41] (by decide +kernel) (by decide) (by decide)).elim
  · exact (forbid 155 (by decide) (by decide) (by decide)).elim
  · exact .inr (.inr (.inr rfl))
  · exact (forbid 820 (by decide) (by decide) (by decide +kernel)).elim
  · exact (forbid 602 (by decide) (by decide) (by decide +kernel)).elim
  · exact (forbid 1081 (by decide) (by decide) (by decide +kernel)).elim

set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 4096 in
private lemma exceptional_record (h : Exceptional n) : RecordAt twice n ∨ RecordAt r n := by
  have data : ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ n = p^2 ∧
      (2^(p*(p-1)))%(p^2) = 1 ∧ (∀ j : ℕ, j < p*(p-1) → j ≠ 0 → 2^j%(p^2) ≠ 1) ∧
      (∀ q : ℕ, q < p^2 → p*(p-1) < q → q.Prime → ∃ t : ℕ, t < q-1 ∧ 0 < t ∧ 2^t%q = 1) := by
    rcases h with rfl|rfl|rfl|rfl
    · exact ⟨3,by decide +kernel⟩
    · exact ⟨5,by decide +kernel⟩
    · exact ⟨11,by decide +kernel⟩
    · exact ⟨37,by decide +kernel⟩
  obtain ⟨p,pp,p3,rfl,a,b,t⟩ := data
  have f : r (p^2) = (p^2).totient := by
    rw [Nat.totient_prime_pow_succ pp 1,pow_one]
    exact small_return (Nat.one_lt_pow (by decide) pp.one_lt) (Nat.mul_pos pp.pos (by omega)) a b
  apply (square_iff pp p3 f).mpr
  rintro ⟨q,qp,_,e,l,u⟩
  rw [Nat.totient_prime_pow_succ pp 1,pow_one] at l
  obtain ⟨j,hj,pos,d⟩ := t q u l qp
  have le := Nat.le_of_dvd pos ((ord_iff qp.one_lt j).mpr d)
  exact hj.not_ge (e ▸ le)


-- For each exponent the rows start at 3 and advance through the odd bases in order.
-- A row's product is either a proper divisor of the base or q - 1, fully factored.
private def pc_entry (p k : ℕ) (fs : List ℕ) : Bool :=
  let d := fs.prod
  let q := d + 1
  decide (1 < d ∧ d < p ∧ p % d = 0) ||
    (decide (2 < q ∧ p^(k-1)*(p-1) < q ∧ q < p^k ∧ mpow 2 d q % q = 1 % q) &&
      fs.all fun f => smallP f && decide (mpow 2 (d/f) q % q ≠ 1 % q))

private def pc_witness (p k : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ 2 < q ∧ r q = q-1 ∧ (p^k).totient < q ∧ q < p^k

private lemma pc_entry_ok {p k : ℕ} (hp : p.Prime) (hk : 0 < k) {fs : List ℕ}
    (h : pc_entry p k fs = true) : pc_witness p k := by
  simp only [pc_entry, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h
  rcases h with ⟨h₁,h₂,h₃⟩ | ⟨⟨h₂,hl,hu,he⟩,hf⟩
  · have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h₃)
    omega
  let q := fs.prod + 1
  have eq : (2 : ZMod q)^(q-1) = 1 := by
    simpa only [q, Nat.add_sub_cancel, Nat.cast_ofNat] using (mpow_one 2 fs.prod q).mp he
  have ne : ∀ f : ℕ, f.Prime → f ∣ q-1 → (2 : ZMod q)^((q-1)/f) ≠ 1 := by
    intro f hpri hd hpow
    have mem := factor_in hpri fs hd fun x hx => smallP_ok (hf x hx).1
    apply (hf f mem).2
    apply (mpow_one 2 (fs.prod/f) q).mpr
    simpa only [q, Nat.add_sub_cancel, Nat.cast_ofNat] using hpow
  refine ⟨q, lucas_primality q 2 eq ne, h₂,
    orderOf_eq_of_pow_and_pow_div_prime (by unfold q; omega) eq ne, ?_, hu⟩
  rw [Nat.totient_prime_pow hp hk]
  exact hl

private def pc_rows (k : ℕ) (rows : List (List ℕ)) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun p => decide (10^9 < p^k))
    (fun fs _ next p => pc_entry p k fs && next (p+2)) rows

private lemma pc_rows_ok {p k : ℕ} (hp : p.Prime) (po : Odd p) (hk : 0 < k)
    (ub : p^k ≤ 10^9) (rows : List (List ℕ)) (b : ℕ) (bo : Odd b) (le : b ≤ p)
    (h : pc_rows k rows b = true) : pc_witness p k := by
  induction rows generalizing b with
  | nil =>
    have hb : 10^9 < b^k := of_decide_eq_true h
    exact (not_le_of_gt hb ((Nat.pow_le_pow_left le k).trans ub)).elim
  | cons fs rows ih =>
    change (pc_entry b k fs && pc_rows k rows (b+2)) = true at h
    rw [Bool.and_eq_true] at h
    rcases le.eq_or_lt with e | lt
    · subst b; exact pc_entry_ok hp hk h.1
    · rw [Nat.odd_iff] at bo po
      exact ih (b+2) (by rw [Nat.odd_iff]; omega) (by omega) h.2

private def pc_grid (tbl : List (List (List ℕ))) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun k => decide (10^9 < (3:ℕ)^k))
    (fun rows _ next k => pc_rows k rows 3 && next (k+1)) tbl

private lemma pc_grid_ok {p k : ℕ} (hp : p.Prime) (po : Odd p) (hk : 0 < k)
    (ub : p^k ≤ 10^9) (tbl : List (List (List ℕ))) (i : ℕ) (le : i ≤ k)
    (h : pc_grid tbl i = true) : pc_witness p k := by
  have h3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp po; omega
  induction tbl generalizing i with
  | nil =>
    have hi : 10^9 < (3:ℕ)^i := of_decide_eq_true h
    have hi' := (Nat.pow_le_pow_left h3 i).trans (Nat.pow_le_pow_right hp.pos le)
    exact (not_le_of_gt hi (hi'.trans ub)).elim
  | cons rows tbl ih =>
    change (pc_rows i rows 3 && pc_grid tbl (i+1)) = true at h
    rw [Bool.and_eq_true] at h
    rcases le.eq_or_lt with e | lt
    · subst i; exact pc_rows_ok hp po hk ub rows 3 (by decide) h3 h.1
    · exact ih (i+1) lt h.2

set_option maxRecDepth 4000 in
private def pc_table : List (List (List ℕ)) := [
  -- k = 3
  [
    [2,3,3], [2,2,5,5], [2,2,79], [3], [2,2,307], [2,3,347],
    [3], [2,3,787], [2,19,179], [3], [2,47,127], [5],
    [3], [2,31,383], [2,53,277], [3], [5], [2,89,277],
    [3], [2,79,431], [2,107,367], [3], [2,181,281], [7],
    [3], [2,2,109,337], [5], [3], [2,2,37,37,37], [2,2,59,947],
    [3], [5], [2,257,577], [3], [2,2,197,449], [2,2,251,383],
    [3], [7], [2,2,193,631], [3], [2,41,83,83], [5],
    [3], [2,2,397,439], [7], [3], [5], [2,617,733],
    [3], [2,563,907], [2,2,461,587], [3], [2,7,223,389], [2,31,139,149],
    [3], [2,59,67,181], [5], [3], [7], [11],
    [3], [5], [2,5,5,73,557], [3], [2,2,593,941], [7],
    [3], [2,2,761,839], [2,7,7,163,167], [3], [11], [5],
    [3], [2,2,37,149,149], [2,29,109,541], [3], [5], [2,13,239,619],
    [3], [7], [2,5,557,773], [3], [2,41,131,431], [13],
    [3], [2,2,43,173,173], [5], [3], [2,2,61,97,241], [2,2,3,503,977],
    [3], [5], [11], [3], [2,37,113,829], [2,2,43,43,967],
    [3], [2,41,113,821], [2,53,167,443], [3], [7], [5],
    [3], [11], [2,29,331,487], [3], [5], [7],
    [3], [13], [2,7,7,113,997], [3], [2,2,5,661,881], [2,3,3,3,3,3,3,59,139],
    [3], [2,2,3,3,3,3,5,5,5,311], [5], [3], [2,3,7,7,131,353], [2,2,37,131,719],
    [3], [5], [13], [3], [2,43,373,491], [11],
    [3], [2,2,31,31,53,83], [7], [3], [2,61,149,997], [5],
    [3], [2,2,3,3,3,3,3,3,3,3,739], [2,23,503,857], [3], [5], [2,2,3,3,3,3,163,401],
    [3], [2,11,11,103,887], [2,59,277,691], [3], [7], [17],
    [3], [2,2,3,3,3,3,5,5,5,619], [5], [3], [13], [7],
    [3], [5], [2,3,3,3,3,3,3,131,151], [3], [2,3,17,61,61,79], [2,47,433,751],
    [3], [2,2,23,23,43,349], [11], [3], [17], [5],
    [3], [7], [2,2,5,5,5,167,433], [3], [5], [2,2,5,5,5,167,457],
    [3], [11], [7], [3], [2,2,101,281,367], [2,2,3,29,349,349],
    [3], [2,2,3,3,71,131,131], [5], [3], [2,2,61,263,719], [19],
    [3], [5], [2,17,17,17,29,173], [3], [7], [2,2,163,163,487],
    [3], [13], [2,61,619,719], [3], [2,3,23,491,827], [5],
    [3], [2,11,89,157,191], [17], [3], [5], [2,53,599,983],
    [3], [2,131,383,641], [13], [3], [11], [2,3,79,311,463],
    [3], [7], [5], [3], [2,2,173,173,613], [2,2,13,23,67,929],
    [3], [5], [7], [3], [2,2,5,17,239,983], [2,3,13,13,23,23,151],
    [3], [19], [2,2,5,41,113,911], [3], [2,23,23,163,503], [5],
    [3], [2,3,3,23,269,811], [11], [3], [5], [2,7,7,7,13,59,181],
    [3], [2,5,37,37,37,193], [2,2,103,421,571], [3], [2,7,73,277,359], [7],
    [3], [11], [5], [3], [2,2,3,3,3,3,3,3,3,3,3,7,199], [13],
    [3], [5], [2,307,347,541], [3], [2,5,7,7,491,491], [17],
    [3], [7], [2,3,127,353,461], [3], [2,2,11,71,109,373], [5],
    [3], [2,193,349,977], [7], [3], [5], [11],
    [3], [2,2,71,701,709], [2,3,3,29,523,523], [3], [17], [23],
    [3], [13], [5], [3], [7], [2,2,181,419,521],
    [3], [5], [2,7,11,29,157,233], [3], [19], [7],
    [3], [2,2,5,5,5,31,31,359], [13], [3], [2,41,101,137,157], [5],
    [3], [2,53,89,101,193], [2,2,5,5,5,491,757], [3], [5], [2,11,41,433,491],
    [3], [7], [11], [3], [2,2,89,577,983], [19],
    [3], [2,2,5,53,277,709], [5], [3], [2,3,11,11,479,617], [2,2,29,47,127,313],
    [3], [5], [2,2,5,103,283,383], [3], [13], [2,2,293,317,619],
    [3], [2,3,3,163,257,311], [2,3,103,619,619], [3], [7], [5],
    [3], [17], [2,17,19,19,107,191], [3], [5], [7],
    [3], [2,2,271,367,661], [2,13,41,499,499], [3], [2,2,227,431,691], [11],
    [3], [2,2,3,3,3,3,3,3,3,61,521], [5], [3], [2,191,761,983], [2,2,5,73,263,751],
    [3], [5], [23], [3], [11], [2,3,3,191,223,397],
    [3], [2,13,13,29,73,433], [7], [3], [2,2,3,3,3,113,131,199], [5],
    [3], [13], [2,2,7,7,7,439,547], [3], [5], [17],
    [3], [2,2,13,107,211,293], [19], [3], [7], [2,2,101,911,967],
    [3], [23], [5], [3], [2,2,29,67,163,293], [7],
    [3], [5], [2,2,3,3,47,241,941], [3], [17], [2,2,37,59,73,617],
    [3], [11], [2,19,53,293,683], [3], [2,2,3,3,3,61,97,641], [5],
    [3], [7], [2,5,5,61,331,419], [3], [5], [2,2,179,643,941],
    [3], [2,5,5,7,29,103,421], [7], [3], [13], [2,2,31,61,97,619],
    [3], [2,2,193,773,773], [5], [3], [19], [11],
    [3], [5], [2,431,659,857], [3], [7], [13],
    [3], [2,11,11,11,13,19,769], [17], [3], [11], [5],
    [3], [2,2,3,13,113,131,229], [2,2,7,61,379,823], [3], [5], [19],
    [3], [2,17,113,263,547], [2,11,211,277,433], [3], [2,11,163,263,599], [2,2,3,3,5,13,23,97,109],
    [3], [7], [5], [3], [2,3,3,3,3,7,643,809], [29],
    [3], [5], [7], [3], [23], [2,2,3,101,617,829],
    [3], [2,2,3,3,3,11,31,43,397], [2,23,59,479,487], [3], [2,23,23,53,107,107], [5],
    [3], [11], [13], [3], [5], [2,2,7,179,179,751],
    [3], [2,2,19,89,241,419], [2,7,11,13,19,101,179], [3], [2,19,47,607,643], [7],
    [3], [19], [5], [3], [29], [17],
    [3], [5], [2,2,19,67,197,743], [3], [2,2,5,17,47,167,283], [11],
    [3], [7], [2,2,23,137,137,449], [3], [13], [5],
    [3], [2,2,11,211,281,307], [7], [3], [5], [2,2,11,11,37,109,421],
    [3], [2,23,107,263,643], [23], [3], [2,3,19,107,157,443], [13],
    [3], [2,5,263,521,631], [5], [3], [7], [31],
    [3], [5], [2,3,3,3,97,331,521], [3], [2,2,7,181,181,997], [7],
    [3], [2,2,5,5,5,5,41,61,149], [11], [3], [2,3,499,557,569], [5],
    [3], [23], [2,2,23,107,283,349], [3], [5], [2,53,127,251,293],
    [3]],
  -- k = 4
  [
    [2,29], [2,2,127], [2,2,577], [3], [2,17,409], [2,107,127],
    [3], [2,151,263], [2,2,139,223], [3], [2,293,457], [5],
    [3], [2,569,601], [2,2,409,547], [3], [5], [2,2,43,103,103],
    [3], [2,61,97,233], [2,2,3,433,643], [3], [2,2,7,7,7,59,59], [7],
    [3], [2,31,193,647], [5], [3], [2,31,229,839], [2,2,5,733,929],
    [3], [5], [2,31,353,907], [3], [2,2,131,137,349], [2,13,17,127,499],
    [3], [7], [2,5,73,139,379], [3], [2,2,29,619,653], [5],
    [3], [2,7,7,29,83,263], [7], [3], [5], [2,13,43,109,719],
    [3], [2,2,13,13,173,881], [2,227,383,641], [3], [2,2,5,5,5,5,127,409], [2,23,89,127,269],
    [3], [2,2,7,7,47,53,331], [5], [3], [7], [11],
    [3], [5], [2,269,593,809], [3], [2,2,199,571,643], [7],
    [3], [2,5,7,127,139,283], [2,2,3,3,89,131,883], [3], [11], [5],
    [3], [2,2,7,173,211,479], [2,3,181,499,953], [3], [5], [2,19,41,449,863],
    [3], [7], [2,3,19,61,233,433], [3], [2,5,13,73,257,317], [13],
    [3], [2,83,83,109,593], [5], [3]],
  -- k = 5
  [
    [2,3,3,3,3], [2,2,673], [2,73,101], [3], [2,2,109,337], [2,2,191,449],
    [3], [2,17,139,283], [2,2,41,41,349], [3], [2,31,109,911], [5],
    [3], [2,2,7,29,29,29,29], [2,29,607,787], [3], [5], [2,2,37,643,709],
    [3], [2,3,139,313,433], [2,7,53,431,449], [3], [2,2,227,269,919], [7],
    [3], [2,2,11,83,283,397], [5], [3], [2,43,67,283,431], [2,3,13,13,23,179,199],
    [3]],
  -- k = 6
  [
    [2,2,127], [2,19,347], [2,181,281], [3], [2,2,521,773], [2,2,3,449,827],
    [3], [2,3,3,11,179,641], [2,59,389,971], [3], [2,2,3,41,449,641], [5],
    [3], [2,7,191,397,541], [2,3,5,31,31,31,31,31]],
  -- k = 7
  [
    [2,2,373], [2,2,5,5,5,5,5,5], [2,541,653], [3], [2,2,11,31,31,419], [2,2,5,59,191,257],
    [3], [2,2,23,89,101,467], [2,53,107,197,379]],
  -- k = 8
  [
    [2,41,61], [2,2,157,499], [2,17,17,83,103], [3], [2,2,3,23,29,97,251], [2,2,47,97,157,263]],
  -- k = 9
  [
    [2,19,347], [2,2,53,73,101], [2,2,11,839,937], [3]],
  -- k = 10
  [
    [2,131,151], [2,3,3,13,173,193], [2,3,7,7,7,7,7,7,7,7,7]],
  -- k = 11
  [
    [2,127,467], [2,2,89,179,613]],
  -- k = 12
  [
    [2,179,991], [2,11,53,191,877]],
  -- k = 13
  [
    [2,643,827]],
  -- k = 14
  [
    [2,13,173,709]],
  -- k = 15
  [
    [2,2,73,181,181]],
  -- k = 16
  [
    [2,2,3,37,109,593]],
  -- k = 17
  [
    [2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]],
  -- k = 18
  [
    [2,2,11,83,197,359]]
]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma pc_checked : pc_grid pc_table 3 = true := by decide +kernel

private lemma pc_powers (p k : ℕ) (hp : p.Prime) (po : Odd p) (hk : 3 ≤ k)
    (ub : p^k ≤ 10^9) :
    ∃ q : ℕ, q.Prime ∧ 2 < q ∧ r q = q-1 ∧ (p^k).totient < q ∧ q < p^k :=
  pc_grid_ok hp po (by omega) ub pc_table 3 hk pc_checked
private lemma power_of_record (b : 5 ≤ n) (o : Odd n) (h : RecordAt twice n ∨ RecordAt r n)
    (f : r n = n.totient) :
    ∃ p k : ℕ, p.Prime ∧ Odd p ∧ 0 < k ∧ n = p^k ∧ ¬Gap (p^k) := by
  obtain ⟨p,k,hp,hk,eq⟩ := (isPrimePow_nat_iff n).mp (full_data (by omega) o f).1
  have op := o.of_dvd_nat (eq ▸ dvd_pow_self p hk.ne' : p ∣ n)
  refine ⟨p,k,hp,op,hk,eq.symm,?_⟩
  rw [eq]
  exact fun gap => not_beaten h (gap_defeats (by omega) o f gap)

private lemma prefix_full : FullTo (10^9) := by
  intro n b l o h
  by_contra e
  exact h (prefix_beats b o l e)

-- This classification is independent of all three infinite interval assumptions.
private theorem range_classification
    (squares : ∀ p : ℕ, p.Prime → Odd p → 47 < p → r (p^2) = (p^2).totient →
      p^2 ≤ 10^9 → Gap (p^2))
    (b : 5 ≤ n) (o : Odd n) (u : n ≤ 10^9) :
    (RecordAt twice n ↔ RecordAt r n) ∧
    (RecordAt twice n ↔ (n.Prime ∧ r n = n-1) ∨ Exceptional n) := by
  have same := same_records prefix_full b o u
  refine ⟨same,?_,?_⟩
  · intro h
    have f := prefix_full n b u o (not_beaten (.inl h))
    obtain ⟨p,k,hp,po,hk,eq,ng⟩ := power_of_record b o (.inl h) f
    subst n
    rcases (show k=1 ∨ k=2 ∨ 3 ≤ k by omega) with rfl|rfl|hi
    · rw [pow_one] at f ⊢
      exact .inl ⟨hp,f.trans (Nat.totient_prime hp)⟩
    · by_cases big : 47 < p
      · exact (ng (squares p hp po big f u)).elim
      exact .inr (small_sq hp po (by omega) f ng)
    · exact (ng (pc_powers p k hp po hi u)).elim
  · rintro (⟨p,e⟩|e)
    · exact (prime_record (by omega) p e).1
    exact (exceptional_record e).elim id same.mpr

private lemma square_prime {m : ℕ} (p : m.Prime) (sq : IsSquare m) : False := by
  obtain ⟨a,rfl⟩ := sq
  have a1 : 1 < a := by nlinarith [p.one_lt]
  exact (Nat.not_prime_iff_exists_dvd_lt p.two_le).mpr
    ⟨a,dvd_mul_right a a,a1,by nlinarith⟩ p

private lemma structure_of_record
    (full : ∀ N, FullTo N)
    (higher : ∀ p k : ℕ, p.Prime → Odd p → 3 ≤ k → 10^9 < p^k →
      r (p^k) = (p^k).totient → Gap (p^k))
    (j : ℕ) (h : IsRecP j) (a : 1 < j) :
    (2*j-1).Prime ∨ ∃ p : ℕ, p.Prime ∧ 2*j-1 = p^2 ∧
      r (p^2) = (p^2).totient ∧ ¬Gap (p^2) := by
  have t : j ≠ 2 := by rintro rfl;exact skip_rec h
  have o : Odd (2*j-1) := Nat.odd_iff.mpr (by omega)
  have rr := (rec_cycle (by omega)).mp h
  have b : 5 ≤ 2*j-1 := by omega
  have f := full _ _ b le_rfl o (not_beaten (.inl rr))
  obtain ⟨p,k,pp,po,hk,eq,ng⟩ := power_of_record b o (.inl rr) f
  rw [eq] at f ⊢
  rcases (show k=1 ∨ k=2 ∨ 3 ≤ k by omega) with rfl|rfl|hi
  · exact .inl (by simpa using pp)
  · exact .inr ⟨p,pp,rfl,f,ng⟩
  by_cases big : 10^9 < p^k
  · exact (ng (higher p k pp po hi big f)).elim
  exact (ng (pc_powers p k pp po hi (by omega))).elim


private lemma enum_finish (inf : (Set.ofPred IsRecP).Infinite)
    (shift : ∀ j : ℕ, IsRecOrd j ↔ j = 1 ∨ IsRecP (j + 1))
    (skip : ¬ IsRecP 2) (start : IsRecP 1)
    (shape : ∀ k : ℕ, IsRecP k → 1 < k →
      (2 * k - 1).Prime ∨ ∃ p : ℕ, p.Prime ∧ 2 * k - 1 = p ^ 2)
    (bound : ∃ N : ℕ, ∀ k : ℕ, IsRecP k → IsSquare (2 * k - 1) → k ≤ N)
    (primes : ∀ k : ℕ, (2 * k - 1).Prime → 5 ≤ 2 * k - 1 →
      (IsRecP k ↔ orderOf (2 : ZMod (2 * k - 1)) = 2 * k - 1 - 1)) :
    (∀ n : ℕ, 2 ≤ n → (a n).Prime ∨ ∃ p : ℕ, p.Prime ∧ a n = p ^ 2) ∧
    {n : ℕ | 1 ≤ n ∧ IsSquare (a n)}.Finite ∧
    (∀ p : ℕ, p.Prime → 5 ≤ p →
      ((∃ n : ℕ, 1 ≤ n ∧ a n = p) ↔ orderOf (2 : ZMod p) = p - 1)) ∧
    (∃ l : ℕ, ∀ n : ℕ, l < n → a n = b (n + l)) := by
  classical
  have later (n : ℕ) (hn : 1 < n) :
      ∃ j : ℕ, 2 ≤ j ∧ Nat.nth IsRecP (n - 1) = j + 1 := by
    have hmin := (Nat.nth_mem_of_infinite inf 0).1
    have hlt := Nat.nth_strictMono inf (show 0 < n - 1 by omega)
    have hne : Nat.nth IsRecP (n - 1) ≠ 2 := by
      intro h
      exact skip (h ▸ Nat.nth_mem_of_infinite inf (n - 1))
    exact ⟨Nat.nth IsRecP (n - 1) - 1, by omega, by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨j, hj, he⟩ := later n hn
    exact shape _ (Nat.nth_mem_of_infinite inf (n - 1)) (by omega)
  · obtain ⟨N, hN⟩ := bound
    refine (Set.finite_Iic (N + 1)).subset ?_
    rintro n ⟨_, hs⟩
    have hk := hN _ (Nat.nth_mem_of_infinite inf (n - 1)) hs
    have hle := Nat.count_le IsRecP (n := Nat.nth IsRecP (n - 1))
    rw [Nat.count_nth_of_infinite inf] at hle
    change n ≤ N + 1
    omega
  · intro p hp hp5
    obtain ⟨j, rfl⟩ := hp.odd_of_ne_two (by omega)
    have he : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    have hiff := primes (j + 1)
    rw [he] at hiff
    refine Iff.trans ?_ (hiff hp hp5)
    constructor
    · rintro ⟨n, _, hn⟩
      unfold a at hn
      have hk : Nat.nth IsRecP (n - 1) = j + 1 := by omega
      exact hk ▸ Nat.nth_mem_of_infinite inf (n - 1)
    · intro hk
      refine ⟨Nat.count IsRecP (j + 1) + 1, Nat.succ_pos _, ?_⟩
      unfold a
      rw [Nat.add_sub_cancel, Nat.nth_count hk, he]
  · -- The extra order record at 1 contributes one to all counts past it.
    have counts (j : ℕ) (hj : 2 ≤ j) :
        Nat.count IsRecOrd j = Nat.count IsRecP (j + 1) + 1 := by
      induction j, hj using Nat.le_induction with
      | base =>
        have no0 : ¬ IsRecP 0 := fun h => Nat.not_succ_le_zero 0 h.1
        rw [Nat.count_succ IsRecOrd 1, Nat.count_succ IsRecP 2, Nat.count_succ IsRecP 1]
        simp [Nat.count_one, shift, skip, start, no0]
      | succ j hj ih =>
        have he := (shift j).trans (or_iff_right (by omega))
        rw [Nat.count_succ IsRecOrd j, Nat.count_succ IsRecP (j + 1), ih]
        simp only [he]
        omega
    refine ⟨1, ?_⟩
    intro n hn
    obtain ⟨j, hj, he⟩ := later n hn
    have hk := Nat.nth_mem_of_infinite inf (n - 1)
    have hc := Nat.count_nth_of_infinite inf (n - 1)
    rw [he] at hk hc
    have h := Nat.nth_count ((shift j).2 (.inr hk))
    rw [counts j hj, hc, Nat.sub_add_cancel hn.le] at h
    unfold a b
    rw [Nat.add_sub_cancel, he, h]
    omega

-- The square intervals admit witnesses even without the full-order hypothesis.
-- Check contiguous blocks of odd bases separately to bound kernel memory.
private def pc_sq_from (a : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → a ≤ p → p^2 ≤ 10^9 → pc_witness p 2

private lemma pc_sq_end : pc_sq_from 31623 := by
  intro p _ _ lo ub
  exact absurd ((Nat.pow_le_pow_left lo 2).trans ub) (by decide)

private def pc_sq_block (b : ℕ) (rows : List (List ℕ)) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun a => decide (a = b))
    (fun fs _ next a => pc_entry a 2 fs && next (a+2)) rows

private lemma pc_sq_step {a b : ℕ} (rows : List (List ℕ)) (ha : Odd a)
    (h : pc_sq_block b rows a = true) (tail : pc_sq_from b) : pc_sq_from a := by
  intro p hp po lo ub
  induction rows generalizing a with
  | nil =>
    have e : a = b := of_decide_eq_true h
    exact tail p hp po (e ▸ lo) ub
  | cons fs rows ih =>
    change (pc_entry a 2 fs && pc_sq_block b rows (a+2)) = true at h
    rw [Bool.and_eq_true] at h
    rcases lo.eq_or_lt with e | lt
    · subst a; exact pc_entry_ok hp (by decide : 0 < 2) h.1
    · have := Nat.odd_iff.mp po
      rw [Nat.odd_iff] at ha
      exact ih (a := a+2) (by rw [Nat.odd_iff]; omega) h.2 (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma pc_sq_49 : pc_sq_from 1049 → pc_sq_from 49 :=
  pc_sq_step [
    [7], [3], [2,2,17,41], [5], [3], [2,2,5,173], [2,2,919], [3], [5], [2,5,5,89], [3],
    [2,2,11,113], [2,2,5,263], [3], [7], [2,7,443], [3], [2,2,3,569], [5], [3], [2,2,13,151],
    [7], [3], [5], [2,59,79], [3], [2,2,17,149], [2,2,2647], [3], [2,2,3,953], [2,2,7,421], [3],
    [2,3,3,709], [5], [3], [7], [11], [3], [5], [2,29,277], [3], [2,83,103], [7], [3],
    [2,2,43,109], [2,2,5,5,193], [3], [11], [5], [3], [2,5,47,47], [2,2,7,811], [3], [5],
    [2,2,11,557], [3], [7], [2,2,5,5,5,53], [3], [2,2,53,131], [13], [3], [2,2,11,677], [5],
    [3], [2,19,839], [2,2,3,3,907], [3], [5], [11], [3], [2,2,43,211], [2,31,599], [3],
    [2,5,5,773], [2,131,151], [3], [7], [5], [3], [11], [2,2,13,853], [3], [5], [7], [3], [13],
    [2,2,79,157], [3], [2,47,547], [2,2,5,5,523], [3], [2,151,179], [5], [3], [2,2,41,347],
    [2,3,19,509], [3], [5], [13], [3], [2,7,7,641], [11], [3], [2,2,109,151], [7], [3],
    [2,29,29,41], [5], [3], [2,2,3,3,3,3,223], [2,3,3,3,3,3,151], [3], [5], [2,3,41,311], [3],
    [2,31,31,41], [2,2,3,3,3,739], [3], [7], [17], [3], [2,2,43,499], [5], [3], [13], [7], [3],
    [5], [2,2,3,11,23,31], [3], [2,2,101,239], [2,2,37,661], [3], [2,2,3,3,3,929], [11], [3],
    [17], [5], [3], [7], [2,5,13,29,29], [3], [5], [2,2,113,251], [3], [11], [7], [3],
    [2,2,17,29,61], [2,2,3,3,3,3,3,5,5,5], [3], [2,2,5,13,479], [5], [3], [2,2,5,59,109], [19],
    [3], [5], [2,109,617], [3], [7], [2,2,149,233], [3], [13], [2,2,11,13,251], [3],
    [2,2,79,463], [5], [3], [2,5,29,521], [17], [3], [5], [2,2,139,283], [3], [2,11,23,317],
    [13], [3], [11], [2,2,13,13,13,19], [3], [7], [5], [3], [2,2,71,617], [2,3,163,181], [3],
    [5], [7], [3], [2,2,151,307], [2,11,11,773], [3], [19], [2,13,13,569], [3], [2,281,349],
    [5], [3], [2,2,3,107,157], [11], [3], [5], [2,2,13,19,211], [3], [2,173,613], [2,2,61,877],
    [3], [2,2,13,59,71], [7], [3], [11], [5], [3], [2,2,59,971], [13], [3], [5], [2,2,73,811],
    [3], [2,2,3,3,3,3,743], [17], [3], [7], [2,2,37,41,41], [3], [2,211,599], [5], [3],
    [2,13,37,269], [7], [3], [5], [11], [3], [2,3,31,31,47], [2,2,7,7,7,199], [3], [17], [23],
    [3], [13], [5], [3], [7], [2,11,53,251], [3], [5], [2,373,401], [3], [19], [7], [3],
    [2,3,163,317], [13], [3], [2,2,113,701], [5], [3], [2,269,601], [2,2,107,761], [3], [5],
    [2,2,29,47,61], [3], [7], [11], [3], [2,5,127,271], [19], [3], [2,191,919], [5], [3],
    [2,2,13,83,83], [2,11,23,23,31], [3], [5], [2,419,439], [3], [13], [2,2,127,739], [3],
    [2,2,227,419], [2,2,101,947], [3], [7], [5], [3], [17], [2,2,3,3,3,3,3,409], [3], [5], [7],
    [3], [2,449,457], [2,367,563], [3], [2,2,107,977], [11], [3], [2,5,43,991], [5], [3],
    [2,401,541], [2,2,137,797], [3], [5], [23], [3], [11], [2,5,13,59,59], [3], [2,29,53,149],
    [7], [3], [2,5,5,19,491], [5], [3], [13], [2,5,103,463], [3], [5], [17], [3], [2,2,139,883],
    [19], [3], [7], [2,283,887], [3], [23], [5], [3], [2,2,227,569], [7], [3], [5],
    [2,2,271,487], [3], [17], [2,5,83,647], [3], [11], [2,29,97,97], [3], [2,11,71,353], [5],
    [3], [7], [2,521,541], [3], [5], [2,2,257,557], [3], [2,439,659], [7], [3], [13],
    [2,2,11,89,151], [3], [2,5,211,283], [5], [3], [19], [11], [3], [5], [2,2,5,83,373], [3],
    [7], [13], [3], [2,2,3,3,3,3,3,653], [17], [3], [11], [5], [3], [2,2,13,13,967],
    [2,2,7,53,443], [3], [5], [19], [3], [2,11,67,457], [2,523,647], [3], [2,2,241,709],
    [2,2,41,53,79], [3], [7], [5], [3], [2,2,19,19,487], [29], [3], [5], [7], [3], [23],
    [2,593,613], [3], [2,2,383,479], [2,491,751], [3], [2,2,7,163,163], [5], [3], [11], [13],
    [3], [5], [2,2,3,107,599], [3], [2,397,977], [2,5,137,569], [3], [2,2,3,3,3,3,3,809], [7],
    [3], [19], [5], [3], [29], [17], [3], [5], [2,2,241,853], [3], [2,2,283,733], [11], [3],
    [7], [2,11,131,293], [3], [13], [5], [3], [2,2,257,839], [7], [3], [5], [2,5,139,631], [3],
    [2,5,29,43,71], [23], [3], [2,17,19,19,73], [13], [3], [2,2,307,739], [5], [3], [7], [31],
    [3], [5], [2,37,73,173], [3], [2,2,7,41,821], [7], [3], [2,11,103,421], [11], [3],
    [2,3,227,709], [5], [3], [23], [2,2,17,47,307], [3], [5], [2,2,409,607], [3], [7], [17],
    [3], [19], [2,11,131,353], [3], [2,5,173,593], [5], [3], [2,19,31,881], [2,2,3,3,103,281],
    [3], [5], [13], [3], [2,719,739], [2,2,3,103,863], [3], [17], [2,31,127,137], [3], [7], [5],
    [3]
  ] (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma pc_sq_1049 : pc_sq_from 2049 → pc_sq_from 1049 :=
  pc_sq_step [
    [2,2,59,59,79], [2,3,251,733], [3], [5], [7], [3], [2,2,31,43,211], [2,2,439,643], [3],
    [11], [2,13,53,829], [3], [29], [5], [3], [13], [23], [3], [5], [2,3,307,641], [3],
    [2,2,13,137,167], [2,5,5,5,17,281], [3], [2,7,151,569], [7], [3], [2,23,31,853], [5], [3],
    [2,19,73,443], [11], [3], [5], [2,2,7,211,211], [3], [19], [2,73,89,97], [3], [7],
    [2,2,359,887], [3], [11], [5], [3], [17], [7], [3], [5], [31], [3], [2,2,5,239,277],
    [2,11,131,461], [3], [13], [19], [3], [2,3,3,3,29,863], [5], [3], [7], [2,2,461,743], [3],
    [5], [11], [3], [2,3,379,613], [7], [3], [2,2,29,53,229], [29], [3], [2,2,401,887], [5],
    [3], [11], [2,3,3,283,283], [3], [5], [17], [3], [7], [2,5,199,739], [3], [2,5,263,563],
    [23], [3], [2,53,59,239], [5], [3], [2,2,37,101,101], [2,67,89,127], [3], [5],
    [2,2,431,887], [3], [17], [11], [3], [29], [2,3,293,887], [3], [7], [5], [3], [2,3,347,761],
    [13], [3], [5], [7], [3], [31], [19], [3], [2,23,23,23,67], [2,43,83,229], [3],
    [2,2,5,107,769], [5], [3], [2,2,571,727], [2,43,107,181], [3], [5], [2,2,23,101,181], [3],
    [2,13,151,431], [2,5,383,443], [3], [2,2,11,151,257], [7], [3], [13], [5], [3],
    [2,2,53,59,139], [2,71,71,173], [3], [5], [2,13,241,281], [3], [11], [31], [3], [7], [13],
    [3], [17], [5], [3], [19], [7], [3], [5], [23], [3], [2,2,17,163,167], [29], [3],
    [2,7,7,7,7,389], [37], [3], [2,3,443,709], [5], [3], [7], [2,13,167,439], [3], [5], [19],
    [3], [13], [7], [3], [11], [2,3,5,197,331], [3], [23], [5], [3], [2,2,563,881], [17], [3],
    [5], [13], [3], [7], [2,2,577,877], [3], [2,5,271,751], [2,29,61,577], [3], [2,83,83,149],
    [5], [3], [2,2,23,149,151], [11], [3], [5], [2,2,631,829], [3], [2,43,43,569],
    [2,71,89,167], [3], [31], [2,61,107,163], [3], [7], [5], [3], [13], [2,2,577,937], [3], [5],
    [7], [3], [2,47,83,281], [2,29,167,227], [3], [2,2,569,971], [2,19,199,293], [3],
    [2,41,101,269], [5], [3], [2,3,13,31,929], [19], [3], [5], [11], [3], [2,43,43,617], [17],
    [3], [37], [7], [3], [2,43,59,457], [5], [3], [11], [2,2,3,19,43,239], [3], [5], [29], [3],
    [23], [2,2,31,31,619], [3], [7], [2,2,23,131,199], [3], [2,3,3,157,853], [5], [3],
    [2,13,223,419], [7], [3], [5], [2,2,3,3,79,863], [3], [2,2,41,41,367], [11], [3], [19],
    [2,2,43,43,337], [3], [2,3,3,373,373], [5], [3], [7], [37], [3], [5], [2,2,643,991], [3],
    [2,13,211,467], [7], [3], [2,5,359,719], [2,61,127,167], [3], [2,2,59,103,107], [5], [3],
    [2,19,19,19,191], [2,2,3,457,479], [3], [5], [2,2,677,977], [3], [7], [23], [3],
    [2,17,227,347], [11], [3], [31], [5], [3], [17], [13], [3], [5], [2,5,5,5,79,139], [3],
    [11], [2,5,491,563], [3], [2,2,37,137,137], [2,5,307,907], [3], [7], [5], [3], [23], [41],
    [3], [5], [7], [3], [19], [2,5,29,41,241], [3], [2,3,31,113,137], [2,2,47,103,149], [3],
    [13], [5], [3], [2,43,83,409], [29], [3], [5], [17], [3], [2,11,11,13,941], [2,23,251,257],
    [3], [11], [7], [3], [2,13,263,439], [5], [3], [37], [2,7,7,43,719], [3], [5],
    [2,2,29,29,907], [3], [17], [2,71,97,223], [3], [7], [2,2,41,109,173], [3], [41], [5], [3],
    [29], [7], [3], [5], [2,31,109,467], [3], [13], [2,17,151,619], [3], [2,5,5,5,113,113],
    [2,3,5,13,13,631], [3], [11], [5], [3], [7], [2,11,293,503], [3], [5], [13], [3],
    [2,19,281,307], [7], [3], [23], [17], [3], [2,2,13,193,331], [5], [3], [31],
    [2,2,5,7,37,647], [3], [5], [11], [3], [7], [19], [3], [2,41,43,967], [43], [3], [17], [5],
    [3], [11], [2,3,5,5,41,563], [3], [5], [2,2,19,19,19,127], [3], [2,2,3,331,881],
    [2,7,47,73,73], [3], [2,2,13,89,761], [2,3,727,809], [3], [7], [5], [3], [2,2,13,181,379],
    [31], [3], [5], [7], [3], [2,13,283,491], [11], [3], [2,2,5,5,163,223], [23], [3],
    [2,2,5,317,577], [5], [3], [19], [17], [3], [5], [41], [3], [2,2,47,79,251],
    [2,2,5,23,23,353], [3], [13], [7], [3], [29], [5], [3], [2,2,23,149,277], [2,23,107,773],
    [3], [5], [19], [3], [37], [13], [3], [7], [11], [3], [2,7,499,557], [5], [3],
    [2,2,7,251,557], [7], [3], [5], [2,2,11,257,349], [3], [11], [2,29,223,307], [3],
    [2,2,71,101,139], [2,17,293,401], [3], [2,61,71,463], [5], [3], [7], [2,5,547,739], [3],
    [5], [2,37,179,307], [3], [43], [7], [3], [2,2,5,59,59,59], [2,2,11,11,11,773], [3], [19],
    [5], [3], [2,7,367,809], [13], [3], [5], [23]
  ] (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma pc_sq_2049 : pc_sq_from 3049 → pc_sq_from 2049 :=
  pc_sq_step [
    [3], [7], [2,67,149,211], [3], [11], [29], [3], [2,29,109,673], [5], [3], [2,2,29,79,467],
    [19], [3], [5], [31], [3], [2,107,113,179], [2,17,193,661], [3], [2,11,11,19,947],
    [2,2,19,137,419], [3], [7], [5], [3], [2,5,5,5,79,223], [11], [3], [5], [7], [3],
    [2,2,5,353,631], [2,61,157,233], [3], [29], [13], [3], [11], [5], [3], [2,47,157,307],
    [2,31,179,409], [3], [5], [2,13,337,521], [3], [2,2,3,383,997], [2,2,53,59,367], [3], [19],
    [7], [3], [2,29,109,733], [5], [3], [17], [2,7,31,31,347], [3], [5], [11], [3], [13], [41],
    [3], [7], [2,2,3,3,3,71,619], [3], [37], [5], [3], [11], [7], [3], [5], [13], [3], [31],
    [2,23,263,401], [3], [2,2,11,239,463], [47], [3], [2,5,5,179,547], [5], [3], [7],
    [2,2,11,11,23,443], [3], [5], [17], [3], [23], [7], [3], [2,53,109,433], [2,3,19,113,389],
    [3], [2,2,13,97,997], [5], [3], [13], [2,2,5,17,47,317], [3], [5], [37], [3], [7], [31],
    [3], [2,2,37,149,233], [2,2,43,173,173], [3], [2,23,131,857], [5], [3], [43],
    [2,2,7,431,431], [3], [5], [2,2,3,3,337,431], [3], [29], [2,5,5,257,409], [3],
    [2,2,3,3,3,3,73,223], [11], [3], [7], [5], [3], [2,2,17,109,719], [2,17,373,421], [3], [5],
    [7], [3], [11], [23], [3], [13], [17], [3], [2,3,7,281,461], [5], [3], [2,47,83,701],
    [2,2,7,389,503], [3], [5], [2,3,3,509,601], [3], [2,71,167,233], [13], [3],
    [2,2,7,7,29,977], [7], [3], [17], [5], [3], [23], [2,2,29,193,251], [3], [5], [2,5,683,827],
    [3], [2,2,23,229,269], [2,37,79,971], [3], [7], [2,2,19,271,277], [3], [2,2,11,281,463],
    [5], [3], [2,2,29,193,257], [7], [3], [5], [29], [3], [2,3,3,3,281,383], [19], [3],
    [2,3,3,439,739], [41], [3], [2,11,19,19,739], [5], [3], [7], [11], [3], [5],
    [2,2,41,41,883], [3], [2,2,5,431,691], [7], [3], [2,3,73,79,173], [31], [3], [11], [5], [3],
    [2,2,5,479,631], [23], [3], [5], [2,23,349,379], [3], [7], [2,3,67,67,227], [3],
    [2,2,13,13,43,211], [37], [3], [13], [5], [3], [19], [47], [3], [5], [11], [3], [41],
    [2,2,7,19,61,193], [3], [23], [13], [3], [7], [5], [3], [11], [2,2,17,223,419], [3], [5],
    [7], [3], [2,2,5,19,19,887], [17], [3], [43], [2,2,11,167,877], [3], [2,11,457,643], [5],
    [3], [2,17,17,17,661], [2,11,13,23,23,43], [3], [5], [2,7,541,863], [3], [13], [11], [3],
    [17], [7], [3], [31], [5], [3], [2,2,5,503,661], [29], [3], [5], [13], [3],
    [2,2,17,229,431], [2,2,19,241,367], [3], [7], [23], [3], [19], [5], [3], [2,2,11,11,17,827],
    [7], [3], [5], [2,17,349,577], [3], [2,2,79,103,211], [43], [3], [37], [11], [3],
    [2,7,19,71,367], [5], [3], [7], [19], [3], [5], [2,13,419,643], [3], [11], [7], [3],
    [2,2,3,727,809], [2,47,139,541], [3], [2,3,3,3,43,43,71], [5], [3], [17], [2,2,7,487,523],
    [3], [5], [2,3,3,619,643], [3], [7], [2,31,277,419], [3], [2,3,3,3,349,383],
    [2,2,7,7,7,11,479], [3], [2,31,337,347], [5], [3], [2,7,643,809], [37], [3], [5],
    [2,79,199,233], [3], [2,67,109,503], [2,19,227,853], [3], [11], [2,73,223,227], [3], [7],
    [5], [3], [2,2,19,163,601], [2,131,149,191], [3], [5], [7], [3], [2,2,3,59,103,103], [13],
    [3], [41], [2,2,53,157,227], [3], [2,2,53,103,347], [5], [3], [31], [11], [3], [5],
    [2,2,13,13,13,13,67], [3], [17], [47], [3], [2,2,31,79,787], [7], [3], [11], [5], [3],
    [2,53,109,673], [2,3,71,101,181], [3], [5], [2,23,197,863], [3], [2,17,389,593],
    [2,17,17,107,127], [3], [7], [53], [3], [29], [5], [3], [2,2,41,193,251], [7], [3], [5],
    [11], [3], [19], [2,73,179,307], [3], [2,2,3,3,397,563], [17], [3], [2,11,11,173,193], [5],
    [3], [7], [2,2,7,521,557], [3], [5], [2,43,239,397], [3], [2,11,29,101,127], [7], [3], [47],
    [19], [3], [13], [5], [3], [2,5,5,5,5,7,947], [43], [3], [5], [2,3,11,251,503], [3], [7],
    [11], [3], [2,2,37,83,683], [13], [3], [2,2,3,3,3,3,5,7,743], [5], [3], [2,2,3,89,89,89],
    [41], [3], [5], [2,2,7,461,659], [3], [23], [37], [3], [2,41,149,701], [29], [3], [7], [5],
    [3], [2,2,29,109,683], [17], [3], [5], [7], [3], [13], [2,3,17,127,673], [3],
    [2,101,109,397], [11], [3], [2,131,139,241], [5], [3], [2,2,67,131,251], [2,17,277,937],
    [3], [5], [13], [3], [11], [19], [3], [29], [7], [3], [41], [5], [3], [2,17,373,709],
    [2,37,281,433], [3], [5], [31], [3], [2,2,11,11,61,307], [23], [3], [7], [2,2,7,503,647],
    [3], [2,2,3,3,3,3,3,3,13,241], [5], [3], [13], [7], [3], [5], [2,2,3,3,3,5,5,5,683], [3],
    [2,2,113,113,181], [17], [3], [11]
  ] (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma pc_sq_3049 : pc_sq_from 4049 → pc_sq_from 3049 :=
  pc_sq_step [
    [2,101,139,331], [3], [43], [5], [3], [7], [2,2,43,107,509], [3], [5], [2,2,13,223,811],
    [3], [37], [7], [3], [17], [2,79,223,269], [3], [2,2,11,11,29,677], [5], [3],
    [2,2,59,83,487], [11], [3], [5], [19], [3], [7], [29], [3], [13], [2,3,5,29,29,383], [3],
    [11], [5], [3], [2,2,5,43,43,263], [2,2,13,271,691], [3], [5], [53], [3], [31], [13], [3],
    [2,71,79,877], [43], [3], [7], [5], [3], [47], [23], [3], [5], [7], [3], [29],
    [2,2,41,71,859], [3], [2,73,173,397], [2,29,29,47,127], [3], [19], [5], [3], [11],
    [2,7,19,73,521], [3], [5], [2,11,67,83,83], [3], [2,61,181,461], [31], [3], [23], [7], [3],
    [2,3,3,13,59,743], [5], [3], [2,2,11,13,41,439], [13], [3], [5], [2,3,11,211,743], [3],
    [2,23,443,509], [11], [3], [7], [2,89,157,373], [3], [53], [5], [3], [41], [7], [3], [5],
    [17], [3], [2,73,157,461], [2,2,53,139,359], [3], [2,5,5,5,59,719], [2,43,311,397], [3],
    [13], [5], [3], [7], [2,2,11,29,83,101], [3], [5], [29], [3], [17], [7], [3], [19], [11],
    [3], [37], [5], [3], [2,2,19,239,599], [2,97,233,241], [3], [5], [2,3,13,13,41,263], [3],
    [7], [2,37,257,577], [3], [31], [2,2,5,5,5,5,5,881], [3], [2,2,7,41,59,163], [5], [3],
    [2,3,47,101,389], [2,47,197,599], [3], [5], [47], [3], [13], [2,2,73,83,461], [3],
    [2,47,283,421], [17], [3], [7], [5], [3], [2,5,31,151,241], [2,2,3,43,43,509], [3], [5],
    [7], [3], [2,2,43,257,257], [2,2,41,223,311], [3], [11], [31], [3], [17], [5], [3],
    [2,2,47,103,593], [2,29,379,523], [3], [5], [43], [3], [19], [41], [3], [2,2,19,311,491],
    [7], [3], [2,2,7,13,13,23,107], [5], [3], [13], [11], [3], [5], [23], [3], [47],
    [2,47,163,769], [3], [7], [19], [3], [11], [5], [3], [2,2,13,13,73,241], [7], [3], [5],
    [2,2,67,109,409], [3], [2,2,43,179,389], [2,89,193,349], [3], [2,3,3,3,13,17,19,53],
    [2,47,131,977], [3], [23], [5], [3], [7], [59], [3], [5], [11], [3], [2,3,11,23,23,349],
    [7], [3], [13], [2,2,13,17,61,227], [3], [31], [5], [3], [11], [2,2,5,17,67,541], [3], [5],
    [2,2,23,257,523], [3], [7], [13], [3], [2,73,103,827], [2,2,3,3,5,263,263], [3],
    [2,2,5,17,17,17,127], [5], [3], [2,2,5,5,5,79,317], [2,2,3,23,53,857], [3], [5],
    [2,2,89,89,397], [3], [53], [11], [3], [2,2,37,127,673], [2,5,5,5,37,37,37], [3], [7], [5],
    [3], [43], [2,2,5,5,5,43,593], [3], [5], [7], [3], [2,17,557,677], [2,2,3,3,7,31,31,53],
    [3], [17], [37], [3], [2,31,43,47,103], [5], [3], [59], [13], [3], [5], [2,2,3,3,23,23,683],
    [3], [23], [2,2,3,3,13,79,353], [3], [2,103,173,367], [7], [3], [2,2,79,131,317], [5], [3],
    [19], [2,2,7,59,79,101], [3], [5], [2,149,199,223], [3], [11], [2,3,3,3,3,3,3,19,479], [3],
    [7], [41], [3], [13], [5], [3], [2,53,197,641], [7], [3], [5], [19], [3], [2,2,53,103,617],
    [2,2,11,317,967], [3], [2,83,107,761], [13], [3], [29], [5], [3], [7], [2,11,17,79,461],
    [3], [5], [2,2,31,263,419], [3], [2,2,11,409,761], [7], [3], [11], [2,2,59,167,349], [3],
    [47], [5], [3], [2,3,7,401,821], [61], [3], [5], [2,2,19,359,509], [3], [7],
    [2,2,23,199,761], [3], [37], [2,5,5,5,7,7,7,163], [3], [19], [5], [3], [23], [11], [3], [5],
    [13], [3], [2,2,109,163,199], [53], [3], [2,109,151,431], [2,2,23,317,487], [3], [7], [5],
    [3], [2,2,7,13,61,643], [19], [3], [5], [7], [3], [17], [2,2,41,229,383], [3],
    [2,2,5,839,859], [29], [3], [2,3,17,17,31,269], [5], [3], [13], [37], [3], [5], [11], [3],
    [2,3,3,3,3,251,359], [2,3,3,17,17,53,53], [3], [43], [7], [3], [2,2,83,151,293], [5], [3],
    [11], [23], [3], [5], [2,3,3,3,41,41,163], [3], [2,3,43,101,569], [2,53,163,859], [3], [7],
    [17], [3], [2,59,227,557], [5], [3], [53], [7], [3], [5], [2,11,37,37,499], [3],
    [2,2,47,173,463], [11], [3], [13], [2,43,193,911], [3], [17], [5], [3], [7], [47], [3], [5],
    [2,5,5,5,5,29,421], [3], [2,2,13,491,599], [7], [3], [2,3,7,521,701], [2,7,7,349,449], [3],
    [2,2,53,181,401], [5], [3], [2,2,23,227,739], [2,2,37,139,751], [3], [5], [31], [3], [7],
    [2,2,101,109,353], [3], [2,2,5,17,61,751], [11], [3], [59], [5], [3], [37], [17], [3], [5],
    [2,41,313,613], [3], [11], [29], [3], [41], [23], [3], [7], [5], [3], [2,5,59,59,457], [13],
    [3], [5], [7], [3], [2,2,13,347,887], [2,83,103,937], [3], [2,3,23,293,397], [19], [3],
    [2,2,7,29,79,251], [5], [3], [2,2,83,127,383], [2,2,83,181,269], [3], [5], [2,2,19,383,557],
    [3], [29], [37], [3], [11], [7], [3], [13], [5], [3]
  ] (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma pc_sq_4049 : pc_sq_from 5049 → pc_sq_from 4049 :=
  pc_sq_step [
    [2,5,53,157,197], [2,3,103,139,191], [3], [5], [2,17,37,103,127], [3], [31], [17], [3], [7],
    [13], [3], [2,23,23,61,257], [5], [3], [2,3,23,149,809], [7], [3], [5], [61], [3],
    [2,2,41,257,397], [2,2,149,157,179], [3], [17], [2,109,251,307], [3], [11], [5], [3], [7],
    [2,3,3,13,163,443], [3], [5], [23], [3], [13], [7], [3], [2,13,13,83,607], [2,67,311,409],
    [3], [2,137,157,397], [5], [3], [2,43,277,719], [41], [3], [5], [11], [3], [7],
    [2,2,3,17,137,617], [3], [2,2,7,7,181,487], [2,71,193,631], [3], [23], [5], [3], [11], [43],
    [3], [5], [2,2,11,449,883], [3], [37], [47], [3], [53], [59], [3], [7], [5], [3], [13],
    [2,5,37,103,463], [3], [5], [7], [3], [2,43,211,977], [11], [3], [2,2,3,11,367,367],
    [2,5,67,101,263], [3], [41], [5], [3], [2,47,223,853], [2,2,97,163,283], [3], [5], [19],
    [3], [2,23,23,23,739], [2,2,3,3,3,3,73,761], [3], [31], [7], [3], [2,7,7,7,41,643], [5],
    [3], [2,2,37,283,433], [2,2,7,7,7,101,131], [3], [5], [17], [3], [2,47,251,773],
    [2,181,211,239], [3], [7], [11], [3], [2,23,577,691], [5], [3], [2,2,5,7,7,7,7,383], [7],
    [3], [5], [2,61,337,449], [3], [11], [13], [3], [59], [31], [3], [19], [5], [3], [7], [29],
    [3], [5], [2,89,251,419], [3], [61], [7], [3], [2,2,3,79,83,239], [2,53,239,743], [3], [43],
    [5], [3], [2,2,3,3,3,23,23,331], [19], [3], [5], [2,2,3,7,7,13,13,191], [3], [7],
    [2,2,3,3,3,3,151,389], [3], [11], [17], [3], [2,2,137,139,251], [5], [3], [29], [13], [3],
    [5], [41], [3], [2,2,73,107,617], [23], [3], [2,2,7,7,7,73,193], [53], [3], [7], [5], [3],
    [2,89,137,797], [11], [3], [5], [7], [3], [2,3,103,103,307], [2,2,3,23,131,541], [3], [19],
    [43], [3], [11], [5], [3], [23], [2,5,37,137,389], [3], [5], [2,7,47,151,199], [3],
    [2,2,71,97,719], [61], [3], [2,2,3,3,701,787], [7], [3], [2,2,3,3,641,863], [5], [3], [41],
    [17], [3], [5], [11], [3], [2,19,23,103,223], [2,3,89,191,197], [3], [7], [67], [3],
    [2,89,149,761], [5], [3], [11], [7], [3], [5], [2,2,5,5,5,151,269], [3], [13],
    [2,2,11,467,991], [3], [2,2,3,3,3,3,79,797], [2,2,83,89,691], [3], [2,3,17,41,67,73], [5],
    [3], [7], [23], [3], [5], [13], [3], [19], [7], [3], [2,2,67,137,563], [2,2,79,233,281],
    [3], [29], [5], [3], [47], [2,2,23,331,683], [3], [5], [2,83,269,467], [3], [7], [17], [3],
    [23], [19], [3], [2,2,107,139,353], [5], [3], [13], [2,2,5,5,359,587], [3], [5],
    [2,2,7,7,17,17,373], [3], [43], [2,13,877,929], [3], [17], [11], [3], [7], [5], [3], [31],
    [2,47,383,593], [3], [5], [7], [3], [11], [41], [3], [2,2,113,199,239], [2,71,277,547], [3],
    [2,2,13,457,907], [5], [3], [2,2,89,101,601], [2,53,211,967], [3], [5], [2,17,719,887], [3],
    [59], [2,7,53,83,353], [3], [13], [7], [3], [2,31,397,887], [5], [3], [2,2,47,173,673],
    [31], [3], [5], [43], [3], [2,2,5,17,163,397], [13], [3], [7], [37], [3], [2,179,223,277],
    [5], [3], [17], [7], [3], [5], [53], [3], [2,3,3,3,563,733], [2,2,7,7,19,53,113], [3], [29],
    [2,2,7,37,113,191], [3], [2,3,59,151,419], [5], [3], [7], [11], [3], [5], [47], [3],
    [2,73,331,467], [7], [3], [67], [2,61,313,593], [3], [11], [5], [3], [19], [13], [3], [5],
    [17], [3], [7], [2,2,3,3,3,3,227,311], [3], [2,107,151,709], [2,17,769,877], [3],
    [2,2,3,3,67,89,107], [5], [3], [2,2,5,5,11,11,11,173], [2,2,3,43,59,757], [3], [5], [11],
    [3], [17], [2,5,43,61,883], [3], [2,79,359,409], [61], [3], [7], [5], [3], [11],
    [2,3,3,3,601,719], [3], [5], [7], [3], [47], [29], [3], [37], [13], [3], [23], [5], [3],
    [43], [2,5,7,43,47,167], [3], [5], [31], [3], [2,2,73,137,593], [11], [3],
    [2,2,5,11,11,31,317], [7], [3], [19], [5], [3], [2,2,101,149,397], [67], [3], [5], [59],
    [3], [13], [2,2,13,13,31,31,37], [3], [7], [2,2,5,5,479,503], [3], [17], [5], [3],
    [2,2,131,137,337], [7], [3], [5], [13], [3], [2,7,7,359,691], [2,3,3,3,3,5,7,7,613], [3],
    [2,2,13,661,709], [11], [3], [2,3,113,137,263], [5], [3], [7], [2,89,157,877], [3], [5],
    [2,2,19,29,71,157], [3], [11], [7], [3], [2,2,79,251,311], [2,7,61,137,211], [3],
    [2,107,227,509], [5], [3], [13], [17], [3], [5], [2,3,3,5,13,53,401], [3], [7],
    [2,41,449,677], [3], [19], [2,71,251,701], [3], [2,199,227,277], [5], [3], [2,29,617,701],
    [2,73,373,461], [3], [5], [29], [3], [2,53,401,593], [2,2,53,257,463], [3], [11], [47], [3],
    [7], [5], [3], [2,2,3,53,179,223], [71], [3], [5], [7]
  ] (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma pc_sq_5049 : pc_sq_from 6049 → pc_sq_from 5049 :=
  pc_sq_step [
    [3], [2,2,11,691,839], [31], [3], [13], [2,2,3,113,113,167], [3], [61], [5], [3], [37],
    [11], [3], [5], [2,5,97,163,163], [3], [2,3,41,317,331], [13], [3], [2,3,13,409,811], [7],
    [3], [11], [5], [3], [2,2,41,293,541], [2,2,5,73,103,173], [3], [5], [2,2,5,31,137,307],
    [3], [19], [2,2,79,181,457], [3], [7], [2,2,3,3,3,3,3,3,3,5,599], [3], [47], [5], [3], [23],
    [7], [3], [5], [11], [3], [53], [37], [3], [2,179,241,307], [19], [3], [2,11,61,73,271],
    [5], [3], [7], [13], [3], [5], [2,2,5,19,199,353], [3], [2,11,43,59,479], [7], [3], [31],
    [2,2,3,13,353,487], [3], [71], [5], [3], [2,3,5,47,61,313], [29], [3], [5],
    [2,11,17,103,701], [3], [7], [11], [3], [41], [2,2,59,139,827], [3], [13], [5], [3], [17],
    [23], [3], [5], [2,29,29,109,149], [3], [2,3,3,101,101,149], [2,7,17,17,67,101], [3],
    [2,19,29,149,167], [13], [3], [7], [5], [3], [29], [59], [3], [5], [7], [3],
    [2,2,13,19,37,757], [19], [3], [23], [11], [3], [2,3,79,223,263], [5], [3],
    [2,2,3,47,127,389], [2,3,13,13,107,257], [3], [5], [17], [3], [11], [67], [3],
    [2,23,37,53,311], [7], [3], [2,2,3,11,277,769], [5], [3], [2,3,7,673,997], [47], [3], [5],
    [13], [3], [17], [2,2,7,13,223,349], [3], [7], [73], [3], [2,2,71,223,449], [5], [3], [19],
    [7], [3], [5], [2,2,47,383,397], [3], [2,97,173,853], [53], [3], [11], [23], [3], [31], [5],
    [3], [7], [41], [3], [5], [19], [3], [2,2,29,31,83,97], [7], [3], [2,2,89,149,547], [17],
    [3], [2,2,97,149,503], [5], [3], [2,11,17,149,523], [11], [3], [5], [2,2,5,41,43,829], [3],
    [7], [2,2,11,809,823], [3], [2,5,23,199,641], [2,2,7,19,229,241], [3], [11], [5], [3], [61],
    [2,3,59,227,367], [3], [5], [2,2,3,7,7,7,43,167], [3], [2,2,3,17,373,389], [2,37,613,653],
    [3], [13], [2,3,3,3,3,3,3,3,11,617], [3], [7], [5], [3], [53], [43], [3], [5], [7], [3],
    [2,3,3,5,5,5,47,283], [13], [3], [2,179,199,421], [2,5,5,11,11,11,11,41], [3],
    [2,2,19,409,967], [5], [3], [11], [17], [3], [5], [23], [3], [2,2,17,29,67,229],
    [2,2,11,11,11,11,11,47], [3], [2,11,31,173,257], [7], [3], [37], [5], [3], [2,3,19,311,859],
    [2,3,3,37,67,683], [3], [5], [2,43,439,809], [3], [2,13,43,109,251], [11], [3], [7], [29],
    [3], [23], [5], [3], [31], [7], [3], [5], [2,3,13,31,113,113], [3], [67], [2,7,79,101,277],
    [3], [19], [2,167,263,353], [3], [2,197,269,293], [5], [3], [7], [2,97,229,701], [3], [5],
    [37], [3], [2,19,19,73,593], [7], [3], [29], [11], [3], [13], [5], [3], [71], [31], [3],
    [5], [41], [3], [7], [2,3,11,29,83,199], [3], [17], [13], [3], [43], [5], [3],
    [2,7,11,431,479], [2,73,359,607], [3], [5], [2,107,383,389], [3], [2,5,7,491,929],
    [2,3,5,5,293,727], [3], [2,2,17,31,43,353], [2,29,743,743], [3], [7], [5], [3],
    [2,2,17,521,907], [53], [3], [5], [7], [3], [13], [2,2,43,197,953], [3], [11],
    [2,2,157,227,227], [3], [2,3,3,17,137,773], [5], [3], [41], [2,47,523,661], [3], [5], [13],
    [3], [2,167,251,389], [29], [3], [2,47,509,683], [7], [3], [59], [5], [3], [17], [11], [3],
    [5], [2,2,29,367,773], [3], [2,2,17,17,29,983], [2,2,13,47,103,131], [3], [7],
    [2,127,281,463], [3], [11], [5], [3], [13], [7], [3], [5], [73], [3], [29], [23], [3], [53],
    [2,2,3,3,3,3,3,3,3,11,347], [3], [2,41,409,997], [5], [3], [7], [2,73,241,953], [3], [5],
    [11], [3], [2,127,139,953], [7], [3], [2,3,53,229,463], [37], [3], [2,2,101,241,347], [5],
    [3], [11], [2,83,409,499], [3], [5], [2,13,53,71,347], [3], [7], [19], [3], [13],
    [2,2,3,3,13,13,13,431], [3], [2,2,97,97,907], [5], [3], [2,101,313,541],
    [2,2,11,11,197,359], [3], [5], [2,29,769,769], [3], [2,5,131,157,167], [11], [3],
    [2,2,11,23,71,479], [2,2,17,571,887], [3], [7], [5], [3], [2,23,41,73,251],
    [2,5,5,5,5,5,11,503], [3], [5], [7], [3], [43], [71], [3], [2,2,89,101,967], [17], [3],
    [2,2,3,37,131,599], [5], [3], [19], [23], [3], [5], [61], [3], [31], [2,2,5,5,17,47,439],
    [3], [2,2,3,3,41,53,449], [7], [3], [17], [5], [3], [2,2,43,379,541], [13], [3], [5], [19],
    [3], [11], [2,2,7,7,293,617], [3], [7], [59], [3], [67], [5], [3], [47], [7], [3], [5],
    [43], [3], [2,2,73,347,353], [31], [3], [2,17,31,37,919], [53], [3], [13], [5], [3], [7],
    [17], [3], [5], [2,2,13,13,19,53,53], [3], [2,2,13,31,73,307], [7], [3], [11], [13], [3],
    [19], [5], [3], [2,2,3,3,3,487,691], [37], [3], [5], [2,2,23,431,919], [3], [7],
    [2,199,199,461], [3], [2,2,167,229,239]
  ] (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma pc_sq_6049 : pc_sq_from 7049 → pc_sq_from 6049 :=
  pc_sq_step [
    [23], [3], [2,127,233,619], [5], [3], [73], [11], [3], [5], [2,109,401,421], [3], [13],
    [2,19,29,109,307], [3], [59], [2,71,367,709], [3], [7], [5], [3], [2,2,7,7,7,41,659],
    [2,79,383,613], [3], [5], [7], [3], [2,2,103,103,877], [17], [3], [31], [41], [3],
    [2,2,17,59,67,139], [5], [3], [29], [2,2,5,13,149,967], [3], [5], [11], [3], [2,83,373,607],
    [2,7,31,193,449], [3], [17], [7], [3], [2,2,61,239,647], [5], [3], [11], [2,3,11,19,97,311],
    [3], [5], [47], [3], [61], [2,5,59,191,337], [3], [7], [31], [3], [2,5,71,103,521], [5],
    [3], [37], [7], [3], [5], [23], [3], [41], [11], [3], [2,29,29,37,617], [2,223,277,311],
    [3], [2,101,227,839], [5], [3], [7], [2,2,107,227,397], [3], [5], [2,2,3,3,3,3,3,3,29,457],
    [3], [2,2,3,73,163,271], [7], [3], [13], [2,2,5,7,487,569], [3], [23], [5], [3], [17], [79],
    [3], [5], [2,29,41,61,269], [3], [7], [13], [3], [2,2,7,7,7,103,277], [11], [3],
    [2,7,23,349,349], [5], [3], [2,2,5,5,11,139,257], [2,3,3,3,31,83,283], [3], [5],
    [2,2,29,479,709], [3], [11], [61], [3], [2,2,79,181,691], [19], [3], [7], [5], [3],
    [2,11,19,107,887], [2,2,191,223,233], [3], [5], [7], [3], [2,5,53,227,331], [59], [3],
    [2,2,3,97,151,227], [71], [3], [2,2,3,79,149,283], [5], [3], [2,13,67,83,277], [13], [3],
    [5], [2,2,3,3,3,3,3,101,409], [3], [17], [2,23,71,109,113], [3], [11], [7], [3],
    [2,2,7,7,7,67,439], [5], [3], [2,2,43,313,751], [2,2,3,3,3,521,719], [3], [5],
    [2,2,3,7,499,967], [3], [23], [2,3,3,3,5,11,11,11,113], [3], [7], [2,3,107,127,499], [3],
    [13], [5], [3], [2,149,151,907], [7], [3], [5], [2,71,467,617], [3], [37], [19], [3], [43],
    [13], [3], [11], [5], [3], [7], [2,2,3,3,3,3,3,3,67,211], [3], [5], [2,7,13,257,883], [3],
    [59], [7], [3], [41], [47], [3], [17], [5], [3], [2,103,337,599], [2,23,23,67,587], [3],
    [5], [11], [3], [7], [23], [3], [29], [2,3,3,3,23,59,571], [3], [2,2,41,467,547], [5], [3],
    [11], [2,2,5,5,461,911], [3], [5], [13], [3], [2,2,3,3,5,283,827], [43], [3], [73], [67],
    [3], [7], [5], [3], [23], [17], [3], [5], [7], [3], [2,3,7,7,17,47,181], [11], [3], [61],
    [2,7,79,89,433], [3], [47], [5], [3], [13], [31], [3], [5], [2,2,3,53,79,853], [3],
    [2,2,5,47,191,239], [2,199,233,463], [3], [79], [7], [3], [2,37,53,79,139], [5], [3],
    [2,13,31,199,269], [2,2,79,317,431], [3], [5], [2,3,11,29,59,383], [3], [2,2,97,233,479],
    [29], [3], [7], [11], [3], [19], [5], [3], [2,2,5,23,103,919], [7], [3], [5],
    [2,229,233,409], [3], [11], [17], [3], [13], [2,2,3,5,5,151,967], [3], [37], [5], [3], [7],
    [19], [3], [5], [2,127,317,547], [3], [29], [7], [3], [17], [61], [3], [2,2,113,179,547],
    [5], [3], [2,2,23,23,23,911], [2,2,5,7,7,7,29,223], [3], [5], [59], [3], [7],
    [2,5,5,53,53,317], [3], [11], [2,3,67,181,613], [3], [41], [5], [3], [2,2,7,11,337,431],
    [2,5,67,71,941], [3], [5], [37], [3], [2,113,257,773], [2,2,17,31,101,211], [3], [19],
    [2,2,3,31,311,389], [3], [7], [5], [3], [2,17,47,47,601], [11], [3], [5], [7], [3], [53],
    [2,2,5,59,107,359], [3], [2,127,373,479], [23], [3], [11], [5], [3], [17], [43], [3], [5],
    [29], [3], [2,2,73,193,811], [2,2,71,283,569], [3], [67], [7], [3], [13], [5], [3],
    [2,3,43,313,569], [2,2,3,3,29,47,937], [3], [5], [11], [3], [2,2,7,7,23,53,193],
    [2,2,3,139,139,199], [3], [7], [13], [3], [2,3,5,5,5,11,71,79], [5], [3], [11], [7], [3],
    [5], [17], [3], [19], [2,7,43,167,463], [3], [2,2,3,3,11,137,859], [2,73,521,613], [3],
    [2,3,79,149,661], [5], [3], [7], [2,2,79,373,397], [3], [5], [41], [3], [13], [7], [3],
    [2,2,7,53,79,401], [19], [3], [2,11,13,13,53,239], [5], [3], [2,2,3,3,5,349,751],
    [2,7,127,139,191], [3], [5], [13], [3], [7], [2,3,97,199,409], [3], [71], [83], [3], [61],
    [5], [3], [2,2,3,3,7,13,73,199], [67], [3], [5], [2,2,47,487,521], [3], [2,2,17,17,109,379],
    [31], [3], [2,3,59,337,401], [11], [3], [7], [5], [3], [13], [29], [3], [5], [7], [3], [11],
    [53], [3], [2,2,11,11,179,557], [2,2,3,7,23,67,373], [3], [17], [5], [3],
    [2,2,3,3,3,3,17,59,149], [2,2,157,179,431], [3], [5], [2,2,109,157,709], [3],
    [2,2,3,13,13,13,19,97], [19], [3], [2,2,3,109,127,293], [7], [3], [2,13,31,241,251], [5],
    [3], [29], [2,2,29,43,97,101], [3], [5], [2,2,127,173,557], [3], [2,2,7,31,131,431], [47],
    [3], [7], [43], [3], [2,3,5,5,5,173,379], [5], [3], [2,3,107,277,277], [7], [3], [5],
    [2,2,3,29,337,421], [3], [79], [13], [3], [31], [2,3,3,3,3,7,7,79,79], [3],
    [2,2,5,7,23,73,211], [5], [3]
  ] (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma pc_sq_7049 : pc_sq_from 8049 → pc_sq_from 7049 :=
  pc_sq_step [
    [7], [11], [3], [5], [2,2,11,13,263,331], [3], [23], [7], [3], [37], [2,179,233,599], [3],
    [11], [5], [3], [2,2,3,3,109,113,113], [73], [3], [5], [19], [3], [7], [41], [3], [47],
    [31], [3], [2,5,71,227,313], [5], [3], [2,2,7,11,191,859], [13], [3], [5], [11], [3],
    [2,3,37,353,647], [17], [3], [2,13,29,193,349], [2,7,7,31,43,389], [3], [7], [5], [3], [11],
    [37], [3], [5], [7], [3], [2,2,7,17,163,659], [23], [3], [17], [2,149,359,479], [3], [13],
    [5], [3], [67], [71], [3], [5], [2,2,11,29,181,223], [3], [43], [11], [3],
    [2,11,13,13,29,479], [7], [3], [2,2,3,13,401,827], [5], [3], [23], [19], [3], [5],
    [2,7,11,563,599], [3], [2,3,5,5,5,181,383], [2,2,3,3,5,37,73,107], [3], [7],
    [2,2,5,11,433,547], [3], [31], [5], [3], [2,3,61,367,389], [7], [3], [5], [2,5,61,293,293],
    [3], [13], [2,2,101,157,827], [3], [2,2,7,31,101,599], [11], [3], [2,89,461,641], [5], [3],
    [7], [53], [3], [5], [13], [3], [11], [7], [3], [19], [29], [3], [2,13,23,131,677], [5],
    [3], [37], [23], [3], [5], [2,127,239,877], [3], [7], [67], [3], [2,2,3,7,37,89,193],
    [2,5,13,641,641], [3], [71], [5], [3], [13], [2,83,449,719], [3], [5], [17], [3],
    [2,7,37,227,457], [2,2,3,3,41,73,499], [3], [11], [41], [3], [7], [5], [3],
    [2,2,3,19,239,991], [2,3,3,103,151,193], [3], [5], [7], [3], [17], [37], [3], [53],
    [2,2,47,337,857], [3], [73], [5], [3], [47], [11], [3], [5], [83], [3], [19],
    [2,2,3,3,19,109,733], [3], [13], [7], [3], [11], [5], [3], [31], [2,2,167,229,359], [3],
    [5], [2,137,367,547], [3], [41], [13], [3], [7], [17], [3], [2,149,197,941], [5], [3], [43],
    [7], [3], [5], [11], [3], [2,41,53,53,241], [29], [3], [2,3,3,5,5,7,19,929],
    [2,2,67,251,827], [3], [17], [5], [3], [7], [31], [3], [5], [2,2,5,5,53,53,199], [3],
    [2,167,239,701], [7], [3], [2,2,79,193,919], [2,2,47,313,953], [3], [59], [5], [3],
    [2,2,97,313,463], [13], [3], [5], [2,17,61,101,269], [3], [7], [11], [3], [2,2,31,457,997],
    [73], [3], [2,3,7,7,7,31,887], [5], [3], [2,131,227,953], [17], [3], [5], [2,13,59,61,607],
    [3], [2,2,11,41,43,733], [19], [3], [2,2,11,31,43,971], [2,5,19,499,601], [3], [7], [5],
    [3], [2,13,31,73,971], [2,2,29,571,863], [3], [5], [7], [3], [67], [2,5,23,283,881], [3],
    [2,2,41,541,647], [11], [3], [2,11,29,227,397], [5], [3], [2,2,97,193,769],
    [2,3,5,41,139,337], [3], [5], [71], [3], [11], [2,2,53,337,809], [3], [2,2,3,5,37,67,389],
    [7], [3], [23], [5], [3], [19], [2,2,67,337,643], [3], [5], [29], [3], [13], [17], [3], [7],
    [2,3,5,5,541,719], [3], [2,2,5,7,13,67,479], [5], [3], [2,163,311,577], [7], [3], [5], [13],
    [3], [47], [79], [3], [11], [2,2,113,281,463], [3], [2,2,5,101,151,193], [5], [3], [7],
    [2,5,79,89,839], [3], [5], [2,2,5,7,23,59,311], [3], [2,5,11,23,97,241], [7], [3], [43],
    [2,3,5,61,139,233], [3], [2,2,5,43,149,463], [5], [3], [13], [11], [3], [5],
    [2,3,3,11,31,89,109], [3], [7], [2,71,457,919], [3], [2,2,5,23,233,557], [59], [3], [11],
    [5], [3], [71], [2,3,3,61,197,277], [3], [5], [61], [3], [23], [2,5,73,281,293], [3],
    [2,3,163,227,271], [2,139,293,739], [3], [7], [5], [3], [17], [19], [3], [5], [7], [3],
    [31], [43], [3], [13], [2,7,59,271,271], [3], [2,167,281,647], [5], [3], [11], [29], [3],
    [5], [37], [3], [73], [13], [3], [2,3,3,11,19,109,149], [7], [3], [2,3,53,337,571], [5],
    [3], [2,2,13,61,139,139], [41], [3], [5], [17], [3], [2,283,313,347], [11], [3], [7], [47],
    [3], [2,3,3,79,103,421], [5], [3], [29], [7], [3], [5], [2,7,73,151,401], [3], [17],
    [2,2,3,3,3,3,233,821], [3], [2,3,3,19,283,641], [2,2,19,857,953], [3], [2,17,29,29,41,53],
    [5], [3], [7], [13], [3], [5], [53], [3], [2,2,83,229,821], [7], [3], [2,3,89,167,701],
    [11], [3], [41], [5], [3], [2,2,19,19,173,251], [89], [3], [5], [2,13,19,193,659], [3], [7],
    [2,3,47,227,983], [3], [2,2,5,29,223,487], [17], [3], [13], [5], [3], [2,5,5,17,239,311],
    [2,7,89,97,523], [3], [5], [73], [3], [19], [2,2,5,23,337,409], [3], [31], [13], [3], [7],
    [5], [3], [79], [23], [3], [5], [7], [3], [61], [2,3,3,79,167,269], [3], [11], [19], [3],
    [53], [5], [3], [2,17,19,101,983], [2,3,11,11,13,13,523], [3], [5], [2,2,3,3,13,353,389],
    [3], [13], [71], [3], [23], [7], [3], [29], [5], [3], [2,7,7,773,853], [11], [3], [5], [13]
  ] (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma pc_sq_8049 : pc_sq_from 9049 → pc_sq_from 8049 :=
  pc_sq_step [
    [3], [83], [2,2,5,5,11,11,23,233], [3], [7], [2,2,7,7,421,787], [3], [11], [5], [3],
    [2,89,487,751], [7], [3], [5], [41], [3], [2,2,59,337,821], [59], [3], [2,3,131,271,307],
    [2,2,137,277,431], [3], [2,23,43,113,293], [5], [3], [7], [2,3,19,37,47,331], [3], [5],
    [11], [3], [2,3,5,5,5,229,383], [7], [3], [2,2,3,73,157,479], [23], [3], [2,3,139,239,331],
    [5], [3], [11], [47], [3], [5], [79], [3], [7], [17], [3], [2,3,3,3,47,79,331], [29], [3],
    [31], [5], [3], [41], [2,3,43,359,719], [3], [5], [2,3,103,311,347], [3],
    [2,2,5,109,113,271], [11], [3], [13], [2,2,3,47,233,509], [3], [7], [5], [3], [19],
    [2,2,17,19,137,379], [3], [5], [7], [3], [59], [13], [3], [29], [2,107,461,683], [3], [43],
    [5], [3], [2,53,643,991], [2,2,3,7,43,53,353], [3], [5], [19], [3], [2,2,157,269,401],
    [2,263,269,479], [3], [2,2,3,23,271,907], [7], [3], [2,2,7,89,137,199], [5], [3], [73],
    [37], [3], [5], [23], [3], [11], [2,2,7,67,151,241], [3], [7], [2,2,53,521,619], [3],
    [2,5,43,167,953], [5], [3], [17], [7], [3], [5], [2,5,5,13,149,709], [3],
    [2,3,3,107,127,281], [2,2,3,5,13,131,673], [3], [2,2,3,17,569,593], [43], [3], [19], [5],
    [3], [7], [2,5,53,151,863], [3], [5], [2,29,61,113,173], [3], [53], [7], [3], [11],
    [2,2,3,5,19,71,857], [3], [13], [5], [3], [31], [19], [3], [5], [17], [3], [7],
    [2,13,103,109,239], [3], [61], [13], [3], [2,2,131,317,421], [5], [3], [2,2,13,17,227,349],
    [11], [3], [5], [2,167,421,499], [3], [17], [83], [3], [2,2,5,5,5,163,863],
    [2,3,139,139,607], [3], [7], [5], [3], [37], [31], [3], [5], [7], [3], [13], [47], [3],
    [19], [2,79,617,727], [3], [2,127,367,761], [5], [3], [2,2,173,251,409], [2,2,59,457,659],
    [3], [5], [11], [3], [23], [2,3,3,7,7,211,383], [3], [2,2,7,23,139,797], [7], [3], [79],
    [5], [3], [11], [2,3,3,47,211,401], [3], [5], [2,2,97,239,773], [3], [43], [37], [3], [7],
    [61], [3], [17], [5], [3], [13], [7], [3], [5], [29], [3], [2,5,11,13,13,13,13,23], [11],
    [3], [47], [67], [3], [2,2,3,3,3,691,971], [5], [3], [7], [2,2,5,11,331,997], [3], [5],
    [2,2,13,47,151,197], [3], [19], [7], [3], [2,2,29,643,977], [2,7,13,509,787], [3],
    [2,3,107,197,577], [5], [3], [83], [17], [3], [5], [43], [3], [7], [2,2,23,43,43,431], [3],
    [13], [11], [3], [2,3,5,5,691,709], [5], [3], [23], [2,103,419,853], [3], [5], [31], [3],
    [11], [13], [3], [2,2,7,7,11,151,227], [2,3,71,197,881], [3], [7], [5], [3],
    [2,5,11,719,937], [79], [3], [5], [7], [3], [37], [2,2,23,31,131,199], [3],
    [2,2,137,229,593], [2,2,107,197,883], [3], [89], [5], [3], [53], [2,2,29,751,857], [3], [5],
    [2,2,137,227,601], [3], [41], [17], [3], [11], [7], [3], [2,163,383,601], [5], [3],
    [2,191,229,859], [13], [3], [5], [2,2,5,47,283,283], [3], [2,2,7,11,349,701], [19], [3],
    [7], [2,11,19,313,577], [3], [2,2,3,3,5,7,7,13,659], [5], [3], [2,2,19,19,61,859], [7], [3],
    [5], [2,17,19,271,433], [3], [31], [2,2,3,19,577,577], [3], [23], [2,3,3,83,83,613], [3],
    [11], [5], [3], [7], [2,2,5,103,163,227], [3], [5], [2,2,3,67,139,683], [3],
    [2,2,157,239,509], [7], [3], [2,2,3,3,3,3,13,41,443], [13], [3], [2,7,31,199,887], [5], [3],
    [19], [2,17,29,277,281], [3], [5], [11], [3], [7], [31], [3], [67], [2,2,5,23,233,719], [3],
    [2,3,3,3,3,3,7,7,41,79], [5], [3], [11], [59], [3], [5], [19], [3], [13],
    [2,3,7,13,191,743], [3], [2,11,13,373,727], [23], [3], [7], [5], [3], [2,3,19,37,103,179],
    [2,2,17,17,17,37,107], [3], [5], [7], [3], [2,5,47,251,661], [11], [3], [2,2,3,3,59,97,379],
    [2,3,61,461,463], [3], [37], [5], [3], [2,2,3,3,3,5,5,47,617], [53], [3], [5], [17], [3],
    [2,3,3,13,31,79,137], [2,2,101,433,449], [3], [2,2,11,23,131,593], [7], [3], [19], [5], [3],
    [13], [83], [3], [5], [2,2,5,41,193,499], [3], [17], [2,2,5,127,163,191], [3], [7], [11],
    [3], [29], [5], [3], [59], [7], [3], [5], [37], [3], [11], [2,107,601,619], [3], [79],
    [2,109,503,727], [3], [2,5,29,503,547], [5], [3], [7], [2,2,3,3,17,211,619], [3], [5], [23],
    [3], [2,5,5,17,307,307], [7], [3], [13], [17], [3], [2,127,521,607], [5], [3],
    [2,2,13,23,109,617], [2,2,5,19,421,503], [3], [5], [47], [3], [7], [13], [3], [11], [89],
    [3], [17], [5], [3], [2,31,67,101,193], [2,2,5,71,89,641], [3], [5], [2,3,5,11,401,613],
    [3], [2,11,61,101,599], [2,2,3,3,23,263,373], [3], [71], [29], [3], [7], [5], [3],
    [2,2,41,643,773], [11], [3], [5], [7], [3], [2,2,3,41,271,613], [2,11,13,43,61,109], [3],
    [83]
  ] (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma pc_sq_9049 : pc_sq_from 10049 → pc_sq_from 9049 :=
  pc_sq_step [
    [2,2,23,37,67,359], [3], [11], [5], [3], [2,2,7,17,31,67,83], [13], [3], [5],
    [2,2,13,13,277,439], [3], [47], [43], [3], [29], [7], [3], [31], [5], [3], [61],
    [2,191,227,953], [3], [5], [11], [3], [19], [2,2,31,691,967], [3], [7], [2,29,41,139,251],
    [3], [13], [5], [3], [11], [7], [3], [5], [2,3,3,59,107,733], [3], [23],
    [2,2,3,3,11,11,41,467], [3], [2,3,29,29,71,233], [13], [3], [41], [5], [3], [7],
    [2,2,17,17,113,641], [3], [5], [2,2,3,53,241,547], [3], [2,5,5,5,5,11,17,359], [7], [3],
    [89], [53], [3], [2,2,3,67,227,461], [5], [3], [67], [2,7,17,17,37,563], [3], [5],
    [2,19,37,193,311], [3], [7], [29], [3], [17], [2,2,61,577,601], [3], [2,109,479,811], [5],
    [3], [2,2,89,313,761], [61], [3], [5], [13], [3], [2,3,5,13,277,787], [23], [3],
    [2,3,83,199,859], [11], [3], [7], [5], [3], [2,2,11,37,103,509], [2,3,3,3,89,109,163], [3],
    [5], [7], [3], [11], [19], [3], [2,23,41,181,251], [47], [3], [59], [5], [3], [13], [73],
    [3], [5], [2,31,71,113,173], [3], [2,2,5,53,193,421], [2,2,193,239,467], [3], [37], [7],
    [3], [2,181,263,907], [5], [3], [17], [71], [3], [5], [41], [3], [2,2,233,281,331], [67],
    [3], [7], [2,2,73,347,857], [3], [2,2,37,37,59,269], [5], [3], [19], [7], [3], [5],
    [2,2,11,13,13,19,617], [3], [2,191,353,647], [2,2,17,37,113,307], [3], [13],
    [2,5,53,269,613], [3], [47], [5], [3], [7], [11], [3], [5], [17], [3], [2,11,17,383,613],
    [7], [3], [2,3,5,37,103,769], [83], [3], [11], [5], [3], [41], [2,2,7,29,131,829], [3], [5],
    [2,2,11,61,67,491], [3], [7], [2,2,17,29,107,419], [3], [23], [97], [3],
    [2,3,3,5,19,197,263], [5], [3], [2,2,5,41,251,431], [2,3,173,193,443], [3], [5], [11], [3],
    [2,3,127,127,919], [2,2,3,23,479,673], [3], [2,5,19,37,53,239], [2,211,379,557], [3], [7],
    [5], [3], [11], [13], [3], [5], [7], [3], [2,2,13,19,157,577], [2,2,29,29,43,619], [3],
    [2,3,3,3,3,3,3,5,19,647], [17], [3], [2,179,263,953], [5], [3], [2,151,521,571], [19], [3],
    [5], [53], [3], [2,2,19,53,59,379], [11], [3], [2,2,5,7,29,97,229], [7], [3], [13], [5],
    [3], [37], [2,5,13,13,13,23,179], [3], [5], [31], [3], [2,2,59,433,887], [89], [3], [7],
    [13], [3], [2,2,17,101,101,131], [5], [3], [2,103,443,997], [7], [3], [5],
    [2,3,3,3,47,149,241], [3], [2,11,53,137,571], [41], [3], [19], [11], [3], [73], [5], [3],
    [7], [17], [3], [5], [61], [3], [11], [7], [3], [2,2,7,31,239,443], [43], [3], [53], [5],
    [3], [29], [2,2,3,3,3,3,13,79,277], [3], [5], [13], [3], [7], [2,37,43,71,409], [3], [59],
    [2,13,103,179,193], [3], [2,2,5,59,131,599], [5], [3], [2,263,337,523], [2,2,13,47,137,277],
    [3], [5], [23], [3], [31], [2,2,3,3,3,3,347,827], [3], [11], [2,2,3,79,283,347], [3], [7],
    [5], [3], [13], [2,3,5,5,5,5,41,607], [3], [5], [7], [3], [19], [17], [3], [2,3,73,313,683],
    [2,5,47,241,827], [3], [23], [5], [3], [2,3,37,547,773], [11], [3], [5], [2,13,41,193,457],
    [3], [89], [31], [3], [17], [7], [3], [11], [5], [3], [2,3,5,5,5,5,89,283],
    [2,3,7,47,151,317], [3], [5], [71], [3], [37], [2,2,3,3,3,3,3,19,23,223], [3], [7],
    [2,3,3,3,3,3,13,17,883], [3], [2,5,181,229,229], [5], [3], [2,2,3,3,59,101,443], [7], [3],
    [5], [11], [3], [43], [13], [3], [2,2,113,281,751], [2,7,43,293,541], [3], [29], [5], [3],
    [7], [2,2,13,43,179,239], [3], [5], [2,2,151,257,617], [3], [2,2,3,3,3,3,19,23,677], [7],
    [3], [97], [41], [3], [2,2,3,29,419,659], [5], [3], [17], [2,139,461,751], [3], [5],
    [2,2,13,23,197,409], [3], [7], [11], [3], [31], [2,2,3,3,3,3,3,23,29,149], [3],
    [2,2,3,3,19,281,503], [5], [3], [2,2,3,23,467,751], [13], [3], [5], [43], [3],
    [2,2,7,43,83,971], [59], [3], [2,7,101,127,541], [2,17,17,181,929], [3], [7], [5], [3],
    [71], [2,2,3,3,47,71,811], [3], [5], [7], [3], [41], [2,23,47,199,227], [3],
    [2,3,3,43,293,431], [11], [3], [13], [5], [3], [19], [2,2,3,5,5,5,101,647], [3], [5],
    [2,7,7,11,13,47,149], [3], [11], [23], [3], [47], [7], [3], [2,2,109,241,937], [5], [3],
    [2,3,67,379,647], [2,2,73,457,739], [3], [5], [19], [3], [2,3,3,3,3,11,11,71,71], [61], [3],
    [7], [2,2,11,11,17,23,523], [3], [37], [5], [3], [23], [7], [3], [5], [2,2,103,353,683],
    [3], [13], [2,83,617,971], [3], [11], [17], [3], [67], [5], [3], [7], [97], [3], [5], [13],
    [3], [73], [7], [3], [2,223,461,487], [2,199,293,859], [3], [17], [5], [3], [43], [11], [3],
    [5], [37], [3], [7], [79], [3], [2,2,67,409,919], [2,157,487,659], [3], [11], [5], [3]
  ] (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma pc_sq_10049 : pc_sq_from 11049 → pc_sq_from 10049 :=
  pc_sq_step [
    [13], [19], [3], [5], [89], [3], [2,7,113,137,467], [29], [3], [2,2,7,41,103,857],
    [2,2,5,29,277,631], [3], [7], [5], [3], [2,2,181,307,457], [17], [3], [5], [7], [3],
    [2,2,3,3,41,101,683], [2,7,47,283,547], [3], [23], [2,2,127,367,547], [3],
    [2,2,3,29,313,937], [5], [3], [11], [2,7,23,523,607], [3], [5], [67], [3], [29], [53], [3],
    [13], [7], [3], [2,2,7,43,269,317], [5], [3], [2,2,5,31,317,523], [2,3,3,3,13,37,37,107],
    [3], [5], [73], [3], [2,2,3,3,3,3,3,7,19,797], [11], [3], [7], [2,2,13,19,149,701], [3],
    [2,2,167,349,443], [5], [3], [2,2,31,31,37,727], [7], [3], [5], [2,31,61,139,197], [3],
    [2,337,367,419], [17], [3], [61], [23], [3], [2,2,61,541,787], [5], [3], [7], [101], [3],
    [5], [59], [3], [2,3,3,67,137,631], [7], [3], [17], [11], [3], [2,2,3,3,3,5,431,449], [5],
    [3], [53], [13], [3], [5], [29], [3], [7], [2,7,19,521,757], [3], [2,11,79,193,313], [37],
    [3], [2,13,19,389,547], [5], [3], [2,2,73,383,941], [31], [3], [5], [2,2,139,293,647], [3],
    [2,191,461,599], [2,3,11,11,191,761], [3], [43], [19], [3], [7], [5], [3],
    [2,5,113,113,829], [41], [3], [5], [7], [3], [2,5,5,41,73,709], [2,3,3,5,5,11,41,523], [3],
    [11], [13], [3], [2,5,17,23,59,461], [5], [3], [17], [2,2,103,263,983], [3], [5], [23], [3],
    [2,2,181,223,661], [2,3,7,19,353,379], [3], [2,103,601,863], [7], [3], [2,3,3,3,19,137,761],
    [5], [3], [79], [11], [3], [5], [2,2,13,37,107,521], [3], [13], [43], [3], [7],
    [2,29,41,53,853], [3], [11], [5], [3], [97], [7], [3], [5], [13], [3], [2,3,5,43,127,659],
    [19], [3], [37], [2,5,5,5,617,701], [3], [101], [5], [3], [7], [29], [3], [5], [11], [3],
    [17], [7], [3], [2,2,3,3,3,3,11,11,47,59], [2,2,191,283,503], [3], [2,2,3,103,173,509], [5],
    [3], [11], [53], [3], [5], [31], [3], [7], [2,3,3,3,7,7,157,263], [3], [2,2,13,59,157,227],
    [2,37,53,167,167], [3], [2,3,3,67,139,653], [5], [3], [19], [37], [3], [5], [2,127,601,719],
    [3], [47], [11], [3], [2,3,31,593,997], [17], [3], [7], [5], [3], [2,3,5,5,5,179,821],
    [2,5,23,29,61,271], [3], [5], [7], [3], [23], [2,5,43,43,43,139], [3], [13], [67], [3],
    [17], [5], [3], [2,211,347,757], [2,3,47,461,853], [3], [5], [41], [3], [83], [13], [3],
    [53], [7], [3], [61], [5], [3], [2,2,3,11,919,919], [59], [3], [5], [2,3,11,11,11,11,31,41],
    [3], [11], [97], [3], [7], [71], [3], [19], [5], [3], [2,2,5,7,19,113,373], [7], [3], [5],
    [2,3,3,3,3,3,29,31,257], [3], [2,5,67,367,457], [23], [3], [2,2,5,11,61,83,101], [103], [3],
    [2,13,43,131,769], [5], [3], [7], [13], [3], [5], [2,13,17,449,569], [3],
    [2,2,3,3,3,5,5,5,11,761], [7], [3], [11], [2,11,37,163,853], [3], [29], [5], [3], [23],
    [2,2,19,43,103,337], [3], [5], [2,2,97,487,601], [3], [7], [2,193,313,941], [3],
    [2,19,41,103,709], [47], [3], [13], [5], [3], [59], [11], [3], [5], [2,2,3,11,37,67,349],
    [3], [2,181,491,643], [17], [3], [19], [13], [3], [7], [5], [3], [2,2,73,499,787],
    [2,43,47,101,281], [3], [5], [7], [3], [71], [2,37,71,79,277], [3], [17],
    [2,5,5,5,5,11,11,761], [3], [2,2,109,349,757], [5], [3], [2,2,251,331,347], [23], [3], [5],
    [11], [3], [13], [2,2,3,11,17,67,769], [3], [31], [7], [3], [47], [5], [3], [11],
    [2,7,17,601,811], [3], [5], [13], [3], [2,3,97,397,503], [41], [3], [7], [2,73,811,983],
    [3], [43], [5], [3], [2,83,719,977], [7], [3], [5], [101], [3], [19], [11], [3], [29], [31],
    [3], [79], [5], [3], [7], [2,2,5,19,467,661], [3], [5], [2,2,5,5,13,103,877], [3], [37],
    [7], [3], [2,13,103,197,223], [19], [3], [2,2,3,11,19,151,311], [5], [3],
    [2,2,13,19,131,911], [2,2,5,5,37,71,449], [3], [5], [2,3,7,7,7,181,317], [3], [7], [83],
    [3], [73], [11], [3], [2,2,113,479,547], [5], [3], [2,2,3,3,23,31,31,149],
    [2,2,3,3,19,317,547], [3], [5], [17], [3], [11], [2,2,61,619,787], [3], [13],
    [2,11,113,151,317], [3], [7], [5], [3], [61], [67], [3], [5], [7], [3], [17], [13], [3],
    [2,2,3,79,281,449], [2,2,3,101,269,367], [3], [31], [5], [3], [2,2,13,59,89,439], [47], [3],
    [5], [2,7,107,127,631], [3], [97], [19], [3], [11], [7], [3], [2,2,127,347,683], [5], [3],
    [2,2,7,97,199,223], [79], [3], [5], [2,3,7,29,113,877], [3], [29], [2,5,97,347,359], [3],
    [7], [17], [3], [2,2,5,13,467,997], [5], [3], [101], [7], [3], [5], [23], [3], [103], [73],
    [3], [2,2,5,17,541,661], [41], [3], [11], [5], [3], [7], [61], [3], [5], [2,197,317,977]
  ] (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma pc_sq_11049 : pc_sq_from 12049 → pc_sq_from 11049 :=
  pc_sq_step [
    [3], [43], [7], [3], [2,131,547,853], [2,2,257,337,353], [3], [13], [5], [3],
    [2,2,179,397,431], [2,2,71,439,983], [3], [5], [11], [3], [7], [2,2,191,373,431], [3],
    [2,2,3,103,277,359], [13], [3], [2,2,11,17,271,607], [5], [3], [11], [17], [3], [5], [29],
    [3], [41], [2,2,3,3,17,23,31,283], [3], [2,2,5,101,131,467], [2,103,653,919], [3], [7], [5],
    [3], [31], [2,7,73,241,503], [3], [5], [7], [3], [13], [11], [3], [71],
    [2,2,3,3,3,5,7,131,251], [3], [19], [5], [3], [2,2,227,241,569], [2,2,3,3,13,13,59,347],
    [3], [5], [13], [3], [2,2,3,3,3,3,3,5,5,5,13,79], [2,2,3,3,3,3,3,3,3,19,751], [3],
    [2,13,13,19,53,367], [7], [3], [53], [5], [3], [67], [19], [3], [5], [2,2,3,53,439,449],
    [3], [23], [17], [3], [7], [11], [3], [2,23,23,331,359], [5], [3], [13], [7], [3], [5],
    [103], [3], [11], [47], [3], [17], [2,17,109,173,197], [3], [2,3,29,733,991], [5], [3], [7],
    [2,271,347,673], [3], [5], [2,191,409,811], [3], [2,5,83,227,673], [7], [3], [19], [59],
    [3], [2,2,11,23,307,409], [5], [3], [2,3,3,73,131,739], [29], [3], [5],
    [2,3,3,5,5,19,47,317], [3], [7], [23], [3], [11], [2,5,5,5,5,5,5,5,19,43], [3], [89], [5],
    [3], [43], [2,47,73,103,181], [3], [5], [2,2,11,13,241,929], [3], [2,3,181,199,593], [13],
    [3], [47], [2,3,3,31,349,659], [3], [7], [5], [3], [17], [11], [3], [5], [7], [3],
    [2,3,3,31,373,619], [2,2,5,5,5,383,673], [3], [41], [37], [3], [11], [5], [3],
    [2,2,3,61,383,461], [83], [3], [5], [31], [3], [19], [2,2,3,5,5,7,103,599], [3], [59], [7],
    [3], [2,2,157,233,887], [5], [3], [2,181,379,947], [13], [3], [5], [11], [3],
    [2,2,229,307,463], [101], [3], [7], [19], [3], [2,3,3,61,331,359], [5], [3], [11], [7], [3],
    [5], [2,2,19,37,193,241], [3], [17], [2,2,17,17,191,593], [3], [2,2,3,3,5,7,13,19,421],
    [107], [3], [13], [5], [3], [7], [73], [3], [5], [2,191,491,701], [3], [2,7,7,13,139,743],
    [7], [3], [23], [13], [3], [2,17,37,163,643], [5], [3], [2,2,5,139,197,241],
    [2,13,13,577,677], [3], [5], [2,2,43,71,79,137], [3], [7], [2,2,3,3,5,757,971], [3], [37],
    [17], [3], [29], [5], [3], [2,2,41,823,983], [41], [3], [5], [2,313,373,569], [3], [13],
    [19], [3], [83], [11], [3], [7], [5], [3], [2,2,79,587,719], [2,2,5,83,179,449], [3], [5],
    [7], [3], [11], [31], [3], [43], [23], [3], [71], [5], [3], [2,2,43,839,929], [37], [3],
    [5], [2,2,3,31,509,709], [3], [67], [2,2,29,47,157,157], [3], [2,2,97,571,607], [7], [3],
    [41], [5], [3], [13], [17], [3], [5], [2,5,59,439,521], [3], [2,2,61,563,983], [59], [3],
    [7], [29], [3], [2,2,107,409,773], [5], [3], [103], [7], [3], [5], [19], [3], [61], [43],
    [3], [2,2,13,41,101,631], [89], [3], [107], [5], [3], [7], [11], [3], [5],
    [2,3,193,281,419], [3], [2,19,61,71,829], [7], [3], [13], [2,2,7,11,31,41,349], [3], [11],
    [5], [3], [2,257,449,593], [2,2,3,37,503,613], [3], [5], [23], [3], [7], [13], [3],
    [2,2,7,41,197,607], [2,2,197,229,761], [3], [19], [5], [3], [37], [2,3,3,3,13,211,929], [3],
    [5], [11], [3], [59], [2,2,89,409,947], [3], [17], [31], [3], [7], [5], [3], [11], [19],
    [3], [5], [7], [3], [79], [61], [3], [2,2,5,11,67,97,97], [2,2,3,3,5,37,37,563], [3],
    [2,31,89,139,181], [5], [3], [2,2,3,5,7,409,809], [13], [3], [5], [47], [3],
    [2,3,3,3,3,3,3,149,641], [11], [3], [2,3,23,73,101,137], [7], [3], [2,2,199,307,571], [5],
    [3], [53], [2,2,19,101,109,167], [3], [5], [2,3,197,241,491], [3], [2,2,11,67,197,241],
    [2,3,41,601,947], [3], [7], [2,5,5,19,151,977], [3], [13], [5], [3], [17], [7], [3], [5],
    [71], [3], [29], [2,3,11,13,401,409], [3], [2,2,3,3,3,7,7,11,41,59], [11], [3], [31], [5],
    [3], [7], [109], [3], [5], [2,2,3,3,3,3,3,3,3,31,521], [3], [11], [7], [3],
    [2,2,3,3,3,3,3,3,5,17,571], [73], [3], [2,5,43,571,577], [5], [3], [2,2,3,3,71,113,491],
    [43], [3], [5], [17], [3], [7], [2,401,421,421], [3], [2,2,3,7,11,257,599], [79], [3],
    [2,2,3,107,173,641], [5], [3], [2,2,7,127,149,269], [2,2,3,31,487,787], [3], [5], [13], [3],
    [17], [2,5,43,457,727], [3], [11], [2,3,3,71,149,751], [3], [7], [5], [3],
    [2,2,3,41,359,811], [2,2,5,5,59,149,163], [3], [5], [7], [3], [2,139,521,991], [23], [3],
    [2,2,17,127,127,131], [19], [3], [67], [5], [3], [13], [11], [3], [5], [2,17,73,241,241],
    [3], [2,2,139,401,647], [41], [3], [61], [7], [3], [11], [5], [3], [23], [53], [3], [5],
    [2,3,137,337,523], [3], [2,3,5,37,131,997], [2,5,97,307,487], [3], [7]
  ] (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma pc_sq_12049 : pc_sq_from 13049 → pc_sq_from 12049 :=
  pc_sq_step [
    [2,2,17,61,79,443], [3], [17], [5], [3], [31], [7], [3], [5], [11], [3], [2,7,101,167,617],
    [2,13,31,211,857], [3], [13], [47], [3], [43], [5], [3], [7], [107], [3], [5],
    [2,2,5,43,229,743], [3], [2,2,71,541,953], [7], [3], [2,5,61,241,997], [2,2,3,101,137,883],
    [3], [2,2,3,97,241,523], [5], [3], [2,7,47,307,727], [17], [3], [5], [67], [3], [7], [11],
    [3], [53], [61], [3], [2,2,13,37,197,389], [5], [3], [2,3,53,487,953], [29], [3], [5],
    [2,3,3,47,307,569], [3], [2,5,193,193,397], [2,83,941,947], [3], [23], [43], [3], [7], [5],
    [3], [19], [13], [3], [5], [7], [3], [73], [89], [3], [2,2,229,251,647], [11], [3],
    [2,3,3,3,71,71,547], [5], [3], [29], [2,2,197,431,439], [3], [5], [19], [3], [11], [17],
    [3], [2,3,179,181,769], [7], [3], [13], [5], [3], [2,2,7,73,127,577], [2,3,47,599,887], [3],
    [5], [37], [3], [2,7,29,373,991], [2,5,107,173,811], [3], [7], [13], [3], [2,5,59,281,907],
    [5], [3], [2,2,7,7,23,173,193], [7], [3], [5], [2,2,79,617,773], [3], [2,2,7,7,7,7,41,383],
    [71], [3], [11], [2,2,5,17,601,739], [3], [19], [5], [3], [7], [2,263,313,919], [3], [5],
    [31], [3], [13], [7], [3], [109], [97], [3], [2,2,191,233,853], [5], [3],
    [2,13,127,191,241], [11], [3], [5], [13], [3], [7], [2,19,139,151,191], [3],
    [2,2,3,3,5,5,5,5,5,5,271], [53], [3], [11], [5], [3], [17], [47], [3], [5], [83], [3], [89],
    [2,2,11,11,359,881], [3], [2,2,5,5,7,7,43,727], [2,2,3,5,5,23,53,419], [3], [7], [5], [3],
    [13], [2,173,577,769], [3], [5], [7], [3], [2,223,557,619], [79], [3], [19],
    [2,2,3,103,347,359], [3], [2,2,5,139,157,353], [5], [3], [11], [2,2,3,3,89,89,541], [3],
    [5], [17], [3], [31], [2,3,3,3,3,3,11,29,997], [3], [2,3,3,3,3,13,271,271], [7], [3], [23],
    [5], [3], [59], [2,5,139,229,487], [3], [5], [2,3,3,7,37,83,401], [3], [17], [11], [3], [7],
    [37], [3], [2,5,127,347,353], [5], [3], [2,2,5,13,613,977], [7], [3], [5], [2,271,347,829],
    [3], [2,2,283,283,487], [13], [3], [2,2,3,13,67,67,223], [29], [3], [2,331,389,607], [5],
    [3], [7], [2,13,29,251,827], [3], [5], [2,2,3,89,383,383], [3], [19], [7], [3],
    [2,5,7,7,431,743], [11], [3], [83], [5], [3], [2,2,13,103,149,197], [2,7,7,59,59,461], [3],
    [5], [2,3,127,337,613], [3], [7], [2,2,11,17,313,673], [3], [29], [19], [3], [17], [5], [3],
    [2,3,71,601,617], [13], [3], [5], [2,3,137,317,607], [3], [23], [2,17,41,137,829], [3],
    [41], [2,3,7,107,179,197], [3], [7], [5], [3], [43], [2,37,37,103,563], [3], [5], [7], [3],
    [2,3,179,263,563], [2,2,113,353,997], [3], [11], [2,7,41,457,607], [3], [13], [5], [3],
    [73], [17], [3], [5], [2,5,5,5,5,5,29,881], [3], [2,11,103,107,659], [47], [3],
    [2,2,107,433,863], [7], [3], [2,2,167,367,653], [5], [3], [2,3,7,7,7,7,7,7,227], [11], [3],
    [5], [53], [3], [2,2,23,31,181,311], [19], [3], [7], [31], [3], [11], [5], [3],
    [2,233,439,787], [7], [3], [5], [2,5,83,359,541], [3], [13], [2,2,13,53,127,461], [3], [97],
    [71], [3], [2,2,11,13,359,787], [5], [3], [7], [2,2,3,3,3,3,3,3,3,53,349], [3], [5], [11],
    [3], [29], [7], [3], [47], [2,2,5,5,5,19,19,29,31], [3], [2,17,61,79,991], [5], [3], [11],
    [41], [3], [5], [2,2,227,277,647], [3], [7], [2,11,97,127,601], [3], [17], [113], [3], [53],
    [5], [3], [13], [2,347,373,631], [3], [5], [19], [3], [2,3,3,3,5,5,179,677], [11], [3],
    [67], [2,7,7,11,47,53,61], [3], [7], [5], [3], [2,3,163,271,619], [23], [3], [5], [7], [3],
    [2,2,3,41,439,761], [2,2,3,5,61,167,269], [3], [101], [2,2,5,5,5,47,47,149], [3], [41], [5],
    [3], [37], [2,2,3,3,13,571,617], [3], [5], [29], [3], [71], [2,3,79,563,619], [3], [13],
    [7], [3], [19], [5], [3], [17], [61], [3], [5], [79], [3], [11], [13], [3], [7],
    [2,2,7,89,191,349], [3], [2,2,5,67,163,761], [5], [3], [2,2,3,3,3,3,7,109,673], [7], [3],
    [5], [2,2,3,3,3,3,7,11,11,607], [3], [2,2,3,11,47,67,401], [37], [3], [2,2,29,47,71,431],
    [2,3,3,3,19,29,71,79], [3], [2,2,3,151,157,587], [5], [3], [7], [67], [3], [5], [17], [3],
    [2,271,509,607], [7], [3], [11], [23], [3], [2,2,3,11,11,227,509], [5], [3],
    [2,2,257,379,431], [13], [3], [5], [2,2,97,577,751], [3], [7], [2,2,29,59,67,367], [3],
    [19], [2,2,19,73,97,313], [3], [2,229,379,971], [5], [3], [31], [11], [3], [5], [41], [3],
    [2,5,53,347,919], [2,7,137,181,487], [3], [2,2,3,3,3,59,139,191], [2,2,11,11,43,47,173],
    [3], [7], [5], [3], [47], [29], [3], [5], [7], [3], [83], [2,2,3,71,311,641], [3],
    [2,31,67,163,251], [13], [3], [2,3,3,109,277,313], [5], [3]
  ] (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma pc_sq_13049 : pc_sq_from 14049 → pc_sq_from 13049 :=
  pc_sq_step [
    [2,2,241,347,509], [31], [3], [5], [11], [3], [37], [2,2,11,71,193,283], [3], [73], [7],
    [3], [17], [5], [3], [11], [103], [3], [5], [23], [3], [13], [2,7,7,13,157,857], [3], [7],
    [2,19,89,97,523], [3], [2,2,137,523,599], [5], [3], [2,2,3,131,281,389], [7], [3], [5],
    [13], [3], [2,2,7,53,311,373], [11], [3], [2,2,7,47,311,421], [19], [3], [23], [5], [3],
    [7], [17], [3], [5], [2,47,53,113,307], [3], [2,2,3,139,199,521], [7], [3], [59],
    [2,29,29,311,331], [3], [2,2,13,61,193,283], [5], [3], [13], [2,43,89,131,173], [3], [5],
    [2,2,11,13,433,701], [3], [7], [2,11,37,41,41,127], [3], [2,2,7,13,541,883], [11], [3],
    [79], [5], [3], [67], [43], [3], [5], [47], [3], [11], [73], [3], [2,2,5,5,5,5,107,653],
    [2,41,109,113,173], [3], [7], [5], [3], [2,2,3,109,353,379], [101], [3], [5], [7], [3],
    [2,3,19,31,113,439], [17], [3], [13], [2,3,5,5,5,7,67,499], [3], [29], [5], [3],
    [2,7,107,239,491], [89], [3], [5], [2,2,179,401,613], [3], [23], [13], [3], [11], [7], [3],
    [37], [5], [3], [97], [2,2,3,11,37,59,613], [3], [5], [2,2,11,37,131,829], [3], [47], [53],
    [3], [7], [2,2,7,19,577,577], [3], [2,2,103,443,971], [5], [3], [19], [7], [3], [5],
    [2,97,937,977], [3], [2,2,19,53,157,281], [67], [3], [2,2,241,307,601], [2,3,5,53,149,751],
    [3], [11], [5], [3], [7], [13], [3], [5], [19], [3], [31], [7], [3], [2,2,3,79,229,823],
    [29], [3], [43], [5], [3], [17], [2,2,277,349,463], [3], [5], [11], [3], [7], [59], [3],
    [2,2,3,3,5,5,7,61,467], [2,311,397,727], [3], [13], [5], [3], [11], [2,2,197,241,947], [3],
    [5], [2,2,3,139,311,347], [3], [2,2,7,23,307,911], [31], [3], [29], [13], [3], [7], [5],
    [3], [89], [2,5,19,19,163,307], [3], [5], [7], [3], [2,17,131,151,269], [11], [3],
    [2,2,7,13,23,43,503], [43], [3], [2,2,7,7,53,73,239], [5], [3], [2,2,167,443,613], [19],
    [3], [5], [2,2,11,29,317,449], [3], [13], [97], [3], [2,13,47,251,593], [7], [3], [103],
    [5], [3], [2,2,223,359,569], [23], [3], [5], [13], [3], [59], [2,311,373,787], [3], [7],
    [11], [3], [2,5,11,101,109,151], [5], [3], [83], [7], [3], [5], [2,2,13,101,139,251], [3],
    [11], [29], [3], [19], [17], [3], [2,5,7,83,101,313], [5], [3], [7], [71], [3], [5],
    [2,5,5,97,137,277], [3], [41], [7], [3], [2,5,53,457,761], [37], [3], [17], [5], [3], [107],
    [2,5,5,19,199,977], [3], [5], [2,3,71,641,677], [3], [7], [61], [3], [11], [31], [3],
    [2,17,19,19,31,487], [5], [3], [2,2,3,53,331,881], [53], [3], [5], [2,3,131,337,701], [3],
    [43], [2,2,5,11,19,173,257], [3], [13], [23], [3], [7], [5], [3], [2,2,3,5,67,149,311],
    [11], [3], [5], [7], [3], [19], [13], [3], [79], [2,3,197,263,601], [3], [11], [5], [3],
    [2,17,71,179,433], [2,13,37,257,757], [3], [5], [2,7,97,271,509], [3], [2,2,11,41,107,971],
    [2,7,79,283,599], [3], [2,3,7,11,463,877], [7], [3], [71], [5], [3], [2,17,43,173,743],
    [2,2,7,7,7,7,23,23,37], [3], [5], [11], [3], [2,2,5,5,5,5,257,293], [2,2,31,89,113,151],
    [3], [7], [2,2,127,577,643], [3], [31], [5], [3], [11], [7], [3], [5], [59], [3],
    [2,2,127,467,797], [17], [3], [2,2,11,17,431,587], [2,2,3,5,7,7,31,31,67], [3],
    [2,2,163,449,647], [5], [3], [7], [47], [3], [5], [23], [3], [2,131,727,997], [7], [3],
    [17], [2,5,71,331,809], [3], [13], [5], [3], [2,2,29,79,79,263], [37], [3], [5],
    [2,179,709,751], [3], [7], [19], [3], [41], [13], [3], [23], [5], [3], [2,433,439,503],
    [2,3,127,373,673], [3], [5], [101], [3], [2,2,127,557,677], [109], [3], [61], [11], [3],
    [7], [5], [3], [2,2,3,3,17,19,83,199], [83], [3], [5], [7], [3], [11], [2,2,17,17,277,601],
    [3], [2,37,83,107,293], [2,2,73,701,941], [3], [2,31,53,89,659], [5], [3], [17], [29], [3],
    [5], [13], [3], [2,2,29,29,71,809], [2,2,107,467,967], [3], [2,3,3,3,17,293,719], [7], [3],
    [2,31,61,61,839], [5], [3], [31], [2,2,3,3,19,491,577], [3], [5], [19], [3],
    [2,2,197,383,643], [2,43,59,67,571], [3], [7], [53], [3], [73], [5], [3], [13], [7], [3],
    [5], [17], [3], [23], [2,2,251,277,701], [3], [2,5,13,31,97,499], [61], [3], [89], [5], [3],
    [7], [11], [3], [5], [71], [3], [17], [7], [3], [2,3,3,3,3,3,13,101,307],
    [2,2,13,29,199,653], [3], [11], [5], [3], [2,2,17,23,271,463], [2,2,3,3,67,97,839], [3],
    [5], [107], [3], [7], [37], [3], [13], [2,2,3,5,7,17,43,641], [3], [2,2,7,7,13,109,709],
    [5], [3], [101], [19], [3], [5], [11]
  ] (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma pc_sq_14049 : pc_sq_from 15049 → pc_sq_from 14049 :=
  pc_sq_step [
    [3], [2,3,3,11,17,89,659], [13], [3], [2,2,41,71,71,239], [17], [3], [7], [5], [3], [11],
    [2,2,227,337,647], [3], [5], [7], [3], [2,2,5,17,43,71,191], [2,2,107,661,701], [3],
    [2,41,109,149,149], [73], [3], [17], [5], [3], [23], [59], [3], [5], [2,2,3,109,167,911],
    [3], [103], [11], [3], [19], [7], [3], [29], [5], [3], [71], [13], [3], [5], [67], [3],
    [79], [2,31,67,89,541], [3], [7], [2,2,5,5,7,37,59,131], [3], [2,29,29,193,617], [5], [3],
    [2,2,11,73,139,449], [7], [3], [5], [31], [3], [37], [2,2,3,3,3,73,73,349], [3],
    [2,5,11,13,13,19,569], [11], [3], [13], [5], [3], [7], [23], [3], [5], [2,5,5,7,37,79,197],
    [3], [11], [7], [3], [2,5,5,5,11,79,929], [13], [3], [61], [5], [3], [59],
    [2,3,5,5,31,157,277], [3], [5], [41], [3], [7], [43], [3], [23], [29], [3],
    [2,3,3,59,251,761], [5], [3], [2,3,3,3,41,107,857], [2,2,3,191,251,353], [3], [5], [53],
    [3], [13], [17], [3], [11], [19], [3], [7], [5], [3], [109], [2,2,17,41,193,379], [3], [5],
    [7], [3], [31], [2,2,7,7,29,83,433], [3], [17], [79], [3], [2,2,3,3,3,3,3,5,7,7,859], [5],
    [3], [41], [11], [3], [5], [103], [3], [2,7,191,271,283], [2,17,107,113,499], [3],
    [2,2,3,3,3,11,197,877], [7], [3], [11], [5], [3], [13], [2,7,7,29,269,269], [3], [5],
    [2,5,61,569,593], [3], [113], [31], [3], [7], [83], [3], [53], [5], [3],
    [2,2,3,3,5,17,19,53,67], [7], [3], [5], [11], [3], [73], [19], [3], [2,2,173,349,857],
    [2,2,89,677,859], [3], [37], [5], [3], [7], [2,17,17,499,719], [3], [5],
    [2,2,11,17,293,947], [3], [2,251,499,829], [7], [3], [13], [2,5,5,5,43,83,233], [3],
    [2,2,17,29,313,337], [5], [3], [47], [2,2,7,59,233,541], [3], [5], [2,2,11,29,233,701], [3],
    [7], [11], [3], [2,5,89,421,557], [2,3,3,3,13,347,857], [3], [97], [5], [3], [19],
    [2,2,11,19,389,643], [3], [5], [17], [3], [29], [41], [3], [31], [2,3,3,3,3,37,41,853], [3],
    [7], [5], [3], [2,7,7,11,19,37,277], [43], [3], [5], [7], [3], [17], [2,2,7,31,293,827],
    [3], [89], [11], [3], [23], [5], [3], [2,3,3,3,107,191,191], [13], [3], [5], [73], [3],
    [11], [2,2,3,101,271,643], [3], [2,2,227,409,569], [7], [3], [2,2,7,47,271,593], [5], [3],
    [2,2,3,17,61,73,233], [2,2,13,67,67,907], [3], [5], [2,5,5,5,23,43,857], [3],
    [2,2,3,11,37,83,523], [2,2,17,67,89,523], [3], [7], [17], [3], [13], [5], [3], [61], [7],
    [3], [5], [29], [3], [2,2,3,199,239,373], [2,2,239,353,631], [3], [11], [13], [3], [17],
    [5], [3], [7], [19], [3], [5], [47], [3], [2,2,127,491,857], [7], [3], [2,2,41,53,151,163],
    [2,31,71,173,281], [3], [2,2,113,641,739], [5], [3], [2,2,3,3,3,109,109,167], [11], [3],
    [5], [97], [3], [7], [2,2,3,3,89,113,593], [3], [2,5,5,73,229,257], [107], [3], [11], [5],
    [3], [2,2,3,5,11,17,127,151], [17], [3], [5], [13], [3], [53], [2,2,5,11,11,229,389], [3],
    [19], [37], [3], [7], [5], [3], [2,2,3,5,67,223,241], [61], [3], [5], [7], [3], [47],
    [2,2,5,23,569,827], [3], [2,2,3,3,3,17,179,659], [41], [3], [2,31,73,83,577], [5], [3],
    [11], [2,2,5,17,29,59,373], [3], [5], [2,2,23,37,131,487], [3], [2,13,83,107,941], [23],
    [3], [2,7,17,17,71,757], [7], [3], [2,2,23,23,163,631], [5], [3], [2,2,211,421,613], [29],
    [3], [5], [2,5,5,71,239,257], [3], [2,2,5,5,43,113,449], [11], [3], [7],
    [2,2,3,17,17,71,887], [3], [2,2,3,61,487,613], [5], [3], [23], [7], [3], [5],
    [2,3,23,73,103,211], [3], [19], [113], [3], [13], [59], [3], [2,2,197,383,727], [5], [3],
    [7], [2,2,7,101,101,769], [3], [5], [2,5,59,67,67,83], [3], [2,3,149,347,709], [7], [3],
    [37], [11], [3], [2,2,223,491,503], [5], [3], [31], [2,2,5,13,13,71,919], [3], [5], [83],
    [3], [7], [89], [3], [2,7,137,139,829], [2,2,3,47,593,661], [3], [107], [5], [3],
    [2,2,31,83,137,157], [23], [3], [5], [2,2,37,41,59,619], [3], [2,3,11,31,307,353], [53],
    [3], [2,3,137,499,541], [47], [3], [7], [5], [3], [17], [13], [3], [5], [7], [3], [43],
    [2,2,3,101,313,587], [3], [11], [2,2,3,3,163,163,233], [3], [109], [5], [3],
    [2,2,23,23,263,401], [67], [3], [5], [2,2,23,43,149,379], [3], [2,5,23,23,29,31,47], [19],
    [3], [2,7,139,139,827], [7], [3], [13], [5], [3], [2,2,3,17,17,23,53,53], [11], [3], [5],
    [17], [3], [71], [2,3,13,19,167,907], [3], [7], [13], [3], [11], [5], [3], [53], [7], [3],
    [5], [43], [3], [17], [2,7,7,47,167,293], [3], [2,2,139,431,941], [23], [3], [83], [5], [3],
    [7], [2,7,7,13,383,463], [3], [5], [11], [3], [13], [7], [3], [41]
  ] (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma pc_sq_15049 : pc_sq_from 16049 → pc_sq_from 15049 :=
  pc_sq_step [
    [101], [3], [2,2,3,5,67,157,359], [5], [3], [11], [2,2,3,3,19,19,31,563], [3], [5], [13],
    [3], [7], [2,3,3,3,3,3,3,3,3,3,29,199], [3], [2,7,71,347,659], [17], [3],
    [2,2,19,23,181,719], [5], [3], [79], [2,3,107,431,823], [3], [5], [31], [3],
    [2,2,5,5,83,83,331], [11], [3], [2,13,67,269,487], [29], [3], [7], [5], [3], [13],
    [2,2,13,67,137,479], [3], [5], [7], [3], [2,7,11,11,149,907], [37], [3], [2,23,131,193,197],
    [2,5,7,61,191,281], [3], [19], [5], [3], [2,2,31,73,101,251], [109], [3], [5], [23], [3],
    [2,19,19,449,709], [59], [3], [29], [7], [3], [2,2,11,43,281,433], [5], [3], [43], [17],
    [3], [5], [2,2,5,5,5,17,43,631], [3], [11], [2,29,47,227,373], [3], [7],
    [2,2,19,29,311,337], [3], [23], [5], [3], [67], [7], [3], [5], [2,3,79,557,877], [3], [31],
    [13], [3], [2,23,23,419,523], [97], [3], [2,7,83,233,857], [5], [3], [7],
    [2,2,7,137,151,401], [3], [5], [79], [3], [101], [7], [3], [11], [2,2,7,127,233,281], [3],
    [2,2,13,13,509,677], [5], [3], [2,19,23,359,743], [2,2,3,3,31,223,937], [3], [5],
    [2,2,5,5,5,5,277,337], [3], [7], [17], [3], [2,17,47,349,419], [2,41,61,83,563], [3], [41],
    [5], [3], [2,2,139,509,827], [11], [3], [5], [2,2,3,151,239,541], [3], [61],
    [2,41,47,83,733], [3], [17], [2,3,41,73,73,179], [3], [7], [5], [3], [2,3,5,31,317,797],
    [2,2,17,47,151,487], [3], [5], [7], [3], [23], [67], [3], [103], [2,5,157,181,829], [3],
    [13], [5], [3], [2,3,13,13,353,659], [2,2,3,5,5,13,101,599], [3], [5], [11], [3], [19],
    [2,17,53,199,659], [3], [2,13,101,179,503], [7], [3], [2,2,13,29,173,907], [5], [3], [11],
    [2,2,5,113,163,643], [3], [5], [89], [3], [2,23,37,331,421], [73], [3], [7], [19], [3],
    [2,2,3,73,373,727], [5], [3], [17], [7], [3], [5], [2,17,23,347,877], [3], [13], [11], [3],
    [43], [2,7,7,53,109,421], [3], [2,233,631,811], [5], [3], [7], [2,2,3,3,31,409,523], [3],
    [5], [13], [3], [2,43,43,109,593], [7], [3], [2,2,3,137,227,641], [31], [3],
    [2,5,5,11,19,31,739], [5], [3], [23], [113], [3], [5], [17], [3], [7], [2,2,37,37,53,827],
    [3], [2,11,83,347,379], [11], [3], [37], [5], [3], [13], [2,2,3,5,19,19,29,383], [3], [5],
    [59], [3], [11], [19], [3], [2,7,149,163,709], [53], [3], [7], [5], [3], [41],
    [2,431,503,557], [3], [5], [7], [3], [2,2,181,569,587], [103], [3], [47],
    [2,2,3,17,19,19,19,173], [3], [79], [5], [3], [2,2,7,7,11,17,17,389], [23], [3], [5], [37],
    [3], [2,5,199,199,613], [2,3,97,421,991], [3], [11], [7], [3], [31], [5], [3], [19],
    [2,2,3,29,761,919], [3], [5], [2,2,3,5,5,43,79,239], [3], [67], [13], [3], [7],
    [2,3,269,359,421], [3], [17], [5], [3], [2,179,823,829], [7], [3], [5], [19], [3],
    [2,3,3,89,311,491], [2,2,73,863,971], [3], [2,5,5,13,19,43,461], [2,13,37,457,557], [3],
    [11], [5], [3], [7], [2,317,587,659], [3], [5], [2,5,7,59,67,887], [3],
    [2,2,11,13,37,41,283], [7], [3], [61], [2,17,47,199,773], [3], [2,11,17,41,43,373], [5],
    [3], [29], [13], [3], [5], [11], [3], [7], [41], [3], [113], [23], [3], [19], [5], [3],
    [11], [79], [3], [5], [2,3,107,601,641], [3], [2,2,7,89,109,911], [2,3,3,3,31,199,743], [3],
    [2,3,29,47,107,283], [2,2,5,79,211,743], [3], [7], [5], [3], [2,3,11,43,281,311], [19], [3],
    [5], [7], [3], [2,5,103,349,691], [11], [3], [2,2,3,59,479,733], [13], [3],
    [2,5,149,199,839], [5], [3], [31], [43], [3], [5], [2,2,3,5,7,7,29,37,79], [3],
    [2,31,73,89,619], [17], [3], [2,2,109,631,907], [7], [3], [2,11,127,139,643], [5], [3],
    [2,2,11,131,191,227], [97], [3], [5], [2,31,83,173,281], [3], [13],
    [2,3,3,3,3,3,3,29,31,191], [3], [7], [11], [3], [71], [5], [3], [47], [7], [3], [5], [13],
    [3], [11], [83], [3], [101], [2,17,79,109,859], [3], [29], [5], [3], [7], [59], [3], [5],
    [2,2,13,41,191,619], [3], [2,7,47,487,787], [7], [3], [2,3,3,3,3,7,457,487],
    [2,29,67,167,389], [3], [23], [5], [3], [13], [2,3,7,29,251,827], [3], [5],
    [2,2,3,5,11,523,733], [3], [7], [2,2,3,3,3,5,5,191,491], [3], [11], [2,7,139,197,661], [3],
    [2,5,37,47,61,239], [5], [3], [17], [89], [3], [5], [2,29,47,151,617], [3], [19], [107],
    [3], [37], [41], [3], [7], [5], [3], [2,2,7,7,7,17,61,179], [11], [3], [5], [7], [3],
    [2,5,5,5,7,7,47,443], [2,47,59,157,293], [3], [13], [19], [3], [11], [5], [3], [59],
    [2,3,13,13,461,547], [3], [5], [17], [3], [2,3,3,3,83,239,239], [13], [3],
    [2,3,3,3,89,89,599], [7], [3], [67], [5], [3], [83], [37], [3], [5], [11], [3], [17],
    [2,2,5,5,5,5,11,13,719], [3], [7], [43], [3], [61], [5], [3]
  ] (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma pc_sq_16049 : pc_sq_from 17049 → pc_sq_from 16049 :=
  pc_sq_step [
    [11], [7], [3], [5], [2,2,3,29,839,883], [3], [2,3,11,11,31,73,157], [2,5,5,41,127,991],
    [3], [2,2,11,17,19,41,443], [2,2,7,7,7,307,613], [3], [2,2,23,61,191,241], [5], [3], [7],
    [13], [3], [5], [2,2,3,3,3,53,53,853], [3], [2,5,181,313,457], [7], [3], [2,53,71,173,199],
    [17], [3], [2,2,3,157,229,601], [5], [3], [89], [2,5,11,23,173,593], [3], [5], [71], [3],
    [7], [23], [3], [2,19,107,167,383], [127], [3], [13], [5], [3], [2,313,563,739],
    [2,2,5,5,7,7,79,673], [3], [5], [67], [3], [31], [29], [3], [107], [11], [3], [7], [5], [3],
    [19], [103], [3], [5], [7], [3], [11], [2,2,151,523,829], [3], [2,3,5,5,5,31,59,191],
    [2,5,67,599,653], [3], [2,2,173,563,673], [5], [3], [97], [17], [3], [5], [19], [3], [13],
    [31], [3], [2,2,3,5,17,311,829], [7], [3], [2,2,5,7,7,7,13,13,227], [5], [3],
    [2,11,19,59,59,181], [2,11,23,677,769], [3], [5], [13], [3], [109], [37], [3], [7],
    [2,2,3,3,7,19,67,823], [3], [2,2,229,457,631], [5], [3], [71], [7], [3], [5],
    [2,3,43,97,97,109], [3], [53], [2,2,5,73,293,619], [3], [41], [73], [3], [19], [5], [3],
    [7], [11], [3], [5], [43], [3], [2,2,3,5,5,5,307,577], [7], [3], [23], [47], [3], [11], [5],
    [3], [2,3,5,13,59,71,163], [19], [3], [5], [29], [3], [7], [2,2,17,83,151,313], [3], [17],
    [2,2,31,53,151,269], [3], [59], [5], [3], [2,2,3,3,3,43,67,859], [83], [3], [5], [11], [3],
    [2,71,71,139,191], [2,2,7,23,439,947], [3], [13], [2,5,11,23,137,773], [3], [7], [5], [3],
    [11], [2,2,3,3,23,541,599], [3], [5], [7], [3], [37], [13], [3], [19], [23], [3], [47], [5],
    [3], [61], [2,29,41,269,421], [3], [5], [2,2,3,13,61,127,223], [3], [2,13,47,233,947], [11],
    [3], [2,2,3,3,3,43,97,599], [7], [3], [2,2,13,37,293,479], [5], [3], [17], [41], [3], [5],
    [2,2,19,59,179,337], [3], [2,2,11,97,163,389], [2,3,3,13,19,107,569], [3], [7], [109], [3],
    [101], [5], [3], [43], [7], [3], [5], [2,7,11,67,83,317], [3], [2,2,23,43,71,967], [53],
    [3], [2,2,157,443,977], [11], [3], [2,2,31,73,151,199], [5], [3], [7], [29], [3], [5], [17],
    [3], [11], [7], [3], [83], [2,3,131,359,967], [3], [13], [5], [3], [2,3,11,97,139,307],
    [61], [3], [5], [23], [3], [7], [71], [3], [2,2,5,5,11,11,11,11,11,17], [13], [3],
    [2,5,5,71,113,683], [5], [3], [29], [2,2,31,97,151,151], [3], [5], [2,19,59,163,751], [3],
    [73], [2,2,3,3,59,191,677], [3], [11], [59], [3], [7], [5], [3], [53], [47], [3], [5], [7],
    [3], [13], [2,5,11,17,223,661], [3], [2,2,59,67,107,163], [17], [3], [37], [5], [3],
    [2,5,223,271,457], [11], [3], [5], [13], [3], [2,2,67,67,73,211], [2,2,89,853,911], [3],
    [127], [7], [3], [11], [5], [3], [2,2,3,3,3,3,3,3,7,37,367], [2,17,157,167,311], [3], [5],
    [2,2,3,41,607,929], [3], [2,3,211,233,941], [19], [3], [7], [79], [3], [2,2,131,619,857],
    [5], [3], [13], [7], [3], [5], [11], [3], [2,2,3,211,269,409], [2,2,3,29,41,59,331], [3],
    [59], [2,5,109,349,733], [3], [2,2,3,41,617,919], [5], [3], [7], [17], [3], [5], [73], [3],
    [23], [7], [3], [43], [2,2,3,3,59,359,367], [3], [29], [5], [3], [19], [2,2,5,29,61,89,89],
    [3], [5], [2,5,193,331,439], [3], [7], [11], [3], [13], [2,19,23,383,839], [3],
    [2,3,11,43,181,547], [5], [3], [41], [31], [3], [5], [19], [3], [97], [13], [3],
    [2,2,17,89,101,461], [103], [3], [7], [5], [3], [107], [53], [3], [5], [7], [3],
    [2,3,5,71,181,733], [17], [3], [67], [11], [3], [2,2,3,3,3,3,3,359,811], [5], [3],
    [2,2,7,83,233,523], [2,2,5,89,233,683], [3], [5], [113], [3], [11], [2,3,5,61,379,409], [3],
    [17], [7], [3], [19], [5], [3], [23], [13], [3], [5], [101], [3], [2,37,83,149,311], [47],
    [3], [7], [2,2,17,19,311,709], [3], [2,3,3,5,5,5,131,967], [5], [3], [2,2,7,19,541,991],
    [7], [3], [5], [61], [3], [2,2,5,5,67,89,479], [2,3,19,29,103,839], [3], [11], [37], [3],
    [13], [5], [3], [7], [2,5,101,467,607], [3], [5], [2,2,17,17,17,61,239], [3],
    [2,3,229,229,911], [7], [3], [2,11,71,409,449], [13], [3], [2,3,3,79,337,599], [5], [3],
    [17], [11], [3], [5], [31], [3], [7], [2,2,3,17,73,139,139], [3], [19], [71], [3], [11],
    [5], [3], [2,3,31,41,103,367], [2,2,293,347,709], [3], [5], [2,7,13,17,179,521], [3], [13],
    [2,2,3,61,433,911], [3], [23], [89], [3], [7], [5], [3], [73], [2,29,127,163,241], [3], [5],
    [7], [3], [2,3,7,103,167,401], [29], [3], [2,2,31,37,179,353], [2,3,3,11,17,277,311], [3],
    [2,2,89,829,983], [5], [3], [11], [2,3,3,3,3,7,7,157,233], [3], [5], [2,11,11,17,23,37,83]
  ] (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma pc_sq_17049 : pc_sq_from 18049 → pc_sq_from 17049 :=
  pc_sq_step [
    [3], [17], [2,5,5,23,293,863], [3], [37], [7], [3], [113], [5], [3], [13], [43], [3], [5],
    [2,7,127,401,409], [3], [19], [11], [3], [7], [23], [3], [2,2,197,499,743], [5], [3],
    [2,2,13,41,241,569], [7], [3], [5], [2,7,7,11,43,59,107], [3], [71], [109], [3],
    [2,61,71,149,227], [17], [3], [2,2,3,3,5,13,349,359], [5], [3], [7], [37], [3], [5],
    [2,2,3,29,31,163,167], [3], [61], [7], [3], [13], [11], [3], [17], [5], [3],
    [2,2,3,7,7,19,19,19,73], [131], [3], [5], [2,2,5,131,137,821], [3], [7], [13], [3], [89],
    [41], [3], [2,2,13,103,199,277], [5], [3], [2,31,61,191,409], [2,3,7,19,547,677], [3], [5],
    [29], [3], [103], [2,2,241,373,823], [3], [2,5,7,23,307,599], [2,7,89,271,877], [3], [7],
    [5], [3], [67], [17], [3], [5], [7], [3], [2,17,61,257,557], [19], [3], [11],
    [2,17,131,137,487], [3], [43], [5], [3], [47], [13], [3], [5], [2,2,3,223,257,433], [3],
    [41], [61], [3], [31], [7], [3], [23], [5], [3], [37], [11], [3], [5], [59], [3],
    [2,3,5,17,631,929], [2,43,47,167,443], [3], [7], [2,7,11,41,83,571], [3], [11], [5], [3],
    [19], [7], [3], [5], [2,2,199,449,839], [3], [2,29,71,263,277], [17], [3],
    [2,2,5,5,7,7,197,311], [13], [3], [2,2,3,3,5,5,541,617], [5], [3], [7],
    [2,5,5,5,11,13,13,647], [3], [5], [11], [3], [2,13,43,293,919], [7], [3], [17],
    [2,2,5,7,7,349,881], [3], [97], [5], [3], [11], [29], [3], [5], [2,5,137,433,509], [3], [7],
    [2,5,131,263,877], [3], [2,11,107,281,457], [2,257,761,773], [3], [2,2,337,349,643], [5],
    [3], [127], [2,2,3,13,13,173,863], [3], [5], [13], [3], [23], [11], [3], [2,11,83,283,587],
    [2,379,571,701], [3], [7], [5], [3], [29], [2,79,79,101,241], [3], [5], [7], [3], [107],
    [2,29,73,181,397], [3], [73], [2,3,5,67,167,907], [3], [31], [5], [3], [13], [19], [3], [5],
    [2,3,5,101,107,941], [3], [2,2,3,173,233,631], [101], [3], [2,7,7,37,131,643], [7], [3],
    [2,11,13,59,59,307], [5], [3], [2,17,127,193,367], [2,2,3,3,3,3,3,491,641], [3], [5],
    [2,2,13,53,277,401], [3], [11], [23], [3], [7], [2,2,3,3,89,241,397], [3], [83], [5], [3],
    [2,5,13,13,13,61,229], [7], [3], [5], [17], [3], [47], [89], [3], [13], [2,2,11,97,97,743],
    [3], [53], [5], [3], [7], [2,2,3,97,409,647], [3], [5], [97], [3], [17], [7], [3], [11],
    [2,2,23,23,199,733], [3], [2,2,3,29,937,947], [5], [3], [2,7,7,7,7,229,281],
    [2,3,199,379,683], [3], [5], [43], [3], [7], [73], [3], [2,2,3,3,3,3,5,5,7,43,127],
    [2,379,479,853], [3], [29], [5], [3], [2,11,29,31,61,257], [11], [3], [5], [79], [3], [67],
    [2,2,37,41,61,839], [3], [2,3,13,59,181,373], [17], [3], [7], [5], [3], [31], [13], [3],
    [5], [7], [3], [19], [127], [3], [2,2,19,131,173,181], [2,2,5,5,43,127,571], [3], [17], [5],
    [3], [2,2,3,3,5,5,5,173,401], [41], [3], [5], [11], [3], [2,2,3,11,31,79,967],
    [2,2,3,3,3,3,5,257,751], [3], [23], [7], [3], [13], [5], [3], [11], [31], [3], [5],
    [2,23,149,149,307], [3], [89], [2,3,5,5,43,127,383], [3], [7], [13], [3], [37], [5], [3],
    [2,2,5,103,271,563], [7], [3], [5], [2,3,5,5,17,19,43,151], [3], [113], [11], [3],
    [2,11,89,239,673], [2,2,3,59,607,733], [3], [41], [5], [3], [7], [2,2,13,13,19,41,599], [3],
    [5], [109], [3], [13], [7], [3], [29], [23], [3], [2,11,31,41,43,263], [5], [3],
    [2,2,3,13,13,337,463], [2,2,7,173,223,293], [3], [5], [13], [3], [7], [19], [3],
    [2,2,269,467,631], [11], [3], [47], [5], [3], [103], [71], [3], [5], [2,2,13,37,331,499],
    [3], [11], [17], [3], [2,13,179,197,347], [2,2,29,37,151,491], [3], [7], [5], [3], [13],
    [2,2,31,37,199,349], [3], [5], [7], [3], [53], [2,13,113,223,487], [3], [17], [107], [3],
    [61], [5], [3], [19], [2,3,5,7,41,71,523], [3], [5], [31], [3], [2,7,23,997,997], [29], [3],
    [11], [7], [3], [2,2,7,31,31,43,277], [5], [3], [2,379,523,809], [2,2,191,643,653], [3],
    [5], [19], [3], [2,2,17,17,379,733], [2,29,29,353,541], [3], [7], [2,2,3,13,13,353,449],
    [3], [79], [5], [3], [2,2,5,131,263,467], [7], [3], [5], [131], [3], [29], [13], [3],
    [2,3,3,11,13,19,19,347], [2,2,3,139,239,809], [3], [11], [5], [3], [7], [2,2,11,29,337,751],
    [3], [5], [2,2,17,29,37,43,103], [3], [2,5,163,241,823], [7], [3], [2,5,7,47,107,919],
    [2,3,97,613,907], [3], [19], [5], [3], [41], [47], [3], [5], [11], [3], [7],
    [2,2,3,3,7,7,193,953], [3], [43], [37], [3], [67], [5], [3], [11], [13], [3], [5], [17],
    [3], [2,2,3,173,211,743], [2,3,3,5,7,7,97,761], [3], [2,2,3,5,5,13,113,739]
  ] (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma pc_sq_18049 : pc_sq_from 19049 → pc_sq_from 18049 :=
  pc_sq_step [
    [2,3,3,79,277,827], [3], [7], [5], [3], [2,2,7,137,151,563], [2,2,3,3,3,3,5,29,53,131], [3],
    [5], [7], [3], [17], [11], [3], [2,2,5,5,19,229,751], [101], [3], [13], [5], [3],
    [2,2,7,7,23,181,401], [79], [3], [5], [2,2,3,3,3,79,131,293], [3], [23], [43], [3], [19],
    [7], [3], [59], [5], [3], [2,2,3,211,317,409], [2,7,241,307,317], [3], [5],
    [2,2,5,53,401,773], [3], [2,2,29,53,127,421], [2,3,3,3,31,197,997], [3], [7], [11], [3],
    [2,3,197,281,991], [5], [3], [2,3,5,11,19,131,401], [7], [3], [5], [67], [3], [11], [41],
    [3], [37], [2,2,317,439,593], [3], [17], [5], [3], [7], [2,7,13,23,281,281], [3], [5], [13],
    [3], [2,2,29,61,101,463], [7], [3], [31], [2,3,7,101,101,773], [3], [109], [5], [3], [131],
    [2,433,569,673], [3], [5], [2,241,727,947], [3], [7], [2,2,3,3,47,229,857], [3], [11],
    [2,2,3,3,19,599,811], [3], [2,3,3,3,3,3,3,41,67,83], [5], [3], [13], [17], [3], [5], [71],
    [3], [2,3,3,3,3,3,5,11,17,733], [2,13,73,191,919], [3], [2,7,7,13,431,607], [19], [3], [7],
    [5], [3], [2,2,3,47,719,823], [11], [3], [5], [7], [3], [101], [47], [3],
    [2,13,29,29,41,373], [2,3,3,3,3,5,5,5,83,199], [3], [11], [5], [3], [29],
    [2,3,5,5,7,467,683], [3], [5], [2,3,3,97,367,523], [3], [2,2,223,409,919],
    [2,2,3,199,317,443], [3], [13], [7], [3], [73], [5], [3], [2,3,317,347,509], [23], [3], [5],
    [11], [3], [2,5,7,13,373,991], [13], [3], [7], [59], [3], [2,5,5,11,13,17,17,163], [5], [3],
    [11], [7], [3], [5], [2,2,53,71,73,307], [3], [2,2,3,5,5,7,271,593], [19], [3], [17],
    [2,421,467,859], [3], [31], [5], [3], [7], [53], [3], [5], [2,7,7,7,619,797], [3],
    [2,11,163,263,359], [7], [3], [79], [41], [3], [2,3,23,73,73,461], [5], [3], [113], [13],
    [3], [5], [2,2,41,73,79,359], [3], [7], [2,2,7,53,283,809], [3], [103], [2,5,11,17,281,647],
    [3], [2,2,3,5,19,19,41,383], [5], [3], [19], [2,7,131,419,443], [3], [5],
    [2,7,13,61,61,503], [3], [2,5,5,5,5,337,809], [37], [3], [59], [11], [3], [7], [5], [3],
    [17], [2,2,19,71,167,379], [3], [5], [7], [3], [11], [2,2,19,67,239,281], [3], [53], [13],
    [3], [2,2,7,11,17,151,433], [5], [3], [83], [107], [3], [5], [2,2,3,3,3,37,239,359], [3],
    [2,3,11,17,311,983], [2,313,709,773], [3], [97], [7], [3], [43], [5], [3],
    [2,2,7,73,277,607], [2,2,19,43,293,359], [3], [5], [17], [3], [13], [2,2,11,83,307,307],
    [3], [7], [67], [3], [19], [5], [3], [31], [7], [3], [5], [13], [3], [17],
    [2,2,11,113,199,349], [3], [2,11,139,173,653], [29], [3], [2,2,3,137,283,743], [5], [3],
    [7], [11], [3], [5], [23], [3], [37], [7], [3], [2,2,47,47,61,643], [43], [3], [11], [5],
    [3], [13], [31], [3], [5], [2,2,271,373,859], [3], [7], [103], [3], [29], [17], [3], [23],
    [5], [3], [47], [2,3,31,31,131,461], [3], [5], [11], [3], [2,5,41,41,89,233], [71], [3],
    [19], [2,2,31,83,109,311], [3], [7], [5], [3], [11], [2,7,113,461,479], [3], [5], [7], [3],
    [2,2,199,461,953], [59], [3], [13], [53], [3], [2,5,193,397,457], [5], [3],
    [2,2,3,3,3,3,29,89,419], [97], [3], [5], [61], [3], [2,2,3,3,79,281,439], [11], [3], [41],
    [7], [3], [2,311,659,857], [5], [3], [2,2,3,11,17,31,31,163], [17], [3], [5],
    [2,2,3,7,31,167,809], [3], [73], [29], [3], [7], [137], [3], [2,3,11,17,19,61,271], [5],
    [3], [89], [7], [3], [5], [2,7,157,211,761], [3], [19], [2,11,67,263,911], [3],
    [2,3,269,457,479], [11], [3], [2,2,3,5,101,227,257], [5], [3], [7], [13], [3], [5], [31],
    [3], [11], [7], [3], [67], [19], [3], [37], [5], [3], [2,29,47,211,617], [83], [3], [5],
    [47], [3], [7], [17], [3], [109], [2,3,5,7,11,13,13,911], [3], [13], [5], [3],
    [2,13,13,47,73,307], [113], [3], [5], [43], [3], [79], [23], [3], [11], [13], [3], [7], [5],
    [3], [2,2,157,659,863], [41], [3], [5], [7], [3], [2,197,929,977], [2,5,13,19,179,809], [3],
    [2,2,227,577,683], [2,2,7,19,41,61,269], [3], [127], [5], [3], [23], [11], [3], [5], [29],
    [3], [13], [19], [3], [2,2,3,7,13,17,61,317], [7], [3], [11], [5], [3],
    [2,13,17,19,127,337], [67], [3], [5], [13], [3], [61], [2,367,653,751], [3], [7],
    [2,2,11,29,439,643], [3], [41], [5], [3], [17], [7], [3], [5], [11], [3],
    [2,2,3,29,29,83,431], [31], [3], [83], [2,2,3,3,5,5,7,83,691], [3], [2,2,41,101,139,157],
    [5], [3], [7], [23], [3], [5], [53], [3], [2,5,157,389,593], [7], [3], [2,3,11,41,157,853],
    [79], [3], [137], [5], [3]
  ] (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma pc_sq_19049 : pc_sq_from 20049 → pc_sq_from 19049 :=
  pc_sq_step [
    [43], [2,2,5,13,29,127,379], [3], [5], [17], [3], [7], [11], [3], [23], [2,2,179,523,971],
    [3], [2,2,11,131,223,283], [5], [3], [2,2,13,109,149,431], [2,2,5,23,53,109,137], [3], [5],
    [2,17,17,23,67,409], [3], [17], [61], [3], [13], [71], [3], [7], [5], [3], [97], [29], [3],
    [5], [7], [3], [2,3,11,13,13,73,449], [13], [3], [31], [11], [3], [19], [5], [3],
    [2,2,3,163,271,691], [2,2,23,47,193,439], [3], [5], [41], [3], [11], [107], [3],
    [2,53,53,83,787], [7], [3], [2,2,47,53,137,269], [5], [3], [29], [19], [3], [5], [127], [3],
    [2,2,7,17,811,953], [2,3,3,3,3,5,5,13,29,241], [3], [7], [31], [3], [17], [5], [3], [73],
    [7], [3], [5], [2,2,3,3,3,113,167,181], [3], [2,2,3,41,827,907], [2,17,103,109,967], [3],
    [11], [2,2,157,701,839], [3], [47], [5], [3], [7], [2,2,17,47,251,461], [3], [5],
    [2,2,3,3,3,41,193,433], [3], [71], [7], [3], [19], [2,23,59,211,647], [3], [13], [5], [3],
    [2,2,11,23,379,967], [11], [3], [5], [2,5,11,83,109,373], [3], [7], [2,3,3,3,157,193,227],
    [3], [37], [13], [3], [11], [5], [3], [2,2,3,131,311,761], [101], [3], [5], [23], [3],
    [2,3,5,67,241,769], [97], [3], [43], [2,11,233,257,283], [3], [7], [5], [3],
    [2,2,191,557,877], [139], [3], [5], [7], [3], [13], [2,2,7,7,17,223,503], [3], [61], [83],
    [3], [23], [5], [3], [11], [37], [3], [5], [13], [3], [19], [17], [3], [107], [7], [3],
    [2,7,17,19,149,557], [5], [3], [2,2,11,61,181,773], [2,2,3,3,5,17,131,937], [3], [5],
    [2,5,5,5,23,163,401], [3], [2,2,11,19,61,73,101], [11], [3], [7], [19], [3],
    [2,2,5,5,107,151,233], [5], [3], [13], [7], [3], [5], [2,3,3,3,43,229,709], [3],
    [2,353,719,743], [2,337,631,887], [3], [2,2,7,13,13,173,461], [2,7,113,269,887], [3],
    [2,3,17,59,131,479], [5], [3], [7], [2,7,7,61,191,331], [3], [5], [2,2,3,3,13,19,71,599],
    [3], [53], [7], [3], [2,5,5,89,97,877], [11], [3], [2,19,109,109,839], [5], [3],
    [2,29,109,167,359], [2,5,17,29,131,587], [3], [5], [2,2,17,67,139,599], [3], [7],
    [2,5,11,11,29,29,373], [3], [13], [2,3,5,41,43,43,167], [3], [101], [5], [3], [17],
    [2,2,31,47,71,919], [3], [5], [2,3,17,23,241,673], [3], [109], [13], [3], [29], [131], [3],
    [7], [5], [3], [59], [2,3,5,181,199,353], [3], [5], [7], [3], [2,5,5,127,157,383],
    [2,3,17,23,173,941], [3], [11], [113], [3], [2,2,23,149,167,167], [5], [3],
    [2,3,3,3,3,3,13,191,317], [31], [3], [5], [17], [3], [2,2,3,3,3,3,37,43,743], [23], [3],
    [2,73,79,149,223], [7], [3], [2,3,3,3,43,239,691], [5], [3], [19], [11], [3], [5],
    [2,2,421,457,499], [3], [17], [2,3,3,13,103,107,149], [3], [7], [2,19,19,37,37,389], [3],
    [11], [5], [3], [23], [7], [3], [5], [19], [3], [67], [29], [3], [73], [41], [3], [13], [5],
    [3], [7], [43], [3], [5], [11], [3], [2,5,7,59,173,541], [7], [3], [71], [13], [3], [103],
    [5], [3], [11], [2,29,107,139,449], [3], [5], [2,2,19,19,311,863], [3], [7], [47], [3],
    [2,11,11,67,71,337], [2,3,7,7,7,409,461], [3], [17], [5], [3], [2,2,3,3,37,331,881], [23],
    [3], [5], [2,3,3,3,11,17,137,281], [3], [13], [11], [3], [2,2,13,31,283,853], [109], [3],
    [7], [5], [3], [2,3,3,7,23,233,577], [19], [3], [5], [7], [3], [2,2,11,23,61,71,89],
    [2,2,5,5,5,5,239,653], [3], [23], [2,7,7,23,379,457], [3], [2,3,5,17,17,107,421], [5], [3],
    [53], [17], [3], [5], [2,3,5,5,11,293,809], [3], [131], [73], [3], [47], [7], [3],
    [2,2,3,19,47,139,263], [5], [3], [13], [2,3,3,3,3,23,139,757], [3], [5], [29], [3], [11],
    [2,7,7,67,191,313], [3], [7], [2,23,89,197,487], [3], [43], [5], [3], [79], [7], [3], [5],
    [83], [3], [2,2,3,11,43,223,311], [2,23,59,239,607], [3], [89], [23], [3],
    [2,7,11,37,263,263], [5], [3], [7], [2,5,13,79,193,199], [3], [5], [2,2,31,47,241,281], [3],
    [31], [7], [3], [11], [103], [3], [59], [5], [3], [2,2,5,31,37,43,401],
    [2,2,11,179,191,263], [3], [5], [101], [3], [7], [13], [3], [17], [43], [3],
    [2,3,3,73,373,809], [5], [3], [2,2,3,157,251,839], [11], [3], [5], [2,5,5,59,281,479], [3],
    [19], [31], [3], [2,2,3,11,19,19,19,439], [127], [3], [7], [5], [3], [2,29,61,137,821],
    [71], [3], [5], [7], [3], [2,2,23,67,109,593], [2,2,43,59,107,367], [3], [41], [19], [3],
    [2,3,5,13,13,19,41,101], [5], [3], [2,2,3,317,317,331], [13], [3], [5], [11], [3],
    [2,3,3,3,5,5,5,73,811], [2,5,7,13,13,13,23,113], [3], [2,13,97,331,479], [7], [3], [83],
    [5], [3], [11], [2,2,47,73,163,179], [3], [5], [37], [3], [2,13,73,223,947],
    [2,2,7,7,23,113,787], [3], [7], [2,2,359,409,683], [3], [13], [5], [3], [29], [7], [3], [5],
    [2,2,3,19,23,197,389]
  ] (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma pc_sq_20049 : pc_sq_from 21049 → pc_sq_from 20049 :=
  pc_sq_step [
    [3], [2,3,11,37,193,853], [11], [3], [31], [13], [3], [2,5,277,331,439], [5], [3], [7],
    [2,47,67,167,383], [3], [5], [17], [3], [43], [7], [3], [53], [2,2,3,7,7,13,13,31,131], [3],
    [71], [5], [3], [101], [2,5,5,23,409,859], [3], [5], [2,3,3,3,11,23,127,233], [3], [7],
    [2,3,3,3,3,13,241,797], [3], [2,2,3,3,3,3,3,3,3,167,277], [11], [3], [2,2,13,41,257,739],
    [5], [3], [2,61,101,131,251], [41], [3], [5], [13], [3], [11], [2,11,23,29,43,643], [3],
    [2,2,3,7,11,509,863], [2,5,17,37,233,277], [3], [7], [5], [3], [19], [2,2,3,7,7,17,73,557],
    [3], [5], [7], [3], [23], [2,2,13,29,449,601], [3], [2,2,11,127,263,277], [17], [3],
    [2,3,5,157,197,439], [5], [3], [13], [61], [3], [5], [19], [3], [2,3,3,149,233,653], [89],
    [3], [11], [7], [3], [17], [5], [3], [2,3,3,17,67,127,157], [73], [3], [5], [113], [3],
    [2,3,3,5,61,127,587], [2,3,337,443,457], [3], [7], [37], [3], [31], [5], [3],
    [2,5,5,11,11,13,13,401], [7], [3], [5], [47], [3], [2,2,7,103,317,449], [23], [3], [13],
    [2,29,29,467,523], [3], [11], [5], [3], [7], [17], [3], [5], [2,11,181,181,571], [3], [103],
    [7], [3], [2,2,227,631,719], [53], [3], [79], [5], [3], [23], [19], [3], [5], [11], [3],
    [7], [2,17,197,197,313], [3], [2,13,29,661,829], [29], [3], [2,17,193,251,251], [5], [3],
    [11], [2,2,3,3,37,383,811], [3], [5], [2,3,3,3,17,17,41,647], [3], [47], [2,3,313,367,601],
    [3], [2,2,59,89,109,181], [2,3,3,5,29,379,419], [3], [7], [5], [3], [2,2,7,149,277,359],
    [13], [3], [5], [7], [3], [89], [11], [3], [19], [2,3,3,7,23,191,751], [3], [2,463,547,821],
    [5], [3], [2,19,137,257,311], [23], [3], [5], [2,3,281,367,673], [3],
    [2,2,3,3,7,19,167,521], [137], [3], [17], [7], [3], [13], [5], [3], [31],
    [2,2,3,7,19,23,83,137], [3], [5], [107], [3], [2,2,7,37,43,83,113], [2,2,17,71,101,857],
    [3], [7], [11], [3], [113], [5], [3], [41], [7], [3], [5], [97], [3], [11], [59], [3],
    [2,5,7,17,463,761], [2,2,3,3,37,359,877], [3], [2,19,47,467,503], [5], [3], [7], [31], [3],
    [5], [103], [3], [13], [7], [3], [2,2,3,3,3,3,3,3,17,17,499], [2,17,23,593,907], [3], [73],
    [5], [3], [17], [2,2,5,43,43,59,193], [3], [5], [13], [3], [7], [2,2,19,23,433,557], [3],
    [11], [19], [3], [2,67,127,137,181], [5], [3], [2,5,7,7,7,257,479], [2,61,83,179,233], [3],
    [5], [61], [3], [29], [2,2,3,127,421,659], [3], [131], [67], [3], [7], [5], [3], [13], [11],
    [3], [5], [7], [3], [59], [2,71,79,103,367], [3], [43], [2,2,19,89,149,421], [3], [11], [5],
    [3], [37], [2,29,103,211,337], [3], [5], [53], [3], [17], [41], [3], [2,3,11,137,211,223],
    [7], [3], [47], [5], [3], [2,2,5,5,29,191,769], [2,2,3,41,79,97,113], [3], [5], [11], [3],
    [107], [19], [3], [7], [73], [3], [2,2,3,3,43,389,709], [5], [3], [11], [7], [3], [5], [23],
    [3], [2,2,3,3,5,5,5,101,941], [13], [3], [137], [17], [3], [2,2,43,83,89,337], [5], [3],
    [7], [127], [3], [5], [2,2,3,31,47,137,179], [3], [139], [7], [3], [2,3,5,43,443,751],
    [2,7,13,13,419,433], [3], [17], [5], [3], [19], [2,2,5,5,89,109,443], [3], [5], [89], [3],
    [7], [2,7,173,401,443], [3], [2,7,19,37,101,433], [2,5,109,487,811], [3],
    [2,2,3,3,5,61,61,643], [5], [3], [2,2,3,3,53,449,503], [13], [3], [5], [19], [3],
    [2,2,7,7,7,383,821], [2,2,23,89,151,349], [3], [79], [11], [3], [7], [5], [3],
    [2,2,3,5,71,229,443], [17], [3], [5], [7], [3], [11], [71], [3], [2,3,5,23,31,37,547],
    [2,3,181,577,691], [3], [13], [5], [3], [109], [47], [3], [5], [59], [3], [37], [83], [3],
    [67], [7], [3], [19], [5], [3], [2,3,3,3,3,11,13,29,647], [29], [3], [5],
    [2,3,5,5,17,179,953], [3], [23], [31], [3], [7], [41], [3], [2,2,5,5,5,5,5,7,13,383], [5],
    [3], [2,17,151,197,431], [7], [3], [5], [2,3,3,41,43,59,233], [3], [13], [17], [3],
    [2,7,283,307,359], [2,2,3,3,3,3,3,613,733], [3], [2,67,79,149,277], [5], [3], [7], [11],
    [3], [5], [13], [3], [2,3,11,23,401,719], [7], [3], [17], [2,2,61,71,131,193], [3], [11],
    [5], [3], [2,2,3,5,7,31,151,223], [43], [3], [5], [2,2,5,41,647,827], [3], [7], [23], [3],
    [19], [2,2,5,23,73,103,127], [3], [2,3,13,41,313,439], [5], [3], [13], [67], [3], [5], [11],
    [3], [2,3,59,67,67,277], [2,2,3,5,11,11,11,37,149], [3], [31], [139], [3], [7], [5], [3],
    [11], [2,2,3,197,197,947], [3], [5], [7], [3], [2,2,3,5,5,5,5,71,829],
    [2,3,3,17,113,113,113], [3], [2,2,7,79,233,857], [2,3,3,3,7,29,191,211], [3],
    [2,5,23,29,173,383], [5], [3], [17], [2,19,19,41,67,223], [3], [5], [109], [3], [53], [11],
    [3], [13]
  ] (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma pc_sq_21049 : pc_sq_from 22049 → pc_sq_from 21049 :=
  pc_sq_step [
    [7], [3], [37], [5], [3], [2,2,3,3,37,577,577], [2,13,43,617,643], [3], [5],
    [2,2,163,701,971], [3], [19], [13], [3], [7], [107], [3], [29], [5], [3],
    [2,13,13,37,43,827], [7], [3], [5], [17], [3], [2,2,5,5,31,31,41,113], [47], [3],
    [2,11,37,617,887], [11], [3], [43], [5], [3], [7], [2,2,11,11,29,61,521], [3], [5], [37],
    [3], [11], [7], [3], [23], [2,523,631,677], [3], [2,2,17,89,233,317], [5], [3],
    [2,2,3,5,31,37,67,97], [13], [3], [5], [2,2,5,269,271,307], [3], [7],
    [2,2,3,5,31,47,47,109], [3], [61], [2,2,3,3,3,5,7,11,13,829], [3], [31], [5], [3],
    [2,2,11,11,59,113,139], [59], [3], [5], [2,2,5,5,71,191,331], [3], [2,2,3,3,17,19,23,23,73],
    [2,3,13,29,211,941], [3], [11], [17], [3], [7], [5], [3], [127], [2,7,7,7,13,61,827], [3],
    [5], [7], [3], [2,59,109,157,223], [19], [3], [2,3,3,3,3,3,11,271,311], [13], [3], [17],
    [5], [3], [67], [11], [3], [5], [2,11,19,19,113,503], [3], [79], [53], [3], [29], [7], [3],
    [11], [5], [3], [2,3,5,5,59,79,647], [89], [3], [5], [2,2,3,3,3,17,19,19,683], [3], [13],
    [2,2,29,73,89,601], [3], [7], [61], [3], [107], [5], [3], [19], [7], [3], [5], [11], [3],
    [101], [2,5,7,7,7,151,877], [3], [2,13,109,223,719], [2,2,3,3,3,3,5,47,47,127], [3],
    [2,17,71,331,569], [5], [3], [7], [83], [3], [5], [19], [3], [2,2,29,47,103,811], [7], [3],
    [2,2,13,131,151,443], [37], [3], [131], [5], [3], [13], [41], [3], [5], [23], [3], [7],
    [11], [3], [2,23,71,181,773], [2,2,29,31,149,853], [3], [2,3,5,167,263,347], [5], [3], [73],
    [2,3,349,353,619], [3], [5], [2,2,3,3,17,31,59,409], [3], [2,2,3,5,5,5,503,607], [17], [3],
    [2,2,5,67,569,601], [79], [3], [7], [5], [3], [2,2,3,23,37,167,269], [31], [3], [5], [7],
    [3], [29], [2,2,17,37,41,61,73], [3], [13], [11], [3], [41], [5], [3], [89], [19], [3], [5],
    [43], [3], [11], [13], [3], [2,2,3,3,137,233,401], [7], [3], [109], [5], [3], [47],
    [2,5,5,5,13,13,67,163], [3], [5], [2,3,3,167,383,401], [3], [2,2,139,859,967],
    [2,7,149,229,967], [3], [7], [2,5,13,107,149,223], [3], [2,3,3,7,11,13,67,383], [5], [3],
    [137], [7], [3], [5], [2,3,3,3,5,5,5,107,641], [3], [2,2,3,3,5,19,191,709],
    [2,5,13,31,137,839], [3], [11], [2,2,23,59,103,829], [3], [61], [5], [3], [7], [13], [3],
    [5], [29], [3], [23], [7], [3], [2,7,149,331,673], [2,43,71,103,739], [3],
    [2,2,3,5,131,149,397], [5], [3], [2,17,31,449,983], [11], [3], [5], [2,2,5,173,197,683],
    [3], [7], [113], [3], [2,17,17,19,151,281], [2,17,41,367,911], [3], [11], [5], [3],
    [2,2,3,71,557,983], [2,431,613,883], [3], [5], [17], [3], [2,19,109,137,823],
    [2,2,5,89,397,661], [3], [2,3,3,5,7,43,47,367], [13], [3], [7], [5], [3], [43], [97], [3],
    [5], [7], [3], [17], [23], [3], [2,2,19,37,281,593], [2,2,17,139,179,277], [3], [59], [5],
    [3], [11], [2,419,677,827], [3], [5], [47], [3], [13], [2,2,13,29,331,941], [3], [53], [7],
    [3], [2,2,3,13,23,283,463], [5], [3], [23], [109], [3], [5], [13], [3],
    [2,2,5,5,5,5,5,101,373], [11], [3], [7], [17], [3], [2,79,79,179,211], [5], [3], [37], [7],
    [3], [5], [2,2,3,3,83,239,661], [3], [31], [103], [3], [2,2,5,5,67,97,727],
    [2,2,5,151,167,937], [3], [17], [5], [3], [7], [2,13,13,17,281,293], [3], [5],
    [2,2,13,107,241,353], [3], [47], [7], [3], [2,11,193,241,463], [11], [3],
    [2,29,113,151,479], [5], [3], [29], [23], [3], [5], [2,17,109,211,607], [3], [7], [19], [3],
    [71], [2,3,13,47,227,571], [3], [2,2,11,31,563,619], [5], [3], [113], [17], [3], [5],
    [2,19,109,151,761], [3], [2,353,769,877], [139], [3], [13], [83], [3], [7], [5], [3],
    [2,2,13,127,257,281], [2,2,311,547,701], [3], [5], [7], [3], [2,2,7,67,307,829], [13], [3],
    [11], [2,3,7,11,31,73,457], [3], [2,2,5,73,443,739], [5], [3], [19], [2,13,193,199,479],
    [3], [5], [131], [3], [2,2,11,17,41,67,233], [79], [3], [43], [7], [3],
    [2,3,7,7,19,239,359], [5], [3], [61], [11], [3], [5], [19], [3], [2,2,7,29,593,997], [17],
    [3], [7], [23], [3], [11], [5], [3], [2,509,563,839], [7], [3], [5], [2,3,3,3,61,347,421],
    [3], [37], [2,47,103,223,223], [3], [17], [47], [3], [29], [5], [3], [7],
    [2,2,17,23,43,71,101], [3], [5], [11], [3], [127], [7], [3], [2,31,83,127,739], [31], [3],
    [13], [5], [3], [11], [2,2,5,139,197,883], [3], [5], [2,2,17,127,179,313], [3], [7],
    [2,2,3,5,61,349,379], [3], [59], [13], [3], [2,3,317,373,683], [5], [3], [97], [19], [3],
    [5], [2,3,13,73,139,613], [3], [2,2,3,3,3,29,241,643], [11], [3], [2,3,7,13,53,97,173],
    [2,31,61,167,769], [3], [7], [5], [3]
  ] (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma pc_sq_22049 : pc_sq_from 23049 → pc_sq_from 22049 :=
  pc_sq_step [
    [17], [2,3,3,17,17,151,619], [3], [5], [7], [3], [13], [2,3,3,5,13,541,769], [3],
    [2,2,7,157,257,431], [29], [3], [2,19,71,359,503], [5], [3], [2,2,13,127,223,331], [71],
    [3], [5], [13], [3], [2,2,23,97,149,367], [2,3,137,631,941], [3], [19], [7], [3], [23], [5],
    [3], [2,2,7,7,109,137,167], [2,2,7,103,179,947], [3], [5], [17], [3], [11],
    [2,2,5,61,467,859], [3], [7], [2,2,7,31,37,79,193], [3], [2,2,11,13,61,101,139], [5], [3],
    [13], [7], [3], [5], [2,7,43,877,929], [3], [17], [2,3,3,5,107,131,389], [3],
    [2,5,5,5,5,607,647], [2,3,3,29,67,101,139], [3], [37], [5], [3], [7], [2,43,89,149,431],
    [3], [5], [67], [3], [41], [7], [3], [11], [2,2,307,587,683], [3], [2,2,3,3,5,11,251,991],
    [5], [3], [79], [149], [3], [5], [53], [3], [7], [97], [3], [13], [17], [3], [71], [5], [3],
    [2,59,149,157,179], [11], [3], [5], [37], [3], [23], [13], [3], [2,7,199,349,509], [19],
    [3], [7], [5], [3], [2,2,7,17,61,113,151], [113], [3], [5], [7], [3],
    [2,3,3,3,3,3,17,173,347], [2,2,3,3,7,37,83,641], [3], [2,5,5,37,313,857], [2,11,79,353,809],
    [3], [2,2,13,71,181,743], [5], [3], [31], [2,7,11,23,151,929], [3], [5], [11], [3], [29],
    [2,2,419,463,641], [3], [2,2,11,19,71,83,101], [7], [3], [53], [5], [3], [11], [13], [3],
    [5], [83], [3], [137], [23], [3], [7], [89], [3], [2,2,5,5,5,5,5,5,7,7,163], [5], [3],
    [2,2,3,191,359,607], [7], [3], [5], [79], [3], [59], [11], [3], [2,5,241,251,827],
    [2,2,3,59,769,919], [3], [13], [5], [3], [7], [2,2,3,5,5,5,5,5,19,19,37], [3], [5], [61],
    [3], [2,3,179,577,809], [7], [3], [2,3,5,5,23,347,419], [13], [3], [43], [5], [3],
    [2,2,5,211,257,463], [73], [3], [5], [29], [3], [7], [17], [3], [41], [11], [3],
    [2,2,3,271,271,571], [5], [3], [19], [2,3,3,3,97,127,757], [3], [5], [2,2,11,31,521,709],
    [3], [11], [2,7,17,19,23,37,131], [3], [17], [37], [3], [7], [5], [3], [2,3,3,11,53,73,659],
    [23], [3], [5], [7], [3], [2,2,5,71,479,743], [2,23,79,367,379], [3], [113], [43], [3],
    [83], [5], [3], [149], [2,23,53,281,739], [3], [5], [71], [3], [2,3,3,3,17,557,991], [47],
    [3], [11], [7], [3], [101], [5], [3], [13], [2,19,29,557,827], [3], [5], [31], [3],
    [2,3,5,37,37,89,139], [2,2,3,7,89,101,673], [3], [7], [2,43,73,109,743], [3], [19], [5],
    [3], [17], [7], [3], [5], [2,2,3,3,5,13,283,769], [3], [2,2,3,3,71,241,827],
    [2,2,23,61,163,557], [3], [107], [67], [3], [11], [5], [3], [7], [19], [3], [5], [59], [3],
    [97], [7], [3], [13], [23], [3], [2,11,157,317,467], [5], [3], [2,5,89,607,947],
    [2,3,5,7,19,257,499], [3], [5], [11], [3], [7], [13], [3], [2,2,5,5,7,757,967],
    [2,3,3,3,3,7,41,73,151], [3], [2,3,5,173,173,571], [5], [3], [11], [2,2,419,443,691], [3],
    [5], [139], [3], [17], [131], [3], [19], [2,7,13,19,181,821], [3], [7], [5], [3],
    [2,3,29,67,157,281], [37], [3], [5], [7], [3], [2,3,3,3,5,7,331,823], [11], [3],
    [2,2,3,103,431,967], [2,2,29,41,127,853], [3], [73], [5], [3], [2,23,29,571,677], [13], [3],
    [5], [2,5,173,313,953], [3], [2,11,11,19,19,19,311], [31], [3], [2,2,5,7,19,281,691], [7],
    [3], [127], [5], [3], [2,11,23,67,101,151], [2,2,3,5,61,229,617], [3], [5], [23], [3],
    [2,2,3,3,3,5,19,61,827], [61], [3], [7], [11], [3], [13], [5], [3], [2,3,199,509,853], [7],
    [3], [5], [2,5,61,853,997], [3], [11], [2,11,23,23,103,433], [3], [2,487,601,887], [13],
    [3], [23], [5], [3], [7], [151], [3], [5], [2,2,5,5,11,19,41,607], [3],
    [2,2,5,5,17,19,89,181], [7], [3], [2,97,101,163,163], [19], [3], [29], [5], [3], [37], [17],
    [3], [5], [41], [3], [7], [53], [3], [11], [73], [3], [2,2,3,7,11,19,151,197], [5], [3],
    [2,3,29,31,157,617], [2,3,277,383,821], [3], [5], [13], [3], [2,2,5,11,41,103,563], [89],
    [3], [2,2,3,3,3,11,23,107,179], [137], [3], [7], [5], [3], [47], [11], [3], [5], [7], [3],
    [2,2,3,3,3,3,5,5,5,23,563], [37], [3], [2,2,5,41,659,971], [31], [3], [11], [5], [3], [13],
    [2,2,29,71,227,281], [3], [5], [101], [3], [23], [17], [3], [2,19,59,461,509], [7], [3],
    [2,5,5,19,31,61,293], [5], [3], [53], [59], [3], [5], [11], [3], [2,3,11,11,41,89,199],
    [2,2,29,71,73,877], [3], [7], [103], [3], [2,2,43,61,179,281], [5], [3], [11], [7], [3],
    [5], [127], [3], [83], [2,2,3,3,5,7,47,79,113], [3], [13], [109], [3], [2,5,11,23,283,739],
    [5], [3], [7], [2,353,797,941], [3], [5], [2,13,103,337,587], [3], [2,2,3,197,373,601], [7],
    [3], [2,2,3,5,7,11,17,43,157], [2,2,3,271,313,521], [3], [31], [5], [3],
    [2,11,11,31,139,509], [2,2,13,17,41,97,151], [3], [5], [19]
  ] (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma pc_sq_23049 : pc_sq_from 24049 → pc_sq_from 23049 :=
  pc_sq_step [
    [3], [7], [2,2,3,3,19,19,103,397], [3], [2,2,29,43,197,541], [2,3,5,47,557,677], [3],
    [2,3,3,3,7,43,43,761], [5], [3], [17], [2,11,167,317,457], [3], [5], [47], [3],
    [2,23,151,271,283], [41], [3], [2,3,7,7,23,23,23,149], [11], [3], [7], [5], [3],
    [2,2,3,3,3,61,109,743], [13], [3], [5], [7], [3], [11], [29], [3], [2,7,17,29,139,557],
    [61], [3], [19], [5], [3], [101], [2,3,239,509,733], [3], [5], [17], [3], [73],
    [2,7,173,251,881], [3], [79], [7], [3], [13], [5], [3], [2,5,5,149,193,373], [19], [3], [5],
    [2,2,23,109,109,491], [3], [17], [2,2,3,13,83,113,367], [3], [7], [13], [3], [97], [5], [3],
    [2,2,11,11,11,13,17,457], [7], [3], [5], [2,3,5,73,277,887], [3], [2,2,211,719,887],
    [2,3,29,59,229,229], [3], [23], [2,2,13,19,67,79,103], [3], [139], [5], [3], [7], [11], [3],
    [5], [2,31,127,131,523], [3], [13], [7], [3], [19], [17], [3], [11], [5], [3], [67],
    [2,2,3,3,83,227,797], [3], [5], [13], [3], [7], [43], [3], [53], [2,17,29,41,59,227], [3],
    [17], [5], [3], [2,3,3,5,71,137,619], [31], [3], [5], [11], [3], [2,2,5,5,5,5,7,139,223],
    [2,2,3,3,3,7,7,157,653], [3], [2,2,389,569,613], [23], [3], [7], [5], [3], [11],
    [2,5,5,97,199,563], [3], [5], [7], [3], [2,5,103,619,853], [83], [3], [2,3,3,271,331,337],
    [41], [3], [2,7,71,677,809], [5], [3], [2,2,7,7,7,23,41,421], [17], [3], [5], [37], [3],
    [19], [11], [3], [2,2,3,3,3,3,3,19,109,271], [7], [3], [61], [5], [3], [2,7,47,911,911],
    [2,41,127,179,293], [3], [5], [97], [3], [103], [67], [3], [7], [19], [3], [149], [5], [3],
    [2,2,3,5,107,107,797], [7], [3], [5], [89], [3], [41], [13], [3], [2,3,13,13,29,29,643],
    [11], [3], [59], [5], [3], [7], [2,2,31,71,127,491], [3], [5], [23], [3], [11], [7], [3],
    [2,59,101,193,239], [131], [3], [47], [5], [3], [2,7,7,11,29,29,607], [29], [3], [5], [31],
    [3], [7], [2,7,7,89,181,349], [3], [17], [53], [3], [23], [5], [3], [83], [13], [3], [5],
    [2,2,31,31,31,41,113], [3], [71], [19], [3], [11], [2,2,23,37,179,907], [3], [7], [5], [3],
    [29], [43], [3], [5], [7], [3], [2,5,5,7,19,139,599], [101], [3], [2,7,167,313,757],
    [2,5,7,17,467,997], [3], [13], [5], [3], [2,7,229,269,643], [11], [3], [5],
    [2,2,3,11,11,461,829], [3], [2,2,11,29,43,67,151], [2,2,7,41,563,859], [3],
    [2,2,11,59,349,613], [7], [3], [11], [5], [3], [17], [2,11,181,311,449], [3], [5], [103],
    [3], [31], [2,2,3,5,107,181,479], [3], [7], [2,5,31,31,167,347], [3], [2,3,19,53,137,673],
    [5], [3], [2,3,11,19,19,149,157], [7], [3], [5], [11], [3], [13], [2,2,19,19,601,643], [3],
    [2,2,17,29,29,43,227], [2,2,13,67,191,839], [3], [2,2,239,733,797], [5], [3], [7], [47],
    [3], [5], [13], [3], [67], [7], [3], [41], [59], [3], [2,3,7,31,43,73,137], [5], [3],
    [2,59,61,223,349], [2,2,3,3,3,17,43,47,151], [3], [5], [2,3,17,17,379,853], [3], [7], [11],
    [3], [2,3,3,3,59,229,769], [2,2,3,3,59,349,757], [3], [19], [5], [3], [13], [137], [3], [5],
    [151], [3], [131], [23], [3], [37], [2,2,13,47,383,601], [3], [7], [5], [3], [61], [19],
    [3], [5], [7], [3], [2,2,3,13,19,29,79,83], [2,5,257,421,521], [3], [2,2,3,5,7,29,67,691],
    [11], [3], [2,2,3,13,13,29,53,181], [5], [3], [23], [2,2,3,3,5,11,19,43,349], [3], [5],
    [2,2,3,5,61,157,983], [3], [11], [2,7,23,59,151,197], [3], [13], [7], [3], [17], [5], [3],
    [2,2,7,7,7,23,79,227], [37], [3], [5], [53], [3], [2,2,13,13,13,73,883], [13], [3], [7],
    [29], [3], [2,3,3,83,491,773], [5], [3], [2,7,199,269,757], [7], [3], [5],
    [2,2,7,163,173,719], [3], [2,2,277,547,937], [2,2,5,73,563,691], [3], [11], [31], [3],
    [113], [5], [3], [7], [17], [3], [5], [2,7,163,461,541], [3], [107], [7], [3], [29],
    [2,2,7,179,197,577], [3], [2,7,7,13,43,101,103], [5], [3], [2,19,41,509,719], [11], [3],
    [5], [2,2,13,13,17,131,379], [3], [7], [2,3,181,577,911], [3], [23], [2,2,397,457,787], [3],
    [11], [5], [3], [2,3,3,3,7,7,349,619], [2,2,3,3,5,5,23,71,389], [3], [5],
    [2,2,3,3,19,23,103,353], [3], [19], [47], [3], [71], [2,3,5,23,23,109,331], [3], [7], [5],
    [3], [37], [89], [3], [5], [7], [3], [43], [17], [3], [2,2,13,47,449,523], [13], [3], [31],
    [5], [3], [11], [2,2,3,3,5,5,11,127,457], [3], [5], [2,3,137,761,919], [3],
    [2,11,223,251,467], [29], [3], [17], [7], [3], [2,2,3,5,71,163,829], [5], [3], [103],
    [2,2,7,179,281,409], [3], [5], [2,2,23,31,397,509], [3], [13], [11], [3], [7],
    [2,5,7,61,167,809], [3], [2,5,5,5,73,103,307], [5], [3], [2,31,37,293,859], [7], [3], [5],
    [13], [3], [29], [2,3,31,53,191,307], [3], [139]
  ] (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma pc_sq_24049 : pc_sq_from 25049 → pc_sq_from 24049 :=
  pc_sq_step [
    [2,3,3,83,521,743], [3], [67], [5], [3], [7], [2,2,19,107,257,277], [3], [5], [41], [3],
    [2,5,229,503,503], [7], [3], [2,2,3,3,23,23,61,499], [11], [3], [2,3,7,13,13,101,809], [5],
    [3], [13], [2,5,29,59,107,317], [3], [5], [2,47,61,131,773], [3], [7],
    [2,2,3,5,31,53,71,83], [3], [2,2,19,41,283,659], [2,7,11,31,211,577], [3],
    [2,3,383,503,503], [5], [3], [89], [2,19,71,223,967], [3], [5], [23], [3], [59],
    [2,2,3,17,17,307,547], [3], [2,13,83,499,541], [101], [3], [7], [5], [3], [19],
    [2,5,5,47,283,877], [3], [5], [7], [3], [37], [73], [3], [11], [2,2,3,3,3,3,3,7,293,293],
    [3], [23], [5], [3], [2,3,3,3,23,53,83,107], [2,11,43,751,823], [3], [5], [19], [3], [17],
    [13], [3], [2,17,43,43,67,139], [7], [3], [2,29,83,271,449], [5], [3], [43], [11], [3], [5],
    [61], [3], [53], [2,2,3,3,3,19,19,101,149], [3], [7], [2,3,61,73,127,173], [3], [11], [5],
    [3], [2,2,3,3,7,7,7,7,7,971], [7], [3], [5], [2,71,101,179,229], [3], [2,2,5,101,347,839],
    [79], [3], [127], [17], [3], [19], [5], [3], [7], [13], [3], [5], [11], [3],
    [2,2,11,11,17,137,523], [7], [3], [149], [107], [3], [17], [5], [3], [11], [19], [3], [5],
    [109], [3], [7], [41], [3], [2,29,37,379,727], [83], [3], [13], [5], [3],
    [2,3,47,53,199,199], [29], [3], [5], [2,563,593,887], [3], [101], [11], [3], [97], [13],
    [3], [7], [5], [3], [2,2,7,197,263,409], [17], [3], [5], [7], [3], [2,2,3,3,43,593,647],
    [2,5,311,409,467], [3], [19], [2,7,7,13,613,761], [3], [37], [5], [3], [29],
    [2,2,5,5,41,373,389], [3], [5], [31], [3], [13], [23], [3], [2,17,139,241,523], [7], [3],
    [2,5,37,43,47,797], [5], [3], [2,5,5,19,23,29,941], [2,2,31,53,103,881], [3], [5], [13],
    [3], [11], [53], [3], [7], [2,2,3,3,3,3,59,157,199], [3], [2,3,13,59,131,991], [5], [3],
    [23], [7], [3], [5], [37], [3], [61], [17], [3], [43], [2,2,3,223,229,977], [3],
    [2,3,7,103,167,829], [5], [3], [7], [2,2,3,3,3,3,13,263,541], [3], [5], [47], [3], [19],
    [7], [3], [11], [2,2,3,5,43,353,659], [3], [107], [5], [3], [2,2,3,7,13,13,17,19,131],
    [127], [3], [5], [2,2,13,47,331,743], [3], [7], [137], [3], [2,31,127,241,317], [19], [3],
    [2,2,5,101,401,743], [5], [3], [53], [11], [3], [5], [2,2,3,3,37,463,977], [3],
    [2,2,5,79,433,881], [43], [3], [13], [41], [3], [7], [5], [3], [79], [2,5,11,19,19,23,661],
    [3], [5], [7], [3], [47], [13], [3], [23], [67], [3], [2,2,11,193,229,311], [5], [3], [17],
    [73], [3], [5], [11], [3], [2,2,11,127,283,383], [151], [3], [103], [7], [3],
    [2,7,11,73,199,271], [5], [3], [11], [2,3,5,7,23,23,43,127], [3], [5], [71], [3], [41],
    [19], [3], [7], [157], [3], [89], [5], [3], [2,2,3,3,13,19,19,59,61], [7], [3], [5], [17],
    [3], [2,2,3,269,409,461], [11], [3], [2,5,7,41,331,641], [23], [3], [2,2,359,571,743], [5],
    [3], [7], [2,3,223,673,677], [3], [5], [2,2,23,37,233,769], [3], [17], [7], [3], [31],
    [2,13,17,41,59,571], [3], [13], [5], [3], [19], [59], [3], [5], [79], [3], [7],
    [2,2,7,13,19,241,367], [3], [29], [11], [3], [109], [5], [3], [2,2,17,61,149,991], [53],
    [3], [5], [19], [3], [11], [2,2,3,5,11,19,107,457], [3], [2,3,3,3,3,3,3,31,41,331], [17],
    [3], [7], [5], [3], [71], [2,2,3,3,5,11,523,593], [3], [5], [7], [3], [13],
    [2,2,7,7,7,53,79,107], [3], [137], [2,2,3,37,97,109,131], [3], [17], [5], [3],
    [2,3,3,241,337,421], [43], [3], [5], [13], [3], [2,3,5,5,11,19,43,457], [103], [3], [11],
    [7], [3], [19], [5], [3], [59], [2,79,83,211,223], [3], [5], [2,3,3,3,3,5,17,107,419], [3],
    [2,3,3,7,7,19,43,857], [29], [3], [7], [2,2,3,3,71,419,577], [3], [23], [5], [3], [13], [7],
    [3], [5], [2,5,223,359,773], [3], [139], [149], [3], [41], [2,5,7,163,233,233], [3], [11],
    [5], [3], [7], [37], [3], [5], [2,3,229,509,887], [3], [29], [7], [3], [2,2,11,127,241,461],
    [2,5,13,13,461,797], [3], [2,2,3,3,11,107,107,137], [5], [3], [97], [107], [3], [5], [11],
    [3], [7], [2,3,31,53,223,283], [3], [13], [61], [3], [2,5,13,47,181,563], [5], [3], [11],
    [109], [3], [5], [2,19,43,433,881], [3], [2,2,3,17,41,127,587], [13], [3],
    [2,3,37,37,173,439], [2,2,3,19,29,197,479], [3], [7], [5], [3], [2,13,227,241,439], [67],
    [3], [5], [7], [3], [23], [11], [3], [17], [89], [3], [2,3,283,607,607], [5], [3], [127],
    [131], [3], [5], [29], [3], [2,2,3,31,97,97,179], [2,7,107,563,743], [3],
    [2,3,3,3,31,31,47,257], [7], [3], [79], [5], [3]
  ] (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma pc_sq_25049 : pc_sq_from 26049 → pc_sq_from 25049 :=
  pc_sq_step [
    [37], [13], [3], [5], [2,3,3,5,11,47,103,131], [3], [19], [71], [3], [7], [11], [3],
    [2,47,83,197,409], [5], [3], [31], [7], [3], [5], [2,2,3,3,53,499,661], [3], [11], [23],
    [3], [2,2,3,257,331,617], [19], [3], [13], [5], [3], [7], [2,2,5,149,457,463], [3], [5],
    [2,3,3,41,43,103,193], [3], [2,2,3,7,41,41,41,109], [7], [3], [2,5,37,37,107,431], [13],
    [3], [41], [5], [3], [23], [31], [3], [5], [2,3,379,487,571], [3], [7],
    [2,5,13,139,157,223], [3], [11], [139], [3], [2,3,227,619,751], [5], [3],
    [2,2,3,5,5,5,7,23,43,61], [2,3,3,5,5,11,149,859], [3], [5], [17], [3], [13],
    [2,2,3,23,23,283,353], [3], [89], [2,2,3,199,389,683], [3], [7], [5], [3], [113], [11], [3],
    [5], [7], [3], [17], [19], [3], [151], [2,11,19,41,43,863], [3], [11], [5], [3],
    [2,2,3,5,11,41,43,547], [23], [3], [5], [2,2,5,7,31,257,571], [3], [43],
    [2,2,17,71,271,487], [3], [2,2,3,277,337,569], [7], [3], [2,2,3,281,281,673], [5], [3],
    [13], [2,5,5,5,29,283,311], [3], [5], [11], [3], [37], [127], [3], [7], [17], [3], [131],
    [5], [3], [11], [7], [3], [5], [41], [3], [2,3,199,653,821], [2,2,19,61,197,701], [3],
    [2,2,3,257,281,739], [2,5,191,443,757], [3], [17], [5], [3], [7], [2,19,89,293,647], [3],
    [5], [19], [3], [73], [7], [3], [13], [2,41,73,283,379], [3], [2,2,3,3,3,7,7,157,773], [5],
    [3], [2,2,13,127,149,653], [101], [3], [5], [2,2,17,29,571,571], [3], [7], [13], [3],
    [2,7,11,11,13,61,479], [23], [3], [2,2,3,13,41,251,401], [5], [3], [41], [17], [3], [5],
    [53], [3], [2,3,271,521,761], [67], [3], [109], [11], [3], [7], [5], [3], [2,3,383,499,563],
    [2,2,7,41,743,757], [3], [5], [7], [3], [11], [2,5,19,31,197,557], [3], [47], [59], [3],
    [29], [5], [3], [2,11,103,353,809], [13], [3], [5], [2,2,7,163,337,421], [3], [31],
    [2,2,3,19,31,151,607], [3], [2,2,3,23,61,61,631], [7], [3], [2,37,127,149,463], [5], [3],
    [2,2,7,173,359,373], [2,31,37,389,727], [3], [5], [73], [3], [83], [17], [3], [7], [71],
    [3], [13], [5], [3], [43], [7], [3], [5], [23], [3], [97], [31], [3], [17], [13], [3],
    [2,7,173,449,599], [5], [3], [7], [11], [3], [5], [2,2,3,29,83,107,211], [3],
    [2,5,5,7,19,233,421], [7], [3], [59], [29], [3], [11], [5], [3], [61],
    [2,2,3,13,73,103,557], [3], [5], [37], [3], [7], [107], [3], [2,2,5,5,7,23,41,991],
    [2,2,3,3,3,3,43,151,311], [3], [2,5,11,47,277,457], [5], [3], [2,2,7,7,23,337,431], [157],
    [3], [5], [11], [3], [2,2,13,67,313,601], [2,3,7,7,67,107,311], [3], [29],
    [2,3,3,5,5,47,101,307], [3], [7], [5], [3], [11], [2,2,7,11,19,223,503], [3], [5], [7], [3],
    [19], [2,2,5,17,19,19,53,101], [3], [31], [2,2,13,101,257,487], [3], [2,2,11,83,401,449],
    [5], [3], [13], [113], [3], [5], [2,7,199,349,677], [3], [67], [11], [3],
    [2,2,5,233,373,379], [7], [3], [2,2,3,5,109,179,563], [5], [3], [2,2,3,13,13,541,601], [61],
    [3], [5], [17], [3], [23], [2,29,29,601,653], [3], [7], [31], [3], [2,2,7,61,461,839], [5],
    [3], [47], [7], [3], [5], [2,3,3,7,11,673,709], [3], [17], [29], [3], [13], [11], [3],
    [2,2,3,173,467,683], [5], [3], [7], [2,3,3,5,17,29,109,137], [3], [5], [2,3,3,37,43,79,293],
    [3], [11], [7], [3], [43], [2,73,109,173,241], [3], [2,5,5,41,569,569], [5], [3], [73],
    [2,3,13,31,457,601], [3], [5], [149], [3], [7], [19], [3], [107], [17], [3],
    [2,3,5,19,19,19,53,61], [5], [3], [2,7,7,7,11,193,457], [2,3,73,73,109,191], [3], [5],
    [131], [3], [53], [83], [3], [11], [2,2,29,67,199,431], [3], [7], [5], [3], [23], [13], [3],
    [5], [7], [3], [2,2,13,89,223,647], [43], [3], [2,2,3,7,19,641,653], [2,2,19,61,167,863],
    [3], [103], [5], [3], [19], [11], [3], [5], [2,2,5,5,5,5,7,13,17,173], [3], [41],
    [2,2,29,73,137,577], [3], [113], [7], [3], [11], [5], [3], [2,3,3,79,643,733], [17], [3],
    [5], [19], [3], [59], [2,2,359,659,709], [3], [7], [13], [3], [2,2,3,211,509,521], [5], [3],
    [2,29,47,263,937], [7], [3], [5], [11], [3], [2,2,17,17,29,31,647], [2,3,443,503,503], [3],
    [37], [2,3,5,5,23,23,61,139], [3], [2,3,11,31,41,71,113], [5], [3], [7],
    [2,3,13,139,179,347], [3], [5], [101], [3], [13], [7], [3], [23], [2,2,53,67,197,241], [3],
    [19], [5], [3], [83], [2,2,5,19,43,101,409], [3], [5], [13], [3], [7], [11], [3],
    [2,2,5,5,5,7,353,547], [2,2,269,733,857], [3], [2,13,269,277,349], [5], [3], [31], [19],
    [3], [5], [2,3,3,7,23,311,751], [3], [2,2,53,101,103,307], [53], [3], [17],
    [2,31,73,181,827], [3], [7], [5], [3], [13], [2,2,5,97,431,811], [3], [5], [7]
  ] (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma pc_sq_26049 : pc_sq_from 27049 → pc_sq_from 26049 :=
  pc_sq_step [
    [3], [109], [2,19,61,349,839], [3], [71], [11], [3], [67], [5], [3], [131], [29], [3], [5],
    [89], [3], [11], [2,2,5,11,71,97,449], [3], [19], [7], [3], [97], [5], [3],
    [2,2,421,601,673], [43], [3], [5], [2,2,3,277,379,541], [3], [2,7,7,11,23,31,887],
    [2,2,3,7,31,401,653], [3], [7], [2,3,5,103,277,797], [3], [151], [5], [3], [17], [7], [3],
    [5], [59], [3], [2,19,43,541,773], [13], [3], [11], [79], [3], [2,2,3,3,3,3,7,7,67,643],
    [5], [3], [7], [2,41,41,251,811], [3], [5], [137], [3], [2,2,5,5,13,29,37,491], [7], [3],
    [2,2,3,229,389,641], [47], [3], [2,2,3,7,61,353,379], [5], [3], [2,3,5,17,23,59,991], [11],
    [3], [5], [17], [3], [7], [2,3,3,103,547,677], [3], [73], [2,2,3,3,7,29,193,487], [3], [11],
    [5], [3], [157], [13], [3], [5], [2,11,53,619,953], [3], [17], [37], [3],
    [2,5,31,31,83,863], [19], [3], [7], [5], [3], [2,3,11,17,661,929], [2,2,19,23,479,823], [3],
    [5], [7], [3], [2,2,7,13,59,163,197], [2,2,5,31,41,43,631], [3], [2,653,653,809], [109],
    [3], [13], [5], [3], [11], [41], [3], [5], [97], [3], [61], [2,2,3,3,5,53,233,311], [3],
    [2,5,53,61,73,293], [7], [3], [29], [5], [3], [2,29,67,277,643], [83], [3], [5],
    [2,13,23,41,47,601], [3], [2,2,3,3,139,167,829], [11], [3], [7], [113], [3], [17], [5], [3],
    [2,2,3,3,3,3,3,827,863], [7], [3], [5], [2,2,211,863,953], [3], [13], [19], [3],
    [2,2,5,73,487,977], [43], [3], [41], [5], [3], [7], [2,23,59,257,997], [3], [5], [13], [3],
    [23], [7], [3], [2,2,421,643,643], [11], [3], [2,2,3,3,3,13,547,907], [5], [3],
    [2,2,5,19,19,263,367], [17], [3], [5], [2,2,5,5,53,149,883], [3], [7], [61], [3],
    [2,2,5,71,503,977], [29], [3], [2,2,7,79,547,577], [5], [3], [13], [2,2,293,719,829], [3],
    [5], [2,3,19,73,137,613], [3], [137], [31], [3], [53], [2,2,5,5,67,131,797], [3], [7], [5],
    [3], [2,3,41,59,139,347], [47], [3], [5], [7], [3], [103], [23], [3], [11],
    [2,2,3,3,31,647,971], [3], [71], [5], [3], [2,3,41,109,137,191], [59], [3], [5],
    [2,11,19,19,109,811], [3], [2,467,829,907], [17], [3], [13], [7], [3],
    [2,2,3,3,3,3,73,113,263], [5], [3], [23], [11], [3], [5], [41], [3], [43], [13], [3], [7],
    [2,2,17,113,151,607], [3], [11], [5], [3], [139], [7], [3], [5], [2,2,7,7,61,61,967], [3],
    [2,3,11,71,151,997], [101], [3], [31], [163], [3], [2,2,307,709,811], [5], [3], [7], [19],
    [3], [5], [11], [3], [2,2,3,3,13,17,181,491], [7], [3], [2,3,11,11,11,101,877], [67], [3],
    [37], [5], [3], [11], [13], [3], [5], [43], [3], [7], [79], [3], [2,2,3,3,5,47,181,463],
    [31], [3], [2,3,3,7,37,353,431], [5], [3], [17], [2,2,3,307,383,503], [3], [5],
    [2,2,19,101,233,397], [3], [29], [11], [3], [19], [53], [3], [7], [5], [3],
    [2,7,181,467,601], [149], [3], [5], [7], [3], [2,2,3,359,373,443], [2,2,11,89,281,647], [3],
    [2,11,37,83,83,127], [13], [3], [2,29,127,197,491], [5], [3], [2,5,5,41,463,751],
    [2,13,173,353,449], [3], [5], [17], [3], [2,3,13,43,281,757], [2,2,29,31,31,37,173], [3],
    [2,2,389,647,709], [7], [3], [2,2,11,31,41,113,113], [5], [3], [2,5,29,37,139,479],
    [2,2,5,5,5,7,11,67,277], [3], [5], [2,5,5,101,353,401], [3], [11], [47], [3], [7], [23],
    [3], [31], [5], [3], [2,2,3,3,3,103,191,337], [7], [3], [5], [13], [3], [19], [41], [3],
    [2,2,23,37,347,607], [61], [3], [2,2,3,13,13,577,613], [5], [3], [7], [73], [3], [5], [127],
    [3], [2,13,131,227,929], [7], [3], [11], [17], [3], [2,2,3,5,59,311,653], [5], [3], [13],
    [2,3,263,607,751], [3], [5], [139], [3], [7], [2,3,3,197,277,733], [3], [47],
    [2,2,7,7,71,191,271], [3], [17], [5], [3], [2,2,17,23,23,29,691], [11], [3], [5], [107],
    [3], [2,2,7,251,251,409], [2,2,3,3,79,487,521], [3], [67], [97], [3], [7], [5], [3],
    [2,2,3,3,3,29,251,919], [2,17,79,367,733], [3], [5], [7], [3], [2,2,3,3,3,71,181,521],
    [2,2,7,7,7,17,101,307], [3], [13], [37], [3], [2,2,11,131,307,409], [5], [3], [71], [17],
    [3], [5], [11], [3], [2,2,3,3,3,3,3,7,11,23,421], [13], [3], [2,7,179,349,829], [7], [3],
    [23], [5], [3], [11], [29], [3], [5], [2,2,7,11,31,113,673], [3], [2,2,389,577,809],
    [2,3,11,11,17,71,829], [3], [7], [2,2,11,19,29,31,967], [3], [59], [5], [3], [149], [7],
    [3], [5], [53], [3], [2,2,7,11,11,29,31,239], [11], [3], [2,3,3,3,3,11,11,53,701], [137],
    [3], [2,53,61,281,401], [5], [3], [7], [13], [3], [5], [113], [3], [2,2,5,11,29,173,661],
    [7], [3], [2,2,5,5,29,293,859], [41], [3], [61], [5], [3], [151], [2,2,43,101,137,307], [3],
    [5], [19], [3], [7], [2,3,3,19,113,127,149], [3], [17]
  ] (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma pc_sq_27049 : pc_sq_from 28049 → pc_sq_from 27049 :=
  pc_sq_step [
    [11], [3], [13], [5], [3], [2,5,5,13,53,53,401], [2,3,239,691,739], [3], [5],
    [2,503,821,887], [3], [11], [2,2,3,3,139,149,983], [3], [2,2,3,3,3,17,17,83,283], [13], [3],
    [7], [5], [3], [103], [2,3,3,5,5,5,439,743], [3], [5], [7], [3], [41], [2,11,47,827,859],
    [3], [2,2,3,7,17,599,859], [2,2,13,131,233,463], [3], [19], [5], [3], [47], [37], [3], [5],
    [2,7,11,59,109,743], [3], [13], [43], [3], [11], [7], [3], [2,2,47,61,227,283], [5], [3],
    [17], [19], [3], [5], [13], [3], [157], [23], [3], [7], [101], [3], [29], [5], [3],
    [2,2,5,181,419,487], [7], [3], [5], [31], [3], [2,5,5,101,281,521], [71], [3],
    [2,2,3,3,3,13,661,797], [59], [3], [11], [5], [3], [7], [2,3,3,17,17,317,449], [3], [5],
    [17], [3], [163], [7], [3], [19], [73], [3], [113], [5], [3], [2,2,3,7,19,19,43,569],
    [2,2,317,761,769], [3], [5], [11], [3], [7], [2,3,401,467,661], [3], [97],
    [2,2,19,67,337,433], [3], [137], [5], [3], [11], [2,19,43,463,983], [3], [5],
    [2,2,3,3,5,5,5,5,43,769], [3], [2,2,19,23,37,37,311], [2,37,73,227,607], [3], [13], [29],
    [3], [7], [5], [3], [2,2,3,17,73,163,307], [23], [3], [5], [7], [3], [31], [11], [3], [59],
    [17], [3], [89], [5], [3], [2,11,17,19,227,463], [151], [3], [5], [2,11,11,11,347,809], [3],
    [19], [37], [3], [23], [7], [3], [17], [5], [3], [109], [2,7,79,683,991], [3], [5],
    [2,47,47,283,599], [3], [101], [31], [3], [7], [11], [3], [139], [5], [3], [61], [7], [3],
    [5], [2,2,3,3,3,3,3,3,3,7,7,17,103], [3], [11], [67], [3], [2,3,7,13,13,29,41,89],
    [2,7,7,7,11,113,881], [3], [79], [5], [3], [7], [17], [3], [5], [2,2,3,7,13,41,53,317], [3],
    [2,2,7,17,103,103,149], [7], [3], [2,7,277,389,499], [23], [3], [13], [5], [3],
    [2,2,5,11,29,269,439], [97], [3], [5], [2,2,3,37,37,109,421], [3], [7], [29], [3], [11],
    [13], [3], [83], [5], [3], [2,11,59,587,991], [2,83,113,127,317], [3], [5],
    [2,2,3,3,19,47,71,331], [3], [37], [19], [3], [31], [107], [3], [7], [5], [3],
    [2,2,5,83,607,751], [11], [3], [5], [7], [3], [13], [17], [3], [2,13,131,269,827],
    [2,2,3,23,67,107,383], [3], [11], [5], [3], [2,3,17,29,449,571], [2,7,13,19,421,521], [3],
    [5], [13], [3], [2,3,383,557,593], [59], [3], [17], [7], [3], [43], [5], [3], [19], [79],
    [3], [5], [11], [3], [2,7,7,23,349,967], [2,2,3,13,19,29,53,167], [3], [7], [47], [3], [41],
    [5], [3], [11], [7], [3], [5], [19], [3], [2,2,7,11,71,71,491], [53], [3],
    [2,13,59,541,919], [71], [3], [23], [5], [3], [7], [2,5,29,61,103,419], [3], [5], [29], [3],
    [131], [7], [3], [2,7,293,389,479], [43], [3], [2,2,3,139,617,743], [5], [3], [17], [139],
    [3], [5], [73], [3], [7], [2,3,7,37,571,863], [3], [13], [89], [3], [19], [5], [3],
    [2,3,3,3,5,11,293,881], [2,2,7,7,7,41,43,317], [3], [5], [2,2,47,53,167,461], [3],
    [2,2,3,17,47,191,419], [13], [3], [103], [11], [3], [7], [5], [3], [53], [19], [3], [5],
    [7], [3], [11], [2,2,5,17,17,271,491], [3], [2,2,11,101,331,523], [2,2,23,59,229,619], [3],
    [2,31,103,191,631], [5], [3], [2,2,13,97,293,521], [2,73,79,179,373], [3], [5], [41], [3],
    [17], [2,29,47,337,839], [3], [2,37,41,59,59,73], [7], [3], [2,2,3,3,11,31,83,757], [5],
    [3], [2,2,3,3,3,3,3,3,5,5,5,29,73], [13], [3], [5], [37], [3], [2,5,19,19,349,613],
    [2,2,17,19,739,809], [3], [7], [2,53,127,137,419], [3], [2,2,19,29,467,751], [5], [3],
    [2,3,3,3,3,3,11,17,67,127], [7], [3], [5], [2,2,3,3,5,13,17,53,367], [3], [43],
    [2,2,3,3,3,71,157,643], [3], [2,3,239,719,751], [17], [3], [13], [5], [3], [7], [11], [3],
    [5], [2,5,13,13,463,991], [3], [2,2,3,5,113,233,491], [7], [3], [89], [13], [3], [11], [5],
    [3], [29], [47], [3], [5], [61], [3], [7], [2,19,103,307,647], [3], [79], [167], [3],
    [2,3,59,97,139,163], [5], [3], [23], [2,2,3,3,11,79,149,167], [3], [5], [11], [3], [13],
    [103], [3], [2,2,5,31,67,73,257], [2,5,5,127,131,937], [3], [7], [5], [3], [11], [17], [3],
    [5], [7], [3], [2,2,3,3,3,7,47,127,173], [2,17,101,271,839], [3], [2,5,7,47,277,857], [19],
    [3], [2,17,29,853,929], [5], [3], [73], [2,2,3,3,3,3,5,7,71,971], [3], [5],
    [2,5,269,479,607], [3], [83], [11], [3], [101], [7], [3], [2,3,3,3,109,151,881], [5], [3],
    [13], [23], [3], [5], [2,2,3,19,101,101,337], [3], [2,83,101,101,463], [41], [3], [7], [37],
    [3], [109], [5], [3], [2,5,53,107,109,127], [7], [3], [5], [2,3,3,7,13,31,31,499], [3],
    [2,7,181,311,997], [17], [3], [23], [11], [3], [29], [5], [3]
  ] (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma pc_sq_28049 : pc_sq_from 29049 → pc_sq_from 28049 :=
  pc_sq_step [
    [7], [2,47,47,313,569], [3], [5], [2,2,5,5,5,13,347,349], [3], [11], [7], [3], [13],
    [2,2,3,3,5,5,13,17,17,233], [3], [67], [5], [3], [43], [2,2,5,31,37,37,929], [3], [5],
    [2,2,3,3,3,97,257,293], [3], [7], [13], [3], [2,2,3,3,11,17,149,787], [2,3,23,73,181,433],
    [3], [157], [5], [3], [2,2,17,17,67,101,101], [2,2,5,5,29,521,523], [3], [5], [31], [3],
    [61], [2,2,5,5,11,19,79,479], [3], [11], [23], [3], [7], [5], [3], [19], [107], [3], [5],
    [7], [3], [2,2,61,71,149,307], [47], [3], [37], [29], [3], [2,3,3,3,3,7,23,47,647], [5],
    [3], [17], [11], [3], [5], [19], [3], [2,2,5,13,43,251,283], [2,3,3,5,61,199,727], [3],
    [71], [7], [3], [11], [5], [3], [163], [2,7,11,11,59,73,109], [3], [5], [67], [3],
    [2,3,37,47,89,857], [89], [3], [7], [2,3,3,3,41,457,787], [3], [13], [5], [3],
    [2,3,7,31,43,43,331], [7], [3], [5], [11], [3], [31], [61], [3], [47], [13], [3], [19], [5],
    [3], [7], [59], [3], [5], [23], [3], [17], [7], [3], [2,11,137,311,853],
    [2,2,31,53,271,449], [3], [2,3,3,7,47,293,461], [5], [3], [2,2,7,137,227,919], [19], [3],
    [5], [2,17,151,263,593], [3], [7], [11], [3], [2,2,3,5,5,7,29,59,223], [2,2,7,7,61,97,691],
    [3], [23], [5], [3], [2,2,11,131,373,373], [127], [3], [5], [13], [3], [41], [29], [3],
    [43], [17], [3], [7], [5], [3], [2,59,181,191,197], [2,2,17,71,277,601], [3], [5], [7], [3],
    [79], [113], [3], [19], [11], [3], [17], [5], [3], [13], [101], [3], [5],
    [2,2,3,3,83,479,563], [3], [11], [2,5,13,19,389,839], [3], [73], [7], [3], [2,499,859,941],
    [5], [3], [2,29,191,263,277], [2,11,47,61,67,191], [3], [5], [157], [3], [97], [43], [3],
    [7], [2,2,47,71,191,317], [3], [2,2,3,3,3,59,293,433], [5], [3], [2,2,53,101,107,353], [7],
    [3], [5], [2,2,3,29,29,181,443], [3], [23], [37], [3], [11], [149], [3],
    [2,2,5,11,73,73,691], [5], [3], [7], [71], [3], [5], [2,2,3,3,3,3,3,3,3,3,11,53,53], [3],
    [19], [7], [3], [61], [31], [3], [2,2,11,19,59,109,151], [5], [3], [2,19,139,179,859], [11],
    [3], [5], [29], [3], [7], [2,2,5,5,13,773,809], [3], [2,2,3,7,7,29,103,463], [19], [3],
    [11], [5], [3], [47], [103], [3], [5], [2,2,31,61,199,541], [3], [2,2,3,197,587,587], [17],
    [3], [2,2,7,11,79,107,313], [2,2,5,5,11,11,193,349], [3], [7], [5], [3],
    [2,2,3,3,3,3,3,3,5,13,13,331], [13], [3], [5], [7], [3], [2,2,3,3,11,11,17,73,151],
    [2,17,251,271,353], [3], [17], [2,2,3,3,3,13,587,991], [3], [101], [5], [3], [11],
    [2,7,19,47,151,433], [3], [5], [2,2,3,5,17,863,929], [3], [37], [2,2,13,13,17,257,277], [3],
    [2,2,17,79,347,439], [7], [3], [13], [5], [3], [2,3,5,5,5,59,83,223], [2,2,5,5,13,641,983],
    [3], [5], [2,3,13,13,17,137,347], [3], [2,3,5,89,337,911], [11], [3], [7], [13], [3],
    [2,2,7,17,41,127,331], [5], [3], [2,2,3,5,7,13,13,31,373], [7], [3], [5],
    [2,2,3,271,373,677], [3], [2,3,7,7,11,17,67,223], [2,2,19,19,43,101,131], [3], [109],
    [2,2,11,179,241,433], [3], [53], [5], [3], [7], [23], [3], [5], [2,3,43,103,173,179], [3],
    [13], [7], [3], [2,2,7,197,337,443], [11], [3], [2,2,17,19,53,53,227], [5], [3], [19],
    [2,3,41,61,163,337], [3], [5], [13], [3], [7], [2,3,3,3,5,5,17,103,349], [3], [23],
    [2,2,5,23,61,67,439], [3], [59], [5], [3], [29], [41], [3], [5], [17], [3],
    [2,2,23,29,359,863], [2,2,3,3,5,53,193,449], [3], [149], [2,5,5,41,439,919], [3], [7], [5],
    [3], [13], [2,3,11,19,31,107,199], [3], [5], [7], [3], [17], [107], [3], [11],
    [2,2,3,3,103,397,563], [3], [2,3,3,5,5,5,607,607], [5], [3], [31], [83], [3], [5],
    [2,2,3,3,7,29,271,419], [3], [47], [2,3,3,37,37,59,571], [3], [2,3,23,23,397,659], [7], [3],
    [19], [5], [3], [127], [11], [3], [5], [2,7,7,7,11,263,419], [3], [151],
    [2,2,3,3,3,3,3,3,3,5,7,11,13,19], [3], [7], [17], [3], [11], [5], [3], [2,3,7,113,379,463],
    [7], [3], [5], [2,2,11,11,19,31,37,79], [3], [2,2,3,7,11,19,197,241], [13], [3], [67],
    [2,2,3,3,7,107,157,197], [3], [17], [5], [3], [7], [167], [3], [5], [11], [3],
    [2,2,19,97,137,827], [7], [3], [137], [2,2,17,83,263,563], [3], [29], [5], [3], [11],
    [2,2,13,131,199,617], [3], [5], [2,2,3,3,5,53,139,631], [3], [7], [2,2,5,193,229,947], [3],
    [19], [43], [3], [103], [5], [3], [2,2,277,823,919], [13], [3], [5], [23], [3],
    [2,3,3,3,17,17,223,241], [11], [3], [83], [59], [3], [7], [5], [3], [2,2,3,5,61,479,479],
    [73], [3], [5], [7], [3], [53], [79], [3], [107], [47], [3], [13], [5], [3],
    [2,3,5,131,277,773], [67], [3], [5], [2,3,11,53,313,769], [3], [2,2,19,103,271,397],
    [2,2,41,61,269,313], [3], [2,2,17,47,47,71,79], [7], [3], [2,2,3,3,19,47,157,167], [5], [3],
    [71], [113], [3], [5], [31]
  ] (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma pc_sq_29049 : pc_sq_from 30049 → pc_sq_from 29049 :=
  pc_sq_step [
    [3], [11], [17], [3], [7], [2,2,7,7,7,17,41,883], [3], [2,5,5,5,59,173,331], [5], [3], [41],
    [7], [3], [5], [2,2,7,137,433,509], [3], [13], [127], [3], [17], [19], [3], [47], [5], [3],
    [7], [2,2,3,5,61,401,577], [3], [5], [13], [3], [43], [7], [3], [11], [37], [3],
    [2,5,53,53,109,277], [5], [3], [2,2,3,3,5,5,5,409,461], [2,2,7,19,61,79,331], [3], [5],
    [2,7,11,11,17,41,719], [3], [7], [151], [3], [2,3,7,7,7,13,113,281], [103], [3],
    [2,2,31,113,131,463], [5], [3], [13], [11], [3], [5], [2,3,3,3,31,613,829], [3], [31],
    [2,3,3,3,109,191,757], [3], [163], [2,3,3,163,439,661], [3], [7], [5], [3], [17],
    [2,47,97,113,827], [3], [5], [7], [3], [2,17,71,421,839], [19], [3],
    [2,2,3,3,3,3,7,457,823], [2,2,37,89,239,271], [3], [131], [5], [3], [61],
    [2,7,7,7,7,269,661], [3], [5], [11], [3], [2,2,89,97,109,227], [23], [3], [13], [7], [3],
    [2,2,3,5,5,11,13,31,643], [5], [3], [11], [2,2,3,43,79,139,151], [3], [5], [17], [3], [29],
    [13], [3], [7], [2,2,23,73,229,557], [3], [73], [5], [3], [19], [7], [3], [5],
    [2,2,47,67,149,457], [3], [17], [11], [3], [2,17,29,929,937], [83], [3],
    [2,2,5,7,7,11,11,13,557], [5], [3], [7], [2,2,5,7,23,479,557], [3], [5], [19], [3], [109],
    [7], [3], [2,3,31,73,97,653], [139], [3], [2,2,5,31,43,59,547], [5], [3],
    [2,3,17,59,281,509], [13], [3], [5], [2,3,5,17,19,31,47,61], [3], [7], [149], [3], [31],
    [11], [3], [2,2,7,31,31,179,179], [5], [3], [43], [23], [3], [5], [29], [3], [11],
    [2,2,7,179,281,613], [3], [2,2,11,191,211,487], [2,3,3,5,19,41,97,127], [3], [7], [5], [3],
    [2,11,11,13,19,19,761], [2,2,457,509,929], [3], [5], [7], [3], [2,2,5,7,23,29,59,157], [67],
    [3], [23], [13], [3], [2,2,31,53,157,839], [5], [3], [2,17,113,431,523], [19], [3], [5],
    [2,2,7,7,71,71,877], [3], [59], [2,3,5,5,61,211,449], [3], [11], [7], [3],
    [2,3,3,7,127,151,359], [5], [3], [89], [17], [3], [5], [79], [3], [13], [2,2,7,43,743,971],
    [3], [7], [41], [3], [2,5,19,19,47,47,109], [5], [3], [37], [7], [3], [5], [13], [3],
    [2,2,461,683,691], [163], [3], [19], [23], [3], [11], [5], [3], [7], [53], [3], [5],
    [2,2,3,277,353,743], [3], [2,3,5,13,13,13,101,131], [7], [3], [2,3,7,7,13,17,29,463], [109],
    [3], [31], [5], [3], [13], [29], [3], [5], [11], [3], [7], [17], [3], [2,31,179,227,347],
    [2,2,13,103,239,683], [3], [2,2,3,3,3,11,853,863], [5], [3], [11], [2,2,17,37,457,761], [3],
    [5], [2,2,3,3,3,3,43,83,757], [3], [127], [101], [3], [17], [2,3,7,67,433,719], [3], [7],
    [5], [3], [29], [2,3,3,3,5,11,31,89,107], [3], [5], [7], [3], [19], [11], [3], [13],
    [2,3,3,5,79,311,397], [3], [2,3,3,11,47,157,601], [5], [3], [107], [2,2,13,227,263,283],
    [3], [5], [23], [3], [149], [13], [3], [47], [7], [3], [2,5,5,5,29,157,773], [5], [3],
    [2,2,5,5,43,277,739], [2,2,3,3,7,37,263,359], [3], [5], [59], [3], [67],
    [2,5,5,11,41,89,439], [3], [7], [11], [3], [23], [5], [3], [17], [7], [3], [5], [61], [3],
    [11], [43], [3], [2,2,17,41,383,827], [113], [3], [2,5,5,5,5,5,13,83,131], [5], [3], [7],
    [13], [3], [5], [131], [3], [2,29,107,359,397], [7], [3], [151], [71], [3],
    [2,2,7,19,29,181,317], [5], [3], [2,2,7,37,43,103,193], [2,3,5,7,79,197,271], [3], [5],
    [17], [3], [7], [19], [3], [11], [97], [3], [13], [5], [3], [2,13,71,557,863], [31], [3],
    [5], [83], [3], [17], [2,2,3,13,103,167,331], [3], [41], [13], [3], [7], [5], [3],
    [2,5,5,5,43,107,773], [11], [3], [5], [7], [3], [23], [2,2,19,23,71,71,101], [3],
    [2,5,7,59,439,491], [53], [3], [11], [5], [3], [19], [2,3,7,41,557,929], [3], [5], [73],
    [3], [13], [2,5,5,53,487,691], [3], [2,3,3,3,5,23,379,379], [7], [3], [2,2,3,163,503,907],
    [5], [3], [2,2,5,127,557,631], [2,2,5,5,127,229,307], [3], [5], [11], [3], [71], [167], [3],
    [7], [29], [3], [17], [5], [3], [11], [7], [3], [5], [2,2,461,569,853], [3],
    [2,2,3,5,97,193,797], [23], [3], [2,2,5,5,7,37,151,229], [173], [3], [37], [5], [3], [7],
    [79], [3], [5], [2,2,3,23,47,257,269], [3], [61], [7], [3], [29], [2,2,3,3,73,523,653], [3],
    [19], [5], [3], [23], [17], [3], [5], [31], [3], [7], [2,13,43,823,977], [3], [157],
    [2,2,59,71,191,281], [3], [89], [5], [3], [131], [19], [3], [5], [37], [3],
    [2,2,5,5,5,37,89,547], [2,3,7,11,31,109,577], [3], [13], [11], [3], [7], [5], [3],
    [2,2,37,41,181,821], [59], [3], [5], [7], [3], [11], [13], [3], [2,5,13,103,191,353]
  ] (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma pc_sq_30049 : pc_sq_from 31049 → pc_sq_from 30049 :=
  pc_sq_step [
    [151], [3], [41], [5], [3], [2,2,3,7,29,421,881], [23], [3], [5], [107], [3],
    [2,2,47,83,167,347], [17], [3], [19], [7], [3], [67], [5], [3], [2,11,29,29,167,293],
    [2,2,19,73,293,557], [3], [5], [2,7,293,461,479], [3], [31], [2,7,179,419,863], [3], [7],
    [2,2,43,53,277,359], [3], [2,7,19,67,83,613], [5], [3], [2,2,13,79,461,479], [7], [3], [5],
    [47], [3], [29], [2,2,23,71,229,607], [3], [2,3,3,11,37,151,821], [2,7,23,67,71,593], [3],
    [43], [5], [3], [7], [11], [3], [5], [53], [3], [2,2,5,23,23,127,677], [7], [3], [97],
    [2,2,3,13,13,31,31,467], [3], [11], [5], [3], [103], [2,2,13,53,349,947], [3], [5],
    [2,2,3,3,3,5,37,59,773], [3], [7], [109], [3], [2,2,19,67,331,541], [13], [3],
    [2,2,359,641,991], [5], [3], [17], [2,2,5,31,67,127,173], [3], [5], [11], [3], [47],
    [2,3,3,7,7,7,337,439], [3], [167], [19], [3], [7], [5], [3], [11], [2,43,101,127,829], [3],
    [5], [7], [3], [13], [2,2,3,3,3,3,3,17,97,571], [3], [79], [2,5,43,59,151,239], [3], [53],
    [5], [3], [2,3,3,13,19,251,821], [2,3,3,7,47,359,431], [3], [5], [13], [3], [107], [11],
    [3], [31], [7], [3], [2,5,7,103,137,929], [5], [3], [41], [157], [3], [5],
    [2,3,3,3,3,3,23,127,647], [3], [17], [2,2,29,107,181,409], [3], [7], [2,2,3,29,31,139,613],
    [3], [2,3,3,107,569,839], [5], [3], [13], [7], [3], [5], [23], [3], [2,2,3,3,19,53,67,379],
    [19], [3], [2,5,193,673,709], [11], [3], [127], [5], [3], [7], [97], [3], [5],
    [2,701,811,811], [3], [11], [7], [3], [37], [17], [3], [23], [5], [3],
    [2,2,3,3,3,5,5,11,17,31,59], [2,2,7,7,47,107,937], [3], [5], [113], [3], [7],
    [2,3,5,5,13,23,37,557], [3], [13], [47], [3], [17], [5], [3], [19], [29], [3], [5],
    [2,3,23,67,223,449], [3], [2,2,3,3,3,61,367,383], [13], [3], [11], [61], [3], [7], [5], [3],
    [2,3,7,7,79,179,223], [37], [3], [5], [7], [3], [83], [41], [3], [2,3,7,113,257,761],
    [2,11,13,97,109,307], [3], [31], [5], [3], [29], [11], [3], [5], [43], [3],
    [2,2,17,17,47,71,241], [2,2,31,89,173,487], [3], [2,2,19,31,37,47,227], [7], [3], [11], [5],
    [3], [2,2,5,5,5,11,229,739], [13], [3], [5], [2,2,3,5,7,11,19,103,103], [3], [23], [131],
    [3], [7], [2,2,7,11,17,23,71,109], [3], [19], [5], [3], [2,2,23,41,433,571], [7], [3], [5],
    [11], [3], [137], [2,59,83,191,499], [3], [2,2,7,179,241,773], [2,41,59,251,769], [3], [13],
    [5], [3], [7], [19], [3], [5], [2,2,43,59,181,509], [3], [53], [7], [3], [73], [13], [3],
    [2,5,7,113,179,661], [5], [3], [37], [71], [3], [5], [127], [3], [7], [11], [3], [17], [67],
    [3], [113], [5], [3], [109], [2,2,3,3,107,373,653], [3], [5], [2,2,3,241,491,661], [3],
    [13], [2,2,3,7,7,11,13,13,859], [3], [19], [2,5,13,13,677,821], [3], [7], [5], [3], [23],
    [2,2,491,653,733], [3], [5], [7], [3], [2,2,3,3,5,5,43,109,223], [37], [3],
    [2,3,3,3,7,101,157,157], [11], [3], [61], [5], [3], [2,2,3,5,47,337,991], [47], [3], [5],
    [2,2,5,7,83,83,977], [3], [11], [2,61,101,113,677], [3], [2,5,5,5,5,7,197,547], [7], [3],
    [2,2,3,181,659,659], [5], [3], [13], [31], [3], [5], [2,37,139,263,349], [3], [79], [73],
    [3], [7], [59], [3], [71], [5], [3], [97], [7], [3], [5], [2,641,859,859], [3], [19],
    [2,2,3,3,3,3,3,3,3,3,107,337], [3], [11], [29], [3], [2,7,13,67,79,983], [5], [3], [7],
    [2,2,5,29,61,61,439], [3], [5], [17], [3], [41], [7], [3], [13], [19], [3],
    [2,3,5,7,41,263,419], [5], [3], [2,2,5,5,19,607,823], [11], [3], [5],
    [2,3,5,5,5,17,211,353], [3], [7], [13], [3], [29], [2,2,3,3,3,3,3,11,103,863], [3], [11],
    [5], [3], [2,13,137,313,853], [2,2,29,41,227,881], [3], [5], [109], [3],
    [2,2,11,127,181,941], [2,2,3,3,3,5,5,13,47,577], [3], [59], [2,3,7,223,293,347], [3], [7],
    [5], [3], [2,2,3,7,11,11,241,389], [2,11,173,337,743], [3], [5], [7], [3],
    [2,2,3,3,137,239,809], [89], [3], [67], [17], [3], [2,2,59,83,83,587], [5], [3], [11], [13],
    [3], [5], [31], [3], [2,2,3,5,5,5,17,89,421], [19], [3], [43], [7], [3], [17], [5], [3],
    [157], [2,7,7,7,7,281,709], [3], [5], [2,2,3,3,5,5,19,97,577], [3], [2,2,3,5,7,11,353,587],
    [11], [3], [7], [2,2,7,7,7,13,83,647], [3], [13], [5], [3], [83], [7], [3], [5], [173], [3],
    [2,11,71,661,929], [47], [3], [2,2,53,127,157,227], [13], [3], [2,7,7,19,53,71,137], [5],
    [3], [7], [17], [3], [5], [139], [3], [29], [7], [3], [101], [11], [3],
    [2,11,41,43,137,181], [5], [3], [2,2,31,59,347,379], [67], [3], [5], [19], [3], [7],
    [2,43,107,229,457], [3], [41], [2,13,23,47,151,227], [3], [37], [5], [3]
  ] (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma pc_sq_31049 : pc_sq_from 31623 → pc_sq_from 31049 :=
  pc_sq_step [
    [61], [2,2,17,113,271,463], [3], [5], [13], [3], [89], [2,2,41,47,151,829], [3], [47],
    [2,2,3,3,17,17,19,19,257], [3], [7], [5], [3], [2,7,149,599,773], [2,2,37,109,233,257], [3],
    [5], [7], [3], [2,2,3,5,5,41,89,883], [17], [3], [11], [137], [3], [19], [5], [3], [13],
    [53], [3], [5], [29], [3], [2,5,281,523,659], [2,2,37,97,109,619], [3], [17], [7], [3],
    [163], [5], [3], [2,2,5,5,73,317,419], [11], [3], [5], [2,3,3,3,37,487,997], [3],
    [2,7,7,7,7,397,509], [2,23,103,257,797], [3], [7], [2,5,13,17,31,37,383], [3], [11], [5],
    [3], [71], [7], [3], [5], [2,2,3,3,3,3,3,3,5,5,67,199], [3], [2,7,31,31,127,569],
    [2,7,17,41,251,397], [3], [13], [2,19,199,307,419], [3], [2,2,5,5,43,353,641], [5], [3],
    [7], [41], [3], [5], [11], [3], [23], [7], [3], [19], [2,2,3,3,3,13,37,73,257], [3],
    [2,41,67,191,929], [5], [3], [11], [2,37,151,191,457], [3], [5], [2,2,11,29,67,101,113],
    [3], [7], [157], [3], [2,2,7,181,383,503], [2,3,3,3,103,419,419], [3], [2,2,11,197,281,401],
    [5], [3], [2,2,3,3,211,307,419], [43], [3], [5], [2,2,23,23,23,53,379], [3],
    [2,2,449,673,809], [11], [3], [2,2,31,103,191,401], [31], [3], [7], [5], [3], [67], [13],
    [3], [5], [7], [3], [113], [23], [3], [2,2,5,5,127,229,337], [131], [3], [173], [5], [3],
    [2,2,5,5,5,5,29,83,163], [2,2,3,331,491,503], [3], [5], [2,2,5,5,5,13,17,83,107], [3], [17],
    [2,2,3,3,173,283,557], [3], [2,2,3,5,5,11,29,31,331], [7], [3], [13], [5], [3], [23], [107],
    [3], [5], [2,7,131,653,821], [3], [11], [79], [3], [7], [13], [3], [137], [5], [3],
    [2,2,3,7,19,41,41,367], [7], [3], [5], [2,5,31,41,179,433], [3], [2,2,13,23,23,113,317],
    [2,5,233,479,883], [3], [2,7,7,73,227,607], [17], [3], [31], [5], [3], [7], [101], [3], [5],
    [89], [3], [13], [7], [3], [11], [53], [3], [17], [5], [3], [149], [23], [3], [5], [13],
    [3], [7], [71], [3], [83], [163], [3], [73], [5], [3], [2,13,101,439,859], [11], [3], [5],
    [2,79,139,197,229], [3], [2,7,13,37,367,401], [19], [3], [23], [2,3,5,5,71,157,593], [3],
    [7], [5], [3], [13], [17], [3], [5], [7], [3], [2,2,13,37,41,41,307], [2,3,7,47,587,857],
    [3], [2,97,107,109,439], [43], [3], [29], [5], [3], [41], [2,2,3,3,3,3,37,127,653], [3],
    [5], [11], [3], [2,2,3,5,89,241,773], [2,2,3,3,3,101,197,463], [3], [2,7,7,7,41,41,863],
    [7], [3], [139], [5], [3], [11], [37], [3], [5], [2,47,157,251,269], [3], [131],
    [2,2,11,83,499,547], [3], [7], [23], [3], [2,2,59,61,193,359], [5], [3], [31], [7], [3],
    [5], [19], [3], [2,2,5,13,61,79,797], [11], [3], [2,79,79,163,491], [73], [3], [101], [5],
    [3], [7], [103]
  ] (by decide) (by decide +kernel)

private lemma pc_square (p : ℕ) (hp : p.Prime) (po : Odd p) (big : 47 < p)
    (_full : r (p^2) = (p^2).totient) (ub : p^2 ≤ 10^9) : pc_witness p 2 := by
  have all : pc_sq_from 49 :=
    pc_sq_49 <| pc_sq_1049 <| pc_sq_2049 <| pc_sq_3049 <| pc_sq_4049 <|
    pc_sq_5049 <| pc_sq_6049 <| pc_sq_7049 <| pc_sq_8049 <| pc_sq_9049 <|
    pc_sq_10049 <| pc_sq_11049 <| pc_sq_12049 <| pc_sq_13049 <| pc_sq_14049 <|
    pc_sq_15049 <| pc_sq_16049 <| pc_sq_17049 <| pc_sq_18049 <| pc_sq_19049 <|
    pc_sq_20049 <| pc_sq_21049 <| pc_sq_22049 <| pc_sq_23049 <| pc_sq_24049 <|
    pc_sq_25049 <| pc_sq_26049 <| pc_sq_27049 <| pc_sq_28049 <| pc_sq_29049 <|
    pc_sq_30049 <| pc_sq_31049 <| pc_sq_end
  have := Nat.odd_iff.mp po
  exact all p hp po (by omega) ub

-- Apply the certified square table before using any tail hypotheses.
private theorem classified (b : 5 ≤ n) (o : Odd n) (u : n ≤ 10^9) :
    (RecordAt twice n ↔ RecordAt r n) ∧
    (RecordAt twice n ↔ (n.Prime ∧ r n = n-1) ∨ Exceptional n) :=
  range_classification pc_square b o u

/-- A preceding prime with primitive root 2 above the index-two error bound. -/
def H1 : Prop := ∀ d : ℕ, 10^9 < d → Odd d →
    2 * orderOf (2 : ZMod d) = d.totient → d.primeFactors.card ≤ 2 →
    ∃ q : ℕ, q.Prime ∧ 2 < q ∧ orderOf (2 : ZMod q) = q-1 ∧ q < d ∧
      (d.totient : ℝ)/2 + 1 + 9 * Real.sqrt d * (1 + Real.log d) < q

/-- The short intervals at full-order higher powers, above the verified range. -/
def H2 : Prop := ∀ p k : ℕ, p.Prime → Odd p → 3 ≤ k → 10^9 < p^k →
    orderOf (2 : ZMod (p^k)) = (p^k).totient →
    ∃ q : ℕ, q.Prime ∧ 2 < q ∧ orderOf (2 : ZMod q) = q-1 ∧ (p^k).totient < q ∧ q < p^k

/-- Eventual coverage at full-order prime squares. -/
def H3 : Prop := ∃ M : ℕ, ∀ p : ℕ, p.Prime → Odd p → M < p^2 →
    orderOf (2 : ZMod (p^2)) = (p^2).totient →
    ∃ q : ℕ, q.Prime ∧ 2 < q ∧ orderOf (2 : ZMod q) = q-1 ∧ p*(p-1) < q ∧ q < p^2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a179383.main := by
  intro h₁ h₂ h₃
  have full : ∀ N, FullTo N := by
    intro N d b _ o h
    by_contra e
    obtain ⟨big,idx,err⟩ := index_interval b o h e
    obtain ⟨q,p,t,f,l,gt⟩ := h₁ d big o idx (at_most_two b o h e).2.2
    exact h (art_beats p t f l (by exact_mod_cast err.trans_lt gt))
  obtain ⟨M,tail⟩ := h₃
  refine enum_finish infinitely_many (match_shift full) skip_rec start_rec ?_ ?_ ?_
  · intro k hk b
    rcases structure_of_record full h₂ k hk b with p|⟨p,hp,e,_⟩
    · exact .inl p
    · exact .inr ⟨p,hp,e⟩
  · refine ⟨M+1,?_⟩
    intro k hk sq
    by_contra! big
    rcases structure_of_record full h₂ k hk (by omega) with p|⟨p,hp,e,f,ng⟩
    · exact square_prime p sq
    have odd : Odd p := hp.odd_of_ne_two (by rintro rfl;omega)
    obtain ⟨q,qp,t,u,l,v⟩ := tail p hp odd (by omega) f
    exact ng ⟨q,qp,t,u,by rwa [Nat.totient_prime_pow_succ hp 1,pow_one],v⟩
  intro k p b
  rw [rec_cycle (by omega)]
  refine ⟨fun h => ?_,fun e => (prime_record (by omega) p e).1⟩
  exact (full _ _ b le_rfl (p.odd_of_ne_two (by omega)) (not_beaten (.inl h))).trans
    (Nat.totient_prime p)

end OMA.R_oeis_a179383_R1
