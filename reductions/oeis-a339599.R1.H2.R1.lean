import OMAReductions.R_oeis_a339599_R1

/-!
# Three obstructions to odd quadratic perfection

Credit: @para1lel. The triangular parametrization is from @timehub-uk's
parent reduction (#107927), following P. Lescot, Math. Gazette 104 (2020),
20–26, https://doi.org/10.1017/mag.2020.3.

Use the parity of the square root of σ(k). For an odd root the factors
of the triangular number are coprime squares on the negative Pell conic.
For an even root, orient divisor pairs modulo four and look at the least
prime factor of the smaller factor m. If the companion is composite, its
excess above twice m and the deficiency of m determine a divisor of the
square of that deficiency. A prime companion forces m to be perfect.
The three nonexistence statements below remain open.
-/

namespace OMA.R_oeis_a339599_R1_H2_R1
open ArithmeticFunction

private lemma odd_sigma_square (k : ℕ) (hk : Odd k) (hs : Odd (sigma 1 k)) : IsSquare k := by
  induction k using Nat.recOnPosPrimePosCoprime with
  | zero => exact ⟨0, by simp⟩
  | one => exact ⟨1, by simp⟩
  | prime_pow p n hp hn =>
    have hpo := (Nat.odd_pow_iff hn.ne').mp hk
    rw [sigma_one_apply_prime_pow hp, Finset.odd_sum_iff_odd_card_odd,
      Finset.filter_eq_self.mpr (fun i _ => hpo.pow), Finset.card_range, Nat.odd_iff] at hs
    have he : Even n := Nat.even_iff.mpr (by omega)
    exact he.isSquare_pow p
  | coprime a b _ _ hab ha hb =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab, Nat.odd_mul] at hs
    rw [Nat.odd_mul] at hk
    exact (ha hk.1 hs.1).mul (hb hk.2 hs.2)

private lemma least_square (m : ℕ) (hm : 3 < m) (ho : Odd m) (hd : sigma 1 m ∣ 4*m^2) :
    m.minFac^2 ∣ m ∨ (m.minFac = 3 ∧ IsSquare (m/3)) := by
  by_cases hsq : m.minFac^2 ∣ m
  · exact Or.inl hsq
  right
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ m := Nat.minFac_dvd m
  have hcop : p.Coprime (m / p) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    apply hsq
    change p^2 ∣ m
    rw [sq]
    exact (mul_dvd_mul_left p h).trans (Nat.mul_div_cancel' hpd).dvd
  have hsig : sigma 1 p = p + 1 := by
    simpa [Finset.sum_range_succ, add_comm] using (sigma_one_apply_prime_pow (i := 1) hp)
  have hmul : sigma 1 m = (p + 1) * sigma 1 (m / p) := by
    rw [← hsig, ← isMultiplicative_sigma.map_mul_of_coprime hcop, Nat.mul_div_cancel' hpd]
  rw [hmul] at hd
  have hp3 : p = 3 := by
    have hpo := Nat.odd_iff.mp (ho.of_dvd_nat hpd)
    have hp2 := hp.two_le
    have hhalf : 2 * ((p + 1) / 2) ∣ 2 * (2 * m^2) := by
      rw [show 2 * ((p + 1) / 2) = p + 1 by omega, ← mul_assoc]
      exact (dvd_mul_right _ _).trans hd
    have hc : m.Coprime ((p + 1) / 2) :=
      Nat.coprime_of_lt_minFac (by omega) (show (p + 1) / 2 < p by omega)
    have hle := Nat.le_of_dvd (by decide : 0 < 2) ((hc.symm.pow_right 2).dvd_of_dvd_mul_right
      (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hhalf))
    omega
  rw [hp3] at hd
  have hsd : sigma 1 (m / 3) ∣ m^2 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) hd
  rw [hp3] at hpd
  exact ⟨hp3, odd_sigma_square _ (ho.of_dvd_nat (Nat.div_dvd_of_dvd hpd))
    (ho.pow.of_dvd_nat hsd)⟩

private lemma pell_support (x y : ℕ) (hx : Odd x) (hy : Odd y)
    (he : x ^ 2 + 1 = 2 * y ^ 2) (hs : sigma 1 (x ^ 2) * sigma 1 (y ^ 2) = x ^ 4) :
    (∀ p : ℕ, p.Prime → p ∣ x → p % 8 = 1 ∨ p % 8 = 7) ∧
    (∀ p : ℕ, p.Prime → p ∣ y → p % 4 = 1) ∧
    (∀ d : ℕ, d ∣ sigma 1 (y ^ 2) → d % 8 = 1 ∨ d % 8 = 7) := by
  have hmod (p : ℕ) : (x : ZMod p) ^ 2 + 1 = 2 * (y : ZMod p) ^ 2 := by
    have h := congrArg (Nat.cast : ℕ → ZMod p) he
    push_cast at h
    exact h
  have hpx (p : ℕ) (hp : p.Prime) (hd : p ∣ x) : p % 8 = 1 ∨ p % 8 = 7 := by
    have : Fact p.Prime := ⟨hp⟩
    have h2 := hp.mod_two_eq_one_iff_ne_two.mp (Nat.odd_iff.mp (hx.of_dvd_nat hd))
    have h := hmod p
    rw [(ZMod.natCast_eq_zero_iff x p).mpr hd, zero_pow (by decide : 2 ≠ 0), zero_add] at h
    refine (ZMod.exists_sq_eq_two_iff h2).mp ⟨2 * (y : ZMod p), ?_⟩
    linear_combination 2 * h
  refine ⟨hpx, ?_, ?_⟩
  · intro p hp hd
    have : Fact p.Prime := ⟨hp⟩
    have h := hmod p
    rw [(ZMod.natCast_eq_zero_iff y p).mpr hd, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
    have h4 := ZMod.mod_four_ne_three_of_sq_eq_neg_one (eq_neg_of_add_eq_zero_left h)
    have h2 := Nat.odd_iff.mp (hy.of_dvd_nat hd)
    omega
  · intro d hd
    replace hd : d ∣ x ^ 4 := by
      rw [← hs]
      exact dvd_mul_of_dvd_right hd _
    induction d using induction_on_primes with
    | zero =>
      have hx0 : x ≠ 0 := by have := Nat.odd_iff.mp hx; omega
      exact False.elim ((pow_ne_zero 4 hx0) (zero_dvd_iff.mp hd))
    | one => decide
    | prime_mul p a hp ih =>
      have hpd := hp.dvd_of_dvd_pow ((dvd_mul_right p a).trans hd)
      have ha := ih ((dvd_mul_left a p).trans hd)
      rw [Nat.mul_mod]
      rcases hpx p hp hpd with h | h <;> rcases ha with k | k <;> rw [h, k] <;> decide


/-- When n is 3 modulo 4, each complementary divisor pair consists of a
1 and a 3 modulo 4. Orient it by the residue rather than by size. -/
private lemma sigma_four (n : ℕ) (hn : n%4 = 3) : 4 ∣ sigma 1 n := by
  let F (d : ℕ) := if d%4 = 3 then d else 0
  rw [sigma_one_apply]
  have cut : (∑ d ∈ n.divisors, d) = (∑ d ∈ n.divisors, if d%4 = 1 then d else 0) +
      ∑ d ∈ n.divisors, F d := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have ho := (show Odd n from Nat.odd_iff.mpr (by omega)).of_dvd_nat (Nat.dvd_of_mem_divisors hd)
    unfold F
    rw [Nat.odd_iff] at ho
    split_ifs <;> omega
  rw [cut, ← Nat.sum_div_divisors n F, ← Finset.sum_add_distrib]
  apply Finset.dvd_sum
  intro d hd
  have pair : d%4 * (n/d%4) % 4 = 3 := by
    rw [← Nat.mul_mod, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd), hn]
  unfold F
  rcases (show d%4 = 0 ∨ d%4 = 1 ∨ d%4 = 2 ∨ d%4 = 3 by omega) with h|h|h|h <;>
    rw [h] at pair <;> split_ifs <;> omega

private lemma odd_sq_mod (x : ℕ) (hx : Odd x) : x^2%8 = 1 := by
  rw [Nat.odd_iff] at hx
  rw [Nat.pow_mod]
  rcases (show x%8 = 1 ∨ x%8 = 3 ∨ x%8 = 5 ∨ x%8 = 7 by omega) with h|h|h|h <;> rw [h]

private lemma three_impossible (m n : ℕ) (hm : Odd m) (hn : Odd n)
    (he : n+1 = 2*m ∨ n = 2*m+1) (hs : sigma 1 m*sigma 1 n = 4*m^2)
    (square : ∀ k : ℕ, Odd k → Odd (sigma 1 k) → IsSquare k) :
    m%4 = 1 ∧ (n = 2*m+1 → IsSquare m) := by
  have odd_after (a b : ℕ) (h : a*b = 4*m^2) (h4 : 4 ∣ a) : Odd b := by
    obtain ⟨c,rfl⟩ := h4
    rw [mul_assoc] at h
    have eq := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) h
    exact (show Odd (m^2) from hm.pow).of_dvd_nat (show b ∣ m^2 by rw [← eq]; exact dvd_mul_left _ _)
  have h1 : m%4 = 1 := by
    by_contra bad
    have h4 := sigma_four m (by rw [Nat.odd_iff] at hm; omega)
    obtain ⟨x,hx⟩ := square n hn (odd_after _ _ hs h4)
    have o : Odd x := hn.of_dvd_nat (by rw [hx];exact dvd_mul_right _ _)
    have h8 := odd_sq_mod x o
    rw [← sq] at hx
    rw [Nat.odd_iff] at hm
    omega
  refine ⟨h1,fun plus => square m hm ?_⟩
  exact odd_after _ _ ((mul_comm _ _).trans hs) (sigma_four n (by omega))

private lemma sigma_inc (n : ℕ) (hn : 1 < n) :
    n+1 ≤ sigma 1 n ∧ (sigma 1 n = n+1 ↔ n.Prime) := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    ← Nat.sum_properDivisors_eq_one_iff_prime]
  have h := Finset.single_le_sum (s := n.properDivisors) (f := fun x => x)
    (fun _ _ => Nat.zero_le _) (Nat.mem_properDivisors.mpr ⟨one_dvd _, hn⟩)
  omega

private lemma companion_bound (m n : ℕ) (hm : 3 < m)
    (he : n+1 = 2*m ∨ n = 2*m+1) (hs : sigma 1 m*sigma 1 n = 4*m^2) :
    sigma 1 m ≤ 2*m ∧ (n.Prime ↔ sigma 1 m = 2*m) ∧ (n.Prime → n+1 = 2*m) := by
  have hm' := (sigma_inc m (by omega)).1
  obtain ⟨hn, hp⟩ := sigma_inc n (by omega)
  have h2 : 2*m ≤ sigma 1 n := by omega
  have hle : sigma 1 m ≤ 2*m := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left (sigma 1 m) h2]
  have himp (h : n.Prime) : n+1 = 2*m := by
    have h' := hp.mpr h
    rcases he with h0|h0
    · exact h0
    have hd : m+1 ∣ 4*m^2 := hs ▸ dvd_mul_of_dvd_right (show m+1 ∣ sigma 1 n from ⟨2,by omega⟩) _
    have hc : (m+1).Coprime m := by simp
    have h4 := (hc.pow_right 2).dvd_of_dvd_mul_right hd
    have := Nat.le_of_dvd (by decide : 0 < 4) h4
    omega
  refine ⟨hle, ⟨fun h => ?_,fun h => hp.mp ?_⟩, himp⟩
  · rw [hp.mpr h, himp h] at hs
    nlinarith
  · have eq : sigma 1 n = 2*m := by rw [h] at hs; nlinarith
    omega

private lemma min_sq_strict (m : ℕ) (hm : 3 < m) (ho : Odd m) (h1 : m%4 = 1)
    (hd : sigma 1 m ∣ 4*m^2) : m.minFac^2 ∣ m := by
  rcases least_square m hm ho hd with h|⟨h, x, hx⟩
  · exact h
  have hm3 : 3 ∣ m := h ▸ Nat.minFac_dvd m
  have hm' : m = 3 * x^2 := by rw [sq, ← hx, Nat.mul_div_cancel' hm3]
  have hx' : Odd x := ho.of_dvd_nat (by rw [hm',sq]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  have h8 := odd_sq_mod x hx'
  omega


/-- The two divisor sums can be reconstructed from a deficiency and
one of the smaller divisors of its square. -/
private lemma gap_divisor (u a b : ℕ) (ha : u < a) (hl : a < 2*u) (he : a*b = 4*u^2) :
    ∃ s d : ℕ, 0 < d ∧ d < s ∧ d ∣ s^2 ∧ a = s^2/d ∧ 2*u = a+s ∧ b = 2*u+s+d := by
  let s := 2*u-a
  have hs : 0 < s := by unfold s; omega
  have hb : 2*u = a+s := by unfold s; omega
  have aux : a*b = a*(2*u+s) + s^2 := by nlinarith [congrArg (fun t : ℕ => t^2) hb]
  have hlt : 2*u+s < b := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left a h]
  let d := b-(2*u+s)
  have db : b = 2*u+s+d := by unfold d; omega
  have eq : s^2 = d*a := by nlinarith [congrArg (fun t : ℕ => a*t) db]
  have hd : 0 < d := by unfold d; omega
  refine ⟨s,d,hd,?_,⟨a,eq⟩,?_,hb,db⟩
  · by_contra! h
    have : s < a := by omega
    nlinarith [Nat.mul_le_mul_right a h]
  · rw [eq, Nat.mul_div_cancel_left _ hd]

private lemma triangular_factors (k : ℕ) (hk : 0 < k)
    (hs : ((sigma 1 k : ℤ) - 2 * k)^2 = (sigma 1 k : ℤ)) :
    ∃ t : ℕ, 0 < t ∧ sigma 1 k = t^2 ∧ (2*k = t*(t+1) ∨ 2*k+t = t*t) := by
  let z : ℤ := (sigma 1 k : ℤ) - 2*k
  let t := z.natAbs
  have ht : sigma 1 k = t^2 := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [show (t : ℤ) = |z| from Int.natCast_natAbs z, sq_abs]
    exact hs.symm
  have key : (sigma 1 k : ℤ) - 2*k = (t : ℤ) ∨ (sigma 1 k : ℤ) - 2*k = -(t : ℤ) := by
    change z = (z.natAbs : ℤ) ∨ z = -(z.natAbs : ℤ)
    omega
  have rel : 2*k = t*(t+1) ∨ 2*k+t = t*t := by
    rw [mul_add, mul_one, ← sq]
    omega
  refine ⟨t,?_,ht,rel⟩
  by_contra! h
  have : t = 0 := by omega
  simp [this] at rel
  omega

private lemma odd_shape (k t : ℕ) (hk : Odd k) (ht : Odd t)
    (h : 2*k = t*(t+1) ∨ 2*k+t = t*t) (hs : sigma 1 k = t^2) :
    ∃ x y : ℕ, Odd x ∧ Odd y ∧ x^2 + 1 = 2*y^2 ∧ k = x^2*y^2 ∧
      sigma 1 (x^2) * sigma 1 (y^2) = x^4 := by
  obtain ⟨n, hn, hkn⟩ : ∃ n : ℕ, (t+1 = 2*n ∨ 2*n+1 = t) ∧ k = t*n := by
    obtain ⟨r,hr⟩ := ht
    rcases h with h|h
    · exact ⟨r+1, Or.inl (by omega), by nlinarith [congrArg (fun u => t*u) hr]⟩
    · exact ⟨r, Or.inr hr.symm, by nlinarith [congrArg (fun u => t*u) hr]⟩
  have hc : t.Coprime n := by
    rcases hn with e|e
    · exact Nat.Coprime.of_dvd_right (show n ∣ t+1 from ⟨2,by omega⟩) (by simp)
    · rw [← e]
      exact Nat.Coprime.of_dvd_right (dvd_mul_left n 2) (by simp)
  rw [hkn, isMultiplicative_sigma.map_mul_of_coprime hc] at hs
  have ho : Odd n := hk.of_dvd_nat (by rw [hkn];exact dvd_mul_left _ _)
  have os := Nat.odd_mul.mp (show Odd (sigma 1 t * sigma 1 n) by rw [hs]; exact ht.pow)
  obtain ⟨x,hx⟩ := odd_sigma_square t ht os.1
  obtain ⟨y,hy⟩ := odd_sigma_square n ho os.2
  have ox : Odd x := ht.of_dvd_nat (by rw [hx];exact dvd_mul_left _ _)
  have oy : Odd y := ho.of_dvd_nat (by rw [hy];exact dvd_mul_left _ _)
  rw [← sq] at hx hy
  refine ⟨x,y,ox,oy,?_,by rw [← hx,← hy,hkn],?_⟩
  · have := odd_sq_mod x ox
    have := odd_sq_mod y oy
    omega
  · rw [← hx,← hy,hs,hx]; ring

private lemma even_shape (k m : ℕ) (hk : Odd k) (hm : 0 < m)
    (h : 2*k = 2*m*(2*m+1) ∨ 2*k+2*m = 2*m*(2*m)) (hs : sigma 1 k = (2*m)^2) :
    ∃ n : ℕ, Odd m ∧ Odd n ∧ (n+1 = 2*m ∨ n = 2*m+1) ∧ k = m*n ∧
      sigma 1 m * sigma 1 n = 4*m^2 := by
  obtain ⟨n,hn,hkn⟩ : ∃ n : ℕ, (n+1 = 2*m ∨ n = 2*m+1) ∧ k = m*n := by
    rcases h with h|h
    · exact ⟨2*m+1,Or.inr rfl,by nlinarith⟩
    · exact ⟨2*m-1,Or.inl (by omega),by nlinarith [congrArg (fun u => m*u) (show 2*m-1+1 = 2*m by omega)]⟩
  have hc : m.Coprime n := by
    rcases hn with h|h
    · exact (Nat.Coprime.of_dvd_left (show m ∣ n+1 from ⟨2,by omega⟩) (by simp))
    · rw [h]
      exact Nat.Coprime.of_dvd_left (dvd_mul_left m 2) (by simp)
  rw [hkn] at hk hs
  rw [isMultiplicative_sigma.map_mul_of_coprime hc] at hs
  exact ⟨n,(Nat.odd_mul.mp hk).1,(Nat.odd_mul.mp hk).2,hn,hkn,by rw [hs];ring⟩

/-- Negative Pell solutions with restricted prime support. -/
def H1 : Prop :=
  ∀ x y : ℕ, 1 < x → Odd x → Odd y → x^2+1 = 2*y^2 →
    (∀ p : ℕ, p.Prime → p ∣ x → p%8 = 1 ∨ p%8 = 7) →
    (∀ p : ℕ, p.Prime → p ∣ y → p%4 = 1) →
    (∀ d : ℕ, d ∣ sigma 1 (y^2) → d%8 = 1 ∨ d%8 = 7) →
    sigma 1 (x^2) * sigma 1 (y^2) ≠ x^4

/-- The odd analogue of the perfect-number construction. -/
def H2 : Prop :=
  ∀ m : ℕ, 3 < m → m%4 = 1 → m.minFac^2 ∣ m → sigma 1 m = 2*m → ¬ (2*m-1).Prime

/-- For fixed deficiency s, only small divisors of s² need be tried.
Each such divisor determines m, hence at most two companions n. -/
def H3 : Prop :=
  ∀ s d : ℕ, 0 < d → d < s → d ∣ s^2 →
    ∀ m : ℕ, 2*m = s^2/d+s → 3 < m → m%4 = 1 → m.minFac^2 ∣ m →
    sigma 1 m = s^2/d → ∀ n : ℕ, (n+1 = 2*m ∨ n = 2*m+1) → ¬ n.Prime →
    (n = 2*m+1 → IsSquare m) → sigma 1 n ≠ 2*m+s+d

theorem main : H1 → H2 → H3 → OMA.R_oeis_a339599_R1.H2 := by
  intro h1 h2 h3 k hk _ hq
  obtain ⟨t,ht,hs,hr⟩ := triangular_factors k hq.1 hq.2
  rcases Nat.even_or_odd t with he|ho
  · obtain ⟨m,htm⟩ := he
    rw [← two_mul] at htm
    subst t
    obtain ⟨n,om,on,hn,hk',hs'⟩ := even_shape k m hk (by omega) hr hs
    obtain ⟨h4,hsq⟩ := three_impossible m n om on hn hs' odd_sigma_square
    by_cases hsmall : m ≤ 3
    · have : m = 1 := by omega
      rw [hk',this,one_mul]
      omega
    have hm : 3 < m := by omega
    have hmin := min_sq_strict m hm om h4 (show sigma 1 m ∣ 4*m^2 from ⟨_,hs'.symm⟩)
    obtain ⟨hle,hiff,hp⟩ := companion_bound m n hm hn hs'
    exfalso
    by_cases prime : n.Prime
    · apply h2 m hm h4 hmin (hiff.mp prime)
      rw [← hp prime, Nat.add_sub_cancel]
      exact prime
    have hlt := lt_of_le_of_ne hle (mt hiff.mpr prime)
    have hinc := (sigma_inc m (by omega)).1
    obtain ⟨s,d,hd,hds,hdiv,ha,hb,hc⟩ := gap_divisor m _ _ hinc hlt hs'
    exact h3 s d hd hds hdiv m (by omega) hm h4 hmin ha n hn prime hsq hc
  · obtain ⟨x,y,ox,oy,he,hk',hs'⟩ := odd_shape k t hk ho hr hs
    by_cases hx : 1 < x
    · obtain ⟨a,b,c⟩ := pell_support x y ox oy he hs'
      exact (h1 x y hx ox oy he a b c hs').elim
    have : x = 1 := by rw [Nat.odd_iff] at ox; omega
    rw [this,one_pow] at he hk'
    left
    omega

end OMA.R_oeis_a339599_R1_H2_R1

