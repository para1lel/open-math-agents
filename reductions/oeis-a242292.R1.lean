import OMAStatements.S_oeis_a242292

-- Reduction oeis-a242292.R1 of A242292: Least prime divisor of 2^n - n which does not divide any 2^k - k with 0 < k < n, or 1 if such a primitive prime divisor of 2^n - n
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a242292_R1

open OMA.S_oeis_a242292

private noncomputable abbrev ord (p : ℕ) : ℕ := orderOf (2 : ZMod p)

private theorem two_ne_zero {p : ℕ} (hodd : 2 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hcast : ((2 : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) := by simpa using h
  have hm := (ZMod.natCast_eq_natCast_iff 2 0 p).1 hcast
  have hd : p ∣ 2 := Nat.modEq_zero_iff_dvd.mp hm
  exact (not_le_of_gt hodd) (Nat.le_of_dvd (by decide) hd)

private theorem order_data {p : ℕ} (hp : p.Prime) (hodd : 2 < p) :
    0 < ord p ∧ p.Coprime (ord p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hd : ord p ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one (two_ne_zero hodd)
  have hpred : 0 < p - 1 := by omega
  exact ⟨Nat.pos_of_dvd_of_pos hd hpred, hp.coprime_iff_not_dvd.2 fun h =>
    (Nat.not_dvd_of_pos_of_lt hpred (by omega)) (h.trans hd)⟩

private theorem root_iff (p n : ℕ) :
    p ∣ 2 ^ n - n ↔ n ≡ 2 ^ (n % ord p) [MOD p] := by
  have he : 2 ^ n ≡ 2 ^ (n % ord p) [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ p).1
    push_cast
    exact (pow_mod_orderOf (2 : ZMod p) n).symm
  rw [← Nat.modEq_iff_dvd' (Nat.lt_pow_self (by decide : 1 < 2)).le]
  exact ⟨fun h => h.trans he, fun h => h.trans he.symm⟩

private theorem root_rem (p n : ℕ) :
    (p ∣ 2 ^ (n % (p * ord p)) - n % (p * ord p)) ↔ p ∣ 2 ^ n - n := by
  have hp : p ∣ p * ord p := dvd_mul_right _ _
  have hd : ord p ∣ p * ord p := dvd_mul_left _ _
  simp only [root_iff, Nat.ModEq, Nat.mod_mod_of_dvd n hp, Nat.mod_mod_of_dvd n hd]

private theorem positive_of_root {p k : ℕ} (hp : p.Prime) (hk : p ∣ 2 ^ k - k) : 0 < k := by
  cases k with
  | zero => exact (hp.not_dvd_one (by simpa using hk)).elim
  | succ k => exact Nat.succ_pos k

/-- Every exponent residue gives exactly one positive root in a period. -/
theorem unique_root_per_exponent {p r : ℕ} (hp : p.Prime) (hodd : 2 < p) (hr : r < ord p) :
    ∃! k : ℕ, 0 < k ∧ k < p * ord p ∧ k % ord p = r ∧ p ∣ 2 ^ k - k := by
  obtain ⟨hd, hc⟩ := order_data hp hodd
  let x := Nat.chineseRemainder hc (2 ^ r) r
  let k := x.1 % (p * ord p)
  have hp' : p ∣ p * ord p := dvd_mul_right _ _
  have hd' : ord p ∣ p * ord p := dvd_mul_left _ _
  have hkP : k ≡ 2 ^ r [MOD p] := by
    change (x.1 % (p * ord p)) % p = _
    rw [Nat.mod_mod_of_dvd _ hp']
    exact x.2.1
  have hkD : k % ord p = r := by
    change (x.1 % (p * ord p)) % ord p = r
    rw [Nat.mod_mod_of_dvd _ hd']
    exact Eq.trans (show x.1 % ord p = r % ord p from x.2.2) (Nat.mod_eq_of_lt hr)
  have hkRoot : p ∣ 2 ^ k - k := (root_iff _ _).2 (by simpa only [hkD] using hkP)
  have hkPos := positive_of_root hp hkRoot
  have hkLt : k < p * ord p := Nat.mod_lt _ (Nat.mul_pos hp.pos hd)
  refine ⟨k, ⟨hkPos, hkLt, hkD, hkRoot⟩, ?_⟩
  intro j ⟨_, hjLt, hjD, hjRoot⟩
  have hjP : j ≡ 2 ^ r [MOD p] := by simpa only [hjD] using (root_iff _ _).1 hjRoot
  have hjkD : j ≡ k [MOD ord p] := hjD.trans hkD.symm
  exact ((Nat.modEq_and_modEq_iff_modEq_mul hc).1
    ⟨hjP.trans hkP.symm, hjkD⟩).eq_of_lt_of_lt hjLt hkLt

private theorem odd_primitive_iff {p n : ℕ} (hp : p.Prime) (hodd : 2 < p) :
    Prim n p ↔ n < p * ord p ∧ n ≡ 2 ^ (n % ord p) [MOD p] ∧
      ∀ k : ℕ, k < p * ord p → k ≡ 2 ^ (k % ord p) [MOD p] → n ≤ k := by
  obtain ⟨hd, _⟩ := order_data hp hodd
  have hpos := Nat.mul_pos hp.pos hd
  constructor
  · rintro ⟨_, hdiv, hfirst⟩
    have hrdiv := (root_rem p n).2 hdiv
    have hrpos := positive_of_root hp hrdiv
    have hnlt : n < p * ord p := by
      by_contra! h
      exact hfirst _ hrpos ((Nat.mod_lt _ hpos).trans_le h) hrdiv
    refine ⟨hnlt, (root_iff _ _).1 hdiv, ?_⟩
    intro k _ hk
    have hkdiv := (root_iff _ _).2 hk
    exact le_of_not_gt fun h => hfirst k (positive_of_root hp hkdiv) h hkdiv
  · rintro ⟨hnlt, hnr, hmin⟩
    refine ⟨hp, (root_iff _ _).2 hnr, ?_⟩
    intro k _ hk hdiv
    exact (not_le_of_gt hk) (hmin k (hk.trans hnlt) ((root_iff _ _).1 hdiv))

private theorem small_certificate (n p : ℕ) (hp : p.Prime) (hd : p ∣ 2 ^ n - n)
    (hn : ∀ k ∈ Finset.Ioo 0 n, ¬ p ∣ 2 ^ k - k) : Prim n p :=
  ⟨hp, hd, fun k hk hkn => hn k (Finset.mem_Ioo.mpr ⟨hk, hkn⟩)⟩

private theorem small_indices (n : ℕ) (hn : 0 < n) (hlt : n ≤ 16)
    (h : n ∉ ({1, 5, 16} : Finset ℕ)) : ∃ p : ℕ, Prim n p := by
  interval_cases n
  · exact (h (by decide)).elim
  · exact ⟨2, small_certificate _ _ (by decide) (by decide) (by decide)⟩
  · exact ⟨5, small_certificate _ _ (by decide) (by decide) (by decide)⟩
  · exact ⟨3, small_certificate _ _ (by decide) (by decide) (by decide)⟩
  · exact (h (by decide)).elim
  · exact ⟨29, small_certificate _ _ (by decide) (by decide) (by decide)⟩
  · exact ⟨11, small_certificate _ _ (by decide) (by decide) (by decide)⟩
  · exact ⟨31, small_certificate _ _ (by decide) (by decide) (by decide)⟩
  · exact ⟨503, small_certificate _ _ (by norm_num) (by decide) (by decide)⟩
  · exact ⟨13, small_certificate _ _ (by decide) (by decide) (by decide)⟩
  · exact ⟨7, small_certificate _ _ (by decide) (by decide) (by decide)⟩
  · exact ⟨1021, small_certificate _ _ (by norm_num) (by decide) (by decide)⟩
  · exact ⟨8179, small_certificate _ _ (by norm_num) (by decide) (by decide)⟩
  · exact ⟨1637, small_certificate _ _ (by norm_num) (by decide) (by decide)⟩
  · exact ⟨4679, small_certificate _ _ (by norm_num) (by decide) (by decide)⟩
  · exact (h (by decide)).elim

private theorem prime_eq_of_dvd_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : p ∣ q) :
    p = q := ((Nat.dvd_prime hq).1 hd).resolve_left hp.ne_one

/-- None of the three listed exceptions has a primitive divisor. -/
theorem no_primitive_at_exceptions {n : ℕ} (hn : n ∈ ({1, 5, 16} : Finset ℕ)) :
    ¬ ∃ p : ℕ, Prim n p := by
  rintro ⟨p, hp, hd, hfirst⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · exact hp.not_dvd_one (by simpa using hd)
  · have hp3 : p ∣ 3 := hp.dvd_of_dvd_pow (show p ∣ 3 ^ 3 from hd)
    have he := prime_eq_of_dvd_prime hp (by decide : Nat.Prime 3) hp3
    subst p
    exact hfirst 4 (by decide) (by decide) (by decide)
  · have hf : p ∣ 2 ^ 4 * 3 ^ 2 * 5 * 7 * 13 := hd
    have hcases : p ∣ 2 ∨ p ∣ 3 ∨ p ∣ 5 ∨ p ∣ 7 ∨ p ∣ 13 := by
      simp only [hp.dvd_mul, or_assoc] at hf
      exact hf.imp (fun h => hp.dvd_of_dvd_pow h) (Or.imp (fun h => hp.dvd_of_dvd_pow h) id)
    rcases hcases with h | h | h | h | h
    · have he := prime_eq_of_dvd_prime hp (by decide : Nat.Prime 2) h
      subst p
      exact hfirst 2 (by decide) (by decide) (by decide)
    · have he := prime_eq_of_dvd_prime hp (by decide : Nat.Prime 3) h
      subst p
      exact hfirst 4 (by decide) (by decide) (by decide)
    · have he := prime_eq_of_dvd_prime hp (by decide : Nat.Prime 5) h
      subst p
      exact hfirst 3 (by decide) (by decide) (by decide)
    · have he := prime_eq_of_dvd_prime hp (by decide : Nat.Prime 7) h
      subst p
      exact hfirst 11 (by decide) (by decide) (by decide)
    · have he := prime_eq_of_dvd_prime hp (by decide : Nat.Prime 13) h
      subst p
      exact hfirst 10 (by decide) (by decide) (by decide)

/-- Beyond 16, each odd index is the first root in an odd prime's order period. -/
def H1 : Prop := ∀ n : ℕ, 16 < n → Odd n → ∃ p : ℕ, p.Prime ∧ 2 < p ∧
    let d := orderOf (2 : ZMod p)
    n < p * d ∧ n ≡ 2 ^ (n % d) [MOD p] ∧
      ∀ k : ℕ, k < p * d → k ≡ 2 ^ (k % d) [MOD p] → n ≤ k

/-- Beyond 16, each even index is the first root in an odd prime's order period. -/
def H2 : Prop := ∀ n : ℕ, 16 < n → Even n → ∃ p : ℕ, p.Prime ∧ 2 < p ∧
    let d := orderOf (2 : ZMod p)
    n < p * d ∧ n ≡ 2 ^ (n % d) [MOD p] ∧
      ∀ k : ℕ, k < p * d → k ≡ 2 ^ (k % d) [MOD p] → n ≤ k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242292.main := by
  intro hodd heven n hn hnone
  by_contra hnot
  apply hnone
  by_cases hsmall : n ≤ 16
  · exact small_indices n hn hsmall hnot
  · rcases Nat.even_or_odd n with hparity | hparity
    · obtain ⟨p, hp, hpodd, hz⟩ := heven n (by omega) hparity
      exact ⟨p, (odd_primitive_iff hp hpodd).2 hz⟩
    · obtain ⟨p, hp, hpodd, hz⟩ := hodd n (by omega) hparity
      exact ⟨p, (odd_primitive_iff hp hpodd).2 hz⟩

private theorem of_original_at (h : type_of% @OMA.S_oeis_a242292.main) {n : ℕ} (hn : 16 < n) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ n < p * ord p ∧ n ≡ 2 ^ (n % ord p) [MOD p] ∧
      ∀ k : ℕ, k < p * ord p → k ≡ 2 ^ (k % ord p) [MOD p] → n ≤ k := by
  have he : ∃ p : ℕ, Prim n p := by
    by_contra hnop
    have hm := h n (by omega) hnop
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    omega
  obtain ⟨p, hp⟩ := he
  have hp2 : p ≠ 2 := by
    intro heq
    subst p
    exact hp.2.2 2 (by decide) (by omega) (by decide)
  have hodd : 2 < p := lt_of_le_of_ne hp.1.two_le (Ne.symm hp2)
  exact ⟨p, hp.1, hodd, (odd_primitive_iff hp.1 hodd).1 hp⟩

/-- The original conjecture implies both remaining first-root assertions. -/
theorem of_original : (type_of% @OMA.S_oeis_a242292.main) → H1 ∧ H2 :=
  fun h => ⟨fun _ hn _ => of_original_at h hn, fun _ hn _ => of_original_at h hn⟩

end OMA.R_oeis_a242292_R1
