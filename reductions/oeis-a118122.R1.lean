import OMAStatements.S_oeis_a118122

-- Reduction oeis-a118122.R1 of A118122.
-- Credit: @Dugongue
-- The weight–level–jump construction and the residual formula are due to Rémi Eismann.

namespace OMA.R_oeis_a118122_R1

open OMA.S_oeis_a118122 (pr gap weight top level)

private theorem gap_lt_prime (i : ℕ) : gap i < pr i := by
  have hp : (pr i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have hs : (pr (i + 1)).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (i + 1)
  obtain ⟨q, hq, hpq, hqle⟩ := Nat.exists_prime_lt_and_le_two_mul (pr i) hp.ne_zero
  have hsle : pr (i + 1) ≤ q := by
    by_contra! hn
    exact (not_le_of_gt hpq) (Nat.le_nth_of_lt_nth_succ hn hq)
  have hslt : pr (i + 1) < 2 * pr i := by
    apply lt_of_le_of_ne (hsle.trans hqle)
    intro he
    have h₂ : 2 ∣ pr (i + 1) := ⟨pr i, he⟩
    have htwo := (hs.eq_one_or_self_of_dvd 2 h₂).resolve_left (by decide)
    have := hp.two_le
    omega
  unfold gap
  have := hp.pos
  omega

/-- Remainder witnesses are precisely the residual's divisors above the prime gap. -/
theorem remainder_iff {p g w : ℕ} (hgp : g < p) :
    (0 < w ∧ p % w = g) ↔ g < w ∧ w ∣ p - g := by
  constructor
  · rintro ⟨hw, hmod⟩
    have hlt := Nat.mod_lt p hw
    have he := Nat.mod_add_div p w
    rw [hmod] at hlt he
    exact ⟨hlt, p / w, by omega⟩
  · rintro ⟨hw, t, ht⟩
    have he : p = g + w * t := by omega
    refine ⟨by omega, ?_⟩
    rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw]

private theorem top_eq_residual {i : ℕ} (hcut : gap i < pr i - gap i) :
    top i = pr i - gap i := by
  classical
  let r := pr i - gap i
  have hmod : pr i % r = gap i :=
    ((remainder_iff (gap_lt_prime i)).mpr ⟨hcut, dvd_rfl⟩).2
  have hrle : r ≤ pr i := Nat.sub_le ..
  have hle : r ≤ top i := Nat.le_findGreatest (P := fun w => pr i % w = gap i) hrle hmod
  have htopmod : pr i % top i = gap i :=
    Nat.findGreatest_spec (P := fun w => pr i % w = gap i) hrle hmod
  have hpos : 0 < top i := (by omega : 0 < r).trans_le hle
  have hdiv := ((remainder_iff (gap_lt_prime i)).mp ⟨hpos, htopmod⟩).2
  exact le_antisymm (Nat.le_of_dvd (by omega) hdiv) hle

private theorem level_zero_of_no_residual {i : ℕ} (hcut : pr i - gap i ≤ gap i) : level i = 0 := by
  have hempty : {w : ℕ | 0 < w ∧ pr i % w = gap i} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨hlt, hd⟩ := (remainder_iff (gap_lt_prime i)).mp hw
    exact (not_le_of_gt hlt) ((Nat.le_of_dvd (Nat.sub_pos_of_lt (gap_lt_prime i)) hd).trans hcut)
  simp [level, weight, hempty]

/-- The level is the greatest residual divisor whose complementary divisor exceeds the gap. -/
theorem level_isGreatest {i : ℕ} (hcut : gap i < pr i - gap i) :
    IsGreatest {d : ℕ | d ∣ pr i - gap i ∧ d * (gap i + 1) ≤ pr i - gap i} (level i) := by
  let r := pr i - gap i
  let g := gap i
  let W := {w : ℕ | 0 < w ∧ pr i % w = gap i}
  have hr : 0 < r := by omega
  have hrW : r ∈ W := (remainder_iff (gap_lt_prime i)).mpr ⟨hcut, dvd_rfl⟩
  have hwW : weight i ∈ W := Nat.sInf_mem ⟨r, hrW⟩
  have hweight := (remainder_iff (gap_lt_prime i)).mp hwW
  have hw : 0 < weight i := hwW.1
  have hl : level i = r / weight i := by rw [level, top_eq_residual hcut]
  have hprod : level i * weight i = r := hl ▸ Nat.div_mul_cancel hweight.2
  refine ⟨⟨⟨weight i, hprod.symm⟩, ?_⟩, ?_⟩
  · change level i * (g + 1) ≤ r
    calc
      level i * (g + 1) ≤ level i * weight i := Nat.mul_le_mul_left _ hweight.1
      _ = r := hprod
  · intro d hd
    change d ∣ r ∧ d * (g + 1) ≤ r at hd
    obtain ⟨t, ht⟩ := hd.1
    have hdpos : 0 < d := by
      by_contra! hz
      have : d = 0 := by omega
      simp [this] at ht
      omega
    have hdt : d * (g + 1) ≤ d * t := hd.2.trans_eq ht
    have hgt : g < t := Nat.le_of_mul_le_mul_left hdt hdpos
    have htW : t ∈ W := (remainder_iff (gap_lt_prime i)).mpr ⟨hgt, d, ht.trans (Nat.mul_comm ..)⟩
    have hle : weight i ≤ t := Nat.sInf_le htW
    apply Nat.le_of_mul_le_mul_right _ hw
    calc
      d * weight i ≤ d * t := Nat.mul_le_mul_left _ hle
      _ = r := ht.symm
      _ = level i * weight i := hprod.symm

/-- Positive levels admit a direct divisor certificate with a single cutoff. -/
theorem level_eq_iff {i L : ℕ} (hL : 0 < L) : level i = L ↔
    L ∣ pr i - gap i ∧ L * (gap i + 1) ≤ pr i - gap i ∧
    ∀ d : ℕ, L < d → d ∣ pr i - gap i → pr i - gap i < d * (gap i + 1) := by
  constructor
  · intro he
    have hcut : gap i < pr i - gap i := by
      by_contra! hn
      have := level_zero_of_no_residual hn
      omega
    have hg := level_isGreatest hcut
    rw [he] at hg
    exact ⟨hg.1.1, hg.1.2, fun d hd hdiv => lt_of_not_ge fun hb => hd.not_ge (hg.2 ⟨hdiv, hb⟩)⟩
  · rintro ⟨hdiv, hbound, hmax⟩
    have hcut : gap i < pr i - gap i := by
      have hb := Nat.mul_le_mul_right (gap i + 1) (show 1 ≤ L from hL)
      omega
    refine (level_isGreatest hcut).unique ⟨⟨hdiv, hbound⟩, ?_⟩
    intro d hd
    exact le_of_not_gt fun hlt => (hmax d hlt hd.1).not_ge hd.2

/-- Infinitely many residuals have no divisor greater than 1 below the gap cutoff. -/
def H1 : Prop := Set.Infinite {i : ℕ | gap i < pr i - gap i ∧
  ∀ d : ℕ, 1 < d → d ∣ pr i - gap i → pr i - gap i < d * (gap i + 1)}

/-- Every higher odd level occurs infinitely often as the greatest admissible divisor. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Set.Infinite {i : ℕ |
  (2 * n - 1) ∣ pr i - gap i ∧ (2 * n - 1) * (gap i + 1) ≤ pr i - gap i ∧
  ∀ d : ℕ, 2 * n - 1 < d → d ∣ pr i - gap i → pr i - gap i < d * (gap i + 1)}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a118122.main := by
  intro h₁ h₂ n hn
  by_cases he : n = 1
  · subst n
    unfold H1 at h₁
    exact h₁.mono fun i hi => (level_eq_iff (L := 1) (by decide)).mpr
      ⟨one_dvd _, by simp; exact hi.1, hi.2⟩
  · exact (h₂ n (by omega)).mono fun _ hi => (level_eq_iff (by omega)).mpr hi

/-- The exact conjecture implies the unit-level and higher-level divisor conditions. -/
theorem conditions_of_target (h : type_of% @OMA.S_oeis_a118122.main) : H1 ∧ H2 := by
  constructor
  · exact (h 1 le_rfl).mono fun i hi => by
      have hc := (level_eq_iff (L := 1) (by decide)).mp hi
      simp only [one_mul] at hc
      exact ⟨hc.2.1, hc.2.2⟩
  · exact fun n hn => (h n (by omega)).mono fun _ hi => (level_eq_iff (by omega)).mp hi

end OMA.R_oeis_a118122_R1
