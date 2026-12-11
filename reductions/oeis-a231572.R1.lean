import OMAStatements.S_oeis_a231572

/-!
Every term is odd. Its only possible repeated prime is 5, with exponent
exactly two when repeated. The count therefore splits into Carmichael
numbers, squarefree extras, and extras divisible by 25.
-/

namespace OMA.R_oeis_a231572_R1

open OMA.S_oeis_a231572 (carmichaelLambda InSeq IsCarmichael countSeq countCarm)
open ArithmeticFunction Filter
open scoped Topology

private theorem carmichael_iff (n : ℕ) :
    IsCarmichael n ↔ 1 < n ∧ ¬ n.Prime ∧ carmichaelLambda n ∣ n - 1 := by
  constructor
  · rintro ⟨hn, hp, hall⟩
    refine ⟨hn, hp, Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr fun u => ?_⟩
    have : NeZero n := ⟨by omega⟩
    apply Units.ext
    have h := (ZMod.natCast_eq_natCast_iff _ _ n).mpr
      (hall (u : ZMod n).val (ZMod.val_coe_unit_coprime u))
    simpa only [Nat.cast_pow, ZMod.natCast_zmod_val, Nat.cast_one, Units.val_pow_eq_pow_val,
      Units.val_one] using h
  · rintro ⟨hn, hp, hd⟩
    refine ⟨hn, hp, fun a ha => ?_⟩
    have h := Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hd (ZMod.unitOfCoprime a ha)
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_pow, Nat.cast_one, Units.val_pow_eq_pow_val, Units.val_one,
      ZMod.coe_unitOfCoprime] using congrArg (fun u : (ZMod n)ˣ => (u : ZMod n)) h

private theorem carmichael_mem {n : ℕ} (h : IsCarmichael n) : InSeq n := by
  obtain ⟨hn, hp, hd⟩ := (carmichael_iff n).mp h
  exact ⟨hn, hp, (show 5 * n - 5 = 5 * (n - 1) by omega) ▸ hd.mul_left 5⟩

private theorem seq_odd {n : ℕ} (hn : InSeq n) : Odd n := by
  obtain ⟨hn, hp, hd⟩ := hn
  have hbig : 2 < n := by
    by_contra! h
    have he : n = 2 := by omega
    exact hp (he ▸ Nat.prime_two)
  let : Fact (2 < n) := ⟨hbig⟩
  have hu := Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hd (-1 : (ZMod n)ˣ)
  have he := congrArg (fun u : (ZMod n)ˣ => (u : ZMod n)) hu
  change (-1 : ZMod n) ^ (5 * n - 5) = 1 at he
  obtain ⟨t, ht⟩ := (neg_one_pow_eq_one_iff_even ZMod.neg_one_ne_one).mp he
  exact Nat.odd_iff.mpr (by omega)

private theorem not_dvd_pred {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hd : p ∣ n) :
    ¬ p ∣ n - 1 := by
  intro h
  have h' : p ∣ n - 1 + 1 := by rwa [show n - 1 + 1 = n by omega]
  have h1 : p ∣ 1 := (Nat.dvd_add_iff_left h).mpr (by simpa only [Nat.add_comm] using h')
  exact hp.ne_one (Nat.dvd_one.mp h1)

private theorem pow_dvd_lambda {p n r : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (hn : 0 < n)
    (hd : p ^ (r + 1) ∣ n) : p ^ r ∣ carmichaelLambda n := by
  have h := carmichael_dvd hd
  rw [carmichael_pow_of_prime_ne_two _ hp h₂, Nat.totient_prime_pow_succ hp r] at h
  rw [carmichaelLambda, ← carmichael_eq_exponent (by omega : n ≠ 0)]
  exact (dvd_mul_right (p ^ r) (p - 1)).trans h

private theorem repeated_prime {n p : ℕ} (h : InSeq n) (hp : p.Prime) (hd : p * p ∣ n) : p = 5 := by
  have hpn : p ∣ n := (dvd_mul_right p p).trans hd
  have ho := Nat.odd_iff.mp (seq_odd h)
  have h₂ : p ≠ 2 := by
    intro he
    subst p
    omega
  have hn : 0 < n := h.1.trans' (by decide)
  have hpow : p ^ (1 + 1) ∣ n := by
    change p ^ 2 ∣ n
    rwa [pow_two]
  have hl : p ∣ carmichaelLambda n := by simpa only [pow_one] using pow_dvd_lambda hp h₂ hn hpow
  have hf : p ∣ 5 * (n - 1) := by
    have ht := hl.trans h.2.2
    rwa [show 5 * n - 5 = 5 * (n - 1) by omega] at ht
  have h5 := (hp.dvd_mul.mp hf).resolve_right (not_dvd_pred hp hn hpn)
  exact ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h5).resolve_left hp.ne_one

/-- In this sequence, a repeated prime can occur only to exponent two and only at 5. -/
theorem prime_power_restriction {n : ℕ} (h : InSeq n) : (Squarefree n ↔ ¬ 25 ∣ n) ∧ ¬ 125 ∣ n := by
  have h5 : Nat.Prime 5 := by decide
  refine ⟨⟨fun hs => Nat.squarefree_iff_prime_squarefree.mp hs 5 h5, ?_⟩, ?_⟩
  · intro h25
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    have he := repeated_prime h hp hd
    rw [he] at hd
    exact h25 hd
  · intro h125
    have hn : 0 < n := h.1.trans' (by decide)
    have hd : 5 ^ (2 + 1) ∣ n := h125
    have h25 : 25 ∣ carmichaelLambda n := pow_dvd_lambda h5 (by decide) hn hd
    have ht := h25.trans h.2.2
    rw [show 5 * n - 5 = 5 * (n - 1) by omega] at ht
    have hpred : 5 ∣ n - 1 := by
      obtain ⟨k, hk⟩ := ht
      exact ⟨k, by omega⟩
    exact not_dvd_pred h5 hn ((by decide : 5 ∣ 125).trans h125) hpred

private theorem carmichael_not_25 {n : ℕ} (h : IsCarmichael n) : ¬ 25 ∣ n := by
  intro hd
  obtain ⟨hn, _, he⟩ := (carmichael_iff n).mp h
  have hl : 5 ∣ carmichaelLambda n := pow_dvd_lambda (p := 5) (r := 1) (by decide) (by decide)
    (by omega) hd
  exact not_dvd_pred (by decide : Nat.Prime 5) (by omega : 0 < n) ((by decide : 5 ∣ 25).trans hd) (hl.trans he)

private def squarefreeExtra (n : ℕ) : Prop := InSeq n ∧ ¬ IsCarmichael n ∧ Squarefree n

private def repeatedExtra (n : ℕ) : Prop := InSeq n ∧ 25 ∣ n

private def cut (P : ℕ → Prop) (x : ℕ) : Set ℕ := {n | n ≤ x ∧ P n}

private theorem finite_cut (P : ℕ → Prop) (x : ℕ) : (cut P x).Finite :=
  (Set.finite_Iic x).subset fun _ hn => hn.1

private noncomputable def squarefreeCount (x : ℕ) : ℕ := (cut squarefreeExtra x).ncard

private noncomputable def repeatedCount (x : ℕ) : ℕ := (cut repeatedExtra x).ncard

private theorem count_split (x : ℕ) : countSeq x = countCarm x + squarefreeCount x + repeatedCount x := by
  let C := cut IsCarmichael x
  let S := cut squarefreeExtra x
  let F := cut repeatedExtra x
  have he : cut InSeq x = (C ∪ S) ∪ F := by
    ext n
    constructor
    · rintro ⟨hx, hn⟩
      by_cases hc : IsCarmichael n
      · exact Or.inl (Or.inl ⟨hx, hc⟩)
      by_cases hf : 25 ∣ n
      · exact Or.inr ⟨hx, hn, hf⟩
      · exact Or.inl (Or.inr ⟨hx, hn, hc, (prime_power_restriction hn).1.mpr hf⟩)
    · rintro ((hc | hs) | hf)
      · exact ⟨hc.1, carmichael_mem hc.2⟩
      · exact ⟨hs.1, hs.2.1⟩
      · exact ⟨hf.1, hf.2.1⟩
  have hCS : Disjoint C S := Set.disjoint_left.mpr fun _ hc hs => hs.2.2.1 hc.2
  have hF : Disjoint (C ∪ S) F := Set.disjoint_left.mpr fun n hc hf => by
    rcases hc with hc | hs
    · exact carmichael_not_25 hc.2 hf.2.2
    · exact (prime_power_restriction hs.2.1).1.mp hs.2.2.2 hf.2.2
  have hC := finite_cut IsCarmichael x
  have hS := finite_cut squarefreeExtra x
  have hF' := finite_cut repeatedExtra x
  change (cut InSeq x).ncard = C.ncard + S.ncard + F.ncard
  rw [he, Set.ncard_union_eq hF (hC.union hS) hF', Set.ncard_union_eq hCS hC hS]

private theorem carmichael_prime {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) : carmichael p = p - 1 := by
  simpa only [pow_one, Nat.totient_prime hp] using carmichael_pow_of_prime_ne_two 1 hp h₂

private theorem carmichael_561 : IsCarmichael 561 := by
  apply (carmichael_iff 561).mpr
  have hn : ¬ (561 : ℕ).Prime := by
    intro hp
    rcases (Nat.dvd_prime hp).mp (by decide : 3 ∣ 561) with h | h <;> omega
  refine ⟨by decide, hn, ?_⟩
  rw [carmichaelLambda, ← carmichael_eq_exponent (by decide : (561 : ℕ) ≠ 0),
    show (561 : ℕ) = 3 * (11 * 17) by decide,
    carmichael_mul (by decide : Nat.Coprime 3 (11 * 17)), carmichael_mul (by decide : Nat.Coprime 11 17),
    carmichael_prime (by decide : Nat.Prime 3) (by decide),
    carmichael_prime (by decide : Nat.Prime 11) (by decide),
    carmichael_prime (by decide : Nat.Prime 17) (by decide)]
  decide

/-- The squarefree excess has a positive finite limit after normalization by the Carmichael count. -/
def H1 : Prop := ∃ r : ℝ, 0 < r ∧
  Tendsto (fun x : ℕ => (squarefreeCount x : ℝ) / countCarm x) atTop (𝓝 r)

/-- The repeated-prime excess has a nonnegative finite limit with the same normalization. -/
def H2 : Prop := ∃ s : ℝ, 0 ≤ s ∧
  Tendsto (fun x : ℕ => (repeatedCount x : ℝ) / countCarm x) atTop (𝓝 s)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a231572.main := by
  rintro ⟨r, hr, hlim⟩ ⟨s, hs, hlim'⟩
  have hden : 0 < 1 + r + s := by linarith
  refine ⟨1 / (1 + r + s), div_pos (by norm_num) hden, (div_lt_one hden).mpr (by linarith), ?_⟩
  have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  apply (hconst.div ((hconst.add hlim).add hlim') (ne_of_gt hden)).congr'
  filter_upwards [eventually_ge_atTop (561 : ℕ)] with x hx
  have hcN : 0 < countCarm x := (Set.ncard_pos (finite_cut IsCarmichael x)).mpr ⟨561, hx, carmichael_561⟩
  have hc : (0 : ℝ) < countCarm x := by exact_mod_cast hcN
  change 1 / (1 + (squarefreeCount x : ℝ) / countCarm x + (repeatedCount x : ℝ) / countCarm x) =
    (countCarm x : ℝ) / countSeq x
  rw [count_split, Nat.cast_add, Nat.cast_add]
  have hp : 0 < (countCarm x : ℝ) + squarefreeCount x + repeatedCount x := by positivity
  field_simp [ne_of_gt hc, ne_of_gt hp]

end OMA.R_oeis_a231572_R1
