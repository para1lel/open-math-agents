import OMAStatements.S_oeis_a375348

/-!
Source: https://oeis.org/A375348
Credit: @max-otc

Compare digit scores after discarding a logarithmic number of digits at
both ends. Away from near-ties, the clipped lead is the indicator of the
unique mode of the original list.
-/

namespace OMA.R_oeis_a375348_R1

open OMA.S_oeis_a375348 Filter
open scoped Topology

private theorem count_drop_bounds (l : List ℕ) (k d : ℕ) :
    (l.drop k).count d ≤ l.count d ∧ l.count d ≤ (l.drop k).count d + k := by
  have h := congrArg (List.count d) (List.take_append_drop k l)
  rw [List.count_append] at h
  have ht : (l.take k).count d ≤ k :=
    (List.count_le_length (l := l.take k) (a := d)).trans (by simp)
  omega

private theorem count_trim_bounds (l : List ℕ) (k d : ℕ) :
    ((l.drop k).reverse.drop k).count d ≤ l.count d ∧
      l.count d ≤ ((l.drop k).reverse.drop k).count d + 2 * k := by
  have h := count_drop_bounds l k d
  have h' := count_drop_bounds (l.drop k).reverse k d
  rw [List.count_reverse] at h'
  omega

private theorem mode_of_strict (n d : ℕ) (hd : d < 10)
    (h : ∀ e < 10, e ≠ d → (digitsNZ n).count e < (digitsNZ n).count d) : a n = d := by
  let l := digitsNZ n
  have hd' : d ∈ Finset.range 10 := Finset.mem_range.mpr hd
  have hmax : maxCount l = l.count d := by
    unfold maxCount
    apply le_antisymm (Finset.sup_le fun e he => ?_) (Finset.le_sup (f := fun j => l.count j) hd')
    by_cases hed : e = d
    · exact hed ▸ le_rfl
    · exact (h e (Finset.mem_range.mp he) hed).le
  have hm : modes l = {d} := by
    ext e
    simp only [modes, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, hmax]
    constructor
    · rintro ⟨he, he'⟩
      by_contra hne
      exact (h e he hne).ne he'
    · rintro rfl
      exact ⟨hd, rfl⟩
  change (if (modes l).card = 1 then ∑ j ∈ modes l, (j : ℤ) else -1) = d
  simp [hm]

private theorem ordinary_iff_digit (n : ℕ) :
    a n ≠ -1 ↔ (a n).toNat < 10 ∧ a n = ((a n).toNat : ℤ) := by
  unfold a
  split
  · rename_i h
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp h
    have hm : d ∈ modes (digitsNZ n) := by simp [hd]
    have hlt : d < 10 := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
    simp [hd, hlt, show (d : ℤ) ≠ -1 by omega]
  · simp

private theorem stable_scores (n k : ℕ) (l : List ℕ)
    (hl : l = (((digitsNZ n).drop k).reverse.drop k))
    (h : ∀ d < 10, ∀ e < 10, d ≠ e → l.count d + 2 * k < l.count e ∨ l.count e + 2 * k < l.count d) :
    ∃ c : ℕ, c < 10 ∧ a n = c ∧ ∀ d < 10,
      max 0 (min 1 (((l.count d : ℝ) - ((Finset.range 10).erase d).sup (fun e => l.count e)) /
        ((2 * k : ℕ) + 1))) = if d = c then 1 else 0 := by
  obtain ⟨c, hc, hmax⟩ := Finset.exists_mem_eq_sup (Finset.range 10) (by simp) (fun d => l.count d)
  have hclt := Finset.mem_range.mp hc
  have hlead (e : ℕ) (he : e < 10) (hne : e ≠ c) : l.count e + 2 * k < l.count c := by
    have hec := Finset.le_sup (f := fun d => l.count d) (Finset.mem_range.mpr he)
    rw [hmax] at hec
    rcases h e he c hclt hne with ha | ha
    · exact ha
    · omega
  have ha : a n = c := mode_of_strict n c hclt (fun e he hne => by
    have he' := count_trim_bounds (digitsNZ n) k e
    have hc' := count_trim_bounds (digitsNZ n) k c
    rw [← hl] at he' hc'
    have hec := hlead e he hne
    omega)
  refine ⟨c, hclt, ha, fun d hd => ?_⟩
  by_cases hdc : d = c
  · subst d
    rw [if_pos rfl]
    have hsup : ((Finset.range 10).erase c).sup (fun e => l.count e) ≤ l.count c - (2 * k + 1) := by
      apply Finset.sup_le
      intro e he
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp he
      have hec := hlead e (Finset.mem_range.mp hmem) hne
      omega
    have hsize : 2 * k + 1 ≤ l.count c := by
      by_cases hz : c = 0
      · have hh := hlead 1 (by decide) (by omega)
        omega
      · have hh := hlead 0 (by decide) (Ne.symm hz)
        omega
    have hnum : ((2 * k : ℕ) : ℝ) + 1 ≤
        (l.count c : ℝ) - ((Finset.range 10).erase c).sup (fun e => l.count e) := by
      have hh : ((Finset.range 10).erase c).sup (fun e => l.count e) + (2 * k + 1) ≤ l.count c := by omega
      have hh' : (↑(((Finset.range 10).erase c).sup (fun e => l.count e)) : ℝ) +
          (↑(2 * k) + 1) ≤ (l.count c : ℝ) := by exact_mod_cast hh
      linarith only [hh']
    rw [min_eq_left ((le_div_iff₀ (by positivity)).2 (by simpa using hnum)), max_eq_right zero_le_one]
  · rw [if_neg hdc]
    have hcs := Finset.le_sup (f := fun e => l.count e) (Finset.mem_erase.mpr ⟨Ne.symm hdc, hc⟩)
    have hdc' := hlead d hd hdc
    have hnum : (l.count d : ℝ) - ((Finset.range 10).erase d).sup (fun e => l.count e) ≤ 0 :=
      sub_nonpos.mpr (by exact_mod_cast (show l.count d ≤ ((Finset.range 10).erase d).sup (fun e => l.count e) by omega))
    exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg hnum (by positivity)))

private theorem average_error (P B : ℕ → Prop) [DecidablePred P] [DecidablePred B] (w : ℕ → ℝ)
    (hw : ∀ n, 0 ≤ w n ∧ w n ≤ 1)
    (heq : ∀ n, ¬ B n → w n = if P n then 1 else 0)
    (hB : Tendsto (fun N : ℕ => (((Finset.range N).filter B).card : ℝ) / N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (((Finset.range N).filter P).card : ℝ) / N -
      (∑ n ∈ Finset.range N, w n) / N) atTop (𝓝 0) := by
  have hb (N : ℕ) : |(((Finset.range N).filter P).card : ℝ) / N -
      (∑ n ∈ Finset.range N, w n) / N| ≤ (((Finset.range N).filter B).card : ℝ) / N := by
    have hcount (Q : ℕ → Prop) [DecidablePred Q] : (((Finset.range N).filter Q).card : ℝ) =
        ∑ n ∈ Finset.range N, if Q n then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter]; simp
    rw [hcount P, hcount B, ← sub_div, ← Finset.sum_sub_distrib, abs_div]
    rw [abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    by_cases hn : B n
    · rw [if_pos hn]
      split <;> rw [abs_le] <;> constructor <;> linarith [(hw n).1, (hw n).2]
    · rw [if_neg hn, heq n hn, sub_self, abs_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [neg_zero] using hB.neg) hB
    (fun N => (abs_le.mp (hb N)).1) (fun N => (abs_le.mp (hb N)).2)

/-- Trim `log₁₀(n+1)` digits from each end. The clipped normalized lead has the same
empirical mean for each digit, up to a discrepancy tending to zero. -/
def H1 : Prop :=
  let k := fun n : ℕ => Nat.log 10 (n + 1)
  let l := fun n : ℕ => (((digitsNZ n).drop (k n)).reverse.drop (k n))
  let w := fun d n : ℕ => max 0 (min 1 ((((l n).count d : ℝ) -
    ((Finset.range 10).erase d).sup (fun e => (l n).count e)) / ((2 * k n : ℕ) + 1)))
  ∀ d : ℕ, d < 10 → Tendsto (fun N : ℕ =>
    (∑ n ∈ Finset.range N, w d n) / N - (∑ n ∈ Finset.range N, w 0 n) / N) atTop (𝓝 0)

/-- A pair of trimmed digit counts occurs within the trimming allowance on a set of density zero. -/
def H2 : Prop :=
  let k := fun n : ℕ => Nat.log 10 (n + 1)
  let l := fun n : ℕ => (((digitsNZ n).drop (k n)).reverse.drop (k n))
  let B := fun n : ℕ => ∃ d < 10, ∃ e < 10, d ≠ e ∧
    (l n).count d ≤ (l n).count e + 2 * k n ∧ (l n).count e ≤ (l n).count d + 2 * k n
  Tendsto (fun N : ℕ => ((@Finset.filter ℕ B (Classical.decPred B) (Finset.range N)).card : ℝ) / N)
    atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a375348.main := by
  classical
  intro hs hb
  let k := fun n : ℕ => Nat.log 10 (n + 1)
  let l := fun n : ℕ => (((digitsNZ n).drop (k n)).reverse.drop (k n))
  let w := fun d n : ℕ => max 0 (min 1 ((((l n).count d : ℝ) -
    ((Finset.range 10).erase d).sup (fun e => (l n).count e)) / ((2 * k n : ℕ) + 1)))
  let B := fun n : ℕ => ∃ d < 10, ∃ e < 10, d ≠ e ∧
    (l n).count d ≤ (l n).count e + 2 * k n ∧ (l n).count e ≤ (l n).count d + 2 * k n
  letI : DecidablePred B := Classical.decPred B
  let P := fun d n : ℕ => a n = (d : ℤ)
  let Q := fun d N : ℕ => (((Finset.range N).filter (P d)).card : ℝ) / N
  let T := fun N : ℕ => (((Finset.range N).filter (fun n => a n ≠ -1)).card : ℝ) / N
  let W := fun d N : ℕ => (∑ n ∈ Finset.range N, w d n) / N
  have hB : Tendsto (fun N : ℕ => (((Finset.range N).filter B).card : ℝ) / N) atTop (𝓝 0) := hb
  have hstable (n : ℕ) (hn : ¬ B n) := stable_scores n (k n) (l n) rfl (fun d hd e he hne => by
    have hh : ¬ ((l n).count d ≤ (l n).count e + 2 * k n ∧
        (l n).count e ≤ (l n).count d + 2 * k n) := fun hh => hn ⟨d, hd, e, he, hne, hh⟩
    omega)
  have hweight (d : ℕ) (hd : d < 10) (n : ℕ) (hn : ¬ B n) :
      w d n = if P d n then 1 else 0 := by
    obtain ⟨c, _, hc, hw⟩ := hstable n hn
    have h : P d n ↔ d = c := by simp [P, hc, eq_comm]
    simpa only [w, h, eq_comm] using hw d hd
  have hS (d : ℕ) (hd : d < 10) : Tendsto (fun N => W d N - W 0 N) atTop (𝓝 0) := hs d hd
  have hdiff (d : ℕ) (hd : d < 10) : Tendsto (fun N => Q d N - Q 0 N) atTop (𝓝 0) := by
    have hE (e : ℕ) (he : e < 10) : Tendsto (fun N => Q e N - W e N) atTop (𝓝 0) :=
      average_error (P e) B (w e)
        (fun n => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩) (hweight e he) hB
    have hh := ((hE d hd).add (hS d hd)).sub (hE 0 (by decide))
    simp only [add_zero, sub_zero] at hh
    exact hh.congr (fun N => by abel)
  have hT : Tendsto T atTop (𝓝 1) := by
    have he := average_error (fun n => a n ≠ -1) B (fun _ => 1)
      (fun _ => ⟨zero_le_one, le_rfl⟩) (fun n hn => by
        obtain ⟨c, _, hc, _⟩ := hstable n hn
        simp [hc, show (c : ℤ) ≠ -1 by omega]) hB
    have h' := he.add (tendsto_const_nhds (x := (1 : ℝ)))
    simp only [zero_add] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN' : (N : ℝ) ≠ 0 := by positivity
    simp [T, hN']
  have hsum (N : ℕ) : (∑ d ∈ Finset.range 10, Q d N) = T N := by
    let A := (Finset.range N).filter (fun n => a n ≠ -1)
    have hpart := Finset.sum_card_fiberwise_eq_card_filter A (Finset.range 10) (fun n => (a n).toNat)
    have hcover : A.filter (fun n => (a n).toNat ∈ Finset.range 10) = A :=
      Finset.filter_eq_self.mpr (fun n hn =>
        Finset.mem_range.mpr ((ordinary_iff_digit n).1 (Finset.mem_filter.mp hn).2).1)
    have hcount : (∑ d ∈ Finset.range 10, ((Finset.range N).filter (P d)).card) = A.card := by
      rw [← hcover, ← hpart]
      apply Finset.sum_congr rfl
      intro d hd
      congr 1
      ext n
      have hne : (d : ℤ) ≠ -1 := by omega
      simp only [A, P, Finset.mem_filter, and_assoc]
      constructor
      · rintro ⟨hn, hnd⟩
        exact ⟨hn, hnd ▸ hne, by simp [hnd]⟩
      · rintro ⟨hn, hno, hnd⟩
        exact ⟨hn, ((ordinary_iff_digit n).1 hno).2.trans (congrArg (fun j : ℕ => (j : ℤ)) hnd)⟩
    simp only [Q, T, ← Finset.sum_div, ← Nat.cast_sum, hcount, A]
  intro d hd
  have hsumdiff := tendsto_finsetSum (Finset.range 10) (fun j hj => (hdiff d hd).sub (hdiff j (Finset.mem_range.mp hj)))
  have hnorm : Tendsto (Q d) atTop (𝓝 (1 / 10 : ℝ)) := by
    have hh := (hsumdiff.add hT).div_const 10
    simp only [sub_zero, Finset.sum_const_zero, zero_add] at hh
    refine hh.congr (fun N => ?_)
    simp only [sub_sub_sub_cancel_right, Finset.sum_sub_distrib, hsum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    ring
  have hr := hnorm.div hT one_ne_zero
  rw [div_one] at hr
  refine hr.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  exact div_div_div_cancel_right₀ (by positivity : (N : ℝ) ≠ 0) _ _

end OMA.R_oeis_a375348_R1
