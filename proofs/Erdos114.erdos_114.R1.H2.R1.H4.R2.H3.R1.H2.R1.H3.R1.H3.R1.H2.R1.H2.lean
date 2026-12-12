import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1

-- Step Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2
-- Credit: @para1lel

/-! Each missed half of a cell with positive midpoint costs a distinct root.
For horizontal slices we pair opposite heights, so that the two root counts
share a single degree-28 bound on the full circle. -/

open Set MeasureTheory Polynomial
open scoped ENNReal

namespace SliceCount

noncomputable section

private def step (u : ℝ) : ℝ := if 0 < u then 1 else 0

private lemma step_nonneg (u : ℝ) : 0 ≤ step u := by unfold step; split <;> norm_num

private lemma step_eq {P : ℝ → ℝ} :
    (fun x => step (P x)) = {x | 0 < P x}.indicator (fun _ => (1:ℝ)) := by
  ext x
  simp [step, Set.indicator]

private lemma int_step {P : ℝ → ℝ} (hp : Continuous P) (a b : ℝ) :
    IntegrableOn (fun x => step (P x)) (Icc a b) volume := by
  rw [step_eq]
  exact (integrableOn_const measure_Icc_lt_top.ne).indicator
    (isOpen_lt continuous_const hp).measurableSet

private def half (c : ℕ → ℝ) (w : ℝ) (k : ℕ × Bool) : Set ℝ :=
  if k.2 then Ioo (c k.1) (c k.1 + w) else Ioo (c k.1 - w) (c k.1)

private lemma half_mem {c : ℕ → ℝ} {w x : ℝ} {k : ℕ × Bool} (hx : x ∈ half c w k) :
    c k.1 - w < x ∧ x < c k.1 + w := by
  simp only [half] at hx
  split at hx <;> rw [mem_Ioo] at hx <;> constructor <;> linarith

private lemma half_unique {c : ℕ → ℝ} {w : ℝ} {s : Finset ℕ}
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i < j → c i + w ≤ c j - w)
    {k l : ℕ × Bool} (hk : k.1 ∈ s) (hl : l.1 ∈ s) {x : ℝ}
    (hx : x ∈ half c w k) (hy : x ∈ half c w l) : k = l := by
  have h := half_mem hx
  have h' := half_mem hy
  rcases lt_trichotomy k.1 l.1 with hlt|he|hgt
  · linarith [hsep _ hk _ hl hlt]
  · rcases k with ⟨i,b⟩
    rcases l with ⟨j,d⟩
    change i = j at he
    subst j
    cases b <;> cases d <;> try rfl
    all_goals simp only [half, Bool.false_eq_true, if_false, if_true, mem_Ioo] at hx hy
    all_goals linarith
  · linarith [hsep _ hl _ hk hgt]

private lemma half_root {P : ℝ → ℝ} (hp : Continuous P) {c : ℕ → ℝ} {w : ℝ}
    {k : ℕ × Bool} (hm : 0 < P (c k.1)) (hb : ¬ half c w k ⊆ {x | 0 < P x}) :
    ∃ x ∈ half c w k, P x = 0 := by
  obtain ⟨x,hx,hpx⟩ := not_subset.mp hb
  have hn : P x ≤ 0 := le_of_not_gt hpx
  simp only [half] at hx ⊢
  split at hx
  · rename_i he
    rw [if_pos he]
    obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc' hx.1.le hp.continuousOn
      (show (0:ℝ) ∈ Icc (P x) (P (c k.1)) from ⟨hn,hm.le⟩)
    refine ⟨y, ⟨hy.1.lt_of_ne ?_, hy.2.trans_lt hx.2⟩,hy'⟩
    rintro rfl
    exact hm.ne hy'.symm
  · rename_i he
    rw [if_neg he]
    obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc hx.2.le hp.continuousOn
      (show (0:ℝ) ∈ Icc (P x) (P (c k.1)) from ⟨hn,hm.le⟩)
    refine ⟨y, ⟨hx.1.trans_le hy.1, hy.2.lt_of_ne ?_⟩,hy'⟩
    intro h
    exact hm.ne (by rw [← h, hy'])

/-- Charge only those open halves not contained in the positive set. Their
roots lie in the interior of the integration range, even for boundary cells. -/
private lemma quadrature {P : ℝ → ℝ} (hp : Continuous P) {s : Finset ℕ}
    {a b w : ℝ} (hw : 0 < w) {c : ℕ → ℝ}
    (hs : ∀ i ∈ s, a ≤ c i - w ∧ c i + w ≤ b)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i < j → c i + w ≤ c j - w)
    (hm : ∀ i ∈ s, 0 < P (c i)) :
    ∃ T : Finset ℝ, (∀ x ∈ T, x ∈ Ioo a b ∧ P x = 0) ∧
      (T.Nonempty → ∃ x, 0 < P x) ∧
      w * (2 * (s.card : ℝ) - T.card) ≤ ∫ x in Icc a b, step (P x) := by
  classical
  let all := s ×ˢ (Finset.univ : Finset Bool)
  let pos := {x | 0 < P x}
  let good := all.filter (fun k => half c w k ⊆ pos)
  let bad := all.filter (fun k => ¬ half c w k ⊆ pos)
  have mem {k : ℕ × Bool} (hk : k ∈ all) : k.1 ∈ s := (Finset.mem_product.mp hk).1
  have interior {k : ℕ × Bool} (hk : k ∈ all) {x : ℝ} (hx : x ∈ half c w k) : x ∈ Ioo a b :=
    ⟨(hs _ (mem hk)).1.trans_lt (half_mem hx).1, (half_mem hx).2.trans_le (hs _ (mem hk)).2⟩
  have ex : ∀ k ∈ bad, ∃ x ∈ half c w k, P x = 0 := fun k hk =>
    half_root hp (hm _ (mem (Finset.mem_filter.mp hk).1)) (Finset.mem_filter.mp hk).2
  choose! root hmem hroot using ex
  refine ⟨bad.image root, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨interior (Finset.mem_filter.mp hk).1 (hmem k hk), hroot k hk⟩
  · rintro ⟨x,hx⟩
    obtain ⟨k,hk,_⟩ := Finset.mem_image.mp hx
    exact ⟨_,hm _ (mem (Finset.mem_filter.mp hk).1)⟩
  have hinj : InjOn root ↑bad := by
    intro k hk l hl he
    exact half_unique hsep (mem (Finset.mem_filter.mp hk).1) (mem (Finset.mem_filter.mp hl).1)
      (hmem k hk) (he.symm ▸ hmem l hl)
  have hc : good.card + bad.card = s.card * 2 := by
    unfold good bad
    rw [Finset.card_filter_add_card_filter_not]
    simp [all]
  have hd : (↑good : Set (ℕ × Bool)).PairwiseDisjoint (half c w) := by
    rw [Set.pairwiseDisjoint_iff]
    rintro k hk l hl ⟨x,hx,hy⟩
    exact half_unique hsep (mem (Finset.mem_filter.mp hk).1) (mem (Finset.mem_filter.mp hl).1) hx hy
  have hsub : (⋃ k ∈ good, half c w k) ⊆ pos ∩ Icc a b := by
    intro x hx
    obtain ⟨k,hk,hx⟩ := mem_iUnion₂.mp hx
    exact ⟨(Finset.mem_filter.mp hk).2 hx, Ioo_subset_Icc_self
      (interior (Finset.mem_filter.mp hk).1 hx)⟩
  have hms : MeasurableSet pos := (isOpen_lt continuous_const hp).measurableSet
  rw [Finset.card_image_of_injOn hinj, step_eq, integral_indicator_const _ hms,
    measureReal_restrict_apply hms, smul_eq_mul, mul_one]
  apply le_trans _ (measureReal_mono hsub (measure_lt_top_mono inter_subset_right measure_Icc_lt_top).ne)
  rw [measureReal_biUnion_finset hd (by intros; unfold half; split <;> exact measurableSet_Ioo)
    (by intros; unfold half; split <;> rw [Real.volume_Ioo]; all_goals finiteness)]
  have hvol (k : ℕ × Bool) : volume.real (half c w k) = w := by
    unfold half
    split <;> rw [Real.volume_real_Ioo] <;> simp [hw.le]
  simp only [hvol, Finset.sum_const, nsmul_eq_mul]
  have hh : (good.card : ℝ) + bad.card = (s.card : ℝ) * 2 := by exact_mod_cast hc
  rw [show 2 * (s.card : ℝ) - bad.card = good.card by linarith only [hh], mul_comm]

private def D (α β f θ h : ℝ) :=
  (1:ℝ)^2 * Real.sin (5*θ+α)^2 * Real.sin (2*θ+α+β)^2 +
  4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
  2*h*f*(1:ℝ)*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
  h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
  4*h^3*(1:ℝ)*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
  4*h^4*f*Real.cos (2*θ) - 4*h^6

private def Xmid (i : ℕ) := (2*(i:ℝ)+1)*(Real.pi/512)
private def Ymid (j : ℕ) := (2*(j:ℝ)+1-448)*(1/256)

private lemma root_bound {K : Type} [Field K] {p : K[X]} {n : ℕ} (hp : p ≠ 0)
    (hd : p.natDegree ≤ n) {T : Finset ℝ} (e : ℝ → K) (hi : InjOn e ↑T)
    (hr : ∀ t ∈ T, p.eval (e t) = 0) : T.card ≤ n := by
  classical
  apply le_trans _ ((Multiset.toFinset_card_le p.roots).trans ((card_roots' p).trans hd))
  exact Finset.card_le_card_of_injOn e (fun t ht =>
    Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hr t ht))) hi

private lemma vertical_roots {T : Finset ℝ} {α β f θ : ℝ} (ht : ∀ x ∈ T, D α β f θ x = 0)
    (hw : T.Nonempty → ∃ x, 0 < D α β f θ x) : T.card ≤ 6 := by
  rcases T.eq_empty_or_nonempty with rfl | hn
  · simp
  let p : ℝ[X] :=
    C ((1:ℝ)^2 * Real.sin (5*θ+α)^2 * Real.sin (2*θ+α+β)^2 +
      4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3) +
    C 2*X*C f*C 1*C (Real.sin (2*θ))*C (Real.sin (5*θ+α))*C (Real.sin (2*θ+α+β)) +
    X^2*C (f^2)*C (Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
    C 4*X^3*C 1*C (Real.cos (5*θ+α))*C (Real.sin (2*θ+α+β)) +
    C 4*X^4*C f*C (Real.cos (2*θ)) - C 4*X^6
  have hv (x : ℝ) : p.eval x = D α β f θ x := by
    simp only [p, D, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  have hp : p ≠ 0 := by
    obtain ⟨x,hx⟩ := hw hn
    intro he
    rw [← hv, he, eval_zero] at hx
    exact lt_irrefl _ hx
  refine root_bound hp ?_ id (injOn_id _) ?_
  · unfold p
    compute_degree!
  · intro t ht'
    exact (hv t).trans (ht t ht')

private lemma vertical (α β f θ : ℝ) :
    (1/128:ℝ) * ((∑ j ∈ Finset.range 448, step (D α β f θ (Ymid j))) - 3) ≤
      ∫ h in Icc (-7/4:ℝ) (7/4), step (D α β f θ h) := by
  let s := (Finset.range 448).filter fun j => 0 < D α β f θ (Ymid j)
  have js {j} (hj : j ∈ s) : (j:ℝ) + 1 ≤ 448 := by
    exact_mod_cast (show j + 1 ≤ 448 from Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  have bound (j) (hj : j ∈ s) : -7/4 ≤ Ymid j - 1/256 ∧ Ymid j + 1/256 ≤ 7/4 := by
    unfold Ymid
    constructor <;> linarith [js hj, Nat.cast_nonneg (α := ℝ) j]
  have sep (i) (_ : i ∈ s) (j) (_ : j ∈ s) (h : i < j) : Ymid i + 1/256 ≤ Ymid j - 1/256 := by
    have : (i:ℝ) + 1 ≤ j := by exact_mod_cast h
    unfold Ymid
    linarith
  obtain ⟨T,ht,hw,hq⟩ := quadrature (P := D α β f θ) (by unfold D; fun_prop)
    (by norm_num : (0:ℝ) < 1/256) bound sep (fun i hi => (Finset.mem_filter.mp hi).2)
  have h6 : (T.card:ℝ) ≤ 6 := by
    exact_mod_cast vertical_roots (fun x hx => (ht x hx).2) hw
  have he : (∑ j ∈ Finset.range 448, step (D α β f θ (Ymid j))) = (s.card:ℝ) := by
    exact Finset.sum_boole _ _
  rw [he]
  linarith only [hq, h6]

private def rot (x : ℝ) := Complex.exp ((x:ℂ)*Complex.I)

private lemma rot_add (x y : ℝ) : rot (x+y) = rot x * rot y := by
  unfold rot
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]

private lemma rot_mul (x : ℝ) (n : ℕ) : rot (n*x) = rot x ^ n := by
  unfold rot
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul]

private lemma rot_sum (x a : ℝ) (n : ℕ) :
    rot x ^ n * rot (n*x+a) = rot a * rot x ^ (2*n) := by
  rw [← rot_mul, ← rot_mul, ← rot_add, ← rot_add]
  congr 1
  push_cast
  ring

private lemma rot_diff (x a : ℝ) (n : ℕ) : rot x ^ n * rot (-(n*x+a)) = rot (-a) := by
  rw [← rot_mul, ← rot_add]
  congr 1
  ring

/-- Multiplication by the n-th power of the circle coordinate removes all
negative exponents from a trigonometric polynomial of frequency at most n. -/
private def Freq (n : ℕ) (g : ℝ → ℝ) : Prop :=
  ∃ p : ℂ[X], p.natDegree ≤ 2*n ∧ ∀ x : ℝ, p.eval (rot x) = rot x ^ n * (g x : ℂ)

namespace Freq

variable {n m : ℕ} {g h : ℝ → ℝ}

private lemma sin (n : ℕ) (a : ℝ) : Freq n (fun x => Real.sin (n*x+a)) := by
  refine ⟨(C (rot (-a)) - C (rot a)*X^(2*n))*C (Complex.I/2), ?_, ?_⟩
  · compute_degree!
  intro x
  rw [eval_mul, eval_sub, eval_C, eval_C, eval_mul, eval_C, eval_pow, eval_X,
    ← rot_diff x a n, ← rot_sum x a n, Complex.ofReal_sin]
  unfold rot Complex.sin
  rw [Complex.ofReal_neg]
  ring

private lemma cos (n : ℕ) (a : ℝ) : Freq n (fun x => Real.cos (n*x+a)) := by
  refine ⟨(C (rot a)*X^(2*n) + C (rot (-a)))*C (1/2), ?_, ?_⟩
  · compute_degree!
  intro x
  rw [eval_mul, eval_add, eval_C, eval_C, eval_mul, eval_C, eval_pow, eval_X,
    ← rot_diff x a n, ← rot_sum x a n, Complex.ofReal_cos]
  unfold rot Complex.cos
  rw [Complex.ofReal_neg]
  ring

private lemma const (a : ℝ) : Freq 0 (fun _ => a) := by
  exact ⟨C (a:ℂ),by simp,by simp⟩

private lemma mul (hg : Freq n g) (hh : Freq m h) : Freq (n+m) (fun x => g x * h x) := by
  obtain ⟨p,hp,hg⟩ := hg
  obtain ⟨q,hq,hh⟩ := hh
  refine ⟨p*q, natDegree_mul_le.trans (by omega), fun x => ?_⟩
  rw [eval_mul, hg, hh, Complex.ofReal_mul, pow_add]
  ring

private lemma pow (hg : Freq n g) (k : ℕ) : Freq (k*n) (fun x => g x ^ k) := by
  obtain ⟨p,hp,hg⟩ := hg
  refine ⟨p^k, natDegree_pow_le.trans ?_, fun x => ?_⟩
  · exact (Nat.mul_le_mul_left k hp).trans (by rw [mul_left_comm])
  · rw [eval_pow, hg, mul_pow, ← pow_mul, Nat.mul_comm n k, Complex.ofReal_pow]

private lemma extend (hg : Freq n g) (hm : n ≤ m) : Freq m g := by
  obtain ⟨p,hp,hg⟩ := hg
  refine ⟨X^(m-n)*p, natDegree_mul_le.trans ?_, fun x => ?_⟩
  · rw [natDegree_X_pow]
    omega
  · rw [eval_mul, eval_pow, eval_X, hg, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hm]

private lemma add (hg : Freq n g) (hh : Freq m h) : Freq (max n m) (fun x => g x + h x) := by
  obtain ⟨p,hp,hg⟩ := hg.extend (le_max_left n m)
  obtain ⟨q,hq,hh⟩ := hh.extend (le_max_right n m)
  refine ⟨p+q, (natDegree_add_le _ _).trans (max_le hp hq), fun x => ?_⟩
  rw [eval_add, hg, hh, Complex.ofReal_add, mul_add]

private lemma sub (hg : Freq n g) (hh : Freq m h) : Freq (max n m) (fun x => g x - h x) := by
  obtain ⟨p,hp,hg⟩ := hg.extend (le_max_left n m)
  obtain ⟨q,hq,hh⟩ := hh.extend (le_max_right n m)
  refine ⟨p-q, (natDegree_sub_le _ _).trans (max_le hp hq), fun x => ?_⟩
  rw [eval_sub, hg, hh, Complex.ofReal_sub, mul_sub]

end Freq

private lemma horizontal_freq (α β f h : ℝ) : Freq 14 (fun θ => D α β f θ h) := by
  have s5 : Freq 5 (fun θ => Real.sin (5*θ+α)) := by simpa using Freq.sin 5 α
  have c5 : Freq 5 (fun θ => Real.cos (5*θ+α)) := by simpa using Freq.cos 5 α
  have s3 : Freq 3 (fun θ => Real.sin (3*θ+α)) := by simpa using Freq.sin 3 α
  have s2 : Freq 2 (fun θ => Real.sin (2*θ)) := by simpa using Freq.sin 2 0
  have c2 : Freq 2 (fun θ => Real.cos (2*θ)) := by simpa using Freq.cos 2 0
  have s2' : Freq 2 (fun θ => Real.sin (2*θ+α+β)) := by simpa [add_assoc] using Freq.sin 2 (α+β)
  have a := ((Freq.const (1^2)).mul (s5.pow 2)).mul (s2'.pow 2)
  have b := ((Freq.const (4/27*f^3)).mul s5).mul (s3.pow 3)
  have c := (((Freq.const (2*h*f*1)).mul s2).mul s5).mul s2'
  have d := (Freq.const (h^2*f^2)).mul ((s2.pow 2).sub ((Freq.const (4/3)).mul (s3.pow 2)))
  have e := ((Freq.const (4*h^3*1)).mul c5).mul s2'
  have k := (Freq.const (4*h^4*f)).mul c2
  exact (((((a.add b).add c).add d).add e).add k).sub (Freq.const (4*h^6))

private lemma shift (α β f θ h : ℝ) : D α β f (θ - Real.pi) h = D α β f θ (-h) := by
  have e5 : 5*(θ-Real.pi)+α = (5*θ+α)-(5:ℕ)*Real.pi := by push_cast; ring
  have e3 : 3*(θ-Real.pi)+α = (3*θ+α)-(3:ℕ)*Real.pi := by push_cast; ring
  have e2 : 2*(θ-Real.pi) = 2*θ-(2:ℕ)*Real.pi := by push_cast; ring
  have e2' : 2*(θ-Real.pi)+α+β = (2*θ+α+β)-(2:ℕ)*Real.pi := by push_cast; ring
  unfold D
  rw [e5,e3,e2',e2]
  simp only [Real.cos_sub_nat_mul_pi, Real.sin_sub_nat_mul_pi]
  ring

private lemma horizontal_roots {T U : Finset ℝ} {α β f h : ℝ}
    (ht : ∀ x ∈ T, x ∈ Ioo 0 Real.pi ∧ D α β f x h = 0)
    (hu : ∀ x ∈ U, x ∈ Ioo 0 Real.pi ∧ D α β f x (-h) = 0)
    (ht' : T.Nonempty → ∃ x, 0 < D α β f x h)
    (hu' : U.Nonempty → ∃ x, 0 < D α β f x (-h)) : T.card + U.card ≤ 28 := by
  classical
  by_cases hx : (∃ x, 0 < D α β f x h)
  case neg =>
    have hT := Finset.not_nonempty_iff_eq_empty.mp (fun he => hx (ht' he))
    have hU : U = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      intro he
      obtain ⟨x,hh⟩ := hu' he
      exact hx ⟨x - Real.pi, by rw [shift]; exact hh⟩
    simp [hT,hU]
  obtain ⟨p,hd,hp⟩ := horizontal_freq α β f h
  have hn : p ≠ 0 := by
    obtain ⟨x,hx⟩ := hx
    intro he
    have h0 := hp x
    rw [he, eval_zero] at h0
    exact (mul_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _))
      (Complex.ofReal_ne_zero.mpr hx.ne')) h0.symm
  let σ := fun x : ℝ => x - Real.pi
  let Z := T ∪ U.image σ
  have hz : ∀ z ∈ Z, z ∈ Ioo (-Real.pi) Real.pi ∧ D α β f z h = 0 := by
    intro z hz
    rcases Finset.mem_union.mp hz with ht₁|hu₁
    · obtain ⟨⟨ha,hb⟩,hr⟩ := ht _ ht₁
      exact ⟨⟨by linarith, hb⟩,hr⟩
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu₁
      obtain ⟨⟨ha,hb⟩,hr⟩ := hu _ hx
      exact ⟨⟨by unfold σ; linarith, by unfold σ; linarith⟩, (shift _ _ _ _ _).trans hr⟩
  have hi : InjOn rot ↑Z := by
    intro x hx y hy he
    obtain ⟨hxl,hxr⟩ := (hz x hx).1
    obtain ⟨hyl,hyr⟩ := (hz y hy).1
    have h := Complex.exp_inj_of_neg_pi_lt_of_le_pi (x := (x:ℂ)*Complex.I) (y := (y:ℂ)*Complex.I)
      (by simpa) (by simpa using hxr.le) (by simpa) (by simpa using hyr.le) he
    simpa using congrArg Complex.im h
  have hdis : Disjoint T (U.image σ) := by
    rw [Finset.disjoint_left]
    intro z hz he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    have h₁ := (ht _ hz).1.1
    have h₂ := (hu _ hx).1.2
    unfold σ at h₁
    linarith
  have hc : Z.card = T.card + U.card := by
    rw [show Z = T ∪ U.image σ from rfl, Finset.card_union_of_disjoint hdis,
      Finset.card_image_of_injective _ (show Function.Injective σ from fun _ _ he => sub_left_inj.mp he)]
  rw [← hc]
  refine root_bound hn hd rot hi ?_
  intro z hZ
  simp only [hp, (hz z hZ).2, Complex.ofReal_zero, mul_zero]

private def slice (α β f h : ℝ) := ∫ θ in Icc 0 Real.pi, step (D α β f θ h)

private lemma horizontal {α β f h : ℝ} {s : Finset ℕ} (hs : s ⊆ Finset.range 256)
    (hm : ∀ i ∈ s, 0 < D α β f (Xmid i) h) :
    ∃ T : Finset ℝ, (∀ x ∈ T, x ∈ Ioo 0 Real.pi ∧ D α β f x h = 0) ∧
      (T.Nonempty → ∃ x, 0 < D α β f x h) ∧
      Real.pi/512 * (2 * (s.card : ℝ) - T.card) ≤ slice α β f h := by
  refine quadrature (P := fun θ => D α β f θ h) (by unfold D; fun_prop)
    (by positivity) ?_ ?_ hm
  · intro i hi
    have hi' : (i:ℝ) + 1 ≤ 256 := by
      exact_mod_cast (show i + 1 ≤ 256 from Finset.mem_range.mp (hs hi))
    unfold Xmid
    constructor
    · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) Real.pi_pos.le]
    · linarith [mul_le_mul_of_nonneg_right hi' Real.pi_pos.le]
  · intro i hi j hj hij
    have h : (i:ℝ) + 1 ≤ j := by exact_mod_cast hij
    unfold Xmid
    linarith [mul_le_mul_of_nonneg_right h Real.pi_pos.le]

private lemma horizontal_pair {α β f h : ℝ} {s t : Finset ℕ}
    (hs : s ⊆ Finset.range 256) (ht : t ⊆ Finset.range 256)
    (hm : ∀ i ∈ s, 0 < D α β f (Xmid i) h) (hn : ∀ i ∈ t, 0 < D α β f (Xmid i) (-h)) :
    Real.pi/256 * ((s.card:ℝ) + t.card - 14) ≤ slice α β f h + slice α β f (-h) := by
  obtain ⟨T,hT,hT',hq⟩ := horizontal hs hm
  obtain ⟨U,hU,hU',hr⟩ := horizontal ht hn
  have hb : (T.card:ℝ) + U.card ≤ 28 := by exact_mod_cast horizontal_roots hT hU hT' hU'
  linarith only [hq, hr, mul_le_mul_of_nonneg_left hb Real.pi_pos.le]

private lemma horizontal_sum {α β f : ℝ} {s : ℕ → Finset ℕ}
    (hs : ∀ j < 448, s j ⊆ Finset.range 256)
    (hm : ∀ j < 448, ∀ i ∈ s j, 0 < D α β f (Xmid i) (Ymid j))
    (hc : 25992 ≤ ∑ j ∈ Finset.range 448, (s j).card) :
    Real.pi/256 * (25992 - 7*448) ≤ ∑ j ∈ Finset.range 448, slice α β f (Ymid j) := by
  let a (j : ℕ) : ℝ := (s j).card
  let b (j : ℕ) := slice α β f (Ymid j)
  have pair (j : ℕ) (hj : j ∈ Finset.range 448) :
      Real.pi/256 * (a j + a (448-1-j) - 14) ≤ b j + b (448-1-j) := by
    have hj' := Finset.mem_range.mp hj
    have hr : 448-1-j < 448 := by omega
    have hh : Ymid (448-1-j) = - Ymid j := by
      unfold Ymid
      rw [Nat.cast_sub (show j ≤ 448-1 by omega)]
      norm_num
      ring
    unfold a b
    rw [hh]
    exact horizontal_pair (hs j hj') (hs _ hr) (hm j hj') (by rw [← hh]; exact hm _ hr)
  have bound := Finset.sum_le_sum pair
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_range_reflect a, Finset.sum_add_distrib, Finset.sum_range_reflect b,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at bound
  have hca : 25992 ≤ ∑ j ∈ Finset.range 448, a j := by unfold a; exact_mod_cast hc
  change _ ≤ ∑ j ∈ Finset.range 448, b j
  norm_num only [Nat.cast_ofNat] at bound
  linarith only [bound,mul_le_mul_of_nonneg_left hca Real.pi_pos.le]

/-- The vertical estimate is a lower step sum. Its negative part can be
discarded when comparing with the extended nonnegative area integral. -/
private def lower (α β f θ : ℝ) :=
  (1/128:ℝ) * ((∑ j ∈ Finset.range 448, step (D α β f θ (Ymid j))) - 3)

private lemma lower_area (α β f : ℝ) :
    ENNReal.ofReal ((1/128:ℝ) * ((∑ j ∈ Finset.range 448, slice α β f (Ymid j)) - 3 * Real.pi)) ≤
      ∫⁻ θ in Icc 0 Real.pi, ∫⁻ h : ℝ, if 0 < D α β f θ h then (1:ℝ≥0∞) else 0 := by
  have hj (j : ℕ) (_ : j ∈ Finset.range 448) :
      Integrable (fun θ => step (D α β f θ (Ymid j))) (volume.restrict (Icc 0 Real.pi)) :=
    int_step (P := fun θ => D α β f θ (Ymid j)) (by unfold D; fun_prop) _ _
  have hsum := integrable_finsetSum _ hj
  have hconst : Integrable (fun _ => (3:ℝ)) (volume.restrict (Icc 0 Real.pi)) :=
    integrableOn_const measure_Icc_lt_top.ne
  have hi : Integrable (lower α β f) (volume.restrict (Icc 0 Real.pi)) :=
    (hsum.sub hconst).const_mul _
  have he : (∫ θ in Icc 0 Real.pi, lower α β f θ) =
      (1/128:ℝ) * ((∑ j ∈ Finset.range 448, slice α β f (Ymid j)) - 3 * Real.pi) := by
    unfold lower slice
    rw [integral_const_mul, integral_sub hsum hconst, integral_finsetSum _ hj, setIntegral_const,
      Real.volume_real_Icc, sub_zero, max_eq_left Real.pi_pos.le, smul_eq_mul, mul_comm Real.pi]
  rw [← he]
  refine le_trans (ENNReal.ofReal_le_ofReal (integral_mono hi hi.pos_part
    (fun θ => le_max_left _ _))) ?_
  rw [ofReal_integral_eq_lintegral_ofReal hi.pos_part
    (Filter.Eventually.of_forall fun _ => le_max_right _ _)]
  apply lintegral_mono
  intro θ
  have hh : Integrable (fun h => step (D α β f θ h)) (volume.restrict (Icc (-7/4:ℝ) (7/4))) :=
    int_step (P := D α β f θ) (by unfold D; fun_prop) _ _
  have bound : max (lower α β f θ) 0 ≤ ∫ h in Icc (-7/4:ℝ) (7/4), step (D α β f θ h) :=
    max_le (vertical α β f θ) (integral_nonneg (fun h => step_nonneg _))
  refine le_trans (ENNReal.ofReal_le_ofReal bound) ?_
  rw [ofReal_integral_eq_lintegral_ofReal hh
    (Filter.Eventually.of_forall fun _ => step_nonneg _)]
  apply le_trans (lintegral_mono_set (subset_univ _))
  rw [setLIntegral_univ]
  apply lintegral_mono
  intro h
  by_cases hpos : 0 < D α β f θ h <;> simp [step,hpos]

private lemma area {α β f : ℝ} {s : ℕ → Finset ℕ}
    (hs : ∀ j < 448, s j ⊆ Finset.range 256)
    (hm : ∀ j < 448, ∀ i ∈ s j, 0 < D α β f (Xmid i) (Ymid j))
    (hc : 25992 ≤ ∑ j ∈ Finset.range 448, (s j).card) :
    ENNReal.ofReal (36/17) <
      ∫⁻ θ in Icc 0 Real.pi, ∫⁻ h : ℝ, if 0 < D α β f θ h then (1:ℝ≥0∞) else 0 := by
  apply lt_of_lt_of_le _ (lower_area α β f)
  have h1 : (36:ℝ)/17 < (1/128) * ((∑ j ∈ Finset.range 448, slice α β f (Ymid j)) - 3 * Real.pi) := by
    linarith only [horizontal_sum hs hm hc,Real.pi_gt_d6]
  exact (ENNReal.ofReal_lt_ofReal_iff ((by norm_num : (0:ℝ) < 36/17).trans h1)).mpr h1

end
end SliceCount

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  rintro α β f s ⟨hs,hm,hc⟩
  exact SliceCount.area (α := α) (β := β) (f := f) hs hm hc
