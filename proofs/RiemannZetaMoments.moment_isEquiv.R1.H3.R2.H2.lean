import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R2

-- Step RiemannZetaMoments.moment_isEquiv.R1.H3.R2.H2
-- Credit: @para1lel
/-!
# The sine-weighted diagonal

The canonical matrix, sieve and grid lemmas are adapted from our proof of
RiemannZetaMoments.moment_isEquiv.R1.H3.R3.H3, following the parametrization
suggested by @zainhash. Here we impose a further total logarithmic budget,
prove the resulting limiting mass is strictly positive, and squeeze the
high odd sine weight between dilates of that region.
-/

noncomputable section
open Finset Filter Real Topology
open scoped Classical

namespace WeightedDiagonal

variable {k : ℕ}
private abbrev Ix (k : ℕ) := Fin k × Fin k
private abbrev Mat (k : ℕ) := Ix k → ℕ
private def row (a : Mat k) (i : Fin k) := ∏ j, a (i,j)
private def col (a : Mat k) (j : Fin k) := ∏ i, a (i,j)
private def ordered (a : Mat k) : Prop :=
  ∀ (u v : Ix k), u.1 < v.1 → v.2 < u.2 →
    ∀ p : ℕ, p.Prime → p ∣ a u → p ∣ a v → False

private def raiseAt {ι : Type} [DecidableEq ι] (r : ι) (p : ℕ) (x : ι → ℕ) :=
  fun i => x i * if r = i then p else 1

private lemma raise_prod {ι : Type} [Fintype ι] [DecidableEq ι]
    (r : ι) (p : ℕ) (x : ι → ℕ) : (∏ i, raiseAt r p x i) = (∏ i, x i) * p := by
  simp only [raiseAt, prod_mul_distrib, Fintype.prod_ite_eq]

private lemma factor_at {ι : Type} [DecidableEq ι] {x : ι → ℕ} {p : ℕ} {i : ι}
    (h : p ∣ x i) : ∃ y, x = raiseAt i p y := by
  refine ⟨Function.update x i (x i / p), ?_⟩
  funext j
  by_cases hj : i = j
  · subst j; simp [raiseAt, Nat.div_mul_cancel h]
  · simp [raiseAt, hj, Ne.symm hj]

private lemma cancel_raise {ι : Type} [DecidableEq ι] (i : ι) {p : ℕ} (hp : 0 < p) :
    Function.Injective (raiseAt i p) := by
  intro x y h
  funext j
  exact Nat.mul_right_cancel (by split <;> positivity) (congrFun h j :
    x j * (if i = j then p else 1) = y j * (if i = j then p else 1))

private lemma raise_row (i j : Fin k) (p : ℕ) (a : Mat k) :
    row (raiseAt (i,j) p a) = raiseAt i p (row a) := by
  funext t
  by_cases hi : i = t
  · simp only [row, raiseAt, Prod.mk.injEq, hi, true_and, if_true, prod_mul_distrib, Fintype.prod_ite_eq]
  · simp [row, raiseAt, hi]

private lemma raise_col (i j : Fin k) (p : ℕ) (a : Mat k) :
    col (raiseAt (i,j) p a) = raiseAt j p (col a) := by
  funext t
  by_cases hj : j = t
  · simp only [col, raiseAt, Prod.mk.injEq, hj, and_true, if_true, prod_mul_distrib, Fintype.prod_ite_eq]
  · simp [col, raiseAt, hj]

private lemma first_dvd {x : Fin k → ℕ} {p : ℕ} (hp : p.Prime) (h : p ∣ ∏ i, x i) :
    ∃ i, p ∣ x i ∧ ∀ j, p ∣ x j → i ≤ j := by
  obtain ⟨j,hj,hx⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff x).mp h
  obtain ⟨i,hi,hmin⟩ := exists_min_image (univ.filter fun i => p ∣ x i) id
    ⟨j,mem_filter.mpr ⟨hj,hx⟩⟩
  exact ⟨i,(mem_filter.mp hi).2,fun t ht => hmin t (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩

private lemma dvd_row (a : Mat k) (u : Ix k) : a u ∣ row a u.1 :=
  dvd_prod_of_mem (fun j => a (u.1,j)) (mem_univ u.2)

private lemma dvd_col (a : Mat k) (u : Ix k) : a u ∣ col a u.2 :=
  dvd_prod_of_mem (fun i => a (i,u.2)) (mem_univ u.1)

private lemma first_pair {a : Mat k} {i j : Fin k} {p : ℕ} (hp : p.Prime)
    (ha : ordered a) (hi : p ∣ row a i) (hj : p ∣ col a j)
    (ri : ∀ t, p ∣ row a t → i ≤ t) (cj : ∀ t, p ∣ col a t → j ≤ t) : p ∣ a (i,j) := by
  obtain ⟨b,_,hb⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff (fun b => a (i,b))).mp hi
  obtain ⟨c,_,hc⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff (fun c => a (c,j))).mp hj
  rcases (ri c (hc.trans (dvd_row a (c,j)))).eq_or_lt with h | h
  · exact h.symm ▸ hc
  rcases (cj b (hb.trans (dvd_col a (i,b)))).eq_or_lt with g | g
  · exact g.symm ▸ hb
  exact (ha (i,b) (c,j) h g p hp hb hc).elim

private lemma ordered_raise {a : Mat k} {p : ℕ} {i j : Fin k} (hp : p.Prime)
    (ri : ∀ t, p ∣ raiseAt i p (row a) t → i ≤ t)
    (cj : ∀ t, p ∣ raiseAt j p (col a) t → j ≤ t) (ha : ordered a) :
    ordered (raiseAt (i,j) p a) := by
  intro u v h g q hq hu hv
  have hr : i ≤ u.1 ∨ q ≠ p := by
    by_cases e : q = p
    · left; subst q; apply ri; rw [← raise_row i j]; exact hu.trans (dvd_row _ _)
    · exact Or.inr e
  have hc : j ≤ v.2 ∨ q ≠ p := by
    by_cases e : q = p
    · left; subst q; apply cj; rw [← raise_col i j]; exact hv.trans (dvd_col _ _)
    · exact Or.inr e
  have hx (z : Ix k) (hz : q ∣ raiseAt (i,j) p a z) : q ∣ a z ∨ (q = p ∧ (i,j) = z) := by
    rcases hq.dvd_mul.mp hz with d|d
    · exact Or.inl d
    split at d
    · exact Or.inr ⟨(Nat.prime_dvd_prime_iff_eq hq hp).mp d,by assumption⟩
    · exact (hq.not_dvd_one d).elim
  rcases hx u hu with du | ⟨rfl,rfl⟩
  · rcases hx v hv with dv | ⟨rfl,rfl⟩
    · exact ha u v h g q hq du dv
    · exact (not_lt_of_ge (hr.resolve_right (not_not.mpr rfl))) h
  · exact (not_lt_of_ge (hc.resolve_right (not_not.mpr rfl))) g

private lemma canonical (x y : Fin k → ℕ) (h : (∏ i, x i) = ∏ i, y i) (hn : 0 < ∏ i, x i) :
    ∃! a : Mat k, ordered a ∧ row a = x ∧ col a = y := by
  induction n : ∏ i, x i using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    by_cases h1 : (∏ i, x i) = 1
    · have hx (i : Fin k) : x i = 1 := Nat.eq_one_of_dvd_one (h1 ▸ dvd_prod_of_mem x (mem_univ i))
      have hy (j : Fin k) : y j = 1 := Nat.eq_one_of_dvd_one (by
        rw [← h1,h]; exact dvd_prod_of_mem y (mem_univ j))
      refine ⟨fun _ => 1, ⟨?_,by ext; simp [row,hx],by ext; simp [col,hy]⟩,?_⟩
      · exact fun _ _ _ _ _ hp hv _ => hp.not_dvd_one hv
      · rintro a ⟨_,ha,_⟩
        funext u
        exact Nat.eq_one_of_dvd_one (by simpa [ha,hx] using dvd_row a u)
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨i,hi,ri⟩ := first_dvd hp hpn
    obtain ⟨j,hj,cj⟩ := first_dvd (x := y) hp (h ▸ hpn)
    obtain ⟨x,rfl⟩ := factor_at hi
    obtain ⟨y,rfl⟩ := factor_at hj
    rw [raise_prod,raise_prod] at h
    rw [raise_prod] at hn n
    have hxp : 0 < ∏ t, x t := Nat.pos_of_ne_zero (by intro e; simp [e] at hn)
    obtain ⟨a,⟨ha,r,c⟩,hu⟩ := ih (∏ t, x t)
      (by rw [← n]; exact lt_mul_of_one_lt_right hxp hp.one_lt) x y
      (Nat.mul_right_cancel hp.pos h) hxp rfl
    refine ⟨raiseAt (i,j) p a, ⟨ordered_raise hp (r.symm ▸ ri) (c.symm ▸ cj) ha,
      by rw [raise_row,r],by rw [raise_col,c]⟩,?_⟩
    rintro b ⟨hb,rb,cb⟩
    have hb' := first_pair (i := i) (j := j) hp hb (rb.symm ▸ hi) (cb.symm ▸ hj)
      (rb.symm ▸ ri) (cb.symm ▸ cj)
    obtain ⟨b,rfl⟩ := factor_at hb'
    rw [raise_row] at rb
    rw [raise_col] at cb
    suffices b = a by rw [this]
    refine hu b ⟨?_, cancel_raise i hp.pos rb, cancel_raise j hp.pos cb⟩
    intro u v h g q hq du dv
    exact hb u v h g q hq (dvd_mul_of_dvd_left du _) (dvd_mul_of_dvd_left dv _)


private def wt (a : Mat k) : ℝ := ∏ i, (a i : ℝ)⁻¹
private def mass (s : Finset (Mat k)) (t : ℝ) := (∑ a ∈ s, wt a) / t^(k^2)
private def stable (s : ℝ → Finset (Mat k)) : Prop :=
  ∃ c : ℝ, Tendsto (fun t => mass (s t) t) atTop (𝓝 c)

private lemma wt_nonneg (a : Mat k) : 0 ≤ wt a :=
  prod_nonneg fun _ _ => by positivity

private lemma mass_mono {s r : Finset (Mat k)} {t : ℝ} (ht : 0 ≤ t) (h : s ⊆ r) :
    mass s t ≤ mass r t :=
  div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => wt_nonneg _))
    (by positivity)

private lemma mass_diff {s r : Finset (Mat k)} (h : s ⊆ r) (t : ℝ) :
    mass (r \ s) t = mass r t - mass s t := by
  rw [mass, mass, mass, sum_sdiff_eq_sub h, sub_div]

private def hsum (n d : ℕ) := ∑ i ∈ (Icc 1 n).filter (d ∣ ·), (i : ℝ)⁻¹
private lemma hsum_eq (n d : ℕ) (hd : 0 < d) :
    hsum n d = (harmonic (n / d) : ℝ) / d := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  rw [sum_div]
  symm
  refine sum_bij (fun i _ => i*d) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos h1 hd,(Nat.le_div_iff_mul_le hd).mp h2⟩,
      dvd_mul_left _ _⟩
  · exact fun _ _ _ _ e => Nat.mul_right_cancel hd e
  · intro j hj
    obtain ⟨hj,h⟩ := mem_filter.mp hj
    obtain ⟨h1,h2⟩ := mem_Icc.mp hj
    refine ⟨j / d, mem_Icc.mpr ⟨?_,Nat.div_le_div_right h2⟩, Nat.div_mul_cancel h⟩
    exact (Nat.le_div_iff_mul_le hd).mpr (by simpa using Nat.le_of_dvd h1 h)
  · intro i hi
    rw [Nat.cast_mul,mul_inv,div_eq_mul_inv]

private lemma hsum_limit {b : ℝ} (hb : 0 ≤ b) {d : ℕ} (hd : 0 < d) :
    Tendsto (fun t : ℝ => hsum ⌊exp (b*t)⌋₊ d / t) atTop (𝓝 (b/d)) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun t : ℝ => (b-log d/t)/d)
    (h := fun t : ℝ => (b+1/t)/d) ?_ ?_ ?_ ?_
  · simpa using ((tendsto_const_nhds (x := b)).sub
      (tendsto_const_nhds (x := log d) |>.div_atTop tendsto_id)).div_const (d:ℝ)
  · simpa using ((tendsto_const_nhds (x := b)).add
      (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop tendsto_id)).div_const (d:ℝ)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [hsum_eq _ _ hd,div_right_comm,← Nat.floor_div_natCast]
    apply div_le_div_of_nonneg_right _ hd'.le
    rw [le_div_iff₀ ht,sub_mul,div_mul_cancel₀ _ ht.ne']
    refine le_trans ?_ (log_add_one_le_harmonic _)
    rw [Nat.cast_add,Nat.cast_one]
    conv_lhs => rw [← log_exp (b*t),← log_div (exp_pos _).ne' hd'.ne']
    exact log_le_log (by positivity) (Nat.lt_floor_add_one _).le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [hsum_eq _ _ hd,div_right_comm]
    apply div_le_div_of_nonneg_right _ hd'.le
    rw [div_le_iff₀ ht,add_mul,div_mul_cancel₀ _ ht.ne',add_comm]
    refine (harmonic_le_one_add_log _).trans (add_le_add_right ?_ _)
    by_cases h : ⌊exp (b*t)⌋₊ / d = 0
    · simp only [h,Nat.cast_zero,log_zero]; exact mul_nonneg hb ht.le
    have h' : (0:ℝ) < ↑(⌊exp (b*t)⌋₊ / d) := by exact_mod_cast Nat.pos_of_ne_zero h
    exact (log_le_log h' ((Nat.cast_le.mpr (Nat.div_le_self _ _)).trans
      (Nat.floor_le (exp_pos _).le))).trans_eq (log_exp _)

private def box (b : Ix k → ℝ) (t : ℝ) : Finset (Mat k) :=
  Fintype.piFinset fun i => Icc 1 ⌊exp (b i*t)⌋₊

private def mult (d : Mat k) (s : Finset (Mat k)) := s.filter (fun a => ∀ i, d i ∣ a i)

private lemma mass_box_eq (b : Ix k → ℝ) (d : Mat k) (t : ℝ) :
    mass (mult d (box b t)) t = ∏ i, (hsum ⌊exp (b i*t)⌋₊ (d i) / t) := by
  rw [prod_div_distrib,prod_const,card_univ,Fintype.card_prod,Fintype.card_fin,← sq]
  unfold hsum
  rw [prod_univ_sum (fun i => (Icc 1 ⌊exp (b i*t)⌋₊).filter (d i ∣ ·))
    (fun _ n => (n : ℝ)⁻¹)]
  unfold mass wt
  congr 2
  ext a
  simp [mult,box,Fintype.mem_piFinset,forall_and]

private lemma stable_mult {b : Ix k → ℝ} (hb : ∀ i, 0 ≤ b i) {d : Mat k}
    (hd : ∀ i, 0 < d i) : stable fun t => mult d (box b t) := by
  refine ⟨∏ i, b i / (d i:ℝ), ?_⟩
  simp only [mass_box_eq]
  exact tendsto_finsetProd _ (fun i _ => hsum_limit (hb i) (hd i))

private def avoid (s : Finset (Mat k)) (D : Finset (Mat k)) :=
  s.filter (fun a => ∀ d ∈ D, ¬ (∀ i, d i ∣ a i))

private lemma stable_avoid {b : Ix k → ℝ} (hb : ∀ i, 0 ≤ b i) {D : Finset (Mat k)}
    (hD : ∀ d ∈ D, ∀ i, 0 < d i) {r : Mat k} (hr : ∀ i, 0 < r i) :
    stable fun t => avoid (mult r (box b t)) D := by
  induction D using Finset.induction_on generalizing r with
  | empty => simpa [avoid] using stable_mult hb hr
  | @insert d D hd ih =>
    have hD' := fun e he => hD e (mem_insert_of_mem (b := d) he)
    let u : Mat k := fun i => Nat.lcm (r i) (d i)
    have hu : ∀ i, 0 < u i := fun i => Nat.lcm_pos (hr i) (hD d (mem_insert_self ..) i)
    obtain ⟨x,hx⟩ := ih hD' hr
    obtain ⟨y,hy⟩ := ih hD' hu
    refine ⟨x-y, (hx.sub hy).congr' (Eventually.of_forall fun t => ?_)⟩
    have hsub : avoid (mult u (box b t)) D ⊆ avoid (mult r (box b t)) D := by
      intro a ha
      simp only [avoid,mult,mem_filter,u,Nat.lcm_dvd_iff] at ha ⊢
      exact ⟨⟨ha.1.1,fun i => (ha.1.2 i).1⟩,ha.2⟩
    dsimp only
    rw [← mass_diff hsub]
    congr 1
    ext a
    simp only [avoid,mult,mem_filter,forall_mem_insert,u,Nat.lcm_dvd_iff]
    grind

private lemma mass_nonneg (s : Finset (Mat k)) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ mass s t :=
  div_nonneg (sum_nonneg fun i _ => wt_nonneg i) (by positivity)

private lemma hsum_bound (n d : ℕ) (hd : 0 < d) :
    hsum n d ≤ hsum n 1 * (d:ℝ)⁻¹ := by
  rw [hsum_eq n d hd, hsum_eq n 1 one_pos,Nat.div_one,Nat.cast_one,div_one,← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [harmonic_eq_sum_Icc,harmonic_eq_sum_Icc]
  push_cast
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self _ _))
    (fun _ _ _ => by positivity)

private lemma mult_one (s : Finset (Mat k)) : mult (fun _ => 1) s = s := by
  simp [mult]

private lemma mass_bound (b : Ix k → ℝ) {d : Mat k} (hd : ∀ i, 0 < d i)
    {t : ℝ} (ht : 0 ≤ t) : mass (mult d (box b t)) t ≤ mass (box b t) t * wt d := by
  have h := mass_box_eq b (fun _ => 1) t
  rw [mult_one] at h
  rw [mass_box_eq,h,wt,← prod_mul_distrib]
  refine prod_le_prod (fun i _ => div_nonneg (sum_nonneg fun _ _ => by positivity) ht) ?_
  intro i _
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hsum_bound _ _ (hd i)) ht

private abbrev Test (k : ℕ) :=
  {e : Ix k × Ix k // e.1.1 < e.2.1 ∧ e.2.2 < e.1.2} × {p : ℕ // p.Prime}
private def test (x : Test k) : Mat k := fun i =>
  (if x.1.val.1 = i then x.2.val else 1) * (if x.1.val.2 = i then x.2.val else 1)

private lemma test_pos (x : Test k) (i) : 0 < test x i := by
  have := x.2.property.pos
  unfold test; split_ifs <;> positivity

private lemma test_criterion (a : Mat k) :
    ordered a ↔ ∀ x : Test k, ¬ (∀ i, test x i ∣ a i) := by
  constructor
  · intro h x g
    exact h _ _ x.1.property.1 x.1.property.2 _ x.2.property
      (dvd_trans (show x.2.val ∣ test x x.1.val.1 by
        unfold test; rw [if_pos rfl]; exact dvd_mul_right _ _) (g _))
      (dvd_trans (show x.2.val ∣ test x x.1.val.2 by
        unfold test; rw [if_pos rfl]; exact dvd_mul_left _ _) (g _))
  · intro h u v huv hvu p hp hu hv
    apply h (⟨(u,v),huv,hvu⟩,⟨p,hp⟩)
    have hn : u ≠ v := by rintro rfl; exact lt_irrefl _ huv
    intro i
    by_cases h₁ : u = i
    · subst i; simpa [test,Ne.symm hn] using hu
    by_cases h₂ : v = i
    · subst i; simpa [test,hn] using hv
    simp [test,h₁,h₂]

private lemma test_summable (k : ℕ) : Summable (fun x : Test k => wt (test x)) := by
  refine (summable_prod_of_nonneg (fun x => wt_nonneg _)).mpr ⟨?_, Summable.of_finite⟩
  intro e
  have h : Summable (fun p : {p : ℕ // p.Prime} => ((p.val:ℝ)^2)⁻¹) :=
    (summable_nat_pow_inv.mpr (by decide : 1 < 2)).comp_injective Subtype.val_injective
  apply h.congr
  intro p
  unfold wt test
  rw [prod_inv_distrib,← Nat.cast_prod,prod_mul_distrib]
  simp only [Fintype.prod_ite_eq,Nat.cast_mul,sq]

private lemma mass_cover {ι : Type} (S : ι → Finset (Mat k)) (D : Finset ι)
    {t : ℝ} (ht : 0 ≤ t) : mass (D.biUnion S) t ≤ ∑ i ∈ D, mass (S i) t := by
  induction D using Finset.induction_on with
  | empty => simp [mass]
  | @insert x D hx ih =>
    rw [biUnion_insert,sum_insert hx]
    refine le_trans ?_ (add_le_add le_rfl ih)
    have h := sum_union_inter (s₁ := S x) (s₂ := D.biUnion S) (f := wt)
    have hn := sum_nonneg (s := S x ∩ D.biUnion S) (fun a _ => wt_nonneg a)
    unfold mass
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma stable_sandwich {s : ℝ → Finset (Mat k)}
    (hs : ∀ ε : ℝ, 0 < ε → ∃ x : ℝ, ∀ᶠ t in atTop, |mass (s t) t - x| ≤ ε) : stable s := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨x,hx⟩ := hs (ε/3) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hx
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [(abs_le.mp (hN m hm)).1,(abs_le.mp (hN m hm)).2,
    (abs_le.mp (hN n hn)).1,(abs_le.mp (hN n hn)).2]

set_option maxHeartbeats 500000 in
private lemma stable_box {b : Ix k → ℝ} (hb : ∀ i, 0 ≤ b i) :
    stable fun t => (box b t).filter ordered := by
  obtain ⟨c,hc⟩ := stable_mult hb (d := fun _ => 1) (fun _ => one_pos)
  simp only [mult_one] at hc
  apply stable_sandwich
  intro ε hε
  obtain ⟨D,hD⟩ := summable_iff_vanishing.mp ((test_summable k).mul_left (c+1))
    (Set.Iio (ε/2)) (Iio_mem_nhds (by positivity))
  obtain ⟨x,hx⟩ := stable_avoid hb (D := D.image test) (by
    intro d hd
    obtain ⟨q,_,rfl⟩ := mem_image.mp hd
    exact test_pos q) (r := fun _ => 1) (fun _ => one_pos)
  simp only [mult_one] at hx
  refine ⟨x, ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ), hc.eventually (gt_mem_nhds (by linarith : c < c+1)),
    hx.eventually (Metric.ball_mem_nhds x (by positivity : 0 < ε/2))] with t ht hct hxt
  have hct' : mass (box b t) t < c+1 := hct
  let S := avoid (box b t) (D.image test)
  let R := (box b t).filter ordered
  change dist (mass S t) x < ε/2 at hxt
  rw [Real.dist_eq,abs_lt] at hxt
  have hsub : R ⊆ S := by
    intro a ha
    obtain ⟨h1,h2⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨h1,?_⟩
    intro d hd
    obtain ⟨q,_,rfl⟩ := mem_image.mp hd
    exact (test_criterion a).mp h2 q
  have hbad : ∀ a ∈ S \ R, ∃ q : Test k, q ∉ D ∧ a ∈ mult (test q) (box b t) := by
    intro a ha
    obtain ⟨ha,hna⟩ := mem_sdiff.mp ha
    obtain ⟨ha,havoid⟩ := mem_filter.mp ha
    have h : ¬ ordered a := fun ho => hna (mem_filter.mpr ⟨ha,ho⟩)
    rw [test_criterion] at h
    push Not at h
    obtain ⟨q,hq⟩ := h
    exact ⟨q, fun hq' => havoid _ (mem_image_of_mem _ hq') hq,mem_filter.mpr ⟨ha,hq⟩⟩
  choose q hq hq' using hbad
  let U := (S \ R).attach.image (fun a : ↥(S \ R) => q a.val a.property)
  have hU : Disjoint U D := by
    rw [Finset.disjoint_left]
    intro u hu
    obtain ⟨a,_,rfl⟩ := mem_image.mp hu
    exact hq a a.property
  have hcov : S \ R ⊆ U.biUnion (fun q => mult (test q) (box b t)) := by
    intro a ha
    exact mem_biUnion.mpr ⟨q a ha,mem_image.mpr ⟨⟨a,ha⟩,mem_attach _ _,rfl⟩,hq' a ha⟩
  have htail : mass (S \ R) t < ε/2 := by
    refine lt_of_le_of_lt ((mass_mono ht hcov).trans ((mass_cover _ _ ht).trans ?_))
      (show (∑ q ∈ U, (c+1)*wt (test q)) < ε/2 from hD U hU)
    exact sum_le_sum fun q _ => (mass_bound _ (test_pos q) ht).trans
      (mul_le_mul_of_nonneg_right hct'.le (wt_nonneg _))
  rw [mass_diff hsub] at htail
  change |mass R t - x| ≤ ε
  rw [abs_le]
  constructor <;> linarith [mass_mono ht hsub]

private lemma mem_box (b : Ix k → ℝ) (t : ℝ) (a : Mat k) :
    a ∈ box b t ↔ (∀ i, 0 < a i) ∧ ∀ i, log (a i) ≤ b i*t := by
  simp only [box,Fintype.mem_piFinset,mem_Icc,Nat.le_floor_iff (exp_pos _).le,forall_and]
  constructor
  · rintro ⟨hp,h⟩
    exact ⟨hp, fun i => (log_le_iff_le_exp (by exact_mod_cast hp i : (0:ℝ) < a i)).mpr (h i)⟩
  · rintro ⟨hp,h⟩
    exact ⟨hp, fun i => (log_le_iff_le_exp (by exact_mod_cast hp i : (0:ℝ) < a i)).mp (h i)⟩

private lemma stable_union {s r : ℝ → Finset (Mat k)} (hs : stable s) (hr : stable r)
    (hi : stable fun t => s t ∩ r t) : stable fun t => s t ∪ r t := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hy⟩ := hr
  obtain ⟨z,hz⟩ := hi
  refine ⟨x+y-z, ((hx.add hy).sub hz).congr' (Eventually.of_forall fun t => ?_)⟩
  simp only [mass,← add_div,← sub_div]
  rw [← sum_union_inter,add_sub_cancel_right]

private def boxes {ι : Type} (D : Finset ι) (b : ι → Ix k → ℝ) (t : ℝ) :=
  D.biUnion fun i => (box (b i) t).filter ordered

private lemma stable_boxes {ι : Type} (D : Finset ι) {b : ι → Ix k → ℝ}
    (hb : ∀ i j, 0 ≤ b i j) : stable (boxes D b) := by
  induction D using Finset.induction_on generalizing b with
  | empty => exact ⟨0,by simp [boxes,mass]⟩
  | @insert i D hi ih =>
    rw [show boxes (insert i D) b = fun t => (box (b i) t).filter ordered ∪ boxes D b t by
      funext t; simp only [boxes,biUnion_insert]]
    apply stable_union (stable_box (hb i)) (ih hb)
    have h : ∀ᶠ t : ℝ in atTop,
        mass (boxes D (fun j l => min (b i l) (b j l)) t) t =
        mass ((box (b i) t).filter ordered ∩ boxes D b t) t := by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      unfold boxes
      rw [inter_biUnion]
      congr 1
      apply Finset.biUnion_congr rfl
      intro j hj
      ext a
      simp only [mem_filter,mem_inter,mem_box,min_mul_of_nonneg _ _ ht,le_min_iff,forall_and]
      tauto
    obtain ⟨c,hc⟩ := ih (b := fun j l => min (b i l) (b j l))
      (fun j l => le_min (hb i l) (hb j l))
    exact ⟨c,hc.congr' h⟩


private def sizeLog (a : Mat k) := ∑ u, log (a u)

private def region (k : ℕ) (t : ℝ) := (box (k := k) (fun _ => 1) t).filter fun a =>
  ordered a ∧ (∀ i, (∑ j, log (a (i,j))) ≤ t) ∧
    (∀ j, (∑ i, log (a (i,j))) ≤ t) ∧ sizeLog a ≤ (k:ℝ)/2*t

private def mesh (m : ℕ) (a : Mat k) (u : Ix k) := (a u : ℝ) / (m+2*k : ℝ)
private def gridSet (k m : ℕ) := (Fintype.piFinset fun _ : Ix k => Icc 0 m).filter fun a =>
  (∀ i : Fin k, (∑ j : Fin k, mesh m a (i,j)) ≤ 1) ∧
    (∀ j : Fin k, (∑ i : Fin k, mesh m a (i,j)) ≤ 1) ∧ ∑ u, mesh m a u ≤ (k:ℝ)/2
private def grid (k m : ℕ) := boxes (gridSet k m) (mesh m)

private lemma grid_lower {t : ℝ} (ht : 0 ≤ t) (k m : ℕ) (hm : 0 < m) :
    grid k m t ⊆ region k t := by
  intro a ha
  obtain ⟨b,hb,h⟩ := mem_biUnion.mp ha
  obtain ⟨hb,hrow,hcol,hsize⟩ := mem_filter.mp hb
  obtain ⟨h,ho⟩ := mem_filter.mp h
  obtain ⟨hp,hl⟩ := (mem_box _ _ _).mp h
  refine mem_filter.mpr ⟨(mem_box _ _ _).mpr ⟨hp,?_⟩,ho,?_,?_,?_⟩
  · intro u
    apply (hl u).trans
    apply mul_le_mul_of_nonneg_right _ ht
    rw [mesh,div_le_iff₀ (by positivity),one_mul]
    exact (Nat.cast_le.mpr (mem_Icc.mp (Fintype.mem_piFinset.mp hb u)).2).trans
      (le_add_of_nonneg_right (by positivity))
  · intro i
    refine (sum_le_sum (fun j _ => hl (i,j))).trans ?_
    rw [← sum_mul]; exact mul_le_of_le_one_left ht (hrow i)
  · intro j
    refine (sum_le_sum (fun i _ => hl (i,j))).trans ?_
    rw [← sum_mul]; exact mul_le_of_le_one_left ht (hcol j)

  · refine (sum_le_sum (fun u _ => hl u)).trans ?_
    rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hsize ht

private lemma round_sum {ι : Type} [Fintype ι] {k : ℕ} {t : ℝ} (ht : 0 < t)
    {m : ℕ} (hm : 0 < m) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) {r : ℝ}
    (h : ∑ i, f i ≤ r*t) (he : (Fintype.card ι:ℝ) ≤ 2*k*r) :
    (∑ i, (⌈(m:ℝ) * f i / t⌉₊:ℝ) / (m+2*k:ℝ)) ≤ r := by
  rw [← sum_div,div_le_iff₀ (by positivity)]
  refine le_trans (sum_le_sum (fun i _ => (Nat.ceil_lt_add_one
    (show 0 ≤ (m:ℝ) * f i / t from div_nonneg (mul_nonneg (by positivity) (hf i)) ht.le)).le)) ?_
  rw [sum_add_distrib,← sum_div,← mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_one]
  refine le_trans (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (show 0 ≤ (m:ℝ) by positivity)) ht.le) he) ?_
  apply le_of_eq; field_simp

private lemma grid_upper {t : ℝ} (ht : 0 < t) (k m : ℕ) (hm : 0 < m) :
    region k t ⊆ grid k m ((1 + 2*(k:ℝ)/m)*t) := by
  intro a ha
  obtain ⟨ha,ho,hr,hc,hsize⟩ := mem_filter.mp ha
  obtain ⟨hp,hl⟩ := (mem_box _ _ _).mp ha
  have hn : ∀ u, 0 ≤ log (a u) := fun u => log_nonneg (by exact_mod_cast hp u : (1:ℝ) ≤ a u)
  let b := fun u => ⌈(m:ℝ) * log (a u) / t⌉₊
  refine mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨?_,?_,?_,?_⟩, mem_filter.mpr ⟨?_,ho⟩⟩
  · refine Fintype.mem_piFinset.mpr (fun u => mem_Icc.mpr ⟨Nat.zero_le _,?_⟩)
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ ht]
    exact mul_le_mul_of_nonneg_left (by simpa using hl u) (by positivity)
  · exact fun i => round_sum ht hm _ (fun j => hn (i,j)) (by simpa using hr i)
      (by simp; linarith)
  · exact fun j => round_sum ht hm _ (fun i => hn (i,j)) (by simpa using hc j)
      (by simp; linarith)
  · exact round_sum ht hm _ hn hsize (by simp [Ix]; nlinarith)
  · refine (mem_box _ _ _).mpr ⟨hp,fun u => ?_⟩
    have hm' : 0 < (m:ℝ) := by positivity
    have h : (m:ℝ) * log (a u) / t ≤ b u := Nat.le_ceil _
    have hmk : 0 < (m:ℝ) + 2*k := by positivity
    rw [mesh,show (b u:ℝ) / (m+2*k:ℝ) * ((1+2*(k:ℝ)/m)*t) = (b u:ℝ)*t/m by field_simp]
    rw [le_div_iff₀ hm',mul_comm]
    exact (div_le_iff₀ ht).mp h

private lemma stable_region (k : ℕ) : stable (region k) := by
  obtain ⟨c,hc⟩ := stable_mult (k := k) (b := fun _ => 1) (fun _ => zero_le_one)
    (d := fun _ => 1) (fun _ => one_pos)
  simp only [mult_one] at hc
  apply stable_sandwich
  intro ε hε
  have hlim : Tendsto (fun m : ℕ => ((1+2*(k:ℝ)/m)^(k^2)-1)*c) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := 2*(k:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using ((((tendsto_const_nhds (x := (1:ℝ))).add h).pow (k^2)).sub
      (tendsto_const_nhds (x := (1:ℝ)))).mul_const c
  obtain ⟨m,hm,hme⟩ := ((eventually_gt_atTop 0).and
    (hlim.eventually_lt_const (show 0 < ε by assumption))).exists
  let u : ℝ := 1+2*(k:ℝ)/m
  have hu : 1 ≤ u := le_add_of_nonneg_right (by positivity)
  have hup : 0 < u := lt_of_lt_of_le one_pos hu
  obtain ⟨x,hx⟩ := stable_boxes (gridSet k m) (b := mesh m)
    (fun _ _ => by unfold mesh; positivity)
  change Tendsto (fun t => mass (grid k m t) t) atTop (𝓝 x) at hx
  have hxc : x ≤ c := by
    apply le_of_tendsto_of_tendsto hx hc
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    apply mass_mono ht
    exact (grid_lower ht k m hm).trans (filter_subset _ _)
  have hxu : x * u^(k^2) < x + ε := by
    have he : (u^(k^2)-1)*c < ε := hme
    have hh := mul_le_mul_of_nonneg_left hxc (sub_nonneg.mpr (one_le_pow₀ hu (n := k^2)))
    nlinarith
  have hux := (hx.comp (tendsto_id.const_mul_atTop hup)).mul_const (u^(k^2))
  refine ⟨x,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ), hx.eventually_const_lt (by linarith : x-ε < x),
    hux.eventually_lt_const hxu] with t ht hl hh
  have hlow : x-ε < mass (region k t) t := lt_of_lt_of_le hl (mass_mono ht.le (grid_lower ht.le k m hm))
  have hupp : mass (region k t) t < x+ε := by
    apply lt_of_le_of_lt (mass_mono ht.le (grid_upper ht k m hm))
    change mass (grid k m (u*t)) t < x+ε
    change mass (grid k m (u*t)) (u*t) * u^(k^2) < x+ε at hh
    rw [mass,mul_pow,mul_comm (u^(k^2)),← div_div,div_mul_cancel₀ _ (by positivity)] at hh
    exact hh
  rw [abs_le]
  constructor <;> linarith



/- Dividing out one forbidden pattern sends every hit back into the
previously sieved box. Thus each removal costs at most a proportion 1/p²,
even when different crossing patterns use the same prime. -/
private lemma test_small (q : Test k) : wt (test q) ≤ 1/2 := by
  have hp : 2 ≤ (q.2.val:ℝ) := by exact_mod_cast q.2.property.two_le
  unfold wt test
  rw [prod_inv_distrib,← Nat.cast_prod,prod_mul_distrib]
  simp only [Fintype.prod_ite_eq,Nat.cast_mul]
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  nlinarith

private lemma lower_factor (q : Test k) : exp (-(2*wt (test q))) ≤ 1-wt (test q) := by
  have hl := wt_nonneg (test q)
  have hh := test_small q
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp (2*wt (test q)))
    (by linarith : 0 ≤ 1-wt (test q)))
  nlinarith

private lemma avoided_bound (b : Ix k → ℝ) {t : ℝ} (ht : 0 < t) (D : Finset (Mat k))
    {d : Mat k} (hd : ∀ i, 0 < d i) :
    mass (mult d (avoid (box b t) D)) t ≤ wt d * mass (avoid (box b t) D) t := by
  let S := avoid (box b t) D
  let f : Mat k → Mat k := fun a i => a i * d i
  have hi : Function.Injective f := fun _ _ h => funext fun i => Nat.mul_right_cancel (hd i) (congrFun h i)
  have hsub : mult d S ⊆ S.image f := by
    intro a ha
    obtain ⟨ha,hdiv⟩ := mem_filter.mp ha
    obtain ⟨ha,hav⟩ := mem_filter.mp ha
    let c := fun i => a i / d i
    have he : f c = a := funext fun i => Nat.div_mul_cancel (hdiv i)
    have hdc (i) : c i ∣ a i := ⟨d i,(congrFun he i).symm⟩
    refine mem_image.mpr ⟨c,mem_filter.mpr ⟨?_,?_⟩,he⟩
    · apply Fintype.mem_piFinset.mpr
      intro i
      obtain ⟨h1,h2⟩ := mem_Icc.mp (Fintype.mem_piFinset.mp ha i)
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1 (hdiv i)) (hd i),
        (Nat.div_le_self _ _).trans h2⟩
    · exact fun e h h' => hav e h fun i => (h' i).trans (hdc i)
  refine le_trans (mass_mono ht.le hsub) (le_of_eq ?_)
  change mass (S.image f) t = wt d * mass S t
  rw [mass,mass,sum_image hi.injOn,← mul_div_assoc,mul_sum]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  simp only [wt,f,Nat.cast_mul,mul_inv,prod_mul_distrib]
  ring

private lemma avoid_product (b : Ix k → ℝ) {t : ℝ} (ht : 0 < t) (D : Finset (Test k)) :
    exp (-(2 * ∑ q ∈ D, wt (test q))) * mass (box b t) t ≤
      mass (avoid (box b t) (D.image test)) t := by
  induction D using Finset.induction_on with
  | empty => simp [avoid]
  | @insert q D hq ih =>
    let S := avoid (box b t) (D.image test)
    have hs : mult (test q) S ⊆ S := filter_subset _ _
    have he : avoid (box b t) ((insert q D).image test) = S \ mult (test q) S := by
      ext a
      rw [Finset.mem_sdiff]
      simp only [S,image_insert,avoid,mult,mem_filter,forall_mem_insert]
      tauto
    rw [he,mass_diff hs,sum_insert hq,mul_add,neg_add,exp_add,mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ih (exp_nonneg _)) ?_
    have hab : mass (mult (test q) S) t ≤ wt (test q)*mass S t :=
      avoided_bound b ht _ (test_pos q)
    have hfac := mul_le_mul_of_nonneg_right (lower_factor q) (mass_nonneg S ht.le)
    change exp (-(2*wt (test q))) * mass S t ≤ _
    linarith

private lemma box_lower (b : Ix k → ℝ) {t : ℝ} (ht : 0 < t) :
    exp (-(2 * ∑' q : Test k, wt (test q))) * mass (box b t) t ≤
      mass ((box b t).filter ordered) t := by
  let U := (box b t).filter (fun a => ¬ ordered a)
  have h : ∀ a ∈ U, ∃ q : Test k, ∀ i, test q i ∣ a i := by
    intro a ha
    have h' := (mem_filter.mp ha).2
    rw [test_criterion] at h'
    push Not at h'
    exact h'
  choose q hq using h
  let D := U.attach.image (fun a : ↥U => q a.val a.property)
  have he : avoid (box b t) (D.image test) ⊆ (box b t).filter ordered := by
    intro a ha
    obtain ⟨ha,hd⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨ha,?_⟩
    by_contra ho
    have hu : a ∈ U := mem_filter.mpr ⟨ha,ho⟩
    have hu' : q a hu ∈ D := mem_image.mpr ⟨⟨a,hu⟩,mem_attach _ _,rfl⟩
    exact hd _ (mem_image_of_mem _ hu') (hq a hu)
  refine le_trans ?_ ((avoid_product b ht D).trans (mass_mono ht.le he))
  apply mul_le_mul_of_nonneg_right _ (mass_nonneg _ ht.le)
  rw [exp_le_exp,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left ((test_summable k).sum_le_tsum D (fun _ _ => wt_nonneg _))
    (by norm_num)

private lemma small_box {k : ℕ} (hk : 3 ≤ k) {t : ℝ} (ht : 0 < t) :
    (box (k := k) (fun _ => 1/(2*k:ℝ)) t).filter ordered ⊆ region k t := by
  have hk' : 3 ≤ (k:ℝ) := by exact_mod_cast hk
  have hkp : 0 < (k:ℝ) := by linarith
  intro a ha
  obtain ⟨ha,ho⟩ := mem_filter.mp ha
  obtain ⟨hp,h⟩ := (mem_box _ _ _).mp ha
  have h' : (k:ℝ)*(1/(2*k:ℝ)*t) ≤ t := by field_simp; linarith
  refine mem_filter.mpr ⟨(mem_box _ _ _).mpr ⟨hp,?_⟩,ho,?_,?_,?_⟩
  · intro i
    exact (h i).trans (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (by positivity : 0 < (2*k:ℝ))).mpr (by linarith)) ht.le)
  · intro i
    refine (sum_le_sum (fun j _ => h (i,j))).trans ?_
    simpa [nsmul_eq_mul] using h'
  · intro j
    refine (sum_le_sum (fun i _ => h (i,j))).trans ?_
    simpa [nsmul_eq_mul] using h'
  · refine (sum_le_sum (fun i _ => h i)).trans ?_
    simp only [sum_const,card_univ,Ix,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
    apply le_of_eq; field_simp

private lemma positive_region (hk : 3 ≤ k) :
    ∃ c, 0 < c ∧ Tendsto (fun t => mass (region k t) t) atTop (𝓝 c) := by
  obtain ⟨c,hc⟩ := stable_region k
  refine ⟨c,?_,hc⟩
  have hk' : 0 < k := by omega
  let b := fun _ : Ix k => 1/(2*k:ℝ)
  have hb : Tendsto (fun t => mass (box b t) t) atTop (𝓝 (∏ i, b i)) := by
    have hh : Tendsto (fun t => mass (mult (fun _ => 1) (box b t)) t) atTop
        (𝓝 (∏ i, b i / ((1:ℕ):ℝ))) := by
      simp only [mass_box_eq]
      exact tendsto_finsetProd _ fun i _ => hsum_limit (show 0 ≤ b i by unfold b; positivity) one_pos
    simpa only [mult_one,Nat.cast_one,div_one] using hh
  have hp : 0 < ∏ i, b i := prod_pos fun i _ => by unfold b; positivity
  have h := hb.const_mul (exp (-(2 * ∑' q : Test k, wt (test q))))
  refine lt_of_lt_of_le (mul_pos (exp_pos _) hp) (le_of_tendsto_of_tendsto h hc ?_)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact (box_lower b ht).trans (mass_mono ht.le (small_box hk ht))

open intervalIntegral

private def sineExp (T : ℝ) := 2 * ⌈log T * log (log T)⌉₊ + 1
private def B (n : ℕ) (x : ℝ) := ∫ u in x..π/2, sin u ^ n
private def W (n : ℕ) (x : ℝ) := 1 + B n x / B n 0

private lemma sineExp_top : Tendsto sineExp atTop atTop := by
  have h := tendsto_nat_ceil_atTop.comp (tendsto_log_atTop.atTop_mul_atTop₀
    (tendsto_log_atTop.comp tendsto_log_atTop))
  exact tendsto_atTop_mono (fun T => by simp only [Function.comp_apply,sineExp]; omega) h

private lemma sine_int (n : ℕ) (x y : ℝ) :
    IntervalIntegrable (fun u => sin u ^ n) MeasureTheory.volume x y :=
  (continuous_sin.pow n).intervalIntegrable x y

private lemma B_add (n : ℕ) (x : ℝ) :
    (∫ u in (0:ℝ)..x, sin u ^ n) + B n x = B n 0 :=
  integral_add_adjacent_intervals (sine_int n _ _) (sine_int n _ _)

private lemma B_range (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π/2) :
    0 ≤ B n x ∧ B n x ≤ B n 0 := by
  constructor
  · exact integral_nonneg hx' fun u hu => pow_nonneg
      (sin_nonneg_of_nonneg_of_le_pi (hx.trans hu.1) (by linarith [hu.2,pi_pos])) _
  · have h : 0 ≤ ∫ u in (0:ℝ)..x, sin u ^ n := integral_nonneg hx fun u hu =>
      pow_nonneg (sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [hu.2,pi_pos])) _
    linarith [B_add n x]

private lemma B_lower (n : ℕ) {y : ℝ} (hy : 0 < y) (hy' : y < π/2) :
    (π/2-y)*sin y ^ n ≤ B n 0 := by
  refine le_trans ?_ (B_range n hy.le hy'.le).2
  have h' : (∫ _ in y..π/2, sin y ^ n) ≤ B n y := by
    refine integral_mono_on hy'.le (continuous_const.intervalIntegrable _ _)
      (sine_int n _ _) (fun u hu => pow_le_pow_left₀
        (sin_nonneg_of_nonneg_of_le_pi hy.le (by linarith [pi_pos])) ?_ _)
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hu.2 hu.1
  rwa [integral_const,smul_eq_mul] at h'

private lemma B_pos (n : ℕ) : 0 < B n 0 := by
  have h : 0 < sin (π/4) := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
  exact lt_of_lt_of_le (mul_pos (by linarith [pi_pos] : 0 < π/2-π/4) (pow_pos h n))
    (B_lower n (by linarith [pi_pos]) (by linarith [pi_pos]))

private lemma W_small_angle {s η : ℝ} (hs : 0 < s) (hs' : s < π/2) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, 0 ≤ x → x ≤ s → 2-η ≤ W n x := by
  obtain ⟨y,hy,hy'⟩ := exists_between hs'
  have hy0 := lt_trans hs hy
  have hy1 : 0 < sin y := sin_pos_of_pos_of_lt_pi hy0 (by linarith [pi_pos])
  have hs1 : 0 < sin s := sin_pos_of_pos_of_lt_pi hs (by linarith [pi_pos])
  have hr : sin s / sin y < 1 := by
    rw [div_lt_one hy1]
    exact strictMonoOn_sin ⟨by linarith [pi_pos],hs'.le⟩ ⟨by linarith [pi_pos],hy'.le⟩ hy
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).const_mul (s/(π/2-y))
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually_lt_const hη] with n hn x hx hx'
  have hsmall : (∫ u in (0:ℝ)..x, sin u ^ n) ≤ s*sin s ^ n := by
    have h : (∫ u in (0:ℝ)..x, sin u ^ n) ≤ ∫ _ in (0:ℝ)..x, sin s ^ n := by
      refine integral_mono_on hx (sine_int n _ _) (continuous_const.intervalIntegrable _ _) ?_
      intro u hu
      exact pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [hu.2,pi_pos]))
        (sin_le_sin_of_le_of_le_pi_div_two (by linarith [hu.1,pi_pos]) hs'.le (hu.2.trans hx')) _
    rw [integral_const,smul_eq_mul,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right hx' (by positivity))
  have hden := B_lower n hy0 hy'
  have h' : s*sin s ^ n / B n 0 < η := by
    rw [div_pow,div_mul_div_comm] at hn
    exact lt_of_le_of_lt (div_le_div₀ (by positivity) le_rfl
      (mul_pos (sub_pos.mpr hy') (pow_pos hy1 n)) hden) hn
  rw [div_lt_iff₀ (B_pos _)] at h'
  rw [W,← sub_le_iff_le_add',le_div_iff₀ (B_pos _)]
  linarith [B_add n x]

private lemma B_even {n : ℕ} (hn : Odd n) (x : ℝ) : B n (-x) = B n x := by
  have h := integral_comp_sub_left (a := 0) (b := x) (fun u => sin u ^ n) 0
  simp only [zero_sub,neg_zero,sin_neg,hn.neg_pow,integral_neg] at h
  rw [integral_symm (0:ℝ) (-x)] at h
  linarith [B_add n x,B_add n (-x)]

private lemma W_reflect (n : ℕ) (x : ℝ) : W n x = 2 - W n (π-x) := by
  have h := integral_comp_sub_left (a := x) (b := π/2) (fun u => sin u ^ n) π
  simp only [sin_pi_sub,show π-π/2 = π/2 by ring] at h
  rw [integral_symm (π-x) (π/2)] at h
  change B n x = - B n (π-x) at h
  unfold W; rw [h]; ring

private lemma W_far {n : ℕ} (hn : Odd n) (x : ℝ) :
    W n x = 2 - W n |π-x| := by
  rw [W_reflect n x]
  rcases le_total 0 (π-x) with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,W,W,B_even hn]

private lemma W_bounds {n : ℕ} (hn : Odd n) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 3*π/2) :
    0 ≤ W n x ∧ W n x ≤ 2 := by
  have h (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ π/2) : 0 ≤ W n u ∧ W n u ≤ 2 := by
    obtain ⟨h1,h2⟩ := B_range n hu hu'
    have h3 := (div_le_one (B_pos n)).mpr h2
    have h4 := div_nonneg h1 (B_pos n).le
    unfold W; constructor <;> linarith
  rcases le_total x (π/2) with h'|h'
  · exact h x hx h'
  · rw [W_far hn x]
    obtain ⟨hl,hu⟩ := h |π-x| (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)
    constructor <;> linarith

private def raw (k : ℕ) (t : ℝ) := (box (k := k) (fun _ => 1) t).filter fun a =>
  ordered a ∧ (∀ i, (∑ j, log (a (i,j))) ≤ t) ∧ ∀ j, (∑ i, log (a (i,j))) ≤ t

private lemma region_raw (k : ℕ) (t : ℝ) :
    region k t = (raw k t).filter (fun a => sizeLog a ≤ (k:ℝ)/2*t) := by
  ext a
  simp only [region,raw,mem_filter]; tauto

private lemma raw_mono (k : ℕ) : Monotone (raw k) := by
  intro x y h a ha
  obtain ⟨ha,ho,hr,hc⟩ := mem_filter.mp ha
  obtain ⟨hp,hl⟩ := (mem_box _ _ _).mp ha
  refine mem_filter.mpr ⟨(mem_box _ _ _).mpr ⟨hp,fun u => (hl u).trans ?_⟩,ho,
    fun i => (hr i).trans h,fun j => (hc j).trans h⟩
  simpa using h

private lemma raw_size {t : ℝ} {a : Mat k} (ha : a ∈ raw k t) :
    0 ≤ sizeLog a ∧ sizeLog a ≤ k*t := by
  obtain ⟨ha,_,hr,_⟩ := mem_filter.mp ha
  have hp := ((mem_box _ _ _).mp ha).1
  constructor
  · exact sum_nonneg fun u _ => log_nonneg (by exact_mod_cast hp u : (1:ℝ) ≤ a u)
  · rw [sizeLog,Fintype.sum_prod_type]
    simpa [nsmul_eq_mul] using (sum_le_sum (fun i (_ : i ∈ univ) => hr i))

private lemma log_rows {t : ℝ} {a : Mat k} (ha : a ∈ raw k t) :
    log ((∏ i, row a i:ℕ):ℝ) = sizeLog a := by
  have hp := ((mem_box _ _ _).mp (mem_filter.mp ha).1).1
  rw [show (∏ i, row a i) = ∏ u, a u from (Fintype.prod_prod_type a).symm,Nat.cast_prod,
    log_prod (fun u _ => by exact_mod_cast (hp u).ne')]
  rfl

private def angle (k : ℕ) (t v : ℝ) := (v+v) * (π / (2*(k:ℝ)*t))

private def cutoff (T : ℝ) := log (⌈4*T⌉₊:ℝ)
private def profile (k : ℕ) (T : ℝ) (a : Mat k) := wt a * W (sineExp T) (angle k (log T) (sizeLog a))
private def total (k : ℕ) (T : ℝ) :=
  (∑ a ∈ raw k (cutoff T), profile k T a) / log T^(k^2)

private def diagonal (k : ℕ) (T : ℝ) : ℝ :=
  let S := Fintype.piFinset fun _ : Fin k => Finset.Icc 1 ⌈4*T⌉₊
  let V (a : Fin k → ℕ) := ∏ i, a i
  let P (a : Fin k → ℕ) := log (V a)
  let w (z : (Fin k → ℕ) × (Fin k → ℕ)) :=
    W (sineExp T) ((P z.1 + P z.2) * (π/(2*(k:ℝ)*log T)))
  ∑ z ∈ (S ×ˢ S).filter (fun z => V z.1 = V z.2), (V z.1:ℝ)⁻¹ * w z

private lemma line_log (x : Fin k → ℕ) (hx : ∀ i, 0 < x i) (n : ℕ) (hn : 0 < n) :
    (∑ i, log (x i)) ≤ log n ↔ ∏ i, x i ≤ n := by
  have he : (∑ i, log (x i)) = log ((∏ i, x i : ℕ):ℝ) := by
    rw [Nat.cast_prod,log_prod (fun i _ => by exact_mod_cast (hx i).ne')]
  rw [he,log_le_log_iff (by exact_mod_cast prod_pos (s := univ) (fun i _ => hx i))
    (by exact_mod_cast hn),Nat.cast_le]

private lemma raw_mem {a : Mat k} {n : ℕ} (hn : 0 < n) :
    a ∈ raw k (log n) ↔ ordered a ∧ (∀ i, row a i ∈ Icc 1 n) ∧ ∀ j, col a j ∈ Icc 1 n := by
  rw [raw,mem_filter,mem_box]
  constructor
  · rintro ⟨⟨hp,_⟩,ho,hr,hc⟩
    refine ⟨ho,fun i => mem_Icc.mpr ⟨prod_pos (fun j _ => hp (i,j)),?_⟩,
      fun j => mem_Icc.mpr ⟨prod_pos (fun i _ => hp (i,j)),?_⟩⟩
    · exact (line_log _ (fun j => hp (i,j)) n hn).mp (hr i)
    · exact (line_log _ (fun i => hp (i,j)) n hn).mp (hc j)
  · rintro ⟨ho,hr,hc⟩
    have hp (u : Ix k) : 0 < a u := Nat.pos_of_dvd_of_pos (dvd_row a u) (mem_Icc.mp (hr u.1)).1
    refine ⟨⟨hp,?_⟩,ho,fun i => (line_log _ (fun j => hp (i,j)) n hn).mpr (mem_Icc.mp (hr i)).2,
      fun j => (line_log _ (fun i => hp (i,j)) n hn).mpr (mem_Icc.mp (hc j)).2⟩
    intro u
    rw [one_mul]
    have h := mem_Icc.mp (hr u.1)
    exact log_le_log (by exact_mod_cast hp u)
      (Nat.cast_le.mpr ((Nat.le_of_dvd h.1 (dvd_row a u)).trans h.2))


private lemma diagonal_eq (k : ℕ) (T : ℝ) (hn : 0 < ⌈4*T⌉₊) :
    diagonal k T = ∑ a ∈ raw k (cutoff T), profile k T a := by
  symm
  refine sum_bij (fun a _ => (row a,col a)) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨_,hr,hc⟩ := (raw_mem hn).mp ha
    exact mem_filter.mpr ⟨mem_product.mpr ⟨Fintype.mem_piFinset.mpr hr,Fintype.mem_piFinset.mpr hc⟩,
      prod_comm (s := univ) (t := univ) (f := fun i j => a (i,j))⟩
  · intro a ha b hb e
    obtain ⟨oa,hr,_⟩ := (raw_mem hn).mp ha
    have ob := ((raw_mem hn).mp hb).1
    have hpos : 0 < ∏ i, row a i := prod_pos fun i _ => (mem_Icc.mp (hr i)).1
    exact (canonical (row a) (col a) (prod_comm (f := fun i j => a (i,j))) hpos).unique
      ⟨oa,rfl,rfl⟩ ⟨ob,(congrArg Prod.fst e).symm,(congrArg Prod.snd e).symm⟩
  · rintro ⟨x,y⟩ hz
    obtain ⟨hxy,h⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨a,⟨ho,hr,hc⟩,_⟩ := canonical x y h
      (prod_pos fun i _ => (mem_Icc.mp (Fintype.mem_piFinset.mp hx i)).1)
    refine ⟨a,(raw_mem hn).mpr ⟨ho,?_,?_⟩,Prod.ext hr hc⟩
    · rw [hr]; exact Fintype.mem_piFinset.mp hx
    · rw [hc]; exact Fintype.mem_piFinset.mp hy
  · intro a ha
    change wt a * W _ _ = ((∏ i, row a i:ℕ):ℝ)⁻¹ * W (sineExp T)
      ((log ((∏ i, row a i:ℕ):ℝ) + log ((∏ i, col a i:ℕ):ℝ)) * (π/(2*(k:ℝ)*log T)))
    have e : (∏ i, col a i) = ∏ i, row a i := by unfold row col; rw [Finset.prod_comm]
    rw [e,log_rows ha,wt,prod_inv_distrib,← Nat.cast_prod,Fintype.prod_prod_type]
    rfl

private lemma cutoff_bounds {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, 0 < log T ∧ log T ≤ cutoff T ∧ cutoff T ≤ (1+δ)*log T := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_log_atTop.const_mul_atTop hδ).eventually (eventually_ge_atTop (log 5))] with T hT h
  have hp : 0 < T := by linarith
  have hu := Nat.ceil_lt_add_one (show 0 ≤ 4*T by positivity)
  have hl := Nat.le_ceil (4*T)
  refine ⟨log_pos hT, log_le_log hp (by linarith),?_⟩
  have hc : (0:ℝ) < ⌈4*T⌉₊ := by linarith
  refine le_trans (log_le_log hc (show (⌈4*T⌉₊:ℝ) ≤ 5*T by linarith)) ?_
  rw [log_mul (by norm_num) hp.ne']; linarith

private lemma angle_scale (hk : 0 < k) {t : ℝ} (ht : 0 < t) (u : ℝ) :
    angle k t ((k:ℝ)/2*(u*t)) = u*(π/2) := by
  unfold angle; field_simp; ring

private lemma angle_bounds {δ t : ℝ} (hδ : δ ≤ 1/3) (hk : 0 < k) (ht : 0 < t)
    {y : ℝ} (hy : y ≤ (1+δ)*t) {a : Mat k} (ha : a ∈ raw k y) :
    0 ≤ angle k t (sizeLog a) ∧ angle k t (sizeLog a) ≤ (3-δ)*(π/2) := by
  obtain ⟨hl,hu⟩ := raw_size ha
  constructor
  · unfold angle; positivity
  · rw [← angle_scale hk ht (3-δ)]
    have h : (k:ℝ)*y ≤ k/2*((3-δ)*t) := by
      calc
        _ ≤ k*((1+δ)*t) := mul_le_mul_of_nonneg_left hy (by positivity)
        _ = k/2*((2+2*δ)*t) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) ht.le)
          (by positivity)
    exact mul_le_mul_of_nonneg_right (add_le_add (hu.trans h) (hu.trans h)) (by positivity)

private lemma weighted_comparison (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 < δ) (hsmall : δ ≤ 1/3) :
    ∀ᶠ T : ℝ in atTop,
      (2-δ)*mass (region k ((1-δ)*log T)) (log T) ≤ total k T ∧
      total k T ≤ 2*mass (region k ((1+δ)*log T)) (log T) +
        δ*mass (box (k := k) (fun _ => 2) (log T)) (log T) := by
  have hk' : 0 < k := by omega
  have h₁ : 0 < (1-δ)*(π/2) := mul_pos (by linarith) (by positivity)
  have h₂ : (1-δ)*(π/2) < π/2 := mul_lt_of_lt_one_left (by positivity) (by linarith)
  filter_upwards [cutoff_bounds hδ,sineExp_top.eventually (W_small_angle h₁ h₂ hδ)]
    with T hT hw
  obtain ⟨ht,hlo,hhi⟩ := hT
  let t := log T
  let S := raw k (cutoff T)
  let U := region k ((1+δ)*t)
  have hn : Odd (sineExp T) := odd_two_mul_add_one _
  have hW (a : Mat k) (ha : a ∈ S) :
      0 ≤ W (sineExp T) (angle k t (sizeLog a)) ∧ W (sineExp T) (angle k t (sizeLog a)) ≤ 2 := by
    obtain ⟨h1,h2⟩ := angle_bounds hsmall hk' ht hhi ha
    apply W_bounds hn h1
    nlinarith [pi_pos]
  constructor
  · have hsub : region k ((1-δ)*t) ⊆ S := by
      rw [region_raw]
      exact (filter_subset _ _).trans (raw_mono k ((mul_le_of_le_one_left ht.le
        (by linarith : 1-δ ≤ 1)).trans hlo))
    rw [mass,total,← mul_div_assoc,mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun a ha _ =>
      mul_nonneg (wt_nonneg a) (hW a ha).1))
    refine sum_le_sum ?_
    intro a ha
    have hs := hsub ha
    have hsize : sizeLog a ≤ (k:ℝ)/2*((1-δ)*t) := by
      rw [region_raw] at ha; exact (mem_filter.mp ha).2
    have han := (angle_bounds hsmall hk' ht hhi hs).1
    have han' : angle k t (sizeLog a) ≤ (1-δ)*(π/2) := by
      rw [← angle_scale hk' ht (1-δ)]
      exact mul_le_mul_of_nonneg_right (add_le_add hsize hsize) (by positivity)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hw _ han han') (wt_nonneg a)
  · have hsub : S ⊆ box (fun _ => 2) t := by
      intro a ha
      obtain ⟨ha,_,_⟩ := mem_filter.mp ha
      obtain ⟨hp,hl⟩ := (mem_box _ _ _).mp ha
      refine (mem_box _ _ _).mpr ⟨hp,fun i => (hl i).trans ?_⟩
      rw [one_mul]
      exact hhi.trans (mul_le_mul_of_nonneg_right (by linarith) ht.le)
    have hfar (a : Mat k) (ha : a ∈ S) (hu : a ∉ U) :
        W (sineExp T) (angle k t (sizeLog a)) ≤ δ := by
      have hsz : (k:ℝ)/2*((1+δ)*t) ≤ sizeLog a := by
        by_contra! h
        apply hu
        unfold U
        rw [region_raw]
        exact mem_filter.mpr ⟨raw_mono k hhi ha,h.le⟩
      have hal : (1+δ)*(π/2) ≤ angle k t (sizeLog a) := by
        rw [← angle_scale hk' ht (1+δ)]
        exact mul_le_mul_of_nonneg_right (add_le_add hsz hsz) (by positivity)
      have hau := (angle_bounds hsmall hk' ht hhi ha).2
      have h' : |π - angle k t (sizeLog a)| ≤ (1-δ)*(π/2) := by
        apply abs_le.mpr
        change angle k t (sizeLog a) ≤ _ at hau
        constructor <;> linarith
      rw [W_far hn]
      linarith [hw _ (abs_nonneg _) h']
    have hle : (∑ a ∈ S, profile k T a) ≤ 2*(∑ a ∈ U,wt a) + δ*(∑ a ∈ box (k := k) (fun _ => 2) t, wt a) := by
      rw [← sum_filter_add_sum_filter_not S (fun a => a ∈ U),mul_sum,mul_sum]
      apply add_le_add
      · refine le_trans (sum_le_sum (g := fun a => 2*wt a) ?_)
          (sum_le_sum_of_subset_of_nonneg (fun a ha => (mem_filter.mp ha).2)
            (fun a _ _ => mul_nonneg (by norm_num) (wt_nonneg _)))
        intro a ha
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hW a (mem_filter.mp ha).1).2 (wt_nonneg a)
      · refine le_trans (sum_le_sum (g := fun a => δ*wt a) ?_)
          (sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans hsub)
            (fun a _ _ => mul_nonneg hδ.le (wt_nonneg _)))
        intro a ha
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hfar a (mem_filter.mp ha).1 (mem_filter.mp ha).2)
          (wt_nonneg a)
    rw [total,mass,mass,← mul_div_assoc,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right hle (by positivity)

private lemma dilation {c : ℝ} (hc : Tendsto (fun t => mass (region k t) t) atTop (𝓝 c))
    {r : ℝ} (hr : 0 < r) : Tendsto
      (fun T => mass (region k (r*log T)) (log T)) atTop (𝓝 (c*r^(k^2))) := by
  refine ((hc.comp (tendsto_log_atTop.const_mul_atTop hr)).mul_const (r^(k^2))).congr'
    (Eventually.of_forall fun T => ?_)
  simp only [Function.comp_apply,mass,mul_pow]
  rw [mul_comm (r^(k^2)),← div_div,div_mul_cancel₀ _ (by positivity)]

private lemma total_limit (hk : 3 ≤ k) : ∃ a : ℝ, 0 < a ∧
    Tendsto (fun T => diagonal k T / log T^(k^2)) atTop (𝓝 a) := by
  obtain ⟨c,hpos,hc⟩ := positive_region hk
  obtain ⟨v,hv⟩ := stable_mult (d := fun _ : Ix k => 1) (b := fun _ => 2)
    (fun _ => by norm_num) (fun _ => one_pos)
  simp only [mult_one] at hv
  have hδ : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Set.Ioc 0 (1/3 : ℝ) := Ioc_mem_nhdsGT (by norm_num)
  have hl : Tendsto (fun δ : ℝ => (2-δ) * (c*(1-δ)^(k^2))) (𝓝[>] 0) (𝓝 (2*c)) := by
    simpa using ((tendsto_const_nhds (x := (2:ℝ))).sub hδ).mul
      ((((tendsto_const_nhds (x := (1:ℝ))).sub hδ).pow (k^2)).const_mul c)
  have hu : Tendsto (fun δ : ℝ => 2*(c*(1+δ)^(k^2))+δ*v) (𝓝[>] 0) (𝓝 (2*c)) := by
    simpa using (((((tendsto_const_nhds (x := (1:ℝ))).add hδ).pow (k^2)).const_mul c).const_mul
      2).add (hδ.mul_const v)
  refine ⟨2*c,by positivity,?_⟩
  have h : Tendsto (total k) atTop (𝓝 (2*c)) := by
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro a ha
      obtain ⟨δ,hδ',h⟩ := (hsmall.and (hl.eventually_const_lt ha)).exists
      have h' := hδ'.2
      have hc' := (dilation hc (show 0 < 1-δ by linarith)).const_mul (2-δ)
      filter_upwards [hc'.eventually_const_lt h,weighted_comparison hk hδ'.1 hδ'.2] with T hT hT'
      exact hT.trans_le hT'.1
    · intro a ha
      obtain ⟨δ,hδ',h⟩ := (hsmall.and (hu.eventually_lt_const ha)).exists
      have h' := hδ'.1
      have hc' := ((dilation hc (show 0 < 1+δ by positivity)).const_mul 2).add
        ((hv.comp tendsto_log_atTop).const_mul δ)
      filter_upwards [hc'.eventually_lt_const h,weighted_comparison hk hδ'.1 hδ'.2] with T hT hT'
      exact lt_of_le_of_lt hT'.2 hT
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  rw [diagonal_eq k T (Nat.ceil_pos.mpr (by positivity))]
  rfl

end WeightedDiagonal

open WeightedDiagonal

theorem OMA.solution : OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R2.H2 := by
  intro k hk
  exact total_limit hk
