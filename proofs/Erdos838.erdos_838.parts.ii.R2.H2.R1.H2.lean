import OMAReductions.R_Erdos838_erdos_838_parts_ii_R2_H2_R1

/-!
Double a minimizing set by splitting each point into two. Interpolate toward
distinct points on a parabola to obtain a generic perturbation. The parabola
and determinant calculation follow the construction in the parent reduction
Erdos838.erdos_838.parts.ii.R2 by @perturbedmuffin.

Every convexly independent subset of the perturbed set projects to a convexly
independent set of original points. This follows by compactness of normalized
supporting functionals and the fact that no three original points are collinear.
We count lifts and the cost of raising the cardinality cutoff separately.
-/

open Finset Filter EuclideanGeometry
open scoped EuclideanGeometry Topology Classical

namespace ShortConvex

private abbrev Dual := ℝ² →L[ℝ] ℝ
private abbrev UnitsD := ↥(Metric.sphere (0 : Dual) 1)

private lemma level_collinear (f : Dual) (hf : f ≠ 0) (x y z : ℝ²)
    (hy : f y = f x) (hz : f z = f x) : Collinear ℝ {x,y,z} := by
  let L := f.toLinearMap
  have hn : L ≠ 0 := fun h => hf (ContinuousLinearMap.ext fun v => DFunLike.congr_fun h v)
  have hdim := L.finrank_range_add_finrank_ker
  rw [L.range_eq_top_of_surjective (LinearMap.surjective_of_ne_zero hn), finrank_euclideanSpace_fin,
    finrank_top, Module.finrank_self] at hdim
  refine collinear_iff_finrank_le_one.mpr ((Submodule.finrank_mono
    (show vectorSpan ℝ ({x,y,z} : Set ℝ²) ≤ L.ker from ?_)).trans (by omega))
  rw [vectorSpan_eq_span_vsub_set_right ℝ (show x ∈ ({x,y,z} : Set ℝ²) by simp)]
  apply Submodule.span_le.mpr
  rintro _ ⟨p,hp,rfl⟩
  change f (p - x) = 0
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl|rfl|rfl <;> simp [map_sub,hy,hz]

private lemma support {P : Set ℝ²} (hP : NonTrilinear P) {x : ℝ²} (hx : x ∈ P)
    (f : Dual) (hf : f ≠ 0) (hmin : ∀ y ∈ P, f x ≤ f y) :
    x ∉ convexHull ℝ (P \ {x}) := by
  let T := {y : ℝ² | f x < f y ∨ y ∈ P ∧ y ≠ x ∧ f y = f x}
  have hc : Convex ℝ T := by
    intro y hy z hz a b ha hb hab
    rcases ha.eq_or_lt with h|ha
    · have hb1 : b = 1 := by linarith
      simpa [← h,hb1]
    rcases hb.eq_or_lt with h|hb
    · have ha1 : a = 1 := by linarith
      simpa [← h,ha1]
    have id : f (a • y + b • z) = a * f y + b * f z := by simp
    have fac : f x = a * f x + b * f x := by rw [← add_mul,hab,one_mul]
    have hz' : f x ≤ f z := hz.elim le_of_lt (fun h => h.2.2.ge)
    rcases hy with hy|hy
    · left
      rw [id]
      exact fac.trans_lt (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hy ha)
        (mul_le_mul_of_nonneg_left hz' hb.le))
    rcases hz with hz|hz
    · left
      rw [id, hy.2.2]
      exact fac.trans_lt (by gcongr)
    have he : y = z := by
      by_contra hn
      exact @hP x hx y hy.1 z hz.1 hy.2.1.symm hn hz.2.1.symm
        (level_collinear f hf x y z hy.2.2 hz.2.2)
    rw [he, ← add_smul, hab, one_smul]
    exact Or.inr hz
  have hs : P \ {x} ⊆ T := by
    intro y h
    rcases (hmin y h.1).lt_or_eq with hl|he
    · exact Or.inl hl
    exact Or.inr ⟨h.1,h.2,he.symm⟩
  intro h
  have bad : x ∈ T := convexHull_min hs hc h
  simp [T] at bad

private lemma support_closed {ι : Type} (S : Finset ι) (x : ι) (g : ℝ → ι → ℝ²)
    (hg : ∀ i, Continuous fun t => g t i) :
    IsClosed {t | ∃ f : UnitsD, ∀ i ∈ S, f.val (g t x) ≤ f.val (g t i)} := by
  let : CompactSpace UnitsD := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let C := {p : ℝ × UnitsD | ∀ i ∈ S, p.2.val (g p.1 x) ≤ p.2.val (g p.1 i)}
  have hc : IsClosed C := by
    simp only [C, Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro _
    exact isClosed_le ((continuous_snd.subtype_val).clm_apply ((hg x).comp continuous_fst))
      ((continuous_snd.subtype_val).clm_apply ((hg i).comp continuous_fst))
  have he : {t | ∃ f : UnitsD, ∀ i ∈ S, f.val (g t x) ≤ f.val (g t i)} = Prod.fst '' C := by
    ext t
    constructor
    · rintro ⟨f,hf⟩; exact ⟨(t,f),hf,rfl⟩
    · rintro ⟨⟨u,f⟩,hf,rfl⟩; exact ⟨f,hf⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace C hc

private lemma stable {ι : Type} (S : Finset ι) (g : ℝ → ι → ℝ²)
    (hg : ∀ i, Continuous fun t => g t i) (h0 : NonTrilinear (S.image (g 0) : Set ℝ²)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Set.InjOn (g t) S → ConvexIndep (S.image (g t) : Set ℝ²) →
      ConvexIndep (S.image (g 0) : Set ℝ²) := by
  by_cases hi : ConvexIndep (S.image (g 0) : Set ℝ²)
  · exact Eventually.of_forall fun _ _ _ => hi
  unfold ConvexIndep at hi
  push Not at hi
  obtain ⟨y,hy,hdep⟩ := hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  have hn : ¬ ∃ f : UnitsD, ∀ i ∈ S, f.val (g 0 x) ≤ f.val (g 0 i) := by
    rintro ⟨f,hf⟩
    have hne : f.val ≠ 0 := by
      have h := f.property
      simp only [Metric.mem_sphere, dist_zero_right] at h
      intro he
      simp [he] at h
    refine support h0 (mem_image_of_mem _ hx) f.val hne ?_ hdep
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact hf i hi
  filter_upwards [(support_closed S x g hg).isOpen_compl.mem_nhds hn] with t ht hinj hconv
  have hsep := hconv (g t x) (mem_image_of_mem _ hx)
  obtain ⟨f,u,hx',hu⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((((S.image (g t)).finite_toSet.sdiff).isCompact_convexHull ℝ).isClosed) hsep
  have hlt (i : ι) (hi : i ∈ S) (hne : i ≠ x) : f (g t x) < f (g t i) := by
    refine hx'.trans (hu _ (subset_convexHull ℝ _ ?_))
    exact ⟨mem_image_of_mem _ hi, fun he => hne (hinj hi hx he)⟩
  have hf : f ≠ 0 := by
    intro he
    have empty : (S.image (g 0) : Set ℝ²) \ {g 0 x} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun y hy => ?_
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy.1
      have h := hlt i hi (fun hix => hy.2 (congrArg (g 0) hix))
      simp [he] at h
    rw [empty,convexHull_empty] at hdep
    exact hdep
  exfalso
  apply (ht : ¬ ∃ f : UnitsD, ∀ i ∈ S, f.val (g t x) ≤ f.val (g t i))
  refine ⟨⟨‖f‖⁻¹ • f,?_⟩,?_⟩
  · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf)]
  intro i hi
  by_cases he : i = x
  · subst i; exact le_rfl
  exact mul_le_mul_of_nonneg_left (hlt i hi he).le (by positivity : 0 ≤ ‖f‖⁻¹)

private def det (x y z : ℝ²) :=
  (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)

private lemma det_eq_zero {x y z : ℝ²} (h : Collinear ℝ {x,y,z}) : det x y z = 0 := by
  obtain ⟨v,hv⟩ := (collinear_iff_of_mem (show x ∈ ({x,y,z} : Set ℝ²) by simp)).mp h
  obtain ⟨a,ha⟩ := hv y (by simp)
  obtain ⟨b,hb⟩ := hv z (by simp)
  rw [ha,hb]
  change (a * v 0 + x 0 - x 0) * (b * v 1 + x 1 - x 1) -
    (a * v 1 + x 1 - x 1) * (b * v 0 + x 0 - x 0) = 0
  ring

private noncomputable def parab (i : ℕ) : ℝ² := !₂[(i : ℝ), (i : ℝ)^2]

private lemma parab_good {i j k : ℕ} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    det (parab i) (parab j) (parab k) ≠ 0 := by
  change ((j : ℝ) - i) * ((k : ℝ)^2 - (i : ℝ)^2) -
    ((j : ℝ)^2 - (i : ℝ)^2) * ((k : ℝ) - i) ≠ 0
  have h : ((j : ℝ) - i) * ((k : ℝ) - i) * ((k : ℝ) - j) ≠ 0 := by
    repeat' first | apply mul_ne_zero | apply sub_ne_zero.mpr
    all_goals exact_mod_cast (by omega)
  convert h using 1
  ring

private lemma generic {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) (h1 : f 1 ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), f t ≠ 0 := by
  by_contra h
  have he : f = fun _ => 0 := hf.eq_of_frequently_eq analyticOnNhd_const
    (show ∃ᶠ t in 𝓝[≠] (0 : ℝ), f t = 0 from h)
  exact h1 (congrFun he 1)

private lemma injective_numbering {ι : Type} (D : Finset ι) :
    ∃ f : ι → ℕ, Set.InjOn f D := by
  let e := Fintype.equivFin (↥D)
  refine ⟨fun i => if hi : i ∈ D then (e ⟨i,hi⟩).val else 0, ?_⟩
  intro i hi j hj he
  simp only [dif_pos (show i ∈ D from hi), dif_pos (show j ∈ D from hj)] at he
  exact congrArg Subtype.val (e.injective (Fin.ext he))

private lemma perturb {ι : Type} (D : Finset ι) (p : ι → ℝ²)
    (hP : NonTrilinear (D.image p : Set ℝ²)) :
    ∃ f : ι → ℝ², Set.InjOn f D ∧ NonTrilinear (D.image f : Set ℝ²) ∧
      ∀ S ∈ D.powerset, ConvexIndep (S.image f : Set ℝ²) → ConvexIndep (S.image p : Set ℝ²) := by
  obtain ⟨e,he⟩ := injective_numbering D
  let g := fun (t : ℝ) (i : ι) => (1-t) • p i + t • parab (e i)
  have hg (i : ι) : Continuous (fun t => g t i) := by unfold g; fun_prop
  have ha (i : ι) (k : Fin 2) (t : ℝ) : AnalyticAt ℝ (fun x => g x i k) t := by
    change AnalyticAt ℝ (fun x : ℝ => (1-x) * p i k + x * parab (e i) k) t
    exact ((analyticAt_const.sub analyticAt_id).mul analyticAt_const).add
      (analyticAt_id.mul analyticAt_const)
  have h0 : g 0 = p := by ext i k; simp [g]
  have hstable : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ S ∈ D.powerset,
      Set.InjOn (g t) S → ConvexIndep (S.image (g t) : Set ℝ²) → ConvexIndep (S.image p : Set ℝ²) := by
    apply D.powerset.eventually_all.mpr
    intro S hS
    have hsub : (S.image p : Set ℝ²) ⊆ (D.image p : Set ℝ²) :=
      coe_subset.mpr (image_subset_image (mem_powerset.mp hS))
    simpa only [h0] using stable S g hg (by rw [h0]; exact Set.Triplewise.mono hsub hP)
  have hinj : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ i ∈ D, ∀ j ∈ D, i ≠ j → (g t i) 0 - (g t j) 0 ≠ 0 := by
    refine D.eventually_all.mpr fun i hi => D.eventually_all.mpr fun j hj => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have hne : e i ≠ e j := fun h => hij (he hi hj h)
    apply Eventually.mono (generic (f := fun x => (g x i) 0 - (g x j) 0)
      (fun t _ => (ha i 0 t).sub (ha j 0 t)) ?_) (fun _ h _ => h)
    apply sub_ne_zero.mpr
    simp [g,parab,hne]
  have hnc : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ i ∈ D, ∀ j ∈ D, ∀ k ∈ D,
      i ≠ j → j ≠ k → i ≠ k → det (g t i) (g t j) (g t k) ≠ 0 := by
    refine D.eventually_all.mpr fun i hi => D.eventually_all.mpr fun j hj =>
      D.eventually_all.mpr fun k hk => ?_
    by_cases h : i ≠ j ∧ j ≠ k ∧ i ≠ k
    · apply Eventually.mono (generic (f := fun x => det (g x i) (g x j) (g x k)) ?_ ?_)
        (fun _ hd _ _ _ => hd)
      · intro t _
        exact (((ha j 0 t).sub (ha i 0 t)).mul ((ha k 1 t).sub (ha i 1 t))).sub
          (((ha j 1 t).sub (ha i 1 t)).mul ((ha k 0 t).sub (ha i 0 t)))
      · simp only [g,sub_self,zero_smul,one_smul,zero_add]
        exact parab_good (fun e => h.1 (he hi hj e)) (fun e => h.2.1 (he hj hk e))
          (fun e => h.2.2 (he hi hk e))
    exact Eventually.of_forall fun _ a b c => (h ⟨a,b,c⟩).elim
  obtain ⟨t,⟨ht,ht'⟩,hs⟩ := ((hinj.and hnc).and (hstable.filter_mono nhdsWithin_le_nhds)).exists
  have hin : Set.InjOn (g t) D := by
    intro i hi j hj heq
    exact of_not_not fun hn => ht i hi j hj hn (by rw [heq,sub_self])
  refine ⟨g t,hin,?_, fun S hS => hs S hS (hin.mono (coe_subset.mpr (mem_powerset.mp hS)))⟩
  intro x hx y hy z hz hxy hyz hxz hc
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
  exact ht' i hi j hj k hk (fun e => hxy (congrArg _ e)) (fun e => hyz (congrArg _ e))
    (fun e => hxz (congrArg _ e)) (det_eq_zero hc)

private noncomputable def short (P : Finset ℝ²) (k : ℕ) : Finset (Finset ℝ²) :=
  P.powerset.filter fun S => ConvexIndep (S : Set ℝ²) ∧ S.card ≤ k

private lemma short_pos (P : Finset ℝ²) (k : ℕ) : 0 < (short P k).card := by
  refine card_pos.mpr ⟨∅, ?_⟩
  simp [short,ConvexIndep]

private lemma raise_one (P : Finset ℝ²) (k : ℕ) :
    (short P (k+1)).card ≤ (short P k).card * (P.card+1) := by
  let more := fun S : Finset ℝ² => insert S (P.image fun x => insert x S)
  have hs : short P (k+1) ⊆ (short P k).biUnion more := by
    intro S hS
    obtain ⟨hsub,hconv,hcard⟩ := mem_filter.mp hS
    apply mem_biUnion.mpr
    by_cases h : S.card ≤ k
    · exact ⟨S,mem_filter.mpr ⟨hsub,hconv,h⟩,mem_insert_self _ _⟩
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    have he : ConvexIndep (S.erase x : Set ℝ²) := by
      intro y hy hmem
      have hsu : (S.erase x : Set ℝ²) ⊆ S := coe_subset.mpr (erase_subset _ _)
      exact hconv y (hsu hy) (convexHull_mono (Set.sdiff_subset_sdiff_left hsu) hmem)
    refine ⟨S.erase x, mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset x S).trans
      (mem_powerset.mp hsub)), he, ?_⟩, mem_insert_of_mem ?_⟩
    · rw [card_erase_of_mem hx]; omega
    exact mem_image.mpr ⟨x, (mem_powerset.mp hsub) hx, insert_erase hx⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  rw [← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun S _ => (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)

private lemma raise_count (P : Finset ℝ²) (k d : ℕ) :
    (short P (k+d)).card ≤ (short P k).card * (P.card+1)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, pow_succ, ← mul_assoc]
    exact (raise_one _ _).trans (Nat.mul_le_mul_right _ ih)

private lemma double (P : Finset ℝ²) (hg : NonTrilinear (P : Set ℝ²)) (k : ℕ) :
    ∃ Q : Finset ℝ², Q.card = P.card * 2 ∧ NonTrilinear (Q : Set ℝ²) ∧
      (short Q k).card ≤ (short P k).card * 2^(k * 2) := by
  let both := (univ : Finset Bool)
  have hb : both.card = 2 := by decide
  let D := P ×ˢ both
  have hD : D.image Prod.fst = P := by
    ext x
    constructor
    · intro h
      obtain ⟨⟨y,b⟩,hy,rfl⟩ := mem_image.mp h
      exact (mem_product.mp hy).1
    exact fun hx => mem_image.mpr ⟨(x,false),mem_product.mpr ⟨hx,mem_univ _⟩,rfl⟩
  obtain ⟨f,hf,hn,hproj⟩ := perturb D Prod.fst (by rwa [hD])
  let lifts (T : Finset ℝ²) := (T ×ˢ both).powerset.image (fun S => S.image f)
  refine ⟨D.image f, by rw [card_image_of_injOn hf, show D = P ×ˢ both from rfl, card_product,hb], hn, ?_⟩
  have hs : short (D.image f) k ⊆ (short P k).biUnion lifts := by
    intro U hU
    obtain ⟨hu,hc,hk⟩ := mem_filter.mp hU
    obtain ⟨S,hs,rfl⟩ := subset_image_iff.mp (mem_powerset.mp hu)
    rw [card_image_of_injOn (hf.mono (coe_subset.mpr hs))] at hk
    apply mem_biUnion.mpr
    refine ⟨S.image Prod.fst, mem_filter.mpr ⟨mem_powerset.mpr ?_,
      hproj S (mem_powerset.mpr hs) hc, card_image_le.trans hk⟩, ?_⟩
    · exact (image_subset_image hs).trans hD.subset
    apply mem_image.mpr
    refine ⟨S, mem_powerset.mpr ?_, rfl⟩
    exact fun i hi => mem_product.mpr ⟨mem_image_of_mem _ hi, mem_univ _⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  rw [← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun T hT => card_image_le.trans ?_
  rw [card_powerset,card_product,hb]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (mem_filter.mp hT).2.2)

private noncomputable def best (K j : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ P : Finset ℝ², P.card = 2 ^ j ∧ NonTrilinear (P : Set ℝ²) ∧
    (short P (K * j)).card = m}

private lemma attain (K j : ℕ) :
    ∃ P : Finset ℝ², P.card = 2 ^ j ∧ NonTrilinear (P : Set ℝ²) ∧
      (short P (K * j)).card = best K j := by
  let S := (range (2^j)).image parab
  have hS : S.card = 2^j := by
    have hin : Function.Injective parab := by
      intro a b h
      have h0 := congrArg (fun v : ℝ² => v 0) h
      simpa [parab] using h0
    rw [show S = _ from rfl, card_image_of_injective _ hin,card_range]
  have hN : NonTrilinear (S : Set ℝ²) := by
    intro x hx y hy z hz hxy hyz hxz hcol
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    obtain ⟨k,_,rfl⟩ := mem_image.mp hz
    exact parab_good (fun e => hxy (congrArg _ e)) (fun e => hyz (congrArg _ e))
      (fun e => hxz (congrArg _ e)) (det_eq_zero hcol)
  exact Nat.sInf_mem (s := {m : ℕ | ∃ P : Finset ℝ², P.card = 2^j ∧ NonTrilinear (P : Set ℝ²) ∧
    (short P (K*j)).card = m}) ⟨_,S,hS,hN,rfl⟩

private lemma best_pos (K j : ℕ) : 0 < best K j := by
  obtain ⟨P,_,_,hP⟩ := attain K j
  rw [← hP]
  exact short_pos _ _

private lemma best_bound (K j : ℕ) : best K (j+1) ≤ best K j * 2 ^ (3*K*(j+1)) := by
  obtain ⟨P,hP,hgen,hbest⟩ := attain K j
  obtain ⟨Q,hQ,hg,hcount⟩ := double P hgen (K * (j+1))
  have hcard : Q.card = 2^(j+1) := by rw [hQ,hP,pow_succ]
  have hQmin : best K (j+1) ≤ (short Q (K*(j+1))).card := Nat.sInf_le
    ⟨Q,hcard,hg,rfl⟩
  have hP' : P.card + 1 ≤ 2^(j+1) := by
    rw [hP,pow_succ]
    have : 0 < (2:ℕ)^j := by positivity
    omega
  refine (hQmin.trans hcount).trans ?_
  calc
    _ ≤ ((short P (K*j)).card * (P.card+1)^K) * 2^(K*(j+1)*2) := by
      apply Nat.mul_le_mul_right
      rw [Nat.mul_succ]
      exact raise_count _ _ _
    _ ≤ (best K j * (2^(j+1))^K) * 2^(K*(j+1)*2) := by
      rw [hbest]
      gcongr
    _ = _ := by
      rw [mul_assoc, ← pow_mul, ← pow_add]
      congr 2
      ring

private lemma step (K j : ℕ) (hj : 0 < j) :
    Real.log (best K (j+1)) / ((j+1 : ℕ) : ℝ) ≤
      Real.log (best K j) / (j : ℝ) + 3 * (K : ℝ) * Real.log 2 := by
  have hprev : 0 < (best K j : ℝ) := by exact_mod_cast best_pos K j
  have hnext : 0 < (best K (j+1) : ℝ) := by exact_mod_cast best_pos K (j+1)
  have hle := Real.log_le_log hnext
    (show (best K (j+1) : ℝ) ≤ (best K j : ℝ) * (2 : ℝ)^(3*K*(j+1)) by exact_mod_cast best_bound K j)
  rw [Real.log_mul hprev.ne' (by positivity), Real.log_pow] at hle
  refine (div_le_div_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ ((j+1 : ℕ) : ℝ))).trans ?_
  rw [add_div]
  refine add_le_add (div_le_div_of_nonneg_left (Real.log_natCast_nonneg _) (by positivity)
    (by exact_mod_cast Nat.le_succ j)) ?_
  push_cast
  apply le_of_eq
  field_simp

end ShortConvex

theorem OMA.solution : OMA.R_Erdos838_erdos_838_parts_ii_R2_H2_R1.H2 := by
  intro K _
  refine ⟨3 * (K : ℝ) * Real.log 2, mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)), ?_⟩
  exact fun j hj => ShortConvex.step K j hj

