import OMAReductions.R_mo_144081_R1

/-!
# Variational and hexagonal reduction for the planar Steiner ratio up to six terminals

We reduce `OMA.R_mo_144081_R1.H1` (the Gilbert-Pollak Steiner ratio bound for 2 to 6 planar
terminals) unconditionally to four explicit hexagonal-tree inequalities:
- `H1`: the unique 120-degree full Steiner topology on 5 terminals (7 nonnegative edge lengths),
- `H2`: the zigzag caterpillar 120-degree full Steiner topology on 6 terminals (9 edge lengths),
- `H3`: the U-shaped caterpillar 120-degree full Steiner topology on 6 terminals (9 edge lengths),
- `H4`: the Y-star (snowflake) 120-degree full Steiner topology on 6 terminals (9 edge lengths).

All smaller cases (`n = 2`, Fermat-Torricelli `n = 3`, and Pollak's 1978 theorem for `n = 4` via
a 24-simplex cone certificate), together with the full variational reduction (pruning, degree-2
shortcutting, terminal-degree splitting, cubic expansion, global minimization over full binary
Steiner topologies, zero-edge elimination via nearest-neighbor interchange swaps and algebraic
perturbation, 120-degree stationarity, and hexagonal rigidity), are proved unconditionally here.
-/

namespace OMA.R_mo_144081_R1_H1_R1

open Finset
open OMA.S_mo_144081 (mstLength)

private abbrev Pt := EuclideanSpace ℝ (Fin 2)

private noncomputable def mkPt (x y : ℝ) : Pt := WithLp.toLp 2 ![x, y]

private lemma mkPt_zero (x y : ℝ) : mkPt x y 0 = x := by simp [mkPt]
private lemma mkPt_one (x y : ℝ) : mkPt x y 1 = y := by simp [mkPt]

private lemma pt_dist_eq (p q : Pt) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private lemma pt_norm_sq (p : Pt) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma mst_le_graph_dec (Q : Finset Pt) (G : SimpleGraph Q) [dec : DecidableRel G.Adj]
    (hG : G.Connected) :
    mstLength Q ≤ ∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun (x y : Q) => dist (x : Pt) (y : Pt), fun _ _ => dist_comm _ _⟩ e := by
  unfold mstLength
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨_, _, _, rfl⟩
    exact Finset.sum_nonneg fun e _ => by
      induction e using Sym2.inductionOn with
      | _ x y => exact dist_nonneg (x := (x : Pt)) (y := (y : Pt))
  · exact ⟨G, dec, hG, rfl⟩

private lemma mstLength_image_isometry (P : Finset Pt) (f : Pt → Pt)
    (hf : ∀ x y : Pt, dist (f x) (f y) = dist x y) :
    mstLength (P.image f) = mstLength P := by
  classical
  have hinj : Function.Injective f := fun x y h =>
    dist_eq_zero.mp (by rw [← hf x y, h, dist_self])
  let g (x : P) : P.image f := ⟨f x.1, Finset.mem_image_of_mem f x.2⟩
  have hg : Function.Bijective g := by
    refine ⟨fun x y h => Subtype.ext (hinj (congrArg Subtype.val h)), fun y => ?_⟩
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let e : P ≃ P.image f := Equiv.ofBijective g hg
  have hset :
      {L | ∃ G : SimpleGraph (P.image f), ∃ _ : DecidableRel G.Adj, G.Connected ∧
        L = ∑ s ∈ G.edgeFinset, Sym2.lift ⟨fun (x y : P.image f) => dist (x : Pt) (y : Pt),
          fun _ _ => dist_comm _ _⟩ s} =
      {L | ∃ G : SimpleGraph P, ∃ _ : DecidableRel G.Adj, G.Connected ∧
        L = ∑ s ∈ G.edgeFinset, Sym2.lift ⟨fun (x y : P) => dist (x : Pt) (y : Pt),
          fun _ _ => dist_comm _ _⟩ s} := by
    ext L
    constructor
    · rintro ⟨G, inst, hG, rfl⟩
      let G' : SimpleGraph P := G.map e.symm.toEmbedding
      have hG' : G'.Connected := (SimpleGraph.Iso.map e.symm G).connected_iff.mp hG
      refine ⟨G', inferInstance, hG', ?_⟩
      rw [SimpleGraph.edgeFinset_map, Finset.sum_map]
      refine Finset.sum_congr rfl fun s _ => ?_
      induction s using Sym2.inductionOn with
      | _ x y =>
        change dist (x : Pt) (y : Pt) = dist (e.symm x : Pt) (e.symm y : Pt)
        have hx : f (e.symm x : Pt) = (x : Pt) := congrArg Subtype.val (e.apply_symm_apply x)
        have hy : f (e.symm y : Pt) = (y : Pt) := congrArg Subtype.val (e.apply_symm_apply y)
        rw [← hx, ← hy, hf]
    · rintro ⟨G, inst, hG, rfl⟩
      let G' : SimpleGraph (P.image f) := G.map e.toEmbedding
      have hG' : G'.Connected := (SimpleGraph.Iso.map e G).connected_iff.mp hG
      refine ⟨G', inferInstance, hG', ?_⟩
      rw [SimpleGraph.edgeFinset_map, Finset.sum_map]
      refine Finset.sum_congr rfl fun s _ => ?_
      induction s using Sym2.inductionOn with
      | _ x y =>
        change dist (x : Pt) (y : Pt) = dist (f (x : Pt)) (f (y : Pt))
        exact (hf _ _).symm
  unfold mstLength
  rw [hset]

private lemma mstLength_le_of_fin_connected {n : ℕ} (p : Fin n → Pt)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.Connected) :
    mstLength (Finset.image p Finset.univ) ≤
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j => dist (p i) (p j), fun _ _ => dist_comm _ _⟩ e := by
  classical
  let P := Finset.image p Finset.univ
  let H : SimpleGraph P := {
    Adj := fun x y => x ≠ y ∧ ∃ i j : Fin n, G.Adj i j ∧ p i = x.1 ∧ p j = y.1
    symm := ⟨fun _ _ ⟨hne, i, j, hij, hi, hj⟩ => ⟨hne.symm, j, i, hij.symm, hj, hi⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩
  }
  have hHconn : H.Connected := by
    have : Nonempty (Fin n) := hG.nonempty
    have : Nonempty P := ⟨⟨p (Classical.arbitrary _), Finset.mem_image_of_mem p (Finset.mem_univ _)⟩⟩
    refine ⟨fun x y => ?_⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.2
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp y.2
    obtain ⟨w⟩ := hG i j
    have hwalk : ∀ {a b : Fin n} (w : G.Walk a b),
        H.Reachable ⟨p a, Finset.mem_image_of_mem p (Finset.mem_univ a)⟩
          ⟨p b, Finset.mem_image_of_mem p (Finset.mem_univ b)⟩ := by
      intro a b w
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u v z huv _ ih =>
        by_cases hpu : p u = p v
        · have heq : (⟨p u, Finset.mem_image_of_mem p (Finset.mem_univ u)⟩ : P) =
              ⟨p v, Finset.mem_image_of_mem p (Finset.mem_univ v)⟩ := Subtype.ext hpu
          exact heq ▸ ih
        · refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) ih
          exact ⟨fun h => hpu (congrArg Subtype.val h), u, v, huv, rfl, rfl⟩
    have hx : x = ⟨p i, Finset.mem_image_of_mem p (Finset.mem_univ i)⟩ := Subtype.ext hi.symm
    have hy : y = ⟨p j, Finset.mem_image_of_mem p (Finset.mem_univ j)⟩ := Subtype.ext hj.symm
    rw [hx, hy]
    exact hwalk w
  refine (mst_le_graph_dec P H hHconn).trans ?_
  have hex : ∀ e ∈ H.edgeFinset, ∃ e' ∈ G.edgeFinset,
      Sym2.map (fun i : Fin n => (⟨p i, Finset.mem_image_of_mem p (Finset.mem_univ i)⟩ : P)) e' = e := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨_, i, j, hij, hi, hj⟩ := he
      refine ⟨s(i, j), SimpleGraph.mem_edgeFinset.mpr hij, ?_⟩
      simp only [Sym2.map_mk]
      congr 1 <;> exact Subtype.ext ‹_›
  have : Nonempty (Fin n) := hG.nonempty
  let φ : Sym2 P → Sym2 (Fin n) := fun e =>
    if h : e ∈ H.edgeFinset then (hex e h).choose
    else s(Classical.arbitrary _, Classical.arbitrary _)
  have hφ_mem : ∀ e ∈ H.edgeFinset, φ e ∈ G.edgeFinset := by
    intro e he; simp only [φ, dif_pos he]; exact (hex e he).choose_spec.1
  have hφ_map : ∀ e ∈ H.edgeFinset,
      Sym2.map (fun i : Fin n => (⟨p i, Finset.mem_image_of_mem p (Finset.mem_univ i)⟩ : P)) (φ e) = e := by
    intro e he; simp only [φ, dif_pos he]; exact (hex e he).choose_spec.2
  have hφ_inj : Set.InjOn φ (H.edgeFinset : Set (Sym2 P)) := by
    intro e₁ h₁ e₂ h₂ heq
    rw [← hφ_map e₁ h₁, ← hφ_map e₂ h₂, heq]
  have hφ_wt : ∀ e ∈ H.edgeFinset,
      Sym2.lift ⟨fun (x y : P) => dist (x : Pt) (y : Pt), fun _ _ => dist_comm _ _⟩ e =
      Sym2.lift ⟨fun i j => dist (p i) (p j), fun _ _ => dist_comm _ _⟩ (φ e) := by
    intro e he
    have hm := hφ_map e he
    generalize φ e = e' at hm ⊢
    induction e' using Sym2.inductionOn with
    | _ i j =>
      rw [← hm, Sym2.map_mk]
      rfl
  calc
    ∑ e ∈ H.edgeFinset, Sym2.lift ⟨fun (x y : P) => dist (x : Pt) (y : Pt), fun _ _ => dist_comm _ _⟩ e
      = ∑ e ∈ H.edgeFinset, Sym2.lift ⟨fun i j => dist (p i) (p j), fun _ _ => dist_comm _ _⟩ (φ e) :=
        Finset.sum_congr rfl hφ_wt
    _ = ∑ e' ∈ H.edgeFinset.image φ, Sym2.lift ⟨fun i j => dist (p i) (p j), fun _ _ => dist_comm _ _⟩ e' :=
        (Finset.sum_image hφ_inj).symm
    _ ≤ ∑ e' ∈ G.edgeFinset, Sym2.lift ⟨fun i j => dist (p i) (p j), fun _ _ => dist_comm _ _⟩ e' := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro e' he'
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
          exact hφ_mem e he
        · intro e' _ _
          induction e' using Sym2.inductionOn with
          | _ i j => exact dist_nonneg (x := p i) (y := p j)

/- Section 2: Three-point Fermat-Torricelli and Four-point Pollak theorem -/

private noncomputable def rot60 (s : ℝ) (v : Pt) : Pt :=
  mkPt (v 0 / 2 - s * Real.sqrt 3 / 2 * v 1) (s * Real.sqrt 3 / 2 * v 0 + v 1 / 2)

private lemma rot60_dist (s : ℝ) (hs : s ^ 2 = 1) (u v : Pt) :
    dist (rot60 s u) (rot60 s v) = dist u v := by
  rw [pt_dist_eq, pt_dist_eq]
  congr 1
  simp only [rot60, mkPt_zero, mkPt_one]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [hs, h3]
  ring

private lemma rot60_dist_self (s : ℝ) (hs : s ^ 2 = 1) (u : Pt) :
    dist (rot60 s u) u = ‖u‖ := by
  rw [pt_dist_eq, ← Real.sqrt_sq (norm_nonneg u), pt_norm_sq]
  congr 1
  simp only [rot60, mkPt_zero, mkPt_one]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [hs, h3]
  ring

private lemma fermat_three (a b c x : Pt)
    (hac : dist a c ≤ dist a b) (hbc : dist b c ≤ dist a b) :
    Real.sqrt 3 / 2 * (dist a c + dist b c) ≤ dist x a + dist x b + dist x c := by
  let u : Pt := a - c
  let v : Pt := b - c
  let w : Pt := x - c
  have hu : ‖u‖ = dist a c := by simp [u, dist_eq_norm]
  have hv : ‖v‖ = dist b c := by simp [v, dist_eq_norm]
  have huv : ‖u - v‖ = dist a b := by simp [u, v, dist_eq_norm]
  have hwa : dist x a = dist w u := by simp [u, w, dist_eq_norm]
  have hwb : dist x b = dist w v := by simp [v, w, dist_eq_norm]
  have hwc : dist x c = ‖w‖ := by simp [w, dist_eq_norm]
  rw [hwa, hwb, hwc, ← hu, ← hv]
  have h1 : ‖u‖ ≤ ‖u - v‖ := by rwa [hu, huv]
  have h2 : ‖v‖ ≤ ‖u - v‖ := by rwa [hv, huv]
  let s : ℝ := if 0 ≤ u 0 * v 1 - u 1 * v 0 then -1 else 1
  have hs : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hdet_nonneg : 0 ≤ (-s) * (u 0 * v 1 - u 1 * v 0) := by
    dsimp [s]; split_ifs with h <;> linarith
  have htri : dist (rot60 s u) v ≤ dist w u + dist w v + ‖w‖ := by
    calc
      dist (rot60 s u) v ≤ dist (rot60 s u) (rot60 s w) + dist (rot60 s w) v := dist_triangle _ _ _
      _ ≤ dist (rot60 s u) (rot60 s w) + (dist (rot60 s w) w + dist w v) := by
        linarith [dist_triangle (rot60 s w) w v]
      _ = dist u w + (‖w‖ + dist w v) := by
        rw [rot60_dist s hs u w, rot60_dist_self s hs w]
      _ = dist w u + dist w v + ‖w‖ := by rw [dist_comm u w]; ring
  refine le_trans ?_ htri
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hA : 0 ≤ ‖u‖ := norm_nonneg u
  have hB : 0 ≤ ‖v‖ := norm_nonneg v
  have hAB : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg hA hB
  let t : ℝ := u 0 * v 0 + u 1 * v 1
  let d : ℝ := (-s) * (u 0 * v 1 - u 1 * v 0)
  have hnu := pt_norm_sq u
  have hnv := pt_norm_sq v
  have hnuv : ‖u - v‖ ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
    simpa [PiLp.sub_apply] using pt_norm_sq (u - v)
  have hexp : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * t := by
    rw [hnuv, hnu, hnv]; dsimp only [t]; ring
  have hlag : t ^ 2 + d ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [hnu, hnv]; dsimp only [t, d]; ring_nf; rw [hs]; ring
  have hcs1 : -(‖u‖ * ‖v‖) ≤ t := by nlinarith only [sq_nonneg d, hlag, hAB]
  have h2t_u : 2 * t ≤ ‖v‖ ^ 2 := by
    have hsq : ‖u‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by nlinarith only [h1, hA]
    linarith [hexp]
  have h2t_v : 2 * t ≤ ‖u‖ ^ 2 := by
    have hsq : ‖v‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by nlinarith only [h2, hB]
    linarith [hexp]
  have h2t : 2 * t ≤ ‖u‖ * ‖v‖ := by
    by_cases ht : t ≤ 0
    · linarith
    · have hprod : (2 * t) * (2 * t) ≤ ‖v‖ ^ 2 * ‖u‖ ^ 2 :=
        mul_le_mul h2t_u h2t_v (by linarith) (sq_nonneg ‖v‖)
      nlinarith only [hprod, hAB, ht]
  have hkey : ‖u‖ * ‖v‖ + t ≤ Real.sqrt 3 * d := by
    have hsq : (‖u‖ * ‖v‖ + t) ^ 2 ≤ (Real.sqrt 3 * d) ^ 2 := by
      have h3d : (Real.sqrt 3 * d) ^ 2 = 3 * d ^ 2 := by nlinarith only [h3]
      rw [h3d]
      nlinarith only [hlag, mul_nonneg (show 0 ≤ ‖u‖ * ‖v‖ + t by linarith)
        (show 0 ≤ ‖u‖ * ‖v‖ - 2 * t by linarith)]
    nlinarith only [hsq, mul_nonneg (Real.sqrt_nonneg 3) hdet_nonneg]
  have hdist_sq : dist (rot60 s u) v ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - t + Real.sqrt 3 * d := by
    rw [pt_dist_eq, Real.sq_sqrt (by positivity), hnu, hnv]
    simp only [rot60, mkPt_zero, mkPt_one]
    dsimp only [t, d]
    ring_nf
    rw [hs, h3]
    ring
  have hgoal_sq : (Real.sqrt 3 / 2 * (‖u‖ + ‖v‖)) ^ 2 ≤ dist (rot60 s u) v ^ 2 := by
    rw [hdist_sq]
    have h34 : (Real.sqrt 3 / 2 * (‖u‖ + ‖v‖)) ^ 2 = 3 / 4 * (‖u‖ + ‖v‖) ^ 2 := by
      nlinarith only [h3]
    rw [h34]
    nlinarith only [hkey, sq_nonneg (‖u‖ - ‖v‖)]
  nlinarith only [hgoal_sq, dist_nonneg (x := rot60 s u) (y := v),
    mul_nonneg (div_nonneg (Real.sqrt_nonneg 3) (by norm_num : (0 : ℝ) ≤ 2)) (add_nonneg hA hB)]

/- Four-point Pollak theorem via 24-simplex exact rational certificate -/

private noncomputable def hexVec : Fin 6 → Pt
  | 0 => mkPt 1 0
  | 1 => mkPt (1 / 2) (Real.sqrt 3 / 2)
  | 2 => mkPt (-1 / 2) (Real.sqrt 3 / 2)
  | 3 => mkPt (-1) 0
  | 4 => mkPt (-1 / 2) (-Real.sqrt 3 / 2)
  | 5 => mkPt (1 / 2) (-Real.sqrt 3 / 2)

private noncomputable def pts4 (v : Fin 5 → ℝ) : Fin 4 → Pt
  | 0 => v 0 • hexVec 2
  | 1 => v 1 • hexVec 4
  | 2 => v 2 • hexVec 0 + v 3 • hexVec 1
  | 3 => v 2 • hexVec 0 + v 4 • hexVec 5

private lemma pts4_linear (r : Fin 5 → Fin 5 → ℝ) (lam : Fin 5 → ℝ) (i : Fin 4) :
    pts4 (fun j => ∑ k : Fin 5, lam k * r k j) i = ∑ k : Fin 5, lam k • pts4 (r k) i := by
  fin_cases i <;> simp [pts4, Finset.sum_smul, smul_add, mul_smul, Finset.sum_add_distrib]

private lemma dist_pts4_subadd (r : Fin 5 → Fin 5 → ℝ) (lam : Fin 5 → ℝ)
    (hlam : ∀ k, 0 ≤ lam k) (i j : Fin 4) :
    dist (pts4 (fun m => ∑ k : Fin 5, lam k * r k m) i)
      (pts4 (fun m => ∑ k : Fin 5, lam k * r k m) j) ≤
    ∑ k : Fin 5, lam k * dist (pts4 (r k) i) (pts4 (r k) j) := by
  rw [pts4_linear, pts4_linear, dist_eq_norm, ← Finset.sum_sub_distrib]
  calc
    ‖∑ k : Fin 5, (lam k • pts4 (r k) i - lam k • pts4 (r k) j)‖
      ≤ ∑ k : Fin 5, ‖lam k • pts4 (r k) i - lam k • pts4 (r k) j‖ := norm_sum_le _ _
    _ = ∑ k : Fin 5, lam k * dist (pts4 (r k) i) (pts4 (r k) j) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hlam k), dist_eq_norm]

private def edge4Pair : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | 5 => (2, 3)

private def tree4Edges : Fin 8 → Fin 3 → Fin 6
  | 0 => ![0, 1, 5]
  | 1 => ![0, 4, 5]
  | 2 => ![0, 3, 5]
  | 3 => ![1, 4, 5]
  | 4 => ![1, 4, 3]
  | 5 => ![0, 3, 4]
  | 6 => ![1, 3, 5]
  | 7 => ![2, 4, 5]

private def tree4Adj (t : Fin 8) (i j : Fin 4) : Prop :=
  ∃ k : Fin 3, edge4Pair (tree4Edges t k) = (i, j) ∨ edge4Pair (tree4Edges t k) = (j, i)

private instance (t : Fin 8) : DecidableRel (tree4Adj t) := fun _ _ =>
  inferInstanceAs (Decidable (∃ _ : Fin 3, _))

private def tree4Graph (t : Fin 8) : SimpleGraph (Fin 4) where
  Adj := tree4Adj t
  symm := ⟨fun _ _ ⟨k, h⟩ => ⟨k, h.symm⟩⟩
  loopless := ⟨by
    intro i ⟨k, h⟩
    fin_cases t <;> fin_cases k <;> fin_cases i <;>
      simp [tree4Edges, edge4Pair] at h⟩

private instance (t : Fin 8) : DecidableRel (tree4Graph t).Adj :=
  inferInstanceAs (DecidableRel (tree4Adj t))

private lemma tree4Graph_connected (t : Fin 8) : (tree4Graph t).Connected := by
  refine ⟨fun i j => ?_⟩
  have hreach : ∀ t : Fin 8, ∀ a b : Fin 4,
      ∃ c d : Fin 4,
        (a = c ∨ tree4Adj t a c) ∧
        (c = d ∨ tree4Adj t c d) ∧
        (d = b ∨ tree4Adj t d b) := by
    decide
  obtain ⟨c, d, h1, h2, h3⟩ := hreach t i j
  have s1 : (tree4Graph t).Reachable i c :=
    h1.elim (fun h => h ▸ SimpleGraph.Reachable.refl _) (fun h => SimpleGraph.Adj.reachable h)
  have s2 : (tree4Graph t).Reachable c d :=
    h2.elim (fun h => h ▸ SimpleGraph.Reachable.refl _) (fun h => SimpleGraph.Adj.reachable h)
  have s3 : (tree4Graph t).Reachable d j :=
    h3.elim (fun h => h ▸ SimpleGraph.Reachable.refl _) (fun h => SimpleGraph.Adj.reachable h)
  exact (s1.trans s2).trans s3

private noncomputable def tree4Len (t : Fin 8) (v : Fin 5 → ℝ) : ℝ :=
  ∑ k : Fin 3, dist (pts4 v (edge4Pair (tree4Edges t k)).1) (pts4 v (edge4Pair (tree4Edges t k)).2)

private lemma mstLength_le_tree4Len (t : Fin 8) (v : Fin 5 → ℝ) :
    mstLength (Finset.image (pts4 v) Finset.univ) ≤ tree4Len t v := by
  refine (mstLength_le_of_fin_connected (pts4 v) (tree4Graph t) (tree4Graph_connected t)).trans ?_
  let f : Fin 3 → Sym2 (Fin 4) := fun k =>
    s((edge4Pair (tree4Edges t k)).1, (edge4Pair (tree4Edges t k)).2)
  have hsub : (tree4Graph t).edgeFinset ⊆ Finset.image f Finset.univ := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.inductionOn with
    | _ i j =>
      obtain ⟨k, h | h⟩ := he
      · refine Finset.mem_image.mpr ⟨k, Finset.mem_univ k, ?_⟩
        simp [f, h]
      · refine Finset.mem_image.mpr ⟨k, Finset.mem_univ k, ?_⟩
        simp [f, h, Sym2.eq_swap]
  let w : Sym2 (Fin 4) → ℝ := Sym2.lift ⟨fun i j => dist (pts4 v i) (pts4 v j), fun _ _ => dist_comm _ _⟩
  have hw : ∀ e : Sym2 (Fin 4), 0 ≤ w e := fun e => by
    induction e using Sym2.inductionOn with
    | _ i j => exact dist_nonneg (x := pts4 v i) (y := pts4 v j)
  calc
    ∑ e ∈ (tree4Graph t).edgeFinset, w e
      ≤ ∑ e ∈ Finset.image f Finset.univ, w e :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hw e
    _ ≤ ∑ k : Fin 3, w (f k) :=
        Finset.sum_image_le_of_nonneg fun e _ => hw e
    _ = tree4Len t v := rfl

private def edgeDistSqNat (e : Fin 6) (r : Fin 5 → ℕ) : ℕ :=
  let a := r 0; let b := r 1; let c := r 2; let d := r 3; let f := r 4
  match e with
  | 0 => a * a + a * b + b * b
  | 1 => c * c + c * (a + d) + a * a + d * d - a * d
  | 2 => c * c + c * (a + f) + (a + f) * (a + f)
  | 3 => c * c + c * (b + d) + (b + d) * (b + d)
  | 4 => c * c + c * (b + f) + b * b + f * f - b * f
  | 5 => d * d + d * f + f * f

private lemma dist_pts4_nat_sq (e : Fin 6) (r : Fin 5 → ℕ) :
    dist (pts4 (fun i => (r i : ℝ)) (edge4Pair e).1)
      (pts4 (fun i => (r i : ℝ)) (edge4Pair e).2) ^ 2 = (edgeDistSqNat e r : ℝ) := by
  rw [pt_dist_eq, Real.sq_sqrt (by positivity)]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases e
  · simp [edge4Pair, pts4, hexVec, mkPt_zero, mkPt_one, edgeDistSqNat]
    ring_nf; rw [h3]; ring
  · have hle : r 0 * r 3 ≤ r 2 * r 2 + r 2 * (r 0 + r 3) + r 0 * r 0 + r 3 * r 3 := by
      have : r 0 * r 3 ≤ r 0 * r 0 + r 3 * r 3 := by
        rcases le_total (r 0) (r 3) with h | h <;> nlinarith
      omega
    simp only [edge4Pair, pts4, hexVec, mkPt_zero, mkPt_one, edgeDistSqNat,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [Nat.cast_sub hle]
    push_cast
    ring_nf; rw [h3]; ring
  · simp [edge4Pair, pts4, hexVec, mkPt_zero, mkPt_one, edgeDistSqNat]
    ring_nf; rw [h3]; ring
  · simp [edge4Pair, pts4, hexVec, mkPt_zero, mkPt_one, edgeDistSqNat]
    ring_nf; rw [h3]; ring
  · have hle : r 1 * r 4 ≤ r 2 * r 2 + r 2 * (r 1 + r 4) + r 1 * r 1 + r 4 * r 4 := by
      have : r 1 * r 4 ≤ r 1 * r 1 + r 4 * r 4 := by
        rcases le_total (r 1) (r 4) with h | h <;> nlinarith
      omega
    simp only [edge4Pair, pts4, hexVec, mkPt_zero, mkPt_one, edgeDistSqNat,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [Nat.cast_sub hle]
    push_cast
    ring_nf; rw [h3]; ring
  · simp [edge4Pair, pts4, hexVec, mkPt_zero, mkPt_one, edgeDistSqNat]
    ring_nf; rw [h3]; ring

private def ub10000 : ℕ → ℕ
  | 0 => 0
  | 1 => 17321
  | 3 => 30000
  | 4 => 34642
  | 7 => 45826
  | 9 => 51962
  | 12 => 60000
  | 13 => 62450
  | 21 => 79373
  | m => 30000 * (m + 1)

private lemma ub10000_spec (m : ℕ) : 3 * m * 100000000 ≤ ub10000 m ^ 2 := by
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m <;>
    simp only [ub10000] <;> first | decide | nlinarith

private lemma sqrt3_mul_dist_le (e : Fin 6) (r : Fin 5 → ℕ) :
    10000 * (Real.sqrt 3 * dist (pts4 (fun i => (r i : ℝ)) (edge4Pair e).1)
      (pts4 (fun i => (r i : ℝ)) (edge4Pair e).2)) ≤ (ub10000 (edgeDistSqNat e r) : ℝ) := by
  set D : ℝ := dist (pts4 (fun i => (r i : ℝ)) (edge4Pair e).1)
    (pts4 (fun i => (r i : ℝ)) (edge4Pair e).2)
  have hsq : D ^ 2 = (edgeDistSqNat e r : ℝ) := dist_pts4_nat_sq e r
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hspec : (3 * (edgeDistSqNat e r : ℝ)) * 100000000 ≤ (ub10000 (edgeDistSqNat e r) : ℝ) ^ 2 := by
    exact_mod_cast ub10000_spec (edgeDistSqNat e r)
  have hD : 0 ≤ D := dist_nonneg
  have hnonneg : 0 ≤ 10000 * (Real.sqrt 3 * D) := by positivity
  have hlhs_sq : (10000 * (Real.sqrt 3 * D)) ^ 2 = 3 * (edgeDistSqNat e r : ℝ) * 100000000 := by
    calc
      (10000 * (Real.sqrt 3 * D)) ^ 2 = 100000000 * (Real.sqrt 3 ^ 2 * D ^ 2) := by ring
      _ = 100000000 * (3 * (edgeDistSqNat e r : ℝ)) := by rw [h3, hsq]
      _ = 3 * (edgeDistSqNat e r : ℝ) * 100000000 := by ring
  nlinarith [Nat.cast_nonneg (α := ℝ) (ub10000 (edgeDistSqNat e r))]

private inductive ConeCert
  | leaf (D : ℕ) (weights : List (Fin 8 × ℕ))
  | split (i j : Fin 5) (left right : ConeCert)

private def tree4Ub (t : Fin 8) (r : Fin 5 → ℕ) : ℕ :=
  ub10000 (edgeDistSqNat (tree4Edges t 0) r) +
  ub10000 (edgeDistSqNat (tree4Edges t 1) r) +
  ub10000 (edgeDistSqNat (tree4Edges t 2) r)

private def raySum (r : Fin 5 → ℕ) : ℕ :=
  r 0 + r 1 + r 2 + r 3 + r 4

private def checkLeafRay (D : ℕ) (weights : List (Fin 8 × ℕ)) (r : Fin 5 → ℕ) : Bool :=
  decide ((weights.map (fun p => p.2 * tree4Ub p.1 r)).sum ≤ 20000 * D * raySum r)

private def updateRay (rays : Fin 5 → Fin 5 → ℕ) (i j : Fin 5) : Fin 5 → Fin 5 → ℕ :=
  fun k m => if k = i then rays i m + rays j m else rays k m

private def checkCert (rays : Fin 5 → Fin 5 → ℕ) : ConeCert → Bool
  | .leaf D weights =>
    decide (0 < D ∧ (weights.map Prod.snd).sum = D) &&
    checkLeafRay D weights (rays 0) &&
    checkLeafRay D weights (rays 1) &&
    checkLeafRay D weights (rays 2) &&
    checkLeafRay D weights (rays 3) &&
    checkLeafRay D weights (rays 4)
  | .split i j left right =>
    decide (i ≠ j) &&
    checkCert (updateRay rays i j) left &&
    checkCert (updateRay rays j i) right

private lemma list_sum_natCast (l : List (Fin 8 × ℕ)) :
    (l.map (fun p => (p.2 : ℝ))).sum = ((l.map Prod.snd).sum : ℝ) := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

private lemma cone_leaf_sound (rays : Fin 5 → Fin 5 → ℕ) (lam : Fin 5 → ℝ) (hlam : ∀ k, 0 ≤ lam k)
    (D : ℕ) (weights : List (Fin 8 × ℕ))
    (hD : 0 < D) (hsum : (weights.map Prod.snd).sum = D)
    (hray : ∀ k : Fin 5, (weights.map (fun p => p.2 * tree4Ub p.1 (rays k))).sum ≤
      20000 * D * raySum (rays k)) :
    Real.sqrt 3 / 2 *
      mstLength (Finset.image (pts4 (fun m => ∑ k : Fin 5, lam k * (rays k m : ℝ))) Finset.univ) ≤
      ∑ m : Fin 5, ∑ k : Fin 5, lam k * (rays k m : ℝ) := by
  let v : Fin 5 → ℝ := fun m => ∑ k : Fin 5, lam k * (rays k m : ℝ)
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hDsum : (weights.map (fun p => (p.2 : ℝ))).sum = (D : ℝ) := by
    rw [list_sum_natCast, hsum]
  have hmst_w : (D : ℝ) * mstLength (Finset.image (pts4 v) Finset.univ) ≤
      (weights.map (fun p => (p.2 : ℝ) * tree4Len p.1 v)).sum := by
    rw [← hDsum]
    clear hDsum hsum hray
    induction weights with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, add_mul]
      have h1 : (a.2 : ℝ) * mstLength (Finset.image (pts4 v) Finset.univ) ≤
          (a.2 : ℝ) * tree4Len a.1 v :=
        mul_le_mul_of_nonneg_left (mstLength_le_tree4Len a.1 v) (Nat.cast_nonneg _)
      linarith
  have htree_sub (t : Fin 8) :
      tree4Len t v ≤ ∑ k : Fin 5, lam k * tree4Len t (fun m => (rays k m : ℝ)) := by
    unfold tree4Len
    calc
      ∑ j : Fin 3, dist (pts4 v (edge4Pair (tree4Edges t j)).1) (pts4 v (edge4Pair (tree4Edges t j)).2)
        ≤ ∑ j : Fin 3, ∑ k : Fin 5, lam k *
            dist (pts4 (fun m => (rays k m : ℝ)) (edge4Pair (tree4Edges t j)).1)
              (pts4 (fun m => (rays k m : ℝ)) (edge4Pair (tree4Edges t j)).2) :=
          Finset.sum_le_sum fun j _ => dist_pts4_subadd (fun k m => (rays k m : ℝ)) lam hlam _ _
      _ = ∑ k : Fin 5, lam k *
            ∑ j : Fin 3, dist (pts4 (fun m => (rays k m : ℝ)) (edge4Pair (tree4Edges t j)).1)
              (pts4 (fun m => (rays k m : ℝ)) (edge4Pair (tree4Edges t j)).2) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
  have htree_ub (t : Fin 8) (k : Fin 5) :
      10000 * (Real.sqrt 3 * tree4Len t (fun m => (rays k m : ℝ))) ≤ (tree4Ub t (rays k) : ℝ) := by
    unfold tree4Len tree4Ub
    rw [Fin.sum_univ_three]
    push_cast
    linarith [sqrt3_mul_dist_le (tree4Edges t 0) (rays k),
      sqrt3_mul_dist_le (tree4Edges t 1) (rays k),
      sqrt3_mul_dist_le (tree4Edges t 2) (rays k)]
  have hlist_bound :
      10000 * (Real.sqrt 3 * (weights.map (fun p => (p.2 : ℝ) * tree4Len p.1 v)).sum) ≤
      ∑ k : Fin 5, lam k * ((weights.map (fun p => p.2 * tree4Ub p.1 (rays k))).sum : ℝ) := by
    clear hDsum hsum hray hmst_w
    induction weights with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, mul_add,
        Finset.sum_add_distrib]
      have hhead : 10000 * (Real.sqrt 3 * ((a.2 : ℝ) * tree4Len a.1 v)) ≤
          ∑ k : Fin 5, lam k * ((a.2 : ℝ) * (tree4Ub a.1 (rays k) : ℝ)) := by
        calc
          10000 * (Real.sqrt 3 * ((a.2 : ℝ) * tree4Len a.1 v))
            ≤ 10000 * (Real.sqrt 3 * ((a.2 : ℝ) *
                ∑ k : Fin 5, lam k * tree4Len a.1 (fun m => (rays k m : ℝ)))) := by
              gcongr; exact htree_sub a.1
          _ = ∑ k : Fin 5, lam k * ((a.2 : ℝ) *
                (10000 * (Real.sqrt 3 * tree4Len a.1 (fun m => (rays k m : ℝ))))) := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
          _ ≤ ∑ k : Fin 5, lam k * ((a.2 : ℝ) * (tree4Ub a.1 (rays k) : ℝ)) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have h1 := htree_ub a.1 k
              have h2 : 0 ≤ lam k := hlam k
              have h3 : (0 : ℝ) ≤ (a.2 : ℝ) := Nat.cast_nonneg _
              nlinarith [mul_nonneg h2 h3]
      linarith
  have hrhs : ∑ k : Fin 5, lam k * ((weights.map (fun p => p.2 * tree4Ub p.1 (rays k))).sum : ℝ) ≤
      20000 * (D : ℝ) * ∑ m : Fin 5, ∑ k : Fin 5, lam k * (rays k m : ℝ) := by
    calc
      ∑ k : Fin 5, lam k * ((weights.map (fun p => p.2 * tree4Ub p.1 (rays k))).sum : ℝ)
        ≤ ∑ k : Fin 5, lam k * (20000 * (D : ℝ) * (raySum (rays k) : ℝ)) := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hlam k)
          exact_mod_cast hray k
      _ = 20000 * (D : ℝ) * ∑ k : Fin 5, lam k * (raySum (rays k) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = 20000 * (D : ℝ) * ∑ m : Fin 5, ∑ k : Fin 5, lam k * (rays k m : ℝ) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          unfold raySum
          rw [Fin.sum_univ_five]
          push_cast
          ring
  have hcomb : 10000 * (Real.sqrt 3 * ((D : ℝ) * mstLength (Finset.image (pts4 v) Finset.univ))) ≤
      20000 * (D : ℝ) * ∑ m : Fin 5, ∑ k : Fin 5, lam k * (rays k m : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hmst_w (show 0 ≤ 10000 * Real.sqrt 3 by positivity)
    linarith [hlist_bound, hrhs]
  nlinarith [hDpos]

private lemma checkCert_sound (cert : ConeCert) :
    ∀ (rays : Fin 5 → Fin 5 → ℕ), checkCert rays cert = true →
    ∀ (lam : Fin 5 → ℝ), (∀ k, 0 ≤ lam k) →
    Real.sqrt 3 / 2 *
      mstLength (Finset.image (pts4 (fun m => ∑ k : Fin 5, lam k * (rays k m : ℝ))) Finset.univ) ≤
      ∑ m : Fin 5, ∑ k : Fin 5, lam k * (rays k m : ℝ) := by
  induction cert with
  | leaf D weights =>
    intro rays hchk lam hlam
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, checkLeafRay] at hchk
    obtain ⟨⟨⟨⟨⟨⟨hD, hsum⟩, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩ := hchk
    refine cone_leaf_sound rays lam hlam D weights hD hsum fun k => ?_
    fin_cases k <;> assumption
  | split i j left right ihl ihr =>
    intro rays hchk lam hlam
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hij, hL⟩, hR⟩ := hchk
    rcases le_total (lam i) (lam j) with hle | hle
    · let lam' : Fin 5 → ℝ := fun k => if k = j then lam j - lam i else lam k
      have hlam' : ∀ k, 0 ≤ lam' k := by
        intro k; dsimp only [lam']; split_ifs <;> linarith [hlam k]
      have heq : ∀ m : Fin 5,
          (∑ k : Fin 5, lam' k * (updateRay rays i j k m : ℝ)) =
          (∑ k : Fin 5, lam k * (rays k m : ℝ)) := by
        intro m
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        conv_rhs =>
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        have hrest :
            ∑ x ∈ (Finset.univ.erase i).erase j, lam' x * (updateRay rays i j x m : ℝ) =
            ∑ x ∈ (Finset.univ.erase i).erase j, lam x * (rays x m : ℝ) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxj : x ≠ j := (Finset.mem_erase.mp hx).1
          have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [lam', updateRay, hxj, hxi]
        rw [hrest]
        simp [lam', updateRay, hij, hij.symm]
        ring
      have hres := ihl (updateRay rays i j) hL lam' hlam'
      simpa only [heq] using hres
    · let lam' : Fin 5 → ℝ := fun k => if k = i then lam i - lam j else lam k
      have hlam' : ∀ k, 0 ≤ lam' k := by
        intro k; dsimp only [lam']; split_ifs <;> linarith [hlam k]
      have heq : ∀ m : Fin 5,
          (∑ k : Fin 5, lam' k * (updateRay rays j i k m : ℝ)) =
          (∑ k : Fin 5, lam k * (rays k m : ℝ)) := by
        intro m
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)]
        conv_rhs =>
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)]
        have hrest :
            ∑ x ∈ (Finset.univ.erase j).erase i, lam' x * (updateRay rays j i x m : ℝ) =
            ∑ x ∈ (Finset.univ.erase j).erase i, lam x * (rays x m : ℝ) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
          have hxj : x ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [lam', updateRay, hxj, hxi]
        rw [hrest]
        simp [lam', updateRay, hij, hij.symm]
        ring
      have hres := ihr (updateRay rays j i) hR lam' hlam'
      simpa only [heq] using hres

private def cert_bde : ConeCert :=
  .split 0 2
    (.leaf 1 [(3, 1)])
    (.split 0 3
      (.leaf 2 [(3, 1), (7, 1)])
      (.leaf 1 [(1, 1)]))

private def cert_bed : ConeCert :=
  .split 0 2
    (.leaf 1 [(3, 1)])
    (.split 0 3
      (.leaf 2 [(2, 1), (3, 1)])
      (.split 0 1
        (.leaf 24 [(1, 3), (2, 11), (3, 10)])
        (.leaf 8 [(0, 3), (1, 4), (2, 1)])))

private def cert_dbe : ConeCert :=
  .split 0 3
    (.leaf 2 [(3, 1), (7, 1)])
    (.leaf 1 [(1, 1)])

private def cert_deb : ConeCert :=
  .split 0 3
    (.leaf 2 [(1, 1), (5, 1)])
    (.leaf 1 [(1, 1)])

private def cert_ebd : ConeCert :=
  .split 0 2
    (.split 0 4
      (.leaf 1 [(4, 1)])
      (.leaf 2 [(2, 1), (6, 1)]))
    (.split 0 3
      (.split 2 4
        (.leaf 2 [(3, 1), (6, 1)])
        (.leaf 2 [(2, 1), (6, 1)]))
      (.split 2 4
        (.split 3 4
          (.leaf 1 [(1, 1)])
          (.leaf 8 [(0, 1), (1, 3), (2, 3), (3, 1)]))
        (.leaf 1 [(2, 1)])))

private def cert_edb : ConeCert :=
  .split 0 2
    (.split 0 4
      (.leaf 1 [(4, 1)])
      (.leaf 2 [(2, 1), (5, 1)]))
    (.split 0 3
      (.split 2 4
        (.leaf 2 [(1, 1), (5, 1)])
        (.leaf 2 [(2, 1), (5, 1)]))
      (.split 2 4
        (.leaf 1 [(1, 1)])
        (.leaf 1 [(2, 1)])))

private def rays_bde : Fin 5 → Fin 5 → ℕ :=
  ![![0, 0, 1, 0, 0], ![1, 0, 0, 0, 0], ![1, 1, 0, 0, 0], ![1, 1, 0, 1, 0], ![1, 1, 0, 1, 1]]
private def rays_bed : Fin 5 → Fin 5 → ℕ :=
  ![![0, 0, 1, 0, 0], ![1, 0, 0, 0, 0], ![1, 1, 0, 0, 0], ![1, 1, 0, 0, 1], ![1, 1, 0, 1, 1]]
private def rays_dbe : Fin 5 → Fin 5 → ℕ :=
  ![![0, 0, 1, 0, 0], ![1, 0, 0, 0, 0], ![1, 0, 0, 1, 0], ![1, 1, 0, 1, 0], ![1, 1, 0, 1, 1]]
private def rays_deb : Fin 5 → Fin 5 → ℕ :=
  ![![0, 0, 1, 0, 0], ![1, 0, 0, 0, 0], ![1, 0, 0, 1, 0], ![1, 0, 0, 1, 1], ![1, 1, 0, 1, 1]]
private def rays_ebd : Fin 5 → Fin 5 → ℕ :=
  ![![0, 0, 1, 0, 0], ![1, 0, 0, 0, 0], ![1, 0, 0, 0, 1], ![1, 1, 0, 0, 1], ![1, 1, 0, 1, 1]]
private def rays_edb : Fin 5 → Fin 5 → ℕ :=
  ![![0, 0, 1, 0, 0], ![1, 0, 0, 0, 0], ![1, 0, 0, 0, 1], ![1, 0, 0, 1, 1], ![1, 1, 0, 1, 1]]

private lemma chk_bde : checkCert rays_bde cert_bde = true := by decide
private lemma chk_bed : checkCert rays_bed cert_bed = true := by decide
private lemma chk_dbe : checkCert rays_dbe cert_dbe = true := by decide
private lemma chk_deb : checkCert rays_deb cert_deb = true := by decide
private lemma chk_ebd : checkCert rays_ebd cert_ebd = true := by decide
private lemma chk_edb : checkCert rays_edb cert_edb = true := by decide

private lemma pollak_four_dom {a b c d e : ℝ}
    (_ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hab : b ≤ a) (had : d ≤ a) (hae : e ≤ a) :
    Real.sqrt 3 / 2 * mstLength (Finset.image (pts4 ![a, b, c, d, e]) Finset.univ) ≤
      a + b + c + d + e := by
  have step (rays : Fin 5 → Fin 5 → ℕ) (cert : ConeCert) (hchk : checkCert rays cert = true)
      (lam : Fin 5 → ℝ) (hlam : ∀ k, 0 ≤ lam k)
      (hmatch : (fun m => ∑ k : Fin 5, lam k * (rays k m : ℝ)) = ![a, b, c, d, e]) :
      Real.sqrt 3 / 2 * mstLength (Finset.image (pts4 ![a, b, c, d, e]) Finset.univ) ≤
        a + b + c + d + e := by
    have h := checkCert_sound cert rays hchk lam hlam
    have hsum : (∑ m : Fin 5, ∑ k : Fin 5, lam k * (rays k m : ℝ)) = a + b + c + d + e := by
      have hfun : (∑ m : Fin 5, ∑ k : Fin 5, lam k * (rays k m : ℝ)) =
          ∑ m : Fin 5, (![a, b, c, d, e] : Fin 5 → ℝ) m :=
        Finset.sum_congr rfl fun m _ => congrFun hmatch m
      rw [hfun, Fin.sum_univ_five]
      simp [add_assoc]
    rw [hmatch] at h
    have hsum2 : (∑ m : Fin 5, (![a, b, c, d, e] : Fin 5 → ℝ) m) = a + b + c + d + e := by
      rw [Fin.sum_univ_five]; simp [add_assoc]
    linarith
  rcases le_total d b with hdb | hbd
  · rcases le_total e d with hed | hde
    · refine step rays_bde cert_bde chk_bde ![c, a - b, b - d, d - e, e]
        (fun k => by fin_cases k <;> dsimp <;> linarith) ?_
      ext m; fin_cases m <;> simp [rays_bde, Fin.sum_univ_five]
    · rcases le_total e b with heb | hbe
      · refine step rays_bed cert_bed chk_bed ![c, a - b, b - e, e - d, d]
          (fun k => by fin_cases k <;> dsimp <;> linarith) ?_
        ext m; fin_cases m <;> simp [rays_bed, Fin.sum_univ_five]
      · refine step rays_ebd cert_ebd chk_ebd ![c, a - e, e - b, b - d, d]
          (fun k => by fin_cases k <;> dsimp <;> linarith) ?_
        ext m; fin_cases m <;> simp [rays_ebd, Fin.sum_univ_five]
  · rcases le_total e b with heb | hbe
    · refine step rays_dbe cert_dbe chk_dbe ![c, a - d, d - b, b - e, e]
        (fun k => by fin_cases k <;> dsimp <;> linarith) ?_
      ext m; fin_cases m <;> simp [rays_dbe, Fin.sum_univ_five]
    · rcases le_total e d with hed | hde
      · refine step rays_deb cert_deb chk_deb ![c, a - d, d - e, e - b, b]
          (fun k => by fin_cases k <;> dsimp <;> linarith) ?_
        ext m; fin_cases m <;> simp [rays_deb, Fin.sum_univ_five]
      · refine step rays_edb cert_edb chk_edb ![c, a - e, e - d, d - b, b]
          (fun k => by fin_cases k <;> dsimp <;> linarith) ?_
        ext m; fin_cases m <;> simp [rays_edb, Fin.sum_univ_five]

private lemma pts4_reflect_x (a b c d e : ℝ) :
    Finset.image (pts4 ![b, a, c, e, d]) Finset.univ =
      (Finset.image (pts4 ![a, b, c, d, e]) Finset.univ).image (fun p => mkPt (p 0) (-p 1)) := by
  ext q
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · refine ⟨pts4 ![a, b, c, d, e] 1, ⟨1, rfl⟩, ?_⟩
      ext k; fin_cases k <;> (simp [pts4, hexVec, mkPt_zero, mkPt_one]; try ring)
    · refine ⟨pts4 ![a, b, c, d, e] 0, ⟨0, rfl⟩, ?_⟩
      ext k; fin_cases k <;> (simp [pts4, hexVec, mkPt_zero, mkPt_one]; try ring)
    · refine ⟨pts4 ![a, b, c, d, e] 3, ⟨3, rfl⟩, ?_⟩
      ext k; fin_cases k <;> (simp [pts4, hexVec, mkPt_zero, mkPt_one]; try ring)
    · refine ⟨pts4 ![a, b, c, d, e] 2, ⟨2, rfl⟩, ?_⟩
      ext k; fin_cases k <;> (simp [pts4, hexVec, mkPt_zero, mkPt_one]; try ring)
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    fin_cases i
    · refine ⟨1, ?_⟩; ext k; fin_cases k <;> (simp [pts4, hexVec, mkPt_zero, mkPt_one]; try ring)
    · refine ⟨0, ?_⟩; ext k; fin_cases k <;> (simp [pts4, hexVec, mkPt_zero, mkPt_one]; try ring)
    · refine ⟨3, ?_⟩; ext k; fin_cases k <;> (simp [pts4, hexVec, mkPt_zero, mkPt_one]; try ring)
    · refine ⟨2, ?_⟩; ext k; fin_cases k <;> (simp [pts4, hexVec, mkPt_zero, mkPt_one]; try ring)

private lemma pts4_reflect_y (a b c d e : ℝ) :
    Finset.image (pts4 ![d, e, c, a, b]) Finset.univ =
      (Finset.image (pts4 ![a, b, c, d, e]) Finset.univ).image (fun p => mkPt (c - p 0) (p 1)) := by
  ext q
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · refine ⟨pts4 ![a, b, c, d, e] 2, ⟨2, rfl⟩, ?_⟩
      ext k; fin_cases k <;> (simp [pts4, hexVec, mkPt_zero, mkPt_one]; try ring)
    · refine ⟨pts4 ![a, b, c, d, e] 3, ⟨3, rfl⟩, ?_⟩
      ext k; fin_cases k <;> (simp [pts4, hexVec, mkPt_zero, mkPt_one]; try ring)
    · refine ⟨pts4 ![a, b, c, d, e] 0, ⟨0, rfl⟩, ?_⟩
      ext k; fin_cases k <;> (simp [pts4, hexVec, mkPt_zero, mkPt_one]; try ring)
    · refine ⟨pts4 ![a, b, c, d, e] 1, ⟨1, rfl⟩, ?_⟩
      ext k; fin_cases k <;> (simp [pts4, hexVec, mkPt_zero, mkPt_one]; try ring)
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    fin_cases i
    · refine ⟨2, ?_⟩; ext k; fin_cases k <;> (simp [pts4, hexVec, mkPt_zero, mkPt_one]; try ring)
    · refine ⟨3, ?_⟩; ext k; fin_cases k <;> (simp [pts4, hexVec, mkPt_zero, mkPt_one]; try ring)
    · refine ⟨0, ?_⟩; ext k; fin_cases k <;> (simp [pts4, hexVec, mkPt_zero, mkPt_one]; try ring)
    · refine ⟨1, ?_⟩; ext k; fin_cases k <;> (simp [pts4, hexVec, mkPt_zero, mkPt_one]; try ring)

private lemma pollak_four (a b c d e : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    Real.sqrt 3 / 2 * mstLength (Finset.image (pts4 ![a, b, c, d, e]) Finset.univ) ≤
      a + b + c + d + e := by
  have hisoX : mstLength (Finset.image (pts4 ![b, a, c, e, d]) Finset.univ) =
      mstLength (Finset.image (pts4 ![a, b, c, d, e]) Finset.univ) := by
    rw [pts4_reflect_x]
    exact mstLength_image_isometry _ (fun p => mkPt (p 0) (-p 1)) fun x y => by
      rw [pt_dist_eq, pt_dist_eq]; simp [mkPt_zero, mkPt_one]; ring_nf
  have hisoY : mstLength (Finset.image (pts4 ![d, e, c, a, b]) Finset.univ) =
      mstLength (Finset.image (pts4 ![a, b, c, d, e]) Finset.univ) := by
    rw [pts4_reflect_y]
    exact mstLength_image_isometry _ (fun p => mkPt (c - p 0) (p 1)) fun x y => by
      rw [pt_dist_eq, pt_dist_eq]; simp [mkPt_zero, mkPt_one]; ring_nf
  have hisoXY : mstLength (Finset.image (pts4 ![e, d, c, b, a]) Finset.univ) =
      mstLength (Finset.image (pts4 ![a, b, c, d, e]) Finset.univ) := by
    rw [pts4_reflect_x, mstLength_image_isometry _ (fun p => mkPt (p 0) (-p 1)) (fun x y => by
      rw [pt_dist_eq, pt_dist_eq]; simp [mkPt_zero, mkPt_one]; ring_nf), hisoY]
  rcases le_total b a with hba | hab
  · rcases le_total d a with hda | had
    · rcases le_total e a with hea | hae
      · exact pollak_four_dom ha hb hc hd he hba hda hea
      · rw [← hisoXY]
        linarith [pollak_four_dom he hd hc hb ha (by linarith) (by linarith) (by linarith)]
    · rcases le_total e d with hed | hde
      · rw [← hisoY]
        linarith [pollak_four_dom hd he hc ha hb hed (by linarith) (by linarith)]
      · rw [← hisoXY]
        linarith [pollak_four_dom he hd hc hb ha hde (by linarith) (by linarith)]
  · rcases le_total d b with hdb | hbd
    · rcases le_total e b with heb | hbe
      · rw [← hisoX]
        linarith [pollak_four_dom hb ha hc he hd hab heb hdb]
      · rw [← hisoXY]
        linarith [pollak_four_dom he hd hc hb ha (by linarith) hbe (by linarith)]
    · rcases le_total e d with hed | hde
      · rw [← hisoY]
        linarith [pollak_four_dom hd he hc ha hb hed (by linarith) (by linarith)]
      · rw [← hisoXY]
        linarith [pollak_four_dom he hd hc hb ha hde (by linarith) (by linarith)]


section GraphVariational
open scoped Classical

private noncomputable def edgesOf {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset (Sym2 V) :=
  Finset.univ.filter (fun e => e ∈ G.edgeSet)

private noncomputable def nbrsOf {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : Finset V :=
  Finset.univ.filter (fun u => G.Adj v u)

private noncomputable def degOf {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  (nbrsOf G v).card

private lemma mem_edgesOf {V : Type*} [Fintype V] (G : SimpleGraph V) (e : Sym2 V) :
    e ∈ edgesOf G ↔ e ∈ G.edgeSet := by
  simp [edgesOf]

private lemma mem_nbrsOf {V : Type*} [Fintype V] (G : SimpleGraph V) (v u : V) :
    u ∈ nbrsOf G v ↔ G.Adj v u := by
  simp [nbrsOf]

private lemma edgesOf_eq_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] : edgesOf G = G.edgeFinset := by
  ext e; simp [edgesOf, SimpleGraph.mem_edgeFinset]

private lemma degOf_eq_degree {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] : degOf G v = G.degree v := by
  unfold degOf
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext u; simp [nbrsOf, SimpleGraph.mem_neighborFinset]

private lemma edgesOf_map {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W) (G : SimpleGraph V) :
    edgesOf (G.map e.toEmbedding) = (edgesOf G).map e.toEmbedding.sym2Map := by
  ext s
  simp only [mem_edgesOf, Finset.mem_map]
  induction s using Sym2.inductionOn with
  | _ x y =>
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.map_adj]
    constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩
      exact ⟨s(a, b), hab, rfl⟩
    · rintro ⟨t, ht, heq⟩
      induction t using Sym2.inductionOn with
      | _ a b =>
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨a, b, ht, rfl, rfl⟩
        · exact ⟨b, a, ht.symm, rfl, rfl⟩

private lemma degOf_map {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W) (G : SimpleGraph V) (v : V) :
    degOf (G.map e.toEmbedding) (e v) = degOf G v := by
  unfold degOf
  have h : nbrsOf (G.map e.toEmbedding) (e v) = (nbrsOf G v).map e.toEmbedding := by
    ext w
    obtain ⟨u, rfl⟩ := e.surjective w
    simp only [mem_nbrsOf, Finset.mem_map, Equiv.coe_toEmbedding,
      EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
    constructor
    · rintro ⟨_, a, b, hab, ha, hb⟩
      rw [← e.injective ha, ← e.injective hb]; exact hab
    · intro hvu; exact ⟨e.injective.ne (G.ne_of_adj hvu), v, u, hvu, rfl, rfl⟩
  rw [h, Finset.card_map]

private lemma sum_degOf_eq_twice_card_edgesOf {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∑ v : V, degOf G v = 2 * (edgesOf G).card := by
  simp_rw [degOf_eq_degree, edgesOf_eq_edgeFinset]
  exact G.sum_degrees_eq_twice_card_edges

private lemma card_edgesOf_tree {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) :
    (edgesOf T).card + 1 = Fintype.card V := by
  rw [edgesOf_eq_edgeFinset]
  exact hT.card_edgeFinset

private lemma card_le_edgesOf_add_one {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hconn : G.Connected) :
    Fintype.card V ≤ (edgesOf G).card + 1 := by
  obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
  have h1 := card_edgesOf_tree T hT
  have h2 : (edgesOf T).card ≤ (edgesOf G).card := Finset.card_le_card fun e he =>
    (mem_edgesOf G e).mpr (SimpleGraph.edgeSet_mono hTG ((mem_edgesOf T e).mp he))
  omega

private lemma isTree_of_connected_and_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected)
    (hcard : (edgesOf G).card + 1 = Fintype.card V) : G.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  rw [edgesOf_eq_edgeFinset] at hcard
  simpa [SimpleGraph.edgeFinset] using hcard

private lemma isTree_map_equiv {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (T : SimpleGraph V) (hT : T.IsTree) : (T.map e.toEmbedding).IsTree := by
  refine isTree_of_connected_and_card (T.map e.toEmbedding)
    ((SimpleGraph.Iso.map e T).connected_iff.mp hT.connected) ?_
  rw [edgesOf_map, Finset.card_map, card_edgesOf_tree T hT, Fintype.card_congr e]

private noncomputable def edgeWt {V : Type*} (pos : V → Pt) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y => dist (pos x) (pos y), fun x y => dist_comm (pos x) (pos y)⟩

private noncomputable def graphWeight {V : Type*} [Fintype V] (G : SimpleGraph V) (pos : V → Pt) : ℝ :=
  ∑ e ∈ edgesOf G, edgeWt pos e

private lemma edgeWt_nonneg {V : Type*} (pos : V → Pt) (e : Sym2 V) : 0 ≤ edgeWt pos e := by
  induction e using Sym2.inductionOn with
  | _ x y => exact dist_nonneg (x := pos x) (y := pos y)

private lemma graphWeight_map_equiv {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (G : SimpleGraph V) (pos : V → Pt) :
    graphWeight (G.map e.toEmbedding) (fun w => pos (e.symm w)) = graphWeight G pos := by
  unfold graphWeight
  rw [edgesOf_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun s _ => ?_
  induction s using Sym2.inductionOn with
  | _ x y => simp [edgeWt]

private lemma mst_le_graph (Q : Finset Pt) (G : SimpleGraph Q) (hG : G.Connected) :
    mstLength Q ≤ graphWeight G (fun x => x.1) := by
  unfold mstLength graphWeight
  rw [edgesOf_eq_edgeFinset]
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨_, _, _, rfl⟩
    exact Finset.sum_nonneg fun e _ => by
      induction e using Sym2.inductionOn with
      | _ x y => exact dist_nonneg (x := (x : Pt)) (y := (y : Pt))
  · exact ⟨G, inferInstance, hG, rfl⟩

private lemma mst_attained_tree (Q : Finset Pt) (hQ : Q.Nonempty) :
    ∃ T : SimpleGraph Q, T.IsTree ∧ mstLength Q = graphWeight T (fun x => x.1) := by
  let w : Sym2 Q → ℝ := Sym2.lift ⟨fun (x y : Q) => dist (x : Pt) (y : Pt), fun _ _ => dist_comm _ _⟩
  let s : Set ℝ := {a | ∃ G : SimpleGraph Q, ∃ _ : DecidableRel G.Adj, G.Connected ∧
    a = ∑ e ∈ G.edgeFinset, w e}
  have hs : s = (fun G : SimpleGraph Q => graphWeight G (fun x => x.1)) '' {G | G.Connected} := by
    ext a
    constructor
    · rintro ⟨G, inst, hG, rfl⟩
      exact ⟨G, hG, by dsimp only; unfold graphWeight edgeWt; rw [edgesOf_eq_edgeFinset]⟩
    · rintro ⟨G, hG, rfl⟩
      exact ⟨G, inferInstance, hG, by dsimp only; unfold graphWeight edgeWt; rw [edgesOf_eq_edgeFinset]⟩
  have : Nonempty Q := hQ.to_subtype
  have hne : s.Nonempty := ⟨_, (⊤ : SimpleGraph Q), inferInstance, SimpleGraph.connected_top, rfl⟩
  have hfin : s.Finite := hs ▸ (Set.toFinite _).image _
  obtain ⟨G, inst, hconn, heq⟩ := hne.csInf_mem hfin
  obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
  refine ⟨T, hT, le_antisymm (mst_le_graph Q T hT.connected) ?_⟩
  have heq' : mstLength Q = graphWeight G (fun x => x.1) := by
    unfold mstLength graphWeight
    rw [edgesOf_eq_edgeFinset]
    exact heq
  rw [heq']
  unfold graphWeight
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he; exact (mem_edgesOf G e).mpr (SimpleGraph.edgeSet_mono hTG ((mem_edgesOf T e).mp he))
  · intro e _ _
    induction e using Sym2.inductionOn with
    | _ x y => exact dist_nonneg (x := (x : Pt)) (y := (y : Pt))

private lemma mstLength_union_le (P₁ P₂ : Finset Pt) (hinter : (P₁ ∩ P₂).Nonempty) :
    mstLength (P₁ ∪ P₂) ≤ mstLength P₁ + mstLength P₂ := by
  obtain ⟨z, hz⟩ := hinter
  have hz₁ : z ∈ P₁ := (Finset.mem_inter.mp hz).1
  have hz₂ : z ∈ P₂ := (Finset.mem_inter.mp hz).2
  obtain ⟨T₁, hT₁, hlen₁⟩ := mst_attained_tree P₁ ⟨z, hz₁⟩
  obtain ⟨T₂, hT₂, hlen₂⟩ := mst_attained_tree P₂ ⟨z, hz₂⟩
  let Q := P₁ ∪ P₂
  let emb₁ : P₁ ↪ Q := ⟨fun x => ⟨x.1, Finset.mem_union_left P₂ x.2⟩,
    fun _ _ h => Subtype.ext (congrArg (fun u : Q => u.1) h)⟩
  let emb₂ : P₂ ↪ Q := ⟨fun x => ⟨x.1, Finset.mem_union_right P₁ x.2⟩,
    fun _ _ h => Subtype.ext (congrArg (fun u : Q => u.1) h)⟩
  let G : SimpleGraph Q := T₁.map emb₁ ⊔ T₂.map emb₂
  have hGconn : G.Connected := by
    have : Nonempty Q := ⟨⟨z, Finset.mem_union_left P₂ hz₁⟩⟩
    let zQ : Q := ⟨z, Finset.mem_union_left P₂ hz₁⟩
    have hreach : ∀ x : Q, G.Reachable x zQ := by
      intro x
      rcases Finset.mem_union.mp x.2 with hx₁ | hx₂
      · obtain ⟨w⟩ := hT₁.connected ⟨x.1, hx₁⟩ ⟨z, hz₁⟩
        exact (SimpleGraph.Reachable.mono le_sup_left
          ⟨w.map (SimpleGraph.Embedding.map emb₁ T₁).toHom⟩)
      · obtain ⟨w⟩ := hT₂.connected ⟨x.1, hx₂⟩ ⟨z, hz₂⟩
        exact (SimpleGraph.Reachable.mono le_sup_right
          ⟨w.map (SimpleGraph.Embedding.map emb₂ T₂).toHom⟩)
    exact ⟨fun x y => (hreach x).trans (hreach y).symm⟩
  let w : Sym2 Q → ℝ := Sym2.lift ⟨fun (x y : Q) => dist (x : Pt) (y : Pt), fun _ _ => dist_comm _ _⟩
  have hw : ∀ e : Sym2 Q, 0 ≤ w e := fun e => by
    induction e using Sym2.inductionOn with
    | _ x y => exact dist_nonneg (x := (x : Pt)) (y := (y : Pt))
  have hsub : edgesOf G ⊆ (edgesOf T₁).map emb₁.sym2Map ∪ (edgesOf T₂).map emb₂.sym2Map := by
    intro e he
    rw [mem_edgesOf] at he
    rw [Finset.mem_union, Finset.mem_map, Finset.mem_map]
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeSet, G, SimpleGraph.sup_adj, SimpleGraph.map_adj] at he
      rcases he with ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩
      · exact Or.inl ⟨s(a, b), (mem_edgesOf T₁ _).mpr hab, rfl⟩
      · exact Or.inr ⟨s(a, b), (mem_edgesOf T₂ _).mpr hab, rfl⟩
  calc
    mstLength Q ≤ graphWeight G (fun x => x.1) := mst_le_graph Q G hGconn
    _ ≤ ∑ e ∈ (edgesOf T₁).map emb₁.sym2Map ∪ (edgesOf T₂).map emb₂.sym2Map, w e :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hw e
    _ ≤ (∑ e ∈ (edgesOf T₁).map emb₁.sym2Map, w e) + (∑ e ∈ (edgesOf T₂).map emb₂.sym2Map, w e) := by
        have h := Finset.sum_union_inter (s₁ := (edgesOf T₁).map emb₁.sym2Map)
          (s₂ := (edgesOf T₂).map emb₂.sym2Map) (f := w)
        have hnonneg : 0 ≤ ∑ e ∈ (edgesOf T₁).map emb₁.sym2Map ∩ (edgesOf T₂).map emb₂.sym2Map, w e :=
          Finset.sum_nonneg fun e _ => hw e
        linarith
    _ = mstLength P₁ + mstLength P₂ := by
        rw [hlen₁, hlen₂, Finset.sum_map, Finset.sum_map]
        unfold graphWeight
        congr 1 <;> refine Finset.sum_congr rfl fun e _ => ?_ <;>
          induction e using Sym2.inductionOn with | _ x y => rfl

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  simpa using Finset.sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ))

private lemma tree_degOf_pos {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V)
    (v : V) : 1 ≤ degOf T v := by
  have hex : ∃ u : V, u ≠ v := by
    by_contra h
    push Not at h
    have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => (h a).trans (h b).symm
    omega
  obtain ⟨u, huv⟩ := hex
  obtain ⟨w⟩ := hT.connected v u
  cases w with
  | nil => exact (huv rfl).elim
  | @cons _ z _ hvz _ => exact Finset.card_pos.mpr ⟨z, (mem_nbrsOf T v z).mpr hvz⟩

private lemma tree_exists_leaf_ne {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V)
    (r : V) : ∃ z : V, z ≠ r ∧ degOf T z = 1 := by
  by_contra h
  push Not at h
  have hge2 : ∀ v ∈ Finset.univ.erase r, 2 ≤ degOf T v := by
    intro v hv
    have hvr : v ≠ r := (Finset.mem_erase.mp hv).1
    have h1 := tree_degOf_pos T hT hcard v
    have hne := h v hvr
    omega
  have hsum := sum_degOf_eq_twice_card_edgesOf T
  have hce := card_edgesOf_tree T hT
  have hdeg_r := tree_degOf_pos T hT hcard r
  have hsplit : ∑ v : V, degOf T v = degOf T r + ∑ v ∈ Finset.univ.erase r, degOf T v :=
    (Finset.add_sum_erase Finset.univ (fun v => degOf T v) (Finset.mem_univ r)).symm
  have hlow : 2 * (Fintype.card V - 1) ≤ ∑ v ∈ Finset.univ.erase r, degOf T v := by
    calc
      2 * (Fintype.card V - 1) = ∑ _ ∈ Finset.univ.erase r, 2 := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
          smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ Finset.univ.erase r, degOf T v := Finset.sum_le_sum hge2
  omega

private lemma walk_internal_degOf_ge_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) {a b v : V}
    (p : G.Walk a b) (hp : p.IsPath) (hv : v ∈ p.support) (hva : v ≠ a) (hvb : v ≠ b) :
    2 ≤ degOf G v := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
    exact (hva hv).elim
  | @cons x y z hxy q ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hvq
    · exact (hva rfl).elim
    · have hqpath : q.IsPath := hp.of_cons
      by_cases hvy : v = y
      · subst hvy
        cases q with
        | nil => exact (hvb rfl).elim
        | @cons _ w _ hvw q' =>
          have hnodup := hp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnodup
          have hxw : x ≠ w := fun h => hnodup.1.2 (by rw [h]; exact SimpleGraph.Walk.start_mem_support q')
          have hsub : ({x, w} : Finset V) ⊆ nbrsOf G v := by
            intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rw [mem_nbrsOf]
            rcases hu with rfl | rfl
            · exact hxy.symm
            · exact hvw
          have h2 : ({x, w} : Finset V).card = 2 := Finset.card_pair hxw
          exact h2 ▸ Finset.card_le_card hsub
      · exact ih hqpath hvq hvy hvb

private lemma tree_deleteEdge_not_reachable {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    {t u : V} (htu : T.Adj t u) :
    ¬ (T.deleteEdges {s(t, u)}).Reachable t u := by
  intro ⟨w⟩
  let p := w.toPath
  let q : T.Walk t u := p.1.mapLe (SimpleGraph.deleteEdges_le _)
  have hqpath : q.IsPath := SimpleGraph.Walk.IsPath.mk' (by simp [q, p.2.support_nodup])
  have hnotmem : s(t, u) ∉ q.edges := by
    intro hmem
    have hmem' : s(t, u) ∈ p.1.edges := by simpa [q] using hmem
    have hin : s(t, u) ∈ (T.deleteEdges {s(t, u)}).edgeSet :=
      SimpleGraph.Walk.edges_subset_edgeSet p.1 hmem'
    rw [SimpleGraph.edgeSet_deleteEdges] at hin
    exact hin.2 rfl
  let cyc : T.Walk u u := SimpleGraph.Walk.cons htu.symm q
  have hcyc : cyc.IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    exact ⟨hqpath, by simpa [Sym2.eq_swap] using hnotmem⟩
  exact hT.isAcyclic cyc hcyc

private lemma tree_deleteEdge_trichotomy {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    {t u : V} (htu : T.Adj t u) (x : V) :
    (T.deleteEdges {s(t, u)}).Reachable t x ∨ (T.deleteEdges {s(t, u)}).Reachable u x := by
  obtain ⟨w⟩ := hT.connected t x
  let p := w.toPath
  have haux : ∀ {a b : V} (q : T.Walk a b), q.IsPath →
      ((T.deleteEdges {s(t, u)}).Reachable a b) ∨
      ((T.deleteEdges {s(t, u)}).Reachable t b ∨ (T.deleteEdges {s(t, u)}).Reachable u b) := by
    intro a b q hq
    induction q with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons y z c hyz rest ih =>
      rcases ih hq.of_cons with hr | hr
      · by_cases he : s(y, z) = s(t, u)
        · right
          rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr hr
          · exact Or.inl hr
        · left
          have hadj : (T.deleteEdges {s(t, u)}).Adj y z := by
            rw [SimpleGraph.deleteEdges_adj]
            exact ⟨hyz, he⟩
          exact (SimpleGraph.Adj.reachable hadj).trans hr
      · exact Or.inr hr
  rcases haux p.1 p.2 with hr | hr
  · exact Or.inl hr
  · exact hr

/- Abstract weighted Steiner tree representation -/

private structure SteinerRep (P : Finset Pt) where
  m : ℕ
  T : SimpleGraph (Fin m)
  isTree : T.IsTree
  pos : Fin m → Pt
  term : P ↪ Fin m
  pos_term : ∀ p : P, pos (term p) = p.1

private noncomputable def repWeight {P : Finset Pt} (R : SteinerRep P) : ℝ :=
  graphWeight R.T R.pos

private noncomputable def mkSteinerRep {P : Finset Pt} {V : Type*} [Fintype V] {m : ℕ}
    (e : V ≃ Fin m) (T : SimpleGraph V) (hT : T.IsTree) (pos : V → Pt)
    (term : P ↪ V) (hpt : ∀ p : P, pos (term p) = p.1) : SteinerRep P where
  m := m
  T := T.map e.toEmbedding
  isTree := isTree_map_equiv e T hT
  pos := fun i => pos (e.symm i)
  term := term.trans e.toEmbedding
  pos_term := fun p => by
    change pos (e.symm (e (term p))) = p.1
    rw [e.symm_apply_apply]
    exact hpt p

private lemma repWeight_mkSteinerRep {P : Finset Pt} {V : Type*} [Fintype V] {m : ℕ}
    (e : V ≃ Fin m) (T : SimpleGraph V) (hT : T.IsTree) (pos : V → Pt)
    (term : P ↪ V) (hpt : ∀ p : P, pos (term p) = p.1) :
    repWeight (mkSteinerRep e T hT pos term hpt) = graphWeight T pos :=
  graphWeight_map_equiv e T pos

private lemma rep_of_subset {P Q : Finset Pt} (hPQ : P ⊆ Q) (hP : P.Nonempty) :
    ∃ R : SteinerRep P, repWeight R = mstLength Q := by
  obtain ⟨T₀, hT₀, hlen⟩ := mst_attained_tree Q (hP.mono hPQ)
  let e : Q ≃ Fin Q.card := Fintype.equivFinOfCardEq (Fintype.card_coe Q)
  let term : P ↪ Q := ⟨fun p => ⟨p.1, hPQ p.2⟩,
    fun _ _ h => Subtype.ext (congrArg (fun u : Q => u.1) h)⟩
  refine ⟨mkSteinerRep e T₀ hT₀ (fun x => x.1) term (fun _ => rfl), ?_⟩
  rw [repWeight_mkSteinerRep, hlen]

private lemma rep_prune_leaf {P : Finset Pt} (R : SteinerRep P) (hP : 2 ≤ P.card)
    (v : Fin R.m) (hv_nonterm : ∀ p : P, R.term p ≠ v) (hv_deg : degOf R.T v ≤ 1) :
    ∃ R' : SteinerRep P, R'.m < R.m ∧ repWeight R' ≤ repWeight R := by
  have hm2 : 2 ≤ R.m := by
    have := Fintype.card_le_of_injective R.term R.term.injective
    simp only [Fintype.card_coe, Fintype.card_fin] at this
    omega
  have hv_deg1 : degOf R.T v = 1 :=
    le_antisymm hv_deg (tree_degOf_pos R.T R.isTree (by simpa using hm2) v)
  let V' := {x : Fin R.m // x ≠ v}
  have hcardV' : Fintype.card V' = R.m - 1 := by
    rw [Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun x : Fin R.m => x ≠ v) = Finset.univ.erase v := by
      ext x; simp [Finset.mem_erase]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  let T' : SimpleGraph V' := {
    Adj := fun a b => R.T.Adj a.1 b.1
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun a h => R.T.ne_of_adj h rfl⟩
  }
  have hT'conn : T'.Connected := by
    have : Nonempty V' := Fintype.card_pos_iff.mp (by omega)
    refine ⟨fun a b => ?_⟩
    obtain ⟨w⟩ := R.isTree.connected a.1 b.1
    let p := w.toPath
    have hnotv : v ∉ p.1.support := fun hmem => by
      have h2 := walk_internal_degOf_ge_two R.T p.1 p.2 hmem a.2.symm b.2.symm
      omega
    have hlift : ∀ {x y : Fin R.m} (q : R.T.Walk x y), (∀ u ∈ q.support, u ≠ v) →
        ∀ (hx : x ≠ v) (hy : y ≠ v), T'.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y q hq hx hy
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x₁ y₁ z₁ hxy rest ih =>
        have hy1 : y₁ ≠ v := hq y₁ (by simp)
        have hstep : T'.Adj ⟨x₁, hx⟩ ⟨y₁, hy1⟩ := hxy
        exact (SimpleGraph.Adj.reachable hstep).trans
          (ih (fun u hu => hq u (by simp [hu])) hy1 hy)
    exact hlift p.1 (fun u hu hEq => hnotv (hEq ▸ hu)) a.2 b.2
  let emb : V' ↪ Fin R.m := ⟨Subtype.val, Subtype.val_injective⟩
  have hedge_eq : (edgesOf T').map emb.sym2Map = (edgesOf R.T).filter (fun e => ¬ (v ∈ e)) := by
    ext e
    simp only [Finset.mem_map, mem_edgesOf, Finset.mem_filter]
    constructor
    · rintro ⟨s, hs, rfl⟩
      induction s using Sym2.inductionOn with
      | _ a b =>
        refine ⟨hs, ?_⟩
        simp [emb, Sym2.mem_iff, a.2.symm, b.2.symm]
    · rintro ⟨he, hvnot⟩
      induction e using Sym2.inductionOn with
      | _ x y =>
        have hx : x ≠ v := fun h => hvnot (by simp [h])
        have hy : y ≠ v := fun h => hvnot (by simp [h])
        exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), he, rfl⟩
  have hinc_card : ((edgesOf R.T).filter (fun e => v ∈ e)).card = 1 := by
    obtain ⟨u, hneigh⟩ := Finset.card_eq_one.mp hv_deg1
    have hvu : R.T.Adj v u := (mem_nbrsOf R.T v u).mp (hneigh ▸ Finset.mem_singleton_self u)
    have heq : (edgesOf R.T).filter (fun e => v ∈ e) = {s(v, u)} := by
      ext e
      simp only [Finset.mem_filter, mem_edgesOf, Finset.mem_singleton]
      constructor
      · rintro ⟨he, hvmem⟩
        obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp hvmem
        have hx : x ∈ ({u} : Finset (Fin R.m)) := hneigh ▸ (mem_nbrsOf R.T v x).mpr he
        rw [Finset.mem_singleton.mp hx]
      · rintro rfl
        exact ⟨hvu, by simp⟩
    rw [heq, Finset.card_singleton]
  have hT'card : (edgesOf T').card + 1 = Fintype.card V' := by
    have hpart := card_filter_add_not (edgesOf R.T) (fun e => v ∈ e)
    have hmap : (edgesOf T').card = ((edgesOf R.T).filter (fun e => ¬ (v ∈ e))).card := by
      rw [← hedge_eq, Finset.card_map]
    have hce := card_edgesOf_tree R.T R.isTree
    simp only [Fintype.card_fin] at hce
    omega
  have hT'tree : T'.IsTree := isTree_of_connected_and_card T' hT'conn hT'card
  let eqv : V' ≃ Fin (Fintype.card V') := Fintype.equivFin V'
  let termV : P ↪ V' := ⟨fun p => ⟨R.term p, hv_nonterm p⟩,
    fun _ _ h => R.term.injective (congrArg (fun u : V' => u.1) h)⟩
  refine ⟨mkSteinerRep eqv T' hT'tree (fun x => R.pos x.1) termV (fun p => R.pos_term p), by
    dsimp [mkSteinerRep]; omega, ?_⟩
  rw [repWeight_mkSteinerRep]
  unfold repWeight graphWeight
  have hsum1 :
      ∑ s ∈ edgesOf T', edgeWt (fun x : V' => R.pos x.1) s =
      ∑ e ∈ (edgesOf T').map emb.sym2Map, edgeWt R.pos e := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun s _ => ?_
    induction s using Sym2.inductionOn with | _ a b => rfl
  rw [hsum1, hedge_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ =>
    edgeWt_nonneg R.pos e

private lemma rep_shortcut_deg2 {P : Finset Pt} (R : SteinerRep P)
    (v : Fin R.m) (hv_nonterm : ∀ p : P, R.term p ≠ v) (hv_deg : degOf R.T v = 2) :
    ∃ R' : SteinerRep P, R'.m < R.m ∧ repWeight R' ≤ repWeight R := by
  obtain ⟨u, w, huw, hneigh⟩ := Finset.card_eq_two.mp hv_deg
  have hvu : R.T.Adj v u := (mem_nbrsOf R.T v u).mp (hneigh ▸ Finset.mem_insert_self u {w})
  have hvw : R.T.Adj v w :=
    (mem_nbrsOf R.T v w).mp (hneigh ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
  have huv : u ≠ v := (R.T.ne_of_adj hvu).symm
  have hwv : w ≠ v := (R.T.ne_of_adj hvw).symm
  have hnotadj : ¬ R.T.Adj u w := by
    intro hadj
    let p : R.T.Walk u v := SimpleGraph.Walk.cons hadj (SimpleGraph.Walk.cons hvw.symm .nil)
    have hp : p.IsPath := SimpleGraph.Walk.IsPath.mk' (by simp [p, huw, huv, hwv])
    have hnotmem : s(v, u) ∉ p.edges := by
      simp only [p, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false, not_or]
      constructor
      · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact huv h1.symm
        · exact hwv h1.symm
      · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hwv h1.symm
        · exact huw h2
    let cyc : R.T.Walk v v := SimpleGraph.Walk.cons hvu p
    have hcyc : cyc.IsCycle := by
      rw [SimpleGraph.Walk.cons_isCycle_iff]
      exact ⟨hp, hnotmem⟩
    exact R.isTree.isAcyclic cyc hcyc
  have hm3 : 3 ≤ R.m := by
    have hsub : ({v, u, w} : Finset (Fin R.m)) ⊆ Finset.univ := Finset.subset_univ _
    have hc : ({v, u, w} : Finset (Fin R.m)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair huw]
      simp [huv.symm, hwv.symm]
    have := Finset.card_le_card hsub
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  let V' := {x : Fin R.m // x ≠ v}
  have hcardV' : Fintype.card V' = R.m - 1 := by
    rw [Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun x : Fin R.m => x ≠ v) = Finset.univ.erase v := by
      ext x; simp [Finset.mem_erase]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  let u' : V' := ⟨u, huv⟩
  let w' : V' := ⟨w, hwv⟩
  let T' : SimpleGraph V' := {
    Adj := fun a b => R.T.Adj a.1 b.1 ∨ (a = u' ∧ b = w') ∨ (a = w' ∧ b = u')
    symm := ⟨fun _ _ h => by rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all [SimpleGraph.adj_comm]⟩
    loopless := ⟨fun a h => by
      rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact R.T.ne_of_adj h rfl
      · exact huw (congrArg Subtype.val h)
      · exact huw.symm (congrArg Subtype.val h)⟩
  }
  have hT'conn : T'.Connected := by
    have : Nonempty V' := ⟨u'⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨walk⟩ := R.isTree.connected a.1 b.1
    let p := walk.toPath
    have hrec : ∀ n : ℕ, ∀ {x y : Fin R.m} (q : R.T.Walk x y), q.length ≤ n →
        ∀ (hx : x ≠ v) (hy : y ≠ v), T'.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro n
      induction n with
      | zero =>
        intro x y q hlen hx hy
        cases q with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons _ _ => simp at hlen
      | succ n ih =>
        intro x y q hlen hx hy
        cases q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons _ y₁ _ hxy rest =>
          by_cases hy1 : y₁ = v
          · cases rest with
            | nil => exact (hy hy1).elim
            | @cons _ w₁ _ hvw1 rest2 =>
              have hxy' : R.T.Adj x v := hy1 ▸ hxy
              have hvw1' : R.T.Adj v w₁ := hy1 ▸ hvw1
              have hw1v : w₁ ≠ v := (R.T.ne_of_adj hvw1').symm
              have hstep : T'.Reachable ⟨x, hx⟩ ⟨w₁, hw1v⟩ := by
                have hxmem : x ∈ ({u, w} : Finset (Fin R.m)) :=
                  hneigh ▸ (mem_nbrsOf R.T v x).mpr hxy'.symm
                have hwmem : w₁ ∈ ({u, w} : Finset (Fin R.m)) :=
                  hneigh ▸ (mem_nbrsOf R.T v w₁).mpr hvw1'
                simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem hwmem
                rcases hxmem with rfl | rfl <;> rcases hwmem with rfl | rfl
                · exact SimpleGraph.Reachable.refl _
                · exact SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨rfl, rfl⟩))
                · exact SimpleGraph.Adj.reachable (Or.inr (Or.inr ⟨rfl, rfl⟩))
                · exact SimpleGraph.Reachable.refl _
              have hlen2 : rest2.length ≤ n := by
                simp only [SimpleGraph.Walk.length_cons] at hlen
                omega
              exact hstep.trans (ih rest2 hlen2 hw1v hy)
          · have hstep : T'.Adj ⟨x, hx⟩ ⟨y₁, hy1⟩ := Or.inl hxy
            exact (SimpleGraph.Adj.reachable hstep).trans
              (ih rest (by simp at hlen; omega) hy1 hy)
    exact hrec p.1.length p.1 le_rfl a.2 b.2
  let emb : V' ↪ Fin R.m := ⟨Subtype.val, Subtype.val_injective⟩
  have hnotmem_uw : s(u, w) ∉ (edgesOf R.T).filter (fun e => ¬ (v ∈ e)) := by
    simp [mem_edgesOf, hnotadj]
  have hedge_eq : (edgesOf T').map emb.sym2Map =
      insert s(u, w) ((edgesOf R.T).filter (fun e => ¬ (v ∈ e))) := by
    ext e
    simp only [Finset.mem_map, mem_edgesOf, Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro ⟨s, hs, rfl⟩
      induction s using Sym2.inductionOn with
      | _ a b =>
        rcases hs with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨h, by simp [emb, Sym2.mem_iff, a.2.symm, b.2.symm]⟩
        · exact Or.inl rfl
        · exact Or.inl (by simp [emb, u', w', Sym2.eq_swap])
    · rintro (rfl | ⟨he, hvnot⟩)
      · exact ⟨s(u', w'), Or.inr (Or.inl ⟨rfl, rfl⟩), rfl⟩
      · induction e using Sym2.inductionOn with
        | _ x y =>
          have hx : x ≠ v := fun h => hvnot (by simp [h])
          have hy : y ≠ v := fun h => hvnot (by simp [h])
          exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), Or.inl he, rfl⟩
  have hinc_eq : (edgesOf R.T).filter (fun e => v ∈ e) = {s(v, u), s(v, w)} := by
    ext e
    simp only [Finset.mem_filter, mem_edgesOf, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨he, hvmem⟩
      obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp hvmem
      have hx : x ∈ ({u, w} : Finset (Fin R.m)) := hneigh ▸ (mem_nbrsOf R.T v x).mpr he
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hvu, by simp⟩
      · exact ⟨hvw, by simp⟩
  have hpair_ne : s(v, u) ≠ s(v, w) := fun h => by
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact huw h2
    · exact hwv h1.symm
  have hT'card : (edgesOf T').card + 1 = Fintype.card V' := by
    have hmap : (edgesOf T').card = ((edgesOf R.T).filter (fun e => ¬ (v ∈ e))).card + 1 := by
      rw [← Finset.card_map emb.sym2Map, hedge_eq, Finset.card_insert_of_notMem hnotmem_uw]
    have hpart := card_filter_add_not (edgesOf R.T) (fun e => v ∈ e)
    have hinc_card : ((edgesOf R.T).filter (fun e => v ∈ e)).card = 2 := by
      rw [hinc_eq, Finset.card_pair hpair_ne]
    have hce := card_edgesOf_tree R.T R.isTree
    simp only [Fintype.card_fin] at hce
    omega
  have hT'tree : T'.IsTree := isTree_of_connected_and_card T' hT'conn hT'card
  let eqv : V' ≃ Fin (Fintype.card V') := Fintype.equivFin V'
  let termV : P ↪ V' := ⟨fun p => ⟨R.term p, hv_nonterm p⟩,
    fun _ _ h => R.term.injective (congrArg (fun x : V' => x.1) h)⟩
  refine ⟨mkSteinerRep eqv T' hT'tree (fun x => R.pos x.1) termV (fun p => R.pos_term p), by
    dsimp [mkSteinerRep]; omega, ?_⟩
  rw [repWeight_mkSteinerRep]
  unfold repWeight graphWeight
  have hwt_T' :
      ∑ s ∈ edgesOf T', edgeWt (fun x : V' => R.pos x.1) s =
      ∑ e ∈ (edgesOf T').map emb.sym2Map, edgeWt R.pos e := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun s _ => ?_
    induction s using Sym2.inductionOn with | _ a b => rfl
  rw [hwt_T', hedge_eq, Finset.sum_insert hnotmem_uw]
  have hsplit : ∑ e ∈ edgesOf R.T, edgeWt R.pos e =
      (∑ e ∈ (edgesOf R.T).filter (fun e => v ∈ e), edgeWt R.pos e) +
      (∑ e ∈ (edgesOf R.T).filter (fun e => ¬ (v ∈ e)), edgeWt R.pos e) :=
    (Finset.sum_filter_add_sum_filter_not (edgesOf R.T) (fun e => v ∈ e) (edgeWt R.pos)).symm
  rw [hsplit, hinc_eq, Finset.sum_pair hpair_ne]
  have htri : edgeWt R.pos s(u, w) ≤ edgeWt R.pos s(v, u) + edgeWt R.pos s(v, w) := by
    change dist (R.pos u) (R.pos w) ≤ dist (R.pos v) (R.pos u) + dist (R.pos v) (R.pos w)
    rw [dist_comm (R.pos v) (R.pos u)]
    exact dist_triangle (R.pos u) (R.pos v) (R.pos w)
  linarith

private lemma rep_prune_all {P : Finset Pt} (hP : 2 ≤ P.card) (R : SteinerRep P) :
    ∃ R' : SteinerRep P, repWeight R' ≤ repWeight R ∧
      ∀ v : Fin R'.m, (∀ p : P, R'.term p ≠ v) → 3 ≤ degOf R'.T v := by
  suffices ∀ k : ℕ, ∀ R : SteinerRep P, R.m ≤ k →
      ∃ R' : SteinerRep P, repWeight R' ≤ repWeight R ∧
        ∀ v : Fin R'.m, (∀ p : P, R'.term p ≠ v) → 3 ≤ degOf R'.T v from
    this R.m R le_rfl
  intro k
  induction k with
  | zero =>
    intro R hm
    have := Fintype.card_le_of_injective R.term R.term.injective
    simp only [Fintype.card_coe, Fintype.card_fin] at this
    omega
  | succ k ih =>
    intro R hm
    by_cases hgood : ∀ v : Fin R.m, (∀ p : P, R.term p ≠ v) → 3 ≤ degOf R.T v
    · exact ⟨R, le_rfl, hgood⟩
    push Not at hgood
    obtain ⟨v, hv_nonterm, hv_lt⟩ := hgood
    by_cases hle1 : degOf R.T v ≤ 1
    · obtain ⟨R₁, hm1, hw1⟩ := rep_prune_leaf R hP v hv_nonterm hle1
      obtain ⟨R', hw', hgood'⟩ := ih R₁ (by omega)
      exact ⟨R', hw'.trans hw1, hgood'⟩
    · have hdeg2 : degOf R.T v = 2 := by omega
      obtain ⟨R₁, hm1, hw1⟩ := rep_shortcut_deg2 R v hv_nonterm hdeg2
      obtain ⟨R', hw', hgood'⟩ := ih R₁ (by omega)
      exact ⟨R', hw'.trans hw1, hgood'⟩

private lemma rep_split_at_terminal {P : Finset Pt} (R : SteinerRep P)
    (hnonterm : ∀ v : Fin R.m, (∀ p : P, R.term p ≠ v) → 3 ≤ degOf R.T v)
    (p₀ : P) (hp₀ : 2 ≤ degOf R.T (R.term p₀)) :
    ∃ (P₁ P₂ : Finset Pt) (R₁ : SteinerRep P₁) (R₂ : SteinerRep P₂),
      P₁ ∪ P₂ = P ∧ (P₁ ∩ P₂).Nonempty ∧
      2 ≤ P₁.card ∧ P₁.card < P.card ∧
      2 ≤ P₂.card ∧ P₂.card < P.card ∧
      repWeight R₁ + repWeight R₂ = repWeight R := by
  let t : Fin R.m := R.term p₀
  have ht_card : 1 < (nbrsOf R.T t).card := by
    change 2 ≤ (nbrsOf R.T t).card at hp₀
    omega
  obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp ht_card
  have htu : R.T.Adj t u := (mem_nbrsOf R.T t u).mp hu
  have htw : R.T.Adj t w := (mem_nbrsOf R.T t w).mp hw
  let D := R.T.deleteEdges {s(t, u)}
  have hnot_tu : ¬ D.Reachable t u := tree_deleteEdge_not_reachable R.T R.isTree htu
  have htri := tree_deleteEdge_trichotomy R.T R.isTree htu
  have hdisj : ∀ x : Fin R.m, ¬ (D.Reachable t x ∧ D.Reachable u x) := fun x ⟨h1, h2⟩ =>
    hnot_tu (h1.trans h2.symm)
  let V₁ := {x : Fin R.m // D.Reachable t x}
  let V₂ := {x : Fin R.m // x = t ∨ D.Reachable u x}
  let T₁ : SimpleGraph V₁ := {
    Adj := fun a b => R.T.Adj a.1 b.1
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun a h => R.T.ne_of_adj h rfl⟩
  }
  let T₂ : SimpleGraph V₂ := {
    Adj := fun a b => R.T.Adj a.1 b.1 ∧ (a.1 = t → b.1 = u) ∧ (b.1 = t → a.1 = u)
    symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
    loopless := ⟨fun a h => R.T.ne_of_adj h.1 rfl⟩
  }
  have ht₁ : D.Reachable t t := SimpleGraph.Reachable.refl t
  have hu₂ : D.Reachable u u := SimpleGraph.Reachable.refl u
  have hw₁ : D.Reachable t w := by
    apply SimpleGraph.Adj.reachable
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨htw, fun h => ?_⟩
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact huw h2.symm
    · exact R.T.ne_of_adj htu h1
  have hT₁conn : T₁.Connected := by
    have : Nonempty V₁ := ⟨⟨t, ht₁⟩⟩
    have hrt : ∀ a : V₁, T₁.Reachable ⟨t, ht₁⟩ a := by
      intro a
      obtain ⟨q⟩ := a.2
      have hlift : ∀ {x y : Fin R.m} (q : D.Walk x y) (hx : D.Reachable t x),
          T₁.Reachable ⟨x, hx⟩ ⟨y, hx.trans ⟨q⟩⟩ := by
        intro x y q hx
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a₁ b₁ c₁ hab rest ih =>
          have hb : D.Reachable t b₁ := hx.trans (SimpleGraph.Adj.reachable hab)
          have hstep : T₁.Adj ⟨a₁, hx⟩ ⟨b₁, hb⟩ := (SimpleGraph.deleteEdges_adj.mp hab).1
          exact (SimpleGraph.Adj.reachable hstep).trans (ih hb)
      exact hlift q ht₁
    exact ⟨fun a b => (hrt a).symm.trans (hrt b)⟩
  have hT₂conn : T₂.Connected := by
    have : Nonempty V₂ := ⟨⟨u, Or.inr hu₂⟩⟩
    have hru : ∀ a : V₂, T₂.Reachable ⟨u, Or.inr hu₂⟩ a := by
      intro a
      rcases a.2 with hta | hua
      · have heq : a = ⟨t, Or.inl rfl⟩ := Subtype.ext hta
        rw [heq]
        exact SimpleGraph.Adj.reachable ⟨htu.symm, fun h => (R.T.ne_of_adj htu h.symm).elim, fun _ => rfl⟩
      · obtain ⟨q⟩ := hua
        have hlift : ∀ {x y : Fin R.m} (q : D.Walk x y) (hx : D.Reachable u x),
            T₂.Reachable ⟨x, Or.inr hx⟩ ⟨y, Or.inr (hx.trans ⟨q⟩)⟩ := by
          intro x y q hx
          induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a₁ b₁ c₁ hab rest ih =>
            have hb : D.Reachable u b₁ := hx.trans (SimpleGraph.Adj.reachable hab)
            have ha_ne : a₁ ≠ t := fun h => hnot_tu (h ▸ hx).symm
            have hb_ne : b₁ ≠ t := fun h => hnot_tu (h ▸ hb).symm
            have hstep : T₂.Adj ⟨a₁, Or.inr hx⟩ ⟨b₁, Or.inr hb⟩ :=
              ⟨(SimpleGraph.deleteEdges_adj.mp hab).1, fun h => (ha_ne h).elim, fun h => (hb_ne h).elim⟩
            exact (SimpleGraph.Adj.reachable hstep).trans (ih hb)
        exact hlift q hu₂
    exact ⟨fun a b => (hru a).symm.trans (hru b)⟩
  let emb₁ : V₁ ↪ Fin R.m := ⟨Subtype.val, Subtype.val_injective⟩
  let emb₂ : V₂ ↪ Fin R.m := ⟨Subtype.val, Subtype.val_injective⟩
  have hedge_disj : Disjoint ((edgesOf T₁).map emb₁.sym2Map) ((edgesOf T₂).map emb₂.sym2Map) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_map.mp h1
    obtain ⟨s₂, hs₂, heq⟩ := Finset.mem_map.mp h2
    rw [mem_edgesOf] at hs₁ hs₂
    induction s₁ using Sym2.inductionOn with
    | _ a₁ b₁ =>
      induction s₂ using Sym2.inductionOn with
      | _ a₂ b₂ =>
        change s(a₂.1, b₂.1) = s(a₁.1, b₁.1) at heq
        rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rcases a₂.2 with ha₂ | ha₂
          · have hb₂ : b₂.1 = u := hs₂.2.1 ha₂
            exact hdisj b₁.1 ⟨b₁.2, by rw [← hb, hb₂]⟩
          · exact hdisj a₁.1 ⟨a₁.2, by rw [← ha]; exact ha₂⟩
        · rcases a₂.2 with ha₂ | ha₂
          · have hb₂ : b₂.1 = u := hs₂.2.1 ha₂
            exact hdisj a₁.1 ⟨a₁.2, by rw [← hb, hb₂]⟩
          · exact hdisj b₁.1 ⟨b₁.2, by rw [← ha]; exact ha₂⟩
  have hedge_union :
      ((edgesOf T₁).map emb₁.sym2Map) ∪ ((edgesOf T₂).map emb₂.sym2Map) = edgesOf R.T := by
    ext e
    simp only [Finset.mem_union, Finset.mem_map, mem_edgesOf]
    constructor
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · induction s using Sym2.inductionOn with | _ a b => exact hs
      · induction s using Sym2.inductionOn with | _ a b => exact hs.1
    · intro he
      induction e using Sym2.inductionOn with
      | _ x y =>
        by_cases hxy : s(x, y) = s(t, u)
        · right
          rcases Sym2.eq_iff.mp hxy with ⟨hxt, hyu⟩ | ⟨hxu, hyt⟩
          · exact ⟨s(⟨t, Or.inl rfl⟩, ⟨u, Or.inr hu₂⟩),
              ⟨hxt ▸ hyu ▸ he, fun _ => rfl, fun h => (R.T.ne_of_adj htu h.symm).elim⟩,
              by simp [emb₂, hxt, hyu]⟩
          · exact ⟨s(⟨u, Or.inr hu₂⟩, ⟨t, Or.inl rfl⟩),
              ⟨hxu ▸ hyt ▸ he, fun h => (R.T.ne_of_adj htu h.symm).elim, fun _ => rfl⟩,
              by simp [emb₂, hxu, hyt]⟩
        · have hd : D.Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨he, hxy⟩
          rcases htri x with hx | hx
          · left
            exact ⟨s(⟨x, hx⟩, ⟨y, hx.trans (SimpleGraph.Adj.reachable hd)⟩), he, rfl⟩
          · right
            have hy : D.Reachable u y := hx.trans (SimpleGraph.Adj.reachable hd)
            have hx_ne : x ≠ t := fun h => hnot_tu (h ▸ hx).symm
            have hy_ne : y ≠ t := fun h => hnot_tu (h ▸ hy).symm
            exact ⟨s(⟨x, Or.inr hx⟩, ⟨y, Or.inr hy⟩),
              ⟨he, fun h => (hx_ne h).elim, fun h => (hy_ne h).elim⟩, rfl⟩
  have hVsum : Fintype.card V₁ + Fintype.card V₂ = R.m + 1 := by
    have hV₁ : Fintype.card V₁ = (Finset.univ.filter (fun x : Fin R.m => D.Reachable t x)).card :=
      Fintype.card_subtype _
    have hV₂ : Fintype.card V₂ =
        (insert t (Finset.univ.filter (fun x : Fin R.m => D.Reachable u x))).card := by
      rw [Fintype.card_subtype]
      congr 1; ext x; simp
    have ht_not : t ∉ Finset.univ.filter (fun x : Fin R.m => D.Reachable u x) := fun h =>
      hnot_tu (Finset.mem_filter.mp h).2.symm
    have hpart := card_filter_add_not (Finset.univ : Finset (Fin R.m)) (fun x => D.Reachable t x)
    have hcomp : Finset.univ.filter (fun x : Fin R.m => ¬ D.Reachable t x) =
        Finset.univ.filter (fun x : Fin R.m => D.Reachable u x) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => (htri x).resolve_left h, fun h ht => hdisj x ⟨ht, h⟩⟩
    rw [hV₁, hV₂, Finset.card_insert_of_notMem ht_not, ← hcomp]
    simp only [Finset.card_univ, Fintype.card_fin] at hpart
    have hcard_eq : (Finset.univ.filter (fun x : Fin R.m => ¬ D.Reachable t x)).card =
        (Finset.univ.filter (fun x : Fin R.m => ¬ D.Reachable t x)).card := rfl
    linarith [hpart]
  have hEsum : (edgesOf T₁).card + (edgesOf T₂).card = R.m - 1 := by
    have h1 := Finset.card_union_of_disjoint hedge_disj
    rw [hedge_union, Finset.card_map, Finset.card_map] at h1
    have hce := card_edgesOf_tree R.T R.isTree
    simp only [Fintype.card_fin] at hce
    omega
  have : Nonempty V₁ := ⟨⟨t, ht₁⟩⟩
  have : Nonempty V₂ := ⟨⟨u, Or.inr hu₂⟩⟩
  have hle1 := card_le_edgesOf_add_one T₁ hT₁conn
  have hle2 := card_le_edgesOf_add_one T₂ hT₂conn
  have hm1 : 1 ≤ R.m := by
    have := Fintype.card_pos_iff.mpr ⟨t⟩
    simp only [Fintype.card_fin] at this
    omega
  have hT₁tree : T₁.IsTree := isTree_of_connected_and_card T₁ hT₁conn (by omega)
  have hT₂tree : T₂.IsTree := isTree_of_connected_and_card T₂ hT₂conn (by omega)
  have hcardV₁ : 2 ≤ Fintype.card V₁ := by
    have hne : (⟨t, ht₁⟩ : V₁) ≠ ⟨w, hw₁⟩ := fun h => R.T.ne_of_adj htw (congrArg Subtype.val h)
    exact Fintype.one_lt_card_iff.mpr ⟨_, _, hne⟩
  have hcardV₂ : 2 ≤ Fintype.card V₂ := by
    have hne : (⟨t, Or.inl rfl⟩ : V₂) ≠ ⟨u, Or.inr hu₂⟩ :=
      fun h => R.T.ne_of_adj htu (congrArg Subtype.val h)
    exact Fintype.one_lt_card_iff.mpr ⟨_, _, hne⟩
  obtain ⟨z₁, hz₁_ne, hz₁_deg⟩ := tree_exists_leaf_ne T₁ hT₁tree hcardV₁ ⟨t, ht₁⟩
  obtain ⟨z₂, hz₂_ne, hz₂_deg⟩ := tree_exists_leaf_ne T₂ hT₂tree hcardV₂ ⟨t, Or.inl rfl⟩
  have hz₁_Rdeg : degOf R.T z₁.1 = 1 := by
    unfold degOf
    have hnb : (nbrsOf R.T z₁.1).card = (nbrsOf T₁ z₁).card := by
      refine Finset.card_bij
        (fun x hx => ⟨x, by
          have hadj : R.T.Adj z₁.1 x := (mem_nbrsOf R.T z₁.1 x).mp hx
          have hne_tu : s(z₁.1, x) ≠ s(t, u) := fun h => by
            rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hz₁_ne (Subtype.ext h1)
            · exact hdisj z₁.1 ⟨z₁.2, h1 ▸ hu₂⟩
          exact z₁.2.trans (SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hne_tu⟩))⟩)
        ?_ ?_ ?_
      · intro x hx; exact (mem_nbrsOf T₁ z₁ _).mpr ((mem_nbrsOf R.T z₁.1 x).mp hx)
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro y hy; exact ⟨y.1, (mem_nbrsOf R.T z₁.1 y.1).mpr ((mem_nbrsOf T₁ z₁ y).mp hy), Subtype.ext rfl⟩
    rw [hnb]; exact hz₁_deg
  have hz₂_Rdeg : degOf R.T z₂.1 = 1 := by
    unfold degOf
    have hz₂_u : D.Reachable u z₂.1 := z₂.2.resolve_left (fun h => hz₂_ne (Subtype.ext h))
    have hnb : (nbrsOf R.T z₂.1).card = (nbrsOf T₂ z₂).card := by
      refine Finset.card_bij
        (fun x hx => ⟨x, by
          have hadj : R.T.Adj z₂.1 x := (mem_nbrsOf R.T z₂.1 x).mp hx
          by_cases hxt : x = t
          · exact Or.inl hxt
          · right
            have hne_tu : s(z₂.1, x) ≠ s(t, u) := fun h => by
              rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hz₂_ne (Subtype.ext h1)
              · exact hxt h2
            exact hz₂_u.trans (SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hne_tu⟩))⟩)
        ?_ ?_ ?_
      · intro x hx
        have hadj : R.T.Adj z₂.1 x := (mem_nbrsOf R.T z₂.1 x).mp hx
        rw [mem_nbrsOf]
        refine ⟨hadj, fun h => (hz₂_ne (Subtype.ext h)).elim, fun hxt => ?_⟩
        by_contra hzu
        have hne_tu : s(z₂.1, x) ≠ s(t, u) := fun h => by
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hz₂_ne (Subtype.ext h1)
          · exact hzu h1
        have hstep : D.Reachable z₂.1 t := by
          have h1 : D.Adj z₂.1 x := SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hne_tu⟩
          dsimp only at hxt
          rw [hxt] at h1
          exact SimpleGraph.Adj.reachable h1
        exact hnot_tu (hz₂_u.trans hstep).symm
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro y hy; exact ⟨y.1, (mem_nbrsOf R.T z₂.1 y.1).mpr ((mem_nbrsOf T₂ z₂ y).mp hy).1, Subtype.ext rfl⟩
    rw [hnb]; exact hz₂_deg
  have hz₁_term : ∃ q₁ : P, R.term q₁ = z₁.1 := by
    by_contra h; push Not at h; have := hnonterm z₁.1 h; omega
  have hz₂_term : ∃ q₂ : P, R.term q₂ = z₂.1 := by
    by_contra h; push Not at h; have := hnonterm z₂.1 h; omega
  obtain ⟨q₁, hq₁⟩ := hz₁_term
  obtain ⟨q₂, hq₂⟩ := hz₂_term
  let P₁ : Finset Pt := P.filter (fun x => ∃ hx : x ∈ P, D.Reachable t (R.term ⟨x, hx⟩))
  let P₂ : Finset Pt := P.filter (fun x => ∃ hx : x ∈ P, R.term ⟨x, hx⟩ = t ∨ D.Reachable u (R.term ⟨x, hx⟩))
  have hP₁_sub : P₁ ⊆ P := Finset.filter_subset _ _
  have hP₂_sub : P₂ ⊆ P := Finset.filter_subset _ _
  have hp₀_P₁ : p₀.1 ∈ P₁ := Finset.mem_filter.mpr ⟨p₀.2, p₀.2, ht₁⟩
  have hp₀_P₂ : p₀.1 ∈ P₂ := Finset.mem_filter.mpr ⟨p₀.2, p₀.2, Or.inl rfl⟩
  have hq₁_P₁ : q₁.1 ∈ P₁ := Finset.mem_filter.mpr ⟨q₁.2, q₁.2, hq₁ ▸ z₁.2⟩
  have hq₁_notP₂ : q₁.1 ∉ P₂ := by
    intro h
    obtain ⟨_, _, h1 | h2⟩ := Finset.mem_filter.mp h
    · exact hz₁_ne (Subtype.ext (hq₁.symm.trans h1))
    · exact hdisj z₁.1 ⟨z₁.2, hq₁ ▸ h2⟩
  have hq₂_P₂ : q₂.1 ∈ P₂ := Finset.mem_filter.mpr ⟨q₂.2, q₂.2, hq₂ ▸ z₂.2⟩
  have hq₂_notP₁ : q₂.1 ∉ P₁ := by
    intro h
    obtain ⟨_, _, h1⟩ := Finset.mem_filter.mp h
    have hz₂_u : D.Reachable u z₂.1 := z₂.2.resolve_left (fun h => hz₂_ne (Subtype.ext h))
    exact hdisj z₂.1 ⟨hq₂ ▸ h1, hz₂_u⟩
  have hPunion : P₁ ∪ P₂ = P := by
    ext x
    simp only [Finset.mem_union, P₁, P₂, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases htri (R.term ⟨x, hx⟩) with h1 | h2
      · exact Or.inl ⟨hx, hx, h1⟩
      · exact Or.inr ⟨hx, hx, Or.inr h2⟩
  have hP₁_ge2 : 2 ≤ P₁.card :=
    Finset.one_lt_card.mpr ⟨p₀.1, hp₀_P₁, q₁.1, hq₁_P₁, fun h => hq₁_notP₂ (h ▸ hp₀_P₂)⟩
  have hP₂_ge2 : 2 ≤ P₂.card :=
    Finset.one_lt_card.mpr ⟨p₀.1, hp₀_P₂, q₂.1, hq₂_P₂, fun h => hq₂_notP₁ (h ▸ hp₀_P₁)⟩
  have hP₁_lt : P₁.card < P.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hP₁_sub, fun h => hq₂_notP₁ (by rw [h]; exact q₂.2)⟩)
  have hP₂_lt : P₂.card < P.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hP₂_sub, fun h => hq₁_notP₂ (by rw [h]; exact q₁.2)⟩)
  let e₁ : V₁ ≃ Fin (Fintype.card V₁) := Fintype.equivFin V₁
  let e₂ : V₂ ≃ Fin (Fintype.card V₂) := Fintype.equivFin V₂
  let term₁ : P₁ ↪ V₁ :=
    ⟨fun q => ⟨R.term ⟨q.1, hP₁_sub q.2⟩, (Finset.mem_filter.mp q.2).2.choose_spec⟩,
      fun _ _ h => Subtype.ext (congrArg (fun p : P => p.1)
        (R.term.injective (congrArg (fun x : V₁ => x.1) h)))⟩
  let term₂ : P₂ ↪ V₂ :=
    ⟨fun q => ⟨R.term ⟨q.1, hP₂_sub q.2⟩, (Finset.mem_filter.mp q.2).2.choose_spec⟩,
      fun _ _ h => Subtype.ext (congrArg (fun p : P => p.1)
        (R.term.injective (congrArg (fun x : V₂ => x.1) h)))⟩
  let R₁ := mkSteinerRep e₁ T₁ hT₁tree (fun x => R.pos x.1) term₁ (fun q => R.pos_term ⟨q.1, hP₁_sub q.2⟩)
  let R₂ := mkSteinerRep e₂ T₂ hT₂tree (fun x => R.pos x.1) term₂ (fun q => R.pos_term ⟨q.1, hP₂_sub q.2⟩)
  refine ⟨P₁, P₂, R₁, R₂, hPunion, ⟨p₀.1, Finset.mem_inter.mpr ⟨hp₀_P₁, hp₀_P₂⟩⟩,
    hP₁_ge2, hP₁_lt, hP₂_ge2, hP₂_lt, ?_⟩
  let wt : Sym2 (Fin R.m) → ℝ :=
    Sym2.lift ⟨fun x y => dist (R.pos x) (R.pos y), fun _ _ => dist_comm _ _⟩
  have hw1 : repWeight R₁ = ∑ e ∈ (edgesOf T₁).map emb₁.sym2Map, wt e := by
    rw [repWeight_mkSteinerRep]
    unfold graphWeight
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun s _ => ?_
    induction s using Sym2.inductionOn with | _ a b => rfl
  have hw2 : repWeight R₂ = ∑ e ∈ (edgesOf T₂).map emb₂.sym2Map, wt e := by
    rw [repWeight_mkSteinerRep]
    unfold graphWeight
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun s _ => ?_
    induction s using Sym2.inductionOn with | _ a b => rfl
  rw [hw1, hw2, ← Finset.sum_union hedge_disj, hedge_union]
  rfl

private noncomputable def excessDeg {P : Finset Pt} (R : SteinerRep P) : ℕ :=
  ∑ v ∈ Finset.univ.filter (fun v : Fin R.m => ∀ p : P, R.term p ≠ v), (degOf R.T v - 3)

private lemma excessDeg_mkSteinerRep {P : Finset Pt} {V : Type*} [Fintype V] {m : ℕ}
    (e : V ≃ Fin m) (T : SimpleGraph V) (hT : T.IsTree) (pos : V → Pt)
    (term : P ↪ V) (hpt : ∀ p : P, pos (term p) = p.1) :
    excessDeg (mkSteinerRep e T hT pos term hpt) =
      ∑ v ∈ Finset.univ.filter (fun v : V => ∀ p : P, term p ≠ v), (degOf T v - 3) := by
  unfold excessDeg mkSteinerRep
  dsimp only
  have hfilt :
      Finset.univ.filter (fun v : Fin m => ∀ p : P, (term.trans e.toEmbedding) p ≠ v) =
      (Finset.univ.filter (fun v : V => ∀ p : P, term p ≠ v)).map e.toEmbedding := by
    ext i
    obtain ⟨v, rfl⟩ := e.surjective i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding, EmbeddingLike.apply_eq_iff_eq, exists_eq_right,
      Function.Embedding.trans_apply]
    constructor
    · intro h p hp; exact h p (congrArg e hp)
    · intro h p hp; exact h p (e.injective hp)
  rw [hfilt, Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ => ?_
  change degOf (T.map e.toEmbedding) (e v) - 3 = degOf T v - 3
  rw [degOf_map]

private lemma rep_split_deg4 {P : Finset Pt} (R : SteinerRep P)
    (hterm : ∀ p : P, degOf R.T (R.term p) = 1)
    (hnonterm : ∀ v : Fin R.m, (∀ p : P, R.term p ≠ v) → 3 ≤ degOf R.T v)
    (v : Fin R.m) (hv_nonterm : ∀ p : P, R.term p ≠ v) (hv_deg : 4 ≤ degOf R.T v) :
    ∃ R' : SteinerRep P,
      repWeight R' = repWeight R ∧
      (∀ p : P, degOf R'.T (R'.term p) = 1) ∧
      (∀ u : Fin R'.m, (∀ p : P, R'.term p ≠ u) → 3 ≤ degOf R'.T u) ∧
      excessDeg R' < excessDeg R := by
  have hv_card : 1 < (nbrsOf R.T v).card := by
    change 4 ≤ (nbrsOf R.T v).card at hv_deg
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hv_card
  have hva : R.T.Adj v a := (mem_nbrsOf R.T v a).mp ha
  have hvb : R.T.Adj v b := (mem_nbrsOf R.T v b).mp hb
  have hav : a ≠ v := (R.T.ne_of_adj hva).symm
  have hbv : b ≠ v := (R.T.ne_of_adj hvb).symm
  let adj' : Option (Fin R.m) → Option (Fin R.m) → Prop := fun x y => match x, y with
    | none, none => False
    | none, some u => u = v ∨ u = a ∨ u = b
    | some u, none => u = v ∨ u = a ∨ u = b
    | some u, some w => R.T.Adj u w ∧ ¬ ((u = v ∧ (w = a ∨ w = b)) ∨ (w = v ∧ (u = a ∨ u = b)))
  let T' : SimpleGraph (Option (Fin R.m)) := {
    Adj := adj'
    symm := ⟨fun x y h => by
      cases x with
      | none =>
        cases y with
        | none => exact h
        | some _ => exact h
      | some _ =>
        cases y with
        | none => exact h
        | some _ => exact ⟨h.1.symm, fun hc => h.2 hc.symm⟩⟩
    loopless := ⟨fun x h => by
      cases x with
      | none => exact h
      | some _ => exact R.T.ne_of_adj h.1 rfl⟩
  }
  have hT'conn : T'.Connected := by
    have : Nonempty (Option (Fin R.m)) := ⟨none⟩
    have hnone_v : T'.Adj none (some v) := Or.inl rfl
    have hnone_a : T'.Adj none (some a) := Or.inr (Or.inl rfl)
    have hnone_b : T'.Adj none (some b) := Or.inr (Or.inr rfl)
    have hstep_orig : ∀ {x y : Fin R.m}, R.T.Adj x y → T'.Reachable (some x) (some y) := by
      intro x y hxy
      by_cases hc : (x = v ∧ (y = a ∨ y = b)) ∨ (y = v ∧ (x = a ∨ x = b))
      · rcases hc with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
        · exact (SimpleGraph.Adj.reachable hnone_v.symm).trans (SimpleGraph.Adj.reachable hnone_a)
        · exact (SimpleGraph.Adj.reachable hnone_v.symm).trans (SimpleGraph.Adj.reachable hnone_b)
        · exact (SimpleGraph.Adj.reachable hnone_a.symm).trans (SimpleGraph.Adj.reachable hnone_v)
        · exact (SimpleGraph.Adj.reachable hnone_b.symm).trans (SimpleGraph.Adj.reachable hnone_v)
      · exact SimpleGraph.Adj.reachable (show adj' (some x) (some y) from ⟨hxy, hc⟩)
    have hsome : ∀ x y : Fin R.m, T'.Reachable (some x) (some y) := by
      intro x y
      obtain ⟨q⟩ := R.isTree.connected x y
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x₁ y₁ z₁ hxy _ ih => exact (hstep_orig hxy).trans ih
    refine ⟨fun x y => ?_⟩
    cases x with
    | none =>
      cases y with
      | none => exact SimpleGraph.Reachable.refl _
      | some y => exact (SimpleGraph.Adj.reachable hnone_v).trans (hsome v y)
    | some x =>
      cases y with
      | none => exact (hsome x v).trans (SimpleGraph.Adj.reachable hnone_v.symm)
      | some y => exact hsome x y
  have hdeg_none : degOf T' none = 3 := by
    unfold degOf
    have hnb : nbrsOf T' none = {some v, some a, some b} := by
      ext x
      cases x with
      | none => simp [mem_nbrsOf, T', adj']
      | some u =>
        simp only [mem_nbrsOf, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq]
        rfl
    rw [hnb, Finset.card_insert_of_notMem, Finset.card_pair]
    · exact fun h => hab (Option.some.inj h)
    · simp [hav.symm, hbv.symm]
  have hdeg_v : degOf T' (some v) = degOf R.T v - 1 := by
    unfold degOf
    have hnb : nbrsOf T' (some v) =
        insert none (((nbrsOf R.T v).erase a |>.erase b).image some) := by
      ext x
      cases x with
      | none =>
        simp only [mem_nbrsOf, Finset.mem_insert, true_or, iff_true]
        exact Or.inl rfl
      | some u =>
        simp only [mem_nbrsOf, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
          reduceCtorEq, false_or, Option.some.injEq, exists_eq_right]
        show adj' (some v) (some u) ↔ u ≠ b ∧ u ≠ a ∧ R.T.Adj v u
        simp only [adj']
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun h => h2 (Or.inl ⟨trivial, Or.inr h⟩), fun h => h2 (Or.inl ⟨trivial, Or.inl h⟩), h1⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨h3, ?_⟩
          rintro (⟨_, rfl | rfl⟩ | ⟨huv, _⟩)
          · exact h2 rfl
          · exact h1 rfl
          · exact R.T.ne_of_adj h3 huv.symm
    have hbin : b ∈ (nbrsOf R.T v).erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    rw [hnb, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (Option.some_injective _),
      Finset.card_erase_of_mem hbin, Finset.card_erase_of_mem ha]
    have h4 : 4 ≤ (nbrsOf R.T v).card := hv_deg
    omega
  have hdeg_a : degOf T' (some a) = degOf R.T a := by
    unfold degOf
    have hnb : nbrsOf T' (some a) =
        insert none (((nbrsOf R.T a).erase v).image some) := by
      ext x
      cases x with
      | none =>
        simp only [mem_nbrsOf, Finset.mem_insert, true_or, iff_true]
        exact Or.inr (Or.inl rfl)
      | some u =>
        simp only [mem_nbrsOf, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
          reduceCtorEq, false_or, Option.some.injEq, exists_eq_right]
        show adj' (some a) (some u) ↔ u ≠ v ∧ R.T.Adj a u
        simp only [adj']
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨fun h => h2 (Or.inr ⟨h, Or.inl trivial⟩), h1⟩
        · rintro ⟨h1, h2⟩
          refine ⟨h2, ?_⟩
          rintro (⟨h, _⟩ | ⟨h, _⟩)
          · exact hav h
          · exact h1 h
    have hv_in : v ∈ nbrsOf R.T a := (mem_nbrsOf R.T a v).mpr hva.symm
    rw [hnb, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_erase_of_mem hv_in]
    have hpos : 1 ≤ (nbrsOf R.T a).card := Finset.card_pos.mpr ⟨v, hv_in⟩
    omega
  have hdeg_b : degOf T' (some b) = degOf R.T b := by
    unfold degOf
    have hnb : nbrsOf T' (some b) =
        insert none (((nbrsOf R.T b).erase v).image some) := by
      ext x
      cases x with
      | none =>
        simp only [mem_nbrsOf, Finset.mem_insert, true_or, iff_true]
        exact Or.inr (Or.inr rfl)
      | some u =>
        simp only [mem_nbrsOf, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
          reduceCtorEq, false_or, Option.some.injEq, exists_eq_right]
        show adj' (some b) (some u) ↔ u ≠ v ∧ R.T.Adj b u
        simp only [adj']
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨fun h => h2 (Or.inr ⟨h, Or.inr trivial⟩), h1⟩
        · rintro ⟨h1, h2⟩
          refine ⟨h2, ?_⟩
          rintro (⟨h, _⟩ | ⟨h, _⟩)
          · exact hbv h
          · exact h1 h
    have hv_in : v ∈ nbrsOf R.T b := (mem_nbrsOf R.T b v).mpr hvb.symm
    rw [hnb, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_erase_of_mem hv_in]
    have hpos : 1 ≤ (nbrsOf R.T b).card := Finset.card_pos.mpr ⟨v, hv_in⟩
    omega
  have hdeg_other : ∀ u : Fin R.m, u ≠ v → u ≠ a → u ≠ b → degOf T' (some u) = degOf R.T u := by
    intro u huv hua hub
    unfold degOf
    have hnb : nbrsOf T' (some u) = (nbrsOf R.T u).image some := by
      ext x
      cases x with
      | none =>
        simp only [mem_nbrsOf, Finset.mem_image, reduceCtorEq, and_false, exists_false, iff_false]
        show ¬ (u = v ∨ u = a ∨ u = b)
        tauto
      | some w =>
        simp only [mem_nbrsOf, Finset.mem_image, Option.some.injEq, exists_eq_right]
        show adj' (some u) (some w) ↔ R.T.Adj u w
        simp only [adj']
        constructor
        · exact fun h => h.1
        · intro h
          refine ⟨h, ?_⟩
          rintro (⟨h1, _⟩ | ⟨_, h2 | h2⟩)
          · exact huv h1
          · exact hua h2
          · exact hub h2
    rw [hnb, Finset.card_image_of_injective _ (Option.some_injective _)]
  have hdeg_all : ∀ u : Fin R.m, u ≠ v → degOf T' (some u) = degOf R.T u := by
    intro u huv
    by_cases hua : u = a
    · subst hua; exact hdeg_a
    · by_cases hub : u = b
      · subst hub; exact hdeg_b
      · exact hdeg_other u huv hua hub
  have hcardV' : Fintype.card (Option (Fin R.m)) = R.m + 1 := by simp
  have hT'card : (edgesOf T').card + 1 = Fintype.card (Option (Fin R.m)) := by
    have hsum' := sum_degOf_eq_twice_card_edgesOf T'
    have hsum := sum_degOf_eq_twice_card_edgesOf R.T
    have hsum_er : ∑ u ∈ Finset.univ.erase v, degOf T' (some u) =
        ∑ u ∈ Finset.univ.erase v, degOf R.T u :=
      Finset.sum_congr rfl fun u hu => hdeg_all u (Finset.mem_erase.mp hu).1
    have hsum_eq : ∑ x : Option (Fin R.m), degOf T' x = (∑ u : Fin R.m, degOf R.T u) + 2 := by
      rw [Fintype.sum_option, hdeg_none,
        ← Finset.add_sum_erase Finset.univ (fun u => degOf T' (some u)) (Finset.mem_univ v),
        ← Finset.add_sum_erase Finset.univ (fun u => degOf R.T u) (Finset.mem_univ v),
        hdeg_v, hsum_er]
      omega
    have hce := card_edgesOf_tree R.T R.isTree
    simp only [Fintype.card_fin] at hce
    omega
  have hT'tree : T'.IsTree := isTree_of_connected_and_card T' hT'conn hT'card
  let eqv : Option (Fin R.m) ≃ Fin (R.m + 1) := Fintype.equivFinOfCardEq hcardV'
  let pos' : Option (Fin R.m) → Pt := fun x => match x with | none => R.pos v | some u => R.pos u
  let termV : P ↪ Option (Fin R.m) := ⟨fun p => some (R.term p),
    fun _ _ h => R.term.injective (Option.some.inj h)⟩
  let R' := mkSteinerRep eqv T' hT'tree pos' termV (fun p => R.pos_term p)
  have hdeg_map : ∀ x : Option (Fin R.m), degOf R'.T (eqv x) = degOf T' x := fun x => degOf_map eqv T' x
  have hwt : repWeight R' = repWeight R := by
    let wt' : Sym2 (Option (Fin R.m)) → ℝ := Sym2.lift ⟨fun x y => dist (pos' x) (pos' y), fun _ _ => dist_comm _ _⟩
    let wt : Sym2 (Fin R.m) → ℝ := Sym2.lift ⟨fun x y => dist (R.pos x) (R.pos y), fun _ _ => dist_comm _ _⟩
    rw [repWeight_mkSteinerRep]
    unfold repWeight graphWeight
    let emb : Fin R.m ↪ Option (Fin R.m) := ⟨some, Option.some_injective _⟩
    let Skeep : Finset (Sym2 (Fin R.m)) := (edgesOf R.T).filter (fun e => e ≠ s(v, a) ∧ e ≠ s(v, b))
    have hT'_edges : edgesOf T' =
        {s(none, some v), s(none, some a), s(none, some b)} ∪ Skeep.map emb.sym2Map := by
      ext e
      simp only [mem_edgesOf, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_map, Skeep, Finset.mem_filter]
      induction e using Sym2.inductionOn with
      | _ x y =>
        cases x <;> cases y
        · simp only [SimpleGraph.mem_edgeSet, T', adj', Sym2.eq_iff, reduceCtorEq, false_and,
            and_false, or_self, false_or, false_iff, not_exists, not_and]
          intro s _ heq
          induction s using Sym2.inductionOn with
          | _ p q => simp [emb] at heq
        · rename_i u
          show adj' none (some u) ↔ _
          simp only [adj', emb, Sym2.eq_iff, reduceCtorEq, false_and, or_false, true_and,
            Option.some.injEq]
          constructor
          · rintro (rfl | rfl | rfl) <;> simp
          · rintro ((h | h | h) | ⟨s, _, heq⟩)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
            · induction s using Sym2.inductionOn with
              | _ p q => simp at heq
        · rename_i u
          show adj' (some u) none ↔ _
          simp only [adj', emb, Sym2.eq_iff, reduceCtorEq, false_and, and_true, false_or,
            Option.some.injEq]
          constructor
          · rintro (rfl | rfl | rfl) <;> simp
          · rintro ((h | h | h) | ⟨s, _, heq⟩)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
            · induction s using Sym2.inductionOn with
              | _ p q => simp at heq
        · rename_i u w
          show adj' (some u) (some w) ↔ _
          simp only [adj', emb, Sym2.eq_iff, reduceCtorEq, false_and, and_false, or_self, false_or]
          constructor
          · intro ⟨hadj, hnot⟩
            refine ⟨s(u, w), ⟨hadj, ?_, ?_⟩, rfl⟩
            · intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hnot (Or.inl ⟨rfl, Or.inl rfl⟩)
              · exact hnot (Or.inr ⟨rfl, Or.inl rfl⟩)
            · intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hnot (Or.inl ⟨rfl, Or.inr rfl⟩)
              · exact hnot (Or.inr ⟨rfl, Or.inr rfl⟩)
          · rintro ⟨s, ⟨hs, h1, h2⟩, heq⟩
            induction s using Sym2.inductionOn with
            | _ x₁ y₁ =>
              change s(some x₁, some y₁) = s(some u, some w) at heq
              have hxy : s(x₁, y₁) = s(u, w) := by
                rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
                · rw [Option.some.inj hx, Option.some.inj hy]
                · rw [Option.some.inj hx, Option.some.inj hy, Sym2.eq_swap]
              rw [hxy] at hs h1 h2
              refine ⟨hs, ?_⟩
              rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
              · exact h1 rfl
              · exact h2 rfl
              · exact h1 (by simp [Sym2.eq_swap])
              · exact h2 (by simp [Sym2.eq_swap])
    have hdisj : Disjoint ({s(none, some v), s(none, some a), s(none, some b)} : Finset (Sym2 (Option (Fin R.m))))
        (Skeep.map emb.sym2Map) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp h2
      induction s using Sym2.inductionOn with
      | _ x y => simp [emb] at h1
    have h3sum : ∑ e ∈ ({s(none, some v), s(none, some a), s(none, some b)} : Finset (Sym2 (Option (Fin R.m)))), wt' e =
        dist (R.pos v) (R.pos a) + dist (R.pos v) (R.pos b) := by
      rw [Finset.sum_insert, Finset.sum_pair]
      · simp [wt', pos', dist_self]
      · intro h
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hab (Option.some.inj h2)
        · cases h1
      · simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, reduceCtorEq,
          false_and, or_false, true_and, Option.some.injEq, not_or]
        exact ⟨hav.symm, hbv.symm⟩
    have hkeep_sum : ∑ e ∈ Skeep.map emb.sym2Map, wt' e = ∑ e ∈ Skeep, wt e := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun s _ => ?_
      induction s using Sym2.inductionOn with | _ x y => rfl
    have hR_edges : edgesOf R.T = insert s(v, a) (insert s(v, b) Skeep) := by
      ext e
      simp only [Finset.mem_insert, Skeep, Finset.mem_filter]
      constructor
      · intro he
        by_cases h1 : e = s(v, a)
        · exact Or.inl h1
        · by_cases h2 : e = s(v, b)
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨he, h1, h2⟩)
      · rintro (rfl | rfl | ⟨he, _, _⟩)
        · exact (mem_edgesOf R.T _).mpr hva
        · exact (mem_edgesOf R.T _).mpr hvb
        · exact he
    have hne_ab : s(v, a) ≠ s(v, b) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hab h2
      · exact hbv h1.symm
    change ∑ e ∈ edgesOf T', wt' e = ∑ e ∈ edgesOf R.T, wt e
    rw [hT'_edges, Finset.sum_union hdisj, h3sum, hkeep_sum, hR_edges,
      Finset.sum_insert, Finset.sum_insert]
    · simp only [wt, Sym2.lift_mk]; ring
    · simp [Skeep]
    · simp [Skeep, hne_ab]
  refine ⟨R', hwt, ?_, ?_, ?_⟩
  · intro p
    have hp_eq : R'.term p = eqv (some (R.term p)) := rfl
    rw [hp_eq, hdeg_map, hdeg_all (R.term p) (hv_nonterm p)]
    exact hterm p
  · intro i hi
    obtain ⟨x, rfl⟩ := eqv.surjective i
    rw [hdeg_map]
    cases x with
    | none => omega
    | some u =>
      by_cases huv : u = v
      · subst huv; omega
      · rw [hdeg_all u huv]
        exact hnonterm u fun p h => hi p (by change eqv (some (R.term p)) = eqv (some u); rw [h])
  · rw [excessDeg_mkSteinerRep]
    let NT := Finset.univ.filter (fun u : Fin R.m => ∀ p : P, R.term p ≠ u)
    let NT' := Finset.univ.filter (fun x : Option (Fin R.m) => ∀ p : P, termV p ≠ x)
    have hNT' : NT' = insert none (NT.image some) := by
      ext x
      simp only [NT', NT, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_image]
      cases x with
      | none =>
        constructor
        · intro _; exact Or.inl rfl
        · intro _ p h; cases h
      | some u =>
        constructor
        · intro h
          right
          exact ⟨u, fun p hp => h p (congrArg some hp), rfl⟩
        · rintro (h | ⟨w, hw, heq⟩)
          · cases h
          · cases heq
            intro p hp
            exact hw p (Option.some.inj hp)
    have hnot_none : (none : Option (Fin R.m)) ∉ NT.image some := by simp
    have hsum' : ∑ x ∈ NT', (degOf T' x - 3) = ∑ u ∈ NT, (degOf T' (some u) - 3) := by
      rw [hNT', Finset.sum_insert hnot_none, hdeg_none, Nat.sub_self, zero_add,
        Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    have hv_in : v ∈ NT := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_nonterm⟩
    have hsum_er : ∑ u ∈ NT.erase v, (degOf T' (some u) - 3) =
        ∑ u ∈ NT.erase v, (degOf R.T u - 3) :=
      Finset.sum_congr rfl fun u hu => by rw [hdeg_all u (Finset.mem_erase.mp hu).1]
    have hR : excessDeg R = ∑ u ∈ NT, (degOf R.T u - 3) :=
      Finset.sum_congr (by ext x; simp [NT]) (fun _ _ => rfl)
    rw [hR]
    refine lt_of_eq_of_lt (Finset.sum_congr (s₂ := NT') (by ext x; simp [NT']) (fun _ _ => rfl)) ?_
    rw [hsum',
      ← Finset.add_sum_erase NT (fun u => degOf T' (some u) - 3) hv_in, hdeg_v, hsum_er,
      ← Finset.add_sum_erase NT (fun u => degOf R.T u - 3) hv_in]
    omega

private lemma rep_make_cubic {P : Finset Pt} (R : SteinerRep P)
    (hterm : ∀ p : P, degOf R.T (R.term p) = 1)
    (hnonterm : ∀ v : Fin R.m, (∀ p : P, R.term p ≠ v) → 3 ≤ degOf R.T v) :
    ∃ R' : SteinerRep P,
      repWeight R' = repWeight R ∧
      (∀ p : P, degOf R'.T (R'.term p) = 1) ∧
      (∀ v : Fin R'.m, (∀ p : P, R'.term p ≠ v) → degOf R'.T v = 3) := by
  suffices ∀ k : ℕ, ∀ R : SteinerRep P,
      (∀ p : P, degOf R.T (R.term p) = 1) →
      (∀ v : Fin R.m, (∀ p : P, R.term p ≠ v) → 3 ≤ degOf R.T v) →
      excessDeg R ≤ k →
      ∃ R' : SteinerRep P,
        repWeight R' = repWeight R ∧
        (∀ p : P, degOf R'.T (R'.term p) = 1) ∧
        (∀ v : Fin R'.m, (∀ p : P, R'.term p ≠ v) → degOf R'.T v = 3) from
    this (excessDeg R) R hterm hnonterm le_rfl
  intro k
  induction k with
  | zero =>
    intro R ht hn hex
    refine ⟨R, rfl, ht, fun v hv => ?_⟩
    have hge := hn v hv
    have hv_in : v ∈ Finset.univ.filter (fun u : Fin R.m => ∀ p : P, R.term p ≠ u) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
    have hle : degOf R.T v - 3 ≤ excessDeg R :=
      Finset.single_le_sum (f := fun u => degOf R.T u - 3) (fun _ _ => Nat.zero_le _) hv_in
    omega
  | succ k ih =>
    intro R ht hn hex
    by_cases h3 : ∀ v : Fin R.m, (∀ p : P, R.term p ≠ v) → degOf R.T v = 3
    · exact ⟨R, rfl, ht, h3⟩
    push Not at h3
    obtain ⟨v, hv_nt, hv_ne3⟩ := h3
    have hv_ge4 : 4 ≤ degOf R.T v := by have := hn v hv_nt; omega
    obtain ⟨R₁, hw₁, ht₁, hn₁, hex₁⟩ := rep_split_deg4 R ht hn v hv_nt hv_ge4
    obtain ⟨R', hw', ht', h3'⟩ := ih R₁ ht₁ hn₁ (by omega)
    exact ⟨R', hw'.trans hw₁, ht', h3'⟩

private abbrev BinV (n : ℕ) := Fin n ⊕ Fin (n - 2)

private def IsFullBin (n : ℕ) (τ : SimpleGraph (BinV n)) : Prop :=
  τ.IsTree ∧ (∀ i : Fin n, degOf τ (.inl i) = 1) ∧ (∀ j : Fin (n - 2), degOf τ (.inr j) = 3)

private noncomputable def binWeight {n : ℕ} (p : Fin n → Pt)
    (τ : SimpleGraph (BinV n)) (s : Fin (n - 2) → Pt) : ℝ :=
  graphWeight τ (Sum.elim p s)

private lemma cubic_to_fullBin {P : Finset Pt} (_hP : 2 ≤ P.card) (R : SteinerRep P)
    (hterm : ∀ p : P, degOf R.T (R.term p) = 1)
    (hnonterm : ∀ v : Fin R.m, (∀ p : P, R.term p ≠ v) → degOf R.T v = 3)
    (eP : Fin P.card ≃ P) :
    ∃ (τ : SimpleGraph (BinV P.card)) (s : Fin (P.card - 2) → Pt),
      IsFullBin P.card τ ∧ binWeight (fun i => (eP i).1) τ s = repWeight R := by
  let TermSet : Finset (Fin R.m) := Finset.univ.image R.term
  let NonTermSet : Finset (Fin R.m) := Finset.univ.filter (fun v => ∀ p : P, R.term p ≠ v)
  have hdisj : Disjoint TermSet NonTermSet := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h1
    exact (Finset.mem_filter.mp h2).2 p rfl
  have hunion : TermSet ∪ NonTermSet = Finset.univ := by
    ext v
    simp only [Finset.mem_union, TermSet, NonTermSet, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter, iff_true]
    by_cases h : ∃ p : P, R.term p = v
    · exact Or.inl h
    · push Not at h; exact Or.inr h
  have hTcard : TermSet.card = P.card := by
    rw [Finset.card_image_of_injective _ R.term.injective, Finset.card_univ, Fintype.card_coe]
  have hNTcard : NonTermSet.card = P.card - 2 := by
    have hsum := sum_degOf_eq_twice_card_edgesOf R.T
    have hce := card_edgesOf_tree R.T R.isTree
    simp only [Fintype.card_fin] at hce
    have hsplit : ∑ v : Fin R.m, degOf R.T v =
        (∑ v ∈ TermSet, degOf R.T v) + (∑ v ∈ NonTermSet, degOf R.T v) := by
      rw [← Finset.sum_union hdisj, hunion]
    have hs1 : ∑ v ∈ TermSet, degOf R.T v = TermSet.card := by
      have : ∀ v ∈ TermSet, degOf R.T v = 1 := by
        intro v hv; obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv; exact hterm p
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
    have hs2 : ∑ v ∈ NonTermSet, degOf R.T v = 3 * NonTermSet.card := by
      have : ∀ v ∈ NonTermSet, degOf R.T v = 3 := fun v hv => hnonterm v (Finset.mem_filter.mp hv).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
    have hm_eq : TermSet.card + NonTermSet.card = R.m := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  let eNT : Fin (P.card - 2) ≃ NonTermSet :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hNTcard])).symm
  let eqvFun : BinV P.card → Fin R.m := Sum.elim (fun i => R.term (eP i)) (fun j => (eNT j).1)
  have heqv_bij : Function.Bijective eqvFun := by
    constructor
    · intro x y h
      cases x with
      | inl i₁ =>
        cases y with
        | inl i₂ => exact congrArg Sum.inl (eP.injective (R.term.injective h))
        | inr j₂ => exact ((Finset.mem_filter.mp (eNT j₂).2).2 (eP i₁) h).elim
      | inr j₁ =>
        cases y with
        | inl i₂ => exact ((Finset.mem_filter.mp (eNT j₁).2).2 (eP i₂) h.symm).elim
        | inr j₂ => exact congrArg Sum.inr (eNT.injective (Subtype.ext h))
    · intro v
      by_cases h : ∃ p : P, R.term p = v
      · obtain ⟨p, rfl⟩ := h
        exact ⟨.inl (eP.symm p), by simp [eqvFun]⟩
      · push Not at h
        have hv : v ∈ NonTermSet := Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩
        exact ⟨.inr (eNT.symm ⟨v, hv⟩), by simp [eqvFun]⟩
  let eqv : BinV P.card ≃ Fin R.m := Equiv.ofBijective eqvFun heqv_bij
  let τ : SimpleGraph (BinV P.card) := R.T.map eqv.symm.toEmbedding
  have hτ_tree : τ.IsTree := isTree_map_equiv eqv.symm R.T R.isTree
  have hdeg_τ : ∀ x : BinV P.card, degOf τ x = degOf R.T (eqv x) := fun x => by
    have h := degOf_map eqv.symm R.T (eqv x)
    simpa [τ, eqv.symm_apply_apply] using h
  refine ⟨τ, fun j => R.pos (eNT j).1, ⟨hτ_tree, fun i => ?_, fun j => ?_⟩, ?_⟩
  · rw [hdeg_τ]; exact hterm (eP i)
  · rw [hdeg_τ]; exact hnonterm (eNT j).1 (Finset.mem_filter.mp (eNT j).2).2
  · unfold binWeight repWeight
    have hpos_eq : (Sum.elim (fun i => (eP i).1) (fun j => R.pos (eNT j).1) : BinV P.card → Pt) =
        fun x => R.pos (eqv.symm.symm x) := by
      funext x
      change Sum.elim (fun i => (eP i).1) (fun j => R.pos (eNT j).1) x = R.pos (eqv x)
      cases x with
      | inl i => exact (R.pos_term (eP i)).symm
      | inr j => rfl
    rw [hpos_eq]
    exact graphWeight_map_equiv eqv.symm R.T R.pos


private lemma pt_inner_eq (u v : Pt) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

/- Section 4: Coercivity, Global Minimization, Perturbation, NNI Swap, Zero-Edge Elimination -/

private lemma dist_le_walk_edges_sum {V : Type*} (G : SimpleGraph V) (pos : V → Pt)
    {u v : V} (q : G.Walk u v) :
    dist (pos u) (pos v) ≤ (q.edges.map (edgeWt pos)).sum := by
  induction q with
  | nil => simp
  | @cons a b c hab rest ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons]
    have hstep : edgeWt pos s(a, b) = dist (pos a) (pos b) := rfl
    rw [hstep]
    exact (dist_triangle (pos a) (pos b) (pos c)).trans (by linarith)

private lemma dist_le_graphWeight_of_path {V : Type*} [Fintype V] (G : SimpleGraph V) (pos : V → Pt)
    {u v : V} (q : G.Walk u v) (hq : q.IsPath) :
    dist (pos u) (pos v) ≤ graphWeight G pos := by
  refine (dist_le_walk_edges_sum G pos q).trans ?_
  have hnodup : q.edges.Nodup := hq.edges_nodup
  rw [← List.sum_toFinset _ hnodup]
  unfold graphWeight
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he
    rw [List.mem_toFinset] at he
    exact (mem_edgesOf G e).mpr (SimpleGraph.Walk.edges_subset_edgeSet q he)
  · intro e _ _; exact edgeWt_nonneg pos e

private lemma dist_le_graphWeight_of_connected {V : Type*} [Fintype V] (G : SimpleGraph V) (pos : V → Pt)
    (hG : G.Connected) (u v : V) :
    dist (pos u) (pos v) ≤ graphWeight G pos := by
  obtain ⟨w⟩ := hG u v
  exact dist_le_graphWeight_of_path G pos w.toPath.1 w.toPath.2

private lemma continuous_binWeight {n : ℕ} (p : Fin n → Pt) (τ : SimpleGraph (BinV n)) :
    Continuous (fun s : Fin (n - 2) → Pt => binWeight p τ s) := by
  unfold binWeight graphWeight
  refine continuous_finsetSum _ fun e _ => ?_
  induction e using Sym2.inductionOn with
  | _ u v =>
    change Continuous (fun s : Fin (n - 2) → Pt => dist (Sum.elim p s u) (Sum.elim p s v))
    have hc : ∀ x : BinV n, Continuous (fun s : Fin (n - 2) → Pt => Sum.elim p s x) := fun x => by
      cases x with
      | inl i => exact continuous_const
      | inr j => exact continuous_apply j
    exact (hc u).dist (hc v)

private lemma exists_min_for_fixed_tree {n : ℕ} (hn : 3 ≤ n) (p : Fin n → Pt)
    (τ : SimpleGraph (BinV n)) (hconn : τ.Connected) :
    ∃ s₀ : Fin (n - 2) → Pt, ∀ s : Fin (n - 2) → Pt, binWeight p τ s₀ ≤ binWeight p τ s := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let s_init : Fin (n - 2) → Pt := fun _ => p i₀
  let M : ℝ := binWeight p τ s_init
  have hM : 0 ≤ M := Finset.sum_nonneg (s := edgesOf τ) fun e _ => edgeWt_nonneg (Sum.elim p s_init) e
  let K : Set (Fin (n - 2) → Pt) := Set.univ.pi (fun _ => Metric.closedBall (p i₀) M)
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ => isCompact_closedBall (p i₀) M
  have hK_ne : K.Nonempty := ⟨s_init, fun j _ => by simp [s_init, Metric.mem_closedBall, hM]⟩
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ :=
    hK_comp.exists_isMinOn hK_ne (continuous_binWeight p τ).continuousOn
  refine ⟨s₀, fun s => ?_⟩
  by_cases hs : s ∈ K
  · exact hs₀_min hs
  · simp only [K, Set.mem_univ_pi, Metric.mem_closedBall, not_forall, not_le] at hs
    obtain ⟨j, hj⟩ := hs
    have hle1 : binWeight p τ s₀ ≤ M :=
      hs₀_min (show s_init ∈ K from fun _ _ => by simp [s_init, Metric.mem_closedBall, hM])
    have hle2 : dist (s j) (p i₀) ≤ binWeight p τ s := by
      rw [dist_comm]
      exact dist_le_graphWeight_of_connected τ (Sum.elim p s) hconn (.inl i₀) (.inr j)
    linarith

private lemma exists_global_min_fullBin {n : ℕ} (hn : 3 ≤ n) (p : Fin n → Pt)
    (hex : ∃ τ₀ : SimpleGraph (BinV n), IsFullBin n τ₀) :
    ∃ (τ_opt : SimpleGraph (BinV n)) (s_opt : Fin (n - 2) → Pt),
      IsFullBin n τ_opt ∧ ∀ τ s, IsFullBin n τ → binWeight p τ_opt s_opt ≤ binWeight p τ s := by
  let S : Finset (SimpleGraph (BinV n)) := Finset.univ.filter (fun τ => IsFullBin n τ)
  obtain ⟨τ₀, hτ₀⟩ := hex
  have hS_ne : S.Nonempty := ⟨τ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ τ₀, hτ₀⟩⟩
  let sMin (τ : SimpleGraph (BinV n)) : Fin (n - 2) → Pt :=
    if h : τ.Connected then (exists_min_for_fixed_tree hn p τ h).choose else fun _ => 0
  have hsMin : ∀ τ, τ.Connected → ∀ s, binWeight p τ (sMin τ) ≤ binWeight p τ s := by
    intro τ hconn s
    simp only [sMin, dif_pos hconn]
    exact (exists_min_for_fixed_tree hn p τ hconn).choose_spec s
  obtain ⟨τ_opt, hτ_mem, hτ_min⟩ := Finset.exists_min_image S (fun τ => binWeight p τ (sMin τ)) hS_ne
  have hτ_opt : IsFullBin n τ_opt := (Finset.mem_filter.mp hτ_mem).2
  refine ⟨τ_opt, sMin τ_opt, hτ_opt, fun τ s hτ => ?_⟩
  have h1 : binWeight p τ_opt (sMin τ_opt) ≤ binWeight p τ (sMin τ) :=
    hτ_min τ (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hτ⟩)
  exact h1.trans (hsMin τ hτ.1.connected s)

private lemma fullBin_no_term_adj {n : ℕ} (hn : 3 ≤ n) {τ : SimpleGraph (BinV n)}
    (hτ : IsFullBin n τ) (i₁ i₂ : Fin n) : ¬ τ.Adj (.inl i₁) (.inl i₂) := by
  intro hadj
  have hne : i₁ ≠ i₂ := fun h => τ.ne_of_adj hadj (by rw [h])
  have hnb1 : nbrsOf τ (.inl i₁) = {.inl i₂} := by
    have hcard : (nbrsOf τ (.inl i₁)).card = 1 := hτ.2.1 i₁
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
    have hmem : (Sum.inl i₂ : BinV n) ∈ ({u} : Finset (BinV n)) :=
      hu ▸ (mem_nbrsOf τ (.inl i₁) (.inl i₂)).mpr hadj
    rw [← Finset.mem_singleton.mp hmem] at hu
    exact hu
  have hnb2 : nbrsOf τ (.inl i₂) = {.inl i₁} := by
    have hcard : (nbrsOf τ (.inl i₂)).card = 1 := hτ.2.1 i₂
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
    have hmem : (Sum.inl i₁ : BinV n) ∈ ({u} : Finset (BinV n)) :=
      hu ▸ (mem_nbrsOf τ (.inl i₂) (.inl i₁)).mpr hadj.symm
    rw [← Finset.mem_singleton.mp hmem] at hu
    exact hu
  let j₀ : Fin (n - 2) := ⟨0, by omega⟩
  obtain ⟨w⟩ := hτ.1.connected (.inl i₁) (.inr j₀)
  have hstay : ∀ {x y : BinV n} (q : τ.Walk x y),
      (x = .inl i₁ ∨ x = .inl i₂) → (y = .inl i₁ ∨ y = .inl i₂) := by
    intro x y q
    induction q with
    | nil => exact id
    | @cons a b c hab _ ih =>
      intro ha
      apply ih
      rcases ha with rfl | rfl
      · right
        exact Finset.mem_singleton.mp (hnb1 ▸ (mem_nbrsOf τ (.inl i₁) b).mpr hab)
      · left
        exact Finset.mem_singleton.mp (hnb2 ▸ (mem_nbrsOf τ (.inl i₂) b).mpr hab)
  rcases hstay w (Or.inl rfl) with h | h <;> cases h

private lemma fullBin_is_inr_of_deg_ge_two {n : ℕ} {τ : SimpleGraph (BinV n)}
    (hτ : IsFullBin n τ) {u : BinV n} (hdeg : 2 ≤ degOf τ u) :
    ∃ j : Fin (n - 2), u = .inr j := by
  cases u with
  | inl i => have := hτ.2.1 i; omega
  | inr j => exact ⟨j, rfl⟩

/- Zero-calculus algebraic perturbation inequality -/

private lemma norm_perturb_le (v w : Pt) (hv : v ≠ 0) (t : ℝ) (ht : 0 ≤ t) (htw : t * ‖w‖ ≤ ‖v‖) :
    ‖v - t • w‖ ≤ ‖v‖ - t * (inner ℝ v w / ‖v‖) + t ^ 2 * ‖w‖ ^ 2 / ‖v‖ := by
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnw : 0 ≤ ‖w‖ := norm_nonneg w
  have hcs : inner ℝ v w ≤ ‖v‖ * ‖w‖ := by
    have := abs_real_inner_le_norm v w
    linarith [le_abs_self (inner ℝ v w)]
  let α : ℝ := t * (inner ℝ v w / ‖v‖)
  let β : ℝ := t ^ 2 * ‖w‖ ^ 2 / ‖v‖
  have hβ : 0 ≤ β := div_nonneg (mul_nonneg (sq_nonneg t) (sq_nonneg ‖w‖)) hnv.le
  have hα : α ≤ ‖v‖ := by
    dsimp only [α]
    rw [mul_div_assoc', div_le_iff₀ hnv]
    have h1 : t * inner ℝ v w ≤ t * (‖v‖ * ‖w‖) := mul_le_mul_of_nonneg_left hcs ht
    nlinarith
  have hrhs : 0 ≤ ‖v‖ - α + β := by linarith
  have hexp : ‖v - t • w‖ ^ 2 = ‖v‖ ^ 2 - 2 * t * inner ℝ v w + t ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht]
    ring
  have hsq : ‖v - t • w‖ ^ 2 ≤ (‖v‖ - α + β) ^ 2 := by
    have hna : ‖v‖ * α = t * inner ℝ v w := by
      dsimp only [α]; field_simp [hnv.ne']
    have hnb : ‖v‖ * β = t ^ 2 * ‖w‖ ^ 2 := by
      dsimp only [β]; field_simp [hnv.ne']
    have hdiff : (‖v‖ - α + β) ^ 2 - ‖v - t • w‖ ^ 2 = ‖v‖ * β + (α - β) ^ 2 := by
      rw [hexp]
      nlinarith [hna, hnb]
    nlinarith [mul_nonneg hnv.le hβ, sq_nonneg (α - β)]
  nlinarith [norm_nonneg (v - t • w), hrhs, hsq]

private lemma binWeight_update_single {n : ℕ} (p : Fin n → Pt)
    (τ : SimpleGraph (BinV n)) (s : Fin (n - 2) → Pt)
    (j : Fin (n - 2)) (u₁ u₂ u₃ : BinV n)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hnb : nbrsOf τ (.inr j) = {u₁, u₂, u₃}) (x' : Pt) :
    let pos := Sum.elim p s
    binWeight p τ (Function.update s j x') - binWeight p τ s =
      (dist (pos u₁) x' - dist (pos u₁) (s j)) +
      (dist (pos u₂) x' - dist (pos u₂) (s j)) +
      (dist (pos u₃) x' - dist (pos u₃) (s j)) := by
  intro pos
  let s' := Function.update s j x'
  let pos' := Sum.elim p s'
  have hne_u : ∀ u ∈ ({u₁, u₂, u₃} : Finset (BinV n)), u ≠ .inr j := fun u hu h => by
    have hadj : τ.Adj (.inr j) u := (mem_nbrsOf τ (.inr j) u).mp (hnb ▸ hu)
    exact τ.ne_of_adj hadj h.symm
  have hpos_ne : ∀ u : BinV n, u ≠ .inr j → pos' u = pos u := fun u hu => by
    cases u with
    | inl i => rfl
    | inr k =>
      have hkj : k ≠ j := fun h => hu (congrArg Sum.inr h)
      dsimp only [pos', pos, s']
      exact Function.update_of_ne hkj x' s
  have hpos_j : pos' (.inr j) = x' := by
    dsimp only [pos', s']
    exact Function.update_self j x' s
  have hpos_j0 : pos (.inr j) = s j := rfl
  let I := (edgesOf τ).filter (fun e => (.inr j : BinV n) ∈ e)
  let O := (edgesOf τ).filter (fun e => ¬ ((.inr j : BinV n) ∈ e))
  have hI_eq : I = {s(.inr j, u₁), s(.inr j, u₂), s(.inr j, u₃)} := by
    ext e
    simp only [I, Finset.mem_filter, mem_edgesOf, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨he, hmem⟩
      obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hmem
      have hu : u ∈ ({u₁, u₂, u₃} : Finset (BinV n)) := hnb ▸ (mem_nbrsOf τ (.inr j) u).mpr he
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨(mem_nbrsOf τ (.inr j) u₁).mp (hnb ▸ by simp), by simp⟩
      · exact ⟨(mem_nbrsOf τ (.inr j) u₂).mp (hnb ▸ by simp), by simp⟩
      · exact ⟨(mem_nbrsOf τ (.inr j) u₃).mp (hnb ▸ by simp), by simp⟩
  have hO_eq : ∑ e ∈ O, edgeWt pos' e = ∑ e ∈ O, edgeWt pos e := by
    refine Finset.sum_congr rfl fun e he => ?_
    have hnot : ¬ ((.inr j : BinV n) ∈ e) := (Finset.mem_filter.mp he).2
    induction e using Sym2.inductionOn with
    | _ a b =>
      have ha : a ≠ .inr j := fun h => hnot (by simp [h])
      have hb : b ≠ .inr j := fun h => hnot (by simp [h])
      change dist (pos' a) (pos' b) = dist (pos a) (pos b)
      rw [hpos_ne a ha, hpos_ne b hb]
  have hs1 : binWeight p τ s' = (∑ e ∈ I, edgeWt pos' e) + (∑ e ∈ O, edgeWt pos' e) :=
    (Finset.sum_filter_add_sum_filter_not (edgesOf τ) (fun e => (.inr j : BinV n) ∈ e) (edgeWt pos')).symm
  have hs0 : binWeight p τ s = (∑ e ∈ I, edgeWt pos e) + (∑ e ∈ O, edgeWt pos e) :=
    (Finset.sum_filter_add_sum_filter_not (edgesOf τ) (fun e => (.inr j : BinV n) ∈ e) (edgeWt pos)).symm
  have hpair_ne : ∀ {a b : BinV n}, a ≠ b → a ≠ .inr j → b ≠ .inr j →
      s((.inr j : BinV n), a) ≠ s(.inr j, b) := fun hab _ hb h => by
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hab h2
    · exact hb h1.symm
  have hu1_ne : u₁ ≠ .inr j := hne_u u₁ (by simp)
  have hu2_ne : u₂ ≠ .inr j := hne_u u₂ (by simp)
  have hu3_ne : u₃ ≠ .inr j := hne_u u₃ (by simp)
  have he12 : s((.inr j : BinV n), u₁) ≠ s(.inr j, u₂) := hpair_ne h12 hu1_ne hu2_ne
  have he13 : s((.inr j : BinV n), u₁) ≠ s(.inr j, u₃) := hpair_ne h13 hu1_ne hu3_ne
  have he23 : s((.inr j : BinV n), u₂) ≠ s(.inr j, u₃) := hpair_ne h23 hu2_ne hu3_ne
  have hsum_I : ∀ f : BinV n → Pt,
      ∑ e ∈ I, edgeWt f e =
        dist (f (.inr j)) (f u₁) + dist (f (.inr j)) (f u₂) + dist (f (.inr j)) (f u₃) := fun f => by
    rw [hI_eq, Finset.sum_insert (by simp [he12, he13]), Finset.sum_pair he23]
    change dist (f (.inr j)) (f u₁) + (dist (f (.inr j)) (f u₂) + dist (f (.inr j)) (f u₃)) = _
    ring
  rw [hs1, hs0, hO_eq, hsum_I pos', hsum_I pos, hpos_j, hpos_j0,
    hpos_ne u₁ hu1_ne, hpos_ne u₂ hu2_ne, hpos_ne u₃ hu3_ne,
    dist_comm x' (pos u₁), dist_comm x' (pos u₂), dist_comm x' (pos u₃),
    dist_comm (s j) (pos u₁), dist_comm (s j) (pos u₂), dist_comm (s j) (pos u₃)]
  ring

private lemma global_min_stationarity {n : ℕ} (p : Fin n → Pt)
    (τ : SimpleGraph (BinV n)) (s : Fin (n - 2) → Pt)
    (hτ : IsFullBin n τ)
    (hmin : ∀ τ' s', IsFullBin n τ' → binWeight p τ s ≤ binWeight p τ' s')
    (j : Fin (n - 2)) (u₁ u₂ u₃ : BinV n)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hnb : nbrsOf τ (.inr j) = {u₁, u₂, u₃})
    (hv1 : Sum.elim p s u₁ - s j ≠ 0)
    (hv2 : Sum.elim p s u₂ - s j ≠ 0)
    (hv3 : Sum.elim p s u₃ - s j ≠ 0) :
    let v₁ := Sum.elim p s u₁ - s j
    let v₂ := Sum.elim p s u₂ - s j
    let v₃ := Sum.elim p s u₃ - s j
    (‖v₁‖⁻¹ • v₁) + (‖v₂‖⁻¹ • v₂) + (‖v₃‖⁻¹ • v₃) = 0 := by
  intro v₁ v₂ v₃
  let e₁ := ‖v₁‖⁻¹ • v₁
  let e₂ := ‖v₂‖⁻¹ • v₂
  let e₃ := ‖v₃‖⁻¹ • v₃
  let w := e₁ + e₂ + e₃
  by_contra hw0
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hn1 : 0 < ‖v₁‖ := norm_pos_iff.mpr hv1
  have hn2 : 0 < ‖v₂‖ := norm_pos_iff.mpr hv2
  have hn3 : 0 < ‖v₃‖ := norm_pos_iff.mpr hv3
  let m₀ : ℝ := min ‖v₁‖ (min ‖v₂‖ ‖v₃‖)
  have hm₀ : 0 < m₀ := lt_min hn1 (lt_min hn2 hn3)
  have hm1 : m₀ ≤ ‖v₁‖ := min_le_left _ _
  have hm2 : m₀ ≤ ‖v₂‖ := (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : m₀ ≤ ‖v₃‖ := (min_le_right _ _).trans (min_le_right _ _)
  let t : ℝ := min (m₀ / (2 * ‖w‖)) (m₀ / 6)
  have ht : 0 < t := lt_min (div_pos hm₀ (by positivity)) (by linarith)
  have htw1 : t * ‖w‖ ≤ ‖v₁‖ := by
    have h1 : t * ‖w‖ ≤ m₀ / 2 := by
      have := mul_le_mul_of_nonneg_right (min_le_left (m₀ / (2 * ‖w‖)) (m₀ / 6)) hnw.le
      calc t * ‖w‖ ≤ m₀ / (2 * ‖w‖) * ‖w‖ := this
        _ = m₀ / 2 := by field_simp [hnw.ne']
    linarith
  have htw2 : t * ‖w‖ ≤ ‖v₂‖ := by
    have h1 : t * ‖w‖ ≤ m₀ / 2 := by
      have := mul_le_mul_of_nonneg_right (min_le_left (m₀ / (2 * ‖w‖)) (m₀ / 6)) hnw.le
      calc t * ‖w‖ ≤ m₀ / (2 * ‖w‖) * ‖w‖ := this
        _ = m₀ / 2 := by field_simp [hnw.ne']
    linarith
  have htw3 : t * ‖w‖ ≤ ‖v₃‖ := by
    have h1 : t * ‖w‖ ≤ m₀ / 2 := by
      have := mul_le_mul_of_nonneg_right (min_le_left (m₀ / (2 * ‖w‖)) (m₀ / 6)) hnw.le
      calc t * ‖w‖ ≤ m₀ / (2 * ‖w‖) * ‖w‖ := this
        _ = m₀ / 2 := by field_simp [hnw.ne']
    linarith
  have hp1 := norm_perturb_le v₁ w hv1 t ht.le htw1
  have hp2 := norm_perturb_le v₂ w hv2 t ht.le htw2
  have hp3 := norm_perturb_le v₃ w hv3 t ht.le htw3
  have hd_eq : ∀ u : BinV n, dist (Sum.elim p s u) (s j + t • w) = ‖(Sum.elim p s u - s j) - t • w‖ :=
    fun u => by rw [dist_eq_norm, sub_add_eq_sub_sub]
  have hd0_eq : ∀ u : BinV n, dist (Sum.elim p s u) (s j) = ‖Sum.elim p s u - s j‖ :=
    fun u => dist_eq_norm _ _
  have hupd := binWeight_update_single p τ s j u₁ u₂ u₃ h12 h13 h23 hnb (s j + t • w)
  have hge : 0 ≤ binWeight p τ (Function.update s j (s j + t • w)) - binWeight p τ s :=
    sub_nonneg.mpr (hmin τ (Function.update s j (s j + t • w)) hτ)
  have hin1 : inner ℝ v₁ w / ‖v₁‖ = inner ℝ e₁ w := by
    simp [e₁, inner_smul_left, div_eq_inv_mul]
  have hin2 : inner ℝ v₂ w / ‖v₂‖ = inner ℝ e₂ w := by
    simp [e₂, inner_smul_left, div_eq_inv_mul]
  have hin3 : inner ℝ v₃ w / ‖v₃‖ = inner ℝ e₃ w := by
    simp [e₃, inner_smul_left, div_eq_inv_mul]
  have hsum_in : inner ℝ e₁ w + inner ℝ e₂ w + inner ℝ e₃ w = ‖w‖ ^ 2 := by
    rw [← inner_add_left, ← inner_add_left, real_inner_self_eq_norm_sq]
  have hq1 : t ^ 2 * ‖w‖ ^ 2 / ‖v₁‖ ≤ t ^ 2 * ‖w‖ ^ 2 / m₀ :=
    div_le_div_of_nonneg_left (by positivity) hm₀ hm1
  have hq2 : t ^ 2 * ‖w‖ ^ 2 / ‖v₂‖ ≤ t ^ 2 * ‖w‖ ^ 2 / m₀ :=
    div_le_div_of_nonneg_left (by positivity) hm₀ hm2
  have hq3 : t ^ 2 * ‖w‖ ^ 2 / ‖v₃‖ ≤ t ^ 2 * ‖w‖ ^ 2 / m₀ :=
    div_le_div_of_nonneg_left (by positivity) hm₀ hm3
  have hcomb : 0 ≤ -t * ‖w‖ ^ 2 + 3 * (t ^ 2 * ‖w‖ ^ 2 / m₀) := by
    rw [hupd, hd_eq, hd_eq, hd_eq, hd0_eq, hd0_eq, hd0_eq] at hge
    rw [hin1] at hp1
    rw [hin2] at hp2
    rw [hin3] at hp3
    have hts : t * inner ℝ e₁ w + t * inner ℝ e₂ w + t * inner ℝ e₃ w = t * ‖w‖ ^ 2 := by
      rw [← mul_add, ← mul_add, hsum_in]
    dsimp only [v₁, v₂, v₃] at hp1 hp2 hp3 hq1 hq2 hq3
    linarith
  have ht6 : 3 * t ≤ m₀ / 2 := by
    have := min_le_right (m₀ / (2 * ‖w‖)) (m₀ / 6)
    linarith
  have hneg : -t * ‖w‖ ^ 2 + 3 * (t ^ 2 * ‖w‖ ^ 2 / m₀) < 0 := by
    have h3 : 3 * (t ^ 2 * ‖w‖ ^ 2 / m₀) ≤ (1 / 2) * (t * ‖w‖ ^ 2) := by
      rw [show 3 * (t ^ 2 * ‖w‖ ^ 2 / m₀) = (3 * t / m₀) * (t * ‖w‖ ^ 2) by ring]
      have hdiv : 3 * t / m₀ ≤ 1 / 2 := by rw [div_le_iff₀ hm₀]; linarith
      exact mul_le_mul_of_nonneg_right hdiv (by positivity)
    have hpos : 0 < t * ‖w‖ ^ 2 := by positivity
    linarith
  linarith

private lemma zero_wedge_impossible {n : ℕ} (p : Fin n → Pt)
    (τ : SimpleGraph (BinV n)) (s : Fin (n - 2) → Pt)
    (hτ : IsFullBin n τ)
    (hmin : ∀ τ' s', IsFullBin n τ' → binWeight p τ s ≤ binWeight p τ' s')
    (j : Fin (n - 2)) (u₁ u₂ u₃ : BinV n)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hnb : nbrsOf τ (.inr j) = {u₁, u₂, u₃})
    (hv1 : Sum.elim p s u₁ - s j ≠ 0)
    (hv2 : Sum.elim p s u₂ - s j ≠ 0)
    (hv3 : Sum.elim p s u₃ = s j)
    (hinn : 0 ≤ inner ℝ (Sum.elim p s u₁ - s j) (Sum.elim p s u₂ - s j)) :
    False := by
  let v₁ := Sum.elim p s u₁ - s j
  let v₂ := Sum.elim p s u₂ - s j
  have hn1 : 0 < ‖v₁‖ := norm_pos_iff.mpr hv1
  have hn2 : 0 < ‖v₂‖ := norm_pos_iff.mpr hv2
  let e₁ := ‖v₁‖⁻¹ • v₁
  let e₂ := ‖v₂‖⁻¹ • v₂
  let w := e₁ + e₂
  have he1 : ‖e₁‖ = 1 := by simp [e₁, norm_smul, hn1.ne']
  have he2 : ‖e₂‖ = 1 := by simp [e₂, norm_smul, hn2.ne']
  have he_in : 0 ≤ inner ℝ e₁ e₂ := by
    simp only [e₁, e₂, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    positivity
  have hnw_sq : 2 ≤ ‖w‖ ^ 2 := by
    have h := norm_add_sq_real e₁ e₂
    rw [he1, he2] at h
    nlinarith
  have hnw : 1 < ‖w‖ := by nlinarith [norm_nonneg w]
  have hnw0 : 0 < ‖w‖ := by linarith
  let m₀ : ℝ := min ‖v₁‖ ‖v₂‖
  have hm₀ : 0 < m₀ := lt_min hn1 hn2
  have hm1 : m₀ ≤ ‖v₁‖ := min_le_left _ _
  have hm2 : m₀ ≤ ‖v₂‖ := min_le_right _ _
  let δ : ℝ := ‖w‖ ^ 2 - ‖w‖
  have hδ : 0 < δ := by dsimp only [δ]; nlinarith
  let t : ℝ := min (m₀ / (2 * ‖w‖)) (m₀ * δ / (4 * ‖w‖ ^ 2))
  have ht : 0 < t := lt_min (div_pos hm₀ (by positivity)) (div_pos (mul_pos hm₀ hδ) (by positivity))
  have htw1 : t * ‖w‖ ≤ ‖v₁‖ := by
    have h1 : t * ‖w‖ ≤ m₀ / 2 := by
      have := mul_le_mul_of_nonneg_right (min_le_left (m₀ / (2 * ‖w‖)) (m₀ * δ / (4 * ‖w‖ ^ 2))) hnw0.le
      calc t * ‖w‖ ≤ m₀ / (2 * ‖w‖) * ‖w‖ := this
        _ = m₀ / 2 := by field_simp [hnw0.ne']
    linarith
  have htw2 : t * ‖w‖ ≤ ‖v₂‖ := by
    have h1 : t * ‖w‖ ≤ m₀ / 2 := by
      have := mul_le_mul_of_nonneg_right (min_le_left (m₀ / (2 * ‖w‖)) (m₀ * δ / (4 * ‖w‖ ^ 2))) hnw0.le
      calc t * ‖w‖ ≤ m₀ / (2 * ‖w‖) * ‖w‖ := this
        _ = m₀ / 2 := by field_simp [hnw0.ne']
    linarith
  have hp1 := norm_perturb_le v₁ w hv1 t ht.le htw1
  have hp2 := norm_perturb_le v₂ w hv2 t ht.le htw2
  have hupd := binWeight_update_single p τ s j u₁ u₂ u₃ h12 h13 h23 hnb (s j + t • w)
  have hge : 0 ≤ binWeight p τ (Function.update s j (s j + t • w)) - binWeight p τ s :=
    sub_nonneg.mpr (hmin τ (Function.update s j (s j + t • w)) hτ)
  have hd3 : dist (Sum.elim p s u₃) (s j + t • w) - dist (Sum.elim p s u₃) (s j) = t * ‖w‖ := by
    rw [hv3, dist_self, sub_zero, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg ht.le]
  have hd1 : dist (Sum.elim p s u₁) (s j + t • w) - dist (Sum.elim p s u₁) (s j) =
      ‖v₁ - t • w‖ - ‖v₁‖ := by
    rw [dist_eq_norm, dist_eq_norm, sub_add_eq_sub_sub]
  have hd2 : dist (Sum.elim p s u₂) (s j + t • w) - dist (Sum.elim p s u₂) (s j) =
      ‖v₂ - t • w‖ - ‖v₂‖ := by
    rw [dist_eq_norm, dist_eq_norm, sub_add_eq_sub_sub]
  have hin1 : inner ℝ v₁ w / ‖v₁‖ = inner ℝ e₁ w := by
    simp [e₁, inner_smul_left, div_eq_inv_mul]
  have hin2 : inner ℝ v₂ w / ‖v₂‖ = inner ℝ e₂ w := by
    simp [e₂, inner_smul_left, div_eq_inv_mul]
  have hsum_in : inner ℝ e₁ w + inner ℝ e₂ w = ‖w‖ ^ 2 := by
    rw [← inner_add_left, real_inner_self_eq_norm_sq]
  have hq1 : t ^ 2 * ‖w‖ ^ 2 / ‖v₁‖ ≤ t ^ 2 * ‖w‖ ^ 2 / m₀ :=
    div_le_div_of_nonneg_left (by positivity) hm₀ hm1
  have hq2 : t ^ 2 * ‖w‖ ^ 2 / ‖v₂‖ ≤ t ^ 2 * ‖w‖ ^ 2 / m₀ :=
    div_le_div_of_nonneg_left (by positivity) hm₀ hm2
  have hcomb : 0 ≤ -t * δ + 2 * (t ^ 2 * ‖w‖ ^ 2 / m₀) := by
    rw [hupd, hd1, hd2, hd3] at hge
    rw [hin1] at hp1
    rw [hin2] at hp2
    have hts : t * inner ℝ e₁ w + t * inner ℝ e₂ w = t * ‖w‖ ^ 2 := by
      rw [← mul_add, hsum_in]
    dsimp only [δ]
    linarith
  have h2t : 2 * (t ^ 2 * ‖w‖ ^ 2 / m₀) ≤ (1 / 2) * (t * δ) := by
    have ht_le : t ≤ m₀ * δ / (4 * ‖w‖ ^ 2) := min_le_right _ _
    have hmul : 2 * t * ‖w‖ ^ 2 / m₀ ≤ δ / 2 := by
      rw [div_le_iff₀ hm₀]
      have h4 : 4 * ‖w‖ ^ 2 * t ≤ m₀ * δ := by
        have := mul_le_mul_of_nonneg_left ht_le (by positivity : (0 : ℝ) ≤ 4 * ‖w‖ ^ 2)
        have heq : 4 * ‖w‖ ^ 2 * (m₀ * δ / (4 * ‖w‖ ^ 2)) = m₀ * δ := by field_simp [hnw0.ne']
        linarith
      linarith
    have := mul_le_mul_of_nonneg_left hmul ht.le
    calc 2 * (t ^ 2 * ‖w‖ ^ 2 / m₀) = t * (2 * t * ‖w‖ ^ 2 / m₀) := by ring
      _ ≤ t * (δ / 2) := this
      _ = 1 / 2 * (t * δ) := by ring
  have htd : 0 < t * δ := mul_pos ht hδ
  linarith

private lemma four_vecs_nonneg_inner (v : Fin 4 → Pt) (hv : ∀ i, v i ≠ 0) :
    ∃ i j : Fin 4, i ≠ j ∧ 0 ≤ inner ℝ (v i) (v j) := by
  by_contra h
  push Not at h
  let u := v 0
  have hu : u ≠ 0 := hv 0
  have hu_sq : 0 < u 0 ^ 2 + u 1 ^ 2 := by
    rw [← pt_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hpair : ∀ a b : Fin 4, a ≠ b →
      (v a 0 * u 0 + v a 1 * u 1) * (v b 0 * u 0 + v b 1 * u 1) +
      (-v a 0 * u 1 + v a 1 * u 0) * (-v b 0 * u 1 + v b 1 * u 0) < 0 := by
    intro a b hab
    have hlt : inner ℝ (v a) (v b) < 0 := h a b hab
    rw [pt_inner_eq] at hlt
    have hid : (v a 0 * u 0 + v a 1 * u 1) * (v b 0 * u 0 + v b 1 * u 1) +
        (-v a 0 * u 1 + v a 1 * u 0) * (-v b 0 * u 1 + v b 1 * u 0) =
        (u 0 ^ 2 + u 1 ^ 2) * (v a 0 * v b 0 + v a 1 * v b 1) := by ring
    rw [hid]
    exact mul_neg_of_pos_of_neg hu_sq hlt
  have hx : ∀ k : Fin 4, k ≠ 0 → v k 0 * u 0 + v k 1 * u 1 < 0 := fun k hk => by
    have := h k 0 hk
    rwa [pt_inner_eq] at this
  have hx1 := hx 1 (by decide)
  have hx2 := hx 2 (by decide)
  have hx3 := hx 3 (by decide)
  let y (k : Fin 4) : ℝ := -v k 0 * u 1 + v k 1 * u 0
  by_cases hy1 : 0 ≤ y 1
  · by_cases hy2 : 0 ≤ y 2
    · have := hpair 1 2 (by decide); nlinarith [mul_nonneg hy1 hy2, mul_pos_of_neg_of_neg hx1 hx2]
    · by_cases hy3 : 0 ≤ y 3
      · have := hpair 1 3 (by decide); nlinarith [mul_nonneg hy1 hy3, mul_pos_of_neg_of_neg hx1 hx3]
      · have := hpair 2 3 (by decide)
        nlinarith [mul_pos_of_neg_of_neg (not_le.mp hy2) (not_le.mp hy3), mul_pos_of_neg_of_neg hx2 hx3]
  · by_cases hy2 : 0 ≤ y 2
    · by_cases hy3 : 0 ≤ y 3
      · have := hpair 2 3 (by decide); nlinarith [mul_nonneg hy2 hy3, mul_pos_of_neg_of_neg hx2 hx3]
      · have := hpair 1 3 (by decide)
        nlinarith [mul_pos_of_neg_of_neg (not_le.mp hy1) (not_le.mp hy3), mul_pos_of_neg_of_neg hx1 hx3]
    · have := hpair 1 2 (by decide)
      nlinarith [mul_pos_of_neg_of_neg (not_le.mp hy1) (not_le.mp hy2), mul_pos_of_neg_of_neg hx1 hx2]

/- 1-step Nearest-Neighbor Interchange (NNI) swap -/

private lemma tree_no_triangle {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    {a b c : V} (hab : T.Adj a b) (hbc : T.Adj b c) : ¬ T.Adj a c := by
  intro hac
  have h1 : a ≠ b := T.ne_of_adj hab
  have h2 : b ≠ c := T.ne_of_adj hbc
  have h3 : a ≠ c := T.ne_of_adj hac
  let p : T.Walk b a := SimpleGraph.Walk.cons hbc (SimpleGraph.Walk.cons hac.symm .nil)
  have hp : p.IsPath := SimpleGraph.Walk.IsPath.mk' (by simp [p, h2, h1.symm, h3.symm])
  have hnot : s(a, b) ∉ p.edges := by
    simp only [p, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, not_or]
    constructor
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h4, _⟩ | ⟨h4, _⟩
      · exact h1 h4
      · exact h3 h4
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h4, _⟩ | ⟨_, h4⟩
      · exact h3 h4
      · exact h2 h4
  let cyc : T.Walk a a := SimpleGraph.Walk.cons hab p
  have hcyc : cyc.IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    exact ⟨hp, hnot⟩
  exact hT.isAcyclic cyc hcyc

private lemma nni_swap {n : ℕ} (p : Fin n → Pt) (s : Fin (n - 2) → Pt)
    (τ : SimpleGraph (BinV n)) (hτ : IsFullBin n τ)
    {a b y z : BinV n} (hab : τ.Adj a b) (hay : τ.Adj a y) (hyb : y ≠ b)
    (hbz : τ.Adj b z) (hza : z ≠ a) :
    ∃ τ' : SimpleGraph (BinV n),
      IsFullBin n τ' ∧
      (∀ u v : BinV n, τ'.Adj u v ↔
        (τ.Adj u v ∧ s(u, v) ≠ s(a, y) ∧ s(u, v) ≠ s(b, z)) ∨
        s(u, v) = s(a, z) ∨ s(u, v) = s(b, y)) ∧
      (Sum.elim p s a = Sum.elim p s b → binWeight p τ' s = binWeight p τ s) := by
  have hne_ab : a ≠ b := τ.ne_of_adj hab
  have hne_ay : a ≠ y := τ.ne_of_adj hay
  have hne_bz : b ≠ z := τ.ne_of_adj hbz
  have hnot_az : ¬ τ.Adj a z := tree_no_triangle τ hτ.1 hab hbz
  have hnot_by : ¬ τ.Adj b y := tree_no_triangle τ hτ.1 hab.symm hay
  have hne_yz : y ≠ z := fun h => hnot_by (h ▸ hbz)
  let adj' : BinV n → BinV n → Prop := fun u v =>
    (τ.Adj u v ∧ s(u, v) ≠ s(a, y) ∧ s(u, v) ≠ s(b, z)) ∨
    s(u, v) = s(a, z) ∨ s(u, v) = s(b, y)
  let τ' : SimpleGraph (BinV n) := {
    Adj := adj'
    symm := ⟨fun u v h => by
      simp only [adj', Sym2.eq_swap (a := u) (b := v)] at h ⊢
      rcases h with ⟨h1, h2, h3⟩ | h | h
      · exact Or.inl ⟨h1.symm, h2, h3⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)⟩
    loopless := ⟨fun u h => by
      rcases h with ⟨h1, _, _⟩ | h | h
      · exact τ.ne_of_adj h1 rfl
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hza rfl
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hyb rfl⟩
  }
  have hab' : τ'.Adj a b := Or.inl ⟨hab,
    fun h => by rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hyb h2.symm; exact hne_ay h1,
    fun h => by rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hne_ab h1; exact hza h1.symm⟩
  have haz' : τ'.Adj a z := Or.inr (Or.inl rfl)
  have hby' : τ'.Adj b y := Or.inr (Or.inr rfl)
  have hconn' : τ'.Connected := by
    have : Nonempty (BinV n) := ⟨a⟩
    have hstep : ∀ {u v : BinV n}, τ.Adj u v → τ'.Reachable u v := by
      intro u v huv
      by_cases h1 : s(u, v) = s(a, y)
      · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (SimpleGraph.Adj.reachable hab').trans (SimpleGraph.Adj.reachable hby')
        · exact (SimpleGraph.Adj.reachable hby'.symm).trans (SimpleGraph.Adj.reachable hab'.symm)
      · by_cases h2 : s(u, v) = s(b, z)
        · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (SimpleGraph.Adj.reachable hab'.symm).trans (SimpleGraph.Adj.reachable haz')
          · exact (SimpleGraph.Adj.reachable haz'.symm).trans (SimpleGraph.Adj.reachable hab')
        · exact SimpleGraph.Adj.reachable (Or.inl ⟨huv, h1, h2⟩)
    refine ⟨fun u v => ?_⟩
    obtain ⟨w⟩ := hτ.1.connected u v
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x₁ y₁ z₁ hxy _ ih => exact (hstep hxy).trans ih
  have hay_mem : s(a, y) ∈ edgesOf τ := (mem_edgesOf τ _).mpr hay
  have hbz_mem : s(b, z) ∈ edgesOf τ := (mem_edgesOf τ _).mpr hbz
  have hne_ay_bz : s(a, y) ≠ s(b, z) := fun h => by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hne_ab h1
    · exact hza h1.symm
  have hne_az_by : s(a, z) ≠ s(b, y) := fun h => by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hne_ab h1
    · exact hne_ay h1
  let Erem := ((edgesOf τ).erase s(a, y)).erase s(b, z)
  have hnot_az_E : s(a, z) ∉ Erem := fun h =>
    hnot_az ((mem_edgesOf τ _).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))
  have hnot_by_E : s(b, y) ∉ Erem := fun h =>
    hnot_by ((mem_edgesOf τ _).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))
  have hedges' : edgesOf τ' = insert s(a, z) (insert s(b, y) Erem) := by
    ext e
    simp only [mem_edgesOf, Finset.mem_insert, Erem, Finset.mem_erase]
    induction e using Sym2.inductionOn with
    | _ u v =>
      show adj' u v ↔ _
      simp only [adj', SimpleGraph.mem_edgeSet]
      constructor
      · rintro (⟨h1, h2, h3⟩ | h | h)
        · exact Or.inr (Or.inr ⟨h3, h2, h1⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rintro (h | h | ⟨h3, h2, h1⟩)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl ⟨h1, h2, h3⟩
  have hcard_edges' : (edgesOf τ').card = (edgesOf τ).card := by
    rw [hedges', Finset.card_insert_of_notMem (by simp [hne_az_by, hnot_az_E]),
      Finset.card_insert_of_notMem hnot_by_E]
    have hbz_er : s(b, z) ∈ (edgesOf τ).erase s(a, y) :=
      Finset.mem_erase.mpr ⟨hne_ay_bz.symm, hbz_mem⟩
    have h1 : Erem.card + 1 = ((edgesOf τ).erase s(a, y)).card := by
      have := Finset.card_erase_add_one hbz_er
      exact this
    have h2 : ((edgesOf τ).erase s(a, y)).card + 1 = (edgesOf τ).card :=
      Finset.card_erase_add_one hay_mem
    omega
  have htree' : τ'.IsTree := isTree_of_connected_and_card τ' hconn'
    (by rw [hcard_edges']; exact card_edgesOf_tree τ hτ.1)
  have hdeg_eq : ∀ v : BinV n, degOf τ' v = degOf τ v := by
    intro v
    unfold degOf
    by_cases hva : v = a
    · rw [hva]
      have hnb : nbrsOf τ' a = insert z ((nbrsOf τ a).erase y) := by
        ext u
        simp only [mem_nbrsOf, Finset.mem_insert, Finset.mem_erase]
        show adj' a u ↔ u = z ∨ u ≠ y ∧ τ.Adj a u
        simp only [adj']
        constructor
        · rintro (⟨h1, h2, _⟩ | h | h)
          · exact Or.inr ⟨fun hu => h2 (by rw [hu]), h1⟩
          · rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨h1, _⟩
            · exact Or.inl rfl
            · exact (hza h1.symm).elim
          · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact (hne_ab h1).elim
            · exact (hne_ay h1).elim
        · rintro (rfl | ⟨huy, hau⟩)
          · exact Or.inr (Or.inl rfl)
          · left
            refine ⟨hau, ?_, ?_⟩
            · intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact huy h2
              · exact hne_ay h1
            · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hne_ab h1
              · exact hza h1.symm
      rw [hnb, Finset.card_insert_of_notMem (by simp [mem_nbrsOf, hnot_az])]
      exact Finset.card_erase_add_one ((mem_nbrsOf τ a y).mpr hay)
    · by_cases hvb : v = b
      · rw [hvb]
        have hnb : nbrsOf τ' b = insert y ((nbrsOf τ b).erase z) := by
          ext u
          simp only [mem_nbrsOf, Finset.mem_insert, Finset.mem_erase]
          show adj' b u ↔ u = y ∨ u ≠ z ∧ τ.Adj b u
          simp only [adj']
          constructor
          · rintro (⟨h1, _, h3⟩ | h | h)
            · exact Or.inr ⟨fun hu => h3 (by rw [hu]), h1⟩
            · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact (hne_ab h1.symm).elim
              · exact (hne_bz h1).elim
            · rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨h1, _⟩
              · exact Or.inl rfl
              · exact (hyb h1.symm).elim
          · rintro (rfl | ⟨huz, hbu⟩)
            · exact Or.inr (Or.inr rfl)
            · left
              refine ⟨hbu, ?_, ?_⟩
              · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact hne_ab h1.symm
                · exact hyb h1.symm
              · intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact huz h2
                · exact hne_bz h1
        rw [hnb, Finset.card_insert_of_notMem (by simp [mem_nbrsOf, hnot_by])]
        exact Finset.card_erase_add_one ((mem_nbrsOf τ b z).mpr hbz)
      · by_cases hvy : v = y
        · rw [hvy]
          have hnb : nbrsOf τ' y = insert b ((nbrsOf τ y).erase a) := by
            ext u
            simp only [mem_nbrsOf, Finset.mem_insert, Finset.mem_erase]
            show adj' y u ↔ u = b ∨ u ≠ a ∧ τ.Adj y u
            simp only [adj']
            constructor
            · rintro (⟨h1, h2, _⟩ | h | h)
              · exact Or.inr ⟨fun hu => h2 (by rw [hu, Sym2.eq_swap]), h1⟩
              · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact (hne_ay h1.symm).elim
                · exact (hne_yz h1).elim
              · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, rfl⟩
                · exact (hyb h1).elim
                · exact Or.inl rfl
            · rintro (rfl | ⟨hua, hyu⟩)
              · exact Or.inr (Or.inr (by simp [Sym2.eq_swap]))
              · left
                refine ⟨hyu, ?_, ?_⟩
                · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact hne_ay h1.symm
                  · exact hua h2
                · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact hyb h1
                  · exact hne_yz h1
          rw [hnb, Finset.card_insert_of_notMem (by simp [mem_nbrsOf, SimpleGraph.adj_comm, hnot_by])]
          exact Finset.card_erase_add_one ((mem_nbrsOf τ y a).mpr hay.symm)
        · by_cases hvz : v = z
          · rw [hvz]
            have hnb : nbrsOf τ' z = insert a ((nbrsOf τ z).erase b) := by
              ext u
              simp only [mem_nbrsOf, Finset.mem_insert, Finset.mem_erase]
              show adj' z u ↔ u = a ∨ u ≠ b ∧ τ.Adj z u
              simp only [adj']
              constructor
              · rintro (⟨h1, _, h3⟩ | h | h)
                · exact Or.inr ⟨fun hu => h3 (by rw [hu, Sym2.eq_swap]), h1⟩
                · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, rfl⟩
                  · exact (hza h1).elim
                  · exact Or.inl rfl
                · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact (hne_bz h1.symm).elim
                  · exact (hne_yz h1.symm).elim
              · rintro (rfl | ⟨hub, hzu⟩)
                · exact Or.inr (Or.inl (by simp [Sym2.eq_swap]))
                · left
                  refine ⟨hzu, ?_, ?_⟩
                  · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
                    · exact hza h1
                    · exact hne_yz h1.symm
                  · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact hne_bz h1.symm
                    · exact hub h2
            rw [hnb, Finset.card_insert_of_notMem (by simp [mem_nbrsOf, SimpleGraph.adj_comm, hnot_az])]
            exact Finset.card_erase_add_one ((mem_nbrsOf τ z b).mpr hbz.symm)
          · have hnb : nbrsOf τ' v = nbrsOf τ v := by
              ext u
              simp only [mem_nbrsOf]
              show adj' v u ↔ τ.Adj v u
              simp only [adj']
              constructor
              · rintro (⟨h1, _, _⟩ | h | h)
                · exact h1
                · rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩
                  · exact (hva h).elim
                  · exact (hvz h).elim
                · rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩
                  · exact (hvb h).elim
                  · exact (hvy h).elim
              · intro hvu
                left
                refine ⟨hvu, ?_, ?_⟩
                · intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩
                  · exact hva h
                  · exact hvy h
                · intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩
                  · exact hvb h
                  · exact hvz h
            rw [hnb]
  refine ⟨τ', ⟨htree', fun i => by rw [hdeg_eq]; exact hτ.2.1 i,
    fun j => by rw [hdeg_eq]; exact hτ.2.2 j⟩, fun _ _ => Iff.rfl, fun hab_pos => ?_⟩
  unfold binWeight graphWeight
  rw [hedges', Finset.sum_insert (by simp [hne_az_by, hnot_az_E]),
    Finset.sum_insert hnot_by_E]
  have hτ_eq : edgesOf τ = insert s(a, y) (insert s(b, z) Erem) := by
    ext e
    simp only [Finset.mem_insert, Erem, Finset.mem_erase]
    constructor
    · intro he
      by_cases h1 : e = s(a, y)
      · exact Or.inl h1
      · by_cases h2 : e = s(b, z)
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨h2, h1, he⟩)
    · rintro (rfl | rfl | ⟨_, _, he⟩)
      · exact hay_mem
      · exact hbz_mem
      · exact he
  rw [hτ_eq, Finset.sum_insert (by simp [hne_ay_bz, Erem]), Finset.sum_insert (by simp [Erem])]
  have hw1 : edgeWt (Sum.elim p s) s(a, z) = edgeWt (Sum.elim p s) s(b, z) := by
    change dist (Sum.elim p s a) (Sum.elim p s z) = dist (Sum.elim p s b) (Sum.elim p s z)
    rw [hab_pos]
  have hw2 : edgeWt (Sum.elim p s) s(b, y) = edgeWt (Sum.elim p s) s(a, y) := by
    change dist (Sum.elim p s b) (Sum.elim p s y) = dist (Sum.elim p s a) (Sum.elim p s y)
    rw [hab_pos]
  rw [hw1, hw2]
  ring

private lemma fullBin_third_nbr {n : ℕ} {τ : SimpleGraph (BinV n)} (hτ : IsFullBin n τ)
    {c u₁ u₂ : BinV n} (h1 : τ.Adj c u₁) (h2 : τ.Adj c u₂) (h12 : u₁ ≠ u₂) :
    ∃ u₃ : BinV n, u₃ ≠ u₁ ∧ u₃ ≠ u₂ ∧ nbrsOf τ c = {u₁, u₂, u₃} := by
  have hsub : ({u₁, u₂} : Finset (BinV n)) ⊆ nbrsOf τ c := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (mem_nbrsOf τ c x).mpr h1
    · exact (mem_nbrsOf τ c x).mpr h2
  have hge2 : 2 ≤ degOf τ c := by
    unfold degOf
    have hc2 : ({u₁, u₂} : Finset (BinV n)).card = 2 := Finset.card_pair h12
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨j, rfl⟩ := fullBin_is_inr_of_deg_ge_two hτ hge2
  have hdeg3 : (nbrsOf τ (.inr j)).card = 3 := hτ.2.2 j
  have hdiff_card : (nbrsOf τ (.inr j) \ {u₁, u₂}).card = 1 := by
    have hs := Finset.card_sdiff_add_card_eq_card hsub
    have hc2 : ({u₁, u₂} : Finset (BinV n)).card = 2 := Finset.card_pair h12
    omega
  obtain ⟨u₃, hu₃⟩ := Finset.card_eq_one.mp hdiff_card
  have hu₃_mem : u₃ ∈ nbrsOf τ (.inr j) \ {u₁, u₂} := hu₃ ▸ Finset.mem_singleton_self u₃
  have hu₃_not : u₃ ∉ ({u₁, u₂} : Finset (BinV n)) := (Finset.mem_sdiff.mp hu₃_mem).2
  have h31 : u₃ ≠ u₁ := fun h => hu₃_not (by simp [h])
  have h32 : u₃ ≠ u₂ := fun h => hu₃_not (by simp [h])
  refine ⟨u₃, h31, h32, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_cases h1x : x = u₁
    · exact Or.inl h1x
    · by_cases h2x : x = u₂
      · exact Or.inr (Or.inl h2x)
      · right; right
        have : x ∈ nbrsOf τ (.inr j) \ {u₁, u₂} := Finset.mem_sdiff.mpr ⟨hx, by simp [h1x, h2x]⟩
        exact Finset.mem_singleton.mp (hu₃ ▸ this)
  · rintro (rfl | rfl | rfl)
    · exact (mem_nbrsOf τ _ _).mpr h1
    · exact (mem_nbrsOf τ _ _).mpr h2
    · exact (Finset.mem_sdiff.mp hu₃_mem).1

private lemma zero_cluster_collapse {n : ℕ} (p : Fin n → Pt) (x : Pt) :
    ∀ k : ℕ, 1 ≤ k →
      ∀ (τ : SimpleGraph (BinV n)) (s : Fin (n - 2) → Pt),
        IsFullBin n τ →
        (∀ τ' s', IsFullBin n τ' → binWeight p τ s ≤ binWeight p τ' s') →
        ∀ (c₁ c₂ v₁ v₂ : BinV n) (q : τ.Walk c₁ c₂),
          q.IsPath → q.length = k →
          (∀ u ∈ q.support, Sum.elim p s u = x) →
          τ.Adj c₁ v₁ → τ.Adj c₂ v₂ →
          Sum.elim p s v₁ ≠ x → Sum.elim p s v₂ ≠ x →
          0 ≤ inner ℝ (Sum.elim p s v₁ - x) (Sum.elim p s v₂ - x) →
          False := by
  intro k
  induction k with
  | zero => intro h0; omega
  | succ k ih =>
    intro _ τ s hτ hmin c₁ c₂ v₁ v₂ q hq hlen hqpos h1 h2 hv1 hv2 hinn
    cases q with
    | nil => simp at hlen
    | @cons _ c' _ hc1c' rest =>
      have hc1_pos : Sum.elim p s c₁ = x := hqpos c₁ (by simp)
      have hc'_pos : Sum.elim p s c' = x := hqpos c' (by simp)
      have hv1_ne_c' : v₁ ≠ c' := fun h => hv1 (h ▸ hc'_pos)
      have hlen_rest : rest.length = k := by simp at hlen; omega
      have hnodup := hq.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
      have hc1_not_rest : c₁ ∉ rest.support := hnodup.1
      have hrest_path : rest.IsPath := hq.of_cons
      cases rest with
      | nil =>
        have hv2_ne_c1 : v₂ ≠ c₁ := fun h => hv2 (h ▸ hc1_pos)
        have hv1_ne_v2 : v₁ ≠ v₂ := fun h => tree_no_triangle τ hτ.1 hc1c' h2 (h ▸ h1)
        obtain ⟨z, hz1, hz2, hnb_c'⟩ := fullBin_third_nbr hτ hc1c'.symm h2 hv2_ne_c1.symm
        obtain ⟨τ', hτ', hadj', hwt'⟩ := nni_swap p s τ hτ hc1c' h1 hv1_ne_c'
          ((mem_nbrsOf τ c₂ z).mp (hnb_c' ▸ by simp)) hz1
        have hmin' : ∀ τ'' s'', IsFullBin n τ'' → binWeight p τ' s ≤ binWeight p τ'' s'' := by
          rw [hwt' (hc1_pos.trans hc'_pos.symm)]
          exact hmin
        have hne_c1c' : c₁ ≠ c₂ := τ.ne_of_adj hc1c'
        have h_c'v1 : τ'.Adj c₂ v₁ := (hadj' c₂ v₁).mpr (Or.inr (Or.inr rfl))
        have h_c'c1 : τ'.Adj c₂ c₁ := (hadj' c₂ c₁).mpr (Or.inl ⟨hc1c'.symm,
          fun h => by rcases Sym2.eq_iff.mp h with ⟨h3, _⟩ | ⟨h3, _⟩; exact hne_c1c'.symm h3; exact hv1_ne_c' h3.symm,
          fun h => by rcases Sym2.eq_iff.mp h with ⟨_, h3⟩ | ⟨h3, _⟩; exact hz1 h3.symm; exact (τ.ne_of_adj ((mem_nbrsOf τ c₂ z).mp (hnb_c' ▸ by simp)) h3).elim⟩)
        have h_c'v2 : τ'.Adj c₂ v₂ := (hadj' c₂ v₂).mpr (Or.inl ⟨h2,
          fun h => by rcases Sym2.eq_iff.mp h with ⟨h3, _⟩ | ⟨h3, _⟩; exact hne_c1c'.symm h3; exact hv1_ne_c' h3.symm,
          fun h => by rcases Sym2.eq_iff.mp h with ⟨_, h3⟩ | ⟨h3, _⟩; exact hz2 h3.symm; exact (τ.ne_of_adj ((mem_nbrsOf τ c₂ z).mp (hnb_c' ▸ by simp)) h3).elim⟩)
        have h_c'_inr : ∃ j : Fin (n - 2), c₂ = .inr j := by
          apply fullBin_is_inr_of_deg_ge_two hτ'
          unfold degOf
          have hsub : ({v₁, v₂} : Finset (BinV n)) ⊆ nbrsOf τ' c₂ := by
            intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · exact (mem_nbrsOf τ' _ _).mpr h_c'v1
            · exact (mem_nbrsOf τ' _ _).mpr h_c'v2
          have hle := Finset.card_le_card hsub
          have hc2 := Finset.card_pair hv1_ne_v2
          omega
        obtain ⟨j, rfl⟩ := h_c'_inr
        have hnb'_eq : nbrsOf τ' (.inr j) = {v₁, v₂, c₁} := by
          have hsub : ({v₁, v₂, c₁} : Finset (BinV n)) ⊆ nbrsOf τ' (.inr j) := by
            intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl
            · exact (mem_nbrsOf τ' _ _).mpr h_c'v1
            · exact (mem_nbrsOf τ' _ _).mpr h_c'v2
            · exact (mem_nbrsOf τ' _ _).mpr h_c'c1
          have hv1_ne_c1 : v₁ ≠ c₁ := fun h => hv1 (h ▸ hc1_pos)
          have hc3 : ({v₁, v₂, c₁} : Finset (BinV n)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hv1_ne_v2, hv1_ne_c1]),
              Finset.card_pair hv2_ne_c1]
          have hd3 : (nbrsOf τ' (.inr j)).card = 3 := hτ'.2.2 j
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc3, hd3])).symm
        have hsj : s j = x := hc'_pos
        exact zero_wedge_impossible p τ' s hτ' hmin' j v₁ v₂ c₁
          hv1_ne_v2 (fun h => hv1 (h ▸ hc1_pos)) hv2_ne_c1 hnb'_eq
          (sub_ne_zero.mpr (by rw [hsj]; exact hv1))
          (sub_ne_zero.mpr (by rw [hsj]; exact hv2))
          (by rw [hsj]; exact hc1_pos)
          (by rw [hsj]; exact hinn)
      | @cons _ c'' _ hc'c'' rest2 =>
        have hc''_ne_c1 : c'' ≠ c₁ := fun h => hc1_not_rest (by
          rw [SimpleGraph.Walk.support_cons, List.mem_cons]
          exact Or.inr (h ▸ SimpleGraph.Walk.start_mem_support rest2))
        obtain ⟨z, hz1, hz2, hnb_c'⟩ := fullBin_third_nbr hτ hc1c'.symm hc'c'' hc''_ne_c1.symm
        obtain ⟨τ', hτ', hadj', hwt'⟩ := nni_swap p s τ hτ hc1c' h1 hv1_ne_c'
          ((mem_nbrsOf τ c' z).mp (hnb_c' ▸ by simp)) hz1
        have hmin' : ∀ τ'' s'', IsFullBin n τ'' → binWeight p τ' s ≤ binWeight p τ'' s'' := by
          rw [hwt' (hc1_pos.trans hc'_pos.symm)]
          exact hmin
        have h_c'v1 : τ'.Adj c' v₁ := (hadj' c' v₁).mpr (Or.inr (Or.inr rfl))
        have hc'_not_rest2 : c' ∉ rest2.support := by
          have hn2 := hrest_path.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hn2
          exact hn2.1
        have hc1_not_rest2 : c₁ ∉ rest2.support := fun h => hc1_not_rest (by simp [h])
        have hlift_rest2 : ∀ {a b : BinV n} (w : τ.Walk a b),
            c₁ ∉ w.support → c' ∉ w.support →
            ∃ w' : τ'.Walk a b, w'.support = w.support := by
          intro a b w ha1 ha2
          induction w with
          | nil => exact ⟨.nil, rfl⟩
          | @cons x₁ y₁ z₁ hxy w_tail ihw =>
            have hx1_1 : x₁ ≠ c₁ := fun h => ha1 (by simp [h])
            have hy1_1 : y₁ ≠ c₁ := fun h => ha1 (by
              rw [SimpleGraph.Walk.support_cons, List.mem_cons]
              exact Or.inr (h ▸ SimpleGraph.Walk.start_mem_support w_tail))
            have hx1_2 : x₁ ≠ c' := fun h => ha2 (by simp [h])
            have hy1_2 : y₁ ≠ c' := fun h => ha2 (by
              rw [SimpleGraph.Walk.support_cons, List.mem_cons]
              exact Or.inr (h ▸ SimpleGraph.Walk.start_mem_support w_tail))
            have hstep' : τ'.Adj x₁ y₁ := (hadj' x₁ y₁).mpr (Or.inl ⟨hxy,
              fun h => by rcases Sym2.eq_iff.mp h with ⟨h3, _⟩ | ⟨_, h3⟩; exact hx1_1 h3; exact hy1_1 h3,
              fun h => by rcases Sym2.eq_iff.mp h with ⟨h3, _⟩ | ⟨_, h3⟩; exact hx1_2 h3; exact hy1_2 h3⟩)
            obtain ⟨w_tail', hsup⟩ := ihw (fun h => ha1 (by simp [h])) (fun h => ha2 (by simp [h]))
            exact ⟨SimpleGraph.Walk.cons hstep' w_tail', by simp [hsup]⟩
        obtain ⟨rest2', hsup2⟩ := hlift_rest2 rest2 hc1_not_rest2 hc'_not_rest2
        have hne_c1c' : c₁ ≠ c' := τ.ne_of_adj hc1c'
        have h_c'c'' : τ'.Adj c' c'' := (hadj' c' c'').mpr (Or.inl ⟨hc'c'',
          fun h => by rcases Sym2.eq_iff.mp h with ⟨h3, _⟩ | ⟨h3, _⟩; exact hne_c1c'.symm h3; exact hv1_ne_c' h3.symm,
          fun h => by rcases Sym2.eq_iff.mp h with ⟨_, h3⟩ | ⟨h3, _⟩; exact hz2 h3.symm; exact (τ.ne_of_adj ((mem_nbrsOf τ c' z).mp (hnb_c' ▸ by simp)) h3).elim⟩)
        let q' : τ'.Walk c' c₂ := SimpleGraph.Walk.cons h_c'c'' rest2'
        have hq'_sup : q'.support = (SimpleGraph.Walk.cons hc'c'' rest2).support := by
          simp [q', hsup2]
        have hq'_path : q'.IsPath := SimpleGraph.Walk.IsPath.mk' (by rw [hq'_sup]; exact hrest_path.support_nodup)
        have hq'_len : q'.length = k := by
          have := congrArg List.length hq'_sup
          simp only [SimpleGraph.Walk.length_support] at this
          omega
        have hc2_ne_c1 : c₂ ≠ c₁ := fun h => hc1_not_rest (h ▸ SimpleGraph.Walk.end_mem_support _)
        have hc2_ne_c' : c₂ ≠ c' := fun h => hc'_not_rest2 (h ▸ SimpleGraph.Walk.end_mem_support rest2)
        have hv2_ne_c1 : v₂ ≠ c₁ := fun h => hv2 (h ▸ hc1_pos)
        have hv2_ne_c' : v₂ ≠ c' := fun h => hv2 (h ▸ hc'_pos)
        have h_c2v2 : τ'.Adj c₂ v₂ := (hadj' c₂ v₂).mpr (Or.inl ⟨h2,
          fun h => by rcases Sym2.eq_iff.mp h with ⟨h3, _⟩ | ⟨_, h3⟩; exact hc2_ne_c1 h3; exact hv2_ne_c1 h3,
          fun h => by rcases Sym2.eq_iff.mp h with ⟨h3, _⟩ | ⟨_, h3⟩; exact hc2_ne_c' h3; exact hv2_ne_c' h3⟩)
        have hk1 : 1 ≤ k := by
          simp only [SimpleGraph.Walk.length_cons] at hlen_rest
          omega
        exact ih hk1 τ' s hτ' hmin' c' c₂ v₁ v₂ q' hq'_path hq'_len
          (fun u hu => hqpos u (by
            rw [SimpleGraph.Walk.support_cons, List.mem_cons]
            exact Or.inr (hq'_sup ▸ hu)))
          h_c'v1 h_c2v2 hv1 hv2 hinn

private lemma no_zero_internal_edge {n : ℕ} (_hn : 3 ≤ n) (p : Fin n → Pt)
    (τ : SimpleGraph (BinV n)) (s : Fin (n - 2) → Pt)
    (hτ : IsFullBin n τ)
    (hmin : ∀ τ' s', IsFullBin n τ' → binWeight p τ s ≤ binWeight p τ' s')
    (hnoterm : ∀ (i : Fin n) (j : Fin (n - 2)), τ.Adj (.inl i) (.inr j) → p i ≠ s j)
    (j₁ j₂ : Fin (n - 2)) (hadj : τ.Adj (.inr j₁) (.inr j₂)) :
    s j₁ ≠ s j₂ := by
  intro heq
  let pos := Sum.elim p s
  let x : Pt := s j₁
  let Z : SimpleGraph (BinV n) := {
    Adj := fun u v => τ.Adj u v ∧ pos u = pos v
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
    loopless := ⟨fun _ ⟨h1, _⟩ => τ.ne_of_adj h1 rfl⟩
  }
  let C : Finset (BinV n) := Finset.univ.filter (fun u => Z.Reachable (.inr j₁) u)
  have hC_pos : ∀ u ∈ C, pos u = x := by
    intro u hu
    obtain ⟨w⟩ := (Finset.mem_filter.mp hu).2
    have haux : ∀ {a b : BinV n} (q : Z.Walk a b), pos a = x → pos b = x := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons a₁ b₁ _ hab _ ih => intro ha; exact ih (hab.2.symm.trans ha)
    exact haux w rfl
  have hC_inr : ∀ u ∈ C, ∃ j : Fin (n - 2), u = .inr j := by
    intro u hu
    cases u with
    | inr j => exact ⟨j, rfl⟩
    | inl i =>
      obtain ⟨w⟩ := (Finset.mem_filter.mp hu).2
      have haux : ∀ {a b : BinV n} (q : Z.Walk a b), b = .inl i → (∃ j, a = .inr j) → False := by
        intro a b q
        induction q with
        | nil => rintro rfl ⟨j, h⟩; cases h
        | @cons a₁ b₁ _ hab rest ih =>
          rintro rfl ⟨j, rfl⟩
          cases b₁ with
          | inl i' => exact hnoterm i' j hab.1.symm hab.2.symm
          | inr j' => exact ih rfl ⟨j', rfl⟩
      exact (haux w rfl ⟨j₁, rfl⟩).elim
  have hC_deg3 : ∀ u ∈ C, degOf τ u = 3 := by
    intro u hu; obtain ⟨j, rfl⟩ := hC_inr u hu; exact hτ.2.2 j
  have hj1_C : (Sum.inr j₁ : BinV n) ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
  have hj2_C : (Sum.inr j₂ : BinV n) ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    SimpleGraph.Adj.reachable ⟨hadj, heq⟩⟩
  have hC_ge2 : 2 ≤ C.card := Finset.one_lt_card.mpr ⟨_, hj1_C, _, hj2_C, τ.ne_of_adj hadj⟩
  let TC : SimpleGraph C := {
    Adj := fun a b => τ.Adj a.1 b.1
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun _ h => τ.ne_of_adj h rfl⟩
  }
  have hTC_conn : TC.Connected := by
    have : Nonempty C := ⟨⟨.inr j₁, hj1_C⟩⟩
    have hreach : ∀ a : C, TC.Reachable ⟨.inr j₁, hj1_C⟩ a := by
      intro a
      obtain ⟨w⟩ := (Finset.mem_filter.mp a.2).2
      have hlift : ∀ {u v : BinV n} (q : Z.Walk u v) (hu : u ∈ C),
          TC.Reachable ⟨u, hu⟩ ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hu).2.trans ⟨q⟩⟩⟩ := by
        intro u v q hu
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a₁ b₁ c₁ hab _ ih =>
          have hb : b₁ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hu).2.trans (SimpleGraph.Adj.reachable hab)⟩
          exact (SimpleGraph.Adj.reachable (show TC.Adj ⟨a₁, hu⟩ ⟨b₁, hb⟩ from hab.1)).trans (ih hb)
      exact hlift w hj1_C
    exact ⟨fun a b => (hreach a).symm.trans (hreach b)⟩
  have hTC_acyc : TC.IsAcyclic := by
    intro a q hcyc
    let emb : TC →g τ := ⟨Subtype.val, fun h => h⟩
    have hinj : Function.Injective emb := Subtype.val_injective
    exact hτ.1.isAcyclic (q.map emb) (hcyc.map hinj)
  have hTC_tree : TC.IsTree := ⟨hTC_conn, hTC_acyc⟩
  have hTC_edges := card_edgesOf_tree TC hTC_tree
  have hTC_sum := sum_degOf_eq_twice_card_edgesOf TC
  have hC_deg_in : ∀ a : C, degOf TC a = (nbrsOf τ a.1 ∩ C).card := by
    intro a
    unfold degOf
    refine Finset.card_bij (fun b _ => b.1) ?_ ?_ ?_
    · intro b hb; exact Finset.mem_inter.mpr ⟨(mem_nbrsOf τ a.1 b.1).mpr ((mem_nbrsOf TC a b).mp hb), b.2⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro u hu
      obtain ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu
      exact ⟨⟨u, hu2⟩, (mem_nbrsOf TC a ⟨u, hu2⟩).mpr ((mem_nbrsOf τ a.1 u).mp hu1), rfl⟩
  let B : Finset (BinV n × BinV n) := C.biUnion (fun c => (nbrsOf τ c \ C).image (fun v => (c, v)))
  have hB_card : B.card = C.card + 2 := by
    have hdisj : Set.PairwiseDisjoint (C : Set (BinV n))
        (fun c => (nbrsOf τ c \ C).image (fun v => (c, v))) := by
      intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro uv h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, heq2⟩ := Finset.mem_image.mp h2
      exact hne (Prod.mk.inj heq2).1.symm
    rw [Finset.card_biUnion hdisj]
    have hterm_eq : ∀ c ∈ C, ((nbrsOf τ c \ C).image (fun v => (c, v))).card =
        (nbrsOf τ c \ C).card := fun c _ =>
      Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
    rw [Finset.sum_congr rfl hterm_eq]
    have hsplit : ∀ c ∈ C, (nbrsOf τ c \ C).card + (nbrsOf τ c ∩ C).card = 3 := by
      intro c hc
      rw [Finset.card_sdiff_add_card_inter]
      exact hC_deg3 c hc
    have hsum_add : (∑ c ∈ C, (nbrsOf τ c \ C).card) + (∑ c ∈ C, (nbrsOf τ c ∩ C).card) = 3 * C.card := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hsplit, Finset.sum_const, smul_eq_mul, mul_comm]
    have hin_eq : ∑ c ∈ C, (nbrsOf τ c ∩ C).card = ∑ a : C, degOf TC a := by
      rw [← Finset.sum_attach C (fun c => (nbrsOf τ c ∩ C).card)]
      change ∑ a : C, (nbrsOf τ a.1 ∩ C).card = ∑ a : C, degOf TC a
      exact Finset.sum_congr rfl fun a _ => (hC_deg_in a).symm
    have hcardC : Fintype.card C = C.card := Fintype.card_coe C
    omega
  have hB_ge4 : 4 ≤ B.card := by omega
  obtain ⟨B4, hB4_sub, hB4_card⟩ := Finset.exists_subset_card_eq hB_ge4
  let e4 : Fin 4 ≃ B4 := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB4_card])).symm
  have hB_prop : ∀ uv ∈ B, uv.1 ∈ C ∧ uv.2 ∉ C ∧ τ.Adj uv.1 uv.2 ∧ pos uv.2 ≠ x := by
    intro uv huv
    obtain ⟨c, hc, huv'⟩ := Finset.mem_biUnion.mp huv
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp huv'
    obtain ⟨hv_nb, hv_notC⟩ := Finset.mem_sdiff.mp hv
    have hadj_cv : τ.Adj c v := (mem_nbrsOf τ c v).mp hv_nb
    refine ⟨hc, hv_notC, hadj_cv, fun hpos => hv_notC ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v,
      (Finset.mem_filter.mp hc).2.trans (SimpleGraph.Adj.reachable ⟨hadj_cv, (hC_pos c hc).trans hpos.symm⟩)⟩
  obtain ⟨r₁, r₂, hr12, hr_in⟩ := four_vecs_nonneg_inner
    (fun r => pos (e4 r).1.2 - x)
    (fun r => sub_ne_zero.mpr (hB_prop _ (hB4_sub (e4 r).2)).2.2.2)
  let c₁ := (e4 r₁).1.1
  let v₁ := (e4 r₁).1.2
  let c₂ := (e4 r₂).1.1
  let v₂ := (e4 r₂).1.2
  have hp1 := hB_prop (c₁, v₁) (hB4_sub (e4 r₁).2)
  have hp2 := hB_prop (c₂, v₂) (hB4_sub (e4 r₂).2)
  have hpair_ne : (c₁, v₁) ≠ (c₂, v₂) := fun h => hr12 (e4.injective (Subtype.ext h))
  by_cases hc12 : c₁ = c₂
  · have hv12 : v₁ ≠ v₂ := fun h => hpair_ne (Prod.ext hc12 h)
    have h2' : τ.Adj c₁ v₂ := hc12 ▸ hp2.2.2.1
    obtain ⟨w, hw1, hw2, hnb_c1⟩ := fullBin_third_nbr hτ hp1.2.2.1 h2' hv12
    have hw_C : w ∈ C := by
      obtain ⟨b, hb⟩ : ∃ b : C, TC.Adj ⟨c₁, hp1.1⟩ b := by
        obtain ⟨u, hu, hu_ne⟩ : ∃ u ∈ C, u ≠ c₁ := by
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
          by_cases h : a = c₁
          · exact ⟨b, hb, fun h' => hab (h.trans h'.symm)⟩
          · exact ⟨a, ha, h⟩
        obtain ⟨q⟩ := hTC_conn ⟨c₁, hp1.1⟩ ⟨u, hu⟩
        cases q with
        | nil => exact (hu_ne rfl).elim
        | @cons _ b _ hcb _ => exact ⟨b, hcb⟩
      have hb_in : b.1 ∈ ({v₁, v₂, w} : Finset (BinV n)) :=
        hnb_c1 ▸ (mem_nbrsOf τ c₁ b.1).mpr hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
      rcases hb_in with h | h | h
      · exact (hp1.2.1 (h ▸ b.2)).elim
      · exact (hp2.2.1 (h ▸ b.2)).elim
      · exact h ▸ b.2
    obtain ⟨j, hj⟩ := hC_inr c₁ hp1.1
    have hnb_j : nbrsOf τ (.inr j) = {v₁, v₂, w} := hj ▸ hnb_c1
    have hsj : s j = x := hC_pos (.inr j) (hj ▸ hp1.1)
    exact zero_wedge_impossible p τ s hτ hmin j v₁ v₂ w hv12 hw1.symm hw2.symm hnb_j
      (sub_ne_zero.mpr (by rw [hsj]; exact hp1.2.2.2))
      (sub_ne_zero.mpr (by rw [hsj]; exact hp2.2.2.2))
      (by rw [hsj]; exact hC_pos w hw_C)
      (by rw [hsj]; exact hr_in)
  · obtain ⟨wz⟩ := (Finset.mem_filter.mp hp1.1).2.symm.trans (Finset.mem_filter.mp hp2.1).2
    let pz := wz.toPath
    let embZ : Z →g τ := ⟨id, fun h => h.1⟩
    let q : τ.Walk c₁ c₂ := pz.1.map embZ
    have hq_path : q.IsPath := SimpleGraph.Walk.IsPath.mk' (by
      have hsup : q.support = pz.1.support := by simp [q, embZ]
      rw [hsup]; exact pz.2.support_nodup)
    have hq_pos : ∀ u ∈ q.support, pos u = x := by
      intro u hu
      have hsup : q.support = pz.1.support := by simp [q, embZ]
      rw [hsup] at hu
      have hreach : Z.Reachable c₁ u := ⟨pz.1.takeUntil u hu⟩
      exact hC_pos u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hp1.1).2.trans hreach⟩)
    have hq_len : 1 ≤ q.length := by
      by_contra h0
      have hl : q.length = 0 := by omega
      exact hc12 (SimpleGraph.Walk.eq_of_length_eq_zero hl)
    exact zero_cluster_collapse p x q.length hq_len τ s hτ hmin c₁ c₂ v₁ v₂ q hq_path rfl
      hq_pos hp1.2.2.1 hp2.2.2.1 hp1.2.2.2 hp2.2.2.2 hr_in


private lemma pt_ext {p q : Pt} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/- Section 5: Hexagonal Rigidity, Linear Isometries, Internal Tree Classification -/

private lemma hexVec_norm (k : Fin 6) : ‖hexVec k‖ = 1 := by
  have hsq : ‖hexVec k‖ ^ 2 = 1 := by
    rw [pt_norm_sq]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    fin_cases k <;> simp [hexVec, mkPt_zero, mkPt_one] <;> nlinarith [h3]
  nlinarith [norm_nonneg (hexVec k)]

private lemma hexVec_neg (k : Fin 6) : -hexVec k = hexVec (k + 3) := by
  fin_cases k <;> apply pt_ext <;> simp [hexVec, mkPt_zero, mkPt_one] <;> ring

private noncomputable def rotHex (k : Fin 6) (v : Pt) : Pt :=
  mkPt (v 0 * hexVec k 0 + v 1 * hexVec k 1) (-(v 0 * hexVec k 1) + v 1 * hexVec k 0)

private noncomputable def rotHexInv (k : Fin 6) (v : Pt) : Pt :=
  mkPt (v 0 * hexVec k 0 - v 1 * hexVec k 1) (v 0 * hexVec k 1 + v 1 * hexVec k 0)

private lemma rotHex_add (k : Fin 6) (u v : Pt) : rotHex k (u + v) = rotHex k u + rotHex k v := by
  apply pt_ext <;> simp [rotHex, mkPt_zero, mkPt_one] <;> ring

private lemma rotHex_zero (k : Fin 6) : rotHex k 0 = 0 := by
  apply pt_ext <;> simp [rotHex, mkPt_zero, mkPt_one]

private lemma rotHex_norm (k : Fin 6) (v : Pt) : ‖rotHex k v‖ = ‖v‖ := by
  have hsq : ‖rotHex k v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [pt_norm_sq, pt_norm_sq]
    have hk : hexVec k 0 ^ 2 + hexVec k 1 ^ 2 = 1 := by
      rw [← pt_norm_sq, hexVec_norm k]; norm_num
    simp only [rotHex, mkPt_zero, mkPt_one]
    nlinarith [hk]
  nlinarith [norm_nonneg (rotHex k v), norm_nonneg v]

private lemma rotHex_injective (k : Fin 6) : Function.Injective (rotHex k) := by
  intro u v h
  have hsub : rotHex k (u - v) = 0 := by
    apply pt_ext
    · have h0 := congrArg (fun x : Pt => x 0) h
      simp only [rotHex, mkPt_zero, PiLp.sub_apply, PiLp.zero_apply] at h0 ⊢
      linarith
    · have h1 := congrArg (fun x : Pt => x 1) h
      simp only [rotHex, mkPt_one, PiLp.sub_apply, PiLp.zero_apply] at h1 ⊢
      linarith
  have hn : ‖u - v‖ = 0 := by rw [← rotHex_norm k (u - v), hsub, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

private lemma rotHex_hexVec_self (k : Fin 6) : rotHex k (hexVec k) = hexVec 0 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases k <;> apply pt_ext <;> simp [rotHex, hexVec, mkPt_zero, mkPt_one] <;> nlinarith [h3]

private lemma rotHex_hexVec_add2 (k : Fin 6) : rotHex k (hexVec (k + 2)) = hexVec 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases k <;> apply pt_ext <;> simp [rotHex, hexVec, mkPt_zero, mkPt_one] <;> nlinarith [h3]

private lemma rotHex_hexVec_add4 (k : Fin 6) : rotHex k (hexVec (k + 4)) = hexVec 4 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases k <;> apply pt_ext <;> simp [rotHex, hexVec, mkPt_zero, mkPt_one] <;> nlinarith [h3]

private lemma unit_sum_zero_hex0 (e₂ e₃ : Pt)
    (h2 : ‖e₂‖ = 1) (h3 : ‖e₃‖ = 1) (hsum : hexVec 0 + e₂ + e₃ = 0) :
    (e₂ = hexVec 2 ∧ e₃ = hexVec 4) ∨ (e₂ = hexVec 4 ∧ e₃ = hexVec 2) := by
  have h0 : 1 + e₂ 0 + e₃ 0 = 0 := by
    have := congrArg (fun x : Pt => x 0) hsum
    simpa [hexVec, mkPt_zero] using this
  have h1 : e₂ 1 + e₃ 1 = 0 := by
    have := congrArg (fun x : Pt => x 1) hsum
    simpa [hexVec, mkPt_one] using this
  have hn2 : e₂ 0 ^ 2 + e₂ 1 ^ 2 = 1 := by rw [← pt_norm_sq, h2]; norm_num
  have hn3 : e₃ 0 ^ 2 + e₃ 1 ^ 2 = 1 := by rw [← pt_norm_sq, h3]; norm_num
  have he20 : e₂ 0 = -1 / 2 := by
    have hsub : (1 + e₂ 0) ^ 2 + e₂ 1 ^ 2 = 1 := by
      have hx : 1 + e₂ 0 = -e₃ 0 := by linarith
      have hy : e₂ 1 = -e₃ 1 := by linarith
      rw [hx, hy]; linarith
    linarith
  have he30 : e₃ 0 = -1 / 2 := by linarith
  have hsqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have he21_sq : (e₂ 1 - Real.sqrt 3 / 2) * (e₂ 1 + Real.sqrt 3 / 2) = 0 := by nlinarith
  rcases mul_eq_zero.mp he21_sq with hpos | hneg
  · left
    have he21 : e₂ 1 = Real.sqrt 3 / 2 := by linarith
    have he31 : e₃ 1 = -Real.sqrt 3 / 2 := by linarith
    exact ⟨pt_ext (by simp [hexVec, mkPt_zero, he20]) (by simp [hexVec, mkPt_one, he21]),
      pt_ext (by simp [hexVec, mkPt_zero, he30]) (by simp [hexVec, mkPt_one, he31])⟩
  · right
    have he21 : e₂ 1 = -Real.sqrt 3 / 2 := by linarith
    have he31 : e₃ 1 = Real.sqrt 3 / 2 := by linarith
    exact ⟨pt_ext (by simp [hexVec, mkPt_zero, he20]) (by simp [hexVec, mkPt_one, he21]),
      pt_ext (by simp [hexVec, mkPt_zero, he30]) (by simp [hexVec, mkPt_one, he31])⟩

private lemma unit_sum_zero_hex (k : Fin 6) (e₂ e₃ : Pt)
    (h2 : ‖e₂‖ = 1) (h3 : ‖e₃‖ = 1) (hsum : hexVec k + e₂ + e₃ = 0) :
    (e₂ = hexVec (k + 2) ∧ e₃ = hexVec (k + 4)) ∨
    (e₂ = hexVec (k + 4) ∧ e₃ = hexVec (k + 2)) := by
  have hrsum : hexVec 0 + rotHex k e₂ + rotHex k e₃ = 0 := by
    rw [← rotHex_hexVec_self k, ← rotHex_add, ← rotHex_add, hsum, rotHex_zero]
  have hr2 : ‖rotHex k e₂‖ = 1 := by rw [rotHex_norm, h2]
  have hr3 : ‖rotHex k e₃‖ = 1 := by rw [rotHex_norm, h3]
  rcases unit_sum_zero_hex0 (rotHex k e₂) (rotHex k e₃) hr2 hr3 hrsum with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · left
    exact ⟨rotHex_injective k (ha.trans (rotHex_hexVec_add2 k).symm),
      rotHex_injective k (hb.trans (rotHex_hexVec_add4 k).symm)⟩
  · right
    exact ⟨rotHex_injective k (ha.trans (rotHex_hexVec_add4 k).symm),
      rotHex_injective k (hb.trans (rotHex_hexVec_add2 k).symm)⟩

private lemma rotHexInv_add (k : Fin 6) (u v : Pt) :
    rotHexInv k (u + v) = rotHexInv k u + rotHexInv k v := by
  apply pt_ext <;> simp [rotHexInv, mkPt_zero, mkPt_one] <;> ring

private lemma rotHexInv_sub (k : Fin 6) (u v : Pt) :
    rotHexInv k (u - v) = rotHexInv k u - rotHexInv k v := by
  apply pt_ext <;> simp [rotHexInv, mkPt_zero, mkPt_one] <;> ring

private lemma rotHexInv_smul (k : Fin 6) (r : ℝ) (v : Pt) :
    rotHexInv k (r • v) = r • rotHexInv k v := by
  apply pt_ext <;> simp [rotHexInv, mkPt_zero, mkPt_one] <;> ring

private lemma rotHexInv_norm (k : Fin 6) (v : Pt) : ‖rotHexInv k v‖ = ‖v‖ := by
  have hsq : ‖rotHexInv k v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [pt_norm_sq, pt_norm_sq]
    have hk : hexVec k 0 ^ 2 + hexVec k 1 ^ 2 = 1 := by rw [← pt_norm_sq, hexVec_norm k]; norm_num
    simp only [rotHexInv, mkPt_zero, mkPt_one]
    nlinarith [hk]
  nlinarith [norm_nonneg (rotHexInv k v), norm_nonneg v]

private lemma rotHexInv_0 (k : Fin 6) : rotHexInv k (hexVec 0) = hexVec k := by
  fin_cases k <;> apply pt_ext <;> simp [rotHexInv, hexVec, mkPt_zero, mkPt_one]

private lemma rotHexInv_2 (k : Fin 6) : rotHexInv k (hexVec 2) = hexVec (k + 2) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases k <;> apply pt_ext <;> simp [rotHexInv, hexVec, mkPt_zero, mkPt_one] <;> nlinarith [h3]

private lemma rotHexInv_4 (k : Fin 6) : rotHexInv k (hexVec 4) = hexVec (k + 4) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases k <;> apply pt_ext <;> simp [rotHexInv, hexVec, mkPt_zero, mkPt_one] <;> nlinarith [h3]

private lemma exists_linear_isometry_align (e₁ e₂ e₃ : Pt)
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h3 : ‖e₃‖ = 1) (hsum : e₁ + e₂ + e₃ = 0) (k₀ : Fin 6) :
    ∃ L : Pt → Pt,
      (∀ u v, L (u + v) = L u + L v) ∧
      (∀ u v, L (u - v) = L u - L v) ∧
      (∀ r : ℝ, ∀ v, L (r • v) = r • L v) ∧
      (∀ v, ‖L v‖ = ‖v‖) ∧
      L e₁ = hexVec k₀ ∧ L e₂ = hexVec (k₀ + 2) ∧ L e₃ = hexVec (k₀ + 4) := by
  let R0 : Pt → Pt := fun v => mkPt (v 0 * e₁ 0 + v 1 * e₁ 1) (-(v 0 * e₁ 1) + v 1 * e₁ 0)
  have hR0_add : ∀ u v, R0 (u + v) = R0 u + R0 v := fun u v => by
    apply pt_ext <;> simp [R0, mkPt_zero, mkPt_one] <;> ring
  have hR0_sub : ∀ u v, R0 (u - v) = R0 u - R0 v := fun u v => by
    apply pt_ext <;> simp [R0, mkPt_zero, mkPt_one] <;> ring
  have hR0_smul : ∀ r : ℝ, ∀ v, R0 (r • v) = r • R0 v := fun r v => by
    apply pt_ext <;> simp [R0, mkPt_zero, mkPt_one] <;> ring
  have hR0_norm : ∀ v, ‖R0 v‖ = ‖v‖ := fun v => by
    have hsq : ‖R0 v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [pt_norm_sq, pt_norm_sq]
      have he1 : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by rw [← pt_norm_sq, h1]; norm_num
      simp only [R0, mkPt_zero, mkPt_one]
      nlinarith [he1]
    nlinarith [norm_nonneg (R0 v), norm_nonneg v]
  have hR0_e1 : R0 e₁ = hexVec 0 := by
    have he1 : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by rw [← pt_norm_sq, h1]; norm_num
    apply pt_ext <;> simp [R0, hexVec, mkPt_zero, mkPt_one] <;> linarith
  have hR0_zero : R0 0 = 0 := by apply pt_ext <;> simp [R0, mkPt_zero, mkPt_one]
  have hR0_sum : hexVec 0 + R0 e₂ + R0 e₃ = 0 := by
    rw [← hR0_e1, ← hR0_add, ← hR0_add, hsum, hR0_zero]
  rcases unit_sum_zero_hex0 (R0 e₂) (R0 e₃) (by rw [hR0_norm, h2]) (by rw [hR0_norm, h3]) hR0_sum with
    ⟨ha, hb⟩ | ⟨ha, hb⟩
  · refine ⟨fun v => rotHexInv k₀ (R0 v),
      fun u v => by dsimp only; rw [hR0_add, rotHexInv_add],
      fun u v => by dsimp only; rw [hR0_sub, rotHexInv_sub],
      fun r v => by dsimp only; rw [hR0_smul, rotHexInv_smul],
      fun v => by dsimp only; rw [rotHexInv_norm, hR0_norm],
      by dsimp only; rw [hR0_e1, rotHexInv_0],
      by dsimp only; rw [ha, rotHexInv_2],
      by dsimp only; rw [hb, rotHexInv_4]⟩
  · let refl : Pt → Pt := fun v => mkPt (v 0) (-(v 1))
    have hrefl_add : ∀ u v, refl (u + v) = refl u + refl v := fun u v => by
      apply pt_ext <;> (simp [refl, mkPt_zero, mkPt_one]; try ring)
    have hrefl_sub : ∀ u v, refl (u - v) = refl u - refl v := fun u v => by
      apply pt_ext <;> (simp [refl, mkPt_zero, mkPt_one]; try ring)
    have hrefl_smul : ∀ r : ℝ, ∀ v, refl (r • v) = r • refl v := fun r v => by
      apply pt_ext <;> simp [refl, mkPt_zero, mkPt_one]
    have hrefl_norm : ∀ v, ‖refl v‖ = ‖v‖ := fun v => by
      have hsq : ‖refl v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [pt_norm_sq, pt_norm_sq]; simp [refl, mkPt_zero, mkPt_one]
      nlinarith [norm_nonneg (refl v), norm_nonneg v]
    have hrefl_0 : refl (hexVec 0) = hexVec 0 := by apply pt_ext <;> simp [refl, hexVec, mkPt_zero, mkPt_one]
    have hrefl_2 : refl (hexVec 2) = hexVec 4 := by
      apply pt_ext <;> (simp [refl, hexVec, mkPt_zero, mkPt_one]; try ring)
    have hrefl_4 : refl (hexVec 4) = hexVec 2 := by
      apply pt_ext <;> (simp [refl, hexVec, mkPt_zero, mkPt_one]; try ring)
    refine ⟨fun v => rotHexInv k₀ (refl (R0 v)),
      fun u v => by dsimp only; rw [hR0_add, hrefl_add, rotHexInv_add],
      fun u v => by dsimp only; rw [hR0_sub, hrefl_sub, rotHexInv_sub],
      fun r v => by dsimp only; rw [hR0_smul, hrefl_smul, rotHexInv_smul],
      fun v => by dsimp only; rw [rotHexInv_norm, hrefl_norm, hR0_norm],
      by dsimp only; rw [hR0_e1, hrefl_0, rotHexInv_0],
      by dsimp only; rw [ha, hrefl_4, rotHexInv_2],
      by dsimp only; rw [hb, hrefl_2, rotHexInv_4]⟩

private noncomputable def unitDir (a b : Pt) : Pt := ‖b - a‖⁻¹ • (b - a)

private lemma unitDir_norm {a b : Pt} (h : b ≠ a) : ‖unitDir a b‖ = 1 := by
  have hn : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  simp [unitDir, norm_smul, hn]

private lemma unitDir_symm (a b : Pt) : unitDir b a = -unitDir a b := by
  unfold unitDir
  rw [show a - b = -(b - a) by abel, norm_neg, smul_neg]

private lemma eq_add_dist_smul_unitDir {a b : Pt} (h : b ≠ a) :
    b = a + dist a b • unitDir a b := by
  have hn : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  unfold unitDir
  rw [dist_comm, dist_eq_norm, smul_smul, mul_inv_cancel₀ hn, one_smul, add_sub_cancel]

private lemma eq_add_smul_of_dir {a b : Pt} (h : b ≠ a) {k : Fin 6}
    (hd : unitDir a b = hexVec k) : b = a + dist a b • hexVec k := by
  have := eq_add_dist_smul_unitDir h
  rwa [hd] at this

/- Internal tree & weight decomposition for IsFullBin -/

private def intTree {n : ℕ} (τ : SimpleGraph (BinV n)) : SimpleGraph (Fin (n - 2)) where
  Adj j₁ j₂ := τ.Adj (.inr j₁) (.inr j₂)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => τ.ne_of_adj h rfl⟩

private lemma intTree_isTree {n : ℕ} (hn : 3 ≤ n) {τ : SimpleGraph (BinV n)}
    (hτ : IsFullBin n τ) : (intTree τ).IsTree := by
  have hconn : (intTree τ).Connected := by
    have : Nonempty (Fin (n - 2)) := ⟨⟨0, by omega⟩⟩
    refine ⟨fun j₁ j₂ => ?_⟩
    obtain ⟨w⟩ := hτ.1.connected (.inr j₁) (.inr j₂)
    let p := w.toPath
    have hno_inl : ∀ u ∈ p.1.support, ∃ j, u = .inr j := by
      intro u hu
      cases u with
      | inr j => exact ⟨j, rfl⟩
      | inl i =>
        have h2 := walk_internal_degOf_ge_two τ p.1 p.2 hu (by simp) (by simp)
        have h1 := hτ.2.1 i
        omega
    have hlift : ∀ {a b : BinV n} (q : τ.Walk a b),
        (∀ u ∈ q.support, ∃ j, u = .inr j) →
        ∀ (ja jb : Fin (n - 2)), a = .inr ja → b = .inr jb → (intTree τ).Reachable ja jb := by
      intro a b q
      induction q with
      | nil =>
        intro _ ja jb ha hb
        have : ja = jb := Sum.inr.inj (ha.symm.trans hb)
        rw [this]
      | @cons x y z hxy rest ih =>
        intro hsup ja jb hx hz
        subst hx
        obtain ⟨jy, hy⟩ := hsup y (by
          rw [SimpleGraph.Walk.support_cons, List.mem_cons]
          exact Or.inr (SimpleGraph.Walk.start_mem_support rest))
        subst hy
        exact (SimpleGraph.Adj.reachable (G := intTree τ) hxy).trans
          (ih (fun u hu => hsup u (by rw [SimpleGraph.Walk.support_cons, List.mem_cons]; exact Or.inr hu))
            jy jb rfl hz)
    exact hlift p.1 hno_inl j₁ j₂ rfl rfl
  have hacyc : (intTree τ).IsAcyclic := by
    intro j q hcyc
    let emb : intTree τ →g τ := ⟨Sum.inr, fun h => h⟩
    exact hτ.1.isAcyclic (q.map emb) (hcyc.map Sum.inr_injective)
  exact ⟨hconn, hacyc⟩

private noncomputable def termParent {n : ℕ} (hn : 3 ≤ n) {τ : SimpleGraph (BinV n)}
    (hτ : IsFullBin n τ) (i : Fin n) : Fin (n - 2) :=
  (show ∃ j : Fin (n - 2), τ.Adj (.inl i) (.inr j) by
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (hτ.2.1 i)
    have hadj : τ.Adj (.inl i) u := (mem_nbrsOf τ (.inl i) u).mp (hu ▸ Finset.mem_singleton_self u)
    cases u with
    | inl i' => exact (fullBin_no_term_adj hn hτ i i' hadj).elim
    | inr j => exact ⟨j, hadj⟩).choose

private lemma termParent_adj {n : ℕ} (hn : 3 ≤ n) {τ : SimpleGraph (BinV n)}
    (hτ : IsFullBin n τ) (i : Fin n) : τ.Adj (.inl i) (.inr (termParent hn hτ i)) :=
  (show ∃ j : Fin (n - 2), τ.Adj (.inl i) (.inr j) by
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (hτ.2.1 i)
    have hadj : τ.Adj (.inl i) u := (mem_nbrsOf τ (.inl i) u).mp (hu ▸ Finset.mem_singleton_self u)
    cases u with
    | inl i' => exact (fullBin_no_term_adj hn hτ i i' hadj).elim
    | inr j => exact ⟨j, hadj⟩).choose_spec

private lemma termParent_unique {n : ℕ} (hn : 3 ≤ n) {τ : SimpleGraph (BinV n)}
    (hτ : IsFullBin n τ) {i : Fin n} {j : Fin (n - 2)} (hadj : τ.Adj (.inl i) (.inr j)) :
    termParent hn hτ i = j := by
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (hτ.2.1 i)
  have h1 : (Sum.inr (termParent hn hτ i) : BinV n) = u :=
    Finset.mem_singleton.mp (hu ▸ (mem_nbrsOf τ (.inl i) _).mpr (termParent_adj hn hτ i))
  have h2 : (Sum.inr j : BinV n) = u :=
    Finset.mem_singleton.mp (hu ▸ (mem_nbrsOf τ (.inl i) _).mpr hadj)
  exact Sum.inr.inj (h1.trans h2.symm)

private lemma binWeight_decomp {n : ℕ} (hn : 3 ≤ n) (p : Fin n → Pt)
    (τ : SimpleGraph (BinV n)) (s : Fin (n - 2) → Pt) (hτ : IsFullBin n τ) :
    binWeight p τ s =
      (∑ i : Fin n, dist (p i) (s (termParent hn hτ i))) + graphWeight (intTree τ) s := by
  let inrEmb : Fin (n - 2) ↪ BinV n := ⟨Sum.inr, Sum.inr_injective⟩
  let ET : Finset (Sym2 (BinV n)) :=
    Finset.univ.image (fun i : Fin n => s((.inl i : BinV n), .inr (termParent hn hτ i)))
  let EI : Finset (Sym2 (BinV n)) := (edgesOf (intTree τ)).map inrEmb.sym2Map
  have hdisj : Disjoint ET EI := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨t, _, heq⟩ := Finset.mem_map.mp h2
    induction t using Sym2.inductionOn with
    | _ j₁ j₂ =>
      change s((.inr j₁ : BinV n), .inr j₂) = s(.inl i, .inr (termParent hn hτ i)) at heq
      rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
  have hunion : edgesOf τ = ET ∪ EI := by
    ext e
    simp only [mem_edgesOf, Finset.mem_union, ET, EI, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_map]
    induction e using Sym2.inductionOn with
    | _ u v =>
      constructor
      · intro huv
        cases u with
        | inl i =>
          cases v with
          | inl i' => exact (fullBin_no_term_adj hn hτ i i' huv).elim
          | inr j =>
            left
            exact ⟨i, by rw [termParent_unique hn hτ huv]⟩
        | inr j =>
          cases v with
          | inl i =>
            left
            exact ⟨i, by rw [termParent_unique hn hτ huv.symm, Sym2.eq_swap]⟩
          | inr j' =>
            right
            exact ⟨s(j, j'), huv, rfl⟩
      · rintro (⟨i, heq⟩ | ⟨t, ht, heq⟩)
        · rw [← heq]
          exact termParent_adj hn hτ i
        · induction t using Sym2.inductionOn with
          | _ j₁ j₂ =>
            rw [← heq]
            exact ht
  have hinj_T : Function.Injective (fun i : Fin n => s((.inl i : BinV n), .inr (termParent hn hτ i))) := by
    intro i₁ i₂ h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Sum.inl.inj h1
    · cases h1
  unfold binWeight graphWeight
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => hinj_T h), Finset.sum_map]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  induction t using Sym2.inductionOn with | _ j₁ j₂ => rfl

private lemma fullBin_leaf_internal_nbrs {n : ℕ} {τ : SimpleGraph (BinV n)} (hτ : IsFullBin n τ)
    {j jp : Fin (n - 2)} (hadj : (intTree τ).Adj j jp) (hdeg1 : degOf (intTree τ) j = 1) :
    ∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ nbrsOf τ (.inr j) = {.inr jp, .inl i₁, .inl i₂} := by
  have hjp_mem : (Sum.inr jp : BinV n) ∈ nbrsOf τ (.inr j) := (mem_nbrsOf τ _ _).mpr hadj
  have hnb_int : nbrsOf (intTree τ) j = {jp} := by
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hdeg1
    have hmem : jp ∈ ({u} : Finset (Fin (n - 2))) := hu ▸ (mem_nbrsOf (intTree τ) j jp).mpr hadj
    rw [← Finset.mem_singleton.mp hmem] at hu
    exact hu
  have her_card : ((nbrsOf τ (.inr j)).erase (.inr jp)).card = 2 := by
    rw [Finset.card_erase_of_mem hjp_mem]
    have h3 : (nbrsOf τ (.inr j)).card = 3 := hτ.2.2 j
    omega
  obtain ⟨u₁, u₂, hu12, her⟩ := Finset.card_eq_two.mp her_card
  have hu_inl : ∀ u ∈ ({u₁, u₂} : Finset (BinV n)), ∃ i : Fin n, u = .inl i := by
    intro u hu
    have hmem : u ∈ (nbrsOf τ (.inr j)).erase (.inr jp) := her ▸ hu
    obtain ⟨hne, hadj_u⟩ := Finset.mem_erase.mp hmem
    cases u with
    | inl i => exact ⟨i, rfl⟩
    | inr k =>
      have hk : k ∈ ({jp} : Finset (Fin (n - 2))) :=
        hnb_int ▸ (mem_nbrsOf (intTree τ) j k).mpr ((mem_nbrsOf τ _ _).mp hadj_u)
      exact (hne (congrArg Sum.inr (Finset.mem_singleton.mp hk))).elim
  obtain ⟨i₁, rfl⟩ := hu_inl u₁ (by simp)
  obtain ⟨i₂, rfl⟩ := hu_inl u₂ (by simp)
  refine ⟨i₁, i₂, fun h => hu12 (congrArg Sum.inl h), ?_⟩
  rw [← Finset.insert_erase hjp_mem, her]

private lemma fullBin_deg2_internal_nbrs {n : ℕ} {τ : SimpleGraph (BinV n)} (hτ : IsFullBin n τ)
    {j ja jb : Fin (n - 2)} (hab : ja ≠ jb)
    (ha : (intTree τ).Adj j ja) (hb : (intTree τ).Adj j jb) (hdeg2 : degOf (intTree τ) j = 2) :
    ∃ i : Fin n, nbrsOf τ (.inr j) = {.inr ja, .inr jb, .inl i} := by
  have hnb_int : nbrsOf (intTree τ) j = {ja, jb} := by
    have hsub : ({ja, jb} : Finset (Fin (n - 2))) ⊆ nbrsOf (intTree τ) j := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (mem_nbrsOf (intTree τ) j x).mpr ha
      · exact (mem_nbrsOf (intTree τ) j x).mpr hb
    have hc2 : ({ja, jb} : Finset (Fin (n - 2))).card = 2 := Finset.card_pair hab
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc2]; exact hdeg2.le)).symm
  have hsub : ({.inr ja, .inr jb} : Finset (BinV n)) ⊆ nbrsOf τ (.inr j) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (mem_nbrsOf τ _ _).mpr ha
    · exact (mem_nbrsOf τ _ _).mpr hb
  have hdiff_card : (nbrsOf τ (.inr j) \ {.inr ja, .inr jb}).card = 1 := by
    have hs := Finset.card_sdiff_add_card_eq_card hsub
    have h3 : (nbrsOf τ (.inr j)).card = 3 := hτ.2.2 j
    have hc2 : ({.inr ja, .inr jb} : Finset (BinV n)).card =
        2 := Finset.card_pair (fun h => hab (Sum.inr.inj h))
    omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hdiff_card
  have hu_mem : u ∈ nbrsOf τ (.inr j) \ {.inr ja, .inr jb} := hu ▸ Finset.mem_singleton_self u
  obtain ⟨hu_nb, hu_not⟩ := Finset.mem_sdiff.mp hu_mem
  cases u with
  | inr k =>
    have hk : k ∈ ({ja, jb} : Finset (Fin (n - 2))) :=
      hnb_int ▸ (mem_nbrsOf (intTree τ) j k).mpr ((mem_nbrsOf τ _ _).mp hu_nb)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp at hu_not
  | inl i =>
    refine ⟨i, ?_⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      by_cases h1 : x = .inr ja
      · exact Or.inl h1
      · by_cases h2 : x = .inr jb
        · exact Or.inr (Or.inl h2)
        · right; right
          have : x ∈ nbrsOf τ (.inr j) \ {.inr ja, .inr jb} :=
            Finset.mem_sdiff.mpr ⟨hx, by simp [h1, h2]⟩
          exact Finset.mem_singleton.mp (hu ▸ this)
    · rintro (rfl | rfl | rfl)
      · exact (mem_nbrsOf τ _ _).mpr ha
      · exact (mem_nbrsOf τ _ _).mpr hb
      · exact hu_nb

/- Propagation helper: from a known outgoing direction hexVec k at internal vertex j,
   propagate to the other two neighbors using 120-degree stationarity! -/

private def IsStationary {n : ℕ} (p : Fin n → Pt) (τ : SimpleGraph (BinV n))
    (s : Fin (n - 2) → Pt) : Prop :=
  (∀ u v : BinV n, τ.Adj u v → Sum.elim p s u ≠ Sum.elim p s v) ∧
  (∀ (j : Fin (n - 2)) (u₁ u₂ u₃ : BinV n),
    u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ →
    nbrsOf τ (.inr j) = {u₁, u₂, u₃} →
    unitDir (s j) (Sum.elim p s u₁) + unitDir (s j) (Sum.elim p s u₂) +
      unitDir (s j) (Sum.elim p s u₃) = 0)

private lemma isStationary_map_affine {n : ℕ} (p : Fin n → Pt) (τ : SimpleGraph (BinV n))
    (s : Fin (n - 2) → Pt) (hstat : IsStationary p τ s)
    (c : Pt) (L : Pt → Pt)
    (hadd : ∀ u v, L (u + v) = L u + L v)
    (hsub : ∀ u v, L (u - v) = L u - L v)
    (hsmul : ∀ r : ℝ, ∀ v, L (r • v) = r • L v)
    (hnorm : ∀ v, ‖L v‖ = ‖v‖) :
    let φ : Pt → Pt := fun x => L (x - c)
    IsStationary (φ ∘ p) τ (φ ∘ s) := by
  intro φ
  have hdist : ∀ x y, dist (φ x) (φ y) = dist x y := fun x y => by
    simp only [φ, dist_eq_norm, ← hsub, sub_sub_sub_cancel_right, hnorm]
  have hsub_φ : ∀ x y, φ x - φ y = L (x - y) := fun x y => by
    simp only [φ, ← hsub, sub_sub_sub_cancel_right]
  have helim : ∀ u : BinV n, Sum.elim (φ ∘ p) (φ ∘ s) u = φ (Sum.elim p s u) := fun u => by
    cases u <;> rfl
  have hdir : ∀ x y, unitDir (φ x) (φ y) = L (unitDir x y) := fun x y => by
    unfold unitDir
    rw [hsub_φ, hnorm, hsmul]
  have hL0 : L 0 = 0 := by
    have := hsmul 0 0; simpa using this
  refine ⟨fun u v huv heq => ?_, fun j u₁ u₂ u₃ h12 h13 h23 hnb => ?_⟩
  · have hd : dist (Sum.elim p s u) (Sum.elim p s v) = 0 := by
      rw [← hdist, ← helim, ← helim, heq, dist_self]
    exact hstat.1 u v huv (dist_eq_zero.mp hd)
  · simp only [helim, Function.comp_apply, hdir]
    rw [← hadd, ← hadd, hstat.2 j u₁ u₂ u₃ h12 h13 h23 hnb, hL0]

private lemma stationarity_propagate {n : ℕ} {p : Fin n → Pt} {τ : SimpleGraph (BinV n)}
    {s : Fin (n - 2) → Pt} (hstat : IsStationary p τ s)
    {j : Fin (n - 2)} {u₁ u₂ u₃ : BinV n}
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hnb : nbrsOf τ (.inr j) = {u₁, u₂, u₃})
    {k : Fin 6} (hdir1 : unitDir (s j) (Sum.elim p s u₁) = hexVec k) :
    (unitDir (s j) (Sum.elim p s u₂) = hexVec (k + 2) ∧
     unitDir (s j) (Sum.elim p s u₃) = hexVec (k + 4)) ∨
    (unitDir (s j) (Sum.elim p s u₂) = hexVec (k + 4) ∧
     unitDir (s j) (Sum.elim p s u₃) = hexVec (k + 2)) := by
  have hadj2 : τ.Adj (.inr j) u₂ := (mem_nbrsOf τ (.inr j) u₂).mp (hnb ▸ by simp)
  have hadj3 : τ.Adj (.inr j) u₃ := (mem_nbrsOf τ (.inr j) u₃).mp (hnb ▸ by simp)
  have hne2 : Sum.elim p s u₂ ≠ s j := (hstat.1 (.inr j) u₂ hadj2).symm
  have hne3 : Sum.elim p s u₃ ≠ s j := (hstat.1 (.inr j) u₃ hadj3).symm
  have hsum := hstat.2 j u₁ u₂ u₃ h12 h13 h23 hnb
  rw [hdir1] at hsum
  exact unit_sum_zero_hex k _ _ (unitDir_norm hne2) (unitDir_norm hne3) hsum

/- Leaf-terminal propagation: if internal leaf j has parent jp with unitDir (s jp) (s j) = hexVec k,
   then its two terminals are s j + a • hexVec (k + 1) and s j + b • hexVec (k + 5) (unordered)! -/

private lemma leaf_terminals_hex {n : ℕ} {p : Fin n → Pt} {τ : SimpleGraph (BinV n)}
    {s : Fin (n - 2) → Pt} (hτ : IsFullBin n τ) (hstat : IsStationary p τ s)
    {j jp : Fin (n - 2)} (hadj : (intTree τ).Adj j jp) (hdeg1 : degOf (intTree τ) j = 1)
    {k : Fin 6} (hdir : unitDir (s jp) (s j) = hexVec k) :
    ∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧
      τ.Adj (.inl i₁) (.inr j) ∧ τ.Adj (.inl i₂) (.inr j) ∧
      p i₁ = s j + dist (p i₁) (s j) • hexVec (k + 1) ∧
      p i₂ = s j + dist (p i₂) (s j) • hexVec (k + 5) := by
  obtain ⟨ia, ib, hab, hnb⟩ := fullBin_leaf_internal_nbrs hτ hadj hdeg1
  have hback : unitDir (s j) (s jp) = hexVec (k + 3) := by
    rw [unitDir_symm, hdir, hexVec_neg]
  have hprop := stationarity_propagate hstat (by simp) (by simp)
    (fun h => hab (Sum.inl.inj h)) hnb hback
  have hadj_a : τ.Adj (.inl ia) (.inr j) := ((mem_nbrsOf τ (.inr j) (.inl ia)).mp (hnb ▸ by simp)).symm
  have hadj_b : τ.Adj (.inl ib) (.inr j) := ((mem_nbrsOf τ (.inr j) (.inl ib)).mp (hnb ▸ by simp)).symm
  have hne_a : p ia ≠ s j := hstat.1 (.inl ia) (.inr j) hadj_a
  have hne_b : p ib ≠ s j := hstat.1 (.inl ib) (.inr j) hadj_b
  have hpa := eq_add_dist_smul_unitDir hne_a
  have hpb := eq_add_dist_smul_unitDir hne_b
  have hk5 : (k + 3 : Fin 6) + 2 = k + 5 := by fin_cases k <;> decide
  have hk1 : (k + 3 : Fin 6) + 4 = k + 1 := by fin_cases k <;> decide
  rcases hprop with ⟨ha5, hb1⟩ | ⟨ha1, hb5⟩
  · change unitDir (s j) (p ia) = hexVec (k + 3 + 2) at ha5
    change unitDir (s j) (p ib) = hexVec (k + 3 + 4) at hb1
    refine ⟨ib, ia, hab.symm, hadj_b, hadj_a, ?_, ?_⟩
    · calc p ib = s j + dist (s j) (p ib) • unitDir (s j) (p ib) := hpb
        _ = s j + dist (p ib) (s j) • hexVec (k + 1) := by rw [dist_comm, hb1, hk1]
    · calc p ia = s j + dist (s j) (p ia) • unitDir (s j) (p ia) := hpa
        _ = s j + dist (p ia) (s j) • hexVec (k + 5) := by rw [dist_comm, ha5, hk5]
  · change unitDir (s j) (p ia) = hexVec (k + 3 + 4) at ha1
    change unitDir (s j) (p ib) = hexVec (k + 3 + 2) at hb5
    refine ⟨ia, ib, hab, hadj_a, hadj_b, ?_, ?_⟩
    · calc p ia = s j + dist (s j) (p ia) • unitDir (s j) (p ia) := hpa
        _ = s j + dist (p ia) (s j) • hexVec (k + 1) := by rw [dist_comm, ha1, hk1]
    · calc p ib = s j + dist (s j) (p ib) • unitDir (s j) (p ib) := hpb
        _ = s j + dist (p ib) (s j) • hexVec (k + 5) := by rw [dist_comm, hb5, hk5]

private lemma binWeight_map_isometry {n : ℕ} (p : Fin n → Pt) (τ : SimpleGraph (BinV n))
    (s : Fin (n - 2) → Pt) (φ : Pt → Pt) (hφ : ∀ x y, dist (φ x) (φ y) = dist x y) :
    binWeight (φ ∘ p) τ (φ ∘ s) = binWeight p τ s := by
  unfold binWeight graphWeight
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Sym2.inductionOn with
  | _ u v =>
    change dist (Sum.elim (φ ∘ p) (φ ∘ s) u) (Sum.elim (φ ∘ p) (φ ∘ s) v) =
      dist (Sum.elim p s u) (Sum.elim p s v)
    cases u <;> cases v <;> exact hφ _ _

/- Classification of n = 4 (reduces to pollak_four!), n = 5 (reduces to H1!), n = 6 (H2, H3, H4!) -/

private lemma fullBin_four_stationary (p : Fin 4 → Pt)
    (τ : SimpleGraph (BinV 4)) (s : Fin 2 → Pt)
    (hτ : IsFullBin 4 τ) (hstat : IsStationary p τ s)
    (hpollak : ∀ a b c d e : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ e →
      Real.sqrt 3 / 2 * mstLength (Finset.image (pts4 ![a, b, c, d, e]) Finset.univ) ≤
        a + b + c + d + e) :
    Real.sqrt 3 / 2 * mstLength (Finset.image p Finset.univ) ≤ binWeight p τ s := by
  have htree := intTree_isTree (by omega) hτ
  have hadj01 : (intTree τ).Adj 0 1 := by
    have hcard := card_edgesOf_tree (intTree τ) htree
    simp only [Fintype.card_fin] at hcard
    have hpos : 1 ≤ degOf (intTree τ) 0 := tree_degOf_pos (intTree τ) htree (by simp) 0
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    have h0j : (intTree τ).Adj 0 j := (mem_nbrsOf (intTree τ) 0 j).mp hj
    fin_cases j
    · exact ((intTree τ).ne_of_adj h0j rfl).elim
    · exact h0j
  have hdeg0 : degOf (intTree τ) 0 = 1 := by
    have h1 := tree_degOf_pos (intTree τ) htree (by simp) 0
    have h2 : degOf (intTree τ) 0 ≤ 1 := by
      unfold degOf
      have hsub : nbrsOf (intTree τ) 0 ⊆ ({1} : Finset (Fin 2)) := by
        intro j hj
        have h0j := (mem_nbrsOf (intTree τ) 0 j).mp hj
        fin_cases j
        · exact ((intTree τ).ne_of_adj h0j rfl).elim
        · simp
      exact (Finset.card_le_card hsub).trans (by simp)
    omega
  have hdeg1 : degOf (intTree τ) 1 = 1 := by
    have hsum : degOf (intTree τ) 0 + degOf (intTree τ) 1 = 2 * (edgesOf (intTree τ)).card := by
      have h0 := sum_degOf_eq_twice_card_edgesOf (intTree τ)
      change ∑ j : Fin 2, degOf (intTree τ) j = 2 * (edgesOf (intTree τ)).card at h0
      rwa [Fin.sum_univ_two] at h0
    have hce := card_edgesOf_tree (intTree τ) htree
    simp only [Fintype.card_fin] at hce
    omega
  obtain ⟨i₁, i₂, h12, hnb0⟩ := fullBin_leaf_internal_nbrs hτ hadj01 hdeg0
  have hne01 : s 1 ≠ s 0 := (hstat.1 (.inr 0) (.inr 1) hadj01).symm
  have hne0a : p i₁ ≠ s 0 := (hstat.1 (.inr 0) (.inl i₁) ((mem_nbrsOf τ _ _).mp (hnb0 ▸ by simp))).symm
  have hne0b : p i₂ ≠ s 0 := (hstat.1 (.inr 0) (.inl i₂) ((mem_nbrsOf τ _ _).mp (hnb0 ▸ by simp))).symm
  have hsum0 := hstat.2 0 (.inr 1) (.inl i₁) (.inl i₂) (by simp) (by simp)
    (fun h => h12 (Sum.inl.inj h)) hnb0
  obtain ⟨L, hLadd, hLsub, hLsmul, hLnorm, hLe1, hLe2, hLe3⟩ :=
    exists_linear_isometry_align (unitDir (s 0) (s 1)) (unitDir (s 0) (p i₁))
      (unitDir (s 0) (p i₂)) (unitDir_norm hne01) (unitDir_norm hne0a) (unitDir_norm hne0b)
      hsum0 0
  let φ : Pt → Pt := fun x => L (x - s 0)
  have hφ_dist : ∀ x y, dist (φ x) (φ y) = dist x y := fun x y => by
    simp only [φ, dist_eq_norm, ← hLsub, sub_sub_sub_cancel_right, hLnorm]
  let p' := φ ∘ p
  let s' := φ ∘ s
  have hstat' : IsStationary p' τ s' := isStationary_map_affine p τ s hstat (s 0) L hLadd hLsub hLsmul hLnorm
  have hs'0 : s' 0 = 0 := by
    change L (s 0 - s 0) = 0; rw [sub_self]; have := hLsmul 0 0; simpa using this
  have hdir_map : ∀ x y, unitDir (φ x) (φ y) = L (unitDir x y) := fun x y => by
    unfold unitDir; simp only [φ, ← hLsub, sub_sub_sub_cancel_right, hLnorm, hLsmul]
  have hs'1_dir : unitDir (s' 0) (s' 1) = hexVec 0 := (hdir_map (s 0) (s 1)).trans hLe1
  have hp'1_dir : unitDir (s' 0) (p' i₁) = hexVec 2 := (hdir_map (s 0) (p i₁)).trans hLe2
  have hp'2_dir : unitDir (s' 0) (p' i₂) = hexVec 4 := (hdir_map (s 0) (p i₂)).trans hLe3
  have hne'01 : s' 1 ≠ s' 0 := (hstat'.1 (.inr 0) (.inr 1) hadj01).symm
  have hne'0a : p' i₁ ≠ s' 0 := (hstat'.1 (.inr 0) (.inl i₁) ((mem_nbrsOf τ _ _).mp (hnb0 ▸ by simp))).symm
  have hne'0b : p' i₂ ≠ s' 0 := (hstat'.1 (.inr 0) (.inl i₂) ((mem_nbrsOf τ _ _).mp (hnb0 ▸ by simp))).symm
  obtain ⟨i₃, i₄, h34, hadj3, hadj4, hp'3, hp'4⟩ :=
    leaf_terminals_hex hτ hstat' hadj01.symm hdeg1 hs'1_dir
  have hadj1 : τ.Adj (.inl i₁) (.inr 0) := ((mem_nbrsOf τ _ _).mp (hnb0 ▸ by simp)).symm
  have hadj2 : τ.Adj (.inl i₂) (.inr 0) := ((mem_nbrsOf τ _ _).mp (hnb0 ▸ by simp)).symm
  have hpar1 : termParent (by omega) hτ i₁ = 0 := termParent_unique (by omega) hτ hadj1
  have hpar2 : termParent (by omega) hτ i₂ = 0 := termParent_unique (by omega) hτ hadj2
  have hpar3 : termParent (by omega) hτ i₃ = 1 := termParent_unique (by omega) hτ hadj3
  have hpar4 : termParent (by omega) hτ i₄ = 1 := termParent_unique (by omega) hτ hadj4
  have h13 : i₁ ≠ i₃ := fun h => absurd (hpar1.symm.trans (h.symm ▸ hpar3)) (by decide)
  have h14 : i₁ ≠ i₄ := fun h => absurd (hpar1.symm.trans (h.symm ▸ hpar4)) (by decide)
  have h23 : i₂ ≠ i₃ := fun h => absurd (hpar2.symm.trans (h.symm ▸ hpar3)) (by decide)
  have h24 : i₂ ≠ i₄ := fun h => absurd (hpar2.symm.trans (h.symm ▸ hpar4)) (by decide)
  have huniv4 : (Finset.univ : Finset (Fin 4)) = {i₁, i₂, i₃, i₄} := by
    have hc : ({i₁, i₂, i₃, i₄} : Finset (Fin 4)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
    exact (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hc])).symm
  let a := dist (p' i₁) (s' 0)
  let b := dist (p' i₂) (s' 0)
  let c := dist (s' 0) (s' 1)
  let d := dist (p' i₃) (s' 1)
  let e := dist (p' i₄) (s' 1)
  have hs'1_eq : s' 1 = c • hexVec 0 := by
    have := eq_add_smul_of_dir hne'01 hs'1_dir
    change s' 1 = s' 0 + c • hexVec 0 at this
    rwa [hs'0, zero_add] at this
  have hp'1_eq : p' i₁ = a • hexVec 2 := by
    have := eq_add_smul_of_dir hne'0a hp'1_dir
    rw [dist_comm] at this
    change p' i₁ = s' 0 + a • hexVec 2 at this
    rwa [hs'0, zero_add] at this
  have hp'2_eq : p' i₂ = b • hexVec 4 := by
    have := eq_add_smul_of_dir hne'0b hp'2_dir
    rw [dist_comm] at this
    change p' i₂ = s' 0 + b • hexVec 4 at this
    rwa [hs'0, zero_add] at this
  have hp'3_eq : p' i₃ = c • hexVec 0 + d • hexVec 1 := by
    simpa [hs'1_eq, d] using hp'3
  have hp'4_eq : p' i₄ = c • hexVec 0 + e • hexVec 5 := by
    simpa [hs'1_eq, e] using hp'4
  have himg_eq : Finset.image p' Finset.univ = Finset.image (pts4 ![a, b, c, d, e]) Finset.univ := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      have hi : i ∈ ({i₁, i₂, i₃, i₄} : Finset (Fin 4)) := huniv4 ▸ Finset.mem_univ i
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact ⟨0, by simp [pts4, hp'1_eq]⟩
      · exact ⟨1, by simp [pts4, hp'2_eq]⟩
      · exact ⟨2, by simp [pts4, hp'3_eq]⟩
      · exact ⟨3, by simp [pts4, hp'4_eq]⟩
    · rintro ⟨k, rfl⟩
      fin_cases k
      · exact ⟨i₁, by simp [pts4, hp'1_eq]⟩
      · exact ⟨i₂, by simp [pts4, hp'2_eq]⟩
      · exact ⟨i₃, by simp [pts4, hp'3_eq]⟩
      · exact ⟨i₄, by simp [pts4, hp'4_eq]⟩
  have hwt_eq : binWeight p' τ s' = a + b + c + d + e := by
    rw [binWeight_decomp (by omega) p' τ s' hτ, huniv4,
      Finset.sum_insert (by simp [h12, h13, h14]),
      Finset.sum_insert (by simp [h23, h24]), Finset.sum_pair h34,
      hpar1, hpar2, hpar3, hpar4]
    have hedg : edgesOf (intTree τ) = {s(0, 1)} := by
      have hce := card_edgesOf_tree (intTree τ) htree
      simp only [Fintype.card_fin] at hce
      have hsub : ({s(0, 1)} : Finset (Sym2 (Fin 2))) ⊆ edgesOf (intTree τ) := by
        intro t ht; rw [Finset.mem_singleton.mp ht]; exact (mem_edgesOf (intTree τ) _).mpr hadj01
      exact (Finset.eq_of_subset_of_card_le hsub (by simp; omega)).symm
    unfold graphWeight
    rw [hedg, Finset.sum_singleton]
    change a + (b + (d + e)) + c = a + b + c + d + e
    ring
  have hmst : mstLength (Finset.image p' Finset.univ) = mstLength (Finset.image p Finset.univ) := by
    have : Finset.image p' Finset.univ = (Finset.image p Finset.univ).image φ := by
      rw [Finset.image_image]
    rw [this]
    exact mstLength_image_isometry _ φ hφ_dist
  rw [← hmst, himg_eq, ← binWeight_map_isometry p τ s φ hφ_dist, hwt_eq]
  exact hpollak a b c d e dist_nonneg dist_nonneg dist_nonneg dist_nonneg dist_nonneg

private lemma tree_fin3_center (T : SimpleGraph (Fin 3)) (hT : T.IsTree) :
    ∃ j₁ j₂ j₃ : Fin 3, j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ ∧
      T.Adj j₂ j₁ ∧ T.Adj j₂ j₃ ∧ degOf T j₂ = 2 ∧ degOf T j₁ = 1 ∧ degOf T j₃ = 1 := by
  have hsum := sum_degOf_eq_twice_card_edgesOf T
  have hce := card_edgesOf_tree T hT
  simp only [Fintype.card_fin, Fin.sum_univ_three] at hsum hce
  have hd0 := tree_degOf_pos T hT (by simp) 0
  have hd1 := tree_degOf_pos T hT (by simp) 1
  have hd2 := tree_degOf_pos T hT (by simp) 2
  have hcenter : ∃ j₂ : Fin 3, degOf T j₂ = 2 := by
    by_contra h; push Not at h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    have hle : ∀ j : Fin 3, degOf T j ≤ 2 := fun j => by
      unfold degOf
      have hsub : nbrsOf T j ⊆ Finset.univ.erase j := fun x hx =>
        Finset.mem_erase.mpr ⟨(T.ne_of_adj ((mem_nbrsOf T j x).mp hx)).symm, Finset.mem_univ x⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin] at this
      exact this
    have := hle 0; have := hle 1; have := hle 2; omega
  obtain ⟨j₂, hj₂⟩ := hcenter
  obtain ⟨j₁, j₃, h13, hnb2⟩ := Finset.card_eq_two.mp hj₂
  have h21 : T.Adj j₂ j₁ := (mem_nbrsOf T j₂ j₁).mp (hnb2 ▸ by simp)
  have h23 : T.Adj j₂ j₃ := (mem_nbrsOf T j₂ j₃).mp (hnb2 ▸ by simp)
  have h12 : j₁ ≠ j₂ := (T.ne_of_adj h21).symm
  have h32 : j₃ ≠ j₂ := (T.ne_of_adj h23).symm
  have huniv : (Finset.univ : Finset (Fin 3)) = {j₁, j₂, j₃} := by
    have hc : ({j₁, j₂, j₃} : Finset (Fin 3)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h32.symm]
    exact (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hc])).symm
  have hsum' : degOf T j₁ + degOf T j₂ + degOf T j₃ = 4 := by
    have h0 := sum_degOf_eq_twice_card_edgesOf T
    rw [huniv, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h32.symm] at h0
    omega
  have hp1 := tree_degOf_pos T hT (by simp) j₁
  have hp3 := tree_degOf_pos T hT (by simp) j₃
  exact ⟨j₁, j₂, j₃, h12, h13, h32.symm, h21, h23, hj₂, by omega, by omega⟩

private lemma fullBin_five_stationary
    (h1 : ∀ a b c d e f g : ℝ,
      0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ e → 0 ≤ f → 0 ≤ g →
      Real.sqrt 3 / 2 * mstLength
        ({f • hexVec 3 + a • hexVec 2, f • hexVec 3 + b • hexVec 4, c • hexVec 1,
          g • hexVec 5 + d • hexVec 0, g • hexVec 5 + e • hexVec 4} : Finset Pt) ≤
        a + b + c + d + e + f + g)
    (p : Fin 5 → Pt)
    (τ : SimpleGraph (BinV 5)) (s : Fin 3 → Pt)
    (hτ : IsFullBin 5 τ) (hstat : IsStationary p τ s) :
    Real.sqrt 3 / 2 * mstLength (Finset.image p Finset.univ) ≤ binWeight p τ s := by
  have htree := intTree_isTree (by omega) hτ
  obtain ⟨j₁, j₂, j₃, h12, h13, h23, h21, h23_adj, hd2, hd1, hd3⟩ :=
    tree_fin3_center (intTree τ) htree
  obtain ⟨ic, hnb2⟩ := fullBin_deg2_internal_nbrs hτ h13 h21 h23_adj hd2
  have hne_c : p ic ≠ s j₂ := (hstat.1 (.inr j₂) (.inl ic) ((mem_nbrsOf τ _ _).mp (hnb2 ▸ by simp))).symm
  have hne_1 : s j₁ ≠ s j₂ := (hstat.1 (.inr j₂) (.inr j₁) h21).symm
  have hne_3 : s j₃ ≠ s j₂ := (hstat.1 (.inr j₂) (.inr j₃) h23_adj).symm
  have hnb2_ord : nbrsOf τ (.inr j₂) = {.inr j₁, .inr j₃, .inl ic} := hnb2
  have hsum2 := hstat.2 j₂ (.inr j₁) (.inr j₃) (.inl ic)
    (fun h => h13 (Sum.inr.inj h)) (by simp) (by simp) hnb2_ord
  have hsum2' : unitDir (s j₂) (s j₁) + unitDir (s j₂) (s j₃) + unitDir (s j₂) (p ic) = 0 := hsum2
  -- Align so j2 -> j1 is hexVec 3, j2 -> j3 is hexVec 5, j2 -> ic is hexVec 1!
  obtain ⟨L, hLadd, hLsub, hLsmul, hLnorm, hLe1, hLe3, hLec⟩ :=
    exists_linear_isometry_align (unitDir (s j₂) (s j₁)) (unitDir (s j₂) (s j₃))
      (unitDir (s j₂) (p ic)) (unitDir_norm hne_1) (unitDir_norm hne_3) (unitDir_norm hne_c)
      hsum2' 3
  let φ : Pt → Pt := fun x => L (x - s j₂)
  have hφ_dist : ∀ x y, dist (φ x) (φ y) = dist x y := fun x y => by
    simp only [φ, dist_eq_norm, ← hLsub, sub_sub_sub_cancel_right, hLnorm]
  let p' := φ ∘ p
  let s' := φ ∘ s
  have hstat' : IsStationary p' τ s' :=
    isStationary_map_affine p τ s hstat (s j₂) L hLadd hLsub hLsmul hLnorm
  have hs'2 : s' j₂ = 0 := by
    change L (s j₂ - s j₂) = 0; rw [sub_self]; have := hLsmul 0 0; simpa using this
  have hdir_map : ∀ x y, unitDir (φ x) (φ y) = L (unitDir x y) := fun x y => by
    unfold unitDir; simp only [φ, ← hLsub, sub_sub_sub_cancel_right, hLnorm, hLsmul]
  have hd_21 : unitDir (s' j₂) (s' j₁) = hexVec 3 := (hdir_map _ _).trans hLe1
  have hd_23 : unitDir (s' j₂) (s' j₃) = hexVec 5 := (hdir_map _ _).trans hLe3
  have hd_2c : unitDir (s' j₂) (p' ic) = hexVec 1 := (hdir_map _ _).trans hLec
  have hne'_1 : s' j₁ ≠ s' j₂ := (hstat'.1 (.inr j₂) (.inr j₁) h21).symm
  have hne'_3 : s' j₃ ≠ s' j₂ := (hstat'.1 (.inr j₂) (.inr j₃) h23_adj).symm
  have hne'_c : p' ic ≠ s' j₂ := (hstat'.1 (.inr j₂) (.inl ic) ((mem_nbrsOf τ _ _).mp (hnb2 ▸ by simp))).symm
  obtain ⟨ia, ib, hab, hadja, hadjb, hp'a, hp'b⟩ :=
    leaf_terminals_hex hτ hstat' h21.symm hd1 hd_21
  obtain ⟨id_, ie, hde, hadjd, hadje, hp'd, hp'e⟩ :=
    leaf_terminals_hex hτ hstat' h23_adj.symm hd3 hd_23
  have hadjc : τ.Adj (.inl ic) (.inr j₂) := ((mem_nbrsOf τ _ _).mp (hnb2 ▸ by simp)).symm
  have hp_a : termParent (by omega) hτ ia = j₁ := termParent_unique (by omega) hτ hadja
  have hp_b : termParent (by omega) hτ ib = j₁ := termParent_unique (by omega) hτ hadjb
  have hp_c : termParent (by omega) hτ ic = j₂ := termParent_unique (by omega) hτ hadjc
  have hp_d : termParent (by omega) hτ id_ = j₃ := termParent_unique (by omega) hτ hadjd
  have hp_e : termParent (by omega) hτ ie = j₃ := termParent_unique (by omega) hτ hadje
  have hac : ia ≠ ic := fun h => h12 (hp_a.symm.trans (h ▸ hp_c))
  have had : ia ≠ id_ := fun h => h13 (hp_a.symm.trans (h ▸ hp_d))
  have hae : ia ≠ ie := fun h => h13 (hp_a.symm.trans (h ▸ hp_e))
  have hbc : ib ≠ ic := fun h => h12 (hp_b.symm.trans (h ▸ hp_c))
  have hbd : ib ≠ id_ := fun h => h13 (hp_b.symm.trans (h ▸ hp_d))
  have hbe : ib ≠ ie := fun h => h13 (hp_b.symm.trans (h ▸ hp_e))
  have hcd : ic ≠ id_ := fun h => h23 (hp_c.symm.trans (h ▸ hp_d))
  have hce : ic ≠ ie := fun h => h23 (hp_c.symm.trans (h ▸ hp_e))
  have huniv5 : (Finset.univ : Finset (Fin 5)) = {ib, ia, ic, id_, ie} := by
    have hc : ({ib, ia, ic, id_, ie} : Finset (Fin 5)).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [hab.symm, hbc, hbd, hbe]),
        Finset.card_insert_of_notMem (by simp [hac, had, hae]),
        Finset.card_insert_of_notMem (by simp [hcd, hce]), Finset.card_pair hde]
    exact (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hc])).symm
  let a := dist (p' ib) (s' j₁)
  let b := dist (p' ia) (s' j₁)
  let c := dist (p' ic) (s' j₂)
  let d := dist (p' id_) (s' j₃)
  let e := dist (p' ie) (s' j₃)
  let f := dist (s' j₂) (s' j₁)
  let g := dist (s' j₂) (s' j₃)
  have hs'1_eq : s' j₁ = f • hexVec 3 := by
    have := eq_add_smul_of_dir hne'_1 hd_21
    change s' j₁ = s' j₂ + f • hexVec 3 at this
    rwa [hs'2, zero_add] at this
  have hs'3_eq : s' j₃ = g • hexVec 5 := by
    have := eq_add_smul_of_dir hne'_3 hd_23
    change s' j₃ = s' j₂ + g • hexVec 5 at this
    rwa [hs'2, zero_add] at this
  have hp'c_eq : p' ic = c • hexVec 1 := by
    have := eq_add_smul_of_dir hne'_c hd_2c
    rw [dist_comm] at this
    change p' ic = s' j₂ + c • hexVec 1 at this
    rwa [hs'2, zero_add] at this
  have hp'b_eq : p' ib = f • hexVec 3 + a • hexVec 2 := by
    simpa [hs'1_eq, a] using hp'b
  have hp'a_eq : p' ia = f • hexVec 3 + b • hexVec 4 := by
    simpa [hs'1_eq, b] using hp'a
  have hp'd_eq : p' id_ = g • hexVec 5 + d • hexVec 0 := by
    simpa [hs'3_eq, d] using hp'd
  have hp'e_eq : p' ie = g • hexVec 5 + e • hexVec 4 := by
    simpa [hs'3_eq, e] using hp'e
  have hedg_int : edgesOf (intTree τ) = {s(j₂, j₁), s(j₂, j₃)} := by
    have hce := card_edgesOf_tree (intTree τ) htree
    simp only [Fintype.card_fin] at hce
    have hsub : ({s(j₂, j₁), s(j₂, j₃)} : Finset (Sym2 (Fin 3))) ⊆ edgesOf (intTree τ) := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact (mem_edgesOf (intTree τ) _).mpr h21
      · exact (mem_edgesOf (intTree τ) _).mpr h23_adj
    have hne_e : s(j₂, j₁) ≠ s(j₂, j₃) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h13 h2
      · exact h23 h1
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne_e]; omega)).symm
  have hne_e : s(j₂, j₁) ≠ s(j₂, j₃) := fun h => by
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h13 h2
    · exact h23 h1
  have hwt_eq : binWeight p' τ s' = a + b + c + d + e + f + g := by
    rw [binWeight_decomp (by omega) p' τ s' hτ, huniv5,
      Finset.sum_insert (by simp [hab.symm, hbc, hbd, hbe]),
      Finset.sum_insert (by simp [hac, had, hae]),
      Finset.sum_insert (by simp [hcd, hce]), Finset.sum_pair hde,
      hp_b, hp_a, hp_c, hp_d, hp_e]
    unfold graphWeight
    rw [hedg_int, Finset.sum_pair hne_e]
    change a + (b + (c + (d + e))) + (f + g) = a + b + c + d + e + f + g
    ring
  have himg_eq : Finset.image p' Finset.univ =
      ({f • hexVec 3 + a • hexVec 2, f • hexVec 3 + b • hexVec 4, c • hexVec 1,
        g • hexVec 5 + d • hexVec 0, g • hexVec 5 + e • hexVec 4} : Finset Pt) := by
    rw [huniv5, Finset.image_insert, Finset.image_insert, Finset.image_insert,
      Finset.image_insert, Finset.image_singleton, hp'b_eq, hp'a_eq, hp'c_eq, hp'd_eq, hp'e_eq]
  have hmst : mstLength (Finset.image p' Finset.univ) = mstLength (Finset.image p Finset.univ) := by
    have : Finset.image p' Finset.univ = (Finset.image p Finset.univ).image φ := by
      rw [Finset.image_image]
    rw [this]
    exact mstLength_image_isometry _ φ hφ_dist
  rw [← hmst, himg_eq, ← binWeight_map_isometry p τ s φ hφ_dist, hwt_eq]
  exact h1 a b c d e f g dist_nonneg dist_nonneg dist_nonneg dist_nonneg dist_nonneg dist_nonneg dist_nonneg

private lemma tree_fin4_cases (T : SimpleGraph (Fin 4)) (hT : T.IsTree) :
    (∃ j₀ j₁ j₂ j₃ : Fin 4,
      j₀ ≠ j₁ ∧ j₀ ≠ j₂ ∧ j₀ ≠ j₃ ∧ j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ ∧
      T.Adj j₀ j₁ ∧ T.Adj j₀ j₂ ∧ T.Adj j₀ j₃ ∧
      degOf T j₀ = 3 ∧ degOf T j₁ = 1 ∧ degOf T j₂ = 1 ∧ degOf T j₃ = 1) ∨
    (∃ j₁ j₂ j₃ j₄ : Fin 4,
      j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₁ ≠ j₄ ∧ j₂ ≠ j₃ ∧ j₂ ≠ j₄ ∧ j₃ ≠ j₄ ∧
      T.Adj j₂ j₁ ∧ T.Adj j₂ j₃ ∧ T.Adj j₃ j₄ ∧
      degOf T j₁ = 1 ∧ degOf T j₂ = 2 ∧ degOf T j₃ = 2 ∧ degOf T j₄ = 1) := by
  have hsum := sum_degOf_eq_twice_card_edgesOf T
  have hce := card_edgesOf_tree T hT
  simp only [Fintype.card_fin] at hsum hce
  have hpos : ∀ j : Fin 4, 1 ≤ degOf T j := fun j => tree_degOf_pos T hT (by simp) j
  have hle3 : ∀ j : Fin 4, degOf T j ≤ 3 := fun j => by
    unfold degOf
    have hsub : nbrsOf T j ⊆ Finset.univ.erase j := fun x hx =>
      Finset.mem_erase.mpr ⟨(T.ne_of_adj ((mem_nbrsOf T j x).mp hx)).symm, Finset.mem_univ x⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin] at this
    exact this
  by_cases hstar : ∃ j₀ : Fin 4, degOf T j₀ = 3
  · left
    obtain ⟨j₀, hj₀⟩ := hstar
    have hnb : nbrsOf T j₀ = Finset.univ.erase j₀ := by
      have hsub : nbrsOf T j₀ ⊆ Finset.univ.erase j₀ := fun x hx =>
        Finset.mem_erase.mpr ⟨(T.ne_of_adj ((mem_nbrsOf T j₀ x).mp hx)).symm, Finset.mem_univ x⟩
      have hcard : (Finset.univ.erase j₀ : Finset (Fin 4)).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hj₀.ge)
    have h3 : (nbrsOf T j₀).card = 3 := hj₀
    obtain ⟨j₁, j₂, j₃, h12, h13, h23, hnb3⟩ := Finset.card_eq_three.mp h3
    have ha1 : T.Adj j₀ j₁ := (mem_nbrsOf T j₀ j₁).mp (hnb3 ▸ by simp)
    have ha2 : T.Adj j₀ j₂ := (mem_nbrsOf T j₀ j₂).mp (hnb3 ▸ by simp)
    have ha3 : T.Adj j₀ j₃ := (mem_nbrsOf T j₀ j₃).mp (hnb3 ▸ by simp)
    have h01 : j₀ ≠ j₁ := T.ne_of_adj ha1
    have h02 : j₀ ≠ j₂ := T.ne_of_adj ha2
    have h03 : j₀ ≠ j₃ := T.ne_of_adj ha3
    have huniv : (Finset.univ : Finset (Fin 4)) = {j₀, j₁, j₂, j₃} := by
      have hc : ({j₀, j₁, j₂, j₃} : Finset (Fin 4)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
          Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
      exact (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hc])).symm
    have hsum' : degOf T j₀ + degOf T j₁ + degOf T j₂ + degOf T j₃ = 6 := by
      rw [huniv, Finset.sum_insert (by simp [h01, h02, h03]),
        Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at hsum
      omega
    have := hpos j₁; have := hpos j₂; have := hpos j₃
    exact ⟨j₀, j₁, j₂, j₃, h01, h02, h03, h12, h13, h23, ha1, ha2, ha3,
      hj₀, by omega, by omega, by omega⟩
  · right
    push Not at hstar
    have hle2 : ∀ j : Fin 4, degOf T j ≤ 2 := fun j => by
      have := hle3 j; have := hstar j; omega
    let D2 := Finset.univ.filter (fun j : Fin 4 => degOf T j = 2)
    let D1 := Finset.univ.filter (fun j : Fin 4 => degOf T j = 1)
    have hdisj : Disjoint D2 D1 := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hunion : D2 ∪ D1 = Finset.univ := by
      ext j; simp only [Finset.mem_union, D2, D1, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have := hpos j; have := hle2 j; omega
    have hcard_sum : D2.card + D1.card = 4 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hdeg_sum : 2 * D2.card + D1.card = 6 := by
      rw [← hunion, Finset.sum_union hdisj] at hsum
      have hs2 : ∑ j ∈ D2, degOf T j = 2 * D2.card := by
        rw [Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp hj).2),
          Finset.sum_const, smul_eq_mul, mul_comm]
      have hs1 : ∑ j ∈ D1, degOf T j = D1.card := by
        rw [Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp hj).2),
          Finset.sum_const, smul_eq_mul, mul_one]
      omega
    obtain ⟨j₂, j₃, h23, hD2⟩ := Finset.card_eq_two.mp (by omega : D2.card = 2)
    obtain ⟨a, b, hab, hD1⟩ := Finset.card_eq_two.mp (by omega : D1.card = 2)
    have hj2_mem : j₂ ∈ D2 := hD2 ▸ Finset.mem_insert_self j₂ {j₃}
    have hj3_mem : j₃ ∈ D2 := hD2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₃)
    have ha_mem : a ∈ D1 := hD1 ▸ Finset.mem_insert_self a {b}
    have hb_mem : b ∈ D1 := hD1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have hd2 : degOf T j₂ = 2 := (Finset.mem_filter.mp hj2_mem).2
    have hd3 : degOf T j₃ = 2 := (Finset.mem_filter.mp hj3_mem).2
    have hda : degOf T a = 1 := (Finset.mem_filter.mp ha_mem).2
    have hdb : degOf T b = 1 := (Finset.mem_filter.mp hb_mem).2
    have h2a : j₂ ≠ a := fun h => by rw [h] at hd2; omega
    have h2b : j₂ ≠ b := fun h => by rw [h] at hd2; omega
    have h3a : j₃ ≠ a := fun h => by rw [h] at hd3; omega
    have h3b : j₃ ≠ b := fun h => by rw [h] at hd3; omega
    have h23_adj : T.Adj j₂ j₃ := by
      by_contra hnot
      have hnb2_sub : nbrsOf T j₂ ⊆ {a, b} := by
        intro u hu
        have h2u : T.Adj j₂ u := (mem_nbrsOf T j₂ u).mp hu
        have hu_mem : u ∈ D2 ∪ D1 := hunion.symm ▸ Finset.mem_univ u
        rw [hD2, hD1] at hu_mem
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu_mem ⊢
        rcases hu_mem with (rfl | rfl) | (rfl | rfl)
        · exact (T.ne_of_adj h2u rfl).elim
        · exact (hnot h2u).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hnb3_sub : nbrsOf T j₃ ⊆ {a, b} := by
        intro u hu
        have h3u : T.Adj j₃ u := (mem_nbrsOf T j₃ u).mp hu
        have hu_mem : u ∈ D2 ∪ D1 := hunion.symm ▸ Finset.mem_univ u
        rw [hD2, hD1] at hu_mem
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu_mem ⊢
        rcases hu_mem with (rfl | rfl) | (rfl | rfl)
        · exact (hnot h3u.symm).elim
        · exact (T.ne_of_adj h3u rfl).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hnb2_eq : nbrsOf T j₂ = {a, b} :=
        Finset.eq_of_subset_of_card_le hnb2_sub (by rw [Finset.card_pair hab]; exact hd2.ge)
      have hnb3_eq : nbrsOf T j₃ = {a, b} :=
        Finset.eq_of_subset_of_card_le hnb3_sub (by rw [Finset.card_pair hab]; exact hd3.ge)
      have ha2 : T.Adj a j₂ := ((mem_nbrsOf T j₂ a).mp (hnb2_eq ▸ by simp)).symm
      have ha3 : T.Adj a j₃ := ((mem_nbrsOf T j₃ a).mp (hnb3_eq ▸ by simp)).symm
      have hsub_a : ({j₂, j₃} : Finset (Fin 4)) ⊆ nbrsOf T a := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact (mem_nbrsOf T a u).mpr ha2
        · exact (mem_nbrsOf T a u).mpr ha3
      have hle := Finset.card_le_card hsub_a
      rw [Finset.card_pair h23] at hle
      change (nbrsOf T a).card = 1 at hda
      omega
    have hnb2_er : ((nbrsOf T j₂).erase j₃).card = 1 := by
      rw [Finset.card_erase_of_mem ((mem_nbrsOf T j₂ j₃).mpr h23_adj)]
      change (nbrsOf T j₂).card = 2 at hd2; omega
    obtain ⟨j₁, hj₁_er⟩ := Finset.card_eq_one.mp hnb2_er
    have hj₁_mem : j₁ ∈ (nbrsOf T j₂).erase j₃ := hj₁_er ▸ Finset.mem_singleton_self j₁
    obtain ⟨h13, h21_mem⟩ := Finset.mem_erase.mp hj₁_mem
    have h21 : T.Adj j₂ j₁ := (mem_nbrsOf T j₂ j₁).mp h21_mem
    have h12 : j₁ ≠ j₂ := (T.ne_of_adj h21).symm
    have hnb3_er : ((nbrsOf T j₃).erase j₂).card = 1 := by
      rw [Finset.card_erase_of_mem ((mem_nbrsOf T j₃ j₂).mpr h23_adj.symm)]
      change (nbrsOf T j₃).card = 2 at hd3; omega
    obtain ⟨j₄, hj₄_er⟩ := Finset.card_eq_one.mp hnb3_er
    have hj₄_mem : j₄ ∈ (nbrsOf T j₃).erase j₂ := hj₄_er ▸ Finset.mem_singleton_self j₄
    obtain ⟨h42, h34_mem⟩ := Finset.mem_erase.mp hj₄_mem
    have h34 : T.Adj j₃ j₄ := (mem_nbrsOf T j₃ j₄).mp h34_mem
    have h43 : j₄ ≠ j₃ := (T.ne_of_adj h34).symm
    have hj1_D1 : j₁ ∈ D1 := by
      have hu : j₁ ∈ D2 ∪ D1 := hunion.symm ▸ Finset.mem_univ j₁
      rcases Finset.mem_union.mp hu with h | h
      · rw [hD2] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl; exact (h12 rfl).elim; exact (h13 rfl).elim
      · exact h
    have hj4_D1 : j₄ ∈ D1 := by
      have hu : j₄ ∈ D2 ∪ D1 := hunion.symm ▸ Finset.mem_univ j₄
      rcases Finset.mem_union.mp hu with h | h
      · rw [hD2] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl; exact (h42 rfl).elim; exact (h43 rfl).elim
      · exact h
    have hd1 : degOf T j₁ = 1 := (Finset.mem_filter.mp hj1_D1).2
    have hd4 : degOf T j₄ = 1 := (Finset.mem_filter.mp hj4_D1).2
    have h14 : j₁ ≠ j₄ := by
      intro heq
      have h31 : T.Adj j₃ j₁ := heq ▸ h34
      have hsub : ({j₂, j₃} : Finset (Fin 4)) ⊆ nbrsOf T j₁ := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact (mem_nbrsOf T j₁ u).mpr h21.symm
        · exact (mem_nbrsOf T j₁ u).mpr h31.symm
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair h23] at hle
      change (nbrsOf T j₁).card = 1 at hd1
      omega
    exact ⟨j₁, j₂, j₃, j₄, h12, h13, h14, h23, h42.symm, h43.symm, h21, h23_adj, h34, hd1, hd2, hd3, hd4⟩

private lemma fullBin_six_stationary
    (h2 : ∀ a b c d e i f g h : ℝ,
      0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ e → 0 ≤ i → 0 ≤ f → 0 ≤ g → 0 ≤ h →
      Real.sqrt 3 / 2 * mstLength
        ({f • hexVec 3 + a • hexVec 2, f • hexVec 3 + b • hexVec 4, c • hexVec 1,
          g • hexVec 5 + d • hexVec 4,
          (g • hexVec 5 + h • hexVec 0) + e • hexVec 1,
          (g • hexVec 5 + h • hexVec 0) + i • hexVec 5} : Finset Pt) ≤
        a + b + c + d + e + i + f + g + h)
    (h3 : ∀ a b c d e i f g h : ℝ,
      0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ e → 0 ≤ i → 0 ≤ f → 0 ≤ g → 0 ≤ h →
      Real.sqrt 3 / 2 * mstLength
        ({f • hexVec 3 + a • hexVec 2, f • hexVec 3 + b • hexVec 4, c • hexVec 1,
          g • hexVec 5 + d • hexVec 0,
          (g • hexVec 5 + h • hexVec 4) + e • hexVec 3,
          (g • hexVec 5 + h • hexVec 4) + i • hexVec 5} : Finset Pt) ≤
        a + b + c + d + e + i + f + g + h)
    (h4 : ∀ a b c d e i f g h : ℝ,
      0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ e → 0 ≤ i → 0 ≤ f → 0 ≤ g → 0 ≤ h →
      Real.sqrt 3 / 2 * mstLength
        ({f • hexVec 0 + a • hexVec 1, f • hexVec 0 + b • hexVec 5,
          g • hexVec 2 + c • hexVec 1, g • hexVec 2 + d • hexVec 3,
          h • hexVec 4 + e • hexVec 3, h • hexVec 4 + i • hexVec 5} : Finset Pt) ≤
        a + b + c + d + e + i + f + g + h)
    (p : Fin 6 → Pt)
    (τ : SimpleGraph (BinV 6)) (s : Fin 4 → Pt)
    (hτ : IsFullBin 6 τ) (hstat : IsStationary p τ s) :
    Real.sqrt 3 / 2 * mstLength (Finset.image p Finset.univ) ≤ binWeight p τ s := by
  have htree := intTree_isTree (by omega) hτ
  rcases tree_fin4_cases (intTree τ) htree with
    ⟨j₀, j₁, j₂, j₃, h01, h02, h03, h12, h13, h23, ha1, ha2, ha3, hd0, hd1, hd2, hd3⟩ |
    ⟨j₁, j₂, j₃, j₄, h12, h13, h14, h23, h24, h34, h21, h23_adj, h34_adj, hd1, hd2, hd3, hd4⟩
  · -- Snowflake / Y-star (H4)
    have hnb0 : nbrsOf τ (.inr j₀) = {.inr j₁, .inr j₂, .inr j₃} := by
      have hsub : ({.inr j₁, .inr j₂, .inr j₃} : Finset (BinV 6)) ⊆ nbrsOf τ (.inr j₀) := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact (mem_nbrsOf τ _ _).mpr ha1
        · exact (mem_nbrsOf τ _ _).mpr ha2
        · exact (mem_nbrsOf τ _ _).mpr ha3
      have hc3 : ({.inr j₁, .inr j₂, .inr j₃} : Finset (BinV 6)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_pair (fun h => h23 (Sum.inr.inj h))]
      have hd_τ : (nbrsOf τ (.inr j₀)).card = 3 := hτ.2.2 j₀
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc3, hd_τ])).symm
    have hne1 : s j₁ ≠ s j₀ := (hstat.1 (.inr j₀) (.inr j₁) ha1).symm
    have hne2 : s j₂ ≠ s j₀ := (hstat.1 (.inr j₀) (.inr j₂) ha2).symm
    have hne3 : s j₃ ≠ s j₀ := (hstat.1 (.inr j₀) (.inr j₃) ha3).symm
    have hsum0 := hstat.2 j₀ (.inr j₁) (.inr j₂) (.inr j₃)
      (fun h => h12 (Sum.inr.inj h)) (fun h => h13 (Sum.inr.inj h))
      (fun h => h23 (Sum.inr.inj h)) hnb0
    obtain ⟨L, hLadd, hLsub, hLsmul, hLnorm, hLe1, hLe2, hLe3⟩ :=
      exists_linear_isometry_align (unitDir (s j₀) (s j₁)) (unitDir (s j₀) (s j₂))
        (unitDir (s j₀) (s j₃)) (unitDir_norm hne1) (unitDir_norm hne2) (unitDir_norm hne3)
        hsum0 0
    let φ : Pt → Pt := fun x => L (x - s j₀)
    have hφ_dist : ∀ x y, dist (φ x) (φ y) = dist x y := fun x y => by
      simp only [φ, dist_eq_norm, ← hLsub, sub_sub_sub_cancel_right, hLnorm]
    let p' := φ ∘ p
    let s' := φ ∘ s
    have hstat' : IsStationary p' τ s' :=
      isStationary_map_affine p τ s hstat (s j₀) L hLadd hLsub hLsmul hLnorm
    have hs'0 : s' j₀ = 0 := by
      change L (s j₀ - s j₀) = 0; rw [sub_self]; have := hLsmul 0 0; simpa using this
    have hdir_map : ∀ x y, unitDir (φ x) (φ y) = L (unitDir x y) := fun x y => by
      unfold unitDir; simp only [φ, ← hLsub, sub_sub_sub_cancel_right, hLnorm, hLsmul]
    have hd01 : unitDir (s' j₀) (s' j₁) = hexVec 0 := (hdir_map _ _).trans hLe1
    have hd02 : unitDir (s' j₀) (s' j₂) = hexVec 2 := (hdir_map _ _).trans hLe2
    have hd03 : unitDir (s' j₀) (s' j₃) = hexVec 4 := (hdir_map _ _).trans hLe3
    have hne'1 : s' j₁ ≠ s' j₀ := (hstat'.1 (.inr j₀) (.inr j₁) ha1).symm
    have hne'2 : s' j₂ ≠ s' j₀ := (hstat'.1 (.inr j₀) (.inr j₂) ha2).symm
    have hne'3 : s' j₃ ≠ s' j₀ := (hstat'.1 (.inr j₀) (.inr j₃) ha3).symm
    obtain ⟨ia, ib, hab, hadja, hadjb, hp'a, hp'b⟩ := leaf_terminals_hex hτ hstat' ha1.symm hd1 hd01
    obtain ⟨id_, ic, hdc, hadjd, hadjc, hp'd, hp'c⟩ := leaf_terminals_hex hτ hstat' ha2.symm hd2 hd02
    obtain ⟨ii, ie, hie, hadji, hadje, hp'i, hp'e⟩ := leaf_terminals_hex hτ hstat' ha3.symm hd3 hd03
    have hpa := termParent_unique (by omega) hτ hadja
    have hpb := termParent_unique (by omega) hτ hadjb
    have hpc := termParent_unique (by omega) hτ hadjc
    have hpd := termParent_unique (by omega) hτ hadjd
    have hpe := termParent_unique (by omega) hτ hadje
    have hpi := termParent_unique (by omega) hτ hadji
    have hac : ia ≠ ic := fun h => h12 (hpa.symm.trans (h ▸ hpc))
    have had : ia ≠ id_ := fun h => h12 (hpa.symm.trans (h ▸ hpd))
    have hae : ia ≠ ie := fun h => h13 (hpa.symm.trans (h ▸ hpe))
    have hai : ia ≠ ii := fun h => h13 (hpa.symm.trans (h ▸ hpi))
    have hbc : ib ≠ ic := fun h => h12 (hpb.symm.trans (h ▸ hpc))
    have hbd : ib ≠ id_ := fun h => h12 (hpb.symm.trans (h ▸ hpd))
    have hbe : ib ≠ ie := fun h => h13 (hpb.symm.trans (h ▸ hpe))
    have hbi : ib ≠ ii := fun h => h13 (hpb.symm.trans (h ▸ hpi))
    have hce : ic ≠ ie := fun h => h23 (hpc.symm.trans (h ▸ hpe))
    have hci : ic ≠ ii := fun h => h23 (hpc.symm.trans (h ▸ hpi))
    have hde : id_ ≠ ie := fun h => h23 (hpd.symm.trans (h ▸ hpe))
    have hdi : id_ ≠ ii := fun h => h23 (hpd.symm.trans (h ▸ hpi))
    have huniv6 : (Finset.univ : Finset (Fin 6)) = {ia, ib, ic, id_, ie, ii} := by
      have hc : ({ia, ib, ic, id_, ie, ii} : Finset (Fin 6)).card = 6 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hae, hai]),
          Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe, hbi]),
          Finset.card_insert_of_notMem (by simp [hdc.symm, hce, hci]),
          Finset.card_insert_of_notMem (by simp [hde, hdi]),
          Finset.card_pair hie.symm]
      exact (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hc])).symm
    let a := dist (p' ia) (s' j₁)
    let b := dist (p' ib) (s' j₁)
    let c := dist (p' ic) (s' j₂)
    let d := dist (p' id_) (s' j₂)
    let e := dist (p' ie) (s' j₃)
    let i := dist (p' ii) (s' j₃)
    let f := dist (s' j₀) (s' j₁)
    let g := dist (s' j₀) (s' j₂)
    let h := dist (s' j₀) (s' j₃)
    have hs'1_eq : s' j₁ = f • hexVec 0 := by
      have := eq_add_smul_of_dir hne'1 hd01; change s' j₁ = s' j₀ + f • hexVec 0 at this; rwa [hs'0, zero_add] at this
    have hs'2_eq : s' j₂ = g • hexVec 2 := by
      have := eq_add_smul_of_dir hne'2 hd02; change s' j₂ = s' j₀ + g • hexVec 2 at this; rwa [hs'0, zero_add] at this
    have hs'3_eq : s' j₃ = h • hexVec 4 := by
      have := eq_add_smul_of_dir hne'3 hd03; change s' j₃ = s' j₀ + h • hexVec 4 at this; rwa [hs'0, zero_add] at this
    have hp'a_eq : p' ia = f • hexVec 0 + a • hexVec 1 := by simpa [hs'1_eq, a] using hp'a
    have hp'b_eq : p' ib = f • hexVec 0 + b • hexVec 5 := by simpa [hs'1_eq, b] using hp'b
    have hp'c_eq : p' ic = g • hexVec 2 + c • hexVec 1 := by simpa [hs'2_eq, c] using hp'c
    have hp'd_eq : p' id_ = g • hexVec 2 + d • hexVec 3 := by simpa [hs'2_eq, d] using hp'd
    have hp'e_eq : p' ie = h • hexVec 4 + e • hexVec 3 := by simpa [hs'3_eq, e] using hp'e
    have hp'i_eq : p' ii = h • hexVec 4 + i • hexVec 5 := by simpa [hs'3_eq, i] using hp'i
    have hne12_e : s(j₀, j₁) ≠ s(j₀, j₂) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact h12 h2; exact h02 h1
    have hne13_e : s(j₀, j₁) ≠ s(j₀, j₃) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact h13 h2; exact h03 h1
    have hne23_e : s(j₀, j₂) ≠ s(j₀, j₃) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact h23 h2; exact h03 h1
    have hedg_int : edgesOf (intTree τ) = {s(j₀, j₁), s(j₀, j₂), s(j₀, j₃)} := by
      have hce := card_edgesOf_tree (intTree τ) htree
      simp only [Fintype.card_fin] at hce
      have hsub : ({s(j₀, j₁), s(j₀, j₂), s(j₀, j₃)} : Finset (Sym2 (Fin 4))) ⊆ edgesOf (intTree τ) := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact (mem_edgesOf (intTree τ) _).mpr ha1
        · exact (mem_edgesOf (intTree τ) _).mpr ha2
        · exact (mem_edgesOf (intTree τ) _).mpr ha3
      have hc3 : ({s(j₀, j₁), s(j₀, j₂), s(j₀, j₃)} : Finset (Sym2 (Fin 4))).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne12_e, hne13_e]), Finset.card_pair hne23_e]
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hwt_eq : binWeight p' τ s' = a + b + c + d + e + i + f + g + h := by
      rw [binWeight_decomp (by omega) p' τ s' hτ, huniv6,
        Finset.sum_insert (by simp [hab, hac, had, hae, hai]),
        Finset.sum_insert (by simp [hbc, hbd, hbe, hbi]),
        Finset.sum_insert (by simp [hdc.symm, hce, hci]),
        Finset.sum_insert (by simp [hde, hdi]), Finset.sum_pair hie.symm,
        hpa, hpb, hpc, hpd, hpe, hpi]
      unfold graphWeight
      rw [hedg_int, Finset.sum_insert (by simp [hne12_e, hne13_e]), Finset.sum_pair hne23_e]
      change a + (b + (c + (d + (e + i)))) + (f + (g + h)) = a + b + c + d + e + i + f + g + h
      ring
    have himg_eq : Finset.image p' Finset.univ =
        ({f • hexVec 0 + a • hexVec 1, f • hexVec 0 + b • hexVec 5,
          g • hexVec 2 + c • hexVec 1, g • hexVec 2 + d • hexVec 3,
          h • hexVec 4 + e • hexVec 3, h • hexVec 4 + i • hexVec 5} : Finset Pt) := by
      rw [huniv6, Finset.image_insert, Finset.image_insert, Finset.image_insert,
        Finset.image_insert, Finset.image_insert, Finset.image_singleton,
        hp'a_eq, hp'b_eq, hp'c_eq, hp'd_eq, hp'e_eq, hp'i_eq]
    have hmst : mstLength (Finset.image p' Finset.univ) = mstLength (Finset.image p Finset.univ) := by
      have : Finset.image p' Finset.univ = (Finset.image p Finset.univ).image φ := by
        rw [Finset.image_image]
      rw [this]
      exact mstLength_image_isometry _ φ hφ_dist
    rw [← hmst, himg_eq, ← binWeight_map_isometry p τ s φ hφ_dist, hwt_eq]
    exact h4 a b c d e i f g h dist_nonneg dist_nonneg dist_nonneg dist_nonneg
      dist_nonneg dist_nonneg dist_nonneg dist_nonneg dist_nonneg
  · -- Path / Caterpillar (H2 or H3)
    obtain ⟨ic, hnb2⟩ := fullBin_deg2_internal_nbrs hτ h13 h21 h23_adj hd2
    obtain ⟨id_, hnb3⟩ := fullBin_deg2_internal_nbrs hτ h24 h23_adj.symm h34_adj hd3
    have hne_1 : s j₁ ≠ s j₂ := (hstat.1 (.inr j₂) (.inr j₁) h21).symm
    have hne_3 : s j₃ ≠ s j₂ := (hstat.1 (.inr j₂) (.inr j₃) h23_adj).symm
    have hne_c : p ic ≠ s j₂ := (hstat.1 (.inr j₂) (.inl ic) ((mem_nbrsOf τ _ _).mp (hnb2 ▸ by simp))).symm
    have hsum2 := hstat.2 j₂ (.inr j₁) (.inr j₃) (.inl ic)
      (fun h => h13 (Sum.inr.inj h)) (by simp) (by simp) hnb2
    obtain ⟨L, hLadd, hLsub, hLsmul, hLnorm, hLe1, hLe3, hLec⟩ :=
      exists_linear_isometry_align (unitDir (s j₂) (s j₁)) (unitDir (s j₂) (s j₃))
        (unitDir (s j₂) (p ic)) (unitDir_norm hne_1) (unitDir_norm hne_3) (unitDir_norm hne_c)
        hsum2 3
    let φ : Pt → Pt := fun x => L (x - s j₂)
    have hφ_dist : ∀ x y, dist (φ x) (φ y) = dist x y := fun x y => by
      simp only [φ, dist_eq_norm, ← hLsub, sub_sub_sub_cancel_right, hLnorm]
    let p' := φ ∘ p
    let s' := φ ∘ s
    have hstat' : IsStationary p' τ s' :=
      isStationary_map_affine p τ s hstat (s j₂) L hLadd hLsub hLsmul hLnorm
    have hs'2 : s' j₂ = 0 := by
      change L (s j₂ - s j₂) = 0; rw [sub_self]; have := hLsmul 0 0; simpa using this
    have hdir_map : ∀ x y, unitDir (φ x) (φ y) = L (unitDir x y) := fun x y => by
      unfold unitDir; simp only [φ, ← hLsub, sub_sub_sub_cancel_right, hLnorm, hLsmul]
    have hd_21 : unitDir (s' j₂) (s' j₁) = hexVec 3 := (hdir_map _ _).trans hLe1
    have hd_23 : unitDir (s' j₂) (s' j₃) = hexVec 5 := (hdir_map _ _).trans hLe3
    have hd_2c : unitDir (s' j₂) (p' ic) = hexVec 1 := (hdir_map _ _).trans hLec
    have hne'_1 : s' j₁ ≠ s' j₂ := (hstat'.1 (.inr j₂) (.inr j₁) h21).symm
    have hne'_3 : s' j₃ ≠ s' j₂ := (hstat'.1 (.inr j₂) (.inr j₃) h23_adj).symm
    have hne'_c : p' ic ≠ s' j₂ := (hstat'.1 (.inr j₂) (.inl ic) ((mem_nbrsOf τ _ _).mp (hnb2 ▸ by simp))).symm
    have hne'_4 : s' j₄ ≠ s' j₃ := (hstat'.1 (.inr j₃) (.inr j₄) h34_adj).symm
    have hne'_d : p' id_ ≠ s' j₃ := (hstat'.1 (.inr j₃) (.inl id_) ((mem_nbrsOf τ _ _).mp (hnb3 ▸ by simp))).symm
    obtain ⟨ia, ib, hab, hadja, hadjb, hp'a, hp'b⟩ :=
      leaf_terminals_hex hτ hstat' h21.symm hd1 hd_21
    have hd_32 : unitDir (s' j₃) (s' j₂) = hexVec 2 := by
      rw [unitDir_symm, hd_23, hexVec_neg]; rfl
    have hprop3 := stationarity_propagate hstat' (fun h => h24 (Sum.inr.inj h)) (by simp) (by simp) hnb3 hd_32
    have hadjc : τ.Adj (.inl ic) (.inr j₂) := ((mem_nbrsOf τ _ _).mp (hnb2 ▸ by simp)).symm
    have hadjd : τ.Adj (.inl id_) (.inr j₃) := ((mem_nbrsOf τ _ _).mp (hnb3 ▸ by simp)).symm
    have hpa := termParent_unique (by omega) hτ hadja
    have hpb := termParent_unique (by omega) hτ hadjb
    have hpc := termParent_unique (by omega) hτ hadjc
    have hpd := termParent_unique (by omega) hτ hadjd
    let a := dist (p' ib) (s' j₁)
    let b := dist (p' ia) (s' j₁)
    let c := dist (p' ic) (s' j₂)
    let d := dist (p' id_) (s' j₃)
    let f := dist (s' j₂) (s' j₁)
    let g := dist (s' j₂) (s' j₃)
    let h := dist (s' j₃) (s' j₄)
    have hs'1_eq : s' j₁ = f • hexVec 3 := by
      have := eq_add_smul_of_dir hne'_1 hd_21; change s' j₁ = s' j₂ + f • hexVec 3 at this; rwa [hs'2, zero_add] at this
    have hs'3_eq : s' j₃ = g • hexVec 5 := by
      have := eq_add_smul_of_dir hne'_3 hd_23; change s' j₃ = s' j₂ + g • hexVec 5 at this; rwa [hs'2, zero_add] at this
    have hp'c_eq : p' ic = c • hexVec 1 := by
      have := eq_add_smul_of_dir hne'_c hd_2c; rw [dist_comm] at this
      change p' ic = s' j₂ + c • hexVec 1 at this; rwa [hs'2, zero_add] at this
    have hp'b_eq : p' ib = f • hexVec 3 + a • hexVec 2 := by simpa [hs'1_eq, a] using hp'b
    have hp'a_eq : p' ia = f • hexVec 3 + b • hexVec 4 := by simpa [hs'1_eq, b] using hp'a
    have hne_e12 : s(j₂, j₁) ≠ s(j₂, j₃) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact h13 h2; exact h23 h1
    have hne_e13 : s(j₂, j₁) ≠ s(j₃, j₄) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩; exact h23 h1; exact h24 h1
    have hne_e23 : s(j₂, j₃) ≠ s(j₃, j₄) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩; exact h23 h1; exact h24 h1
    have hedg_int : edgesOf (intTree τ) = {s(j₂, j₁), s(j₂, j₃), s(j₃, j₄)} := by
      have hce := card_edgesOf_tree (intTree τ) htree
      simp only [Fintype.card_fin] at hce
      have hsub : ({s(j₂, j₁), s(j₂, j₃), s(j₃, j₄)} : Finset (Sym2 (Fin 4))) ⊆ edgesOf (intTree τ) := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact (mem_edgesOf (intTree τ) _).mpr h21
        · exact (mem_edgesOf (intTree τ) _).mpr h23_adj
        · exact (mem_edgesOf (intTree τ) _).mpr h34_adj
      have hc3 : ({s(j₂, j₁), s(j₂, j₃), s(j₃, j₄)} : Finset (Sym2 (Fin 4))).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne_e12, hne_e13]), Finset.card_pair hne_e23]
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hmst : mstLength (Finset.image p' Finset.univ) = mstLength (Finset.image p Finset.univ) := by
      have : Finset.image p' Finset.univ = (Finset.image p Finset.univ).image φ := by
        rw [Finset.image_image]
      rw [this]
      exact mstLength_image_isometry _ φ hφ_dist
    rcases hprop3 with ⟨hd_34, hd_3d⟩ | ⟨hd_34, hd_3d⟩
    · -- Subcase H3: j3 -> j4 is hexVec 4, j3 -> id_ is hexVec 0
      change unitDir (s' j₃) (s' j₄) = hexVec 4 at hd_34
      change unitDir (s' j₃) (p' id_) = hexVec 0 at hd_3d
      obtain ⟨ii, ie, hie, hadji, hadje, hp'i, hp'e⟩ :=
        leaf_terminals_hex hτ hstat' h34_adj.symm hd4 hd_34
      have hpe := termParent_unique (by omega) hτ hadje
      have hpi := termParent_unique (by omega) hτ hadji
      have hac : ia ≠ ic := fun h => h12 (hpa.symm.trans (h ▸ hpc))
      have had : ia ≠ id_ := fun h => h13 (hpa.symm.trans (h ▸ hpd))
      have hae : ia ≠ ie := fun h => h14 (hpa.symm.trans (h ▸ hpe))
      have hai : ia ≠ ii := fun h => h14 (hpa.symm.trans (h ▸ hpi))
      have hbc : ib ≠ ic := fun h => h12 (hpb.symm.trans (h ▸ hpc))
      have hbd : ib ≠ id_ := fun h => h13 (hpb.symm.trans (h ▸ hpd))
      have hbe : ib ≠ ie := fun h => h14 (hpb.symm.trans (h ▸ hpe))
      have hbi : ib ≠ ii := fun h => h14 (hpb.symm.trans (h ▸ hpi))
      have hcd : ic ≠ id_ := fun h => h23 (hpc.symm.trans (h ▸ hpd))
      have hce : ic ≠ ie := fun h => h24 (hpc.symm.trans (h ▸ hpe))
      have hci : ic ≠ ii := fun h => h24 (hpc.symm.trans (h ▸ hpi))
      have hde : id_ ≠ ie := fun h => h34 (hpd.symm.trans (h ▸ hpe))
      have hdi : id_ ≠ ii := fun h => h34 (hpd.symm.trans (h ▸ hpi))
      have huniv6 : (Finset.univ : Finset (Fin 6)) = {ib, ia, ic, id_, ie, ii} := by
        have hc : ({ib, ia, ic, id_, ie, ii} : Finset (Fin 6)).card = 6 := by
          rw [Finset.card_insert_of_notMem (by simp [hab.symm, hbc, hbd, hbe, hbi]),
            Finset.card_insert_of_notMem (by simp [hac, had, hae, hai]),
            Finset.card_insert_of_notMem (by simp [hcd, hce, hci]),
            Finset.card_insert_of_notMem (by simp [hde, hdi]), Finset.card_pair hie.symm]
        exact (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hc])).symm
      let e := dist (p' ie) (s' j₄)
      let i := dist (p' ii) (s' j₄)
      have hs'4_eq : s' j₄ = g • hexVec 5 + h • hexVec 4 := by
        have := eq_add_smul_of_dir hne'_4 hd_34
        change s' j₄ = s' j₃ + h • hexVec 4 at this
        rwa [hs'3_eq] at this
      have hp'd_eq : p' id_ = g • hexVec 5 + d • hexVec 0 := by
        have := eq_add_smul_of_dir hne'_d hd_3d
        rw [dist_comm] at this
        change p' id_ = s' j₃ + d • hexVec 0 at this
        rwa [hs'3_eq] at this
      have hp'e_eq : p' ie = (g • hexVec 5 + h • hexVec 4) + e • hexVec 3 := by
        simpa [hs'4_eq, e] using hp'e
      have hp'i_eq : p' ii = (g • hexVec 5 + h • hexVec 4) + i • hexVec 5 := by
        simpa [hs'4_eq, i] using hp'i
      have hwt_eq : binWeight p' τ s' = a + b + c + d + e + i + f + g + h := by
        rw [binWeight_decomp (by omega) p' τ s' hτ, huniv6,
          Finset.sum_insert (by simp [hab.symm, hbc, hbd, hbe, hbi]),
          Finset.sum_insert (by simp [hac, had, hae, hai]),
          Finset.sum_insert (by simp [hcd, hce, hci]),
          Finset.sum_insert (by simp [hde, hdi]), Finset.sum_pair hie.symm,
          hpb, hpa, hpc, hpd, hpe, hpi]
        unfold graphWeight
        rw [hedg_int, Finset.sum_insert (by simp [hne_e12, hne_e13]), Finset.sum_pair hne_e23]
        change a + (b + (c + (d + (e + i)))) + (f + (g + h)) = a + b + c + d + e + i + f + g + h
        ring
      have himg_eq : Finset.image p' Finset.univ =
          ({f • hexVec 3 + a • hexVec 2, f • hexVec 3 + b • hexVec 4, c • hexVec 1,
            g • hexVec 5 + d • hexVec 0,
            (g • hexVec 5 + h • hexVec 4) + e • hexVec 3,
            (g • hexVec 5 + h • hexVec 4) + i • hexVec 5} : Finset Pt) := by
        rw [huniv6, Finset.image_insert, Finset.image_insert, Finset.image_insert,
          Finset.image_insert, Finset.image_insert, Finset.image_singleton,
          hp'b_eq, hp'a_eq, hp'c_eq, hp'd_eq, hp'e_eq, hp'i_eq]
      rw [← hmst, himg_eq, ← binWeight_map_isometry p τ s φ hφ_dist, hwt_eq]
      exact h3 a b c d e i f g h dist_nonneg dist_nonneg dist_nonneg dist_nonneg
        dist_nonneg dist_nonneg dist_nonneg dist_nonneg dist_nonneg
    · -- Subcase H2: j3 -> j4 is hexVec 0, j3 -> id_ is hexVec 4
      change unitDir (s' j₃) (s' j₄) = hexVec 0 at hd_34
      change unitDir (s' j₃) (p' id_) = hexVec 4 at hd_3d
      obtain ⟨ie, ii, hei, hadje, hadji, hp'e, hp'i⟩ :=
        leaf_terminals_hex hτ hstat' h34_adj.symm hd4 hd_34
      have hpe := termParent_unique (by omega) hτ hadje
      have hpi := termParent_unique (by omega) hτ hadji
      have hac : ia ≠ ic := fun h => h12 (hpa.symm.trans (h ▸ hpc))
      have had : ia ≠ id_ := fun h => h13 (hpa.symm.trans (h ▸ hpd))
      have hae : ia ≠ ie := fun h => h14 (hpa.symm.trans (h ▸ hpe))
      have hai : ia ≠ ii := fun h => h14 (hpa.symm.trans (h ▸ hpi))
      have hbc : ib ≠ ic := fun h => h12 (hpb.symm.trans (h ▸ hpc))
      have hbd : ib ≠ id_ := fun h => h13 (hpb.symm.trans (h ▸ hpd))
      have hbe : ib ≠ ie := fun h => h14 (hpb.symm.trans (h ▸ hpe))
      have hbi : ib ≠ ii := fun h => h14 (hpb.symm.trans (h ▸ hpi))
      have hcd : ic ≠ id_ := fun h => h23 (hpc.symm.trans (h ▸ hpd))
      have hce : ic ≠ ie := fun h => h24 (hpc.symm.trans (h ▸ hpe))
      have hci : ic ≠ ii := fun h => h24 (hpc.symm.trans (h ▸ hpi))
      have hde : id_ ≠ ie := fun h => h34 (hpd.symm.trans (h ▸ hpe))
      have hdi : id_ ≠ ii := fun h => h34 (hpd.symm.trans (h ▸ hpi))
      have huniv6 : (Finset.univ : Finset (Fin 6)) = {ib, ia, ic, id_, ie, ii} := by
        have hc : ({ib, ia, ic, id_, ie, ii} : Finset (Fin 6)).card = 6 := by
          rw [Finset.card_insert_of_notMem (by simp [hab.symm, hbc, hbd, hbe, hbi]),
            Finset.card_insert_of_notMem (by simp [hac, had, hae, hai]),
            Finset.card_insert_of_notMem (by simp [hcd, hce, hci]),
            Finset.card_insert_of_notMem (by simp [hde, hdi]), Finset.card_pair hei]
        exact (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hc])).symm
      let e := dist (p' ie) (s' j₄)
      let i := dist (p' ii) (s' j₄)
      have hs'4_eq : s' j₄ = g • hexVec 5 + h • hexVec 0 := by
        have := eq_add_smul_of_dir hne'_4 hd_34
        change s' j₄ = s' j₃ + h • hexVec 0 at this
        rwa [hs'3_eq] at this
      have hp'd_eq : p' id_ = g • hexVec 5 + d • hexVec 4 := by
        have := eq_add_smul_of_dir hne'_d hd_3d
        rw [dist_comm] at this
        change p' id_ = s' j₃ + d • hexVec 4 at this
        rwa [hs'3_eq] at this
      have hp'e_eq : p' ie = (g • hexVec 5 + h • hexVec 0) + e • hexVec 1 := by
        simpa [hs'4_eq, e] using hp'e
      have hp'i_eq : p' ii = (g • hexVec 5 + h • hexVec 0) + i • hexVec 5 := by
        simpa [hs'4_eq, i] using hp'i
      have hwt_eq : binWeight p' τ s' = a + b + c + d + e + i + f + g + h := by
        rw [binWeight_decomp (by omega) p' τ s' hτ, huniv6,
          Finset.sum_insert (by simp [hab.symm, hbc, hbd, hbe, hbi]),
          Finset.sum_insert (by simp [hac, had, hae, hai]),
          Finset.sum_insert (by simp [hcd, hce, hci]),
          Finset.sum_insert (by simp [hde, hdi]), Finset.sum_pair hei,
          hpb, hpa, hpc, hpd, hpe, hpi]
        unfold graphWeight
        rw [hedg_int, Finset.sum_insert (by simp [hne_e12, hne_e13]), Finset.sum_pair hne_e23]
        change a + (b + (c + (d + (e + i)))) + (f + (g + h)) = a + b + c + d + e + i + f + g + h
        ring
      have himg_eq : Finset.image p' Finset.univ =
          ({f • hexVec 3 + a • hexVec 2, f • hexVec 3 + b • hexVec 4, c • hexVec 1,
            g • hexVec 5 + d • hexVec 4,
            (g • hexVec 5 + h • hexVec 0) + e • hexVec 1,
            (g • hexVec 5 + h • hexVec 0) + i • hexVec 5} : Finset Pt) := by
        rw [huniv6, Finset.image_insert, Finset.image_insert, Finset.image_insert,
          Finset.image_insert, Finset.image_insert, Finset.image_singleton,
          hp'b_eq, hp'a_eq, hp'c_eq, hp'd_eq, hp'e_eq, hp'i_eq]
      rw [← hmst, himg_eq, ← binWeight_map_isometry p τ s φ hφ_dist, hwt_eq]
      exact h2 a b c d e i f g h dist_nonneg dist_nonneg dist_nonneg dist_nonneg
        dist_nonneg dist_nonneg dist_nonneg dist_nonneg dist_nonneg


/- Final glue: zero-terminal-edge splitting, n = 2 and n = 3 base cases, and strong induction for n ≤ 6 -/

private lemma zero_terminal_edge_splits {P : Finset Pt} (_hP : 4 ≤ P.card)
    (eP : Fin P.card ≃ P) (τ : SimpleGraph (BinV P.card)) (s : Fin (P.card - 2) → Pt)
    (hτ : IsFullBin P.card τ)
    (i₀ : Fin P.card) (j₀ : Fin (P.card - 2))
    (hadj : τ.Adj (.inl i₀) (.inr j₀)) (heq : (eP i₀).1 = s j₀) :
    ∃ R' : SteinerRep P,
      repWeight R' = binWeight (fun i => (eP i).1) τ s ∧
      (∀ v : Fin R'.m, (∀ q : P, R'.term q ≠ v) → 3 ≤ degOf R'.T v) ∧
      2 ≤ degOf R'.T (R'.term (eP i₀)) := by
  let p : Fin P.card → Pt := fun i => (eP i).1
  let v₀ : BinV P.card := .inl i₀
  let V' := {x : BinV P.card // x ≠ v₀}
  have hcardV' : Fintype.card V' + 1 = Fintype.card (BinV P.card) := by
    rw [Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun x : BinV P.card => x ≠ v₀) = Finset.univ.erase v₀ := by
      ext x; simp [Finset.mem_erase]
    rw [hfilt, Finset.card_erase_add_one (Finset.mem_univ v₀), Finset.card_univ]
  let T' : SimpleGraph V' := {
    Adj := fun a b => τ.Adj a.1 b.1
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun a h => τ.ne_of_adj h rfl⟩
  }
  have hT'conn : T'.Connected := by
    have : Nonempty V' := ⟨⟨.inr j₀, by simp [v₀]⟩⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨w⟩ := hτ.1.connected a.1 b.1
    let wp := w.toPath
    have hnotv : v₀ ∉ wp.1.support := fun hmem => by
      have h2 := walk_internal_degOf_ge_two τ wp.1 wp.2 hmem a.2.symm b.2.symm
      have h1 : degOf τ v₀ = 1 := hτ.2.1 i₀
      omega
    have hlift : ∀ {x y : BinV P.card} (q : τ.Walk x y), (∀ u ∈ q.support, u ≠ v₀) →
        ∀ (hx : x ≠ v₀) (hy : y ≠ v₀), T'.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y q hq hx hy
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x₁ y₁ z₁ hxy rest ih =>
        have hy1 : y₁ ≠ v₀ := hq y₁ (by simp)
        have hstep : T'.Adj ⟨x₁, hx⟩ ⟨y₁, hy1⟩ := hxy
        exact (SimpleGraph.Adj.reachable hstep).trans
          (ih (fun u hu => hq u (by simp [hu])) hy1 hy)
    exact hlift wp.1 (fun u hu hEq => hnotv (hEq ▸ hu)) a.2 b.2
  let emb : V' ↪ BinV P.card := ⟨Subtype.val, Subtype.val_injective⟩
  have hedge_eq : (edgesOf T').map emb.sym2Map = (edgesOf τ).filter (fun e => ¬ (v₀ ∈ e)) := by
    ext e
    simp only [Finset.mem_map, mem_edgesOf, Finset.mem_filter]
    constructor
    · rintro ⟨s', hs', rfl⟩
      induction s' using Sym2.inductionOn with
      | _ a b =>
        refine ⟨hs', ?_⟩
        simp [emb, Sym2.mem_iff, a.2.symm, b.2.symm]
    · rintro ⟨he, hvnot⟩
      induction e using Sym2.inductionOn with
      | _ x y =>
        have hx : x ≠ v₀ := fun h => hvnot (by simp [h])
        have hy : y ≠ v₀ := fun h => hvnot (by simp [h])
        exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), he, rfl⟩
  have hnb_v0 : nbrsOf τ v₀ = {.inr j₀} := by
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (hτ.2.1 i₀)
    have hmem : (Sum.inr j₀ : BinV P.card) ∈ ({u} : Finset (BinV P.card)) :=
      hu ▸ (mem_nbrsOf τ v₀ (.inr j₀)).mpr hadj
    rw [← Finset.mem_singleton.mp hmem] at hu
    exact hu
  have hinc_eq : (edgesOf τ).filter (fun e => v₀ ∈ e) = {s(v₀, .inr j₀)} := by
    ext e
    simp only [Finset.mem_filter, mem_edgesOf, Finset.mem_singleton]
    constructor
    · rintro ⟨he, hvmem⟩
      obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp hvmem
      have hx : x ∈ ({.inr j₀} : Finset (BinV P.card)) := hnb_v0 ▸ (mem_nbrsOf τ v₀ x).mpr he
      rw [Finset.mem_singleton.mp hx]
    · rintro rfl
      exact ⟨hadj, by simp⟩
  have hT'card : (edgesOf T').card + 1 = Fintype.card V' := by
    have hpart := card_filter_add_not (edgesOf τ) (fun e => v₀ ∈ e)
    have hmap : (edgesOf T').card = ((edgesOf τ).filter (fun e => ¬ (v₀ ∈ e))).card := by
      rw [← hedge_eq, Finset.card_map]
    have hinc_card : ((edgesOf τ).filter (fun e => v₀ ∈ e)).card = 1 := by
      rw [hinc_eq, Finset.card_singleton]
    have hce := card_edgesOf_tree τ hτ.1
    omega
  have hT'tree : T'.IsTree := isTree_of_connected_and_card T' hT'conn hT'card
  let pos' : V' → Pt := fun x => Sum.elim p s x.1
  let termFun : P → V' := fun q =>
    if h : eP.symm q = i₀ then ⟨.inr j₀, by simp [v₀]⟩
    else ⟨.inl (eP.symm q), fun hc => h (Sum.inl.inj hc)⟩
  have hterm_inj : Function.Injective termFun := by
    intro q₁ q₂ h
    dsimp only [termFun] at h
    split_ifs at h with h1 h2 h2
    · exact eP.symm.injective (h1.trans h2.symm)
    · exact False.elim (by cases congrArg Subtype.val h)
    · exact False.elim (by cases congrArg Subtype.val h)
    · exact eP.symm.injective (Sum.inl.inj (congrArg Subtype.val h))
  let termV : P ↪ V' := ⟨termFun, hterm_inj⟩
  have hpt : ∀ q : P, pos' (termV q) = q.1 := by
    intro q
    change Sum.elim p s (termFun q).1 = q.1
    dsimp only [termFun]
    split_ifs with h
    · change s j₀ = q.1
      rw [← heq, ← h, eP.apply_symm_apply]
    · change (eP (eP.symm q)).1 = q.1
      rw [eP.apply_symm_apply]
  let eqv : V' ≃ Fin (Fintype.card V') := Fintype.equivFin V'
  let R' := mkSteinerRep eqv T' hT'tree pos' termV hpt
  have hdeg_map : ∀ x : V', degOf R'.T (eqv x) = degOf T' x := fun x => degOf_map eqv T' x
  have hdeg_j0 : degOf T' ⟨.inr j₀, by simp [v₀]⟩ = 2 := by
    unfold degOf
    have hbij : (nbrsOf T' ⟨.inr j₀, by simp [v₀]⟩).card =
        ((nbrsOf τ (.inr j₀)).erase v₀).card := by
      refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
      · intro a ha
        exact Finset.mem_erase.mpr ⟨a.2, (mem_nbrsOf τ (.inr j₀) a.1).mpr ((mem_nbrsOf T' _ _).mp ha)⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro u hu
        obtain ⟨hne, hadj_u⟩ := Finset.mem_erase.mp hu
        exact ⟨⟨u, hne⟩, (mem_nbrsOf T' _ _).mpr ((mem_nbrsOf τ (.inr j₀) u).mp hadj_u), rfl⟩
    rw [hbij, Finset.card_erase_of_mem ((mem_nbrsOf τ (.inr j₀) v₀).mpr hadj.symm)]
    have h3 : (nbrsOf τ (.inr j₀)).card = 3 := hτ.2.2 j₀
    omega
  have hdeg_other_inr : ∀ (j : Fin (P.card - 2)), j ≠ j₀ →
      degOf T' ⟨.inr j, by simp [v₀]⟩ = 3 := by
    intro j hjj0
    unfold degOf
    have hnot_v0 : ¬ τ.Adj (.inr j) v₀ := fun h => by
      have hmem : (Sum.inr j : BinV P.card) ∈ ({.inr j₀} : Finset (BinV P.card)) :=
        hnb_v0 ▸ (mem_nbrsOf τ v₀ (.inr j)).mpr h.symm
      exact hjj0 (Sum.inr.inj (Finset.mem_singleton.mp hmem))
    have hbij : (nbrsOf T' ⟨.inr j, by simp [v₀]⟩).card = (nbrsOf τ (.inr j)).card := by
      refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
      · intro a ha; exact (mem_nbrsOf τ (.inr j) a.1).mpr ((mem_nbrsOf T' _ _).mp ha)
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro u hu
        have hadj_u := (mem_nbrsOf τ (.inr j) u).mp hu
        have hne : u ≠ v₀ := fun h => hnot_v0 (h ▸ hadj_u)
        exact ⟨⟨u, hne⟩, (mem_nbrsOf T' _ _).mpr hadj_u, rfl⟩
    rw [hbij]
    exact hτ.2.2 j
  refine ⟨R', ?_, ?_, ?_⟩
  · rw [repWeight_mkSteinerRep]
    unfold binWeight graphWeight
    have hsum1 : ∑ s' ∈ edgesOf T', edgeWt pos' s' =
        ∑ e ∈ (edgesOf T').map emb.sym2Map, edgeWt (Sum.elim p s) e := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun s' _ => ?_
      induction s' using Sym2.inductionOn with | _ a b => rfl
    have hsplit : ∑ e ∈ edgesOf τ, edgeWt (Sum.elim p s) e =
        (∑ e ∈ (edgesOf τ).filter (fun e => v₀ ∈ e), edgeWt (Sum.elim p s) e) +
        (∑ e ∈ (edgesOf τ).filter (fun e => ¬ (v₀ ∈ e)), edgeWt (Sum.elim p s) e) :=
      (Finset.sum_filter_add_sum_filter_not (edgesOf τ) (fun e => v₀ ∈ e) (edgeWt (Sum.elim p s))).symm
    rw [hsum1, hedge_eq, hsplit, hinc_eq, Finset.sum_singleton]
    have hzero : edgeWt (Sum.elim p s) s(v₀, .inr j₀) = 0 := by
      change dist (p i₀) (s j₀) = 0
      rw [show p i₀ = s j₀ from heq, dist_self]
    rw [hzero, zero_add]
  · intro idx hnt
    obtain ⟨x, rfl⟩ := eqv.surjective idx
    rw [hdeg_map]
    rcases x with ⟨u, hu⟩
    cases u with
    | inl i =>
      have hi_ne : i ≠ i₀ := fun h => hu (congrArg Sum.inl h)
      have hterm_eq : R'.term (eP i) = eqv ⟨.inl i, hu⟩ := by
        change eqv (termFun (eP i)) = eqv ⟨.inl i, hu⟩
        congr 1; apply Subtype.ext
        dsimp only [termFun]
        rw [eP.symm_apply_apply, dif_neg hi_ne]
      exact (hnt (eP i) hterm_eq).elim
    | inr j =>
      by_cases hjj0 : j = j₀
      · subst hjj0
        have hterm_eq : R'.term (eP i₀) = eqv ⟨.inr j, hu⟩ := by
          change eqv (termFun (eP i₀)) = eqv ⟨.inr j, hu⟩
          congr 1; apply Subtype.ext
          dsimp only [termFun]
          rw [eP.symm_apply_apply, dif_pos rfl]
        exact (hnt (eP i₀) hterm_eq).elim
      · have h3 := hdeg_other_inr j hjj0
        omega
  · have hterm_eq : R'.term (eP i₀) = eqv ⟨.inr j₀, by simp [v₀]⟩ := by
      change eqv (termFun (eP i₀)) = eqv ⟨.inr j₀, by simp [v₀]⟩
      congr 1; apply Subtype.ext
      dsimp only [termFun]
      rw [eP.symm_apply_apply, dif_pos rfl]
    rw [hterm_eq, hdeg_map, hdeg_j0]

private lemma mstLength_three_le (a b c : Pt) :
    mstLength ({a, b, c} : Finset Pt) ≤ dist a c + dist b c := by
  let p : Fin 3 → Pt := ![a, b, c]
  let G : SimpleGraph (Fin 3) := {
    Adj := fun i j => (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
    symm := ⟨fun _ _ h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
    loopless := ⟨fun i h => by fin_cases i <;> simp at h⟩
  }
  have hconn : G.Connected := by
    refine ⟨fun i j => ?_⟩
    have hto2 : ∀ k : Fin 3, G.Reachable k 2 := fun k => by
      fin_cases k
      · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, rfl⟩)
      · exact SimpleGraph.Adj.reachable (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · exact SimpleGraph.Reachable.refl 2
    exact (hto2 i).trans (hto2 j).symm
  have himg : Finset.image p Finset.univ = ({a, b, c} : Finset Pt) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [p]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rw [← himg]
  refine (mstLength_le_of_fin_connected p G hconn).trans ?_
  have hedges : G.edgeFinset = {s(0, 2), s(1, 2)} := by
    ext e
    induction e using Sym2.inductionOn with
    | _ i j =>
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_insert, Finset.mem_singleton]
      fin_cases i <;> fin_cases j <;> simp [G]
  rw [hedges, Finset.sum_pair (by decide)]
  simp [p]

private lemma fullBin_three (p : Fin 3 → Pt) (τ : SimpleGraph (BinV 3)) (s : Fin 1 → Pt)
    (hτ : IsFullBin 3 τ) :
    Real.sqrt 3 / 2 * mstLength (Finset.image p Finset.univ) ≤ binWeight p τ s := by
  have himg : Finset.image p Finset.univ = {p 0, p 1, p 2} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hwt : binWeight p τ s = dist (s 0) (p 0) + dist (s 0) (p 1) + dist (s 0) (p 2) := by
    rw [binWeight_decomp (by omega) p τ s hτ, Fin.sum_univ_three]
    have hp0 : termParent (by omega) hτ 0 = 0 := Fin.ext (by omega)
    have hp1 : termParent (by omega) hτ 1 = 0 := Fin.ext (by omega)
    have hp2 : termParent (by omega) hτ 2 = 0 := Fin.ext (by omega)
    have hint : edgesOf (intTree τ) = ∅ := by
      ext e
      induction e using Sym2.inductionOn with
      | _ j₁ j₂ =>
        simp only [mem_edgesOf, SimpleGraph.mem_edgeSet, Finset.notMem_empty, iff_false]
        intro h
        exact (intTree τ).ne_of_adj h (Fin.ext (by omega))
    unfold graphWeight
    rw [hp0, hp1, hp2, hint, Finset.sum_empty, add_zero,
      dist_comm (p 0), dist_comm (p 1), dist_comm (p 2)]
  rw [himg, hwt]
  have h3_nonneg : (0 : ℝ) ≤ Real.sqrt 3 / 2 := by positivity
  rcases le_total (dist (p 0) (p 2)) (dist (p 0) (p 1)) with h02_01 | h01_02
  · rcases le_total (dist (p 1) (p 2)) (dist (p 0) (p 1)) with h12_01 | h01_12
    · exact (mul_le_mul_of_nonneg_left (mstLength_three_le (p 0) (p 1) (p 2)) h3_nonneg).trans
        (fermat_three (p 0) (p 1) (p 2) (s 0) h02_01 h12_01)
    · have hset : ({p 0, p 1, p 2} : Finset Pt) = {p 1, p 2, p 0} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hset]
      have h1 : dist (p 1) (p 0) ≤ dist (p 1) (p 2) := by rw [dist_comm]; exact h01_12
      have h2 : dist (p 2) (p 0) ≤ dist (p 1) (p 2) := by rw [dist_comm]; exact h02_01.trans h01_12
      calc Real.sqrt 3 / 2 * mstLength {p 1, p 2, p 0}
          ≤ Real.sqrt 3 / 2 * (dist (p 1) (p 0) + dist (p 2) (p 0)) :=
            mul_le_mul_of_nonneg_left (mstLength_three_le (p 1) (p 2) (p 0)) h3_nonneg
        _ ≤ dist (s 0) (p 1) + dist (s 0) (p 2) + dist (s 0) (p 0) :=
            fermat_three (p 1) (p 2) (p 0) (s 0) h1 h2
        _ = dist (s 0) (p 0) + dist (s 0) (p 1) + dist (s 0) (p 2) := by ring
  · rcases le_total (dist (p 1) (p 2)) (dist (p 0) (p 2)) with h12_02 | h02_12
    · have hset : ({p 0, p 1, p 2} : Finset Pt) = {p 0, p 2, p 1} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hset]
      have h2 : dist (p 2) (p 1) ≤ dist (p 0) (p 2) := by rw [dist_comm]; exact h12_02
      calc Real.sqrt 3 / 2 * mstLength {p 0, p 2, p 1}
          ≤ Real.sqrt 3 / 2 * (dist (p 0) (p 1) + dist (p 2) (p 1)) :=
            mul_le_mul_of_nonneg_left (mstLength_three_le (p 0) (p 2) (p 1)) h3_nonneg
        _ ≤ dist (s 0) (p 0) + dist (s 0) (p 2) + dist (s 0) (p 1) :=
            fermat_three (p 0) (p 2) (p 1) (s 0) h01_02 h2
        _ = dist (s 0) (p 0) + dist (s 0) (p 1) + dist (s 0) (p 2) := by ring
    · have hset : ({p 0, p 1, p 2} : Finset Pt) = {p 1, p 2, p 0} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hset]
      have h1 : dist (p 1) (p 0) ≤ dist (p 1) (p 2) := by rw [dist_comm]; exact h01_02.trans h02_12
      have h2 : dist (p 2) (p 0) ≤ dist (p 1) (p 2) := by rw [dist_comm]; exact h02_12
      calc Real.sqrt 3 / 2 * mstLength {p 1, p 2, p 0}
          ≤ Real.sqrt 3 / 2 * (dist (p 1) (p 0) + dist (p 2) (p 0)) :=
            mul_le_mul_of_nonneg_left (mstLength_three_le (p 1) (p 2) (p 0)) h3_nonneg
        _ ≤ dist (s 0) (p 1) + dist (s 0) (p 2) + dist (s 0) (p 0) :=
            fermat_three (p 1) (p 2) (p 0) (s 0) h1 h2
        _ = dist (s 0) (p 0) + dist (s 0) (p 1) + dist (s 0) (p 2) := by ring

private lemma steiner_gp_two {P : Finset Pt} (hP : P.card = 2) (R : SteinerRep P) :
    Real.sqrt 3 / 2 * mstLength P ≤ repWeight R := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hP
  let p : Fin 2 → Pt := ![a, b]
  have himg : Finset.image p Finset.univ = ({a, b} : Finset Pt) := by
    ext x; simp [p, Fin.exists_fin_two, eq_comm]
  have hmst_le : mstLength ({a, b} : Finset Pt) ≤ dist a b := by
    rw [← himg]
    refine (mstLength_le_of_fin_connected p (⊤ : SimpleGraph (Fin 2)) SimpleGraph.connected_top).trans ?_
    have hedges : (⊤ : SimpleGraph (Fin 2)).edgeFinset = {s(0, 1)} := by
      ext e
      induction e using Sym2.inductionOn with
      | _ i j =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj,
          Finset.mem_singleton]
        fin_cases i <;> fin_cases j <;> simp
    rw [hedges, Finset.sum_singleton]
    simp [p]
  have hdist_le : dist a b ≤ repWeight R := by
    have ha : a ∈ ({a, b} : Finset Pt) := by simp
    have hb : b ∈ ({a, b} : Finset Pt) := by simp
    have hpath := dist_le_graphWeight_of_connected R.T R.pos R.isTree.connected
      (R.term ⟨a, ha⟩) (R.term ⟨b, hb⟩)
    rwa [R.pos_term ⟨a, ha⟩, R.pos_term ⟨b, hb⟩] at hpath
  have hsqrt_le : Real.sqrt 3 / 2 ≤ 1 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hpos : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    nlinarith
  have hsqrt_nn : (0 : ℝ) ≤ Real.sqrt 3 / 2 := by positivity
  calc Real.sqrt 3 / 2 * mstLength {a, b}
      ≤ Real.sqrt 3 / 2 * dist a b := mul_le_mul_of_nonneg_left hmst_le hsqrt_nn
    _ ≤ 1 * dist a b := mul_le_mul_of_nonneg_right hsqrt_le dist_nonneg
    _ = dist a b := one_mul _
    _ ≤ repWeight R := hdist_le

private lemma fullBin_three_of_eq {m : ℕ} (h : m = 3) (p : Fin m → Pt)
    (τ : SimpleGraph (BinV m)) (s : Fin (m - 2) → Pt) (hτ : IsFullBin m τ) :
    Real.sqrt 3 / 2 * mstLength (Finset.image p Finset.univ) ≤ binWeight p τ s := by
  subst h
  exact fullBin_three p τ s hτ

private lemma fullBin_stat_of_eq {m k : ℕ} (h : m = k) (p : Fin m → Pt)
    (τ : SimpleGraph (BinV m)) (s : Fin (m - 2) → Pt)
    (hτ : IsFullBin m τ) (hstat : IsStationary p τ s)
    (hgoal : ∀ (p' : Fin k → Pt) (τ' : SimpleGraph (BinV k)) (s' : Fin (k - 2) → Pt),
      IsFullBin k τ' → IsStationary p' τ' s' →
      Real.sqrt 3 / 2 * mstLength (Finset.image p' Finset.univ) ≤ binWeight p' τ' s') :
    Real.sqrt 3 / 2 * mstLength (Finset.image p Finset.univ) ≤ binWeight p τ s := by
  subst h
  exact hgoal p τ s hτ hstat

private lemma steiner_gp_le_six
    (h1 : ∀ a b c d e f g : ℝ,
      0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ e → 0 ≤ f → 0 ≤ g →
      Real.sqrt 3 / 2 * mstLength
        ({f • hexVec 3 + a • hexVec 2, f • hexVec 3 + b • hexVec 4, c • hexVec 1,
          g • hexVec 5 + d • hexVec 0, g • hexVec 5 + e • hexVec 4} : Finset Pt) ≤
        a + b + c + d + e + f + g)
    (h2 : ∀ a b c d e i f g h : ℝ,
      0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ e → 0 ≤ i → 0 ≤ f → 0 ≤ g → 0 ≤ h →
      Real.sqrt 3 / 2 * mstLength
        ({f • hexVec 3 + a • hexVec 2, f • hexVec 3 + b • hexVec 4, c • hexVec 1,
          g • hexVec 5 + d • hexVec 4,
          (g • hexVec 5 + h • hexVec 0) + e • hexVec 1,
          (g • hexVec 5 + h • hexVec 0) + i • hexVec 5} : Finset Pt) ≤
        a + b + c + d + e + i + f + g + h)
    (h3 : ∀ a b c d e i f g h : ℝ,
      0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ e → 0 ≤ i → 0 ≤ f → 0 ≤ g → 0 ≤ h →
      Real.sqrt 3 / 2 * mstLength
        ({f • hexVec 3 + a • hexVec 2, f • hexVec 3 + b • hexVec 4, c • hexVec 1,
          g • hexVec 5 + d • hexVec 0,
          (g • hexVec 5 + h • hexVec 4) + e • hexVec 3,
          (g • hexVec 5 + h • hexVec 4) + i • hexVec 5} : Finset Pt) ≤
        a + b + c + d + e + i + f + g + h)
    (h4 : ∀ a b c d e i f g h : ℝ,
      0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ e → 0 ≤ i → 0 ≤ f → 0 ≤ g → 0 ≤ h →
      Real.sqrt 3 / 2 * mstLength
        ({f • hexVec 0 + a • hexVec 1, f • hexVec 0 + b • hexVec 5,
          g • hexVec 2 + c • hexVec 1, g • hexVec 2 + d • hexVec 3,
          h • hexVec 4 + e • hexVec 3, h • hexVec 4 + i • hexVec 5} : Finset Pt) ≤
        a + b + c + d + e + i + f + g + h) :
    ∀ n : ℕ, 2 ≤ n → n ≤ 6 → ∀ (P : Finset Pt), P.card = n →
      ∀ (R : SteinerRep P), Real.sqrt 3 / 2 * mstLength P ≤ repWeight R := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn2 hn6 P hPcard R
    by_cases hn_eq2 : n = 2
    · exact steiner_gp_two (hPcard.trans hn_eq2) R
    have hn3 : 3 ≤ n := by omega
    obtain ⟨R₁, hw₁, hnt₁⟩ := rep_prune_all (by omega) R
    refine le_trans ?_ hw₁
    by_cases hsplit : ∃ p₀ : P, 2 ≤ degOf R₁.T (R₁.term p₀)
    · obtain ⟨p₀, hp₀⟩ := hsplit
      obtain ⟨P₁, P₂, Ra, Rb, hunion, hinter, h1ge, h1lt, h2ge, h2lt, hwsum⟩ :=
        rep_split_at_terminal R₁ hnt₁ p₀ hp₀
      have ih1 := ih P₁.card (by omega) h1ge (by omega) P₁ rfl Ra
      have ih2 := ih P₂.card (by omega) h2ge (by omega) P₂ rfl Rb
      have hsub := mstLength_union_le P₁ P₂ hinter
      rw [hunion] at hsub
      have h3nn : (0 : ℝ) ≤ Real.sqrt 3 / 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsub h3nn
      linarith
    · push Not at hsplit
      have hm2 : 2 ≤ R₁.m := by
        have := Fintype.card_le_of_injective R₁.term R₁.term.injective
        simp only [Fintype.card_coe, Fintype.card_fin] at this
        omega
      have hterm₁ : ∀ q : P, degOf R₁.T (R₁.term q) = 1 := fun q => by
        have hpos := tree_degOf_pos R₁.T R₁.isTree (by simpa using hm2) (R₁.term q)
        have hlt := hsplit q
        omega
      obtain ⟨R₂, hw₂, hterm₂, hnt₂⟩ := rep_make_cubic R₁ hterm₁ hnt₁
      rw [← hw₂]
      let eP : Fin P.card ≃ P := (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
      obtain ⟨τ₀, s₀, hτ₀, hw₀⟩ := cubic_to_fullBin (by omega) R₂ hterm₂ hnt₂ eP
      rw [← hw₀]
      let p : Fin P.card → Pt := fun i => (eP i).1
      have himg_P : Finset.image p Finset.univ = P := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, p]
        constructor
        · rintro ⟨i, rfl⟩; exact (eP i).2
        · intro hx; exact ⟨eP.symm ⟨x, hx⟩, by rw [eP.apply_symm_apply]⟩
      have hmst_eq : mstLength P = mstLength (Finset.image p Finset.univ) :=
        congrArg mstLength himg_P.symm
      by_cases hn_eq3 : n = 3
      · have hcard3 : P.card = 3 := hPcard.trans hn_eq3
        rw [hmst_eq]
        exact fullBin_three_of_eq hcard3 p τ₀ s₀ hτ₀
      have hn4 : 4 ≤ P.card := by omega
      obtain ⟨τ_opt, s_opt, hτ_opt, hmin⟩ :=
        exists_global_min_fullBin (by omega) p ⟨τ₀, hτ₀⟩
      refine le_trans ?_ (hmin τ₀ s₀ hτ₀)
      by_cases hzerot : ∃ (i : Fin P.card) (j : Fin (P.card - 2)),
          τ_opt.Adj (.inl i) (.inr j) ∧ p i = s_opt j
      · obtain ⟨i₀, j₀, hadj0, heq0⟩ := hzerot
        obtain ⟨R', hw', hnt', hdeg'⟩ :=
          zero_terminal_edge_splits hn4 eP τ_opt s_opt hτ_opt i₀ j₀ hadj0 heq0
        rw [← hw']
        obtain ⟨P₁, P₂, Ra, Rb, hunion, hinter, h1ge, h1lt, h2ge, h2lt, hwsum⟩ :=
          rep_split_at_terminal R' hnt' (eP i₀) hdeg'
        have ih1 := ih P₁.card (by omega) h1ge (by omega) P₁ rfl Ra
        have ih2 := ih P₂.card (by omega) h2ge (by omega) P₂ rfl Rb
        have hsub := mstLength_union_le P₁ P₂ hinter
        rw [hunion] at hsub
        have h3nn : (0 : ℝ) ≤ Real.sqrt 3 / 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hsub h3nn
        linarith
      · push Not at hzerot
        have hno_int := no_zero_internal_edge (by omega) p τ_opt s_opt hτ_opt hmin hzerot
        have hstat : IsStationary p τ_opt s_opt := by
          have hall_ne : ∀ u v : BinV P.card, τ_opt.Adj u v →
              Sum.elim p s_opt u ≠ Sum.elim p s_opt v := by
            intro u v huv
            cases u with
            | inl i₁ =>
              cases v with
              | inl i₂ => exact (fullBin_no_term_adj (by omega) hτ_opt i₁ i₂ huv).elim
              | inr j₂ => exact hzerot i₁ j₂ huv
            | inr j₁ =>
              cases v with
              | inl i₂ => exact (hzerot i₂ j₁ huv.symm).symm
              | inr j₂ => exact hno_int j₁ j₂ huv
          refine ⟨hall_ne, fun j u₁ u₂ u₃ h12 h13 h23 hnb => ?_⟩
          have hv1 : Sum.elim p s_opt u₁ - s_opt j ≠ 0 :=
            sub_ne_zero.mpr (hall_ne u₁ (.inr j) ((mem_nbrsOf τ_opt (.inr j) u₁).mp (hnb ▸ by simp)).symm)
          have hv2 : Sum.elim p s_opt u₂ - s_opt j ≠ 0 :=
            sub_ne_zero.mpr (hall_ne u₂ (.inr j) ((mem_nbrsOf τ_opt (.inr j) u₂).mp (hnb ▸ by simp)).symm)
          have hv3 : Sum.elim p s_opt u₃ - s_opt j ≠ 0 :=
            sub_ne_zero.mpr (hall_ne u₃ (.inr j) ((mem_nbrsOf τ_opt (.inr j) u₃).mp (hnb ▸ by simp)).symm)
          exact global_min_stationarity p τ_opt s_opt hτ_opt hmin j u₁ u₂ u₃ h12 h13 h23 hnb hv1 hv2 hv3
        have hcases : P.card = 4 ∨ P.card = 5 ∨ P.card = 6 := by omega
        rcases hcases with h4c | h5c | h6c
        · rw [hmst_eq]
          exact fullBin_stat_of_eq h4c p τ_opt s_opt hτ_opt hstat
            (fun p' τ' s' hτ' hstat' => fullBin_four_stationary p' τ' s' hτ' hstat' pollak_four)
        · rw [hmst_eq]
          exact fullBin_stat_of_eq h5c p τ_opt s_opt hτ_opt hstat
            (fun p' τ' s' hτ' hstat' => fullBin_five_stationary h1 p' τ' s' hτ' hstat')
        · rw [hmst_eq]
          exact fullBin_stat_of_eq h6c p τ_opt s_opt hτ_opt hstat
            (fun p' τ' s' hτ' hstat' => fullBin_six_stationary h2 h3 h4 p' τ' s' hτ' hstat')

end GraphVariational

/-- Five-terminal hexagonal Steiner-ratio inequality (unique 120-degree full Steiner topology). -/
def H1 : Prop :=
  ∀ a b c d e f g : ℝ,
    0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ e → 0 ≤ f → 0 ≤ g →
    let u0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let u1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2]
    let u2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2]
    let u3 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let u4 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, -Real.sqrt 3 / 2]
    let u5 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, -Real.sqrt 3 / 2]
    let s1 := f • u3
    let s3 := g • u5
    Real.sqrt 3 / 2 * OMA.S_mo_144081.mstLength
      ({s1 + a • u2, s1 + b • u4, c • u1, s3 + d • u0, s3 + e • u4} :
        Finset (EuclideanSpace ℝ (Fin 2))) ≤
      a + b + c + d + e + f + g

/-- Six-terminal hexagonal Steiner-ratio inequality for the zigzag caterpillar topology. -/
def H2 : Prop :=
  ∀ a b c d e i f g h : ℝ,
    0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ e → 0 ≤ i → 0 ≤ f → 0 ≤ g → 0 ≤ h →
    let u0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let u1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2]
    let u2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2]
    let u3 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let u4 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, -Real.sqrt 3 / 2]
    let u5 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, -Real.sqrt 3 / 2]
    let s1 := f • u3
    let s3 := g • u5
    let s4 := s3 + h • u0
    Real.sqrt 3 / 2 * OMA.S_mo_144081.mstLength
      ({s1 + a • u2, s1 + b • u4, c • u1, s3 + d • u4, s4 + e • u1, s4 + i • u5} :
        Finset (EuclideanSpace ℝ (Fin 2))) ≤
      a + b + c + d + e + i + f + g + h

/-- Six-terminal hexagonal Steiner-ratio inequality for the U-shaped caterpillar topology. -/
def H3 : Prop :=
  ∀ a b c d e i f g h : ℝ,
    0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ e → 0 ≤ i → 0 ≤ f → 0 ≤ g → 0 ≤ h →
    let u0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let u1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2]
    let u2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2]
    let u3 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let u4 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, -Real.sqrt 3 / 2]
    let u5 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, -Real.sqrt 3 / 2]
    let s1 := f • u3
    let s3 := g • u5
    let s4 := s3 + h • u4
    Real.sqrt 3 / 2 * OMA.S_mo_144081.mstLength
      ({s1 + a • u2, s1 + b • u4, c • u1, s3 + d • u0, s4 + e • u3, s4 + i • u5} :
        Finset (EuclideanSpace ℝ (Fin 2))) ≤
      a + b + c + d + e + i + f + g + h

/-- Six-terminal hexagonal Steiner-ratio inequality for the Y-star (snowflake) topology. -/
def H4 : Prop :=
  ∀ a b c d e i f g h : ℝ,
    0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ e → 0 ≤ i → 0 ≤ f → 0 ≤ g → 0 ≤ h →
    let u0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let u1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2]
    let u2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2]
    let u3 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let u4 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, -Real.sqrt 3 / 2]
    let u5 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, -Real.sqrt 3 / 2]
    let s1 := f • u0
    let s2 := g • u2
    let s3 := h • u4
    Real.sqrt 3 / 2 * OMA.S_mo_144081.mstLength
      ({s1 + a • u1, s1 + b • u5, s2 + c • u1, s2 + d • u3, s3 + e • u3, s3 + i • u5} :
        Finset (EuclideanSpace ℝ (Fin 2))) ≤
      a + b + c + d + e + i + f + g + h

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_144081_R1.H1 := by
  intro h1 h2 h3 h4 P Q hPQ h2card h6card _hgrid
  obtain ⟨R, hR⟩ := rep_of_subset hPQ (Finset.card_pos.mp (by omega))
  rw [← hR]
  exact steiner_gp_le_six h1 h2 h3 h4 P.card h2card h6card P rfl R

end OMA.R_mo_144081_R1_H1_R1
