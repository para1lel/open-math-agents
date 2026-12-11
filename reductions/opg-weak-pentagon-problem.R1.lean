import OMAStatements.S_opg_weak_pentagon_problem

/-!
# Weak pentagon via the Clebsch graph

In the four-coordinate model of the Clebsch graph, adjacent words agree in at most one
bit. Appending the parity bit makes adjacent words agree in exactly one of five bits.
The agreement coordinate colors the edge, and each coordinate is a two-coloring of
the graph with its agreement edges removed. Conversely, four of the two-colorings
provided by the original statement give the four-coordinate labeling.

The girth-at-least-17 hypothesis isolates the published theorem of DeVos and Šámal
([arXiv:math/0602580v2](https://arxiv.org/abs/math/0602580v2), Theorem 1.3). The
second hypothesis only concerns nonbipartite triangle-free cubic graphs with a short cycle.
-/

namespace OMA.R_opg_weak_pentagon_problem_R1

private theorem bit_sub (x y : ZMod 2) : y - x = if x = y then 0 else 1 := by
  exact (by decide : ∀ x y : ZMod 2, y - x = if x = y then 0 else 1) x y

/-- Appending parity turns at most one agreement into exactly one agreement. -/
private theorem parity_agreement (a b : Fin 4 → ZMod 2)
    (h : ∀ i j, a i = b i → a j = b j → i = j) :
    ∃ k : Fin 5, ∀ i : Fin 5,
      Fin.snoc (α := fun _ => ZMod 2) a (∑ j, a j) i =
        Fin.snoc (α := fun _ => ZMod 2) b (∑ j, b j) i ↔ i = k := by
  classical
  have hsum : (∑ j, b j) - (∑ j, a j) = ∑ j, if a j = b j then 0 else 1 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => bit_sub (a j) (b j)
  by_cases he : ∃ j, a j = b j
  · obtain ⟨j, hj⟩ := he
    have heq (i : Fin 4) : a i = b i ↔ i = j :=
      ⟨fun hi => h i j hi hj, fun hij => hij.symm ▸ hj⟩
    have hodd : (∑ i, a i) ≠ ∑ i, b i := by
      intro hab
      rw [hab, sub_self] at hsum
      have hcount : (∑ i : Fin 4, if i = j then (0 : ZMod 2) else 1) = 1 := by
        fin_cases j <;> decide
      simp only [heq, hcount, zero_ne_one] at hsum
    refine ⟨j.castSucc, fun i => ?_⟩
    cases i using Fin.lastCases with
    | last =>
      simpa only [Fin.snoc_last] using iff_of_false hodd (Fin.castSucc_ne_last j).symm
    | cast i => simpa only [Fin.snoc_castSucc, Fin.castSucc_inj] using heq i
  · have hne (i : Fin 4) : a i ≠ b i := fun hi => he ⟨i, hi⟩
    have heven : (∑ i, a i) = ∑ i, b i := by
      have hcount : (∑ _ : Fin 4, (1 : ZMod 2)) = 0 := by decide
      simp only [if_neg (hne _), hcount] at hsum
      exact (sub_eq_zero.mp hsum).symm
    refine ⟨Fin.last 4, fun i => ?_⟩
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, Fin.snoc_last]
      exact ⟨fun _ => rfl, fun _ => heven⟩
    | cast i =>
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact iff_of_false (hne i) (Fin.castSucc_ne_last i)

/-- Four cuts with disjoint complements give an edge coloring with five cut complements. -/
theorem edge_coloring_of_clebsch {V : Type} {G : SimpleGraph V} (f : V → Fin 4 → ZMod 2)
    (hf : ∀ ⦃u v⦄, G.Adj u v → ∀ i j, f u i = f v i → f u j = f v j → i = j) :
    ∃ c : Sym2 V → Fin 5, ∀ i : Fin 5, (G.deleteEdges {e | c e = i}).Colorable 2 := by
  classical
  let bits (v : V) : Fin 5 → ZMod 2 := Fin.snoc (α := fun _ => ZMod 2) (f v) (∑ j, f v j)
  let pick (p : Fin 5 → Prop) : Fin 5 := if h : ∃ i, p i then h.choose else 0
  let c : Sym2 V → Fin 5 := Sym2.lift ⟨fun u v => pick (fun i => bits u i = bits v i),
    fun _ _ => congrArg pick (funext fun _ => propext eq_comm)⟩
  refine ⟨c, fun i => ⟨SimpleGraph.Coloring.mk (fun v => (ZMod.finEquiv 2).symm (bits v i)) ?_⟩⟩
  intro u v huv
  obtain ⟨hadj, hc⟩ := SimpleGraph.deleteEdges_adj.mp huv
  obtain ⟨k, hk⟩ := parity_agreement (f u) (f v) (hf hadj)
  have hex : ∃ j, bits u j = bits v j := ⟨k, (hk k).mpr rfl⟩
  have hagree : bits u (c s(u, v)) = bits v (c s(u, v)) := by
    change bits u (pick _) = bits v (pick _)
    simp only [pick, dif_pos hex]
    exact hex.choose_spec
  intro heq
  exact hc (((hk _).mp hagree).trans ((hk i).mp ((ZMod.finEquiv 2).symm.injective heq)).symm)

/-- The edge-coloring formulation already implies the four-coordinate labeling. -/
theorem clebsch_of_edge_coloring {V : Type} {G : SimpleGraph V} (c : Sym2 V → Fin 5)
    (hc : ∀ i : Fin 5, (G.deleteEdges {e | c e = i}).Colorable 2) :
    ∃ f : V → Fin 4 → ZMod 2,
      ∀ ⦃u v⦄, G.Adj u v → ∀ i j, f u i = f v i → f u j = f v j → i = j := by
  classical
  let b (i : Fin 5) := Classical.choice (hc i)
  refine ⟨fun v i => ZMod.finEquiv 2 (b i.castSucc v), ?_⟩
  intro u v huv i j hi hj
  have agree (k : Fin 4) (hk : b k.castSucc u = b k.castSucc v) : c s(u, v) = k.castSucc := by
    by_contra hne
    exact (b k.castSucc).valid (SimpleGraph.deleteEdges_adj.mpr ⟨huv, hne⟩) hk
  apply Fin.castSucc_inj.mp
  exact (agree i ((ZMod.finEquiv 2).injective hi)).symm.trans
    (agree j ((ZMod.finEquiv 2).injective hj))

/-- The Clebsch labeling for the high-girth case of DeVos and Šámal's theorem. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → 17 ≤ G.egirth →
    ∃ f : V → Fin 4 → ZMod 2,
      ∀ ⦃u v⦄, G.Adj u v → ∀ i j, f u i = f v i → f u j = f v j → i = j

/-- The Clebsch labeling for nonbipartite triangle-free cubic graphs with a short cycle. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → G.CliqueFree 3 → G.egirth < 17 → ¬ G.Colorable 2 →
    ∃ f : V → Fin 4 → ZMod 2,
      ∀ ⦃u v⦄, G.Adj u v → ∀ i j, f u i = f v i → f u j = f v j → i = j

theorem main : H1 → H2 → type_of% @OMA.S_opg_weak_pentagon_problem.main := by
  intro high short V _ G _ hreg htri
  by_cases hbi : G.Colorable 2
  · refine ⟨fun _ => 0, fun i => hbi.mono_left ?_⟩
    intro u v huv
    exact (SimpleGraph.deleteEdges_adj.mp huv).1
  have hlabels : ∃ f : V → Fin 4 → ZMod 2,
      ∀ ⦃u v⦄, G.Adj u v → ∀ i j, f u i = f v i → f u j = f v j → i = j := by
    by_cases hg : 17 ≤ G.egirth
    · exact high V G hreg hg
    · exact short V G hreg htri (lt_of_not_ge hg) hbi
  obtain ⟨f, hf⟩ := hlabels
  exact edge_coloring_of_clebsch f hf

end OMA.R_opg_weak_pentagon_problem_R1
