import OMAReductions.R_opg_faithful_cycle_covers_R1_H1_R1
import Mathlib

/-!
An empty cut separates the edges into two smaller cubic multigraphs. The
restriction preserves admissibility and cubic degrees, and an inclusion of
one side sends minimal even sets to minimal even sets. Adding the two side
covers therefore preserves multiplicity two. The remaining connected cases
are separated by whether the endpoint map is injective.
-/

namespace OMA.R_opg_faithful_cycle_covers_R1_H1_R1_H1_R1

open OMA.S_opg_faithful_cycle_covers
open OMA.R_opg_faithful_cycle_covers_R1
open OMA.R_opg_faithful_cycle_covers_R1_H1_R1

section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (ends : E → Sym2 V) (X : Set V)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private lemma sideEnds_map (e : {e : E // ∀ v ∈ ends e, v ∈ X}) :
    ((ends e.val).attachWith e.property).map Subtype.val = ends e.val :=
  Sym2.attachWith_map_subtypeVal e.property

private lemma sideEnds_mem (e : {e : E // ∀ v ∈ ends e, v ∈ X}) (v : X) :
    v ∈ (ends e.val).attachWith e.property ↔ v.val ∈ ends e.val := by
  calc
    _ ↔ v.val ∈ ((ends e.val).attachWith e.property).map Subtype.val := by
      rw [Sym2.mem_map]
      constructor
      · exact fun h => ⟨v, h, rfl⟩
      · rintro ⟨w, hw, hv⟩
        rwa [← Subtype.ext hv]
    _ ↔ _ := by rw [sideEnds_map ends X e]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private lemma cut_membership {e : E} : e ∈ cut ends X ↔ ∃ x ∈ X, ∃ y ∉ X, ends e = s(x, y) := by
  unfold cut
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma cut_empty_closed (h : cut ends X = ∅) {e : E} {x y : V}
    (he : ends e = s(x, y)) (hx : x ∈ X) : y ∈ X := by
  by_contra hy
  have hm : e ∈ cut ends X := (cut_membership ends X).mpr ⟨x, hx, y, hy, he⟩
  simp [h] at hm

private lemma side_of_incident (h : cut ends X = ∅) {e : E} {v : V} (hv : v ∈ X)
    (he : v ∈ ends e) : ∀ w ∈ ends e, w ∈ X := by
  obtain ⟨u, heq⟩ := Sym2.mem_iff_exists.mp he
  have hu := cut_empty_closed ends X h heq hv
  intro w hw
  rw [heq, Sym2.mem_iff] at hw
  rcases hw with rfl | rfl
  · exact hv
  · exact hu

private lemma cut_compl_empty (h : cut ends X = ∅) : cut ends Xᶜ = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨y, hy, x, hx, heq⟩ := (cut_membership ends Xᶜ).mp he
  exact hy (cut_empty_closed ends X h (heq.trans Sym2.eq_swap) (by simpa using hx))

private lemma side_filter_map (C : Finset {e : E // ∀ v ∈ ends e, v ∈ X}) (v : X) :
    (C.filter (fun e => v ∈ (ends e.val).attachWith e.property)).map (Function.Embedding.subtype _) =
      (C.map (Function.Embedding.subtype _)).filter (fun e => v.val ∈ ends e) := by
  classical
  rw [Finset.filter_map]
  congr 1
  ext e
  simp only [Finset.mem_filter, sideEnds_mem, Function.comp_apply, Function.Embedding.subtype_apply]

private lemma even_side_iff (C : Finset {e : E // ∀ v ∈ ends e, v ∈ X}) :
    IsEven (fun e => (ends e.val).attachWith e.property) C ↔
      IsEven ends (C.map (Function.Embedding.subtype _)) := by
  classical
  constructor
  · intro h v
    by_cases hv : v ∈ X
    · have he := h ⟨v, hv⟩
      rw [← side_filter_map ends X C ⟨v, hv⟩, Finset.card_map]
      exact he
    · have hz : (C.map (Function.Embedding.subtype _)).filter (fun e => v ∈ ends e) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨hem, hin⟩ := Finset.mem_filter.mp he
        obtain ⟨f, _, rfl⟩ := Finset.mem_map.mp hem
        exact hv (f.property v hin)
      simp [hz]
  · intro h v
    simpa [← side_filter_map ends X C v] using h v.val

private lemma cycle_side_map {C : Finset {e : E // ∀ v ∈ ends e, v ∈ X}}
    (h : IsCycle (fun e => (ends e.val).attachWith e.property) C) :
    IsCycle ends (C.map (Function.Embedding.subtype _)) := by
  classical
  refine ⟨h.1.map, (even_side_iff ends X C).mp h.2.1, ?_⟩
  intro D hDC hn he
  let D' := D.subtype (fun e => ∀ v ∈ ends e, v ∈ X)
  have hm : D'.map (Function.Embedding.subtype _) = D := by
    apply Finset.subtype_map_of_mem
    intro e heD
    obtain ⟨f, _, rfl⟩ := Finset.mem_map.mp (hDC heD)
    exact f.property
  have hsub : D' ⊆ C := Finset.map_subset_map.mp (hm ▸ hDC)
  have hn' : D'.Nonempty := Finset.map_nonempty.mp (hm ▸ hn)
  have he' := (even_side_iff ends X D').mpr (hm ▸ he)
  rw [← hm, h.2.2 D' hsub hn' he']

private lemma side_cut_map [Fintype {e : E // ∀ v ∈ ends e, v ∈ X}] (h : cut ends X = ∅) (Y : Set X) :
    (cut (fun e : {e : E // ∀ v ∈ ends e, v ∈ X} => (ends e.val).attachWith e.property) Y).map
      (Function.Embedding.subtype _) = cut ends (Subtype.val '' Y) := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨x, hx, y, hy, hxy⟩ := (cut_membership _ Y).mp hf
    have hy' : y.val ∉ Subtype.val '' Y := by
      rintro ⟨z, hz, heq⟩
      exact hy (Subtype.ext heq ▸ hz)
    have heq := congrArg (Sym2.map (Subtype.val : X → V)) hxy
    rw [sideEnds_map, Sym2.map_mk] at heq
    exact (cut_membership ends _).mpr ⟨x.val, ⟨x, hx, rfl⟩, y.val, hy', heq⟩
  · intro he
    obtain ⟨_, ⟨x, hx, rfl⟩, y, hy, heq⟩ := (cut_membership ends _).mp he
    have hyX : y ∈ X := cut_empty_closed ends X h heq x.property
    let f : {e : E // ∀ v ∈ ends e, v ∈ X} :=
      ⟨e, side_of_incident ends X h x.property (heq ▸ Sym2.mem_mk_left _ _)⟩
    have hy' : (⟨y, hyX⟩ : X) ∉ Y := fun hyY => hy ⟨⟨y, hyX⟩, hyY, rfl⟩
    have hxy : (ends f.val).attachWith f.property = s(x, (⟨y, hyX⟩ : X)) := by
      apply Sym2.map.injective (Subtype.val_injective : Function.Injective (Subtype.val : X → V))
      rwa [sideEnds_map, Sym2.map_mk]
    exact Finset.mem_map.mpr ⟨f, (cut_membership _ Y).mpr ⟨x, hx, _, hy', hxy⟩, rfl⟩

private lemma side_admissible [Fintype {e : E // ∀ v ∈ ends e, v ∈ X}] (h : cut ends X = ∅)
    (ha : Admissible ends (fun _ => 2)) :
    Admissible (fun e : {e : E // ∀ v ∈ ends e, v ∈ X} => (ends e.val).attachWith e.property)
      (fun _ => 2) := by
  refine ⟨fun _ => by norm_num, ?_, ?_⟩
  · intro Y
    simpa only [← side_cut_map ends X h Y, Finset.sum_map] using ha.2.1 (Subtype.val '' Y)
  · intro Y e he
    have hm : e.val ∈ cut ends (Subtype.val '' Y) := by
      rw [← side_cut_map ends X h Y]
      exact Finset.mem_map.mpr ⟨e, he, rfl⟩
    simpa only [← side_cut_map ends X h Y, Finset.sum_map] using ha.2.2 (Subtype.val '' Y) e.val hm

private lemma side_cubic [Fintype {e : E // ∀ v ∈ ends e, v ∈ X}] (h : cut ends X = ∅)
    (hc : ∀ v : V, (Finset.univ.filter fun e => v ∈ ends e).card = 3) (v : X) :
    (Finset.univ.filter fun e : {e : E // ∀ v ∈ ends e, v ∈ X} =>
      v ∈ (ends e.val).attachWith e.property).card = 3 := by
  classical
  have hm : ((Finset.univ : Finset {e : E // ∀ v ∈ ends e, v ∈ X}).map
      (Function.Embedding.subtype _)).filter (fun e => v.val ∈ ends e) =
      Finset.univ.filter (fun e => v.val ∈ ends e) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · exact And.right
    · intro he
      exact ⟨⟨⟨e, side_of_incident ends X h v.property he⟩, rfl⟩, he⟩
  rw [← Finset.card_map (f := Function.Embedding.subtype _), side_filter_map, hm, hc]

omit [Fintype V] [DecidableEq V] [Fintype E] in
private lemma side_cover_count (L : Multiset (Finset {e : E // ∀ v ∈ ends e, v ∈ X}))
    (e : E) (h : ∀ v ∈ ends e, v ∈ X) :
    ((L.map fun C => C.map (Function.Embedding.subtype _)).filter fun C => e ∈ C).card =
      (L.filter fun C => ⟨e, h⟩ ∈ C).card := by
  classical
  let f : {e : E // ∀ v ∈ ends e, v ∈ X} ↪ E := Function.Embedding.subtype _
  change ((L.map fun C => C.map f).filter fun C => f ⟨e, h⟩ ∈ C).card = _
  simp [Multiset.filter_map]

omit [Fintype V] [DecidableEq V] [Fintype E] in
private lemma side_cover_zero (L : Multiset (Finset {e : E // ∀ v ∈ ends e, v ∈ X}))
    (e : E) (h : ¬ ∀ v ∈ ends e, v ∈ X) :
    ((L.map fun C => C.map (Function.Embedding.subtype _)).filter fun C => e ∈ C).card = 0 := by
  classical
  rw [Multiset.filter_map, Multiset.card_map]
  have hf : (L.filter fun C => e ∈ C.map (Function.Embedding.subtype _)) = 0 := by
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro C hm
    obtain ⟨f, _, rfl⟩ := Finset.mem_map.mp (Multiset.mem_filter.mp hm).2
    exact h f.property
  rw [show (L.filter ((e ∈ ·) ∘ Finset.map (Function.Embedding.subtype _))) = 0 from hf]
  rfl

end

private lemma connected_cases (hcase :
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (ends : E → Sym2 V),
      3 ≤ Fintype.card V → (∀ e, ¬ (ends e).IsDiag) →
      Admissible ends (fun _ => 2) → ¬ IsEven ends Finset.univ →
      ¬ (∃ A B : Finset E, IsEven ends A ∧ IsEven ends B ∧ ∀ e, e ∈ A ∨ e ∈ B) →
      (∀ v : V, (Finset.univ.filter fun e => v ∈ ends e).card = 3) →
      (∀ X : Set V, cut ends X = ∅ → X = ∅ ∨ X = Set.univ) →
      ∃ L : Multiset (Finset E), (∀ C ∈ L, IsCycle ends C) ∧
        ∀ e, ((L.filter fun C => e ∈ C).card : ℤ) = 2) : ∀ n : ℕ,
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (ends : E → Sym2 V),
      Fintype.card V = n → (∀ e, ¬ (ends e).IsDiag) → Admissible ends (fun _ => 2) →
      (∀ v : V, (Finset.univ.filter fun e => v ∈ ends e).card = 3) →
      ∃ L : Multiset (Finset E), (∀ C ∈ L, IsCycle ends C) ∧
        ∀ e, ((L.filter fun C => e ∈ C).card : ℤ) = 2 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V E _ _ _ _ ends hn hdiag ha hc
    by_cases hev : IsEven ends Finset.univ
    · apply zero_two_even_faithful_cover ends (fun _ => 2) Finset.univ hev
      simp
    have hnot : ¬ IsEven ends (Finset.univ.filter fun _ => (2 : ℤ) = 2) := by simpa using hev
    by_cases hv : Fintype.card V ≤ 2
    · exact card_le_two_cdc V E ends hdiag _ ha hnot (fun _ => rfl) hv
    by_cases hflow : ∃ A B : Finset E, IsEven ends A ∧ IsEven ends B ∧ ∀ e, e ∈ A ∨ e ∈ B
    · obtain ⟨A, B, hA, hB, hAB⟩ := hflow
      exact four_flow_cdc V E ends (fun _ => 2) (fun _ => rfl) A B hA hB hAB
    by_cases hconn : ∀ X : Set V, cut ends X = ∅ → X = ∅ ∨ X = Set.univ
    · exact hcase V E ends (by omega) hdiag ha hev hflow hc hconn
    push Not at hconn
    obtain ⟨X, hX, hnonempty, hproper⟩ := hconn
    have hside (Y : Set V) (hY : cut ends Y = ∅) (hp : Y ≠ Set.univ) :
        ∃ L : Multiset (Finset {e : E // ∀ v ∈ ends e, v ∈ Y}),
          (∀ C ∈ L, IsCycle (fun e => (ends e.val).attachWith e.property) C) ∧
          ∀ e, ((L.filter fun C => e ∈ C).card : ℤ) = 2 := by
      have hylt : Fintype.card Y < n := by
        obtain ⟨v, hv⟩ := (Set.ne_univ_iff_exists_notMem Y).mp hp
        rw [← hn]
        exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
          (b := v) (by rintro ⟨⟨w, hw⟩, rfl⟩; exact hv hw)
      apply ih _ hylt Y _ (fun e : {e : E // ∀ v ∈ ends e, v ∈ Y} =>
        (ends e.val).attachWith e.property) rfl
      · intro e he
        exact hdiag e.val (by rw [← sideEnds_map ends Y e]; exact he.map)
      · exact side_admissible ends Y hY ha
      · exact side_cubic ends Y hY hc
    obtain ⟨L, hL, hLc⟩ := hside X hX hproper
    obtain ⟨R, hR, hRc⟩ := hside Xᶜ (cut_compl_empty ends X hX)
      (by simpa using hnonempty.ne_empty)
    refine ⟨(L.map fun C => C.map (Function.Embedding.subtype _)) +
      (R.map fun C => C.map (Function.Embedding.subtype _)), ?_, ?_⟩
    · intro C hC
      rcases Multiset.mem_add.mp hC with hl | hr
      · obtain ⟨D, hD, rfl⟩ := Multiset.mem_map.mp hl
        exact cycle_side_map ends X (hL D hD)
      · obtain ⟨D, hD, rfl⟩ := Multiset.mem_map.mp hr
        exact cycle_side_map ends Xᶜ (hR D hD)
    · intro e
      rw [Multiset.filter_add, Multiset.card_add, Nat.cast_add]
      let v := (ends e).out.1
      have hv : v ∈ ends e := Sym2.out_fst_mem _
      by_cases hx : v ∈ X
      · have hl := side_of_incident ends X hX hx hv
        have hr : ¬ ∀ w ∈ ends e, w ∈ Xᶜ := fun h => h v hv hx
        rw [side_cover_count ends X L e hl, side_cover_zero ends Xᶜ R e hr, hLc]
        simp
      · have hr := side_of_incident ends Xᶜ (cut_compl_empty ends X hX) hx hv
        have hl : ¬ ∀ w ∈ ends e, w ∈ X := fun h => hx (h v hv)
        rw [side_cover_zero ends X L e hl, side_cover_count ends Xᶜ R e hr, hRc]
        simp

/-- The cubic constant-two problem for connected graphs with no parallel edges. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (ends : E → Sym2 V),
    3 ≤ Fintype.card V → (∀ e, ¬ (ends e).IsDiag) →
    Admissible ends (fun _ => 2) → ¬ IsEven ends Finset.univ →
    ¬ (∃ C₁ C₂ : Finset E, IsEven ends C₁ ∧ IsEven ends C₂ ∧ ∀ e : E, e ∈ C₁ ∨ e ∈ C₂) →
    (∀ v : V, (Finset.univ.filter fun e => v ∈ ends e).card = 3) →
    (∀ X : Set V, cut ends X = ∅ → X = ∅ ∨ X = Set.univ) → Function.Injective ends →
    ∃ L : Multiset (Finset E), (∀ C ∈ L, IsCycle ends C) ∧
      ∀ e, ((L.filter fun C => e ∈ C).card : ℤ) = 2

/-- The cubic constant-two problem for connected graphs with parallel edges. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (ends : E → Sym2 V),
    3 ≤ Fintype.card V → (∀ e, ¬ (ends e).IsDiag) →
    Admissible ends (fun _ => 2) → ¬ IsEven ends Finset.univ →
    ¬ (∃ C₁ C₂ : Finset E, IsEven ends C₁ ∧ IsEven ends C₂ ∧ ∀ e : E, e ∈ C₁ ∨ e ∈ C₂) →
    (∀ v : V, (Finset.univ.filter fun e => v ∈ ends e).card = 3) →
    (∀ X : Set V, cut ends X = ∅ → X = ∅ ∨ X = Set.univ) → ¬ Function.Injective ends →
    ∃ L : Multiset (Finset E), (∀ C ∈ L, IsCycle ends C) ∧
      ∀ e, ((L.filter fun C => e ∈ C).card : ℤ) = 2

theorem main : H1 → H2 → OMA.R_opg_faithful_cycle_covers_R1_H1_R1.H1 := by
  intro h1 h2 V E _ _ _ _ ends _ hdiag p ha _ _ hp _ hc
  have hp' : p = fun _ => 2 := funext hp
  subst p
  refine connected_cases (fun W F _ _ _ _ f hn hnd hA hE hflow hC hconn => ?_)
    _ V E ends rfl hdiag ha hc
  by_cases hinj : Function.Injective f
  · exact h1 W F f hn hnd hA hE hflow hC hconn hinj
  · exact h2 W F f hn hnd hA hE hflow hC hconn hinj

end OMA.R_opg_faithful_cycle_covers_R1_H1_R1_H1_R1
