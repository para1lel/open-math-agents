import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
import Mathlib

/-!
## Absorbing weak vertices into four matchings

We use the pair graph degree identities and the match-absorb-Fournier theorem
of @parker-spec (PR #171763, the parent reduction). A point on just one triple or quadruple
can use any color except the color of that block. Thus a path alternating
between blocks admits a greedy edge coloring. Its two ends may remain of
maximum degree in the residual pair graph. When there is a point outside the
large blocks, take one weak vertex off the path and join that vertex and
the two path ends to the outside point.

The hypotheses used here are just the pairwise balanced design axioms,
at least 55 blocks, at most one point outside the large blocks, and a
proper four-coloring of the large blocks. The critical-core assumption,
the bound on the number and size of large blocks, and the failure of
three-colorability are unnecessary.
-/
namespace FourMatch

open Finset E19H4Analytic
open scoped Classical

abbrev X := Fin 13
abbrev C := Fin 4
abbrev Block := Finset X
abbrev Family := Finset Block
abbrev Edges := Finset (C × Block)

variable {L : Family} {f : Block → C} {E : Edges} {x y z : X} {i j : C} {A B : Block}

abbrev big (L : Family) := L.filter fun b => 3 ≤ b.card
abbrev inc (L : Family) (x : X) := L.filter fun e => e.card = 2 ∧ x ∈ e
abbrev deg (L : Family) (x : X) := (inc L x).card
abbrev weak (L : Family) := univ.filter fun x => 9 ≤ deg L x ∧ deg L x ≤ 10
abbrev home (L : Family) (x : X) := (big L).filter fun b => x ∈ b
abbrev house (L : Family) (x : X) := (home L x).biUnion id
abbrev freeAt (L : Family) (f : Block → C) (x : X) (i : C) :=
  ∀ B ∈ big L, x ∈ B → f B ≠ i
abbrev hits (E : Edges) (x : X) := (E.image Prod.snd).filter fun e => x ∈ e
abbrev available (E : Edges) (x : X) (i : C) := ∀ p ∈ E, x ∈ p.2 → p.1 ≠ i
abbrev ready (L : Family) (f : Block → C) (E : Edges) (x : X) (i : C) :=
  freeAt L f x i ∧ available E x i
abbrev gap (L : Family) (E : Edges) (x : X) := (inc L x \ E.image Prod.snd).card
abbrev goal (L : Family) := ∃ c : L → Fin 13,
  ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

structure Data (L : Family) : Prop where
  size : ∀ a ∈ L, 2 ≤ a.card
  lin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  cover : ∀ i j : X, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e
  count : 55 ≤ L.card
  span : 12 ≤ ((big L).biUnion id).card

abbrev Proper (L : Family) (f : Block → C) :=
  ∀ A ∈ big L, ∀ B ∈ big L, A ≠ B → (A ∩ B).Nonempty → f A ≠ f B

structure Good (L : Family) (f : Block → C) (E : Edges) : Prop where
  edge : ∀ p ∈ E, p.2 ∈ L ∧ p.2.card = 2
  allow : ∀ p ∈ E, ∀ x ∈ p.2, freeAt L f x p.1
  same : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → ∀ x ∈ p.2, x ∈ q.2 → p = q


lemma Good.empty : Good L f ∅ := by constructor <;> simp

lemma Good.add (g : Good L f E) (hne : x ≠ y) (he : ({x,y} : Block) ∈ L)
    (hx : ready L f E x i) (hy : ready L f E y i) :
    Good L f (insert (i,{x,y}) E) := by
  have sep (p : C × Block) (hp : p ∈ E) (a : X) (ha : a ∈ ({x,y} : Block))
      (hb : a ∈ p.2) : p.1 ≠ i := by
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hx.2 p hp hb
    · exact hy.2 p hp hb
  constructor
  · intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · exact ⟨he,card_pair hne⟩
    exact g.edge p hp
  · intro p hp a ha
    rcases mem_insert.mp hp with rfl|hp
    · change a ∈ ({x,y} : Block) at ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact hx.1
      · exact hy.1
    exact g.allow p hp _ ha
  · intro p hp q hq e a ha hb
    rcases mem_insert.mp hp with rfl|hp <;> rcases mem_insert.mp hq with rfl|hq
    · rfl
    · exact (sep q hq a ha hb e.symm).elim
    · exact (sep p hp a hb ha e).elim
    exact g.same p hp q hq e a ha hb

lemma hits_mem {e : Block} : e ∈ hits E x ↔ (∃ i, (i,e) ∈ E) ∧ x ∈ e := by
  simp [hits,mem_image]

lemma hit_mono {F : Edges} (h : E ⊆ F) (x : X) : (hits E x).card ≤ (hits F x).card :=
  card_le_card (filter_subset_filter _ (image_mono Prod.snd h))

lemma hit_one (h : (i,({x,y} : Block)) ∈ E) : 1 ≤ (hits E x).card :=
  card_pos.mpr ⟨_,hits_mem.mpr ⟨⟨i,h⟩,mem_insert_self ..⟩⟩

lemma Good.gap_eq (g : Good L f E) (v : X) : gap L E v + (hits E v).card = deg L v := by
  have hi : inc L v ∩ E.image Prod.snd = hits E v := by
    ext e
    simp only [mem_inter,inc,hits,mem_filter]
    constructor
    · exact fun ⟨⟨_,_,h⟩,he⟩ => ⟨he,h⟩
    · rintro ⟨he,h⟩
      obtain ⟨p,hp,rfl⟩ := mem_image.mp he
      exact ⟨⟨(g.edge p hp).1,(g.edge p hp).2,h⟩,he⟩
  change (inc L v \ _).card + _ = _
  rw [← hi,card_sdiff_add_card_inter]

lemma Good.finish (g : Good L f E) (D : Data L) (cf : Proper L f)
    (I : Block) (u : X) (hdeg : ∀ v, gap L E v ≤ 9)
    (high : ∀ v, gap L E v = 9 → v ∈ insert u I)
    (ind : ∀ e ∈ L, e.card = 2 → e ∉ E.image Prod.snd → ¬e ⊆ I) : goal L := by
  let N (i : C) := (E.filter fun a => a.1 = i).image Prod.snd
  have mem (i : C) (e : Block) : e ∈ N i ↔ (i,e) ∈ E := by simp [N,mem_image]
  have eq : univ.biUnion N = E.image Prod.snd := by ext; simp [mem,mem_image]
  refine E19H4Core.color_of_match_absorb_fournier L L (Subset.refl _) D.size 4
    (fun a => f a) N (fun a b h => cf _ a.2 _ b.2 (Subtype.val_injective.ne h)) ?_ ?_ ?_ ?_
  · intro i e he b hb hne
    apply disjoint_left.mpr
    intro x hx hy
    have h := g.same _ ((mem i e).mp he) _ ((mem i b).mp hb) rfl x hx hy
    exact hne (congrArg Prod.snd h)
  · intro A e he
    apply disjoint_left.mpr
    intro x hx hy
    exact g.allow _ ((mem (f A) e).mp he) x hy _ A.2 hx rfl
  · intro v
    rw [eq]
    exact Nat.add_le_add_left (hdeg v) 4
  · intro B hB hn
    rw [eq] at hB ⊢
    apply forest_of_indep_plus_center _ I _ u _ hn
    · intro e he
      exact (mem_filter.mp (mem_sdiff.mp he).1).2
    · intro e he
      obtain ⟨hL,he2⟩ := mem_filter.mp (mem_sdiff.mp he).1
      exact ind e hL he2 (mem_sdiff.mp he).2
    · intro v hv
      apply high
      have ht : 4 + gap L E v = 13 := (mem_filter.mp (hB hv)).2
      omega

lemma Data.winfo (D : Data L) (hx : x ∈ weak L) :
    house L x ∈ big L ∧ x ∈ house L x ∧ home L x = {house L x} ∧
      deg L x + (house L x).card = 13 := by
  have hs := deg_L2_add_sum_L3 L D.size D.lin D.cover x
  rw [← deg_L2_eq] at hs
  change deg L x + (∑ A ∈ home L x, (A.card-1)) = 12 at hs
  obtain ⟨h9,h10⟩ := (mem_filter.mp hx).2
  have hn : (home L x).Nonempty := by
    by_contra! h
    rw [h,sum_empty] at hs
    omega
  obtain ⟨A,ha⟩ := hn
  obtain ⟨hA,hxA⟩ := mem_filter.mp ha
  have he : home L x = {A} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨ha,?_⟩
    intro B hb
    obtain ⟨hB,hxB⟩ := mem_filter.mp hb
    by_contra h
    have := deg_L2_le_of_two_L3 L D.size D.lin D.cover hB hA h hxB hxA
    exact Nat.not_le_of_gt h9 this
  rw [he,sum_singleton] at hs
  have hcard := (mem_filter.mp hA).2
  have ht : house L x = A := by simp [house,he]
  rw [ht]
  exact ⟨hA,hxA,he,by omega⟩

lemma Data.same (D : Data L) (hx : x ∈ weak L) (hA : A ∈ big L) (hm : x ∈ A) :
    A = house L x := by
  have : A ∈ home L x := mem_filter.mpr ⟨hA,hm⟩
  rwa [(D.winfo hx).2.2.1,mem_singleton] at this

lemma Data.free (D : Data L) (hx : x ∈ weak L) (h : f (house L x) ≠ i) :
    freeAt L f x i := fun _ hb hm => by rwa [D.same hx hb hm]

lemma Data.pair (D : Data L) (hx : x ∈ weak L) (hy : y ∉ house L x) :
    x ≠ y ∧ ({x,y} : Block) ∈ L := by
  have hn : x ≠ y := by rintro rfl; exact hy (D.winfo hx).2.1
  refine ⟨hn,?_⟩
  obtain ⟨B,hb,hxB,hyB⟩ := D.cover _ _ hn
  have hs : ({x,y} : Block) ⊆ B :=
    insert_subset_iff.mpr ⟨hxB,singleton_subset_iff.mpr hyB⟩
  by_cases h : 3 ≤ B.card
  · rw [D.same hx (mem_filter.mpr ⟨hb,h⟩) hxB] at hyB
    contradiction
  rwa [eq_of_subset_of_card_le hs (by rw [card_pair hn];omega)]

lemma Data.blocked (D : Data L) (ha : A ∈ big L) : ∀ e ∈ L, e.card = 2 → ¬e ⊆ A := by
  intro e he h2 hs
  have h := D.lin e he A (mem_filter.mp ha).1 (by intro ee;subst A;have := (mem_filter.mp ha).2;omega)
  rw [inter_eq_left.mpr hs,h2] at h
  omega

lemma spare (i j k : C) : ∃ a : C, i ≠ a ∧ j ≠ a ∧ k ≠ a := by
  revert i j k
  decide

lemma Data.diff (D : Data L) (hx : x ∈ weak L) (hy : y ∈ weak L)
    (h : house L y ≠ house L x) : x ≠ y ∧ ({x,y} : Block) ∈ L :=
  D.pair hx fun h' => h (D.same hy (D.winfo hx).1 h').symm

abbrev group (L : Family) (V A : Block) := V.filter fun x => house L x = A
abbrev bal (L : Family) (V : Block) := ∀ A, 2 * (group L V A).card ≤ V.card + 1

variable {V : Block}

lemma disj_groups (h : A ≠ B) : Disjoint (group L V A) (group L V B) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  exact h (((mem_filter.mp hx).2).symm.trans (mem_filter.mp hy).2)

lemma group_size (D : Data L) (h : V ⊆ weak L) (A : Block) : (group L V A).card ≤ 4 := by
  by_cases he : (group L V A).Nonempty
  · obtain ⟨x,hx⟩ := he
    obtain ⟨hxV,rfl⟩ := mem_filter.mp hx
    have hs : group L V (house L x) ⊆ house L x := by
      intro y hy
      obtain ⟨hy,e⟩ := mem_filter.mp hy
      rw [← e]
      exact (D.winfo (h hy)).2.1
    have := (D.winfo (h hxV)).2.2.2
    have := (mem_filter.mp (h hxV)).2
    exact (card_le_card hs).trans (by omega)
  rw [not_nonempty_iff_eq_empty.mp he,card_empty];omega

lemma first_point (hn : V.Nonempty) (hb : bal L V)
    (hA : 2 * (group L V A).card ≤ V.card) :
    ∃ x ∈ V, house L x ≠ A ∧ bal L (V.erase x) ∧
      2 * (group L (V.erase x) (house L x)).card ≤ (V.erase x).card := by
  have hpos := card_pos.mpr hn
  have sel : ∃ x ∈ V, house L x ≠ A ∧
      ∀ B, B ≠ house L x → 2 * (group L V B).card ≤ V.card := by
    by_cases high : ∃ B, V.card < 2 * (group L V B).card
    · obtain ⟨B,hB⟩ := high
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (group L V B).card by omega)
      obtain ⟨hx,hxB⟩ := mem_filter.mp hx
      refine ⟨x,hx,by rw [hxB];intro h;subst A;omega,?_⟩
      intro F h
      rw [hxB] at h
      have hu : group L V F ∪ group L V B ⊆ V := union_subset (filter_subset ..) (filter_subset ..)
      have := card_le_card hu
      rw [card_union_of_disjoint (disj_groups h)] at this
      omega
    · have hne : ¬V ⊆ group L V A := by intro h;have := card_le_card h;omega
      obtain ⟨x,hx,h⟩ := not_subset.mp hne
      push Not at high
      exact ⟨x,hx,fun he => h (mem_filter.mpr ⟨hx,he⟩),fun B _ => high B⟩
  obtain ⟨x,hx,ha,hf⟩ := sel
  have he := card_erase_of_mem hx
  have h0 : 2 * (group L (V.erase x) (house L x)).card ≤ (V.erase x).card := by
    have hx' : x ∈ group L V (house L x) := mem_filter.mpr ⟨hx,rfl⟩
    unfold group
    rw [filter_erase,card_erase_of_mem hx']
    have := hb (house L x)
    omega
  refine ⟨x,hx,ha,?_,h0⟩
  intro B
  by_cases e : B = house L x
  · subst B;omega
  have ht : group L (V.erase x) B ⊆ group L V B := filter_subset_filter _ (erase_subset ..)
  have := card_le_card ht
  have := hf B e
  omega

lemma no_empty_group (D : Data L) (h : V ⊆ weak L) :
    2 * (group L V ∅).card ≤ V.card := by
  have e : group L V ∅ = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    have := (D.winfo (h hx)).2.1
    rw [he] at this
    contradiction
  simp [e]

structure Chain (L : Family) (f : Block → C) (V : Block) (E : Edges) (x y : X) : Prop where
  good : Good L f E
  hx : x ∈ V
  hy : y ∈ V
  sep : x ≠ y
  sub : ∀ p ∈ E, p.2 ⊆ V
  front : ∀ B, V.card < 2 * (group L V B).card → house L x = B
  start : ∃ a, ∀ i, a ≠ i → available E x i
  stop : ∃ a, ∀ i, a ≠ i → available E y i
  one : ∀ v ∈ V, 1 ≤ (hits E v).card
  two : ∀ v ∈ V, v ≠ x → v ≠ y → 2 ≤ (hits E v).card

/-- Every point has three permissible colors. Prepending a point from a different
block therefore leaves a color for the new edge even after avoiding the old
initial edge color. A group in strict majority supplies the first vertex. -/
lemma chain (D : Data L) (f : Block → C) (h : V ⊆ weak L) (hn : 2 ≤ V.card)
    (hb : bal L V) (A : Block) (hA : 2 * (group L V A).card ≤ V.card) :
    ∃ E x y, Chain L f V E x y ∧ house L x ≠ A := by
  induction V using Finset.strongInductionOn generalizing A
  rename_i V ih
  obtain ⟨x,hx,ha,hr,hl⟩ := first_point (card_pos.mp (by omega)) hb hA
  have he := card_erase_of_mem hx
  have front (B) (hB : V.card < 2 * (group L V B).card) : house L x = B := by
    by_contra ne
    have eq : group L (V.erase x) B = group L V B := by
      unfold group
      rw [filter_erase,erase_eq_of_notMem (by simp [ne])]
    have := hr B
    rw [eq] at this
    omega
  by_cases h2 : 2 ≤ (V.erase x).card
  · obtain ⟨E,y,z,p,hd⟩ := ih _ (erase_ssubset hx) ((erase_subset ..).trans h) h2 hr _ hl
    obtain ⟨hyx,hy⟩ := mem_erase.mp p.hx
    obtain ⟨hzx,hz⟩ := mem_erase.mp p.hy
    obtain ⟨hne,hm⟩ := D.diff (h hx) (h hy) hd
    obtain ⟨a,ha'⟩ := p.start
    obtain ⟨i,hxi,hyi,hai⟩ := spare (f (house L x)) (f (house L y)) a
    have nox (b) (hb : b ∈ E) : x ∉ b.2 := fun hx' => notMem_erase _ _ (p.sub b hb hx')
    have g := p.good.add hne hm (i := i) ⟨D.free (h hx) hxi,
      fun b hb hx' => (nox b hb hx').elim⟩ ⟨D.free (h hy) hyi,ha' _ hai⟩
    refine ⟨_,x,z,⟨g,hx,hz,hzx.symm,?_,front,?_,?_,?_,?_⟩,ha⟩
    · intro b hb
      rcases mem_insert.mp hb with rfl|hb
      · exact insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩
      exact (p.sub b hb).trans (erase_subset ..)
    · refine ⟨i,fun j hij b hb hx' => ?_⟩
      rcases mem_insert.mp hb with rfl|hb
      · exact hij
      exact (nox b hb hx').elim
    · obtain ⟨k,hk⟩ := p.stop
      refine ⟨k,fun j hkj b hb hz' => ?_⟩
      rcases mem_insert.mp hb with rfl|hb
      · simp [hzx,p.sep.symm] at hz'
      exact hk _ hkj b hb hz'
    · intro v hv
      by_cases e : v = x
      · subst v; exact hit_one (mem_insert_self ..)
      exact (p.one v (mem_erase.mpr ⟨e,hv⟩)).trans (hit_mono (subset_insert ..) _)
    · intro v hv hvx hvz
      by_cases e : v = y
      · subst v
        have heq : hits (insert (i,({x,y} : Block)) E) y = insert {x,y} (hits E y) := by
          simp [hits,filter_insert]
        have nh : ({x,y} : Block) ∉ hits E y := by
          intro hb
          obtain ⟨j,hj⟩ := (hits_mem.mp hb).1
          exact nox _ hj (mem_insert_self ..)
        rw [heq,card_insert_of_notMem nh]
        exact Nat.succ_le_succ (p.one y p.hx)
      exact (p.two v (mem_erase.mpr ⟨hvx,hv⟩) e hvz).trans (hit_mono (subset_insert ..) _)
  obtain ⟨y,hy,hneq,_⟩ := first_point (card_pos.mp (by omega)) hr hl
  obtain ⟨hyx,hy'⟩ := mem_erase.mp hy
  obtain ⟨hne,hm⟩ := D.diff (h hx) (h hy') hneq
  obtain ⟨i,hxi,hyi,_⟩ := spare (f (house L x)) (f (house L y)) 0
  have hi : ready L f ∅ x i := ⟨D.free (h hx) hxi,by simp [available]⟩
  have hj : ready L f ∅ y i := ⟨D.free (h hy') hyi,by simp [available]⟩
  have veq : V = {x,y} := (eq_of_subset_of_card_le (show ({x,y} : Block) ⊆ V from
    insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy'⟩) (by rw [card_pair hne];omega)).symm
  refine ⟨_,x,y,⟨Good.empty.add hne hm hi hj,hx,hy',hne,?_,front,?_,?_,?_,?_⟩,ha⟩
  · simp [veq]
  · exact ⟨i,by simp [available]⟩
  · exact ⟨i,by simp [available]⟩
  · simp [veq,hits,filter_singleton]
  · simp [veq]

abbrev covered (L : Family) := (big L).biUnion id

lemma Data.wcovered (D : Data L) (hx : x ∈ weak L) : x ∈ covered L :=
  mem_biUnion.mpr ⟨_,(D.winfo hx).1,(D.winfo hx).2.1⟩

lemma Data.unique (D : Data L) (hx : x ∉ covered L) (hy : y ∉ covered L) : x = y := by
  by_contra h
  have he : Disjoint (covered L) ({x,y} : Block) := by simp [disjoint_insert_right,hx,hy]
  have := card_le_univ (covered L ∪ {x,y})
  rw [card_union_of_disjoint he,card_pair h,Fintype.card_fin] at this
  have : 12 ≤ (covered L).card := D.span
  omega

lemma Good.done (g : Good L f E) (D : Data L) (cf : Proper L f) (A : Block)
    (ha : A ∈ big L) (t : X)
    (outside : ∀ u, u ∉ covered L → u = t ∧ 3 ≤ (hits E u).card)
    (inside : ∀ v ∈ weak L, (deg L v ≤ (hits E v).card + 9) ∧
      (v ≠ t → v ∉ A → deg L v ≤ (hits E v).card + 8)) : goal L := by
  have hb (v : X) : gap L E v ≤ 9 ∧ (v ≠ t → v ∉ A → gap L E v ≤ 8) := by
    have he := g.gap_eq v
    by_cases hc : v ∈ covered L
    · have h10 : deg L v ≤ 10 := deg_L2_le_of_mem_L3 L D.size D.lin D.cover hc
      by_cases h9 : 9 ≤ deg L v
      · obtain ⟨h9,h8⟩ := inside v (mem_filter.mpr ⟨mem_univ _,h9,h10⟩)
        exact ⟨by omega,fun h h' => by have := h8 h h';omega⟩
      exact ⟨by omega,by intros;omega⟩
    obtain ⟨ht,h3⟩ := outside v hc
    have h12 : deg L v ≤ 12 := deg_L2_le_twelve L D.size D.lin D.cover v
    exact ⟨by omega,fun hn => (hn ht).elim⟩
  apply g.finish D cf A t (fun v => (hb v).1) _ (fun e he he2 _ => D.blocked ha e he he2)
  intro v hv
  by_contra h
  simp only [mem_insert,not_or] at h
  have := (hb v).2 h.1 h.2
  omega

lemma covered_bal (D : Data L) (cf : Proper L f) (hall : ∀ v, v ∈ covered L)
    (hn : 2 ≤ (weak L).card) (hb : bal L (weak L)) : goal L := by
  obtain ⟨E,x,y,p,_⟩ := chain D f (Subset.refl _) hn hb _ (no_empty_group D (Subset.refl _))
  refine p.good.done D cf _ (D.winfo p.hy).1 x (fun v h => (h (hall v)).elim) ?_
  intro v hv
  have hh := p.one v hv
  have ht := (mem_filter.mp hv).2
  refine ⟨by omega,fun hx hy => ?_⟩
  have hvy : v ≠ y := by rintro rfl; exact hy (D.winfo p.hy).2.1
  have := p.two v hv hx hvy
  omega

lemma avail_extra {a b : X} (h : available E x i) (hj : j ≠ i ∨ x ∉ ({a,b} : Block)) :
    available (insert (j,{a,b}) E) x i := by
  intro p hp hx
  rcases mem_insert.mp hp with rfl|hp
  · exact hj.resolve_right (fun hn => hn hx)
  exact h _ hp hx

lemma new_hit {F : Edges} (sub : E ⊆ F) (h : (i,({x,y} : Block)) ∈ F)
    (hn : ∀ p ∈ E, x ∉ p.2) : (hits E y).card + 1 ≤ (hits F y).card := by
  have hh : ({x,y} : Block) ∉ hits E y := by
    intro he
    obtain ⟨j,hj⟩ := (hits_mem.mp he).1
    exact hn _ hj (mem_insert_self ..)
  rw [← card_insert_of_notMem hh]
  apply card_le_card
  exact insert_subset_iff.mpr ⟨hits_mem.mpr ⟨⟨i,h⟩,by simp⟩,
    filter_subset_filter _ (image_mono Prod.snd sub)⟩

lemma new_star {u : X} (D : Data L) (hu : u ∉ covered L) (g : Good L f E)
    (hn : ∀ p ∈ E, u ∉ p.2)
    (hx : x ∈ covered L) (hy : y ∈ covered L) (hz : z ∈ covered L)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    {k : C} (hi : ready L f E x i) (hj : ready L f E y j) (hk : ready L f E z k)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∃ F, Good L f F ∧ E ⊆ F ∧ 3 ≤ (hits F u).card ∧
      (∀ v ∈ ({x,y,z} : Block), ({u,v} : Block) ∈ F.image Prod.snd) ∧
      ∀ v ∈ ({x,y,z} : Block), (hits E v).card + 1 ≤ (hits F v).card := by
  have hu' (c : C) : ready L f E u c :=
    ⟨fun B h h' => (hu (mem_biUnion.mpr ⟨B,h,h'⟩)).elim,fun p hp h => (hn _ hp h).elim⟩
  have spoke {v : X} (hv : v ∈ covered L) : u ≠ v ∧ ({u,v} : Block) ∈ L := by
    have he : u ≠ v := fun h => hu (h.symm ▸ hv)
    exact ⟨he,(mem_filter.mp (pair_mem_L2_of_cone L D.size D.cover he hu)).1⟩
  obtain ⟨ux,ex⟩ := spoke hx
  obtain ⟨uy,ey⟩ := spoke hy
  obtain ⟨uz,ez⟩ := spoke hz
  have g1 := g.add ux ex (hu' i) hi
  have g2 := g1.add uy ey (i := j) ⟨(hu' j).1,avail_extra (hu' j).2 (.inl ij)⟩
    ⟨hj.1,avail_extra hj.2 (.inl ij)⟩
  have g3 := g2.add uz ez (i := k)
    ⟨(hu' k).1,avail_extra (avail_extra (hu' k).2 (.inl ik)) (.inl jk)⟩
    ⟨hk.1,avail_extra (avail_extra hk.2 (.inl ik)) (.inl jk)⟩
  let F : Edges := insert (k,{u,z}) (insert (j,{u,y}) (insert (i,{u,x}) E))
  have sub : E ⊆ F :=
    ((subset_insert ..).trans (subset_insert ..)).trans (subset_insert ..)
  have hx' : (i,({u,x} : Block)) ∈ F := by simp [F]
  have hy' : (j,({u,y} : Block)) ∈ F := by simp [F]
  have hz' : (k,({u,z} : Block)) ∈ F := by simp [F]
  refine ⟨F,g3,sub,?_,?_,?_⟩
  · have ht : ({({u,x} : Block),{u,y},{u,z}} : Family) ⊆ hits F u := by
      simp only [insert_subset_iff,singleton_subset_iff,hits_mem]
      exact ⟨⟨⟨i,hx'⟩,by simp⟩,⟨⟨j,hy'⟩,by simp⟩,⟨⟨k,hz'⟩,by simp⟩⟩
    have := card_le_card ht
    simpa [card_insert_of_notMem,pair_ne_of_ne_right ux xy,pair_ne_of_ne_right ux xz,
      pair_ne_of_ne_right uy yz] using this
  · intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> simp [F]
  · intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact new_hit sub hx' hn
    · exact new_hit sub hy' hn
    · exact new_hit sub hz' hn

lemma outside_chain (D : Data L) (cf : Proper L f) {u : X} (hu : u ∉ covered L)
    (hz : z ∈ weak L) (hn : 3 ≤ (weak L).card) (hb : bal L ((weak L).erase z)) :
    goal L := by
  have sub := erase_subset z (weak L)
  obtain ⟨E,x,y,p,_⟩ := chain D f sub (by rw [card_erase_of_mem hz];omega) hb _ (no_empty_group D sub)
  obtain ⟨hxz,hx⟩ := mem_erase.mp p.hx
  obtain ⟨hyz,hy⟩ := mem_erase.mp p.hy
  obtain ⟨a,ha⟩ := p.start
  obtain ⟨b,hb⟩ := p.stop
  obtain ⟨i,hi,hai,_⟩ := spare (f (house L x)) a 0
  obtain ⟨j,hj,hbj,hij⟩ := spare (f (house L y)) b i
  obtain ⟨k,hk,hik,hjk⟩ := spare (f (house L z)) i j
  have hz' : available E z k := fun q hq h => (notMem_erase _ _ (p.sub q hq h)).elim
  have hu' : ∀ q ∈ E, u ∉ q.2 := fun q hq h => hu (D.wcovered (sub (p.sub q hq h)))
  obtain ⟨F,g,s,h3,_,hv⟩ := new_star D hu p.good hu' (D.wcovered hx) (D.wcovered hy)
    (D.wcovered hz) p.sep hxz hyz (i := i) (j := j) (k := k)
    ⟨D.free hx hi,ha _ hai⟩ ⟨D.free hy hj,hb _ hbj⟩ ⟨D.free hz hk,hz'⟩ hij hik hjk
  refine g.done D cf _ (D.winfo hz).1 u ?_ ?_
  · intro v h
    have e := D.unique h hu
    exact ⟨e,e.symm ▸ h3⟩
  intro v h
  have ht := (mem_filter.mp h).2
  by_cases he : v = z
  · subst v
    have := hv z (by simp)
    exact ⟨by omega,fun _ hh => (hh (D.winfo hz).2.1).elim⟩
  have hw : v ∈ (weak L).erase z := mem_erase.mpr ⟨he,h⟩
  have ht' : 2 ≤ (hits F v).card := by
    by_cases hm : v ∈ ({x,y,z} : Block)
    · exact (Nat.succ_le_succ (p.one _ hw)).trans (hv v hm)
    simp only [mem_insert,mem_singleton,not_or] at hm
    exact (p.two v hw hm.1 hm.2.1).trans (hit_mono s v)
  exact ⟨by omega,by intros;omega⟩

lemma first_three (T : Block) (h : 3 ≤ T.card) : ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T,
    x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
  have he := card_erase_of_mem hx
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (T.erase x).card by omega)
  have he' := card_erase_of_mem hy
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((T.erase x).erase y).card by omega)
  obtain ⟨hyx,hy⟩ := mem_erase.mp hy
  obtain ⟨hzy,hz⟩ := mem_erase.mp hz
  obtain ⟨hzx,hz⟩ := mem_erase.mp hz
  exact ⟨x,hx,y,hy,z,hz,hyx.symm,hzx.symm,hzy.symm⟩

lemma worst_group (D : Data L) (hn : 3 ≤ (weak L).card)
    (hb : ¬ ∃ z ∈ weak L, bal L ((weak L).erase z)) :
    ∃ A, 3 ≤ (group L (weak L) A).card ∧
      (weak L).card + 3 ≤ 2 * (group L (weak L) A).card := by
  by_cases h : bal L (weak L)
  · obtain ⟨x,hx,_,hr,_⟩ := first_point (card_pos.mp (by omega)) h (no_empty_group D (Subset.refl _))
    exact (hb ⟨x,hx,hr⟩).elim
  unfold bal at h
  push Not at h
  obtain ⟨A,hA⟩ := h
  have hh : 3 ≤ (group L (weak L) A).card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (group L (weak L) A).card by omega)
  have hw := (mem_filter.mp hx).1
  refine ⟨A,hh,?_⟩
  by_contra! hlt
  apply hb
  refine ⟨x,hw,?_⟩
  intro B
  rw [card_erase_of_mem hw]
  by_cases e : B = A
  · subst B
    unfold group
    rw [filter_erase,card_erase_of_mem hx]
    omega
  have hs : group L ((weak L).erase x) B ⊆ group L (weak L) B :=
    filter_subset_filter _ (erase_subset ..)
  have ht := card_le_card hs
  have hu : group L (weak L) B ∪ group L (weak L) A ⊆ weak L := union_subset (filter_subset ..) (filter_subset ..)
  have := card_le_card hu
  rw [card_union_of_disjoint (disj_groups e)] at this
  omega

lemma singleton_from {S : Block} (h : x ∈ S) (he : S.card = 1) : S = {x} :=
  (eq_of_subset_of_card_le (singleton_subset_iff.mpr h) (by rw [he,card_singleton])).symm

/-- If removing one point gives balanced multiplicities, the alternating path
construction applies. Otherwise a single block contains at least three weak
points and there is at most one other weak point. -/
lemma outside_large (D : Data L) (cf : Proper L f) {u : X} (hu : u ∉ covered L)
    (hn : 3 ≤ (weak L).card) : goal L := by
  by_cases b : ∃ z ∈ weak L, bal L ((weak L).erase z)
  · obtain ⟨z,hz,hb⟩ := b
    exact outside_chain D cf hu hz hn hb
  obtain ⟨A,hA,hdom⟩ := worst_group D hn b
  let T := group L (weak L) A
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := first_three T hA
  obtain ⟨hxw,hxe⟩ := mem_filter.mp hx
  obtain ⟨hyw,hye⟩ := mem_filter.mp hy
  obtain ⟨hzw,hze⟩ := mem_filter.mp hz
  have ha : A ∈ big L := hxe ▸ (D.winfo hxw).1
  have ht : T ⊆ A := by
    intro v hv
    obtain ⟨hw,hv⟩ := mem_filter.mp hv
    rw [← hv]
    exact (D.winfo hw).2.1
  have h4 : T.card ≤ 4 := group_size D (Subset.refl _) A
  change (weak L).card + 3 ≤ 2 * T.card at hdom
  have ht' : T ⊆ weak L := filter_subset ..
  have hex : ∃ E B, Good L f E ∧ B ∈ big L ∧ (∀ q ∈ E, u ∉ q.2) ∧
      (∀ q ∈ E, ∀ v ∈ ({x,y,z} : Block), v ∉ q.2) ∧
      (∀ v ∈ weak L, v ∉ A → 1 ≤ (hits E v).card ∧ v ∈ B) ∧
      (∀ v ∈ T, v ∉ B → deg L v ≤ 9 ∧ (v ∈ ({x,y,z} : Block) ∨ 1 ≤ (hits E v).card)) := by
    by_cases sub : weak L ⊆ T
    · exact ⟨∅,A,Good.empty,ha,by simp,by simp,fun v hv h => (h (ht (sub hv))).elim,
        fun v hv h => (h (ht hv)).elim⟩
    obtain ⟨v,hv,hvT⟩ := not_subset.mp sub
    have hvt := card_sdiff_of_subset ht'
    have ne : v ∈ weak L \ T := mem_sdiff.mpr ⟨hv,hvT⟩
    have := card_pos.mpr (show (weak L \ T).Nonempty from ⟨v,ne⟩)
    have h4' : T.card = 4 := by omega
    have hes : weak L \ T = {v} := singleton_from ne (by omega)
    have hz3 : ({x,y,z} : Block).card = 3 := by simp [xy,xz,yz]
    obtain ⟨w,hw,hne⟩ := not_subset.mp (show ¬ T ⊆ ({x,y,z} : Block) by
      intro h;have := card_le_card h;omega)
    obtain ⟨hw',e⟩ := mem_filter.mp hw
    have va : v ∉ A := by
      intro h;exact hvT (mem_filter.mpr ⟨hv,(D.same hv ha h).symm⟩)
    obtain ⟨wv,he⟩ := D.pair hw' (by rwa [e] : v ∉ house L w)
    obtain ⟨i,hi,hj,_⟩ := spare (f (house L w)) (f (house L v)) 0
    have g := Good.empty.add wv he (i := i) ⟨D.free hw' hi,by simp [available]⟩
      ⟨D.free hv hj,by simp [available]⟩
    refine ⟨_,house L v,g,(D.winfo hv).1,?_,?_,?_,?_⟩
    · have huw : u ≠ w := fun h => hu (h.symm ▸ D.wcovered hw')
      have huv : u ≠ v := fun h => hu (h.symm ▸ D.wcovered hv)
      simp [huw,huv]
    · have vn : v ∉ ({x,y,z} : Block) := fun h => hvT
        ((show ({x,y,z} : Block) ⊆ T from by simp [insert_subset_iff,hx,hy,hz]) h)
      intro p hp a ha
      simp only [mem_insert,notMem_empty,or_false] at hp
      subst p
      change a ∉ ({w,v} : Block)
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨fun eq => hne (eq ▸ ha),fun eq => vn (eq ▸ ha)⟩
    · intro a ha' han
      have hv' : a ∈ weak L \ T := mem_sdiff.mpr ⟨ha',fun h => han (ht h)⟩
      rw [hes,mem_singleton] at hv'
      subst a
      exact ⟨by simp [hits,filter_singleton],(D.winfo hv).2.1⟩
    · intro a ha' _
      have hd := (D.winfo (ht' ha')).2.2.2
      rw [(mem_filter.mp ha').2] at hd
      have := card_le_card ht
      refine ⟨by omega,?_⟩
      by_cases hm : a ∈ ({x,y,z} : Block)
      · exact .inl hm
      have hrest : T \ {x,y,z} = {w} := singleton_from (mem_sdiff.mpr ⟨hw,hne⟩) (by
        rw [card_sdiff_of_subset (by simp [insert_subset_iff,hx,hy,hz]),hz3,h4'])
      have haw : a ∈ T \ {x,y,z} := mem_sdiff.mpr ⟨ha',hm⟩
      rw [hrest,mem_singleton] at haw
      subst a
      exact .inr (by simp [hits,filter_singleton])
  obtain ⟨E,B,g,hB,he,hs,hv,hV⟩ := hex
  obtain ⟨i,hxi,_,_⟩ := spare (f (house L x)) 0 0
  obtain ⟨j,hyj,hij,_⟩ := spare (f (house L y)) i 0
  obtain ⟨k,hzk,hik,hjk⟩ := spare (f (house L z)) i j
  have hav (v) (hv : v ∈ ({x,y,z} : Block)) (c : C) : available E v c :=
    fun p hp h => (hs p hp _ hv h).elim
  obtain ⟨F,g',sub,h3,_,hf⟩ := new_star D hu g he (D.wcovered hxw) (D.wcovered hyw) (D.wcovered hzw)
    xy xz yz (i := i) (j := j) (k := k) ⟨D.free hxw hxi,hav _ (by simp) _⟩
    ⟨D.free hyw hyj,hav _ (by simp) _⟩ ⟨D.free hzw hzk,hav _ (by simp) _⟩ hij hik hjk
  have wall : ∀ v ∈ T, 9 < deg L v → v ∈ ({x,y,z} : Block) := by
    intro v h h10
    have hh := (D.winfo (ht' h)).2.2.2
    rw [(mem_filter.mp h).2] at hh
    have h' := card_le_card ht
    have hc : ({x,y,z} : Block).card = 3 := by simp [xy,xz,yz]
    have eq := eq_of_subset_of_card_le (show ({x,y,z} : Block) ⊆ T by simp [insert_subset_iff,hx,hy,hz])
      (by omega)
    rwa [eq]
  refine g'.done D cf _ hB u ?_ ?_
  · intro a h
    have ea := D.unique h hu
    exact ⟨ea,ea.symm ▸ h3⟩
  intro v h
  have ht10 := (mem_filter.mp h).2
  by_cases hIn : v ∈ A
  · have hT : v ∈ T := mem_filter.mpr ⟨h,(D.same h ha hIn).symm⟩
    constructor
    · by_cases hd : 9 < deg L v
      · have := hf v (wall v hT hd);omega
      omega
    · intro _ hn
      obtain ⟨hd,hs⟩ := hV v hT hn
      rcases hs with hs|hs
      · have := hf v hs;omega
      have := hit_mono sub v
      omega
  obtain ⟨hl,he⟩ := hv v h hIn
  have hmono := hit_mono sub v
  exact ⟨by omega,fun _ h => (h he).elim⟩

/- Each block of size b uses at least 3b-7 of the 23 available excess pairs.
For the four classes this yields a useful integer charge bound. -/

abbrev fiber (L : Family) (f : Block → C) (i : C) := (big L).filter fun B => f B = i
abbrev spanC (L : Family) (f : Block → C) (i : C) := (fiber L f i).biUnion id
abbrev cost (L : Family) (f : Block → C) (i : C) :=
  ∑ B ∈ fiber L f i, (3*B.card-7)

lemma Data.budget (D : Data L) (f : Block → C) : ∑ i, cost L f i ≤ 23 := by
  have degsum (v : X) : (∑ b ∈ L, if v ∈ b then b.card-1 else 0) = 12 := by
    let S := L.filter fun b => v ∈ b
    rw [← sum_filter, ← sum_filter_add_sum_filter_not S (fun b => b.card = 2)]
    have e : S.filter (fun b => ¬b.card = 2) = home L v := by
      ext b
      simp only [S,home,big,mem_filter]
      have := D.size b
      by_cases h : b ∈ L
      · specialize this h; grind
      simp [h]
    have q : ∑ b ∈ S.filter (fun b => b.card = 2), (b.card-1) = deg L v := by
      have eq : S.filter (fun b => b.card = 2) = inc L v := by
        ext; simp [S,inc,and_assoc,and_comm]
      rw [eq]
      calc
        _ = ∑ _ ∈ inc L v, 1 := sum_congr rfl fun b hb => by rw [(mem_filter.mp hb).2.1]
        _ = _ := by simp [deg]
    rw [e,q]
    have := deg_L2_add_sum_L3 L D.size D.lin D.cover v
    rw [← deg_L2_eq] at this
    exact this
  have sumL : ∑ b ∈ L, b.card * (b.card-1) = 156 := by
    calc
      _ = ∑ b ∈ L, ∑ v : X, if v ∈ b then b.card-1 else 0 := sum_congr rfl fun b _ => by
        rw [← sum_filter]
        have he : univ.filter (fun v => v ∈ b) = b := by ext;simp
        simp [he]
      _ = 156 := by rw [sum_comm];simp [degsum,X]
  have bound : (∑ b ∈ L, (3*b.card-7)) * 2 + L.card * 2 ≤ 156 := by
    have eq : L.card * 2 = ∑ _ ∈ L, 2 := by simp
    rw [← sumL,sum_mul,eq,← sum_add_distrib]
    apply sum_le_sum
    intro b hb
    have h := D.size b hb
    have hl := card_le_univ b
    change b.card ≤ Fintype.card (Fin 13) at hl
    rw [Fintype.card_fin] at hl
    interval_cases b.card <;> decide
  have e : (∑ i, cost L f i) = ∑ b ∈ big L, (3*b.card-7) := by
    unfold cost fiber
    exact sum_fiberwise _ f _
  rw [e]
  have h := sum_le_sum_of_subset (f := fun b : Block => 3*b.card-7)
    (show big L ⊆ L from filter_subset ..)
  have := D.count
  omega

lemma charge (L : Family) (f : Block → C) (i : C) :
    3 * (spanC L f i).card ≤ cost L f i + 7 * (fiber L f i).card ∧
    2 * (fiber L f i).card ≤ cost L f i := by
  constructor
  · have bound : (spanC L f i).card ≤ ∑ b ∈ fiber L f i, b.card := card_biUnion_le
    calc
      _ ≤ 3 * ∑ b ∈ fiber L f i, b.card := Nat.mul_le_mul_left _ bound
      _ = _ := by
        have eq : 7 * (fiber L f i).card = ∑ _ ∈ fiber L f i, 7 := by simp [Nat.mul_comm]
        rw [eq,mul_sum,cost,← sum_add_distrib]
        apply sum_congr rfl
        intro b hb
        have := (mem_filter.mp (mem_filter.mp hb).1).2
        omega
  · calc
      _ = ∑ _ ∈ fiber L f i, 2 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun b hb => by
        have := (mem_filter.mp (mem_filter.mp hb).1).2
        omega

lemma free_iff (L : Family) (f : Block → C) (v : X) (i : C) :
    freeAt L f v i ↔ v ∉ spanC L f i := by
  simp only [spanC,fiber,mem_biUnion,mem_filter,id,freeAt,not_exists]
  grind


def energy (L : Family) (f : Block → C) := ∑ i : C, (fiber L f i).card ^ 2
abbrev Best (L : Family) (f : Block → C) :=
  Proper L f ∧ ∀ g, Proper L g → energy L f ≤ energy L g

lemma best_exists (cf : Proper L f) : ∃ g, Best L g := by
  classical
  have h : ∃ n, ∃ a, Proper L a ∧ energy L a = n := ⟨_,f,cf,rfl⟩
  obtain ⟨g,hg,e⟩ := Nat.find_spec h
  exact ⟨g,hg,fun a ha => e.le.trans (Nat.find_min' h ⟨a,ha,rfl⟩)⟩

lemma Best.move (b : Best L f) (ha : A ∈ fiber L f i) (hj : i ≠ j)
    (hd : Disjoint A (spanC L f j)) :
    (fiber L f i).card ≤ (fiber L f j).card + 1 := by
  obtain ⟨hA,hi⟩ := mem_filter.mp ha
  let g (B : Block) := if B = A then j else f B
  have cg : Proper L g := by
    intro B hB F hF ne h
    obtain ⟨x,hxy⟩ := h
    obtain ⟨hx,hy⟩ := mem_inter.mp hxy
    by_cases e : B = A
    · subst B
      simp only [g,if_pos,if_neg ne.symm]
      exact fun e => disjoint_left.mp hd hx (mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hF,e.symm⟩,hy⟩)
    by_cases e' : F = A
    · subst F
      simp only [g,if_neg ne,if_pos]
      exact fun e => disjoint_left.mp hd hy (mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hB,e⟩,hx⟩)
    simpa [g,e,e'] using b.1 _ hB _ hF ne ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩
  have he : fiber L g i = (fiber L f i).erase A := by
    ext B
    by_cases e : B = A
    · subst B; simp [fiber,g,hj.symm]
    simp [fiber,g,e]
  have hj' : fiber L g j = insert A (fiber L f j) := by
    ext B
    by_cases e : B = A
    · subst B; simp [fiber,g,hA]
    simp [fiber,g,e]
  have oth : ∑ k ∈ (univ.erase i).erase j, (fiber L f k).card ^ 2 =
      ∑ k ∈ (univ.erase i).erase j, (fiber L g k).card ^ 2 := by
    apply sum_congr rfl
    intro k hk
    obtain ⟨kj,hk⟩ := mem_erase.mp hk
    have ki := (mem_erase.mp hk).1
    have e : fiber L f k = fiber L g k := by
      ext B
      by_cases e : B = A
      · subst B;simp [fiber,g,hi,ki.symm,kj.symm]
      simp [fiber,g,e]
    rw [e]
  have cert (a : Block → C) : energy L a = (fiber L a i).card ^ 2 +
      ((fiber L a j).card ^ 2 + ∑ k ∈ (univ.erase i).erase j, (fiber L a k).card ^ 2) := by
    rw [energy,← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _ (mem_erase.mpr ⟨hj.symm,mem_univ _⟩)]
  have hnj : A ∉ fiber L f j := by simp [fiber,hi,hj]
  have h := b.2 g cg
  rw [cert f,cert g,oth,he,hj',card_insert_of_notMem hnj,card_erase_of_mem ha] at h
  have hpos := card_pos.mpr (show (fiber L f i).Nonempty from ⟨_,ha⟩)
  have heq : (fiber L f i).card = ((fiber L f i).card - 1) + 1 := by omega
  nlinarith only [h,congrArg (fun n : ℕ => n^2) heq,heq]

/-- A class of charge at most three covers at most three points. In an energy
minimizer it prevents every other class from containing four blocks. -/
lemma Best.light (b : Best L f) (lo : cost L f j ≤ 3) (i : C) :
    (fiber L f i).card ≤ 3 := by
  obtain ⟨hj,hj'⟩ := charge L f j
  by_contra! hi
  have ne : i ≠ j := by rintro rfl; omega
  have all : ∀ A : fiber L f i, ∃ x : spanC L f j, x.1 ∈ A.1 := by
    intro A
    by_contra! h
    have hd : Disjoint A.1 (spanC L f j) := disjoint_left.mpr fun x hx hy => h ⟨x,hy⟩ hx
    have := b.move A.2 ne hd
    omega
  choose t ht using all
  have inj : Function.Injective t := by
    intro a d h
    obtain ⟨ha,hca⟩ := mem_filter.mp a.2
    obtain ⟨hd,hcd⟩ := mem_filter.mp d.2
    by_contra e
    have ht' := ht a
    rw [h] at ht'
    exact b.1 _ ha _ hd (Subtype.val_injective.ne e)
      ⟨_,mem_inter.mpr ⟨ht',ht d⟩⟩ (hca.trans hcd.symm)
  have := Fintype.card_le_of_injective t inj
  rw [Fintype.card_coe,Fintype.card_coe] at this
  omega

lemma four (i j : C) (h : i ≠ j) : ∃ k l : C,
    i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by revert i j;decide

lemma charge4 (D : Data L) (f : Block → C) {k l : C}
    (a : i ≠ j) (b : i ≠ k) (c : i ≠ l) (d : j ≠ k) (e : j ≠ l) (g : k ≠ l) :
    cost L f i + cost L f j + cost L f k + cost L f l ≤ 23 := by
  have h : ({i,j,k,l} : Finset C) ⊆ univ := subset_univ _
  have := (sum_le_sum_of_subset (f := cost L f) h).trans (D.budget f)
  simpa [sum_insert,a,b,c,d,e,g,add_assoc] using this

lemma not_two (D : Data L) (b : Best L f) (h : i ≠ j)
    (hi : 12 ≤ (spanC L f i).card) (hj : 12 ≤ (spanC L f j).card) : False := by
  obtain ⟨k,l,a,c,d,e,g⟩ := four i j h
  have h4 := charge4 D f h a c d e g
  obtain ⟨hi₁,hi₂⟩ := charge L f i
  obtain ⟨hj₁,hj₂⟩ := charge L f j
  have low : ∃ t, cost L f t ≤ 3 := by
    by_cases low : cost L f k ≤ 3
    · exact ⟨_,low⟩
    exact ⟨l,by omega⟩
  obtain ⟨t,ht⟩ := low
  have := b.light ht i
  have := b.light ht j
  omega

lemma low_three (D : Data L) (b : Best L f) : ∃ i j k : C, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    (spanC L f i).card ≤ 11 ∧ (spanC L f j).card ≤ 10 ∧ (spanC L f k).card ≤ 9 := by
  let n (i : C) := (spanC L f i).card
  obtain ⟨l,_,hl⟩ := exists_max_image univ n univ_nonempty
  obtain ⟨i,hi,hi'⟩ := exists_max_image (univ.erase l) n
    (card_pos.mp (by simp [card_erase_of_mem,C]))
  obtain ⟨il,_⟩ := mem_erase.mp hi
  obtain ⟨j,hj,hj'⟩ := exists_max_image ((univ.erase l).erase i) n
    (card_pos.mp (by rw [card_erase_of_mem hi];simp [card_erase_of_mem,C]))
  obtain ⟨ji,jl'⟩ := mem_erase.mp hj
  obtain ⟨jl,_⟩ := mem_erase.mp jl'
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (((univ.erase l).erase i).erase j).card by
    rw [card_erase_of_mem hj,card_erase_of_mem hi];simp [card_erase_of_mem,C])
  obtain ⟨kj,hk⟩ := mem_erase.mp hk
  obtain ⟨ki,hk⟩ := mem_erase.mp hk
  obtain ⟨kl,_⟩ := mem_erase.mp hk
  have hli := hl i (mem_univ _)
  have hij := hi' j jl'
  have hjk := hj' k (mem_erase.mpr ⟨ki,mem_erase.mpr ⟨kl,mem_univ _⟩⟩)
  have q := charge4 D f ji.symm ki.symm il kj.symm jl kl
  obtain ⟨hi₁,hi₂⟩ := charge L f i
  obtain ⟨hj₁,hj₂⟩ := charge L f j
  obtain ⟨hk₁,hk₂⟩ := charge L f k
  obtain ⟨hl₁,hl₂⟩ := charge L f l
  unfold n at hli hij hjk
  refine ⟨i,j,k,ji.symm,ki.symm,kj.symm,?_,?_,?_⟩
  · by_contra! h
    exact not_two D b il h (by omega)
  · omega
  · omega

lemma choose_endpoint {T : Block} (D : Data L)
    (h : (spanC L f i).card + T.card ≤ 11) :
    ∃ x ∈ covered L, x ∉ T ∧ freeAt L f x i := by
  have hne : ¬ covered L ⊆ spanC L f i ∪ T := by
    intro he
    have ht := (card_le_card he).trans (card_union_le ..)
    have : 12 ≤ (covered L).card := D.span
    omega
  obtain ⟨x,hx,hn⟩ := not_subset.mp hne
  simp only [mem_union,not_or] at hn
  exact ⟨x,hx,hn.2,(free_iff ..).mpr hn.1⟩

lemma spokes (D : Data L) (b : Best L f)
    (hn : (weak L).card ≤ 2) : ∃ x ∈ covered L, ∃ y ∈ covered L, ∃ z ∈ covered L,
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ weak L ⊆ ({x,y,z} : Block) ∧
    ∃ i j k : C, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ freeAt L f x i ∧ freeAt L f y j ∧ freeAt L f z k := by
  obtain ⟨i,j,k,ij,ik,jk,hi,hj,hk⟩ := low_three D b
  by_cases hw : (weak L).Nonempty
  · obtain ⟨x,hx⟩ := hw
    have hxc := D.wcovered hx
    by_cases htwo : ((weak L).erase x).Nonempty
    · obtain ⟨y,hy⟩ := htwo
      obtain ⟨hyx,hy⟩ := mem_erase.mp hy
      obtain ⟨z,hz,he,hk'⟩ := choose_endpoint (f := f) (i := k) (T := {x,y}) D
        (by rw [card_pair (Ne.symm hyx)];omega)
      simp only [mem_insert,mem_singleton,not_or] at he
      obtain ⟨r,hr,hkr,_⟩ := spare (f (house L x)) k 0
      obtain ⟨s,hs,hks,hrs⟩ := spare (f (house L y)) k r
      refine ⟨x,hxc,y,D.wcovered hy,z,hz,(Ne.symm hyx),(Ne.symm he.1),(Ne.symm he.2),?_,r,s,k,hrs,hkr.symm,hks.symm,
        D.free hx hr,D.free hy hs,hk'⟩
      have e := eq_of_subset_of_card_le (show ({x,y} : Block) ⊆ weak L by
        simp [insert_subset_iff,hx,hy]) (by rw [card_pair (Ne.symm hyx)];omega)
      rw [← e]
      simp [insert_subset_iff]
    obtain ⟨y,hy,hyx,hj'⟩ := choose_endpoint (f := f) (i := j) (T := {x}) D
      (by rw [card_singleton];omega)
    rw [mem_singleton] at hyx
    obtain ⟨z,hz,he,hk'⟩ := choose_endpoint (f := f) (i := k) (T := {x,y}) D
      (by rw [card_pair (Ne.symm hyx)];omega)
    simp only [mem_insert,mem_singleton,not_or] at he
    obtain ⟨r,hr,hjr,hkr⟩ := spare (f (house L x)) j k
    refine ⟨x,hxc,y,hy,z,hz,(Ne.symm hyx),(Ne.symm he.1),(Ne.symm he.2),?_,r,j,k,hjr.symm,hkr.symm,jk,
      D.free hx hr,hj',hk'⟩
    intro v hv
    have e : v = x := by by_contra h;exact htwo ⟨v,mem_erase.mpr ⟨h,hv⟩⟩
    simp [e]
  obtain ⟨x,hx,_,hi'⟩ := choose_endpoint (f := f) (i := i) (T := ∅) D (by simpa using hi)
  obtain ⟨y,hy,hyx,hj'⟩ := choose_endpoint (f := f) (i := j) (T := {x}) D
    (by rw [card_singleton];omega)
  rw [mem_singleton] at hyx
  obtain ⟨z,hz,he,hk'⟩ := choose_endpoint (f := f) (i := k) (T := {x,y}) D
    (by rw [card_pair (Ne.symm hyx)];omega)
  simp only [mem_insert,mem_singleton,not_or] at he
  exact ⟨x,hx,y,hy,z,hz,(Ne.symm hyx),(Ne.symm he.1),(Ne.symm he.2),by simp [not_nonempty_iff_eq_empty.mp hw],
    i,j,k,ij,ik,jk,hi',hj',hk'⟩

lemma uncovered_case (D : Data L) (b : Best L f) (hu : x ∉ covered L) : goal L := by
  by_cases h : 3 ≤ (weak L).card
  · exact outside_large D b.1 hu h
  obtain ⟨r,hr,s,hs,t,ht,rs,rt,st,sub,i,j,k,ij,ik,jk,hi,hj,hk⟩ := spokes D b (by omega)
  obtain ⟨F,g,_,h3,hf,add⟩ := new_star D hu Good.empty (by simp) hr hs ht rs rt st
    (i := i) (j := j) (k := k) ⟨hi,by simp [available]⟩ ⟨hj,by simp [available]⟩
    ⟨hk,by simp [available]⟩ ij ik jk
  have hv (v : X) : gap L F v ≤ 9 ∧ (gap L F v = 9 → v = x ∨ v ∈ weak L) := by
    have := g.gap_eq v
    by_cases hc : v ∈ covered L
    · have h10 : deg L v ≤ 10 := deg_L2_le_of_mem_L3 L D.size D.lin D.cover hc
      by_cases h9 : 9 ≤ deg L v
      · have hw : v ∈ weak L := mem_filter.mpr ⟨mem_univ _,h9,h10⟩
        have := add v (sub hw)
        exact ⟨by omega,fun _ => .inr hw⟩
      exact ⟨by omega,by omega⟩
    have e := D.unique hc hu
    have h12 : deg L v ≤ 12 := deg_L2_le_twelve L D.size D.lin D.cover v
    subst v
    exact ⟨by omega,fun _ => .inl rfl⟩
  obtain ⟨z,hz⟩ : ∃ z, ((weak L).erase z).card ≤ 1 := by
    by_cases hn : (weak L).Nonempty
    · obtain ⟨z,hz⟩ := hn
      exact ⟨z,by rw [card_erase_of_mem hz];omega⟩
    exact ⟨x,by simp [not_nonempty_iff_eq_empty.mp hn]⟩
  refine g.finish D b.1 (insert x ((weak L).erase z)) z (fun v => (hv v).1) ?_ ?_
  · intro v he
    rcases (hv v).2 he with rfl|hw
    · simp
    by_cases e : v = z
    · simp [e]
    simp [e,hw]
  intro e _ he hn hsub
  have hx : x ∈ e := by
    by_contra hx
    have hsub' : e ⊆ (weak L).erase z := fun v h =>
      (mem_insert.mp (hsub h)).resolve_left (fun h' => hx (h' ▸ h))
    have := card_le_card hsub'
    omega
  obtain ⟨y,a,ha,heq⟩ := card_eq_two.mp he
  have claim : ∀ v ∈ e, v ≠ x → v ∈ weak L := by
    intro v hv h
    exact (mem_erase.mp ((mem_insert.mp (hsub hv)).resolve_left h)).2
  subst e
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact hn (hf _ (sub (claim _ (by simp) ha.symm)))
  rw [pair_comm] at hn
  exact hn (hf _ (sub (claim _ (by simp) ha)))

abbrev Slots (L : Family) (f : Block → C) (A : Block) :=
  (univ : Finset (C × X)).filter fun p => f A ≠ p.1 ∧ p.2 ∉ A ∧ freeAt L f p.2 p.1

lemma slots_mem {p : C × X} : p ∈ Slots L f A ↔
    f A ≠ p.1 ∧ p.2 ∉ A ∧ freeAt L f p.2 p.1 := by
  simp only [Slots,mem_filter,mem_univ,true_and]

lemma slot_bound (L : Family) (f : Block → C) (A : Block) (hA : A.card = 3) (h : f A ≠ i) :
    let m := ((Slots L f A).filter fun p => p.1 = i).card
    10 ≤ (spanC L f i).card + m ∧ 8 ≤ cost L f i + 2*m := by
  let W := univ \ (A ∪ spanC L f i)
  have hm : W.card ≤ ((Slots L f A).filter fun p => p.1 = i).card := by
    refine card_le_card_of_injOn (fun x => (i,x)) ?_ (fun x _ y _ he => congrArg Prod.snd he)
    intro v hv
    change v ∈ W at hv
    have hn := (mem_sdiff.mp hv).2
    simp only [mem_union,not_or] at hn
    exact mem_filter.mpr ⟨slots_mem.mpr ⟨h,hn.1,(free_iff ..).mpr hn.2⟩,rfl⟩
  have hw : W.card = 13 - (A ∪ spanC L f i).card := by simp [W,card_sdiff_of_subset,X]
  have := card_union_le A (spanC L f i)
  obtain ⟨h₁,h₂⟩ := charge L f i
  dsimp only
  constructor <;> omega

/-- A triple has at least two possible partners counted with colors. If all
three of its vertices are weak, it can be assigned three distinct slots. -/
lemma slot_count (D : Data L) (b : Best L f) (hA : A ∈ big L) (ha : A.card = 3) :
    2 ≤ (Slots L f A).card ∧ (A ⊆ weak L → 3 ≤ (Slots L f A).card) := by
  let i := f A
  obtain ⟨j,ij⟩ : ∃ j, i ≠ j := by
    obtain ⟨j,hj,_⟩ := spare i 0 0
    exact ⟨j,hj⟩
  obtain ⟨k,l,ik,il,jk,jl,kl⟩ := four _ _ ij
  let U := Slots L f A
  let m (c : C) := (U.filter fun p => p.1 = c).card
  have sums : m j + m k + m l ≤ U.card := by
    have h := sum_le_sum_of_subset (f := m) (subset_univ ({j,k,l} : Finset C))
    have he : (∑ c, m c) = U.card := by
      simpa only [mem_univ,filter_true] using sum_card_fiberwise_eq_card_filter U univ Prod.fst
    rwa [he,sum_insert (by simp [jk,jl]),sum_pair kl,← add_assoc] at h
  have q := charge4 D f ij ik il jk jl kl
  obtain ⟨hj,hj'⟩ := slot_bound L f A ha ij
  obtain ⟨hk,hk'⟩ := slot_bound L f A ha ik
  obtain ⟨hl,hl'⟩ := slot_bound L f A ha il
  have ai : A ∈ fiber L f i := mem_filter.mpr ⟨hA,rfl⟩
  have hi := card_pos.mpr (show (fiber L f i).Nonempty from ⟨_,ai⟩)
  have hi' := (charge L f i).2
  change 2 ≤ U.card ∧ (A ⊆ weak L → 3 ≤ U.card)
  by_cases low : cost L f i ≤ 3
  case neg =>
    change 8 ≤ cost L f j + 2*m j at hj'
    change 8 ≤ cost L f k + 2*m k at hk'
    change 8 ≤ cost L f l + 2*m l at hl'
    exact ⟨by omega,by intro;omega⟩
  have ll (t : C) (ht : i ≠ t) : 9 ≤ cost L f t + 3*m t := by
    have := (charge L f t).1
    have h10 : 10 ≤ (spanC L f t).card + m t := (slot_bound L f A ha ht).1
    have := b.light low t
    omega
  have h9j := ll j ij
  have h9k := ll k ik
  have h9l := ll l il
  refine ⟨by omega,?_⟩
  intro hsub
  by_contra! hlt
  have hi1 : fiber L f i = {A} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr ai)
    (by rw [card_singleton];omega)).symm
  have small (t : C) (ht : i ≠ t) : (fiber L f t).card ≤ 2 := by
      by_contra! hgt
      obtain ⟨B,hB⟩ := card_pos.mp (show 0 < (fiber L f t).card by omega)
      have disj : Disjoint B (spanC L f i) := by
        simp [spanC,hi1]
        apply disjoint_left.mpr
        intro v hv h
        have := (D.same (hsub h) (mem_filter.mp hB).1 hv).trans (D.same (hsub h) hA h).symm
        subst B
        exact ht (mem_filter.mp hB).2
      have := b.move hB ht.symm disj
      rw [hi1,card_singleton] at this
      omega
  have bound (t : C) (ht : i ≠ t) : 16 ≤ cost L f t + 3*m t := by
    have := (charge L f t).1
    have h10 : 10 ≤ (spanC L f t).card + m t := (slot_bound L f A ha ht).1
    have := small t ht
    omega
  have := bound j ij
  have := bound k ik
  have := bound l il
  omega

lemma slot_fill (D : Data L) (hV : V ⊆ weak L) (hA : A ∈ big L) (hs : V ⊆ A)
    {S : Finset (C × X)} (hS : S ⊆ Slots L f A) (hn : V.card ≤ S.card) :
    ∃ E, Good L f E ∧ (∀ v ∈ V, 1 ≤ (hits E v).card) ∧
      (∀ p ∈ E, ∃ a ∈ V, ∃ b, (p.1,b) ∈ S ∧ p.2 = {a,b}) ∧
      (V.card = S.card → ∀ q ∈ S, 1 ≤ (hits E q.2).card) := by
  induction V using Finset.strongInductionOn generalizing S
  rename_i V ih
  by_cases he : V.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp he]
    refine ⟨∅,Good.empty,by simp,by simp,?_⟩
    intro h
    rw [card_empty,eq_comm,card_eq_zero] at h
    simp [h]
  obtain ⟨a,ha⟩ := he
  obtain ⟨⟨i,b⟩,hb⟩ := card_pos.mp ((card_pos.mpr (show V.Nonempty from ⟨_,ha⟩)).trans_le hn)
  have hv := card_erase_of_mem ha
  have ht := card_erase_of_mem hb
  obtain ⟨E,g,hit,shape,allhit⟩ := ih _ (erase_ssubset ha) ((erase_subset ..).trans hV)
    ((erase_subset ..).trans hs) ((erase_subset (i,b) S).trans hS) (by omega)
  obtain ⟨hi,hb',hi'⟩ := slots_mem.mp (hS hb)
  have ha' := D.same (hV ha) hA (hs ha)
  obtain ⟨ab,hab⟩ := D.pair (hV ha) (show b ∉ house L a by rwa [←ha'])
  have av : available E a i := by
    intro p hp h
    obtain ⟨v,hv,w,hw,e⟩ := shape p hp
    obtain ⟨ne,_⟩ := mem_erase.mp hv
    have nw : w ∉ A := (slots_mem.mp (hS (show (p.1,w) ∈ S from (mem_erase.mp hw).2))).2.1
    rw [e] at h
    rcases mem_insert.mp h with h|h
    · exact (ne h.symm).elim
    exact (nw ((mem_singleton.mp h) ▸ hs ha)).elim
  have bv : available E b i := by
    intro p hp h e
    obtain ⟨v,hv,w,hw,ee⟩ := shape p hp
    rw [ee] at h
    rcases mem_insert.mp h with h|h
    · exact hb' (h.symm ▸ hs (mem_erase.mp hv).2)
    exact (mem_erase.mp hw).1 (Prod.ext e (mem_singleton.mp h).symm)
  have gg := g.add ab hab (i := i) ⟨D.free (hV ha) (by rwa [←ha']),av⟩ ⟨hi',bv⟩
  refine ⟨_,gg,?_,?_,?_⟩
  · intro x hx
    by_cases e : x = a
    · subst x; exact hit_one (mem_insert_self ..)
    exact (hit _ (mem_erase.mpr ⟨e,hx⟩)).trans (hit_mono (subset_insert ..) _)
  · intro p hp
    rcases mem_insert.mp hp with rfl|h
    · exact ⟨_,ha,_,hb,rfl⟩
    obtain ⟨v,hv,w,hw,e⟩ := shape p h
    exact ⟨v,(mem_erase.mp hv).2,w,(mem_erase.mp hw).2,e⟩
  intro eq q hq
  by_cases e : q = (i,b)
  · subst q
    exact card_pos.mpr ⟨_,hits_mem.mpr ⟨⟨i,mem_insert_self ..⟩,by simp⟩⟩
  exact (allhit (by omega) q (mem_erase.mpr ⟨e,hq⟩)).trans (hit_mono (subset_insert ..) _)

lemma covered_triple (D : Data L) (b : Best L f) (hall : ∀ v, v ∈ covered L)
    (hA : A ∈ big L) (hc : A.card = 3) (hlo : (weak L \ A).card ≤ 1)
    (hn : (weak L ∩ A).Nonempty) : goal L := by
  let T := weak L ∩ A
  have hTA : T ⊆ A := inter_subset_right
  have htw : T ⊆ weak L := inter_subset_left
  have hle := card_le_card hTA
  have ht : T.card ≤ (Slots L f A).card := by
    obtain ⟨h,h'⟩ := slot_count D b hA hc
    by_cases he : T.card = 3
    · have e := eq_of_subset_of_card_le hTA (by omega)
      exact he.le.trans (h' (e ▸ htw))
    omega
  have hs : ∃ S ⊆ Slots L f A, S.card = T.card ∧
      ∃ t, ∀ v ∈ weak L, v ∉ A → v = t ∧ ∃ i, (i,v) ∈ S := by
    by_cases h : (weak L \ A).Nonempty
    case neg =>
      obtain ⟨S,hS,he⟩ := exists_subset_card_eq ht
      exact ⟨S,hS,he,0,fun v hv h' => (h ⟨v,mem_sdiff.mpr ⟨hv,h'⟩⟩).elim⟩
    obtain ⟨v,hv⟩ := h
    obtain ⟨hw,hv'⟩ := mem_sdiff.mp hv
    have e := singleton_from hv (by have := card_pos.mpr (show (weak L \ A).Nonempty from ⟨_,hv⟩);omega)
    obtain ⟨i,hi,hi',_⟩ := spare (f A) (f (house L v)) 0
    have hslot : (i,v) ∈ Slots L f A := slots_mem.mpr ⟨hi,hv',D.free hw hi'⟩
    have hh := card_erase_of_mem hslot
    obtain ⟨R,hR,er⟩ := exists_subset_card_eq (show T.card-1 ≤ ((Slots L f A).erase (i,v)).card by omega)
    have hnr : (i,v) ∉ R := fun hr => notMem_erase _ _ (hR hr)
    have hpos : 0 < T.card := card_pos.mpr hn
    refine ⟨insert (i,v) R,insert_subset_iff.mpr ⟨hslot,hR.trans (erase_subset ..)⟩,
      by rw [card_insert_of_notMem hnr];omega,v,?_⟩
    intro a ha ha'
    have eq : a ∈ weak L \ A := mem_sdiff.mpr ⟨ha,ha'⟩
    rw [e,mem_singleton] at eq
    exact ⟨eq,i,by simp [eq]⟩
  obtain ⟨S,hS,e,t,hin⟩ := hs
  obtain ⟨E,g,hg,_,hf⟩ := slot_fill D htw hA hTA hS e.ge
  refine g.done D b.1 _ hA t (fun v h => (h (hall _)).elim) ?_
  intro v hv
  have hd := (mem_filter.mp hv).2
  by_cases h : v ∈ A
  · have := hg v (mem_inter.mpr ⟨hv,h⟩)
    exact ⟨by omega,fun _ hh => (hh h).elim⟩
  obtain ⟨vt,i,hi⟩ := hin v hv h
  have hu : 1 ≤ (hits E v).card := hf e.symm (i,v) hi
  exact ⟨by omega,fun h => (h vt).elim⟩

/-- Only a triple or a quadruple can host weak points. For a quadruple the
points in that block require no absorption. Retain just enough of them to
force the first vertex of the alternating path into that block. -/
lemma dominant (D : Data L) (b : Best L f) (hall : ∀ v, v ∈ covered L)
    (ha : A ∈ big L) (hn : (weak L ∩ A).Nonempty)
    (hd : (weak L \ A).card < (weak L ∩ A).card)
    (hl : A.card = 3 → (weak L \ A).card ≤ 1) : goal L := by
  by_cases h3 : A.card = 3
  · exact covered_triple D b hall ha h3 (hl h3) hn
  let W := weak L \ A
  have main (v : X) (hv : v ∈ weak L) (h : v ∈ A) : deg L v ≤ 9 := by
    have e := (D.winfo hv).2.2.2
    rw [← D.same hv ha h] at e
    have hA := (mem_filter.mp ha).2
    omega
  by_cases hw : W.Nonempty
  case neg =>
    apply Good.empty.done D b.1 A ha 0 (fun v h => (h (hall _)).elim)
    intro v hv
    have va : v ∈ A := by by_contra h; exact hw ⟨v,mem_sdiff.mpr ⟨hv,h⟩⟩
    have := main v hv va
    exact ⟨by omega,fun _ h => (h va).elim⟩
  obtain ⟨Q,hQ,hq⟩ := exists_subset_card_eq (show W.card+1 ≤ (weak L ∩ A).card from hd)
  have dis : Disjoint W Q := disjoint_left.mpr fun v h k => (mem_sdiff.mp h).2 (mem_inter.mp (hQ k)).2
  let U := W ∪ Q
  have hs : U ⊆ weak L := union_subset sdiff_subset (hQ.trans inter_subset_left)
  have he : U.card = W.card + Q.card := card_union_of_disjoint dis
  have hpos := card_pos.mpr hw
  have part (v) (hv : v ∈ weak L) : house L v = A ↔ v ∈ A := by
    constructor
    · intro e; rw [← e]; exact (D.winfo hv).2.1
    · intro h; exact (D.same hv ha h).symm
  have eq : group L U A = Q := by
    ext v
    constructor
    · intro hv
      obtain ⟨vU,h⟩ := mem_filter.mp hv
      have hA := (part v (hs vU)).mp h
      exact (mem_union.mp vU).resolve_left fun e => (mem_sdiff.mp e).2 hA
    · intro hv
      obtain ⟨h,hA⟩ := mem_inter.mp (hQ hv)
      exact mem_filter.mpr ⟨mem_union_right _ hv,(part v h).mpr hA⟩
  have balU : bal L U := by
    intro B
    by_cases e : B = A
    · rw [e,eq];omega
    have sub : group L U B ⊆ W := by
      intro v hv
      obtain ⟨vU,h⟩ := mem_filter.mp hv
      exact mem_sdiff.mpr ⟨hs vU,fun hv => e (h.symm.trans ((part v (hs vU)).mpr hv))⟩
    have := card_le_card sub
    omega
  obtain ⟨E,x,y,p,_⟩ := chain D f hs (by omega) balU _ (no_empty_group D hs)
  have hx : x ∈ A := (part _ (hs p.hx)).mp (p.front _ (by rw [eq];omega))
  refine p.good.done D b.1 _ ha y (fun v h => (h (hall _)).elim) ?_
  intro v hv
  by_cases h : v ∈ A
  · have := main v hv h
    exact ⟨by omega,fun _ h' => (h' h).elim⟩
  have hu : v ∈ U := mem_union_left _ (mem_sdiff.mpr ⟨hv,h⟩)
  have := (mem_filter.mp hv).2
  have := p.one v hu
  refine ⟨by omega,fun vy _ => ?_⟩
  have vx : v ≠ x := fun e => h (e.symm ▸ hx)
  have := p.two v hu vx vy
  omega

lemma all_covered (D : Data L) (b : Best L f) (hall : ∀ v, v ∈ covered L) : goal L := by
  by_cases hn : (weak L).Nonempty
  case neg =>
    have bound (v : X) : gap L ∅ v ≤ 8 := by
      have h10 : deg L v ≤ 10 := deg_L2_le_of_mem_L3 L D.size D.lin D.cover (hall v)
      have eq := Good.gap_eq (L := L) (f := f) Good.empty v
      by_contra! h
      exact hn ⟨v,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
    apply Good.empty.finish D b.1 ∅ 0 (fun v => (bound v).trans (by omega))
    · intro v hv;have := bound v;omega
    · intro e _ h _ he
      have := card_le_card he
      simp [h] at this
  have pick : ∃ A, (weak L).card < 2*(group L (weak L) A).card ∧
      (A.card = 3 → (weak L \ A).card ≤ 1) ∨ goal L := by
    by_cases h2 : 2 ≤ (weak L).card
    · by_cases hb : bal L (weak L)
      · exact ⟨∅,.inr (covered_bal D b.1 hall h2 hb)⟩
      unfold bal at hb
      push Not at hb
      obtain ⟨A,hA⟩ := hb
      refine ⟨A,.inl ⟨by omega,?_⟩⟩
      intro h3
      have hh : group L (weak L) A ⊆ weak L ∩ A := by
        intro x hx
        obtain ⟨hw,hxA⟩ := mem_filter.mp hx
        exact mem_inter.mpr ⟨hw,hxA ▸ (D.winfo hw).2.1⟩
      have := card_le_card hh
      have := card_le_card (show weak L ∩ A ⊆ A from inter_subset_right)
      have := card_sdiff_add_card_inter (weak L) A
      omega
    obtain ⟨v,hv⟩ := hn
    have he : weak L = {v} := singleton_from hv (by have := card_pos.mpr (show (weak L).Nonempty from ⟨_,hv⟩);omega)
    refine ⟨house L v,.inl ⟨?_,?_⟩⟩
    · simp [he,group,filter_singleton]
    intro _
    exact (card_le_card sdiff_subset).trans (by rw [he,card_singleton])
  obtain ⟨A,h⟩ := pick
  rcases h with ⟨hgt,hl⟩|h
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (group L (weak L) A).card by omega)
    obtain ⟨hw,hx'⟩ := mem_filter.mp hx
    have ha : A ∈ big L := hx' ▸ (D.winfo hw).1
    have sub : group L (weak L) A ⊆ weak L ∩ A := by
      intro v hv
      obtain ⟨h,hv⟩ := mem_filter.mp hv
      exact mem_inter.mpr ⟨h,hv ▸ (D.winfo h).2.1⟩
    have := card_le_card sub
    have := card_sdiff_add_card_inter (weak L) A
    exact dominant D b hall ha ⟨x,sub hx⟩ (by omega) hl
  exact h

end FourMatch

open FourMatch

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
  rintro L hsize hlin hcov _ h55 _ _ _ hspan _ ⟨c,hc⟩
  let f (A : Block) := if h : A ∈ big L then c ⟨A,h⟩ else 0
  have cf : Proper L f := by
    intro A hA B hB ne h
    have ht := hc ⟨A,hA⟩ ⟨B,hB⟩ (fun e => ne (congrArg Subtype.val e)) h
    simpa only [f,dif_pos hA,dif_pos hB] using ht
  obtain ⟨g,b⟩ := best_exists cf
  have D : Data L := ⟨hsize,hlin,hcov,h55,hspan⟩
  by_cases hall : ∀ v, v ∈ covered L
  · exact all_covered D b hall
  push Not at hall
  obtain ⟨v,hv⟩ := hall
  exact uncovered_case D b hv
