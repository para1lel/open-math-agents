import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R2

/-!
The irreducible pair graphs for the thirteen-point EFL case, following the
reduction and graph list of PR #168342. Count incidences at the vertices
of degree at least four. They form a vertex cover of size 3, 4 or 5. A
leaf would force eleven edges, hence even degrees. This leaves just
rows of size two or three outside the cover. We enumerate those rows in
order, with no assumption of symmetry between vertices, and check the
relabeling of every survivor against the supplied list.
-/

namespace PairCore
open Finset

abbrev V := Fin 13
abbrev Block := Finset V
abbrev Family := Finset Block
abbrev Arc := ℕ × ℕ

def deg (S : Family) (x : V) := (S.filter fun a => x ∈ a).card

def high (S : Family) := univ.filter fun x => 4 ≤ deg S x

lemma high_iff (S : Family) (x : V) : x ∈ high S ↔ 4 ≤ deg S x := by
  simp [high]

structure Data (S : Family) : Prop where
  pairs : ∀ a ∈ S, a.card = 2
  size : S.card ≤ 11
  parity : S.card = 11 → ∀ x, ¬ Odd (deg S x)
  adjacent : S.card = 10 → ∀ x y, ({x,y} : Block) ∈ S → ¬ (Odd (deg S x) ∧ Odd (deg S y))
  demand : ∀ x y : V, x ≠ y → ({x,y} : Block) ∈ S → 3 ≤ deg S x / 2 + deg S y / 2
  many : 3 ≤ (high S).card

variable {S : Family}

lemma extract {P : Family} (pairs : ∀ a ∈ P, a.card = 2) (size : P.card ≤ 11)
    (even : 9 < P.card → ∀ x, ¬ Odd (deg P x)) (sub : S ⊆ P)
    (demand : ∀ x y : V, x ≠ y → ({x,y} : Block) ∈ S → 3 ≤ deg S x / 2 + deg S y / 2)
    (many : 3 ≤ (high S).card) : Data S := by
  have hsp := card_le_card sub
  refine ⟨fun a ha => pairs a (sub ha), by omega, ?_, ?_, demand, many⟩
  · intro h11
    rw [eq_of_subset_of_card_le sub (by omega)]
    exact even (by omega)
  · rintro h10 x y hxy ⟨hx,hy⟩
    have nxy : x ≠ y := by
      intro e
      have := pairs _ (sub hxy)
      simp [e] at this
    have miss (z : V) (hz : Odd (deg S z)) : ∃ a ∈ P \ S, z ∈ a := by
      by_contra! h
      have eq : P.filter (fun a => z ∈ a) = S.filter (fun a => z ∈ a) := by
        apply Subset.antisymm _ (filter_subset_filter _ sub)
        intro a ha
        obtain ⟨ha,hz'⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨Classical.byContradiction fun hn => h a (mem_sdiff.mpr ⟨ha,hn⟩) hz',hz'⟩
      apply even (by omega) z
      unfold deg
      rw [eq]
      exact hz
    obtain ⟨a,ha,hxa⟩ := miss _ hx
    obtain ⟨b,hb,hyb⟩ := miss _ hy
    have hdiff := card_sdiff_add_card_eq_card sub
    have he : a = b := by
      by_contra hn
      have := one_lt_card.mpr ⟨a,ha,b,hb,hn⟩
      omega
    subst b
    have ea : ({x,y} : Block) = a := eq_of_subset_of_card_le (by intro z hz; simp only [mem_insert,mem_singleton] at hz;rcases hz with rfl|rfl <;> assumption)
      (by rw [pairs a (mem_sdiff.mp ha).1, card_pair nxy])
    exact (mem_sdiff.mp ha).2 (ea ▸ hxy)

/-- At most one incidence per edge, plus a second one only on internal edges. -/
lemma incidence (D : Data S) (T : Block) :
    ∑ x ∈ T, deg S x ≤ S.card + (S.filter fun a => a ⊆ T).card := by
  simp only [deg, card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ a ∈ S, (1 + if a ⊆ T then 1 else 0) := by
      apply sum_le_sum
      intro a ha
      rw [← card_filter, filter_mem_eq_inter]
      split
      · exact (card_le_card inter_subset_right).trans (D.pairs a ha).le
      · rename_i h
        have hs : T ∩ a ⊆ a := inter_subset_right
        have hlt : (T ∩ a).card < a.card := by
          by_contra! hn
          have := eq_of_subset_of_card_le hs hn
          exact h (this ▸ (inter_subset_left : T ∩ a ⊆ T))
        rw [D.pairs _ ha] at hlt
        omega
    _ = _ := by simp [sum_add_distrib]

lemma inc_bound (D : Data S) (T : Block) :
    ∑ x ∈ T, deg S x ≤ S.card + T.card.choose 2 := by
  refine (incidence D T).trans (Nat.add_le_add_left ?_ _)
  rw [← card_powersetCard]
  apply card_le_card
  intro a ha
  exact mem_powersetCard.mpr ⟨(mem_filter.mp ha).2,D.pairs _ (mem_filter.mp ha).1⟩

lemma centers (D : Data S) : (high S).card ≤ 5 ∧
    4 * (high S).card ≤ S.card + (S.filter fun a => a ⊆ high S).card := by
  have lower (T : Block) (h : T ⊆ high S) : 4 * T.card ≤ ∑ x ∈ T, deg S x := by
    simpa [mul_comm] using (sum_le_sum (s := T) (f := fun _ => 4) (g := deg S)
      (fun x hx => (high_iff _ _).mp (h hx)))
  refine ⟨?_,(lower _ (Subset.refl _)).trans (incidence D _)⟩
  have hd := (lower _ (Subset.refl _)).trans (incidence D _)
  have hu := card_filter_le S (fun a => a ⊆ high S)
  have := D.size
  omega

lemma minTwo (D : Data S) (x : V) (hx : 0 < deg S x) : 2 ≤ deg S x := by
  by_contra! ht
  obtain ⟨a,ha,hm⟩ := show ∃ a ∈ S, x ∈ a from by
    obtain ⟨a,ha⟩ := card_pos.mp hx
    exact ⟨a,mem_filter.mp ha⟩
  have link (y : V) (hy : x ≠ y) (he : ({x,y} : Block) ∈ S) : False := by
    have hd := D.demand x y hy he
    have hhy : y ∈ high S := (high_iff _ _).mpr (by omega)
    obtain ⟨b,hb,c,hc,hbc⟩ := (one_lt_card (s := (high S).erase y)).mp (by
      rw [card_erase_of_mem hhy]; have := D.many; omega)
    obtain ⟨hby,hb⟩ := mem_erase.mp hb
    obtain ⟨hcy,hc⟩ := mem_erase.mp hc
    have h := inc_bound D {y,b,c}
    rw [sum_insert (by simp [Ne.symm hby,Ne.symm hcy]), sum_insert (by simp [hbc]),
      sum_singleton, card_insert_of_notMem (by simp [Ne.symm hby,Ne.symm hcy]), card_pair hbc] at h
    rw [show Nat.choose (2+1) 2 = 3 by decide] at h
    have hb' := (high_iff _ _).mp hb
    have hc' := (high_iff _ _).mp hc
    have hs := D.size
    exact D.parity (by omega) x (Nat.odd_iff.mpr (by omega))
  obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp (D.pairs _ ha)
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl
  · exact link _ huv ha
  · exact link _ huv.symm (by rwa [pair_comm])

def low (S : Family) := univ.filter fun x => 0 < deg S x ∧ deg S x < 4

noncomputable def lab (S : Family) (x : V) : ℕ :=
  if h : x ∈ high S then ((high S).equivFin ⟨x,h⟩).val else
  if h : x ∈ low S then (high S).card + ((low S).equivFin ⟨x,h⟩).val else 13+x.val

lemma low_iff (S : Family) (x : V) : x ∈ low S ↔ 0 < deg S x ∧ deg S x < 4 := by
  simp [low]

lemma lab_low {x : V} (hx : x ∈ low S) :
    lab S x = (high S).card + ((low S).equivFin ⟨x,hx⟩).val := by
  have h : x ∉ high S := by rw [high_iff]; exact not_le.mpr ((low_iff _ _).mp hx).2
  simp [lab,h,hx]

lemma lab_high (x : V) : lab S x < (high S).card ↔ x ∈ high S := by
  have hh : (high S).card ≤ 13 := by simpa using card_le_univ (high S)
  unfold lab
  split
  · exact iff_of_true (Fin.isLt _) (by assumption)
  · split <;> rename_i h1 h2 <;> simp [h1]; omega

lemma lab_inj (S : Family) : Function.Injective (lab S) := by
  have size : (high S).card + (low S).card ≤ 13 := by
    have hd : Disjoint (high S) (low S) := by
      exact disjoint_left.mpr fun x h l => not_le.mpr ((low_iff _ _).mp l).2 ((high_iff _ _).mp h)
    rw [← card_union_of_disjoint hd]
    simpa using card_le_univ (high S ∪ low S)
  intro x y he
  unfold lab at he
  split_ifs at he <;> try omega
  · exact congrArg Subtype.val ((high S).equivFin.injective (Fin.ext he))
  · exact congrArg Subtype.val ((low S).equivFin.injective (Fin.ext (Nat.add_left_cancel he)))
  · exact Fin.ext (Nat.add_left_cancel he)

lemma lab_pos {x : V} (hx : 0 < deg S x) : lab S x < (high S).card + (low S).card := by
  by_cases h : x ∈ high S
  · exact ((lab_high _).mpr h).trans_le (Nat.le_add_right _ _)
  · rw [high_iff] at h
    rw [lab_low ((low_iff _ _).mpr ⟨hx,lt_of_not_ge h⟩)]
    omega

lemma lab_exists_high {i : ℕ} (hi : i < (high S).card) : ∃ x, lab S x = i ∧ 4 ≤ deg S x := by
  let a := (high S).equivFin.symm ⟨i,hi⟩
  refine ⟨a.val, ?_, (high_iff _ _).mp a.property⟩
  rw [lab, dif_pos a.property]
  simp [a]

lemma lab_exists_low (D : Data S) {i : ℕ} (hi : i < (low S).card) :
    ∃ x, lab S x = (high S).card + i ∧ 2 ≤ deg S x ∧ deg S x ≤ 3 := by
  let a := (low S).equivFin.symm ⟨i,hi⟩
  have ha := (low_iff _ _).mp a.property
  refine ⟨a.val, ?_, minTwo D _ ha.1, Nat.le_of_lt_succ ha.2⟩
  rw [lab_low a.property]
  simp [a]

def touches (i : ℕ) (a : Arc) := a.1 = i ∨ a.2 = i
instance (i : ℕ) (a : Arc) : Decidable (touches i a) := by unfold touches; infer_instance

structure Encoding (S : Family) (f : Block → Arc) : Prop where
  data : Data S
  info : ∀ a ∈ S, ∃ x y, a = {x,y} ∧ f a = (lab S x,lab S y) ∧ lab S x < lab S y

lemma encoded (D : Data S) : ∃ f, Encoding S f := by
  have : ∀ a : Block, ∃ t : Arc, a ∈ S →
      ∃ x y, a = {x,y} ∧ t = (lab S x,lab S y) ∧ lab S x < lab S y := by
    intro a
    by_cases ha : a ∈ S
    · obtain ⟨x,y,hne,rfl⟩ := card_eq_two.mp (D.pairs a ha)
      rcases lt_or_gt_of_ne ((lab_inj S).ne hne) with h|h
      · exact ⟨_,fun _ => ⟨x,y,rfl,rfl,h⟩⟩
      · exact ⟨_,fun _ => ⟨y,x,pair_comm _ _,rfl,h⟩⟩
    · exact ⟨(0,0),fun h => (ha h).elim⟩
  choose f hf using this
  exact ⟨f,D,hf⟩

variable {f : Block → Arc}

lemma Encoding.touch (H : Encoding S f) {a : Block} (ha : a ∈ S) (x : V) :
    touches (lab S x) (f a) ↔ x ∈ a := by
  obtain ⟨u,v,rfl,he,_⟩ := H.info _ ha
  simp [touches,he,(lab_inj S).eq_iff,eq_comm]

lemma Encoding.inj (H : Encoding S f) : Set.InjOn f (↑S : Set Block) := by
  intro a ha b hb e
  ext x
  rw [← H.touch ha,← H.touch hb,e]

lemma Encoding.count (H : Encoding S f) (p : Arc → Prop) [DecidablePred p] :
    ((S.image f).filter p).card = (S.filter fun a => p (f a)).card := by
  rw [filter_image,card_image_of_injOn]
  exact H.inj.mono (filter_subset _ _)

lemma Encoding.degree (H : Encoding S f) (x : V) :
    ((S.image f).filter (touches (lab S x))).card = deg S x := by
  rw [H.count,deg,filter_congr (fun a ha => H.touch ha x)]

lemma Encoding.inner (H : Encoding S f) :
    ((S.image f).filter fun a => a.2 < (high S).card).card = (S.filter fun a => a ⊆ high S).card := by
  rw [H.count]
  congr 1
  apply filter_congr
  intro a ha
  obtain ⟨x,y,rfl,he,hlt⟩ := H.info _ ha
  rw [he]
  change lab S y < _ ↔ _
  constructor
  · intro h z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact (lab_high _).mp (hlt.trans h)
    · exact (lab_high _).mp h
  · exact fun h => (lab_high _).mpr (h (by simp))

lemma Encoding.bounds (H : Encoding S f) : ∀ a ∈ S.image f,
    a.1 < a.2 ∧ a.1 < (high S).card ∧ a.2 < (high S).card + (low S).card := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  obtain ⟨x,y,rfl,he,hlt⟩ := H.info _ hb
  rw [he]
  have hpos : 0 < deg S y := card_pos.mpr ⟨{x,y},mem_filter.mpr ⟨hb,by simp⟩⟩
  have hd := H.data.demand _ _ (by rintro rfl;omega) hb
  refine ⟨hlt,?_,lab_pos hpos⟩
  change lab S x < _
  by_contra! h
  have hx := mt (lab_high x).mpr (not_lt.mpr h)
  have hy := mt (lab_high y).mpr (not_lt.mpr (h.trans hlt.le))
  rw [high_iff] at hx hy
  omega

lemma Encoding.row (H : Encoding S f) {i : ℕ} (hi : i < (low S).card) :
    let N := (range (high S).card).filter (fun j => (j,(high S).card+i) ∈ S.image f)
    2 ≤ N.card ∧ N.card ≤ 3 := by
  intro N
  obtain ⟨x,hx,hlo,hhi⟩ := lab_exists_low H.data hi
  have hr : (S.image f).filter (touches (lab S x)) = N.image (fun j => (j,(high S).card+i)) := by
    ext a
    obtain ⟨u,v⟩ := a
    simp only [mem_filter, touches, hx, N, mem_image, mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨b,hb,he⟩,h⟩
      have hb' := (H.bounds (u,v) (mem_image.mpr ⟨b,hb,he⟩)).2.1
      change u < _ at hb'
      have hv : v = (high S).card + i := by omega
      subst v
      exact ⟨u,⟨hb',b,hb,he⟩,rfl,rfl⟩
    · rintro ⟨j,⟨_,hj⟩,rfl,rfl⟩
      exact ⟨hj,Or.inr rfl⟩
  have hc := H.degree x
  rw [hr, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)] at hc
  omega

def complete (r : ℕ) : List Arc :=
  ((List.range r) ×ˢ (List.range r)).filter (fun a => decide (a.1 < a.2))

def inside (r : ℕ) (G : Finset Arc) := (complete r).filter fun e => decide (e ∈ G)

def step (r i : ℕ) (G : Finset Arc) :=
  (List.range r).filter fun j => decide ((j, r+i) ∈ G)

def put (r i : ℕ) (ns : List ℕ) := ns.map fun j => (j, r+i)

def upto (r : ℕ) (G : Finset Arc) : ℕ → List Arc
  | 0 => inside r G
  | i+1 => upto r G i ++ put r i (step r i G)

lemma upto_spec {r : ℕ} {G : Finset Arc} (h : ∀ e ∈ G, e.1 < e.2 ∧ e.1 < r)
    (i : ℕ) : (upto r G i).Nodup ∧
    ∀ a : Arc, a ∈ upto r G i ↔ a ∈ G ∧ a.2 < r + i := by
  induction i with
  | zero =>
    refine ⟨List.Nodup.filter _ (List.Nodup.filter _
      (List.nodup_range.product List.nodup_range)),?_⟩
    rintro ⟨x,y⟩
    simp only [upto, inside, complete, List.mem_filter, List.mem_product,
      List.mem_range, decide_eq_true_eq, Nat.add_zero]
    exact ⟨fun h' => ⟨h'.2,h'.1.1.2⟩, fun ⟨hg,hy⟩ =>
      ⟨⟨⟨(h _ hg).2,hy⟩,(h _ hg).1⟩,hg⟩⟩
  | succ i ih =>
    have hh (a : Arc) : a ∈ put r i (step r i G) ↔ a ∈ G ∧ a.2 = r + i := by
      obtain ⟨x,y⟩ := a
      simp only [put,step,List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq,
        Prod.mk.injEq]
      constructor
      · rintro ⟨j,⟨_,hj⟩,rfl,rfl⟩; exact ⟨hj,rfl⟩
      · rintro ⟨hg,rfl⟩; exact ⟨x,⟨(h _ hg).2,hg⟩,rfl,rfl⟩
    rw [upto]
    constructor
    · refine ih.1.append (List.Nodup.map (fun _ _ he => congrArg Prod.fst he)
        (List.Nodup.filter _ List.nodup_range)) ?_
      exact List.disjoint_left.mpr fun a ha hb =>
        ((ih.2 a).mp ha).2.ne ((hh a).mp hb).2
    · intro a
      rw [List.mem_append,ih.2,hh]
      by_cases ha : a ∈ G <;> simp [ha]; omega

lemma full_list (H : Encoding S f) :
    let B := upto (high S).card (S.image f) (low S).card
    B.Nodup ∧ B.toFinset = S.image f ∧ B.length = S.card := by
  intro B
  have hs := upto_spec (G := S.image f) (r := (high S).card)
    (fun e he => ⟨(H.bounds _ he).1,(H.bounds _ he).2.1⟩) (low S).card
  have ht : B.toFinset = S.image f := by
    ext e
    rw [List.mem_toFinset,show B = _ from (rfl : B = upto (high S).card (S.image f) (low S).card), hs.2]
    exact ⟨And.left,fun h => ⟨h,(H.bounds _ h).2.2⟩⟩
  refine ⟨hs.1,ht,?_⟩
  rw [← List.toFinset_card_of_nodup (show B.Nodup from hs.1),ht,card_image_of_injOn H.inj]

lemma inside_size (H : Encoding S f) :
    4 * (high S).card ≤ 11 + (inside (high S).card (S.image f)).length := by
  let B := inside (high S).card (S.image f)
  have hs := upto_spec (G := S.image f) (r := (high S).card)
    (fun e he => ⟨(H.bounds _ he).1,(H.bounds _ he).2.1⟩) 0
  have ht : B.toFinset = (S.image f).filter (fun a => a.2 < (high S).card) := by
    ext e
    rw [List.mem_toFinset, mem_filter]
    exact hs.2 _
  have hsize : B.length = (S.filter fun a => a ⊆ high S).card := by
    rw [← List.toFinset_card_of_nodup (show B.Nodup from hs.1),ht,H.inner]
  rw [show inside (high S).card (S.image f) = B from rfl, hsize]
  exact (centers H.data).2.trans (Nat.add_le_add_right H.data.size _)

lemma step_size (H : Encoding S f) {i : ℕ} (hi : i < (low S).card) :
    let m := (step (high S).card i (S.image f)).length
    2 ≤ m ∧ m ≤ 3 := by
  intro m
  have he : m = ((range (high S).card).filter (fun j => (j,(high S).card+i) ∈ S.image f)).card := by
    unfold m step
    rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range),List.toFinset_filter]
    have hr (n : ℕ) : (List.range n).toFinset = range n := by ext; simp
    simp [hr]
  rw [he]
  exact H.row hi

/-- This is the graph list in the target statement. -/
def book : List (List Arc) := [
      [(0,1), (0,3), (0,4), (0,5), (1,3), (1,6), (1,7), (2,4), (2,5), (2,6), (2,7)],
      [(0,1), (0,2), (0,3), (0,4), (1,3), (1,5), (1,6), (2,4), (2,5), (2,6)],
      [(0,1), (0,2), (0,3), (0,4), (1,3), (1,4), (1,5), (2,3), (2,4), (2,5)],
      [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (1,2), (1,3), (1,4), (2,5), (2,6)],
      [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,5), (2,4), (2,5)],
      [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4)],
      [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,5), (2,6), (3,5), (3,6)],
      [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,5), (2,4), (2,6), (3,5), (3,6)],
      [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,5), (3,5)],
      [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,5), (4,5)],
      [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)]
    ]

/-- A code for finding the suggested row and vertex permutation. Its
uniqueness is not needed: the permutation and edges are checked separately. -/
def code (es : List Arc) := es.foldl (fun m a => m*64 + a.1*8 + a.2) 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
def suggest (x : ℕ) : ℕ × ℕ :=
  if x < 74978791035178931102 then
    if x < 74976815762407544222 then
      if x < 1173764623410680661 then
        if x < 1171512816347468182 then
          if x < 1171512746535077213 then
            if x < 18305360317202765 then
              if x < 18305360184754964 then
                if x < 18305360182985045 then
                  (4,3582863703552528)
                else
                  (4,3582863702569488)
              else
                if x < 18305360315073365 then
                  (5,3582863703552528)
                else
                  (4,3582863703491088)
            else
              if x < 18305368905040205 then
                if x < 18305368905007445 then
                  (4,3582863701525008)
                else
                  (4,3582863702446608)
              else
                if x < 1171512333012383004 then
                  (4,3582863701463568)
                else
                  (10,3582863703552528)
          else
            if x < 1171512746537238869 then
              if x < 1171512746535142229 then
                if x < 1171512746535109469 then
                  (8,3582863703552528)
                else
                  (8,3582863703552288)
              else
                if x < 1171512746537206109 then
                  (8,3582863703544608)
                else
                  (8,3582863702561568)
            else
              if x < 1171512807757534102 then
                if x < 1171512746539336013 then
                  (8,3582863702569248)
                else
                  (8,3582863702569488)
              else
                if x < 1171512816345371542 then
                  (1,3582863703552528)
                else
                  (1,3582863702569488)
        else
          if x < 1171548541752988501 then
            if x < 1171513366101152662 then
              if x < 1171512823731213141 then
                if x < 1171512823594959701 then
                  (1,3582863671112208)
                else
                  (2,3582863703552528)
              else
                if x < 1171513357379130262 then
                  (2,3582863702569488)
                else
                  (1,3582863703491088)
            else
              if x < 1171548541749121942 then
                if x < 1171513366103282062 then
                  (1,3582863701525008)
                else
                  (1,3582863654339088)
              else
                if x < 1171548541751218582 then
                  (1,3582863702446608)
                else
                  (1,3582863670989328)
          else
            if x < 1171548550473273742 then
              if x < 1171548541885436302 then
                if x < 1171548541883306902 then
                  (2,3582863702446608)
                else
                  (1,3582863701463568)
              else
                if x < 1171548550473240982 then
                  (1,3582863654277648)
                else
                  (1,3582863668040208)
            else
              if x < 1173764607571218838 then
                if x < 1173764607569122198 then
                  (1,3582863652311568)
                else
                  (1,3582863671112193)
              else
                if x < 1173764616159056278 then
                  (1,3582863702569473)
                else
                  if x < 1173764623408644437 then
                    (1,3582863703552513)
                  else
                    (2,3582863703552513)
      else
        if x < 1191779014668505494 then
          if x < 1173800341562806678 then
            if x < 1173765157324903318 then
              if x < 1173765157192814998 then
                if x < 1173765157190718358 then
                  (2,3582863702569473)
                else
                  (1,3582863670989313)
              else
                if x < 1173765157194584917 then
                  (1,3582863702446593)
                else
                  (2,3582863702446593)
            else
              if x < 1173765165914837398 then
                if x < 1173765157327032718 then
                  (1,3582863668040193)
                else
                  (1,3582863652311553)
              else
                if x < 1173765165914870158 then
                  (1,3582863701463553)
                else
                  (1,3582863654277633)
          else
            if x < 1191779005946483094 then
              if x < 1173800341697024398 then
                if x < 1173800341696991638 then
                  (1,3582863703491073)
                else
                  (1,3582863701524993)
              else
                if x < 1191779005944386454 then
                  (1,3582863654339073)
                else
                  (1,3582863668039713)
            else
              if x < 1191779006078571414 then
                if x < 1191779005948253013 then
                  (1,3582863652311073)
                else
                  (2,3582863702446113)
              else
                if x < 1191779006080700814 then
                  (1,3582863670988833)
                else
                  (1,3582863702446113)
        else
          if x < 1191814740072288654 then
            if x < 1191779555700167574 then
              if x < 1191779021918065493 then
                if x < 1191779014668538254 then
                  (1,3582863654277153)
                else
                  (1,3582863701463073)
              else
                if x < 1191779021918126413 then
                  (2,3582863702568993)
                else
                  (2,3582863703552033)
            else
              if x < 1191779564424319374 then
                if x < 1191779555702296974 then
                  (1,3582863671111713)
                else
                  (1,3582863702568993)
              else
                if x < 1191814740072255894 then
                  (1,3582863703552033)
                else
                  (1,3582863654338593)
          else
            if x < 74976789312792806749 then
              if x < 74976789312792512357 then
                if x < 1191814740206473614 then
                  (1,3582863701524513)
                else
                  (1,3582863703490593)
              else
                if x < 74976789312792544613 then
                  (9,3582863703552528)
                else
                  (9,3582863703548688)
            else
              if x < 74976789313983988573 then
                if x < 74976789312910246757 then
                  (9,3582863703425808)
                else
                  (9,3582863703548208)
              else
                if x < 74976789382703465301 then
                  (9,3582863703425328)
                else
                  if x < 74976815762275423646 then
                    (9,3582863703413808)
                  else
                    (6,3582863703552528)
    else
      if x < 74976820710209868694 then
        if x < 74976816312031237022 then
          if x < 74976815771133792662 then
            if x < 74976815770982531429 then
              if x < 74976815762541729182 then
                if x < 74976815762409640862 then
                  (7,3582863703552528)
                else
                  (7,3582863687823888)
              else
                if x < 74976815762543858582 then
                  (7,3582863703548688)
                else
                  (7,3582863687820048)
            else
              if x < 74976815770999574942 then
                if x < 74976815770995381662 then
                  (9,3582863703548163)
                else
                  (7,3582863702565648)
              else
                if x < 74976815771129566622 then
                  (7,3582863671108368)
                else
                  (7,3582863702569488)
          else
            if x < 74976815779721597342 then
              if x < 74976815779719500702 then
                if x < 74976815779719468446 then
                  (7,3582863671112208)
                else
                  (6,3582863702569488)
              else
                if x < 74976815779719533462 then
                  (7,3582863685857808)
                else
                  (7,3582863685853968)
            else
              if x < 74976815779723727246 then
                if x < 74976815779721630102 then
                  (7,3582863670125328)
                else
                  (7,3582863670129168)
              else
                if x < 74976816312029140382 then
                  (6,3582863671112208)
                else
                  (7,3582863687823648)
        else
          if x < 74976816320885412758 then
            if x < 74976816320751195038 then
              if x < 74976816312297542558 then
                if x < 74976816312163357598 then
                  (7,3582863703552288)
                else
                  (6,3582863703552288)
              else
                if x < 74976816312297575318 then
                  (7,3582863703548208)
                else
                  (7,3582863687819568)
            else
              if x < 74976816320885347742 then
                if x < 74976816320753291678 then
                  (7,3582863702565168)
                else
                  (7,3582863671107888)
              else
                if x < 74976816320885379998 then
                  (7,3582863685857568)
                else
                  (6,3582863702569248)
          else
            if x < 74976816329475281822 then
              if x < 74976816320887509398 then
                if x < 74976816320887476638 then
                  (7,3582863685853488)
                else
                  (7,3582863670124848)
              else
                if x < 74976816320889606542 then
                  (6,3582863671111968)
                else
                  (7,3582863670128928)
            else
              if x < 74976820710075618718 then
                if x < 74976816329477443982 then
                  (7,3582863702569248)
                else
                  (7,3582863671111968)
              else
                if x < 74976820710077748118 then
                  (7,3582863687815968)
                else
                  if x < 74976820710209835934 then
                    (7,3582863703544608)
                  else
                    (7,3582863687815728)
      else
        if x < 74978755309506712470 then
          if x < 74976820718931891094 then
            if x < 74976820718797706134 then
              if x < 74976820718797641118 then
                if x < 74976820710344053654 then
                  (7,3582863703544368)
                else
                  (6,3582863703544608)
              else
                if x < 74976820718797673374 then
                  (7,3582863685849888)
                else
                  (7,3582863685849648)
            else
              if x < 74976820718799802774 then
                if x < 74976820718799770014 then
                  (6,3582863702561568)
                else
                  (6,3582863671104288)
              else
                if x < 74976820718801899918 then
                  (7,3582863670121008)
                else
                  (7,3582863670121248)
          else
            if x < 74977097245959242077 then
              if x < 74976820727521792918 then
                if x < 74976820718933987734 then
                  (7,3582863702561328)
                else
                  (7,3582863671104048)
              else
                if x < 74976820727523922318 then
                  (7,3582863702561568)
                else
                  (7,3582863671104288)
            else
              if x < 74978755300784690070 then
                if x < 74978755300782592406 then
                  (9,3582863703425283)
                else
                  (3,3582863703552528)
              else
                if x < 74978755300916777366 then
                  (3,3582863703552513)
                else
                  if x < 74978755300916810126 then
                    (3,3582863702569488)
                  else
                    (3,3582863671112208)
        else
          if x < 74978791034910462870 then
            if x < 74978755850672591246 then
              if x < 74978755850538373526 then
                if x < 74978755309508841870 then
                  (3,3582863702569473)
                else
                  (3,3582863671112193)
              else
                if x < 74978755850538406286 then
                  (3,3582863702446608)
                else
                  (3,3582863670989328)
            else
              if x < 74978755859262559126 then
                if x < 74978755850674721686 then
                  (3,3582863668040208)
                else
                  (3,3582863703552033)
              else
                if x < 74978755859264655766 then
                  (3,3582863702568993)
                else
                  (3,3582863671111713)
          else
            if x < 74978791035044713366 then
              if x < 74978791034912592270 then
                if x < 74978791034910528926 then
                  (3,3582863702446593)
                else
                  (7,3582863687823618)
              else
                if x < 74978791034914722206 then
                  (3,3582863670989313)
                else
                  (7,3582863703552258)
            else
              if x < 74978791035046810006 then
                if x < 74978791035044746142 then
                  (3,3582863702446113)
                else
                  (7,3582863687823378)
              else
                if x < 74978791035046842782 then
                  (3,3582863670988833)
                else
                  if x < 74978791035178898846 then
                    (7,3582863703552018)
                  else
                    (7,3582863685857538)
  else
    if x < 76149726938295227286 then
      if x < 74997091384977613271 then
        if x < 74996805433554195358 then
          if x < 74978791043768865182 then
            if x < 74978791035183157646 then
              if x < 74978791035181027742 then
                if x < 74978791035178963862 then
                  (7,3582863685857298)
                else
                  (6,3582863671111938)
              else
                if x < 74978791035181060502 then
                  (6,3582863702569218)
                else
                  (7,3582863670128658)
            else
              if x < 74978791043634647446 then
                if x < 74978791043634614670 then
                  (7,3582863670128898)
                else
                  (3,3582863668040193)
              else
                if x < 74978791043634680222 then
                  (3,3582863668039713)
                else
                  (6,3582863703552258)
          else
            if x < 74995111644468724053 then
              if x < 74978791052358767006 then
                if x < 74978791043768897942 then
                  (7,3582863702568978)
                else
                  (7,3582863671111698)
              else
                if x < 74978791052358832526 then
                  (7,3582863702569218)
                else
                  (7,3582863671111938)
            else
              if x < 74996805433424204182 then
                if x < 74996805433419978142 then
                  (9,3582863703413763)
                else
                  (7,3582863687815938)
              else
                if x < 74996805433554163102 then
                  (7,3582863703544578)
                else
                  (7,3582863685849858)
        else
          if x < 74996805442144162198 then
            if x < 74996805433558421902 then
              if x < 74996805433556291998 then
                if x < 74996805433554228118 then
                  (6,3582863671104258)
                else
                  (7,3582863685845778)
              else
                if x < 74996805433556324758 then
                  (7,3582863670117138)
                else
                  (6,3582863702561538)
            else
              if x < 74996805433690509718 then
                if x < 74996805433688413078 then
                  (7,3582863670121218)
                else
                  (7,3582863687811858)
              else
                if x < 74996805442144129438 then
                  (7,3582863703540498)
                else
                  (7,3582863671100178)
          else
            if x < 74997056192017687511 then
              if x < 74996805450868248982 then
                if x < 74996805442278347158 then
                  (7,3582863702557458)
                else
                  (6,3582863703544578)
              else
                if x < 74996805450868281742 then
                  (7,3582863702561538)
                else
                  (7,3582863671104258)
            else
              if x < 74997056200607621591 then
                if x < 74997056200605524951 then
                  (0,3582863703552528)
                else
                  (0,3582863687823888)
              else
                if x < 74997091376387679191 then
                  (0,3582863184507408)
                else
                  if x < 74997091376389775831 then
                    (0,3582863685857808)
                  else
                    (0,3582863182541328)
      else
        if x < 75143423179773010391 then
          if x < 74999343176069243351 then
            if x < 74999307991697155031 then
              if x < 74999307450663396311 then
                if x < 74999307442075558871 then
                  (0,3582863135355408)
                else
                  (0,3582863703491088)
              else
                if x < 74999307450665492951 then
                  (0,3582863687762448)
                else
                  (0,3582863184445968)
            else
              if x < 74999308000421306831 then
                if x < 74999308000419177431 then
                  (0,3582863701525008)
                else
                  (0,3582863654339088)
              else
                if x < 74999343176067146711 then
                  (0,3582862647706128)
                else
                  (0,3582863684813328)
          else
            if x < 74999343184791298511 then
              if x < 74999343176203461071 then
                if x < 74999343176201331671 then
                  (0,3582863181496848)
                else
                  (0,3582863653356048)
              else
                if x < 74999343184791265751 then
                  (0,3582862646723088)
                else
                  (0,3582863118582288)
            else
              if x < 75143422630151414231 then
                if x < 75143422630149317591 then
                  (0,3582862615265808)
                else
                  (0,3582863685673488)
              else
                if x < 75143422638739251671 then
                  (0,3582863182357008)
                else
                  if x < 75143423179770913751 then
                    (0,3582863135171088)
                  else
                    (0,3582863684690448)
        else
          if x < 76148033149075571021 then
            if x < 75143423188495065551 then
              if x < 75143423179907228111 then
                if x < 75143423179905098711 then
                  (0,3582863181373968)
                else
                  (0,3582863653233168)
              else
                if x < 75143423188495032791 then
                  (0,3582862646600208)
                else
                  (0,3582863118459408)
            else
              if x < 75143458364277187031 then
                if x < 75143458364143002071 then
                  (0,3582862615142928)
                else
                  (0,3582863131238928)
              else
                if x < 75143458364277219791 then
                  (0,3582863115510288)
                else
                  (0,3582862612193808)
          else
            if x < 76149726938028921246 then
              if x < 76149726938026824606 then
                if x < 76149726938026792350 then
                  (9,3582863703412803)
                else
                  (6,3582863671103538)
              else
                if x < 76149726938026857366 then
                  (7,3582863685849138)
                else
                  (7,3582863685845298)
            else
              if x < 76149726938031051150 then
                if x < 76149726938028954006 then
                  (7,3582863670116658)
                else
                  (7,3582863670120498)
              else
                if x < 76149726938161009566 then
                  (6,3582863702560818)
                else
                  if x < 76149726938163171726 then
                    (7,3582863687815218)
                  else
                    (7,3582863703543858)
    else
      if x < 76296344693101879759 then
        if x < 76150012880996622799 then
          if x < 76149977155456558039 then
            if x < 76149726946885161366 then
              if x < 76149726946750943646 then
                if x < 76149726938297356686 then
                  (7,3582863687811378)
                else
                  (7,3582863703540018)
              else
                if x < 76149726946751009166 then
                  (7,3582863671099698)
                else
                  (7,3582863702556978)
            else
              if x < 76149726955475095950 then
                if x < 76149726946885194126 then
                  (7,3582863671103538)
                else
                  (7,3582863702560818)
              else
                if x < 76149977146868720599 then
                  (6,3582863703543858)
                else
                  (0,3582863701524768)
          else
            if x < 76149977705214468559 then
              if x < 76149977696490316759 then
                if x < 76149977155458654679 then
                  (0,3582863654338848)
                else
                  (0,3582862647705888)
              else
                if x < 76149977705212339159 then
                  (0,3582863703490848)
                else
                  (0,3582863687762208)
            else
              if x < 76150012880862405079 then
                if x < 76150012880860308439 then
                  (0,3582863184445728)
                else
                  (0,3582863653355808)
              else
                if x < 76150012880994493399 then
                  (0,3582862646722848)
                else
                  (0,3582863684813088)
        else
          if x < 76152264689398112719 then
            if x < 76152228955270210519 then
              if x < 76150012889584460239 then
                if x < 76150012889584427479 then
                  (0,3582863181496608)
                else
                  (0,3582862615265568)
              else
                if x < 76152228946548188119 then
                  (0,3582863118582048)
                else
                  (0,3582863703552288)
            else
              if x < 76152264680673960919 then
                if x < 76152228955272339919 then
                  (0,3582863687823648)
                else
                  (0,3582863184507168)
              else
                if x < 76152264680676090319 then
                  (0,3582863685857568)
                else
                  (0,3582863182541088)
          else
            if x < 76296344134758261199 then
              if x < 76296344134624043479 then
                if x < 76296344134621946839 then
                  (0,3582863135355168)
                else
                  (0,3582863653232928)
              else
                if x < 76296344134756131799 then
                  (0,3582862646599968)
                else
                  (0,3582863684690208)
            else
              if x < 76296344143346098639 then
                if x < 76296344143346065879 then
                  (0,3582863181373728)
                else
                  (0,3582862615142688)
              else
                if x < 76296344684377727959 then
                  (0,3582863118459168)
                else
                  if x < 76296344684379857359 then
                    (0,3582863685673248)
                  else
                    (0,3582863182356768)
      else
        if x < 85375600983402963415 then
          if x < 85373349733345092055 then
            if x < 85373349183721399255 then
              if x < 76296379868749849039 then
                if x < 76296379868749816279 then
                  (0,3582863135170848)
                else
                  (0,3582862612193568)
              else
                if x < 76296379868884033999 then
                  (0,3582863115510048)
                else
                  (0,3582863131238688)
            else
              if x < 85373349192311333335 then
                if x < 85373349183723495895 then
                  (0,3582862647705858)
                else
                  (0,3582863654338818)
              else
                if x < 85373349733342995415 then
                  (0,3582863701524738)
                else
                  (0,3582862646722818)
          else
            if x < 85373349742067147215 then
              if x < 85373349733479309775 then
                if x < 85373349733477180375 then
                  (0,3582863653355778)
                else
                  (0,3582862615265538)
              else
                if x < 85373349742067114455 then
                  (0,3582863118582018)
                else
                  (0,3582863684813058)
            else
              if x < 85373384917849268695 then
                if x < 85373384917715083735 then
                  (0,3582863181496578)
                else
                  (0,3582863703490818)
              else
                if x < 85373384917849301455 then
                  (0,3582863687762178)
                else
                  if x < 85375600983400866775 then
                    (0,3582863184445698)
                  else
                    (0,3582862646599938)
        else
          if x < 85375636717528736215 then
            if x < 85375600992125018575 then
              if x < 85375600983537181135 then
                if x < 85375600983535051735 then
                  (0,3582863653232898)
                else
                  (0,3582862615142658)
              else
                if x < 85375600992124985815 then
                  (0,3582863118459138)
                else
                  (0,3582863684690178)
            else
              if x < 85375601533158777295 then
                if x < 85375601533156647895 then
                  (0,3582863181373698)
                else
                  (0,3582862612193538)
              else
                if x < 85375601541880799695 then
                  (0,3582863115510018)
                else
                  (0,3582863131238658)
          else
            if x < 85519716171610907095 then
              if x < 85375636717662953935 then
                if x < 85375636717528768975 then
                  (0,3582863685673218)
                else
                  (0,3582863182356738)
              else
                if x < 85519716171476722135 then
                  (0,3582863135170818)
                else
                  (0,3582863703552258)
            else
              if x < 85519716721232503255 then
                if x < 85519716171610939855 then
                  (0,3582863687823618)
                else
                  (0,3582863184507138)
              else
                if x < 85519716721232536015 then
                  (0,3582863685857538)
                else
                  if x < 85519716721366720975 then
                    (0,3582863182541058)
                  else
                    (0,3582863135355138)


def permute (w i : ℕ) : ℕ := if i < 13 then (w >>> (4*i)) % 16 else 16+i

def fits (w : ℕ) (a b : Arc) : Prop :=
  (permute w a.1 = b.1 ∧ permute w a.2 = b.2) ∨
  (permute w a.1 = b.2 ∧ permute w a.2 = b.1)

instance (w : ℕ) (a b : Arc) : Decidable (fits w a b) := by unfold fits; infer_instance

def recognize (es : List Arc) : Bool :=
  let (i,w) := suggest (code es)
  match book[i]? with
  | none => false
  | some E => decide (E.length = es.length) &&
      decide (((List.range 13).map (permute w)).Nodup) &&
      E.all fun b => es.any fun a => decide (fits w a b)

def countAt (es : List Arc) (i : ℕ) := (es.filter (fun a => decide (touches i a))).length

def admissible (r : ℕ) (es : List Arc) : Bool :=
  (List.range r).all (fun i => decide (4 ≤ countAt es i)) &&
    (if es.length = 11 then es.all (fun a => decide (countAt es a.1 % 2 = 0 ∧ countAt es a.2 % 2 = 0))
     else if es.length = 10 then es.all (fun a => decide (countAt es a.1 % 2 = 0 ∨ countAt es a.2 % 2 = 0))
     else true)

def rows (r : ℕ) : List (List ℕ) :=
  (List.range r).sublists.filter fun l => decide (2 ≤ l.length ∧ l.length ≤ 3)

def inspect (r : ℕ) (es : List Arc) := !admissible r es || recognize es

/-- Extend by a nonempty outside row or stop. Every row uses at least two edges. -/
def grow (r : ℕ) : ℕ → ℕ → List Arc → Bool
  | 0, _, es => inspect r es
  | d+1, i, es => inspect r es &&
      (if es.length ≤ 9 then (rows r).all fun ns =>
        if es.length + ns.length ≤ 11 then grow r d (i+1) (es ++ put r i ns) else true
       else true)

def check (r : ℕ) := (complete r).sublists.all fun es =>
  if 4*r ≤ 11 + es.length then grow r 5 0 es else true

lemma generate {r m : ℕ} {G : Finset Arc}
    (next : ∀ i < m, let n := (step r i G).length; 2 ≤ n ∧ n ≤ 3)
    (cap : (upto r G m).length ≤ 11) {d i : ℕ} (hi : i ≤ m)
    (fuel : 11 < (upto r G i).length + 2*(d+1))
    (hg : grow r d i (upto r G i) = true) : inspect r (upto r G m) = true := by
  have mono : Monotone (fun j => (upto r G j).length) := monotone_nat_of_le_succ
    (fun j => by simp [upto])
  induction d generalizing i with
  | zero =>
    have he : i = m := by
      by_contra! h
      have bound := (mono (show i+1 ≤ m by omega)).trans cap
      have ns := next i (by omega)
      simp only [upto,List.length_append,put,List.length_map] at bound
      omega
    subst i
    exact hg
  | succ d ih =>
    rw [grow,Bool.and_eq_true] at hg
    rcases hi.eq_or_lt with rfl|hlt
    · exact hg.1
    have ns := next i hlt
    have bound := (mono (show i+1 ≤ m from hlt)).trans cap
    simp only [upto,List.length_append,put,List.length_map] at bound
    have hm : step r i G ∈ rows r := List.mem_filter.mpr
      ⟨List.mem_sublists.mpr List.filter_sublist,decide_eq_true ns⟩
    have hall := hg.2
    rw [if_pos (by omega)] at hall
    have ht := List.all_eq_true.mp hall _ hm
    rw [if_pos bound] at ht
    refine ih (i := i+1) hlt ?_ ht
    simp only [upto,List.length_append,put,List.length_map]
    omega

lemma inspect_full (H : Encoding S f) (hc : check (high S).card = true) :
    inspect (high S).card (upto (high S).card (S.image f) (low S).card) = true := by
  have hs : inside (high S).card (S.image f) ∈ (complete (high S).card).sublists :=
    List.mem_sublists.mpr List.filter_sublist
  have g := List.all_eq_true.mp hc _ hs
  rw [if_pos (inside_size H)] at g
  refine generate (fun i hi => step_size H hi) (by rw [(full_list H).2.2]; exact H.data.size)
    (i := 0) (d := 5) (Nat.zero_le _) (by omega) g

lemma encoded_degree {es : List Arc} (H : Encoding S f) (hn : es.Nodup)
    (ht : es.toFinset = S.image f) (x : V) : countAt es (lab S x) = deg S x := by
  unfold countAt
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ hn), List.toFinset_filter, ht]
  simpa using H.degree x

lemma accepted {es : List Arc} (H : Encoding S f) (hn : es.Nodup)
    (ht : es.toFinset = S.image f) (hl : es.length = S.card) :
    admissible (high S).card es = true := by
  have same := encoded_degree H hn ht
  have ends (a : Arc) (ha : a ∈ es) : ∃ x y, ({x,y} : Block) ∈ S ∧ a = (lab S x, lab S y) := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (ht ▸ List.mem_toFinset.mpr ha : a ∈ S.image f)
    obtain ⟨x,y,rfl,he,_⟩ := H.info b hb
    exact ⟨x,y,hb,he⟩
  rw [admissible, Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    intro i hi
    obtain ⟨x,rfl,h⟩ := lab_exists_high (S := S) (List.mem_range.mp hi)
    simpa [same] using h
  rw [hl]
  split
  · rename_i h11
    apply List.all_eq_true.mpr
    intro a ha
    obtain ⟨x,y,_,rfl⟩ := ends _ ha
    have hx := H.data.parity h11 x
    have hy := H.data.parity h11 y
    rw [Nat.odd_iff] at hx hy
    simp only [same, decide_eq_true_eq]
    omega
  · split
    · rename_i h10
      apply List.all_eq_true.mpr
      intro a ha
      obtain ⟨x,y,hxy,rfl⟩ := ends _ ha
      have h := H.data.adjacent h10 x y hxy
      simp only [Nat.odd_iff] at h
      simp only [same, decide_eq_true_eq]
      omega
    · rfl

lemma book_ok : ∀ E ∈ book, E.Nodup ∧ ∀ b ∈ E, b.1 < b.2 := by decide +kernel

lemma permute_inj {w : ℕ} (h : ((List.range 13).map (permute w)).Nodup) :
    Function.Injective (permute w) := by
  have hn := (List.nodup_map_iff_inj_on List.nodup_range).mp h
  intro i j hij
  by_cases hi : i < 13
  · by_cases hj : j < 13
    · exact hn _ (List.mem_range.mpr hi) _ (List.mem_range.mpr hj) hij
    · simp only [permute,if_pos hi,if_neg hj] at hij
      omega
  · by_cases hj : j < 13
    · simp only [permute,if_neg hi,if_pos hj] at hij
      omega
    · simpa [permute,hi,hj] using hij

def Solution (S : Family) : Prop :=
  ∃ E ∈ book, ∃ (idx : Fin E.length ≃ ↥S) (v : V → ℕ), Function.Injective v ∧
    ∀ i, ∃ x y, v x = (E.get i).1 ∧ v y = (E.get i).2 ∧ (idx i).val = {x,y}

lemma indexed {E : List Arc} {v : V → ℕ} (hE : E ∈ book) (hv : Function.Injective v)
    (hs : E.length = S.card)
    (h : ∀ b ∈ E, ∃ x y, v x = b.1 ∧ v y = b.2 ∧ ({x,y} : Block) ∈ S) : Solution S := by
  obtain ⟨hn,hlt⟩ := book_ok E hE
  choose x y hx hy hz using (show ∀ i : Fin E.length, ∃ x y, v x = (E.get i).1 ∧ v y = (E.get i).2 ∧
    ({x,y} : Block) ∈ S from fun i => h _ (E.get_mem i))
  let g (i : Fin E.length) : ↥S := ⟨{x i,y i},hz i⟩
  have inj : Function.Injective g := by
    intro i j e
    have he : ({x i,y i} : Block) = {x j,y j} := congrArg Subtype.val e
    have hxi : x i ∈ ({x j,y j} : Block) := he ▸ mem_insert_self _ _
    have hyi : y i ∈ ({x j,y j} : Block) := by rw [← he];simp
    have hi := hlt _ (E.get_mem i)
    have hj := hlt _ (E.get_mem j)
    rw [← hx,← hy i] at hi
    rw [← hx,← hy j] at hj
    simp only [mem_insert,mem_singleton] at hxi hyi
    apply (List.nodup_iff_injective_get.mp hn)
    apply Prod.ext
    · rw [← hx,← hx]
      rcases hxi with h1|h1 <;> rcases hyi with h2|h2 <;> rw [h1,h2] at hi <;> simp [h1] <;> omega
    · rw [← hy i,← hy j]
      rcases hxi with h1|h1 <;> rcases hyi with h2|h2 <;> rw [h1,h2] at hi <;> simp [h2] <;> omega
  have bij : Function.Bijective g := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj, by simpa using hs⟩
  exact ⟨E,hE,Equiv.ofBijective g bij,v,hv,fun i => ⟨x i,y i,hx i,hy i,rfl⟩⟩

lemma recognize_sound {es : List Arc} (H : Encoding S f)
    (ht : es.toFinset = S.image f) (hl : es.length = S.card) (h : recognize es = true) :
    Solution S := by
  unfold recognize at h
  generalize suggest (code es) = iw at h
  obtain ⟨i,w⟩ := iw
  dsimp only at h
  split at h
  · contradiction
  · rename_i E hE
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true] at h
    obtain ⟨⟨he,hw⟩,h⟩ := h
    apply indexed (List.mem_of_getElem? hE) ((permute_inj hw).comp (lab_inj S)) (he.trans hl)
    intro b hb
    obtain ⟨a,ha,hab⟩ := h b hb
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (ht ▸ List.mem_toFinset.mpr ha : a ∈ S.image f)
    obtain ⟨x,y,rfl,he,_⟩ := H.info _ ht
    rw [he] at hab
    rcases hab with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact ⟨x,y,h₁,h₂,ht⟩
    · exact ⟨y,x,h₂,h₁,by rwa [pair_comm]⟩

lemma solve (D : Data S) (hc : check (high S).card = true) : Solution S := by
  obtain ⟨f,H⟩ := encoded D
  obtain ⟨hn,ht,hl⟩ := full_list H
  apply recognize_sound H ht hl
  have hi := inspect_full H hc
  simpa only [inspect, accepted H hn ht hl, Bool.not_true, Bool.false_or] using hi

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma good3 : check 3 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma good4 : check 4 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma good5 : check 5 = true := by decide +kernel

lemma checked (r : ℕ) (lo : 3 ≤ r) (hi : r ≤ 5) : check r = true := by
  interval_cases r
  · exact good3
  · exact good4
  · exact good5

end PairCore

open PairCore

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R2.H2 := by
  intro P S hp hc he hs hd hm
  have h : Data S := extract hp hc he hs hd hm
  exact solve h (checked _ h.many (centers h).1)
