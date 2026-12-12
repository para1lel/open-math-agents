import OMAReductions.R_Erdos723_erdos_723_variants_eq_12_R2_H1_R1

/-
Completion of a net of deficiency three with seven crossed points on a transversal.
Credit: @para1lel. The flag count is suggested by @istamenkovic in the parent
reduction (#259544). The agreement-count calculations in section Net are adapted
from @timlantin's proof of the deficiency-two step (#10382).

Use adjacency to mean disagreement in all ten coordinates. Transversals are
12-cliques, and any outside point is adjacent to exactly two points of a given
transversal. At a point lying on two transversals the eleven unused neighbors
complete a third. We call such points regular. Counting adjacencies between
regular parts of any two transversals proves that every transversal has the
same number t of regular points, even if the two are disjoint. Then count
incidences with the transversals meeting a fixed one to show that there are
t² regular points. Counting the other flags forces t = 12 when t ≥ 7.
-/

open Finset
namespace NetThree

section Graph
variable {X : Type} [Fintype X] [DecidableEq X]

-- A pencil of lines in the family B, and the set of multiply covered points.
def pencil (B : Finset (Finset X)) (x : X) := B.filter fun T => x ∈ T
def marked (B : Finset (Finset X)) := univ.filter fun x => 2 ≤ (pencil B x).card

omit [Fintype X] in
lemma memP {B : Finset (Finset X)} {x : X} {T : Finset X} :
    T ∈ pencil B x ↔ T ∈ B ∧ x ∈ T := mem_filter
lemma memR {B : Finset (Finset X)} {x : X} : x ∈ marked B ↔ 2 ≤ (pencil B x).card := by
  simp [marked]

omit [Fintype X] in
lemma flags (B : Finset (Finset X)) (P : Finset X) :
    (∑ x ∈ P, (pencil B x).card) = ∑ M ∈ B, (M ∩ P).card := by
  unfold pencil
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun M _ => ?_
  rw [← card_filter]
  congr 1
  ext x; simp [and_comm]

lemma crosses {B : Finset (Finset X)} {L M : Finset X} {p : X}
    (hl : L ∈ B) (hm : M ∈ B) (hp : p ∈ L) (hq : p ∈ M) (hne : L ≠ M) : p ∈ marked B := by
  rw [memR]
  have h : ({L,M} : Finset (Finset X)) ⊆ pencil B p := by
    intro Z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact memP.mpr ⟨hl,hp⟩
    · rw [mem_singleton.mp hz]; exact memP.mpr ⟨hm,hq⟩
  simpa [hne] using card_le_card h

variable (a : X → X → Prop) [DecidableRel a]
def near (x : X) := univ.filter (a x)
def transversal (T : Finset X) : Prop :=
  T.card = 12 ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → a x y

structure Net (B : Finset (Finset X)) : Prop where
  order : Fintype.card X = 144
  sym : ∀ {x y}, a x y → a y x
  loop : ∀ x, ¬a x x
  deg : ∀ x, (near a x).card = 33
  common : ∀ {x y}, a x y → (near a x ∩ near a y).card = 12
  lines : ∀ {T}, T ∈ B ↔ transversal a T
  external : ∀ {T}, T ∈ B → ∀ {x}, x ∉ T → (T ∩ near a x).card = 2

variable {a} {B : Finset (Finset X)}
omit [DecidableEq X] in
lemma memN {x y : X} : y ∈ near a x ↔ a x y := by simp [near]

namespace Net
variable (h : Net a B) {x y z : X} {L M : Finset X}
include h

lemma size (hl : L ∈ B) : L.card = 12 := (h.lines.mp hl).1
lemma edge (hl : L ∈ B) (hx : x ∈ L) (hy : y ∈ L) (n : x ≠ y) : a x y :=
  (h.lines.mp hl).2 x hx y hy n

lemma inside (hl : L ∈ B) (hx : x ∈ L) : L ∩ near a x = L.erase x := by
  ext y
  rw [mem_inter, memN, mem_erase]
  exact ⟨fun ⟨u,v⟩ => ⟨fun e => h.loop _ (e ▸ v),u⟩,
    fun ⟨n,u⟩ => ⟨u,h.edge hl hx u n.symm⟩⟩

lemma at_most_one (hl : L ∈ B) (hm : M ∈ B) (ne : L ≠ M) : (L ∩ M).card ≤ 1 := by
  obtain ⟨x,hx,hxm⟩ : ∃ x ∈ L, x ∉ M := by
    by_contra! bad
    exact ne (eq_of_subset_of_card_le bad (by rw [h.size hl,h.size hm]))
  have sub : L ∩ M ⊆ M ∩ near a x := by
    intro y hy
    obtain ⟨yl,ym⟩ := mem_inter.mp hy
    exact mem_inter.mpr ⟨ym,memN.mpr (h.edge hl hx yl (fun e => hxm (e ▸ ym)))⟩
  have bound := card_le_card sub
  rw [h.external hm hxm] at bound
  by_contra! two
  obtain ⟨y,z,nyz,e⟩ := card_eq_two.mp (show (L ∩ M).card = 2 by omega)
  have hy : y ∈ L ∩ M := by rw [e]; simp
  have hz : z ∈ L ∩ M := by rw [e]; simp
  obtain ⟨yl,ym⟩ := mem_inter.mp hy
  obtain ⟨zl,zm⟩ := mem_inter.mp hz
  have sub' : ((L ∪ M).erase y).erase z ⊆ near a y ∩ near a z := by
    intro u hu
    obtain ⟨nz,hu⟩ := mem_erase.mp hu
    obtain ⟨ny,hu⟩ := mem_erase.mp hu
    rw [mem_inter,memN,memN]
    rcases mem_union.mp hu with l|m
    · exact ⟨h.edge hl yl l ny.symm,h.edge hl zl l nz.symm⟩
    · exact ⟨h.edge hm ym m ny.symm,h.edge hm zm m nz.symm⟩
  have b := card_le_card sub'
  rw [h.common (h.edge hl yl zl nyz), card_erase_of_mem (mem_erase.mpr ⟨nyz.symm,mem_union_left _ zl⟩),
    card_erase_of_mem (mem_union_left _ yl)] at b
  have c := card_union_add_card_inter L M
  rw [h.size hl,h.size hm] at c
  omega

lemma unique (hl : L ∈ B) (hm : M ∈ B) (xl : x ∈ L) (xm : x ∈ M)
    (yl : y ∈ L) (ym : y ∈ M) (n : x ≠ y) : L = M := by
  by_contra hne
  exact n ((card_le_one.mp (h.at_most_one hl hm hne))
    x (mem_inter.mpr ⟨xl,xm⟩) y (mem_inter.mpr ⟨yl,ym⟩))

lemma others (hl : L ∈ B) (xm : x ∈ L) {u : X} (out : u ∉ L) (au : a x u) :
    ((L.erase x) ∩ near a u).card = 1 := by
  rw [erase_inter,card_erase_of_mem (mem_inter.mpr ⟨xm,memN.mpr (h.sym au)⟩),h.external hl out]

-- The two known lines account for 22 of the 33 neighbors. Each remaining
-- neighbor has exactly two of its twelve common neighbors there.
lemma third (hl : L ∈ B) (hm : M ∈ B) (xl : x ∈ L) (xm : x ∈ M) (ne : L ≠ M) :
    insert x (near a x \ (L.erase x ∪ M.erase x)) ∈ B := by
  let U := L.erase x ∪ M.erase x
  let V := near a x \ U
  have d : Disjoint (L.erase x) (M.erase x) := by
    rw [disjoint_left]
    intro u ul um
    exact ne (h.unique hl hm xl xm (mem_of_mem_erase ul) (mem_of_mem_erase um)
      (ne_of_mem_erase ul).symm)
  have su : U ⊆ near a x := by
    unfold U
    rw [← h.inside hl xl,← h.inside hm xm]
    exact union_subset inter_subset_right inter_subset_right
  have cv : V.card = 11 := by
    rw [show V = near a x \ U from rfl,card_sdiff_of_subset su,h.deg]
    unfold U
    rw [card_union_of_disjoint d,card_erase_of_mem xl,card_erase_of_mem xm,h.size hl,h.size hm]
  have sv : V ⊆ near a x := sdiff_subset
  have nv : x ∉ V := fun hx => h.loop x (memN.mp (sv hx))
  have vn (u) (hu : u ∈ V) : a x u := memN.mp (sv hu)
  have cl (u) (hu : u ∈ V) : V ∩ near a u = V.erase u := by
    have ux : u ≠ x := fun e => nv (e ▸ hu)
    have nu := (mem_sdiff.mp hu).2
    have ou : u ∉ L := fun t => nu (mem_union_left _ (mem_erase.mpr ⟨ux,t⟩))
    have ou' : u ∉ M := fun t => nu (mem_union_right _ (mem_erase.mpr ⟨ux,t⟩))
    have b : (U ∩ near a u).card = 2 := by
      unfold U
      rw [union_inter_distrib_right,card_union_of_disjoint (d.mono inter_subset_left inter_subset_left),
        h.others hl xl ou (vn u hu),h.others hm xm ou' (vn u hu)]
    have sub : U ∩ near a u ⊆ near a x ∩ near a u := inter_subset_inter su (Subset.refl _)
    have c : (V ∩ near a u).card = 10 := by
      have e : V ∩ near a u = (near a x ∩ near a u) \ (U ∩ near a u) := by
        ext v; simp [V]; tauto
      rw [e,card_sdiff_of_subset sub,h.common (vn u hu),b]
    refine eq_of_subset_of_card_le ?_ (by rw [c,card_erase_of_mem hu,cv])
    intro v hv
    obtain ⟨hv1,hv2⟩ := mem_inter.mp hv
    exact mem_erase.mpr ⟨fun e => h.loop u (by subst v; exact memN.mp hv2),hv1⟩
  apply h.lines.mpr
  change transversal a (insert x V)
  refine ⟨by rw [card_insert_of_notMem nv,cv],?_⟩
  intro u hu v hv n
  rcases mem_insert.mp hu with rfl|hu <;> rcases mem_insert.mp hv with rfl|hv
  · exact (n rfl).elim
  · exact vn _ hv
  · exact h.sym (vn _ hu)
  · exact memN.mp (mem_inter.mp ((cl u hu).symm ▸ mem_erase.mpr ⟨n.symm,hv⟩ : v ∈ V ∩ near a u)).2

lemma triple (hx : x ∈ marked B) : 3 ≤ (pencil B x).card := by
  obtain ⟨L,hl,M,hm,n⟩ := one_lt_card.mp (memR.mp hx)
  obtain ⟨bl,xl⟩ := memP.mp hl
  obtain ⟨bm,xm⟩ := memP.mp hm
  let T := insert x (near a x \ (L.erase x ∪ M.erase x))
  have ht : T ∈ pencil B x := memP.mpr ⟨h.third bl bm xl xm n,mem_insert_self ..⟩
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (T.erase x).card by
    rw [card_erase_of_mem (memP.mp ht).2,h.size (memP.mp ht).1]; decide)
  obtain ⟨ux,ut⟩ := mem_erase.mp hu
  have no := (mem_sdiff.mp ((mem_insert.mp ut).resolve_left ux)).2
  have nl : T ≠ L := fun e => no (mem_union_left _ (e ▸ hu))
  have nm : T ≠ M := fun e => no (mem_union_right _ (e ▸ hu))
  have sub : ({T,L,M} : Finset (Finset X)) ⊆ pencil B x :=
    insert_subset ht (insert_subset hl (singleton_subset_iff.mpr hm))
  simpa [nl,nm,n] using card_le_card sub

lemma pencil_bound (hy : y ∈ near a x) : (pencil (pencil B x) y).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro L hl M hm
  obtain ⟨bl,yl⟩ := memP.mp hl
  obtain ⟨bm,ym⟩ := memP.mp hm
  obtain ⟨bl,xl⟩ := memP.mp bl
  obtain ⟨bm,xm⟩ := memP.mp bm
  exact h.unique bl bm xl xm yl ym (fun e => h.loop _ (e ▸ memN.mp hy))

lemma coverage (hx : x ∈ marked B) : (pencil B x).card = 3 ∧
    ∀ y ∈ near a x, (pencil (pencil B x) y).card = 1 := by
  have three := h.triple hx
  have eq : (∑ y ∈ near a x, (pencil (pencil B x) y).card) = (pencil B x).card * 11 := by
    rw [flags]
    have c : ∀ L ∈ pencil B x, (L ∩ near a x).card = 11 := by
      intro L hl
      obtain ⟨bl,xl⟩ := memP.mp hl
      rw [h.inside bl xl,card_erase_of_mem xl,h.size bl]
    rw [sum_congr rfl c,sum_const,smul_eq_mul]
  have b : (∑ y ∈ near a x, (pencil (pencil B x) y).card) ≤ ∑ _ ∈ near a x, 1 :=
    sum_le_sum fun _ hy => h.pencil_bound hy
  rw [sum_const,smul_eq_mul,h.deg] at b
  refine ⟨by omega,?_⟩
  intro y hy
  by_contra ne
  have s := sum_lt_sum (s := near a x) (f := fun z => (pencil (pencil B x) z).card)
    (g := fun _ => 1) (fun z hz => h.pencil_bound hz) ⟨y,hy,lt_of_le_of_ne (h.pencil_bound hy) ne⟩
  rw [sum_const,smul_eq_mul,h.deg] at s
  omega

lemma marked_across (hx : x ∈ marked B) (hl : L ∈ B) (out : x ∉ L)
    (hy : y ∈ L) (adj : a x y) : y ∈ marked B := by
  obtain ⟨T,ht⟩ := card_pos.mp (show 0 < (pencil (pencil B x) y).card by
    rw [(h.coverage hx).2 y (memN.mpr adj)]; decide)
  obtain ⟨bt,yt⟩ := memP.mp ht
  obtain ⟨bt,xt⟩ := memP.mp bt
  exact crosses bt hl yt hy (fun e => out (e ▸ xt))

lemma reciprocal (P Q : Finset X) :
    (∑ x ∈ P, (Q ∩ near a x).card) = ∑ y ∈ Q, (P ∩ near a y).card := by
  have e (S : Finset X) (x : X) : (S ∩ near a x).card = ∑ y ∈ S, if a x y then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext y; simp [memN]
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  by_cases e : a x y
  · rw [if_pos e,if_pos (h.sym e)]
  · rw [if_neg e,if_neg (fun k => e (h.sym k))]

lemma regular_neighbors (hx : x ∈ marked B) (hm : M ∈ B) :
    ((M ∩ marked B) ∩ near a x).card + 3 * (if x ∈ M ∩ marked B then 1 else 0) =
      2 + (M ∩ marked B).card * (if x ∈ M ∩ marked B then 1 else 0) := by
  by_cases xm : x ∈ M
  · have k : x ∈ M ∩ marked B := mem_inter.mpr ⟨xm,hx⟩
    have e : (M ∩ marked B) ∩ near a x = (M ∩ marked B).erase x := by
      rw [inter_right_comm, h.inside hm xm, erase_inter]
    rw [e,card_erase_of_mem k,if_pos k]
    have c := card_pos.mpr (show (M ∩ marked B).Nonempty from ⟨x,k⟩)
    omega
  · have k : x ∉ M ∩ marked B := fun u => xm (mem_inter.mp u).1
    have e : (M ∩ marked B) ∩ near a x = M ∩ near a x := by
      ext y
      simp only [mem_inter,memN]
      exact ⟨fun u => ⟨u.1.1,u.2⟩,fun u => ⟨⟨u.1,h.marked_across hx hm xm u.1 u.2⟩,u.2⟩⟩
    rw [e,h.external hm xm,if_neg k,mul_zero,mul_zero]

lemma regular_count (hm : M ∈ B) (P : Finset X) (hp : P ⊆ marked B) :
    (∑ x ∈ P, ((M ∩ marked B) ∩ near a x).card) + 3 * (P ∩ (M ∩ marked B)).card =
      P.card * 2 + (M ∩ marked B).card * (P ∩ (M ∩ marked B)).card := by
  have count : (∑ x ∈ P, if x ∈ M ∩ marked B then 1 else 0) = (P ∩ (M ∩ marked B)).card := by
    rw [← card_filter]; rfl
  have eq := sum_congr (s₁ := P) rfl fun x hx => h.regular_neighbors (hp hx) hm
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,count,sum_const,smul_eq_mul] at eq
  exact eq

lemma same (hl : L ∈ B) (hm : M ∈ B) : (L ∩ marked B).card = (M ∩ marked B).card := by
  by_cases e : L = M
  · rw [e]
  have u := h.regular_count hm (L ∩ marked B) inter_subset_right
  have v := h.regular_count hl (M ∩ marked B) inter_subset_right
  rw [h.reciprocal,inter_comm (L ∩ marked B) (M ∩ marked B)] at u
  have k : ((M ∩ marked B) ∩ (L ∩ marked B)).card ≤ 1 :=
    (card_le_card (inter_subset_inter inter_subset_left inter_subset_left)).trans
      (h.at_most_one hm hl (Ne.symm e))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp k with q|q <;> rw [q] at u v <;> omega

lemma regular_degree (hl : L ∈ B) (hx : x ∈ marked B) :
    (marked B ∩ near a x).card + 3 = 3 * (L ∩ marked B).card := by
  obtain ⟨three,covered⟩ := h.coverage hx
  have u := flags (pencil B x) (marked B ∩ near a x)
  have c : ∀ y ∈ marked B ∩ near a x, (pencil (pencil B x) y).card = 1 :=
    fun y hy => covered y (mem_inter.mp hy).2
  rw [sum_congr rfl c,sum_const,smul_eq_mul,mul_one] at u
  have d : ∀ M ∈ pencil B x, (M ∩ (marked B ∩ near a x)).card + 1 = (L ∩ marked B).card := by
    intro M hm
    obtain ⟨bm,xm⟩ := memP.mp hm
    have k : x ∈ M ∩ marked B := mem_inter.mpr ⟨xm,hx⟩
    rw [← inter_assoc,inter_right_comm,h.inside bm xm,erase_inter,card_erase_add_one k,h.same bm hl]
  have v := sum_congr (s₁ := pencil B x) rfl d
  rw [sum_add_distrib,← u,sum_const,sum_const,smul_eq_mul,smul_eq_mul,three,mul_one] at v
  exact v

lemma square (hl : L ∈ B) : (marked B).card = (L ∩ marked B).card ^ 2 := by
  have u := h.regular_count hl (marked B) (Subset.refl _)
  rw [inter_eq_right.mpr inter_subset_right,h.reciprocal] at u
  have v := sum_congr (s₁ := L ∩ marked B) rfl fun x hx => h.regular_degree hl (mem_inter.mp hx).2
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at v
  nlinarith

-- Each regular point has three flags, every remaining point at most one.
lemma all_regular (hl : L ∈ B) (large : 7 ≤ (L ∩ marked B).card) : marked B = univ := by
  have u := flags B (marked B)
  rw [sum_congr rfl (fun x hx => (h.coverage hx).1),sum_const,smul_eq_mul,
    sum_congr rfl (fun M hm => h.same hm hl),sum_const,smul_eq_mul,h.square hl] at u
  have c : B.card = 3 * (L ∩ marked B).card := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < (L ∩ marked B).card by omega)
    rw [← u]; ring
  have upper : (∑ x ∈ univ, (pencil B x).card) ≤ ∑ x ∈ univ, (1 + 2 * (if x ∈ marked B then 1 else 0)) := by
    refine sum_le_sum fun x _ => ?_
    by_cases e : x ∈ marked B
    · rw [if_pos e,(h.coverage e).1]
    · have b := mt memR.mpr e
      rw [if_neg e]; omega
  have k : ∀ M ∈ B, (M ∩ univ).card = 12 := by
    intro M hm
    rw [inter_univ,h.size hm]
  rw [flags,sum_congr rfl k,sum_const,smul_eq_mul,c,sum_add_distrib,sum_const,smul_eq_mul,
    card_univ,h.order,← mul_sum,← card_filter,filter_mem_eq_inter,univ_inter,h.square hl] at upper
  apply eq_univ_of_card
  rw [h.square hl,h.order]
  have b := card_le_card (show L ∩ marked B ⊆ L from inter_subset_left)
  rw [h.size hl] at b
  interval_cases (L ∩ marked B).card <;> norm_num at *

def parallel (B : Finset (Finset X)) (L : Finset X) :=
  B.filter fun M => M = L ∨ Disjoint M L

lemma one_parallel (hl : L ∈ B) (hx : x ∈ marked B) : (pencil (parallel B L) x).card = 1 := by
  by_cases xl : x ∈ L
  · have e : pencil (parallel B L) x = {L} := by
      ext M
      rw [memP,parallel,mem_filter,mem_singleton]
      constructor
      · rintro ⟨⟨_,u|d⟩,xm⟩
        · exact u
        · exact (disjoint_left.mp d xm xl).elim
      · rintro rfl
        exact ⟨⟨hl,Or.inl rfl⟩,xl⟩
    rw [e,card_singleton]
  have v : (∑ M ∈ pencil B x, (M ∩ L).card) = 2 := by
    rw [← flags]
    have k : ∀ y ∈ L, (pencil (pencil B x) y).card = if a x y then 1 else 0 := by
      intro y yl
      by_cases e : a x y
      · rw [if_pos e,(h.coverage hx).2 y (memN.mpr e)]
      · rw [if_neg e,card_eq_zero,eq_empty_iff_forall_notMem]
        intro M hm
        obtain ⟨pm,ym⟩ := memP.mp hm
        obtain ⟨bm,xm⟩ := memP.mp pm
        exact e (h.edge bm xm ym (fun t => xl (t ▸ yl)))
    rw [sum_congr rfl k,← card_filter,← h.external hl xl]
    congr 1
    ext y; simp [memN]
  have eq : pencil (parallel B L) x = (pencil B x).filter (fun M => Disjoint M L) := by
    ext M
    rw [memP,parallel,mem_filter,mem_filter,memP]
    exact ⟨fun ⟨⟨b,k⟩,s⟩ => ⟨⟨b,s⟩,k.resolve_left (fun e => xl (e ▸ s))⟩,
      fun ⟨⟨b,s⟩,d⟩ => ⟨⟨b,Or.inr d⟩,s⟩⟩
  have k : ∀ M ∈ pencil B x, (if Disjoint M L then 1 else 0) + (M ∩ L).card = 1 := by
    intro M hm
    obtain ⟨bm,xm⟩ := memP.mp hm
    by_cases d : Disjoint M L
    · rw [if_pos d,disjoint_iff_inter_eq_empty.mp d,card_empty]
    · have b := h.at_most_one bm hl (fun e => xl (e ▸ xm))
      have c : (M ∩ L).card ≠ 0 := fun e => d (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp e))
      rw [if_neg d]; omega
  have w := sum_congr (s₁ := pencil B x) rfl k
  rw [sum_add_distrib,v,← card_filter,sum_const,smul_eq_mul,(h.coverage hx).1,← eq] at w
  omega

lemma partition (hl : L ∈ B) (large : 7 ≤ (L ∩ marked B).card) :
    ∃ r : X → Fin 12, ∀ x y, r x = r y → x ≠ y → a x y := by
  have reg := h.all_regular hl large
  have k : ∀ x : X, (pencil (parallel B L) x).card = 1 := fun x =>
    h.one_parallel hl (by rw [reg]; exact mem_univ x)
  have v := flags (parallel B L) univ
  have c : ∀ M ∈ parallel B L, (M ∩ univ).card = 12 := by
    intro M hm
    rw [inter_univ,h.size (mem_filter.mp hm).1]
  rw [sum_congr rfl (fun x _ => k x),sum_const,smul_eq_mul,card_univ,h.order,
      sum_congr rfl c,sum_const,smul_eq_mul] at v
  let e := Fintype.equivFinOfCardEq (α := ↥(parallel B L)) (n := 12) (by rw [Fintype.card_coe]; omega)
  have p : ∀ x : X, ∃ T : ↥(parallel B L), x ∈ T.val := by
    intro x
    obtain ⟨M,hm⟩ := card_pos.mp (show 0 < (pencil (parallel B L) x).card by rw [k x]; decide)
    obtain ⟨pm,xm⟩ := memP.mp hm
    exact ⟨⟨M,pm⟩,xm⟩
  choose line line_mem using p
  refine ⟨fun x => e (line x),?_⟩
  intro x y eq n
  have el : line x = line y := e.injective eq
  exact h.edge (mem_filter.mp (line y).property).1 (el ▸ line_mem x) (line_mem y) n

end Net
end Graph

section Net

variable (f : Fin 10 → Fin 12 × Fin 12 → Fin 12)

/-- Number of parallel classes in which `z` lies on the line through `x`. -/
def ag (x z : Fin 12 × Fin 12) : ℕ := (univ.filter (fun i => f i z = f i x)).card

/-- Two points are unjoined when no line of the net contains both. -/
def adjN (p q : Fin 12 × Fin 12) : Prop := ag f p q = 0

instance : DecidableRel (adjN f) := fun p q => inferInstanceAs (Decidable (ag f p q = 0))

variable {f}

lemma ag_eq_sum (x z : Fin 12 × Fin 12) : ag f x z = ∑ i, if f i z = f i x then 1 else 0 := by
  unfold ag
  rw [card_filter]

lemma ag_eq_zero {x z : Fin 12 × Fin 12} : ag f x z = 0 ↔ ∀ i, f i z ≠ f i x := by
  unfold ag
  rw [card_eq_zero, filter_eq_empty_iff]
  simp

lemma ag_self (x : Fin 12 × Fin 12) : ag f x x = 10 := by
  simp [ag]

lemma ag_comm (x z : Fin 12 × Fin 12) : ag f x z = ag f z x := by
  unfold ag
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  exact eq_comm

variable (hf : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))
include hf

lemma ag_le_one {x z : Fin 12 × Fin 12} (hxz : x ≠ z) : ag f x z ≤ 1 := by
  unfold ag
  rw [card_le_one]
  intro i hi j hj
  by_contra hij
  simp only [mem_filter, mem_univ, true_and] at hi hj
  have e : (fun x => (f i x, f j x)) z = (fun x => (f i x, f j x)) x := by
    show (f i z, f j z) = (f i x, f j x)
    rw [hi, hj]
  exact hxz (hf i j hij e).symm

lemma fiber_card (i : Fin 10) (v : Fin 12) :
    (univ.filter (fun x : Fin 12 × Fin 12 => f i x = v)).card = 12 := by
  obtain ⟨j, hij⟩ : ∃ j : Fin 10, i ≠ j := by
    by_cases h0 : i = 0
    · exact ⟨1, by rw [h0]; decide⟩
    · exact ⟨0, h0⟩
  have hle : ∀ w : Fin 12, (univ.filter (fun x : Fin 12 × Fin 12 => f i x = w)).card ≤ 12 := by
    intro w
    have hinj : Set.InjOn (f j) (univ.filter (fun x : Fin 12 × Fin 12 => f i x = w) :
        Finset (Fin 12 × Fin 12)) := by
      intro a ha b hb hab
      have ha := (mem_filter.1 (mem_coe.1 ha)).2
      have hb := (mem_filter.1 (mem_coe.1 hb)).2
      apply hf i j hij
      show (f i a, f j a) = (f i b, f j b)
      rw [ha, hb, hab]
    have e := card_le_card_of_injOn (t := (univ : Finset (Fin 12))) (f j)
      (fun a _ => mem_univ (f j a)) hinj
    simpa using e
  have hsum : ∑ w : Fin 12, (univ.filter (fun x : Fin 12 × Fin 12 => f i x = w)).card = 144 := by
    rw [← card_eq_sum_card_fiberwise (fun x _ => mem_univ (f i x))]
    simp
  by_contra hne
  have hlt : (univ.filter (fun x : Fin 12 × Fin 12 => f i x = v)).card < 12 :=
    lt_of_le_of_ne (hle v) hne
  have e := sum_lt_sum (fun w (_ : w ∈ (univ : Finset (Fin 12))) => hle w) ⟨v, mem_univ v, hlt⟩
  simp only [sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at e
  omega

lemma sum_ag (x : Fin 12 × Fin 12) : ∑ z, ag f x z = 120 := by
  simp_rw [ag_eq_sum]
  rw [sum_comm]
  have e : ∀ i : Fin 10, (∑ z : Fin 12 × Fin 12, if f i z = f i x then 1 else 0) = 12 := by
    intro i
    rw [← card_filter]
    exact fiber_card hf i (f i x)
  simp_rw [e]
  simp

lemma inter_card {i j : Fin 10} (hij : i ≠ j) (v w : Fin 12) :
    (univ.filter (fun z : Fin 12 × Fin 12 => f i z = v ∧ f j z = w)).card = 1 := by
  have hb : Function.Bijective (fun x : Fin 12 × Fin 12 => (f i x, f j x)) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hf i j hij, rfl⟩
  obtain ⟨z, hz⟩ := hb.2 (v, w)
  have hz1 : f i z = v := congrArg Prod.fst hz
  have hz2 : f j z = w := congrArg Prod.snd hz
  rw [card_eq_one]
  refine ⟨z, ?_⟩
  ext z'
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    apply hb.1
    show (f i z', f j z') = (f i z, f j z)
    rw [h1, h2, hz1, hz2]
  · intro e
    rw [e]
    exact ⟨hz1, hz2⟩

lemma sum_ag_mul (x y : Fin 12 × Fin 12) :
    ∑ z, ag f x z * ag f y z = 90 + 12 * ag f y x := by
  have h1 : ∀ z, ag f x z * ag f y z =
      ∑ i, ∑ j, if f i z = f i x ∧ f j z = f j y then 1 else 0 := by
    intro z
    rw [ag_eq_sum, ag_eq_sum, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases c1 : f i z = f i x <;> by_cases c2 : f j z = f j y <;> simp [c1, c2]
  simp_rw [h1]
  rw [sum_comm]
  have h2 : ∀ i : Fin 10, (∑ z : Fin 12 × Fin 12, ∑ j : Fin 10,
      if f i z = f i x ∧ f j z = f j y then 1 else 0) =
      9 + if f i x = f i y then 12 else 0 := by
    intro i
    rw [sum_comm, ← add_sum_erase univ _ (mem_univ i)]
    have hA : (∑ z : Fin 12 × Fin 12, if f i z = f i x ∧ f i z = f i y then 1 else 0) =
        if f i x = f i y then 12 else 0 := by
      by_cases he : f i x = f i y
      · rw [if_pos he]
        have e : (∑ z : Fin 12 × Fin 12, if f i z = f i x ∧ f i z = f i y then 1 else 0) =
            ∑ z : Fin 12 × Fin 12, if f i z = f i x then 1 else 0 := by
          refine sum_congr rfl fun z _ => ?_
          by_cases hz : f i z = f i x
          · rw [if_pos hz, if_pos ⟨hz, hz.trans he⟩]
          · rw [if_neg hz, if_neg (fun k => hz k.1)]
        rw [e, ← card_filter]
        exact fiber_card hf i (f i x)
      · rw [if_neg he]
        apply sum_eq_zero
        intro z _
        rw [if_neg]
        rintro ⟨e1, e2⟩
        exact he (e1.symm.trans e2)
    have hB : (∑ j ∈ univ.erase i, ∑ z : Fin 12 × Fin 12,
        if f i z = f i x ∧ f j z = f j y then 1 else 0) = 9 := by
      have e : ∀ j ∈ univ.erase i, (∑ z : Fin 12 × Fin 12,
          if f i z = f i x ∧ f j z = f j y then 1 else 0) = 1 := by
        intro j hj
        rw [← card_filter]
        exact inter_card hf (ne_of_mem_erase hj).symm _ _
      rw [sum_congr rfl e]
      simp
    rw [hA, hB, add_comm]
  simp_rw [h2]
  rw [sum_add_distrib]
  have e : (∑ i : Fin 10, if f i x = f i y then 12 else 0) = 12 * ag f y x := by
    rw [ag_eq_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases c : f i x = f i y <;> simp [c]
  rw [e]
  simp

lemma deg_card (x : Fin 12 × Fin 12) :
    (univ.filter (fun z => ag f x z = 0)).card = 33 := by
  have hp : ∀ z, ag f x z + (if ag f x z = 0 then 1 else 0) =
      1 + (if z = x then 9 else 0) := by
    intro z
    by_cases hz : z = x
    · rw [hz, ag_self]
      simp
    · have b := ag_le_one hf (Ne.symm hz)
      rw [if_neg hz]
      by_cases h0 : ag f x z = 0
      · rw [if_pos h0, h0]
      · rw [if_neg h0]
        omega
  have hs : ∑ z, (ag f x z + (if ag f x z = 0 then 1 else 0)) =
      ∑ z, (1 + (if z = x then 9 else 0)) := sum_congr rfl fun z _ => hp z
  rw [sum_add_distrib, sum_add_distrib, sum_ag hf, ← card_filter] at hs
  simp only [sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_prod, Fintype.card_fin,
    sum_ite_eq', mem_univ, if_true] at hs
  omega

lemma lam_card {x y : Fin 12 × Fin 12} (hxy : ag f x y = 0) :
    (univ.filter (fun z => ag f x z = 0 ∧ ag f y z = 0)).card = 12 := by
  have hne : x ≠ y := by
    intro e
    rw [e, ag_self] at hxy
    omega
  have hyx : ag f y x = 0 := by rw [ag_comm]; exact hxy
  have hp : ∀ z, (if ag f x z = 0 ∧ ag f y z = 0 then 1 else 0) + ag f x z + ag f y z =
      1 + ag f x z * ag f y z + (if z = x then 9 else 0) + (if z = y then 9 else 0) := by
    intro z
    by_cases hzx : z = x
    · rw [hzx, ag_self, hyx, if_neg hne]
      simp
    · by_cases hzy : z = y
      · rw [hzy, ag_self, hxy, if_neg (Ne.symm hne)]
        simp
      · have b1 := ag_le_one hf (Ne.symm hzx)
        have b2 := ag_le_one hf (Ne.symm hzy)
        rw [if_neg hzx, if_neg hzy]
        have c1 : ag f x z = 0 ∨ ag f x z = 1 := by omega
        have c2 : ag f y z = 0 ∨ ag f y z = 1 := by omega
        rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;> rw [c1, c2] <;> simp
  have hs : ∑ z, ((if ag f x z = 0 ∧ ag f y z = 0 then 1 else 0) + ag f x z + ag f y z) =
      ∑ z, (1 + ag f x z * ag f y z + (if z = x then 9 else 0) + (if z = y then 9 else 0)) :=
    sum_congr rfl fun z _ => hp z
  simp only [sum_add_distrib] at hs
  rw [sum_ag hf, sum_ag hf, sum_ag_mul hf, hyx, ← card_filter] at hs
  simp only [sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_prod, Fintype.card_fin,
    sum_ite_eq', mem_univ, if_true] at hs
  omega


omit hf in
lemma clique_iff {T : Finset (Fin 12 × Fin 12)} :
    transversal (adjN f) T ↔ T.card = 12 ∧ ∀ i, Set.InjOn (f i) T := by
  constructor
  · rintro ⟨sz,cl⟩
    refine ⟨sz,?_⟩
    intro i x hx y hy eq
    by_contra ne
    exact ag_eq_zero.mp (cl x hx y hy ne) i eq.symm
  · rintro ⟨sz,inj⟩
    refine ⟨sz,?_⟩
    intro x hx y hy ne
    exact ag_eq_zero.mpr fun i eq => ne (inj i hx hy eq.symm)

lemma off_line {T : Finset (Fin 12 × Fin 12)} (ht : transversal (adjN f) T)
    {x : Fin 12 × Fin 12} (hx : x ∉ T) : (T ∩ near (adjN f) x).card = 2 := by
  obtain ⟨sz,inj⟩ := clique_iff.mp ht
  have c (i : Fin 10) : (∑ y ∈ T, if f i y = f i x then 1 else 0) = 1 := by
    have full : T.image (f i) = univ := eq_univ_of_card _ (by rw [card_image_of_injOn (inj i),sz]; rfl)
    obtain ⟨z,hz,e⟩ := mem_image.mp (show f i x ∈ T.image (f i) from full.symm ▸ mem_univ _)
    rw [← card_filter,card_eq_one]
    refine ⟨z,?_⟩
    ext y
    rw [mem_filter,mem_singleton]
    exact ⟨fun u => inj i u.1 hz (u.2.trans e.symm),fun u => u.symm ▸ ⟨hz,e⟩⟩
  have count : (∑ y ∈ T, ag f x y) = 10 := by
    simp_rw [ag_eq_sum]
    rw [sum_comm]
    simp_rw [c]
    simp
  have k : ∀ y ∈ T, ag f x y + (if ag f x y = 0 then 1 else 0) = 1 := by
    intro y hy
    have b := ag_le_one hf (x := x) (z := y) (fun e => hx (e ▸ hy))
    split <;> omega
  have v := sum_congr (s₁ := T) rfl k
  rw [sum_add_distrib,count,← card_filter,sum_const,smul_eq_mul,sz] at v
  rw [show T ∩ near (adjN f) x = T.filter (fun y => ag f x y = 0) by ext; simp [memN,adjN]]
  omega

lemma coordinates {B : Finset (Finset (Fin 12 × Fin 12))}
    (lines : ∀ {T}, T ∈ B ↔ transversal (adjN f) T) : Net (adjN f) B := by
  refine ⟨by simp,?_,?_,deg_card hf,?_,lines,fun {_} ht {_} hx => off_line hf (lines.mp ht) hx⟩
  · intro x y e
    unfold adjN
    rw [ag_comm]; exact e
  · intro x; simp [adjN,ag_self]
  · intro x y e
    refine Eq.trans ?_ (lam_card hf e)
    congr 1
    ext; simp [memN,adjN]

end Net
end NetThree

open NetThree

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_eq_12_R2_H1_R1.H2 := by
  classical
  intro f hf tr L S hl sub size rays
  let B := univ.filter (transversal (adjN f))
  have lines : ∀ {T}, T ∈ B ↔ transversal (adjN f) T := by simp [B]
  have bl : L ∈ B := lines.mpr (clique_iff.mpr hl)
  have ss : S ⊆ L ∩ marked B := by
    intro x hx
    obtain ⟨M,hm,ne,xm⟩ := rays x hx
    have bm : M ∈ B := lines.mpr (clique_iff.mpr hm)
    exact mem_inter.mpr ⟨sub hx,crosses bm bl xm (sub hx) ne⟩
  have large : 7 ≤ (L ∩ marked B).card := size ▸ card_le_card ss
  obtain ⟨r,hr⟩ := (coordinates hf lines).partition bl large
  refine ⟨r,?_⟩
  intro i x y e
  by_contra ne
  exact ag_eq_zero.mp (hr x y (congrArg Prod.snd e) ne) i (congrArg Prod.fst e).symm
